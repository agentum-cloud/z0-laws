import Mathlib.Tactic
import Z0laws.Tokens

/-!
# Otp: the email OTP of the identity module, the reset, the pre-hijack clear, enumeration, freshness, the mail

The identity module (`contrib/identity`, 0.2.0) proves an email address by an 8-digit code bound to a 256-bit
challenge. A challenge row is `(id_digest, code_digest, user_id, email, purpose, attempts, expires_at, used_at,
signup, family)`, purpose in {verify, reset, change}; a code of purpose `login` is refused (a verify of an already
verified user answers a session, as a reset does). The row is inserted for an unknown or a taken address too
(`user_id` null: a dead row for a change) and the code is never stored. ONE statement judges a guess: `UPDATE … SET
attempts = attempts+1, used_at = CASE WHEN code_digest = $2 THEN now() END WHERE id_digest = $1 AND email = $3 AND
purpose = $4 AND used_at IS NULL AND expires_at > now() AND attempts < 3 AND (purpose <> 'change' OR (user_id IS NOT
NULL AND the opening family is not revoked)) RETURNING`. A success acts on the row's `user_id`, whoever presents it.
A RESET sets the new password and marks the email verified, and revokes every token family AND key of the user. A
CHANGE challenge is created by `POST /email` (202 for a free or a taken address alike) for the new address, bound to
the caller's user and session family; its success swaps THAT user's address (409, after the code proved the mailbox,
if the address was taken meanwhile), answers 204 and issues no session. `signup` marks the challenge created with the
new user and its password by a sign-up: a verify success of THAT challenge keeps the password (only the sign-up's
caller holds its id, answered in the 202), and so does a change; every other success on a user whose email was not
verified deletes the earlier password and revokes every token and key (pre-hijack). ONE rule deletes the user's open
challenges: on a reset, a pre-hijack clear, a change success and a password change (`dropOpen`). A verify or a reset
answers a new session. A password CHANGE (`POST /password`) is Tokens' credential cut (`change`):
every family of the user but the caller's, keys and the applications' tokens included, is revoked. `POST /password`
and `POST /email` need the current password OR a fresh `auth_time` (10 min); a login stamps `auth_time` with its
instant; a key's Principal has no `auth_time`. A password login needs a verified email unless `AllowUnverifiedLogin` (`Cfg.allowUnverified`, default off). Sign-up, OTP start, a failed login
and `POST /email` answer the same whether or not the address exists. The mail is sent by a goroutine after commit.

Model. It is built ON Tokens: the store `S` holds a Tokens store `tok`, changed only by Tokens' `step` (a login, a
reset, a change, a refresh, a revoke, a mint), so every law of Tokens applies to `S.tok` (`tokR_runM`). The challenge
row is Tokens' `Otp` (its `Purpose` gained `change`) and the guess is Tokens' `guess` (the field `G` of `Cfg`, so the
controls can weaken it), with the row's `user_id`, `signup` flag and opening family beside it (`Chal`); `judgeable`
is the extra WHERE of a change. The digests are the values. Users carry their email, the verified flag and the
password with a ghost SERIAL: the number of the write that set it (`S.serial`), which names "a password set before".
The `auth_time` of a session is the time of the login that created its family (`S.auth`, written by `issue` only): a
refresh rotates within the family (Tokens' `rotate`), so a refresh copies it; a key's is none (`authAt`). What a
success does is in one place (`onWin`; `winUser`, `onWin_users`, `onWin_chals`, `onWin_tok`). Throttle's `judge`
abstracts the same row (its `otp_guesses_bounded_by_sends` and `later_send_keeps_earlier_code` are not restated).
`stepM` is one request, `runM` a sequence; an answer is a status, a body and the classes of the database statements
the branch runs (`Ans`). Every weakening of a control is a field of `Cfg` that changes the real step; the design is
the defaults.

Laws.
* `otp_one_success`: for one challenge, under any schedule of guess statements (the serial order of the committed
  ones; an aborted statement is dropped) on a table of any other challenges, the answers of that row are exactly the
  ones Tokens' `guesses` gives (`answers_local`): at most ONE success, at most 3 judged guesses. Controls:
  `no_cap_judges_four`, `no_used_check_wins_twice`, Tokens' `otp_stale_read_judges_more`.
* `otp_bound`: a code request that succeeds found a judgeable row with exactly this challenge, email, purpose and
  code, unused and `now < expires_at`, of a known user, and acts on THAT user (`onWin`); `otp_purpose_bound`: a request
  that writes a password had a reset row; `change_swaps_bound_user`: a change gives the row's user the row's address,
  verified, changes no other user and no token; `judge_needs_id`: a statement completes only the challenge whose id
  it names; `change_needs_live_family` and `dead_family_stays_dead`: a change completes only while the family that
  opened it is live, and a revoked family stays dead. Controls: `unbound_purpose_resets`, `verify_code_used_as_change`,
  `change_code_by_other_user`, `unbound_email_takes_over` (GHSA-2f9c-7xj7-gh55), `no_expiry_check_late_verify`,
  `no_id_completes_signup_challenge`.
* `reset_leaves_no_old_credential`: after a reset, no token or key of the user from before verifies, after any later
  requests (Tokens' `reset_revokes_all`); every challenge of the user left is used, so never judged
  (`used_never_judged`); the email is verified; the answered access token verifies (`login_verifies`). Controls:
  `reset_keeping_challenges`, `reset_not_verifying_loses_password`.
* `prehijack_cleared`, for `AllowUnverifiedLogin` on and off: if the user's email was NOT verified when a code other
  than a change succeeded on a challenge other than the sign-up's own verify challenge, then no open challenge of the
  user is left, and after any later requests every stored password of the user was written at or after that success
  (`login_needs_stored`) and no older token or key verifies. `password_change_drops_open`: a password change deletes
  its user's open challenges. Controls: (i) `prehijack_without_clear`; (ii) `clearing_signup_strands_signer`
  (liveness); (iii) `victim_cannot_complete_signup_challenge`; `signup_verify_clears_own`,
  `prehijack_by_verify_without_clear`, `start_flagging_keeps_attacker`, `clearing_on_change_logs_out` (liveness),
  `verified_verify_keeps_password` (liveness); the auditor's A, B, F: `clear_keeping_change_challenge`,
  `password_change_keeping_change_challenge`, `change_keeping_old_challenges` (each of the two guards, the deletion
  and the family, refuses alone).
* `same_answer_whether_or_not_exists`: the answers the request steps compute: a sign-up and an OTP start answer the
  same on ANY two stores, two failed logins answer the same, and `POST /email` answers the same for every target
  address. Not a constant: `existence_changes_store`, `login_reads_password`. Controls (each a flag of the real step):
  `conflict_answer_leaks`, `user_id_answer_leaks`, `no_dummy_hash_leaks`, `email_taken_answer_leaks`.
* `fresh_or_current`, `fresh_or_current_email`, `key_never_fresh`, `refresh_keeps_auth_time`, `stale_stays_stale`,
  `login_stamps_auth_time`. Controls: `refresh_resetting_auth_time`, `stale_stamp_refuses_fresh_login`.
* `signup_taken_binds_no_user` (control `signup_taken_binding`); `emails_unique` (addresses and ids unique in every
  reachable store; control `no_conflict_shares_address`); `signup_flag_only_new_user` (control
  `start_flagging_keeps_attacker`).
* `mail_after_commit` (a separate model of transactions and the goroutine), `crash_keeps_store`, `crash_loses_one`.
  Control: `mail_in_tx_sends_rolled_back`.
* `rc_send_survives_change` (control): the send at READ COMMITTED racing a change of address leaves an
  open challenge of the user for the old address; both serial orders leave none. The send stays SERIALIZABLE.

What the Go must satisfy (each a hypothesis or a statement of the model, and a test):
- [ ] the guess is the one statement above, with every conjunct of the WHERE (`guess`, `judgeable`); a purpose
  outside {verify, reset, change} is refused; `id_digest` is the primary key (a reused id is rejected at insert);
- [ ] a success acts on the row's `user_id`, never on a user from the request's email or from the presenting caller;
- [ ] the verify, the clear, the reset, the change and the guess run in ONE SERIALIZABLE transaction (the `verified`
  read included: two concurrent successes on one user are then serial); so does the SEND of a code (`otpSQL`): at READ COMMITTED a send that read the user before a change, reset or clear committed inserts a challenge
  bound to that user after its `dropOpen` (`rc_send_survives_change`). Test: a send for the old address held between
  its read of the user and its insert while the change of address commits: after both, no open challenge of the user
  for the old address (one of the two retried on 40001);
- [ ] a reset writes the hash and `email_verified_at` and revokes every family and key of the user;
- [ ] only the sign-up that writes the new user and its password inserts its verify challenge with `signup = true`;
- [ ] a success on a user with `email_verified_at IS NULL`, other than a change or a verify of a `signup` challenge,
  deletes `identity.password` and revokes every family and key, the new session issued after the revoke;
- [ ] a reset, that clear, a change success and a password change DELETE the user's challenges with `used_at IS NULL`;
- [ ] a change challenge stores the caller's session family and is judgeable only while a row of that family is not
  revoked; a change success answers 204 with no session; a taken address at success answers 409, the code spent;
- [ ] `POST /email` answers 202 for a taken address as for a free one, the row bound to no user and no mail sent;
- [ ] `POST /password` and `POST /email` commit only with the current password or `now() - auth_time <= 10 min`; a
  login writes `auth_time = now()`; a key's Principal has no `auth_time`; a refresh copies `auth_time`, never `now()`;
- [ ] a password login refuses an unverified email unless `AllowUnverifiedLogin`;
- [ ] sign-up and OTP start answer `202 {challenge, expires_in}` built from the request only and run the same
  statements whether or not the email exists (an `INSERT … ON CONFLICT DO NOTHING` of the user and the password, then
  the challenge row); a failed login answers one 401 and verifies a dummy hash for an unknown email or no password;
- [ ] the mail is handed to the `Sender` by a goroutine started after COMMIT returned (`exec false`); a challenge row
  is written by the transaction that mails it (`hw`); the verify mail says "if this was not you, ignore it".

Not modelled: the throttle and the send limits (Throttle.lean); timing beyond statement classes; the notice to the old
address of a change; `email_key` folding; argon2; SHA-256 of the challenge; the randomness (a reuse of a deleted
challenge id is excluded only by 256 bits); the SERIALIZABLE retry (`runM` is the serial order of committed requests);
a crash inside a transaction (it aborts: nothing changes).
-/

namespace Z0laws.Otp

open Z0laws.Tokens

abbrev Email := List Char
abbrev Pw := List Char

/-- A user: id, email, verified flag, the password with the serial of the write that set it (a ghost). -/
structure User where
  id : Uuid
  email : Email
  verified : Bool
  pw : Option (Pw × Nat)
  deriving DecidableEq

/-- A challenge: Tokens' OTP row, its `user_id` (none for an unknown or a taken address), whether it is the challenge
created with the new user and its password by a sign-up (`signup`), and, for a change, the session family that opened
it (`fam`). -/
structure Chal where
  row : Tokens.Otp
  user : Option Uuid
  signup : Bool
  fam : Option Family
  deriving DecidableEq

/-- The classes of the database statements of a request. -/
inductive Stmt
  | selUser | insUser | insPw | insOtp | insAttempt | cntAttempt | hash
  deriving DecidableEq, Repr

/-- An answer: status, body, the statement classes run. -/
structure Ans where
  status : Nat
  body : List (List Char)
  stmts : List Stmt
  deriving DecidableEq, Repr

/-- The store: Tokens' store, the users, the challenges, the `auth_time` of each session family (the latest login
first), the next password serial. -/
structure S where
  tok : St
  users : List User
  chals : List Chal
  auth : List (Family × Time)
  serial : Nat
  deriving DecidableEq

/-- A judgement of a guess on one row (Tokens' `guess` in the design). -/
abbrev Judge := Tokens.Otp → Time → List Char → List Char → List Char → Purpose → Tokens.Otp × Option Bool

/-- The module's settings: `allowUnverified` is the module's `AllowUnverifiedLogin` (default off: a password login
needs a verified email). The other fields are the weakenings the controls use (the design: the defaults). -/
structure Cfg where
  c : Conf
  H : Token → Digest
  ttl : Time
  fresh : Time
  allowUnverified : Bool := false
  G : Judge := guess
  clearOthers : Bool := true
  clearSignup : Bool := false
  clearChange : Bool := false
  keepVerify : Bool := false
  byEmail : Bool := false
  byCaller : Bool := false
  refreshAuth : Bool := false
  keepChals : Bool := false
  famCheck : Bool := true
  resetVerifies : Bool := true
  unique : Bool := true
  bindTaken : Bool := false
  stampZero : Bool := false
  conflict409 : Bool := false
  idInBody : Bool := false
  noDummy : Bool := false
  email403 : Bool := false
  startFlags : Bool := false

def userOf (s : S) (u : Uuid) : Option User := s.users.find? fun x => decide (x.id = u)
def userByEmail (s : S) (e : Email) : Option User := s.users.find? fun x => decide (x.email = e)
def byActor (s : S) (a : Actor) : Option User := s.users.find? fun x => decide (userActor x.id = a)

def setUser (s : S) (u : Uuid) (f : User → User) : S :=
  { s with users := s.users.map fun x => if x.id = u then f x else x }

def authOf (A : List (Family × Time)) (f : Family) : Option Time := (A.find? fun p => decide (p.1 = f)).map (·.2)

/-- The `auth_time` of a verified token's row: none for a key, else its family's. -/
def authAt (s : S) (m : Row) : Option Time := if m.kind = .key then none else authOf s.auth m.family

def isFresh (k : Cfg) (s : S) (t : Time) (m : Row) : Bool :=
  match authAt s m with
  | some a => decide (t ≤ a + k.fresh)
  | none => false

def curOk (x : User) (cur : Option Pw) : Bool :=
  match cur, x.pw with
  | some p, some (q, _) => decide (p = q)
  | _, _ => false

/-- `POST /password` and `POST /email`: the current password or a fresh `auth_time`. -/
def gate (k : Cfg) (s : S) (t : Time) (m : Row) (x : User) (cur : Option Pw) : Bool := curOk x cur || isFresh k s t m

/-- A new session for `u` (Tokens' login), its family stamped with `auth_time = t`, the login's instant. -/
def issue (k : Cfg) (s : S) (t : Time) (u : Uuid) (ba br : Token) : S :=
  let r := step k.c k.H s.tok t (.login u (k.c.grant (userActor u)) k.c.auds ba br)
  { s with tok := r.1, auth := if r.2 then (s.tok.nextFam, if k.stampZero then 0 else t) :: s.auth else s.auth }

/-- Revoke every family and key of `u` (Tokens' reset event). -/
def revokeAll (k : Cfg) (s : S) (t : Time) (u : Uuid) : S := { s with tok := (step k.c k.H s.tok t (.reset u)).1 }

def newChal (k : Cfg) (t : Time) (cid code : List Char) (e : Email) (p : Purpose) (u : Option Uuid) (sg : Bool)
    (f : Option Family) : Chal :=
  ⟨⟨cid, code, e, p, 0, t + k.ttl, none⟩, u, sg, f⟩

/-- A family is live while one of its rows is not revoked. -/
def famLive (st : St) (f : Family) : Bool := st.rows.any fun z => decide (z.family = f) && z.revoked.isNone

/-- A change challenge is judgeable only if it is bound to a user and the family that opened it is live; any other
challenge is judgeable. -/
def judgeable (k : Cfg) (s : S) (c : Chal) : Bool :=
  if c.row.purpose = .change then c.user.isSome && (!k.famCheck || c.fam.any (famLive s.tok)) else true

/-- The one guess statement on the whole table: every judgeable row is judged by its WHERE; the row that won. -/
def judgeAll (G : Judge) (live : Chal → Bool) (cs : List Chal) (t : Time) (cid code : List Char) (e : Email)
    (p : Purpose) : List Chal × Option Chal :=
  (cs.map fun c => if live c then { c with row := (G c.row t cid code e p).1 } else c,
    cs.find? fun c => live c && decide ((G c.row t cid code e p).2 = some true))

/-- Delete the open challenges of `u` (the one rule of the pre-hijack clear, a reset, a change and a password
change). -/
def dropOpen (k : Cfg) (u : Uuid) (cs : List Chal) : List Chal :=
  if k.keepChals then cs else cs.filter fun c => !(decide (c.user = some u) && c.row.used.isNone)

/-- Clear on a success: the email of `u` was not verified, the success is not a change (its actor is logged in and
proves the NEW address; `clearChange`, a control), and the challenge is not the sign-up's own verify challenge
(`clearOthers`), or it is (`clearSignup`, a control). `keepVerify` (a control) keeps on every verify. -/
def clears (k : Cfg) (s : S) (u : Uuid) (p : Purpose) (sg : Bool) : Prop :=
  (userOf s u).any (·.verified) = false ∧ (p ≠ .change ∨ k.clearChange = true) ∧
    (if decide (p = .verify) && (sg || k.keepVerify) then k.clearSignup else k.clearOthers) = true

instance (k : Cfg) (s : S) (u : Uuid) (p : Purpose) (sg : Bool) : Decidable (clears k s u p sg) := by
  unfold clears; infer_instance

/-- The address a success proves: the challenge's email for a change, the stored one otherwise; verified. -/
def proves (p : Purpose) (e : Email) (x : User) : User :=
  { x with verified := true, email := if p = .change then e else x.email }

/-- A success of a challenge of email `e` and sign-up flag `sg` on user `u`, in the guess's transaction: a reset (new
password, verified, every token and key revoked); otherwise the address is proved (a change swaps it to `e`) and,
when `clears`, every token and key is revoked and the password deleted. A reset, a clear and a change delete the
user's open challenges. A verify or a reset answers a new session; a change does not (the caller is logged in). -/
def onWin (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw) (ba br : Token) : S :=
  let s2 := if p = .reset ∨ clears k s u p sg then revokeAll k s t u else s
  let s3 :=
    if p = .reset then
      { setUser s2 u (fun x => { x with pw := some (np, s2.serial), verified := k.resetVerifies || x.verified }) with
        serial := s2.serial + 1 }
    else if clears k s u p sg then setUser s2 u fun x => { proves p e x with pw := none }
    else setUser s2 u (proves p e)
  let s4 := if p = .reset ∨ clears k s u p sg ∨ p = .change then { s3 with chals := dropOpen k u s3.chals } else s3
  if p = .change then s4 else issue k s4 t u ba br

def signupStmts : List Stmt := [.selUser, .insUser, .insPw, .insOtp]
def startStmts : List Stmt := [.selUser, .insOtp]
def loginStmts : List Stmt := [.selUser, .insAttempt, .cntAttempt, .hash]
def accepted (cid : List Char) (n : List Stmt) : Ans := ⟨202, [cid], n⟩
def badLogin : Ans := ⟨401, [['c', 'r']], loginStmts⟩
def badCode : Ans := ⟨401, [['c', 'o']], []⟩
def refused : Ans := ⟨403, [], []⟩

/-- Pass-through requests of Tokens. -/
inductive Pass
  | refresh (tok ba br : Token)
  | revoke (tok : Token)
  | mint (tok : Token) (q : MintReq)

/-- The requests: sign-up, OTP start, OTP verify (`np` the new password of a reset), password login, password change,
email change, a Tokens request. Random inputs (uid, challenge, code, token bodies) are arguments. -/
inductive Ev
  | signup (e : Email) (p : Pw) (uid : Uuid) (cid code : List Char)
  | start (e : Email) (p : Purpose) (cid code : List Char)
  | code (cid code : List Char) (e : Email) (p : Purpose) (np : Option Pw) (ba br : Token) (caller : Option Token)
  | login (e : Email) (p : Pw) (ba br : Token)
  | password (tok : Token) (cur : Option Pw) (np : Pw)
  | email (tok : Token) (cur : Option Pw) (ne : Email) (cid code : List Char)
  | pass (q : Pass)

/-- `POST /signup`. Each branch runs the statements it lists: an `INSERT … ON CONFLICT DO NOTHING` of the user and
of the password, then the challenge, on a taken address too (their rows are not written). The challenge of a taken
address is bound to no user. -/
def doSignup (k : Cfg) (s : S) (t : Time) (e : Email) (p : Pw) (uid : Uuid) (cid code : List Char) : S × Ans :=
  match userByEmail s e with
  | some x =>
    ({ s with chals := s.chals ++ [newChal k t cid code e .verify (if k.bindTaken then some x.id else none) false none] },
      if k.conflict409 then ⟨409, [], signupStmts⟩ else accepted cid signupStmts)
  | none =>
    if (userOf s uid).isSome then (s, accepted cid signupStmts)
    else ({ s with users := s.users ++ [⟨uid, e, false, some (p, s.serial)⟩], serial := s.serial + 1,
                   chals := s.chals ++ [newChal k t cid code e .verify (some uid) true none] }, accepted cid signupStmts)

/-- `POST /otp` (verify or reset): a challenge bound to the address's user, if any. -/
def doStart (k : Cfg) (s : S) (t : Time) (e : Email) (p : Purpose) (cid code : List Char) : S × Ans :=
  if p = .verify ∨ p = .reset then
    ({ s with chals := s.chals ++ [newChal k t cid code e p ((userByEmail s e).map (·.id)) k.startFlags none] },
      ⟨202, cid :: (if k.idInBody then ((userByEmail s e).map fun x => userActor x.id).toList else []), startStmts⟩)
  else (s, ⟨400, [], []⟩)

/-- The caller's user, from a bearer token (the control `byCaller` acts on it when there is one). -/
def callerOf (k : Cfg) (s : S) (t : Time) (caller : Option Token) : Option Uuid :=
  match caller with
  | some tok => match verify k.H s.tok t tok k.c.api with
    | some m => (byActor s m.actor).map (·.id)
    | none => none
  | none => none

/-- `POST /otp/verify`. A change whose address was taken meanwhile answers 409, after the code proved the mailbox. -/
def doCode (k : Cfg) (s : S) (t : Time) (cid code : List Char) (e : Email) (p : Purpose) (np : Option Pw)
    (ba br : Token) (caller : Option Token) : S × Ans :=
  if p = .login ∨ (p = .reset ∧ np.isNone = true) then (s, ⟨400, [], []⟩) else
  let j := judgeAll k.G (judgeable k s) s.chals t cid code e p
  let s1 := { s with chals := j.1 }
  match j.2 with
  | none => (s1, badCode)
  | some c =>
    match (if k.byEmail then (userByEmail s e).map (·.id) else if k.byCaller then (callerOf k s t caller).or c.user else c.user) with
    | none => (s1, badCode)
    | some u =>
      if p = .change ∧ (userByEmail s e).isSome = true ∧ k.unique = true then (s1, ⟨409, [], []⟩)
      else (onWin k s1 t u p e c.signup (np.getD []) ba br, if p = .change then ⟨204, [], []⟩ else ⟨200, [], []⟩)

/-- `POST /login`: the stored password, and a verified email unless `AllowUnverifiedLogin`. -/
def doLogin (k : Cfg) (s : S) (t : Time) (e : Email) (p : Pw) (ba br : Token) : S × Ans :=
  match userByEmail s e with
  | some x =>
    match x.pw with
    | some (q, _) =>
      if q = p ∧ (x.verified || k.allowUnverified) = true then (issue k s t x.id ba br, ⟨200, [], loginStmts⟩)
      else (s, badLogin)
    | none => (s, badLogin)
  | none => (s, if k.noDummy then ⟨401, [['c', 'r']], [.selUser, .insAttempt, .cntAttempt]⟩ else badLogin)

/-- `POST /password`: behind the gate; revokes the other sessions (Tokens' change) and deletes the open challenges. -/
def doPassword (k : Cfg) (s : S) (t : Time) (tok : Token) (cur : Option Pw) (np : Pw) : S × Ans :=
  match verify k.H s.tok t tok k.c.api with
  | none => (s, refused)
  | some m =>
    match byActor s m.actor with
    | none => (s, refused)
    | some x =>
      if gate k s t m x cur = true then
        let r := step k.c k.H s.tok t (.change tok)
        if r.2 = true then
          ({ setUser s x.id (fun y => { y with pw := some (np, s.serial) }) with
              tok := r.1, serial := s.serial + 1, chals := dropOpen k x.id s.chals }, ⟨204, [], []⟩)
        else (s, refused)
      else (s, refused)

/-- `POST /email`: behind the gate, a change challenge for the new address, opened by the caller's family; bound to
the caller's user if the address is free, a dead row (no user, no mail) if it is taken; the same 202 either way. -/
def doEmail (k : Cfg) (s : S) (t : Time) (tok : Token) (cur : Option Pw) (ne : Email) (cid code : List Char) :
    S × Ans :=
  match verify k.H s.tok t tok k.c.api with
  | none => (s, refused)
  | some m =>
    match byActor s m.actor with
    | none => (s, refused)
    | some x =>
      if gate k s t m x cur = true then
        if k.email403 = true ∧ (userByEmail s ne).isSome = true then (s, refused)
        else ({ s with chals := s.chals ++ [newChal k t cid code ne .change
            (if (userByEmail s ne).isNone then some x.id else none) false (some m.family)] }, accepted cid [])
      else (s, refused)

def doPass (k : Cfg) (s : S) (t : Time) : Pass → S × Ans
  | .refresh tok ba br =>
    let r := step k.c k.H s.tok t (.refresh tok ba br)
    let A := if k.refreshAuth && r.2 then
        match lookup s.tok (k.H tok) with
        | some z => (z.family, t) :: s.auth
        | none => s.auth
      else s.auth
    ({ s with tok := r.1, auth := A }, ⟨if r.2 then 200 else 400, [], []⟩)
  | .revoke tok => ({ s with tok := (step k.c k.H s.tok t (.revoke tok)).1 }, ⟨200, [], []⟩)
  | .mint tok q =>
    let r := step k.c k.H s.tok t (.mint tok q)
    ({ s with tok := r.1 }, ⟨if r.2 then 201 else 403, [], []⟩)

/-- One request at time `t`: the new store and the answer. -/
def stepM (k : Cfg) (s : S) (t : Time) : Ev → S × Ans
  | .signup e p uid cid code => doSignup k s t e p uid cid code
  | .start e p cid code => doStart k s t e p cid code
  | .code cid code e p np ba br caller => doCode k s t cid code e p np ba br caller
  | .login e p ba br => doLogin k s t e p ba br
  | .password tok cur np => doPassword k s t tok cur np
  | .email tok cur ne cid code => doEmail k s t tok cur ne cid code
  | .pass q => doPass k s t q

def runM (k : Cfg) : S → List (Time × Ev) → S
  | s, [] => s
  | s, (t, e) :: es => runM k (stepM k s t e).1 es

/-- The answers of a sequence of requests. -/
def outs (k : Cfg) : S → List (Time × Ev) → List Ans
  | _, [] => []
  | s, (t, e) :: es => (stepM k s t e).2 :: outs k (stepM k s t e).1 es

def s0 : S := ⟨st0, [], [], [], 0⟩

/-! ## The Tokens store moves by Tokens' steps only -/

theorem trun_append (c : Conf) (H : Token → Digest) :
    ∀ (s : St) (a b : List (Time × Event)), run c H s (a ++ b) = run c H (run c H s a) b
  | _, [], _ => rfl
  | s, (t, e) :: a, b => trun_append c H (step c H s t e).1 a b

/-- `s'.tok` is reached from `s.tok` by Tokens' events. -/
def TokR (k : Cfg) (s s' : S) : Prop := ∃ es, s'.tok = run k.c k.H s.tok es

theorem TokR.of_eq {k : Cfg} {s s' : S} (h : s'.tok = s.tok) : TokR k s s' := ⟨[], h⟩

theorem TokR.trans {k : Cfg} {a b c : S} (h1 : TokR k a b) (h2 : TokR k b c) : TokR k a c := by
  obtain ⟨e1, h1⟩ := h1; obtain ⟨e2, h2⟩ := h2
  exact ⟨e1 ++ e2, by rw [h2, h1, trun_append]⟩

theorem TokR.congr {k : Cfg} {a b c : S} (h : TokR k a b) (e : c.tok = b.tok) : TokR k a c := by
  obtain ⟨es, h⟩ := h; exact ⟨es, e.trans h⟩

theorem tokR_issue (k : Cfg) (s : S) (t : Time) (u : Uuid) (ba br : Token) : TokR k s (issue k s t u ba br) :=
  ⟨[(t, .login u (k.c.grant (userActor u)) k.c.auds ba br)], rfl⟩

theorem tokR_revokeAll (k : Cfg) (s : S) (t : Time) (u : Uuid) : TokR k s (revokeAll k s t u) := ⟨[(t, .reset u)], rfl⟩

theorem tokR_onWin (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) : TokR k s (onWin k s t u p e sg np ba br) := by
  unfold onWin
  have h2 : TokR k s (if p = .reset ∨ clears k s u p sg then revokeAll k s t u else s) := by
    split
    · exact tokR_revokeAll k s t u
    · exact TokR.of_eq rfl
  dsimp only
  generalize (if p = .reset ∨ clears k s u p sg then revokeAll k s t u else s) = s2 at h2 ⊢
  split_ifs <;> first
    | (refine TokR.trans ?_ (tokR_issue k _ t u ba br); exact TokR.congr h2 rfl)
    | exact TokR.congr h2 rfl

theorem tokR_step (k : Cfg) (s : S) (t : Time) (e : Ev) : TokR k s (stepM k s t e).1 := by
  cases e with
  | signup e p uid cid code =>
    simp only [stepM, doSignup]; split
    · exact TokR.of_eq rfl
    · split <;> exact TokR.of_eq rfl
  | start e p cid code => simp only [stepM, doStart]; split <;> exact TokR.of_eq rfl
  | code cid code e p np ba br cl =>
    simp only [stepM, doCode]; split
    · exact TokR.of_eq rfl
    · split
      · exact TokR.of_eq rfl
      · split
        · exact TokR.of_eq rfl
        · split
          · exact TokR.of_eq rfl
          · refine TokR.trans ?_ (tokR_onWin _ _ _ _ _ _ _ _ _ _)
            exact TokR.of_eq rfl
  | login e p ba br =>
    simp only [stepM, doLogin]; split
    · split
      · split
        · exact tokR_issue k s t _ ba br
        · exact TokR.of_eq rfl
      · exact TokR.of_eq rfl
    · exact TokR.of_eq rfl
  | password tok cur np =>
    simp only [stepM, doPassword]; split
    · exact TokR.of_eq rfl
    · split
      · exact TokR.of_eq rfl
      · split
        · split
          · exact ⟨[(t, .change tok)], rfl⟩
          · exact TokR.of_eq rfl
        · exact TokR.of_eq rfl
  | email tok cur ne cid code =>
    simp only [stepM, doEmail]
    repeat' split
    all_goals exact TokR.of_eq rfl
  | pass q =>
    cases q with
    | refresh tok ba br => exact ⟨[(t, .refresh tok ba br)], rfl⟩
    | revoke tok => exact ⟨[(t, .revoke tok)], rfl⟩
    | mint tok q => exact ⟨[(t, .mint tok q)], rfl⟩

/-- Every Tokens law applies to the module's store: after any requests, `tok` is Tokens' `run` of some events. -/
theorem tokR_runM (k : Cfg) : ∀ (s : S) (evs : List (Time × Ev)), TokR k s (runM k s evs)
  | _, [] => TokR.of_eq rfl
  | s, (t, e) :: evs => TokR.trans (tokR_step k s t e) (tokR_runM k _ evs)

/-- The module's reachable stores satisfy Tokens' invariant. -/
theorem inv_runM (k : Cfg) (evs : List (Time × Ev)) : Inv k.c k.H (runM k s0 evs).tok := by
  obtain ⟨es, h⟩ := tokR_runM k s0 evs
  rw [h]; exact inv_reachable k.c k.H es

/-! ## Law 1: one success per challenge, under any schedule -/

/-- The answers row `d` gets from a serial order of guess statements on the whole table. -/
def answersOf (G : Judge) (d : Digest) : List Chal → List Guess → List (Option Bool)
  | _, [] => []
  | cs, (t, i, k, e, p) :: gs =>
    ((cs.find? fun x => decide (x.row.id = d)).bind fun x => (G x.row t i k e p).2) ::
      answersOf G d (judgeAll G (fun _ => true) cs t i k e p).1 gs

/-- A schedule: guesses in the order their statements committed or aborted, with the outcome. -/
abbrev Sched := List (Guess × Bool)

/-- The committed statements, in order; an aborted statement changes nothing. -/
def committed (sc : Sched) : List Guess := sc.filterMap fun x => if x.2 then some x.1 else none

theorem guess_id (o : Tokens.Otp) (t : Time) (i k e : List Char) (p : Purpose) : (guess o t i k e p).1.id = o.id := by
  unfold guess; split
  · split <;> rfl
  · rfl

theorem find_id : ∀ {cs : List Chal} {c : Chal}, (cs.map (·.row.id)).Nodup → c ∈ cs →
    cs.find? (fun x => decide (x.row.id = c.row.id)) = some c
  | [], _, _, h => by cases h
  | x :: cs, c, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : x.row.id ≠ c.row.id := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      simp [hne, find_id hn.2 h]

/-- Locality: a guess statement changes every other row by nothing, so row `c` answers what Tokens' `guesses` of its
own row answers, whatever other rows the table holds. -/
theorem answers_local : ∀ (gs : List Guess) (cs : List Chal) (c : Chal), (cs.map (·.row.id)).Nodup → c ∈ cs →
    answersOf guess c.row.id cs gs = guesses c.row gs
  | [], _, _, _, _ => rfl
  | (t, i, k, e, p) :: gs, cs, c, hn, hc => by
    simp only [answersOf, guesses, find_id hn hc, Option.bind_some]
    congr 1
    have hn' : ((judgeAll guess (fun _ => true) cs t i k e p).1.map (·.row.id)).Nodup := by
      simp only [judgeAll, List.map_map]
      convert hn using 2
      funext x; simp [guess_id]
    have hc' : { c with row := (guess c.row t i k e p).1 } ∈ (judgeAll guess (fun _ => true) cs t i k e p).1 :=
      List.mem_map.2 ⟨c, hc, by simp⟩
    have := answers_local gs _ _ hn' hc'
    simp only [guess_id] at this
    exact this

/-- **Law 1, one success per challenge.** On a table of challenges with distinct ids, a fresh challenge `c`, under ANY
schedule of guess statements on any challenges (the committed ones in their serial order; the aborted dropped), gets
at most one success and at most 3 judged guesses. -/
theorem otp_one_success (cs : List Chal) (hn : (cs.map (·.row.id)).Nodup) (c : Chal) (hc : c ∈ cs)
    (h0 : c.row.attempts = 0) (hu : c.row.used = none) (sc : Sched) :
    wins (answersOf guess c.row.id cs (committed sc)) ≤ 1 ∧ judged (answersOf guess c.row.id cs (committed sc)) ≤ 3 := by
  rw [answers_local _ cs c hn hc]
  exact otp_single_use c.row h0 hu _

/-- A guess with no `attempts < 3`. -/
def guessNoCap (o : Tokens.Otp) (t : Time) (id code email : List Char) (p : Purpose) : Tokens.Otp × Option Bool :=
  if o.id = id ∧ o.email = email ∧ o.purpose = p ∧ o.used = none ∧ t < o.expires then
    if o.code = code then ({ o with attempts := o.attempts + 1, used := some t }, some true)
    else ({ o with attempts := o.attempts + 1 }, some false)
  else (o, none)

/-- A guess with no `used_at IS NULL`. -/
def guessNoUsed (o : Tokens.Otp) (t : Time) (id code email : List Char) (p : Purpose) : Tokens.Otp × Option Bool :=
  guess { o with used := none } t id code email p

def ch0 : Chal := ⟨o0, some alice, false, none⟩
def ch1 : Chal := ⟨⟨['d'], ['j'], ['b', '@'], .login, 0, 600, none⟩, some bob, false, none⟩

/-- Control: without `attempts < 3`, four wrong guesses are judged on one challenge; the design judges three. -/
theorem no_cap_judges_four :
    let g : Guess := (1, ['c'], ['x'], ['a', '@'], .reset)
    judged (answersOf guessNoCap ['c'] [ch0, ch1] [g, g, g, g]) = 4 ∧
      judged (answersOf guess ['c'] [ch0, ch1] [g, g, g, g]) = 3 := by decide

/-- Control: without `used_at IS NULL`, the right code wins twice; the design wins once. -/
theorem no_used_check_wins_twice :
    let g : Guess := (1, ['c'], ['k'], ['a', '@'], .reset)
    wins (answersOf guessNoUsed ['c'] [ch0, ch1] [g, g]) = 2 ∧ wins (answersOf guess ['c'] [ch0, ch1] [g, g]) = 1 := by
  decide

/-- Witness: a schedule with an aborted right guess, statements on another challenge between, and the winning one. -/
theorem schedule_witness :
    let sc : Sched := [((1, ['c'], ['k'], ['a', '@'], .reset), false), ((1, ['d'], ['j'], ['b', '@'], .login), true),
      ((2, ['c'], ['x'], ['a', '@'], .reset), true), ((3, ['c'], ['k'], ['a', '@'], .reset), true)]
    answersOf guess ['c'] [ch0, ch1] (committed sc) = [none, some false, some true] := by decide

/-! ## Law 2: a success is bound to its challenge, email, purpose, expiry and user -/

theorem find_win {G : Judge} {live : Chal → Bool} {cs : List Chal} {t : Time} {cid code : List Char} {e : Email}
    {p : Purpose} {c : Chal} (h : (judgeAll G live cs t cid code e p).2 = some c) :
    c ∈ cs ∧ live c = true ∧ (G c.row t cid code e p).2 = some true := by
  simp only [judgeAll] at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2⟩

/-- A code request succeeded: 200 (a verify or a reset, with a session) or 204 (a change). -/
def Won (a : Ans) : Prop := a.status = 200 ∨ a.status = 204

/-- **Law 2, a success is bound.** In the design, a code request that succeeds found a JUDGEABLE row with exactly
this challenge, email, purpose (verify, reset or change: `login` is refused) and code, unused and before its expiry, of
a known user `u`, and the request's effect is the success on THAT user (`onWin`), whoever presents it. -/
theorem otp_bound {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false) (hbc : k.byCaller = false) {s : S}
    {t : Time} {cid code : List Char} {e : Email} {p : Purpose} {np : Option Pw} {ba br : Token} {cl : Option Token}
    (h : Won (stepM k s t (.code cid code e p np ba br cl)).2) :
    ∃ c ∈ s.chals, ∃ u, c.user = some u ∧ c.row.id = cid ∧ c.row.email = e ∧ c.row.purpose = p ∧ c.row.code = code ∧
      t < c.row.expires ∧ c.row.used = none ∧ ¬ (p = .login ∨ (p = .reset ∧ np.isNone = true)) ∧
      judgeable k s c = true ∧
      (stepM k s t (.code cid code e p np ba br cl)).1 =
        onWin k { s with chals := (judgeAll k.G (judgeable k s) s.chals t cid code e p).1 } t u p e c.signup
          (np.getD []) ba br := by
  unfold Won at h
  simp only [stepM, doCode] at h ⊢
  split at h
  · simp at h
  · rename_i hnp
    rw [if_neg hnp]
    split at h
    · simp [badCode] at h
    · rename_i c hc
      simp only [hb, hbc, Bool.false_eq_true, ite_false] at h ⊢
      split at h
      · simp [badCode] at h
      · rename_i u hu
        split at h
        · simp at h
        · rename_i h409
          obtain ⟨hcm, hlive, hg⟩ := find_win hc
          rw [hk] at hg
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := otp_success_bound hg
          refine ⟨c, hcm, u, hu, h1, h2, h3, h4, h5, h6, hnp, hlive, ?_⟩
          simp only [hc, hu, h409, ite_false]

/-- The success on a user writes a password (moves the serial) only for a reset. -/
theorem onWin_serial (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) (hp : p ≠ .reset) : (onWin k s t u p e sg np ba br).serial = s.serial := by
  unfold onWin
  simp only [hp, false_or, if_false]
  split_ifs <;> rfl

/-- **Law 2, purpose: a verify or change code never resets a password.** A code request that writes a password (the
serial moves) had a row of purpose RESET with this challenge, email and code. -/
theorem otp_purpose_bound {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false) (hbc : k.byCaller = false) {s : S}
    {t : Time} {cid code : List Char} {e : Email} {p : Purpose} {np : Option Pw} {ba br : Token} {cl : Option Token}
    (h : (stepM k s t (.code cid code e p np ba br cl)).1.serial ≠ s.serial) :
    ∃ c ∈ s.chals, c.row.purpose = .reset ∧ c.row.id = cid ∧ c.row.email = e ∧ c.row.code = code := by
  have h200 : Won (stepM k s t (.code cid code e p np ba br cl)).2 := by
    by_contra hne
    apply h
    unfold Won at hne
    simp only [stepM, doCode] at hne ⊢
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exfalso; split at hne <;> simp_all <;> split at hne <;> simp_all
  obtain ⟨c, hc, u, -, h1, h2, h3, h4, -, -, -, -, he⟩ := otp_bound hk hb hbc h200
  refine ⟨c, hc, ?_, h1, h2, h4⟩
  rw [h3]
  by_contra hp
  rw [he, onWin_serial k _ t u p _ _ _ ba br hp] at h
  exact h rfl

/-- A guess statement leaves every row of another id unchanged, and its winner has the presented id: a challenge is
completed only by a request that names its id (the 256-bit challenge, answered to the requester only). -/
theorem judge_needs_id (live : Chal → Bool) (cs : List Chal) (t : Time) (cid code : List Char) (e : Email)
    (p : Purpose) :
    (∀ c ∈ cs, c.row.id ≠ cid → (if live c then { c with row := (guess c.row t cid code e p).1 } else c) = c) ∧
    (∀ w, (judgeAll guess live cs t cid code e p).2 = some w → w.row.id = cid) := by
  refine ⟨fun c _ hne => ?_, fun w hw => (otp_success_bound (find_win hw).2.2).1⟩
  have : guess c.row t cid code e p = (c.row, none) := by
    unfold guess; rw [if_neg]; rintro ⟨h, -⟩; exact hne h
  rw [this]; split <;> rfl

/-! ## What a success does, in one place -/

/-- The user function a success on `u` applies. -/
def winUser (k : Cfg) (s : S) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw) (x : User) : User :=
  if p = .reset then { x with pw := some (np, s.serial), verified := k.resetVerifies || x.verified }
  else if clears k s u p sg then { proves p e x with pw := none } else proves p e x

theorem winUser_id (k : Cfg) (s : S) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw) (x : User) :
    (winUser k s u p e sg np x).id = x.id := by
  unfold winUser; split_ifs <;> rfl

theorem onWin_users (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) : (onWin k s t u p e sg np ba br).users = (setUser s u (winUser k s u p e sg np)).users := by
  unfold onWin winUser
  by_cases hc : clears k s u p sg <;> cases p <;> simp [hc, issue, revokeAll, setUser]

theorem onWin_serial' (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) : (onWin k s t u p e sg np ba br).serial = if p = .reset then s.serial + 1 else s.serial := by
  unfold onWin
  by_cases hc : clears k s u p sg <;> cases p <;> simp [hc, issue, revokeAll, setUser]

theorem onWin_chals (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) : (onWin k s t u p e sg np ba br).chals =
      if p = .reset ∨ clears k s u p sg ∨ p = .change then dropOpen k u s.chals else s.chals := by
  unfold onWin
  by_cases hc : clears k s u p sg <;> cases p <;> simp [hc, issue, revokeAll, setUser]

/-- A success that revokes (a reset or a clear) and answers a session: Tokens' reset, then Tokens' login. -/
theorem onWin_tok {k : Cfg} {s : S} {t : Time} {u : Uuid} {p : Purpose} {e : Email} {sg : Bool} {np : Pw}
    {ba br : Token} (hc : p = .reset ∨ clears k s u p sg) (hch : p ≠ .change) :
    (onWin k s t u p e sg np ba br).tok =
      (step k.c k.H (step k.c k.H s.tok t (.reset u)).1 t (.login u (k.c.grant (userActor u)) k.c.auds ba br)).1 := by
  unfold onWin
  by_cases hcl : clears k s u p sg <;> cases p <;> simp_all [issue, revokeAll, setUser]

theorem mem_dropOpen {k : Cfg} (hkc : k.keepChals = false) {u : Uuid} {cs : List Chal} {c : Chal}
    (h : c ∈ dropOpen k u cs) : c ∈ cs ∧ (c.user = some u → c.row.used ≠ none) := by
  simp only [dropOpen, hkc, Bool.false_eq_true, ite_false, List.mem_filter, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  refine ⟨h.1, fun hu hn => ?_⟩
  rcases h.2 with h' | h'
  · exact h' hu
  · simp [hn] at h'

def k0 : Cfg := { c := c0, H := id, ttl := 600, fresh := 600 }

/-- Bob signs up at 0 and proves his address with the verify code `k1` at 1 (password `pb`). -/
def bobSigned : List (Time × Ev) :=
  [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1']), (1, .code ['c', '1'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)]

/-- Control: without the purpose in the WHERE, a verify code (Bob's second sign-up mail, which Bob ignores but an
attacker reading it once could replay) answers a reset: the password is written with a code of purpose verify. The
design refuses. -/
theorem unbound_purpose_resets :
    let kw : Cfg := { k0 with G := guessNoPurpose }
    let s := runM kw s0 [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1'])]
    (stepM kw s 1 (.code ['c', '1'] ['k', '1'] ['b'] .reset (some ['m']) ['v'] ['w'] none)).1.serial = s.serial + 1 ∧
      (stepM k0 s 1 (.code ['c', '1'] ['k', '1'] ['b'] .reset (some ['m']) ['v'] ['w'] none)).2 = badCode := by decide

def mallory : Uuid := ⟨List.replicate 32 3, rfl⟩

/-- Mallory signs up `m` (password `mx`) and proves it at 3; her session's access token is `pre access ++ ['e']`. -/
def malSigned : List (Time × Ev) :=
  [(2, .signup ['m'] ['m', 'x'] mallory ['c', '4'] ['k', '4']),
    (3, .code ['c', '4'] ['k', '4'] ['m'] .verify none ['e'] ['f'] none)]

/-- Control (better-auth GHSA-2f9c-7xj7-gh55): with no email in the WHERE and the user taken from the request's email,
Mallory starts a reset for her own address `m`, gets the code, and sends it with Bob's email: Bob's password is hers
and a session of Bob is issued to her. The design answers `badCode`. -/
theorem unbound_email_takes_over :
    let kw : Cfg := { k0 with G := guessNoEmail, byEmail := true }
    let evs : List (Time × Ev) := bobSigned ++ malSigned ++ [(4, .start ['m'] .reset ['c', '2'] ['k', '2'])]
    let r := stepM kw (runM kw s0 evs) 5 (.code ['c', '2'] ['k', '2'] ['b'] .reset (some ['e', 'v']) ['x'] ['y'] none)
    r.2.status = 200 ∧ (verify id r.1.tok 6 (pre .access ++ ['x']) 7).map (·.actor) = some (userActor bob) ∧
      (stepM k0 (runM k0 s0 evs) 5
        (.code ['c', '2'] ['k', '2'] ['b'] .reset (some ['e', 'v']) ['x'] ['y'] none)).2 = badCode := by
  decide

/-- Control: without the expiry in the WHERE, Bob's verify code succeeds at 700, after its expiry at 600. -/
theorem no_expiry_check_late_verify :
    let kw : Cfg := { k0 with G := guessNoExpiry }
    let s := runM kw s0 [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1'])]
    (stepM kw s 700 (.code ['c', '1'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).2.status = 200 ∧
      (stepM k0 s 700 (.code ['c', '1'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).2 = badCode := by decide

/-- Bob (verified, session `v`) asks at 4 to change his address to `b2`, with his password: a change challenge `c3`
bound to Bob. -/
def bobChanges : List (Time × Ev) :=
  bobSigned ++ malSigned ++ [(4, .email (pre .access ++ ['v']) (some ['p', 'b']) ['b', '2'] ['c', '3'] ['k', '3'])]

/-- Control: a change code presented by another user. Mallory, logged in, presents Bob's change code (leaked to her):
the design swaps BOB's address to `b2`, as Bob asked; with the swap applied to the caller (`byCaller`), Mallory's
account takes Bob's new address, verified. -/
theorem change_code_by_other_user :
    let kw : Cfg := { k0 with byCaller := true }
    let ev : Ev := .code ['c', '3'] ['k', '3'] ['b', '2'] .change none ['g'] ['h'] (some (pre .access ++ ['e']))
    ((userByEmail (stepM k0 (runM k0 s0 bobChanges) 5 ev).1 ['b', '2']).map (·.id) = some bob) ∧
      ((userByEmail (stepM kw (runM kw s0 bobChanges) 5 ev).1 ['b', '2']).map (·.id) = some mallory) := by decide

/-- Bob signs up (verify challenge `c1` unused), logs in by password, and changes his address to `b2` (`c3`). -/
def bobMoves : List (Time × Ev) :=
  [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1']), (0, .login ['b'] ['p', 'b'] ['a'] ['b']),
    (1, .email (pre .access ++ ['a']) (some ['p', 'b']) ['b', '2'] ['c', '3'] ['k', '3']),
    (2, .code ['c', '3'] ['k', '3'] ['b', '2'] .change none ['g'] ['h'] none)]

/-- Control: a verify code used as a change. Without the purpose in the WHERE, Bob's sign-up verify code is judged and
won as a change (the code is spent; here the swap stops at the 409 of Bob's own address, so the harm is only that the
judgement binds no purpose); the design does not judge it (`badCode`), and the code stays good for its verify. -/
theorem verify_code_used_as_change :
    let kw : Cfg := { k0 with G := guessNoPurpose }
    let s := runM k0 s0 [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1'])]
    let ev : Ev := .code ['c', '1'] ['k', '1'] ['b'] .change none ['v'] ['w'] none
    (stepM kw s 1 ev).2.status = 409 ∧ (stepM k0 s 1 ev).2 = badCode ∧
      (stepM k0 (stepM k0 s 1 ev).1 2 (.code ['c', '1'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).2.status = 200 := by
  decide

/-! ## Law 3: a reset leaves no old credential -/

theorem used_never_judged : ∀ (o : Tokens.Otp) (gs : List Guess), o.used ≠ none → judged (guesses o gs) = 0
  | _, [], _ => rfl
  | o, (t, i, k, e, p) :: gs, h => by
    have hg : guess o t i k e p = (o, none) := by
      unfold guess; rw [if_neg]; rintro ⟨-, -, -, hu, -⟩; exact h hu
    simp only [guesses, hg, judged, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact used_never_judged o gs h

theorem has_revokeFams (s : St) (fs : List Family) (t : Time) (d : Digest) : has (revokeFams s fs t) d = has s d := by
  simp only [has, revokeFams, List.any_map]
  congr 1; funext r; simp [(keeps_revokeIn fs t).digest]

/-- A login whose two new digests are fresh issues an access token that verifies until it expires, for every audience
of the server. -/
theorem login_verifies (c : Conf) (H : Token → Digest) (s : St) (t : Time) (u : Uuid) (ba br : Token)
    (hf : fresh2 s (mk H .access ba s.nextFam (userActor u) (c.grant (userActor u)) c.auds (some (t + c.accessTTL)) none)
      (mk H .refresh br s.nextFam (userActor u) (c.grant (userActor u)) c.auds (some (t + c.refreshTTL)) none) = true)
    {t' : Time} (ht : t' < t + c.accessTTL) {a : Aud} (ha : a ∈ c.auds) :
    (verify H (step c H s t (.login u (c.grant (userActor u)) c.auds ba br)).1 t' (pre .access ++ ba) a).isSome = true := by
  have hall1 : (c.grant (userActor u)).all (· ∈ c.grant (userActor u)) = true := by simp
  have hall2 : c.auds.all (· ∈ c.auds) = true := by simp
  simp only [step, stepLogin, hall1, hall2, hf, Bool.and_self, ite_true]
  simp only [fresh2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf
  have hn : ∀ w ∈ s.rows, ¬ (w.digest = H (pre .access ++ ba)) := by
    intro w hw he; have := hf.1.2; simp only [has, List.any_eq_false] at this
    exact this w hw (by simp [mk, he])
  have hnone : s.rows.find? (fun r => decide (r.digest = H (pre .access ++ ba))) = none :=
    List.find?_eq_none.2 fun w hw => by simpa using hn w hw
  simp only [verify, kindOf_pre, lookup, List.find?_append, hnone, Option.none_or, mk, List.find?_cons, decide_true]
  simp [alive, unexpired, ht, ha]

/-- **Law 3, a reset leaves no old credential.** In the design, after a reset request succeeds on user `u`: (1) no
token or key `u` held before verifies, after any later requests, at any time; (2) every challenge of `u` left in the
store is used, so no guess on it is ever judged; (3) `u`'s email is verified; (4) the access token the reset answers
verifies until it expires, if its digests are fresh. -/
theorem reset_leaves_no_old_credential {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false)
    (hbc : k.byCaller = false) (hkc : k.keepChals = false) (hrv : k.resetVerifies = true)
    {s : S} (hs : Inv k.c k.H s.tok) {t : Time} {cid code : List Char} {e : Email} {np : Option Pw} {ba br : Token}
    {cl : Option Token} (h : Won (stepM k s t (.code cid code e .reset np ba br cl)).2) :
    ∃ u, (∃ c ∈ s.chals, c.user = some u ∧ c.row.purpose = .reset) ∧
      (∀ z ∈ s.tok.rows, z.actor = userActor u → ∀ (evs : List (Time × Ev)) (tok : Token), z.digest = k.H tok →
        ∀ t' a, verify k.H (runM k (stepM k s t (.code cid code e .reset np ba br cl)).1 evs).tok t' tok a = none) ∧
      (∀ c ∈ (stepM k s t (.code cid code e .reset np ba br cl)).1.chals, c.user = some u →
        ∀ gs, judged (guesses c.row gs) = 0) ∧
      (∀ y ∈ (stepM k s t (.code cid code e .reset np ba br cl)).1.users, y.id = u → y.verified = true) ∧
      ((∀ z ∈ s.tok.rows, z.digest ≠ k.H (pre .access ++ ba) ∧ z.digest ≠ k.H (pre .refresh ++ br)) →
        k.H (pre .access ++ ba) ≠ k.H (pre .refresh ++ br) →
        ∀ t' < t + k.c.accessTTL, ∀ a ∈ k.c.auds,
          (verify k.H (stepM k s t (.code cid code e .reset np ba br cl)).1.tok t' (pre .access ++ ba) a).isSome = true) := by
  obtain ⟨c, hc, u, hu, h1, h2, h3, h4, h5, h6, hnp, -, he⟩ := otp_bound hk hb hbc h
  have htok := onWin_tok (k := k) (s := { s with chals := (judgeAll k.G (judgeable k s) s.chals t cid code e
    .reset).1 }) (t := t) (u := u) (e := e) (sg := c.signup) (np := np.getD []) (ba := ba) (br := br) (Or.inl rfl)
    (by decide)
  refine ⟨u, ⟨c, hc, hu, h3⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz hza evs tok hzd t' a
    obtain ⟨es, hes⟩ := tokR_runM k (stepM k s t (.code cid code e .reset np ba br cl)).1 evs
    rw [hes, he, htok]
    exact reset_revokes_all hs t u hz hza ((t, .login u (k.c.grant (userActor u)) k.c.auds ba br) :: es) tok hzd t' a
  · intro c' hc' hcu gs
    apply used_never_judged
    rw [he, onWin_chals, if_pos (Or.inl rfl)] at hc'
    exact (mem_dropOpen hkc hc').2 hcu
  · intro y hy hyu
    rw [he, onWin_users] at hy
    simp only [setUser, List.mem_map] at hy
    obtain ⟨x, -, rfl⟩ := hy
    by_cases hxu : x.id = u
    · simp [hxu, winUser, hrv]
    · simp [hxu] at hyu
  · intro hfr hxy t' ht' a ha
    rw [he, htok]
    apply login_verifies _ _ _ _ _ _ _ _ ht' ha
    have e1 : (step k.c k.H s.tok t (.reset u)).1 = revokeFams s.tok (userFams s.tok u) t := rfl
    rw [e1]
    simp only [fresh2, has_revokeFams, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨hxy, ?_⟩, ?_⟩ <;> simp only [has, List.any_eq_false, decide_eq_true_eq, mk] <;> intro w hw
    · exact fun h => (hfr w hw).1 (of_decide_eq_true h)
    · exact fun h => (hfr w hw).2 (of_decide_eq_true h)

/-- Control: a reset that keeps the open challenges. Bob asks two reset codes; the attacker who saw the second mail
logs in with it after Bob's reset by the first; the design answers `badCode`. -/
theorem reset_keeping_challenges :
    let kw : Cfg := { k0 with keepChals := true }
    let evs : List (Time × Ev) := bobSigned ++ [(2, .start ['b'] .reset ['c', '2'] ['k', '2']),
      (3, .start ['b'] .reset ['c', '3'] ['k', '3']), (4, .code ['c', '2'] ['k', '2'] ['b'] .reset (some ['n']) ['x'] ['y'] none)]
    (stepM kw (runM kw s0 evs) 5 (.code ['c', '3'] ['k', '3'] ['b'] .reset (some ['q']) ['z'] ['u'] none)).2.status = 200 ∧
      (stepM k0 (runM k0 s0 evs) 5 (.code ['c', '3'] ['k', '3'] ['b'] .reset (some ['q']) ['z'] ['u'] none)).2 = badCode := by
  decide

/-! ## Law 4: the pre-hijack clear -/

/-- What a step does to stored passwords: the serial never decreases, and every user after it has the password of a
user of the same id before, none, or one written in the step (serial at least the old one). -/
def Disc (s s' : S) : Prop :=
  s.serial ≤ s'.serial ∧ ∀ y' ∈ s'.users, (∃ y ∈ s.users, y.id = y'.id ∧ y.pw = y'.pw) ∨ y'.pw = none ∨
    ∃ q j, y'.pw = some (q, j) ∧ s.serial ≤ j

theorem Disc.of_eq {s s' : S} (hu : s'.users = s.users) (hs : s'.serial = s.serial) : Disc s s' :=
  ⟨hs.ge, fun y hy => Or.inl ⟨y, hu ▸ hy, rfl, rfl⟩⟩

theorem Disc.trans {a b c : S} (h1 : Disc a b) (h2 : Disc b c) : Disc a c := by
  refine ⟨h1.1.trans h2.1, fun y hy => ?_⟩
  rcases h2.2 y hy with ⟨x, hx, hid, hpw⟩ | hn | ⟨q, j, hq, hj⟩
  · rcases h1.2 x hx with ⟨w, hw, hid', hpw'⟩ | hn | ⟨q, j, hq, hj⟩
    · exact Or.inl ⟨w, hw, hid'.trans hid, hpw'.trans hpw⟩
    · exact Or.inr (Or.inl (hpw ▸ hn))
    · exact Or.inr (Or.inr ⟨q, j, hpw ▸ hq, hj⟩)
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr ⟨q, j, hq, h1.1.trans hj⟩)

theorem Disc.mono {s a b : S} (h : Disc s a) (hu : b.users = a.users) (hs : a.serial ≤ b.serial) : Disc s b :=
  ⟨h.1.trans hs, fun y hy => h.2 y (hu ▸ hy)⟩

theorem mem_setUser {s : S} {u : Uuid} {f : User → User} {y : User} (h : y ∈ (setUser s u f).users) :
    ∃ x ∈ s.users, (x.id = u ∧ y = f x) ∨ (x.id ≠ u ∧ y = x) := by
  simp only [setUser, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  by_cases hxu : x.id = u
  · exact ⟨x, hx, Or.inl ⟨hxu, by simp [hxu]⟩⟩
  · exact ⟨x, hx, Or.inr ⟨hxu, by simp [hxu]⟩⟩

/-- **Law 2, change: a change swaps the address of the challenge's user, and of no other.** After a change request
succeeds, the users of id `u` (the challenge's) have the challenge's email, verified, and every other user is
unchanged; it answers 204 and issues no session (the Tokens store is the one before, or the clear's). -/
theorem change_swaps_bound_user {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false) (hbc : k.byCaller = false)
    {s : S} {t : Time} {cid code : List Char} {e : Email} {np : Option Pw} {ba br : Token} {cl : Option Token}
    (h : Won (stepM k s t (.code cid code e .change np ba br cl)).2) :
    ∃ c ∈ s.chals, ∃ u, c.user = some u ∧ c.row.purpose = .change ∧ c.row.email = e ∧
      (∀ y ∈ (stepM k s t (.code cid code e .change np ba br cl)).1.users,
        (y.id = u → y.email = e ∧ y.verified = true) ∧ (y.id ≠ u → y ∈ s.users)) ∧
      (k.clearChange = false → (stepM k s t (.code cid code e .change np ba br cl)).1.tok = s.tok) := by
  obtain ⟨c, hc, u, hu, -, h2, h3, -, -, -, -, -, he⟩ := otp_bound hk hb hbc h
  refine ⟨c, hc, u, hu, h3, h2, fun y hy => ?_, fun hcc => ?_⟩
  · rw [he, onWin_users] at hy
    obtain ⟨x, hx, ⟨hxu, rfl⟩ | ⟨hxu, rfl⟩⟩ := mem_setUser hy
    · refine ⟨fun _ => ?_, fun h' => absurd ((winUser_id ..).trans hxu) h'⟩
      unfold winUser; split_ifs <;> simp_all [proves]
    · exact ⟨fun h' => absurd h' hxu, fun _ => hx⟩
  · rw [he]
    have hncl : ¬ clears k { s with chals := (judgeAll k.G (judgeable k s) s.chals t cid code e .change).1 } u
        .change c.signup := by
      rintro ⟨-, h', -⟩; simp [hcc] at h'
    unfold onWin
    simp [hncl, setUser]

theorem disc_setUser (s : S) (u : Uuid) (f : User → User)
    (hf : ∀ x, (f x).id = x.id ∧ ((f x).pw = x.pw ∨ (f x).pw = none ∨ ∃ q j, (f x).pw = some (q, j) ∧ s.serial ≤ j)) :
    Disc s (setUser s u f) := by
  refine ⟨le_refl _, fun y hy => ?_⟩
  obtain ⟨x, hx, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_setUser hy
  · rcases (hf x).2 with h | h | h
    · exact Or.inl ⟨x, hx, (hf x).1.symm, h.symm⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨y, hx, rfl, rfl⟩

theorem disc_issue {k : Cfg} {s a : S} (t : Time) (u : Uuid) (ba br : Token) (h : Disc s a) :
    Disc s (issue k a t u ba br) := Disc.mono h rfl (le_refl _)

theorem disc_onWin (k : Cfg) (s : S) (t : Time) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw)
    (ba br : Token) : Disc s (onWin k s t u p e sg np ba br) := by
  refine Disc.mono (disc_setUser s u (winUser k s u p e sg np) fun x => ?_) (onWin_users k s t u p e sg np ba br) ?_
  · unfold winUser; split_ifs
    · exact ⟨rfl, Or.inr (Or.inr ⟨np, _, rfl, le_refl _⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inl rfl⟩
  · rw [onWin_serial']; show s.serial ≤ _; split <;> omega

theorem disc_step (k : Cfg) (s : S) (t : Time) (e : Ev) : Disc s (stepM k s t e).1 := by
  cases e with
  | signup e p uid cid code =>
    simp only [stepM, doSignup]; split
    · exact Disc.of_eq rfl rfl
    · split
      · exact Disc.of_eq rfl rfl
      · refine ⟨Nat.le_succ _, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact Or.inl ⟨y, hy, rfl, rfl⟩
        · rw [List.mem_singleton] at hy; subst hy; exact Or.inr (Or.inr ⟨p, s.serial, rfl, le_refl _⟩)
  | start e p cid code => simp only [stepM, doStart]; split <;> exact Disc.of_eq rfl rfl
  | code cid code e p np ba br cl =>
    simp only [stepM, doCode]; split
    · exact Disc.of_eq rfl rfl
    · split
      · exact Disc.of_eq rfl rfl
      · split
        · exact Disc.of_eq rfl rfl
        · split
          · exact Disc.of_eq rfl rfl
          · refine Disc.trans ?_ (disc_onWin _ _ _ _ _ _ _ _ _ _)
            exact Disc.of_eq rfl rfl
  | login e p ba br =>
    simp only [stepM, doLogin]; split
    · split
      · split
        · exact disc_issue t _ ba br (Disc.of_eq rfl rfl)
        · exact Disc.of_eq rfl rfl
      · exact Disc.of_eq rfl rfl
    · exact Disc.of_eq rfl rfl
  | password tok cur np =>
    simp only [stepM, doPassword]; split
    · exact Disc.of_eq rfl rfl
    · split
      · exact Disc.of_eq rfl rfl
      · split
        · split
          · refine Disc.mono (disc_setUser s _ (fun y => { y with pw := some (np, s.serial) }) ?_) rfl (Nat.le_succ _)
            intro x; exact ⟨rfl, Or.inr (Or.inr ⟨np, _, rfl, le_refl _⟩)⟩
          · exact Disc.of_eq rfl rfl
        · exact Disc.of_eq rfl rfl
  | email tok cur ne cid code =>
    simp only [stepM, doEmail]
    repeat' split
    all_goals exact Disc.of_eq rfl rfl
  | pass q => cases q <;> exact Disc.of_eq rfl rfl

/-- Every stored password of `u` was written at serial `n` or later, and the serial is past `n`. -/
def After (u : Uuid) (n : Nat) (s : S) : Prop :=
  n ≤ s.serial ∧ ∀ y ∈ s.users, y.id = u → ∀ q j, y.pw = some (q, j) → n ≤ j

theorem after_disc {u : Uuid} {n : Nat} {s s' : S} (h : After u n s) (d : Disc s s') : After u n s' := by
  refine ⟨h.1.trans d.1, fun y hy hyu q j hq => ?_⟩
  rcases d.2 y hy with ⟨x, hx, hid, hpw⟩ | hn | ⟨q', j', hq', hj⟩
  · exact h.2 x hx (hid.trans hyu) q j (hpw.trans hq)
  · rw [hn] at hq; cases hq
  · rw [hq'] at hq
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
    exact h.1.trans hj

theorem after_runM (k : Cfg) {u : Uuid} {n : Nat} : ∀ (s : S) (evs : List (Time × Ev)), After u n s →
    After u n (runM k s evs)
  | _, [], h => h
  | s, (t, e) :: evs, h => after_runM k _ evs (after_disc h (disc_step k s t e))

theorem after_setUser {u : Uuid} {n : Nat} {s : S} {f : User → User} (hn : n ≤ s.serial)
    (hf : ∀ x, (f x).id = x.id ∧ ∀ q j, (f x).pw = some (q, j) → n ≤ j) : After u n (setUser s u f) := by
  refine ⟨hn, fun y hy hyu q j hq => ?_⟩
  obtain ⟨x, -, ⟨-, rfl⟩ | ⟨hxu, rfl⟩⟩ := mem_setUser hy
  · exact (hf x).2 q j hq
  · exact absurd hyu hxu

theorem after_onWin {k : Cfg} {s : S} {t : Time} {u : Uuid} {p : Purpose} {e : Email} {sg : Bool} {np : Pw}
    {ba br : Token} (hcl : clears k s u p sg) : After u s.serial (onWin k s t u p e sg np ba br) := by
  refine ⟨by rw [onWin_serial']; split <;> omega, fun y hy hyu q j hq => ?_⟩
  rw [onWin_users] at hy
  obtain ⟨x, -, ⟨-, rfl⟩ | ⟨hxu, rfl⟩⟩ := mem_setUser hy
  · unfold winUser at hq
    split_ifs at hq <;>
      first | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hq); exact le_refl _) | simp at hq
  · exact absurd hyu hxu

/-- A password login succeeds only with the stored password of the user of that email. -/
theorem login_needs_stored {k : Cfg} {s : S} {t : Time} {e : Email} {p : Pw} {ba br : Token}
    (h : (stepM k s t (.login e p ba br)).2.status = 200) :
    ∃ x j, userByEmail s e = some x ∧ x.pw = some (p, j) ∧ (x.verified || k.allowUnverified) = true := by
  simp only [stepM, doLogin] at h
  split at h
  · rename_i x hx
    split at h
    · rename_i q j hq
      split at h
      · rename_i hqp; exact ⟨x, j, hx, by rw [hq, hqp.1], hqp.2⟩
      · simp [badLogin] at h
    · simp [badLogin] at h
  · split at h <;> simp [badLogin] at h

/-- **Law 4, the pre-hijack clear.** In the design, with `AllowUnverifiedLogin` on or off (the law has no hypothesis
on it), a code request that succeeds acts on the user `u` of its row `c`; if `u`'s email was NOT verified, the
success is not a change, and `c` is not the sign-up's own challenge completed as a verify, then: no challenge of `u`
open before is left judgeable (every one left is used), and after any later requests every stored password of `u` was
written at or after this request (no password set before it verifies: `login_needs_stored`), and no token or key `u`
held before verifies, at any time. -/
theorem prehijack_cleared {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false) (hbc : k.byCaller = false)
    (hco : k.clearOthers = true) (hkv : k.keepVerify = false) (hkc : k.keepChals = false) {s : S}
    (hs : Inv k.c k.H s.tok) {t : Time} {cid code : List Char}
    {e : Email} {p : Purpose} {np : Option Pw} {ba br : Token} {cl : Option Token}
    (h : Won (stepM k s t (.code cid code e p np ba br cl)).2) :
    ∃ c ∈ s.chals, ∃ u, c.user = some u ∧ c.row.id = cid ∧ c.row.purpose = p ∧
      ((userOf s u).any (·.verified) = false → ¬ (p = .verify ∧ c.signup = true) → p ≠ .change →
        (∀ c' ∈ (stepM k s t (.code cid code e p np ba br cl)).1.chals, c'.user = some u → c'.row.used ≠ none) ∧
        ∀ evs : List (Time × Ev),
        (∀ y ∈ (runM k (stepM k s t (.code cid code e p np ba br cl)).1 evs).users, y.id = u →
          ∀ q j, y.pw = some (q, j) → s.serial ≤ j) ∧
        (∀ z ∈ s.tok.rows, z.actor = userActor u → ∀ tok, z.digest = k.H tok → ∀ t' a,
          verify k.H (runM k (stepM k s t (.code cid code e p np ba br cl)).1 evs).tok t' tok a = none)) := by
  obtain ⟨c, hc, u, hu, h1, -, h3, -, -, -, -, -, he⟩ := otp_bound hk hb hbc h
  refine ⟨c, hc, u, hu, h1, h3, fun hwas hns hpc => ?_⟩
  set s1 : S := { s with chals := (judgeAll k.G (judgeable k s) s.chals t cid code e p).1 }
  have hcl : clears k s1 u p c.signup := by
    refine ⟨hwas, Or.inl hpc, ?_⟩
    have h0 : (decide (p = .verify) && (c.signup || k.keepVerify)) = false := by
      rw [hkv, Bool.or_false]
      rcases Bool.eq_false_or_eq_true c.signup with h' | h'
      · rw [h', Bool.and_true]; exact decide_eq_false fun hp => hns ⟨hp, h'⟩
      · rw [h', Bool.and_false]
    simp [h0, hco]
  rw [he]
  refine ⟨fun c' hc' hcu => ?_, fun evs => ⟨(after_runM k _ evs (after_onWin hcl)).2, ?_⟩⟩
  · rw [onWin_chals, if_pos (Or.inr (Or.inl hcl))] at hc'
    exact (mem_dropOpen hkc hc').2 hcu
  · intro z hz hza tok hzd t' a
    obtain ⟨es, hes⟩ := tokR_runM k (onWin k s1 t u p e c.signup (np.getD []) ba br) evs
    rw [hes, onWin_tok (Or.inr hcl) hpc]
    exact reset_revokes_all hs t u hz hza ((t, .login u (k.c.grant (userActor u)) k.c.auds ba br) :: es) tok hzd t' a

/-- **A change challenge dies with the session family that opened it.** In the design, a change that succeeds had a
row opened by a family that is live at the success; and a dead family (every row revoked: by a revoke, a password
change of another session, a reset or a clear) stays dead after any later requests. -/
theorem change_needs_live_family {k : Cfg} (hk : k.G = guess) (hb : k.byEmail = false) (hbc : k.byCaller = false)
    (hfc : k.famCheck = true) {s : S} {t : Time} {cid code : List Char} {e : Email} {np : Option Pw}
    {ba br : Token} {cl : Option Token} (h : Won (stepM k s t (.code cid code e .change np ba br cl)).2) :
    ∃ c ∈ s.chals, c.row.purpose = .change ∧ ∃ f, c.fam = some f ∧ famLive s.tok f = true := by
  obtain ⟨c, hc, u, -, -, -, h3, -, -, -, -, hj, -⟩ := otp_bound hk hb hbc h
  refine ⟨c, hc, h3, ?_⟩
  simp only [judgeable, h3, ite_true, hfc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hj
  obtain ⟨-, hf⟩ := hj
  cases hcf : c.fam with
  | none => simp [hcf] at hf
  | some f => exact ⟨f, rfl, by simpa [hcf] using hf⟩

theorem famLive_false_iff {st : St} {f : Family} :
    famLive st f = false ↔ ∀ z ∈ st.rows, z.family = f → z.revoked.isSome := by
  simp only [famLive, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, not_and]
  constructor
  · intro h z hz hzf; cases hr : z.revoked
    · exact absurd hr (h z hz hzf)
    · rfl
  · intro h z hz hzf hr; have := h z hz hzf; simp [hr] at this

theorem dead_family_stays_dead (k : Cfg) {s : S} (hs : Inv k.c k.H s.tok) {f : Family} (hf : f < s.tok.nextFam)
    (hd : famLive s.tok f = false) (evs : List (Time × Ev)) : famLive (runM k s evs).tok f = false := by
  obtain ⟨es, hes⟩ := tokR_runM k s evs
  have hD : Dead [f] s.tok := ⟨by simpa using hf, fun z hz hzf => famLive_false_iff.1 hd z hz (by simpa using hzf)⟩
  obtain ⟨hD', -⟩ := dead_run hs hD es
  rw [hes, famLive_false_iff]
  exact fun z hz hzf => hD'.2 z hz (by simp [hzf])

/-- **A password change deletes the open challenges of its user.** -/
theorem password_change_drops_open {k : Cfg} (hkc : k.keepChals = false) {s : S} {t : Time} {tok : Token}
    {cur : Option Pw} {np : Pw} (h : (stepM k s t (.password tok cur np)).2.status = 204) :
    ∃ x, (∃ m, verify k.H s.tok t tok k.c.api = some m ∧ byActor s m.actor = some x) ∧
      ∀ c ∈ (stepM k s t (.password tok cur np)).1.chals, c.user = some x.id → c.row.used ≠ none := by
  simp only [stepM, doPassword] at h ⊢
  split at h
  · simp [refused] at h
  · rename_i m hm
    split at h
    · simp [refused] at h
    · rename_i x hx
      split at h
      · split at h
        · refine ⟨x, ⟨m, hm, hx⟩, ?_⟩
          simp only [hm, hx, *, ite_true]
          exact fun c hc hcu => (mem_dropOpen hkc hc).2 hcu
        · simp [refused] at h
      · simp [refused] at h

/-- A reset of a password that does not mark the email verified. -/
def kNoVerify : Cfg := { k0 with resetVerifies := false }

/-- Control: a reset that does not mark the email verified. Bob (not verified) resets his password to `nb` at 2,
then proves his address by his own `POST /otp` at 4: the clear deletes the password he just set. The design keeps it. -/
theorem reset_not_verifying_loses_password :
    let evs : List (Time × Ev) := [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1']),
      (1, .start ['b'] .reset ['c', '2'] ['k', '2']), (2, .code ['c', '2'] ['k', '2'] ['b'] .reset (some ['n']) ['x'] ['y'] none),
      (3, .start ['b'] .verify ['c', '3'] ['k', '3']), (4, .code ['c', '3'] ['k', '3'] ['b'] .verify none ['v'] ['w'] none)]
    (stepM k0 (runM k0 s0 evs) 5 (.login ['b'] ['n'] ['y'] ['z'])).2.status = 200 ∧
      (stepM kNoVerify (runM kNoVerify s0 evs) 5 (.login ['b'] ['n'] ['y'] ['z'])).2 = badLogin := by decide

/-- `AllowUnverifiedLogin` on. -/
def kU : Cfg := { k0 with allowUnverified := true }

/-- Mallory signs up with Bob's address `b` and her password `x` at 0 (challenge `c1`, answered to her; the code `k1`
is mailed to Bob); Bob asks a verify code by his own `POST /otp` at 1 (`c2`, `k2`) and proves the address at 2. -/
def hijack : List (Time × Ev) :=
  [(0, .signup ['b'] ['x'] bob ['c', '1'] ['k', '1']), (1, .start ['b'] .verify ['c', '2'] ['k', '2']),
    (2, .code ['c', '2'] ['k', '2'] ['b'] .verify none ['v'] ['w'] none)]

/-- Control (i): without the clear for a challenge other than the sign-up's, Mallory's password logs in at 3, after
Bob proved the address through his own `POST /otp`; the design refuses. -/
theorem prehijack_without_clear :
    let kw : Cfg := { k0 with clearOthers := false }
    (stepM kw (runM kw s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2.status = 200 ∧
      (stepM k0 (runM k0 s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2 = badLogin ∧
      (stepM kU (runM kU s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2 = badLogin := by decide

/-- Control (ii), liveness: the honest flow (Bob signs up with `pb`, completes his sign-up's verify challenge) ends
with `pb` valid in the design; clearing for the sign-up's challenge too (`clearSignup`) leaves him with none. -/
theorem clearing_signup_strands_signer :
    let kw : Cfg := { k0 with clearSignup := true }
    (stepM k0 (runM k0 s0 bobSigned) 3 (.login ['b'] ['p', 'b'] ['y'] ['z'])).2.status = 200 ∧
      (stepM kw (runM kw s0 bobSigned) 3 (.login ['b'] ['p', 'b'] ['y'] ['z'])).2 = badLogin := by decide

/-- Control (the name kept from 56c364ce): the sign-up's own verify clearing the password, as first briefed: Bob's
sign-up password `pb` (valid with `AllowUnverifiedLogin` before the verify) stops working when he proves his address
with his sign-up's verify code. -/
theorem signup_verify_clears_own :
    let kw : Cfg := { kU with clearSignup := true }
    (stepM kw (runM kw s0 [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1'])]) 1
        (.login ['b'] ['p', 'b'] ['y'] ['z'])).2.status = 200 ∧
      (stepM kw (runM kw s0 bobSigned) 3 (.login ['b'] ['p', 'b'] ['y'] ['z'])).2 = badLogin := by decide

/-- Control (the name kept from 56c364ce): keeping the password on EVERY verify, not only the sign-up's challenge.
Bob proves his address through his own `POST /otp` verify; Mallory's sign-up password then logs in; the design
refuses. -/
theorem prehijack_by_verify_without_clear :
    let kw : Cfg := { k0 with keepVerify := true }
    (stepM kw (runM kw s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2.status = 200 ∧
      (stepM k0 (runM k0 s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2 = badLogin := by decide

/-- Control: the sign-up flag on a challenge that `POST /otp` creates (`startFlags`). Bob's own verify then keeps
Mallory's password; the design clears it. -/
theorem start_flagging_keeps_attacker :
    let kw : Cfg := { k0 with startFlags := true }
    (stepM kw (runM kw s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2.status = 200 ∧
      (stepM k0 (runM k0 s0 hijack) 3 (.login ['b'] ['x'] ['y'] ['z'])).2 = badLogin := by decide

/-- Control, liveness of a change (`AllowUnverifiedLogin` on): Bob, his address not verified, logs in with `pb` and
changes his address to `b2`. In the design his password and his session survive the change; clearing on a change
(`clearChange`) logs him out and deletes the password he holds. -/
theorem clearing_on_change_logs_out :
    let kw : Cfg := { kU with clearChange := true }
    (stepM kU (runM kU s0 bobMoves) 3 (.login ['b', '2'] ['p', 'b'] ['y'] ['z'])).2.status = 200 ∧
      (verify id (runM kU s0 bobMoves).tok 3 (pre .access ++ ['a']) 7).isSome = true ∧
      (stepM kw (runM kw s0 bobMoves) 3 (.login ['b', '2'] ['p', 'b'] ['y'] ['z'])).2 = badLogin ∧
      verify id (runM kw s0 bobMoves).tok 3 (pre .access ++ ['a']) 7 = none := by decide

/-- Liveness: a verify of an already verified user keeps the password (and answers a session, as a reset does). -/
theorem verified_verify_keeps_password :
    let evs := bobSigned ++ [(2, .start ['b'] .verify ['c', '5'] ['k', '5']),
      (3, .code ['c', '5'] ['k', '5'] ['b'] .verify none ['q'] ['u'] none)]
    (stepM k0 (runM k0 s0 evs) 4 (.login ['b'] ['p', 'b'] ['y'] ['z'])).2.status = 200 ∧
      (verify id (runM k0 s0 evs).tok 4 (pre .access ++ ['q']) 7).isSome = true := by decide

/-- Control (iii): Bob cannot complete Mallory's sign-up challenge. The sign-up answers its id `c1` to Mallory only;
Bob holds the mailed code `k1` and his own `c2`: presenting `k1` under `c2` or under a guessed id fails, and `c1` stays
unused (in general: `judge_needs_id`). -/
theorem victim_cannot_complete_signup_challenge :
    let s := runM k0 s0 [(0, .signup ['b'] ['x'] bob ['c', '1'] ['k', '1']), (1, .start ['b'] .verify ['c', '2'] ['k', '2'])]
    (stepM k0 s0 0 (.signup ['b'] ['x'] bob ['c', '1'] ['k', '1'])).2.body = [['c', '1']] ∧
    (stepM k0 s 2 (.code ['c', '2'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).2 = badCode ∧
    (stepM k0 s 2 (.code ['c', '9'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).2 = badCode ∧
    ((stepM k0 s 2 (.code ['c', '2'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none)).1.chals.find?
      (fun c => decide (c.row.id = ['c', '1']))).map (·.row.used) = some none := by decide

/-- A guess with no id in the WHERE (the auditor's D). -/
def guessNoId (o : Tokens.Otp) (t : Time) (_id code email : List Char) (p : Purpose) : Tokens.Otp × Option Bool :=
  guess o t o.id code email p

/-- Control for the id conjunct (the auditor's D): without it, Bob's mailed code `k1` presented under his own `c2`
completes Mallory's sign-up challenge, so her password survives Bob's proof. -/
theorem no_id_completes_signup_challenge :
    let kw : Cfg := { k0 with G := guessNoId }
    let pre1 : List (Time × Ev) := [(0, .signup ['b'] ['x'] bob ['c', '1'] ['k', '1']),
      (1, .start ['b'] .verify ['c', '2'] ['k', '2'])]
    let ev : Ev := .code ['c', '2'] ['k', '1'] ['b'] .verify none ['v'] ['w'] none
    (stepM kw (runM kw s0 (pre1 ++ [(2, ev)])) 3 (.login ['b'] ['x'] ['y'] ['z'])).2.status = 200 ∧
      (stepM k0 (runM k0 s0 pre1) 2 ev).2 = badCode := by decide

/-- The auditor's A (`AllowUnverifiedLogin` on): Mallory signs up Bob's address, logs in, opens a change to her `m`;
Bob proves `b` by his own `POST /otp`; then Mallory presents her change code. -/
def evA : List (Time × Ev) :=
  [(0, .signup ['b'] ['x'] bob ['c', '1'] ['k', '1']), (0, .login ['b'] ['x'] ['a'] ['r']),
   (1, .email (pre .access ++ ['a']) (some ['x']) ['m'] ['c', '3'] ['k', '3']),
   (2, .start ['b'] .verify ['c', '2'] ['k', '2']),
   (3, .code ['c', '2'] ['k', '2'] ['b'] .verify none ['v'] ['w'] none)]

def evAc : Ev := .code ['c', '3'] ['k', '3'] ['m'] .change none ['g'] ['h'] none

/-- Control (the auditor's A): a clear that keeps the open challenges AND a change judgeable after its family died:
Mallory's change swaps the address of the account Bob uses to her `m`. Each guard alone refuses it, the design
refuses it, and with `AllowUnverifiedLogin` off Mallory never logs in. -/
theorem clear_keeping_change_challenge :
    let kw : Cfg := { kU with keepChals := true, famCheck := false }
    let k1 : Cfg := { kU with keepChals := true }
    let k2 : Cfg := { kU with famCheck := false }
    (stepM kw (runM kw s0 evA) 4 evAc).2.status = 204 ∧
      (userByEmail (stepM kw (runM kw s0 evA) 4 evAc).1 ['m']).map (·.id) = some bob ∧
      (stepM kU (runM kU s0 evA) 4 evAc).2 = badCode ∧ (stepM k1 (runM k1 s0 evA) 4 evAc).2 = badCode ∧
      (stepM k2 (runM k2 s0 evA) 4 evAc).2 = badCode ∧
      (stepM k0 (runM k0 s0 (evA.take 1)) 0 (.login ['b'] ['x'] ['a'] ['r'])).2 = badLogin := by decide

/-- The auditor's B: Mallory knows Bob's password, logs in and opens a change to `m`; Bob changes his password. -/
def evB : List (Time × Ev) :=
  bobSigned ++ [(2, .login ['b'] ['p', 'b'] ['a'] ['r']),
   (3, .email (pre .access ++ ['a']) (some ['p', 'b']) ['m'] ['c', '3'] ['k', '3']),
   (4, .password (pre .access ++ ['v']) (some ['p', 'b']) ['n'])]

/-- Control (the auditor's B): a password change that keeps the open challenges AND a change judgeable after its
family died: Mallory's change, completed after Bob's password change, takes Bob's address. Each guard alone refuses. -/
theorem password_change_keeping_change_challenge :
    let kw : Cfg := { k0 with keepChals := true, famCheck := false }
    let k1 : Cfg := { k0 with keepChals := true }
    let k2 : Cfg := { k0 with famCheck := false }
    let ev : Ev := .code ['c', '3'] ['k', '3'] ['m'] .change none ['g'] ['h'] none
    (stepM kw (runM kw s0 evB) 5 ev).2.status = 204 ∧
      (userByEmail (stepM kw (runM kw s0 evB) 5 ev).1 ['m']).map (·.id) = some bob ∧
      (stepM k0 (runM k0 s0 evB) 5 ev).2 = badCode ∧ (stepM k1 (runM k1 s0 evB) 5 ev).2 = badCode ∧
      (stepM k2 (runM k2 s0 evB) 5 ev).2 = badCode := by decide

/-- Control (the auditor's F): a change that keeps the user's other open challenges. A reset challenge of the OLD
address `b`, opened before Bob moves to `b2`, still resets his account after the move; the design refuses it. -/
theorem change_keeping_old_challenges :
    let kw : Cfg := { k0 with keepChals := true }
    let evs : List (Time × Ev) := bobSigned ++ [(2, .login ['b'] ['p', 'b'] ['a'] ['r']),
      (3, .start ['b'] .reset ['c', '8'] ['k', '8']),
      (4, .email (pre .access ++ ['a']) (some ['p', 'b']) ['b', '2'] ['c', '3'] ['k', '3']),
      (5, .code ['c', '3'] ['k', '3'] ['b', '2'] .change none ['g'] ['h'] none)]
    let ev : Ev := .code ['c', '8'] ['k', '8'] ['b'] .reset (some ['z']) ['i'] ['j'] none
    (userByEmail (runM k0 s0 evs) ['b', '2']).map (·.id) = some bob ∧
      (stepM kw (runM kw s0 evs) 6 ev).2.status = 200 ∧ (stepM k0 (runM k0 s0 evs) 6 ev).2 = badCode := by decide

/-! ## Law 5: the same answer whether or not the email exists -/

/-- The answer of `POST /email`, which names no address. -/
def emailAns (k : Cfg) (s : S) (t : Time) (tok : Token) (cur : Option Pw) (cid : List Char) : Ans :=
  match verify k.H s.tok t tok k.c.api with
  | none => refused
  | some m =>
    match byActor s m.actor with
    | none => refused
    | some x => if gate k s t m x cur = true then accepted cid [] else refused

/-- **Law 5, no enumeration.** In the design, the answers that the request steps compute (status, body and the
statement classes each branch runs): a sign-up and an OTP start answer the same on ANY two stores; two failed logins
answer the same on any two stores; and `POST /email` answers the same for every target address, taken or free. -/
theorem same_answer_whether_or_not_exists (k : Cfg) (h1 : k.conflict409 = false) (h2 : k.idInBody = false)
    (h3 : k.noDummy = false) (h4 : k.email403 = false) (s₁ s₂ : S) (t : Time) :
    (∀ e p uid cid code, (stepM k s₁ t (.signup e p uid cid code)).2 = (stepM k s₂ t (.signup e p uid cid code)).2) ∧
    (∀ e p cid code, (stepM k s₁ t (.start e p cid code)).2 = (stepM k s₂ t (.start e p cid code)).2) ∧
    (∀ e pw ba br, (stepM k s₁ t (.login e pw ba br)).2.status ≠ 200 →
      (stepM k s₂ t (.login e pw ba br)).2.status ≠ 200 →
      (stepM k s₁ t (.login e pw ba br)).2 = (stepM k s₂ t (.login e pw ba br)).2) ∧
    (∀ tok cur ne ne' cid code, (stepM k s₁ t (.email tok cur ne cid code)).2 =
      (stepM k s₁ t (.email tok cur ne' cid code)).2) := by
  have sg : ∀ (s : S) e p uid cid code, (stepM k s t (.signup e p uid cid code)).2 = accepted cid signupStmts := by
    intro s e p uid cid code
    simp only [stepM, doSignup]
    split
    · simp [h1]
    · split <;> rfl
  have st : ∀ (s : S) e p cid code, (stepM k s t (.start e p cid code)).2 =
      if p = .verify ∨ p = .reset then ⟨202, [cid], startStmts⟩ else ⟨400, [], []⟩ := by
    intro s e p cid code
    simp only [stepM, doStart]
    split <;> simp [h2]
  have fail : ∀ (s : S) e pw ba br, (stepM k s t (.login e pw ba br)).2.status ≠ 200 →
      (stepM k s t (.login e pw ba br)).2 = badLogin := by
    intro s e pw ba br h
    simp only [stepM, doLogin] at h ⊢
    split <;> (try split) <;> (try split) <;> simp_all
  have em : ∀ tok cur ne cid code, (stepM k s₁ t (.email tok cur ne cid code)).2 = emailAns k s₁ t tok cur cid := by
    intro tok cur ne cid code
    simp only [stepM, doEmail, emailAns, h4, Bool.false_eq_true, false_and, ite_false]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  refine ⟨fun e p uid cid code => (sg s₁ e p uid cid code).trans (sg s₂ e p uid cid code).symm,
    fun e p cid code => (st s₁ e p cid code).trans (st s₂ e p cid code).symm,
    fun e pw ba br f1 f2 => (fail s₁ e pw ba br f1).trans (fail s₂ e pw ba br f2).symm,
    fun tok cur ne ne' cid code => (em tok cur ne cid code).trans (em tok cur ne' cid code).symm⟩

/-- Bob signed up (password `pb`, not verified). -/
def sB : S := runM k0 s0 [(0, .signup ['b'] ['p', 'b'] bob ['c', '1'] ['k', '1'])]

/-- Bob signed up and verified. -/
def sV : S := runM k0 s0 bobSigned

/-- Witness: the law is not a constant store. A second sign-up of `b` changes no user when Bob exists and adds one
when he does not, with the same answer; a right password answers 200; a wrong one answers as for no account. -/
theorem existence_changes_store :
    (stepM k0 sB 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).1.users ≠
      (stepM k0 s0 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).1.users ∧
    (stepM k0 sB 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).2 =
      (stepM k0 s0 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).2 := by decide

theorem login_reads_password : (stepM k0 sV 2 (.login ['b'] ['p', 'b'] ['y'] ['z'])).2.status = 200 ∧
    (stepM k0 sV 2 (.login ['b'] ['q'] ['y'] ['z'])).2 = (stepM k0 s0 2 (.login ['b'] ['q'] ['y'] ['z'])).2 := by
  decide

/-- Controls, through the real steps: each weakened answer tells whether `b` has an account. -/
theorem conflict_answer_leaks :
    let kw : Cfg := { k0 with conflict409 := true }
    (stepM kw sB 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).2 ≠
      (stepM kw s0 1 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).2 := by decide
theorem user_id_answer_leaks :
    let kw : Cfg := { k0 with idInBody := true }
    (stepM kw sB 1 (.start ['b'] .reset ['c', '2'] ['k', '2'])).2 ≠
      (stepM kw s0 1 (.start ['b'] .reset ['c', '2'] ['k', '2'])).2 := by decide
theorem no_dummy_hash_leaks :
    let kw : Cfg := { k0 with noDummy := true }
    (stepM kw sV 2 (.login ['b'] ['q'] ['y'] ['z'])).2 ≠ (stepM kw s0 2 (.login ['b'] ['q'] ['y'] ['z'])).2 := by
  decide
/-- Control (the auditor's C): `POST /email` refusing a taken address tells Mallory that `b` has an account; the
design answers 202 for both. -/
theorem email_taken_answer_leaks :
    let kw : Cfg := { k0 with email403 := true }
    let ev : Ev := .email (pre .access ++ ['e']) (some ['m', 'x']) ['b'] ['c', '9'] ['k', '9']
    (stepM kw (runM kw s0 (bobSigned ++ malSigned)) 4 ev).2.status = 403 ∧
      (stepM kw (runM kw s0 (bobSigned ++ malSigned)) 4
        (.email (pre .access ++ ['e']) (some ['m', 'x']) ['z'] ['c', '9'] ['k', '9'])).2.status = 202 ∧
      (stepM k0 (runM k0 s0 (bobSigned ++ malSigned)) 4 ev).2.status = 202 := by decide

/-! ## The other properties -/

/-- **A sign-up on a taken address binds no challenge to the existing user** and changes no user. -/
theorem signup_taken_binds_no_user {k : Cfg} (hbt : k.bindTaken = false) {s : S} {t : Time} {e : Email} {p : Pw}
    {uid : Uuid} {cid code : List Char} (h : (userByEmail s e).isSome = true) :
    ∃ c, (stepM k s t (.signup e p uid cid code)).1 = { s with chals := s.chals ++ [c] } ∧ c.user = none ∧
      c.signup = false := by
  cases hx : userByEmail s e with
  | none => simp [hx] at h
  | some x => exact ⟨newChal k t cid code e .verify none false none, by simp [stepM, doSignup, hx, hbt], rfl, rfl⟩

/-- Control: a sign-up on a taken address that binds its challenge to the existing user. -/
theorem signup_taken_binding :
    let kw : Cfg := { k0 with bindTaken := true }
    ((stepM kw sV 2 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).1.chals.getLast?.bind (·.user)) = some bob ∧
      ((stepM k0 sV 2 (.signup ['b'] ['q'] alice ['c', '2'] ['k', '2'])).1.chals.getLast?.bind (·.user)) = none := by
  decide

/-- Addresses and ids are unique among the users. -/
def Uniq (s : S) : Prop := (s.users.map (·.email)).Nodup ∧ (s.users.map (·.id)).Nodup

theorem winUser_email (k : Cfg) (s : S) (u : Uuid) (p : Purpose) (e : Email) (sg : Bool) (np : Pw) (x : User) :
    (winUser k s u p e sg np x).email = if p = .change then e else x.email := by
  unfold winUser proves; split_ifs <;> simp_all

theorem map_email_keep (l : List User) (u : Uuid) (f : User → User) (hf : ∀ x, (f x).email = x.email) :
    (l.map fun x => if x.id = u then f x else x).map (·.email) = l.map (·.email) := by
  rw [List.map_map]; congr 1; funext x; simp only [Function.comp]; split <;> simp [hf]

theorem map_id_keep (l : List User) (u : Uuid) (f : User → User) (hf : ∀ x, (f x).id = x.id) :
    (l.map fun x => if x.id = u then f x else x).map (·.id) = l.map (·.id) := by
  rw [List.map_map]; congr 1; funext x; simp only [Function.comp]; split <;> simp [hf]

theorem nodup_swap (u : Uuid) (f : User → User) (e : Email) (hf : ∀ x, (f x).id = x.id ∧ (f x).email = e) :
    ∀ l : List User, (l.map (·.id)).Nodup → (l.map (·.email)).Nodup → e ∉ l.map (·.email) →
      ((l.map fun x => if x.id = u then f x else x).map (·.email)).Nodup
  | [], _, _, _ => by simp
  | x :: l, hi, he, hne => by
    rw [List.map_cons, List.nodup_cons] at hi he
    have hne' : e ∉ l.map (·.email) := fun h' => hne (List.mem_cons_of_mem _ h')
    have hxe : e ≠ x.email := fun h' => hne (h' ▸ List.mem_cons_self)
    rw [List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_swap u f e hf l hi.2 he.2 hne'⟩
    intro hy
    obtain ⟨y, hy, hye⟩ := List.mem_map.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    by_cases hxu : x.id = u
    · have hzu : z.id ≠ u := fun h => hi.1 (List.mem_map.2 ⟨z, hz, h.trans hxu.symm⟩)
      simp only [hxu, hzu, ite_true, ite_false, (hf x).2] at hye
      exact hne' (List.mem_map.2 ⟨z, hz, hye⟩)
    · simp only [hxu, ite_false] at hye
      by_cases hzu : z.id = u
      · simp only [hzu, ite_true, (hf z).2] at hye; exact hxe hye
      · simp only [hzu, ite_false] at hye; exact he.1 (List.mem_map.2 ⟨z, hz, hye⟩)

theorem find_none_email {s : S} {e : Email} (h : userByEmail s e = none) : e ∉ s.users.map (·.email) := by
  intro he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have := List.find?_eq_none.1 h x hx
  simp at this

theorem find_none_id {s : S} {u : Uuid} (h : userOf s u = none) : u ∉ s.users.map (·.id) := by
  intro he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have := List.find?_eq_none.1 h x hx
  simp at this

theorem uniq_setUser {s : S} (h : Uniq s) (u : Uuid) (f : User → User) (hid : ∀ x, (f x).id = x.id)
    (he : (∀ x, (f x).email = x.email) ∨ ∃ e, (∀ x, (f x).email = e) ∧ e ∉ s.users.map (·.email)) :
    Uniq (setUser s u f) := by
  refine ⟨?_, by simp only [setUser]; rw [map_id_keep _ _ _ hid]; exact h.2⟩
  simp only [setUser]
  rcases he with he | ⟨e, he, hn⟩
  · rw [map_email_keep _ _ _ he]; exact h.1
  · exact nodup_swap u f e (fun x => ⟨hid x, he x⟩) _ h.2 h.1 hn

/-- **Addresses stay unique.** In the design (the 409 of a change that finds its address taken), every reachable
store has pairwise distinct addresses (and ids) among its users. -/
theorem uniq_step {k : Cfg} (hu : k.unique = true) {s : S} (h : Uniq s) (t : Time) (ev : Ev) :
    Uniq (stepM k s t ev).1 := by
  have same : ∀ s' : S, s'.users = s.users → Uniq s' := fun s' e => by unfold Uniq; rw [e]; exact h
  cases ev with
  | signup e p uid cid code =>
    simp only [stepM, doSignup]
    split
    · exact same _ rfl
    · rename_i hn
      split
      · exact h
      · rename_i hid
        have hid' : userOf s uid = none := by simpa using hid
        refine ⟨?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.2 ⟨h.1, by simp, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact fun h' => find_none_email hn (h' ▸ ha)⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.2 ⟨h.2, by simp, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact fun h' => find_none_id hid' (h' ▸ ha)⟩
  | start e p cid code => simp only [stepM, doStart]; split <;> exact same _ rfl
  | code cid code e p np ba br cl =>
    simp only [stepM, doCode]
    split
    · exact h
    · split
      · exact same _ rfl
      · split
        · exact same _ rfl
        · split
          · exact same _ rfl
          · rename_i u _ h409
            dsimp only
            refine (show ∀ a b : S, a.users = b.users → Uniq b → Uniq a from
              fun a b e hb => by unfold Uniq; rw [e]; exact hb) _ _ (onWin_users ..) ?_
            apply uniq_setUser h u _ (fun x => winUser_id _ _ _ _ _ _ _ x)
            by_cases hp : p = .change
            · right
              refine ⟨e, fun x => by rw [winUser_email, if_pos hp], ?_⟩
              have : userByEmail s e = none := by
                cases hx : userByEmail s e
                · rfl
                · exact absurd ⟨hp, by simp [hx], hu⟩ h409
              exact find_none_email this
            · left; intro x; rw [winUser_email, if_neg hp]
  | login e p ba br =>
    simp only [stepM, doLogin]
    repeat' split
    all_goals exact same _ rfl
  | password tok cur np =>
    simp only [stepM, doPassword]
    repeat' split
    all_goals first | exact h | exact uniq_setUser h _ _ (fun _ => rfl) (Or.inl fun _ => rfl)
  | email tok cur ne cid code =>
    simp only [stepM, doEmail]
    repeat' split
    all_goals first | exact h | exact same _ rfl
  | pass q => cases q <;> exact same _ rfl

theorem emails_unique {k : Cfg} (hu : k.unique = true) : ∀ (s : S) (evs : List (Time × Ev)), Uniq s →
    Uniq (runM k s evs)
  | _, [], h => h
  | s, (t, e) :: evs, h => emails_unique hu _ evs (uniq_step hu h t e)

theorem uniq_s0 : Uniq s0 := ⟨by simp [s0], by simp [s0]⟩

/-- Control: no 409. Bob opens a change to `b2` while it is free; Mallory then signs up `b2`; Bob completes the
change: without the 409, two users have `b2`; the design answers 409 after the code proved Bob's mailbox. -/
theorem no_conflict_shares_address :
    let kw : Cfg := { k0 with unique := false }
    let evs : List (Time × Ev) := bobSigned ++ [(2, .email (pre .access ++ ['v']) (some ['p', 'b']) ['b', '2'] ['c', '3'] ['k', '3']),
      (3, .signup ['b', '2'] ['m', 'x'] mallory ['c', '4'] ['k', '4'])]
    let ev : Ev := .code ['c', '3'] ['k', '3'] ['b', '2'] .change none ['g'] ['h'] none
    ((stepM kw (runM kw s0 evs) 4 ev).1.users.filter fun x => decide (x.email = ['b', '2'])).length = 2 ∧
      (stepM k0 (runM k0 s0 evs) 4 ev).2.status = 409 ∧
      ((stepM k0 (runM k0 s0 evs) 4 ev).1.chals.find? fun c => decide (c.row.id = ['c', '3'])).map (·.row.used) =
        some (some 4) := by decide

/-- **A login stamps `auth_time` with the login's instant**: the new family's `auth_time` is `t`. -/
theorem login_stamps_auth_time {k : Cfg} (hz : k.stampZero = false) (s : S) (t : Time) (u : Uuid) (ba br : Token)
    (h : (step k.c k.H s.tok t (.login u (k.c.grant (userActor u)) k.c.auds ba br)).2 = true) :
    authOf (issue k s t u ba br).auth s.tok.nextFam = some t := by
  simp [issue, h, hz, authOf]

/-- Control: a login that stamps `auth_time = 0`. Bob logs in at 1000 and changes his password at once without the
current one: the design accepts (fresh), the weakened stamp refuses. -/
theorem stale_stamp_refuses_fresh_login :
    let kw : Cfg := { k0 with stampZero := true }
    let evs : List (Time × Ev) := bobSigned ++ [(1000, .login ['b'] ['p', 'b'] ['a'] ['r'])]
    (stepM k0 (runM k0 s0 evs) 1000 (.password (pre .access ++ ['a']) none ['n'])).2.status = 204 ∧
      (stepM kw (runM kw s0 evs) 1000 (.password (pre .access ++ ['a']) none ['n'])).2 = refused := by decide

/-- **Only a sign-up of a new user makes a `signup` challenge.** In the design, every challenge flagged `signup`
after a step was flagged in the store before (same id and user), or is THIS step's sign-up challenge: the sign-up of
a new user `uid` on a free address, made with that user and its password written at this step. -/
theorem signup_flag_only_new_user {k : Cfg} (hk : k.G = guess) (hsf : k.startFlags = false) (s : S) (t : Time)
    (ev : Ev) :
    ∀ c ∈ (stepM k s t ev).1.chals, c.signup = true →
      (∃ c0 ∈ s.chals, c0.signup = true ∧ c0.row.id = c.row.id ∧ c0.user = c.user) ∨
      (∃ e p uid cid code, ev = .signup e p uid cid code ∧ userByEmail s e = none ∧ userOf s uid = none ∧
        c.row.id = cid ∧ c.user = some uid ∧ (⟨uid, e, false, some (p, s.serial)⟩ : User) ∈ (stepM k s t ev).1.users) := by
  have old : ∀ c ∈ s.chals, c.signup = true → (∃ c0 ∈ s.chals, c0.signup = true ∧ c0.row.id = c.row.id ∧
      c0.user = c.user) := fun c hc hs => ⟨c, hc, hs, rfl, rfl⟩
  have jl : ∀ (live : Chal → Bool) t cid code e p, ∀ c ∈ (judgeAll k.G live s.chals t cid code e p).1,
      ∃ c0 ∈ s.chals, c0.signup = c.signup ∧ c0.row.id = c.row.id ∧ c0.user = c.user := by
    intro live t cid code e p c hc
    simp only [judgeAll, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    refine ⟨c0, hc0, ?_⟩
    split <;> simp [hk, guess_id]
  have dl : ∀ u (cs : List Chal), ∀ c ∈ dropOpen k u cs, c ∈ cs := by
    intro u cs c hc; unfold dropOpen at hc; split at hc
    · exact hc
    · exact (List.mem_filter.1 hc).1
  intro c hc hs
  cases ev with
  | signup e p uid cid code =>
    simp only [stepM, doSignup] at hc ⊢
    split at hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact Or.inl (old c hc hs)
      · simp [newChal] at hc; subst hc; simp at hs
    · rename_i hn
      split at hc
      · exact Or.inl (old c hc hs)
      · rename_i hu
        rcases List.mem_append.1 hc with hc | hc
        · exact Or.inl (old c hc hs)
        · simp only [List.mem_singleton] at hc; subst hc
          refine Or.inr ⟨e, p, uid, cid, code, rfl, hn, ?_, rfl, rfl, ?_⟩
          · simpa using hu
          · simp [hn, hu]
  | start e p cid code =>
    simp only [stepM, doStart] at hc
    split at hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact Or.inl (old c hc hs)
      · simp [newChal, hsf] at hc; subst hc; simp at hs
    · exact Or.inl (old c hc hs)
  | code cid code e p np ba br cl =>
    simp only [stepM, doCode] at hc
    left
    split at hc
    · exact old c hc hs
    · split at hc
      · obtain ⟨c0, h0, h1, h2, h3⟩ := jl _ _ _ _ _ _ c hc; exact ⟨c0, h0, h1 ▸ hs, h2, h3⟩
      · split at hc
        · obtain ⟨c0, h0, h1, h2, h3⟩ := jl _ _ _ _ _ _ c hc; exact ⟨c0, h0, h1 ▸ hs, h2, h3⟩
        · split at hc
          · obtain ⟨c0, h0, h1, h2, h3⟩ := jl _ _ _ _ _ _ c hc; exact ⟨c0, h0, h1 ▸ hs, h2, h3⟩
          · rw [onWin_chals] at hc
            have hc' : c ∈ (judgeAll k.G (judgeable k s) s.chals t cid code e p).1 := by
              split at hc
              · exact dl _ _ c hc
              · exact hc
            obtain ⟨c0, h0, h1, h2, h3⟩ := jl _ _ _ _ _ _ c hc'; exact ⟨c0, h0, h1 ▸ hs, h2, h3⟩
  | login e p ba br =>
    simp only [stepM, doLogin] at hc
    left
    repeat' split at hc
    all_goals exact old c hc hs
  | password tok cur np =>
    simp only [stepM, doPassword] at hc
    left
    repeat' split at hc
    all_goals first | exact old c hc hs | exact old c (dl _ _ c hc) hs
  | email tok cur ne cid code =>
    simp only [stepM, doEmail] at hc
    left
    repeat' split at hc
    all_goals first
      | exact old c hc hs
      | (rcases List.mem_append.1 hc with hc | hc
         · exact old c hc hs
         · simp [newChal] at hc; subst hc; simp at hs)
  | pass q =>
    left
    cases q <;> exact old c hc hs

/-! ## Law 6: the current password or a fresh `auth_time` -/

theorem isFresh_iff {k : Cfg} {s : S} {t : Time} {m : Row} :
    isFresh k s t m = true ↔ m.kind ≠ .key ∧ ∃ a, authOf s.auth m.family = some a ∧ t ≤ a + k.fresh := by
  unfold isFresh authAt
  by_cases hk : m.kind = .key
  · simp [hk]
  · simp only [hk, ite_false, ne_eq, not_false_eq_true, true_and]
    cases authOf s.auth m.family <;> simp

/-- A key's Principal has no `auth_time`: a key is never fresh. -/
theorem key_never_fresh (k : Cfg) (s : S) (t : Time) {m : Row} (h : m.kind = .key) : isFresh k s t m = false := by
  simp [isFresh, authAt, h]

/-- **Law 6, password.** A password change changes the store only if the caller's token verifies, names a user, and
the caller gave that user's current password or the token's session is not a key and its `auth_time` is within
`fresh` of now. -/
theorem fresh_or_current {k : Cfg} {s : S} {t : Time} {tok : Token} {cur : Option Pw} {np : Pw}
    (h : (stepM k s t (.password tok cur np)).1 ≠ s) :
    ∃ m x, verify k.H s.tok t tok k.c.api = some m ∧ byActor s m.actor = some x ∧
      (curOk x cur = true ∨ (m.kind ≠ .key ∧ ∃ a, authOf s.auth m.family = some a ∧ t ≤ a + k.fresh)) := by
  simp only [stepM, doPassword] at h
  split at h
  · exact absurd rfl h
  · rename_i m hm
    split at h
    · exact absurd rfl h
    · rename_i x hx
      split at h
      · rename_i hg
        simp only [gate, Bool.or_eq_true] at hg
        exact ⟨m, x, hm, hx, hg.imp id isFresh_iff.1⟩
      · exact absurd rfl h

/-- **Law 6, email.** The same gate for an email change. -/
theorem fresh_or_current_email {k : Cfg} {s : S} {t : Time} {tok : Token} {cur : Option Pw} {ne : Email}
    {cid code : List Char} (h : (stepM k s t (.email tok cur ne cid code)).1 ≠ s) :
    ∃ m x, verify k.H s.tok t tok k.c.api = some m ∧ byActor s m.actor = some x ∧
      (curOk x cur = true ∨ (m.kind ≠ .key ∧ ∃ a, authOf s.auth m.family = some a ∧ t ≤ a + k.fresh)) := by
  simp only [stepM, doEmail] at h
  split at h
  · exact absurd rfl h
  · rename_i m hm
    split at h
    · exact absurd rfl h
    · rename_i x hx
      split at h
      · rename_i hg
        simp only [gate, Bool.or_eq_true] at hg
        exact ⟨m, x, hm, hx, hg.imp id isFresh_iff.1⟩
      · exact absurd rfl h

theorem stepRefresh_rows (c : Conf) (H : Token → Digest) (s : St) (t : Time) (conf : Bool) (tok ba br : Token) :
    (stepRefresh c H s t conf tok ba br).1.nextFam = s.nextFam ∧
    ∀ z ∈ (stepRefresh c H s t conf tok ba br).1.rows, (∀ w ∈ s.rows, w.digest ≠ z.digest) →
      ∃ r ∈ s.rows, r.digest = H tok ∧ r.kind = .refresh ∧ z.family = r.family ∧ z.kind ≠ .key := by
  have same : s.nextFam = s.nextFam ∧ ∀ z ∈ s.rows, (∀ w ∈ s.rows, w.digest ≠ z.digest) →
      ∃ r ∈ s.rows, r.digest = H tok ∧ r.kind = .refresh ∧ z.family = r.family ∧ z.kind ≠ .key :=
    ⟨rfl, fun z hz hn => absurd rfl (hn z hz)⟩
  unfold stepRefresh
  split
  · split
    · exact same
    · rename_i r hl
      obtain ⟨hr, hrd⟩ := lookup_some hl
      split
      · rename_i hal
        have hrk : r.kind = .refresh := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hal; exact hal.2
        split
        · split
          · refine ⟨rfl, fun z hz hn => ?_⟩
            simp only [revokeFams, List.mem_map] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            exact absurd ((keeps_revokeIn _ _).digest w).symm (hn w hw)
          · exact same
        · split
          · rename_i s' hrot
            unfold rotate rotateW at hrot
            simp only at hrot
            split_ifs at hrot with h1 h2
            cases hrot
            refine ⟨rfl, fun z hz hn => ?_⟩
            rcases List.mem_append.1 hz with hz | hz
            · simp only [List.mem_map] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              exact absurd ((keeps_markUsed _ _).digest w).symm (hn w hw)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl
              · exact ⟨r, hr, hrd, hrk, rfl, by simp [mk]⟩
              · exact ⟨r, hr, hrd, hrk, rfl, by simp [mk]⟩
          · exact same
      · exact same
  · exact same

/-- **`refresh_keeps_auth_time`.** In the design, a refresh changes no `auth_time` and creates no family; every row
it adds is of the presented refresh token's family and is not a key. -/
theorem refresh_keeps_auth_time {k : Cfg} (hk : k.refreshAuth = false) (s : S) (t : Time) (tok ba br : Token) :
    (stepM k s t (.pass (.refresh tok ba br))).1.auth = s.auth ∧
    (stepM k s t (.pass (.refresh tok ba br))).1.tok.nextFam = s.tok.nextFam ∧
    ∀ z ∈ (stepM k s t (.pass (.refresh tok ba br))).1.tok.rows, (∀ w ∈ s.tok.rows, w.digest ≠ z.digest) →
      ∃ r ∈ s.tok.rows, r.digest = k.H tok ∧ r.kind = .refresh ∧ z.family = r.family ∧ z.kind ≠ .key := by
  have e : (stepM k s t (.pass (.refresh tok ba br))).1.tok = (stepRefresh k.c k.H s.tok t false tok ba br).1 := rfl
  rw [e]
  exact ⟨by simp [stepM, doPass, hk], stepRefresh_rows k.c k.H s.tok t false tok ba br⟩

/-- A stale session stays stale through a refresh: a new row's freshness is its parent refresh token's. -/
theorem stale_stays_stale {k : Cfg} (hk : k.refreshAuth = false) (s : S) (t t' : Time) (tok ba br : Token) {z : Row}
    (hz : z ∈ (stepM k s t (.pass (.refresh tok ba br))).1.tok.rows) (hn : ∀ w ∈ s.tok.rows, w.digest ≠ z.digest) :
    ∃ r ∈ s.tok.rows, r.digest = k.H tok ∧
      isFresh k (stepM k s t (.pass (.refresh tok ba br))).1 t' z = isFresh k s t' r := by
  obtain ⟨ha, -, hr⟩ := refresh_keeps_auth_time hk s t tok ba br
  obtain ⟨r, hrm, hrd, hrk, hf, hzk⟩ := hr z hz hn
  refine ⟨r, hrm, hrd, ?_⟩
  simp only [isFresh, authAt, hzk, hrk, ite_false, reduceCtorEq, ha, hf]

/-- Bob (signed up and verified, password `pb`) logs in at 2: a new session family, `auth_time` 2. -/
def bobIn : List (Time × Ev) := bobSigned ++ [(2, .login ['b'] ['p', 'b'] ['a'] ['b'])]

/-- Control: a refresh that stamps `auth_time := now`. A thief holding Bob's refresh token rotates it at 1000 (the
session's `auth_time` 0 is stale) and changes the password without the current one; the design refuses. -/
theorem refresh_resetting_auth_time :
    let kw : Cfg := { k0 with refreshAuth := true }
    let evs : List (Time × Ev) := bobIn ++ [(1000, .pass (.refresh (pre .refresh ++ ['b']) ['c'] ['d']))]
    (stepM kw (runM kw s0 evs) 1000 (.password (pre .access ++ ['c']) none ['m'])).2.status = 204 ∧
      (stepM k0 (runM k0 s0 evs) 1000 (.password (pre .access ++ ['c']) none ['m'])).2 = refused ∧
      (stepM k0 (runM k0 s0 bobIn) 10 (.password (pre .access ++ ['a']) none ['m'])).2.status = 204 := by decide

/-! ## Law 7: the mail after commit -/

/-- A transaction of a request: the challenge rows it inserts, and the challenge it mails. -/
structure Tx where
  writes : List Chal
  mail : Option (List Char)

inductive Out
  | commit
  | abort
  deriving DecidableEq

/-- The requests in their order: each transaction commits or aborts, and the process may crash after a commit and
before that request's goroutine mails (`crash`). The design (`inTx = false`) starts the goroutine after COMMIT
returned; the control (`inTx = true`) sends inside the transaction, before its outcome. -/
def exec (inTx : Bool) : List Chal → List (Tx × Out × Bool) → List Chal × List (List Char)
  | db, [] => (db, [])
  | db, (x, o, crash) :: rest =>
    let db' := if o = .commit then db ++ x.writes else db
    let m := if inTx || (decide (o = .commit) && !crash) then x.mail.toList else []
    ((exec inTx db' rest).1, m ++ (exec inTx db' rest).2)

theorem exec_grows : ∀ (db : List Chal) (rs : List (Tx × Out × Bool)), ∀ c ∈ db, c ∈ (exec false db rs).1
  | _, [], _, h => h
  | db, (x, o, cr) :: rs, c, h => by
    simp only [exec]
    apply exec_grows
    split
    · exact List.mem_append_left _ h
    · exact h

/-- **Law 7, the mail after commit.** In the design, every mail sent names the challenge of a transaction that
COMMITTED and did not crash before its goroutine; if each transaction writes the challenge it mails, the challenge is
in the stored rows. -/
theorem mail_after_commit : ∀ (db : List Chal) (rs : List (Tx × Out × Bool)), ∀ i ∈ (exec false db rs).2,
    ∃ x, (x, Out.commit, false) ∈ rs ∧ x.mail = some i ∧
      ((∀ y ∈ rs, ∀ j, y.1.mail = some j → ∃ c ∈ y.1.writes, c.row.id = j) →
        ∃ c ∈ (exec false db rs).1, c.row.id = i)
  | _, [], i, h => by simp [exec] at h
  | db, (x, o, cr) :: rs, i, h => by
    simp only [exec] at h ⊢
    rcases List.mem_append.1 h with h | h
    · split at h
      · rename_i hc
        simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hm : x.mail = some i := by cases hx : x.mail <;> simp_all
        refine ⟨x, List.mem_cons_self, hm, fun hw => ?_⟩
        obtain ⟨c, hc, hci⟩ := hw (x, .commit, false) List.mem_cons_self i hm
        exact ⟨c, exec_grows _ rs c (by simp [hc]), hci⟩
      · simp at h
    · obtain ⟨y, hy, hym, hw⟩ := mail_after_commit _ rs i h
      exact ⟨y, List.mem_cons_of_mem _ hy, hym, fun hw' => hw fun z hz => hw' z (List.mem_cons_of_mem _ hz)⟩

/-- A crash changes no stored row: the store is the one of the same run with no crash. -/
theorem crash_keeps_store : ∀ (db : List Chal) (rs : List (Tx × Out × Bool)),
    (exec false db rs).1 = (exec false db (rs.map fun r => (r.1, r.2.1, false))).1
  | _, [] => rfl
  | db, (x, o, cr) :: rs => by simp only [exec, List.map_cons]; exact crash_keeps_store _ rs

/-- A crash loses at most its own mail: the run with no crash sends at most one mail more per crash. -/
theorem crash_loses_one : ∀ (db : List Chal) (rs : List (Tx × Out × Bool)),
    (exec false db (rs.map fun r => (r.1, r.2.1, false))).2.length ≤
      (exec false db rs).2.length + rs.countP (fun r => r.2.2)
  | _, [] => by simp [exec]
  | db, (x, o, cr) :: rs => by
    have ih := crash_loses_one (if o = .commit then db ++ x.writes else db) rs
    have hle : x.mail.toList.length ≤ 1 := by cases x.mail <;> simp
    simp only [exec, List.map_cons, List.length_append, List.countP_cons]
    by_cases ho : o = .commit <;> cases cr <;> simp [ho] at ih ⊢ <;> omega

/-- Control: the mail sent inside the transaction. The transaction that inserts challenge `c` aborts; its code is
mailed for a challenge that is in no stored row. The design mails nothing. -/
theorem mail_in_tx_sends_rolled_back :
    let rs : List (Tx × Out × Bool) := [(⟨[ch0], some ['c']⟩, .abort, false)]
    exec true [] rs = ([], [['c']]) ∧ exec false [] rs = ([], []) := by decide


/-! ## The send of a code stays SERIALIZABLE

`POST /otp` is ONE statement (`otpSQL`): it reads the user of the address (`email_key = $3`, can act, for a verify
not yet verified) and inserts a challenge bound to that user. At READ COMMITTED the read is of the statement's
snapshot and the insert lands after any transaction that committed meanwhile. A change of the user's address (or a
reset, a pre-hijack clear, a password change) deletes the user's open challenges by a predicate (`dropOpen`); a
challenge inserted after that delete, bound to the user through the OLD address, survives it. Under SERIALIZABLE the
send (it reads the user row the change writes) and the change (its predicate read of the challenges misses the
insert) form a cycle of two rw-antidependencies: one aborts, and the retried send no longer finds the user at the old
address. A user is `(id, address)`; a challenge `(user, address, open)`. -/

/-- The send: a challenge for the address `e`, bound to the user `users` has at that address (none: no user). -/
def sendBind (users : List (Nat × Nat)) (e : Nat) : Option Nat := (users.find? (·.2 == e)).map (·.1)

/-- A change of user `u`'s address to `e'`: the address swapped, the user's open challenges closed (`dropOpen`). -/
def changeAddr (u e' : Nat) (st : List (Nat × Nat) × List (Option Nat × Nat × Bool)) :
    List (Nat × Nat) × List (Option Nat × Nat × Bool) :=
  (st.1.map fun x => if x.1 = u then (u, e') else x,
   st.2.map fun c => if c.1 = some u then (c.1, c.2.1, false) else c)

/-- **rc_send_survives_change** (control). User `1` at address `10` changes it to `20`. A send for `10`
at READ COMMITTED read the user before the change committed and inserts after it: an OPEN challenge bound to user `1`
for the old address `10` is left, which a success acts on (`otp_bound`: on the row's user, whoever presents it), so the
holder of the old mailbox can reset the account after the change (`change_keeping_old_challenges`' guarantee lost).
Both serial orders leave none: send then change (the change closes it), change then send (the send binds no user). So
the send keeps SERIALIZABLE; a `FOR SHARE` of the user row does not repair it, since the change's predicate delete
reads its own older snapshot. -/
theorem rc_send_survives_change :
    let st0 : List (Nat × Nat) × List (Option Nat × Nat × Bool) := ([(1, 10)], [])
    let rc := (changeAddr 1 20 st0).2 ++ [(sendBind st0.1 10, 10, true)]
    let sendFirst := (changeAddr 1 20 (st0.1, st0.2 ++ [(sendBind st0.1 10, 10, true)])).2
    let changeFirst := (changeAddr 1 20 st0).2 ++ [(sendBind (changeAddr 1 20 st0).1 10, 10, true)]
    rc = [(some 1, 10, true)] ∧ sendFirst = [(some 1, 10, false)] ∧ changeFirst = [(none, 10, true)] := by
  decide

end Z0laws.Otp

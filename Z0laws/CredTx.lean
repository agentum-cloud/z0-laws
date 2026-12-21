import Mathlib.Tactic
import Z0laws.Offboard
import Z0laws.Kinds

/-!
# CredTx: a write a credential or a session licenses reads it in its own transaction

The races: RACE-1 (high), RACE-2 and RACE-3, found by probes at z0 8025c025.

> (principle) a write that a credential or a session licenses reads that credential or session in its own
> transaction. A passkey login (passkey.go:593-601) and `issueCode` (authorize.go:498) already do this.

> (RACE-1) `checkLogin` returns the hash it checked. `issueLogin` ... reads `EXISTS (SELECT 1 FROM password WHERE
> user_id = $1 AND hash = $2)` first in its Do. False means `errCannotAct`, the same 401. The rehash moves after the
> issue. Not cut S: that ends the changer's own family.
> (RACE-2) `browserLive(...)` first in the Do ... Not live means `errNotAllowed`. Take actor, amr and auth_time from that
> row. The same goes first in `stepUp`'s transaction. (RACE-3) Use `cl` [for `consentKind` and `recordScopes`].

Model. On top of `Offboard` (its store `OSt`: Tokens' rows, the `Aux` rows: browser sessions, pending steps, codes,
grants; the marks and cuts; `credReset`; its Verifier `authTok` and `authAux`). Added (`PSt`): each user's live
password row (`pw`, the hash), a counter of hashes (`nextH`: a set writes a fresh one, argon2id with a random salt),
the ghost licences (`lic`: each session a password login made, its user and the hash its issue was licensed by), the
browser sessions' columns (`bss`: user, `amr`, `auth_time`, written once at the login's INSERT), the clients (`cls`:
ceiling, allowed scopes), the consents' records (`gms`), each user's `rehashed_from` (`prev`) and the live email
codes (`codes`, numbered from the same counter). An event is one committed SERIALIZABLE transaction and
`prun` runs them in their serial order. Events: `off` (any Offboard transaction: a passkey login, a refresh, a mint,
a revoke, disable, enable, `end_sessions`, a factor reset, a collection, the prune); `login h out` (the issue of a
login: a pair, a browser session or a pending second step, `h` the hash its check read; `none` a passkey's); `mail`, `codeSpend` and `codeLogin` (the email-code login, under the fix one transaction spends the code and issues); `change` (by the caller's
access token: Tokens' `change`, a credential cut, revokes every family of the user but the
caller's, keys and the applications' tokens included; every browser session, pending step and code of
the user ends, every live code of the user goes, `credReset`'s cut deletes the keys, grants and links, the new hash,
`rehashed_from` cleared, all or nothing); `reset` (Tokens' `reset`: every family, the same
ends, the new hash); `endCred` (the same with the password row deleted); `rehash` (a fresh hash, compare-and-set on
the old, `rehashed_from` the old); `logout`; `setClient`; `consent` (`writeGrant`: Offboard's `issue .grant` and the record); `stepUp`. The
designs (`PCfg`): `loginReads` (the fix: the issue reads the row, `licOk`) against today's split, which issues
whatever its earlier check read; `consentReads` (the fix: the consent and the step-up read the session live in their
transaction, `liveBs`, and the client's kind and scopes, `readCl`) against today's, which uses the request's reads
(`seen`, `scl`; the client row's existence is read live in both); `codeReads` (the fix) against today's split
email-code login; `rehashLink` (the issue also accepts the row a rehash made from the checked hash) against the hash
compare alone.

Laws.
- `cut_leaves_no_old_password_session` (RACE-1, the law): from a reachable store (`Wf`, `wf_run`, `wf_empty`), after a
  change, reset or `end_credentials` of `a` commits and ANY later run, every live session of `a` that a password or
  email-code login made (a token family, a browser session, a pending step) was licensed by a credential (a password
  row, the row a rehash made, an email code) written by that commit or later; the family a change keeps (the
  caller's) aside. `no_live_session_from_old_password` is the rule's sentence:
  no live session from the old hash.
- `checked_before_cut_issues_nothing` (RACE-1, the race): a login whose check read hash `h` at any time before such a
  commit, its issue after it, whatever ran between (logins, rehashes, other changes), writes nothing.
- `code_before_cut_issues_nothing` (the email code, the race): a code mailed before such a commit; its login after it
  writes nothing.
- `consent_reads_own_tx` (RACE-2 and RACE-3, the law): a record a consent adds was written from a browser session live
  at its commit (`authAux`, a browser row) and carries that row's user, `amr` and `auth_time`, scopes the client may
  have at that commit and the client's ceiling at that commit narrowed to a person's (`record_within`).
- `consent_needs_live`, `logout_then_consent_writes_nothing` (RACE-2, the race): a logout, any run, then a consent or
  a step-up from that session: no grant, no record, no pending step.
- `client_change_then_consent` (RACE-3, the race): a client changed, any run that does not change it again, then a
  consent: its record holds only scopes the changed client may have, at its changed ceiling.
- `change_ends_all_but_caller` (a password change keeps the cut): with the floor and the
  cut's delete (z0's design), after a password change of `a` by the caller's access token (family `f`) commits and ANY
  later run, no token family `a` had but `f` is live (another login, a key, an application's tokens) and no `Aux` row
  of `a` is live (a browser session, a pending step, a code, a grant, a link); every row of `f` is kept. So the
  `keep` of `Cut`, `After` and the RACE-1 laws is exactly the caller's family, as `revokeOthers`' `family <> $2`.
Witnesses: `change_cut_witness` (a change ends Alice's key, other login, browser session, pending step, code and
grant, and keeps the caller's family), `cut_witness` (the three cuts commit on a reachable store, sessions live before and dead after, the
caller's family kept and licensed by the old hash: the `keep` exception is load-bearing; a login with the new hash
issues), `rehash_keeps_concurrent_login` (with `rehashed_from` a login racing another's rehash issues; with
the hash compare alone it is refused; a reset clears `rehashed_from`), `split_consent_outlives_logout`'s last
two conjuncts (a consent from a live session writes its record). Controls: `split_login_outlives_cut` (probes RACE-1
and RACE-1b: today's split issues a family that authenticates after a change and after a reset, licensed by the old
hash, while a new login with the old password is refused; the fix writes nothing), `split_consent_outlives_logout`
(RACE-2: a live grant whose record carries the dead session's `amr` and `auth_time`, and a live pending step),
`split_consent_keeps_old_client` (RACE-3: the narrowed scope and the person kind stored),
`split_code_login_outlives_cut` (the split email-code login issues a family after a reset, licensed by a
code older than it; the fix writes nothing).

What the Go must satisfy (each a hypothesis or a statement of the model; the Go test list):
- [ ] `checkLogin` returns the stored hash it compared; the issue of a password login (`issueLogin`, under `loginPair`
  and `startBrowser`) reads, FIRST in its Do and before `pendingStep` and `enrolStep`, `EXISTS (SELECT 1 FROM password
  WHERE user_id = $1 AND deleted_at IS NULL AND (hash = $2 OR rehashed_from = sha256($2)))`; false is
  `errCannotAct`, the same 401 (`licOk`; the model's `prev` holds the replaced hash, the Go its digest: both are
  injective names of the same fresh hash);
- [ ] every password set writes a hash string never written before (a fresh random salt): the counter `nextH`;
- [ ] the rehash writes `rehashed_from = sha256(<the hash it replaced>)` in its compare-and-set (never the weak hash
  itself: its salt and parameters must not stay in the table); `setPassword` writes
  `rehashed_from = NULL`; `end_credentials` deletes the row (`rehash_keeps_concurrent_login`);
- [ ] the email-code login issues (`issueLogin`) inside `otpVerify`'s Do that spends the code, after its writes;
  `loginPair` is never called after that Do commits (`codeOk`, `code_before_cut_issues_nothing`);
- [ ] a change, a reset and `end_credentials` in ONE transaction: the row set or deleted, every other family of the
  user ended (access, refresh, browser, pending, codes: `revokeOthers`, `revokeClientTokens`, `end_credentials`; for a
  change every family but the caller's `family`, the applications' tokens included), the live email codes deleted
  (`deleteOpenCodes`, `end_credentials`), `credentials_changed_at` stamped (`credReset`) and the keys, grants and links
  deleted (`cutRows`), all or nothing (`pwTx`; `change_ends_all_but_caller`);
- [ ] a browser, pending or code row never shares a family with a login's access token (the model's `Aux` rows carry
  no family, so conjunct 2 of `change_ends_all_but_caller` ends every one of them, while the Go's `revokeOthers` keeps
  `family <> $2`): `newBrowser` draws a fresh family (browser.go:106), a pending row is its own family (session.go:594),
  a code carries `client_id`. Test: `revokeOthers` from a fresh browser login leaves no row of the caller's family but
  its access and refresh tokens;
- [ ] `writeGrant` reads `browserLive` first in its Do; not live is `errNotAllowed` with nothing written; the actor,
  `amr` and `auth_time` it writes are the live row's (`liveBs`, `record`); `consentKind` and `recordScopes` take the
  client `cl` read in the Do (`readCl`); the Do's principal, given before the Do, is refused unless the live row's
  actor equals it and `consentKind(cl, live.kind)` equals its kind;
- [ ] `stepUp` reads `browserLive` first in its transaction and passes the live row's actor and `amr` to `pendingStep`;
  not live answers as a dead session (`consent_needs_live`);
- [ ] the issue, the change, the reset and `end_credentials` are SERIALIZABLE (retried on 40001/40P01), so the
  committed ones are a serial order (`prun`): the issue reads the password row the change writes, and the change's
  ends read by predicate the token rows the issue inserts, so two that overlap cannot both commit unserialized.
- [ ] the lock on the user's row (`FOR NO KEY UPDATE`), taken first by the verify of a code (`otpVerify`'s `lockSQL`),
  by `lockUser` (the factor writes) and, the same lock with their own SQL, by the account's changes and an
  invitation's accept, is not in the model, and no law here needs it: every law holds for every serial order of
  committed SERIALIZABLE transactions, wherever the lock and the snapshot fall. PostgreSQL takes a SERIALIZABLE transaction's snapshot at its first query or data-modifying
  statement (a `SET LOCAL` or a `LOCK TABLE` takes none), before that statement waits for a row lock, so no row lock
  can precede the snapshot, whichever statement comes first: a waiter whose locked row the holder updated gets 40001
  when the holder commits and runs again with a new snapshot (one 40001 per such holder in a queue of them); one whose
  row the holder only locked goes on, and SSI judges the rest. A lock that does precede the snapshot is a `LOCK TABLE`
  (a global lock, not allowed without the owner's word) or a session advisory lock taken before `BEGIN` (it must
  survive a pooled connection): neither is used. The lock turns two writers of one user into a wait and a 40001 in
  place of a deadlock found after `deadlock_timeout`: liveness, not safety. A mint takes no lock on the user's row,
  so a reset that loses to a racing mint aborts on SSI's read-write conflict (its ends read by predicate the token
  rows the mint inserts) whatever the lock's place: it is retried, a matter of the retry budget only.

Not modelled: the argon2 comparison (`h` is the hash the check matched; a wrong password never gets one); the
throttle; who may consent (`mayConsent`, the engine's rows: `OAuth`); the scopes a code carries (`OAuth`,
`reconsider`); the completion of a pending step (an unconditioned login here, as in `Offboard`: that a dead pending
step issues nothing is a Go test); expiry; the Do's principal (the model judges no row: the check of the principal
against the live row is a Go test); a spend whose issue is refused is rolled back in Go (here the code is spent: a
liveness difference only); the login of a reset or of a proof of an address (the cut, then the issue, in one Do:
its session is made after the cut, licensed by a code mailed before it; read as a statement about the Go,
`cut_leaves_no_old_password_session` speaks of logins in their own transactions only, and that one is a Go test);
the logout's READ COMMITTED (an end only ends: a consent that read the
session live before the logout's commit is serialized before it).
-/

namespace Z0laws.CredTx

open Z0laws.Tokens Z0laws.Offboard

abbrev PKind := Kinds.Kind

/-! ## Model -/

/-- A browser session's columns (`token` of kind `browser`): its id (the Aux id, its digest), user, methods (`amr`) and
login instant (`auth_time`), written once by the INSERT of its login (`newBrowser`); no statement updates them. -/
structure Bs where
  id : Nat
  user : Actor
  amr : List Nat
  authTime : Time
  deriving DecidableEq

/-- A client row as a consent reads it: id, ceiling, allowed scopes. -/
structure Cl where
  id : Nat
  ceil : PKind
  allowed : List Scope
  deriving DecidableEq

/-- A consent's record (`oauth_grants`): the grant, its person, client, scopes, `consent_kind`, `consent_amr`,
`consent_auth_time`; `bs` is a ghost, the browser session it was given from. -/
structure GM where
  gid : Nat
  user : Actor
  client : Nat
  scopes : List Scope
  kind : PKind
  amr : List Nat
  authTime : Time
  bs : Nat
  deriving DecidableEq

/-- A session a login made: a Tokens family (a pair, `loginPair`) or an `Aux` row (a browser session, `startBrowser`;
a pending second step, `pendingStep`). -/
inductive Lic
  | fam (f : Family)
  | aux (i : Nat)
  deriving DecidableEq

/-- Ghost: a session a password login issued, its user, and the hash of the password row its issue was licensed by
(the hash its check read). -/
structure LicE where
  x : Lic
  user : Actor
  h : Nat
  deriving DecidableEq

/-- The store: Offboard's store, each user's live password row (`pw`, its hash), the next fresh hash, the ghost
licences, the browser sessions' columns, the clients and the consents' records. -/
structure PSt where
  o : OSt
  pw : Actor → Option Nat
  /-- A hash is fresh: argon2id with a random salt, so no set (change, reset, rehash) writes a hash that was ever
  written before. The model numbers them. -/
  nextH : Nat
  lic : List LicE
  bss : List Bs
  cls : List Cl
  gms : List GM
  /-- `rehashed_from`: the hash a rehash replaced (the same password); a set or a delete clears it. -/
  prev : Actor → Option Nat
  /-- The live email codes (`otp`, `used_at IS NULL`), each numbered from the same counter (a fresh code), and its
  user. -/
  codes : Nat → Option Actor

/-- The deploy and the designs. -/
structure PCfg where
  g : OCfg
  /-- The fix (RACE-1): the issue of a password login reads the password row in its own transaction and refuses
  unless its hash is the one the check compared. `false`: today's split (the check's read, then an issue that never
  reads the password again). -/
  loginReads : Bool := true
  /-- The fix (RACE-2, RACE-3): a consent and a step-up read the browser session (live) and the client in their own
  transaction. `false`: today's (the session and the client's kind and scopes as the request read them on the pool;
  the client row's existence is read live already). -/
  consentReads : Bool := true
  /-- The fix: the email-code login issues in the transaction that spends its code (`otpVerify`'s
  Do). `false`: today's (the code spent in one Do, the session issued by `loginPair` in a second). -/
  codeReads : Bool := true
  /-- The fix: the issue also accepts the row a rehash made from the checked hash
  (`rehashed_from = $2`). `false`: the hash compare alone, which a concurrent login's rehash breaks. -/
  rehashLink : Bool := true

/-- What a login's one transaction issues. -/
inductive Out
  | pair (u : Uuid) (sc : List Scope) (au : List Aud) (ba br : Token) (τ : Time)
  | browser (b : Bs) (τ : Time)
  | pending (a : Actor) (i : Nat) (τ : Time)

def Out.actor : Out → Actor
  | .pair u _ _ _ _ _ => userActor u
  | .browser b _ => b.user
  | .pending a _ _ => a

/-- One committed transaction. -/
inductive PEv
  /-- Any other transaction of `Offboard` (disable, enable, end_sessions, factor reset, a Tokens event: a passkey's
  login, a refresh, a mint, a revoke; a link; the collection; the prune). -/
  | off (e : OEv)
  /-- The issue of a password login: `h` the hash the password check read. `none`: a login whose credential is read in
  the issuing transaction already, a passkey (`passkey.go:593-601`); the email code is NOT this class, it is
  `codeLogin`. -/
  | login (h : Option Nat) (out : Out)
  /-- An email code mailed to `a` (`otp`). -/
  | mail (a : Actor)
  /-- The code `k` spent with no issue in the same transaction: today's first Do of `otpVerify` (or a spend whose
  issue failed). -/
  | codeSpend (k : Nat)
  /-- The email-code login with code `k`: under the fix one transaction spends the code and issues (`issueLogin` in
  `otpVerify`'s Do); under today's split it is the second transaction, the issue of `loginPair` alone, after a
  `codeSpend`. -/
  | codeLogin (k : Nat) (out : Out)
  /-- `POST /users/{id}/change_password` by the caller's access token `tok`. -/
  | change (tok : Token)
  /-- A password reset (`end_credentials` and `setPassword`). -/
  | reset (u : Uuid)
  /-- `end_credentials` with a proof of the address: every token ended, the password row deleted. -/
  | endCred (u : Uuid)
  /-- `rehash`: `UPDATE password SET hash = <fresh> WHERE user_id = a AND hash = h`, the same password. -/
  | rehash (a : Actor) (h : Nat)
  /-- `endBrowserSQL`: the end of one browser session. -/
  | logout (i : Nat)
  /-- A client row created or changed (its ceiling, its allowed scopes). -/
  | setClient (c : Cl)
  /-- `writeGrant` from browser session `i` for client `cid`, grant id `gid`, the asked scopes, at `τ`; `seen` and
  `scl` are the session and the client as the request read them on the pool before the transaction. -/
  | consent (i cid gid : Nat) (sc : List Scope) (τ : Time) (seen : Bs) (scl : Cl)
  /-- `stepUp`: a pending second step `j` for the user of browser session `i`; `seen` the session as read before. -/
  | stepUp (i j : Nat) (τ : Time) (seen : Bs)

def findAux (o : OSt) (i : Nat) : Option Aux := o.aux.find? (fun x => decide (x.id = i))
def bsOf (s : PSt) (i : Nat) : Option Bs := s.bss.find? (fun b => decide (b.id = i))
def clOf (s : PSt) (c : Nat) : Option Cl := s.cls.find? (fun x => decide (x.id = c))
def gmOf (s : PSt) (gid : Nat) : Option GM := s.gms.find? (fun m => decide (m.gid = gid))

def isBrowser (o : OSt) (i : Nat) : Bool := ((findAux o i).map (fun x => decide (x.kind = .browser))).getD false

/-- `browserLive` in the transaction: the row live (Offboard's `authAux`: not ended, made above the user's cut S, a
user who can act), a browser session, and its columns. -/
def liveBs (G : PCfg) (s : PSt) (i : Nat) : Option Bs :=
  if authAux G.g s.o i && isBrowser s.o i then bsOf s i else none

/-- The session a consent or a step-up uses: read in its own transaction (the fix) or as the request read it. -/
def readBs (G : PCfg) (s : PSt) (i : Nat) (seen : Bs) : Option Bs :=
  if G.consentReads then liveBs G s i else some seen

/-- The client a consent uses: its row is read live (found or not, both designs); its kind and scopes are this
transaction's (the fix, `cl`) or the request's (`c`). -/
def readCl (G : PCfg) (s : PSt) (cid : Nat) (scl : Cl) : Option Cl :=
  (clOf s cid).map (fun cl => if G.consentReads then cl else scl)

/-- An `Aux` row of a fresh id for a user who can act: Offboard's `issue` appends it. -/
def auxNew (g : OCfg) (o : OSt) (a : Actor) (i : Nat) : Bool := !refused g o a && (findAux o i).isNone

/-- Offboard's `issue .grant` writes: the user can act, the consent is above `cutK`, and the id is fresh or a live
grant of the same user (a widen). -/
def grantWrites (g : OCfg) (o : OSt) (a : Actor) (gid : Nat) (τ : Time) : Bool :=
  !refused g o a && !grantAtCut g o .grant a τ &&
    match findAux o gid with
    | none => true
    | some x => decide (x.kind = .grant ∧ x.user = a ∧ x.dead = false)

/-- An end in place of the rows `p` picks. -/
def endAux (p : Aux → Bool) (x : Aux) : Aux := if p x then { x with dead := true } else x

/-- The issue's guard on the password row: a password login's issue (the fix) needs the row's hash to be the one
checked. -/
def licOk (G : PCfg) (s : PSt) (a : Actor) : Option Nat → Bool
  | none => true
  | some h => !G.loginReads || decide (s.pw a = some h) ||
      (G.rehashLink && (s.pw a).isSome && decide (s.prev a = some h))

/-- The email-code login's guard: the code is live and its user's, read (and spent) in the issuing transaction. -/
def codeOk (G : PCfg) (s : PSt) (a : Actor) (k : Nat) : Bool := !G.codeReads || decide (s.codes k = some a)

/-- `deleteOpenCodes` and `end_credentials`: every live code of `a` goes. -/
def endCodes (a : Actor) (c : Nat → Option Actor) : Nat → Option Actor := fun k => if c k = some a then none else c k

def addLic (s : PSt) (x : Lic) (a : Actor) : Option Nat → List LicE
  | none => s.lic
  | some h => s.lic ++ [⟨x, a, h⟩]

/-- What the login writes: Offboard's login or `issue`, and the ghost licence when it issued. -/
def issueOut (G : PCfg) (s : PSt) (t : Time) (h : Option Nat) : Out → PSt
  | .pair u sc au ba br τ =>
    if (ostep G.g s.o t (.tok (.login u sc au ba br) .login τ)).tk.nextFam = s.o.tk.nextFam then
      { s with o := ostep G.g s.o t (.tok (.login u sc au ba br) .login τ) }
    else { s with o := ostep G.g s.o t (.tok (.login u sc au ba br) .login τ),
                  lic := addLic s (.fam s.o.tk.nextFam) (userActor u) h }
  | .browser b τ =>
    if auxNew G.g s.o b.user b.id then
      { s with o := ostep G.g s.o t (.issue .browser b.user b.id τ), lic := addLic s (.aux b.id) b.user h,
               bss := s.bss ++ [b] }
    else s
  | .pending a i τ =>
    if auxNew G.g s.o a i then { s with o := ostep G.g s.o t (.issue .pending a i τ), lic := addLic s (.aux i) a h }
    else s

/-- `revokeOthers`, `revokeClientTokens` and `end_credentials` on the `Aux` rows: every browser session, pending step
and code of `a` ends (a grant is the cut's). -/
def endUser (a : Actor) (o : OSt) : OSt :=
  { o with aux := o.aux.map (endAux (fun x => decide (x.user = a ∧ x.kind ≠ .grant))) }

/-- The stamp of the credential change raised (`credReset`). -/
def cutState (g : OCfg) (a : Actor) (t : Time) (o : OSt) : OSt := { o with stamp := raise g o o.stamp a t }

/-- The password row a credential write leaves: a fresh hash (`setPassword`), or none (`end_credentials` with a
proof deletes it). -/
def newPw (s : PSt) (set : Bool) : Option Nat := if set then some s.nextH else none

/-- A change's or a reset's one transaction after its Tokens part `o1`: the other sessions ended, the stamp raised,
the cut's delete, the new password row; all or nothing (`setPassword` needs a user who can act, the cut's delete
refused refuses the whole). -/
def pwTx (G : PCfg) (s : PSt) (t : Time) (a : Actor) (set : Bool) (o1 : OSt) : PSt :=
  if canAct s.o a && cutOk G.g (cutState G.g a t (endUser a o1)) a then
    { s with o := cutDel G.g (cutState G.g a t (endUser a o1)) a t, pw := Function.update s.pw a (newPw s set),
             nextH := s.nextH + 1, prev := Function.update s.prev a none, codes := endCodes a s.codes }
  else s

def oldScopes (s : PSt) (gid : Nat) : List Scope := ((gmOf s gid).map (·.scopes)).getD []

/-- The consent's record. -/
def record (s : PSt) (i cid gid : Nat) (sc : List Scope) (b : Bs) (cl : Cl) : GM :=
  ⟨gid, b.user, cid, (oldScopes s gid ++ sc).filter (fun x => decide (x ∈ cl.allowed)), Kinds.meet cl.ceil .person,
    b.amr, b.authTime, i⟩

def pstep (G : PCfg) (s : PSt) (t : Time) : PEv → PSt
  | .off e => { s with o := ostep G.g s.o t e }
  | .login h out => if licOk G s out.actor h then issueOut G s t h out else s
  | .mail a => { s with codes := Function.update s.codes s.nextH (some a), nextH := s.nextH + 1 }
  | .codeSpend k => { s with codes := Function.update s.codes k none }
  | .codeLogin k out =>
    if codeOk G s out.actor k then { issueOut G s t (some k) out with codes := Function.update s.codes k none } else s
  | .change tok =>
    match authTok G.g s.o t tok G.g.c.api with
    | some m => if m.kind = .access then pwTx G s t m.actor true (okTok G.g s.o 0 t (.change tok) .login) else s
    | none => s
  | .reset u => pwTx G s t (userActor u) true (okTok G.g s.o 0 t (.reset u) .login)
  | .endCred u => pwTx G s t (userActor u) false (okTok G.g s.o 0 t (.reset u) .login)
  | .rehash a h =>
    if s.pw a = some h then
      { s with pw := Function.update s.pw a (some s.nextH), nextH := s.nextH + 1, prev := Function.update s.prev a (some h) }
    else s
  | .logout i =>
    { s with o := { s.o with aux := s.o.aux.map (endAux (fun x => decide (x.id = i ∧ x.kind = .browser))) } }
  | .setClient c => { s with cls := c :: s.cls.filter (fun x => decide (x.id ≠ c.id)) }
  | .consent i cid gid sc τ seen scl =>
    match readBs G s i seen, readCl G s cid scl with
    | some b, some cl =>
      if grantWrites G.g s.o b.user gid τ then
        { s with o := ostep G.g s.o t (.issue .grant b.user gid τ),
                 gms := s.gms.filter (fun m => decide (m.gid ≠ gid)) ++ [record s i cid gid sc b cl] }
      else s
    | _, _ => s
  | .stepUp i j τ seen =>
    match readBs G s i seen with
    | some b => if auxNew G.g s.o b.user j then { s with o := ostep G.g s.o t (.issue .pending b.user j τ) } else s
    | none => s

def prun (G : PCfg) : PSt → List (Time × PEv) → PSt
  | s, [] => s
  | s, (t, e) :: es => prun G (pstep G s t e) es

/-- The password change or reset `P` at `s`: its user, and the family it keeps (the caller's, for a change). -/
def pwOf (G : PCfg) (s : PSt) (t : Time) : PEv → Option (Actor × Option Family)
  | .reset u => some (userActor u, none)
  | .endCred u => some (userActor u, none)
  | .change tok =>
    match authTok G.g s.o t tok G.g.c.api with
    | some m => if m.kind = .access then some (m.actor, some m.family) else none
    | none => none
  | _ => none

/-- A session is live: a token of the family authenticates (Offboard's Verifier), or the `Aux` row is live. -/
def Live (G : PCfg) (s : PSt) (t : Time) : Lic → Prop
  | .fam f => ∃ tok au r, authTok G.g s.o t tok au = some r ∧ r.family = f
  | .aux i => authAux G.g s.o i = true

/-! ## Frames -/

abbrev MStar (c : Conf) (H : Token → Digest) := Relation.ReflTransGen (Moves c H)

theorem inv_star {c : Conf} {H : Token → Digest} {s s' : St} (hs : Inv c H s) (h : MStar c H s s') : Inv c H s' := by
  induction h with
  | refl => exact hs
  | tail _ m ih => exact inv_moves ih m

theorem dead_star {c : Conf} {H : Token → Digest} {fs : List Family} {s s' : St} (hd : Dead fs s)
    (h : MStar c H s s') : Dead fs s' := by
  induction h with
  | refl => exact hd
  | tail _ m ih => exact (dead_moves ih m).1

theorem persist_star {c : Conf} {H : Token → Digest} {s s' : St} (h : MStar c H s s') {z : Row} (hz : z ∈ s.rows) :
    ∃ z' ∈ s'.rows, z'.family = z.family ∧ z'.actor = z.actor ∧ z'.kind = z.kind := by
  induction h with
  | refl => exact ⟨z, hz, rfl, rfl, rfl⟩
  | tail _ m ih =>
    obtain ⟨z1, hz1, h1, h2, h3⟩ := ih
    obtain ⟨z2, hz2, -, h5, h6, h7⟩ := persist2 m hz1
    exact ⟨z2, hz2, h5.trans h1, h6.trans h2, h7.trans h3⟩

theorem pwTx_cases (G : PCfg) (s : PSt) (t : Time) (a : Actor) (set : Bool) (o1 : OSt) :
    pwTx G s t a set o1 = s ∨
      pwTx G s t a set o1 =
        { s with o := cutDel G.g (cutState G.g a t (endUser a o1)) a t, pw := Function.update s.pw a (newPw s set),
                 nextH := s.nextH + 1, prev := Function.update s.prev a none, codes := endCodes a s.codes } := by
  unfold pwTx; split
  · exact .inr rfl
  · exact .inl rfl

theorem pwTx_star (G : PCfg) {s : PSt} (t : Time) (a : Actor) (set : Bool) {o1 : OSt}
    (h1 : MStar G.g.c G.g.H s.o.tk o1.tk) : MStar G.g.c G.g.H s.o.tk (pwTx G s t a set o1).o.tk := by
  rcases pwTx_cases G s t a set o1 with h | h
  · rw [h]
  · rw [h]; exact h1.tail (cutDel_moves G.g (cutState G.g a t (endUser a o1)) a t)

theorem issueOut_star (G : PCfg) {s : PSt} (hs : Inv G.g.c G.g.H s.o.tk) (t : Time) (h : Option Nat) (out : Out) :
    MStar G.g.c G.g.H s.o.tk (issueOut G s t h out).o.tk := by
  cases out <;> simp only [issueOut] <;> split
  all_goals first | exact .refl | exact .single (ostep_moves G.g hs t _)

/-- A login's issue writes no credential, client or consent. -/
theorem issueOut_keeps (G : PCfg) (s : PSt) (t : Time) (h : Option Nat) (out : Out) :
    (issueOut G s t h out).pw = s.pw ∧ (issueOut G s t h out).nextH = s.nextH ∧ (issueOut G s t h out).prev = s.prev ∧
      (issueOut G s t h out).codes = s.codes ∧ (issueOut G s t h out).cls = s.cls ∧
      (issueOut G s t h out).gms = s.gms := by
  cases out <;> simp only [issueOut] <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pstep_star (G : PCfg) {s : PSt} (hs : Inv G.g.c G.g.H s.o.tk) (t : Time) :
    ∀ e, MStar G.g.c G.g.H s.o.tk (pstep G s t e).o.tk
  | .off e => .single (ostep_moves G.g hs t e)
  | .login h out => by
    simp only [pstep]; split
    · exact issueOut_star G hs t h out
    · exact .refl
  | .mail a => .refl
  | .codeSpend k => .refl
  | .codeLogin k out => by
    simp only [pstep]; split
    · exact issueOut_star G hs t _ out
    · exact .refl
  | .change tok => by
    simp only [pstep]; split
    · split
      · exact pwTx_star G t _ _ (.single (step_moves hs t (.change tok)))
      · exact .refl
    · exact .refl
  | .reset u => pwTx_star G t _ _ (.single (step_moves hs t (.reset u)))
  | .endCred u => pwTx_star G t _ _ (.single (step_moves hs t (.reset u)))
  | .rehash a h => by simp only [pstep]; split <;> exact .refl
  | .logout i => .refl
  | .setClient c => .refl
  | .consent i cid gid sc τ seen scl => by
    simp only [pstep]; split
    · split
      · exact .single (ostep_moves G.g hs t _)
      · exact .refl
    · exact .refl
  | .stepUp i j τ seen => by
    simp only [pstep]; split
    · split
      · exact .single (ostep_moves G.g hs t _)
      · exact .refl
    · exact .refl

theorem inv_step (G : PCfg) {s : PSt} (hs : Inv G.g.c G.g.H s.o.tk) (t : Time) (e : PEv) :
    Inv G.g.c G.g.H (pstep G s t e).o.tk := inv_star hs (pstep_star G hs t e)

/-! ### The `Aux` rows: each step keeps every row's id, user, kind, instant (a grant's aside) and end -/

/-- A map of the `Aux` rows that keeps what `AKeeps` keeps and never revives an ended row. -/
def KB (f : Aux → Aux) : Prop := AKeeps f ∧ ∀ x, x.dead = true → (f x).dead = true

theorem kb_gcAux (g : OCfg) (s : OSt) (b : Actor) : KB (gcAux g s b) :=
  ⟨akeeps_gcAux g s b, fun x h => by unfold gcAux; split <;> simp_all⟩

theorem kb_pkAux (s : OSt) (b : Actor) : KB (pkAux s b) :=
  ⟨akeeps_pkAux s b, fun x h => by unfold pkAux; split <;> simp_all⟩

theorem kb_widen (i : Nat) (τ : Time) : KB (widen i τ) :=
  ⟨akeeps_widen i τ, fun x h => by unfold widen; split <;> simp_all⟩

theorem kb_ite {f : Aux → Aux} (hf : KB f) (p : Aux → Bool) : KB (fun x => if p x then f x else x) :=
  ⟨akeeps_ite hf.1 p, fun x h => by dsimp only; split <;> [exact hf.2 x h; exact h]⟩

theorem kb_endAux (p : Aux → Bool) : KB (endAux p) :=
  ⟨fun x => by unfold endAux; split <;> simp, fun x h => by unfold endAux; split <;> simp_all⟩

theorem kb_comp {f g : Aux → Aux} (hf : KB f) (hg : KB g) : KB (g ∘ f) := by
  refine ⟨fun x => ?_, fun x h => hg.2 _ (hf.2 x h)⟩
  obtain ⟨a1, a2, a3, a4⟩ := hf.1 x
  obtain ⟨b1, b2, b3, b4⟩ := hg.1 (f x)
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun hk => (b4 (by rw [a3]; exact hk)).trans (a4 hk)⟩

theorem kb_id : KB id := ⟨fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ h => h⟩

/-- The three shapes of the `Aux` rows across a step. -/
def AShape (l l' : List Aux) : Prop := l' = l ∨ (∃ y, l' = l ++ [y]) ∨ ∃ f, KB f ∧ l' = l.map f

theorem ostep_shape (g : OCfg) (s : OSt) (t : Time) (e : OEv) : AShape s.aux (ostep g s t e).aux := by
  unfold AShape
  cases e
  case tok e o τ =>
    left; simp only [ostep]; split
    · split <;> rfl
    · rfl
  case issue k b i τ =>
    simp only [ostep]; split
    · exact .inl rfl
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · split
        · exact .inr (.inr ⟨_, kb_widen i τ, rfl⟩)
        · exact .inl rfl
  case confirm b τ => left; simp only [ostep]; split <;> rfl
  case gc b => exact .inr (.inr ⟨_, kb_gcAux g s b, rfl⟩)
  case prune b => exact .inr (.inr ⟨_, kb_pkAux s b, rfl⟩)
  case factorReset b =>
    simp only [ostep, cutTx, cutDel, partialDel]; (repeat' split)
    · exact .inr (.inr ⟨_, kb_pkAux _ b, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨_, kb_ite (kb_pkAux _ b) g.auxDel, rfl⟩)
    · exact .inl rfl
  case credReset b =>
    simp only [ostep, cutTx, cutDel, partialDel]; (repeat' split)
    · exact .inr (.inr ⟨_, kb_pkAux _ b, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨_, kb_ite (kb_pkAux _ b) g.auxDel, rfl⟩)
    · exact .inl rfl
  all_goals exact .inl rfl

theorem cutDel_aux (g : OCfg) (S : OSt) (b : Actor) (t : Time) :
    ∃ f, KB f ∧ (cutDel g S b t).aux = S.aux.map f := by
  unfold cutDel; split
  · exact ⟨_, kb_pkAux S b, rfl⟩
  · exact ⟨id, kb_id, (List.map_id _).symm⟩

theorem pwTx_shape (G : PCfg) (s : PSt) (t : Time) (a : Actor) (set : Bool) {o1 : OSt} (h1 : o1.aux = s.o.aux) :
    AShape s.o.aux (pwTx G s t a set o1).o.aux := by
  rcases pwTx_cases G s t a set o1 with h | h <;> rw [h]
  · exact .inl rfl
  · obtain ⟨f, hf, hfe⟩ := cutDel_aux G.g (cutState G.g a t (endUser a o1)) a t
    refine .inr (.inr ⟨f ∘ endAux (fun x => decide (x.user = a ∧ x.kind ≠ .grant)), kb_comp (kb_endAux _) hf, ?_⟩)
    rw [hfe]; simp only [cutState, endUser, h1, List.map_map]

theorem issueOut_shape (G : PCfg) (s : PSt) (t : Time) (h : Option Nat) (out : Out) :
    AShape s.o.aux (issueOut G s t h out).o.aux := by
  cases out <;> simp only [issueOut] <;> split
  all_goals first | exact .inl rfl | exact ostep_shape G.g s.o t _

theorem pstep_shape (G : PCfg) (s : PSt) (t : Time) : ∀ e, AShape s.o.aux (pstep G s t e).o.aux
  | .off e => ostep_shape G.g s.o t e
  | .login h out => by
    simp only [pstep]; split
    · exact issueOut_shape G s t h out
    · exact .inl rfl
  | .mail a => .inl rfl
  | .codeSpend k => .inl rfl
  | .codeLogin k out => by
    simp only [pstep]; split
    · exact issueOut_shape G s t _ out
    · exact .inl rfl
  | .change tok => by
    simp only [pstep]; split
    · split
      · exact pwTx_shape G s t _ _ rfl
      · exact .inl rfl
    · exact .inl rfl
  | .reset u => pwTx_shape G s t _ _ rfl
  | .endCred u => pwTx_shape G s t _ _ rfl
  | .rehash a h => by simp only [pstep]; split <;> exact .inl rfl
  | .logout i => .inr (.inr ⟨_, kb_endAux _, rfl⟩)
  | .setClient c => .inl rfl
  | .consent i cid gid sc τ seen scl => by
    simp only [pstep]; split
    · split
      · exact ostep_shape G.g s.o t _
      · exact .inl rfl
    · exact .inl rfl
  | .stepUp i j τ seen => by
    simp only [pstep]; split
    · split
      · exact ostep_shape G.g s.o t _
      · exact .inl rfl
    · exact .inl rfl

theorem track_shape {o o' : OSt} (h : AShape o.aux o'.aux) {i : Nat} {x : Aux} (ht : Track o i x) : Track o' i x := by
  obtain ⟨y, hy, h1, h2, h3⟩ := ht
  unfold Track
  rcases h with h | ⟨z, h⟩ | ⟨f, hf, h⟩ <;> rw [h]
  · exact ⟨y, hy, h1, h2, h3⟩
  · exact ⟨y, find_append_some _ _ hy, h1, h2, h3⟩
  · obtain ⟨-, k1, k2, k3⟩ := hf.1 y
    exact ⟨f y, by rw [find_id_map f (fun x => (hf.1 x).1) i, hy]; rfl, k1.trans h1, k2.trans h2,
      fun hk => (k3 (by rw [h2]; exact hk)).trans (h3 hk)⟩

/-- The `Aux` row `i` is ended. -/
def DeadA (o : OSt) (i : Nat) : Prop := ∃ y, findAux o i = some y ∧ y.dead = true

theorem deadA_shape {o o' : OSt} (h : AShape o.aux o'.aux) {i : Nat} (hd : DeadA o i) : DeadA o' i := by
  obtain ⟨y, hy, hyd⟩ := hd
  unfold DeadA findAux at *
  rcases h with h | ⟨z, h⟩ | ⟨f, hf, h⟩ <;> rw [h]
  · exact ⟨y, hy, hyd⟩
  · exact ⟨y, find_append_some _ _ hy, hyd⟩
  · exact ⟨f y, by rw [find_id_map f (fun x => (hf.1 x).1) i, hy]; rfl, hf.2 y hyd⟩

theorem deadA_step (G : PCfg) {s : PSt} (t : Time) (e : PEv) {i : Nat} (hd : DeadA s.o i) :
    DeadA (pstep G s t e).o i := deadA_shape (pstep_shape G s t e) hd

theorem deadA_auth (g : OCfg) {o : OSt} {i : Nat} (hd : DeadA o i) : authAux g o i = false := by
  obtain ⟨y, hy, hyd⟩ := hd
  unfold findAux at hy
  unfold authAux; rw [hy]; simp [hyd]

/-! ### The other fields -/

/-- A password row a step writes: none, or a fresh hash. -/
def Fresh (s : PSt) (v : Option Nat) : Prop := v = none ∨ v = some s.nextH

/-- What a step does to the credentials: the counter only rises; each password row is kept, or written fresh, or
deleted; each `rehashed_from` is kept, cleared, or the row's hash before the step; each code is kept, gone, or the
fresh one. -/
structure CredStep (s s' : PSt) : Prop where
  nh : s.nextH ≤ s'.nextH
  pw : ∀ b, s'.pw b = s.pw b ∨ (Fresh s (s'.pw b) ∧ s.nextH < s'.nextH)
  prev : ∀ b, s'.prev b = s.prev b ∨ s'.prev b = none ∨ s'.prev b = s.pw b
  codes : ∀ k, s'.codes k = s.codes k ∨ s'.codes k = none ∨ (k = s.nextH ∧ s.nextH < s'.nextH)

theorem credStep_same {s s' : PSt} (h1 : s'.nextH = s.nextH) (h2 : s'.pw = s.pw) (h3 : s'.prev = s.prev)
    (h4 : s'.codes = s.codes) : CredStep s s' :=
  ⟨h1.ge, fun _ => .inl (by rw [h2]), fun _ => .inl (by rw [h3]), fun _ => .inl (by rw [h4])⟩

theorem pwTx_fields (G : PCfg) (s : PSt) (t : Time) (a : Actor) (set : Bool) (o1 : OSt) :
    (pwTx G s t a set o1).lic = s.lic ∧ (pwTx G s t a set o1).bss = s.bss ∧ (pwTx G s t a set o1).cls = s.cls ∧
      (pwTx G s t a set o1).gms = s.gms ∧ CredStep s (pwTx G s t a set o1) := by
  rcases pwTx_cases G s t a set o1 with h | h <;> rw [h]
  · exact ⟨rfl, rfl, rfl, rfl, credStep_same rfl rfl rfl rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, ⟨Nat.le_succ _, fun b => ?_, fun b => ?_, fun k => ?_⟩⟩
    · by_cases hb : b = a
      · subst hb; refine .inr ⟨?_, Nat.lt_succ_self _⟩
        cases set <;> simp [Fresh, newPw]
      · exact .inl (by simp [hb])
    · by_cases hb : b = a
      · subst hb; exact .inr (.inl (by simp))
      · exact .inl (by simp [hb])
    · simp only [endCodes]; split
      · exact .inr (.inl rfl)
      · exact .inl rfl

theorem cred_step (G : PCfg) (s : PSt) (t : Time) (e : PEv) : CredStep s (pstep G s t e) := by
  cases e with
  | change tok =>
    simp only [pstep]; split
    · split
      · exact (pwTx_fields G s t _ _ _).2.2.2.2
      · exact credStep_same rfl rfl rfl rfl
    · exact credStep_same rfl rfl rfl rfl
  | reset u => exact (pwTx_fields G s t _ _ _).2.2.2.2
  | endCred u => exact (pwTx_fields G s t _ _ _).2.2.2.2
  | rehash a h =>
    simp only [pstep]; split
    · rename_i ha
      refine ⟨Nat.le_succ _, fun b => ?_, fun b => ?_, fun k => .inl rfl⟩
      · by_cases hb : b = a
        · subst hb; exact .inr ⟨.inr (by simp), Nat.lt_succ_self _⟩
        · exact .inl (by simp [hb])
      · by_cases hb : b = a
        · subst hb; exact .inr (.inr (by simp [ha]))
        · exact .inl (by simp [hb])
    · exact credStep_same rfl rfl rfl rfl
  | login h out =>
    simp only [pstep]; split
    · obtain ⟨h1, h2, h3, h4, -⟩ := issueOut_keeps G s t h out
      exact credStep_same h2 h1 h3 h4
    · exact credStep_same rfl rfl rfl rfl
  | mail a =>
    refine ⟨Nat.le_succ _, fun _ => .inl rfl, fun _ => .inl rfl, fun k => ?_⟩
    by_cases hk : k = s.nextH
    · exact .inr (.inr ⟨hk, Nat.lt_succ_self _⟩)
    · exact .inl (by simp [pstep, hk])
  | codeSpend k =>
    refine ⟨le_refl _, fun _ => .inl rfl, fun _ => .inl rfl, fun j => ?_⟩
    by_cases hj : j = k
    · subst hj; exact .inr (.inl (by simp [pstep]))
    · exact .inl (by simp [pstep, hj])
  | codeLogin k out =>
    simp only [pstep]; split
    · obtain ⟨h1, h2, h3, h4, -⟩ := issueOut_keeps G s t (some k) out
      refine ⟨h2.ge, fun b => .inl (by simp [h1]), fun b => .inl (by simp [h3]), fun j => ?_⟩
      by_cases hj : j = k
      · subst hj; exact .inr (.inl (by simp))
      · exact .inl (by simp [hj])
    · exact credStep_same rfl rfl rfl rfl
  | consent i cid gid sc τ seen scl =>
    simp only [pstep]; split
    · split
      · exact credStep_same rfl rfl rfl rfl
      · exact credStep_same rfl rfl rfl rfl
    · exact credStep_same rfl rfl rfl rfl
  | stepUp i j τ seen =>
    simp only [pstep]; split
    · split
      · exact credStep_same rfl rfl rfl rfl
      · exact credStep_same rfl rfl rfl rfl
    · exact credStep_same rfl rfl rfl rfl
  | off e => exact credStep_same rfl rfl rfl rfl
  | logout i => exact credStep_same rfl rfl rfl rfl
  | setClient c => exact credStep_same rfl rfl rfl rfl

/-- A login that issued made an access row of its user in the family it took. -/
theorem login_row (g : OCfg) (o : OSt) (t : Time) (u : Uuid) (sc : List Scope) (au : List Aud) (ba br : Token)
    (τ : Time) (h : (ostep g o t (.tok (.login u sc au ba br) .login τ)).tk.nextFam ≠ o.tk.nextFam) :
    ∃ z ∈ (ostep g o t (.tok (.login u sc au ba br) .login τ)).tk.rows,
      z.family = o.tk.nextFam ∧ z.actor = userActor u ∧ z.kind = .access := by
  simp only [ostep, issuer] at h ⊢
  split_ifs at h ⊢
  · exact absurd rfl h
  · simp only [okTok, step, stepLogin] at h ⊢
    split_ifs at h ⊢
    · exact ⟨mk g.H .access ba o.tk.nextFam (userActor u) sc au (some (t + g.c.accessTTL)) none, by simp, rfl, rfl, rfl⟩
    · exact absurd rfl h

/-- An `issue` of a fresh id, not a grant, appends its row. -/
theorem issue_new (g : OCfg) (o : OSt) (t : Time) {k : AKind} (hk : k ≠ .grant) {a : Actor} {i : Nat} {τ : Time}
    (h : auxNew g o a i = true) : findAux (ostep g o t (.issue k a i τ)) i = some ⟨i, k, a, τ, false⟩ := by
  simp only [auxNew, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨hr, hf⟩ := h
  unfold findAux at hf ⊢
  have hg : grantAtCut g o k a τ = false := by simp [grantAtCut, hk]
  simp only [ostep, hr, hg, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hf]
  rw [List.find?_append, hf]; simp

/-- What a login's issue does to the licences: nothing, or one appended, of the hash `h` it carries and its user,
whose family has an access row of its user, whose `Aux` row is its user's. -/
theorem issueOut_lic (G : PCfg) (s : PSt) (t : Time) (h : Option Nat) (out : Out) :
    (issueOut G s t h out).lic = s.lic ∨ ∃ hh x, h = some hh ∧ x.h = hh ∧ x.user = out.actor ∧
      (issueOut G s t h out).lic = s.lic ++ [x] ∧
      (∀ f, x.x = .fam f → ∃ z ∈ (issueOut G s t h out).o.tk.rows, z.family = f ∧ z.actor = x.user ∧ z.kind ≠ .key) ∧
      (∀ i, x.x = .aux i → ∃ y, findAux (issueOut G s t h out).o i = some y ∧ y.user = x.user ∧ y.kind ≠ .grant) := by
  cases out with
  | pair u sc au ba br τ =>
    by_cases hne : (ostep G.g s.o t (.tok (.login u sc au ba br) .login τ)).tk.nextFam = s.o.tk.nextFam
    · left; simp only [issueOut, hne, ↓reduceIte]
    · have e2 : issueOut G s t h (.pair u sc au ba br τ) =
          { s with o := ostep G.g s.o t (.tok (.login u sc au ba br) .login τ),
                   lic := addLic s (.fam s.o.tk.nextFam) (userActor u) h } := by
        simp only [issueOut, hne, ↓reduceIte]
      rw [e2]
      cases h with
      | none => exact .inl rfl
      | some hh =>
        refine .inr ⟨hh, ⟨.fam s.o.tk.nextFam, userActor u, hh⟩, rfl, rfl, rfl, rfl, fun f hf => ?_, fun i hi => ?_⟩
        · cases hf
          obtain ⟨z, hz, h1, h2, h3⟩ := login_row G.g s.o t u sc au ba br τ hne
          exact ⟨z, hz, h1, h2, by rw [h3]; decide⟩
        · cases hi
  | browser b τ =>
    by_cases hn : auxNew G.g s.o b.user b.id = true
    · have e2 : issueOut G s t h (.browser b τ) =
          { s with o := ostep G.g s.o t (.issue .browser b.user b.id τ), lic := addLic s (.aux b.id) b.user h,
                   bss := s.bss ++ [b] } := by
        simp only [issueOut, hn, ↓reduceIte]
      rw [e2]
      cases h with
      | none => exact .inl rfl
      | some hh =>
        refine .inr ⟨hh, ⟨.aux b.id, b.user, hh⟩, rfl, rfl, rfl, rfl, fun f hf => ?_, fun i hi => ?_⟩
        · cases hf
        · cases hi
          exact ⟨_, issue_new G.g s.o t (by decide) hn, rfl, by simp⟩
    · left; simp [issueOut, hn]
  | pending a i τ =>
    by_cases hn : auxNew G.g s.o a i = true
    · have e2 : issueOut G s t h (.pending a i τ) =
          { s with o := ostep G.g s.o t (.issue .pending a i τ), lic := addLic s (.aux i) a h } := by
        simp only [issueOut, hn, ↓reduceIte]
      rw [e2]
      cases h with
      | none => exact .inl rfl
      | some hh =>
        refine .inr ⟨hh, ⟨.aux i, a, hh⟩, rfl, rfl, rfl, rfl, fun f hf => ?_, fun j hj => ?_⟩
        · cases hf
        · cases hj
          exact ⟨_, issue_new G.g s.o t (by decide) hn, rfl, by simp⟩
    · left; simp [issueOut, hn]

/-- Under the fix, the credential a new licence names was live at its issue: the user's password row, the row a
rehash made from it, or the user's live email code. -/
def LicFact (G : PCfg) (s : PSt) (x : LicE) : Prop :=
  G.loginReads = true → G.codeReads = true →
    s.pw x.user = some x.h ∨ s.prev x.user = some x.h ∨ s.codes x.h = some x.user

/-- What a step does to the licences: nothing, or one appended by a login that issued (`LicFact`), whose family has an
access row of its user, whose `Aux` row is its user's. -/
theorem lic_shape (G : PCfg) (s : PSt) (t : Time) (ev : PEv) :
    (pstep G s t ev).lic = s.lic ∨ ∃ x, (pstep G s t ev).lic = s.lic ++ [x] ∧ LicFact G s x ∧
      (∀ f, x.x = .fam f → ∃ z ∈ (pstep G s t ev).o.tk.rows, z.family = f ∧ z.actor = x.user ∧ z.kind ≠ .key) ∧
      (∀ i, x.x = .aux i → ∃ y, findAux (pstep G s t ev).o i = some y ∧ y.user = x.user ∧ y.kind ≠ .grant) := by
  cases ev with
  | login h out =>
    by_cases hok : licOk G s out.actor h = true
    · have e1 : pstep G s t (.login h out) = issueOut G s t h out := by simp [pstep, hok]
      rw [e1]
      rcases issueOut_lic G s t h out with hl | ⟨hh, x, e, hxh, hxu, hl, hf, ha⟩
      · exact .inl hl
      · subst e
        refine .inr ⟨x, hl, fun hr _ => ?_, hf, ha⟩
        rw [hxh, hxu]
        simp only [licOk, hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true] at hok
        rcases hok with hok | hok
        · exact .inl hok
        · exact .inr (.inl hok.2)
    · left; simp [pstep, hok]
  | codeLogin k out =>
    by_cases hok : codeOk G s out.actor k = true
    · have e1 : pstep G s t (.codeLogin k out) =
          { issueOut G s t (some k) out with codes := Function.update s.codes k none } := by simp [pstep, hok]
      rw [e1]
      rcases issueOut_lic G s t (some k) out with hl | ⟨hh, x, e, hxh, hxu, hl, hf, ha⟩
      · exact .inl hl
      · simp only [Option.some.injEq] at e; subst e
        refine .inr ⟨x, hl, fun _ hc => .inr (.inr ?_), hf, ha⟩
        simp only [codeOk, hc, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
        rw [hxh, hxu]; exact hok
    · left; simp [pstep, hok]
  | change tok =>
    left; simp only [pstep]; split
    · split
      · exact (pwTx_fields G s t _ _ _).1
      · rfl
    · rfl
  | reset u => exact .inl (pwTx_fields G s t _ _ _).1
  | endCred u => exact .inl (pwTx_fields G s t _ _ _).1
  | rehash a h => left; simp only [pstep]; split <;> rfl
  | consent i cid gid sc τ seen scl =>
    left; simp only [pstep]; split
    · split <;> rfl
    · rfl
  | stepUp i j τ seen =>
    left; simp only [pstep]; split
    · split <;> rfl
    · rfl
  | off e => exact .inl rfl
  | logout i => exact .inl rfl
  | setClient c => exact .inl rfl
  | mail a => exact .inl rfl
  | codeSpend k => exact .inl rfl

theorem lic_sub (G : PCfg) (s : PSt) (t : Time) (ev : PEv) : ∀ e ∈ s.lic, e ∈ (pstep G s t ev).lic := by
  intro e he
  rcases lic_shape G s t ev with h | ⟨x, h, -⟩ <;> rw [h]
  · exact he
  · exact List.mem_append_left _ he

/-- A licence a step adds: under the fix, its credential was live at the issue (`LicFact`). -/
theorem lic_step (G : PCfg) (s : PSt) (t : Time) (ev : PEv) {e : LicE} (he : e ∈ (pstep G s t ev).lic) :
    e ∈ s.lic ∨ LicFact G s e := by
  rcases lic_shape G s t ev with h | ⟨x, h, hx, -⟩ <;> rw [h] at he
  · exact .inl he
  · rcases List.mem_append.1 he with he | he
    · exact .inl he
    · rw [List.mem_singleton.1 he]; exact .inr hx

/-! ## The invariant of reachable stores -/

/-- Every hash and code is below the counter; a licence of a family has an access or refresh row of its user in it; a
licence of an `Aux` row is a row of its user, not a grant. -/
structure Wf (G : PCfg) (s : PSt) : Prop where
  inv : Inv G.g.c G.g.H s.o.tk
  pw : ∀ a h, s.pw a = some h → h < s.nextH
  prev : ∀ a h, s.prev a = some h → h < s.nextH
  codes : ∀ k b, s.codes k = some b → k < s.nextH
  licf : ∀ e ∈ s.lic, ∀ f, e.x = .fam f → ∃ z ∈ s.o.tk.rows, z.family = f ∧ z.actor = e.user ∧ z.kind ≠ .key
  lica : ∀ e ∈ s.lic, ∀ i, e.x = .aux i → ∃ y, findAux s.o i = some y ∧ y.user = e.user ∧ y.kind ≠ .grant

theorem wf_step (G : PCfg) {s : PSt} (hw : Wf G s) (t : Time) (ev : PEv) : Wf G (pstep G s t ev) := by
  have hst := pstep_star G hw.inv t ev
  have hc := cred_step G s t ev
  have old_f : ∀ e ∈ s.lic, ∀ f, e.x = .fam f → ∃ z ∈ (pstep G s t ev).o.tk.rows,
      z.family = f ∧ z.actor = e.user ∧ z.kind ≠ .key := by
    intro e he f hf
    obtain ⟨z, hz, h1, h2, h3⟩ := hw.licf e he f hf
    obtain ⟨z', hz', h4, h5, h6⟩ := persist_star hst hz
    exact ⟨z', hz', h4.trans h1, h5.trans h2, h6 ▸ h3⟩
  have old_a : ∀ e ∈ s.lic, ∀ i, e.x = .aux i → ∃ y, findAux (pstep G s t ev).o i = some y ∧
      y.user = e.user ∧ y.kind ≠ .grant := by
    intro e he i hi
    obtain ⟨y, hy, h1, h2⟩ := hw.lica e he i hi
    obtain ⟨y', hy', h3, h4, -⟩ := track_shape (pstep_shape G s t ev) ⟨y, hy, rfl, rfl, fun _ => rfl⟩
    exact ⟨y', hy', h3.trans h1, h4 ▸ h2⟩
  refine ⟨inv_star hw.inv hst, fun a h ha => ?_, fun a h ha => ?_, fun k b hk => ?_, fun e he f hf => ?_,
    fun e he i hi => ?_⟩
  · rcases hc.pw a with h1 | ⟨h1 | h1, h2⟩
    · exact lt_of_lt_of_le (hw.pw a h (h1 ▸ ha)) hc.nh
    · rw [h1] at ha; cases ha
    · rw [h1] at ha; cases ha; exact h2
  · rcases hc.prev a with h1 | h1 | h1 <;> rw [h1] at ha
    · exact lt_of_lt_of_le (hw.prev a h ha) hc.nh
    · cases ha
    · exact lt_of_lt_of_le (hw.pw a h ha) hc.nh
  · rcases hc.codes k with h1 | h1 | ⟨rfl, h2⟩
    · rw [h1] at hk; exact lt_of_lt_of_le (hw.codes k b hk) hc.nh
    · rw [h1] at hk; cases hk
    · exact h2
  · rcases lic_shape G s t ev with h | ⟨x, h, -, hxf, -⟩ <;> rw [h] at he
    · exact old_f e he f hf
    · rcases List.mem_append.1 he with he | he
      · exact old_f e he f hf
      · rw [List.mem_singleton.1 he] at hf ⊢; exact hxf f hf
  · rcases lic_shape G s t ev with h | ⟨x, h, -, -, hxa⟩ <;> rw [h] at he
    · exact old_a e he i hi
    · rcases List.mem_append.1 he with he | he
      · exact old_a e he i hi
      · rw [List.mem_singleton.1 he] at hi ⊢; exact hxa i hi

theorem wf_run (G : PCfg) : ∀ {s : PSt} (es : List (Time × PEv)), Wf G s → Wf G (prun G s es)
  | _, [], h => h
  | _, (t, e) :: es, h => wf_run G es (wf_step G h t e)

/-- A store with no session, licence, client, consent, rehash or code: every user's password row below the counter. -/
theorem wf_empty (G : PCfg) (pw : Actor → Option Nat) (n : Nat) (hpw : ∀ a h, pw a = some h → h < n) :
    Wf G ⟨o0, pw, n, [], [], [], [], fun _ => none, fun _ => none⟩ :=
  ⟨inv_st0 _ _, hpw, (fun _ _ h => by simp at h), (fun _ _ h => by simp at h), (fun _ h => by simp at h),
    (fun _ h => by simp at h)⟩

/-! ## RACE-1: the check and the issue of a password login, one event -/

/-- The session `x` is dead for good: every row of its family revoked, or its `Aux` row ended. -/
def DeadX (s : PSt) : Lic → Prop
  | .fam f => Dead [f] s.o.tk
  | .aux i => DeadA s.o i

theorem not_live (G : PCfg) {s : PSt} {x : Lic} (hd : DeadX s x) (t : Time) : ¬ Live G s t x := by
  cases x with
  | fam f =>
    rintro ⟨tok, au, r, h, hrf⟩
    unfold authTok at h
    split at h
    · rename_i r' hv
      split at h
      · cases h
        exact verify_dead hd hv (by simp [hrf])
      · cases h
    · cases h
  | aux i =>
    intro h
    have := deadA_auth G.g hd
    simp [Live, this] at h

theorem deadX_step (G : PCfg) {s : PSt} (hs : Inv G.g.c G.g.H s.o.tk) (t : Time) (e : PEv) {x : Lic}
    (hd : DeadX s x) : DeadX (pstep G s t e) x := by
  cases x with
  | fam f => exact dead_star hd (pstep_star G hs t e)
  | aux i => exact deadA_step G t e hd

theorem dead_sub {fs : List Family} {s : St} (hd : Dead fs s) {f : Family} (hf : f ∈ fs) : Dead [f] s :=
  ⟨fun f' h => by simp at h; subst h; exact hd.1 _ hf, fun z hz h => hd.2 z hz (by simp at h; rw [h]; exact hf)⟩

/-- What a committed credential change leaves of its user. -/
def Cut (s s1 : PSt) (a : Actor) (keep : Option Family) : Prop :=
  Fresh s (s1.pw a) ∧ s1.prev a = none ∧ (∀ k, s1.codes k ≠ some a) ∧ s1.lic = s.lic ∧
    ∀ e ∈ s.lic, e.user = a → (∀ f, keep = some f → e.x ≠ .fam f) → DeadX s1 e.x

/-- What a committed change, reset or `end_credentials` leaves: the user's password row is the fresh hash or none,
no `rehashed_from` and no live email code of the user, the licences as before, and every session of the user a
password or code login made before it is dead, the family a change keeps aside. -/
theorem commit_facts (G : PCfg) {s : PSt} (hw : Wf G s) {t : Time} {P : PEv} {a : Actor} {keep : Option Family}
    (hp : pwOf G s t P = some (a, keep)) (hc : (pstep G s t P).nextH = s.nextH + 1) :
    Cut s (pstep G s t P) a keep := by
  -- the one shape of all three: the Tokens part `o1` revokes a family list `fs` that holds every licensed family of `a`
  have core : ∀ (set : Bool) (o1 : OSt) (fs : List Family), o1.aux = s.o.aux → o1.tk = revokeFams s.o.tk fs t →
      (∀ e ∈ s.lic, e.user = a → (∀ f, keep = some f → e.x ≠ .fam f) → ∀ f, e.x = .fam f → f ∈ fs) →
      (∀ f ∈ fs, f < s.o.tk.nextFam) →
      (pwTx G s t a set o1).nextH = s.nextH + 1 → Cut s (pwTx G s t a set o1) a keep := by
    intro set o1 fs hax htk hfs hlt hn
    rcases pwTx_cases G s t a set o1 with h | h
    · rw [h] at hn; omega
    rw [h]
    refine ⟨by cases set <;> simp [Fresh, newPw, Function.update_self], by simp, fun k => by simp [endCodes],
      rfl, fun e he hu hk => ?_⟩
    cases hx : e.x with
    | fam f =>
      have hd1 : Dead fs o1.tk := htk ▸ dead_revokeFams t hlt
      change Dead [f] _
      exact (dead_moves (dead_sub hd1 (hfs e he hu hk f hx)) (cutDel_moves G.g (cutState G.g a t (endUser a o1)) a t)).1
    | aux i =>
      obtain ⟨y, hy, h1, h2⟩ := hw.lica e he i hx
      have hd : DeadA (cutState G.g a t (endUser a o1)) i := by
        refine ⟨endAux (fun x => decide (x.user = a ∧ x.kind ≠ .grant)) y, ?_, ?_⟩
        · unfold findAux at hy ⊢
          simp only [cutState, endUser, hax]
          rw [find_id_map _ (fun x => (kb_endAux _).1 x |>.1) i, hy]; rfl
        · simp [endAux, h1, hu, h2]
      obtain ⟨f, hf, hfe⟩ := cutDel_aux G.g (cutState G.g a t (endUser a o1)) a t
      exact deadA_shape (.inr (.inr ⟨f, hf, hfe⟩)) hd
  have reset : ∀ u (set : Bool), a = userActor u → keep = none →
      (pwTx G s t (userActor u) set (okTok G.g s.o 0 t (.reset u) .login)).nextH = s.nextH + 1 →
      Cut s (pwTx G s t (userActor u) set (okTok G.g s.o 0 t (.reset u) .login)) a keep := by
    rintro u set rfl rfl hc
    refine core set _ (userFams s.o.tk u) rfl rfl (fun e he hu _ f hf => ?_) (fun f hf => ?_) hc
    · obtain ⟨z, hz, h1, h2, -⟩ := hw.licf e he f hf
      exact List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by simp [h2, hu]⟩, h1⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hf
      exact hw.inv.fam z (List.mem_filter.1 hz).1
  cases P with
  | reset u =>
    simp only [pwOf, Option.some.injEq, Prod.mk.injEq] at hp
    exact reset u true hp.1.symm hp.2.symm hc
  | endCred u =>
    simp only [pwOf, Option.some.injEq, Prod.mk.injEq] at hp
    exact reset u false hp.1.symm hp.2.symm hc
  | change tok =>
    simp only [pwOf] at hp
    split at hp
    · rename_i m hm
      split at hp
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hv : verify G.g.H s.o.tk t tok G.g.c.api = some m := by
          unfold authTok at hm; split at hm
          · rename_i r hv; split at hm
            · cases hm; exact hv
            · cases hm
          · cases hm
        have e1 : pstep G s t (.change tok) = pwTx G s t m.actor true (okTok G.g s.o 0 t (.change tok) .login) := by
          simp [pstep, hm, hk]
        rw [e1] at hc ⊢
        refine core true _ (changeFams s.o.tk m) rfl ?_ (fun e he hu hkp f hf => ?_) (fun f hf => ?_) hc
        · simp [okTok, step, hv, hk]
        · obtain ⟨z, hz, h1, h2, -⟩ := hw.licf e he f hf
          refine List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, ?_⟩, h1⟩
          have hne : z.family ≠ m.family := fun h => hkp m.family rfl (hf.trans (by rw [← h1, h]))
          simp [h2, hu, hne]
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hf
          exact hw.inv.fam z (List.mem_filter.1 hz).1
      · cases hp
    · cases hp
  | _ => simp [pwOf] at hp

/-- The run invariant after a committed change, reset or `end_credentials` of `a` (counter `hP` at the commit):
`a`'s password row, its `rehashed_from` and every live code of `a` are of `hP` or later; every licence of `a` added
after it is of such a credential; every licence of `a` of before (`L`) is dead, the kept family aside. -/
structure After (G : PCfg) (L : List LicE) (a : Actor) (keep : Option Family) (hP : Nat) (s : PSt) : Prop where
  inv : Inv G.g.c G.g.H s.o.tk
  pw : ∀ h, s.pw a = some h → hP ≤ h
  prev : ∀ h, s.prev a = some h → hP ≤ h
  codes : ∀ k, s.codes k = some a → hP ≤ k
  nh : hP ≤ s.nextH
  lic : ∀ e ∈ s.lic, e ∈ L ∨ (e.user = a → hP ≤ e.h)
  dead : ∀ e ∈ L, e.user = a → (∀ f, keep = some f → e.x ≠ .fam f) → DeadX s e.x

theorem after_step (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true) {L : List LicE} {a : Actor}
    {keep : Option Family} {hP : Nat} {s : PSt} (ha : After G L a keep hP s) (t : Time) (ev : PEv) :
    After G L a keep hP (pstep G s t ev) := by
  have hc := cred_step G s t ev
  refine ⟨inv_step G ha.inv t ev, fun h hh => ?_, fun h hh => ?_, fun k hk => ?_, le_trans ha.nh hc.nh,
    fun e he => ?_, fun e he hu hk => deadX_step G ha.inv t ev (ha.dead e he hu hk)⟩
  · rcases hc.pw a with h1 | ⟨h1 | h1, -⟩ <;> rw [h1] at hh
    · exact ha.pw h hh
    · cases hh
    · cases hh; exact ha.nh
  · rcases hc.prev a with h1 | h1 | h1 <;> rw [h1] at hh
    · exact ha.prev h hh
    · cases hh
    · exact ha.pw h hh
  · rcases hc.codes k with h1 | h1 | ⟨rfl, -⟩
    · rw [h1] at hk; exact ha.codes k hk
    · rw [h1] at hk; cases hk
    · exact ha.nh
  · rcases lic_step G s t ev he with he | he
    · exact ha.lic e he
    · right; intro hu
      rcases he hr hcd with h | h | h <;> rw [hu] at h
      · exact ha.pw _ h
      · exact ha.prev _ h
      · exact ha.codes _ h

theorem after_run (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true) {L : List LicE} {a : Actor}
    {keep : Option Family} {hP : Nat} :
    ∀ {s : PSt} (es : List (Time × PEv)), After G L a keep hP s → After G L a keep hP (prun G s es)
  | _, [], h => h
  | _, (t, e) :: es, h => after_run G hr hcd es (after_step G hr hcd h t e)

theorem after_commit (G : PCfg) {s : PSt} (hw : Wf G s) {t : Time} {P : PEv} {a : Actor} {keep : Option Family}
    (hp : pwOf G s t P = some (a, keep)) (hc : (pstep G s t P).nextH = s.nextH + 1) :
    After G s.lic a keep s.nextH (pstep G s t P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := commit_facts G hw hp hc
  refine ⟨inv_step G hw.inv t P, fun h hh => ?_, (fun h hh => by rw [h2] at hh; cases hh),
    (fun k hk => absurd hk (h3 k)), (by omega), (fun e he => .inl (h4 ▸ he)), h5⟩
  rcases h1 with h1 | h1 <;> rw [h1] at hh <;> cases hh; exact le_refl _

/-- **RACE-1, the law.** From a reachable store, after a password change, reset or `end_credentials` of `a` commits
(counter `s.nextH` at the commit; a change keeps its caller's family `keep`) and ANY later run, every live session of
`a` that a password or email-code login made was licensed by a credential (a password row, the row a rehash made, an
email code) written by that commit or later: no session licensed by a credential of before is live, whenever its
login checked or issued, the kept family aside. -/
theorem cut_leaves_no_old_password_session (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true)
    {s : PSt} (hw : Wf G s) {t : Time}
    {P : PEv} {a : Actor} {keep : Option Family} (hp : pwOf G s t P = some (a, keep))
    (hc : (pstep G s t P).nextH = s.nextH + 1) (es : List (Time × PEv)) (t' : Time) :
    ∀ e ∈ (prun G (pstep G s t P) es).lic, e.user = a → e.h < s.nextH → (∀ f, keep = some f → e.x ≠ .fam f) →
      ¬ Live G (prun G (pstep G s t P) es) t' e.x := by
  intro e he hu hh hk
  have ha := after_run G hr hcd es (after_commit G hw hp hc)
  rcases ha.lic e he with hL | hL
  · exact not_live G (ha.dead e hL hu hk) t'
  · exact absurd (hL hu) (by omega)

/-- **RACE-1, in the rule's words.** A change, reset or `end_credentials` of `a` that commits leaves no live session
from the old password (the hash `hOld` of `a`'s row before it), after any run, the family a change keeps aside. -/
theorem no_live_session_from_old_password (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true)
    {s : PSt} (hw : Wf G s) {t : Time}
    {P : PEv} {a : Actor} {keep : Option Family} (hp : pwOf G s t P = some (a, keep))
    (hc : (pstep G s t P).nextH = s.nextH + 1) {hOld : Nat} (hold : s.pw a = some hOld) (es : List (Time × PEv))
    (t' : Time) :
    ∀ e ∈ (prun G (pstep G s t P) es).lic, e.user = a → e.h = hOld → (∀ f, keep = some f → e.x ≠ .fam f) →
      ¬ Live G (prun G (pstep G s t P) es) t' e.x :=
  fun e he hu hh hk => cut_leaves_no_old_password_session G hr hcd hw hp hc es t' e he hu (hh ▸ hw.pw a hOld hold) hk

theorem login_refused (G : PCfg) (s : PSt) (t : Time) {out : Out} {h : Option Nat}
    (hok : licOk G s out.actor h = false) : pstep G s t (.login h out) = s := by
  simp [pstep, hok]

theorem codeLogin_refused (G : PCfg) (s : PSt) (t : Time) {out : Out} {k : Nat}
    (hok : codeOk G s out.actor k = false) : pstep G s t (.codeLogin k out) = s := by
  simp [pstep, hok]

theorem nextH_run (G : PCfg) : ∀ (s : PSt) (es : List (Time × PEv)), s.nextH ≤ (prun G s es).nextH
  | _, [] => le_refl _
  | s, (t, e) :: es => le_trans (cred_step G s t e).nh (nextH_run G (pstep G s t e) es)

/-- **RACE-1, the race.** A password login whose check read `a`'s row with hash `h`, at any time before a change or
reset of `a` that commits: its issue after that commit, whatever ran between, writes nothing. -/
theorem checked_before_cut_issues_nothing (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true)
    {s0 : PSt} (hw : Wf G s0)
    {a : Actor} {h : Nat} (hck : s0.pw a = some h) (es1 : List (Time × PEv)) {t : Time} {P : PEv}
    {keep : Option Family} (hp : pwOf G (prun G s0 es1) t P = some (a, keep))
    (hc : (pstep G (prun G s0 es1) t P).nextH = (prun G s0 es1).nextH + 1) (es2 : List (Time × PEv)) (t2 : Time)
    (out : Out) (hout : out.actor = a) :
    pstep G (prun G (pstep G (prun G s0 es1) t P) es2) t2 (.login (some h) out) =
      prun G (pstep G (prun G s0 es1) t P) es2 := by
  have hlt : h < (prun G s0 es1).nextH := lt_of_lt_of_le (hw.pw a h hck) (nextH_run G s0 es1)
  have ha := after_run G hr hcd es2 (after_commit G (wf_run G es1 hw) hp hc)
  have h1 : (prun G (pstep G (prun G s0 es1) t P) es2).pw a ≠ some h := fun he => by have := ha.pw h he; omega
  have h2 : (prun G (pstep G (prun G s0 es1) t P) es2).prev a ≠ some h := fun he => by have := ha.prev h he; omega
  have hok : licOk G (prun G (pstep G (prun G s0 es1) t P) es2) out.actor (some h) = false := by
    simp [licOk, hr, hout, h1, h2]
  exact login_refused G _ t2 hok

/-- **The email-code login, the race.** An email code `k` of `a`, mailed at any time before a
change, reset or `end_credentials` of `a` that commits: its login after that commit, whatever ran between, writes
nothing (the cut deleted the code; the issue spends and reads it in one transaction). -/
theorem code_before_cut_issues_nothing (G : PCfg) (hr : G.loginReads = true) (hcd : G.codeReads = true)
    {s0 : PSt} (hw : Wf G s0) {a : Actor} {k : Nat} (hk : s0.codes k = some a) (es1 : List (Time × PEv)) {t : Time}
    {P : PEv} {keep : Option Family} (hp : pwOf G (prun G s0 es1) t P = some (a, keep))
    (hc : (pstep G (prun G s0 es1) t P).nextH = (prun G s0 es1).nextH + 1) (es2 : List (Time × PEv)) (t2 : Time)
    (out : Out) (hout : out.actor = a) :
    pstep G (prun G (pstep G (prun G s0 es1) t P) es2) t2 (.codeLogin k out) =
      prun G (pstep G (prun G s0 es1) t P) es2 := by
  have hlt : k < (prun G s0 es1).nextH := lt_of_lt_of_le (hw.codes k a hk) (nextH_run G s0 es1)
  have ha := after_run G hr hcd es2 (after_commit G (wf_run G es1 hw) hp hc)
  have h1 : (prun G (pstep G (prun G s0 es1) t P) es2).codes k ≠ some a := fun he => by
    have := ha.codes k he; omega
  have hok : codeOk G (prun G (pstep G (prun G s0 es1) t P) es2) out.actor k = false := by
    simp [codeOk, hcd, hout, h1]
  exact codeLogin_refused G _ t2 hok

/-! ## A password change is a credential cut, the caller's family kept -/

theorem deadX_run (G : PCfg) {x : Lic} :
    ∀ (s : PSt) (es : List (Time × PEv)), Inv G.g.c G.g.H s.o.tk → DeadX s x → DeadX (prun G s es) x
  | _, [], _, h => h
  | s, (t, e) :: es, hs, h => deadX_run G (pstep G s t e) es (inv_step G hs t e) (deadX_step G hs t e h)

/-- **The change keeps the cut.** In z0's design (the floor, the cut's delete), from a
reachable store, a password change of `a` by the caller's access token (family `f`) that commits leaves, after ANY
later run: no token family `a` had other than `f` live (another login, a key, the tokens an application holds), and no
`Aux` row of `a` live (a browser session, a pending step, an open code, a grant, a link), as on a reset; and every row
of `f` is in the store after the change. -/
theorem change_ends_all_but_caller (G : PCfg) (hd : G.g.cutDeletes = true) (hf : G.g.floor = true) {s : PSt}
    (hw : Wf G s) {t : Time} {tok : Token} {a : Actor} {f : Family}
    (hp : pwOf G s t (.change tok) = some (a, some f)) (hc : (pstep G s t (.change tok)).nextH = s.nextH + 1)
    (es : List (Time × PEv)) (t' : Time) :
    (∀ z ∈ s.o.tk.rows, z.actor = a → z.family ≠ f →
      ¬ Live G (prun G (pstep G s t (.change tok)) es) t' (.fam z.family)) ∧
    (∀ i y, findAux s.o i = some y → y.user = a →
      ¬ Live G (prun G (pstep G s t (.change tok)) es) t' (.aux i)) ∧
    (∀ z ∈ s.o.tk.rows, z.family = f → z ∈ (pstep G s t (.change tok)).o.tk.rows) := by
  have hinv := inv_step G hw.inv t (.change tok)
  have hsh := pstep_shape G s t (.change tok)
  simp only [pwOf] at hp
  split at hp
  · rename_i m hm
    split at hp
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hv : verify G.g.H s.o.tk t tok G.g.c.api = some m := by
        unfold authTok at hm; split at hm
        · rename_i r hv; split at hm
          · cases hm; exact hv
          · cases hm
        · cases hm
      have e1 : pstep G s t (.change tok) = pwTx G s t m.actor true (okTok G.g s.o 0 t (.change tok) .login) := by
        simp [pstep, hm, hk]
      have htk : (okTok G.g s.o 0 t (.change tok) .login).tk = revokeFams s.o.tk (changeFams s.o.tk m) t := by
        simp [okTok, step, hv, hk]
      have hax : (okTok G.g s.o 0 t (.change tok) .login).aux = s.o.aux := rfl
      rw [e1] at hc hinv hsh ⊢
      unfold pwTx at hc hinv hsh ⊢
      split at hc
      · rename_i hok
        rw [if_pos hok] at hinv hsh ⊢
        simp only [Bool.and_eq_true] at hok
        refine ⟨fun z hz hza hzf => ?_, fun i y hy hyu => ?_, fun z hz hzf => ?_⟩
        · refine not_live G (deadX_run G _ es hinv ?_) t'
          have hd1 : Dead (changeFams s.o.tk m) (okTok G.g s.o 0 t (.change tok) .login).tk :=
            htk ▸ dead_revokeFams t (fams_lt hw.inv _)
          have hin : z.family ∈ changeFams s.o.tk m :=
            List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by simp [hza, hzf]⟩, rfl⟩
          exact (dead_moves (dead_sub hd1 hin) (cutDel_moves G.g (cutState G.g m.actor t
            (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login))) m.actor t)).1
        · refine not_live G (deadX_run G _ es hinv ?_) t'
          by_cases hg : y.kind = .grant
          · have hcc : CutCommits G.g (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login)) t m.actor
                (.credReset m.actor) := .inr ⟨rfl, hok.2⟩
            obtain ⟨hga, -⟩ := cut_ends_all hd hf _ t m.actor hcc
            have heq : ostep G.g (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login)) t (.credReset m.actor) =
                cutDel G.g (cutState G.g m.actor t (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login)))
                  m.actor t := by
              simp only [ostep, cutTx]
              split
              · rfl
              · exact absurd hok.2 ‹_›
            rw [heq] at hga
            obtain ⟨y', hy', h1, h2, -⟩ := track_shape hsh ⟨y, hy, rfl, rfl, fun _ => rfl⟩
            exact ⟨y', hy', hga y' (List.mem_of_find?_eq_some hy') (h1.trans hyu) (h2.trans hg)⟩
          · have hd0 : DeadA (cutState G.g m.actor t (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login))) i := by
              refine ⟨endAux (fun x => decide (x.user = m.actor ∧ x.kind ≠ .grant)) y, ?_, ?_⟩
              · unfold findAux at hy ⊢
                simp only [cutState, endUser, hax]
                rw [find_id_map _ (fun x => (kb_endAux _).1 x |>.1) i, hy]; rfl
              · simp [endAux, hyu, hg]
            obtain ⟨f', hf', hfe⟩ := cutDel_aux G.g
              (cutState G.g m.actor t (endUser m.actor (okTok G.g s.o 0 t (.change tok) .login))) m.actor t
            exact deadA_shape (.inr (.inr ⟨f', hf', hfe⟩)) hd0
        · obtain ⟨hmr, -, -⟩ := verify_some hv
          have hzk : z.kind ≠ .key := fun h =>
            by have := (hw.inv.homo z hz m hmr hzf).1 h; rw [this] at hk; cases hk
          have hzr : z ∈ (okTok G.g s.o 0 t (.change tok) .login).tk.rows := by
            rw [htk]; refine revokeFams_other hz ?_
            simp only [changeFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
            rintro ⟨w, ⟨-, -, hwf⟩, hwz⟩
            exact hwf (hwz.trans hzf)
          show z ∈ (cutDel G.g _ m.actor t).tk.rows
          simp only [cutDel, hd, if_true]
          exact List.mem_map.2 ⟨z, hzr, by simp [pkRow, pkHit, hzk]⟩
      · omega
    · simp at hp
  · simp at hp

/-! ## RACE-2: a consent and a step-up read the browser session in their own transaction; RACE-3: and the client -/

theorem deadA_run (G : PCfg) {i : Nat} : ∀ (s : PSt) (es : List (Time × PEv)), DeadA s.o i → DeadA (prun G s es).o i
  | _, [], h => h
  | s, (t, e) :: es, h => deadA_run G (pstep G s t e) es (deadA_step G t e h)

/-- **RACE-2, the law (one event).** A record a consent adds is written from a browser session live at the consent's
commit (read in its transaction) and from the client as it is then: its user, `amr` and `auth_time` are that row's
columns, its scopes those the client may have then, its kind the client's ceiling then, narrowed to the session's. -/
theorem consent_reads_own_tx (G : PCfg) (hc : G.consentReads = true) (s : PSt) (t : Time) {i cid gid : Nat}
    {sc : List Scope} {τ : Time} {seen : Bs} {scl : Cl} {m : GM}
    (hm : m ∈ (pstep G s t (.consent i cid gid sc τ seen scl)).gms) (hn : m ∉ s.gms) :
    authAux G.g s.o i = true ∧ isBrowser s.o i = true ∧ ∃ b cl, bsOf s i = some b ∧ clOf s cid = some cl ∧
      m = record s i cid gid sc b cl := by
  simp only [pstep] at hm
  split at hm
  · rename_i b cl hb hcl
    split at hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact absurd (List.mem_filter.1 hm).1 hn
      · have hm := List.mem_singleton.1 hm
        have hcl' : clOf s cid = some cl := by simpa [readCl, hc] using hcl
        simp only [readBs, hc, ↓reduceIte, liveBs] at hb
        split at hb
        · rename_i hl
          simp only [Bool.and_eq_true] at hl
          exact ⟨hl.1, hl.2, b, cl, hb, hcl', hm⟩
        · cases hb
    · exact absurd hm hn
  · exact absurd hm hn

/-- The record's scopes are among the client's allowed ones, its kind the ceiling narrowed to a person's. -/
theorem record_within (s : PSt) (i cid gid : Nat) (sc : List Scope) (b : Bs) (cl : Cl) :
    (∀ x ∈ (record s i cid gid sc b cl).scopes, x ∈ cl.allowed) ∧
      (record s i cid gid sc b cl).kind = Kinds.meet cl.ceil .person ∧ (record s i cid gid sc b cl).user = b.user ∧
      (record s i cid gid sc b cl).amr = b.amr ∧ (record s i cid gid sc b cl).authTime = b.authTime := by
  refine ⟨fun x hx => ?_, rfl, rfl, rfl, rfl⟩
  simpa [record] using (List.mem_filter.1 hx).2

/-- A consent or a step-up from a session that is not live writes nothing. -/
theorem consent_needs_live (G : PCfg) (hc : G.consentReads = true) (s : PSt) (t : Time) {i : Nat}
    (hd : authAux G.g s.o i = false) (cid gid : Nat) (sc : List Scope) (τ : Time) (seen : Bs) (scl : Cl) (j : Nat) :
    pstep G s t (.consent i cid gid sc τ seen scl) = s ∧ pstep G s t (.stepUp i j τ seen) = s := by
  have hb : readBs G s i seen = none := by simp [readBs, hc, liveBs, hd]
  constructor
  · simp only [pstep, hb]
  · simp only [pstep, hb]

/-- **RACE-2, the race.** A logout of browser session `i`, then any run, then a consent or a step-up from `i`: it
writes nothing (no grant, no pending step), whatever the request read before. -/
theorem logout_then_consent_writes_nothing (G : PCfg) (hc : G.consentReads = true) (s : PSt) (t : Time) {i : Nat}
    (hb : isBrowser s.o i = true) (es : List (Time × PEv)) (t2 : Time) (cid gid : Nat) (sc : List Scope) (τ : Time)
    (seen : Bs) (scl : Cl) (j : Nat) :
    pstep G (prun G (pstep G s t (.logout i)) es) t2 (.consent i cid gid sc τ seen scl) =
        prun G (pstep G s t (.logout i)) es ∧
      pstep G (prun G (pstep G s t (.logout i)) es) t2 (.stepUp i j τ seen) = prun G (pstep G s t (.logout i)) es := by
  have hd0 : DeadA (pstep G s t (.logout i)).o i := by
    unfold isBrowser at hb
    cases hx : findAux s.o i with
    | none => simp [hx] at hb
    | some x =>
      simp only [hx, Option.map_some, Option.getD_some, decide_eq_true_eq] at hb
      refine ⟨endAux (fun x => decide (x.id = i ∧ x.kind = .browser)) x, ?_, ?_⟩
      · unfold findAux at hx ⊢
        simp only [pstep]
        rw [find_id_map _ (fun y => ((kb_endAux _).1 y).1) i, hx]; rfl
      · have hxi : x.id = i := by
          unfold findAux at hx; simpa using (List.find?_some hx)
        simp [endAux, hxi, hb]
  exact consent_needs_live G hc _ t2 (deadA_auth G.g (deadA_run G _ es hd0)) cid gid sc τ seen scl j

theorem find_filter_of {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | y :: l => by
    by_cases hp : p y = true
    · simp [h y hp, hp]
    · by_cases hq : q y = true
      · simp [hq, hp, find_filter_of p q h l]
      · simp [hq, hp, find_filter_of p q h l]

/-- A step changes client `cid` only by a `setClient` of that id. -/
theorem clOf_step (G : PCfg) (s : PSt) (t : Time) (ev : PEv) (cid : Nat) (h : ∀ c, ev = .setClient c → c.id ≠ cid) :
    clOf (pstep G s t ev) cid = clOf s cid := by
  cases ev with
  | setClient c =>
    have hc := h c rfl
    simp only [pstep, clOf, List.find?_cons, hc]
    exact find_filter_of _ _ (fun x hx => by simp at hx ⊢; omega) _
  | change tok =>
    simp only [pstep]; split
    · split
      · simp [clOf, (pwTx_fields G s t _ _ _).2.2.1]
      · rfl
    · rfl
  | reset u => simp [pstep, clOf, (pwTx_fields G s t _ _ _).2.2.1]
  | endCred u => simp [pstep, clOf, (pwTx_fields G s t _ _ _).2.2.1]
  | login h out =>
    simp only [pstep]; split
    · simp [clOf, (issueOut_keeps G s t _ out).2.2.2.2.1]
    · rfl
  | rehash a h => simp only [pstep]; split <;> rfl
  | consent i cid gid sc τ seen scl =>
    simp only [pstep]; split
    · split <;> rfl
    · rfl
  | stepUp i j τ seen =>
    simp only [pstep]; split
    · split <;> rfl
    · rfl
  | off e => rfl
  | logout i => rfl
  | mail a => rfl
  | codeSpend k => rfl
  | codeLogin k out =>
    simp only [pstep]; split
    · simp [clOf, (issueOut_keeps G s t _ out).2.2.2.2.1]
    · rfl

theorem clOf_run (G : PCfg) (cid : Nat) : ∀ (s : PSt) (es : List (Time × PEv)),
    (∀ te ∈ es, ∀ c, te.2 = .setClient c → c.id ≠ cid) → clOf (prun G s es) cid = clOf s cid
  | _, [], _ => rfl
  | s, (t, e) :: es, h => by
    rw [show prun G s ((t, e) :: es) = prun G (pstep G s t e) es from rfl,
      clOf_run G cid _ es (fun te hte => h te (by simp [hte])), clOf_step G s t e cid (h (t, e) (by simp))]

/-- **RACE-3, the race.** A client changed (narrowed scopes, a lowered ceiling), then any run that does not change it
again, then a consent for it: the record holds only scopes the changed client may have, at its changed ceiling. -/
theorem client_change_then_consent (G : PCfg) (hc : G.consentReads = true) (s : PSt) (t : Time) (c : Cl)
    (es : List (Time × PEv)) (hes : ∀ te ∈ es, ∀ c', te.2 = .setClient c' → c'.id ≠ c.id) (t2 : Time)
    {i gid : Nat} {sc : List Scope} {τ : Time} {seen : Bs} {scl : Cl} {m : GM}
    (hm : m ∈ (pstep G (prun G (pstep G s t (.setClient c)) es) t2 (.consent i c.id gid sc τ seen scl)).gms)
    (hn : m ∉ (prun G (pstep G s t (.setClient c)) es).gms) :
    (∀ x ∈ m.scopes, x ∈ c.allowed) ∧ m.kind = Kinds.meet c.ceil .person := by
  obtain ⟨-, -, b, cl, -, hcl, rfl⟩ := consent_reads_own_tx G hc _ t2 hm hn
  have h1 : clOf (pstep G s t (.setClient c)) c.id = some c := by simp [pstep, clOf]
  rw [clOf_run G c.id _ es hes, h1] at hcl
  cases hcl
  exact ⟨(record_within _ _ _ _ _ _ _).1, rfl⟩

/-! ## Witnesses and controls (Offboard's `g0` and `o0`; Tokens' demo deploy `c0`, Alice, `tA`, `tR`, `tA2`, `tR2`) -/

def Gfix : PCfg := { g := g0 }
def Gsplit : PCfg := { g := g0, loginReads := false, consentReads := false, codeReads := false }

/-- Alice has a password row of hash 0. -/
def q0 : PSt := ⟨o0, fun a => if a = A then some 0 else none, 1, [], [], [], [], fun _ => none, fun _ => none⟩

theorem wf_q0 (G : PCfg) : Wf G q0 :=
  wf_empty G _ 1 (fun a h ha => by by_cases hA : a = A <;> simp [hA] at ha; omega)

/-- Alice's password login at 1: `tA`, `tR` (family 0), licensed by hash 0. -/
def L1 : Time × PEv := (1, .login (some 0) (.pair alice [1] [7] ['a'] ['b'] 1))
/-- A second password login's issue at 6 (`tA2`, `tR2`, family 1), its check having read hash 0. -/
def L6 (h : Nat) : Time × PEv := (6, .login (some h) (.pair alice [1] [7] ['c'] ['d'] 6))
/-- Alice's browser session 1 from her password, at 2 (`amr` [1], `auth_time` 2). -/
def bA : Bs := ⟨1, A, [1], 2⟩
def B2 : Time × PEv := (2, .login (some 0) (.browser bA 2))

/-- Witness (`cut_leaves_no_old_password_session` is not vacuous, and the `keep` exception is load-bearing): from the
reachable store after Alice's login and browser session, a reset, a change by `tA` and an `end_credentials` at 5 each commit (`pwOf`, the
counter). Before them `tA` and session 1 live; after the reset neither does; after the change session 1 is dead and
`tA` (the caller's family 0, licensed by the old hash 0) still authenticates; after `end_credentials` Alice has no
password row and `tA` is dead; a login with the new hash 1 at 6 after the reset issues a family that authenticates. -/
theorem cut_witness :
    let q1 := prun Gfix q0 [L1, B2]
    let r := pstep Gfix q1 5 (.reset alice)
    let c := pstep Gfix q1 5 (.change tA)
    (authTok g0 q1.o 5 tA 7).isSome = true ∧ authAux g0 q1.o 1 = true ∧
      (⟨.fam 0, A, 0⟩ : LicE) ∈ q1.lic ∧ (⟨.aux 1, A, 0⟩ : LicE) ∈ q1.lic ∧
    pwOf Gfix q1 5 (.reset alice) = some (A, none) ∧ r.nextH = q1.nextH + 1 ∧
      authTok g0 r.o 5 tA 7 = none ∧ authAux g0 r.o 1 = false ∧
      (authTok g0 (prun Gfix r [L6 1]).o 6 tA2 7).isSome = true ∧ (⟨.fam 1, A, 1⟩ : LicE) ∈ (prun Gfix r [L6 1]).lic ∧
    pwOf Gfix q1 5 (.change tA) = some (A, some 0) ∧ c.nextH = q1.nextH + 1 ∧
      (authTok g0 c.o 5 tA 7).isSome = true ∧ authAux g0 c.o 1 = false ∧
    pwOf Gfix q1 5 (.endCred alice) = some (A, none) ∧ (pstep Gfix q1 5 (.endCred alice)).nextH = q1.nextH + 1 ∧
      (pstep Gfix q1 5 (.endCred alice)).pw A = none ∧ authTok g0 (pstep Gfix q1 5 (.endCred alice)).o 5 tA 7 = none := by
  decide

/-- Witness of `change_ends_all_but_caller` (the keys, grants and other logins are load-bearing): on Offboard's
`w1` (Alice's login `tA`, her key `tK`, a browser session 1, a pending step 2, a code 3 and a grant 4, made at 2) and a
second login `tA2` at 3, a change by `tA` at 5 commits. Before it each one is live; after it only `tA`'s family
authenticates: the key, the other login, the browser session, the pending step, the code and the grant are dead. -/
theorem change_cut_witness :
    let qW : PSt := { q0 with o := orun g0 w1 [(3, .tok (.login alice [1] [7] ['c'] ['d']) .login 3)] }
    let c := pstep Gfix qW 5 (.change tA)
    (authTok g0 qW.o 5 tK 7).isSome = true ∧ (authTok g0 qW.o 5 tA2 7).isSome = true ∧
      authAux g0 qW.o 1 = true ∧ authAux g0 qW.o 4 = true ∧
    pwOf Gfix qW 5 (.change tA) = some (A, some 0) ∧ c.nextH = qW.nextH + 1 ∧
      (authTok g0 c.o 5 tA 7).isSome = true ∧ authTok g0 c.o 5 tK 7 = none ∧ authTok g0 c.o 5 tA2 7 = none ∧
      authAux g0 c.o 1 = false ∧ authAux g0 c.o 2 = false ∧ authAux g0 c.o 3 = false ∧ authAux g0 c.o 4 = false := by
  decide

/-- Control (RACE-1, probes RACE-1 through the change route and RACE-1b through the reset): the second login's check read
Alice's row with hash 0 (`q1.pw A = some 0`); a change by `tA` at 5, or a reset at 5, commits; the login issues at 6.
Today's split issues family 1, which authenticates, licensed by the old hash, while a new check with the old password
fails (`pw A = some 1`); the one event writes nothing. -/
theorem split_login_outlives_cut :
    let q1 := prun Gsplit q0 [L1]
    let ch := prun Gsplit q1 [(5, .change tA), L6 0]
    let rs := prun Gsplit q1 [(5, .reset alice), L6 0]
    let cf := prun Gfix (prun Gfix q0 [L1]) [(5, .change tA), L6 0]
    let rf := prun Gfix (prun Gfix q0 [L1]) [(5, .reset alice), L6 0]
    q1.pw A = some 0 ∧
    (authTok g0 ch.o 6 tA2 7).isSome = true ∧ (⟨.fam 1, A, 0⟩ : LicE) ∈ ch.lic ∧ ch.pw A = some 1 ∧
    (authTok g0 rs.o 6 tA2 7).isSome = true ∧ (⟨.fam 1, A, 0⟩ : LicE) ∈ rs.lic ∧ rs.pw A = some 1 ∧
    authTok g0 cf.o 6 tA2 7 = none ∧ (⟨.fam 1, A, 0⟩ : LicE) ∉ cf.lic ∧
    authTok g0 rf.o 6 tA2 7 = none ∧ (⟨.fam 1, A, 0⟩ : LicE) ∉ rf.lic := by
  decide

/-- Witness and control: two honest logins both checked hash 0; the first issues at 3
(`tA`) and rehashes at 4 (hash 1, `rehashed_from` 0); the second issues at 5 (`tA2`). With `rehashed_from` the second
issues; with the hash compare alone (`rehashLink := false`) it is refused. A reset after a rehash clears
`rehashed_from`: a login that checked hash 0 writes nothing after it. -/
theorem rehash_keeps_concurrent_login :
    let es := [(3, PEv.login (some 0) (.pair alice [1] [7] ['a'] ['b'] 3)), (4, .rehash A 0),
               (5, .login (some 0) (.pair alice [1] [7] ['c'] ['d'] 5))]
    let a := prun Gfix q0 es
    let b := prun { Gfix with rehashLink := false } q0 es
    let c := prun Gfix q0 [(3, .rehash A 0), (5, .reset alice),
                           (6, .login (some 0) (.pair alice [1] [7] ['c'] ['d'] 6))]
    (authTok g0 a.o 5 tA 7).isSome = true ∧ (authTok g0 a.o 5 tA2 7).isSome = true ∧ a.pw A = some 1 ∧
      a.prev A = some 0 ∧
    (authTok g0 b.o 5 tA 7).isSome = true ∧ authTok g0 b.o 5 tA2 7 = none ∧
    c.prev A = none ∧ authTok g0 c.o 6 tA2 7 = none := by
  decide

/-- Control (the email-code login): Alice's code 1, mailed at 1. Today's split: the code
spent at 2 (`otpVerify`'s Do), a reset at 3, the issue at 4 (`loginPair`): family 0 authenticates, licensed by code 1,
older than the reset (the counter was 2 at it). The fix (spend and issue in one Do, at 4) writes nothing: the reset
deleted the code. Witness: with no reset the fix issues and spends the code, and a second login with it writes
nothing. -/
theorem split_code_login_outlives_cut :
    let cl := (4, PEv.codeLogin 1 (.pair alice [1] [7] ['a'] ['b'] 4))
    let x := prun Gsplit q0 [(1, .mail A), (2, .codeSpend 1), (3, .reset alice), cl]
    let y := prun Gfix q0 [(1, .mail A), (3, .reset alice), cl]
    let z := prun Gfix q0 [(1, .mail A), cl]
    (prun Gsplit q0 [(1, .mail A)]).codes 1 = some A ∧ (prun Gsplit q0 [(1, .mail A)]).nextH = 2 ∧
    (authTok g0 x.o 4 tA 7).isSome = true ∧ (⟨.fam 0, A, 1⟩ : LicE) ∈ x.lic ∧
    authTok g0 y.o 4 tA 7 = none ∧ y.lic = [] ∧
    (authTok g0 z.o 4 tA 7).isSome = true ∧ z.codes 1 = none ∧
      (prun Gfix z [(5, .codeLogin 1 (.pair alice [1] [7] ['c'] ['d'] 5))]).lic = z.lic := by
  decide

/-- Client 9: a person's ceiling, scopes 1 and 2; narrowed: an agent's ceiling, scope 1. -/
def c9 : Cl := ⟨9, .person, [1, 2]⟩
def c9n : Cl := ⟨9, .agent, [1]⟩
def S2 : List (Time × PEv) := [(1, .setClient c9), B2]

/-- Control (RACE-2): the request read session 1 live (`bA`) and client 9; a logout at 3; the consent
at 4 and a step-up at 4. Today's: a live grant 4 whose record carries the dead session's `amr` and `auth_time`, and a
live pending step 5; the one event: neither. Witness: with no logout, the one event writes the grant from the live row. -/
theorem split_consent_outlives_logout :
    let ev := (4, PEv.consent 1 9 4 [1] 4 bA c9)
    let su := (4, PEv.stepUp 1 5 4 bA)
    let x := prun Gsplit q0 (S2 ++ [(3, .logout 1), ev, su])
    let y := prun Gfix q0 (S2 ++ [(3, .logout 1), ev, su])
    let z := prun Gfix q0 (S2 ++ [ev])
    bsOf (prun Gsplit q0 S2) 1 = some bA ∧ authAux g0 (prun Gsplit q0 S2).o 1 = true ∧
    authAux g0 x.o 1 = false ∧ authAux g0 x.o 4 = true ∧ gmOf x 4 = some ⟨4, A, 9, [1], .person, [1], 2, 1⟩ ∧
      authAux g0 x.o 5 = true ∧
    authAux g0 y.o 4 = false ∧ y.gms = [] ∧ authAux g0 y.o 5 = false ∧
    authAux g0 z.o 4 = true ∧ gmOf z 4 = some ⟨4, A, 9, [1], .person, [1], 2, 1⟩ := by
  decide

/-- Control (RACE-3): the request read client 9 (scopes 1 and 2, a person's ceiling); the client is
narrowed at 3 (scope 1, an agent's ceiling); the consent at 4 asks 1 and 2. Today's record: scopes 1 and 2, kind
person; the one event's: scope 1, kind agent. -/
theorem split_consent_keeps_old_client :
    let ev := (4, PEv.consent 1 9 4 [1, 2] 4 bA c9)
    let x := prun Gsplit q0 (S2 ++ [(3, .setClient c9n), ev])
    let y := prun Gfix q0 (S2 ++ [(3, .setClient c9n), ev])
    (gmOf x 4).map (·.scopes) = some [1, 2] ∧ (gmOf x 4).map (·.kind) = some .person ∧
    (gmOf y 4).map (·.scopes) = some [1] ∧ (gmOf y 4).map (·.kind) = some .agent := by
  decide

end Z0laws.CredTx

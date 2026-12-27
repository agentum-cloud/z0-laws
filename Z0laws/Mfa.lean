import Mathlib.Tactic
import Z0laws.Throttle

/-!
# Mfa: TOTP and recovery codes, the second step, enrolment, `amr`

The rules ("Lean laws"; "one step and one code accepted
once"):

> a TOTP time step is accepted at most once per user (a `last_step` stored and raised by one conditional UPDATE under
> SERIALIZABLE: a step lte last_step is refused, two concurrent logins with the same step: one wins), and a recovery
> code is accepted at most once (a used code is marked in the same transaction).

- `totp_once`: over any run, the steps accepted for one factor strictly increase; so a (factor, step) is accepted at
  most once and a step ≤ `last_step` never is.
- `totp_window`: an accepted step s satisfies `now_step - 1 ≤ s ≤ now_step`, `now_step` from the store's clock.
- `recovery_once`: a recovery code gives at most one login; a new set voids every older code.
- `pending_once`: a pending step yields at most one login; none after 5 wrong codes, its expiry, or a revoke of its user.
- `enrolled_needs_second` (with `amr_honest`): a login family of a user whose factor was confirmed before the issue
  carries `otp` and came through a consumed pending step; `mfa ∈ amr ↔ pwd ∈ amr ∧ otp ∈ amr`.
- `enrol_pending_until_proven`: an unconfirmed factor gates nothing and accepts nothing; it is confirmed only by a code of
  its own secret.
- `factor_by_own_login`: enrol, confirm, regenerate and remove come only from a person's own login access token (the end
  of the last passkey, which takes the codes along, is the one other way anything enrolled changes).
- `reset_keeps_factor`: reset leaves the factor and the codes unchanged.
- `totp_throttled`: judged second-step attempts per account per window ≤ L across all challenges.

The throttle (NIST SP 800-63B 5.2.2: at most 100 consecutive failed attempts):
The decay: the count halves each whole hour since the last refused code
(`failures >> least(31, hours since failed_at)`), and a right TOTP code no longer clears it.
- `locked_refuses`: while the count read at `now` is at `max_failures`, no TOTP code is accepted or counted at `now`;
  the lock ends by the decay, a right recovery code, or a remove (it replaces `totp_lockout`, which the decay makes
  false: `lockout_witness`).
- `success_resets`: a second step won by a RECOVERY code sets `failures` to 0; `totp_success_keeps_count`: one won by a
  TOTP code keeps `failures` and `failed_at`.
- `remove_counts`: both callers of the shared judge (the second step and the remove) count a refused TOTP code.
- `unopened_not_counted`: a seal that does not open under the deployed key counts nothing.
- `at_most_max_wrong`: in n whole hours, at most `max + n·⌈max/2⌉` TOTP codes are compared and refused, right TOTP
  codes in between included.

RFC 6238 §5.2: "The verifier MUST NOT accept the second attempt of the same OTP after the successful validation has
been issued for the first OTP". ASVS V6.5.1: TOTPs and lookup secrets are only successfully usable once.

Model. Per user: at most one factor (`fac u`: its sealed secret, `last_step`, `confirmed_at IS NOT NULL`; the partial
unique index makes it a function of the user) and the ghost `gen u`, the number of enrolments: the factor is named by
`(u, gen u)`. The recovery rows `used u h` (none: no row; `some b`: `used_at IS NOT NULL`) with the ghost `cgen u`, the
number of sets. `pk u`: a passkey of the user is on; the event `passkey` turns it on and off, and who may is
`Passkey.cred_write_check`'s. A second step answered BY a passkey is `Passkey`'s (`asserts_own_user`): the families of this
file are those of a code. The pending second steps `pend` (rows of `identity.token` kind `mfa`: id, user, first factor, wrong
codes, expiry, `used_at`, revoked), the login families issued `fams` (user, `amr`, the pending step consumed, and the
ghost `gated`: a factor of the user was on when it was issued), and the ghost log of accepted proofs (a TOTP step of
a factor, a code of a set). An event is one SERIALIZABLE transaction at the database instant `now` (`now()`: the step
is `now / 30`, never a time from the request). SERIALIZABLE makes the committed transactions a serial order and an
aborted one writes nothing: `run` of the committed events covers every interleaving (`Sched`, `committed`). Every
weakening is a field of `Cfg` that changes the real `step`; the design is `dk o`, the defaults.

Laws (each name below is a theorem; controls are the real step with one guard cut, the design beside it):
* totp_once: `totp_steps_increase`, `totp_step_once`, `le_last_refused`, `same_step_one_wins`. Controls
  `le_guard_accepts_twice`, `ne_guard_replays`, `stale_read_both_win`.
* the set of factors: the codes are of the person and not of the authenticator. `codes_of_the_set`: a code is judged
  while any factor is on; `set_widens`: whoever was let in while the codes were the authenticator's is let in now. The
  gate of a first factor (`enrolled_needs_second`), `unconfirmed_gates_nothing`, the new set and the remove read the set
  too: a remove leaves the codes to a passkey that stays, the one it was answered with spent. Witness `passkey_only_witness`,
  with the authenticator's own codes as its control. Who draws the codes, who holds them and when they end:
  `ResetFactors`.
* `remove_needs_authenticator`: with no authenticator on, a remove changes nothing, spends no code and counts none.
* totp_window: `totp_in_window_step` (the event that appends `(u, totp g s)` to the log presented `s` in the window of
  ITS instant), lifted to runs by `appended_by` as `totp_in_window`. Controls `window_cut_accepts_out_of_window` (the
  auditor's run), `no_window_accepts_old_code` (with the design refusing step T+1).
* recovery_once: `recovery_once`, `same_code_one_wins`, `regen_voids_old`. Controls `no_used_check_accepts_twice`,
  `split_mark_accepts_twice`, `regen_keeping_old_accepts`.
* pending_once: `pending_once`, `pending_wrong_le_cap`, `pending_refused`, `reset_revokes_pending`,
  `closed_gives_nothing`. Control `uncounted_wrong_guesses_forever`.
* enrolled_needs_second, amr_honest: `enrolled_needs_second`, `amr_honest`. Controls `reset_bypass_issues_gated`,
  `email_mfa_dishonest`.
* enrol_pending_until_proven: `unconfirmed_gates_nothing`, `unconfirmed_accepts_nothing`, `confirm_by_own_code`.
  Controls `unconfirmed_check_cut_accepts`, `confirm_without_code`.
* factor_by_own_login: `factor_by_own_login`. Control `key_enrols`.
* reset_keeps_factor: `reset_keeps_factor` (a frame of the step: true by its definition; its content is
  `enrolled_needs_second` over runs with resets). Control `reset_clearing_bypasses`.
* totp_throttled: `totp_throttled`, an instance of `Throttle.throttle_at_most_L_admitted` whose content is the KEY:
  every second-step attempt of an account, whatever its challenge, is a worker of the account's one key. Control
  `per_challenge_key_admits_more`. The theorem is Throttle's law verbatim; the account key is a fact of the Go (in the
  checklist). RFC 4226 §7.3 is met by the Go throttle, not by this restatement.
* SEC with the decay: `locked_refuses` (per event); `success_resets`, `totp_success_keeps_count` (frames of `win`);
  `remove_counts` (per event, both callers); `unopened_not_counted` (per event); `at_most_max_wrong` (over runs whose
  instants never step back inside `[t0, t0 + 3600·n]`, with no reset of the stored count (`noReset`), each event judged
  on the state the run reached before it, `wrongCount`; through `wrong_le_budget`, `eff_decay`, `halve`). Witnesses
  `lockout_witness`, `wrong_count_witness`, `decay_witness` (the bound met: 3 = 2 + 1·1). Controls
  `no_lock_judges_more` (the cap cut from the WHERE), `remove_uncounted_judges_more`, `count_unopened_locks_all`,
  `clock_back_judges_more` (the clock stepped back: 8 > 6), `totp_reset_judges_more` (the old reset by a right TOTP
  code: 3 > 2); the pending row's own counter keeps `uncounted_wrong_guesses_forever`.

What the Go must satisfy (each a hypothesis or a statement of the model, and a test of M1):
- [ ] the TOTP judge is ONE `UPDATE identity.mfa SET last_step = $s WHERE user_id = $u AND confirmed_at IS NOT NULL AND
  last_step < $s RETURNING`, `$s` in {T-1, T}, T = `floor(extract(epoch from now())/30)`, the code compared with the
  secret's code at `$s` (`judge`, `inWindow`); in the transaction that consumes the pending row and issues the login;
- [ ] CONFIRM raises `last_step` by the same conditional UPDATE: `UPDATE identity.mfa SET confirmed_at = now(),
  last_step = $s WHERE user_id = $u AND confirmed_at IS NULL AND last_step < $s RETURNING` (`step`, `.confirm`): a
  confirm that only sets `confirmed_at` leaves the enrolment code replayable as a second step in the same 30 s;
- [ ] the recovery judge is ONE `UPDATE identity.recovery SET used_at = now() WHERE user_id = $u AND digest = $d AND
  used_at IS NULL AND identity.factor_on($u) RETURNING`, in that same transaction (`split_mark_accepts_twice`,
  `codes_of_the_set`); a new set DELETEs every older row;
- [ ] the pending row is consumed by `UPDATE identity.token SET used_at = now() WHERE id_digest = $c AND kind = 'mfa' AND
  used_at IS NULL AND revoked_at IS NULL AND expires_at > now() AND attempts < 5 RETURNING user_id, amr`; a wrong code
  COMMITS `attempts = attempts + 1` by an UPDATE with the same live WHERE (`used_at IS NULL AND revoked_at IS NULL AND
  expires_at > now() AND attempts < 5`: the model counts only on a live row, `pending_wrong_le_cap`;
  `uncounted_wrong_guesses_forever`); a consume that returns 0 rows after the mfa or recovery UPDATE rolls the whole
  transaction back; its id is the primary key (`start`);
- [ ] a first factor of a user with a factor on (`identity.factor_on`: the authenticator or a passkey) inserts a
  pending row and issues nothing, on EVERY path (`/login`,
  email verify, reset, the login page): `reset_bypass_issues_gated`; an unconfirmed factor gates nothing;
- [ ] `amr`: `["pwd"]`, `["email"]`, `["pwd","otp","mfa"]`, `["email","otp"]` (`amrOf`);
- [ ] enrol, confirm, regenerate and remove act on the caller's own user and need a person's login access token (no key,
  no client token: `ownLogin`); enrol, regenerate and remove need `reauth`; regenerate needs a factor on and
  `mfa` in the login's `amr`; remove asks for an authenticator that is on BEFORE it judges a code
  (`remove_needs_authenticator`), judges a code as the second step does, spends it, and leaves the other
  codes while a passkey is on; confirm compares with the factor's OWN secret, in the window;
- [ ] a reset revokes the user's pending rows and keeps `identity.mfa` and `identity.recovery`;
- [ ] every second-step attempt passes the throttle keyed by the ACCOUNT before the code is judged (Throttle.lean's
  hypotheses: the insert committed before the count, one clock);
- [ ] a 40001/40P01 retry re-runs the whole transaction; no decision is carried over (`stale_read_both_win`).
- [ ] SEC (all in the one SERIALIZABLE transaction of the attempt): with `d = failures >> least(31,
  greatest(0, floor(extract(epoch from now() - failed_at) / 3600)))` (the clamp: `hoursSince`; without `greatest` a
  `failed_at` after `now()` gives a negative shift, which PostgreSQL masks to a wiped count), the TOTP judge's UPDATE also has `AND d < $max` and leaves
  `failures` and `failed_at` unchanged (`unlocked`, `use`); the recovery judge's transaction also runs `UPDATE
  identity.mfa SET failures = 0 WHERE user_id = $u` (`use`); a TOTP code the judge refused (no step matched, or the
  UPDATE returned 0 rows) with the seal opened runs `UPDATE identity.mfa SET failures = d + 1, failed_at = now() WHERE
  user_id = $u AND d < $max` and COMMITS, in `secondFactor`, for both callers (`failFac`); a seal that does not open
  counts nothing; a recovery code never counts; the pending row's counter is unchanged; the stored `failures` never
  exceeds `$max` (`at_most_max_wrong`'s start). The bound assumes `now()` does not step back (`clock`); a step back is
  not excluded by the database, and with the clamp it keeps the count rather than wiping it (`clock_back_judges_more`
  shows the bound loosens, `future_failed_at_keeps_count` that nothing unlocks). Go test: `failed_at = now() + 1s` at
  the cap keeps the count and refuses the right code.

Not modelled (SEC): the confirm does not consult `opens` (a confirm under a bad key fails in the Go; no law is about
it); the notice `PurposeFactorLocked` and the log line (an effect outside the store: the Go sends it when the increment
returns `failures = $max`); the setting's bounds (`maxFail` is any number; 1 to 100 is the setting's).

Not modelled: the password change (it writes no MFA row: a test); refresh and keys (`amr` is a column of the family:
a refresh copies it, a key has none; Tokens.lean and T10); the revocation of families by a reset (Tokens.lean); the
10-minute enrolment age; `z0identity mfa reset`; the HMAC, the sealing, the digests (`otp` is any function, a set's
digests are values); randomness (a pending id taken is refused by the primary key, never re-used); the throttle inside
`step` (a separate law); the set the first factor brings (the model's sets come from `regen` only;
`ResetFactors.first_brings`); the
"Instances" (`Kinds.person_token_origin` with the kind `mfa`, the `$request.amr` and `$request.auth_age` sources folded as
`$request.scopes` in Sources.lean): skipped, each is a separate module's instance, not a law of this model; expiry "forever" (`now()` is the transaction start, so commit order and `now` order can differ:
the one-step `pending_refused` is the content).
-/

namespace Z0laws.Mfa

abbrev User := Nat
abbrev Code := Nat
abbrev Hash := Nat

inductive Amr | pwd | email | otp | mfa
  deriving DecidableEq, Repr

/-- A first factor: a password, or an email code. -/
inductive First | pwd | email
  deriving DecidableEq, Repr

def First.amr : First → Amr
  | .pwd => .pwd
  | .email => .email

inductive Kind | person | agent | machine
  deriving DecidableEq, Repr

/-- The credential of a request: a login access token, an API key, a client's token. -/
inductive Cred | login | key | client
  deriving DecidableEq, Repr

/-- The caller of an account route: its user, kind, credential, a fresh login (`reauth`), its login's `amr`. -/
structure Pr where
  user : User
  kind : Kind
  cred : Cred
  fresh : Bool
  amr : List Amr
  deriving DecidableEq, Repr

/-- An accepted proof: a TOTP step of the factor `gen`, or a code of the set `gen`. -/
inductive Proof
  | totp (gen s : Nat)
  | recovery (gen : Nat) (h : Hash)
  deriving DecidableEq, Repr

/-- A presented second factor: a TOTP code for the step the Go matched, or a recovery code's digest. -/
inductive Ans
  | totp (c : Code) (s : Nat)
  | recovery (h : Hash)
  deriving DecidableEq, Repr

structure Factor where
  sec : Nat
  last : Nat
  confirmed : Bool
  /-- `failures`: the decayed count written by the last refused TOTP code. -/
  failures : Nat
  /-- `failed_at`: the instant of that last refused code. -/
  failedAt : Nat
  deriving DecidableEq, Repr

structure Pend where
  id : Nat
  user : User
  first : First
  attempts : Nat
  expires : Nat
  used : Bool
  dead : Bool
  deriving DecidableEq, Repr

structure Fam where
  user : User
  amr : List Amr
  via : Option Nat
  gated : Bool
  deriving DecidableEq, Repr

structure St where
  fac : User → Option Factor
  gen : User → Nat
  used : User → Hash → Option Bool
  cgen : User → Nat
  pend : List Pend
  fams : List Fam
  log : List (User × Proof)
  /-- A live passkey of the user is on. -/
  pk : User → Bool

inductive Ev
  /-- a first factor passed; `pid` the id a pending row gets -/
  | login (u : User) (f : First) (pid : Nat)
  /-- a reset by email code: revokes the user's pending rows, then as a login by email -/
  | reset (u : User) (pid : Nat)
  | second (pid : Nat) (a : Ans)
  | enrol (p : Pr) (sec : Nat)
  | confirm (p : Pr) (c : Code) (s : Nat)
  | regen (p : Pr) (hs : List Hash)
  | remove (p : Pr) (a : Ans)
  /-- The user's first passkey came on (`true`), or the last one went, by whichever way (`false`). -/
  | passkey (u : User) (b : Bool)
  deriving DecidableEq, Repr

inductive Guard | lt | le | ne
  deriving DecidableEq, Repr

def Guard.ok : Guard → Nat → Nat → Bool
  | .lt, l, s => decide (l < s)
  | .le, l, s => decide (l ≤ s)
  | .ne, l, s => decide (l ≠ s)

/-- `otp sec s`: the code of secret `sec` at step `s`. The rest are the guards; the design is the defaults. -/
structure Cfg where
  otp : Nat → Nat → Code
  ttl : Nat := 300
  cap : Nat := 5
  guard : Guard := .lt
  window : Bool := true
  usedCheck : Bool := true
  confirmedCheck : Bool := true
  confirmCheck : Bool := true
  credCheck : Bool := true
  countWrong : Bool := true
  resetBypass : Bool := false
  resetClears : Bool := false
  emailMfa : Bool := false
  keepOld : Bool := false
  /-- `identity.mfa.max_failures`. -/
  maxFail : Nat := 100
  /-- Whether a sealed secret opens under the deployed key encryption key(s): a function of the deploy, fixed for a run. -/
  opens : Nat → Bool := fun _ => true
  lockCheck : Bool := true
  countUnopened : Bool := false
  removeCounts : Bool := true
  /-- A right TOTP code sets `failures = 0` (the earlier judge; a control). -/
  totpResets : Bool := false
  /-- A recovery code is judged only while the AUTHENTICATOR is on (the form before the codes were the set's; a control). -/
  codesOfTotp : Bool := false

/-- The design. -/
def dk (o : Nat → Nat → Code) : Cfg := { otp := o }

/-- Steps T-1 and T of the database instant (RFC 6238 §5.2: one step of network delay; never a later step). -/
def inWindow (now s : Nat) : Bool := decide (s ≤ now / 30 ∧ now / 30 ≤ s + 1)

/-- The whole hours since `failed_at`, CLAMPED at 0: `greatest(0, floor(extract(epoch from now() - failed_at) /
3600))`. A `failed_at` later than `now()` (`now()` is the transaction's start; a host clock can step back) reads 0
hours: the count is kept, never wiped. The clamp is `Nat` subtraction here; in SQL it must be written, because a
negative shift count is masked, not clamped (`100 >> -1` = 0 on PostgreSQL 18). -/
def hoursSince (fa now : Nat) : Nat := (now - fa) / 3600

theorem hoursSince_clamped {fa now : Nat} (h : now ≤ fa) : hoursSince fa now = 0 := by
  unfold hoursSince; rw [Nat.sub_eq_zero_of_le h]

/-- The count as read at `now`: `failures >> least(31, hours)`, the hours clamped (`hoursSince`),
halving each whole hour since the last refused code. -/
def eff (f : Factor) (now : Nat) : Nat := f.failures / 2 ^ min 31 (hoursSince f.failedAt now)

/-- The factor is below the cap (`eff < $max` in the UPDATE's WHERE). -/
def unlocked (k : Cfg) (f : Factor) (now : Nat) : Bool := !k.lockCheck || decide (eff f now < k.maxFail)

def confirmed (st : St) (u : User) : Bool :=
  match st.fac u with
  | some f => f.confirmed
  | none => false

/-- A second factor of the user is on: the authenticator or a passkey (`identity.factor_on`). -/
def on (st : St) (u : User) : Bool := confirmed st u || st.pk u

/-- The judge of a second factor: the code checked in the window, and the WHERE of the one UPDATE. -/
def judge (k : Cfg) (st : St) (u : User) (now : Nat) : Ans → Bool
  | .totp c s =>
    match st.fac u with
    | some f => k.opens f.sec && unlocked k f now && (!k.confirmedCheck || f.confirmed) && (!k.window || inWindow now s) &&
        decide (k.otp f.sec s = c) && k.guard.ok f.last s
    | none => false
  | .recovery h => (if k.codesOfTotp then confirmed st u else on st u) &&
    match st.used u h with
    | some false => true
    | some true => !k.usedCheck
    | none => false

/-- What the UPDATEs write: `last_step = $s` (the count kept; `totpResets` is the old `failures = 0`), or
`used_at = now()` and `failures = 0` (a recovery code is the documented unlock). -/
def use (k : Cfg) (st : St) (u : User) : Ans → St
  | .totp _ s => { st with fac := Function.update st.fac u ((st.fac u).map fun f =>
      { f with last := s, failures := if k.totpResets then 0 else f.failures }) }
  | .recovery h => { st with used := fun v g => if v = u ∧ g = h then some true else st.used v g
                             fac := Function.update st.fac u ((st.fac u).map fun f => { f with failures := 0 }) }

/-- A TOTP code the judge refused counts when the seal opened and the factor is below the cap at `now`; a recovery
code never counts (128 bits). -/
def counts (k : Cfg) (st : St) (u : User) (now : Nat) : Ans → Bool
  | .totp _ _ =>
    match st.fac u with
    | some f => (k.opens f.sec || k.countUnopened) && unlocked k f now
    | none => false
  | .recovery _ => false

/-- `UPDATE identity.mfa SET failures = (failures >> least(31, hours)) + 1, failed_at = now() WHERE user_id = $u AND
(failures >> least(31, hours)) < $max`, when the code counts. -/
def failFac (k : Cfg) (st : St) (u : User) (now : Nat) (a : Ans) : User → Option Factor :=
  if counts k st u now a then
    Function.update st.fac u ((st.fac u).map fun f => { f with failures := eff f now + 1, failedAt := now })
  else st.fac

def proofOf (st : St) (u : User) : Ans → Proof
  | .totp _ s => .totp (st.gen u) s
  | .recovery h => .recovery (st.cgen u) h

def amrOf (k : Cfg) : First → List Amr
  | .pwd => [.pwd, .otp, .mfa]
  | .email => if k.emailMfa then [.email, .otp, .mfa] else [.email, .otp]

/-- The pending row's WHERE. -/
def live (k : Cfg) (now : Nat) (p : Pend) : Bool :=
  !p.used && !p.dead && decide (now < p.expires) && decide (p.attempts < k.cap)

def setPend (ps : List Pend) (i : Nat) (f : Pend → Pend) : List Pend := ps.map fun q => if q.id = i then f q else q

def ownLogin (k : Cfg) (p : Pr) : Bool := !k.credCheck || (decide (p.kind = .person) && decide (p.cred = .login))

/-- A first factor passed: with a factor on, a pending row (refused if its id is taken: the primary key);
otherwise a login family. -/
def start (k : Cfg) (st : St) (now : Nat) (u : User) (f : First) (pid : Nat) : St :=
  if on st u then
    if st.pend.any (fun q => decide (q.id = pid)) then st
    else { st with pend := st.pend ++ [⟨pid, u, f, 0, now + k.ttl, false, false⟩] }
  else { st with fams := st.fams ++ [⟨u, [f.amr], none, on st u⟩] }

/-- A second step that won: the UPDATE, the pending row consumed, the proof logged, the family issued; one commit. -/
def win (k : Cfg) (st : St) (p : Pend) (a : Ans) : St :=
  { use k st p.user a with
    pend := setPend st.pend p.id fun q => { q with used := true }
    log := st.log ++ [(p.user, proofOf st p.user a)]
    fams := st.fams ++ [⟨p.user, amrOf k p.first, some p.id, on st p.user⟩] }

def step (k : Cfg) (st : St) : Nat × Ev → St
  | (now, .login u f pid) => start k st now u f pid
  | (now, .reset u pid) =>
    let st' : St := { st with
      pend := st.pend.map fun q => if q.user = u then { q with dead := true } else q
      fac := if k.resetClears then Function.update st.fac u none else st.fac }
    if k.resetBypass then { st' with fams := st'.fams ++ [⟨u, [.email], none, on st' u⟩] }
    else start k st' now u .email pid
  | (now, .second pid a) =>
    match st.pend.find? (fun q => decide (q.id = pid)) with
    | none => st
    | some p =>
      if live k now p then
        if judge k st p.user now a then win k st p a
        else if k.countWrong then
          { st with pend := setPend st.pend p.id (fun q => { q with attempts := q.attempts + 1 }), fac := failFac k st p.user now a }
        else { st with fac := failFac k st p.user now a }
      else st
  | (_, .enrol p sec) =>
    if ownLogin k p && p.fresh && !confirmed st p.user then
      { st with gen := Function.update st.gen p.user (st.gen p.user + 1)
                fac := Function.update st.fac p.user (some ⟨sec, 0, false, 0, 0⟩) }
    else st
  | (now, .confirm p c s) =>
    match st.fac p.user with
    | some f =>
      if ownLogin k p && !f.confirmed && (!k.confirmCheck || (inWindow now s && decide (k.otp f.sec s = c))) &&
          decide (f.last < s) then
        { st with fac := Function.update st.fac p.user (some { f with confirmed := true, last := s })
                  log := st.log ++ [(p.user, .totp (st.gen p.user) s)] }
      else st
    | none => st
  | (_, .regen p hs) =>
    if ownLogin k p && p.fresh && p.amr.contains .mfa && on st p.user then
      { st with cgen := Function.update st.cgen p.user (st.cgen p.user + 1)
                used := fun v h => if v = p.user then (if h ∈ hs then some false else if k.keepOld then st.used v h
                  else none) else st.used v h }
    else st
  | (now, .remove p a) =>
    if ownLogin k p && p.fresh && confirmed st p.user && judge k st p.user now a then
      let st' := use k st p.user a
      { st' with fac := Function.update st'.fac p.user none
                 used := fun v h => if v = p.user ∧ st.pk v = false then none else st'.used v h
                 log := st.log ++ [(p.user, proofOf st p.user a)] }
    else if ownLogin k p && p.fresh && confirmed st p.user && k.removeCounts then
      { st with fac := failFac k st p.user now a }
    else st
  | (_, .passkey u b) =>
    { st with pk := Function.update st.pk u b
              used := fun v h => if v = u ∧ b = false ∧ confirmed st v = false then none else st.used v h }

def run (k : Cfg) : St → List (Nat × Ev) → St
  | st, [] => st
  | st, e :: es => run k (step k st e) es

/-- A schedule: events in the order their commits or aborts happened, with the outcome. -/
abbrev Sched := List ((Nat × Ev) × Bool)

/-- The committed events in their serial order; an aborted one writes nothing. -/
def committed (sc : Sched) : List (Nat × Ev) := sc.filterMap fun x => if x.2 then some x.1 else none

/-! ## Invariants -/

/-- The steps accepted for the factor `(u, g)`, in the log's order. -/
def totpOf (u : User) (g : Nat) : User × Proof → Option Nat
  | (v, .totp g' s) => if v = u ∧ g' = g then some s else none
  | (_, .recovery _ _) => none

theorem mem_totpOf {u : User} {g a : Nat} {l : List (User × Proof)} :
    a ∈ l.filterMap (totpOf u g) ↔ (u, Proof.totp g a) ∈ l := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, p⟩, hm, hp⟩
    cases p with
    | totp g' s =>
      simp only [totpOf] at hp
      split at hp
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp; exact hm
      · cases hp
    | recovery _ _ => simp [totpOf] at hp
  · intro h; exact ⟨_, h, by simp [totpOf]⟩

theorem pw_single {α β : Type} (f : α → Option β) (x : α) {R : β → β → Prop} : ([x].filterMap f).Pairwise R := by
  cases hx : f x <;> simp [hx]

structure InvT (log : List (User × Proof)) (fac : User → Option Factor) (gen : User → Nat) : Prop where
  le : ∀ u g s, (u, Proof.totp g s) ∈ log → g ≤ gen u ∧ ∀ f, fac u = some f → g = gen u → s ≤ f.last
  inc : ∀ u g, (log.filterMap (totpOf u g)).Pairwise (· < ·)

theorem invT_accept {log fac gen} (hi : InvT log fac gen) {u : User} {f : Factor} {s : Nat} (hf : fac u = some f)
    (hs : f.last < s) (f' : Factor) (hf' : f'.last = s) :
    InvT (log ++ [(u, .totp (gen u) s)]) (Function.update fac u (some f')) gen where
  le := by
    intro v g s' hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨hg, hl⟩ := hi.le v g s' hm
      refine ⟨hg, fun f'' hf'' hgv => ?_⟩
      by_cases hv : v = u
      · subst hv
        simp only [Function.update_self, Option.some.injEq] at hf''
        subst hf''
        have := hl f hf hgv
        omega
      · rw [Function.update_of_ne hv] at hf''
        exact hl f'' hf'' hgv
    · simp only [List.mem_singleton, Prod.mk.injEq, Proof.totp.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine ⟨le_refl _, fun f'' hf'' _ => ?_⟩
      simp only [Function.update_self, Option.some.injEq] at hf''
      subst hf''; omega
  inc := by
    intro v g
    rw [List.filterMap_append, List.pairwise_append]
    refine ⟨hi.inc v g, pw_single _ _, ?_⟩
    intro a ha b hb
    by_cases h : u = v ∧ gen u = g
    · obtain ⟨rfl, rfl⟩ := h
      simp only [List.filterMap_cons, List.filterMap_nil, totpOf, and_self, ite_true, List.mem_singleton] at hb
      subst hb
      have := (hi.le _ _ a (mem_totpOf.1 ha)).2 f hf rfl
      omega
    · simp [totpOf, h] at hb

theorem invT_log {log fac gen} (hi : InvT log fac gen) (x : User × Proof) (hx : ∀ u g s, x ≠ (u, .totp g s)) :
    InvT (log ++ [x]) fac gen where
  le := by
    intro v g s hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hi.le v g s hm
    · simp only [List.mem_singleton] at hm; exact absurd hm.symm (hx v g s)
  inc := by
    intro v g
    have : [x].filterMap (totpOf v g) = [] := by
      obtain ⟨w, p⟩ := x
      cases p with
      | totp g' s => exact absurd rfl (hx w g' s)
      | recovery _ _ => rfl
    rw [List.filterMap_append, this, List.append_nil]; exact hi.inc v g

theorem invT_enrol {log fac gen} (hi : InvT log fac gen) (u : User) (f' : Factor) :
    InvT log (Function.update fac u (some f')) (Function.update gen u (gen u + 1)) where
  le := by
    intro v g s hm
    obtain ⟨hg, hl⟩ := hi.le v g s hm
    by_cases hv : v = u
    · subst hv
      simp only [Function.update_self]
      exact ⟨by omega, fun _ _ h => by omega⟩
    · simp only [Function.update_of_ne hv]; exact ⟨hg, hl⟩
  inc := hi.inc

theorem invT_remove {log fac gen} (hi : InvT log fac gen) (u : User) :
    InvT log (Function.update fac u none) gen where
  le := by
    intro v g s hm
    obtain ⟨hg, hl⟩ := hi.le v g s hm
    refine ⟨hg, fun f hf hgv => ?_⟩
    by_cases hv : v = u
    · subst hv; simp at hf
    · rw [Function.update_of_ne hv] at hf; exact hl f hf hgv
  inc := hi.inc

/-- A factor table that changes no `last_step` (only `failures`) keeps the invariant. -/
theorem invT_fac {log fac gen} (hi : InvT log fac gen) (fac' : User → Option Factor)
    (h : ∀ u f', fac' u = some f' → ∃ f, fac u = some f ∧ f.last = f'.last) : InvT log fac' gen where
  le := by
    intro v g s hm
    obtain ⟨hg, hl⟩ := hi.le v g s hm
    refine ⟨hg, fun f' hf' hgv => ?_⟩
    obtain ⟨f, hf, he⟩ := h v f' hf'
    rw [← he]; exact hl f hf hgv
  inc := hi.inc

/-- Raising or clearing `failures` of one user's factor changes no `last_step`. -/
theorem upd_last (fac : User → Option Factor) (u : User) (φ : Factor → Factor) (hφ : ∀ f, (φ f).last = f.last) :
    ∀ v f', Function.update fac u ((fac u).map φ) v = some f' → ∃ f, fac v = some f ∧ f.last = f'.last := by
  intro v f' h
  by_cases hv : v = u
  · subst hv
    simp only [Function.update_self] at h
    cases e : fac v with
    | none => simp [e] at h
    | some f => simp only [e, Option.map_some, Option.some.injEq] at h; exact ⟨f, rfl, h ▸ (hφ f).symm⟩
  · rw [Function.update_of_ne hv] at h; exact ⟨f', h, rfl⟩

theorem failFac_last (k : Cfg) (st : St) (u : User) (now : Nat) (a : Ans) :
    ∀ v f', failFac k st u now a v = some f' → ∃ f, st.fac v = some f ∧ f.last = f'.last := by
  unfold failFac; split
  · exact upd_last _ _ _ fun _ => rfl
  · intro v f' h; exact ⟨f', h, rfl⟩

/-- A change of `failures` keeps every projection that ignores it. -/
theorem upd_map (fac : User → Option Factor) (u : User) (φ : Factor → Factor) {β : Type} (g : Factor → β)
    (hφ : ∀ f, g (φ f) = g f) (v : User) : (Function.update fac u ((fac u).map φ) v).map g = (fac v).map g := by
  by_cases hv : v = u
  · subst hv; simp only [Function.update_self]; cases fac v <;> simp [hφ]
  · rw [Function.update_of_ne hv]

theorem failFac_map (k : Cfg) (st : St) (u : User) (now : Nat) (a : Ans) {β : Type} (g : Factor → β)
    (hg : ∀ f n m, g { f with failures := n, failedAt := m } = g f) (v : User) : (failFac k st u now a v).map g = (st.fac v).map g := by
  unfold failFac; split
  · exact upd_map _ _ _ g (fun f => hg f _ _) v
  · rfl

theorem confirmed_eq (st : St) (u : User) : confirmed st u = ((st.fac u).map (·.confirmed)).getD false := by
  unfold confirmed; cases st.fac u <;> rfl

structure InvR (log : List (User × Proof)) (used : User → Hash → Option Bool) (cgen : User → Nat) : Prop where
  le : ∀ u g h, (u, Proof.recovery g h) ∈ log → g ≤ cgen u ∧ (g = cgen u → used u h ≠ some false)
  once : ∀ u g h, log.count (u, Proof.recovery g h) ≤ 1

theorem invR_accept {log used cgen} (hi : InvR log used cgen) {u : User} {h : Hash} (hu : used u h = some false) :
    InvR (log ++ [(u, .recovery (cgen u) h)]) (fun v g => if v = u ∧ g = h then some true else used v g) cgen where
  le := by
    intro v g h' hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨hg, hl⟩ := hi.le v g h' hm
      refine ⟨hg, fun hgv => ?_⟩
      by_cases e : v = u ∧ h' = h
      · simp [e]
      · simp only [e, ite_false]; exact hl hgv
    · simp only [List.mem_singleton, Prod.mk.injEq, Proof.recovery.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨le_refl _, fun _ => by simp⟩
  once := by
    intro v g h'
    rw [List.count_append]
    by_cases e : (v, Proof.recovery g h') = (u, Proof.recovery (cgen u) h)
    · simp only [Prod.mk.injEq, Proof.recovery.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have h0 : List.count (v, Proof.recovery (cgen v) h') log = 0 := by
        rw [List.count_eq_zero]
        intro hm
        exact (hi.le _ _ _ hm).2 rfl hu
      simp [h0]
    · have : List.count (v, Proof.recovery g h') [(u, Proof.recovery (cgen u) h)] = 0 := by
        simp only [List.count_singleton, beq_iff_eq]
        split
        · rename_i e'; exact absurd e'.symm e
        · rfl
      have := hi.once v g h'
      omega

theorem invR_log {log used cgen} (hi : InvR log used cgen) (x : User × Proof)
    (hx : ∀ u g h, x ≠ (u, .recovery g h)) : InvR (log ++ [x]) used cgen where
  le := by
    intro v g h hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hi.le v g h hm
    · simp only [List.mem_singleton] at hm; exact absurd hm.symm (hx v g h)
  once := by
    intro v g h
    rw [List.count_append]
    have : List.count (v, Proof.recovery g h) [x] = 0 := by
      simp only [List.count_singleton, beq_iff_eq]
      split
      · rename_i e; exact absurd e (hx v g h)
      · rfl
    have := hi.once v g h
    omega

theorem invR_reset {log used cgen} (hi : InvR log used cgen) (u : User) (nu : Hash → Option Bool) :
    InvR log (fun v h => if v = u then nu h else used v h) (Function.update cgen u (cgen u + 1)) where
  le := by
    intro v g h hm
    obtain ⟨hg, hl⟩ := hi.le v g h hm
    by_cases hv : v = u
    · subst hv; simp only [Function.update_self, ↓reduceIte]; exact ⟨by omega, fun e => by omega⟩
    · simp only [Function.update_of_ne hv, hv, ite_false]; exact ⟨hg, hl⟩
  once := hi.once

/-- The codes of some users deleted. -/
theorem invR_remove {log used cgen} (hi : InvR log used cgen) (P : User → Prop) [DecidablePred P] :
    InvR log (fun v h => if P v then none else used v h) cgen where
  le := by
    intro v g h hm
    obtain ⟨hg, hl⟩ := hi.le v g h hm
    by_cases hv : P v
    · simp [hv, hg]
    · simp only [hv, ite_false]; exact ⟨hg, hl⟩
  once := hi.once

/-- What a family says of itself: gated means a consumed second step with `otp`; `mfa` iff `pwd` and `otp`; `otp` iff
a second step. -/
def Honest (f : Fam) : Prop :=
  (f.gated = true → Amr.otp ∈ f.amr ∧ f.via.isSome) ∧ (Amr.mfa ∈ f.amr ↔ Amr.pwd ∈ f.amr ∧ Amr.otp ∈ f.amr) ∧
    (Amr.otp ∈ f.amr ↔ f.via.isSome)

structure InvP (cap : Nat) (pend : List Pend) (fams : List Fam) : Prop where
  nodup : (pend.map (·.id)).Nodup
  link : ∀ f ∈ fams, ∀ i, f.via = some i → ∃ q ∈ pend, q.id = i ∧ q.used = true ∧ q.user = f.user
  once : ∀ i, fams.countP (fun f => decide (f.via = some i)) ≤ 1
  cap : ∀ q ∈ pend, q.attempts ≤ cap
  honest : ∀ f ∈ fams, Honest f

structure Inv (k : Cfg) (st : St) : Prop where
  t : InvT st.log st.fac st.gen
  r : InvR st.log st.used st.cgen
  p : InvP k.cap st.pend st.fams

theorem inv_empty (k : Cfg) (st : St) (hl : st.log = []) (hp : st.pend = []) (hf : st.fams = []) : Inv k st where
  t := ⟨by simp [hl], by simp [hl]⟩
  r := ⟨by simp [hl], by simp [hl]⟩
  p := ⟨by simp [hp], by simp [hf], by simp [hf], by simp [hp], by simp [hf]⟩

theorem same_of_id {pend : List Pend} (hn : (pend.map (·.id)).Nodup) {p q : Pend} (hp : p ∈ pend) (hq : q ∈ pend)
    (h : p.id = q.id) : p = q :=
  List.inj_on_of_nodup_map hn hp hq h

theorem setPend_map_id (ps : List Pend) (i : Nat) (f : Pend → Pend) (hf : ∀ q, (f q).id = q.id) :
    (setPend ps i f).map (·.id) = ps.map (·.id) := by
  simp only [setPend, List.map_map]
  congr 1; funext q; simp only [Function.comp]; split <;> simp [hf]

theorem mem_setPend {ps : List Pend} {i : Nat} {f : Pend → Pend} {q : Pend} (hq : q ∈ ps) :
    (if q.id = i then f q else q) ∈ setPend ps i f :=
  List.mem_map.2 ⟨q, hq, rfl⟩

theorem invP_fam {cap pend fams} (hi : InvP cap pend fams) (f : Fam) (hv : f.via = none) (hh : Honest f) :
    InvP cap pend (fams ++ [f]) where
  nodup := hi.nodup
  link := by
    intro g hg i hgi
    rcases List.mem_append.1 hg with hg | hg
    · exact hi.link g hg i hgi
    · simp only [List.mem_singleton] at hg; subst hg; simp [hv] at hgi
  once := by
    intro i; rw [List.countP_append]; have := hi.once i; simp [hv]; omega
  cap := hi.cap
  honest := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hi.honest g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact hh

/-- A pending table that keeps the ids, keeps every used row used (same id and user), and stays under the cap. -/
theorem invP_pend {cap pend fams} (hi : InvP cap pend fams) (pend' : List Pend) (hn : pend'.map (·.id) = pend.map (·.id))
    (hk : ∀ q ∈ pend, q.used = true → ∃ q' ∈ pend', q'.id = q.id ∧ q'.used = true ∧ q'.user = q.user)
    (hc : ∀ q ∈ pend', q.attempts ≤ cap) : InvP cap pend' fams where
  nodup := hn ▸ hi.nodup
  link := by
    intro f hf i hfi
    obtain ⟨q, hq, rfl, hu, hus⟩ := hi.link f hf i hfi
    obtain ⟨q', hq', hid, hu', hus'⟩ := hk q hq hu
    exact ⟨q', hq', hid, hu', hus'.trans hus⟩
  once := hi.once
  cap := hc
  honest := hi.honest

/-- `start` keeps the invariant. -/
theorem inv_start (k : Cfg) {st : St} (hi : Inv k st) (now : Nat) (u : User) (f : First)
    (pid : Nat) : Inv k (start k st now u f pid) := by
  unfold start
  split
  · split
    · exact hi
    · rename_i hc ha
      refine ⟨hi.t, hi.r, ?_⟩
      refine ⟨?_, ?_, hi.p.once, ?_, hi.p.honest⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hi.p.nodup, List.nodup_singleton _, ?_⟩
        intro a ha' b hb
        simp only [List.mem_singleton] at hb; subst hb
        intro e; subst e
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha'
        simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at ha
        exact ha q hq rfl
      · intro g hg i hgi
        obtain ⟨q, hq, h1, h2, h3⟩ := hi.p.link g hg i hgi
        exact ⟨q, List.mem_append_left _ hq, h1, h2, h3⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hi.p.cap q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact Nat.zero_le _
  · rename_i hc
    refine ⟨hi.t, hi.r, invP_fam hi.p _ rfl ?_⟩
    simp only [Honest, hc, Bool.false_eq_true, false_implies, true_and, Option.isSome_none]
    cases f <;> simp [First.amr]

theorem honest_amrOf (k : Cfg) (hk : k.emailMfa = false) (u : User) (f : First) (i : Nat) (g : Bool) :
    Honest ⟨u, amrOf k f, some i, g⟩ := by
  cases f <;> simp [Honest, amrOf, hk]

/-- An accepted second factor, spent and logged, keeps the invariants of the proofs. -/
theorem inv_use (k : Cfg) (hg : k.guard = .lt) (hu : k.usedCheck = true) {st : St} (hi : Inv k st) {u : User}
    {now : Nat} (a : Ans) (hj : judge k st u now a = true) :
    InvT (st.log ++ [(u, proofOf st u a)]) (use k st u a).fac st.gen ∧
      InvR (st.log ++ [(u, proofOf st u a)]) (use k st u a).used st.cgen := by
  cases a with
  | totp c s =>
    simp only [judge] at hj
    split at hj
    · rename_i f hf
      simp only [hg, Guard.ok, Bool.and_eq_true, decide_eq_true_eq] at hj
      simp only [use, proofOf, hf, Option.map_some]
      exact ⟨invT_accept hi.t hf hj.2 _ rfl, invR_log hi.r _ (by intro u g h e; cases e)⟩
    · cases hj
  | recovery h =>
    simp only [judge, hu, Bool.and_eq_true] at hj
    have hf : st.used u h = some false := by
      have hj := hj.2
      split at hj
      · assumption
      · cases hj
      · cases hj
    simp only [use, proofOf]
    refine ⟨invT_log (invT_fac hi.t _ (upd_last _ _ (fun f => { f with failures := 0 }) fun _ => rfl)) _ ?_,
      invR_accept hi.r hf⟩
    intro u g s e; cases e

theorem inv_win (k : Cfg) (hg : k.guard = .lt) (hu : k.usedCheck = true) (hk : k.emailMfa = false) {st : St}
    (hi : Inv k st) {p : Pend} (hp : p ∈ st.pend) {now : Nat} (hl : live k now p = true) (a : Ans)
    (hj : judge k st p.user now a = true) : Inv k (win k st p a) := by
  have hpu : p.used = false := by
    simp only [live, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl; exact hl.1.1.1
  refine ⟨by cases a <;> exact (inv_use k hg hu hi _ hj).1, by cases a <;> exact (inv_use k hg hu hi _ hj).2, ?_⟩
  · have hn := hi.p.nodup
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := setPend_map_id st.pend p.id (fun q => { q with used := true }) (fun _ => rfl)
      simp only [win]; rw [this]; exact hn
    · intro g hg i hgi
      simp only [win] at hg ⊢
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨q, hq, h1, h2, h3⟩ := hi.p.link g hg i hgi
        refine ⟨_, mem_setPend hq, ?_⟩
        split <;> simp_all
      · simp only [List.mem_singleton] at hg; subst hg
        simp only [Option.some.injEq] at hgi; subst hgi
        refine ⟨_, mem_setPend hp, ?_⟩
        simp
    · intro i
      simp only [win]
      rw [List.countP_append]
      have := hi.p.once i
      by_cases e : p.id = i
      · subst e
        have h0 : st.fams.countP (fun f => decide (f.via = some p.id)) = 0 := by
          rw [List.countP_eq_zero]
          intro g hg hgi
          simp only [decide_eq_true_eq] at hgi
          obtain ⟨q, hq, h1, h2, -⟩ := hi.p.link g hg _ hgi
          have := same_of_id hn hq hp h1
          subst this; rw [hpu] at h2; cases h2
        simp [h0]
      · simp [e]; omega
    · intro q hq
      simp only [win, setPend, List.mem_map] at hq
      obtain ⟨q0, hq0, rfl⟩ := hq
      have := hi.p.cap q0 hq0
      split <;> simpa
    · intro g hg
      simp only [win] at hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hi.p.honest g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact honest_amrOf k hk _ _ _ _

/-- The design's flags. -/
structure Design (k : Cfg) : Prop where
  guard : k.guard = .lt
  usedCheck : k.usedCheck = true
  emailMfa : k.emailMfa = false
  resetBypass : k.resetBypass = false
  resetClears : k.resetClears = false
  keepOld : k.keepOld = false
  totpResets : k.totpResets = false
  lockCheck : k.lockCheck = true
  countUnopened : k.countUnopened = false
  removeCounts : k.removeCounts = true

theorem design_dk (o : Nat → Nat → Code) : Design (dk o) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem inv_step {k : Cfg} (hd : Design k) {st : St} (hi : Inv k st) : ∀ e, Inv k (step k st e)
  | (now, .login u f pid) => inv_start k hi now u f pid
  | (now, .reset u pid) => by
    simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
    apply inv_start k
    refine ⟨hi.t, hi.r, invP_pend hi.p _ ?_ ?_ ?_⟩
    · simp only [List.map_map]; congr 1; funext q; simp only [Function.comp]; split <;> rfl
    · intro q hq hu
      exact ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, by split <;> rfl, by split <;> simpa, by split <;> rfl⟩
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      have := hi.p.cap q0 hq0
      split <;> simpa
  | (now, .second pid a) => by
    simp only [step]
    split
    · exact hi
    · rename_i p hf
      have hp := List.mem_of_find?_eq_some hf
      split
      · rename_i hl
        split
        · rename_i hj; exact inv_win k hd.guard hd.usedCheck hd.emailMfa hi hp hl a hj
        · split
          · refine ⟨invT_fac hi.t _ (failFac_last k st p.user now a), hi.r,
              invP_pend hi.p _ (setPend_map_id _ _ _ fun _ => rfl) ?_ ?_⟩
            · intro q hq hu
              exact ⟨_, mem_setPend hq, by split <;> rfl, by split <;> simpa, by split <;> rfl⟩
            · intro q hq
              simp only [setPend, List.mem_map] at hq
              obtain ⟨q0, hq0, rfl⟩ := hq
              have := hi.p.cap q0 hq0
              split
              · rename_i e
                have := same_of_id hi.p.nodup hq0 hp e
                subst this
                simp only [live, Bool.and_eq_true, decide_eq_true_eq] at hl
                simp only; omega
              · exact this
          · exact ⟨invT_fac hi.t _ (failFac_last k st p.user now a), hi.r, hi.p⟩
      · exact hi
  | (_, .enrol p sec) => by
    simp only [step]
    split
    · exact ⟨invT_enrol hi.t _ _, hi.r, hi.p⟩
    · exact hi
  | (now, .confirm p c s) => by
    simp only [step]
    split
    · rename_i f hf
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨invT_accept hi.t hf h.2 _ rfl, invR_log hi.r _ (by intro u g h e; cases e), hi.p⟩
      · exact hi
    · exact hi
  | (_, .regen p hs) => by
    simp only [step, hd.keepOld, Bool.false_eq_true, ite_false]
    split
    · exact ⟨hi.t, invR_reset hi.r _ (fun h => if h ∈ hs then some false else none), hi.p⟩
    · exact hi
  | (now, .remove p a) => by
    simp only [step]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hu := inv_use k hd.guard hd.usedCheck hi a h.2
      exact ⟨by cases a <;> exact invT_remove hu.1 _,
        by cases a <;> exact invR_remove hu.2 (fun v => v = p.user ∧ st.pk v = false),
        by cases a <;> exact hi.p⟩
    · split
      · exact ⟨invT_fac hi.t _ (failFac_last k st p.user now a), hi.r, hi.p⟩
      · exact hi
  | (_, .passkey u b) =>
    ⟨hi.t, invR_remove hi.r (fun v => v = u ∧ b = false ∧ confirmed st v = false), hi.p⟩

theorem inv_run {k : Cfg} (hd : Design k) : ∀ {st : St}, Inv k st → ∀ es, Inv k (run k st es)
  | _, hi, [] => hi
  | _, hi, e :: es => inv_run hd (inv_step hd hi e) es

/-- A store with no accepted proof, no pending row and no family: any factors and codes. -/
def Clean (st : St) : Prop := st.log = [] ∧ st.pend = [] ∧ st.fams = []

theorem inv_sched {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) : Inv k (run k st (committed sc)) :=
  inv_run hd (inv_empty k st h0.1 h0.2.1 h0.2.2) _

/-! ## totp_once -/

/-- **totp_once.** Under ANY schedule of events (the committed in their serial order), from a clean store, the steps
accepted for one factor (user `u`, enrolment `g`: by a second step or by its confirm) strictly increase. -/
theorem totp_steps_increase {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) (u : User) (g : Nat) :
    ((run k st (committed sc)).log.filterMap (totpOf u g)).Pairwise (· < ·) :=
  (inv_sched hd h0 sc).t.inc u g

theorem count_totpOf (u : User) (g s : Nat) : ∀ l : List (User × Proof),
    l.count (u, Proof.totp g s) = (l.filterMap (totpOf u g)).count s
  | [] => rfl
  | (v, .totp g' s') :: l => by
    by_cases h : v = u ∧ g' = g
    · obtain ⟨rfl, rfl⟩ := h; simp [List.count_cons, totpOf, count_totpOf v g' s l]
    · have : ¬ ((v, Proof.totp g' s') == (u, Proof.totp g s)) = true := by
        simp only [beq_iff_eq, Prod.mk.injEq, Proof.totp.injEq]; tauto
      rw [List.count_cons, List.filterMap_cons_none (by simp [totpOf, h]), count_totpOf u g s l]; simp [this]
  | (v, .recovery g' h) :: l => by
    rw [List.filterMap_cons_none rfl, ← count_totpOf u g s l, List.count_cons]; simp

/-- **totp_once.** Each step of each factor is accepted at most once. -/
theorem totp_step_once {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) (u : User) (g s : Nat) :
    (run k st (committed sc)).log.count (u, Proof.totp g s) ≤ 1 := by
  rw [count_totpOf]
  exact List.nodup_iff_count_le_one.1 ((totp_steps_increase hd h0 sc u g).imp (fun h => ne_of_lt h)).nodup s

/-- **totp_once, the guard.** A code for a step at or below `last_step` is refused by the judge. -/
theorem le_last_refused {k : Cfg} (hg : k.guard = .lt) {st : St} {u : User} {f : Factor} (hf : st.fac u = some f)
    {s : Nat} (hs : s ≤ f.last) (now : Nat) (c : Code) : judge k st u now (.totp c s) = false := by
  have : ¬ f.last < s := Nat.not_lt.2 hs
  simp [judge, hf, hg, Guard.ok, this]

/-- **totp_once, two concurrent logins.** Once a step of a factor is accepted, the same step is refused for that
factor, whatever the instant and the code (two logins with two pending rows and one code: SERIALIZABLE orders them,
and the second is refused). -/
theorem same_step_one_wins {k : Cfg} (hg : k.guard = .lt) {st : St} {p : Pend} {c c' : Code} {s now now' : Nat}
    (hj : judge k st p.user now (.totp c s) = true) :
    judge k (win k st p (.totp c s)) p.user now' (.totp c' s) = false := by
  simp only [judge] at hj
  split at hj
  · rename_i f hf
    apply le_last_refused hg (f := { f with last := s, failures := if k.totpResets then 0 else f.failures })
    · simp [win, use, hf]
    · exact le_refl _
  · cases hj

/-! ## totp_window -/

theorem not_append_self {l : List (User × Proof)} {x : User × Proof} : l ≠ l ++ [x] := fun h => by
  simpa using congrArg List.length h

/-- **totp_window, per event.** In the design, the event that appends `(u, totp g s)` to the log is a second step, a
confirm or a remove that presented step `s`, and `s` is in the window of THAT event's database instant: `now / 30 - 1 ≤ s ≤
now / 30`. -/
theorem totp_in_window_step {k : Cfg} (hw : k.window = true) (hc : k.confirmCheck = true) {st : St} {now : Nat}
    {e : Ev} {u : User} {g s : Nat} (h : (step k st (now, e)).log = st.log ++ [(u, .totp g s)]) :
    inWindow now s = true ∧ ((∃ pid c, e = .second pid (.totp c s)) ∨ (∃ p c, e = .confirm p c s) ∨
      (∃ p c, e = .remove p (.totp c s))) := by
  have key : ∀ (v : User) (a : Ans), judge k st v now a = true → (v, proofOf st v a) = (u, Proof.totp g s) →
      inWindow now s = true ∧ ∃ c, a = .totp c s := by
    intro v a hj h
    cases a with
    | totp c' s' =>
      simp only [proofOf, Prod.mk.injEq, Proof.totp.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp only [judge] at hj
      split at hj
      · simp only [hw, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hj
        exact ⟨hj.1.1.2, c', rfl⟩
      · cases hj
    | recovery h' => simp [proofOf] at h
  cases e with
  | login v f pid =>
    exfalso; simp only [step, start] at h; split at h <;> (try split at h) <;> exact not_append_self h
  | reset v pid =>
    exfalso; simp only [step, start] at h; repeat' split at h
    all_goals exact not_append_self h
  | second pid a =>
    simp only [step] at h
    split at h
    · exact absurd h not_append_self
    · split at h
      · split at h
        · rename_i hj
          simp only [win, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
          obtain ⟨h1, c, rfl⟩ := key _ a hj h
          exact ⟨h1, .inl ⟨pid, c, rfl⟩⟩
        · exfalso; split at h <;> exact not_append_self h
      · exact absurd h not_append_self
  | enrol p sec => exfalso; simp only [step] at h; split at h <;> exact not_append_self h
  | confirm p c s' =>
    simp only [step] at h
    split at h
    · split at h
      · rename_i hh
        simp only [List.append_cancel_left_eq, List.cons.injEq, and_true, Prod.mk.injEq, Proof.totp.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hh
        exact ⟨hh.1.2.1, .inr (.inl ⟨p, c, rfl⟩)⟩
      · exact absurd h not_append_self
    · exact absurd h not_append_self
  | regen p hs => exfalso; simp only [step] at h; split at h <;> exact not_append_self h
  | remove p a =>
    simp only [step] at h
    split at h
    · rename_i hj
      simp only [Bool.and_eq_true] at hj
      simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at h
      obtain ⟨h1, c, rfl⟩ := key _ a hj.2 h
      exact ⟨h1, .inr (.inr ⟨p, c, rfl⟩)⟩
    · exfalso; split at h <;> exact not_append_self h
  | passkey v b => exact absurd h not_append_self

/-- An event leaves the log as it was or appends one entry. -/
theorem step_log_cases (k : Cfg) (st : St) : ∀ e, (step k st e).log = st.log ∨ ∃ x, (step k st e).log = st.log ++ [x]
  | (now, .login u f pid) => by simp only [step, start]; split <;> (try split) <;> simp
  | (now, .reset u pid) => by simp only [step, start]; repeat' split
                              all_goals simp
  | (now, .second pid a) => by
    simp only [step]
    split
    · simp
    · split
      · split
        · exact .inr ⟨_, rfl⟩
        · split <;> simp
      · simp
  | (_, .enrol p sec) => by simp only [step]; split <;> simp
  | (now, .confirm p c s) => by
    simp only [step]
    split
    · split
      · exact .inr ⟨_, rfl⟩
      · simp
    · simp
  | (_, .regen p hs) => by simp only [step]; split <;> simp
  | (now, .remove p a) => by
    simp only [step]
    split
    · exact .inr ⟨_, rfl⟩
    · split <;> simp
  | (_, .passkey u b) => .inl rfl

/-- Every entry the log holds after a run was there before, or was appended by one of its events, run on the state the
run itself reached before that event (`es = pre ++ ev :: post`, the state `run k st pre`). -/
theorem appended_by (k : Cfg) : ∀ (st : St) (es : List (Nat × Ev)) (x : User × Proof), x ∈ (run k st es).log →
    x ∈ st.log ∨ ∃ pre ev post, es = pre ++ ev :: post ∧ (step k (run k st pre) ev).log = (run k st pre).log ++ [x]
  | st, [], x, h => .inl h
  | st, e :: es, x, h => by
    rcases appended_by k (step k st e) es x h with h | ⟨pre, ev, post, hes, h'⟩
    · rcases step_log_cases k st e with h0 | ⟨y, h0⟩
      · rw [h0] at h; exact .inl h
      · rw [h0] at h
        rcases List.mem_append.1 h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; subst h; exact .inr ⟨[], e, es, rfl, h0⟩
    · exact .inr ⟨e :: pre, ev, post, by rw [hes]; rfl, h'⟩

/-- **totp_window.** In the design, every TOTP step the log holds after a run was there before, or was appended by one
of the run's events, on the state the run reached before it, and that event is a second step, a confirm or a remove that
presented the step in the window of its own instant. -/
theorem totp_in_window {k : Cfg} (hw : k.window = true) (hc : k.confirmCheck = true) (st : St)
    (es : List (Nat × Ev)) (u : User) (g s : Nat) (hm : (u, Proof.totp g s) ∈ (run k st es).log) :
    (u, Proof.totp g s) ∈ st.log ∨ ∃ pre now e post, es = pre ++ (now, e) :: post ∧
      (step k (run k st pre) (now, e)).log = (run k st pre).log ++ [(u, .totp g s)] ∧ inWindow now s = true ∧
      ((∃ pid c, e = .second pid (.totp c s)) ∨ (∃ p c, e = .confirm p c s) ∨
        (∃ p c, e = .remove p (.totp c s))) := by
  rcases appended_by k st es _ hm with h | ⟨pre, ⟨now, e⟩, post, hes, h'⟩
  · exact .inl h
  · exact .inr ⟨pre, now, e, post, hes, h', totp_in_window_step hw hc h'⟩

/-! ## recovery_once -/

/-- **recovery_once.** Under ANY schedule, from a clean store, each code of each set of each user is accepted at most
once. -/
theorem recovery_once {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) (u : User) (g : Nat)
    (h : Hash) : (run k st (committed sc)).log.count (u, Proof.recovery g h) ≤ 1 :=
  (inv_sched hd h0 sc).r.once u g h

/-- **recovery_once, two concurrent logins.** Once a code is accepted, it is refused, whatever the instant. -/
theorem same_code_one_wins {k : Cfg} (hu : k.usedCheck = true) {st : St} {p : Pend} {h : Hash} {now now' : Nat}
    (_hj : judge k st p.user now (.recovery h) = true) :
    judge k (win k st p (.recovery h)) p.user now' (.recovery h) = false := by
  simp [judge, win, use, hu]

/-- **recovery_once, a new set.** After a new set `hs`, a code outside it is refused. -/
theorem regen_voids_old {k : Cfg} (hk : k.keepOld = false) {st : St} {p : Pr} {hs : List Hash} {h : Hash}
    (hh : h ∉ hs) (t now : Nat) (ho : (ownLogin k p && p.fresh && p.amr.contains .mfa) = true) :
    judge k (step k st (t, .regen p hs)) p.user now (.recovery h) = false := by
  have ho' : (ownLogin k p = true ∧ p.fresh = true) ∧ Amr.mfa ∈ p.amr := by simpa using ho
  cases hon : on st p.user
  · have hc : confirmed st p.user = false := by simp only [on, Bool.or_eq_false_iff] at hon; exact hon.1
    simp [step, ho', hon, judge, hc]
  · simp [step, ho', hon, judge, hh, hk]

/-- **codes_of_the_set.** While any factor of the user is on, the authenticator or a passkey, an unused code of the user is
accepted; while none is, no code is, whatever rows there are. -/
theorem codes_of_the_set {k : Cfg} (hs : k.codesOfTotp = false) (st : St) (u : User) (h : Hash) (now : Nat) :
    (on st u = true → st.used u h = some false → judge k st u now (.recovery h) = true) ∧
      (on st u = false → judge k st u now (.recovery h) = false) := by
  constructor <;> intro hon <;> simp +contextual [judge, hs, hon]

/-- **set_widens.** Whatever second factor the authenticator's own codes let in is let in when the codes are the set's:
the change locks nobody out. -/
theorem set_widens {k : Cfg} {st : St} {u : User} {now : Nat} {a : Ans}
    (h : judge { k with codesOfTotp := true } st u now a = true) : judge { k with codesOfTotp := false } st u now a = true := by
  cases a with
  | totp c s => exact h
  | recovery g =>
    simp only [judge, ite_true, Bool.and_eq_true] at h
    simp only [judge, on, h.1, Bool.true_or, Bool.false_eq_true, ite_false, Bool.true_and]
    exact h.2

/-! ## pending_once -/

/-- **pending_once.** Under ANY schedule, from a clean store, each pending row yields at most one family, and every
family that names a pending row names one of the same user, consumed. -/
theorem pending_once {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) (i : Nat) :
    (run k st (committed sc)).fams.countP (fun f => decide (f.via = some i)) ≤ 1 ∧
      ∀ f ∈ (run k st (committed sc)).fams, f.via = some i →
        ∃ q ∈ (run k st (committed sc)).pend, q.id = i ∧ q.used = true ∧ q.user = f.user :=
  ⟨(inv_sched hd h0 sc).p.once i, fun f hf => (inv_sched hd h0 sc).p.link f hf i⟩

/-- **pending_once, 5 wrong codes.** Every pending row has at most `cap` (5) wrong codes judged. -/
theorem pending_wrong_le_cap {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) :
    ∀ q ∈ (run k st (committed sc)).pend, q.attempts ≤ k.cap :=
  (inv_sched hd h0 sc).p.cap

/-- **pending_once, the guard.** A second step on a pending row that is used, revoked, expired or at 5 wrong codes
changes nothing. -/
theorem pending_refused {k : Cfg} {st : St} {pid : Nat} {p : Pend}
    (hf : st.pend.find? (fun q => decide (q.id = pid)) = some p) {now : Nat}
    (hc : p.used = true ∨ p.dead = true ∨ p.expires ≤ now ∨ k.cap ≤ p.attempts) (a : Ans) :
    step k st (now, .second pid a) = st := by
  have : live k now p = false := by
    simp only [live]
    rcases hc with h | h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ now < p.expires := Nat.not_lt.2 h
      simp [this]
    · have : ¬ p.attempts < k.cap := Nat.not_lt.2 h
      simp [this]
  simp [step, hf, this]

/-- A reset of `u` revokes every pending row of `u`. -/
theorem reset_revokes_pending {k : Cfg} (hd : Design k) {st : St} {u : User} {pid now : Nat} :
    ∀ q ∈ st.pend, q.user = u → ∃ q' ∈ (step k st (now, .reset u pid)).pend, q'.id = q.id ∧ q'.dead = true := by
  intro q hq hu
  simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
  refine ⟨{ q with dead := true }, ?_, rfl, rfl⟩
  unfold start
  split
  · split
    · exact List.mem_map.2 ⟨q, hq, by simp [hu]⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, by simp [hu]⟩)
  · exact List.mem_map.2 ⟨q, hq, by simp [hu]⟩

/-- A row is closed: used, revoked, or at the cap of wrong codes. -/
def closed (k : Cfg) (q : Pend) : Bool := q.used || q.dead || decide (k.cap ≤ q.attempts)

/-- **pending_once, closed forever.** A pending row that is closed (used, revoked by a reset, or at 5 wrong codes)
stays closed through any events, and no event issues a family through it. -/
theorem closed_gives_nothing {k : Cfg} (hd : Design k) (i : Nat) :
    ∀ (st : St) (es : List (Nat × Ev)), Inv k st → (∃ q ∈ st.pend, q.id = i ∧ closed k q = true) →
      (run k st es).fams.countP (fun f => decide (f.via = some i)) = st.fams.countP (fun f => decide (f.via = some i))
  | st, [], _, _ => rfl
  | st, e :: es, hi, ⟨q, hq, hqi, hc⟩ => by
    have hn := hi.p.nodup
    have key : (∃ q' ∈ (step k st e).pend, q'.id = i ∧ closed k q' = true) ∧
        (step k st e).fams.countP (fun f => decide (f.via = some i)) =
          st.fams.countP (fun f => decide (f.via = some i)) := by
      obtain ⟨now, e⟩ := e
      have hstart : ∀ (st' : St) u f pid, (∃ q' ∈ st'.pend, q'.id = i ∧ closed k q' = true) →
          (∃ q' ∈ (start k st' now u f pid).pend, q'.id = i ∧ closed k q' = true) ∧
          (start k st' now u f pid).fams.countP (fun f => decide (f.via = some i)) =
            st'.fams.countP (fun f => decide (f.via = some i)) := by
        intro st' u f pid ⟨q', hq', h1, h2⟩
        unfold start
        split
        · split
          · exact ⟨⟨q', hq', h1, h2⟩, rfl⟩
          · exact ⟨⟨q', List.mem_append_left _ hq', h1, h2⟩, rfl⟩
        · refine ⟨⟨q', hq', h1, h2⟩, ?_⟩
          simp [List.countP_append]
      cases e with
      | login u f pid => exact hstart st u f pid ⟨q, hq, hqi, hc⟩
      | reset u pid =>
        simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
        apply hstart
        refine ⟨if q.user = u then { q with dead := true } else q, List.mem_map.2 ⟨q, hq, rfl⟩,
          by split <;> simpa, ?_⟩
        split
        · simp [closed]
        · exact hc
      | second pid a =>
        simp only [step]
        split
        · exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
        · rename_i p hf
          have hp := List.mem_of_find?_eq_some hf
          split
          · rename_i hl
            have hpq : p.id ≠ i := by
              intro e
              have := same_of_id hn hp hq (e.trans hqi.symm)
              subst this
              simp only [live, closed, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
                decide_eq_true_eq] at hl hc
              rcases hc with (h | h) | h
              · rw [hl.1.1.1] at h; cases h
              · rw [hl.1.1.2] at h; cases h
              · omega
            have hkeep : ∀ f : Pend → Pend, ∃ q' ∈ setPend st.pend p.id f, q'.id = i ∧ closed k q' = true :=
              fun f => ⟨_, mem_setPend hq, by
                have hne : ¬ q.id = p.id := by rw [hqi]; exact Ne.symm hpq
                simp only [hne, ↓reduceIte]; exact ⟨hqi, hc⟩⟩
            split
            · refine ⟨hkeep _, ?_⟩
              simp only [win, List.countP_append]
              simp [hpq]
            · split
              · exact ⟨hkeep _, rfl⟩
              · exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
          · exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
      | enrol p sec => simp only [step]; split <;> exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
      | confirm p c s =>
        simp only [step]; split
        · split <;> exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
        · exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
      | regen p hs => simp only [step]; split <;> exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
      | remove p a =>
        simp only [step]
        split
        · cases a <;> exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
        · split <;> exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
      | passkey u b => exact ⟨⟨q, hq, hqi, hc⟩, rfl⟩
    simp only [run]
    rw [closed_gives_nothing hd i (step k st e) es (inv_step hd hi e) key.1, key.2]

/-! ## enrolled_needs_second, amr_honest -/

/-- **enrolled_needs_second.** Under ANY schedule, from a clean store, every family issued while a factor of its user was
on, the authenticator or a passkey, carries `otp` and came through a pending row of that user, consumed. -/
theorem enrolled_needs_second {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) :
    ∀ f ∈ (run k st (committed sc)).fams, f.gated = true →
      Amr.otp ∈ f.amr ∧ ∃ q ∈ (run k st (committed sc)).pend, f.via = some q.id ∧ q.used = true ∧ q.user = f.user := by
  intro f hf hg
  have hi := inv_sched hd h0 sc
  obtain ⟨ho, hv⟩ := (hi.p.honest f hf).1 hg
  obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨q, hq, h1, h2, h3⟩ := hi.p.link f hf i hi'
  exact ⟨ho, q, hq, by rw [hi', h1], h2, h3⟩

/-- **amr_honest.** Every family: `mfa` iff `pwd` and `otp`; `otp` iff it came through a second step. -/
theorem amr_honest {k : Cfg} (hd : Design k) {st : St} (h0 : Clean st) (sc : Sched) :
    ∀ f ∈ (run k st (committed sc)).fams,
      (Amr.mfa ∈ f.amr ↔ Amr.pwd ∈ f.amr ∧ Amr.otp ∈ f.amr) ∧ (Amr.otp ∈ f.amr ↔ f.via.isSome) :=
  fun f hf => ((inv_sched hd h0 sc).p.honest f hf).2

/-! ## enrol_pending_until_proven -/

/-- **enrol_pending_until_proven, gates nothing.** A first factor of a user with no passkey, whose authenticator is
unconfirmed (or absent), issues a family at once, with the first factor's `amr`. -/
theorem unconfirmed_gates_nothing {k : Cfg} {st : St} {u : User} (hu : on st u = false) (now : Nat) (f : First)
    (pid : Nat) : (step k st (now, .login u f pid)).fams = st.fams ++ [⟨u, [f.amr], none, false⟩] := by
  simp [step, start, hu]

/-- **enrol_pending_until_proven, accepts nothing.** An unconfirmed factor accepts no TOTP code. -/
theorem unconfirmed_accepts_nothing {k : Cfg} (hk : k.confirmedCheck = true) {st : St} {u : User} {f : Factor}
    (hf : st.fac u = some f) (hc : f.confirmed = false) (now : Nat) (c : Code) (s : Nat) :
    judge k st u now (.totp c s) = false := by
  simp [judge, hf, hc, hk]

/-- **enrol_pending_until_proven, confirmed by its own secret.** In the design, an event that turns a user's factor
from unconfirmed (or absent) to confirmed is a confirm by that user's own person login, with the code of THAT factor's
secret at a step in the window of the instant. -/
theorem confirm_by_own_code {k : Cfg} (hd : Design k) (hk : k.confirmCheck = true) (hcr : k.credCheck = true)
    {st : St} {now : Nat} {e : Ev} {u : User} (hb : confirmed st u = false)
    (ha : confirmed (step k st (now, e)) u = true) :
    ∃ p c s f, e = .confirm p c s ∧ p.user = u ∧ p.kind = .person ∧ p.cred = .login ∧ st.fac u = some f ∧
      inWindow now s = true ∧ k.otp f.sec s = c := by
  have hst : ∀ (st' : St) v f pid, confirmed (start k st' now v f pid) u = confirmed st' u := by
    intro st' v f pid; unfold start; split
    · split <;> rfl
    · rfl
  cases e with
  | login v f pid => simp only [step] at ha; rw [hst, hb] at ha; cases ha
  | reset v pid =>
    simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false] at ha
    rw [hst] at ha; simp only [confirmed] at ha hb; rw [hb] at ha; cases ha
  | second pid a =>
    exfalso; revert ha; simp only [step]
    split
    · simp [hb]
    · rename_i p _
      split
      · split
        · cases a with
          | totp c s =>
            simp only [win, use, confirmed]
            by_cases hv : u = p.user
            · subst hv; simp only [Function.update_self]
              revert hb; simp only [confirmed]; cases st.fac p.user <;> simp
            · rw [Function.update_of_ne hv]; simpa [confirmed] using hb
          | recovery h =>
            simp only [confirmed_eq, win, use]
            rw [upd_map _ _ (fun f => { f with failures := 0 }) (·.confirmed) (fun _ => rfl)]; rw [confirmed_eq] at hb; simp [hb]
        · split <;> (simp only [confirmed_eq]; rw [failFac_map _ _ _ _ _ (·.confirmed) (fun _ _ _ => rfl)]
                     rw [confirmed_eq] at hb; simp [hb])
      · simp [hb]
  | enrol p sec =>
    exfalso; revert ha; simp only [step]
    split
    · by_cases hv : u = p.user
      · subst hv; simp [confirmed]
      · simp only [confirmed, Function.update_of_ne hv]; simpa [confirmed] using hb
    · simp [hb]
  | confirm p c s =>
    simp only [step] at ha
    split at ha
    · rename_i f hf
      split at ha
      · rename_i h
        simp only [hk, hcr, ownLogin, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hv : u = p.user
        · subst hv
          exact ⟨p, c, s, f, rfl, rfl, h.1.1.1.1, h.1.1.1.2, hf, h.1.2.1, h.1.2.2⟩
        · exfalso
          simp only [confirmed, Function.update_of_ne hv] at ha
          simp [confirmed, ha] at hb
      · rw [ha] at hb; cases hb
    · rw [ha] at hb; cases hb
  | regen p hs =>
    exfalso; revert ha; simp only [step]; split <;> simpa [confirmed] using hb
  | passkey v b => simp only [step, confirmed] at ha hb; rw [hb] at ha; cases ha
  | remove p a =>
    exfalso; revert ha; simp only [step]
    split
    · by_cases hv : u = p.user
      · subst hv; simp [confirmed]
      · cases a <;> (simp only [confirmed, use, Function.update_of_ne hv]; simpa [confirmed] using hb)
    · split
      · simp only [confirmed_eq]; rw [failFac_map _ _ _ _ _ (·.confirmed) (fun _ _ _ => rfl)]
        rw [confirmed_eq] at hb; simp [hb]
      · simp [hb]

/-! ## factor_by_own_login, reset_keeps_factor -/

/-- What a user has enrolled: the factor's secret and confirmation, the enrolment count, the set count, which codes
exist. Use (`last_step`, `used_at`) is not enrolment. -/
def enrolled (st : St) (u : User) : Option (Nat × Bool) × Nat × Nat × (Hash → Bool) :=
  ((st.fac u).map fun f => (f.sec, f.confirmed), st.gen u, st.cgen u, fun h => (st.used u h).isSome)

theorem enrolled_start (k : Cfg) (st : St) (now : Nat) (u v : User) (f : First) (pid : Nat) :
    enrolled (start k st now u f pid) v = enrolled st v := by
  unfold start; split
  · split <;> rfl
  · rfl

/-- An accepted second factor changes nothing of what anybody has enrolled. -/
theorem enrolled_use {k : Cfg} (hu : k.usedCheck = true) {st : St} {v : User} {now : Nat} {a : Ans}
    (hj : judge k st v now a = true) (u : User) : enrolled (use k st v a) u = enrolled st u := by
  cases a with
  | totp c s =>
    simp only [enrolled, use]
    by_cases hv : u = v
    · subst hv; simp only [Function.update_self]
      cases st.fac u <;> rfl
    · rw [Function.update_of_ne hv]
  | recovery h =>
    have hf : st.used v h = some false := by
      simp only [judge, hu, Bool.and_eq_true] at hj
      have hj := hj.2
      split at hj <;> first | assumption | cases hj
    simp only [enrolled, use,
      upd_map st.fac v (fun f => { f with failures := 0 }) (fun f => (f.sec, f.confirmed)) (fun _ => rfl) u,
      Prod.mk.injEq, true_and]
    funext h'
    by_cases e : u = v ∧ h' = h
    · obtain ⟨rfl, rfl⟩ := e; simp [hf]
    · simp [e]

/-- **factor_by_own_login.** In the design, an event that changes what user `u` has enrolled is an enrol, confirm,
regenerate or remove whose caller is `u` itself, a person, with a login access token; or the end of `u`'s last passkey,
which takes the codes along when no authenticator is on (`hp`: who may is `Passkey.cred_write_check`'s and the
administrator's). -/
theorem factor_by_own_login {k : Cfg} (hd : Design k) (hcr : k.credCheck = true) {st : St} {now : Nat} {e : Ev}
    {u : User} (hc : enrolled (step k st (now, e)) u ≠ enrolled st u) (hp : e ≠ .passkey u false) :
    ∃ p : Pr, p.user = u ∧ p.kind = .person ∧ p.cred = .login ∧
      ((∃ sec, e = .enrol p sec) ∨ (∃ c s, e = .confirm p c s) ∨ (∃ hs, e = .regen p hs) ∨ (∃ a, e = .remove p a)) := by
  have own : ∀ p : Pr, ownLogin k p = true → p.kind = .person ∧ p.cred = .login := by
    intro p h; simpa [ownLogin, hcr] using h
  cases e with
  | login v f pid => exact absurd (enrolled_start k st now v u f pid) hc
  | reset v pid =>
    exfalso; apply hc
    simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
    rw [enrolled_start]; rfl
  | second pid a =>
    exfalso; apply hc
    simp only [step]
    split
    · rfl
    · rename_i p _
      split
      · split
        · rename_i hj
          exact (by cases a <;> rfl : enrolled (win k st p a) u = enrolled (use k st p.user a) u).trans
            (enrolled_use hd.usedCheck hj u)
        · split <;> (simp only [enrolled]; rw [failFac_map _ _ _ _ _ (fun f => (f.sec, f.confirmed)) (fun _ _ _ => rfl)])
      · rfl
  | enrol p sec =>
    simp only [step] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true] at h
      by_cases hv : p.user = u
      · exact ⟨p, hv, (own p h.1.1).1, (own p h.1.1).2, .inl ⟨sec, rfl⟩⟩
      · exfalso; apply hc
        simp only [enrolled, Function.update_of_ne (Ne.symm hv)]
    · exact absurd rfl hc
  | confirm p c s =>
    simp only [step] at hc
    split at hc
    · split at hc
      · rename_i h
        simp only [Bool.and_eq_true] at h
        by_cases hv : p.user = u
        · exact ⟨p, hv, (own p h.1.1.1).1, (own p h.1.1.1).2, .inr (.inl ⟨c, s, rfl⟩)⟩
        · exfalso; apply hc
          simp only [enrolled, Function.update_of_ne (Ne.symm hv)]
      · exact absurd rfl hc
    · exact absurd rfl hc
  | regen p hs =>
    simp only [step] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true] at h
      by_cases hv : p.user = u
      · exact ⟨p, hv, (own p h.1.1.1).1, (own p h.1.1.1).2, .inr (.inr (.inl ⟨hs, rfl⟩))⟩
      · exfalso; apply hc
        simp only [enrolled, Function.update_of_ne (Ne.symm hv), Ne.symm hv, ite_false]
    · exact absurd rfl hc
  | remove p a =>
    simp only [step] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true] at h
      by_cases hv : p.user = u
      · exact ⟨p, hv, (own p h.1.1.1).1, (own p h.1.1.1).2, .inr (.inr (.inr ⟨a, rfl⟩))⟩
      · exfalso; apply hc
        rw [← enrolled_use hd.usedCheck h.2 u]
        simp only [enrolled, Function.update_of_ne (Ne.symm hv), Ne.symm hv, false_and, ite_false]
    · exfalso; apply hc
      split
      · simp only [enrolled]; rw [failFac_map _ _ _ _ _ (fun f => (f.sec, f.confirmed)) (fun _ _ _ => rfl)]
      · rfl
  | passkey v b =>
    exfalso; apply hc
    have : ¬ (u = v ∧ b = false ∧ confirmed st u = false) := fun h => hp (by rw [h.1, h.2.1])
    simp only [step, enrolled, this, ite_false]

/-- **remove_needs_authenticator.** Where no authenticator is on, a remove changes nothing, whatever answers it: the codes
of a person with a passkey alone are neither spent nor counted by it. -/
theorem remove_needs_authenticator (k : Cfg) {st : St} {p : Pr} (h : confirmed st p.user = false) (now : Nat) (a : Ans) :
    step k st (now, .remove p a) = st := by simp [step, h]

/-- **reset_keeps_factor.** A reset leaves every user's factor and codes as they were (a frame of the step: its
content is `enrolled_needs_second` over runs with resets, and the control `reset_clearing_bypasses`). -/
theorem reset_keeps_factor {k : Cfg} (hd : Design k) (st : St) (now : Nat) (u v : User) (pid : Nat) :
    enrolled (step k st (now, .reset u pid)) v = enrolled st v := by
  simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
  rw [enrolled_start]; rfl

/-! ## totp_throttled -/

/-- **totp_throttled.** The second-step attempts of one ACCOUNT, on any of its challenges, are the workers of the
account's one throttle key: under any interleaving in one window, at most `L` are judged (Throttle.lean's law, whose
hypotheses the Go meets: the insert committed before the count, one clock). -/
theorem totp_throttled (c : Throttle.Cfg) (rows : List Throttle.Row) (s : List Throttle.Step) (t0 : Nat)
    (hnd : s.Nodup) (hord : Throttle.InsFirst s) (hat : ∀ j, Throttle.Step.ins j ∈ s → t0 ≤ c.atTime j)
    (hnow : ∀ w, Throttle.Step.cnt w ∈ s → c.now w ≤ t0 + c.window) :
    (Throttle.run c rows s).length ≤ c.limit :=
  Throttle.throttle_at_most_L_admitted c rows s t0 hnd hord hat hnow

def stepWorker : Throttle.Step → Throttle.Worker
  | .ins w => w
  | .cnt w => w

/-- The attempts keyed by CHALLENGE (`ch w` the challenge of worker `w`): each challenge is its own key. -/
def perChallenge (c : Throttle.Cfg) (ch : Throttle.Worker → Nat) (chs : List Nat) (s : List Throttle.Step) : Nat :=
  (chs.map fun x => (Throttle.run c [] (s.filter fun t => decide (ch (stepWorker t) = x))).length).sum

/-- Control: with limit 1, two attempts on two challenges of one account: keyed by challenge both are judged (a new
password login buys new guesses); keyed by the account, one. -/
theorem per_challenge_key_admits_more :
    let s := [Throttle.Step.ins 0, .cnt 0, .ins 1, .cnt 1]
    perChallenge (Throttle.small 1) id [0, 1] s = 2 ∧ (Throttle.run (Throttle.small 1) [] s).length = 1 := by decide

/-! ## locked_refuses, success_resets, totp_success_keeps_count, remove_counts, unopened_not_counted, at_most_max_wrong
(the hourly decay) -/

/-- The factor of `u` is confirmed and its count read at `now` is at the cap. -/
def locked (k : Cfg) (fac : User → Option Factor) (u : User) (now : Nat) : Prop :=
  ∃ f, fac u = some f ∧ f.confirmed = true ∧ k.maxFail ≤ eff f now

theorem start_fac_log (k : Cfg) (st : St) (now : Nat) (v : User) (fi : First) (pid : Nat) :
    (start k st now v fi pid).fac = st.fac ∧ (start k st now v fi pid).log = st.log := by
  unfold start; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **locked_refuses.** In the design, while `u`'s count read at `now` is at the cap, no TOTP code of `u` is accepted at
`now` (by either caller of the judge) and none is counted. The lock ends by itself: the count halves each
whole hour since the last refused code (`decay_witness`); a right recovery code or a remove also ends it. -/
theorem locked_refuses {k : Cfg} (hd : Design k) {st : St} {u : User} {now : Nat} (hl : locked k st.fac u now)
    (c s : Nat) : judge k st u now (.totp c s) = false ∧ counts k st u now (.totp c s) = false := by
  obtain ⟨f, hf, -, hm⟩ := hl
  simp [judge, counts, hf, unlocked, hd.lockCheck, Nat.not_lt.2 hm]

/-- **success_resets** (a recovery code only). A second step that a recovery code wins for `u` (it
appends `u`'s proof to the log) leaves `u`'s factor with no failures. A frame of `win`; its content is
`lockout_witness`. -/
theorem success_resets (k : Cfg) {st : St} {now pid : Nat} {h : Hash} {u : User} {x : Proof}
    (hw : (step k st (now, .second pid (.recovery h))).log = st.log ++ [(u, x)]) :
    ∀ f, (step k st (now, .second pid (.recovery h))).fac u = some f → f.failures = 0 := by
  intro f hf
  simp only [step] at hw hf
  cases hfp : st.pend.find? (fun q => decide (q.id = pid)) with
  | none => simp only [hfp] at hw; exact absurd hw not_append_self
  | some p =>
    simp only [hfp] at hw hf
    by_cases hlv : live k now p = true
    · by_cases hj : judge k st p.user now (.recovery h) = true
      · simp only [hlv, hj, ↓reduceIte] at hw hf
        simp only [win, List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, and_true] at hw
        obtain ⟨rfl, -⟩ := hw
        simp only [win, use, Function.update_self] at hf
        cases e : st.fac p.user with
        | none => simp [e] at hf
        | some g => simp only [e, Option.map_some, Option.some.injEq] at hf; rw [← hf]
      · simp only [hlv, hj, Bool.false_eq_true, ↓reduceIte] at hw
        split at hw <;> exact absurd hw not_append_self
    · simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hw; exact absurd hw not_append_self

/-- **totp_success_keeps_count**. In the design, a second step that a TOTP code wins keeps the
factor's `failures` and `failed_at`: a right TOTP code no longer clears the count (the old judge did:
`totp_reset_judges_more`). A frame of `win`; its content is `lockout_witness` and `decay_witness`. -/
theorem totp_success_keeps_count {k : Cfg} (hd : Design k) {st : St} {p : Pend} {c s : Nat} {f : Factor}
    (hf : st.fac p.user = some f) :
    ((win k st p (.totp c s)).fac p.user).map (fun g => (g.failures, g.failedAt)) = some (f.failures, f.failedAt) := by
  simp [win, use, hf, hd.totpResets]

/-- **remove_counts.** In the design, a TOTP code of `u` that the judge refused, presented by EITHER caller of the
shared judge (a second step on a live pending row of `u`, or a remove, by `u`'s own fresh login, of an authenticator that
is on), with the seal open and
the count read at `now` below the cap, writes that count plus one and `failed_at = now`. -/
theorem remove_counts {k : Cfg} (hd : Design k) {st : St} {u : User} {f : Factor} (hf : st.fac u = some f)
    (ho : k.opens f.sec = true) {now c s : Nat} (hu : eff f now < k.maxFail) {e : Ev}
    (he : (∃ pid p, e = .second pid (.totp c s) ∧ st.pend.find? (fun q => decide (q.id = pid)) = some p ∧
        p.user = u ∧ live k now p = true) ∨
      (∃ p, e = .remove p (.totp c s) ∧ p.user = u ∧ ownLogin k p = true ∧ p.fresh = true ∧ f.confirmed = true))
    (hj : judge k st u now (.totp c s) = false) :
    (step k st (now, e)).fac u = some { f with failures := eff f now + 1, failedAt := now } := by
  have hc : counts k st u now (.totp c s) = true := by simp [counts, hf, ho, unlocked, hu]
  have hff : failFac k st u now (.totp c s) u = some { f with failures := eff f now + 1, failedAt := now } := by
    simp [failFac, hc, hf]
  rcases he with ⟨pid, p, rfl, hfp, rfl, hlv⟩ | ⟨p, rfl, rfl, hown, hfr, hcf⟩
  · simp only [step, hfp, hlv, hj, ite_true, Bool.false_eq_true, ite_false]; split <;> exact hff
  · have hon : confirmed st p.user = true := by simp [confirmed, hf, hcf]
    simp only [step, hown, hfr, hon, hj, hd.removeCounts, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true,
      ite_false]
    exact hff

theorem failFac_unopened {k : Cfg} (hd : Design k) {st : St} {u : User} {f : Factor} (hf : st.fac u = some f)
    (ho : k.opens f.sec = false) (v : User) (now : Nat) (a : Ans) : failFac k st v now a u = st.fac u := by
  unfold failFac; split
  · rename_i hc
    by_cases hv : u = v
    · subst hv; cases a <;> simp [counts, hf, ho, hd.countUnopened] at hc
    · exact Function.update_of_ne hv _ _
  · rfl

/-- **unopened_not_counted.** In the design, while `u`'s sealed secret does not open under the deployed key (a bad
deploy), no event raises the factor's `failures`: whatever is presented, the count after the event is at most the count
before (a new enrolment and a recovery code give 0; a remove gives no factor). -/
theorem unopened_not_counted {k : Cfg} (hd : Design k) {st : St} {u : User} {f : Factor} (hf : st.fac u = some f)
    (ho : k.opens f.sec = false) : ∀ (e : Nat × Ev) (f' : Factor), (step k st e).fac u = some f' →
      f'.failures ≤ f.failures
  | (now, .login v fi pid), f', h => by
    rw [step, (start_fac_log k st now v fi pid).1, hf] at h; cases h; exact le_refl _
  | (now, .reset v pid), f', h => by
    simp only [step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false] at h
    rw [(start_fac_log _ _ now v .email pid).1] at h; simp only [hf] at h; cases h; exact le_refl _
  | (now, .second pid a), f', h => by
    simp only [step] at h
    split at h
    · rw [hf] at h; cases h; exact le_refl _
    · rename_i p _
      split at h
      · split at h
        · rename_i hj
          by_cases hpu : u = p.user
          · subst hpu
            cases a with
            | totp c s => simp [judge, hf, ho] at hj
            | recovery h' =>
              simp only [win, use, Function.update_self, hf, Option.map_some, Option.some.injEq] at h
              rw [← h]; exact Nat.zero_le _
          · cases a <;> (simp only [win, use] at h; rw [Function.update_of_ne hpu, hf] at h; cases h; exact le_refl _)
        · split at h <;> (simp only at h; rw [failFac_unopened hd hf ho, hf] at h; cases h; exact le_refl _)
      · rw [hf] at h; cases h; exact le_refl _
  | (now, .enrol p sec), f', h => by
    simp only [step] at h
    split at h
    · by_cases hpu : u = p.user
      · subst hpu; simp only [Function.update_self, Option.some.injEq] at h; rw [← h]; exact Nat.zero_le _
      · simp only [Function.update_of_ne hpu, hf] at h; cases h; exact le_refl _
    · rw [hf] at h; cases h; exact le_refl _
  | (now, .confirm p c s), f', h => by
    simp only [step] at h
    split at h
    · rename_i g hg
      split at h
      · by_cases hpu : u = p.user
        · subst hpu; rw [hf] at hg; cases hg
          simp only [Function.update_self, Option.some.injEq] at h; rw [← h]
        · simp only [Function.update_of_ne hpu, hf] at h; cases h; exact le_refl _
      · rw [hf] at h; cases h; exact le_refl _
    · rw [hf] at h; cases h; exact le_refl _
  | (now, .regen p hs), f', h => by
    simp only [step] at h; split at h <;> (simp only [hf] at h; cases h; exact le_refl _)
  | (now, .remove p a), f', h => by
    simp only [step] at h
    split at h
    · by_cases hpu : u = p.user
      · subst hpu; simp at h
      · cases a <;> (simp only [use, Function.update_of_ne hpu, hf] at h; cases h; exact le_refl _)
    · split at h
      · simp only at h; rw [failFac_unopened hd hf ho, hf] at h; cases h; exact le_refl _
      · rw [hf] at h; cases h; exact le_refl _
  | (now, .passkey v b), f', h => by simp only [step, hf] at h; cases h; exact le_refl _

/-- The judge reached the comparison for `u` at `now`: the seal opened and the count read at `now` was below the cap
(the order of the Go: open, check the cap, compare). -/
def compared (k : Cfg) (st : St) (u : User) (now : Nat) : Bool :=
  match st.fac u with
  | some f => k.opens f.sec && unlocked k f now
  | none => false

/-- The event, on the state it runs on, is a TOTP code of `u` that the judge compared and refused, from either caller:
a second step on a live pending row of `u`, or a remove by `u`'s own fresh login while the authenticator is on. -/
def judgedWrong (k : Cfg) (st : St) (u : User) : Nat × Ev → Bool
  | (now, .second pid (.totp c s)) =>
    match st.pend.find? (fun q => decide (q.id = pid)) with
    | some p => decide (p.user = u) && live k now p && compared k st u now && !judge k st u now (.totp c s)
    | none => false
  | (now, .remove p (.totp c s)) =>
    decide (p.user = u) && ownLogin k p && p.fresh && confirmed st u && compared k st u now && !judge k st u now (.totp c s)
  | _ => false

/-- The TOTP codes of `u` compared and refused along a run, each judged on the state the run reached before it. -/
def wrongCount (k : Cfg) (u : User) : St → List (Nat × Ev) → Nat
  | _, [] => 0
  | st, e :: es => (if judgedWrong k st u e then 1 else 0) + wrongCount k u (step k st e) es

/-- `u`'s count and the instant of its last refused code, as stored (none with no factor). -/
def cnt (st : St) (u : User) : Option (Nat × Nat) := (st.fac u).map fun f => (f.failures, f.failedAt)

theorem cnt_some {st : St} {u : User} {x a : Nat} (h : cnt st u = some (x, a)) :
    ∃ f, st.fac u = some f ∧ f.failures = x ∧ f.failedAt = a := by
  unfold cnt at h
  cases hf : st.fac u with
  | none => simp [hf] at h
  | some f => simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨f, rfl, h.1, h.2⟩

/-- The run's instants never step back, from `τ`, and none is after `T` (one database clock). -/
def clock (τ T : Nat) : List (Nat × Ev) → Bool
  | [] => true
  | e :: es => decide (τ ≤ e.1) && decide (e.1 ≤ T) && clock e.1 T es

/-- Along the run, every event is a TOTP code of `u` compared and refused, or leaves `u`'s stored count (`failures`,
`failed_at`, and whether a factor exists) unchanged: no recovery code of `u` wins, no remove and no new enrolment of `u`
(a won TOTP code keeps the count: `totp_success_keeps_count`). -/
def noReset (k : Cfg) (u : User) : St → List (Nat × Ev) → Bool
  | _, [] => true
  | st, e :: es => (judgedWrong k st u e || decide (cnt (step k st e) u = cnt st u)) && noReset k u (step k st e) es

theorem judged_step {k : Cfg} (hd : Design k) {st : St} {u : User} (now : Nat) :
    ∀ ev : Ev, judgedWrong k st u (now, ev) = true → ∃ f, st.fac u = some f ∧ eff f now < k.maxFail ∧
      cnt (step k st (now, ev)) u = some (eff f now + 1, now)
  | .second pid (.totp c s), hw => by
    simp only [judgedWrong] at hw
    split at hw
    · rename_i p hfp
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
      obtain ⟨⟨⟨hpu, hlv⟩, hcmp⟩, hj⟩ := hw
      unfold compared at hcmp; split at hcmp
      · rename_i f hf
        simp only [Bool.and_eq_true, unlocked, hd.lockCheck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcmp
        have := remove_counts hd hf hcmp.1 hcmp.2 (.inl ⟨pid, p, rfl, hfp, hpu, hlv⟩) hj
        exact ⟨f, hf, hcmp.2, by simp [cnt, this]⟩
      · cases hcmp
    · cases hw
  | .remove p (.totp c s), hw => by
    simp only [judgedWrong, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
    obtain ⟨⟨⟨⟨⟨hpu, hown⟩, hfr⟩, hcf⟩, hcmp⟩, hj⟩ := hw
    unfold compared at hcmp; split at hcmp
    · rename_i f hf
      simp only [Bool.and_eq_true, unlocked, hd.lockCheck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcmp
      have := remove_counts hd hf hcmp.1 hcmp.2 (.inr ⟨p, rfl, hpu, hown, hfr, by simpa [confirmed, hf] using hcf⟩) hj
      exact ⟨f, hf, hcmp.2, by simp [cnt, this]⟩
    · cases hcmp
  | .login _ _ _, hw | .reset _ _, hw | .second _ (.recovery _), hw | .enrol _ _, hw
  | .confirm _ _ _, hw | .regen _ _, hw | .remove _ (.recovery _), hw => by simp [judgedWrong] at hw

/-- `d` halvings take at most `d · ⌈y/2⌉` from `y`. -/
theorem halve (y : Nat) : ∀ d, y - y / 2 ^ d ≤ d * ((y + 1) / 2)
  | 0 => by simp
  | d + 1 => by
    have ih := halve y d
    have hz : y / 2 ^ d ≤ y := Nat.div_le_self _ _
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.succ_mul]
    generalize y / 2 ^ d = z at ih hz ⊢
    generalize d * ((y + 1) / 2) = A at ih ⊢
    omega

/-- Read later, the count is no larger, and is smaller by at most `⌈M/2⌉` per whole hour boundary crossed. -/
theorem eff_decay (x a τ τ' M : Nat) (hle : τ ≤ τ') (hx : x / 2 ^ min 31 ((τ - a) / 3600) ≤ M) :
    x / 2 ^ min 31 ((τ - a) / 3600) - x / 2 ^ min 31 ((τ' - a) / 3600) ≤
      (M + 1) / 2 * ((τ' - a) / 3600 - (τ - a) / 3600) ∧
    x / 2 ^ min 31 ((τ' - a) / 3600) ≤ x / 2 ^ min 31 ((τ - a) / 3600) := by
  have hm : min 31 ((τ - a) / 3600) ≤ min 31 ((τ' - a) / 3600) := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  have hdd : d ≤ (τ' - a) / 3600 - (τ - a) / 3600 := by omega
  rw [hd, pow_add, ← Nat.div_div_eq_div_mul]
  generalize x / 2 ^ min 31 ((τ - a) / 3600) = y at hx ⊢
  have h1 := halve y d
  have h2 : (y + 1) / 2 ≤ (M + 1) / 2 := by omega
  refine ⟨?_, Nat.div_le_self _ _⟩
  calc y - y / 2 ^ d ≤ d * ((y + 1) / 2) := h1
    _ ≤ ((τ' - a) / 3600 - (τ - a) / 3600) * ((M + 1) / 2) := Nat.mul_le_mul hdd h2
    _ = _ := Nat.mul_comm _ _

/-- What is left to refuse at `τ` before `T`: up to the cap now, and `⌈max/2⌉` for each whole hour since `failed_at`
that ends in `(τ, T]`. -/
def budget (k : Cfg) (T τ : Nat) : Option (Nat × Nat) → Nat
  | none => 0
  | some (x, a) => (k.maxFail - x / 2 ^ min 31 ((τ - a) / 3600)) +
      (k.maxFail + 1) / 2 * ((T - a) / 3600 - (τ - a) / 3600)

theorem wrong_le_budget {k : Cfg} (hd : Design k) (u : User) (T : Nat) :
    ∀ (st : St) (τ : Nat) (es : List (Nat × Ev)), clock τ T es = true → noReset k u st es = true →
      (∀ x a, cnt st u = some (x, a) → x ≤ k.maxFail ∧ a ≤ τ) →
      wrongCount k u st es ≤ budget k T τ (cnt st u)
  | st, τ, [], _, _, _ => Nat.zero_le _
  | st, τ, (t, ev) :: es, hcl, hnr, hi => by
    simp only [clock, Bool.and_eq_true, decide_eq_true_eq] at hcl
    obtain ⟨⟨h1, h2⟩, hc⟩ := hcl
    simp only [noReset, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnr
    obtain ⟨hr, hn⟩ := hnr
    simp only [wrongCount]
    by_cases hw : judgedWrong k st u (t, ev) = true
    · obtain ⟨f, hf, hlt, hcnt⟩ := judged_step hd t ev hw
      have ih := wrong_le_budget hd u T (step k st (t, ev)) t es hc hn (by
        intro x a h; rw [hcnt] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
      rw [hcnt] at ih
      have hcs : cnt st u = some (f.failures, f.failedAt) := by simp [cnt, hf]
      obtain ⟨hx, ha⟩ := hi _ _ hcs
      rw [hcs]
      simp only [budget, Nat.sub_self, Nat.zero_div, Nat.min_zero, pow_zero, Nat.div_one, Nat.sub_zero] at ih
      simp only [budget, hw, ite_true]
      have hdec := eff_decay f.failures f.failedAt τ t k.maxFail h1 (le_trans (Nat.div_le_self _ _) hx)
      have hE : eff f t = f.failures / 2 ^ min 31 ((t - f.failedAt) / 3600) := rfl
      have hmul : (k.maxFail + 1) / 2 * ((T - t) / 3600) +
          (k.maxFail + 1) / 2 * ((t - f.failedAt) / 3600 - (τ - f.failedAt) / 3600) ≤
          (k.maxFail + 1) / 2 * ((T - f.failedAt) / 3600 - (τ - f.failedAt) / 3600) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · have hcnt : cnt (step k st (t, ev)) u = cnt st u := by
        rcases hr with h | h
        · exact absurd h hw
        · exact h
      have ih := wrong_le_budget hd u T (step k st (t, ev)) t es hc hn (by
        intro x a h; rw [hcnt] at h; have := hi x a h; omega)
      rw [hcnt] at ih
      simp only [hw, Bool.false_eq_true, ite_false, Nat.zero_add]
      refine le_trans ih ?_
      cases hcs : cnt st u with
      | none => simp [budget]
      | some p =>
        obtain ⟨x, a⟩ := p
        obtain ⟨hx, ha⟩ := hi _ _ hcs
        simp only [budget]
        have hdec := eff_decay x a τ t k.maxFail h1 (le_trans (Nat.div_le_self _ _) hx)
        have hmul : (k.maxFail + 1) / 2 * ((T - a) / 3600 - (t - a) / 3600) +
            (k.maxFail + 1) / 2 * ((t - a) / 3600 - (τ - a) / 3600) ≤
            (k.maxFail + 1) / 2 * ((T - a) / 3600 - (τ - a) / 3600) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        omega

/-- **at_most_max_wrong** (D145: failures halve each whole hour instead of a reset by a right code). In the
design, over any run whose instants never step back and lie in `[t0, t0 + 3600·n]` (n whole hours), in which nothing
resets `u`'s stored count (`noReset`: no recovery code of `u` wins, no remove, no new enrolment; right TOTP codes may
win), from a state written on the same clock (`failures ≤ max`, `failed_at ≤ t0`), the TOTP codes of `u` compared and
refused, by either caller, number at most `max + n·⌈max/2⌉`. Tight: `decay_witness`. Controls: `clock_back_judges_more`
(the clock stepped back), `totp_reset_judges_more` (the old reset by a right code), `no_lock_judges_more`. -/
theorem at_most_max_wrong {k : Cfg} (hd : Design k) (u : User) (st : St) (t0 n : Nat) (es : List (Nat × Ev))
    (hc : clock t0 (t0 + 3600 * n) es = true) (hn : noReset k u st es = true)
    (hi : ∀ f, st.fac u = some f → f.failures ≤ k.maxFail ∧ f.failedAt ≤ t0) :
    wrongCount k u st es ≤ k.maxFail + n * ((k.maxFail + 1) / 2) := by
  have h := wrong_le_budget hd u (t0 + 3600 * n) st t0 es hc hn (by
    intro x a h; obtain ⟨f, hf, rfl, rfl⟩ := cnt_some h; exact hi f hf)
  refine le_trans h ?_
  cases hcs : cnt st u with
  | none => simp [budget]
  | some p =>
    obtain ⟨x, a⟩ := p
    obtain ⟨f, hf, rfl, rfl⟩ := cnt_some hcs
    have ha := (hi f hf).2
    simp only [budget]
    have hn' : (t0 + 3600 * n - f.failedAt) / 3600 - (t0 - f.failedAt) / 3600 = n := by omega
    rw [hn', Nat.mul_comm]
    generalize f.failures / 2 ^ min 31 ((t0 - f.failedAt) / 3600) = X
    omega

/-! ## Witnesses -/

def otp0 : Nat → Nat → Code := fun sec s => 1000 * sec + s
def k0 : Cfg := dk otp0
def alice : Pr := ⟨0, .person, .login, true, [.pwd, .otp, .mfa]⟩
/-- User 0 holds a confirmed factor (secret 0, `last_step` 0) and set 1 with code 7; user 1 holds a confirmed factor
(secret 1); user 2 holds none. -/
def st0 : St :=
  ⟨fun u => if u ≤ 1 then some ⟨u, 0, true, 0, 0⟩ else none, fun u => if u ≤ 1 then 1 else 0,
    fun u h => if u = 0 ∧ h = 7 then some false else none, fun u => if u = 0 then 1 else 0, [], [], [], fun _ => false⟩

/-- Witness (liveness): a password login of user 0 asks the second step; the code of step 10 at 300 s gives a family
`["pwd","otp","mfa"]`; a second login at 330 s with step 11 gives another. -/
theorem second_step_witness :
    let es := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 10 10)), (330, .login 0 .pwd 2),
      (330, .second 2 (.totp 11 11))]
    (run k0 st0 es).fams = [⟨0, [.pwd, .otp, .mfa], some 1, true⟩, ⟨0, [.pwd, .otp, .mfa], some 2, true⟩] ∧
      (run k0 st0 es).log = [(0, .totp 1 10), (0, .totp 1 11)] := by decide

/-- Witness: two users at one step are both accepted (the guard is per factor); user 2 (no factor) logs in at once. -/
theorem two_users_same_step :
    let es := [(300, Ev.login 0 .pwd 1), (300, .login 1 .email 2), (300, .second 1 (.totp 10 10)),
      (300, .second 2 (.totp 1010 10)), (300, .login 2 .pwd 3)]
    (run k0 st0 es).log = [(0, .totp 1 10), (1, .totp 1 10)] ∧
      (run k0 st0 es).fams.map (·.amr) = [[.pwd, .otp, .mfa], [.email, .otp], [.pwd]] := by decide

/-- Witness: a wrong code is counted, the right code accepted, then refused on a new challenge. -/
theorem recovery_witness :
    let es := [(0, Ev.login 0 .pwd 1), (0, .second 1 (.recovery 8)), (0, .second 1 (.recovery 7)),
      (0, .login 0 .pwd 2), (0, .second 2 (.recovery 7))]
    (run k0 st0 es).log = [(0, .recovery 1 7)] ∧ (run k0 st0 es).fams.length = 1 := by decide

/-- User 3 has a passkey, no authenticator, and the codes 5 and 6. -/
def st3 : St := { st0 with
  used := fun u h => if u = 3 ∧ (h = 5 ∨ h = 6) then some false else none, pk := fun u => u == 3 }

/-- Witness: a person whose only factor is a passkey, which is lost. The password gives a pending step, a code answers it
once, and the methods are those of an authenticator's code; nothing is written of an authenticator, whatever the wrong
codes. When the authenticator that person adds is removed again, by a code, that one is spent and the passkey keeps the
others; when the passkey goes too, no code is left, and a passkey made after it brings none of them back. A remove by
whoever has no authenticator takes no code. Judged by the authenticator
alone (`codesOfTotp`), the same person has no way in. -/
theorem passkey_only_witness :
    let p : Pr := ⟨3, .person, .login, true, [.pwd, .otp, .mfa]⟩
    let es := [(0, Ev.login 3 .pwd 1), (0, .second 1 (.recovery 9)), (0, .second 1 (.recovery 5))]
    let es2 := [(0, Ev.enrol p 8), (300, .confirm p 8010 10), (300, .remove p (.recovery 5))]
    (run k0 st3 es).fams = [⟨3, [.pwd, .otp, .mfa], some 1, true⟩] ∧ (run k0 st3 es).log = [(3, .recovery 0 5)] ∧
      (run k0 st3 [(0, .remove p (.recovery 5))]).used 3 5 = some false ∧
      (run k0 st3 [(0, .remove p (.recovery 5))]).log = [] ∧
      (run k0 st3 es).fac 3 = none ∧ (run { k0 with codesOfTotp := true } st3 es).fams = [] ∧
      (run k0 st3 es2).fac 3 = none ∧ (run k0 st3 es2).used 3 5 = some true ∧ (run k0 st3 es2).used 3 6 = some false ∧
      (run k0 st3 (es2 ++ [(300, .passkey 3 false), (300, .passkey 3 true)])).used 3 6 = none := by decide

/-! ## Controls: each is the real step with one guard cut -/

def twoLogins (s : Nat) : List (Nat × Ev) :=
  [(300, .login 0 .pwd 1), (300, .login 0 .pwd 2), (300, .second 1 (.totp s s)), (301, .second 2 (.totp s s))]

/-- Control: with `last_step <= $s` one step logs in twice (two challenges); the design once. -/
theorem le_guard_accepts_twice :
    (run { k0 with guard := .le } st0 (twoLogins 10)).log = [(0, .totp 1 10), (0, .totp 1 10)] ∧
      (run k0 st0 (twoLogins 10)).log = [(0, .totp 1 10)] := by decide

/-- Control: with `last_step <> $s` (a step below `last_step` not refused), steps 10, 9 and 10 again all log in. -/
theorem ne_guard_replays :
    let es := [(300, Ev.login 0 .pwd 1), (300, .login 0 .pwd 2), (300, .login 0 .pwd 3),
      (300, .second 1 (.totp 10 10)), (300, .second 2 (.totp 9 9)), (301, .second 3 (.totp 10 10))]
    (run { k0 with guard := .ne } st0 es).log = [(0, .totp 1 10), (0, .totp 1 9), (0, .totp 1 10)] ∧
      (run k0 st0 es).log = [(0, .totp 1 10)] := by decide

/-- Control: two second steps that both decided on the same snapshot (a read outside the writing transaction, or a
40001 retry that keeps its first answer) both log in with one step; in the serial order one wins. -/
theorem stale_read_both_win :
    let st1 := run k0 st0 [(300, .login 0 .pwd 1), (300, .login 0 .pwd 2)]
    let p1 : Pend := ⟨1, 0, .pwd, 0, 600, false, false⟩
    let p2 : Pend := ⟨2, 0, .pwd, 0, 600, false, false⟩
    judge k0 st1 0 300 (.totp 10 10) = true ∧
      (win k0 (win k0 st1 p1 (.totp 10 10)) p2 (.totp 10 10)).log = [(0, .totp 1 10), (0, .totp 1 10)] ∧
      (run k0 st0 (twoLogins 10)).log = [(0, .totp 1 10)] := by decide

/-- Control (the auditor's two runs): with the window cut, user 0's step 5 is appended at 900 s (step 30); the second
step at 150 s, which presented step 5 inside its own window, appended nothing in the run (no row 99 in the state the run
reached), so neither event satisfies `totp_in_window`'s conclusion for this run; the design appends nothing. -/
theorem window_cut_accepts_out_of_window :
    let kw : Cfg := { k0 with window := false }
    let pre : List (Nat × Ev) := [(150, .second 99 (.totp 5 5)), (900, .login 0 .pwd 1)]
    (step kw (run kw st0 pre) (900, .second 1 (.totp 5 5))).log = (run kw st0 pre).log ++ [(0, .totp 1 5)] ∧
      inWindow 900 5 = false ∧ inWindow 150 5 = true ∧ (step kw st0 (150, .second 99 (.totp 5 5))).log = st0.log ∧
      (step k0 (run k0 st0 pre) (900, .second 1 (.totp 5 5))).log = (run k0 st0 pre).log := by decide

/-- Control: without the window, a code of step 5 (captured 25 steps before, never used) is accepted at 900 s
(step 30); the design refuses it and step 31 (a later step), and accepts step 29 (the one before). -/
theorem no_window_accepts_old_code :
    let es (s : Nat) := [(900, Ev.login 0 .pwd 1), (900, .second 1 (.totp s s))]
    (run { k0 with window := false } st0 (es 5)).log = [(0, .totp 1 5)] ∧ (run k0 st0 (es 5)).log = [] ∧
      (run k0 st0 (es 31)).log = [] ∧ (run k0 st0 (es 29)).log = [(0, .totp 1 29)] := by decide

/-- Control: without `used_at IS NULL` a recovery code logs in twice; the design once. -/
theorem no_used_check_accepts_twice :
    let es := [(0, Ev.login 0 .pwd 1), (0, .login 0 .pwd 2), (0, .second 1 (.recovery 7)),
      (0, .second 2 (.recovery 7))]
    (run { k0 with usedCheck := false } st0 es).fams.length = 2 ∧ (run k0 st0 es).fams.length = 1 := by decide

/-- A second step whose mark is its own transaction, committed only when `b`. -/
def winSplit (k : Cfg) (st : St) (p : Pend) (a : Ans) (b : Bool) : St :=
  { (if b then use k st p.user a else st) with
    pend := setPend st.pend p.id fun q => { q with used := true }
    log := st.log ++ [(p.user, proofOf st p.user a)]
    fams := st.fams ++ [⟨p.user, amrOf k p.first, some p.id, on st p.user⟩] }

/-- Control: with the mark in its own transaction, a login whose mark failed leaves the code unused, and the code
logs in again; in the design the login and the mark are one commit. -/
theorem split_mark_accepts_twice :
    let st1 := run k0 st0 [(0, .login 0 .pwd 1), (0, .login 0 .pwd 2)]
    let p1 : Pend := ⟨1, 0, .pwd, 0, 300, false, false⟩
    judge k0 (winSplit k0 st1 p1 (.recovery 7) false) 0 0 (.recovery 7) = true ∧
      judge k0 (win k0 st1 p1 (.recovery 7)) 0 0 (.recovery 7) = false := by decide

/-- Control: a new set that keeps the old rows lets an old code log in; the design refuses it. -/
theorem regen_keeping_old_accepts :
    let es := [(0, Ev.regen alice [9]), (0, .login 0 .pwd 1), (0, .second 1 (.recovery 7))]
    (run { k0 with keepOld := true } st0 es).fams.length = 1 ∧ (run k0 st0 es).fams.length = 0 := by decide

/-- Control: wrong codes not counted (the increment rolled back with the 401): six wrong codes and the right one on
one challenge log in; the design kills the challenge at five. -/
theorem uncounted_wrong_guesses_forever :
    let es := [(0, Ev.login 0 .pwd 1)] ++ (List.range 6).map (fun i => (0, Ev.second 1 (.recovery (20 + i)))) ++
      [(0, .second 1 (.recovery 7))]
    (run { k0 with countWrong := false } st0 es).fams.length = 1 ∧ (run k0 st0 es).fams.length = 0 := by decide

/-- Control: a reset that answers a session at once (today's reset path) issues a family to an enrolled user with
`["email"]` only; the design answers a pending step. -/
theorem reset_bypass_issues_gated :
    (run { k0 with resetBypass := true } st0 [(0, .reset 0 1)]).fams = [⟨0, [.email], none, true⟩] ∧
      (run k0 st0 [(0, .reset 0 1)]).fams = [] := by decide

/-- Control: a reset that clears the factor ("reset disables MFA"): the mailbox alone then gives a family with no
second factor; the design keeps the factor and asks the second step. -/
theorem reset_clearing_bypasses :
    (run { k0 with resetClears := true } st0 [(0, .reset 0 1)]).fams = [⟨0, [.email], none, false⟩] ∧
      (run k0 st0 [(0, .reset 0 1)]).fams = [] := by decide

/-- Control: marking `email` + `otp` as `mfa` (email is not an authenticator) breaks `amr_honest`. -/
theorem email_mfa_dishonest :
    let es := [(300, Ev.login 0 .email 1), (300, .second 1 (.totp 10 10))]
    (run { k0 with emailMfa := true } st0 es).fams.map (·.amr) = [[.email, .otp, .mfa]] ∧
      (run k0 st0 es).fams.map (·.amr) = [[.email, .otp]] := by decide

/-- Control: without `confirmed_at IS NOT NULL`, a factor re-enrolled but never confirmed passes the second step of a
pending row opened before; the design refuses. -/
theorem unconfirmed_check_cut_accepts :
    let es := [(300, Ev.login 0 .pwd 1), (300, .remove alice (.totp 10 10)), (300, .enrol alice 5),
      (330, .second 1 (.totp 5011 11))]
    (run { k0 with confirmedCheck := false } st0 es).fams.length = 1 ∧ (run k0 st0 es).fams.length = 0 := by decide

/-- Control: a confirm that does not check the code confirms a factor the person's app never saw. -/
theorem confirm_without_code :
    let p : Pr := ⟨2, .person, .login, true, [.pwd]⟩
    let es := [(0, Ev.enrol p 9), (300, .confirm p 0 10)]
    confirmed (run { k0 with confirmCheck := false } st0 es) 2 = true ∧ confirmed (run k0 st0 es) 2 = false := by
  decide

/-- Control: without the credential check, an agent's API key enrols a factor on its user. -/
theorem key_enrols :
    let es := [(0, Ev.enrol ⟨2, .agent, .key, true, []⟩ 9)]
    (run { k0 with credCheck := false } st0 es).fac 2 = some ⟨9, 0, false, 0, 0⟩ ∧ (run k0 st0 es).fac 2 = none := by decide

/-! ## Witnesses and controls of the throttle (cap 2 in place of 100: the laws hold for every cap) -/

/-- The design with a cap of 2. -/
def kl : Cfg := { k0 with maxFail := 2 }

/-- Witness (`locked_refuses`, `success_resets`, `totp_success_keeps_count`): two wrong codes lock user 0's factor; a
password reset does not unlock it and the right code of step 10 is then refused; a right recovery code wins and clears
the count; the right code of step 11 on a new challenge is accepted. Without the recovery code, an hour later the
count reads 1 and the right code of step 130 wins, keeping the stored count 2 and `failed_at` 300. -/
theorem lockout_witness :
    let es1 := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 99 10)), (300, .second 1 (.totp 98 10))]
    let es2 := es1 ++ [(300, .reset 0 2), (300, .second 2 (.totp 10 10))]
    let es3 := es2 ++ [(300, .second 2 (.recovery 7)), (330, .login 0 .pwd 3), (330, .second 3 (.totp 11 11))]
    let es4 := es1 ++ [(3900, Ev.login 0 .pwd 5), (3900, .second 5 (.totp 130 130))]
    (run kl st0 es1).fac 0 = some ⟨0, 0, true, 2, 300⟩ ∧ (run kl st0 es2).log = [] ∧ (run kl st0 es2).fams = [] ∧
      (run kl st0 (es2 ++ [(300, .second 2 (.recovery 7))])).fac 0 = some ⟨0, 0, true, 0, 300⟩ ∧
      (run kl st0 es3).log = [(0, .recovery 1 7), (0, .totp 1 11)] ∧
      (run kl st0 es4).log = [(0, .totp 1 130)] ∧ (run kl st0 es4).fac 0 = some ⟨0, 130, true, 2, 300⟩ := by decide

/-- Witness (`at_most_max_wrong` tight, the decay): cap 2, one whole hour `[300, 3900]`: two wrong codes at 300 reach
the cap; at 3900 the count reads 1, one more wrong code is compared, the next is not: 3 = 2 + 1·⌈2/2⌉. The run meets
the law's hypotheses. -/
theorem decay_witness :
    let es := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 90 10)), (300, .second 1 (.totp 91 10)),
      (3900, .login 0 .pwd 2), (3900, .second 2 (.totp 92 130)), (3900, .second 2 (.totp 93 130))]
    clock 300 (300 + 3600 * 1) es = true ∧ noReset kl 0 st0 es = true ∧
      wrongCount kl 0 st0 es = 3 ∧ kl.maxFail + 1 * ((kl.maxFail + 1) / 2) = 3 := by decide

/-- Witness (the clamp): a factor at the cap whose `failed_at` (1000) is later than `now` (500) reads the whole count
and stays locked; the right code is refused. -/
theorem future_failed_at_keeps_count :
    eff ⟨0, 0, true, 2, 1000⟩ 500 = 2 ∧
      judge kl { st0 with fac := fun u => if u = 0 then some ⟨0, 0, true, 2, 1000⟩ else st0.fac u } 0 300
        (.totp 10 10) = false := by decide

/-- Control (`at_most_max_wrong` needs one clock never stepped back): cap 4, instants 300 and 3900 only (one whole
hour, bound 4 + 2 = 6); the run goes back to 300 after a code refused at 3900, where the count reads undecayed, and
then forward again: 8 codes are compared and refused. `noReset` holds; only `clock` fails. -/
theorem clock_back_judges_more :
    let kc : Cfg := { k0 with maxFail := 4 }
    let w (pid : Nat) (t : Nat) : Nat × Ev := (t, .second pid (.totp 99 10))
    let es := [(300, Ev.login 0 .pwd 1), w 1 300, w 1 300, w 1 300, w 1 300, (3900, .login 0 .pwd 2), w 2 3900,
      (300, .login 0 .pwd 3), w 3 300, (3900, .login 0 .pwd 4), w 4 3900, w 4 3900]
    clock 300 (300 + 3600 * 1) es = false ∧ noReset kc 0 st0 es = true ∧
      wrongCount kc 0 st0 es = 8 ∧ kc.maxFail + 1 * ((kc.maxFail + 1) / 2) = 6 := by decide

/-- Control (`totp_success_keeps_count`, the old judge): when a right TOTP code clears the count, a guesser
interleaved with the person's own logins gets 3 codes compared at one instant (bound 2 for no whole hour); the design
keeps the count, locks at 2, and the person's second right code is refused too. -/
theorem totp_reset_judges_more :
    let es := [(330, Ev.login 0 .pwd 1), (330, .second 1 (.totp 90 10)), (330, .second 1 (.totp 10 10)),
      (330, .login 0 .pwd 2), (330, .second 2 (.totp 91 11)), (330, .second 2 (.totp 11 11)),
      (330, .login 0 .pwd 3), (330, .second 3 (.totp 92 11))]
    wrongCount { kl with totpResets := true } 0 st0 es = 3 ∧ wrongCount kl 0 st0 es = 2 ∧
      clock 330 (330 + 3600 * 0) es = true ∧ noReset kl 0 st0 es = true ∧
      (run kl st0 es).log = [(0, .totp 1 10)] := by decide

/-- Witness (`at_most_max_wrong` tight): three wrong codes on one challenge; the first two are compared and counted,
the third finds the factor at the cap and is not compared. -/
theorem wrong_count_witness :
    let es := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 90 10)), (300, .second 1 (.totp 91 10)),
      (300, .second 1 (.totp 92 10))]
    wrongCount kl 0 st0 es = 2 ∧ (run kl st0 es).fac 0 = some ⟨0, 0, true, 2, 300⟩ := by decide

/-- Control: without the cap in the WHERE (`failures < $max` cut), the third wrong code is compared too, and after
three wrong codes the right one still logs in: guessing is bounded only by the pending row's 5; the design locks. -/
theorem no_lock_judges_more :
    let kn : Cfg := { kl with lockCheck := false }
    let es := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 90 10)), (300, .second 1 (.totp 91 10)),
      (300, .second 1 (.totp 92 10))]
    wrongCount kn 0 st0 es = 3 ∧ wrongCount kl 0 st0 es = 2 ∧
      (run kn st0 (es ++ [(300, .second 1 (.totp 10 10))])).log = [(0, .totp 1 10)] ∧
      (run kl st0 (es ++ [(300, .second 1 (.totp 10 10))])).log = [] := by decide

/-- Control (`remove_counts`): when a refused code at the remove route does not count, three wrong codes there are all
compared, and the right code then logs in; in the design the remove route counts, the third is not compared, and the
factor is locked for the second step too. -/
theorem remove_uncounted_judges_more :
    let kr : Cfg := { kl with removeCounts := false }
    let es := [(300, Ev.remove alice (.totp 90 10)), (300, .remove alice (.totp 91 10)),
      (300, .remove alice (.totp 92 10))]
    let es' := es ++ [(300, .login 0 .pwd 1), (300, .second 1 (.totp 10 10))]
    wrongCount kr 0 st0 es = 3 ∧ wrongCount kl 0 st0 es = 2 ∧
      (run kr st0 es').log = [(0, .totp 1 10)] ∧ (run kl st0 es').log = [] := by decide

/-- Control (`unopened_not_counted`): a deploy whose key does not open the seals, counting a seal that did not open
as a wrong code: users 0 and 1 each type their RIGHT code twice and are locked; after the key is fixed, their right
codes are refused. The design (an unopened seal not counted) accepts them once the key is fixed. -/
theorem count_unopened_locks_all :
    let bad : Cfg := { kl with opens := fun _ => false }
    let es1 := [(300, Ev.login 0 .pwd 1), (300, .second 1 (.totp 10 10)), (300, .second 1 (.totp 10 10)),
      (300, .login 1 .pwd 4), (300, .second 4 (.totp 1010 10)), (300, .second 4 (.totp 1010 10))]
    let es2 := [(330, Ev.login 0 .pwd 2), (330, .second 2 (.totp 11 11)), (330, .login 1 .pwd 5),
      (330, .second 5 (.totp 1011 11))]
    (run kl (run { bad with countUnopened := true } st0 es1) es2).log = [] ∧
      (run kl (run bad st0 es1) es2).log = [(0, .totp 1 11), (1, .totp 1 11)] := by decide

end Z0laws.Mfa

import Mathlib.Tactic
import Z0laws.Otp

/-!
# Invite: invitations (story 18.64): accepted once, final, one answer, the token to the mail handler only

An invitation (`invitation`, identity's resource) is `(id, email, state, expires_at, sent_at, token_hash)`; it stores no user id (Go dropped
`invitation.user_id`, LOC-18.64 Q3; the model's `accUser` is a ghost).
`state` is `pending`, `accepted`, `expired` or `revoked`; the only creation is `create` (pending, `expires_at` set by the
Hook). A seed flow's `send` mints the token (32 bytes of crypto/rand), keeps `token_hash = H(token)` and creates the
mail record whose Secret member holds the token until the mail handler delivers it (`deliver`). `revoke` and `expire`
leave `pending` and null the hash. `accept` is `POST /invitations/accept {token}`, public, judged only by identity's
`Confirms`: it finds the invitation `WHERE token_hash = H(token) AND state = 'pending' AND expires_at > now`, and then,
by the user of the invitation's address: none, a new verified user (`CreateIfAbsentOn`); live and unverified, the proof
(the user is marked verified, the password set before the proof is deleted, every token and key of the user is revoked:
Otp's clear, the pre-hijack rule); live and verified, nothing; disabled, refused and nothing written. It answers 204 and
never a session. Every refusal is the one answer `401`. The seed flow's `expire` is bookkeeping: `accept` itself refuses at
`now >= expires_at`.

Model. The user table, the credentials and the challenges are Otp's store (`Otp.S`, its `User`, `proves`, `revokeAll`,
`dropOpen`, `userByEmail`): the proof of the mailbox is Otp's (`accept_is_proof_clear`: an unverified user's accept is
Otp's `onWin` of a verify minus the session it issues; `accept_ends_credentials`: Tokens' `reset_revokes_all`). Around
it: the invitations, the mail records `(invitation id, Secret member)` (`none` after the delivery), the disabled
users, the grants (`roles`, which no step writes: an invitation carries no role), and a GHOST `accLog`, the id of each
invitation every time an accept commits (it is written by `commit` only and read by no step). `H` is the stored form of a
token (any function). A request is one operation; the engine's draws are in it (`send` carries the token, `accept`
the new user's id). An answer is a status, the cut records (the hash is cut: `cut`; a Digest, not `Secret()`, so it is
not sealed and SQL looks it up), and `leak`, the values the
answer shows besides (`[]` in the design). What the mail handler receives is `handed`, not an answer.

Laws.
* `invite_once` (`run_good`): the ghost `accLog` has no repeat after any run: an invitation is accepted at most once
  (`log_only_on_204`: the log grows only by a request answered 204). Witness `once_witness`. Control
  `no_state_no_null_accepts_twice` (the state check and the hash null are each a guard; without both the token works
  twice).
* `invite_final` (`final_stays`, `final_no_hash`): a record that is not `pending` stays in the table unchanged after any
  run, and every such record has no hash (the hash is nulled by every move out of `pending`). Witness `final_witness`
  (revoked, then refused). Controls `revoked_becomes_accepted` (the same switches as below, a revoked record becomes
  `accepted`: it breaks `final_stays`), `kept_hash_after_revoke`.
* `accept_needs_live_token`, `late_accept_refused`: an accept answered 204 found an invitation with this token's
  hash, `pending`, and `now < expires_at`; one at or after `expires_at` is refused and writes nothing, whatever the
  flow did (`expiry_witness`: the invitation is still `pending`). Control `flow_only_expiry_breaks`.
* `invite_answer_independent` (`step_ag`, `answer_independent_run`): on two stores that agree on the
  invitations and on the mail, with no disabled user, every request answers the same whatever the user table, the
  credentials and the challenges hold: a known verified address, a known unverified one and an unknown one are one answer.
  No answer shows a user id: the invitation has none (`Pub` has no such member), so the inviter's view of an accepted
  invitation cannot tell a new user from an old one through it. `accept_refusal_uniform`: every refusal is the one `401` and writes nothing.
  Disabled user, decided by the lead (2026-12-12): kept AT ACCEPT, because the accepter has proven the mailbox, so a 401
  for a disabled account leaks nothing to the inviter (`disabled_answer_differs`: a valid token for a disabled user's
  address answers 401, a new address 204). AT CREATE the answer is the same for every address (`known_address_leaks`:
  the inviter's create must not tell a user, a disabled user or no user apart). Controls
  `non_uniform_leaks`, `disabled_answer_differs`, `known_address_leaks`.
* `invite_token_handler_only` (`token_ni`, `token_ni_K0`): two runs whose requests differ only in the drawn tokens, no presented
  token being a drawn one, give the same answers at every step; only `handed` (the mail handler's delivery) differs
  (`handler_witness`). This is the shape of `SecretDigest.digest_once`, a different mechanism from 18.5's `persons` rule:
  there the value is one the engine draws and answers to the person who asked; here the value is drawn inside the
  `send` Hook, answered to nobody, and leaves only into the mail record's Secret member, read by the mail handler's
  delivery. No principal of any kind is answered it, so there is no `persons` gate to extend (SecretDigest answers a
  handler's principal `pending`, no value, `other_kinds_pending`: a handler never holds a digest key). Controls
  `echo_send_leaks`, `uncut_hash_leaks`; `presented_draw_distinguishes` (the freshness hypothesis is needed); `deliver_wipes`.
* `accept_creates_verified`, `accept_new_address`, `accept_no_role` (every step), `accept_emails_unique`
  (`CreateIfAbsent`: the table keeps one user per address); control `create_not_absent_breaks`.

What the Go and PostgreSQL must do (the Go test list):
- [ ] the clear token is made in the `send` Hook only (32 bytes of crypto/rand, per attempt, in the retry loop), its
  hash is hex SHA-256 under a plain index in `token_hash`, which is a Digest, not `Secret()` (lead ruling 2026-12-16: a
  sealed column cannot be looked up; `invitation.go` declares it `.Secret()` today: it becomes a Digest), and it is written to the mail record's Secret member and nowhere else: no
  text column, no `flow_runs.input`, no `flow_steps`, no `z0_outbox`, no log, no error text holds it; the Secret member is
  wiped at delivery (`token_ni`; the model's `mail` is that member). The inviter and every API reader (get, list, expand,
  aggregate, events, hypermedia, ETag) see no hash and no token (`cut`).
- [ ] only the mail handler reads the Secret member (the model has no read of a mail record: this rests on the mail record's
  read rows and on Secret.lean's `outputs_independent_of_secrets`): the mail record's read rows give it to the handler's principal
  only, and 18.5's `persons` rule is untouched (an invitation has no Digest field answered to a person).
- [ ] `accept` is ONE `z0.Do`, SERIALIZABLE, with the lookup `token_hash = $1 AND state = 'pending' AND expires_at > $at AND
  deleted_at IS NULL`, `$at` being `Request.At` (`accept_needs_live_token`, `late_accept_refused`); the loser of two accepts,
  or of an accept and a revoke, retries and finds no `pending` row (`invite_once`).
- [ ] a create of an invitation answers the same status, body and statements for an address with a live user, a disabled
  user, and no user (deferred.md:641); no unique key on `email` that a pending invitation could hit differently
  (`step_ag`, `known_address_leaks`).
- [ ] `users.email_key` is unique: two concurrent accepts of two invitations to one new address make ONE user (23505, one
  retry, the retry finds the verified user and does nothing, both 204); the same for an accept racing a sign-up of that
  address (`accept_emails_unique` is serial; the two transactions touch different invitation rows, so only the key
  serialises them).
- [ ] the invitation has no `user_id` member: a create or patch body naming it is refused, and no answer of the
  invitation carries the accepting user's id.
- [ ] a patch or replace naming `state`, `token_hash`, `sent_at` or `expires_at` is a 400; a delete of a pending invitation
  is not a revoke (the lookup skips `deleted_at`, a restore would make the token live again until `expires_at`):
  docs/identity.md says revoke, not delete, cancels an invitation. Both guards, the state check and the hash null,
  are wanted although either alone keeps `invite_once`.
- [ ] the same statements, the same status, the same body for an unknown, a used, a revoked, an expired and a malformed
  token (`accept_refusal_uniform`), and for a new, a known verified and a known unverified address
  (`step_ag`); the client-address throttle runs before the lookup; the hash of the body is taken before it.
- [ ] a disabled user's address: 401 and nothing written (decision: the design's; the answer differs from a new address,
  `disabled_answer_differs`, and only the holder of the mailbox sees it).
- [ ] `accept` moves the invitation, nulls `token_hash`, and writes no grant (`accept_no_role`); it answers
  204 and issues no session; a new person sets a password by the reset path.
- [ ] a known unverified user: the password set before the proof is deleted and every token and key of the user ends
  (`accept_is_proof_clear`, `accept_ends_credentials`); `accept` is in identity's `Only` and `Confirms` (18.48): core's
  `/invitations/{id}/accept` is 403 whatever the rows; the instance of `ConfirmFact.only_effect_kept` is the 18.48 test.
- [ ] `send` is judged by the seed flow's id only and refuses a record that is not `pending` (`send` on another record
  has no row: the model lets a second `send` replace the hash; the Go refuses it with `sent_at` set); `revoke` and `expire`
  null the hash; `create` refuses an id taken (a uuid never is) and sets `expires_at = At + identity.invite.ttl`.
- [ ] the user ids, the invitation ids and the tokens are random (uuid v4, 256 bits): a presented token never equals a
  drawn one (the hypothesis of `token_ni`).

Not modelled: the throttle (Throttle.lean); the seed flow's own run and its wait (FlowWait.lean); the mail's delivery
guarantees and the resend (a new invitation: a new record, a new token); `email_key` folding; SHA-256; timing beyond
the answer; the SERIALIZABLE retry (the run is the serial order of committed requests); the instance of ConfirmFact
(18.48's law, `only_effect_kept` and `rows_judge_the_rest`, applies to the move `accept`, which is the engine's).
-/

namespace Z0laws.Invite

abbrev Email := Otp.Email

inductive Life
  | pending | accepted | expired | revoked
  deriving DecidableEq

/-- The record: `token_hash` is `hash`. -/
structure Inv where
  id : Nat
  email : Email
  life : Life
  exp : Nat
  sent : Bool
  hash : Option Nat
  deriving DecidableEq

/-- What an answer shows of a record: the hash is cut, as a Digest (unless a control uncuts it); no user id (the invitation has none). -/
structure Pub where
  id : Nat
  email : Email
  life : Life
  exp : Nat
  sent : Bool
  hash : Option Nat
  deriving DecidableEq

structure Ans where
  status : Nat
  rows : List Pub
  leak : List Nat
  deriving DecidableEq

structure S where
  o : Otp.S
  invs : List Inv
  /-- The mail records: the invitation's id and the Secret member (the token, `none` after the delivery). -/
  mail : List (Nat × Option Nat)
  dis : List Tokens.Uuid
  roles : List (Nat × Nat)
  accLog : List Nat
  /-- Ghost: the user each accept created or found, (invitation id, user id); no column, never in an answer. -/
  accUser : List (Nat × Tokens.Uuid)

/-- The engine; every switch but `k` and `H` is turned off by a control. -/
structure Ik where
  k : Otp.Cfg
  H : Nat → Nat
  stateCheck : Bool := true
  timeCheck : Bool := true
  nullHash : Bool := true
  cutHash : Bool := true
  echoSend : Bool := false
  uniform : Bool := true
  absent : Bool := true
  /-- A control: the create answers 409 for an address that has a user (an enumeration oracle for the inviter). -/
  knownAddr : Bool := false

inductive Req
  | create (id : Nat) (e : Email) (t ttl : Nat)
  | send (id v : Nat)
  | revoke (id : Nat)
  | expire (id : Nat)
  | accept (p t : Nat) (u : Tokens.Uuid)
  | get (id : Nat)
  | list
  | deliver (id : Nat)
  deriving DecidableEq

def cut (K : Ik) (s : S) (j : Inv) : Pub :=
  ⟨j.id, j.email, j.life, j.exp, j.sent, if K.cutHash then none else j.hash⟩

/-- A pending record of this id. -/
def isP (id : Nat) (j : Inv) : Bool := decide (j.id = id ∧ j.life = .pending)

def upd (P : Inv → Bool) (F : Inv → Inv) (l : List Inv) : List Inv := l.map fun j => if P j then F j else j

/-- The accept's proof of the mailbox for a known unverified user: Otp's clear of a verify, without the session. -/
def proofClear (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (u : Tokens.Uuid) (e : Email) : Otp.S :=
  let s3 := Otp.setUser (Otp.revokeAll k s t u) u fun x => { Otp.proves Tokens.Purpose.verify e x with pw := none }
  { s3 with chals := Otp.dropOpen k u s3.chals }

def hit (K : Ik) (p t : Nat) (j : Inv) : Bool :=
  decide (j.hash = some (K.H p)) && (!K.stateCheck || decide (j.life = .pending)) && (!K.timeCheck || decide (t < j.exp))

def badAns (K : Ik) (s : S) (p t : Nat) : Ans :=
  if !K.uniform && s.invs.any (fun j => decide (j.hash = some (K.H p) ∧ j.exp ≤ t)) then ⟨410, [], []⟩
  else ⟨401, [], []⟩

def commit (K : Ik) (s : S) (p t : Nat) (i : Inv) (o : Otp.S) (uid : Tokens.Uuid) : S × Ans :=
  let invs' := upd (fun j => hit K p t j && decide (j.id = i.id))
    (fun j => { j with life := .accepted, hash := if K.nullHash then none else j.hash }) s.invs
  ({ s with o := o, accLog := i.id :: s.accLog, invs := invs', accUser := (i.id, uid) :: s.accUser }, ⟨204, [], []⟩)

def accept (K : Ik) (s : S) (p t : Nat) (u : Tokens.Uuid) : S × Ans :=
  match s.invs.find? (hit K p t) with
  | none => (s, badAns K s p t)
  | some i =>
    match (if K.absent then Otp.userByEmail s.o i.email else none) with
    | none => commit K s p t i { s.o with users := s.o.users ++ [⟨u, i.email, true, none⟩] } u
    | some x =>
      if decide (x.id ∈ s.dis) then (s, badAns K s p t)
      else if x.verified then commit K s p t i s.o x.id
      else commit K s p t i (proofClear K.k s.o t x.id i.email) x.id

/-- What the accept does to the user table, as a value: `none` is a refusal (a disabled user). -/
def userStep (K : Ik) (s : S) (t : Nat) (i : Inv) (u : Tokens.Uuid) : Option (Otp.S × Tokens.Uuid) :=
  match (if K.absent then Otp.userByEmail s.o i.email else none) with
  | none => some ({ s.o with users := s.o.users ++ [⟨u, i.email, true, none⟩] }, u)
  | some x =>
    if decide (x.id ∈ s.dis) then none
    else if x.verified then some (s.o, x.id)
    else some (proofClear K.k s.o t x.id i.email, x.id)

theorem accept_eq {K : Ik} {s : S} {p t : Nat} {u : Tokens.Uuid} {i : Inv} (hf : s.invs.find? (hit K p t) = some i) :
    accept K s p t u = match userStep K s t i u with
      | none => (s, badAns K s p t)
      | some (o, uid) => commit K s p t i o uid := by
  unfold accept userStep
  rw [hf]
  dsimp only
  split
  · rfl
  · split_ifs <;> rfl

def send (K : Ik) (s : S) (id v : Nat) : S × Ans :=
  match s.invs.find? (isP id) with
  | some _ => ({ s with invs := upd (isP id) (fun j => { j with hash := some (K.H v), sent := true }) s.invs,
                        mail := s.mail ++ [(id, some v)] }, ⟨200, [], if K.echoSend then [v] else []⟩)
  | none => (s, ⟨409, [], []⟩)

def move (K : Ik) (s : S) (id : Nat) (dst : Life) : S × Ans :=
  match s.invs.find? (isP id) with
  | some _ =>
    let F : Inv → Inv := fun j => { j with life := dst, hash := if K.nullHash then none else j.hash }
    ({ s with invs := upd (isP id) F s.invs }, ⟨200, [], []⟩)
  | none => (s, ⟨409, [], []⟩)

/-- The mail handler's delivery: it receives the Secret member, which is then wiped. -/
def deliver (s : S) (id : Nat) : S × Ans :=
  match s.mail.find? (fun m => decide (m.1 = id) && m.2.isSome) with
  | some _ => ({ s with mail := s.mail.map fun m => if m.1 = id then (m.1, none) else m }, ⟨200, [], []⟩)
  | none => (s, ⟨404, [], []⟩)

def handed (s : S) : Req → Option Nat
  | .deliver id => (s.mail.find? (fun m => decide (m.1 = id) && m.2.isSome)).bind (·.2)
  | _ => none

def step (K : Ik) (s : S) : Req → S × Ans
  | .create id e t ttl =>
    if s.invs.any (fun j => decide (j.id = id)) || (K.knownAddr && (Otp.userByEmail s.o e).isSome) then
      (s, ⟨409, [], []⟩)
    else ({ s with invs := s.invs ++ [⟨id, e, .pending, t + ttl, false, none⟩] }, ⟨201, [], []⟩)
  | .send id v => send K s id v
  | .revoke id => move K s id .revoked
  | .expire id => move K s id .expired
  | .accept p t u => accept K s p t u
  | .get id =>
    match s.invs.find? (fun j => decide (j.id = id)) with
    | some j => (s, ⟨200, [cut K s j], []⟩)
    | none => (s, ⟨404, [], []⟩)
  | .list => (s, ⟨200, s.invs.map (cut K s), []⟩)
  | .deliver id => deliver s id

def run (K : Ik) : S → List Req → S
  | s, [] => s
  | s, r :: es => run K (step K s r).1 es

def outs (K : Ik) : S → List Req → List Ans
  | _, [] => []
  | s, r :: es => (step K s r).2 :: outs K (step K s r).1 es

def hands (K : Ik) : S → List Req → List (Option Nat)
  | _, [] => []
  | s, r :: es => handed s r :: hands K (step K s r).1 es

/-! ## The table: the three laws about the state -/

theorem mem_upd {P : Inv → Bool} {F : Inv → Inv} {l : List Inv} {x : Inv} :
    x ∈ upd P F l ↔ ∃ j ∈ l, x = if P j then F j else j := by
  unfold upd
  simp only [List.mem_map]
  constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, h.symm⟩

theorem mem_upd_of_not {P : Inv → Bool} {F : Inv → Inv} {l : List Inv} {j : Inv} (hj : j ∈ l) (hp : P j = false) :
    j ∈ upd P F l :=
  mem_upd.2 ⟨j, hj, by simp [hp]⟩

theorem ids_upd {P : Inv → Bool} {F : Inv → Inv} {l : List Inv} (hid : ∀ x, (F x).id = x.id) :
    (upd P F l).map (·.id) = l.map (·.id) := by
  simp only [upd, List.map_map]
  congr 1
  funext j
  by_cases h : P j = true <;> simp [h, hid]

/-- The invariant of every reachable store. -/
structure Good (s : S) : Prop where
  ids : (s.invs.map (·.id)).Nodup
  nodup : s.accLog.Nodup
  logged : ∀ a ∈ s.accLog, (∃ j ∈ s.invs, j.id = a) ∧ ∀ j ∈ s.invs, j.id = a → j.life ≠ .pending
  nohash : ∀ j ∈ s.invs, j.life ≠ .pending → j.hash = none

/-- The invitations of a step: unchanged; one created; a pending record updated; the accepted record updated and
logged. -/
def Shape (s s' : S) : Prop :=
  (s'.invs = s.invs ∧ s'.accLog = s.accLog) ∨
  (∃ n : Inv, s'.invs = s.invs ++ [n] ∧ s'.accLog = s.accLog ∧ (∀ j ∈ s.invs, j.id ≠ n.id) ∧ n.life = .pending) ∨
  (∃ (P : Inv → Bool) (F : Inv → Inv), s'.invs = upd P F s.invs ∧ s'.accLog = s.accLog ∧
    (∀ x, P x = true → x.life = .pending) ∧ (∀ x, (F x).id = x.id) ∧
    (∀ x, P x = true → (F x).life ≠ .pending → (F x).hash = none)) ∨
  (∃ (i : Inv) (P : Inv → Bool) (F : Inv → Inv), i ∈ s.invs ∧ P i = true ∧ s'.invs = upd P F s.invs ∧
    s'.accLog = i.id :: s.accLog ∧ (∀ x, P x = true → x.life = .pending) ∧ (∀ x, P x = true → x.id = i.id) ∧
    (∀ x, (F x).id = x.id) ∧ (∀ x, (F x).life ≠ .pending ∧ (F x).hash = none))

theorem hit_pending {K : Ik} (hs : K.stateCheck = true) {p t : Nat} {j : Inv} (h : hit K p t j = true) :
    j.life = .pending := by
  unfold hit at h
  simp [hs] at h
  tauto

theorem commit_shape {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) {s : S} {p t : Nat} {i : Inv}
    (hi : i ∈ s.invs) (hh : hit K p t i = true) (o : Otp.S) (uid : Tokens.Uuid) :
    Shape s (commit K s p t i o uid).1 := by
  refine Or.inr (Or.inr (Or.inr ⟨i, fun j => hit K p t j && decide (j.id = i.id),
    fun j => { j with life := .accepted, hash := if K.nullHash then none else j.hash },
    hi, by simp [hh], rfl, rfl, ?_, ?_, fun x => rfl, fun x => by simp [hn]⟩))
  · intro x hx
    simp only [Bool.and_eq_true] at hx
    exact hit_pending hs hx.1
  · intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.2

theorem step_shape {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) (s : S) (r : Req) :
    Shape s (step K s r).1 := by
  cases r with
  | create id e t ttl =>
    unfold Shape
    simp only [step]
    split_ifs with h
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨_, rfl, rfl, ?_, rfl⟩)
      intro j hj hjid
      apply h
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨j, hj, hjid⟩
  | send id v =>
    simp only [step, send]
    rcases h : s.invs.find? (isP id) with _ | j <;> simp only [h]
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inl ⟨isP id, _, rfl, rfl, ?_, fun x => rfl, ?_⟩))
      · intro x hx; simp [isP] at hx; exact hx.2
      · intro x hx hl; simp [isP] at hx; exact absurd hx.2 hl
  | revoke id =>
    simp only [step, move]
    rcases h : s.invs.find? (isP id) with _ | j <;> simp only [h]
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inl ⟨isP id, _, rfl, rfl, ?_, fun x => rfl, ?_⟩))
      · intro x hx; simp [isP] at hx; exact hx.2
      · intro x _ _; simp [hn]
  | expire id =>
    simp only [step, move]
    rcases h : s.invs.find? (isP id) with _ | j <;> simp only [h]
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inl ⟨isP id, _, rfl, rfl, ?_, fun x => rfl, ?_⟩))
      · intro x hx; simp [isP] at hx; exact hx.2
      · intro x _ _; simp [hn]
  | accept p t u =>
    simp only [step, accept]
    rcases hh : s.invs.find? (hit K p t) with _ | i
    · exact Or.inl ⟨rfl, rfl⟩
    · have hi := List.mem_of_find?_eq_some hh
      have hhit := List.find?_some hh
      simp only []
      split
      · exact commit_shape hs hn hi hhit _ _
      · split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact commit_shape hs hn hi hhit _ _
        · exact commit_shape hs hn hi hhit _ _
  | get id =>
    unfold Shape
    simp only [step]
    split <;> exact Or.inl ⟨rfl, rfl⟩
  | list => exact Or.inl ⟨rfl, rfl⟩
  | deliver id =>
    unfold Shape
    simp only [step, deliver]
    split <;> exact Or.inl ⟨rfl, rfl⟩

theorem good_upd {s s' : S} (hg : Good s) {P : Inv → Bool} {F : Inv → Inv} (hi : s'.invs = upd P F s.invs)
    (ha : s'.accLog = s.accLog) (hP : ∀ x, P x = true → x.life = .pending) (hid : ∀ x, (F x).id = x.id)
    (hl : ∀ x, P x = true → (F x).life ≠ .pending → (F x).hash = none) : Good s' := by
  refine ⟨?_, by rw [ha]; exact hg.nodup, ?_, ?_⟩
  · rw [hi, ids_upd hid]; exact hg.ids
  · intro a ha'
    rw [ha] at ha'
    obtain ⟨⟨j, hj, hja⟩, hall⟩ := hg.logged a ha'
    refine ⟨⟨if P j then F j else j, by rw [hi]; exact mem_upd.2 ⟨j, hj, rfl⟩, ?_⟩, ?_⟩
    · by_cases h : P j = true <;> simp [h, hid, hja]
    · intro x hx hxa
      rw [hi] at hx
      obtain ⟨j', hj', rfl⟩ := mem_upd.1 hx
      by_cases h : P j' = true
      · simp [h, hid] at hxa
        exact absurd (hP j' h) (hall j' hj' hxa)
      · simp only [h] at hxa ⊢
        exact hall j' hj' hxa
  · intro x hx hn
    rw [hi] at hx
    obtain ⟨j, hj, rfl⟩ := mem_upd.1 hx
    by_cases h : P j = true
    · simp only [h, ite_true] at hn ⊢
      exact hl j h hn
    · simp only [h] at hn ⊢
      exact hg.nohash j hj hn

theorem step_good {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) {s : S} (hg : Good s) (r : Req) :
    Good (step K s r).1 := by
  rcases step_shape hs hn s r with ⟨h1, h2⟩ | ⟨n, h1, h2, h3, h4⟩ | ⟨P, F, h1, h2, h3, h4, h5⟩ |
      ⟨i, P, F, hi, hPi, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨by rw [h1]; exact hg.ids, by rw [h2]; exact hg.nodup,
      by rw [h1, h2]; exact hg.logged, by rw [h1]; exact hg.nohash⟩
  · refine ⟨?_, by rw [h2]; exact hg.nodup, ?_, ?_⟩
    · rw [h1, List.map_append, List.nodup_append]
      refine ⟨hg.ids, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      exact h3 j hj
    · intro a ha
      rw [h2] at ha
      obtain ⟨⟨j, hj, hja⟩, hall⟩ := hg.logged a ha
      refine ⟨⟨j, by rw [h1]; exact List.mem_append_left _ hj, hja⟩, ?_⟩
      intro x hx hxa
      rw [h1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hall x hx hxa
      · simp at hx
        subst hx
        exact absurd hxa (fun e => h3 j hj (by rw [hja, ← e]))
    · intro x hx hl
      rw [h1] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg.nohash x hx hl
      · simp at hx; subst hx; exact absurd h4 hl
  · exact good_upd hg h1 h2 h3 h4 h5
  · have hnot : i.id ∉ s.accLog := fun hm => (hg.logged _ hm).2 i hi rfl (h3 i hPi)
    have g0 := good_upd (s := s) (s' := { s with invs := (step K s r).1.invs }) hg (P := P) (F := F) h1 rfl h3 h5
      (fun x _ _ => (h6 x).2)
    refine ⟨g0.ids, by rw [h2]; exact List.nodup_cons.2 ⟨hnot, hg.nodup⟩, ?_, g0.nohash⟩
    intro a ha
    rw [h2] at ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · refine ⟨⟨if P i then F i else i, by rw [h1]; exact mem_upd.2 ⟨i, hi, rfl⟩, by simp [hPi, h5]⟩, ?_⟩
      intro x hx hxa
      rw [h1] at hx
      obtain ⟨j, hj, rfl⟩ := mem_upd.1 hx
      by_cases h : P j = true
      · simp only [h, ite_true]; exact (h6 j).1
      · simp only [h] at hxa ⊢
        have := List.inj_on_of_nodup_map hg.ids hj hi hxa
        subst this
        exact absurd hPi h
    · exact g0.logged a ha'

theorem run_good {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) :
    ∀ (s : S), Good s → ∀ es : List Req, Good (run K s es)
  | _, hg, [] => hg
  | s, hg, r :: es => run_good hs hn _ (step_good hs hn hg r) es

/-! ## invite_once, invite_final -/

theorem step_final {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) (s : S) (r : Req) {j : Inv}
    (hj : j ∈ s.invs) (hl : j.life ≠ .pending) : j ∈ (step K s r).1.invs := by
  rcases step_shape hs hn s r with ⟨h1, _⟩ | ⟨n, h1, _⟩ | ⟨P, F, h1, _, h3, _⟩ | ⟨i, P, F, _, _, h1, _, h3, _⟩
  · rw [h1]; exact hj
  · rw [h1]; exact List.mem_append_left _ hj
  · rw [h1]; exact mem_upd_of_not hj (by cases h : P j; rfl; exact absurd (h3 j h) hl)
  · rw [h1]; exact mem_upd_of_not hj (by cases h : P j; rfl; exact absurd (h3 j h) hl)

/-- `invite_final`: a record that is not `pending` (accepted, expired or revoked) stays in the table, unchanged, after
any run. -/
theorem final_stays {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) :
    ∀ (s : S) (es : List Req), ∀ j ∈ s.invs, j.life ≠ .pending → j ∈ (run K s es).invs
  | _, [], j, hj, _ => hj
  | s, r :: es, j, hj, hl => final_stays hs hn _ es j (step_final hs hn s r hj hl) hl

/-- `invite_final`, the hash: every record that is not `pending` has no hash, after any run from a good store. -/
theorem final_no_hash {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) {s : S} (hg : Good s)
    (es : List Req) : ∀ j ∈ (run K s es).invs, j.life ≠ .pending → j.hash = none :=
  fun j hj hl => (run_good hs hn s hg es).nohash j hj hl

/-- `invite_once`: the ghost log of the accepts that committed has no repeat after any run: an invitation is accepted at
most once. -/
theorem invite_once {K : Ik} (hs : K.stateCheck = true) (hn : K.nullHash = true) {s : S} (hg : Good s)
    (es : List Req) : (run K s es).accLog.Nodup :=
  (run_good hs hn s hg es).nodup

theorem accept_log (K : Ik) (s : S) (p t : Nat) (u : Tokens.Uuid) :
    (accept K s p t u).1.accLog = s.accLog ∨ (accept K s p t u).2.status = 204 := by
  unfold accept
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The log grows only by a request answered 204. -/
theorem log_only_on_204 (K : Ik) (s : S) (r : Req) (h : (step K s r).1.accLog ≠ s.accLog) :
    (step K s r).2.status = 204 := by
  cases r with
  | accept p t u => exact (accept_log K s p t u).resolve_left h
  | _ => exfalso; apply h; first | rfl | (simp only [step, send, move, deliver]; repeat' split) <;> rfl

/-! ## the guards of accept: the token, the state, the time, the one answer -/

theorem accept_needs_live_token {K : Ik} (hs : K.stateCheck = true) (ht : K.timeCheck = true) {s : S}
    {p t : Nat} {u : Tokens.Uuid} (h : (step K s (.accept p t u)).2.status = 204) :
    ∃ i ∈ s.invs, i.hash = some (K.H p) ∧ i.life = .pending ∧ t < i.exp := by
  rcases hh : s.invs.find? (hit K p t) with _ | i
  · simp only [step, accept, hh, badAns] at h
    split_ifs at h <;> simp at h
  · have hi := List.mem_of_find?_eq_some hh
    have hhit := List.find?_some hh
    refine ⟨i, hi, ?_⟩
    unfold hit at hhit
    simp [hs, ht] at hhit
    exact ⟨by tauto, by tauto, by tauto⟩

/-- At or after `expires_at` an accept is refused and writes nothing, whatever the flow did (`expire` run or not: the
hypothesis does not read the state). -/
theorem late_accept_refused {K : Ik} (hu : K.uniform = true) (ht : K.timeCheck = true) {s : S} {p t : Nat}
    {u : Tokens.Uuid} (h : ∀ j ∈ s.invs, j.hash = some (K.H p) → j.exp ≤ t) :
    step K s (.accept p t u) = (s, ⟨401, [], []⟩) := by
  have hn : s.invs.find? (hit K p t) = none := by
    rw [List.find?_eq_none]
    intro j hj hjh
    unfold hit at hjh
    simp [ht] at hjh
    have h1 : j.hash = some (K.H p) := by tauto
    have h2 : t < j.exp := by tauto
    have := h j hj h1
    omega
  simp [step, accept, hn, badAns, hu]

/-- Every accept that is not answered 204 is the one 401 and writes nothing (an unknown, used, revoked, expired,
malformed token, a disabled user). -/
theorem accept_refusal_uniform {K : Ik} (hu : K.uniform = true) (s : S) (p t : Nat) (u : Tokens.Uuid) :
    step K s (.accept p t u) = (s, ⟨401, [], []⟩) ∨ (step K s (.accept p t u)).2 = ⟨204, [], []⟩ := by
  show (accept K s p t u = (s, ⟨401, [], []⟩)) ∨ (accept K s p t u).2 = ⟨204, [], []⟩
  unfold accept
  split
  · left; simp [badAns, hu]
  · split
    · right; rfl
    · split_ifs
      · left; simp [badAns, hu]
      · right; rfl
      · right; rfl

/-! ## the user of the accept: verified, no role, one per address, the proof is Otp's -/

/-- Structural: no step of the model writes `roles`, so this holds of any engine; the Go test "writes no grant" is the check. -/
theorem accept_no_role (K : Ik) (s : S) (r : Req) : (step K s r).1.roles = s.roles := by
  cases r with
  | accept p t u =>
    show (accept K s p t u).1.roles = s.roles
    unfold accept
    split
    · rfl
    · split
      · rfl
      · split_ifs <;> rfl
  | _ => first | rfl | (simp only [step, send, move, deliver]; repeat' split) <;> rfl

theorem commit_acc {K : Ik} {s : S} {p t : Nat} {i : Inv} {o : Otp.S} {uid : Tokens.Uuid} (hi : i ∈ s.invs)
    (hh : hit K p t i = true) :
    ∃ j ∈ (commit K s p t i o uid).1.invs, j.id = i.id ∧ j.life = .accepted ∧
      (i.id, uid) ∈ (commit K s p t i o uid).1.accUser := by
  refine ⟨if (hit K p t i && decide (i.id = i.id)) = true then
    { i with life := .accepted, hash := if K.nullHash then none else i.hash } else i,
    mem_upd.2 ⟨i, hi, rfl⟩, ?_⟩
  simp [hh, commit]

/-- `accept` creates a verified user: the accepted invitation names a user of its address, whose email is verified. -/
theorem accept_creates_verified {K : Ik} (hs : K.stateCheck = true) (ha : K.absent = true) {s : S} {p t : Nat}
    {u : Tokens.Uuid} (h : (step K s (.accept p t u)).2.status = 204) :
    ∃ i ∈ s.invs, i.hash = some (K.H p) ∧ ∃ x ∈ (step K s (.accept p t u)).1.o.users, x.email = i.email ∧
      x.verified = true ∧ ∃ j ∈ (step K s (.accept p t u)).1.invs, j.id = i.id ∧ j.life = .accepted ∧
        (i.id, x.id) ∈ (step K s (.accept p t u)).1.accUser := by
  rcases hh : s.invs.find? (hit K p t) with _ | i
  · simp only [step, accept, hh, badAns] at h
    split_ifs at h <;> simp at h
  · have hi := List.mem_of_find?_eq_some hh
    have hhit := List.find?_some hh
    have hbit : i.hash = some (K.H p) := by
      unfold hit at hhit; simp at hhit; tauto
    refine ⟨i, hi, hbit, ?_⟩
    revert h
    simp only [step, accept, hh, ha, ite_true]
    split
    · intro _
      exact ⟨⟨u, i.email, true, none⟩, by simp [commit], rfl, rfl, commit_acc hi hhit⟩
    · rename_i x hx
      have hxm : x ∈ s.o.users := List.mem_of_find?_eq_some hx
      have hxe : x.email = i.email := by
        have := List.find?_some (show s.o.users.find? (fun y => decide (y.email = i.email)) = some x from hx)
        simpa using this
      split_ifs with hd hv
      · intro h; simp only [badAns] at h; split_ifs at h <;> simp at h
      · intro _
        exact ⟨x, hxm, hxe, hv, commit_acc hi hhit⟩
      · intro _
        refine ⟨{ Otp.proves Tokens.Purpose.verify i.email x with pw := none }, ?_, ?_, ?_, commit_acc hi hhit⟩
        · simp only [commit, proofClear, Otp.setUser, Otp.revokeAll]
          exact List.mem_map.2 ⟨x, hxm, by simp⟩
        · simp [Otp.proves, hxe]
        · simp [Otp.proves]

/-- A new address: the accept appends one user, verified, with no password, to the table. -/
theorem accept_new_address {K : Ik} (hs : K.stateCheck = true) (ha : K.absent = true) {s : S} {p t : Nat}
    {u : Tokens.Uuid} {i : Inv} (hh : s.invs.find? (hit K p t) = some i)
    (hn : Otp.userByEmail s.o i.email = none) :
    (step K s (.accept p t u)).1.o.users = s.o.users ++ [⟨u, i.email, true, none⟩] := by
  simp [step, accept, hh, ha, hn, commit]

/-- One user per address: the accept keeps the addresses of the table distinct (CreateIfAbsent). -/
theorem accept_emails_unique {K : Ik} (ha : K.absent = true) {s : S} (hu : (s.o.users.map (·.email)).Nodup)
    (r : Req) : ((step K s r).1.o.users.map (·.email)).Nodup := by
  cases r with
  | accept p t u =>
    show ((accept K s p t u).1.o.users.map (·.email)).Nodup
    unfold accept
    split
    · exact hu
    · rename_i i _
      split
      · rename_i hn
        simp only [ha, ite_true] at hn
        simp only [commit, List.map_append, List.nodup_append]
        refine ⟨hu, by simp, ?_⟩
        intro a hmem b hb
        simp at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
        have := List.find?_eq_none.1 hn y hy
        simpa using this
      · split_ifs
        · exact hu
        · exact hu
        · simp only [commit, proofClear, Otp.setUser, Otp.revokeAll, List.map_map]
          convert hu using 2
          funext y
          simp only [Function.comp]
          split <;> simp [Otp.proves]
  | _ => first | exact hu | (simp only [step, send, move, deliver]; repeat' split) <;> exact hu

/-- The mailbox proof is Otp's: for a known unverified user, `accept` is Otp's `onWin` of a verify, minus the session. -/
theorem accept_is_proof_clear (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (u : Tokens.Uuid) (e : Email)
    (np : Otp.Pw) (ba br : Tokens.Token) (hu : (Otp.userOf s u).any (·.verified) = false)
    (hc : k.clearOthers = true) (hkv : k.keepVerify = false) :
    Otp.onWin k s t u Tokens.Purpose.verify e false np ba br = Otp.issue k (proofClear k s t u e) t u ba br := by
  have hcl : Otp.clears k s u Tokens.Purpose.verify false := by
    simp [Otp.clears, hu, hc, hkv]
  simp [Otp.onWin, proofClear, hcl]

/-- And its credentials end: after the accept of a known unverified user, no token or key of the user from before
verifies, after any later token events (Tokens' `reset_revokes_all`). -/
theorem accept_ends_credentials {K : Ik} (ha : K.absent = true) {s : S} {p t : Nat} {u : Tokens.Uuid} {i : Inv}
    {x : Otp.User} (hh : s.invs.find? (hit K p t) = some i) (hx : Otp.userByEmail s.o i.email = some x)
    (hv : x.verified = false) (hd : x.id ∉ s.dis) (hI : Tokens.Inv K.k.c K.k.H s.o.tok) :
    ∀ z ∈ s.o.tok.rows, z.actor = Tokens.userActor x.id → ∀ es tok, z.digest = K.k.H tok → ∀ t' a,
      Tokens.verify K.k.H (Tokens.run K.k.c K.k.H (step K s (.accept p t u)).1.o.tok es) t' tok a = none := by
  intro z hz hza es tok hzd t' a
  have : (step K s (.accept p t u)).1.o.tok = (Tokens.step K.k.c K.k.H s.o.tok t (.reset x.id)).1 := by
    simp [step, accept, hh, ha, hx, hv, hd, commit, proofClear, Otp.setUser, Otp.revokeAll]
  rw [this]
  exact Tokens.reset_revokes_all hI t x.id hz hza es tok hzd t' a

/-! ## invite_answer_independent -/

/-- Two stores that agree on the invitations, the mail and which invitations have a user (not on who), and have no
disabled user; the user table, the credentials and the challenges are free. -/
def Ag (s1 s2 : S) : Prop :=
  s1.invs = s2.invs ∧ s1.mail = s2.mail ∧ s1.dis = [] ∧ s2.dis = [] ∧ s1.accUser.map (·.1) = s2.accUser.map (·.1)

theorem accept_commits {K : Ik} {s : S} {p t : Nat} {u : Tokens.Uuid} {i : Inv} (hd : s.dis = [])
    (hf : s.invs.find? (hit K p t) = some i) : ∃ o uid, accept K s p t u = commit K s p t i o uid := by
  unfold accept
  rw [hf]
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · split_ifs with h1 h2
    · simp [hd] at h1
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem any_user {l1 l2 : List (Nat × Tokens.Uuid)} (h : l1.map (·.1) = l2.map (·.1)) (k : Nat) :
    l1.any (fun a => decide (a.1 = k)) = l2.any (fun a => decide (a.1 = k)) := by
  have e1 : ∀ l : List (Nat × Tokens.Uuid), l.any (fun a => decide (a.1 = k)) = (l.map (·.1)).any (fun x => decide (x = k)) := by
    intro l; rw [List.any_map]; rfl
  rw [e1 l1, e1 l2, h]

theorem accept_ag {K : Ik} {s1 s2 : S} (hg : Ag s1 s2) (p t : Nat) (u : Tokens.Uuid) :
    (accept K s1 p t u).2 = (accept K s2 p t u).2 ∧ Ag (accept K s1 p t u).1 (accept K s2 p t u).1 := by
  obtain ⟨hi, hm, hd1, hd2, hu⟩ := hg
  rcases hf : s1.invs.find? (hit K p t) with _ | i
  · have hf2 : s2.invs.find? (hit K p t) = none := hi ▸ hf
    have e1 : accept K s1 p t u = (s1, badAns K s1 p t) := by unfold accept; rw [hf]
    have e2 : accept K s2 p t u = (s2, badAns K s2 p t) := by unfold accept; rw [hf2]
    rw [e1, e2]
    exact ⟨by simp [badAns, hi], hi, hm, hd1, hd2, hu⟩
  · have hf2 : s2.invs.find? (hit K p t) = some i := hi ▸ hf
    obtain ⟨o1, u1, e1⟩ := accept_commits (u := u) hd1 hf
    obtain ⟨o2, u2, e2⟩ := accept_commits (u := u) hd2 hf2
    rw [e1, e2]
    refine ⟨rfl, ?_⟩
    simp only [Ag, commit, hi, hm, hd1, hd2, List.map_cons, hu, and_self]

/-- `invite_answer_independent`, one request: whatever the user table, the credentials and the challenges hold, every
request is answered the same (a known verified address, a known unverified one and an unknown one are one answer; no answer
shows a user id), and the stores still agree. At accept a disabled user is the
lead's decided carve-out (`disabled_answer_differs`); at create there is none (`knownAddr = false`). -/
theorem step_ag {K : Ik} (hk : K.knownAddr = false) {s1 s2 : S} (hg : Ag s1 s2) (r : Req) :
    (step K s1 r).2 = (step K s2 r).2 ∧ Ag (step K s1 r).1 (step K s2 r).1 := by
  obtain ⟨hi, hm, hd1, hd2, hu⟩ := hg
  have hcut : cut K s1 = cut K s2 := funext fun j => by simp only [cut, any_user hu]
  cases r with
  | accept p t u => exact accept_ag ⟨hi, hm, hd1, hd2, hu⟩ p t u
  | create id e t ttl =>
    simp only [step, hk, Bool.false_and, Bool.or_false, hi]
    split <;> simp [Ag, hi, hm, hd1, hd2, hu]
  | send id v =>
    simp only [step, send, hi, hm]
    split <;> simp [Ag, hi, hm, hd1, hd2, hu]
  | revoke id =>
    simp only [step, move, hi]
    split <;> simp [Ag, hi, hm, hd1, hd2, hu]
  | expire id =>
    simp only [step, move, hi]
    split <;> simp [Ag, hi, hm, hd1, hd2, hu]
  | get id =>
    simp only [step, hi]
    split <;> simp [Ag, hcut, hi, hm, hd1, hd2, hu]
  | list =>
    simp [step, Ag, hcut, hi, hm, hd1, hd2, hu]
  | deliver id =>
    simp only [step, deliver, hm]
    split <;> simp [Ag, hi, hm, hd1, hd2, hu]

theorem answer_independent_run {K : Ik} (hk : K.knownAddr = false) :
    ∀ (es : List Req) (s1 s2 : S), Ag s1 s2 → outs K s1 es = outs K s2 es
  | [], _, _, _ => rfl
  | r :: es, s1, s2, hg => by
    simp only [outs, (step_ag hk hg r).1]
    rw [answer_independent_run hk es _ _ (step_ag hk hg r).2]

/-! ## invite_token_handler_only: two runs that differ only in the drawn tokens answer the same -/

def drawn : Req → List Nat
  | .send _ v => [v]
  | _ => []

def presented : Req → List Nat
  | .accept p _ _ => [p]
  | _ => []

/-- A request with the engine's drawn token blanked. -/
def bareR : Req → Req
  | .send i _ => .send i 0
  | r => r

/-- Two records are twins: equal but for the hash, and the hashes are equal or both the hash of a drawn token of each run. -/
def TwI (K : Ik) (D1 D2 : List Nat) (a b : Inv) : Prop :=
  { a with hash := b.hash } = b ∧
    (a.hash = b.hash ∨ ∃ d1 ∈ D1, ∃ d2 ∈ D2, a.hash = some (K.H d1) ∧ b.hash = some (K.H d2))

structure Tw (K : Ik) (D1 D2 : List Nat) (s1 s2 : S) : Prop where
  o : s1.o = s2.o
  inv : List.Forall₂ (TwI K D1 D2) s1.invs s2.invs
  mail : List.Forall₂ (fun a b : Nat × Option Nat => a.1 = b.1 ∧ a.2.isSome = b.2.isSome) s1.mail s2.mail
  dis : s1.dis = s2.dis
  roles : s1.roles = s2.roles
  log : s1.accLog = s2.accLog
  usr : s1.accUser = s2.accUser

theorem twI_iff {K : Ik} {D1 D2 : List Nat} {a b : Inv} :
    TwI K D1 D2 a b ↔ (a.id = b.id ∧ a.email = b.email ∧ a.life = b.life ∧ a.exp = b.exp ∧ a.sent = b.sent) ∧
      (a.hash = b.hash ∨ ∃ d1 ∈ D1, ∃ d2 ∈ D2, a.hash = some (K.H d1) ∧ b.hash = some (K.H d2)) := by
  obtain ⟨ai, ae, al, ax, as, ah⟩ := a
  obtain ⟨bi, be, bl, bx, bs, bh⟩ := b
  simp [TwI, Inv.mk.injEq]

theorem twI_refl {K : Ik} {D1 D2 : List Nat} (a : Inv) : TwI K D1 D2 a a := ⟨rfl, Or.inl rfl⟩

theorem fa2_find {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool} (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      (l1.find? f = none ∧ l2.find? g = none) ∨ ∃ a b, l1.find? f = some a ∧ l2.find? g = some b ∧ R a b := by
  intro l1 l2 h
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a b l1 l2 hab _ ih =>
    by_cases hf : f a = true
    · right
      have hg : g b = true := by rw [← hfg a b hab]; exact hf
      exact ⟨a, b, by simp [List.find?_cons, hf], by simp [List.find?_cons, hg], hab⟩
    · have hf' : f a = false := by simpa using hf
      have hg : g b = false := by rw [← hfg a b hab]; exact hf'
      simpa [List.find?_cons, hf', hg] using ih

theorem fa2_any {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool} (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.any f = l2.any g := by
  intro l1 l2 h
  induction h with
  | nil => rfl
  | @cons a b l1 l2 hab _ ih => simp [List.any_cons, hfg a b hab, ih]

theorem fa2_upd {R : Inv → Inv → Prop} {P P' : Inv → Bool} {F F' : Inv → Inv}
    (hP : ∀ a b, R a b → P a = P' b) (hF : ∀ a b, R a b → P a = true → R (F a) (F' b)) :
    ∀ {l1 l2 : List Inv}, List.Forall₂ R l1 l2 → List.Forall₂ R (upd P F l1) (upd P' F' l2) := by
  intro l1 l2 h
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l1 l2 hab _ ih =>
    simp only [upd, List.map_cons] at ih ⊢
    refine List.Forall₂.cons ?_ ih
    by_cases hp : P a = true
    · have hp' : P' b = true := by rw [← hP a b hab]; exact hp
      simp only [hp, hp', if_true]
      exact hF a b hab hp
    · have hp' : P' b = false := by rw [← hP a b hab]; simpa using hp
      simp only [hp, hp', if_false, Bool.false_eq_true]
      exact hab

theorem fa2_map {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {g : α → γ} {g' : β → δ}
    (hg : ∀ a b, R a b → R' (g a) (g' b)) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → List.Forall₂ R' (l1.map g) (l2.map g') := by
  intro l1 l2 h
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l1 l2 hab _ ih => exact List.Forall₂.cons (hg a b hab) ih

theorem fa2_map_eq {α β γ : Type} {R : α → β → Prop} {g : α → γ} {g' : β → γ}
    (hg : ∀ a b, R a b → g a = g' b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.map g = l2.map g' := by
  intro l1 l2 h
  induction h with
  | nil => rfl
  | @cons a b l1 l2 hab _ ih => simp [hg a b hab, ih]

theorem hash_iff {K : Ik} (hH : Function.Injective K.H) {D1 D2 : List Nat} {a b : Inv} (h : TwI K D1 D2 a b)
    {p : Nat} (hf : ∀ d ∈ D1 ++ D2, p ≠ d) : a.hash = some (K.H p) ↔ b.hash = some (K.H p) := by
  rcases (twI_iff.1 h).2 with he | ⟨d1, hd1, d2, hd2, ha, hb⟩
  · rw [he]
  · constructor
    · intro h'
      rw [ha] at h'
      exact absurd (hH (Option.some.inj h')).symm (hf d1 (List.mem_append_left _ hd1))
    · intro h'
      rw [hb] at h'
      exact absurd (hH (Option.some.inj h')).symm (hf d2 (List.mem_append_right _ hd2))

theorem hit_tw {K : Ik} (hH : Function.Injective K.H) {D1 D2 : List Nat} {a b : Inv} (h : TwI K D1 D2 a b)
    {p : Nat} (t : Nat) (hf : ∀ d ∈ D1 ++ D2, p ≠ d) : hit K p t a = hit K p t b := by
  obtain ⟨⟨_, _, hl, hx, _⟩, _⟩ := twI_iff.1 h
  have := hash_iff hH h hf
  unfold hit
  simp only [hl, hx, this]

theorem accept_tw {K : Ik} (hH : Function.Injective K.H) (hn : K.nullHash = true) (hu : K.uniform = true)
    {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2) {p t : Nat} {u : Tokens.Uuid}
    (hf : ∀ d ∈ D1 ++ D2, p ≠ d) :
    (accept K s1 p t u).2 = (accept K s2 p t u).2 ∧ Tw K D1 D2 (accept K s1 p t u).1 (accept K s2 p t u).1 := by
  rcases fa2_find (R := TwI K D1 D2) (f := hit K p t) (g := hit K p t) (fun a b h => hit_tw hH h t hf) hw.inv with
    ⟨hf1, hf2⟩ | ⟨a, b, hfa, hfb, hab⟩
  · have e1 : accept K s1 p t u = (s1, badAns K s1 p t) := by unfold accept; rw [hf1]
    have e2 : accept K s2 p t u = (s2, badAns K s2 p t) := by unfold accept; rw [hf2]
    rw [e1, e2]
    exact ⟨by simp [badAns, hu], hw⟩
  · rw [accept_eq hfa, accept_eq hfb]
    obtain ⟨⟨hid, hem, _, _, _⟩, _⟩ := twI_iff.1 hab
    have e : userStep K s1 t a u = userStep K s2 t b u := by
      simp only [userStep, hw.o, hw.dis, hem]
    rw [e]
    cases userStep K s2 t b u with
    | none =>
      exact ⟨by simp [badAns, hu], hw⟩
    | some r =>
      obtain ⟨o, uid⟩ := r
      refine ⟨rfl, rfl, ?_, hw.mail, hw.dis, hw.roles, ?_, ?_⟩
      · show List.Forall₂ _ (upd _ _ s1.invs) (upd _ _ s2.invs)
        refine fa2_upd ?_ ?_ hw.inv
        · intro x y hxy
          obtain ⟨⟨hxi, _⟩, _⟩ := twI_iff.1 hxy
          simp [hit_tw hH hxy t hf, hxi, hid]
        · intro x y hxy _
          obtain ⟨⟨hxi, hxe, _, hxx, hxs⟩, _⟩ := twI_iff.1 hxy
          exact twI_iff.2 ⟨⟨hxi, hxe, rfl, hxx, hxs⟩, Or.inl (by simp [hn])⟩
      · show a.id :: s1.accLog = b.id :: s2.accLog
        rw [hid, hw.log]
      · show (a.id, uid) :: s1.accUser = (b.id, uid) :: s2.accUser
        rw [hid, hw.usr]

theorem twI_id {K : Ik} {D1 D2 : List Nat} {a b : Inv} (h : TwI K D1 D2 a b) : a.id = b.id := (twI_iff.1 h).1.1

theorem twI_isP {K : Ik} {D1 D2 : List Nat} {a b : Inv} (h : TwI K D1 D2 a b) (id : Nat) : isP id a = isP id b := by
  obtain ⟨⟨h1, _, h3, _⟩, _⟩ := twI_iff.1 h
  simp [isP, h1, h3]

theorem send_tw {K : Ik} (hecho : K.echoSend = false) {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2)
    (id v1 v2 : Nat) (hv1 : v1 ∈ D1) (hv2 : v2 ∈ D2) :
    (send K s1 id v1).2 = (send K s2 id v2).2 ∧ Tw K D1 D2 (send K s1 id v1).1 (send K s2 id v2).1 := by
  rcases fa2_find (R := TwI K D1 D2) (f := isP id) (g := isP id) (fun a b h => twI_isP h id) hw.inv with
    ⟨h1, h2⟩ | ⟨a, b, ha, hb, _⟩
  · simp only [send, h1, h2]; exact ⟨by first | trivial | rfl, hw⟩
  · simp only [send, ha, hb]
    refine ⟨by simp [hecho], hw.o, ?_, ?_, hw.dis, hw.roles, hw.log, hw.usr⟩
    · refine fa2_upd (R := TwI K D1 D2) (fun x y hxy => twI_isP hxy id) (fun x y hxy _ => ?_) hw.inv
      obtain ⟨⟨h1, h2, h3, h4, _⟩, _⟩ := twI_iff.1 hxy
      exact twI_iff.2 ⟨⟨h1, h2, h3, h4, rfl⟩, Or.inr ⟨v1, hv1, v2, hv2, rfl, rfl⟩⟩
    · exact List.rel_append hw.mail (List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil)

theorem move_tw {K : Ik} (hn : K.nullHash = true) {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2)
    (id : Nat) (dst : Life) :
    (move K s1 id dst).2 = (move K s2 id dst).2 ∧ Tw K D1 D2 (move K s1 id dst).1 (move K s2 id dst).1 := by
  rcases fa2_find (R := TwI K D1 D2) (f := isP id) (g := isP id) (fun a b h => twI_isP h id) hw.inv with
    ⟨h1, h2⟩ | ⟨a, b, ha, hb, _⟩
  · simp only [move, h1, h2]; exact ⟨by first | trivial | rfl, hw⟩
  · simp only [move, ha, hb]
    refine ⟨by first | trivial | rfl, hw.o, ?_, hw.mail, hw.dis, hw.roles, hw.log, hw.usr⟩
    refine fa2_upd (R := TwI K D1 D2) (fun x y hxy => twI_isP hxy id) (fun x y hxy _ => ?_) hw.inv
    obtain ⟨⟨h1, h2, _, h4, h5⟩, _⟩ := twI_iff.1 hxy
    exact twI_iff.2 ⟨⟨h1, h2, rfl, h4, h5⟩, Or.inl (by simp [hn])⟩

theorem get_tw {K : Ik} (hcut : K.cutHash = true) {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2) (id : Nat) :
    (step K s1 (.get id)).2 = (step K s2 (.get id)).2 ∧ Tw K D1 D2 (step K s1 (.get id)).1 (step K s2 (.get id)).1 := by
  rcases fa2_find (R := TwI K D1 D2) (f := fun j => decide (j.id = id)) (g := fun j => decide (j.id = id))
    (fun a b h => by simp [twI_id h]) hw.inv with ⟨h1, h2⟩ | ⟨a, b, ha, hb, hab⟩
  · simp only [step, h1, h2]; exact ⟨by first | trivial | rfl, hw⟩
  · simp only [step, ha, hb]
    refine ⟨?_, hw⟩
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := twI_iff.1 hab
    have : cut K s1 a = cut K s2 b := by simp [cut, hcut, h1, h2, h3, h4, h5, hw.usr]
    simp [this]

theorem list_tw {K : Ik} (hcut : K.cutHash = true) {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2) :
    (step K s1 .list).2 = (step K s2 .list).2 ∧ Tw K D1 D2 (step K s1 .list).1 (step K s2 .list).1 := by
  refine ⟨?_, hw⟩
  have : s1.invs.map (cut K s1) = s2.invs.map (cut K s2) := by
    refine fa2_map_eq (R := TwI K D1 D2) (fun a b hab => ?_) hw.inv
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := twI_iff.1 hab
    simp [cut, hcut, h1, h2, h3, h4, h5, hw.usr]
  simp only [step, this]

theorem deliver_tw {K : Ik} {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2) (id : Nat) :
    (deliver s1 id).2 = (deliver s2 id).2 ∧ Tw K D1 D2 (deliver s1 id).1 (deliver s2 id).1 := by
  rcases fa2_find (R := fun a b : Nat × Option Nat => a.1 = b.1 ∧ a.2.isSome = b.2.isSome)
    (f := fun m => decide (m.1 = id) && m.2.isSome) (g := fun m => decide (m.1 = id) && m.2.isSome)
    (fun a b h => by simp [h.1, h.2]) hw.mail with ⟨h1, h2⟩ | ⟨a, b, ha, hb, _⟩
  · simp only [deliver, h1, h2]; exact ⟨by first | trivial | rfl, hw⟩
  · simp only [deliver, ha, hb]
    refine ⟨by first | trivial | rfl, hw.o, hw.inv, ?_, hw.dis, hw.roles, hw.log, hw.usr⟩
    refine fa2_map (fun x y hxy => ?_) hw.mail
    obtain ⟨h1, h2⟩ := hxy
    by_cases hid : x.1 = id
    · have : y.1 = id := h1 ▸ hid
      simp [hid, this, h1]
    · have : y.1 ≠ id := h1 ▸ hid
      simp [hid, this, h1, h2]

theorem create_tw {K : Ik} {D1 D2 : List Nat} {s1 s2 : S} (hw : Tw K D1 D2 s1 s2) (id : Nat) (e : Email) (t ttl : Nat) :
    (step K s1 (.create id e t ttl)).2 = (step K s2 (.create id e t ttl)).2 ∧
      Tw K D1 D2 (step K s1 (.create id e t ttl)).1 (step K s2 (.create id e t ttl)).1 := by
  have hany : s1.invs.any (fun j => decide (j.id = id)) = s2.invs.any (fun j => decide (j.id = id)) :=
    fa2_any (R := TwI K D1 D2) (fun a b h => by simp [twI_id h]) hw.inv
  simp only [step, hany, hw.o]
  split_ifs
  · exact ⟨by first | trivial | rfl, hw⟩
  · exact ⟨by first | trivial | rfl, rfl, List.rel_append hw.inv (List.Forall₂.cons (twI_refl _) List.Forall₂.nil), hw.mail, hw.dis,
      hw.roles, hw.log, hw.usr⟩

/-- One step of two twin stores, on requests that differ only in the drawn tokens, no presented token being a drawn
one: the same answer, and the stores are still twins. -/
theorem step_tw {K : Ik} (hH : Function.Injective K.H) (hn : K.nullHash = true) (hu : K.uniform = true)
    (hcut : K.cutHash = true) (hecho : K.echoSend = false) {D1 D2 : List Nat} {s1 s2 : S}
    (hw : Tw K D1 D2 s1 s2) {r1 r2 : Req} (hb : bareR r1 = bareR r2) (hd1 : ∀ d ∈ drawn r1, d ∈ D1)
    (hd2 : ∀ d ∈ drawn r2, d ∈ D2) (hf : ∀ p ∈ presented r1 ++ presented r2, ∀ d ∈ D1 ++ D2, p ≠ d) :
    (step K s1 r1).2 = (step K s2 r2).2 ∧ Tw K D1 D2 (step K s1 r1).1 (step K s2 r2).1 := by
  cases r1 with
  | create id e t ttl =>
    cases r2 <;> simp [bareR] at hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
    exact create_tw hw id e t ttl
  | send id v1 =>
    cases r2 with
    | send id2 v2 =>
      simp [bareR] at hb
      subst hb
      exact send_tw hecho hw id v1 v2 (hd1 v1 (by simp [drawn])) (hd2 v2 (by simp [drawn]))
    | _ => simp [bareR] at hb
  | revoke id =>
    cases r2 <;> simp [bareR] at hb
    subst hb
    exact move_tw hn hw id .revoked
  | expire id =>
    cases r2 <;> simp [bareR] at hb
    subst hb
    exact move_tw hn hw id .expired
  | accept p t u =>
    cases r2 <;> simp [bareR] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact accept_tw hH hn hu hw (fun d hd => hf p (by simp [presented]) d hd)
  | get id =>
    cases r2 <;> simp [bareR] at hb
    subst hb
    exact get_tw hcut hw id
  | list =>
    cases r2 <;> simp [bareR] at hb
    exact list_tw hcut hw
  | deliver id =>
    cases r2 <;> simp [bareR] at hb
    subst hb
    exact deliver_tw hw id

theorem tw_run {K : Ik} (hH : Function.Injective K.H) (hn : K.nullHash = true) (hu : K.uniform = true)
    (hcut : K.cutHash = true) (hecho : K.echoSend = false) {D1 D2 : List Nat} :
    ∀ (es1 es2 : List Req) (s1 s2 : S), Tw K D1 D2 s1 s2 → es1.map bareR = es2.map bareR →
      (∀ r ∈ es1, ∀ d ∈ drawn r, d ∈ D1) → (∀ r ∈ es2, ∀ d ∈ drawn r, d ∈ D2) →
      (∀ r ∈ es1 ++ es2, ∀ p ∈ presented r, ∀ d ∈ D1 ++ D2, p ≠ d) → outs K s1 es1 = outs K s2 es2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hb, _, _, _ => by simp at hb
  | _ :: _, [], _, _, _, hb, _, _, _ => by simp at hb
  | r1 :: es1, r2 :: es2, s1, s2, hw, hb, hd1, hd2, hf => by
    simp only [List.map_cons, List.cons.injEq] at hb
    have hs := step_tw hH hn hu hcut hecho hw hb.1 (hd1 r1 (by simp)) (hd2 r2 (by simp))
      (fun p hp => by
        rcases List.mem_append.1 hp with h | h
        · exact hf r1 (by simp) p h
        · exact hf r2 (by simp) p h)
    simp only [outs]
    rw [hs.1, tw_run hH hn hu hcut hecho es1 es2 _ _ hs.2 hb.2 (fun r hr => hd1 r (List.mem_cons_of_mem _ hr))
      (fun r hr => hd2 r (List.mem_cons_of_mem _ hr))
      (fun r hr p hp d hd => hf r (by
        rcases List.mem_append.1 hr with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) p hp d hd)]

/-- `invite_token_handler_only`: two runs from one store whose requests differ only in the tokens drawn (`send`), no
presented token being a drawn one, give the same answers at every step. Only `handed`, the mail handler's delivery,
shows the token (`handler_witness`). -/
theorem token_ni {K : Ik} (hH : Function.Injective K.H) (hn : K.nullHash = true) (hu : K.uniform = true)
    (hcut : K.cutHash = true) (hecho : K.echoSend = false) (s : S) {es1 es2 : List Req}
    (hb : es1.map bareR = es2.map bareR)
    (hf : ∀ r ∈ es1 ++ es2, ∀ p ∈ presented r, ∀ d ∈ es1.flatMap drawn ++ es2.flatMap drawn, p ≠ d) :
    outs K s es1 = outs K s es2 :=
  tw_run hH hn hu hcut hecho es1 es2 s s
    ⟨rfl, List.forall₂_same.2 (fun x _ => twI_refl x), List.forall₂_same.2 (fun x _ => ⟨rfl, rfl⟩), rfl, rfl, rfl, rfl⟩
    hb (fun r hr d hd => List.mem_flatMap.2 ⟨r, hr, hd⟩) (fun r hr d hd => List.mem_flatMap.2 ⟨r, hr, hd⟩) hf

/-! ## Witnesses and controls (each control is a switch of the engine; each fails the law it is named for) -/

def u1 : Tokens.Uuid := ⟨List.replicate 32 1, rfl⟩
def u2 : Tokens.Uuid := ⟨List.replicate 32 2, rfl⟩
def K0 : Ik := { k := Otp.k0, H := id }
def ea : Email := ['a', '@']
def S0 : S := ⟨Otp.s0, [], [], [], [], [], []⟩
def mkU (v : Bool) : Otp.User := ⟨u2, ea, v, some (['p'], 0)⟩
def R1 : List Req := [.create 1 ea 0 10, .send 1 7, .accept 7 5 u1, .accept 7 6 u2]

/-- The empty store is good, so `invite_once`, `final_stays` and `final_no_hash` apply from it, for the design's engine. -/
theorem good_S0 : Good S0 := ⟨by simp [S0], by simp [S0], by simp [S0], by simp [S0]⟩

theorem invite_once_K0 (es : List Req) : (run K0 S0 es).accLog.Nodup := invite_once rfl rfl good_S0 es

/-- Witness of `invite_once`: the token works once; the second accept is the one 401; the log has one entry; a new
address got one verified user with no password. -/
theorem once_witness :
    (outs K0 S0 R1).map (·.status) = [201, 200, 204, 401] ∧ (run K0 S0 R1).accLog = [1] ∧
      (run K0 S0 R1).o.users = [⟨u1, ea, true, none⟩] := by decide

/-- Control of `invite_once` and `invite_final`: without the state check and the hash null, the token works twice. -/
theorem no_state_no_null_accepts_twice :
    let K1 : Ik := { K0 with stateCheck := false, nullHash := false }
    (outs K1 S0 R1).map (·.status) = [201, 200, 204, 204] ∧ (run K1 S0 R1).accLog = [1, 1] := by decide

/-- Witness of `invite_final`: revoked, then refused; the hash is null. -/
theorem final_witness :
    let R2 : List Req := [.create 1 ea 0 10, .send 1 7, .revoke 1, .accept 7 5 u1]
    (outs K0 S0 R2).map (·.status) = [201, 200, 200, 401] ∧ (run K0 S0 R2).invs.map (·.life) = [.revoked] ∧
      (run K0 S0 R2).invs.map (·.hash) = [none] := by decide

/-- Control of `invite_final`: with the state check and the hash null off, an accept turns a REVOKED record into an accepted
one, so `final_stays` fails (the `no_state_no_null_accepts_twice` run rewrites an accepted record to itself and does not). -/
theorem revoked_becomes_accepted :
    let K1 : Ik := { K0 with stateCheck := false, nullHash := false }
    let R : List Req := [.create 1 ea 0 10, .send 1 7, .revoke 1, .accept 7 5 u1]
    (run K1 S0 R).invs.map (·.life) = [.accepted] ∧ (run K0 S0 R).invs.map (·.life) = [.revoked] := by decide

/-- Control of `final_no_hash`: a revoke that does not null the hash leaves a live hash on a final record. -/
theorem kept_hash_after_revoke :
    let K2 : Ik := { K0 with nullHash := false }
    (run K2 S0 [.create 1 ea 0 10, .send 1 7, .revoke 1]).invs.map (·.hash) = [some 7] := by decide

/-- Witness of `late_accept_refused`: at `expires_at` the accept is refused while the invitation is still `pending`
(the flow's `expire` has not run); control `flow_only_expiry_breaks`: with expiry only by the flow, the same accept wins. -/
theorem expiry_witness :
    let R3 : List Req := [.create 1 ea 0 10, .send 1 7, .accept 7 10 u1]
    (outs K0 S0 R3).map (·.status) = [201, 200, 401] ∧ (run K0 S0 R3).invs.map (·.life) = [.pending] := by decide

theorem flow_only_expiry_breaks :
    let Kt : Ik := { K0 with timeCheck := false }
    (outs Kt S0 [.create 1 ea 0 10, .send 1 7, .accept 7 10 u1]).map (·.status) = [201, 200, 204] := by decide

/-- Control of `accept_refusal_uniform`: with the expired token told apart (410), an unknown and an expired token are
two answers; with the design, one. -/
theorem non_uniform_leaks :
    let Ku : Ik := { K0 with uniform := false }
    let sI := run K0 S0 [.create 1 ea 0 10, .send 1 7]
    (step Ku sI (.accept 7 10 u1)).2 ≠ (step Ku sI (.accept 99 10 u1)).2 ∧
      (step K0 sI (.accept 7 10 u1)).2 = (step K0 sI (.accept 99 10 u1)).2 := by decide

def sI : S := run K0 S0 [.create 1 ea 0 10, .send 1 7]
def sKV : S := { sI with o := { sI.o with users := [mkU true] } }
def sKU : S := { sI with o := { sI.o with users := [mkU false] } }
def sDis : S := { sKV with dis := [u2] }

/-- Witness of `step_ag`: a new address, a known verified one and a known unverified one are one answer. -/
theorem answers_same_known_unknown :
    (step K0 sI (.accept 7 5 u1)).2 = (step K0 sKV (.accept 7 5 u1)).2 ∧
      (step K0 sI (.accept 7 5 u1)).2 = (step K0 sKU (.accept 7 5 u1)).2 := by decide

/-- A known unverified address: verified, its password gone (the proof clear). -/
theorem unverified_witness : (run K0 { sKU with invs := sI.invs } [.accept 7 5 u1]).o.users = [⟨u2, ea, true, none⟩] := by
  decide

/-- The one difference the design keeps: a disabled user's address answers 401, a new address 204. Control of the law's
hypothesis (`Ag` needs no disabled user). -/
theorem disabled_answer_differs : (step K0 sI (.accept 7 5 u1)).2 ≠ (step K0 sDis (.accept 7 5 u1)).2 := by decide

/-- Control of `accept_emails_unique`: a create instead of a create-if-absent gives the address two users. -/
theorem create_not_absent_breaks :
    ((run { K0 with absent := false } sKV R1).o.users.map (·.email)) = [ea, ea] ∧
      ((run K0 sKV R1).o.users.map (·.email)) = [ea] := by decide

/-- Control of `step_ag` on the create: an inviter who is told 409 for an address that has a user learns
who has an account; the design answers the same. -/
theorem known_address_leaks :
    (step { K0 with knownAddr := true } S0 (.create 2 ea 0 10)).2 ≠
        (step { K0 with knownAddr := true } sKV (.create 2 ea 0 10)).2 ∧
      (step K0 S0 (.create 2 ea 0 10)).2 = (step K0 sKV (.create 2 ea 0 10)).2 := by decide

/-- Witness of `token_ni`: two runs whose tokens differ (7, 8) answer the same at every step; the mail handler's
deliveries differ; the presented tokens are not drawn ones. -/
def wa : List Req := [.create 1 ea 0 10, .send 1 7, .get 1, .accept 5 3 u1, .deliver 1]
def wb : List Req := [.create 1 ea 0 10, .send 1 8, .get 1, .accept 5 3 u1, .deliver 1]

theorem handler_witness :
    wa.map bareR = wb.map bareR ∧ outs K0 S0 wa = outs K0 S0 wb ∧ hands K0 S0 wa ≠ hands K0 S0 wb ∧
      (∀ r ∈ wa ++ wb, ∀ p ∈ presented r, ∀ d ∈ wa.flatMap drawn ++ wb.flatMap drawn, p ≠ d) := by decide

/-- `token_ni` applies to the design's engine: its hypotheses hold of `K0`. -/
theorem token_ni_K0 (es1 es2 : List Req) (hb : es1.map bareR = es2.map bareR)
    (hf : ∀ r ∈ es1 ++ es2, ∀ p ∈ presented r, ∀ d ∈ es1.flatMap drawn ++ es2.flatMap drawn, p ≠ d) :
    outs K0 S0 es1 = outs K0 S0 es2 :=
  token_ni (K := K0) Function.injective_id rfl rfl rfl rfl S0 hb hf

/-- Controls of `token_ni`: the send's answer shows the token (an inviter sees it); a read shows the hash. -/
theorem echo_send_leaks :
    let K7 : Ik := { K0 with echoSend := true }
    outs K7 S0 [.create 1 ea 0 10, .send 1 7] ≠ outs K7 S0 [.create 1 ea 0 10, .send 1 8] := by decide

theorem uncut_hash_leaks :
    let K8 : Ik := { K0 with cutHash := false }
    outs K8 S0 [.create 1 ea 0 10, .send 1 7, .get 1] ≠ outs K8 S0 [.create 1 ea 0 10, .send 1 8, .get 1] := by decide

/-- The freshness hypothesis is needed: a presented token that IS a drawn one (the holder of the mail) tells the runs
apart. -/
theorem presented_draw_distinguishes :
    outs K0 S0 [.create 1 ea 0 10, .send 1 7, .accept 7 5 u1] ≠ outs K0 S0 [.create 1 ea 0 10, .send 1 8, .accept 7 5 u1] := by
  decide

/-- The delivery wipes the Secret member: the second delivery has nothing. -/
theorem deliver_wipes :
    hands K0 S0 [.create 1 ea 0 10, .send 1 7, .deliver 1, .deliver 1] = [none, none, some 7, none] := by decide

end Z0laws.Invite

import Mathlib.Tactic
import Z0laws.Approval

/-!
# ApprovalRequest: one approved run of one operation, at one revision, with one content, used once (wave 5, G6)

Source: `docs/epics/18-wave5-plan.md` §2 row G6 of the hub (Calvin, 2026-12-12): core keeps `approval_request` (ONE run
of an operation from Catalogue: the actor and its delegation chain, the target record and its revision, the content
approved, an expiry; create, get, list, cancel) and `approval` (an immutable vote, approve or reject, with an edge to
its request; core writes the approver's canonical id; a DELETE withdraws it before the request is used; one account has
at most one live vote per request). The active policy says who approves, how many votes are needed and whether the
author may approve their own: DATA. Editing a draft voids its old request. Running the real operation checks the scope,
the current policy and the request in ONE transaction, and the used mark commits with the business write.

Model. Targets (`St.tgs`, the record at index `t`): a revision `rev` bumped by every write, the content `val`, and the
`writers` set of `Approval` (every writer's actor and chain), which a policy row may read at the run (`who`): the row
of `Approval.no_self_approval` is one such row, data, not a rule of the mechanism. Requests (`St.rqs`, index =
id, never reused): the principal stamped by core, `op`, `tgt`, the `rev` core stamps from the target read at creation,
the input `inp` (the content of the operation: the amount, the order), `expiry`, the status `pending | used |
cancelled`, and two ghosts: `seen` (the target's content at creation) and `pol` (the policy in force at creation; only
a control reads it). Live votes (`St.vts`, approve or reject) and withdrawn votes (`St.gone`, history, never counted).
The log of business writes (`St.log`): each accepted run with its principal, operation, target, input, the request it
cites and ghosts (the target's content and writers at the run, the policy in force, the instant, the voters counted).
The clock `now` and the policy in force `pol` (an index into a family `P` of policies, each `Pol`: `allows`, `need`,
`who` (given the target's writers at the run), `selfOk`, arbitrary functions, so every law holds for every policy an owner writes; the scope of the token is
`sc`, arbitrary too).

Round table 98 (F5, F7): the records of the Immutable resources (`St.ims`: a decision or flow version, its creator with
its chain, its content; append-only, `make`) and the Ref members of each operation's input (`St.refs`, from Catalogue's
input schema, fixed). At creation core stamps `authors` (`stamp`): the principal and its chain, and the creator (with
its chain) of every Immutable record the input names; NOT the target's writers (the lead's ruling on F5: for an
activation the writers of D only moved the pointer, and an all-time writers set would lock two owners out once each has
activated). A request naming a record that is not stored is refused. A vote counts only if none of the voter's actors
is in `authors` (unless `selfOk`): four eyes binds to the content, not only to the parent. Excluding the target's
writers (a CRUD target whose own state is the content applied, an order) is policy data: a `who` reading the writers
(`writer_row_excludes`). `declare` (the owner hand-over) cancels every open request in one statement. `rewrite` (a
write of an Immutable record) exists only for the control `snapshot_breaks`: z0 refuses it.

Events, each one whole transaction; the semantics is the serial order SERIALIZABLE gives (`exec`: a refused step,
including a run whose transaction aborts, `abort = true`, leaves the state as it was): `edit` (a write of a target:
content, rev + 1, writers), `request` (create), `vote` (refused unless the request is pending and unexpired and the
voter is a separate account from every live vote on it and the policy in force lets it vote, `mayVote`), `withdraw`
(DELETE of a live vote, refused once the request is used), `cancel` (from pending), `tick`, `policy` (an owner puts
another policy in force), `run` (the original operation: scope and current policy, and, when it cites a request or the policy needs votes, the request: pending,
unexpired, same principal, operation, target and input, the target at the request's revision, and at least `need`
votes counted under the CURRENT policy: live, approve, `who` (given the target's writers), and, unless `selfOk`, no
actor of the voter in the request's `authors`; the used mark and the log row in the same step), `mark` (only the split
engine of a control: the used mark in its own transaction), `rewrite` (only the engine of a control).

Laws.
- `inv_exec`: `Inv` holds after every trace from a state that keeps it (`inv_init`: any targets, nothing else).
- `used_once`: a request is cited by at most one business write, after any trace (retries, aborts, concurrent pairs in
  their serial order); a run whose transaction aborts leaves the request pending (`refund_abort_then_retry`).
- `run_binds`: every logged run citing a request has the request's principal, operation, target and input; the target's
  content at the run is the content when the request was made (no write between: `edit_voids`); it ran before the
  expiry; at least `need` voters were counted under the policy then in force, pairwise separate accounts, each allowed
  by `who` given the target's writers at the run, none with an actor in the request's `authors` unless `selfOk`;
  `authors` holds the principal and the creators of the Immutable records the input names.
- `writer_row_excludes` (`Approval.no_self_approval` as a policy instance): under a policy whose `who` refuses every
  writer of the target, no counted voter has an actor among the target's writers at the run.
- `activation_binds_snapshot` (I5): a run citing a request names the same Immutable records, as stored at the request,
  and no counted voter is the creator of one unless `selfOk`. The snapshot half holds because z0 refuses every
  `rewrite` (assumption on the world: `Decisions.immutable_resource_constant`); `snapshot_breaks` is the control.
- `declare_voids_requests` (D4, F7): after an owner declaration, every request made before it is refused by every later
  run, after any trace.
- `edit_voids`: after an accepted write of a target, a request made before it on that target is refused by every later
  run, after any trace (also when a later write restores the old content).
- `one_account_one_vote`: the live votes on a request are pairwise separate accounts (an agent and the person behind it
  are one, `Approval.Principal.ids`); `voters_distinct`: the voters of a run are distinct actors.
- `never_widens`: every logged run, approved or not, is allowed by the token's scope and by the policy in force at the
  run: an approval adds a condition and never replaces one.
- `uncited_needs_none`: every logged run citing no request ran under a policy asking no vote for it.
- `run_needs_live_request` (the check, restated by name): an accepted run citing `i` finds it pending and unexpired,
  and counts only live approve votes on `i`.
Non-vacuity and the acceptance cases: `four_eyes_story` (Carol creates V0, Bob requests the activation of V0 on decision
D, Alice approves, Bob runs it; the stamp is Bob and Carol; Carol's vote counts nothing: `four_eyes_self_refused`),
`declare_story`, `pointer_movers_vote` (Alice and Carol have each activated D once; Bob's request for a third version
passes with their votes), `writer_row_refuses` (with the writer row, Carol, who wrote order A, counts nothing; without
it, she counts: the mechanism adds no rule), `retired_approval_refused` (the old residual, closed: an approval made before another activation of D
no longer counts), `refund_story` (the agent of
Alice proposes a refund of 500 on order A, Alice confirms, the agent runs it; 600, order B, a second run and the agent's
own vote are refused), `agent_vote_recoverable` (the agent's own vote does not lock Alice out: she withdraws it and
votes, or a policy refuses agent votes), `refund_abort_then_retry`, `withdraw_stops`, `reject_counts_nothing`,
`expired_refused`, `cancelled_refused`. Controls (each run accepted by the weaker engine, refused by z0's): `stale_revision_breaks`,
`content_breaks`, `account_breaks`, `split_breaks`, `stale_policy_breaks`, `writers_stamp_breaks` (the old stamp with
the target's writers: the two owners are locked out), `creator_door_breaks`, `snapshot_breaks`, `bypass_breaks`,
`uncited_breaks`.

What it does NOT say: who may create, cancel or withdraw (not judged here: the laws hold for anyone; a policy row only
refuses more); what the business write does to the target (the log row is its effect; `Decisions` models an
activation); levels, a veto by a reject vote, the server-verified flow by which the user confirms (that the session is
the person is `Session`/`StepUp`); the SQL.

The world the Go must make true (the Go test list is in the hand-off): each event is one SERIALIZABLE transaction; the
run reads the request, its live votes, the target's revision and the policy in force and writes the used mark and the
business write in ONE transaction, and an abort rolls back all of it; every write of a target bumps its revision and a
revision never goes back; core stamps the request's principal, revision, `authors` (principal and `via`, and
`created_by`/`created_via` of every Immutable record a Ref member of the input names; never the target's writers) and
the vote's principal (never the body); a record of an Immutable resource is never written (`rewrite` refused); ids
are never reused; a vote is immutable and a withdrawn vote never comes back (no restore); votes are counted at the run,
under the policy then in force, and a row may read the target's `writers` there (a four-eyes row on an order names
`$target.writers`: a writer's vote counts nothing; the default activation row does not, so two owners who each
activated D still vote); the seeded person-only `approval` row refuses an agent's vote until the app removes the row
(acceptance case 7b; `agent_vote_recoverable` is the refusal by data).
-/

namespace Z0laws.ApprovalRequest

open Z0laws.Approval (Actor Principal)

/-- Two principals are separate accounts: no actor of one is the actor or in the chain of the other. -/
def sep (a b : Principal) : Bool := a.ids.all fun x => decide (x ∉ b.ids)

inductive RS | pending | used | cancelled
deriving DecidableEq

structure Tg where
  rev : ℕ
  val : ℕ
  writers : List Actor
deriving DecidableEq

/-- A record of an `Immutable()` resource (a decision or flow version): its creator (`created_by`, `created_via`) and
its content; never changed after its create. -/
structure Im where
  p : Principal
  c : ℕ
deriving DecidableEq

structure Rq where
  p : Principal
  op : ℕ
  tgt : ℕ
  rev : ℕ
  inp : ℕ
  expiry : ℕ
  st : RS
  seen : ℕ
  pol : ℕ
  /-- `authors`, stamped by core at creation (F5): the principal and its chain, and the creators of every Immutable
  record a Ref member of the input names (not the target's writers). -/
  authors : List Actor
  /-- Ghost: the Immutable records the input names, as stored at creation. -/
  named : List (Option Im)
deriving DecidableEq

structure Vt where
  rq : ℕ
  p : Principal
  yes : Bool
deriving DecidableEq

/-- A business write: who, what, on what, with what, citing which request; ghosts: the target's content and writers,
the policy in force, the instant, the voters counted. -/
structure Done where
  p : Principal
  op : ℕ
  tgt : ℕ
  inp : ℕ
  rq : Option ℕ
  val : ℕ
  wr : List Actor
  pol : ℕ
  time : ℕ
  voters : List Principal
  /-- Ghosts: the request's `authors` stamp, and the Immutable records the input names, at the run. -/
  au : List Actor
  named : List (Option Im)
deriving DecidableEq

structure St where
  tgs : List Tg
  rqs : List Rq
  vts : List Vt
  gone : List Vt
  log : List Done
  now : ℕ
  pol : ℕ
  /-- The records of the Immutable resources (index = id, never reused; append-only: no event changes one). -/
  ims : List Im
  /-- The Ref members of an operation's input (from Catalogue's input schema, fixed): the ids of `ims` it names. -/
  refs : ℕ → ℕ → List ℕ

/-- A policy (data): who may run an operation, how many votes it needs, who may vote, whether the author may. -/
structure Pol where
  allows : Principal → ℕ → ℕ → ℕ → Bool
  need : Principal → ℕ → ℕ → ℕ → ℕ
  /-- Who may vote on the operation, given the target's writers at the run (a row may read `$target.writers`). -/
  who : ℕ → List Actor → Principal → Bool
  selfOk : ℕ → Bool
  /-- The permission rows on creating a vote (an `approval` row) for a request of this operation: like any create,
  judged by the policy in force; it only refuses more. -/
  mayVote : ℕ → Principal → Bool

inductive Ev
  | edit (p : Principal) (t c : ℕ)
  | request (p : Principal) (op t inp expiry : ℕ)
  | vote (p : Principal) (i : ℕ) (yes : Bool)
  | withdraw (j : ℕ)
  | cancel (i : ℕ)
  | tick
  | policy (k : ℕ)
  | run (p : Principal) (op t inp : ℕ) (i : Option ℕ) (abort : Bool)
  | mark (i : ℕ)
  /-- `POST` of a record of an Immutable resource (a version) by `p`, content `c`. -/
  | make (p : Principal) (c : ℕ)
  /-- A write of Immutable record `k` to content `c`: only the engine of `snapshot_breaks` accepts it. -/
  | rewrite (k c : ℕ)
  /-- The deploy's owner declaration that acts (D4, F7): every open request is cancelled, in one statement. -/
  | declare

/-- The engine's choices the controls vary. -/
structure Eng where
  revRun : Bool
  content : Bool
  acct : Bool
  split : Bool
  polNow : Bool
  /-- The pre-ruling stamp: the target's writers are authors too. -/
  writersStamp : Bool
  bypass : Bool
  needNone : Bool
  creators : Bool
  rewrites : Bool

/-- z0's engine. -/
def z0 : Eng := ⟨true, true, true, false, true, false, false, true, true, false⟩

def sepE (g : Eng) (a b : Principal) : Bool := if g.acct then sep a b else decide (a.actor ≠ b.actor)

def polOf (g : Eng) (s : St) (q : Rq) : ℕ := if g.polNow then s.pol else q.pol

/-- The Immutable records the input of `op` names, as stored now. -/
def namedOf (s : St) (op inp : ℕ) : List (Option Im) := (s.refs op inp).map fun k => s.ims[k]?

/-- The `authors` stamp (F5, the lead's ruling): the principal and its chain, the creators of the named records. The
target's writers only under `writersStamp` (the control `writers_stamp_breaks`). -/
def stamp (g : Eng) (s : St) (p : Principal) (op inp : ℕ) (tg : Tg) : List Actor :=
  p.ids ++ (if g.writersStamp then tg.writers else []) ++
    if g.creators then (namedOf s op inp).flatMap fun o => (o.map fun m => m.p.ids).getD [] else []

/-- A vote counted for request `i` at a run on target `tg`: live (in `vts`), on `i`, approve, allowed by `who` given
the target's writers, and no actor of the voter in the request's `authors` unless the policy says `selfOk`. -/
def counts (g : Eng) (P : ℕ → Pol) (s : St) (i : ℕ) (q : Rq) (tg : Tg) (v : Vt) : Bool :=
  v.rq == i && v.yes && (P (polOf g s q)).who q.op tg.writers v.p &&
    ((P (polOf g s q)).selfOk q.op || v.p.ids.all fun x => decide (x ∉ q.authors))

def counted (g : Eng) (P : ℕ → Pol) (s : St) (i : ℕ) (q : Rq) (tg : Tg) : List Principal :=
  (s.vts.filter (counts g P s i q tg)).map Vt.p

/-- A declaration cancels an open request and leaves every other as it is. -/
def cancelOpen (q : Rq) : Rq := if q.st = .pending then { q with st := .cancelled } else q

def step (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (s : St) : Ev → Option St
  | .edit p t c => match s.tgs[t]? with
    | none => none
    | some tg => some { s with tgs := s.tgs.set t ⟨tg.rev + 1, c, p.ids ++ tg.writers⟩ }
  | .request p op t inp e => match s.tgs[t]? with
    | none => none
    | some tg => if (namedOf s op inp).all Option.isSome then
        some { s with rqs := s.rqs ++ [⟨p, op, t, tg.rev, inp, e, .pending, tg.val, s.pol, stamp g s p op inp tg,
          namedOf s op inp⟩] }
      else none
  | .vote p i yes => match s.rqs[i]? with
    | none => none
    | some q =>
      if q.st = .pending ∧ s.now < q.expiry ∧ (s.vts.all fun w => w.rq != i || sepE g w.p p) = true ∧
          (P s.pol).mayVote q.op p = true then
        some { s with vts := s.vts ++ [⟨i, p, yes⟩] }
      else none
  | .withdraw j => match s.vts[j]? with
    | none => none
    | some v => match s.rqs[v.rq]? with
      | none => none
      | some q => if q.st ≠ .used then some { s with vts := s.vts.eraseIdx j, gone := s.gone ++ [v] } else none
  | .cancel i => match s.rqs[i]? with
    | none => none
    | some q => if q.st = .pending then some { s with rqs := s.rqs.set i { q with st := .cancelled } } else none
  | .tick => some { s with now := s.now + 1 }
  | .policy k => some { s with pol := k }
  | .make p c => some { s with ims := s.ims ++ [⟨p, c⟩] }
  | .rewrite k c => if g.rewrites then
      match s.ims[k]? with
      | none => none
      | some m => some { s with ims := s.ims.set k { m with c := c } }
    else none
  | .declare => some { s with rqs := s.rqs.map cancelOpen }
  | .mark i => if g.split then
      match s.rqs[i]? with
      | none => none
      | some q => if q.st = .pending then some { s with rqs := s.rqs.set i { q with st := .used } } else none
    else none
  | .run p op t inp oi abort => match s.tgs[t]? with
    | none => none
    | some tg => match oi with
      | none =>
        if abort = false ∧ (sc p op && (P s.pol).allows p op t inp) = true ∧
            (g.needNone = true → (P s.pol).need p op t inp = 0) then
          some { s with log := s.log ++ [⟨p, op, t, inp, none, tg.val, tg.writers, s.pol, s.now, [], [], namedOf s op inp⟩] }
        else none
      | some i => match s.rqs[i]? with
        | none => none
        | some q =>
          if abort = false ∧ (sc p op && (P s.pol).allows p op t inp || g.bypass) = true ∧ q.st = .pending ∧
              s.now < q.expiry ∧
              (!g.content || (q.p == p && q.op == op && q.tgt == t && q.inp == inp)) = true ∧
              (!g.revRun || q.rev == tg.rev) = true ∧
              (P (polOf g s q)).need p op t inp ≤ (counted g P s i q tg).length then
            some { s with
              rqs := if g.split then s.rqs else s.rqs.set i { q with st := .used },
              log := s.log ++ [⟨p, op, t, inp, some i, tg.val, tg.writers, s.pol, s.now, counted g P s i q tg,
                q.authors, namedOf s op inp⟩] }
          else none

/-- Whole transactions in one serial order; a refused or aborted one changes nothing. -/
def exec (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) : St → List Ev → St
  | s, [] => s
  | s, e :: es => exec g P sc ((step g P sc s e).getD s) es

/-! ## Lists -/

theorem get_set {α : Type} {l : List α} {i j : ℕ} {a b : α} (h : l[i]? = some a) :
    (l.set i b)[j]? = if i = j then some b else l[j]? := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem?_set]; split_ifs <;> simp_all

theorem get_append {α : Type} {l : List α} {i : ℕ} {a x : α} (h : l[i]? = some a) : (l ++ [x])[i]? = some a := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem?_append_left hl]; exact h

theorem used_append {l : List Rq} {x : Rq} (hx : x.st ≠ .used) (i : ℕ) :
    ((l ++ [x])[i]?.map Rq.st = some .used) ↔ (l[i]?.map Rq.st = some .used) := by
  rcases lt_or_ge i l.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h]
    cases hk : i - l.length <;> simp [hx]

/-! ## The invariant -/

/-- Every request at index `i` of `l` is at `i` of `l'`, with only its status changed, and a status other than pending
kept (a used or cancelled request never runs again). -/
def Keeps (l l' : List Rq) : Prop :=
  ∀ (i : ℕ) (q : Rq), l[i]? = some q → ∃ st, l'[i]? = some { q with st := st } ∧ (q.st ≠ .pending → st = q.st)

/-- Every target of `l` is in `l'` at a revision as high. -/
def TMono (l l' : List Tg) : Prop := ∀ (t : ℕ) (tg : Tg), l[t]? = some tg → ∃ tg', l'[t]? = some tg' ∧ tg.rev ≤ tg'.rev

/-- What a logged run carries: scope and the policy in force allow it; `need` separate voters, each allowed by `who`
given the target's writers at the run, none with an actor in the request's `authors` unless `selfOk`; the request it
cites has its principal, operation, target, input and content, had not expired, and its `authors` hold the principal
and the creators of the Immutable records the input names, which are the records named at the request; a run citing
no request counted no voter. -/
def Good (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (rqs : List Rq) (r : Done) : Prop :=
  sc r.p r.op = true ∧ (P r.pol).allows r.p r.op r.tgt r.inp = true ∧
  (P r.pol).need r.p r.op r.tgt r.inp ≤ r.voters.length ∧
  r.voters.Pairwise (fun a b => sep a b = true) ∧
  (∀ v ∈ r.voters, (P r.pol).who r.op r.wr v = true ∧ ((P r.pol).selfOk r.op = true ∨ ∀ x ∈ v.ids, x ∉ r.au)) ∧
  (r.rq = none → r.voters = []) ∧
  ∀ i, r.rq = some i → ∃ q, rqs[i]? = some q ∧ q.p = r.p ∧ q.op = r.op ∧ q.tgt = r.tgt ∧ q.inp = r.inp ∧
    q.seen = r.val ∧ r.time < q.expiry ∧ q.authors = r.au ∧ q.named = r.named ∧ r.p.ids ⊆ r.au ∧
    ∀ o ∈ r.named, ∃ m, o = some m ∧ m.p.ids ⊆ r.au

structure Inv (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (s : St) : Prop where
  bind : ∀ q ∈ s.rqs, ∃ tg, s.tgs[q.tgt]? = some tg ∧ q.rev ≤ tg.rev ∧ (q.rev = tg.rev → tg.val = q.seen)
  auth : ∀ q ∈ s.rqs, q.p.ids ⊆ q.authors ∧ q.named = namedOf s q.op q.inp ∧
    ∀ o ∈ q.named, ∃ m, o = some m ∧ m.p.ids ⊆ q.authors
  once : ∀ i, s.log.countP (fun r => r.rq == some i) = if s.rqs[i]?.map Rq.st = some .used then 1 else 0
  disj : ∀ i, (s.vts.filter fun v => v.rq == i).Pairwise fun a b => sep a.p b.p = true
  logged : ∀ r ∈ s.log, Good P sc s.rqs r

theorem keeps_refl (l : List Rq) : Keeps l l := fun _ q h => ⟨q.st, by cases q; simpa using h, fun _ => rfl⟩

theorem keeps_trans {a b c : List Rq} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  intro i q h
  obtain ⟨s1, h1, k1⟩ := h1 i q h
  obtain ⟨s2, h2, k2⟩ := h2 i _ h1
  refine ⟨s2, by simpa using h2, fun hp => ?_⟩
  have e1 := k1 hp; subst e1
  exact k2 hp

theorem keeps_set {l : List Rq} {i : ℕ} {q : Rq} (h : l[i]? = some q) (hp : q.st = .pending) (st : RS) :
    Keeps l (l.set i { q with st := st }) := by
  intro j q' hj
  rw [get_set h]
  split_ifs with e
  · subst e; rw [h] at hj; cases hj; exact ⟨st, rfl, fun h' => absurd hp h'⟩
  · exact ⟨q'.st, by cases q'; simpa using hj, fun _ => rfl⟩

theorem keeps_append (l : List Rq) (x : Rq) : Keeps l (l ++ [x]) :=
  fun _ q h => ⟨q.st, by cases q; simpa using get_append h, fun _ => rfl⟩

theorem keeps_declare (l : List Rq) : Keeps l (l.map cancelOpen) := by
  intro i q h
  rw [List.getElem?_map, h]
  by_cases hp : q.st = .pending
  · exact ⟨.cancelled, by simp [cancelOpen, hp], fun h' => absurd hp h'⟩
  · exact ⟨q.st, by cases q; simp_all [cancelOpen], fun _ => rfl⟩

theorem good_keeps {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {l l' : List Rq} (hk : Keeps l l') {r : Done}
    (h : Good P sc l r) : Good P sc l' r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun i hi => ?_⟩
  obtain ⟨q, hq, rest⟩ := h7 i hi
  obtain ⟨st, hq', -⟩ := hk i q hq
  exact ⟨_, hq', by simpa using rest⟩

theorem tmono_refl (l : List Tg) : TMono l l := fun _ tg h => ⟨tg, h, le_rfl⟩

theorem tmono_trans {a b c : List Tg} (h1 : TMono a b) (h2 : TMono b c) : TMono a c := by
  intro t tg h
  obtain ⟨t1, h1, l1⟩ := h1 t tg h
  obtain ⟨t2, h2, l2⟩ := h2 t t1 h1
  exact ⟨t2, h2, l1.trans l2⟩

/-- Every step of every engine keeps the requests (status aside, a settled status kept), never lowers a revision,
only appends Immutable records unless the engine rewrites them, and keeps the input schema. -/
theorem step_mono {g : Eng} {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s' : St} {e : Ev}
    (h : step g P sc s e = some s') :
    Keeps s.rqs s'.rqs ∧ TMono s.tgs s'.tgs ∧ (g.rewrites = false → s.ims <+: s'.ims) ∧ s'.refs = s.refs := by
  cases e with
  | edit p t c =>
    simp only [step] at h; split at h
    · cases h
    · rename_i tg htg; cases h
      refine ⟨keeps_refl _, fun t' tg' ht' => ?_, fun _ => List.prefix_refl _, rfl⟩
      rw [get_set htg]
      split_ifs with e
      · subst e; rw [htg] at ht'; cases ht'; exact ⟨_, rfl, Nat.le_succ _⟩
      · exact ⟨tg', ht', le_rfl⟩
  | request p op t inp ex =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · cases h; exact ⟨keeps_append _ _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
      · cases h
  | vote p i yes =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
      · cases h
  | withdraw j =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
        · cases h
  | cancel i =>
    simp only [step] at h; split at h
    · cases h
    · rename_i q hq; split at h
      · rename_i hst; cases h; exact ⟨keeps_set hq hst _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
      · cases h
  | tick => simp only [step] at h; cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
  | policy k => simp only [step] at h; cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
  | make p c => simp only [step] at h; cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_append _ _, rfl⟩
  | rewrite k c =>
    simp only [step] at h; split at h
    · rename_i hg; split at h
      · cases h
      · cases h; exact ⟨keeps_refl _, tmono_refl _, fun h' => by simp [h'] at hg, rfl⟩
    · cases h
  | declare => simp only [step] at h; cases h; exact ⟨keeps_declare _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
  | mark i =>
    simp only [step] at h; split at h
    · split at h
      · cases h
      · rename_i q hq; split at h
        · rename_i hst; cases h; exact ⟨keeps_set hq hst _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
        · cases h
    · cases h
  | run p op t inp oi ab =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · split at h
        · cases h; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
        · cases h
      · split at h
        · cases h
        · rename_i q hq; split at h
          · rename_i hc; cases h
            refine ⟨?_, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
            split
            · exact keeps_refl _
            · exact keeps_set hq hc.2.2.1 _
          · cases h

theorem exec_mono {g : Eng} {P : ℕ → Pol} {sc : Principal → ℕ → Bool} :
    ∀ (es : List Ev) (s : St), Keeps s.rqs (exec g P sc s es).rqs ∧ TMono s.tgs (exec g P sc s es).tgs ∧
      (g.rewrites = false → s.ims <+: (exec g P sc s es).ims) ∧ (exec g P sc s es).refs = s.refs := by
  intro es
  induction es with
  | nil => intro s; exact ⟨keeps_refl _, tmono_refl _, fun _ => List.prefix_refl _, rfl⟩
  | cons e es ih =>
    intro s
    simp only [exec]
    cases hs : step g P sc s e with
    | none => simpa using ih s
    | some s1 =>
      obtain ⟨k1, t1, i1, r1⟩ := step_mono hs
      obtain ⟨k2, t2, i2, r2⟩ := ih s1
      exact ⟨keeps_trans k1 (by simpa using k2), tmono_trans t1 (by simpa using t2),
        fun hg => (i1 hg).trans (by simpa using i2 hg),
        by simpa [r1] using r2⟩

theorem countP_none (l : List Done) (r : Done) (hr : r.rq = none) (i : ℕ) :
    (l ++ [r]).countP (fun r => r.rq == some i) = l.countP (fun r => r.rq == some i) := by
  simp [hr]

/-- Appending an Immutable record keeps what every request names: its named records are stored. -/
theorem auth_make {s : St} {q : Rq} (x : Im)
    (h : q.p.ids ⊆ q.authors ∧ q.named = namedOf s q.op q.inp ∧ ∀ o ∈ q.named, ∃ m, o = some m ∧ m.p.ids ⊆ q.authors) :
    q.p.ids ⊆ q.authors ∧ q.named = namedOf { s with ims := s.ims ++ [x] } q.op q.inp ∧
      ∀ o ∈ q.named, ∃ m, o = some m ∧ m.p.ids ⊆ q.authors := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, h3⟩
  rw [h2]; unfold namedOf
  apply List.map_congr_left
  intro k hk
  obtain ⟨m, hm, -⟩ := h3 (s.ims[k]?) (by rw [h2]; exact List.mem_map_of_mem hk)
  rw [hm]; exact (get_append hm).symm

theorem inv_step {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s' : St} (hi : Inv P sc s) (e : Ev)
    (h : step z0 P sc s e = some s') : Inv P sc s' := by
  cases e with
  | edit p t c =>
    simp only [step] at h; split at h
    · cases h
    · rename_i tg htg; cases h
      refine ⟨fun q hq => ?_, hi.auth, hi.once, hi.disj, hi.logged⟩
      obtain ⟨tg0, h0, hle, hv⟩ := hi.bind q hq
      rw [get_set htg]
      split_ifs with e
      · subst e; rw [htg] at h0; cases h0
        exact ⟨_, rfl, Nat.le_succ_of_le hle, fun he => by simp at he; omega⟩
      · exact ⟨tg0, h0, hle, hv⟩
  | request p op t inp ex =>
    simp only [step] at h; split at h
    · cases h
    · rename_i tg htg
      split at h
      · rename_i hc; cases h
        refine ⟨fun q hq => ?_, fun q hq => ?_, fun i => ?_, hi.disj,
          fun r hr => good_keeps (keeps_append _ _) (hi.logged r hr)⟩
        · rcases List.mem_append.1 hq with hq | hq
          · exact hi.bind q hq
          · rw [List.mem_singleton] at hq; subst hq
            exact ⟨tg, htg, le_rfl, fun _ => rfl⟩
        · rcases List.mem_append.1 hq with hq | hq
          · exact hi.auth q hq
          · rw [List.mem_singleton] at hq; subst hq
            refine ⟨fun x hx => by simp [stamp, z0, hx], rfl, fun o ho => ?_⟩
            obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hc o ho)
            refine ⟨m, rfl, fun x hx => ?_⟩
            simp only [stamp, z0, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨some m, ho, by simpa using hx⟩
        · have := used_append (l := s.rqs) (x := ⟨p, op, t, tg.rev, inp, ex, .pending, tg.val, s.pol,
            stamp z0 s p op inp tg, namedOf s op inp⟩) (by simp) i
          simp only [this]; exact hi.once i
      · cases h
  | vote p i yes =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · rename_i q hq hc; cases h
        refine ⟨hi.bind, hi.auth, hi.once, fun k => ?_, hi.logged⟩
        rw [List.filter_append, List.pairwise_append]
        refine ⟨hi.disj k, (List.pairwise_singleton _ _).sublist List.filter_sublist, fun a ha b hb => ?_⟩
        simp only [List.filter_cons, List.filter_nil] at hb
        split at hb
        · rename_i hk
          simp only [List.mem_singleton] at hb; subst hb
          simp only [beq_iff_eq] at hk
          have hall := List.all_eq_true.1 hc.2.2.1 a (List.mem_of_mem_filter ha)
          have hak : a.rq = k := by simpa using (List.mem_filter.1 ha).2
          simpa [sepE, z0, hak, hk] using hall
        · simp at hb
      · cases h
  | withdraw j =>
    simp only [step] at h; split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          exact ⟨hi.bind, hi.auth, hi.once, fun k => (hi.disj k).sublist ((List.eraseIdx_sublist _ _).filter _),
            hi.logged⟩
        · cases h
  | cancel i =>
    simp only [step] at h; split at h
    · cases h
    · rename_i q hq; split at h
      · rename_i hst; cases h
        refine ⟨fun q' hq' => ?_, fun q' hq' => ?_, fun k => ?_, hi.disj,
          fun r hr => good_keeps (keeps_set hq hst _) (hi.logged r hr)⟩
        · rcases List.mem_or_eq_of_mem_set hq' with hq' | hq'
          · exact hi.bind q' hq'
          · subst hq'; simpa using hi.bind q (List.mem_of_getElem? hq)
        · rcases List.mem_or_eq_of_mem_set hq' with hq' | hq'
          · exact hi.auth q' hq'
          · subst hq'; simpa [namedOf] using hi.auth q (List.mem_of_getElem? hq)
        · rw [hi.once k, get_set hq]
          split_ifs with e <;> simp_all
      · cases h
  | tick => simp only [step] at h; cases h; exact ⟨hi.bind, hi.auth, hi.once, hi.disj, hi.logged⟩
  | policy k => simp only [step] at h; cases h; exact ⟨hi.bind, hi.auth, hi.once, hi.disj, hi.logged⟩
  | make p c =>
    simp only [step] at h; cases h
    exact ⟨hi.bind, fun q hq => auth_make _ (hi.auth q hq), hi.once, hi.disj, hi.logged⟩
  | declare =>
    simp only [step] at h; cases h
    refine ⟨fun q' hq' => ?_, fun q' hq' => ?_, fun k => ?_, hi.disj,
      fun r hr => good_keeps (keeps_declare _) (hi.logged r hr)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      unfold cancelOpen; split_ifs <;> simpa using hi.bind q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      unfold cancelOpen; split_ifs <;> simpa [namedOf] using hi.auth q hq
    · rw [hi.once k, List.getElem?_map]
      rcases s.rqs[k]? with _ | q
      · rfl
      · by_cases hp : q.st = .pending <;> simp [cancelOpen, hp]
  | mark i => simp [step, z0] at h
  | rewrite k c => simp [step, z0] at h
  | run p op t inp oi ab =>
    cases oi with
    | none =>
      simp only [step] at h; split at h
      · cases h
      · rename_i tg htg
        split at h
        · rename_i hc; cases h
          refine ⟨hi.bind, hi.auth, fun k => by rw [countP_none _ _ rfl]; exact hi.once k, hi.disj, fun r hr => ?_⟩
          rcases List.mem_append.1 hr with hr | hr
          · exact hi.logged r hr
          · simp only [List.mem_singleton] at hr; subst hr
            simp only [Bool.and_eq_true] at hc
            exact ⟨hc.2.1.1, hc.2.1.2, by simp [hc.2.2 rfl], by simp, by simp, fun _ => rfl, by simp⟩
        · cases h
    | some i =>
      simp only [step] at h
      cases htg : s.tgs[t]? with
      | none => simp [htg] at h
      | some tg =>
        cases hq : s.rqs[i]? with
        | none => simp [htg, hq] at h
        | some q =>
          simp only [htg, hq] at h
          split at h
          · rename_i hc; cases h
            simp only [z0, Bool.false_eq_true, ↓reduceIte]
            simp only [z0, polOf, ite_true, Bool.or_false, Bool.not_true, Bool.false_or] at hc
            obtain ⟨-, hbase, hst, hexp, hcont, hrev, hneed⟩ := hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hbase hcont hrev
            obtain ⟨hsc, hal⟩ := hbase
            obtain ⟨⟨⟨hp, hop⟩, ht⟩, hin⟩ := hcont
            have hb := hi.bind q (List.mem_of_getElem? hq)
            rw [ht, htg] at hb
            obtain ⟨tg0, h0, -, hv⟩ := hb
            cases h0
            obtain ⟨ha1, ha2, ha3⟩ := hi.auth q (List.mem_of_getElem? hq)
            have hnamed : q.named = namedOf s op inp := by rw [ha2, hop, hin]
            refine ⟨fun q' hq' => ?_, fun q' hq' => ?_, fun k => ?_, hi.disj, fun r hr => ?_⟩
            · rcases List.mem_or_eq_of_mem_set hq' with hq' | hq'
              · exact hi.bind q' hq'
              · subst hq'; simpa using hi.bind q (List.mem_of_getElem? hq)
            · rcases List.mem_or_eq_of_mem_set hq' with hq' | hq'
              · exact hi.auth q' hq'
              · subst hq'; simpa [namedOf] using hi.auth q (List.mem_of_getElem? hq)
            · rw [List.countP_append, hi.once k, get_set hq]
              by_cases e : i = k
              · subst e; simp [hq, hst]
              · simp [e]
            · rcases List.mem_append.1 hr with hr | hr
              · exact good_keeps (keeps_set hq hst _) (hi.logged r hr)
              · simp only [List.mem_singleton] at hr; subst hr
                refine ⟨hsc, hal, by simpa [polOf, z0] using hneed, ?_, fun v hv' => ?_, fun h => by simp at h,
                  fun j hj => ?_⟩
                · rw [counted, List.pairwise_map, List.pairwise_filter]
                  have := List.pairwise_filter.1 (hi.disj i)
                  refine this.imp fun {a b} hab ca cb => hab ?_ ?_ <;> simp_all [counts]
                · simp only [counted, List.mem_map, List.mem_filter] at hv'
                  obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hv'
                  simp only [counts, polOf, z0, ite_true, Bool.and_eq_true, Bool.or_eq_true,
                    List.all_eq_true, decide_eq_true_eq] at hw
                  rw [hop] at hw
                  exact ⟨hw.1.2, hw.2⟩
                · simp only [Option.some.injEq] at hj; subst hj
                  refine ⟨{ q with st := .used }, by rw [get_set hq]; simp, by simp [hp], by simp [hop], by simp [ht],
                    by simp [hin], by simpa using (hv hrev).symm, by simpa using hexp, rfl, hnamed,
                    by simpa [hp] using ha1, by rw [← hnamed]; exact ha3⟩
          · cases h

theorem inv_exec {P : ℕ → Pol} {sc : Principal → ℕ → Bool} :
    ∀ (es : List Ev) (s : St), Inv P sc s → Inv P sc (exec z0 P sc s es) := by
  intro es
  induction es with
  | nil => intro s hi; exact hi
  | cons e es ih =>
    intro s hi
    simp only [exec]
    cases hs : step z0 P sc s e with
    | none => exact ih s hi
    | some s1 => exact ih s1 (inv_step hi e hs)

/-- Any targets and Immutable records, no request, no vote, no run. -/
theorem inv_init (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (tgs : List Tg) (now pol : ℕ) (ims : List Im)
    (refs : ℕ → ℕ → List ℕ) : Inv P sc ⟨tgs, [], [], [], [], now, pol, ims, refs⟩ :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

/-! ## The laws -/

/-- Rule: "a request is used at most once: under a retry, under two concurrent runs, and when the business write fails
(it then stays unused)": after any trace (aborted runs, retries, concurrent runs in their serial order), at most one
business write cites request `i`, and it cites it exactly when the request is marked used. -/
theorem used_once {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev) (i : ℕ) :
    (exec z0 P sc s es).log.countP (fun r => r.rq == some i) ≤ 1 ∧
    ((exec z0 P sc s es).log.countP (fun r => r.rq == some i) = 1 ↔
      (exec z0 P sc s es).rqs[i]?.map Rq.st = some .used) := by
  have h := (inv_exec es s hi).once i
  rw [h]; split_ifs <;> simp_all

/-- Rule: "right revision, right content: a request approved at revision r does not authorize a run on r' ≠ r; the
run's operation and input must equal what was approved (a refund of 500 approved does not authorize 600 or another
order); an expired request authorizes nothing; the policy decides who approves, how many, and whether an author may;
the authors are stamped by core (F5)": every business write of any trace that cites request `i` has the request's
principal, operation, target and input; the target's content at the run is the content when the request was made; it
ran before the expiry; at least `need` voters (the policy then in force) were counted, pairwise separate accounts, each
allowed by `who` given the target's writers at the run, and, unless `selfOk`, none with an actor in the request's
`authors`; and `authors` holds the principal (with its chain) and the creator (with its chain) of every Immutable
record a Ref member of the input names. -/
theorem run_binds {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev) (r : Done)
    (hr : r ∈ (exec z0 P sc s es).log) (i : ℕ) (hri : r.rq = some i) :
    ∃ q, (exec z0 P sc s es).rqs[i]? = some q ∧ q.p = r.p ∧ q.op = r.op ∧ q.tgt = r.tgt ∧ q.inp = r.inp ∧
      q.seen = r.val ∧ r.time < q.expiry ∧ (P r.pol).need r.p r.op r.tgt r.inp ≤ r.voters.length ∧
      r.voters.Pairwise (fun a b => sep a b = true) ∧
      (q.authors = r.au ∧ r.p.ids ⊆ r.au ∧ ∀ o ∈ r.named, ∃ m, o = some m ∧ m.p.ids ⊆ r.au) ∧
      ∀ v ∈ r.voters, (P r.pol).who r.op r.wr v = true ∧ ((P r.pol).selfOk r.op = true ∨ ∀ x ∈ v.ids, x ∉ r.au) := by
  obtain ⟨-, -, h3, h4, h5, -, h6⟩ := (inv_exec es s hi).logged r hr
  obtain ⟨q, hq, a, b, c, d, e, f, g1, -, g3, g5⟩ := h6 i hri
  exact ⟨q, hq, a, b, c, d, e, f, h3, h4, ⟨g1, g3, g5⟩, h5⟩

/-- Rule (`Approval.no_self_approval` as a policy instance, the lead's ruling on M1): "excluding the writers of a CRUD
target is a policy row reading `$target.writers`, not a rule of the mechanism": under a policy in force at the run whose
`who` refuses every voter with an actor among the writers it is given, no voter counted by a logged run has an actor
among the target's writers at the run. Without such a row the mechanism excludes no writer (`writer_row_refuses`). -/
theorem writer_row_excludes {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev)
    (r : Done) (hr : r ∈ (exec z0 P sc s es).log)
    (hrow : ∀ ws v, (P r.pol).who r.op ws v = true → ∀ x ∈ v.ids, x ∉ ws) :
    ∀ v ∈ r.voters, ∀ x ∈ v.ids, x ∉ r.wr :=
  fun v hv => hrow _ _ (((inv_exec es s hi).logged r hr).2.2.2.2.1 v hv).1

/-- Rule (I5, round table 98): "a vote is valid only for the exact snapshot: the activation of V approved is the
activation of the content V had at the request, and the creator of V counts no vote on it": every business write of
any trace that cites request `i` names the same Immutable records as the request did, as stored at the request, each
stored; and, unless `selfOk`, no voter counted has an actor among the creator (and its chain) of any of them. The
snapshot half (`q.named = r.named`) holds because z0 refuses every `rewrite`: it is an assumption on the world, made
true by `Decisions.immutable_resource_constant` (no path writes a version), and `snapshot_breaks` shows an engine that
accepts a rewrite puts in force content nobody approved. -/
theorem activation_binds_snapshot {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s)
    (es : List Ev) (r : Done) (hr : r ∈ (exec z0 P sc s es).log) (i : ℕ) (hri : r.rq = some i) :
    ∃ q, (exec z0 P sc s es).rqs[i]? = some q ∧ q.inp = r.inp ∧ q.named = r.named ∧
      ∀ o ∈ r.named, ∃ m, o = some m ∧ ∀ v ∈ r.voters, (P r.pol).selfOk r.op = true ∨ ∀ x ∈ v.ids, x ∉ m.p.ids := by
  obtain ⟨-, -, -, -, h5, -, h6⟩ := (inv_exec es s hi).logged r hr
  obtain ⟨q, hq, -, -, -, d, -, -, -, g2, -, g5⟩ := h6 i hri
  refine ⟨q, hq, d, g2, fun o ho => ?_⟩
  obtain ⟨m, rfl, hm⟩ := g5 o ho
  refine ⟨m, rfl, fun v hv => ?_⟩
  rcases (h5 v hv).2 with h | h
  · exact Or.inl h
  · exact Or.inr fun x hx hxm => h x hx (hm hxm)

/-- Rule: "the approval adds a condition and never widens what the policy and scope already allow": every business
write of any trace, approved or not, is allowed by the token's scope and by the policy in force at the run. -/
theorem never_widens {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev) (r : Done)
    (hr : r ∈ (exec z0 P sc s es).log) :
    sc r.p r.op = true ∧ (P r.pol).allows r.p r.op r.tgt r.inp = true :=
  ⟨((inv_exec es s hi).logged r hr).1, ((inv_exec es s hi).logged r hr).2.1⟩

/-- Rule: "an operation that needs votes never runs without a request": every business write of any trace that cites
no request ran under a policy in force asking no vote for it (`uncited_breaks` is the control). -/
theorem uncited_needs_none {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev)
    (r : Done) (hr : r ∈ (exec z0 P sc s es).log) (hn : r.rq = none) : (P r.pol).need r.p r.op r.tgt r.inp = 0 := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := (inv_exec es s hi).logged r hr
  simpa [h6 hn] using h3

/-- Rule: "one account, one vote: under the delegation chain, an agent and the person behind it count as one": after
any trace, the live votes on request `i` are pairwise separate accounts (no actor of one is the actor or in the chain of
another). -/
theorem one_account_one_vote {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List Ev)
    (i : ℕ) : ((exec z0 P sc s es).vts.filter fun v => v.rq == i).Pairwise fun a b => sep a.p b.p = true :=
  (inv_exec es s hi).disj i

/-- The voters counted at a run are distinct actors. -/
theorem voters_distinct {l : List Principal} (h : l.Pairwise fun a b => sep a b = true) : (l.map (·.actor)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp fun {a b} hab e => ?_
  unfold sep at hab
  have := List.all_eq_true.1 hab a.actor (by simp [Principal.ids])
  simp [e, Principal.ids] at this

/-- Rule: "a write of the target voids its old requests" (a PATCH of the parent, a `Part` bump, another activation:
each bumps the revision): after an accepted write of target `t`, a run citing a request on `t` made before it is
refused in every later state, whatever happened in between (other writes, policies, votes). -/
theorem edit_voids {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s1 : St} (hi : Inv P sc s) {p : Principal}
    {t c i : ℕ} {q : Rq} (he : step z0 P sc s (.edit p t c) = some s1) (hq : s.rqs[i]? = some q) (ht : q.tgt = t)
    (es : List Ev) (p' : Principal) (op t' inp : ℕ) (ab : Bool) :
    step z0 P sc (exec z0 P sc s1 es) (.run p' op t' inp (some i) ab) = none := by
  obtain ⟨tg0, h0, hle, -⟩ := hi.bind q (List.mem_of_getElem? hq)
  rw [ht] at h0
  simp only [step, h0] at he; cases he
  obtain ⟨hk, htm, -, -⟩ := exec_mono (g := z0) (P := P) (sc := sc) es
    { s with tgs := s.tgs.set t ⟨tg0.rev + 1, c, p.ids ++ tg0.writers⟩ }
  obtain ⟨st, hq2, -⟩ := hk i q hq
  obtain ⟨tg2, h2, hle2⟩ := htm t ⟨tg0.rev + 1, c, p.ids ++ tg0.writers⟩ (by rw [get_set h0]; simp)
  simp only [step]
  cases hX : (exec z0 P sc { s with tgs := s.tgs.set t ⟨tg0.rev + 1, c, p.ids ++ tg0.writers⟩ } es).tgs[t']? with
  | none => rfl
  | some tgX =>
    simp only [hq2]
    split
    · rename_i hc
      exfalso
      simp only [z0, polOf, ite_true, Bool.or_false, Bool.not_true, Bool.false_or] at hc
      obtain ⟨-, -, -, -, hcont, hrev, -⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hcont hrev
      have htt : t = t' := ht ▸ hcont.1.2
      subst htt
      rw [h2] at hX; cases hX
      simp at hle2 hrev; omega
    · rfl

/-- Rule (D4, F7): "an owner hand-over cancels every open approval request": after an accepted declaration, a run
citing any request made before it is refused in every later state, whatever happened in between (a cancelled request
is never reopened; a used one never runs twice). -/
theorem declare_voids_requests {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s1 : St}
    (hd : step z0 P sc s .declare = some s1) {i : ℕ} {q : Rq} (hq : s.rqs[i]? = some q) (es : List Ev)
    (p' : Principal) (op t inp : ℕ) (ab : Bool) :
    step z0 P sc (exec z0 P sc s1 es) (.run p' op t inp (some i) ab) = none := by
  simp only [step] at hd; cases hd
  obtain ⟨hk, -, -, -⟩ := exec_mono (g := z0) (P := P) (sc := sc) es { s with rqs := s.rqs.map cancelOpen }
  have h1 : (s.rqs.map cancelOpen)[i]? = some (cancelOpen q) := by rw [List.getElem?_map, hq]; rfl
  have hnp : (cancelOpen q).st ≠ .pending := by by_cases hp : q.st = .pending <;> simp [cancelOpen, hp]
  obtain ⟨st, hq2, hst⟩ := hk i _ h1
  have e1 := hst hnp
  simp only [step]
  cases hX : (exec z0 P sc { s with rqs := s.rqs.map cancelOpen } es).tgs[t]? with
  | none => rfl
  | some tgX =>
    simp only [hq2]
    split
    · rename_i hc; exact absurd (e1 ▸ hc.2.2.1) hnp
    · rfl

/-- The check of a run, restated by name (definitional): an accepted run citing `i` finds `i` pending and unexpired,
and every voter it counts has a live (not withdrawn) approve (not reject) vote on `i`. -/
theorem run_needs_live_request {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s' : St} {p : Principal}
    {op t inp i : ℕ} {ab : Bool} (h : step z0 P sc s (.run p op t inp (some i) ab) = some s') :
    ∃ q tg, s.rqs[i]? = some q ∧ s.tgs[t]? = some tg ∧ q.st = .pending ∧ s.now < q.expiry ∧
      ∀ v ∈ counted z0 P s i q tg, ∃ w ∈ s.vts, w.rq = i ∧ w.yes = true ∧ w.p = v := by
  simp only [step] at h
  cases htg : s.tgs[t]? with
  | none => simp [htg] at h
  | some tg =>
    cases hq : s.rqs[i]? with
    | none => simp [htg, hq] at h
    | some q =>
      simp only [htg, hq] at h
      split at h
      · rename_i hc
        refine ⟨q, tg, rfl, rfl, hc.2.2.1, hc.2.2.2.1, fun v hv => ?_⟩
        simp only [counted, List.mem_map, List.mem_filter] at hv
        obtain ⟨w, ⟨hw, hc⟩, rfl⟩ := hv
        simp only [counts, Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨w, hw, hc.1.1.1, hc.1.1.2, rfl⟩
      · cases h

/-! ## The acceptance cases, non-vacuity and controls

Alice 1, Bob 2, Carol 3, Dan 4 (people acting directly), agent 7 acting for Alice (`agent = ⟨7, [1]⟩`). Operations:
1 `activate_decision` (its input `active_version_id` is a Ref member: input `k` names Immutable record `k`), 2 `refund`.
Targets: 0 a decision D, 1 order A, 2 order B. Immutable records: 0 the version V0 of D (content 50), created by Carol.
Amounts in thousands of đồng. -/

def pp (a : Actor) : Principal := ⟨a, []⟩

def agent : Principal := ⟨7, [1]⟩

/-- Policy 0 (data). Activation: Alice, Bob, Carol run it; one vote of an owner (Alice, Carol) acting directly; an
author may not (four eyes). Refund: Alice and anyone acting for her run it; one vote of a person acting directly; the
author may (Alice confirms what her agent proposed). -/
def pol0 : Pol where
  allows p op _ _ := if op = 1 then decide (p.actor = 1 ∨ p.actor = 2 ∨ p.actor = 3) else decide (1 ∈ p.ids)
  need _ _ _ _ := 1
  who op _ v := if op = 1 then decide ((v.actor = 1 ∨ v.actor = 3) ∧ v.chain = []) else decide (v.actor ≤ 5 ∧ v.chain = [])
  selfOk op := decide (op = 2)
  mayVote _ _ := true

/-- Policy 1 (data): anyone runs anything; a refund needs two votes of anyone. -/
def pol1 : Pol where
  allows _ _ _ _ := true
  need _ op _ _ := if op = 2 then 2 else 1
  who _ _ _ := true
  selfOk _ := true
  mayVote _ _ := true

/-- Policy 2 (data): policy 0 with a row refusing a vote by anyone acting for another (an agent). -/
def pol2 : Pol := { pol0 with mayVote := fun _ v => decide (v.chain = []) }

/-- Policy 3 (data): policy 0 with the writer row of `Approval.no_self_approval` (`$target.writers`): no voter with an
actor among the target's writers. -/
def pol3 : Pol := { pol0 with who := fun op ws v => pol0.who op ws v && v.ids.all fun x => decide (x ∉ ws) }

/-- Policy 3 meets the hypothesis of `writer_row_excludes`. -/
theorem pol3_row (op : ℕ) (ws : List Actor) (v : Principal) (h : pol3.who op ws v = true) : ∀ x ∈ v.ids, x ∉ ws := by
  simp only [pol3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

def pols (k : ℕ) : Pol := if k = 1 then pol1 else if k = 2 then pol2 else if k = 3 then pol3 else pol0

/-- The scopes of the tokens: Dan's token carries none. -/
def sc0 (p : Principal) (_ : ℕ) : Bool := decide (p.actor ≠ 4)

/-- The Ref members of an input: activation names the version its input is. -/
def refsW (op inp : ℕ) : List ℕ := if op = 1 then [inp] else []

def w0 : St := ⟨[⟨0, 0, []⟩, ⟨0, 0, []⟩, ⟨0, 0, []⟩], [], [], [], [], 0, 0, [⟨pp 3, 50⟩], refsW⟩

theorem w0_inv : Inv pols sc0 w0 := inv_init _ _ _ _ _ _ _

def ex (g : Eng) (es : List Ev) : St := exec g pols sc0 w0 es

/-- The number of business writes of a trace. -/
def runs (g : Eng) (es : List Ev) : ℕ := (ex g es).log.length

/-- Bob asks to activate V0 (written by Carol) on D; Alice approves. -/
def fe : List Ev := [.request (pp 2) 1 0 0 100, .vote (pp 1) 0 true]

/-- Acceptance case 7 of round table 98 (four eyes bound to the content): Bob runs the activation with the request; one
write, Alice counted, the request used; the stamp holds Bob and Carol, V0's creator. A request naming a version that
does not exist is refused. -/
theorem four_eyes_story :
    runs z0 (fe ++ [.run (pp 2) 1 0 0 (some 0) false]) = 1 ∧
    (ex z0 (fe ++ [.run (pp 2) 1 0 0 (some 0) false])).log.map Done.voters = [[pp 1]] ∧
    (ex z0 (fe ++ [.run (pp 2) 1 0 0 (some 0) false])).rqs.map Rq.st = [.used] ∧
    (ex z0 fe).rqs.map Rq.authors = [[2, 3]] ∧
    (ex z0 [.request (pp 2) 1 0 7 100]).rqs = [] := by
  decide

/-- Four eyes refuses: Carol, who created V0 but never wrote D, votes on Bob's request: her vote counts nothing. With
no request at all the run is refused. -/
theorem four_eyes_self_refused :
    runs z0 [.request (pp 2) 1 0 0 100, .vote (pp 3) 0 true, .run (pp 2) 1 0 0 (some 0) false] = 0 ∧
    runs z0 [.run (pp 3) 1 0 0 none false] = 0 := by
  decide

/-- The agent of Alice proposes a refund of 500 on order A; Alice confirms. -/
def rf : List Ev := [.request agent 2 1 500 100, .vote (pp 1) 0 true]

/-- Acceptance case 2 (an AI-proposed refund the user confirms): the agent runs it once. Refused: 600, order B, a second
run, Alice running her agent's request (another principal), and a request only the agent approved (its vote counts
nothing: policy 0's `who` asks a person acting directly; the author exclusion is off for refunds, `selfOk`). -/
theorem refund_story :
    runs z0 (rf ++ [.run agent 2 1 500 (some 0) false]) = 1 ∧
    runs z0 (rf ++ [.run agent 2 1 600 (some 0) false]) = 0 ∧
    runs z0 (rf ++ [.run agent 2 2 500 (some 0) false]) = 0 ∧
    runs z0 (rf ++ [.run agent 2 1 500 (some 0) false, .run agent 2 1 500 (some 0) false]) = 1 ∧
    runs z0 (rf ++ [.run (pp 1) 2 1 500 (some 0) false]) = 0 ∧
    runs z0 [.request agent 2 1 500 100, .vote agent 0 true, .run agent 2 1 500 (some 0) false] = 0 := by
  decide

/-- The agent's own vote does not lock Alice out, with no rule added to the mechanism. Under policy 0 the agent's vote
counts nothing and, live, holds the account's slot (Alice's vote is refused: one account, one vote); Alice withdraws it,
votes, and the agent runs once. A policy that refuses votes by an agent (policy 2, data) refuses the agent's vote, so
Alice's slot stays free and the run passes. -/
theorem agent_vote_recoverable :
    runs z0 [.request agent 2 1 500 100, .vote agent 0 true, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 0 ∧
    runs z0 [.request agent 2 1 500 100, .vote agent 0 true, .withdraw 0, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 1 ∧
    (ex z0 [.policy 2, .request agent 2 1 500 100, .vote agent 0 true]).vts = [] ∧
    runs z0 [.policy 2, .request agent 2 1 500 100, .vote agent 0 true, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 1 := by
  decide

/-- A run whose transaction aborts leaves the request pending; the retry runs it once. -/
theorem refund_abort_then_retry :
    runs z0 (rf ++ [.run agent 2 1 500 (some 0) true]) = 0 ∧
    (ex z0 (rf ++ [.run agent 2 1 500 (some 0) true])).rqs.map Rq.st = [.pending] ∧
    runs z0 (rf ++ [.run agent 2 1 500 (some 0) true, .run agent 2 1 500 (some 0) false]) = 1 := by
  decide

/-- A withdrawn vote stops counting; a new vote after it counts; no withdrawal once the request is used. -/
theorem withdraw_stops :
    runs z0 (rf ++ [.withdraw 0, .run agent 2 1 500 (some 0) false]) = 0 ∧
    runs z0 (rf ++ [.withdraw 0, .vote (pp 1) 0 true, .run agent 2 1 500 (some 0) false]) = 1 ∧
    (ex z0 (rf ++ [.run agent 2 1 500 (some 0) false, .withdraw 0])).vts.length = 1 := by
  decide

/-- A reject vote counts nothing, and while it is live the same account gets no second vote. -/
theorem reject_counts_nothing :
    runs z0 [.request agent 2 1 500 100, .vote (pp 1) 0 false, .run agent 2 1 500 (some 0) false] = 0 ∧
    runs z0 [.request agent 2 1 500 100, .vote (pp 1) 0 false, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 0 := by
  decide

/-- An expired request authorizes nothing (expiry 2: runs at instant 1, not at 2). -/
theorem expired_refused :
    runs z0 [.request agent 2 1 500 2, .vote (pp 1) 0 true, .tick, .run agent 2 1 500 (some 0) false] = 1 ∧
    runs z0 [.request agent 2 1 500 2, .vote (pp 1) 0 true, .tick, .tick, .run agent 2 1 500 (some 0) false] = 0 := by
  decide

/-- A cancelled request authorizes nothing. -/
theorem cancelled_refused : runs z0 (rf ++ [.cancel 0, .run agent 2 1 500 (some 0) false]) = 0 := by
  decide

/-- `declare_voids_requests` is not vacuous (acceptance case 9): the owner declaration between Alice's vote and Bob's
run cancels the request, and the run is refused; the refund request is cancelled too. -/
theorem declare_story :
    runs z0 (fe ++ [.declare, .run (pp 2) 1 0 0 (some 0) false]) = 0 ∧
    (ex z0 (fe ++ [.declare])).rqs.map Rq.st = [.cancelled] ∧
    runs z0 (rf ++ [.declare, .run agent 2 1 500 (some 0) false]) = 0 := by
  decide

/-- `edit_voids` is not vacuous (acceptance case 8): D is written (to 66, then back to 0) after Alice's vote; the
request is dead, though the content is the one approved. -/
theorem edit_voids_story :
    runs z0 (fe ++ [.edit (pp 3) 0 66, .edit (pp 3) 0 0, .run (pp 2) 1 0 0 (some 0) false]) = 0 := by
  decide

/-- **retired_approval_refused** (the residual of the old design, `Decisions.retired_approval_survives`, closed). An
approval of the activation of V0 at D's revision 0; then another version is created and put in force (one write of D,
the `edit`); the old approval no longer counts for V0. The engine that does not read the revision at the run still
runs it, which is the old residual. -/
theorem retired_approval_refused :
    runs z0 (fe ++ [.make (pp 3) 60, .edit (pp 2) 0 1, .run (pp 2) 1 0 0 (some 0) false]) = 0 ∧
    runs { z0 with revRun := false } (fe ++ [.make (pp 3) 60, .edit (pp 2) 0 1, .run (pp 2) 1 0 0 (some 0) false]) =
      1 := by
  decide

/-- Control (the run reads the target's revision): without it, D is written to 66 after Alice approved, and the run
acts on 66. -/
theorem stale_revision_breaks :
    runs { z0 with revRun := false } (fe ++ [.edit (pp 3) 0 66, .run (pp 2) 1 0 0 (some 0) false]) = 1 ∧
    (ex { z0 with revRun := false } (fe ++ [.edit (pp 3) 0 66, .run (pp 2) 1 0 0 (some 0) false])).log.map Done.val =
      [66] ∧
    runs z0 (fe ++ [.edit (pp 3) 0 66, .run (pp 2) 1 0 0 (some 0) false]) = 0 := by
  decide

/-- Control (the run's content equals the request's): without it, 500 approved on order A pays 600, or pays order B. -/
theorem content_breaks :
    runs { z0 with content := false } (rf ++ [.run agent 2 1 600 (some 0) false]) = 1 ∧
    runs { z0 with content := false } (rf ++ [.run agent 2 2 500 (some 0) false]) = 1 ∧
    runs z0 (rf ++ [.run agent 2 1 600 (some 0) false]) = 0 ∧
    runs z0 (rf ++ [.run agent 2 2 500 (some 0) false]) = 0 := by
  decide

/-- Control (one account is the actor and its chain): with the actor alone, Alice and her agent are two votes of a
refund that needs two (policy 1). -/
theorem account_breaks :
    runs { z0 with acct := false } [.policy 1, .request (pp 2) 2 1 500 100, .vote (pp 1) 0 true, .vote agent 0 true,
      .run (pp 2) 2 1 500 (some 0) false] = 1 ∧
    runs z0 [.policy 1, .request (pp 2) 2 1 500 100, .vote (pp 1) 0 true, .vote agent 0 true,
      .run (pp 2) 2 1 500 (some 0) false] = 0 := by
  decide

/-- Control (the used mark commits with the business write): with the mark in its own transaction, two runs before
it pay twice, and a mark followed by a business write that aborts leaves the request used with nothing paid (z0 leaves
it pending). -/
theorem split_breaks :
    runs { z0 with split := true } (rf ++ [.run agent 2 1 500 (some 0) false, .run agent 2 1 500 (some 0) false,
      .mark 0]) = 2 ∧
    runs z0 (rf ++ [.run agent 2 1 500 (some 0) false, .run agent 2 1 500 (some 0) false, .mark 0]) = 1 ∧
    runs { z0 with split := true } (rf ++ [.mark 0, .run agent 2 1 500 (some 0) true]) = 0 ∧
    (ex { z0 with split := true } (rf ++ [.mark 0, .run agent 2 1 500 (some 0) true])).rqs.map Rq.st = [.used] ∧
    (ex z0 (rf ++ [.mark 0, .run agent 2 1 500 (some 0) true])).rqs.map Rq.st = [.pending] := by
  decide

/-- Control (a run citing no request is refused when the policy in force needs a vote): without it, Carol activates
V0 with no request and no vote. -/
theorem uncited_breaks :
    runs { z0 with needNone := false } [.run (pp 3) 1 0 0 none false] = 1 ∧
    runs z0 [.run (pp 3) 1 0 0 none false] = 0 := by
  decide

/-- Control (votes are counted under the policy in force at the run): counted under the policy of the request's
creation, one vote runs a refund the owner has since made need two. -/
theorem stale_policy_breaks :
    runs { z0 with polNow := false } [.request agent 2 1 500 100, .policy 1, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 1 ∧
    runs z0 [.request agent 2 1 500 100, .policy 1, .vote (pp 1) 0 true, .run agent 2 1 500 (some 0) false] = 0 := by
  decide

/-- Two owners who have each activated D once (Alice creates V1 and puts V0 in force; Carol puts V1 in force), then Bob
creates V2 and asks to activate it; Alice and Carol vote. -/
def pm : List Ev := [.make (pp 1) 60, .edit (pp 1) 0 0, .edit (pp 3) 0 1, .make (pp 2) 70,
  .request (pp 2) 1 0 2 100, .vote (pp 1) 0 true, .vote (pp 3) 0 true, .run (pp 2) 1 0 2 (some 0) false]

/-- **pointer_movers_vote** (the lead's ruling on F5): moving D's pointer does not make one an author. Alice wrote D and
approves Bob's activation of V0 (Carol's); and in `pm` both owners, each of whom has activated D once, are counted on a
third version: one run, voters Alice and Carol, stamp Bob alone (V2's creator). -/
theorem pointer_movers_vote :
    runs z0 [.edit (pp 1) 0 60, .request (pp 2) 1 0 0 100, .vote (pp 1) 0 true,
      .run (pp 2) 1 0 0 (some 0) false] = 1 ∧
    runs z0 pm = 1 ∧ (ex z0 pm).log.map Done.voters = [[pp 1, pp 3]] ∧ (ex z0 pm).rqs.map Rq.authors = [[2, 2]] := by
  decide

/-- Control (the pre-ruling stamp, the target's writers among the authors): the same `pm` runs nothing, the stamp is
Bob, Carol and Alice (D's writers) and Bob: two owners can never satisfy four eyes once each has activated. -/
theorem writers_stamp_breaks :
    runs { z0 with writersStamp := true } pm = 0 ∧
    (ex { z0 with writersStamp := true } pm).rqs.map Rq.authors = [[2, 3, 1, 2]] ∧
    runs { z0 with writersStamp := true } [.edit (pp 1) 0 60, .request (pp 2) 1 0 0 100, .vote (pp 1) 0 true,
      .run (pp 2) 1 0 0 (some 0) false] = 0 := by
  decide

/-- **writer_row_refuses** (the lead's ruling on M1; acceptance: a CRUD target whose own state is the content applied).
Carol writes order A, the agent of Alice asks a refund of 500 on it, Carol votes. Under policy 3 (the writer row) her
vote counts nothing and the run is refused, while Alice's vote, not a writer, passes; under policy 0 (no such row) the
mechanism adds no rule and Carol's vote counts. -/
theorem writer_row_refuses :
    runs z0 [.policy 3, .edit (pp 3) 1 500, .request agent 2 1 500 100, .vote (pp 3) 0 true,
      .run agent 2 1 500 (some 0) false] = 0 ∧
    runs z0 [.policy 3, .edit (pp 3) 1 500, .request agent 2 1 500 100, .vote (pp 1) 0 true,
      .run agent 2 1 500 (some 0) false] = 1 ∧
    runs z0 [.edit (pp 3) 1 500, .request agent 2 1 500 100, .vote (pp 3) 0 true,
      .run agent 2 1 500 (some 0) false] = 1 := by
  decide

/-- Control (M2: the snapshot half of `activation_binds_snapshot` rests on refusing a write of a version): with
rewrites accepted, Bob asks to activate V0 (content 50), Alice approves, V0 is rewritten to 99, and the run puts 99 in
force; the request named 50. z0 refuses the rewrite and runs 50. -/
theorem snapshot_breaks :
    runs { z0 with rewrites := true } (fe ++ [.rewrite 0 99, .run (pp 2) 1 0 0 (some 0) false]) = 1 ∧
    (ex { z0 with rewrites := true } (fe ++ [.rewrite 0 99, .run (pp 2) 1 0 0 (some 0) false])).log.map Done.named =
      [[some ⟨pp 3, 99⟩]] ∧
    (ex { z0 with rewrites := true } (fe ++ [.rewrite 0 99])).rqs.map Rq.named = [[some ⟨pp 3, 50⟩]] ∧
    (ex z0 (fe ++ [.rewrite 0 99, .run (pp 2) 1 0 0 (some 0) false])).log.map Done.named = [[some ⟨pp 3, 50⟩]] := by
  decide

/-- Control (F5, the creators of the named Immutable records are authors; adversary H1): without them, Carol creates
V0, Bob asks to activate it, Carol approves her own content and it is put in force: four eyes is void. -/
theorem creator_door_breaks :
    runs { z0 with creators := false } [.request (pp 2) 1 0 0 100, .vote (pp 3) 0 true,
      .run (pp 2) 1 0 0 (some 0) false] = 1 ∧
    runs z0 [.request (pp 2) 1 0 0 100, .vote (pp 3) 0 true, .run (pp 2) 1 0 0 (some 0) false] = 0 := by
  decide

/-- Control (an approval never replaces the scope or the policy): if an approved request stood in for them, Dan, whose
token has no scope and whom the policy does not let refund, refunds with Alice's vote. -/
theorem bypass_breaks :
    runs { z0 with bypass := true } [.request (pp 4) 2 1 500 100, .vote (pp 1) 0 true,
      .run (pp 4) 2 1 500 (some 0) false] = 1 ∧
    runs z0 [.request (pp 4) 2 1 500 100, .vote (pp 1) 0 true, .run (pp 4) 2 1 500 (some 0) false] = 0 := by
  decide

end Z0laws.ApprovalRequest

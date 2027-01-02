module

public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Outcomes of eligible event deliveries

A key is the event id and the version tagged at the write (the tags of FlowTrigger).
The event fixes the record and the version fixes the flow. Admission and permission
to read the input are upstream. A run is named here by its creating pair. The list
counts creations, so a second creation under the same key would be observable.
Phase changes abstract the run machine. Other starts can be present in the initial
live set. This model concerns a fixed limit during a race.

PostgreSQL and Go conformance tests
* Use one durable UNIQUE (event_id, flow_version_id) with both columns non-null
  across both outcomes. Look it up before reconsidering the input or the limit.
  Keep the run trigger key unique too. Keep a minimal outcome after detail purge
  until even an expired lease holder or manual retry of a dead message cannot
  deliver again. Without a bound keep it indefinitely.
* In one SERIALIZABLE transaction read the pair, the tagged version's flow,
  the limit, eligible input and live predicate across versions. Atomically insert
  the outcome and, only for a start, its run with the copied limit. Include all
  competing writers in the serial order. Keep the partial unique index on
  (flow_id, record_id) for undeleted limited runs in the four live phases.
  Race duplicate deliveries, distinct events and a concurrent end in both orders.
* On serialization failure, disconnect or other conflict roll back and retry
  the whole transaction with a fresh snapshot. Never infer a skip from a 409.
  Lose the commit reply both before and after durability and retry the same key.
  The serial model assumes atomic commits and makes no progress guarantee.
-/

@[expose] public section

namespace Z0laws.FlowDelivery

abbrev Key := Nat × Nat

structure Policy where
  flow : Nat → Nat
  record : Nat → Nat
  limited : Nat → Bool

def scope (p : Policy) (k : Key) := (p.flow k.2, p.record k.1)

inductive Phase | running | paused | incident | compensating | ended
  deriving DecidableEq

inductive Outcome | started | skippedLive
  deriving DecidableEq

structure DB where
  result : Key → Option Outcome
  detail : Key → Option Nat
  runs : List Key
  phase : Key → Phase

def empty : DB := ⟨fun _ => none, fun _ => none, [], fun _ => .ended⟩

def busy (p : Policy) (s : DB) (k : Key) :=
  s.runs.any fun j => scope p j == scope p k && s.phase j != .ended

structure Receipt where
  db : DB
  answer : Outcome
  made : Bool

/-- A successful transaction at its place in the serial order. The old handler
acknowledges a live conflict with no durable skip (`remember = false`). -/
def deliver (p : Policy) (s : DB) (k : Key) (t : Nat) (remember := true) : Receipt :=
  match s.result k with
  | some a => ⟨s, a, false⟩
  | none =>
    let save := fun a => { s with result := Function.update s.result k (some a),
                                   detail := Function.update s.detail k (some t) }
    if p.limited (p.flow k.2) && busy p s k then
      ⟨if remember then save .skippedLive else s, .skippedLive, false⟩
    else
      ⟨{ save .started with runs := k :: s.runs, phase := Function.update s.phase k .running },
       .started, true⟩

inductive Fault | serialization | disconnected | conflict | lostBeforeCommit
  deriving DecidableEq

inductive Attempt | abort (why : Fault) | lostAfterCommit | confirmed

/-- A missing reply requests another delivery, including on an ambiguous commit. -/
def attempt (p : Policy) (s : DB) (k : Key) (t : Nat) : Attempt → DB × Option Outcome
  | .abort _ => (s, none)
  | .lostAfterCommit => ((deliver p s k t).db, none)
  | .confirmed => ((deliver p s k t).db, some (deliver p s k t).answer)

inductive Action
  | post (k : Key) (t : Nat) (a : Attempt)
  | move (k : Key) (phase : Phase)
  | purge (k : Key)

def step (p : Policy) (s : DB) : Action → DB
  | .post k t a => (attempt p s k t a).1
  | .move k phase => { s with phase := Function.update s.phase k phase }
  | .purge k => { s with detail := Function.update s.detail k none }

/-- One outbox job. A confirmed reply finishes the job. A missing reply
keeps its exact pair pending. The control drops a conflicting delivery. -/
inductive Job
  | pending (key : Key)
  | done (answer : Outcome)
  | dropped
  deriving DecidableEq

structure Runner where
  db : DB
  job : Job

def work (p : Policy) (r : Runner) (t : Nat) (a : Attempt) (dropConflict := false) : Runner :=
  match r.job with
  | .pending k =>
    let (db, reply) := attempt p r.db k t a
    match reply with
    | some answer => ⟨db, .done answer⟩
    | none =>
      match a with
      | .abort .conflict => ⟨db, if dropConflict then .dropped else .pending k⟩
      | _ => ⟨db, .pending k⟩
  | _ => r

/-- Other transactions can commit before the worker gets the job again. -/
def between (p : Policy) (r : Runner) (xs : List Action) : Runner :=
  { r with db := xs.foldl (step p) r.db }

variable (p : Policy) (s : DB) (k : Key) (t : Nat)

/-- Each committed reply has a durable outcome. Only a fresh start adds a run. -/
theorem recorded :
    (deliver p s k t).db.result k = some (deliver p s k t).answer ∧
    ((deliver p s k t).made = true ↔ s.result k = none ∧ (deliver p s k t).answer = .started) ∧
    (deliver p s k t).db.runs =
      if (deliver p s k t).made then k :: s.runs else s.runs := by
  unfold deliver
  split <;> split_ifs <;> simp_all

/-- "A skip is written only where a live run was seen in the transaction that writes it."
The converse ensures a live conflict really does persist the skip. -/
theorem skip_iff_live (h : s.result k = none) :
    (deliver p s k t).db.result k = some .skippedLive ↔
      p.limited (p.flow k.2) = true ∧ ∃ j ∈ s.runs, scope p j = scope p k ∧ s.phase j ≠ .ended := by
  simp only [deliver, h]
  split <;> simp_all [busy]

/-- "Each pair has at most one final outcome ... and it never changes."
Includes arbitrary phase changes, detail removal and retries of any keys. -/
theorem replay (a : Outcome) (h : s.result k = some a) (xs : List Action) :
    let later := xs.foldl (step p) s
    later.result k = some a ∧ deliver p later k t = ⟨later, a, false⟩ := by
  suffices keep : (xs.foldl (step p) s).result k = some a from
    ⟨keep, by simp [deliver, keep]⟩
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases x with
    | move | purge => exact h
    | post j u b =>
      cases b with
      | abort => exact h
      | _ =>
        change (deliver p s j u).db.result k = some a
        by_cases he : k = j
        · subst j
          simp [deliver, h]
        · unfold deliver
          split <;> try split
          all_goals simp [he, h]

/-- "‘started’ and ‘skipped’ shut each other out under concurrent deliveries of one pair."
Either worker can be first, including one whose commit reply was lost. -/
theorem same_pair (u : Nat) (xs : List Action) :
    let first := deliver p s k t
    let later := xs.foldl (step p) first.db
    deliver p later k u = ⟨later, first.answer, false⟩ := by
  exact (replay p _ k u _ (recorded p s k t).1 xs).2

/-- "Two events of one record that race give one start at most."
No intervening end. The first start itself blocks the second in either serial order. -/
theorem one_start (j : Key) (u : Nat) (hs : scope p k = scope p j)
    (hl : p.limited (p.flow j.2) = true) (hm : (deliver p s k t).made = true) :
    (deliver p (deliver p s k t).db j u).made = false := by
  unfold deliver at hm ⊢
  cases hk : s.result k <;> simp [hk] at hm ⊢
  split_ifs at hm with h
  simp [h]
  by_cases he : j = k
  · subst j
    simp
  simp [he, hl, busy, hs]
  split <;> simp

/-- "With the limit off, two events give two runs." Both keys are fresh. -/
theorem two_starts (j : Key) (u : Nat) (hne : j ≠ k) (hk : s.result k = none)
    (hj : s.result j = none) (hl : p.limited (p.flow k.2) = false) (hs : scope p k = scope p j) :
    (deliver p (deliver p s k t).db j u).db.runs = j :: k :: s.runs := by
  have he : p.flow k.2 = p.flow j.2 := congrArg Prod.fst hs
  simp [deliver, hk, hl, hne, hj, ← he]

/-- "A fault that passes ... writes no outcome, and the event is tried again."
An abort leaves the same pair pending. Its next confirmed attempt uses the new
snapshot. A lost reply after commit also leaves the job pending, but its retry
finds the committed outcome. Scheduling the next attempt is external. -/
theorem retry (f : Fault) (u : Nat) (xs : List Action) :
    let job : Runner := ⟨s, .pending k⟩
    let aborted := work p job t (.abort f)
    let lost := work p job t .lostAfterCommit
    let fresh := deliver p (xs.foldl (step p) s) k u
    let committed := deliver p s k t
    aborted = job ∧
    work p (between p aborted xs) u .confirmed = ⟨fresh.db, .done fresh.answer⟩ ∧
    lost = ⟨committed.db, .pending k⟩ ∧
    work p (between p lost xs) u .confirmed =
      ⟨xs.foldl (step p) committed.db, .done committed.answer⟩ := by
  have ha : work p ⟨s, .pending k⟩ t (.abort f) = ⟨s, .pending k⟩ := by cases f <;> rfl
  intro job aborted lost fresh committed
  refine ⟨ha, ?_, rfl, ?_⟩
  · unfold aborted job
    rw [ha]
    rfl
  · simp only [lost, job, committed, work, between, attempt, same_pair p s k t u xs]

def limited : Policy := ⟨fun _ => 4, fun _ => 9, fun _ => true⟩
def a : Key := (0, 2)
def b : Key := (1, 2)
def live := (deliver limited empty a 10).db

/-- Deliver the second event, end the first run, optionally erase detail or
the entire key, then redeliver. Observe the two replies and the actual run list. -/
def trace (remember purge erase : Bool) : Outcome × Outcome × List Key :=
  let first := deliver limited live b 11 remember
  let ended := step limited first.db (.move a .ended)
  let clean := if purge then step limited ended (.purge b) else ended
  let db := if erase then { clean with result := Function.update clean.result b none } else clean
  let last := deliver limited db b 12 remember
  (first.answer, last.answer, last.db.runs)

/-- "A starts, B finds a live run and starts none, A ends, B is delivered again and starts a run, late."
Erasing the key reproduces the fault even after recording the skip. -/
theorem late_start :
    trace false false false = (.skippedLive, .started, [b, a]) ∧
    trace true true true = (.skippedLive, .started, [b, a]) ∧
    trace true true false = (.skippedLive, .skippedLive, [a]) := by
  decide +kernel

example : (deliver limited live b 11).db.result b = some .skippedLive :=
  (skip_iff_live limited live b 11 (by rfl)).2 ⟨rfl, a, by simp [live, deliver, empty, busy], rfl, by decide +kernel⟩

example : (deliver limited live b 11).made = false :=
  one_start limited empty a 10 b 11 rfl rfl rfl

example : let off := { limited with limited := fun _ => false }
    (deliver off (deliver off empty a 10).db b 11).db.runs = [b, a] :=
  two_starts _ empty a 10 b 11 (by decide +kernel) rfl rfl rfl rfl

-- The same event under another tagged version has its own outcome.
example : (deliver limited live (0, 3) 11).answer = .skippedLive ∧
    (deliver limited live a 11).answer = .started := by decide +kernel

-- Two independent reads of the empty snapshot would both authorize a start.
example : (deliver limited empty a 10).made ∧ (deliver limited empty b 11).made ∧
    ¬ (deliver limited live b 11).made := by decide +kernel

-- The runner has no reply after either kind of disconnect. A post-commit
-- failure leaves an observable outcome, even if an end precedes the retry.
example : (attempt limited live b 11 (.abort .disconnected)).1.result b = none ∧
    (attempt limited live b 11 .lostAfterCommit).1.result b = some .skippedLive ∧
    (attempt limited empty a 10 .lostAfterCommit).1.runs = [a] := by decide +kernel

example : let db := (deliver limited live b 11).db
    let later := [Action.move a .paused, .move a .incident, .move a .compensating,
      .move a .ended, .purge b, .post (2, 2) 20 .confirmed].foldl (step limited) db
    db.detail b = some 11 ∧ later.detail b = none ∧
    (deliver limited later b 30).answer = .skippedLive ∧
    (deliver limited later a 30).made = false := by decide +kernel

-- Blocking must include every live phase, and end releases the record.
example : let reply := fun phase => (deliver limited (step limited live (.move a phase)) b 11).answer
    [Phase.running, .paused, .incident, .compensating, .ended].map reply =
      [.skippedLive, .skippedLive, .skippedLive, .skippedLive, .started] := by decide +kernel

-- The partial index spans versions, but never blocks another record or flow.
example : let p : Policy := ⟨fun v => v / 2, fun ev => ev / 2, fun _ => true⟩
    let db := (deliver p empty a 10).db
    (deliver p db (1, 3) 11).answer = .skippedLive ∧
    (deliver p db (2, 3) 11).made ∧ (deliver p db (1, 4) 11).made := by decide +kernel

-- The database rolls back a conflict while a run is live. No skip was
-- committed, so a retry after the end must be able to start. Acknowledging
-- the conflict loses that start, even if a second worker polls the job.
def retryAfterEnd (drop : Bool) : Runner :=
  let failed := work limited ⟨live, .pending b⟩ 11 (.abort .conflict) drop
  work limited (between limited failed [.move a .ended]) 12 .confirmed

example : (retryAfterEnd false).db.runs = [b, a] ∧
    (retryAfterEnd false).job = .done .started ∧
    (retryAfterEnd true).db.runs = [a] ∧ (retryAfterEnd true).job = .dropped := by
  decide +kernel

end Z0laws.FlowDelivery

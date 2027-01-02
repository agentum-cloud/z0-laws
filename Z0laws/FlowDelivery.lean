module

public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Outcomes of eligible event deliveries

A key is the event id and the version tagged at the write (the tags of FlowTrigger).
The event fixes the record and the version fixes the flow. Admission is upstream.
For a fresh pair, first ask whether the flow may read the record, then whether
the record matches, then whether a run is live if the limit applies.
Denial records `unread`. If the flow may read the record but the criteria are
false when a date is due, the delivery records `notMatched`. Neither a later
grant nor an edit reopens the pair.

A run is named here by its creating pair. The list counts creations, so a
second creation under the same key would be observable.
Phase changes abstract the run machine. Other starts can be present in the initial
live set. This model concerns a fixed limit during a race.

The laws concern a serial order of atomic commits. The unique key for each
pair and the partial unique index for live runs are database conformance
requirements. No theorem assumes either index or proves concurrent isolation.

PostgreSQL and Go conformance tests
* Use one durable UNIQUE (event_id, flow_version_id) with both columns non-null
  across all four outcomes. Look it up before reconsidering the input or the limit.
  Keep the run trigger key unique too. Keep a minimal outcome after detail purge
  until even an expired lease holder or manual retry of a dead message cannot
  deliver again. Without a bound keep it indefinitely.
* In one SERIALIZABLE transaction look up the pair. For a fresh pair check
  whether the tagged version's flow may read the record. If allowed, test
  the criteria. Only on a match check the limit and live predicate across
  versions. Atomically insert the outcome and, only for a start, its run
  with the copied limit. Include all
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

/-- `allowed` means readable and matching. Only a readable record can yield `noMatch`. -/
inductive Access | allowed | denied | noMatch
  deriving DecidableEq

inductive Outcome | started | skippedLive | unread | notMatched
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
leaves no outcome for a mismatch or live conflict (`remember = false`). -/
def deliver (p : Policy) (s : DB) (k : Key) (t : Nat) (access : Access)
    (remember := true) : Receipt :=
  match s.result k with
  | some a => ⟨s, a, false⟩
  | none =>
    let save := fun a => { s with result := Function.update s.result k (some a),
                                   detail := Function.update s.detail k (some t) }
    if access = .denied then
      ⟨save .unread, .unread, false⟩
    else if access = .noMatch then
      ⟨if remember then save .notMatched else s, .notMatched, false⟩
    else if p.limited (p.flow k.2) && busy p s k then
      ⟨if remember then save .skippedLive else s, .skippedLive, false⟩
    else
      ⟨{ save .started with runs := k :: s.runs, phase := Function.update s.phase k .running },
       .started, true⟩

inductive Fault | serialization | disconnected | conflict | lostBeforeCommit
  deriving DecidableEq

inductive Attempt | abort (why : Fault) | lostAfterCommit | confirmed

/-- A missing reply requests another delivery, including on an ambiguous commit. -/
def attempt (p : Policy) (s : DB) (k : Key) (t : Nat) (access : Access) : Attempt → DB × Option Outcome
  | .abort _ => (s, none)
  | .lostAfterCommit => ((deliver p s k t access).db, none)
  | .confirmed => ((deliver p s k t access).db, some (deliver p s k t access).answer)

inductive Action
  | post (k : Key) (t : Nat) (access : Access) (a : Attempt)
  | move (k : Key) (phase : Phase)
  | purge (k : Key)

def step (p : Policy) (s : DB) : Action → DB
  | .post k t access a => (attempt p s k t access a).1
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

def work (p : Policy) (r : Runner) (t : Nat) (access : Access) (a : Attempt) (dropConflict := false) : Runner :=
  match r.job with
  | .pending k =>
    let (db, reply) := attempt p r.db k t access a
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

variable (p : Policy) (s : DB) (k : Key) (t : Nat) (access : Access)

/-- Each committed reply has a durable outcome. Only a fresh start adds a run. -/
theorem recorded :
    (deliver p s k t access).db.result k = some (deliver p s k t access).answer ∧
    ((deliver p s k t access).made = true ↔ s.result k = none ∧ (deliver p s k t access).answer = .started) ∧
    (deliver p s k t access).db.runs =
      if (deliver p s k t access).made then k :: s.runs else s.runs := by
  unfold deliver
  split <;> split_ifs <;> simp_all

/-- A fresh denial records a final outcome even when the record is busy. -/
theorem unread_iff_denied (h : s.result k = none) :
    (deliver p s k t access).db.result k = some .unread ↔ access = .denied := by
  simp only [deliver, h]
  split_ifs <;> simp_all

/-- A fresh mismatch is final even when the record is busy. -/
theorem notMatched_iff_noMatch (h : s.result k = none) :
    (deliver p s k t access).db.result k = some .notMatched ↔ access = .noMatch := by
  simp only [deliver, h]
  split_ifs <;> simp_all

/-- A fresh pair is skipped exactly when the record is readable, matches
and the limit blocks a start in this transaction. -/
theorem skip_iff_live (h : s.result k = none) :
    (deliver p s k t access).db.result k = some .skippedLive ↔
      access = .allowed ∧ p.limited (p.flow k.2) = true ∧
        ∃ j ∈ s.runs, scope p j = scope p k ∧ s.phase j ≠ .ended := by
  cases access with
  | denied | noMatch => simp [deliver, h]
  | allowed =>
    simp only [deliver, h, reduceCtorEq, ite_false]
    split <;> simp_all [busy]

/-- In any history from empty, each pair creates at most one run. Only
`started` has a run. -/
theorem history (xs : List Action) :
    let d := xs.foldl (step p) empty
    d.runs.Nodup ∧ ∀ k, k ∈ d.runs ↔ d.result k = some .started := by
  let valid := fun d : DB => d.runs.Nodup ∧ ∀ k, k ∈ d.runs ↔ d.result k = some .started
  suffices keep : ∀ d, valid d → valid (xs.foldl (step p) d) from
    keep empty (by simp [valid, empty])
  induction xs with
  | nil => intro d h; exact h
  | cons x xs ih =>
    intro d h
    apply ih
    cases x with
    | move | purge => exact h
    | post k t access a =>
      suffices hd : valid (deliver p d k t access).db by
        cases a with
        | abort => exact h
        | _ => exact hd
      unfold deliver
      cases hk : d.result k with
      | some => exact h
      | none =>
        have nk : k ∉ d.runs := by simp [h.2 k, hk]
        simp only
        split_ifs <;> refine ⟨by simp [nk, h.1], fun j => ?_⟩
        all_goals
          by_cases e : j = k
          · subst j; simp [nk]
          · simp [e, h.2 j]

/-- "Each pair has at most one final outcome ... and it never changes."
Includes edits, permission changes, phase changes, detail removal and retries of any keys. -/
theorem replay (a : Outcome) (h : s.result k = some a) (xs : List Action) :
    let later := xs.foldl (step p) s
    later.result k = some a ∧ deliver p later k t access = ⟨later, a, false⟩ := by
  suffices keep : (xs.foldl (step p) s).result k = some a from
    ⟨keep, by simp [deliver, keep]⟩
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases x with
    | move | purge => exact h
    | post j u perm b =>
      cases b with
      | abort => exact h
      | _ =>
        change (deliver p s j u perm).db.result k = some a
        by_cases he : k = j
        · subst j
          simp [deliver, h]
        · unfold deliver
          split
          · exact h
          · split_ifs <;> simp [he, h]

/-- The first commit fixes the reply even if it was lost and the next worker
sees different read permission or different criteria results. -/
theorem same_pair (u : Nat) (next : Access) (xs : List Action) :
    let first := deliver p s k t access
    let later := xs.foldl (step p) first.db
    deliver p later k u next = ⟨later, first.answer, false⟩ := by
  exact (replay p _ k u next _ (recorded p s k t access).1 xs).2

private theorem no_run (before after : List Action) (a : Outcome) (ha : a ≠ .started)
    (h : (deliver p (before.foldl (step p) empty) k t access).db.result k = some a) :
    let first := deliver p (before.foldl (step p) empty) k t access
    let later := after.foldl (step p) first.db
    later.result k = some a ∧ k ∉ later.runs := by
  intro first later
  have keep : later.result k = some a := (replay p _ k t .allowed a h after).1
  have hist := history p (before ++ .post k t access .confirmed :: after)
  rw [List.foldl_append, List.foldl_cons] at hist
  have runs : k ∈ later.runs ↔ later.result k = some .started := hist.2 k
  exact ⟨keep, by simp [runs, keep, ha]⟩

/-- Once a fresh pair commits a denied read, no later grant can give it a run. -/
theorem unread_no_run (before after : List Action)
    (h : (before.foldl (step p) empty).result k = none) :
    let first := deliver p (before.foldl (step p) empty) k t .denied
    let later := after.foldl (step p) first.db
    later.result k = some .unread ∧ k ∉ later.runs :=
  no_run p k t .denied before after .unread (by decide)
    ((unread_iff_denied p _ k t .denied h).2 rfl)

/-- Once a fresh pair commits a mismatch, no later edit can give it a run. -/
theorem notMatched_no_run (before after : List Action)
    (h : (before.foldl (step p) empty).result k = none) :
    let first := deliver p (before.foldl (step p) empty) k t .noMatch
    let later := after.foldl (step p) first.db
    later.result k = some .notMatched ∧ k ∉ later.runs :=
  no_run p k t .noMatch before after .notMatched (by decide)
    ((notMatched_iff_noMatch p _ k t .noMatch h).2 rfl)

private theorem stays_live (xs : List Action) (hx : Action.move k .ended ∉ xs)
    (hr : k ∈ s.runs) (hp : s.phase k ≠ .ended) :
    let d := xs.foldl (step p) s
    k ∈ d.runs ∧ d.phase k ≠ .ended := by
  induction xs generalizing s with
  | nil => exact ⟨hr, hp⟩
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.foldl_cons]
    suffices h : k ∈ (step p s x).runs ∧ (step p s x).phase k ≠ .ended from
      ih _ hx.2 h.1 h.2
    cases x with
    | purge => exact ⟨hr, hp⟩
    | move i q =>
      refine ⟨hr, ?_⟩
      by_cases e : k = i
      · subst i
        have ne : q ≠ .ended := by rintro rfl; exact hx.1 rfl
        simpa [step] using ne
      · simpa [step, e] using hp
    | post i v perm a =>
      suffices hd : k ∈ (deliver p s i v perm).db.runs ∧
          (deliver p s i v perm).db.phase k ≠ .ended by
        cases a with
        | abort => exact ⟨hr, hp⟩
        | _ => exact hd
      unfold deliver
      split
      · exact ⟨hr, hp⟩
      · simp only
        split_ifs <;> try exact ⟨hr, hp⟩
        by_cases e : k = i <;> simp [e, hr, hp]

/-- A start blocks any limited delivery in the same scope after arbitrary
intervening actions, provided the first run has not ended. -/
theorem one_start (j : Key) (u : Nat) (next : Access) (xs : List Action)
    (hs : scope p k = scope p j) (hl : p.limited (p.flow j.2) = true)
    (hm : (deliver p s k t access).made = true) (hx : Action.move k .ended ∉ xs) :
    (deliver p (xs.foldl (step p) (deliver p s k t access).db) j u next).made = false := by
  have r := recorded p s k t access
  have hr : k ∈ (deliver p s k t access).db.runs := by rw [r.2.2, hm]; simp
  have hp : (deliver p s k t access).db.phase k ≠ .ended := by
    have hn := (r.2.1.1 hm).1
    simp only [deliver, hn] at hm ⊢
    split_ifs at hm ⊢
    simp_all
  obtain ⟨mem, active⟩ := stays_live p _ k xs hx hr hp
  have hb : busy p (xs.foldl (step p) (deliver p s k t access).db) j = true := by
    simp only [busy, List.any_eq_true]
    exact ⟨k, mem, by simp [hs, active]⟩
  generalize xs.foldl (step p) (deliver p s k t access).db = d at hb ⊢
  cases next <;> cases hd : d.result j <;> simp [deliver, hd, hl, hb]

/-- "With the limit off, two events give two runs." Both pairs are fresh, readable and matching. -/
theorem two_starts (j : Key) (u : Nat) (hne : j ≠ k) (hk : s.result k = none)
    (hj : s.result j = none) (hl : p.limited (p.flow k.2) = false) (hs : scope p k = scope p j) :
    (deliver p (deliver p s k t .allowed).db j u .allowed).db.runs = j :: k :: s.runs := by
  have he : p.flow k.2 = p.flow j.2 := congrArg Prod.fst hs
  simp [deliver, hk, hl, hne, hj, ← he]

/-- "A fault that passes ... writes no outcome, and the event is tried again."
An abort leaves the same pair pending. Its next confirmed attempt uses the new
snapshot. A lost reply after commit also leaves the job pending, but its retry
finds the committed outcome. Scheduling the next attempt is external. -/
theorem retry (f : Fault) (u : Nat) (next : Access) (xs : List Action) :
    let job : Runner := ⟨s, .pending k⟩
    let aborted := work p job t access (.abort f)
    let lost := work p job t access .lostAfterCommit
    let fresh := deliver p (xs.foldl (step p) s) k u next
    let committed := deliver p s k t access
    aborted = job ∧
    work p (between p aborted xs) u next .confirmed = ⟨fresh.db, .done fresh.answer⟩ ∧
    lost = ⟨committed.db, .pending k⟩ ∧
    work p (between p lost xs) u next .confirmed =
      ⟨xs.foldl (step p) committed.db, .done committed.answer⟩ := by
  have ha : work p ⟨s, .pending k⟩ t access (.abort f) = ⟨s, .pending k⟩ := by cases f <;> rfl
  intro job aborted lost fresh committed
  refine ⟨ha, ?_, rfl, ?_⟩
  · unfold aborted job
    rw [ha]
    rfl
  · simp only [lost, job, committed, work, between, attempt, same_pair p s k t access u next xs]

def limited : Policy := ⟨fun _ => 4, fun _ => 9, fun _ => true⟩
def a : Key := (0, 2)
def b : Key := (1, 2)
def live := (deliver limited empty a 10 .allowed).db

/-- Deliver the second event, end the first run, optionally erase detail or
the entire key, then redeliver. Observe the two replies and the actual run list. -/
def trace (remember purge erase : Bool) : Outcome × Outcome × List Key :=
  let first := deliver limited live b 11 .allowed remember
  let ended := step limited first.db (.move a .ended)
  let clean := if purge then step limited ended (.purge b) else ended
  let db := if erase then { clean with result := Function.update clean.result b none } else clean
  let last := deliver limited db b 12 .allowed remember
  (first.answer, last.answer, last.db.runs)

/-- "A starts, B finds a live run and starts none, A ends, B is delivered again and starts a run, late."
Erasing the key reproduces the fault even after recording the skip. -/
theorem late_start :
    trace false false false = (.skippedLive, .started, [b, a]) ∧
    trace true true true = (.skippedLive, .started, [b, a]) ∧
    trace true true false = (.skippedLive, .skippedLive, [a]) := by
  decide +kernel

/-- The date fails its criteria when due. An edit makes the same pair match on retry. -/
def dateTrace (remember : Bool) : Option Outcome × Outcome × List Key :=
  let due := deliver limited empty a 10 .noMatch remember
  let retry := deliver limited due.db a 11 .allowed remember
  (due.db.result a, retry.answer, retry.db.runs)

/-- Leaving no outcome starts the run late. Remembering the mismatch prevents it. -/
theorem late_start_after_edit :
    dateTrace false = (none, .started, [a]) ∧
    dateTrace true = (some .notMatched, .notMatched, []) := by
  decide +kernel

example : (deliver limited live b 11 .allowed).db.result b = some .skippedLive :=
  (skip_iff_live limited live b 11 .allowed (by rfl)).2
    ⟨rfl, rfl, a, by simp [live, deliver, empty, busy], rfl, by decide +kernel⟩

example : let xs := [Action.move a .paused, .purge a, .post (2, 2) 11 .allowed .confirmed]
    (deliver limited (xs.foldl (step limited) live) b 12 .allowed).made = false := by
  intro xs
  exact one_start limited empty a 10 .allowed b 12 .allowed xs rfl rfl rfl (by simp [xs])

-- A denied read wins even with a live run. A lost reply, purge, end and
-- later grant still leave the pair without a run.
example : let db := (attempt limited live b 11 .denied .lostAfterCommit).1
    let later := [Action.purge b, .move a .ended, .post b 12 .allowed .confirmed].foldl
      (step limited) db
    db.result b = some .unread ∧ later.result b = some .unread ∧
    (deliver limited later b 13 .allowed).answer = .unread ∧ later.runs = [a] := by
  decide +kernel

example : let off := { limited with limited := fun _ => false }
    (deliver off (deliver off empty a 10 .allowed).db b 11 .allowed).db.runs = [b, a] :=
  two_starts _ empty a 10 b 11 (by decide +kernel) rfl rfl rfl rfl

-- The same event under another tagged version has its own outcome.
example : (deliver limited live (0, 3) 11 .allowed).answer = .skippedLive ∧
    (deliver limited live a 11 .denied).answer = .started := by decide +kernel

-- Two independent reads of the empty snapshot would both authorize a start.
example : (deliver limited empty a 10 .allowed).made ∧ (deliver limited empty b 11 .allowed).made ∧
    ¬ (deliver limited live b 11 .allowed).made := by decide +kernel

-- The runner has no reply after either kind of disconnect. A post-commit
-- failure leaves an observable outcome, even if an end precedes the retry.
example : (attempt limited live b 11 .allowed (.abort .disconnected)).1.result b = none ∧
    (attempt limited live b 11 .allowed .lostAfterCommit).1.result b = some .skippedLive ∧
    (attempt limited empty a 10 .allowed .lostAfterCommit).1.runs = [a] := by decide +kernel

example : let db := (deliver limited live b 11 .allowed).db
    let later := [Action.move a .paused, .move a .incident, .move a .compensating,
      .move a .ended, .purge b, .post (2, 2) 20 .allowed .confirmed].foldl (step limited) db
    db.detail b = some 11 ∧ later.detail b = none ∧
    (deliver limited later b 30 .allowed).answer = .skippedLive ∧
    (deliver limited later a 30 .allowed).made = false := by decide +kernel

-- Blocking must include every live phase, and end releases the record.
example : let reply := fun phase => (deliver limited (step limited live (.move a phase)) b 11 .allowed).answer
    [Phase.running, .paused, .incident, .compensating, .ended].map reply =
      [.skippedLive, .skippedLive, .skippedLive, .skippedLive, .started] := by decide +kernel

-- The partial index spans versions, but never blocks another record or flow.
example : let p : Policy := ⟨fun v => v / 2, fun ev => ev / 2, fun _ => true⟩
    let db := (deliver p empty a 10 .allowed).db
    (deliver p db (1, 3) 11 .allowed).answer = .skippedLive ∧
    (deliver p db (2, 3) 11 .allowed).made ∧ (deliver p db (1, 4) 11 .allowed).made := by decide +kernel

-- The database rolls back a conflict while a run is live. No skip was
-- committed, so a retry after the end must be able to start. Acknowledging
-- the conflict loses that start, even if a second worker polls the job.
def retryAfterEnd (drop : Bool) : Runner :=
  let failed := work limited ⟨live, .pending b⟩ 11 .allowed (.abort .conflict) drop
  work limited (between limited failed [.move a .ended]) 12 .allowed .confirmed

example : (retryAfterEnd false).db.runs = [b, a] ∧
    (retryAfterEnd false).job = .done .started ∧
    (retryAfterEnd true).db.runs = [a] ∧ (retryAfterEnd true).job = .dropped := by
  decide +kernel

end Z0laws.FlowDelivery

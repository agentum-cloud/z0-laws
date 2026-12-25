import Mathlib.Tactic
import Z0laws.FlowTrigger
import Z0laws.Outbox

/-!
# FlowAt: the date trigger makes the run of every due date, whatever the lag of the write that set it (story W5-D)

Source: plan `tools/briefs/plan-w5-d.md` of the hub ("The defect, exactly", "Mechanism", "Lean phase"). The defect: the
scan of an `at` trigger lists the dues in (cursor, now] and, as a second window, the records stamped after
`cursor - RetryBudget`. A write W is stamped at its first try and visible at its commit: a W that commits more than the
budget after its stamp, with a due the cursor has already passed, never has a run (control `lookback_misses`). A W that
began before the activation A and commits after it and after the scan's first listing is not tagged (its `Match` read
`flows` before A) and is not listed (it was not committed) (control `snapshot_page_misses`).

The mechanism modelled. (1) A watched write leaves an outbox row in its own transaction, tagged when its `Match`, at the
write's snapshot, saw the flow active and the due is after the activation (no row for a delete or a null due).
(2) A pass PATCHes `scan_reach := max(reach, now)`, then lists (cursor, now], the cursor starting at `activated_at`,
then PATCHes `scanned_until`; both live in the `flow_scans` row of the `at` version (engine-only, one row per version, in a
table of its own, not in `flows`; Go creates the row on the version's first pass, the model's `activate` starts the
cursor at `a`: equivalent, a missing row reads as the cursor at `activated_at`). (3) The delivery of a row reads the record, the reach and the activation, and creates the
run when `activation < d ≤ reach`; no clock. (4) Pages read at `SERIALIZABLE READ ONLY`. A due is covered only when
`activation < d` (lead ruling 2026-12-14, plan's last section): one half-open interval (activated_at, ...] on both
paths; the activation instant itself makes no run (control `nonstrict_one_path`).

Model. One flow, one resource, one activation. A history is the list of steps in real-time order; a transaction's
snapshot and its commit are two points of it. Steps: `begin w s` (W's first statement: its snapshot, the `Match` reads
whether the flow is active there; `s` its `updated_at` stamp), `commit w r d` (W commits: record `r` gets due `d`,
`none` a delete or a null due; with its row when tagged; a commit of a W that never began or already committed changes
nothing), `activate a` (A commits: `activated_at = a`, the cursor starts at `a`), `reach p h` (pass `p`, at clock `h`,
reads the cursor as its lower bound `lo` and PATCHes the reach), `page p` (pass `p` lists the committed records whose
due lies in its window and attempts their creates), `cursor p` (pass `p`, once its page ran, PATCHes the cursor to
`max(cursor, h)`), `deliver w t` (the delivery of W's row; `t` the delivering runner's clock, read only by the
variant `Cmp.clock`). An attempt is the `POST /flow_runs` with key `at:f:r:d` (criteria, judged at the due as the scan
does, are outside the model: `due_attempted` is about the attempt); `Eng.uniq` is the Unique `trigger_key`.

`Read.serial` (P5). A history is `Admissible` when no committed page and committed W form the dangerous structure
`page →rw W →rw A` with A committed before the page's snapshot: W began before A (its `Match` read `flows`, which A
writes: W →rw A), the page took its snapshot after A and before W's commit, and W's due lies in the page's window (the
page's predicate read misses W's write: page →rw W). The ban rests on the rule PostgreSQL implements, not on
serializability alone: the page need not read anything A wrote, and then page < W < A is a valid serial order. SSI
aborts a dangerous structure T1 →rw T2 →rw T3 whose T3 committed first; for a read-only T1 it keeps the check exactly
when T3 committed before T1's snapshot (here A before the page), and then the page's snapshot is not "safe" (W is
concurrent and has a conflict out to A): Ports and Grittner, "Serializable Snapshot Isolation in PostgreSQL", VLDB
2012, §2.3 and §4.1 (the read-only anomaly of Fekete, O'Neil and O'Neil, SIGMOD Record 2004), and PostgreSQL's
`src/backend/storage/lmgr/README-SSI`, "Read Only Transactions". T2 tests it. PostgreSQL aborts W or the page (503, the
pass runs later); either way the history it lets commit is `Admissible`. An aborted W reruns as a new `begin`, after
A, and is tagged, while its retry budget lasts; a W whose first try outlasted `RetryBudget` is not run again: it
answers 503 to its client and nothing commits (`store.go:26-28`), so law 1 has nothing to cover and the client must
retry (the plan's 5-minute write that began before the activation fails this way). The ban
covers only W's write into the page's window predicate; PostgreSQL may abort more (coarser SIREAD locks, false
positives), which only removes histories. `Read.snapshot` (today's `REPEATABLE READ` page) bans nothing.

Laws.
* `due_attempted` (law 1, the engines with `Read.serial`, rows and `Cmp.reach`, `plan` among them). Fairness,
  stated as hypotheses: (F1) the outbox delivers a row of W at least once after W's commit (`Outbox.terminates`,
  `stuck_iff_delivered`); (F2) some pass with now ≥ d listed its page (a failed page or a 503 is retried until one
  does). Then every effective commit of `(r, some d)` with activation < d, whose due no later commit of `r` changes,
  has an attempt of `at:f:r:d` after it, and the run exists.
* `one_run_per_due` (law 2): with the Unique key, the runs are pairwise distinct keys, row and scan together, and
  each was attempted.
* `no_run_before_activation` (law 3): with the strict activation check (and no second window), every run's due is
  after `activated_at`, on both paths: a due at or before it makes no run.
* Lemma `cursor_covered`: every instant in (a, cursor] lies in the window of a pass that listed its page, and that
  pass's reach (written by its `reach` step, before its page) is at least the instant (`Inv.pass`).

Witnesses (`due_attempted` is not vacuous): `late_commit_attempted` (T1), `rerun_after_abort_attempted` (T2: the
aborted try never commits, the rerun after A is tagged), `committed_before_page_attempted`,
`open_outside_window_admissible` (the window clause of `clash` is needed).

Controls (each a reachable history meeting every hypothesis of law 1 for the broken engine, with no attempt):
C1 `lookback_misses` (today's engine: no rows, the second window with any lookback `b`), C2 `reach_after_list_misses` (the
delivery compares with `scanned_until`), C3 `snapshot_page_misses` (`Read.snapshot`; the same history is not
`Admissible` under `Read.serial`), C4 `delivery_clock_misses` (the delivery's own clock, behind the scanner's), C5
`no_unique_two_runs`, C6 `no_activation_check_past_run`, C6b `untagged_edit_past_run` (the delivery's check alone),
C7 `nonstrict_one_path` (a non-strict check `a ≤ d` runs a
due at the activation instant from the row and never from the scan; `plan` runs it on neither path: T10).

Reuse. `FlowTrigger.judged_at_write` and `activated_then_fires` are stated over the serial order, one point per
transaction; the defect lives between W's snapshot and its commit, so this model needs two points per W and does not
instantiate them: here the tag is fixed at the commit from what W's `begin` saw (`act1`, `.commit`) and never
re-judged, which is `judged_at_write`'s content, and a W that began after A is tagged, which is
`activated_then_fires` for a due after the activation. `Outbox.outbox_atomic_all` proves a committed write has
its message and a refused one none; here the row is appended in the commit step only, which is that law taken as the
model's step (P1). `FlowEach` does not fit (it triggers nothing).

What these laws do NOT say. That criteria hold (they are judged at the due, outside the model). That an attempt makes
a run in Go: "the run exists" is the model's, where only the Unique key refuses a create; in Go an attempt can also
end with no run on a 409 for a live run of the flow on the record (`one_run_per_record`, `flow_at.go:120`), a 422
`due_moved` (the date changed after the read), or a 403 (the flow may not read or create). Several activations or
versions (one activation; a retire ends the version, `startAt`'s `not_active`). That the Go `Due` and list filter are
these functions. Delivery reads at one point: in Go the reads of the reach, the record and the flow are separate
transactions, each after W's commit; the argument needs only the reach read after the commit. A pass reads its lower
bound in its `reach` step; Go reads the cursor before the reach PATCH, a lower bound no greater, so a wider window.

The world the Go must make true (the Go test list; T-numbers of the plan):
* P1: the row is written in W's transaction, with the tag its `Match` returned, and none when W rolls back (T5).
* P2: the `Match` reads `flows` (the active `at:<resource>` versions) in W's transaction, at W's snapshot (T2, T6).
* P3: a pass commits its reach PATCH before its first page, as `max(reach, now)`, never back (T3). The reach and the
  cursor are the columns of the version's `flow_scans` row, which only the engine writes.
* P4: the delivery runs after W's commit and reads the reach after it (existing outbox tests).
* P5: every page is its own `SERIALIZABLE READ ONLY` transaction; its rows are used only after its COMMIT succeeds;
  40001 answers 503 and the pass does not move the cursor (T7, T2). A W aborted by 40001 reruns from its start.
* P6: `trigger_key` is Unique and 409 counts as done (T8).
* P7 (C7): the hook and the delivery require `activated_at < d`, the scan's cursor starts at `activated_at` and its
  window is (cursor, now]: a due equal to the activation instant makes no run on either path (T10).
* P8 (a cost pin, no hypothesis of any law): a pass writes no row a `Match` reads. The `Match` reads the version in
  force and `activated_at` (written by the activation alone), never `flow_scans`, so a pass's PATCH of the reach or the
  cursor makes no `W →rw` edge and aborts no open watched write; SIREAD locks are per tuple and a small `flows` table
  is read relation-wide, hence the state sits in its own table. The model already admits aborts beyond `clash`, and
  with one activation a version is a flow.
-/

namespace Z0laws.FlowAt

/-- How a page reads: `SERIALIZABLE READ ONLY` (the plan) or a snapshot that never aborts (today's). -/
inductive Read | serial | snapshot
  deriving DecidableEq

/-- What the delivery compares the due with: the reach (the plan), the cursor (C2), its own clock (C4). -/
inductive Cmp | reach | cursor | clock
  deriving DecidableEq

/-- An engine. `rows`: a watched write leaves a row; `look`: today's second window with its lookback; `uniq`: the
Unique `trigger_key`; `tagCheck`: the Match tags only a due after the activation; `delivCheck`: the delivery creates
only for a due after it; `strict`: those checks are `a < d` (the ruling), else `a ≤ d`. -/
structure Eng where
  read : Read
  rows : Bool
  look : Option Nat
  cmp : Cmp
  uniq : Bool
  tagCheck : Bool
  delivCheck : Bool
  strict : Bool

def plan : Eng := ⟨.serial, true, none, .reach, true, true, true, true⟩

inductive Step
  | begin (w s : Nat)
  | commit (w r : Nat) (d : Option Nat)
  | activate (a : Nat)
  | reach (p h : Nat)
  | page (p : Nat)
  | cursor (p : Nat)
  | deliver (w t : Nat)
  deriving DecidableEq

/-- The committed state. `snap w`: what W's `Match` saw at its `begin` (`some none`: the flow not active).
`pass p`: the pass's window `(lo, hi)`. `pages`: per page, the activation, its window and the open Ws (began before A,
not committed at the page). `tries`: the attempts `(r, d, position)`. -/
structure St where
  act : Option Nat
  cur : Nat
  rch : Nat
  recs : Nat → Option Nat
  stp : Nat → Nat
  keys : List Nat
  snap : Nat → Option (Option Nat)
  wst : Nat → Nat
  begun : List Nat
  done : List Nat
  rows : List (Nat × Nat)
  pass : Nat → Option (Nat × Nat)
  paged : List Nat
  pages : List (Nat × Nat × Nat × List Nat)
  coms : List (Nat × Nat × Option Nat)
  tries : List (Nat × Nat × Nat)
  runs : List (Nat × Nat)
  pos : Nat

def init : St :=
  ⟨none, 0, 0, fun _ => none, fun _ => 0, [], fun _ => none, fun _ => 0, [], [], [], fun _ => none, [], [], [], [],
    [], 0⟩

/-- The window of a pass with lower bound `lo` and clock `hi`: (lo, hi]. -/
def inWin (lo hi d : Nat) : Bool := decide (d ≤ hi) && decide (lo < d)

/-- What a page lists: its window, and with `look = some b` today's second window (stamped after `lo - b`, due in
[a, hi]). -/
def listed (g : Eng) (a lo hi d s : Nat) : Bool :=
  inWin lo hi d ||
    match g.look with
    | some b => decide (lo < s + b) && decide (a ≤ d) && decide (d ≤ hi)
    | none => false

def found (g : Eng) (st : St) (a lo hi : Nat) : List (Nat × Nat) :=
  st.keys.filterMap fun r =>
    match st.recs r with
    | some d => if listed g a lo hi d (st.stp r) then some (r, d) else none
    | none => none

/-- One create: with the Unique key a second of the same key is a 409. -/
def ins (g : Eng) (rs : List (Nat × Nat)) (k : Nat × Nat) : List (Nat × Nat) :=
  if g.uniq && rs.contains k then rs else rs ++ [k]

def tryAll (g : Eng) (st : St) (ks : List (Nat × Nat)) : St :=
  { st with tries := st.tries ++ ks.map (fun k => (k.1, k.2, st.pos)), runs := ks.foldl (ins g) st.runs }

def bound (g : Eng) (st : St) (t : Nat) : Nat :=
  match g.cmp with
  | .reach => st.rch
  | .cursor => st.cur
  | .clock => t

/-- The activation check of the hook and of the delivery: `a < d` (strict), `a ≤ d`, or none. -/
def after (on strict : Bool) (a d : Nat) : Bool := !on || if strict then decide (a < d) else decide (a ≤ d)

/-- The hook's tag: rows on, the flow seen active at W's snapshot, a due, after the activation. -/
def tagged (g : Eng) (seen d : Option Nat) : Bool :=
  g.rows && match seen, d with
    | some a, some d => after g.tagCheck g.strict a d
    | _, _ => false

/-- The delivery's create for record `r`, read now. -/
def dueOf (g : Eng) (st : St) (a t r : Nat) : Option (Nat × Nat) :=
  match st.recs r with
  | some d => if after g.delivCheck g.strict a d && decide (d ≤ bound g st t) then some (r, d) else none
  | none => none

def openOf (st : St) : List Nat := st.begun.filter fun w => st.snap w == some none && !st.done.contains w

def act1 (g : Eng) (st : St) : Step → St
  | .begin w s =>
    if st.snap w = none then
      { st with snap := fun x => if x = w then some st.act else st.snap x,
                wst := fun x => if x = w then s else st.wst x, begun := st.begun ++ [w] }
    else st
  | .commit w r d =>
    match st.snap w with
    | none => st
    | some seen =>
      if w ∈ st.done then st else
      { st with recs := fun x => if x = r then d else st.recs x,
                stp := fun x => if x = r then st.wst w else st.stp x,
                keys := if r ∈ st.keys then st.keys else st.keys ++ [r],
                done := st.done ++ [w], coms := st.coms ++ [(w, r, d)],
                rows := if tagged g seen d then st.rows ++ [(w, r)] else st.rows }
  | .activate a => if st.act = none then { st with act := some a, cur := a } else st
  | .reach p h =>
    match st.act, st.pass p with
    | some _, none => { st with pass := fun x => if x = p then some (st.cur, h) else st.pass x, rch := max st.rch h }
    | _, _ => st
  | .page p =>
    match st.act, st.pass p with
    | some a, some (lo, hi) =>
      { tryAll g st (found g st a lo hi) with
        paged := st.paged ++ [p], pages := st.pages ++ [(a, lo, hi, openOf st)] }
    | _, _ => st
  | .cursor p =>
    match st.pass p with
    | some (_, hi) => if p ∈ st.paged then { st with cur := max st.cur hi } else st
    | none => st
  | .deliver w t =>
    match st.act with
    | some a => tryAll g st ((st.rows.filter (·.1 == w)).filterMap fun x => dueOf g st a t x.2)
    | none => st

def step (g : Eng) (st : St) (t : Step) : St := { act1 g st t with pos := st.pos + 1 }

def exec (g : Eng) (h : List Step) : St := h.foldl (step g) init

/-- A page and a commit forming the dangerous structure: W open at the page (began before A, not yet committed) and
its due in the page's window. -/
def clash (x : Nat × Nat × Nat × List Nat) (c : Nat × Nat × Option Nat) : Bool :=
  match c.2.2 with
  | some d => x.2.2.2.contains c.1 && inWin x.2.1 x.2.2.1 d
  | none => false

/-- The histories PostgreSQL lets commit (see the header): under `Read.serial`, no clash. -/
abbrev Admissible (g : Eng) (h : List Step) : Prop :=
  g.read = .serial → ∀ x ∈ (exec g h).pages, ∀ c ∈ (exec g h).coms, clash x c = false

/-- The step is no commit of `r` to another due than `d`. -/
def keeps (r d : Nat) : Step → Bool
  | .commit _ r' d' => r' != r || d' == some d
  | _ => true

def isDeliver (w : Nat) : Step → Bool
  | .deliver w' _ => w' == w
  | _ => false

/-- Pass `q` listed its page with a clock at or after `d`. -/
def reaches (st : St) (d q : Nat) : Bool :=
  match st.pass q with
  | some (_, hi) => decide (d ≤ hi)
  | none => false

/-- The hypotheses of law 1 for the commit of `(r, some d)` by `w` between `h₁` and `h₂`: the history is admissible;
the commit is effective (W began, did not commit before); the flow is active at `a < d`; no later commit changes the
due of `r`; (F1) a row of W is delivered after the commit; (F2) a pass with clock `≥ d` listed its page. -/
abbrev Hyp (g : Eng) (h₁ : List Step) (w r d : Nat) (h₂ : List Step) (a : Nat) : Prop :=
  Admissible g (h₁ ++ .commit w r (some d) :: h₂) ∧ (exec g h₁).snap w ≠ none ∧ w ∉ (exec g h₁).done ∧
  (exec g (h₁ ++ .commit w r (some d) :: h₂)).act = some a ∧ a < d ∧ h₂.all (keeps r d) = true ∧
  ((exec g (h₁ ++ .commit w r (some d) :: h₂)).rows.any (·.1 == w) = true → h₂.any (isDeliver w) = true) ∧
  (exec g (h₁ ++ .commit w r (some d) :: h₂)).paged.any (reaches (exec g (h₁ ++ .commit w r (some d) :: h₂)) d) = true

/-- The conclusion of law 1: an attempt of `at:f:r:d` after the commit (position `h₁.length`), and the run. -/
abbrev Attempted (g : Eng) (h₁ : List Step) (w r d : Nat) (h₂ : List Step) : Prop :=
  (exec g (h₁ ++ .commit w r (some d) :: h₂)).tries.any
      (fun x => x.1 == r && x.2.1 == d && decide (h₁.length < x.2.2)) = true ∧
    (r, d) ∈ (exec g (h₁ ++ .commit w r (some d) :: h₂)).runs

/-! ## Frame: what a step never takes back -/

structure Le (s t : St) : Prop where
  tries : ∀ x ∈ s.tries, x ∈ t.tries
  rch : s.rch ≤ t.rch
  pass : ∀ p x, s.pass p = some x → t.pass p = some x
  paged : ∀ p ∈ s.paged, p ∈ t.paged
  pages : ∀ x ∈ s.pages, x ∈ t.pages
  coms : ∀ x ∈ s.coms, x ∈ t.coms
  rows : ∀ x ∈ s.rows, x ∈ t.rows
  act : ∀ a, s.act = some a → t.act = some a
  snap : ∀ w x, s.snap w = some x → t.snap w = some x
  done : ∀ w ∈ s.done, w ∈ t.done
  keys : ∀ r ∈ s.keys, r ∈ t.keys

theorem Le.rfl' (s : St) : Le s s :=
  ⟨fun _ h => h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ _ h => h, fun _ h => h, fun _ h => h⟩

theorem Le.trans' {a b c : St} (h₁ : Le a b) (h₂ : Le b c) : Le a c :=
  ⟨fun x h => h₂.tries x (h₁.tries x h), h₁.rch.trans h₂.rch, fun p x h => h₂.pass p x (h₁.pass p x h),
    fun p h => h₂.paged p (h₁.paged p h), fun x h => h₂.pages x (h₁.pages x h), fun x h => h₂.coms x (h₁.coms x h),
    fun x h => h₂.rows x (h₁.rows x h), fun x h => h₂.act x (h₁.act x h), fun w x h => h₂.snap w x (h₁.snap w x h),
    fun w h => h₂.done w (h₁.done w h), fun r h => h₂.keys r (h₁.keys r h)⟩

theorem le_tryAll (g : Eng) (s : St) (ks : List (Nat × Nat)) : Le s (tryAll g s ks) :=
  ⟨fun _ h => List.mem_append_left _ h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h⟩

theorem le_act1 (g : Eng) (s : St) (t : Step) : Le s (act1 g s t) := by
  cases t with
  | begin w x =>
    simp only [act1]; split_ifs with h0
    · refine ⟨fun _ h => h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ h => h, fun w' x' h => ?_, fun _ h => h, fun _ h => h⟩
      show (if w' = w then some s.act else s.snap w') = some x'
      split_ifs with e
      · subst e; simp [h0] at h
      · exact h
    · exact Le.rfl' s
  | commit w r d =>
    simp only [act1]
    split
    · exact Le.rfl' s
    · rename_i seen _
      by_cases hd : w ∈ s.done
      · simp only [hd, ↓reduceIte]; exact Le.rfl' s
      · simp only [hd, ↓reduceIte]
        refine ⟨fun _ h => h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h,
          fun _ h => List.mem_append_left _ h, fun x h => ?_, fun _ h => h, fun _ _ h => h,
          fun _ h => List.mem_append_left _ h, fun x h => ?_⟩
        · change x ∈ (if tagged g seen d then s.rows ++ [(w, r)] else s.rows)
          split_ifs <;> simp [h]
        · change x ∈ (if r ∈ s.keys then s.keys else s.keys ++ [r])
          split_ifs <;> simp [h]
  | activate a =>
    simp only [act1]; split_ifs with h0
    · refine ⟨fun _ h => h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
        fun a' h => ?_, fun _ _ h => h, fun _ h => h, fun _ h => h⟩
      simp [h0] at h
    · exact Le.rfl' s
  | reach p hh =>
    simp only [act1]
    split
    · next hp =>
      refine ⟨fun _ h => h, le_max_left _ _, fun p' x h => ?_, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h⟩
      show (if p' = p then some (s.cur, hh) else s.pass p') = some x
      split_ifs with e
      · subst e; simp [hp] at h
      · exact h
    · exact Le.rfl' s
  | page p =>
    simp only [act1]
    split
    · rename_i a lo hi _ _
      have := le_tryAll g s (found g s a lo hi)
      exact ⟨this.tries, this.rch, this.pass, fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h,
        this.coms, this.rows, this.act, this.snap, this.done, this.keys⟩
    · exact Le.rfl' s
  | cursor p =>
    simp only [act1]
    split
    · split_ifs
      · exact ⟨fun _ h => h, le_rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
          fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h⟩
      · exact Le.rfl' s
    · exact Le.rfl' s
  | deliver w t =>
    simp only [act1]
    split
    · exact le_tryAll g s _
    · exact Le.rfl' s

theorem le_step (g : Eng) (s : St) (t : Step) : Le s (step g s t) :=
  let h := le_act1 g s t
  ⟨h.tries, h.rch, h.pass, h.paged, h.pages, h.coms, h.rows, h.act, h.snap, h.done, h.keys⟩

theorem le_fold (g : Eng) : ∀ (h : List Step) (s : St), Le s (h.foldl (step g) s)
  | [], s => Le.rfl' s
  | t :: h, s => (le_step g s t).trans' (le_fold g h _)

theorem pos_fold (g : Eng) : ∀ (h : List Step) (s : St), (h.foldl (step g) s).pos = s.pos + h.length
  | [], _ => rfl
  | t :: h, s => by rw [List.foldl_cons, pos_fold g h]; simp [step]; omega

theorem exec_split (g : Eng) (h₁ h₂ : List Step) (c : Step) :
    exec g (h₁ ++ c :: h₂) = h₂.foldl (step g) (step g (exec g h₁) c) := by
  simp [exec, List.foldl_append]

/-- The first step after which a property holds. -/
theorem fold_first {f : St → Step → St} (Q : St → Prop) :
    ∀ (h : List Step) (s : St), ¬ Q s → Q (h.foldl f s) →
      ∃ h₁ t h₂, h = h₁ ++ t :: h₂ ∧ ¬ Q (h₁.foldl f s) ∧ Q (f (h₁.foldl f s) t)
  | [], _, hn, hq => absurd hq hn
  | t :: h, s, hn, hq => by
    by_cases ht : Q (f s t)
    · exact ⟨[], t, h, rfl, hn, ht⟩
    · obtain ⟨h₁, t', h₂, rfl, a, b⟩ := fold_first Q h (f s t) ht hq
      exact ⟨t :: h₁, t', h₂, rfl, a, b⟩

/-! ## The runs -/

theorem mem_foldl_ins (g : Eng) (x : Nat × Nat) :
    ∀ (ks rs : List (Nat × Nat)), x ∈ rs ∨ x ∈ ks → x ∈ ks.foldl (ins g) rs
  | [], _, h => by simpa using h
  | k :: ks, rs, h => by
    apply mem_foldl_ins g x ks
    simp only [List.mem_cons] at h
    rcases h with h | rfl | h
    · left; unfold ins; split_ifs <;> simp [h]
    · left; unfold ins; split_ifs with e
      · simp at e; exact e.2
      · simp
    · exact Or.inr h

theorem foldl_ins_mem (g : Eng) (x : Nat × Nat) :
    ∀ (ks rs : List (Nat × Nat)), x ∈ ks.foldl (ins g) rs → x ∈ rs ∨ x ∈ ks
  | [], _, h => Or.inl h
  | k :: ks, rs, h => by
    rcases foldl_ins_mem g x ks _ h with h | h
    · unfold ins at h; split_ifs at h
      · exact Or.inl h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inl h
        · simp
    · simp [h]

theorem nodup_foldl_ins (g : Eng) (hu : g.uniq = true) :
    ∀ (ks rs : List (Nat × Nat)), rs.Nodup → (ks.foldl (ins g) rs).Nodup
  | [], _, h => h
  | k :: ks, rs, h => by
    apply nodup_foldl_ins g hu ks
    unfold ins; split_ifs with e
    · exact h
    · simp only [hu, Bool.true_and, List.contains_iff_mem] at e
      refine List.nodup_append.2 ⟨h, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      exact fun he => e (he ▸ hx)

/-! ## The invariants of every reachable state -/

/-- Lemma body of `cursor_covered`. -/
def Cov (s : St) : Prop :=
  ∀ a, s.act = some a → ∀ t, a < t → t ≤ s.cur →
    ∃ p ∈ s.paged, ∃ lo hi, s.pass p = some (lo, hi) ∧ inWin lo hi t = true

structure Inv (s : St) : Prop where
  pass : ∀ p lo hi, s.pass p = some (lo, hi) → ∃ a, s.act = some a ∧ a ≤ lo ∧ lo ≤ s.cur ∧ hi ≤ s.rch
  paged : ∀ p ∈ s.paged, s.pass p ≠ none
  cur : ∀ a, s.act = some a → a ≤ s.cur
  begun : ∀ w, s.snap w ≠ none → w ∈ s.begun
  snapAct : ∀ w a, s.snap w = some (some a) → s.act = some a
  runs : ∀ x ∈ s.tries, (x.1, x.2.1) ∈ s.runs
  runsT : ∀ x ∈ s.runs, ∃ k, (x.1, x.2, k) ∈ s.tries
  keys : ∀ r d, s.recs r = some d → r ∈ s.keys
  cov : Cov s

theorem inWin_true {lo hi t : Nat} : inWin lo hi t = true ↔ t ≤ hi ∧ lo < t := by
  simp [inWin]

theorem inv_init : Inv init :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], by simp [init],
    by simp [init], by simp [Cov, init]⟩

theorem tryAll_runs {g : Eng} {s : St} (hI : Inv s) (ks : List (Nat × Nat)) :
    (∀ x ∈ (tryAll g s ks).tries, (x.1, x.2.1) ∈ (tryAll g s ks).runs) ∧
      ∀ x ∈ (tryAll g s ks).runs, ∃ k, (x.1, x.2, k) ∈ (tryAll g s ks).tries := by
  simp only [tryAll]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact mem_foldl_ins g _ ks _ (Or.inl (hI.runs x hx))
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact mem_foldl_ins g _ ks _ (Or.inr hk)
  · rcases foldl_ins_mem g x ks _ hx with hx | hx
    · obtain ⟨k, hk⟩ := hI.runsT x hx; exact ⟨k, List.mem_append_left _ hk⟩
    · exact ⟨s.pos, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

theorem cov_frame {s s' : St} (hc : Cov s) (ha : s'.act = s.act) (hcur : s'.cur = s.cur)
    (hp : ∀ p ∈ s.paged, p ∈ s'.paged) (hq : ∀ p x, s.pass p = some x → s'.pass p = some x) : Cov s' := by
  intro a h1 t h3 h4
  rw [ha] at h1; rw [hcur] at h4
  obtain ⟨p, hp', lo, hi, hpp, hw⟩ := hc a h1 t h3 h4
  exact ⟨p, hp p hp', lo, hi, hq p _ hpp, hw⟩

theorem inv_act1 (g : Eng) (s : St) (t : Step) (hI : Inv s) : Inv (act1 g s t) := by
  cases t with
  | begin w x =>
    simp only [act1]; split_ifs with h0
    · refine ⟨hI.pass, hI.paged, hI.cur, fun w' hw' => ?_, fun w' a hw' => ?_, hI.runs, hI.runsT, hI.keys, hI.cov⟩
      · show w' ∈ s.begun ++ [w]
        by_cases e : w' = w
        · simp [e]
        · exact List.mem_append_left _ (hI.begun w' (by simpa [e] using hw'))
      · show s.act = some a
        by_cases e : w' = w
        · simpa [e] using hw'
        · exact hI.snapAct w' a (by simpa [e] using hw')
    · exact hI
  | commit w r d =>
    simp only [act1]
    split
    · exact hI
    · by_cases hd : w ∈ s.done
      · simp only [hd, ↓reduceIte]; exact hI
      · simp only [hd, ↓reduceIte]
        refine ⟨hI.pass, hI.paged, hI.cur, hI.begun, hI.snapAct, hI.runs, hI.runsT, fun r' d' h => ?_, hI.cov⟩
        change r' ∈ (if r ∈ s.keys then s.keys else s.keys ++ [r])
        by_cases e : r' = r
        · subst e; split_ifs with hk
          · exact hk
          · simp
        · have : s.recs r' = some d' := by simpa [e] using h
          have := hI.keys r' d' this
          split_ifs <;> simp [this]
  | activate a =>
    simp only [act1]; split_ifs with h0
    · have hnp : ∀ p lo hi, s.pass p ≠ some (lo, hi) := fun p lo hi hp => by
        obtain ⟨a', ha', -⟩ := hI.pass p lo hi hp; simp [h0] at ha'
      refine ⟨fun p lo hi hp => absurd hp (hnp p lo hi), fun p hp => hI.paged p hp, ?_, hI.begun, ?_, hI.runs,
        hI.runsT, hI.keys, ?_⟩
      · intro a' ha'; simp at ha'; simp [ha']
      · intro w a' hw; obtain h := hI.snapAct w a' hw; simp [h0] at h
      · intro a' ha' t hat htc; simp at ha' htc; omega
    · exact hI
  | reach p hh =>
    simp only [act1]
    split
    · next a0 ha hp =>
      have hold : ∀ p' x, s.pass p' = some x →
          (if p' = p then some (s.cur, hh) else s.pass p') = some x := fun p' x h => by
        split_ifs with e
        · subst e; simp [hp] at h
        · exact h
      refine ⟨fun p' lo hi h => ?_, fun p' hp' => ?_, hI.cur, hI.begun, hI.snapAct, hI.runs, hI.runsT, hI.keys, ?_⟩
      · show ∃ a, s.act = some a ∧ a ≤ lo ∧ lo ≤ s.cur ∧ hi ≤ max s.rch hh
        change (if p' = p then some (s.cur, hh) else s.pass p') = some (lo, hi) at h
        split_ifs at h with e
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨a0, ha, hI.cur a0 ha, le_rfl, le_max_right _ _⟩
        · obtain ⟨a, h1, h2, h3, h4⟩ := hI.pass p' lo hi h
          exact ⟨a, h1, h2, h3, h4.trans (le_max_left _ _)⟩
      · show (if p' = p then some (s.cur, hh) else s.pass p') ≠ none
        split_ifs
        · simp
        · exact hI.paged p' hp'
      · exact cov_frame hI.cov rfl rfl (fun _ h => h) hold
    · exact hI
  | page p =>
    simp only [act1]
    split
    · next a lo hi ha hp =>
      obtain ⟨h1, h2⟩ := tryAll_runs (g := g) hI (found g s a lo hi)
      refine ⟨hI.pass, fun p' hp' => ?_, hI.cur, hI.begun, hI.snapAct, h1, h2, hI.keys, ?_⟩
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact hI.paged p' hp'
        · simp at hp'; subst hp'; simp [hp, tryAll]
      · exact cov_frame hI.cov rfl rfl (fun _ h => List.mem_append_left _ h) (fun _ _ h => h)
    · exact hI
  | cursor p =>
    simp only [act1]
    split
    · next lo hi hp =>
      split_ifs with hpg
      · obtain ⟨a0, ha0, hal, hlc, hhr⟩ := hI.pass p lo hi hp
        refine ⟨fun p' lo' hi' h => ?_, hI.paged, fun a ha => ?_, hI.begun, hI.snapAct, hI.runs, hI.runsT, hI.keys,
          ?_⟩
        · obtain ⟨a, h1, h2, h3, h4⟩ := hI.pass p' lo' hi' h
          exact ⟨a, h1, h2, h3.trans (le_max_left _ _), h4⟩
        · exact (hI.cur a ha).trans (le_max_left _ _)
        · intro a ha t hat htc
          change s.act = some a at ha
          change t ≤ max s.cur hi at htc
          by_cases hle : hi ≤ s.cur
          · rw [max_eq_left hle] at htc
            exact hI.cov a ha t hat htc
          · rw [max_eq_right (by omega)] at htc
            by_cases hl : lo < t
            · exact ⟨p, hpg, lo, hi, hp, inWin_true.2 ⟨htc, hl⟩⟩
            · exact hI.cov a ha t hat (by omega)
      · exact hI
    · exact hI
  | deliver w t =>
    simp only [act1]
    split
    · obtain ⟨h1, h2⟩ := tryAll_runs (g := g) hI
        ((s.rows.filter (·.1 == w)).filterMap fun x => dueOf g s _ t x.2)
      exact ⟨hI.pass, hI.paged, hI.cur, hI.begun, hI.snapAct, h1, h2, hI.keys, hI.cov⟩
    · exact hI

theorem inv_step (g : Eng) (s : St) (t : Step) (hI : Inv s) : Inv (step g s t) :=
  let h := inv_act1 g s t hI
  ⟨h.pass, h.paged, h.cur, h.begun, h.snapAct, h.runs, h.runsT, h.keys, h.cov⟩

theorem inv_fold (g : Eng) : ∀ (h : List Step) (s : St), Inv s → Inv (h.foldl (step g) s)
  | [], _, hI => hI
  | t :: h, s, hI => inv_fold g h _ (inv_step g s t hI)

theorem inv_exec (g : Eng) (h : List Step) : Inv (exec g h) := inv_fold g h init inv_init

/-- Lemma: every instant of (a, cursor] lies in the window (lo, hi] of a pass that listed its page; that pass's reach
is at least its clock (`Inv.pass`: the `reach` step wrote it, and a page runs only for a pass that has one). For every
engine: the windows are the passes', not what an engine lists in them. -/
theorem cursor_covered (g : Eng) (h : List Step) (a : Nat) (ha : (exec g h).act = some a)
    (t : Nat) (hat : a < t) (htc : t ≤ (exec g h).cur) :
    ∃ p ∈ (exec g h).paged, ∃ lo hi, (exec g h).pass p = some (lo, hi) ∧ inWin lo hi t = true ∧
      hi ≤ (exec g h).rch := by
  obtain ⟨p, hp, lo, hi, hpp, hw⟩ := (inv_exec g h).cov a ha t hat htc
  obtain ⟨-, -, -, -, hr⟩ := (inv_exec g h).pass p lo hi hpp
  exact ⟨p, hp, lo, hi, hpp, hw, hr⟩

/-- (F2) gives a covering pass: a pass that listed its page with clock `≥ t > a`. -/
theorem covered (s : St) (hI : Inv s) (a : Nat) (ha : s.act = some a) (q lo hi : Nat) (hq : q ∈ s.paged)
    (hp : s.pass q = some (lo, hi)) (t : Nat) (hat : a < t) (hth : t ≤ hi) :
    ∃ p ∈ s.paged, ∃ lo hi, s.pass p = some (lo, hi) ∧ inWin lo hi t = true := by
  obtain ⟨-, -, -, hlc, -⟩ := hI.pass q lo hi hp
  by_cases hl : lo < t
  · exact ⟨q, hq, lo, hi, hp, inWin_true.2 ⟨hth, hl⟩⟩
  · exact hI.cov a ha t hat (by omega)

/-! ## Single steps -/

theorem paged_step {g : Eng} {s : St} {t : Step} {p : Nat} (hn : p ∉ s.paged) (hy : p ∈ (step g s t).paged) :
    t = .page p ∧ ∃ a lo hi, s.act = some a ∧ s.pass p = some (lo, hi) := by
  cases t with
  | page p' =>
    change p ∈ (act1 g s (.page p')).paged at hy
    simp only [act1] at hy
    split at hy
    · next a lo hi ha hp =>
      rcases List.mem_append.1 hy with hy | hy
      · exact absurd hy hn
      · simp at hy; subst hy; exact ⟨rfl, a, lo, hi, ha, hp⟩
    · exact absurd hy hn
  | _ =>
    exfalso; apply hn
    change p ∈ (act1 g s _).paged at hy
    simp only [act1] at hy
    (repeat' split at hy) <;> exact hy

theorem page_eff (g : Eng) (s : St) (p a lo hi : Nat) (ha : s.act = some a) (hp : s.pass p = some (lo, hi)) :
    (step g s (.page p)).tries = s.tries ++ (found g s a lo hi).map (fun k => (k.1, k.2, s.pos)) ∧
      (a, lo, hi, openOf s) ∈ (step g s (.page p)).pages := by
  simp [step, act1, ha, hp, tryAll]

theorem mem_found (g : Eng) (s : St) (a lo hi r d : Nat) (hk : r ∈ s.keys) (hd : s.recs r = some d)
    (hl : listed g a lo hi d (s.stp r) = true) : (r, d) ∈ found g s a lo hi := by
  simp only [found, List.mem_filterMap]
  exact ⟨r, hk, by simp [hd, hl]⟩

theorem after_of_lt {on strict : Bool} {a d : Nat} (h : a < d) : after on strict a d = true := by
  simp [after, h, h.le]

theorem deliver_eff (g : Eng) (s : St) (w r a d t : Nat) (hw : (w, r) ∈ s.rows) (ha : s.act = some a)
    (hd : s.recs r = some d) (hc : after g.delivCheck g.strict a d = true) (hb : d ≤ bound g s t) :
    (r, d, s.pos) ∈ (step g s (.deliver w t)).tries := by
  simp only [step, act1, ha, tryAll]
  refine List.mem_append_right _ (List.mem_map.2 ⟨(r, d), ?_, rfl⟩)
  simp only [List.mem_filterMap, List.mem_filter]
  exact ⟨(w, r), ⟨hw, by simp⟩, by simp [dueOf, hd, hc, hb]⟩

theorem commit_eff (g : Eng) (s : St) (w r : Nat) (d : Option Nat) (seen : Option Nat)
    (hs : s.snap w = some seen) (hd : w ∉ s.done) :
    (step g s (.commit w r d)).recs r = d ∧ r ∈ (step g s (.commit w r d)).keys ∧
      (w, r, d) ∈ (step g s (.commit w r d)).coms ∧ w ∈ (step g s (.commit w r d)).done ∧
      (tagged g seen d = true → (w, r) ∈ (step g s (.commit w r d)).rows) ∧
      (step g s (.commit w r d)).paged = s.paged := by
  simp only [step, act1, hs, hd, ite_false]
  refine ⟨by simp, by split_ifs <;> simp_all, by simp, by simp, fun ht => by simp [ht], by simp⟩

theorem commit_paged (g : Eng) (s : St) (w r : Nat) (d : Option Nat) :
    (step g s (.commit w r d)).paged = s.paged := by
  simp only [step, act1]; split
  · rfl
  · split_ifs <;> rfl

theorem recs_fold (g : Eng) (r d : Nat) :
    ∀ (h : List Step) (s : St), h.all (keeps r d) = true → s.recs r = some d →
      (h.foldl (step g) s).recs r = some d
  | [], _, _, hs => hs
  | t :: h, s, hk, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    refine recs_fold g r d h _ hk.2 ?_
    cases t with
    | commit w' r' d' =>
      change (act1 g s (.commit w' r' d')).recs r = some d
      simp only [act1]; split
      · exact hs
      · by_cases hd : w' ∈ s.done
        · simp only [hd, ↓reduceIte]; exact hs
        · simp only [hd, ↓reduceIte]
          split_ifs with e
          · subst e; simpa [keeps] using hk.1
          · exact hs
    | _ => change (act1 g s _).recs r = some d; simp only [act1]; (repeat' split) <;> exact hs

/-- From a state where the flow is active, a W not yet begun begins seeing it active. -/
theorem snap_fold (g : Eng) (w a : Nat) :
    ∀ (h : List Step) (s : St), s.act = some a → (s.snap w = none ∨ s.snap w = some (some a)) →
      ((h.foldl (step g) s).snap w = none ∨ (h.foldl (step g) s).snap w = some (some a))
  | [], _, _, hs => hs
  | t :: h, s, ha, hs => by
    refine snap_fold g w a h _ ((le_step g s t).act a ha) ?_
    rcases hs with hs | hs
    · cases t with
      | begin w' x =>
        change (act1 g s (.begin w' x)).snap w = none ∨ (act1 g s (.begin w' x)).snap w = some (some a)
        simp only [act1]; split_ifs with h0
        · show (if w = w' then some s.act else s.snap w) = none ∨ _
          split_ifs with e <;> simp [ha, hs, e]
        · exact Or.inl hs
      | _ =>
        left; change (act1 g s _).snap w = none; simp only [act1]; (repeat' split) <;> exact hs
    · exact Or.inr ((le_step g s t).snap w _ hs)

/-! ## The laws -/

/-- Law 1 (`due_attempted`). For every engine with `Read.serial` (P5), rows (P1, P2), the delivery comparing with the
reach (P3, P4), strict or not (P7): under the hypotheses `Hyp` (an admissible history;
an effective commit of `(r, some d)` by `w`; the flow active at `a < d`; no later commit changing the due of `r`; F1 the
outbox delivers W's row; F2 a pass with clock `≥ d` listed its page), the history has an attempt of `at:f:r:d` after
the commit, and the run exists.
Proof: the pass covering `d` (`covered`) paged after the commit (it lists `r`), or before it: then a tagged W is
delivered after the commit with the reach at least that pass's clock `≥ d`, and an untagged W began before A and is
open at that page with its due in the window: the dangerous structure, which `Admissible` excludes.
Go tests: P1 T5, P2 T2 T6, P3 T3, P4 the outbox tests, P5 T7 T2, P6 T8, P7 T10. -/
theorem due_attempted (g : Eng) (hs : g.read = .serial) (hrw : g.rows = true) (hc : g.cmp = .reach)
    (h₁ h₂ : List Step) (w r d a : Nat) (H : Hyp g h₁ w r d h₂ a) :
    Attempted g h₁ w r d h₂ := by
  obtain ⟨hadm, hb, hnd, hact, had, hkeep, hrow, hfair⟩ := H
  unfold Admissible at hadm
  unfold Attempted
  set s₁ := exec g h₁ with hs₁
  set s₁' := step g s₁ (.commit w r (some d)) with hs₁'
  have hF : exec g (h₁ ++ .commit w r (some d) :: h₂) = h₂.foldl (step g) s₁' := exec_split g _ _ _
  rw [hF] at hadm hact hrow hfair ⊢
  set F := h₂.foldl (step g) s₁' with hFdef
  have hIF : Inv F := by rw [hFdef, hs₁', hs₁, ← exec_split]; exact inv_exec g _
  have hI₁ : Inv s₁ := inv_exec g h₁
  obtain ⟨seen, hseen⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨hrec, hkey, hcom, -, hrows, hpg⟩ := commit_eff g s₁ w r (some d) seen hseen hnd
  have hL₁ : Le s₁' F := le_fold g h₂ s₁'
  have hpos₁ : s₁'.pos = h₁.length + 1 := by simp [hs₁', step, hs₁, exec, pos_fold, init]
  -- the attempt, then the run
  suffices hx : ∃ k, (r, d, k) ∈ F.tries ∧ h₁.length < k by
    obtain ⟨k, hk, hlt⟩ := hx
    refine ⟨List.any_eq_true.2 ⟨(r, d, k), hk, by simp [hlt]⟩, hIF.runs _ hk⟩
  -- the covering pass
  obtain ⟨q, hq, hqr⟩ := List.any_eq_true.1 hfair
  obtain ⟨⟨lq, hiq⟩, hqp⟩ : ∃ x, F.pass q = some x := by
    cases e : F.pass q with
    | none => simp [reaches, e] at hqr
    | some x => exact ⟨x, rfl⟩
  have hdq : d ≤ hiq := by simpa [reaches, hqp] using hqr
  obtain ⟨p, hpF, lo, hi, hpp, hwin⟩ := covered F hIF a hact q lq hiq hq hqp d had hdq
  have hlist : ∀ s : St, listed g a lo hi d (s.stp r) = true := fun s => by simp [listed, hwin]
  by_cases hp₁ : p ∈ s₁.paged
  · -- the page ran before the commit
    obtain ⟨h₁a, t, h₁b, rfl, hn, hy⟩ :=
      fold_first (f := step g) (fun s => p ∈ s.paged) h₁ init (by simp [init]) (by exact hp₁)
    obtain ⟨rfl, a', lo', hi', ha', hp'⟩ := paged_step hn hy
    set sP := h₁a.foldl (step g) init with hsP
    have hLP : Le (step g sP (.page p)) s₁ := by
      rw [hs₁, exec, List.foldl_append, List.foldl_cons]; exact le_fold g _ _
    have hLPF : Le (step g sP (.page p)) F := hLP.trans' ((le_step g s₁ _).trans' hL₁)
    have hpe := page_eff g sP p a' lo' hi' ha' hp'
    have e1 : F.pass p = some (lo', hi') := hLPF.pass p _ ((le_step g sP _).pass p _ hp')
    rw [hpp] at e1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    have e2 : F.act = some a' := hLPF.act a' ((le_step g sP _).act a' ha')
    rw [hact] at e2; obtain rfl := Option.some.inj e2
    have hrch : hi ≤ s₁.rch := by
      obtain ⟨-, -, -, -, h4⟩ := hI₁.pass p lo hi (hLP.pass p _ ((le_step g sP _).pass p _ hp'))
      exact h4
    have hact₁ : s₁.act = some a := hLP.act a ((le_step g sP _).act a ha')
    cases seen with
    | some a'' =>
      -- tagged: the delivery after the commit sees the reach
      have e3 := hI₁.snapAct w a'' hseen
      rw [hact₁] at e3; obtain rfl := Option.some.inj e3
      have htag : tagged g (some a) (some d) = true := by simp [tagged, hrw, after_of_lt had]
      have hwr : (w, r) ∈ F.rows := hL₁.rows _ (hrows htag)
      obtain ⟨x, hx2, hxd⟩ := List.any_eq_true.1 (hrow (List.any_eq_true.2 ⟨(w, r), hwr, by simp⟩))
      obtain ⟨tc, rfl⟩ : ∃ tc, x = .deliver w tc := by
        cases x <;> simp [isDeliver] at hxd; exact ⟨_, by rw [hxd]⟩
      obtain ⟨h₂a, h₂b, rfl⟩ := List.append_of_mem hx2
      set sD := h₂a.foldl (step g) s₁' with hsD
      have hLD : Le s₁' sD := le_fold g h₂a s₁'
      have hrecD : sD.recs r = some d :=
        recs_fold g r d h₂a s₁' (by simp only [List.all_append, Bool.and_eq_true] at hkeep; exact hkeep.1) hrec
      have hmem := deliver_eff g sD w r a d tc (hLD.rows _ (hrows htag)) (hLD.act a ((le_step g s₁ _).act a hact₁))
        hrecD (after_of_lt had) (by simp only [bound, hc]; exact (inWin_true.1 hwin).1.trans (hrch.trans ((le_step g s₁ _).rch.trans hLD.rch)))
      have hFD : F = h₂b.foldl (step g) (step g sD (.deliver w tc)) := by
        rw [hFdef, List.foldl_append, List.foldl_cons]
      refine ⟨sD.pos, by rw [hFD]; exact (le_fold g h₂b _).tries _ hmem, ?_⟩
      rw [hsD, pos_fold, hpos₁]; omega
    | none =>
      -- untagged: W began before A and is open at the page; the clash is excluded
      exfalso
      have hopen : w ∈ openOf sP := by
        have hsnap : sP.snap w = some none := by
          cases e : sP.snap w with
          | none =>
            have := snap_fold g w a (.page p :: h₁b) sP ha' (Or.inl e)
            have hs1 : (List.foldl (step g) sP (.page p :: h₁b)) = s₁ := by
              rw [hs₁, exec, List.foldl_append]
            rw [hs1, hseen] at this; simp at this
          | some x =>
            have := hLP.snap w x ((le_step g sP _).snap w x e)
            rw [hseen] at this; rw [Option.some.inj this]
        have hbeg := (inv_exec g h₁a).begun w (by simpa [exec, ← hsP] using (by simp [hsnap] : sP.snap w ≠ none))
        have hnd' : w ∉ sP.done := fun h => hnd (hLP.done w ((le_step g sP _).done w h))
        simp only [openOf, List.mem_filter]
        exact ⟨by simpa [exec, ← hsP] using hbeg, by simp [hsnap, hnd']⟩
      have hcl := hadm hs _ (hLPF.pages _ hpe.2) _ (hL₁.coms _ hcom)
      simp [clash, hopen, hwin] at hcl
  · -- the page ran after the commit: it lists r
    have hn : p ∉ s₁'.paged := by rw [hpg]; exact hp₁
    obtain ⟨h₂a, t, h₂b, rfl, hn', hy⟩ :=
      fold_first (f := step g) (fun s => p ∈ s.paged) h₂ s₁' hn (by rw [← hFdef]; exact hpF)
    obtain ⟨rfl, a', lo', hi', ha', hp'⟩ := paged_step hn' hy
    set sP := h₂a.foldl (step g) s₁' with hsP
    have hLPF : Le (step g sP (.page p)) F := by rw [hFdef, List.foldl_append, List.foldl_cons]; exact le_fold g _ _
    have e1 : F.pass p = some (lo', hi') := hLPF.pass p _ ((le_step g sP _).pass p _ hp')
    rw [hpp] at e1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    have e2 : F.act = some a' := hLPF.act a' ((le_step g sP _).act a' ha')
    rw [hact] at e2; obtain rfl := Option.some.inj e2
    have hLs : Le s₁' sP := le_fold g h₂a s₁'
    have hrecP : sP.recs r = some d :=
      recs_fold g r d h₂a s₁' (by simp only [List.all_append, Bool.and_eq_true] at hkeep; exact hkeep.1) hrec
    have hmem : (r, d, sP.pos) ∈ (step g sP (.page p)).tries := by
      rw [(page_eff g sP p a lo hi ha' hp').1]
      exact List.mem_append_right _ (List.mem_map.2 ⟨(r, d), mem_found g sP a lo hi r d (hLs.keys r hkey) hrecP
        (hlist sP), rfl⟩)
    refine ⟨sP.pos, hLPF.tries _ hmem, ?_⟩
    rw [hsP, pos_fold, hpos₁]; omega

/-- Law 2 (`one_run_per_due`): with the Unique `trigger_key` (P6), the runs, made by the rows and the scan together,
are pairwise distinct keys `(r, d)`, and each was attempted. Go test T8. -/
theorem one_run_per_due (g : Eng) (hu : g.uniq = true) (h : List Step) :
    (exec g h).runs.Nodup ∧ ∀ x ∈ (exec g h).runs, ∃ k, (x.1, x.2, k) ∈ (exec g h).tries := by
  refine ⟨?_, (inv_exec g h).runsT⟩
  suffices ∀ (h : List Step) (s : St), s.runs.Nodup → (h.foldl (step g) s).runs.Nodup from this h init (by simp [init])
  intro h
  induction h with
  | nil => exact fun _ h => h
  | cons t h ih =>
    intro s hs
    refine ih _ ?_
    change (act1 g s t).runs.Nodup
    cases t <;> simp only [act1] <;> (repeat' split) <;> first | exact hs | exact nodup_foldl_ins g hu _ _ hs

/-- Every attempt is after the activation, with the strict activation check and no second window. -/
theorem tries_after (g : Eng) (hc : g.delivCheck = true) (hst : g.strict = true) (hlk : g.look = none) :
    ∀ (h : List Step) (s : St), Inv s → (∀ x ∈ s.tries, ∃ a, s.act = some a ∧ a < x.2.1) →
      ∀ x ∈ (h.foldl (step g) s).tries, ∃ a, (h.foldl (step g) s).act = some a ∧ a < x.2.1
  | [], _, _, hs => hs
  | t :: h, s, hI, hs => by
    refine tries_after g hc hst hlk h _ (inv_step g s t hI) ?_
    have hold : ∀ x ∈ s.tries, ∃ a, (step g s t).act = some a ∧ a < x.2.1 := fun x hx => by
      obtain ⟨a, ha, hle⟩ := hs x hx; exact ⟨a, (le_step g s t).act a ha, hle⟩
    intro x hx
    cases t with
    | page p =>
      change x ∈ (act1 g s (.page p)).tries at hx
      simp only [act1] at hx
      split at hx
      · next a lo hi ha hp =>
        simp only [tryAll, List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨k, hk, rfl⟩
        · exact hold x hx
        · refine ⟨a, (le_step g s _).act a ha, ?_⟩
          obtain ⟨r, -, hr⟩ := List.mem_filterMap.1 hk
          obtain ⟨a', ha', hal, -⟩ := hI.pass p lo hi hp
          rw [ha] at ha'; obtain rfl := Option.some.inj ha'
          cases e : s.recs r with
          | none => simp [e] at hr
          | some d =>
            simp only [e] at hr; split_ifs at hr with hl
            simp at hr; subst hr
            simp [listed, inWin, hlk] at hl
            show a < d; omega
      · exact hold x hx
    | deliver w t =>
      change x ∈ (act1 g s (.deliver w t)).tries at hx
      simp only [act1] at hx
      split at hx
      · next a ha =>
        simp only [tryAll, List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨k, hk, rfl⟩
        · exact hold x hx
        · refine ⟨a, (le_step g s _).act a ha, ?_⟩
          obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hk
          simp only [dueOf] at hy
          cases e : s.recs y.2 with
          | none => simp [e] at hy
          | some d =>
            simp only [e] at hy; split_ifs at hy with hl
            simp at hy; subst hy
            simp [after, hc, hst] at hl; exact hl.1
      · exact hold x hx
    | _ =>
      have : x ∈ s.tries := by
        change x ∈ (act1 g s _).tries at hx; simp only [act1] at hx; (repeat' split at hx) <;> exact hx
      exact hold x this

/-- Law 3 (`no_run_before_activation`, lead ruling 2026-12-14): with the strict delivery check (the delivery skips a
due `d ≤ activated_at`, read at the delivery) and no second window, every run's due is after the activation: a due at
or before `activated_at` makes no run on either path; the scan's windows (lo, hi] start at `lo ≥ activated_at`. The
Match's tag check is not needed: a row's record can be edited to a past due after the tag (control
`untagged_edit_past_run`). Go tests T5 (no tag), T9 (that history), T10 (a due equal to the activation instant). -/
theorem no_run_before_activation (g : Eng) (hc : g.delivCheck = true) (hst : g.strict = true) (hlk : g.look = none)
    (h : List Step) : ∀ x ∈ (exec g h).runs, ∃ a, (exec g h).act = some a ∧ a < x.2 := by
  intro x hx
  obtain ⟨k, hk⟩ := (inv_exec g h).runsT x hx
  exact tries_after g hc hst hlk h init inv_init (by simp [init]) _ hk

/-! ## Witnesses: the hypotheses of law 1 hold, on both paths -/

/-- T1: W tagged, committed after the first page with a due the cursor passes: the delivery makes the attempt. -/
theorem late_commit_attempted :
    Hyp plan [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 9, .cursor 0, .reach 1 6, .page 1,
      .cursor 1] 0 ∧
    Attempted plan [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 9, .cursor 0, .reach 1 6,
      .page 1, .cursor 1] := by
  decide +kernel

/-- T2: the first try of W (id 0) began before A; PostgreSQL aborts it (it never commits); its rerun (id 1) begins
after A, is tagged and delivered. -/
theorem rerun_after_abort_attempted :
    Hyp plan [.begin 0 0, .activate 0, .reach 0 5, .page 0, .begin 1 0] 1 0 3 [.deliver 1 0, .cursor 0] 0 ∧
    Attempted plan [.begin 0 0, .activate 0, .reach 0 5, .page 0, .begin 1 0] 1 0 3 [.deliver 1 0, .cursor 0] := by
  decide +kernel

/-- W began before A and committed before the page: the page lists it. -/
theorem committed_before_page_attempted :
    Hyp plan [.begin 0 0, .activate 0] 0 0 3 [.reach 0 5, .page 0, .cursor 0] 0 ∧
    Attempted plan [.begin 0 0, .activate 0] 0 0 3 [.reach 0 5, .page 0, .cursor 0] := by
  decide +kernel

/-- The window clause of `clash` matters: W began before A and is open at page 0, but its due 3 lies outside page 0's
window (0, 2], so PostgreSQL has no conflict to act on and the history is admissible; page 1 lists it. Without the
window clause `clash` would ban a history PostgreSQL commits. -/
theorem open_outside_window_admissible :
    Hyp plan [.begin 0 0, .activate 0, .reach 0 2, .page 0] 0 0 3 [.cursor 0, .reach 1 5, .page 1, .cursor 1] 0 ∧
    Attempted plan [.begin 0 0, .activate 0, .reach 0 2, .page 0] 0 0 3 [.cursor 0, .reach 1 5, .page 1, .cursor 1] := by
  decide +kernel

/-! ## Controls: each broken engine meets every hypothesis and makes no attempt -/

/-- C1 (the defect), for every lookback `b` (z0's is `RetryBudget`, 2 s): today's engine, no rows, the window
(cursor, now] and the second window (stamped after `cursor - b`). W began after A, is stamped at 1, and commits after a
pass at clock `b + 2` listed and moved the cursor past its due 1, i.e. more than `b` after its stamp: the next pass's
window (b + 2, b + 3] and the lookback both miss it. W is tagged-eligible (began after A), so no 40001 saves it. -/
theorem lookback_misses (b : Nat) :
    let g : Eng := ⟨.snapshot, false, some b, .reach, true, true, true, false⟩
    Hyp g [.activate 0, .begin 0 1, .reach 0 (b + 2), .page 0, .cursor 0] 0 0 1 [.reach 1 (b + 3), .page 1, .cursor 1]
      0 ∧
    ¬ Attempted g [.activate 0, .begin 0 1, .reach 0 (b + 2), .page 0, .cursor 0] 0 0 1
      [.reach 1 (b + 3), .page 1, .cursor 1] := by
  intro g
  have h1 : ¬ b + 2 < 1 + b := by omega
  have h2 : ¬ b + 2 < 1 := by omega
  have h3 : 1 ≤ b + 2 := by omega
  simp [g, Hyp, Admissible, exec, step, act1, found, listed, inWin, tryAll, tagged, after, openOf, keeps, isDeliver, reaches,
    init, h1, h2, h3]

/-- C2: the delivery compares the due with `scanned_until`, written after the list: at the delivery the cursor is
still 0, and the next pass starts at 5. The same history under `plan` attempts (`late_commit_attempted`). -/
theorem reach_after_list_misses :
    let g : Eng := { plan with cmp := .cursor }
    Hyp g [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 9, .cursor 0, .reach 1 6, .page 1,
      .cursor 1] 0 ∧
    ¬ Attempted g [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 9, .cursor 0, .reach 1 6,
      .page 1, .cursor 1] := by
  decide +kernel

/-- C3: pages read a snapshot that never aborts. W began before A (untagged) and commits after the page: no row, no
listing. Under `Read.serial` the same history is not admissible: it is the read-only anomaly PostgreSQL aborts. -/
theorem snapshot_page_misses :
    let g : Eng := { plan with read := .snapshot }
    Hyp g [.begin 0 0, .activate 0, .reach 0 5, .page 0] 0 0 3 [.cursor 0, .reach 1 6, .page 1, .cursor 1] 0 ∧
    ¬ Attempted g [.begin 0 0, .activate 0, .reach 0 5, .page 0] 0 0 3 [.cursor 0, .reach 1 6, .page 1, .cursor 1] ∧
    ¬ Admissible plan ([.begin 0 0, .activate 0, .reach 0 5, .page 0] ++
      .commit 0 0 (some 3) :: [.cursor 0, .reach 1 6, .page 1, .cursor 1]) := by
  decide +kernel

/-- C4: the delivery reads its own clock (2), behind the scanner's (5). Under `plan` the same history attempts. -/
theorem delivery_clock_misses :
    let g : Eng := { plan with cmp := .clock }
    (Hyp g [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 2, .cursor 0, .reach 1 6, .page 1,
      .cursor 1] 0 ∧
    ¬ Attempted g [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 2, .cursor 0, .reach 1 6,
      .page 1, .cursor 1]) ∧
    Attempted plan [.activate 0, .begin 0 0, .reach 0 5, .page 0] 0 0 3 [.deliver 0 2, .cursor 0, .reach 1 6,
      .page 1, .cursor 1] := by
  decide +kernel

/-- C5: without the Unique key the row and the scan both make a run of `at:f:0:3`; with it, one. -/
theorem no_unique_two_runs :
    (exec { plan with uniq := false } [.activate 0, .begin 0 0, .commit 0 0 (some 3), .reach 0 5, .page 0,
      .deliver 0 0]).runs = [(0, 3), (0, 3)] ∧
    (exec plan [.activate 0, .begin 0 0, .commit 0 0 (some 3), .reach 0 5, .page 0, .deliver 0 0]).runs = [(0, 3)] := by
  decide +kernel

/-- C6: with no activation check in the hook nor in the delivery, a due 2 before the activation 5 runs. -/
theorem no_activation_check_past_run :
    (exec { plan with tagCheck := false, delivCheck := false } [.activate 5, .begin 0 0, .commit 0 0 (some 2),
      .reach 0 6, .deliver 0 0]).runs = [(0, 2)] ∧
    (exec plan [.activate 5, .begin 0 0, .commit 0 0 (some 2), .reach 0 6, .deliver 0 0]).runs = [] := by
  decide +kernel

/-- C6b: the delivery check alone guards a tagged write (due 7 after the activation 5) whose record an untagged edit
then moves to the activation instant 5 before the row is delivered: without it the run (0, 5) is made; with it, none
(the Match's check is on in both). Go test T9. -/
theorem untagged_edit_past_run :
    (exec { plan with delivCheck := false } [.activate 5, .begin 0 0, .commit 0 0 (some 7), .begin 1 0,
      .commit 1 0 (some 5), .reach 0 6, .deliver 0 0]).runs = [(0, 5)] ∧
    (exec plan [.activate 5, .begin 0 0, .commit 0 0 (some 7), .begin 1 0, .commit 1 0 (some 5), .reach 0 6,
      .deliver 0 0]).runs = [] := by
  decide +kernel

/-- C7 (the asymmetry the ruling removes): with the scan's (cursor, now] and a non-strict check `a ≤ d`, a due equal
to the activation instant 3 runs from the row of a W that began after A and never from the scan for a W that began
before A, both committed before the pass. Under `plan` (strict) neither runs (T10). -/
theorem nonstrict_one_path :
    let g : Eng := { plan with strict := false }
    (exec g [.activate 3, .begin 0 0, .commit 0 0 (some 3), .reach 0 5, .page 0, .deliver 0 0]).runs = [(0, 3)] ∧
    (exec g [.begin 0 0, .activate 3, .commit 0 0 (some 3), .reach 0 5, .page 0, .deliver 0 0]).runs = [] ∧
    (exec plan [.activate 3, .begin 0 0, .commit 0 0 (some 3), .reach 0 5, .page 0, .deliver 0 0]).runs = [] ∧
    (exec plan [.begin 0 0, .activate 3, .commit 0 0 (some 3), .reach 0 5, .page 0, .deliver 0 0]).runs = [] := by
  decide +kernel

end Z0laws.FlowAt

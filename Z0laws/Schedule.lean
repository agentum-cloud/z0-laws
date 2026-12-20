import Z0laws.FlowAuthority
import Z0laws.OutboxRows

/-!
# Schedule: one run per due instant, a missed window runs once, every step judged by `FlowAuthority`
(the run key is (flow, due), `activate`)

Triggers are writes plus ONE clock. A schedule is a row and one outbox message that never ends: it
waits with `RetryAt` (`Runner.retry_at_never_buries`), with no cron daemon and no leader election. The run id is
derived from (schedule, due instant), so two runners that both fire make one run. A run acts
as the flow's own account (`FlowAuthority.runPrin`): the schedule stores no principal, has no expiry, no renew, and is
not suspended when a person leaves; every step of its runs is one request judged by the rows (`FlowAuthority.stepOKg`,
starter none).

Model.
1. The schedule `Sched` is the FLOW's (`sid` is the flow): its ACTIVE version
   `ver` (an index into `FlowAuthority`'s stored versions `W.vers`; `.activate i` makes `i` active and retires the old), the status
   `active`, and `nxt`, the index of the first due instant not yet fired. The due sequence `Ctx.due : ℕ → ℕ` is the
   Go's cron expression and zone, FIXED for the schedule's life; the laws that need it assume it `StrictMono`. Go
   stores the last due instant fired; AFTER A FIRST FIRE and for this fixed `due` that is `due (nxt - 1)`. At creation
   the start state chooses `nxt` (World: the first due instant after the creation instant); `start` (a ghost) is the
   first due index of the current schedule.
2. The state `SS`: `FlowAuthority`'s world `W`, the versions retired from `published`, the schedule, the run rows `(id, due
   instant)` (every id is `H(flow, due)`, law 1; never the version), the version each run records (`rv`, set when
   its row is created and never changed: a run finishes on its own version), the task rows for a person (each names a
   due instant),
   the schedule's ONE outbox message (`Outbox.Status`, driven by `Runner.nextR`), and `slog`, the answers of the scheduled steps.
3. A fire (`fire g X st r now`: one delivery by runner `r` at real instant `now`, one transaction with its answer).
   Fires are free events: any runner, any `now`, any number, in any order, with or without holding the message
   (overlapping leases, clocks that differ, redeliveries, a holder whose answer was lost). If the schedule is active and
   some due instant `≤ now` comes at or after `nxt`, let `m` be the LATEST (`pick`). If the version is published
   (stored and not retired), the fire inserts the run row `(H(schedule, due m), due m)` if no row has that id (`ins`)
   and sets `nxt := m + 1`; else it ends the schedule (`active := false`) with a task. Its answer is `RetryAt (due nxt)`
   while active, success once ended (`answer`).
   `.retire i` of the version in force stands for every transaction after which no version in force carries the
   schedule (a retire, a deactivate, the activate of a version without a schedule): in z0 it ENDS the schedule itself,
   with the task naming `due nxt`. `.reinstate b` puts the version back in force: an ended schedule starts again, a NEW
   schedule whose first due index is `max nxt b` (World: `b` is the first due instant after the reinstatement), with a
   fresh message; the task stays.
4. A scheduled step (`.run r x`, `schedStep`): a step of run `r`, allowed only if `r`'s row is the schedule's AND `FlowAuthority`'s
   `stepOKg` of the version the run records allows it (the flow's account, no starter: the empty chain; never direct, its token is `run`,
   FlowAuthority's `run_never_a_person`) in the step's own state. A step of a
   run whose row is the schedule's is never a plain `FlowAuthority` step.
5. The switches `GEng`, z0 = `gz0`: `byDue` (the id from the due instant), `guardLast` (only due instants at or after
   `nxt`), `catchUp` (every missed due instant runs), `pub` (the fire reads the version's status), `waitAsFail` (the
   wait answered as a failure), `byVer` (the id from (flow, version, due)), `verBound` (an `activate` takes the new
   version's own bound `b` instead of the flow's: a schedule kept per version), `taskAt` (a task names the instant the
   fire picked), `endAtFire` (only a fire ends a schedule, and a version put back while it never fired resets the
   bound with no task: an earlier Go).

Laws.
* `one_run_per_due` (law 1): for EVERY engine that derives the id from the due instant, after any events from a
  schedule with no run, the run rows' due instants are pairwise distinct and every id is `H(schedule, due)`.
  `two_runners_one_run`: two fires at 10:00:01 and 10:00:02 of the 10:00 instant make ONE run in z0, with the id alone
  (`guardLast` off), and with the record alone (fire-instant id). Control `id_from_fire_instant` (both guards gone,
  two switches by design): two runs.
* `activate_keeps_one_run_per_due`: law 1 with `activate` among the events: an activate between two due
  instants runs each once. `run_keeps_its_version`: every run records a version that no event changes. Witness and
  controls `activate_between_dues` (the key per version alone, or the bound per version alone: one run; both: the
  10:00 instant runs twice).
* `missed_window_runs_once` (law 2): with `catchUp` off, every event but a fire leaves the runs unchanged, and a fire
  adds at most the row of the LATEST due instant `≤ now` from its lower bound. In z0, from a schedule with no run,
  after any events, a fire of an active schedule of a published version with a due instant passed adds EXACTLY that
  row and moves `nxt` past it. Witness `three_day_outage_one_run`; control `catch_up_each_missed` (72 runs: a product
  choice the law excludes).
* `fire_needs_published` (law 3): a fire with `pub` on creates a run only if the version is stored and not retired in
  the fire's own state; `retired_ends_schedule`: in z0 such a fire ends the schedule, adds a task, creates no run, and
  ends its message. Control `retired_version_fires`.
* Law 3b ("a schedule that ends writes its task row: no due instant lost, none run twice").
  `end_writes_one_task`: in z0 a step writes a task exactly when it ends the schedule (a fire that finds the version
  gone, the retire that leaves no version in force carrying it), one, naming `due nxt`, the first due instant NOT
  FIRED. `ended_task_names_first_not_fired`: from a schedule with no run, after ANY events (reinstatements included),
  every due index from the first start below `nxt` is FIRED (covered by the run of its window) or NAMED (at or after an
  index a task names and before the current start: a gap between an end and a reinstatement), an ended schedule's last
  task names `due nxt` (so every index after it is named), every run is before `due nxt`, and every index from the
  current start below `nxt` is fired: no due instant is lost across any ends and reinstatements. `one_task_per_end`:
  with no reinstatement, an active schedule has no task and an ended one EXACTLY one, `[due nxt]`.
  `ended_schedule_frozen`: once ended, any events before a reinstatement change neither its runs, its tasks nor `nxt`. Witnesses and controls `retire_reinstate_names_task`
  (A to B with no schedule and back to A before the old row fires: z0's task names 10:00; `endAtFire` loses 10:00 and
  11:00 with no task), `task_names_latest_loses_window` (`taskAt` with `endAtFire`).
* `scheduled_step_judged` (law 4): BY EQUATION a scheduled step is allowed exactly when its run's row is the schedule's
  and `FlowAuthority`'s step allows it, and a step of a scheduled run is never a plain `FlowAuthority` step. `steps_by_flow` projects any
  schedule events onto `FlowAuthority.wrun sz0` (BY CONSTRUCTION), and `run_steps_rechecked` is
  `FlowAuthority.recheck_along_run` through it. Witness `scheduled_run_steps_rechecked` (the step pays; the rows
  narrowed by a table version activated without the row; the next step refused).
* `never_buried` (law 5), for every engine that answers a wait with `RetryAt`: a fire by the message's holder that
  leaves the schedule active gives the attempt back (`wait_keeps_attempts`); a fire that ends it answers success.
  Witness `seventy_two_waits`; control `wait_as_failure_buries`; witness `ended_message_delivered`.

Non-vacuity: `two_runners_one_run`, `three_day_outage_one_run`, `scheduled_run_steps_rechecked`, `seventy_two_waits`,
`ended_message_delivered`, `task_names_latest_loses_window`, `handover_runs_missed_once`, `retire_reinstate_names_task`,
the z0 halves of every control.

What it does NOT say. That a runner polls (liveness). The cron grammar and zones: `due` is given, strictly increasing
(World); an edit of the cron expression is not modelled, and the versions share one due sequence (a new version whose
`trigger.schedule` differs, or has none, is not modelled: World, the next due instant from the active version's).
Clock drift: a fire's `now` is free, so law 1 holds whatever the clocks (`Runner.clock_skew_two_holders`). The overlap of a slow run with the next fire (a per-flow concurrency
setting). The task row's resource (9.37 names it). The hash `H` is `Nat.pair` (injective); a real hash is injective up
to collisions (World). `.retire` stands for every way a version leaves `published`. Who may create a schedule: a row on
the trigger resource, judged like any write. A later activation of an ended schedule (Go: a new outbox row) is a
new schedule with its own start; the ended one's task stays.

The world the Go must make true (each a test):
* The schedule is the flow's (one outbox row per active flow, `trigger.schedule` of its active version): the
  last due instant fired is kept per FLOW and survives an `activate`; the run id is derived from (flow id, due
  instant), never the version; a run row records its `flow_version_id` at creation and its steps run that version.
  No principal, no `set_at`, no expiry.
* Creation sets the last-fired bound so the first due instant run is the first AFTER the creation instant (an hourly
  schedule created at 10:30 and fired at 10:31 makes no run).
* One outbox message per active schedule; its handler, in ONE SERIALIZABLE transaction (the one that answers the outbox
  row): computes the due sequence (a local time that does not exist fires at the next valid instant; a repeated one
  fires once); takes the LATEST due instant `≤ now` after the last fired; checks the version published; inserts the run
  with an id derived by a name-based hash of (flow id, due instant) (UUID v5 or v8, never v7), `ON CONFLICT (id)
  DO NOTHING`, never a second run on 23505; records the due instant fired; answers `RetryAt` the next due instant.
* A version not published ends the schedule with a task and answers success.
* (Go-must 7) The task is written by the transaction that ENDS the schedule: the one after which no version of
  the flow in force carries a schedule (a retire or deactivate of the version in force, the activate of a version with
  no `trigger.schedule`), and, for a version gone without such a transaction, the fire that finds it so. It names the
  first due instant NOT FIRED: the next due instant after the later of the latest `flow_runs.due_at` of this schedule
  and the instant the schedule started (Go-must 8's stamp), NEVER the instant a fire computed
  (`task_names_latest_loses_window`). It is unique on (flow, schedule start), so redeliveries and two runners write one
  (`end_writes_one_task`, `ended_schedule_frozen`); the old outbox row then ends (success). A handover to a version
  that carries a schedule writes none (the schedule goes on). Test (`retire_reinstate_names_task`): hourly, the engine
  down from before 10:00, B (no schedule) activated at 10:30, A put back at 11:30, the engine back at 12:00:01: one task
  naming 10:00, one run of 12:00, nothing else.
* (Go-must 8) A schedule is the flow's, with a stored start stamp (`flows.schedule_started_at`, the engine's
  alone), set when a version carrying a schedule takes force while none did, and KEPT across a handover to a version
  that carries one. A version's row may run the due instants after the later of the flow's latest `flow_runs.due_at`
  (any version) and that stamp, never from the new version's own activation, so a window the old row missed runs
  once after the handover (`handover_runs_missed_once`). The create of a schedule run refuses an instant before the
  stamp (it replaces `before_activation` for schedules); `due_passed` still refuses an instant at or before the latest
  run. Rewritten: docs/flow.md:184-187 and flow.go:60-62 (`ActivatedKey`'s comment), to say: "A schedule is the flow's,
  not a version's: while the versions in force one after another carry a schedule, every due instant from its start
  runs once (a missed window once, under the version in force when it fires), so a window missed before a handover runs
  after it. When no version in force carries a schedule, the schedule ends with a task naming the first due instant
  not fired; a later activation starts a new schedule from its own instant and never fires what fell due before it."
  Tests: A to B to A, all with a schedule, 10:00 missed: one run of 10:00; A to B (no schedule) to A: no run before the
  second activation, and Go-must 7's task.
* Every step of a scheduled run is judged by the rows as the flow's account (`FlowAuthority`'s TA1), no starter.
* Tests: an activate between two due instants runs each once (`activate_between_dues`); two runners on one due instant make one run; a 3-day outage makes one run; a retired version ends its
  schedule; DST spring-forward and fall-back each fire once; 72 waits keep the message's attempts at 0.
-/

namespace Z0laws.Schedule

open Z0laws.Conditions (V)
open Z0laws.Tables
open Z0laws.Sources
open Z0laws.Records
open Z0laws.FlowAuthority

/-! ## The model -/

/-- The run id: a hash of (schedule, due instant); `Nat.pair` stands for the hash. -/
def rid (sid t : ℕ) : V := .str (Nat.pair sid t)

theorem rid_inj (sid : ℕ) : Function.Injective (rid sid) := by
  intro a b h
  simp only [rid, V.str.injEq] at h
  exact (Nat.pair_eq_pair.1 h).2

/-- The schedule row: the version, the status, the first due index not yet fired, and (a ghost) the first due index
of the current schedule, set when it starts. -/
structure Sched where
  ver : ℕ
  active : Bool
  nxt : ℕ
  start : ℕ
  deriving DecidableEq

/-- The state a transaction reads: `FlowAuthority`'s world, the retired versions, the schedule, the run rows `(id, due instant)`,
the task rows (a count), the schedule's outbox message, the answers of the scheduled runs' steps (a ghost log). -/
structure SS where
  w : W
  retired : List ℕ
  s : Sched
  runs : List (V × ℕ)
  tasks : List ℕ
  msg : Z0Laws.Outbox.Status
  slog : List Bool
  rv : V → Option ℕ

/-- The context: `FlowAuthority`'s set keys; the schedule id, its due sequence, the attempts `N` of the outbox. -/
structure Ctx where
  keys : List (SetSrc × V)
  sid : ℕ
  due : ℕ → ℕ
  N : ℕ

/-- The engine's switches; z0: the defaults. -/
structure GEng where
  byDue : Bool := true
  guardLast : Bool := true
  catchUp : Bool := false
  pub : Bool := true
  waitAsFail : Bool := false
  byVer : Bool := false
  verBound : Bool := false
  taskAt : Bool := false
  endAtFire : Bool := false

def gz0 : GEng := {}

/-- The latest index `≥ k` whose due instant is `≤ now`, searching up (fuel `f`; adequate when every index `≥ k` due by `now` is below `k + f`:
`latestFrom_spec`). -/
def latestFrom (due : ℕ → ℕ) (now : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f + 1, k => if due k ≤ now then some ((latestFrom due now f (k + 1)).getD k) else none

/-- The lower bound of the search: the first index not yet fired (z0), or 0 (the record not read). -/
def lo (g : GEng) (s : Sched) : ℕ := if g.guardLast then s.nxt else 0

def pick (g : GEng) (X : Ctx) (s : Sched) (now : ℕ) : Option ℕ := latestFrom X.due now (now + 1 - X.due (lo g s)) (lo g s)

/-- The version is stored and not retired. -/
def published (st : SS) (i : ℕ) : Bool := (st.w.vers[i]?).isSome && !decide (i ∈ st.retired)

/-- The fire's check: the version published (`pub` off: not read). -/
def fireOK (g : GEng) (st : SS) : Bool := !g.pub || published st st.s.ver

/-- Insert if no row has the id. -/
def ins (rs : List (V × ℕ)) (x : V × ℕ) : List (V × ℕ) := if x.1 ∈ rs.map Prod.fst then rs else rs ++ [x]

/-- The run row of due index `k`, fired under version `v`: the id is `H(flow, due)`; the controls derive it from the
fire instant (`byDue` off) or from (flow, version, due) (`byVer`). -/
def runRow (g : GEng) (X : Ctx) (v now k : ℕ) : V × ℕ :=
  (if g.byDue then rid (if g.byVer then Nat.pair X.sid v else X.sid) (X.due k) else rid X.sid now, X.due k)

/-- The due indices a fire runs: the latest; the control: every one from `l` to it. -/
def toRun (g : GEng) (l m : ℕ) : List ℕ := if g.catchUp then (List.range (m + 1 - l)).map (l + ·) else [m]

/-- The fire's runs; a run row created now records the version it runs (`rv`), never changed after. -/
def runOf (g : GEng) (X : Ctx) (st : SS) (now m : ℕ) : SS :=
  { st with s := { st.s with nxt := m + 1 },
            runs := (toRun g (lo g st.s) m).foldl (fun rs k => ins rs (runRow g X st.s.ver now k)) st.runs,
            rv := fun r => (st.rv r).or (if r ∈ ((toRun g (lo g st.s) m).foldl
              (fun rs k => ins rs (runRow g X st.s.ver now k)) st.runs).map Prod.fst then some st.s.ver else none) }

/-- The instant a task names: the first due instant with no run (z0); the control `taskAt`: the instant the fire picked. -/
def taskOf (g : GEng) (X : Ctx) (st : SS) (m : ℕ) : ℕ := if g.taskAt then X.due m else X.due st.s.nxt

/-- The schedule ends with one task row naming the instant `t`. -/
def suspend (st : SS) (t : ℕ) : SS := { st with s := { st.s with active := false }, tasks := st.tasks ++ [t] }

/-- The fire's effect on the schedule, the runs and the tasks. -/
def fireS (g : GEng) (X : Ctx) (st : SS) (now : ℕ) : SS :=
  match st.s.active, pick g X st.s now with
  | true, some m => if fireOK g st then runOf g X st now m else suspend st (taskOf g X st m)
  | _, _ => st

/-- The fire's answer to the message: wait for the next due instant while active, success once ended. -/
def answer (g : GEng) (X : Ctx) (st : SS) (r now : ℕ) : Runner.RAct :=
  if st.s.active then (if g.waitAsFail then .base (.fail r now) else .retryAt r (X.due st.s.nxt))
  else .base (.done r)

/-- One fire by runner `r` at `now`: its effect and its answer, one transaction. -/
def fire (g : GEng) (X : Ctx) (st : SS) (r now : ℕ) : SS :=
  { fireS g X st now with
    msg := (Runner.nextR X.N (fireS g X st now).msg (answer g X (fireS g X st now) r now)).getD
      (fireS g X st now).msg }

/-- A step of the scheduled run `r`, decided in the state its transaction reads: the run's row is the schedule's (its
id is in `runs`) AND `FlowAuthority`'s step of the version the RUN records (`rv`, fixed at its fire: an `activate` since does not
change it) allows it (the flow's account, no starter). -/
def schedStep (X : Ctx) (st : SS) (r : V) (x : Call) : Bool :=
  decide (r ∈ st.runs.map Prod.fst) &&
    match st.rv r with
    | some v => stepOKg sz0 X.keys st.w v r [] x
    | none => false

/-- A `FlowAuthority` event that is a step of one of the schedule's runs: such a step is taken only as `.run`. -/
def schedRun (st : SS) : FEv → Bool
  | .step _ r _ _ => decide (r ∈ st.runs.map Prod.fst)
  | _ => false

/-- The events: any event of `FlowAuthority`'s world (publish, step of a run that is not the schedule's, a table activated, a write to the store), a version leaving
`published`, a claim of the message, a fire, a step of a scheduled run. -/
inductive SEv
  | fa (e : FEv)
  | retire (i : ℕ)
  | claim (r now : ℕ)
  | fire (r now : ℕ)
  | run (r : V) (x : Call)
  | activate (i b : ℕ)
  | reinstate (b : ℕ)

def sstep (g : GEng) (X : Ctx) (st : SS) : SEv → Option SS
  | .fa e => if schedRun st e then none else (wstep sz0 X.keys st.w e).map fun w => { st with w := w }
  | .run r x => some { st with slog := st.slog ++ [schedStep X st r x] }
  | .retire i =>
    if !g.endAtFire && st.s.active && decide (i = st.s.ver) then
      some (suspend { st with retired := i :: st.retired } (X.due st.s.nxt))
    else some { st with retired := i :: st.retired }
  | .claim r now => some { st with msg := (Runner.nextR X.N st.msg (.base (.claim r now))).getD st.msg }
  | .fire r now => some (fire g X st r now)
  | .activate i b =>
    if i = st.s.ver then none
    else some { st with s := { st.s with ver := i, nxt := if g.verBound then b else st.s.nxt },
                        retired := st.s.ver :: st.retired.erase i }
  | .reinstate b =>
    if st.s.active then
      if st.s.ver ∈ st.retired then
        some { st with retired := st.retired.erase st.s.ver,
                       s := { st.s with nxt := if g.endAtFire then max st.s.nxt b else st.s.nxt } }
      else none
    else some { st with retired := st.retired.erase st.s.ver,
                        s := { st.s with active := true, nxt := max st.s.nxt b, start := max st.s.nxt b },
                        msg := .pending 0 (X.due (max st.s.nxt b)) }

def srun (g : GEng) (X : Ctx) : SS → List SEv → Option SS
  | st, [] => some st
  | st, e :: es => (sstep g X st e).bind fun st' => srun g X st' es

/-! ## The latest due instant -/

theorem latestFrom_spec (due : ℕ → ℕ) (now : ℕ) :
    ∀ f k, (∀ j, k ≤ j → due j ≤ now → j < k + f) → (latestFrom due now f k = none ↔ now < due k) ∧
      ∀ m, latestFrom due now f k = some m → k ≤ m ∧ due m ≤ now ∧ now < due (m + 1) := by
  intro f
  induction f with
  | zero =>
    intro k hk
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun m hm => by simp [latestFrom] at hm⟩
    by_contra hc
    have := hk k le_rfl (by omega)
    omega
  | succ f ih =>
    intro k hk
    have ih' := ih (k + 1) (fun j hj hdj => by have := hk j (by omega) hdj; omega)
    by_cases hdk : due k ≤ now
    · simp only [latestFrom, hdk, ↓reduceIte, reduceCtorEq, false_iff, not_lt, Option.some.injEq, true_and]
      refine fun m hm => ?_
      cases h' : latestFrom due now f (k + 1) with
      | none => rw [h', Option.getD_none] at hm; subst hm; exact ⟨le_rfl, hdk, ih'.1.1 h'⟩
      | some m' =>
        rw [h', Option.getD_some] at hm; subst hm
        obtain ⟨a, b, c⟩ := ih'.2 _ h'
        exact ⟨by omega, b, c⟩
    · simp only [latestFrom, hdk, ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true, true_iff]
      omega

/-- A strictly increasing due sequence gains at least one per index. -/
theorem due_gap (due : ℕ → ℕ) (hd : StrictMono due) (k : ℕ) : ∀ n, due k + n ≤ due (k + n)
  | 0 => le_rfl
  | n + 1 => by
    have h1 := due_gap due hd k n
    have h2 : due (k + n) < due (k + n + 1) := hd (Nat.lt_add_one (k + n))
    show due k + (n + 1) ≤ due (k + n + 1)
    omega

/-- `pick` is the latest due index `≤ now` from the lower bound, or none when the bound's instant is after `now`. -/
theorem pick_spec (g : GEng) (X : Ctx) (hd : StrictMono X.due) (s : Sched) (now : ℕ) :
    (pick g X s now = none ↔ now < X.due (lo g s)) ∧
      ∀ m, pick g X s now = some m → lo g s ≤ m ∧ X.due m ≤ now ∧ now < X.due (m + 1) := by
  refine latestFrom_spec X.due now _ (lo g s) fun j hj hdj => ?_
  have := due_gap X.due hd (lo g s) (j - lo g s)
  rw [Nat.add_sub_cancel' hj] at this
  omega

/-! ## The fire's cases -/

theorem fireS_cases (g : GEng) (X : Ctx) (st : SS) (now : ℕ) :
    fireS g X st now = st ∨ ∃ m, st.s.active = true ∧ pick g X st.s now = some m ∧
      ((fireOK g st = true ∧ fireS g X st now = runOf g X st now m) ∨
       (fireOK g st = false ∧ fireS g X st now = suspend st (taskOf g X st m))) := by
  unfold fireS
  rcases ha : st.s.active with _ | _ <;> rcases hp : pick g X st.s now with _ | m
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · refine Or.inr ⟨m, rfl, rfl, ?_⟩
    by_cases hk : fireOK g st = true
    · exact Or.inl ⟨hk, if_pos hk⟩
    · exact Or.inr ⟨by simpa using hk, if_neg hk⟩

theorem fireS_w (g : GEng) (X : Ctx) (st : SS) (now : ℕ) : (fireS g X st now).w = st.w := by
  rcases fireS_cases g X st now with h | ⟨m, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h] <;> rfl

theorem fireS_msg (g : GEng) (X : Ctx) (st : SS) (now : ℕ) : (fireS g X st now).msg = st.msg := by
  rcases fireS_cases g X st now with h | ⟨m, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h] <;> rfl

theorem sstep_fa {g : GEng} {X : Ctx} {st st' : SS} {e : FEv} (h : sstep g X st (.fa e) = some st') :
    ∃ w, wstep sz0 X.keys st.w e = some w ∧ st' = { st with w := w } := by
  simp only [sstep] at h
  split_ifs at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨w, hw, rfl⟩

/-! ## Law 1: one run per due instant -/

/-- The ids are distinct and each is the hash of its row's due instant. -/
def IdInv (sid : ℕ) (rs : List (V × ℕ)) : Prop := (rs.map Prod.fst).Nodup ∧ ∀ y ∈ rs, y.1 = rid sid y.2

theorem ins_mem {rs : List (V × ℕ)} {x y : V × ℕ} (h : y ∈ ins rs x) : y ∈ rs ∨ y = x := by
  unfold ins at h
  split_ifs at h
  · exact Or.inl h
  · simpa using h

theorem ins_inv {sid : ℕ} {rs : List (V × ℕ)} {x : V × ℕ} (h : IdInv sid rs) (hx : x.1 = rid sid x.2) :
    IdInv sid (ins rs x) := by
  refine ⟨?_, fun y hy => (ins_mem hy).elim (h.2 y) (fun e => e ▸ hx)⟩
  unfold ins
  split_ifs with hm
  · exact h.1
  · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    exact ⟨h.1, List.nodup_singleton _,
      fun a ha b hb hab => hm (by rw [← List.mem_singleton.1 hb, ← hab]; exact ha)⟩

theorem foldl_ins_inv (sid : ℕ) (f : ℕ → V × ℕ) (hf : ∀ k, (f k).1 = rid sid (f k).2) :
    ∀ (ks : List ℕ) (rs : List (V × ℕ)), IdInv sid rs → IdInv sid (ks.foldl (fun rs k => ins rs (f k)) rs)
  | [], _, h => h
  | k :: ks, rs, h => foldl_ins_inv sid f hf ks _ (ins_inv h (hf k))

/-- A retire moves no run, no step of `FlowAuthority`'s world, no recorded version, and neither `nxt` nor the start. -/
theorem sstep_retire_shape {g : GEng} {X : Ctx} {st st' : SS} {i : ℕ} (h : sstep g X st (.retire i) = some st') :
    st'.runs = st.runs ∧ st'.w = st.w ∧ st'.rv = st.rv ∧ st'.s.nxt = st.s.nxt ∧ st'.s.start = st.s.start := by
  simp only [sstep] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [suspend]

/-- A reinstate moves no run, no step of `FlowAuthority`'s world, no recorded version, and never moves `nxt` back. -/
theorem sstep_reinstate_shape {g : GEng} {X : Ctx} {st st' : SS} {b : ℕ} (h : sstep g X st (.reinstate b) = some st') :
    st'.runs = st.runs ∧ st'.w = st.w ∧ st'.rv = st.rv ∧ st.s.nxt ≤ st'.s.nxt := by
  simp only [sstep] at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp <;> split_ifs <;> simp

theorem sstep_idinv (g : GEng) (hg : g.byDue = true) (hv : g.byVer = false) (X : Ctx) (st st' : SS) (e : SEv)
    (h : sstep g X st e = some st') (hi : IdInv X.sid st.runs) : IdInv X.sid st'.runs := by
  cases e with
  | fa e =>
    obtain ⟨w, -, rfl⟩ := sstep_fa h; exact hi
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact hi
  | retire i => rw [(sstep_retire_shape h).1]; exact hi
  | reinstate b => rw [(sstep_reinstate_shape h).1]; exact hi
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact hi
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    show IdInv X.sid (fireS g X st now).runs
    rcases fireS_cases g X st now with h | ⟨m, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h]
    · exact hi
    · exact foldl_ins_inv X.sid _ (fun k => by simp [runRow, hg, hv]) _ _ hi
    · exact hi
  | activate i b =>
    simp only [sstep] at h; split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> exact hi

theorem srun_inv {I : SS → Prop} (g : GEng) (X : Ctx)
    (hs : ∀ st st' e, sstep g X st e = some st' → I st → I st') :
    ∀ (es : List SEv) (st st' : SS), srun g X st es = some st' → I st → I st'
  | [], st, st', h, hi => by cases h; exact hi
  | e :: es, st, st', h, hi => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    exact srun_inv g X hs es st1 st' h2 (hs st st1 e h1 hi)

/-- Rule (law 1): "over any interleaving of any number of deliveries (overlapping leases, crashes, redeliveries), a
schedule has at most one run per due instant". For every engine that derives the run id from the due instant (any
other switch), after ANY events (fires by any runner at any instant, in any order), from a schedule with no run: the
due instants of the run rows are pairwise distinct, and every row's id is `H(schedule, due)`. -/
theorem one_run_per_due (g : GEng) (hg : g.byDue = true) (hv : g.byVer = false) (X : Ctx) (es : List SEv) (st st' : SS)
    (h0 : st.runs = []) (h : srun g X st es = some st') :
    (st'.runs.map Prod.snd).Nodup ∧ ∀ y ∈ st'.runs, y.1 = rid X.sid y.2 := by
  have hi : IdInv X.sid st'.runs :=
    srun_inv (I := fun s => IdInv X.sid s.runs) g X (fun a b e h => sstep_idinv g hg hv X a b e h) es st st' h
      (by rw [h0]; exact ⟨List.nodup_nil, by simp⟩)
  refine ⟨?_, hi.2⟩
  have hm : st'.runs.map Prod.fst = (st'.runs.map Prod.snd).map (rid X.sid) := by
    rw [List.map_map]; exact List.map_congr_left hi.2
  exact List.Nodup.of_map (rid X.sid) (hm ▸ hi.1)

/-- Rule ("a due instant runs once per (flow, instant), not per version: an `activate` between two
due instants does not run one twice"). The schedule is the flow's (`sid` is the flow), and `activate` (a new active
version, the old retired) is one of the events `one_run_per_due` ranges over: for every engine whose run id is
(flow, due), after ANY events, activates included, the run rows' due instants are pairwise distinct. Witness and
controls `activate_between_dues` (the key per version AND the bound per version: two runs of one instant). -/
theorem activate_keeps_one_run_per_due (g : GEng) (hg : g.byDue = true) (hv : g.byVer = false) (X : Ctx)
    (es : List SEv) (st st' : SS) (h0 : st.runs = []) (h : srun g X st es = some st') :
    (st'.runs.map Prod.snd).Nodup ∧ ∀ y ∈ st'.runs, y.1 = rid X.sid y.2 :=
  one_run_per_due g hg hv X es st st' h0 h

/-- Each event keeps a run's recorded version, and records one for every run row it creates. -/
theorem sstep_rv (g : GEng) (X : Ctx) (st st' : SS) (e : SEv) (h : sstep g X st e = some st')
    (hr : ∀ y ∈ st.runs, st.rv y.1 ≠ none) :
    (∀ r v, st.rv r = some v → st'.rv r = some v) ∧ ∀ y ∈ st'.runs, st'.rv y.1 ≠ none := by
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; exact ⟨fun _ _ h => h, hr⟩
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact ⟨fun _ _ h => h, hr⟩
  | retire i =>
    obtain ⟨h1, -, h3, -⟩ := sstep_retire_shape h
    exact ⟨fun _ _ h => h3 ▸ h, fun y hy => by rw [h3]; exact hr y (h1 ▸ hy)⟩
  | reinstate b =>
    obtain ⟨h1, -, h3, -⟩ := sstep_reinstate_shape h
    exact ⟨fun _ _ h => h3 ▸ h, fun y hy => by rw [h3]; exact hr y (h1 ▸ hy)⟩
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact ⟨fun _ _ h => h, hr⟩
  | activate i b =>
    simp only [sstep] at h; split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> exact ⟨fun _ _ h => h, hr⟩
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    show (∀ r v, st.rv r = some v → (fireS g X st now).rv r = some v) ∧
      ∀ y ∈ (fireS g X st now).runs, (fireS g X st now).rv y.1 ≠ none
    rcases fireS_cases g X st now with h | ⟨m, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h]
    · exact ⟨fun _ _ h => h, hr⟩
    · refine ⟨fun r v hv => by simp [runOf, hv], fun y hy => ?_⟩
      simp only [runOf] at hy ⊢
      cases hq : st.rv y.1 with
      | some v => simp
      | none => simp [List.mem_map_of_mem (f := Prod.fst) hy]
    · exact ⟨fun _ _ h => h, hr⟩

/-- Rule ("a run is tied to its version: activating a new version lets the old run finish on the old
one"): after ANY events, every run row has a recorded version, and a version once recorded for a run never changes
(an `activate` changes the schedule's version, never a run's); `schedStep` judges each step under the run's own
version (`scheduled_step_judged`). -/
theorem run_keeps_its_version (g : GEng) (X : Ctx) :
    ∀ (es : List SEv) (st st' : SS), srun g X st es = some st' → (∀ y ∈ st.runs, st.rv y.1 ≠ none) →
      (∀ r v, st.rv r = some v → st'.rv r = some v) ∧ ∀ y ∈ st'.runs, st'.rv y.1 ≠ none
  | [], st, st', h, hr => by cases h; exact ⟨fun _ _ h => h, hr⟩
  | e :: es, st, st', h, hr => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    obtain ⟨a, b⟩ := sstep_rv g X st st1 e h1 hr
    obtain ⟨c, d⟩ := run_keeps_its_version g X es st1 st' h2 b
    exact ⟨fun r v hv => c r v (a r v hv), d⟩

/-! ## Law 2: a missed window runs once -/

/-- Rule (law 2, every engine that does not catch up): "between two consecutive fires at most ONE run is created, for
the latest due instant passed": an event that is not a fire leaves the runs unchanged; a fire adds at most the one
row of the latest due index `m` with `due m ≤ now`, from the lower bound (`nxt` in z0). -/
theorem one_fire_at_most_one_run (g : GEng) (hc : g.catchUp = false) (X : Ctx) (hd : StrictMono X.due)
    (st st' : SS) (e : SEv) (h : sstep g X st e = some st') :
    st'.runs = st.runs ∨ ∃ r now m, e = .fire r now ∧ st.s.active = true ∧
      lo g st.s ≤ m ∧ X.due m ≤ now ∧ now < X.due (m + 1) ∧ st'.runs = ins st.runs (runRow g X st.s.ver now m) := by
  cases e with
  | fa e =>
    obtain ⟨w, -, rfl⟩ := sstep_fa h; exact Or.inl rfl
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | retire i => exact Or.inl (sstep_retire_shape h).1
  | reinstate b => exact Or.inl (sstep_reinstate_shape h).1
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    show (fireS g X st now).runs = st.runs ∨ _
    rcases fireS_cases g X st now with h | ⟨m, ha, hp, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h]
    · exact Or.inl rfl
    · obtain ⟨a, b, c⟩ := (pick_spec g X hd st.s now).2 m hp
      exact Or.inr ⟨r, now, m, rfl, ha, a, b, c, by
        change (fireS g X st now).runs = _; rw [h]; simp [runOf, toRun, hc]⟩
    · exact Or.inl rfl
  | activate i b =>
    simp only [sstep] at h; split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> exact Or.inl rfl

/-- z0's invariant: law 1's, and every run's due instant is before the first not yet fired. -/
def InvZ (X : Ctx) (st : SS) : Prop := IdInv X.sid st.runs ∧ ∀ y ∈ st.runs, y.2 < X.due st.s.nxt

theorem sstep_invZ (X : Ctx) (hd : StrictMono X.due) (st st' : SS) (e : SEv) (h : sstep gz0 X st e = some st')
    (hi : InvZ X st) : InvZ X st' := by
  refine ⟨sstep_idinv gz0 rfl rfl X st st' e h hi.1, ?_⟩
  cases e with
  | fa e =>
    obtain ⟨w, -, rfl⟩ := sstep_fa h; exact hi.2
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact hi.2
  | retire i =>
    obtain ⟨h1, -, -, h4, -⟩ := sstep_retire_shape h
    rw [h1, h4]; exact hi.2
  | reinstate b =>
    obtain ⟨h1, -, -, h4⟩ := sstep_reinstate_shape h
    rw [h1]; exact fun y hy => lt_of_lt_of_le (hi.2 y hy) (hd.monotone h4)
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact hi.2
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    show ∀ y ∈ (fireS gz0 X st now).runs, y.2 < X.due (fireS gz0 X st now).s.nxt
    rcases fireS_cases gz0 X st now with h | ⟨m, -, hp, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h]
    · exact hi.2
    · obtain ⟨a, -, -⟩ := (pick_spec gz0 X hd st.s now).2 m hp
      have hlt : X.due m < X.due (m + 1) := hd (Nat.lt_succ_self m)
      have hle : X.due st.s.nxt ≤ X.due m := hd.monotone a
      intro y hy
      simp only [runOf, toRun, gz0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil] at hy ⊢
      rcases ins_mem hy with hy | rfl
      · exact lt_of_lt_of_le (hi.2 y hy) (hle.trans hlt.le)
      · exact hlt
    · exact hi.2
  | activate i b =>
    simp only [sstep] at h; split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> first | exact hi.2 | simp_all [gz0]

/-- Rule (law 2): "between two consecutive fires at most ONE run is created, for the latest due instant passed, and
exactly one when a due instant passed and the version is published". Part 1: `one_fire_at_most_one_run` for z0. Part 2: in
z0, after ANY events from a schedule with no run, a fire of the active schedule whose first unfired due instant has
passed and whose version is published adds EXACTLY the row of the latest due index `m ≤ now`, and moves
`nxt` to `m + 1`. -/
theorem missed_window_runs_once (X : Ctx) (hd : StrictMono X.due) :
    (∀ st st' e, sstep gz0 X st e = some st' → st'.runs = st.runs ∨ ∃ r now m, e = .fire r now ∧
      st.s.active = true ∧ st.s.nxt ≤ m ∧ X.due m ≤ now ∧ now < X.due (m + 1) ∧
      st'.runs = ins st.runs (rid X.sid (X.due m), X.due m)) ∧
    ∀ (es : List SEv) (st0 st : SS) (r now : ℕ), st0.runs = [] → srun gz0 X st0 es = some st →
      st.s.active = true → X.due st.s.nxt ≤ now → published st st.s.ver = true →
      ∃ m, st.s.nxt ≤ m ∧ X.due m ≤ now ∧ now < X.due (m + 1) ∧
        (fire gz0 X st r now).runs = st.runs ++ [(rid X.sid (X.due m), X.due m)] ∧
        (fire gz0 X st r now).s.nxt = m + 1 := by
  refine ⟨fun st st' e h => ?_, fun es st0 st r now h0 hr ha hn hk => ?_⟩
  · simpa [runRow, lo, gz0] using one_fire_at_most_one_run gz0 rfl X hd st st' e h
  · have hi : InvZ X st := srun_inv (I := InvZ X) gz0 X (fun a b e h => sstep_invZ X hd a b e h) es st0 st hr
      ⟨by rw [h0]; exact ⟨List.nodup_nil, by simp⟩, by simp [h0]⟩
    have hlo : lo gz0 st.s = st.s.nxt := rfl
    obtain ⟨m, hp⟩ : ∃ m, pick gz0 X st.s now = some m := by
      cases hp : pick gz0 X st.s now with
      | none => have := ((pick_spec gz0 X hd st.s now).1.1 hp); rw [hlo] at this; omega
      | some m => exact ⟨m, rfl⟩
    obtain ⟨a, b, c⟩ := (pick_spec gz0 X hd st.s now).2 m hp
    rw [hlo] at a
    have hf : fireS gz0 X st now = runOf gz0 X st now m := by
      unfold fireS; rw [ha, hp]; exact if_pos (by simp [fireOK, gz0, hk])
    have hnot : rid X.sid (X.due m) ∉ st.runs.map Prod.fst := by
      intro hm
      obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
      have := rid_inj X.sid ((hi.1.2 y hy).symm.trans hy1)
      have := hi.2 y hy
      have := hd.monotone a
      omega
    refine ⟨m, a, b, c, ?_, ?_⟩
    · show (fireS gz0 X st now).runs = _
      rw [hf]; simp [runOf, toRun, gz0, ins, runRow, hnot]
    · show (fireS gz0 X st now).s.nxt = _
      rw [hf]; rfl

/-! ## Law 3: a fire needs the version published -/

/-- Rule (law 3): "a fire creates a run only if the version is published": for every engine that reads the version's
status, a row the fire adds was added in a state where the version is stored and not retired, read in the fire's own
state. -/
theorem fire_needs_published (g : GEng) (hp : g.pub = true) (X : Ctx) (st : SS) (r now : ℕ) (y : V × ℕ)
    (hy : y ∈ (fire g X st r now).runs) (hn : y ∉ st.runs) :
    (st.w.vers[st.s.ver]?).isSome = true ∧ st.s.ver ∉ st.retired := by
  change y ∈ (fireS g X st now).runs at hy
  rcases fireS_cases g X st now with h | ⟨m, -, -, ⟨hk, -⟩ | ⟨-, h⟩⟩
  · rw [h] at hy; exact absurd hy hn
  · simpa [fireOK, published, hp] using hk
  · rw [h] at hy; exact absurd hy hn

/-- Rule (law 3, z0): "a fire of a version no longer published ends the schedule with a task row, creates no run, and
ends its message". -/
theorem retired_ends_schedule (X : Ctx) (st : SS) (r now m : ℕ) (ha : st.s.active = true)
    (hp : pick gz0 X st.s now = some m) (hk : published st st.s.ver = false) :
    (fire gz0 X st r now).s = { st.s with active := false } ∧ (fire gz0 X st r now).tasks = st.tasks ++ [X.due st.s.nxt] ∧
      (fire gz0 X st r now).runs = st.runs ∧ (fire gz0 X st r now).msg = .delivered := by
  have hf : fireS gz0 X st now = suspend st (X.due st.s.nxt) := by
    unfold fireS; rw [ha, hp]; exact if_neg (by simp [fireOK, gz0, hk])
  refine ⟨by simp [fire, hf, suspend], by simp [fire, hf, suspend], by simp [fire, hf, suspend], ?_⟩
  simp only [fire, hf, answer, suspend, Bool.false_eq_true, ↓reduceIte]
  cases st.msg <;> rfl

/-! ## Law 3b: an end writes one task naming the first due instant not fired -/

/-- Every due index from `n0` below the first unfired one is covered by the run of its window: a run of an index at
or after it and below `nxt` (a missed window runs its latest instant, law 2). -/
def Cov (X : Ctx) (n0 : ℕ) (st : SS) : Prop :=
  ∀ k, n0 ≤ k → k < st.s.nxt → ∃ j, k ≤ j ∧ j < st.s.nxt ∧ (rid X.sid (X.due j), X.due j) ∈ st.runs

/-- z0's invariant of the end: law 2's `InvZ`, the coverage from the current schedule's start, and, once ended, the
last task names the first due instant not fired. -/
def EndInv (X : Ctx) (st : SS) : Prop :=
  InvZ X st ∧ Cov X st.s.start st ∧ (st.s.active = false → st.tasks.getLast? = some (X.due st.s.nxt))

theorem ins_keeps {rs : List (V × ℕ)} {x y : V × ℕ} (h : y ∈ rs) : y ∈ ins rs x := by
  unfold ins; split_ifs
  · exact h
  · exact List.mem_append_left _ h

theorem sstep_endInv (X : Ctx) (hd : StrictMono X.due) (st st' : SS) (e : SEv)
    (h : sstep gz0 X st e = some st') (hi : EndInv X st) : EndInv X st' := by
  have hz : InvZ X st' := sstep_invZ X hd st st' e h hi.1
  obtain ⟨hz0, hc, hf⟩ := hi
  -- an event that keeps the schedule's `nxt`, start and `active`, the runs and the tasks
  have keep : st'.s.nxt = st.s.nxt → st'.s.start = st.s.start → st'.s.active = st.s.active → st'.runs = st.runs →
      st'.tasks = st.tasks → EndInv X st' := fun h1 h0 h2 h3 h4 =>
    ⟨hz, fun k a b => by rw [h1, h3]; rw [h1] at b; rw [h0] at a; exact hc k a b,
      fun ha => by rw [h4, h1]; exact hf (h2 ▸ ha)⟩
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; exact keep rfl rfl rfl rfl rfl
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact keep rfl rfl rfl rfl rfl
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact keep rfl rfl rfl rfl rfl
  | retire i =>
    simp only [sstep, gz0, Bool.not_false, Bool.true_and] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨hz, fun k a b => hc k a b, fun _ => by simp [suspend]⟩
    · simp only [Option.some.injEq] at h; subst h; exact keep rfl rfl rfl rfl rfl
  | reinstate b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hr
    · simp only [Option.some.injEq] at h; subst h; exact keep rfl rfl rfl rfl rfl
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨hz, fun k a b' => ?_, fun h' => by simp at h'⟩
      simp only at a b'; omega
  | activate i b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; exact keep rfl rfl rfl rfl rfl
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    have e1 : (fire gz0 X st r now).s = (fireS gz0 X st now).s := rfl
    have e2 : (fire gz0 X st r now).runs = (fireS gz0 X st now).runs := rfl
    have e3 : (fire gz0 X st r now).tasks = (fireS gz0 X st now).tasks := rfl
    refine ⟨hz, ?_⟩
    unfold Cov; rw [e1, e2, e3]
    rcases fireS_cases gz0 X st now with hs | ⟨m, ha, hp, ⟨-, hs⟩ | ⟨-, hs⟩⟩ <;> rw [hs]
    · exact ⟨hc, hf⟩
    · obtain ⟨a, -, -⟩ := (pick_spec gz0 X hd st.s now).2 m hp
      have a' : st.s.nxt ≤ m := a
      have hx : (rid X.sid (X.due m), X.due m) ∈ (runOf gz0 X st now m).runs := by
        simp only [runOf, toRun, gz0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, runRow]
        unfold ins; split_ifs with hm
        · obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
          have h2 := rid_inj X.sid ((hz0.1.2 y hy).symm.trans hy1)
          have : y = (rid X.sid (X.due m), X.due m) := Prod.ext hy1 h2
          exact this ▸ hy
        · simp
      have hsub : ∀ y ∈ st.runs, y ∈ (runOf gz0 X st now m).runs := fun y hy => by
        simp only [runOf, toRun, gz0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        exact ins_keeps hy
      have hY' : (runOf gz0 X st now m).s.nxt = m + 1 := rfl
      have hS : (runOf gz0 X st now m).s.start = st.s.start := rfl
      have hA : (runOf gz0 X st now m).s.active = st.s.active := rfl
      refine ⟨fun k hk1 hk2 => ?_, fun h' => by rw [hA, ha] at h'; cases h'⟩
      rw [hS] at hk1
      simp only [hY'] at hk2 ⊢
      by_cases hkn : k < st.s.nxt
      · obtain ⟨j, h1, h2, h3⟩ := hc k hk1 hkn
        exact ⟨j, h1, by omega, hsub _ h3⟩
      · exact ⟨m, by omega, by omega, hx⟩
    · refine ⟨fun k a b => hc k a b, fun _ => ?_⟩
      simp [suspend, taskOf, gz0]

/-- Rule (law 3b: "an end of the schedule writes one task, and loses no due instant"). In z0, ONE step (any
event: a fire that finds the version gone, the retire that leaves no version in force carrying the schedule, any
other) writes a task exactly when it ends the schedule, and then exactly one, naming the first due instant not fired
at that moment; no other step writes one. -/
theorem end_writes_one_task (X : Ctx) (st st' : SS) (e : SEv) (h : sstep gz0 X st e = some st') :
    st'.tasks = if st.s.active && !st'.s.active then st.tasks ++ [X.due st.s.nxt] else st.tasks := by
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; simp
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; simp
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; simp
  | retire i =>
    simp only [sstep, gz0, Bool.not_false, Bool.true_and] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      simp [suspend, hx.1]
    · simp only [Option.some.injEq] at h; subst h; simp
  | reinstate b =>
    simp only [sstep] at h
    split_ifs at h with ha hr <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [ha]
  | activate i b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; simp
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    change (fireS gz0 X st now).tasks =
      if st.s.active && !(fireS gz0 X st now).s.active then st.tasks ++ [X.due st.s.nxt] else st.tasks
    rcases fireS_cases gz0 X st now with hs | ⟨m, ha, hp, ⟨-, hs⟩ | ⟨-, hs⟩⟩ <;> rw [hs]
    · simp
    · simp [runOf, ha]
    · simp [suspend, taskOf, gz0, ha]

/-- No due instant lost (from the first start `n0`): every due index below `nxt` is covered by the run of its window,
or lies at or after an index some task names and before the current schedule's start (a gap between an end and a
reinstatement); and the start is at most `nxt`. -/
def LossInv (X : Ctx) (n0 : ℕ) (st : SS) : Prop :=
  st.s.start ≤ st.s.nxt ∧
  ∀ k, n0 ≤ k → k < st.s.nxt → (∃ j, k ≤ j ∧ j < st.s.nxt ∧ (rid X.sid (X.due j), X.due j) ∈ st.runs) ∨
    (∃ i, X.due i ∈ st.tasks ∧ i ≤ k ∧ k < st.s.start)

theorem sstep_lossInv (X : Ctx) (hd : StrictMono X.due) (n0 : ℕ) (st st' : SS) (e : SEv)
    (h : sstep gz0 X st e = some st') (he : EndInv X st) (hl : LossInv X n0 st) : LossInv X n0 st' := by
  obtain ⟨hsn, hl⟩ := hl
  -- an event that keeps `nxt`, the start and the runs, and keeps every task
  have keep : st'.s.nxt = st.s.nxt → st'.s.start = st.s.start → st'.runs = st.runs →
      (∀ t ∈ st.tasks, t ∈ st'.tasks) → LossInv X n0 st' := fun h1 h0 h3 h4 =>
    ⟨by rw [h1, h0]; exact hsn, fun k a b => by
      rw [h1] at b ⊢; rw [h3, h0]
      rcases hl k a b with ⟨j, h5, h6, h7⟩ | ⟨i, h5, h6, h7⟩
      · exact Or.inl ⟨j, h5, h6, h7⟩
      · exact Or.inr ⟨i, h4 _ h5, h6, h7⟩⟩
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; exact keep rfl rfl rfl (fun _ h => h)
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact keep rfl rfl rfl (fun _ h => h)
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact keep rfl rfl rfl (fun _ h => h)
  | retire i =>
    obtain ⟨h1, -, -, h4, h5⟩ := sstep_retire_shape h
    refine keep h4 h5 h1 (fun t ht => ?_)
    simp only [sstep] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [suspend, ht]
  | activate i b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; exact keep rfl rfl rfl (fun _ h => h)
  | reinstate b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha hr
    · simp only [Option.some.injEq] at h; subst h; exact keep rfl rfl rfl (fun _ h => h)
    · simp only [Option.some.injEq] at h; subst h
      have ha' : st.s.active = false := by simpa using ha
      have hlast : X.due st.s.nxt ∈ st.tasks := List.mem_of_getLast? (he.2.2 ha')
      refine ⟨le_refl _, fun k a b' => ?_⟩
      simp only at b' ⊢
      by_cases hk : k < st.s.nxt
      · rcases hl k a hk with ⟨j, h5, h6, h7⟩ | ⟨i, h5, h6, h7⟩
        · exact Or.inl ⟨j, h5, by omega, h7⟩
        · exact Or.inr ⟨i, h5, h6, by omega⟩
      · exact Or.inr ⟨st.s.nxt, hlast, by omega, b'⟩
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    have e1 : (fire gz0 X st r now).s = (fireS gz0 X st now).s := rfl
    have e2 : (fire gz0 X st r now).runs = (fireS gz0 X st now).runs := rfl
    have e3 : (fire gz0 X st r now).tasks = (fireS gz0 X st now).tasks := rfl
    unfold LossInv; rw [e1, e2, e3]
    rcases fireS_cases gz0 X st now with hs | ⟨m, ha, hp, ⟨-, hs⟩ | ⟨-, hs⟩⟩ <;> rw [hs]
    · exact ⟨hsn, hl⟩
    · obtain ⟨a, -, -⟩ := (pick_spec gz0 X hd st.s now).2 m hp
      have a' : st.s.nxt ≤ m := a
      have hx : (rid X.sid (X.due m), X.due m) ∈ (runOf gz0 X st now m).runs := by
        simp only [runOf, toRun, gz0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, runRow]
        unfold ins; split_ifs with hm
        · obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
          have h2 := rid_inj X.sid ((he.1.1.2 y hy).symm.trans hy1)
          have : y = (rid X.sid (X.due m), X.due m) := Prod.ext hy1 h2
          exact this ▸ hy
        · simp
      have hsub : ∀ y ∈ st.runs, y ∈ (runOf gz0 X st now m).runs := fun y hy => by
        simp only [runOf, toRun, gz0, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        exact ins_keeps hy
      have hY : (runOf gz0 X st now m).s.nxt = m + 1 := rfl
      have hS : (runOf gz0 X st now m).s.start = st.s.start := rfl
      have hT : (runOf gz0 X st now m).tasks = st.tasks := rfl
      rw [hY, hS, hT]
      refine ⟨by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkn : k < st.s.nxt
      · rcases hl k hk1 hkn with ⟨j, h5, h6, h7⟩ | h'
        · exact Or.inl ⟨j, h5, by omega, hsub _ h7⟩
        · exact Or.inr h'
      · exact Or.inl ⟨m, by omega, by omega, hx⟩
    · refine ⟨hsn, fun k a b => ?_⟩
      rcases hl k a b with h' | ⟨i, h5, h6, h7⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by simp [suspend, h5], h6, h7⟩

/-- Rule (law 3b: "no due instant lost, none run twice", across any ends and reinstatements). In z0, from a
schedule with no run whose start is its first unfired index `n0`, after ANY events (fires by any runner at any
instant, retires, reinstatements, activates, claims, steps): every due index `k ≥ n0` below `nxt` is FIRED (covered by
the run of its window, at `k` or a later index below `nxt`) or NAMED (at or after an index some task names, and before
the current schedule's start: a gap between an end and a reinstatement); an ended schedule's last task names
`due nxt`, the first due instant not fired, so every index at or after it is named too; every run is before
`due nxt`; and every due index from the current start below `nxt` is fired. With `one_run_per_due`, none runs twice.
Witnesses and controls `retire_reinstate_names_task`, `task_names_latest_loses_window`. -/
theorem ended_task_names_first_not_fired (X : Ctx) (hd : StrictMono X.due) (es : List SEv) (st0 st : SS)
    (h0 : st0.runs = []) (hs0 : st0.s.start = st0.s.nxt) (ha : st0.s.active = true) (h : srun gz0 X st0 es = some st) :
    (∀ k, st0.s.nxt ≤ k → k < st.s.nxt →
      (∃ j, k ≤ j ∧ j < st.s.nxt ∧ (rid X.sid (X.due j), X.due j) ∈ st.runs) ∨
      (∃ i, X.due i ∈ st.tasks ∧ i ≤ k ∧ k < st.s.start)) ∧
    (st.s.active = false → st.tasks.getLast? = some (X.due st.s.nxt)) ∧
    (∀ y ∈ st.runs, y.2 < X.due st.s.nxt) ∧
    (∀ k, st.s.start ≤ k → k < st.s.nxt → ∃ j, k ≤ j ∧ j < st.s.nxt ∧ (rid X.sid (X.due j), X.due j) ∈ st.runs) := by
  have hi : EndInv X st ∧ LossInv X st0.s.nxt st :=
    srun_inv (I := fun s => EndInv X s ∧ LossInv X st0.s.nxt s) gz0 X
      (fun a b e h hi => ⟨sstep_endInv X hd a b e h hi.1, sstep_lossInv X hd st0.s.nxt a b e h hi.1 hi.2⟩) es st0 st h
      ⟨⟨⟨by rw [h0]; exact ⟨List.nodup_nil, by simp⟩, by simp [h0]⟩, fun k a b => by omega,
        fun h' => by rw [ha] at h'; cases h'⟩, by omega, fun k a b => by omega⟩
  exact ⟨hi.2.2, hi.1.2.2, hi.1.1.2, hi.1.2.1⟩

/-- One step of z0 on an ended schedule, other than a reinstatement, changes neither its runs, its tasks nor `nxt`. -/
theorem ended_step (X : Ctx) (st st' : SS) (e : SEv) (hn : ∀ b, e ≠ .reinstate b) (ha : st.s.active = false)
    (h : sstep gz0 X st e = some st') :
    st'.runs = st.runs ∧ st'.tasks = st.tasks ∧ st'.s.nxt = st.s.nxt ∧ st'.s.active = false := by
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; exact ⟨rfl, rfl, rfl, ha⟩
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, ha⟩
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, ha⟩
  | retire i =>
    simp only [sstep, ha, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h; exact ⟨rfl, rfl, rfl, ha⟩
  | reinstate b => exact absurd rfl (hn b)
  | activate i b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, ha⟩
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    have hs : fireS gz0 X st now = st := by unfold fireS; rw [ha]
    simp only [fire, hs, ha, and_self]

/-- Rule ("an ended schedule makes no run and writes no second task"). In z0, once the schedule has ended, ANY
events before a reinstatement (redeliveries, a second runner, an activate, a retire) leave its runs, its tasks and its
first unfired index as they are, and it stays ended; a reinstatement starts a new schedule at or after that index. -/
theorem ended_schedule_frozen (X : Ctx) :
    ∀ (es : List SEv) (st st' : SS), st.s.active = false → (∀ e ∈ es, ∀ b, e ≠ .reinstate b) →
      srun gz0 X st es = some st' →
      st'.runs = st.runs ∧ st'.tasks = st.tasks ∧ st'.s.nxt = st.s.nxt ∧ st'.s.active = false
  | [], st, st', ha, _, h => by cases h; exact ⟨rfl, rfl, rfl, ha⟩
  | e :: es, st, st', ha, hn, h => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    obtain ⟨a, b, c, d⟩ := ended_step X st st1 e (hn e (List.mem_cons_self ..)) ha h1
    obtain ⟨a', b', c', d'⟩ := ended_schedule_frozen X es st1 st' d (fun x hx => hn x (List.mem_cons_of_mem _ hx)) h2
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'⟩

/-- A step of z0 that ends the schedule keeps `nxt`. -/
theorem end_keeps_nxt (X : Ctx) (st st' : SS) (e : SEv) (h : sstep gz0 X st e = some st')
    (ha' : st'.s.active = false) (ha : st.s.active = true) : st'.s.nxt = st.s.nxt := by
  cases e with
  | fa e => obtain ⟨w, -, rfl⟩ := sstep_fa h; rfl
  | run r x => simp only [sstep, Option.some.injEq] at h; subst h; rfl
  | claim r now => simp only [sstep, Option.some.injEq] at h; subst h; rfl
  | retire i => exact (sstep_retire_shape h).2.2.2.1
  | reinstate b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte, ha] at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; rfl
  | activate i b =>
    simp only [sstep, gz0, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    simp only [Option.some.injEq] at h; subst h; rfl
  | fire r now =>
    simp only [sstep, Option.some.injEq] at h; subst h
    change (fireS gz0 X st now).s.active = false at ha'
    change (fireS gz0 X st now).s.nxt = st.s.nxt
    rcases fireS_cases gz0 X st now with hs | ⟨m, -, -, ⟨-, hs⟩ | ⟨-, hs⟩⟩ <;> rw [hs] at ha' ⊢
    · simp [runOf, ha] at ha'
    · rfl

/-- Rule (law 3b without reinstatement, the earlier law): in z0, from an active schedule with no task, after
ANY events with no reinstatement, an active schedule has no task and an ended one EXACTLY one, naming `due nxt`. -/
theorem one_task_per_end (X : Ctx) :
    ∀ (es : List SEv) (st st' : SS), (∀ e ∈ es, ∀ b, e ≠ .reinstate b) →
      (st.s.active = true → st.tasks = []) → (st.s.active = false → st.tasks = [X.due st.s.nxt]) →
      srun gz0 X st es = some st' →
      (st'.s.active = true → st'.tasks = []) ∧ (st'.s.active = false → st'.tasks = [X.due st'.s.nxt])
  | [], st, st', _, h1, h2, h => by cases h; exact ⟨h1, h2⟩
  | e :: es, st, st', hn, h1, h2, h => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨st1, hs, hr⟩ := h
    have hne := hn e (List.mem_cons_self ..)
    refine one_task_per_end X es st1 st' (fun x hx => hn x (List.mem_cons_of_mem _ hx)) ?_ ?_ hr
    · intro ha1
      cases ha : st.s.active
      · exact absurd ha1 (by rw [(ended_step X st st1 e hne ha hs).2.2.2]; simp)
      · rw [end_writes_one_task X st st1 e hs, ha, ha1]; simpa using h1 ha
    · intro ha1
      cases ha : st.s.active
      · obtain ⟨-, b, c, -⟩ := ended_step X st st1 e hne ha hs
        rw [b, c]; exact h2 ha
      · rw [end_writes_one_task X st st1 e hs, ha, ha1, end_keeps_nxt X st st1 e hs ha1 ha, h1 ha]; simp

/-! ## Law 4: every step judged by `FlowAuthority` -/

/-- `FlowAuthority`'s events of a list of schedule events. -/
def faOf : List SEv → List FEv
  | [] => []
  | .fa e :: es => e :: faOf es
  | _ :: es => faOf es

/-- BY CONSTRUCTION (a fire, a claim, a retire and a scheduled step leave `FlowAuthority`'s world unchanged): the schedule events
move `FlowAuthority`'s world exactly as `FlowAuthority.wrun sz0` moves it on their `FlowAuthority` events, so the `FlowAuthority` conjunct of every
scheduled step (`stepOKg sz0`, inside `schedStep`) is decided in the state its transaction reads. -/
theorem steps_by_flow (g : GEng) (X : Ctx) :
    ∀ (es : List SEv) (st st' : SS), srun g X st es = some st' → wrun sz0 X.keys st.w (faOf es) = some st'.w
  | [], st, st', h => by cases h; rfl
  | e :: es, st, st', h => by
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    have ih := steps_by_flow g X es st1 st' h2
    cases e with
    | fa e =>
      obtain ⟨w, hw, rfl⟩ := sstep_fa h1
      simp only [faOf, wrun, hw, Option.bind_some]; exact ih
    | run r x => simp only [sstep, Option.some.injEq] at h1; subst h1; exact ih
    | retire i => rw [(sstep_retire_shape h1).2.1] at ih; exact ih
    | reinstate b => rw [(sstep_reinstate_shape h1).2.1] at ih; exact ih
    | claim r now => simp only [sstep, Option.some.injEq] at h1; subst h1; exact ih
    | fire r now =>
      simp only [sstep, Option.some.injEq] at h1; subst h1
      have : (fire g X st r now).w = st.w := fireS_w g X st now
      simpa [faOf, this] using ih
    | activate i b =>
      simp only [sstep] at h1; split_ifs at h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h1 <;>
        subst h1 <;> exact ih

/-- Rule (law 4, each step): "every step of a scheduled run is judged at its own instant": after ANY schedule events,
`stepOKg` of a version stored at the start is decided as on those versions with today's engine state
(`FlowAuthority.recheck_along_run` through `steps_by_flow`). -/
theorem run_steps_rechecked (g : GEng) (X : Ctx) (es : List SEv) (st st' : SS) (h : srun g X st es = some st')
    (i : ℕ) (hi : i < st.w.vers.length) (r : V) (s : List V) (x : Call) :
    stepOKg sz0 X.keys st'.w i r s x = stepOKg sz0 X.keys { st.w with tabs := st'.w.tabs, db := st'.w.db } i r s x :=
  recheck_along_run X.keys (faOf es) st.w st'.w (steps_by_flow g X es st st' h) i hi r s x

/-- Rule (law 4): "a scheduled step is one request of the flow's account": a step of a scheduled run appends its
decision and changes nothing else; it is allowed exactly when the run's row is the schedule's and `FlowAuthority`'s step of the
schedule's version allows it (no starter), in the step's own state; and a step of a run whose row is the schedule's is
never taken as a plain `FlowAuthority` step. BY EQUATION. -/
theorem scheduled_step_judged (g : GEng) (X : Ctx) (st : SS) :
    (∀ r x st', sstep g X st (.run r x) = some st' →
      st'.slog = st.slog ++ [schedStep X st r x] ∧ st'.w = st.w ∧ st'.s = st.s ∧ st'.runs = st.runs) ∧
    (∀ r x, schedStep X st r x = true ↔ r ∈ st.runs.map Prod.fst ∧
      ∃ v, st.rv r = some v ∧ stepOKg sz0 X.keys st.w v r [] x = true) ∧
    (∀ i r s x st', sstep g X st (.fa (.step i r s x)) = some st' → r ∉ st.runs.map Prod.fst) := by
  refine ⟨fun r x st' h => ?_, fun r x => ?_, fun i r s x st' h => ?_⟩
  · simp only [sstep, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [schedStep, Bool.and_eq_true, decide_eq_true_eq]
    cases st.rv r <;> simp
  · intro hr
    simp [sstep, schedRun, hr] at h

/-! ## Law 5: the message is never buried by its waits -/

/-- Rule (law 5): "the schedule's message is never dead from its waits; an ended schedule's message ends delivered":
for every engine that answers a wait with `RetryAt`, a fire by the message's holder gives the attempt back while the
schedule stays active, and the message is delivered once it has ended. -/
theorem never_buried (g : GEng) (hw : g.waitAsFail = false) (X : Ctx) :
    (∀ (st : SS) (r now : ℕ) (rs : Finset ℕ) (k : ℕ), st.msg = .claimed rs k → r ∈ rs →
      (fire g X st r now).s.active = true →
      (fire g X st r now).msg = .pending (k - 1) (X.due (fire g X st r now).s.nxt)) ∧
    (∀ (st : SS) (r now : ℕ), (fire g X st r now).s.active = false → (fire g X st r now).msg = .delivered) := by
  refine ⟨fun st r now rs k hm hr ha => ?_, fun st r now ha => ?_⟩
  · change (fireS g X st now).s.active = true at ha
    simp only [fire, answer, ha, hw, fireS_msg, hm, Bool.false_eq_true, ↓reduceIte, Runner.nextR, hr]
    rfl
  · change (fireS g X st now).s.active = false at ha
    simp only [fire, answer, ha, Bool.false_eq_true, ↓reduceIte]
    cases (fireS g X st now).msg <;> rfl

/-- A wait: a claim at the message's due time, then the fire, the schedule staying active, leaves the message pending
with the attempts it had (`Runner.retry_at_never_buries` part (c), the time the fire's). -/
theorem wait_keeps_attempts (g : GEng) (hw : g.waitAsFail = false) (X : Ctx) (st st' : SS) (r now k T : ℕ)
    (hm : st.msg = .pending k T) (hT : T ≤ now) (h : srun g X st [.claim r now, .fire r now] = some st')
    (ha : st'.s.active = true) : st'.msg = .pending k (X.due st'.s.nxt) := by
  simp only [srun, sstep, Option.bind_some, Option.some.injEq] at h
  subst h
  have hc := (Runner.retry_at_never_buries X.N k T).2.1 r now hT
  have := (never_buried g hw X).1 { st with msg := (Runner.nextR X.N st.msg (.base (.claim r now))).getD st.msg } r
    now {r} (k + 1) (by rw [hm, hc]; rfl) (Finset.mem_singleton_self r) ha
  simpa using this

/-! ## Witnesses and controls -/

/-- A context over `FlowAuthority`'s pay world (resource 1): schedule 0, due sequence `due`, 10 attempts. -/
def Xh (due : ℕ → ℕ) : Ctx := ⟨[], 0, due, 10⟩

def hourly : ℕ → ℕ := fun k => k
def secHourly : ℕ → ℕ := fun k => 36000 + 3600 * k

/-- The pay table `t` activated on resource 1, the flow `fF` published by Ana (version 0). -/
def seedT (t : PT) : List SEv := [.fa (seed t), .fa (.publish anaP fF nm)]

/-- The schedule on version 0, active, first unfired index `n`, its message due then. -/
def st0 (due : ℕ → ℕ) (n : ℕ) : SS := ⟨w0, [], ⟨0, true, n, n⟩, [], [], .pending 0 (due n), [], fun _ => none⟩

def go (g : GEng) (due : ℕ → ℕ) (n : ℕ) (es : List SEv) : Option SS := srun g (Xh due) (st0 due n) (seedT tPay ++ es)

/-- What a witness reads: the run rows, the status, the tasks. -/
def obs (o : Option SS) : Option (List (V × ℕ) × Bool × List ℕ) := o.map fun st => (st.runs, st.s.active, st.tasks)

/-- Two runners fire the 10:00 instant (index 0 of an hourly sequence from 10:00, in seconds) at 10:00:01 and
10:00:02. -/
def goS (g : GEng) : Option SS := go g secHourly 0 [.fire 0 36001, .fire 1 36002]

/-- Witness (law 1): "two runners on one due instant make one run": in z0; with the record not read (the id alone);
with the fire-instant id (the record alone). -/
theorem two_runners_one_run :
    obs (goS gz0) = some ([(rid 0 36000, 36000)], true, []) ∧
    obs (goS { guardLast := false }) = some ([(rid 0 36000, 36000)], true, []) ∧
    obs (goS { byDue := false }) = some ([(rid 0 36001, 36000)], true, []) := by
  decide +kernel

/-- Control (law 1): "the id derived from the real fire instant, the record not read": the two fires make two runs of
the 10:00 instant. -/
theorem id_from_fire_instant :
    obs (goS { byDue := false, guardLast := false }) =
      some ([(rid 0 36001, 36000), (rid 0 36002, 36000)], true, []) := by
  decide +kernel

/-- Witness (law 2): "an hourly schedule (hour 0 fired) down for 3 days makes one run at the restart, for hour 72". -/
theorem three_day_outage_one_run :
    obs (go gz0 hourly 1 [.fire 0 72]) = some ([(rid 0 72, 72)], true, []) := by
  decide +kernel

/-- Control (law 2, a product choice the law excludes, not a bug): "an engine that runs every missed instant" makes
72 runs at the restart. -/
theorem catch_up_each_missed :
    (obs (go { catchUp := true } hourly 1 [.fire 0 72])).map (·.1.length) = some 72 := by
  decide +kernel

/-- Witness (law 4): "the scheduled run's step pays; a table without the row is activated; its next step is
refused"; once the run's row exists, its step is not taken as a plain `FlowAuthority` step. -/
theorem scheduled_run_steps_rechecked :
    (go gz0 hourly 5 ([.fire 0 5, .run (rid 0 5) xPay] ++ narrow.map .fa ++ [.run (rid 0 5) xPay])).map
      (fun st => (st.runs, st.slog)) = some ([(rid 0 5, 5)], [true, false]) ∧
    (go gz0 hourly 5 [.fire 0 5, .fa (.step 0 (rid 0 5) [] xPay)]).isNone = true := by
  decide +kernel

/-- Control (law 3, the version published): "a retired version's schedule still makes runs" (the fire not reading
the version, and the retire not ending the schedule); z0's retire ends it with a task. -/
theorem retired_version_fires :
    obs (go gz0 hourly 5 [.retire 0, .fire 0 5]) = some ([], false, [5]) ∧
    obs (go { pub := false, endAtFire := true } hourly 5 [.retire 0, .fire 0 5]) = some ([(rid 0 5, 5)], true, []) := by
  decide +kernel

/-- Witness and control (`ended_task_names_first_not_fired`): hour 5 runs; the version is retired; the engine
is down until hour 8. z0's retire ends the schedule with a task naming hour 6, the first instant not fired; later
fires and a second runner change nothing (`ended_schedule_frozen`). An engine that ends the schedule only at a fire
AND names the instant that fire picked (hour 8) leaves hours 6 and 7 with no run and named by no task. -/
theorem task_names_latest_loses_window :
    obs (go gz0 hourly 5 [.fire 0 5, .retire 0, .fire 0 8]) = some ([(rid 0 5, 5)], false, [6]) ∧
    obs (go gz0 hourly 5 [.fire 0 5, .retire 0, .fire 0 8, .fire 1 9, .fire 0 30]) = some ([(rid 0 5, 5)], false, [6]) ∧
    obs (go { taskAt := true, endAtFire := true } hourly 5 [.fire 0 5, .retire 0, .fire 0 8]) =
      some ([(rid 0 5, 5)], false, [8]) := by
  decide +kernel

/-- 72 hourly waits: claim at the due hour, then fire. -/
def waits72 : List SEv := (List.range 72).flatMap fun j => [.claim 0 (j + 1), .fire 0 (j + 1)]

/-- Witness (law 5): "72 hourly waits with 10 attempts leave the message pending with 0 attempts, due at hour 73,
after 72 runs". -/
theorem seventy_two_waits :
    (go gz0 hourly 1 waits72).map (fun st => (st.msg, st.runs.length)) = some (.pending 0 73, 72) := by
  decide +kernel

/-- Control (law 5, `Runner.retry_as_failure_buries`): "the waits answered as failures" bury the message. -/
theorem wait_as_failure_buries :
    (go { waitAsFail := true } hourly 1 waits72).map (·.msg) = some .dead := by
  decide +kernel

/-- Witness (law 5): "an ended schedule's message ends delivered". -/
theorem ended_message_delivered :
    (go gz0 hourly 1 [.retire 0, .claim 0 1, .fire 0 1]).map (·.msg) = some .delivered := by
  decide +kernel

/-- Two versions of the flow published (0 and 1); fires of the hourly instants from 10:00 (in seconds). -/
def goA (g : GEng) (es : List SEv) : Option SS :=
  go g secHourly 0 (.fa (.publish anaP fF nm) :: es)

/-- 10:00 fired at 10:00:01 under version 0; version 1 activated (its own bound, for the control, is the 10:00
index); another runner fires at 10:00:02; 11:00 fired at 11:00:01. -/
def actEs : List SEv := [.fire 0 36001, .activate 1 0, .fire 1 36002, .fire 0 39601]

/-- What the witness reads: the run rows' due instants and the version each run records. -/
def obsA (o : Option SS) : Option (List ℕ × List (Option ℕ)) :=
  o.map fun st => (st.runs.map Prod.snd, st.runs.map fun y => st.rv y.1)

/-- Witness and controls (`activate_keeps_one_run_per_due`, `run_keeps_its_version`): z0 makes one run of 10:00
under version 0 and one of 11:00 under version 1; the key per version alone (the bound kept on the flow) or the bound
per version alone (the key per flow) still makes one run of 10:00; both (a schedule kept per version, its own key
and bound) run 10:00 twice. Activating the active version is refused. -/
theorem activate_between_dues :
    obsA (goA gz0 actEs) = some ([36000, 39600], [some 0, some 1]) ∧
    obsA (goA { byVer := true } actEs) = some ([36000, 39600], [some 0, some 1]) ∧
    obsA (goA { verBound := true } actEs) = some ([36000, 39600], [some 0, some 1]) ∧
    obsA (goA { byVer := true, verBound := true } actEs) = some ([36000, 36000, 39600], [some 0, some 1, some 1]) ∧
    (goA gz0 [.activate 0 0]).isNone = true := by
  decide +kernel

/-- Witness and control (the handover, Go-must 8): the 10:00 instant is missed (no fire before it); version 1
is activated at 10:30; a fire at 10:30 and one at 11:00:01. z0 keeps the flow's bound across the activate, so the
missed 10:00 window runs once, under version 1, then 11:00 (`missed_window_runs_once` and
`retired_task_names_first_not_run` hold over activates). An engine that bounds by the new version's activation
(`verBound`, the bound the index of 11:00, the first due instant after 10:30, given to both engines) runs 11:00 only:
10:00 is lost, with no run and no task. -/
theorem handover_runs_missed_once :
    obsA (goA gz0 [.activate 1 1, .fire 0 37800, .fire 1 37801, .fire 0 39601]) =
      some ([36000, 39600], [some 1, some 1]) ∧
    obsA (goA { verBound := true } [.activate 1 1, .fire 0 37800, .fire 0 39601]) = some ([39600], [some 1]) ∧
    (goA { verBound := true } [.activate 1 1, .fire 0 37800, .fire 0 39601]).map (·.tasks) = some [] := by
  decide +kernel

/-- Witness and control (M2: a schedule ended by a retire, then put back): hourly from 10:00 (index 0), the
engine down; at 10:30 the version leaves force (`.retire 0`: version B, which has no schedule, activated); at 11:30 it
is put back (`.reinstate 2`: its new start, the first due instant after 11:30, is 12:00); the engine returns at
12:00:01. z0's retire ends the schedule with a task naming 10:00 (the first instant not fired); the reinstatement starts
a new schedule; 12:00 runs once. An engine that ends a schedule only at a fire (the old row never fired while the
version was out) runs 12:00 only and writes no task: 10:00 and 11:00 are lost silently. -/
theorem retire_reinstate_names_task :
    obs (go gz0 secHourly 0 [.retire 0, .reinstate 2, .fire 0 43201]) =
      some ([(rid 0 43200, 43200)], true, [36000]) ∧
    obs (go gz0 secHourly 0 [.retire 0, .reinstate 2, .fire 0 43201, .fire 1 43202]) =
      some ([(rid 0 43200, 43200)], true, [36000]) ∧
    obs (go { endAtFire := true } secHourly 0 [.retire 0, .reinstate 2, .fire 0 43201]) =
      some ([(rid 0 43200, 43200)], true, []) := by
  decide +kernel

end Z0laws.Schedule

import Z0laws.FlowTry

/-!
# FlowMoves: a run's statuses and the moves `retry`, `terminate`, `compensate` (story L-159, flow-engine draft §2, §5)

The draft's run (`flow_runs`): `status` `running` `incident` `compensating` `done` `compensated` `terminated`, `node`;
the moves `retry` (from `incident`), `compensate` and `terminate` (from `running`, `incident`). §5: each step sends one
request keyed run, node, try; an unknown outcome re-sends the SAME key; a refusal, or an unknown outcome past the key's
window, makes the run `incident`, the steps done kept. `retry` redoes that step; `terminate` stops and undoes nothing;
`compensate` calls the `compensate` of the completed steps in reverse order, after resending a step of unknown outcome
with its own key until it is known (never an undo of an unknown); a failed undo makes the run `incident` again.

Model. Every step `n` (index `< len`, run in order, one at a time) is a `FlowTry` try machine under z0's rule (`tz`):
its state is `trun tz P (m n)`, the actions the run let through (`mw`). The undo of step `n` is its own machine
(`uw`, parameters `Q`) whose key is (run, node, undo, try): laws 1 and 2 of `FlowTry` hold of each, for ANY actions.
A run event (`Ev`) is one transaction:
* `.node n x`, `.undo n x`: an action of a machine. The world's (`tick`, `land`) and the reads (`read`, `vread`,
  `store`) are always let through for a step reached (`n ≤ node`); a `send` of a step only if `n = node` and the run's
  status, read in the same transaction, is `running`, or `compensating` for a step already sent (the re-send of its
  own key: no new try opens while compensating); a new try of a step (`reopen`, after FlowTry's read) only in `running`
  after a `retry` (`again`, cleared by the reopen); ending a step by its row (`giveUp` with `stop`) only in
  `compensating`. An undo action that sends, re-opens or ends is let through only in `compensating`, for the TARGET
  (the first undo of the plan not yet committed), and a send only once every step reached is RESOLVED (its machine
  ended, or never sent).
* `.adv`: the step's row ended done: the next step, or `done` after the last. `.inc`: the current step (or, while
  compensating, the step being resolved or the target undo) is refused, ended failed, or unknown with its window or
  budget spent: `incident`. `.fin`: compensating, all resolved, no target: `compensated`, or `incident` when the plan
  is empty (z0 18.42: nothing was undone).
* The moves (each a request; any instant): `retry`, `compensate`, `terminate`. `compensate` is refused (changes
  nothing) when no step reached is a target (`mayUndo`, Go `undoTargets`): one that declares a compensation and
  holds an applied effect, or was sent with its outcome unknown (z0 18.42).
The plan: the steps reached whose row holds an applied effect (B1's `committedRow`) and that declare a compensation
(`dc`), in reverse index order, which is the reverse order of completion (steps complete one at a time, in order).

Laws.
* `ends_final`, `moves_from`: `done`, `compensated`, `terminated` are final; `retry` moves only an `incident` run
  that is not undoing (`retry_refused_while_undoing`), `compensate` and `terminate` only a `running` or `incident`
  one; `terminate` touches no step. `compensate_resumes_an_undoing_incident`: `compensate` resumes an `incident` met
  while compensating: before the plan, the step being resolved keeps its key; after a refused undo, the target undo
  may open its next try (`again`; Go adds one to the run's try).
* `sends_need_status` (the engine reads `status` before each step): a step's request leaves only from a run read
  `running` or `compensating`, an undo's only from one read `compensating`. `terminate_sends_nothing`: after a
  `terminate`, for ANY events, no request of a step or an undo is sent and the run stays `terminated`. Witness
  `terminate_between_steps`; control `no_status_read_sends_after_terminate`.
* `never_undo_unknown`: after ANY events from a fresh run, an undo is sent for step `n` only if `n` declares one, its
  machine has ENDED and the vendor applied its effect exactly once, never to change again (`FlowTry.committed_iff_effect`).
  Controls `undo_unknown_refunds_nothing_taken` (plan from the steps sent), `skip_unknown_keeps_payment` (compensate
  without resolving).
* `compensated_undoes_every_effect`: once `compensated`, every step that declares a compensation and whose effect the
  vendor applied has its undo applied exactly once, both machines ended (no later landing changes either).
* z0 18.42. `compensate_needs_a_target`: with no target, `compensate` changes nothing (the run stays `running` or
  `incident`, open to `retry` and `terminate`), and the plan is then empty, so no undo is dropped; witness
  `nothing_to_undo_refused`, control `compensate_without_target_breaks`. `resume_never_refused_with_an_effect`: an
  undoing `incident` with an undo planned is resumed. `empty_plan_is_incident`: a compensating run, resolved, with an
  empty plan ends `incident`; `retry` and `compensate` then change nothing and `terminate` ends it.
  `compensated_undid_one`: `compensated` implies some step's effect and its undo each applied once. Control
  `empty_plan_ends_compensated_breaks`.
* `undo_reverse_order`: an undo is sent only once every undo before it in the plan has committed. Control
  `forward_order_undoes_first_step_first`.
* `retry_keeps_one_effect` (BY CONSTRUCTION, FlowTry law 1 on the run's machines): each step and each undo has at most
  one effect, whatever the retries; a new try opens only through FlowTry's `reopen` (the read at or after the last
  send + `land`). Witness `retry_sends_next_try` (refused, `incident`, `retry`, try 2 applied, `done`; without the
  move no new try).
* Witnesses `compensate_resolves_unknown_first` (a lost answer: the undo waits for the read; the refund applied once),
  `refused_undo_is_incident` (`incident`; a `retry` refused; `compensate` resumes with undo try 2), `reverse_undo`.

What it does NOT say. `when` and `end` (`FlowSteps`), `delay` (a step that sends nothing), the authority of a step
(`FlowAuthority`): here every step runs. That a compensation restores the business state. Liveness: an `incident` run
waits for a move. `max` bounds the tries of a machine (Go keeps none; the laws hold for every `max`). An `incident` met
while compensating is resumed by `compensate` (before the plan the resolved step keeps its key; after a refused undo
its next try opens: `again` here, the run's try plus one in Go); a `retry` of it is refused (z0 18.2a: a named action
makes its own edge). One `Pm` for every step and one for every undo (the laws hold for any). 18.42: waits (a run
that waits, its wait cancelled or kept) are `FlowMoves2`'s, which has no `dc` and keeps the old end; a settle of
`compensated` that fails after every undo committed is not modeled (Go test 6); a step refused while being resolved
with a try left (`out = no`, not ended) leaves an undoing `incident` with no target, which only `terminate` ends (Go
resolves it to the late empty plan: the same end). That a step known refused could still apply later is FlowTry's
(only a new try, after a `retry`, can). A `settle` of a step of unknown outcome (18.32) is not an event here: its row
is `FlowSettle`'s, and the run's status after it is a Go-must there. A move here reopens a step or an undo only
through FlowTry's read; Go has no such read past the key's window, so its `retry` and `compensate` are refused while a
row of the run's try is of unknown outcome, the person settling it first (`FlowSettle.move_needs_nothing_landed`,
`compensate_unknown_pays_twice`, its Go-must 9).

The world the Go must make true (each a test; 15.9 B1, B2).
* The driver reads the run's `status` in the transaction that records a step's send, and sends nothing unless it is
  `running` (or `compensating`, for the re-send of a step already sent, with its own key); `terminate` from `running`
  or `incident` writes `terminated` and calls no `compensate` (`terminate_sends_nothing`).
* `retry` from `incident` not undoing only (refused while undoing); the step's next try opens through FlowTry's read rule (a read at or after the last
  send + L), one try per `retry` (`retry_sends_next_try`). The run's `input` is unchanged.
* `compensate` from `running` or `incident`: first every step sent and not ended is resolved by its own key (re-send
  while the window allows, then FlowTry's read, which ends it); no undo is sent before (`never_undo_unknown`); then the
  `compensate` calls of the steps whose row holds an applied effect, in reverse order of completion, one at a time,
  each a FlowTry machine keyed `run:node:try:undo:<undo try>` (a refused undo key is answered refused again while the
  vendor remembers it: the undo's next try needs its own key); a refused or unknown-past-window undo makes the run
  `incident`; a `compensate` move then resumes at the first undo not committed (`refused_undo_is_incident`).
* 18.42: `compensate` reads the run's step rows in its own transaction and is refused (422 `nothing_to_undo`,
  nothing written, no wait cancelled) when no step that declares `compensate` has a row `active`, `completed`,
  `compensated`, or `failed` with `outcome_unknown` (`mayUndo`; the plan reads the same `undoTargets`, so every
  planned step is a target: `plan_has_target`); a plan found empty after resolving ends the run `incident`
  `nothing_to_undo`, never `compensated` (`empty_plan_is_incident`, `compensated_undid_one`).
-/

namespace Z0laws.FlowMoves

open Z0laws.FlowTry

inductive St
  | running
  | incident
  | compensating
  | done
  | compensated
  | terminated
deriving DecidableEq

/-- The run's definition: the number of steps, the parameters of the steps' and the undos' machines, which steps
declare a compensation. -/
structure Ctx where
  len : Nat
  P : Pm
  Q : Pm
  dc : Nat → Bool

/-- The parameters FlowTry's laws need. -/
structure Ok (X : Ctx) : Prop where
  pLW : X.P.land < X.P.win
  p1 : 1 ≤ X.P.max
  qLW : X.Q.land < X.Q.win
  q1 : 1 ≤ X.Q.max
  len : 0 < X.len

/-- The engine's choices the controls turn: the status read before a send (`stRead`), the steps resolved before an
undo (`resolve`), the plan from the steps SENT rather than applied (`blind`), forward order (`fwd`), the refusal of
a `compensate` with nothing to undo (`needT`, z0 18.42), an empty plan ending `incident` rather than `compensated`
(`emptyInc`, z0 18.42). z0: the defaults. -/
structure ME where
  stRead : Bool := true
  resolve : Bool := true
  blind : Bool := false
  fwd : Bool := false
  needT : Bool := true
  emptyInc : Bool := true

def mz : ME := {}

/-- The run: status, current step, a pending `retry` or `compensate` that allows one new try (`again`), whether
compensation began (`undoing`), the actions let through to each step's and each undo's machine. -/
structure RS where
  st : St
  node : Nat
  again : Bool
  undoing : Bool
  m : Nat → List TA
  u : Nat → List TA

def s0 : RS := ⟨.running, 0, false, false, fun _ => [], fun _ => []⟩

def mw (X : Ctx) (s : RS) (n : Nat) : TW := trun tz X.P (s.m n)
def uw (X : Ctx) (s : RS) (n : Nat) : TW := trun tz X.Q (s.u n)

def planned (g : ME) (X : Ctx) (s : RS) (n : Nat) : Bool :=
  X.dc n && (if g.blind then (mw X s n).log != [] else committedRow (mw X s n).row)

/-- The undos to run: the steps reached that committed and declare one, in reverse order of completion. -/
def plan (g : ME) (X : Ctx) (s : RS) : List Nat :=
  if g.fwd then (List.range (s.node + 1)).filter (planned g X s)
  else ((List.range (s.node + 1)).filter (planned g X s)).reverse

/-- The undo of `n` committed: its machine ended holding an applied effect. -/
def undone (X : Ctx) (s : RS) (n : Nat) : Bool := (uw X s n).row.fin != none && committedRow (uw X s n).row

def target (g : ME) (X : Ctx) (s : RS) : Option Nat := (plan g X s).find? fun n => !undone X s n

/-- Every step reached is resolved: its machine ended (a step reached and never sent is ended by its read, which
finds nothing). -/
def resolved (X : Ctx) (s : RS) : Bool := (List.range (s.node + 1)).all fun n => (mw X s n).row.fin != none

/-- z0 18.42 (Go `undoTargets`): step `n` is a target of `compensate`: it declares a compensation and its row holds
an applied effect (Go: `completed`, `compensated`), or it was sent and its outcome is not known (Go: `active`, or
`failed` with `outcome_unknown`). A step never sent, or whose try is known refused, is none. -/
def mayUndo (X : Ctx) (s : RS) (n : Nat) : Bool :=
  X.dc n && (committedRow (mw X s n).row ||
    ((mw X s n).log != [] && (mw X s n).row.fin == none && (mw X s n).row.out == none))

/-- Some step reached is a target (Go: not `nothingToUndo`). -/
def hasTarget (X : Ctx) (s : RS) : Bool := (List.range (s.node + 1)).any (mayUndo X s)

/-- A machine the driver cannot carry on: refused, ended failed, or unknown with its window or budget spent. -/
def stuck (P : Pm) (w : TW) : Bool :=
  w.row.fin == some false || w.row.out == some .no ||
  (w.row.out == none && w.row.first.isSome && (!winOK tz P w.now w.row.first || decide (P.budget ≤ w.row.sends)))

def nodeOK (g : ME) (X : Ctx) (s : RS) (n : Nat) : TA → Bool
  | .send _ => decide (n = s.node) &&
      (!g.stRead || s.st == .running || (s.st == .compensating && (mw X s n).log != []))
  | .reopen _ => decide (n = s.node) && s.st == .running && s.again
  | .giveUp _ stop => decide (n = s.node) &&
      (if stop then s.st == .compensating else (s.st == .running || s.st == .compensating))
  | _ => decide (n ≤ s.node)

def undoOK (g : ME) (X : Ctx) (s : RS) (n : Nat) : TA → Bool
  | .send _ => s.st == .compensating && (!g.resolve || resolved X s) && target g X s == some n
  | .reopen _ => s.st == .compensating && s.again && target g X s == some n
  | .giveUp _ _ => s.st == .compensating && target g X s == some n
  | _ => true

def isReopen : TA → Bool
  | .reopen _ => true
  | _ => false

/-- The driver can carry on no further: the current step (running), or while compensating the step being resolved,
then the target undo. -/
def incOK (g : ME) (X : Ctx) (s : RS) : Bool :=
  (s.st == .running && stuck X.P (mw X s s.node)) ||
  (s.st == .compensating && (if resolved X s then
      (match target g X s with
       | some n => stuck X.Q (uw X s n)
       | none => false)
    else stuck X.P (mw X s s.node)))

inductive Ev
  | node (n : Nat) (x : TA)
  | undo (n : Nat) (x : TA)
  | adv
  | inc
  | fin
  | retry
  | compensate
  | terminate

def rstep (g : ME) (X : Ctx) (s : RS) : Ev → RS
  | .node n x =>
    if nodeOK g X s n x then
      { s with m := Function.update s.m n (s.m n ++ [x]),
               again := s.again && !(isReopen x && (trun tz X.P (s.m n ++ [x])).row != (mw X s n).row) }
    else s
  | .undo n x =>
    if undoOK g X s n x then
      { s with u := Function.update s.u n (s.u n ++ [x]),
               again := s.again && !(isReopen x && (trun tz X.Q (s.u n ++ [x])).row != (uw X s n).row) }
    else s
  | .adv =>
    if s.st == .running && (mw X s s.node).row.fin == some true then
      (if s.node + 1 < X.len then { s with node := s.node + 1 } else { s with st := .done })
    else s
  | .inc => if incOK g X s then { s with st := .incident } else s
  | .fin =>
    if s.st == .compensating && (!g.resolve || resolved X s) && target g X s == none then
      (if g.emptyInc && (plan g X s).isEmpty then { s with st := .incident } else { s with st := .compensated })
    else s
  | .retry =>
    if s.st == .incident && !s.undoing then { s with st := .running, again := true } else s
  | .compensate =>
    if (s.st == .running || s.st == .incident) && (!g.needT || hasTarget X s) then
      { s with st := .compensating, undoing := true, again := s.st == .incident } else s
  | .terminate => if s.st == .running || s.st == .incident then { s with st := .terminated } else s

def rrun (g : ME) (X : Ctx) (s : RS) (evs : List Ev) : RS := evs.foldl (rstep g X) s

/-! ## Machine facts -/

theorem trun_snoc (g : TEng) (P : Pm) (l : List TA) (x : TA) : trun g P (l ++ [x]) = tstep g P (trun g P l) x := by
  simp [trun, List.foldl_append]

/-- Only a `send` changes the requests ever sent. -/
theorem log_tstep (g : TEng) (P : Pm) (w : TW) (x : TA) (h : (tstep g P w x).log ≠ w.log) : ∃ a, x = .send a := by
  cases x with
  | send a => exact ⟨a, rfl⟩
  | land j acc =>
    exfalso; apply h; simp only [tstep]
    split
    · split
      · exact landing_row.2
      · rfl
    · rfl
  | tick => exact absurd rfl h
  | read a => exfalso; apply h; simp only [tstep]; split <;> rfl
  | store a => exfalso; apply h; simp only [tstep]; (repeat' split) <;> simp [put]
  | vread a => exfalso; apply h; simp only [tstep]; split <;> rfl
  | reopen a => exfalso; apply h; simp only [tstep]; (repeat' split) <;> simp [put]
  | giveUp a stop => exfalso; apply h; simp only [tstep]; (repeat' split) <;> simp [put]

/-- A machine that never sent has no effect and nothing in flight. -/
theorem quiet (g : TEng) (P : Pm) : ∀ l : List TA, (trun g P l).log = [] → (trun g P l).fl = [] ∧ (trun g P l).eff = [] := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [trun, tw0]
  | append_singleton l x ih =>
    intro hl
    rw [trun_snoc] at hl ⊢
    set w := trun g P l
    have hsame : (tstep g P w x).log = w.log := by
      by_contra hne
      obtain ⟨a, rfl⟩ := log_tstep g P w x hne
      apply hne
      simp only [tstep] at hl ⊢
      rcases hs : (w.loc a).snap with _ | s
      · rfl
      · rw [hs] at hl
        simp only [] at hl ⊢
        split_ifs at hl ⊢
        · simp [sendW, put] at hl
        · rfl
    obtain ⟨hf, he⟩ := ih (hsame ▸ hl)
    cases x with
    | land j acc => simp [tstep, hf, he]
    | tick => exact ⟨hf, he⟩
    | read a => simp only [tstep]; split <;> exact ⟨hf, he⟩
    | send a =>
      simp only [tstep] at hsame ⊢
      split
      · split
        · rename_i hs hc; simp [hs, hc, sendW, put] at hsame
        · exact ⟨hf, he⟩
      · exact ⟨hf, he⟩
    | store a => simp only [tstep]; (repeat' split) <;> simp [put, hf, he]
    | vread a => simp only [tstep]; split <;> exact ⟨hf, he⟩
    | reopen a => simp only [tstep]; (repeat' split) <;> simp [put, hf, he]
    | giveUp a stop => simp only [tstep]; (repeat' split) <;> simp [put, hf, he]

/-- An ended machine keeps its row and its sends under any further actions (FlowTry law 1). -/
theorem ended_fixed (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (l more : List TA)
    (hf : (trun tz P l).row.fin ≠ none) :
    (trun tz P (l ++ more)).row = (trun tz P l).row ∧ (trun tz P (l ++ more)).log = (trun tz P l).log := by
  have := ((node_effect_at_most_once P hLW h1 l).2.2 more).2 hf
  exact this

/-! ## The invariant of z0's engine -/

structure RInv (X : Ctx) (s : RS) : Prop where
  far : ∀ n, s.node < n → s.m n = []
  nlt : s.node < X.len
  run : s.st = .running → s.undoing = false
  cu : s.st = .compensating → s.undoing = true
  nolog : s.undoing = false → ∀ n, (uw X s n).log = []
  res : ∀ n, (uw X s n).log ≠ [] → resolved X s = true ∧ n ∈ plan mz X s ∧
    ∀ n' ∈ (plan mz X s).takeWhile (· ≠ n), undone X s n' = true
  cmp : s.st = .compensated → resolved X s = true ∧ target mz X s = none ∧ plan mz X s ≠ []

theorem rinv0 (X : Ctx) (hX : Ok X) : RInv X s0 where
  far := fun _ _ => rfl
  nlt := hX.len
  run := fun _ => rfl
  cu := fun h => by cases h
  nolog := fun _ _ => rfl
  res := fun _ h => absurd rfl h
  cmp := fun h => by cases h

theorem resolved_iff (X : Ctx) (s : RS) :
    resolved X s = true ↔ ∀ n ≤ s.node, (mw X s n).row.fin ≠ none := by
  simp [resolved, Nat.lt_succ_iff]

/-- The plan and the resolution read only the current step and the steps' rows. -/
theorem congr_plan (g : ME) (X : Ctx) (s s' : RS) (hn : s'.node = s.node)
    (hr : ∀ n ≤ s.node, (mw X s' n).row = (mw X s n).row ∧ (mw X s' n).log = (mw X s n).log) :
    plan g X s' = plan g X s ∧ resolved X s' = resolved X s := by
  have hp : ∀ n ∈ List.range (s.node + 1), planned g X s' n = planned g X s n := by
    intro n hn'
    have := hr n (Nat.lt_succ_iff.1 (List.mem_range.1 hn'))
    simp [planned, this.1, this.2]
  refine ⟨?_, ?_⟩
  · unfold plan; rw [hn, List.filter_congr hp]
  · apply Bool.eq_iff_iff.2
    rw [resolved_iff, resolved_iff, hn]
    exact forall_congr' fun n => forall_congr' fun h => by rw [(hr n h).1]

theorem target_none (g : ME) (X : Ctx) (s : RS) : target g X s = none ↔ ∀ n ∈ plan g X s, undone X s n = true := by
  simp [target, List.find?_eq_none]

theorem target_some (g : ME) (X : Ctx) (s : RS) (n : Nat) (h : target g X s = some n) :
    n ∈ plan g X s ∧ ∀ n' ∈ (plan g X s).takeWhile (· ≠ n), undone X s n' = true := by
  obtain ⟨hp, as, bs, he, has⟩ := List.find?_eq_some_iff_append.1 h
  have hne : ∀ a ∈ as, a ≠ n := by
    intro a ha hn; subst hn; have := has a ha; simp_all
  have htw : (plan g X s).takeWhile (· ≠ n) = as := by
    rw [he, List.takeWhile_append_of_pos (by simpa using hne)]
    simp
  refine ⟨by rw [he]; simp, fun n' hn' => ?_⟩
  rw [htw] at hn'
  simpa using has n' hn'

theorem mem_plan (X : Ctx) (s : RS) (n : Nat) :
    n ∈ plan mz X s ↔ n ≤ s.node ∧ X.dc n = true ∧ committedRow (mw X s n).row = true := by
  simp [plan, mz, planned, Nat.lt_succ_iff]

/-- A step event let through acts on a step reached. -/
theorem nodeOK_le {g : ME} {X : Ctx} {s : RS} {n : Nat} {x : TA} (h : nodeOK g X s n x = true) : n ≤ s.node := by
  cases x <;> simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega

/-- An ended undo stays ended with the same row. -/
theorem undone_mono (X : Ctx) (hX : Ok X) (s : RS) (n : Nat) (x : TA) (a : Bool) (k : Nat)
    (h : undone X s k = true) : undone X ⟨s.st, s.node, a, s.undoing, s.m, Function.update s.u n (s.u n ++ [x])⟩ k = true := by
  simp only [undone, uw] at h ⊢
  by_cases hk : k = n
  · subst hk
    have hf : (trun tz X.Q (s.u k)).row.fin ≠ none := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1
    rw [Function.update_self, (ended_fixed X.Q hX.qLW hX.q1 _ [x] hf).1]; exact h
  · rw [Function.update_of_ne hk]; exact h

theorem rinv_step (X : Ctx) (hX : Ok X) (s : RS) (hi : RInv X s) (e : Ev) : RInv X (rstep mz X s e) := by
  cases e with
  | node n x =>
    simp only [rstep]
    split
    · rename_i hok
      have hle := nodeOK_le hok
      set s' : RS := ⟨s.st, s.node, s.again && !(isReopen x && (trun tz X.P (s.m n ++ [x])).row != (mw X s n).row),
        s.undoing, Function.update s.m n (s.m n ++ [x]), s.u⟩ with hs'
      have hfix : resolved X s = true →
          ∀ k ≤ s.node, (mw X s' k).row = (mw X s k).row ∧ (mw X s' k).log = (mw X s k).log := by
        intro hr k hk
        simp only [hs', mw]
        by_cases hkn : k = n
        · subst hkn
          rw [Function.update_self]
          exact ended_fixed X.P hX.pLW hX.p1 (s.m k) [x] ((resolved_iff X s).1 hr k hk)
        · rw [Function.update_of_ne hkn]; exact ⟨rfl, rfl⟩
      have hcon : resolved X s = true → plan mz X s' = plan mz X s ∧ resolved X s' = resolved X s :=
        fun hr => congr_plan mz X s s' rfl (hfix hr)
      refine ⟨fun k hk => ?_, hi.nlt, hi.run, hi.cu, hi.nolog, fun k hk => ?_, fun hc => ?_⟩
      · change s.node < k at hk
        have hkn : k ≠ n := by omega
        simp only [hs', Function.update_of_ne hkn]; exact hi.far k hk
      · obtain ⟨hr, hp, ht⟩ := hi.res k hk
        obtain ⟨h1, h2⟩ := hcon hr
        exact ⟨h2 ▸ hr, h1 ▸ hp, h1 ▸ ht⟩
      · obtain ⟨hr, ht, hne⟩ := hi.cmp hc
        obtain ⟨h1, h2⟩ := hcon hr
        refine ⟨h2 ▸ hr, ?_, h1 ▸ hne⟩
        have : target mz X s' = target mz X s := by simp only [target, h1]; rfl
        rw [this]; exact ht
    · exact hi
  | undo n x =>
    simp only [rstep]
    split
    · rename_i hok
      set a := s.again && !(isReopen x && (trun tz X.Q (s.u n ++ [x])).row != (uw X s n).row)
      set s' : RS := ⟨s.st, s.node, a, s.undoing, s.m, Function.update s.u n (s.u n ++ [x])⟩ with hs'
      have hpl : plan mz X s' = plan mz X s := rfl
      have hrs : resolved X s' = resolved X s := rfl
      have hmono : ∀ k, undone X s k = true → undone X s' k = true := undone_mono X hX s n x a
      have hlog : ∀ k, (uw X s' k).log ≠ (uw X s k).log →
          k = n ∧ s.st = .compensating ∧ resolved X s = true ∧ target mz X s = some n := by
        intro k hk
        by_cases hkn : k = n
        · subst hkn
          simp only [hs', uw, Function.update_self, trun_snoc] at hk
          obtain ⟨b, rfl⟩ := log_tstep _ _ _ _ hk
          simp only [undoOK, mz, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hok
          exact ⟨rfl, hok.1.1, hok.1.2, hok.2⟩
        · simp only [hs', uw, Function.update_of_ne hkn] at hk; exact absurd rfl hk
      refine ⟨hi.far, hi.nlt, hi.run, hi.cu, fun hu k => ?_, fun k hk => ?_, fun hc => ?_⟩
      · by_contra hne
        by_cases hsame : (uw X s' k).log = (uw X s k).log
        · exact hne (hsame.trans (hi.nolog hu k))
        · obtain ⟨-, hc, -, -⟩ := hlog k hsame
          rw [hi.cu hc] at hu; cases hu
      · rw [hpl, hrs]
        by_cases hsame : (uw X s' k).log = (uw X s k).log
        · obtain ⟨hr, hp, ht⟩ := hi.res k (hsame ▸ hk)
          exact ⟨hr, hp, fun n' hn' => hmono n' (ht n' hn')⟩
        · obtain ⟨rfl, -, hr, ht⟩ := hlog k hsame
          obtain ⟨hp, hw⟩ := target_some mz X s k ht
          exact ⟨hr, hp, fun n' hn' => hmono n' (hw n' hn')⟩
      · obtain ⟨hr, ht, hne⟩ := hi.cmp hc
        refine ⟨hrs ▸ hr, (target_none mz X s').2 fun k hk => hmono k ((target_none mz X s).1 ht k (hpl ▸ hk)),
          hpl ▸ hne⟩
    · exact hi
  | adv =>
    simp only [rstep]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hu := hi.run hc.1
      split
      · rename_i hl
        refine ⟨fun k hk => hi.far k (by change s.node + 1 < k at hk; omega), hl, fun _ => hu, fun h => ?_, hi.nolog,
          fun k hk => absurd (hi.nolog hu k) hk, fun h => ?_⟩
        · rw [hc.1] at h; cases h
        · rw [hc.1] at h; cases h
      · exact ⟨hi.far, hi.nlt, (fun h => by cases h), (fun h => by cases h), hi.nolog,
          fun k hk => absurd (hi.nolog hu k) hk, (fun h => by cases h)⟩
    · exact hi
  | inc =>
    simp only [rstep]
    split
    · rename_i hc
      exact ⟨hi.far, hi.nlt, (fun h => by cases h), (fun h => by cases h), hi.nolog, hi.res,
        (fun h => by cases h)⟩
    · exact hi
  | fin =>
    simp only [rstep]
    split
    · rename_i hc
      simp only [mz, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at hc
      split
      · exact ⟨hi.far, hi.nlt, (fun h => by cases h), (fun h => by cases h), hi.nolog, hi.res,
          (fun h => by cases h)⟩
      · rename_i he
        have hne : plan mz X s ≠ [] := by
          intro h; apply he; rw [h]; rfl
        exact ⟨hi.far, hi.nlt, (fun h => by cases h), (fun h => by cases h), hi.nolog, hi.res,
          fun _ => ⟨hc.1.2, hc.2, hne⟩⟩
    · exact hi
  | retry =>
    simp only [rstep]
    split
    · refine ⟨hi.far, hi.nlt, fun h => ?_, fun h => ?_, hi.nolog, hi.res, fun h => ?_⟩
      · cases hu : s.undoing <;> simp_all
      · cases hu : s.undoing <;> simp_all
      · cases hu : s.undoing <;> simp_all
    · exact hi
  | compensate =>
    simp only [rstep]
    split
    · exact ⟨hi.far, hi.nlt, (fun h => by cases h), fun _ => rfl, (fun h => by cases h), hi.res, (fun h => by cases h)⟩
    · exact hi
  | terminate =>
    simp only [rstep]
    split
    · exact ⟨hi.far, hi.nlt, (fun h => by cases h), (fun h => by cases h), hi.nolog, hi.res, (fun h => by cases h)⟩
    · exact hi

theorem rinv_run (X : Ctx) (hX : Ok X) (evs : List Ev) : RInv X (rrun mz X s0 evs) := by
  have : ∀ (evs : List Ev) (s : RS), RInv X s → RInv X (evs.foldl (rstep mz X) s) := by
    intro evs
    induction evs with
    | nil => intro s h; exact h
    | cons e es ih => intro s h; exact ih _ (rinv_step X hX s h e)
  exact this evs s0 (rinv0 X hX)

/-! ## The laws -/

/-- Rule (draft §2): "`done`, `compensated` and `terminated` are final". No event moves a run out of them. -/
theorem ends_final (g : ME) (X : Ctx) (s : RS) (e : Ev)
    (h : s.st = .done ∨ s.st = .compensated ∨ s.st = .terminated) : (rstep g X s e).st = s.st := by
  have h1 : s.st ≠ .running := by rcases h with h | h | h <;> rw [h] <;> decide
  have h2 : s.st ≠ .incident := by rcases h with h | h | h <;> rw [h] <;> decide
  have h3 : s.st ≠ .compensating := by rcases h with h | h | h <;> rw [h] <;> decide
  cases e <;> simp only [rstep] <;> (repeat' split) <;> simp_all [incOK]

/-- Rule (draft §2, the moves; z0 18.2a): "`retry` from `incident` not undoing; `compensate`, `terminate` from
`running`, `incident`; `terminate` touches no step". A move changes the status only from those; `terminate` changes
nothing else. -/
theorem moves_from (g : ME) (X : Ctx) (s : RS) :
    ((rstep g X s .retry).st ≠ s.st → s.st = .incident ∧ s.undoing = false) ∧
    ((rstep g X s .compensate).st ≠ s.st → s.st = .running ∨ s.st = .incident) ∧
    ((rstep g X s .terminate).st ≠ s.st → s.st = .running ∨ s.st = .incident) ∧
    (rstep g X s .terminate).m = s.m ∧ (rstep g X s .terminate).u = s.u ∧
    (rstep g X s .terminate).node = s.node := by
  cases hs : s.st <;> cases hu : s.undoing <;> simp [rstep, hs, hu]

/-- z0 18.2a: a `retry` of a run that is undoing changes nothing: refused, whatever its status. -/
theorem retry_refused_while_undoing (g : ME) (X : Ctx) (s : RS) (h : s.undoing = true) :
    rstep g X s .retry = s := by
  simp [rstep, h]

/-- z0 18.2a, amended 18.42: `compensate` resumes an `incident` met while compensating, when a target remains:
exactly the state the former `retry` gave (`compensating`; `again`, so the target undo may open its next try; no
step moved, no action added). `resume_never_refused_with_an_effect`: a target remains whenever an undo is planned. -/
theorem compensate_resumes_an_undoing_incident (g : ME) (X : Ctx) (s : RS)
    (h : s.st = .incident ∧ s.undoing = true) (ht : hasTarget X s = true) :
    rstep g X s .compensate = { s with st := .compensating, again := true } := by
  obtain ⟨hs, hu⟩ := h
  simp [rstep, hs, hu, ht]

/-- z0 18.42: every step of the plan (applied, declares a compensation) is a target. -/
theorem plan_has_target (X : Ctx) (s : RS) (h : plan mz X s ≠ []) : hasTarget X s = true := by
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hle, hd, hc⟩ := (mem_plan X s n).1 hn
  simp only [hasTarget, List.any_eq_true, List.mem_range]
  exact ⟨n, by omega, by simp [mayUndo, hd, hc]⟩

/-- Rule (z0 18.42, "refuse at the action: `compensate` of a run with nothing to undo is 422 `nothing_to_undo`; the
run stays as it was"): when no step reached is a target, `compensate` changes nothing at all (status, step, try,
`undoing`, every machine); and then the plan is empty: the refusal drops no undo the plan holds. Control
`compensate_without_target_breaks`. That no applied effect of a compensable step is left behind is
`refused_leaves_no_effect`. -/
theorem compensate_needs_a_target (X : Ctx) (s : RS) (h : hasTarget X s = false) :
    rstep mz X s .compensate = s ∧ plan mz X s = [] := by
  refine ⟨by simp [rstep, mz, h], ?_⟩
  by_contra hne
  rw [plan_has_target X s hne] at h; cases h

/-- z0 18.42, the vendor-level law of the refusal: in any reached state where no step is a target (so `compensate`
is refused, `compensate_needs_a_target`), no step that declares a compensation has an effect applied at its vendor.
A refused `compensate` therefore leaves no compensable effect behind. Its control is the in-flight mutant of
`mayUndo` (dropping the clause for a step sent with no stored outcome refuses `compensate` with the pay applied):
`in_flight_mutant_breaks`. -/
theorem refused_leaves_no_effect (X : Ctx) (hX : Ok X) (evs : List Ev) :
    let s := rrun mz X s0 evs
    hasTarget X s = false → ∀ n, X.dc n = true → (mw X s n).eff = [] := by
  intro s hs n hd
  have hi := rinv_run X hX evs
  by_cases hn : n ≤ s.node
  · have hm : mayUndo X s n = false := by
      simp only [hasTarget, List.any_eq_false, List.mem_range] at hs
      simpa using hs n (by omega)
    have hI : Inv X.P (mw X s n) := inv_run X.P hX.pLW (s.m n) tw0 (inv0 X.P hX.p1)
    have h2 : Inv2 X.P (mw X s n) := inv2_run X.P hX.pLW (s.m n) tw0 (inv0 X.P hX.p1) (inv2_0 X.P)
    by_contra he
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨hk, t, ht⟩ := hI.effK e he
    rcases hout : (mw X s n).row.out with _ | r
    · have hlog : (mw X s n).log ≠ [] := fun hl => by
        have := (quiet tz X.P (s.m n) hl).2; simp [mw] at this he; simp [this] at he
      have hfin : (mw X s n).row.fin = none := by
        by_contra hf
        have := (h2.finN hf hout).1; simp [this] at he
      simp [mayUndo, hd, hlog, hfin, hout] at hm
    · obtain ⟨t', ht'⟩ := h2.out r hout
      rw [← hk, ht] at ht'
      cases ht'
      simp [mayUndo, hd, committedRow, hout] at hm
  · have : s.m n = [] := hi.far n (Nat.lt_of_not_le hn)
    simp [mw, this, trun, tw0]

/-- z0 18.42, the contrapositive with `compensate_resumes_an_undoing_incident`: a reached undoing `incident` where
some step that declares a compensation has an applied effect is resumed by `compensate`, never refused. -/
theorem resume_with_an_effect (X : Ctx) (hX : Ok X) (evs : List Ev)
    (h : (rrun mz X s0 evs).st = .incident ∧ (rrun mz X s0 evs).undoing = true)
    (n : Nat) (hd : X.dc n = true) (he : (mw X (rrun mz X s0 evs) n).eff ≠ []) :
    rstep mz X (rrun mz X s0 evs) .compensate =
      { rrun mz X s0 evs with st := .compensating, again := true } := by
  refine compensate_resumes_an_undoing_incident mz X _ h ?_
  by_contra ht
  exact he (refused_leaves_no_effect X hX evs (by simpa using ht) n hd)

/-- z0 18.42: an undoing `incident` with an undo planned (a refused undo, or a step being resolved after a step that
applied) is never refused by the rule: `compensate` resumes it. The same holds with an applied compensable effect in
place of a planned undo: `resume_with_an_effect` (from `refused_leaves_no_effect`). -/
theorem resume_never_refused_with_an_effect (X : Ctx) (s : RS) (h : s.st = .incident ∧ s.undoing = true)
    (hp : plan mz X s ≠ []) : rstep mz X s .compensate = { s with st := .compensating, again := true } :=
  compensate_resumes_an_undoing_incident mz X s h (plan_has_target X s hp)

/-- Rule (z0 18.42, "a late empty plan ends `incident`; a person ends it with `terminate`"): a compensating run,
every step resolved, whose plan is empty (a step in flight was then refused, so nothing was applied) ends `incident`,
never `compensated`; it is still undoing, so `retry` and `compensate` change nothing (no target is left), and
`terminate` ends it. Control `empty_plan_ends_compensated_breaks`. -/
theorem empty_plan_is_incident (X : Ctx) (s : RS) (hs : s.st = .compensating) (hu : s.undoing = true)
    (hr : resolved X s = true) (hp : plan mz X s = []) :
    let t := rstep mz X s .fin
    t.st = .incident ∧ rstep mz X t .retry = t ∧ rstep mz X t .compensate = t ∧
      (rstep mz X t .terminate).st = .terminated := by
  have ht : target mz X s = none := by simp [target, hp]
  have hn : hasTarget X s = false := by
    simp only [hasTarget, List.any_eq_false, List.mem_range, mayUndo, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq, not_and, not_or]
    intro n hn hd
    have hf := (resolved_iff X s).1 hr n (by omega)
    refine ⟨fun hc => ?_, by intros; simp_all⟩
    have : n ∈ plan mz X s := (mem_plan X s n).2 ⟨by omega, hd, hc⟩
    simp [hp] at this
  have ht' : target {} X s = none := ht
  have hp' : plan {} X s = [] := hp
  have hf : rstep mz X s .fin = { s with st := .incident } := by simp [rstep, mz, hs, hr, ht', hp']
  have hn' : hasTarget X { s with st := .incident } = false := hn
  dsimp only
  rw [hf]
  exact ⟨rfl, by simp [rstep, hu], by simp [rstep, mz, hn'], by simp [rstep]⟩

/-- Rule (draft §5, "the engine reads `status` before each step"): in z0, a step's request is sent only by an event
that read the run `running` or `compensating`, an undo's only by one that read it `compensating`. -/
theorem sends_need_status (X : Ctx) (s : RS) (e : Ev) (n : Nat) :
    ((mw X (rstep mz X s e) n).log ≠ (mw X s n).log → s.st = .running ∨ s.st = .compensating) ∧
    ((uw X (rstep mz X s e) n).log ≠ (uw X s n).log → s.st = .compensating) := by
  cases e with
  | node k x =>
    simp only [rstep]
    split
    · rename_i hok
      refine ⟨fun h => ?_, fun h => absurd rfl h⟩
      by_cases hkn : n = k
      · subst hkn
        simp only [mw, Function.update_self, trun_snoc] at h
        obtain ⟨a, rfl⟩ := log_tstep _ _ _ _ h
        simp only [nodeOK, mz, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or,
          Bool.or_eq_true, beq_iff_eq] at hok
        rcases hok.2 with h | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      · simp only [mw, Function.update_of_ne hkn] at h; exact absurd rfl h
    · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | undo k x =>
    simp only [rstep]
    split
    · rename_i hok
      refine ⟨fun h => absurd rfl h, fun h => ?_⟩
      by_cases hkn : n = k
      · subst hkn
        simp only [uw, Function.update_self, trun_snoc] at h
        obtain ⟨a, rfl⟩ := log_tstep _ _ _ _ h
        simp only [undoOK, Bool.and_eq_true, beq_iff_eq] at hok
        exact hok.1.1
      · simp only [uw, Function.update_of_ne hkn] at h; exact absurd rfl h
    · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  | _ => simp only [rstep]; (repeat' split) <;> exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- Rule (draft §5, "`terminate` stops and undoes nothing"): once a run is `terminated`, for ANY events (deliveries,
answers that land, moves), it stays `terminated` and no request of a step or an undo is sent again: the requests
ever sent of every machine are those sent before. Requests already in flight may still land (the vendor's). -/
theorem terminate_sends_nothing (X : Ctx) :
    ∀ (evs : List Ev) (s : RS), s.st = .terminated →
      (rrun mz X s evs).st = .terminated ∧
      ∀ n, (mw X (rrun mz X s evs) n).log = (mw X s n).log ∧ (uw X (rrun mz X s evs) n).log = (uw X s n).log := by
  intro evs
  induction evs with
  | nil => intro s h; exact ⟨h, fun _ => ⟨rfl, rfl⟩⟩
  | cons e es ih =>
    intro s h
    have hst : (rstep mz X s e).st = .terminated := (ends_final mz X s e (Or.inr (Or.inr h))).trans h
    obtain ⟨h1, h2⟩ := ih (rstep mz X s e) hst
    refine ⟨h1, fun n => ⟨(h2 n).1.trans ?_, (h2 n).2.trans ?_⟩⟩
    · by_contra hne
      rcases (sends_need_status X s e n).1 hne with h' | h' <;> rw [h] at h' <;> cases h'
    · by_contra hne
      have h' := (sends_need_status X s e n).2 hne
      rw [h] at h'; cases h'

/-- Rule (draft §5, "the undo of a step of unknown outcome is never sent; resolve it first with its own key"): after
ANY events from a fresh run, an undo request is sent for step `n` only if `n` declares a compensation, `n`'s machine
has ENDED, and the vendor applied `n`'s effect exactly once, which no further action changes
(`FlowTry.committed_iff_effect`). So no undo refunds a payment never taken, and none is sent while the payment's
request may still land. Controls `undo_unknown_refunds_nothing_taken`, `skip_unknown_keeps_payment`. -/
theorem never_undo_unknown (X : Ctx) (hX : Ok X) (evs : List Ev) (n : Nat) :
    let s := rrun mz X s0 evs
    (uw X s n).log ≠ [] → X.dc n = true ∧ (mw X s n).row.fin ≠ none ∧ (mw X s n).eff.length = 1 ∧
      ∀ more, (trun tz X.P (s.m n ++ more)).eff = (mw X s n).eff := by
  intro s hl
  have hi := rinv_run X hX evs
  obtain ⟨hr, hp, -⟩ := hi.res n hl
  obtain ⟨hn, hd, hc⟩ := (mem_plan X s n).1 hp
  have hf := (resolved_iff X s).1 hr n hn
  obtain ⟨hce, hfix⟩ := committed_iff_effect X.P hX.pLW hX.p1 (s.m n) hf
  have he : (mw X s n).eff ≠ [] := hce.2 hc
  have h1 := (node_effect_at_most_once X.P hX.pLW hX.p1 (s.m n)).1
  refine ⟨hd, hf, ?_, fun more => (hfix more).1⟩
  have := List.length_pos_of_ne_nil he
  simp only [mw] at this h1 ⊢; omega

/-- Rule (draft §5, "`compensate` undoes every completed step that declares one"): once a run is `compensated`, every
step that declares a compensation and whose effect the vendor applied has its undo applied exactly once; the step's
machine and the undo's have both ended, so no later landing changes either. -/
theorem compensated_undoes_every_effect (X : Ctx) (hX : Ok X) (evs : List Ev) :
    let s := rrun mz X s0 evs
    s.st = .compensated → ∀ n, X.dc n = true → (mw X s n).eff ≠ [] →
      (uw X s n).eff.length = 1 ∧ (uw X s n).row.fin ≠ none ∧ (mw X s n).row.fin ≠ none := by
  intro s hs n hd he
  have hi := rinv_run X hX evs
  obtain ⟨hr, ht, -⟩ := hi.cmp hs
  have hn : n ≤ s.node := by
    by_contra hlt
    have : s.m n = [] := hi.far n (Nat.lt_of_not_le hlt)
    simp [mw, this, trun, tw0] at he
  have hf := (resolved_iff X s).1 hr n hn
  have hc := ((committed_iff_effect X.P hX.pLW hX.p1 (s.m n) hf).1).1 he
  have hp : n ∈ plan mz X s := (mem_plan X s n).2 ⟨hn, hd, hc⟩
  have hu := (target_none mz X s).1 ht n hp
  simp only [undone, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
  have hue := ((committed_iff_effect X.Q hX.qLW hX.q1 (s.u n) hu.1).1).2 hu.2
  have h1 := (node_effect_at_most_once X.Q hX.qLW hX.q1 (s.u n)).1
  refine ⟨?_, hu.1, hf⟩
  have := List.length_pos_of_ne_nil hue
  simp only [uw] at this h1 ⊢; omega

/-- Rule (z0 18.42, "no path ends `compensated` with nothing undone"): once a run is `compensated`, some step that
declares a compensation had its effect applied exactly once and its undo applied exactly once. Control
`empty_plan_ends_compensated_breaks`. -/
theorem compensated_undid_one (X : Ctx) (hX : Ok X) (evs : List Ev) :
    let s := rrun mz X s0 evs
    s.st = .compensated → ∃ n, X.dc n = true ∧ (mw X s n).eff.length = 1 ∧ (uw X s n).eff.length = 1 := by
  intro s hs
  have hi := rinv_run X hX evs
  obtain ⟨hr, -, hne⟩ := hi.cmp hs
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hle, hd, hc⟩ := (mem_plan X s n).1 hn
  have hf := (resolved_iff X s).1 hr n hle
  have he : (mw X s n).eff ≠ [] := ((committed_iff_effect X.P hX.pLW hX.p1 (s.m n) hf).1).2 hc
  have h1 := (node_effect_at_most_once X.P hX.pLW hX.p1 (s.m n)).1
  refine ⟨n, hd, ?_, (compensated_undoes_every_effect X hX evs hs n hd he).1⟩
  have := List.length_pos_of_ne_nil he
  simp only [mw] at this h1 ⊢; omega

/-- Rule (draft §5, "the compensations run in reverse order of completion"): the plan is the committed steps that
declare one in decreasing index, the reverse of their completion (`plan`); an undo is sent only once every undo
before it in the plan has committed. Control `forward_order_undoes_first_step_first`. -/
theorem undo_reverse_order (X : Ctx) (hX : Ok X) (evs : List Ev) (n : Nat) :
    let s := rrun mz X s0 evs
    (uw X s n).log ≠ [] → n ∈ plan mz X s ∧ ∀ n' ∈ (plan mz X s).takeWhile (· ≠ n), undone X s n' = true := by
  intro s hl
  obtain ⟨-, hp, ht⟩ := (rinv_run X hX evs).res n hl
  exact ⟨hp, ht⟩

/-- BY CONSTRUCTION (FlowTry law 1 on the run's machines): "a `retry` never makes a step pay twice, a resumed
compensation never refunds twice": every step's and every undo's machine is a FlowTry machine under z0's rule, so,
whatever the retries, each has at most one effect; a new try opens only through FlowTry's `reopen`, which needs the
read at or after the last send + `land`. -/
theorem retry_keeps_one_effect (X : Ctx) (hX : Ok X) (s : RS) (n : Nat) :
    (mw X s n).eff.length ≤ 1 ∧ (uw X s n).eff.length ≤ 1 :=
  ⟨(node_effect_at_most_once X.P hX.pLW hX.p1 (s.m n)).1, (node_effect_at_most_once X.Q hX.qLW hX.q1 (s.u n)).1⟩

/-! ## Witnesses and controls -/

/-- Two steps: pay (declares a refund), ship (none). -/
def X1 : Ctx := ⟨2, P0, P0, fun n => n == 0⟩
/-- Three steps: reserve and pay (each declares an undo), ship. -/
def X3 : Ctx := ⟨3, P0, P0, fun n => decide (n < 2)⟩

theorem ok_X1 : Ok X1 := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Step `n` paid at once: read, send, applied, stored. -/
def payOk (n : Nat) : List Ev := [.node n (.read 0), .node n (.send 0), .node n (.land 0 (some 5)), .node n (.store 0)]

/-- Pay refused (try 1), `incident`; `retry`; after a read past the landing bound, try 2 is applied; then ship. -/
def retryEs : List Ev :=
  [.node 0 (.read 0), .node 0 (.send 0), .node 0 (.land 0 none), .node 0 (.store 0), .inc, .retry, .node 0 .tick,
   .node 0 (.read 1), .node 0 (.vread 1), .node 0 (.reopen 1), .node 0 (.read 2), .node 0 (.send 2),
   .node 0 (.land 0 (some 5)), .node 0 (.store 2), .adv] ++ payOk 1 ++ [.adv]

/-- Witness (`retry_keeps_one_effect`, `moves_from`): the refusal makes the run `incident`; after `retry` the pay
step's try 2 (key `(2, 0)`) is applied once and the run ends `done`; without the `retry` the read and the reopen open
no new try. -/
theorem retry_sends_next_try :
    (rrun mz X1 s0 (retryEs.take 5)).st = .incident ∧
    (rrun mz X1 s0 retryEs).st = .done ∧
    (mw X1 (rrun mz X1 s0 retryEs) 0).log.map (·.key) = [(2, 0), (1, 0)] ∧
    (mw X1 (rrun mz X1 s0 retryEs) 0).eff.length = 1 ∧
    (mw X1 (rrun mz X1 s0 (retryEs.take 5 ++ [.node 0 .tick, .node 0 (.read 1), .node 0 (.vread 1),
      .node 0 (.reopen 1)])) 0).row.k = 1 := by
  decide +kernel

def termEs : List Ev := payOk 0 ++ [.adv, .terminate, .node 1 (.read 0), .node 1 (.send 0)]

/-- Witness (`terminate_sends_nothing`): pay done, `terminate` between the two steps: ship is never sent, the pay is
not refunded. Control `no_status_read_sends_after_terminate`: a driver that does not read the status sends ship. -/
theorem terminate_between_steps :
    (rrun mz X1 s0 termEs).st = .terminated ∧ (mw X1 (rrun mz X1 s0 termEs) 1).log = [] ∧
    (uw X1 (rrun mz X1 s0 termEs) 0).log = [] ∧ (mw X1 (rrun mz X1 s0 termEs) 0).eff.length = 1 := by
  decide +kernel

theorem no_status_read_sends_after_terminate :
    (rrun { stRead := false } X1 s0 termEs).st = .terminated ∧
    (mw X1 (rrun { stRead := false } X1 s0 termEs) 1).log.length = 1 := by
  decide +kernel

/-- Pay applied, its answer lost; `compensate`; the undo cannot start (the outcome unknown) and the run cannot end;
the pay is resolved by the read (`giveUp` with `stop`): it committed; the refund is sent and applied; `compensated`. -/
def unkEs : List Ev :=
  [.node 0 (.read 0), .node 0 (.send 0), .node 0 (.land 0 (some 5)), .compensate, .fin, .undo 0 (.read 0),
   .undo 0 (.send 0), .node 0 .tick, .node 0 (.vread 0), .node 0 (.giveUp 0 true), .fin, .undo 0 (.read 1),
   .undo 0 (.send 1), .undo 0 (.land 0 (some 7)), .undo 0 (.store 1), .fin]

/-- Witness (`never_undo_unknown`, `compensated_undoes_every_effect`). -/
theorem compensate_resolves_unknown_first :
    (rrun mz X1 s0 (unkEs.take 7)).st = .compensating ∧ (uw X1 (rrun mz X1 s0 (unkEs.take 7)) 0).log = [] ∧
    (rrun mz X1 s0 unkEs).st = .compensated ∧ (mw X1 (rrun mz X1 s0 unkEs) 0).eff.length = 1 ∧
    (uw X1 (rrun mz X1 s0 unkEs) 0).eff.length = 1 := by
  decide +kernel

/-- The in-flight mutant of `mayUndo`: the clause for a step sent with no stored outcome dropped. -/
def mayUndoM (X : Ctx) (s : RS) (n : Nat) : Bool := X.dc n && committedRow (mw X s n).row

def hasTargetM (X : Ctx) (s : RS) : Bool := (List.range (s.node + 1)).any (mayUndoM X s)

/-- Control of `refused_leaves_no_effect`: the pay applied at the vendor, its answer lost (`unkEs.take 3`); the mutant
finds no target, so it would refuse `compensate` with the compensable effect applied, which the law forbids; z0's
`hasTarget` finds step 0. -/
theorem in_flight_mutant_breaks :
    hasTargetM X1 (rrun mz X1 s0 (unkEs.take 3)) = false ∧ X1.dc 0 = true ∧
    (mw X1 (rrun mz X1 s0 (unkEs.take 3)) 0).eff ≠ [] ∧ hasTarget X1 (rrun mz X1 s0 (unkEs.take 3)) = true := by
  decide +kernel

/-- Reserve applied; pay sent, its answer not yet back; `compensate`; reserve's undo applied; the end; pay lands. -/
def skipEs : List Ev :=
  payOk 0 ++ [.adv, .node 1 (.read 0), .node 1 (.send 0), .compensate, .undo 0 (.read 0), .undo 0 (.send 0),
   .undo 0 (.land 0 (some 7)), .undo 0 (.store 0), .fin, .node 1 (.land 0 (some 5))]

/-- Control (`compensated_undoes_every_effect`): "compensate without resolving the unknown step": the run ends
`compensated` (reserve undone) with the pay in flight; it lands: a payment taken, no refund. z0 sends no undo and
does not end the run before pay is resolved. -/
theorem skip_unknown_keeps_payment :
    (rrun { resolve := false } X3 s0 skipEs).st = .compensated ∧
    (mw X3 (rrun { resolve := false } X3 s0 skipEs) 1).eff.length = 1 ∧
    (uw X3 (rrun { resolve := false } X3 s0 skipEs) 1).log = [] ∧
    (rrun mz X3 s0 skipEs).st = .compensating ∧ (uw X3 (rrun mz X3 s0 skipEs) 0).log = [] := by
  decide +kernel

def blindEs : List Ev :=
  [.node 0 (.read 0), .node 0 (.send 0), .node 0 (.land 0 none), .compensate, .node 0 .tick, .node 0 (.vread 0),
   .node 0 (.giveUp 0 true), .undo 0 (.read 0), .undo 0 (.send 0), .undo 0 (.land 0 (some 7)), .fin]

/-- Control (`never_undo_unknown`): "undo every step that was SENT": the pay was refused (nothing taken), yet the
refund is sent and applied. z0 plans no undo, sends none, and (18.42, the late empty plan) ends `incident`, where
no target is left, so a `compensate` changes nothing (`compensate_needs_a_target`). -/
theorem undo_unknown_refunds_nothing_taken :
    (mw X1 (rrun { blind := true } X1 s0 blindEs) 0).eff = [] ∧
    (uw X1 (rrun { blind := true } X1 s0 blindEs) 0).eff.length = 1 ∧
    (uw X1 (rrun mz X1 s0 blindEs) 0).log = [] ∧ (rrun mz X1 s0 blindEs).st = .incident ∧
    hasTarget X1 (rrun mz X1 s0 blindEs) = false := by
  decide +kernel

/-- Control (`compensated_undid_one`, `empty_plan_is_incident`): "an empty plan ends `compensated`": the pay, in
flight at `compensate`, then known refused: the run ends `compensated` with no undo sent (the trial's T5 end:
`compensated`, an empty plan, nothing undone; step 1 declares none). z0 ends it `incident`. -/
theorem empty_plan_ends_compensated_breaks :
    (rrun { emptyInc := false } X1 s0 blindEs).st = .compensated ∧
    (uw X1 (rrun { emptyInc := false } X1 s0 blindEs) 0).log = [] ∧ X1.dc 1 = false ∧
    plan mz X1 (rrun { emptyInc := false } X1 s0 blindEs) = [] ∧
    (rrun mz X1 s0 blindEs).st = .incident := by
  decide +kernel

/-- Two steps, neither declares a compensation (the trial's T5 flow). -/
def X0 : Ctx := ⟨2, P0, P0, fun _ => false⟩

/-- The first step refused, the refusal stored: `incident`. -/
def refEs : List Ev := [.node 0 (.read 0), .node 0 (.send 0), .node 0 (.land 0 none), .node 0 (.store 0), .inc]

/-- Witness (`compensate_needs_a_target`; Go test 1): in a flow with no `compensate`, an `incident` run has no target
and `compensate` leaves it `incident`, not undoing, so `retry` still runs it. A step that declares one but whose try
is known refused is no target either (X1). -/
theorem nothing_to_undo_refused :
    (rrun mz X0 s0 refEs).st = .incident ∧ hasTarget X0 (rrun mz X0 s0 refEs) = false ∧
    (rrun mz X0 s0 (refEs ++ [.compensate])).st = .incident ∧
    (rrun mz X0 s0 (refEs ++ [.compensate])).undoing = false ∧
    (rrun mz X0 s0 (refEs ++ [.compensate, .retry])).st = .running ∧
    hasTarget X1 (rrun mz X1 s0 refEs) = false ∧ (rrun mz X1 s0 (refEs ++ [.compensate])).st = .incident := by
  decide +kernel

/-- Control (`compensate_needs_a_target`): "compensate with nothing to undo": the run turns `compensating` and
undoing, so `retry` is refused (the trial's run could not be retried); with the empty plan also ending
`compensated`, the trial's T5 exactly: `compensated`, plan `[]`, undoing. -/
theorem compensate_without_target_breaks :
    (rrun { needT := false } X0 s0 (refEs ++ [.compensate])).st = .compensating ∧
    (rrun { needT := false } X0 s0 (refEs ++ [.compensate, .retry])).st = .compensating ∧
    (rrun { needT := false, emptyInc := false } X0 s0
      (refEs ++ [.compensate, .node 0 (.giveUp 0 true), .fin])).st = .compensated ∧
    (rrun { needT := false, emptyInc := false } X0 s0
      (refEs ++ [.compensate, .node 0 (.giveUp 0 true), .fin])).undoing = true := by
  decide +kernel

/-- Pay done, `compensate` from `running` at ship (never sent: closed by its read); the refund refused, stored;
`incident`; `compensate` resumes: the undo's try 2 after the read, applied; `compensated`. -/
def rfEs : List Ev :=
  payOk 0 ++ [.adv, .compensate, .node 1 .tick, .node 1 (.read 0), .node 1 (.vread 0), .node 1 (.giveUp 0 true),
   .undo 0 (.read 0), .undo 0 (.send 0), .undo 0 (.land 0 none), .undo 0 (.store 0), .fin, .inc, .compensate,
   .undo 0 .tick, .undo 0 (.read 1), .undo 0 (.vread 1), .undo 0 (.reopen 1), .undo 0 (.read 2), .undo 0 (.send 2),
   .undo 0 (.land 0 (some 7)), .undo 0 (.store 2), .fin]

/-- Witness (draft §5, "a failed undo makes the run `incident` again"): the refused refund leaves the run
`incident`; a `retry` there is refused (z0 18.2a: the run stays `incident`, its undo cannot reopen); `compensate`
resumes with the undo's own next try (key `(2, 0)` of the undo machine); one refund. -/
theorem refused_undo_is_incident :
    (rrun mz X1 s0 (rfEs.take 15)).st = .compensating ∧
    (rrun mz X1 s0 (rfEs.take 16)).st = .incident ∧
    (rrun mz X1 s0 (rfEs.take 16 ++ [.retry])).st = .incident ∧
    (uw X1 (rrun mz X1 s0 (rfEs.take 16 ++ [.retry, .undo 0 .tick, .undo 0 (.read 1), .undo 0 (.vread 1),
      .undo 0 (.reopen 1)])) 0).row.k = 1 ∧
    (rrun mz X1 s0 rfEs).st = .compensated ∧
    (uw X1 (rrun mz X1 s0 rfEs) 0).log.map (·.key) = [(2, 0), (1, 0)] ∧
    (uw X1 (rrun mz X1 s0 rfEs) 0).eff.length = 1 := by
  decide +kernel

/-- Reserve and pay done, ship refused, `incident`; `compensate`; ship closed by its stored refusal; the undo of
reserve tried first (refused: not the target), then pay's undo, then reserve's. -/
def revEs : List Ev :=
  payOk 0 ++ [.adv] ++ payOk 1 ++ [.adv, .node 2 (.read 0), .node 2 (.send 0), .node 2 (.land 0 none),
   .node 2 (.store 0), .inc, .compensate, .node 2 (.giveUp 0 true), .undo 0 (.read 0), .undo 0 (.send 0),
   .undo 1 (.read 0), .undo 1 (.send 0), .undo 1 (.land 0 (some 7)), .undo 1 (.store 0), .undo 0 (.send 0),
   .undo 0 (.land 0 (some 8)), .undo 0 (.store 0), .fin]

/-- Witness (`undo_reverse_order`): the plan is `[1, 0]`; the undo of reserve is refused before pay's committed; both
undone once; `compensated`. -/
theorem reverse_undo :
    plan mz X3 (rrun mz X3 s0 (revEs.take 20)) = [1, 0] ∧
    (uw X3 (rrun mz X3 s0 (revEs.take 20)) 0).log = [] ∧
    (rrun mz X3 s0 revEs).st = .compensated ∧
    (uw X3 (rrun mz X3 s0 revEs) 0).eff.length = 1 ∧ (uw X3 (rrun mz X3 s0 revEs) 1).eff.length = 1 := by
  decide +kernel

/-- Control (`undo_reverse_order`): "forward order": the undo of reserve is sent first, while pay's has not
committed. -/
theorem forward_order_undoes_first_step_first :
    plan { fwd := true } X3 (rrun { fwd := true } X3 s0 (revEs.take 20)) = [0, 1] ∧
    (uw X3 (rrun { fwd := true } X3 s0 (revEs.take 20)) 0).log.length = 1 ∧
    undone X3 (rrun { fwd := true } X3 s0 (revEs.take 20)) 1 = false := by
  decide +kernel

end Z0laws.FlowMoves

/-
Copyright (c) 2026 Agentum Cloud, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z0-laws contributors
-/
import Z0laws.Trial
import Z0laws.FlowSteps
import Z0laws.FlowCompute

/-!
# A read-only trial of a flow

`preview_tells_only_seen` compares the entire reply. `preview_writes_nothing` separates
the local computation from persistent state. `preview_is_the_run` compares the known
prefix to the rows of `FlowCompute.drive`, up to and including the first send.

The request fixes a visible, saved version, a caller and an instant. The record is
already selected by id. Rights, masks and data must come from one snapshot. Hidden
versions, hidden definitions and deleted records are outside the model. A sample
supplies only its own fields, even if its id names a stored record.

The model assumes the trigger matched. It omits `old`, trigger matching and faults
at the trigger. `Answer` omits a wait's record id, condition and deadline, and the
details and parameters of `each` and list calls. A `delay` has no distinct status
and would appear as `wouldCall`. There is no event history, schema validation,
operation lookup, serialization, size limit or authorization to write here.

Names and positions are numbers. Values are nullable rationals. A saved term must
list its references faithfully. Negation uses the negative predicates of Cond3.
Lists and tables are boundaries, including nonlocal terms inside a step. A reference
to a skipped step blocks the trial with `missingOutput` even when the run can decide
the guard from another operand and continue.

Implementation checks should vary rights and data together, compare entire replies
including fault positions, and count writes, sends, hooks and queued work independently.
Match the trial instant at steps that reference `now` when comparing with a run.
No transport or database isolation property follows from evaluation in Lean.
-/

namespace Z0laws.FlowPreview

open FlowSteps FlowCompute
open Z0Laws

-- Outer absence is different from an explicitly supplied NULL.
abbrev Input := Controls.Rec ℕ (Option ℚ)
abbrev Eyes := Trial.Eyes ℕ (Option ℚ)

structure Store where
  records : Trial.World ℕ (Option ℚ)
  rights : ℕ → Eyes
  history : List Row := []
  outbox : List (List (Option ℚ)) := []

inductive Source
  | stored
  | sample (fields : Input)

def visible (db : Store) (who : ℕ) : List Input :=
  let e := db.rights who
  Controls.seen e.get e.mask db.records.data db.records.stored.toList

def readInput (db : Store) (who : ℕ) : Source → Option Input
  | .stored => (visible db who).head?
  | .sample fields => some fields

inductive Target
  | call (operation : ℕ)
  | list
  | table
  deriving DecidableEq

/-- A wait is marked by Step.wait. The target distinguishes the other external actions. -/
structure Instruction where
  node : Node
  target : Target := .call 0

structure Version where
  id : ℕ
  steps : List Instruction

inductive Place
  | guard
  | cell (name : ℕ)
  | argument (position : ℕ)
  | finish
  deriving DecidableEq

inductive Cause
  | notShown (ref : Ref)
  | missingOutput (ref : Ref)
  | external
  deriving DecidableEq

structure Fault where
  place : Place
  cause : Cause
  deriving DecidableEq

/-- Incidents retain their FlowSteps code. A failed compute carries its least failing name.
A boundary or an unavailable leaf makes no prediction about the external outcome. -/
inductive Status
  | decided (decision : Dec) (cells : Result)
  | wouldCall (operation : ℕ) (args : List (Option ℚ))
  | waiting
  | listing
  | table
  | blocked (fault : Fault)
  deriving DecidableEq

structure Line where
  index : ℕ
  status : Status
  reads : List (Place × List Ref)
  faultAt : Option Place
  deriving DecidableEq

/-- The path is in step order. All indices from path.length to count are unevaluated.
The first line that cannot continue is the last line, including an early end. -/
structure Report where
  version : ℕ
  instant : ℚ
  assumedInput : Bool
  count : ℕ
  path : List Line
  deriving DecidableEq

inductive Answer
  | notFound
  | told (report : Report)
  deriving DecidableEq

structure Scope where
  fields : Input
  names : ℕ → List ℕ := fun _ => []

def unavailable (a : Scope) : Ref → Bool
  | .input f => (a.fields f).isNone
  | .out j o => !((a.names j).contains o)
  | .now => false

def checkRefs (a : Scope) (p : Place) (refs : List Ref) : Option Fault :=
  (refs.find? (unavailable a)).map fun r =>
    ⟨p, match r with | .out .. => .missingOutput r | _ => .notShown r⟩

mutual
/-- Even a decisive sibling in an all/any cannot bypass the check. -/
def scalar : Cond3.Cond ℕ ℕ → Bool
  | .cmp _ x y => flowE x && flowE y
  | .isNull x | .notNull x => flowE x
  | .isIn x xs | .notIn x xs => flowE x && xs.all flowE
  | .all cs | .any cs => scalarList cs
  | _ => false

def scalarList : List (Cond3.Cond ℕ ℕ) → Bool
  | [] => true
  | c :: cs => scalar c && scalarList cs
end

def checkCond (a : Scope) (p : Place) : Option Cnd → Option Fault
  | none => none
  | some k => if scalar k.c then checkRefs a p k.refs else some ⟨p, .external⟩

def checkValues (a : Scope) : List (Place × Val) → Option Fault
  | [] => none
  | (p,v) :: vs =>
    if flowE v.e then
      match checkRefs a p v.refs with
      | some f => some f
      | none => checkValues a vs
    else some ⟨p, .external⟩

def members (cs : Cells) := (ordered cs).map fun c => (Place.cell c.1, c.2)

def arguments (vs : List Val) := vs.zipIdx.map fun v => (Place.argument v.2, v.1)

/-- Each returned value has its declared sources. The index identifies the originating
step, and the report distinguishes a stored input from a sample. No sources are
attributed to skipped steps or to an unevaluated end after a call. -/
def provenance (n : Node) (p : Status) : List (Place × List Ref) :=
  match n, p with
  | .compute _ cs _, .decided _ (.kept _) =>
    (members cs).map fun c => (c.1, c.2.refs)
  | .ordinary step, .wouldCall .. =>
    (arguments step.vals).map fun c => (c.1, c.2.refs)
  | _, _ => []

/-- The call body has already passed the visibility check before a value incident.
Use parameter order for calls and the name selected by evaluate for computes. -/
def failureAt (s : State) (i : ℕ) (n : Node) : Status → Option Place
  | .blocked f => some f.place
  | .decided (.incident .when_) _ => some .guard
  | .decided (.incident .end_) _ => some .finish
  | .decided (.incident .value) (.failed name) => some (.cell name)
  | .decided (.incident .value) .absent =>
    ((arguments (lower n).vals).find? fun v => (evV s.data i s.ran v.2).isNone).map Prod.fst
  | _ => none

def publish (a : Scope) (i : ℕ) (vs : Values) : Scope :=
  { a with names := Function.update a.names i (vs.map Prod.fst) }

def verdict (s : State) (i : ℕ) (w : Option Cnd) :=
  (w.map (holds3 s.data i s.ran)).getD (some true)

/-- Check every cell before selecting a value fault. Only kept cells can feed end. -/
def compute (a : Scope) (s : State) (i : ℕ) (w : Option Cnd) (cs : Cells)
    (e : Option Cnd) : Status :=
  match checkValues a (members cs) with
  | some f => .blocked f
  | none =>
    match evaluate s i w cs with
    | .kept vs =>
      match checkCond (publish a i vs) .finish e with
      | some f => .blocked f
      | none => .decided (record s i (.compute w cs e)).decision (.kept vs)
    | r => .decided (.incident .value) r

def external (a : Scope) (s : State) (i : ℕ) (step : Step) (target : Target) : Status :=
  match checkValues a (arguments step.vals) with
  | some f => .blocked f
  | none =>
    match body z0 s.data i s.ran step.vals with
    | none => .decided (.incident .value) .absent
    | some qs =>
      if step.wait then .waiting else
      match target with
      | .list => .listing
      | .table => .table
      | .call op => .wouldCall op qs

def inspectStep (a : Scope) (s : State) (i : ℕ) (x : Instruction) : Status :=
  let w := (lower x.node).when?
  match checkCond a .guard w with
  | some f => .blocked f
  | none =>
    match verdict s i w with
    | none => .decided (.incident .when_) .absent
    | some false => .decided .skipped .absent
    | some true =>
      match x.node with
      | .compute g cs e => compute a s i g cs e
      | .ordinary step => external a s i step x.target

structure Session where
  db : Store
  scope : Scope
  scratch : State

def start (db : Store) (r : Input) (time : ℚ) : Session :=
  ⟨db, ⟨r, fun _ => []⟩, initial ⟨fun f => (r f).join, fun _ _ => none,
    fun _ => false, fun _ => none, fun _ => time⟩⟩

def advance (u : Session) (i : ℕ) (n : Node) (d : Dec) (r : Result) : Session :=
  { u with
    scratch := restore u.scratch n ⟨i, u.scratch.data.inst i, d, r, false⟩
    scope := match r with | .kept vs => publish u.scope i vs | _ => u.scope }

def walk (u : Session) (i : ℕ) : List Instruction → List Line × Store
  | [] => ([], u.db)
  | x :: xs =>
    let p := inspectStep u.scope u.scratch i x
    let line : Line := ⟨i, p, provenance x.node p, failureAt u.scratch i x.node p⟩
    match p with
    | .decided d r =>
      if stops d then ([line], u.db)
      else
        let tail := walk (advance u i x.node d r) (i+1) xs
        (line :: tail.1, tail.2)
    | _ => ([line], u.db)

def report (v : Version) (src : Source) (time : ℚ) (path : List Line) : Report :=
  ⟨v.id, time, match src with | .sample _ => true | .stored => false, v.steps.length, path⟩

def preview (v : Version) (src : Source) (who : ℕ) (time : ℚ) (db : Store) : Answer × Store :=
  match readInput db who src with
  | none => (.notFound, db)
  | some r =>
    let result := walk (start db r time) 0 v.steps
    (.told (report v src time result.1), result.2)

/-! ## Agreement with the running account -/

/-- References declared in the guard, values and end condition, including those
in steps that the trial may skip or never reach. -/
def refsOf (n : Node) : List Ref :=
  ((lower n).when?.toList.flatMap Cnd.refs) ++ ((lower n).vals.flatMap Val.refs) ++
    ((lower n).end?.toList.flatMap Cnd.refs)

/-- The account sees every field shown to the caller, possibly more. -/
def Covers (r t : Input) : Prop := ∀ f q, r f = some q → t f = some q

/-- All local arguments must bind before an external boundary is reached. -/
def Ready (s : State) (i : ℕ) (step : Step) : Prop :=
  enabled s i step.when? = true ∧ (body z0 s.data i s.ran step.vals).isSome = true

/-- A blocked line makes no prediction about the run's decision or subsequent steps.
Agreement alone gives no guarantee of how far a trial proceeds. -/
def Predicts (s : State) (i : ℕ) (x : Instruction) (row : Row) : Status → Prop
  | .decided d r => row.decision = d ∧ row.cells = r ∧ row.sent = false
  | .wouldCall op qs => x.target = .call op ∧ row.sent = true ∧
      body z0 s.data i s.ran (lower x.node).vals = some qs
  | .waiting => (lower x.node).wait = true ∧ Ready s i (lower x.node)
  | .listing => x.target = .list ∧ Ready s i (lower x.node)
  | .table => x.target = .table ∧ Ready s i (lower x.node)
  | .blocked _ => True

/-- Reconstruct the pre-state of each actual row with restore. A known decision
that continues requires another comparison. A send requires the actual payload,
even if the operation subsequently fails. -/
def Follows (s : State) (i : ℕ) : List Instruction → List Line → List Row → Prop
  | [], [], [] => True
  | x :: xs, l :: ls, r :: rs =>
    l.index = i ∧ r.index = i ∧ Predicts s i x r l.status ∧
      match l.status with
      | .decided d _ =>
        if stops d then ls = [] ∧ rs = [] else Follows (restore s x.node r) (i+1) xs ls rs
      | _ => ls = []
  | _, _, _ => False

private theorem walk_store (db db' : Store) (a : Scope) (s : State) (i : ℕ)
    (xs : List Instruction) :
    (walk ⟨db, a, s⟩ i xs).1 = (walk ⟨db', a, s⟩ i xs).1 ∧
    (walk ⟨db, a, s⟩ i xs).2 = db := by
  induction xs generalizing a s i with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [walk, advance]
    split
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨congrArg (List.cons _) (ih _ _ _).1, (ih _ _ _).2⟩
    · exact ⟨rfl, rfl⟩

-- P records the references at each original step index as the walk consumes the list.
private structure Agree (P : ℕ → Ref → Prop) (fields : Input) (s t : State) : Prop where
  inputs : ∀ f, (∃ i, P i (.input f)) → (fields f).isNone = false → s.data.inp f = t.data.inp f
  ran : s.ran = t.ran
  clock : ∀ i, P i .now → s.data.inst i = t.data.inst i
  outputs : ∀ j, s.ran j = true → s.data.out j = t.data.out j ∧ s.data.wo j = t.data.wo j

variable {a : Scope} {s t : State} {i : ℕ} {P : ℕ → Ref → Prop}

private theorem bindings (h : Agree P a.fields s t) (i : ℕ) {p : Place} {rs : List Ref}
    (hP : ∀ r ∈ rs, P i r) (hc : checkRefs a p rs = none) :
    rs.map (bindR s.data i s.ran) = rs.map (bindR t.data i t.ran) := by
  rw [checkRefs, Option.map_eq_none_iff] at hc
  apply List.map_congr_left
  intro r hr
  have ok := List.find?_eq_none.mp hc r hr
  rw [← h.ran]
  cases r with
  | input f => simp only [bindR, bindT, h.inputs f ⟨i, hP _ hr⟩ (Bool.eq_false_iff.mpr ok)]
  | now => simp only [bindR, bindT, h.clock i (hP _ hr)]
  | out j o =>
    by_cases hj : s.ran j = true
    · simp [bindR, bindT, hj, (h.outputs j hj).1, (h.outputs j hj).2]
    · simp [bindR, bindT, hj]

private theorem conditions (h : Agree P a.fields s t) (i : ℕ) {p : Place} {w : Option Cnd}
    (hP : ∀ k ∈ w, ∀ r ∈ k.refs, P i r) (hc : checkCond a p w = none) :
    w.map (judgeM z0 s.data i s.ran) = w.map (judgeM z0 t.data i t.ran) := by
  cases w with
  | none => rfl
  | some k =>
    simp only [checkCond] at hc
    split at hc
    · simp only [Option.map_some, judgeM_z0, holds3, bindings h i (hP k rfl) hc]
    · contradiction

private theorem values (h : Agree P a.fields s t) (i : ℕ) {vs : List (Place × Val)}
    (hP : ∀ c ∈ vs, ∀ r ∈ c.2.refs, P i r) (hc : checkValues a vs = none) :
    ∀ v ∈ vs.map Prod.snd, evV s.data i s.ran v = evV t.data i t.ran v := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,v⟩
    simp only [checkValues] at hc
    split at hc
    · split at hc
      · contradiction
      · rename_i ok
        intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · subst y
          unfold evV evAt
          rw [show v.refs.map (bindT s.data (s.data.inst i) s.ran) =
              v.refs.map (bindT t.data (t.data.inst i) t.ran) from
                bindings h i (hP _ List.mem_cons_self) ok]
        · exact ih (fun c hc => hP c (List.mem_cons_of_mem _ hc)) hc y hy
    · contradiction

private theorem bodies {vs : List Val}
    (hv : ∀ v ∈ vs, evV s.data i s.ran v = evV t.data i t.ran v) :
    body z0 s.data i s.ran vs = body z0 t.data i t.ran vs := by
  rw [body_z0, body_z0]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [mapO, mapO, hv v (by simp), ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))]

private theorem installed {fields : Input} (h : Agree P fields s t) (i : ℕ) (r : Result)
    (done : Bool) :
    Agree P fields ⟨install s.data i r, if done then upd s.ran i else s.ran⟩
      ⟨install t.data i r, if done then upd t.ran i else t.ran⟩ := by
  refine ⟨h.inputs, by rw [h.ran], h.clock, ?_⟩
  intro j hj
  by_cases he : j = i
  · simp [install, he]
  · have hj' : s.ran j = true := by cases done <;> simpa [upd, he] using hj
    simp [install, he, (h.outputs j hj').1, (h.outputs j hj').2]

private theorem same_cells (h : Agree P a.fields s t) (i : ℕ) {w : Option Cnd} {cs : Cells}
    (hs : enabled s i w = true) (ht : enabled t i w = true)
    (hP : ∀ c ∈ members cs, ∀ r ∈ c.2.refs, P i r) (hc : checkValues a (members cs) = none) :
    evaluate s i w cs = evaluate t i w cs := by
  have hv := values h i hP hc
  have eq : (ordered cs).map (fun c => (c.1, evV s.data i s.ran c.2)) =
      (ordered cs).map (fun c => (c.1, evV t.data i t.ran c.2)) := by
    apply List.map_congr_left
    intro c hm
    rw [hv c.2 (List.mem_map_of_mem (List.mem_map_of_mem hm))]
  simp only [evaluate, hs, ht, ite_true, eq]

private theorem split_refs {w e : Option Cnd} {cs : Cells}
    (hP : ∀ r ∈ refsOf (.compute w cs e), P i r) :
    (∀ k ∈ w, ∀ r ∈ k.refs, P i r) ∧ (∀ c ∈ members cs, ∀ r ∈ c.2.refs, P i r) ∧
      (∀ k ∈ e, ∀ r ∈ k.refs, P i r) := by
  simp only [refsOf, lower, List.mem_append, List.mem_flatMap, Option.mem_toList] at hP
  refine ⟨fun k hk r hr => hP r (.inl (.inl ⟨k, hk, hr⟩)), ?_,
    fun k hk r hr => hP r (.inr ⟨k, hk, hr⟩)⟩
  intro c hc r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact hP r (.inl (.inr ⟨d.2, List.mem_map_of_mem hd, hr⟩))

private theorem same_compute (h : Agree P a.fields s t) {w e : Option Cnd} {cs : Cells}
    {vs : Values} (hP : ∀ r ∈ refsOf (.compute w cs e), P i r) (hw : checkCond a .guard w = none)
    (hc : checkValues a (members cs) = none) (he : checkCond (publish a i vs) .finish e = none)
    (hs : evaluate s i w cs = .kept vs) (ht : evaluate t i w cs = .kept vs) :
    (record s i (.compute w cs e)).decision = (record t i (.compute w cs e)).decision := by
  have pre : Agree P a.fields ⟨install s.data i (.kept vs), s.ran⟩
      ⟨install t.data i (.kept vs), t.ran⟩ := installed h i (.kept vs) false
  have post : Agree P (publish a i vs).fields
      ⟨install s.data i (.kept vs), upd s.ran i⟩ ⟨install t.data i (.kept vs), upd t.ran i⟩ :=
    installed h i (.kept vs) true
  obtain ⟨pw, pc, pe⟩ := split_refs hP
  have hv := values pre i pc hc
  have hb := bodies (vs := (ordered cs).map Prod.snd) (s := ⟨install s.data i (.kept vs), s.ran⟩)
      (t := ⟨install t.data i (.kept vs), t.ran⟩) (i := i) (by
        simpa only [members, List.map_map, Function.comp_def] using hv)
  have guard := conditions pre i pw hw
  have finish := conditions post i pe he
  dsimp only at guard finish hb
  simp only [record, hs, ht, dec1, lower, guard, tail1, hb, finish]
  simp only [answered,
    Bool.false_eq_true, ite_false, install, Function.update_self, ite_true]

private theorem compute_predicts (h : Agree P a.fields s t) (hi : t.ran i = false)
    (w : Option Cnd) (cs : Cells) (e : Option Cnd) (k : Target)
    (hP : ∀ r ∈ refsOf (.compute w cs e), P i r)
    (hw : checkCond a .guard w = none) (hs : enabled s i w = true) (ht : enabled t i w = true) :
    Predicts t i ⟨.compute w cs e, k⟩ (record t i (.compute w cs e)) (compute a s i w cs e) := by
  unfold compute
  cases hc : checkValues a (members cs) with
  | some f => trivial
  | none =>
    have eq := same_cells h i hs ht (split_refs hP).2.1 hc
    have law := all_or_nothing t i w cs e hi ht
    change (∃ name v, _ ∧ _ ∧ _ ∧ evaluate t i w cs = .failed name) ∨
      (∃ vs, evaluate t i w cs = .kept vs ∧ _ ∧ _) at law
    cases hr : evaluate s i w cs with
    | absent =>
      rw [← eq, hr] at law
      simp at law
    | failed name =>
      rw [← eq, hr] at law
      obtain ⟨_, _, _, _, hd, _⟩ | ⟨_, he, _⟩ := law
      · exact ⟨hd, eq.symm.trans hr, rfl⟩
      · contradiction
    | kept vs =>
      dsimp only
      cases he : checkCond (publish a i vs) .finish e with
      | some f => trivial
      | none =>
        have ht' := eq.symm.trans hr
        exact ⟨(same_compute h hP hw hc he hr ht').symm, ht', rfl⟩

private theorem decide_guard (s : State) (i : ℕ) (step : Step) :
    dec1 z0 s.data i step s.ran =
      match verdict s i step.when? with
      | none => .incident .when_
      | some false => .skipped
      | some true => tail1 z0 s.data i step s.ran := by
  have eq : judgeM z0 s.data i s.ran = holds3 s.data i s.ran :=
    funext (judgeM_z0 _ _ _)
  unfold dec1 verdict
  rw [eq]
  rcases step.when?.map (holds3 s.data i s.ran) with _ | (_ | (_ | _)) <;> rfl

private theorem external_predicts (h : Agree P a.fields s t) (step : Step) (k : Target)
    (hP : ∀ r ∈ refsOf (.ordinary step), P i r) (ht : verdict t i step.when? = some true) :
    Predicts t i ⟨.ordinary step, k⟩ (record t i (.ordinary step)) (external a s i step k) := by
  have on' : enabled t i step.when? = true := by
    change (verdict t i step.when? == some true) = true
    rw [ht]
    rfl
  unfold external
  cases hc : checkValues a (arguments step.vals) with
  | some f => trivial
  | none =>
    have ha : (arguments step.vals).map Prod.snd = step.vals := by
      rw [arguments, List.map_map]
      exact List.zipIdx_map_fst _ _
    have hP' : ∀ c ∈ arguments step.vals, ∀ r ∈ c.2.refs, P i r := by
      intro c hc r hr
      have hm : c.2 ∈ step.vals := ha ▸ List.mem_map_of_mem hc
      apply hP
      simp only [refsOf, lower, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨c.2, hm, hr⟩)
    have hv := values h i hP' hc
    rw [ha] at hv
    have hb := bodies (s := s) (t := t) (i := i) hv
    cases hq : body z0 s.data i s.ran step.vals with
    | none =>
      exact ⟨by simp [record, decide_guard, ht, tail1, ← hb, hq], rfl,
        by simp [record, ← hb, hq]⟩
    | some qs =>
      have ready : Ready t i step := ⟨on', by simp [← hb, hq]⟩
      dsimp only
      split
      · exact ⟨by assumption, ready⟩
      rename_i hw
      cases k with
      | list | table => exact ⟨rfl, ready⟩
      | call op => exact ⟨rfl, by simp [record, hw, on', ← hb, hq], hb.symm.trans hq⟩

private theorem inactive (t : State) (i : ℕ) (hi : t.ran i = false) (n : Node)
    (d : Dec) (off : verdict t i (lower n).when? ≠ some true)
    (hd : ∀ step : Step, step.when? = (lower n).when? → dec1 z0 t.data i step t.ran = d) :
    (record t i n).decision = d ∧ (record t i n).cells = .absent ∧
    (record t i n).sent = false := by
  have ho : enabled t i (lower n).when? = false := by
    change (verdict t i (lower n).when? == some true) = false
    simpa using off
  cases n with
  | ordinary step => exact ⟨hd step rfl, rfl, by simp [record, lower] at ho ⊢; simp [ho]⟩
  | compute w cs e =>
    let D := install t.data i .absent
    have eq : bindR D i t.ran = bindR t.data i t.ran := by
      apply bindT_congr D t.data _ _ rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; simp [hi] at hj
      simp [D, install, ne]
    have hv : verdict ⟨D, t.ran⟩ i w = verdict t i w := by
      have he : holds3 D i t.ran = holds3 t.data i t.ran := by
        funext k
        simp only [holds3, eq]
      simp only [verdict, he]
    change enabled t i w = false at ho
    have hr : evaluate t i w cs = .absent := by simp [evaluate, ho]
    refine ⟨?_, hr, rfl⟩
    simp only [record, hr]
    let step := lower (.compute w cs e)
    change dec1 z0 D i step t.ran = d
    rw [decide_guard ⟨D, t.ran⟩, ← hd step rfl, decide_guard t]
    change verdict t i w ≠ some true at off
    change verdict ⟨D, t.ran⟩ i step.when? = verdict t i step.when? at hv
    change verdict t i step.when? ≠ some true at off
    rw [hv]
    rcases h : verdict t i step.when? with _ | (_ | _) <;> simp_all only [ne_eq, not_true_eq_false]

private theorem predicts (h : Agree P a.fields s t) (hi : t.ran i = false) (x : Instruction)
    (hP : ∀ r ∈ refsOf x.node, P i r) :
    Predicts t i x (record t i x.node) (inspectStep a s i x) := by
  simp only [inspectStep]
  cases hw : checkCond a .guard (lower x.node).when? with
  | some f => trivial
  | none =>
    have hm := conditions h i (fun k hk r hr => hP r (by
      simp only [refsOf, List.mem_append, List.mem_flatMap, Option.mem_toList]
      exact .inl (.inl ⟨k, hk, hr⟩))) hw
    have eq : verdict s i (lower x.node).when? = verdict t i (lower x.node).when? := by
      have hj (u : State) : judgeM z0 u.data i u.ran = holds3 u.data i u.ran :=
        funext (judgeM_z0 _ _ _)
      rw [hj s, hj t] at hm
      unfold verdict
      rw [hm]
    rw [eq]
    rcases ht : verdict t i (lower x.node).when? with _ | (_ | _)
    · exact inactive t i hi x.node (.incident .when_) (by simp [ht])
        (fun step he => by rw [decide_guard t, he, ht])
    · exact inactive t i hi x.node .skipped (by simp [ht])
        (fun step he => by rw [decide_guard t, he, ht])
    · have on' : enabled t i (lower x.node).when? = true := by
        change (verdict t i (lower x.node).when? == some true) = true
        rw [ht]
        rfl
      have onS : enabled s i (lower x.node).when? = true := by
        change (verdict s i (lower x.node).when? == some true) = true
        rw [eq, ht]
        rfl
      rcases x with ⟨step | ⟨w, cs, e⟩, k⟩
      · exact external_predicts h step k hP ht
      · exact compute_predicts h hi w cs e k hP hw onS on'

private theorem ordinary_not_done (a : Scope) (s : State) (i : ℕ) (step : Step)
    (k : Target) (r : Result) :
    inspectStep a s i ⟨.ordinary step, k⟩ ≠ .decided .done r := by
  simp only [inspectStep, lower, external]
  split <;> repeat' first | split | exact nofun

private theorem next_agree {u : Session} (h : Agree P u.scope.fields u.scratch t)
    (x : Instruction) (d : Dec) (r : Result)
    (hp : inspectStep u.scope u.scratch i x = .decided d r)
    (hd : (record t i x.node).decision = d) (hr : (record t i x.node).cells = r) :
    let next := advance u i x.node d r
    Agree P next.scope.fields next.scratch (restore t x.node (record t i x.node)) := by
  have hi : (record t i x.node).index = i := by cases x.node <;> rfl
  have ht : (record t i x.node).instant = t.data.inst i := by cases x.node <;> rfl
  have scope : (advance u i x.node d r).scope.fields = u.scope.fields := by cases r <;> rfl
  dsimp only
  rw [scope]
  have clk (f : ℕ → ℚ) : Function.update f i (f i) = f := Function.update_eq_self i f
  simp only [advance, restore, hi, ht, hd, hr, withInst]
  rcases x with ⟨step | ⟨w, cs, e⟩, k⟩
  · have ne : d ≠ .done := by
      rintro rfl
      exact ordinary_not_done _ _ _ _ _ _ hp
    simp only [ne, ite_false, clk]
    exact h
  · simp only [install, clk]
    have hh := installed h i r (decide (d = .done))
    simp only [decide_eq_true_eq] at hh
    exact hh

private theorem walk_follows (u : Session) (t : State) (i : ℕ) (xs : List Instruction)
    (h : Agree P u.scope.fields u.scratch t)
    (hP : ∀ j x, xs[j]? = some x → ∀ r ∈ refsOf x.node, P (i + j) r)
    (fresh : ∀ j, i ≤ j → t.ran j = false) :
    Follows t i xs (walk u i xs).1 (drive t i (xs.map Instruction.node)).rows := by
  induction xs generalizing u t i with
  | nil => trivial
  | cons x xs ih =>
    have hp := predicts h (fresh i le_rfl) x (hP 0 x rfl)
    have hi : (record t i x.node).index = i := by cases x.node <;> rfl
    simp only [walk, List.map_cons, drive]
    cases he : inspectStep u.scope u.scratch i x with
    | decided d r =>
      rw [he] at hp
      obtain ⟨hd, hr, sent⟩ := hp
      rw [hd]
      cases hs : stops d with
      | true =>
        simp only [ite_true, Follows, hs]
        exact ⟨trivial, hi, ⟨hd, hr, sent⟩, trivial, trivial⟩
      | false =>
        have hf : ∀ j, i+1 ≤ j → (restore t x.node (record t i x.node)).ran j = false := by
          intro j hj
          simp only [restore, hi]
          split <;> simp [upd, show j ≠ i by omega, fresh j (by omega)]
        simp only [Bool.false_eq_true, ite_false, Follows, hs]
        refine ⟨trivial, hi, ⟨hd, hr, sent⟩, ih _ _ _ (next_agree h x d r he hd hr) ?_ hf⟩
        intro j y hy
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact hP (j + 1) y hy
    | _ =>
      all_goals
        rw [he] at hp
        split_ifs <;> exact ⟨rfl, hi, hp, rfl⟩

/-! ## No default for an unavailable reference -/

/-- A step must block at an unavailable leaf of the expression it reaches.
In particular, this condition concerns the entire reference list, independently
of the result of evaluating any subexpression. -/
def Unseen (a : Scope) (refs : List Ref) : Prop :=
  ∃ r ∈ refs, unavailable a r = true

private theorem check_fails {p : Place} {rs : List Ref} (h : Unseen a rs) :
    checkRefs a p rs ≠ none := by
  rw [checkRefs, ne_eq, Option.map_eq_none_iff, List.find?_eq_none]
  obtain ⟨r, hr, hu⟩ := h
  exact fun ok => ok r hr hu

private theorem group_fails {vs : List (Place × Val)}
    (h : ∃ c ∈ vs, Unseen a c.2.refs) : checkValues a vs ≠ none := by
  induction vs with
  | nil => simp at h
  | cons c vs ih =>
    rcases c with ⟨p, v⟩
    simp only [checkValues]
    split
    · split
      · exact nofun
      · rename_i ok
        apply ih
        obtain ⟨x, hx, hu⟩ := h
        rcases List.mem_cons.mp hx with rfl | hm
        · exact (check_fails hu ok).elim
        · exact ⟨x, hm, hu⟩
    · exact nofun

theorem unseen_guard {k : Cnd} (x : Instruction) (hw : (lower x.node).when? = some k)
    (h : Unseen a k.refs) (s : State) (i : ℕ) :
    ∃ f, inspectStep a s i x = .blocked f := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (check_fails (p := .guard) h)
  cases hs : scalar k.c <;> simp [inspectStep, hw, checkCond, hs, hf]

theorem unseen_cell (cs : Cells) (h : ∃ c ∈ members cs, Unseen a c.2.refs)
    (s : State) (i : ℕ) (w e : Option Cnd) :
    ∃ f, compute a s i w cs e = .blocked f := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (group_fails h)
  exact ⟨f, by simp [compute, hf]⟩

theorem unseen_argument (step : Step)
    (h : ∃ c ∈ arguments step.vals, Unseen a c.2.refs) (s : State) (i : ℕ) (k : Target) :
    ∃ f, external a s i step k = .blocked f := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (group_fails h)
  exact ⟨f, by simp [external, hf]⟩

theorem unseen_end {k : Cnd} {cs : Cells} {w : Option Cnd} {vs : Values}
    (kept : evaluate s i w cs = .kept vs) (h : Unseen (publish a i vs) k.refs) :
    ∃ f, compute a s i w cs (some k) = .blocked f := by
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp (check_fails (p := .finish) h)
  cases hv : checkValues a (members cs) with
  | some g => exact ⟨g, by simp [compute, hv]⟩
  | none => cases hs : scalar k.c <;> simp [compute, hv, kept, checkCond, hs, hf]

/-- Equal caller views give equal whole answers, including values, sources and the
first fault and its location. A missing field and a hidden field both project to `none`.
The separate laws `unseen_guard`, `unseen_cell`, `unseen_argument` and `unseen_end`
require a stop at an unavailable reference, even inside a NULL test. -/
theorem preview_tells_only_seen (v : Version) (src : Source) (who : ℕ) (time : ℚ)
    (db db' : Store) (h : visible db who = visible db' who) :
    (preview v src who time db).1 = (preview v src who time db').1 := by
  have he : readInput db who src = readInput db' who src := by
    cases src <;> simp [readInput, h]
  unfold preview
  rw [he]
  split
  · rfl
  · exact congrArg (fun path => Answer.told (report v src time path))
      (walk_store _ _ _ _ _ _).1

/-- A sample gives the same answer for every caller and store. An implementation
must never look up the sample's id. -/
theorem sample_reads_nothing (v : Version) (f : Input) (who who' : ℕ) (time : ℚ) (db db' : Store) :
    (preview v (.sample f) who time db).1 = (preview v (.sample f) who' time db').1 :=
  congrArg (fun path => Answer.told (report v (.sample f) time path)) (walk_store _ _ _ _ _ _).1

/-- Structurally, `walk` returns its store unchanged. It has no operation for hooks,
effectful reads or queueing. `PreviewNoEffects` must count effects independently
in the implementation. -/
theorem preview_writes_nothing (v : Version) (src : Source) (who : ℕ) (time : ℚ) (db : Store) :
    (preview v src who time db).2 = db := by
  unfold preview
  split
  · rfl
  · exact (walk_store _ db _ _ _ _).2

/-- The run agrees with the predicted decisions, computed cells and call body.
The account must see the same values for caller-visible inputs referenced by the
version. Only steps referencing `now` must use the trial instant. The operation
may still fail after the send. -/
theorem preview_is_the_run (v : Version) (src : Source) (who account : ℕ) (time : ℚ)
    (db : Store) (r t : Input) (D : Data)
    (caller : readInput db who src = some r) (_reader : readInput db account src = some t)
    (access : ∀ x ∈ v.steps, ∀ f, .input f ∈ refsOf x.node → ∀ q, r f = some q → t f = some q)
    (input : D.inp = fun f => (t f).join)
    (clock : ∀ j x, v.steps[j]? = some x → .now ∈ refsOf x.node → D.inst j = time) :
    ∃ p, (preview v src who time db).1 = .told p ∧
      Follows (initial D) 0 v.steps p.path
        (drive (initial D) 0 (v.steps.map Instruction.node)).rows := by
  let P : ℕ → Ref → Prop := fun j ref => ∃ x, v.steps[j]? = some x ∧ ref ∈ refsOf x.node
  have agree : Agree P (start db r time).scope.fields (start db r time).scratch (initial D) := by
    refine ⟨?_, rfl, ?_, fun j hj => by contradiction⟩
    · rintro f ⟨j, x, hx, hf⟩ hv
      change (r f).join = D.inp f
      change (r f).isNone = false at hv
      rw [input]
      cases he : r f with
      | none => simp [he] at hv
      | some q => exact congrArg Option.join (access x (List.mem_of_getElem? hx) f hf q he).symm
    · rintro j ⟨x, hx, hn⟩
      exact (clock j x hx hn).symm
  simp only [preview, caller]
  exact ⟨_, rfl, walk_follows _ _ _ _ agree
    (fun j x hx ref hr => ⟨x, by simpa using hx, hr⟩) (fun _ _ => rfl)⟩

/-- Full coverage and a constant clock suffice for every version. -/
theorem preview_is_the_run_of_covers (v : Version) (src : Source) (who account : ℕ) (time : ℚ)
    (db : Store) (r t : Input) (D : Data)
    (caller : readInput db who src = some r) (reader : readInput db account src = some t)
    (access : Covers r t) (input : D.inp = fun f => (t f).join) (clock : D.inst = fun _ => time) :
    ∃ p, (preview v src who time db).1 = .told p ∧
      Follows (initial D) 0 v.steps p.path
        (drive (initial D) 0 (v.steps.map Instruction.node)).rows :=
  preview_is_the_run v src who account time db r t D caller reader
    (fun _ _ f _ q h => access f q h) input (fun j _ _ _ => by rw [clock])

/-! ## Witnesses and negative controls -/

private def allow (b : Bool) : Controls.Scope ℕ (Option ℚ) :=
  ⟨.test ⟨[], false, fun _ _ => some b⟩, .test ⟨[], false, fun _ _ => some false⟩⟩

private def permissions (row hide : Bool) : Eyes :=
  ⟨allow row, fun f => allow (!(hide && f == 1)), fun _ => allow false,
    fun _ _ => allow false, fun _ => []⟩

private def fields (secret : Option (Option ℚ)) : Input := fun f =>
  if f = 1 then secret else if f = 0 then some (some 5) else none

private def store (secret : Option (Option ℚ)) (hide : Bool) : Store :=
  ⟨⟨some (fields secret), fun _ => [], fun _ => [], fun _ => none⟩,
    fun who => permissions true (hide && who == 0), [], [[some 7]]⟩

private def masked := store (some (some 8)) true
private def missing := store none false

private theorem projected (q : Option (Option ℚ)) :
    visible (store q true) 0 = [fields none] := by
  change [fun f => if ((permissions true true).mask f).sees
      (Controls.Cnd.ev (fun _ => none) (fields q)) then fields q f else none] = _
  congr 1
  funext f
  by_cases hf : f = 1
  · subst f
    rfl
  · simp [permissions, allow, Controls.Scope.sees, Controls.Cnd.ev, Controls.Test.on, fields, hf]

private def nullTest : Cnd := ⟨[.input 1], .isNull (.inp 0)⟩

private def probe : Version :=
  ⟨1, [⟨.ordinary ⟨some nullTest, [rv (.input 0)], none, false, false⟩, .call 3⟩]⟩

/-- The only change is to mark a present but masked field as a supplied NULL.
Replacing both missing and hidden with NULL would still factor through the view. -/
private def hiddenAsNull (db : Store) (who : ℕ) (v : Version) : Answer :=
  match readInput db who .stored, db.records.stored with
  | some r, some raw =>
    let bad : Input := fun f => if (raw f).isSome && (r f).isNone then some none else r f
    .told (report v .stored 0 (walk (start db bad 0) 0 v.steps).1)
  | _, _ => .notFound

private def statuses : Answer → List Status
  | .notFound => []
  | .told p => p.path.map Line.status

/-- Substituting NULL only for hidden fields distinguishes a masked field from
a missing one. The same view leads to a call in one case and a block in the other. -/
theorem hidden_as_null_breaks :
    visible masked 0 = visible missing 0 ∧
    (preview probe .stored 0 0 masked).1 = (preview probe .stored 0 0 missing).1 ∧
    statuses (hiddenAsNull masked 0 probe) = [.wouldCall 3 [some 5]] ∧
    statuses (hiddenAsNull missing 0 probe) = [.blocked ⟨.guard, .notShown (.input 1)⟩] ∧
    hiddenAsNull masked 0 probe ≠ hiddenAsNull missing 0 probe := by
  have h : visible masked 0 = visible missing 0 := (projected _).trans (by rfl)
  exact ⟨h, preview_tells_only_seen _ _ _ _ _ _ h, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- This trial checks row access and then computes on the unmasked record. -/
private def rawRead (db : Store) (who : ℕ) (v : Version) : Answer :=
  match readInput db who .stored, db.records.stored with
  | some _, some raw => .told (report v .stored 0 (walk (start db raw 0) 0 v.steps).1)
  | _, _ => .notFound

/-- Changing only the hidden value from 8 to NULL reveals it through the guard. -/
theorem raw_read_breaks :
    visible (store (some (some 8)) true) 0 = visible (store (some none) true) 0 ∧
    statuses (rawRead (store (some (some 8)) true) 0 probe) = [.decided .skipped .absent] ∧
    statuses (rawRead (store (some none) true) 0 probe) = [.wouldCall 3 [some 5]] :=
  ⟨(projected _).trans (projected _).symm, by decide +kernel, by decide +kernel⟩

/-- Substitute NULL uniformly for both missing and hidden fields. -/
private def uniformNull (db : Store) (who : ℕ) (v : Version) : Answer :=
  match readInput db who .stored with
  | some r => .told (report v .stored 0 (walk (start db (fun f => some (r f).join) 0) 0 v.steps).1)
  | none => .notFound

theorem uniform_null_tells_nothing (v : Version) (who : ℕ) (db db' : Store)
    (h : visible db who = visible db' who) : uniformNull db who v = uniformNull db' who v := by
  have he : readInput db who .stored = readInput db' who .stored := by simp [readInput, h]
  unfold uniformNull
  rw [he]
  split
  · exact congrArg (fun path => Answer.told (report v .stored 0 path)) (walk_store _ _ _ _ _ _).1
  · rfl

-- A hidden row and a missing row have the same reply for every version.
example (v : Version) :
    let hidden := { masked with rights := fun _ => permissions false false }
    let absent := { missing with records := { missing.records with stored := none } }
    (preview v .stored 0 0 hidden).1 = .notFound ∧
      (preview v .stored 0 0 absent).1 = .notFound := ⟨rfl, rfl⟩

private def testCompute (cs : Cells) (e : Option Cnd := none) : Instruction :=
  ⟨.compute none cs e, .call 0⟩

private def path (xs : List Instruction) :=
  statuses (preview ⟨1, xs⟩ .stored 0 0 masked).1

private def waiting : Instruction := ⟨.ordinary ⟨none, [], none, true, false⟩, .call 0⟩

example : statuses (preview probe (.sample (fields (some none))) 0 0 masked).1 =
    [.wouldCall 3 [some 5]] ∧
    statuses (preview probe .stored 0 0 masked).1 = [.blocked ⟨.guard, .notShown (.input 1)⟩] ∧
    path [testCompute [(0, rv .now)] (some nullTest)] =
      [.blocked ⟨.finish, .notShown (.input 1)⟩] ∧
    path [⟨.ordinary ⟨some ⟨[.input 1], .any [.all [], .notNull (.inp 0)]⟩, [],
      none, true, false⟩, .call 0⟩] = [.blocked ⟨.guard, .notShown (.input 1)⟩] :=
  by decide +kernel

private def fault : Val := ⟨[], .ar .div (.lit 1) (.lit 0)⟩

-- Check every leaf before choosing the least arithmetic failure.
example : path [testCompute [(1, fault), (3, rv (.input 1))], waiting] =
    [.blocked ⟨.cell 3, .notShown (.input 1)⟩] ∧
    path [testCompute [(3, fault), (1, fault)], waiting] =
    [.decided (.incident .value) (.failed 1)] ∧
    path [waiting, testCompute [(0, fault)]] = [.waiting] := by decide +kernel

private def mixed : Version :=
  ⟨2, [⟨.ordinary ⟨some (amtGt 10), [rv (.input 1)], none, false, false⟩, .call 1⟩,
    testCompute [(2, ⟨[.input 0], .ar .add (.inp 0) (.lit 1)⟩)],
    ⟨.ordinary ⟨none, [rv (.out 1 2), rv .now], none, false, false⟩, .call 4⟩, waiting]⟩

private def accountData : Data :=
  ⟨fun f => (fields (some (some 8)) f).join, fun _ _ => some 99, fun _ => false,
    fun _ => none, fun _ => 0⟩

/-- Uniform substitution preserves view equality but predicts a call the run skips. -/
theorem uniform_null_lies :
    statuses (uniformNull masked 0 probe) = [.wouldCall 3 [some 5]] ∧
    (drive (initial accountData) 0 (probe.steps.map Instruction.node)).rows.map Row.decision =
      [.skipped] := by decide +kernel

-- The account has a strictly larger view and the operation refuses after the send.
example : ∃ p, (preview mixed .stored 0 0 masked).1 = .told p ∧
    Follows (initial accountData) 0 mixed.steps p.path
      (drive (initial accountData) 0 (mixed.steps.map Instruction.node)).rows := by
  apply preview_is_the_run_of_covers mixed .stored 0 1 0 masked (fields none) (fields (some (some 8)))
  · exact congrArg List.head? (projected _)
  · rfl
  · intro f q h
    by_cases hf : f = 1
    · simp [fields, hf] at h
    · simpa [fields, hf] using h
  · rfl
  · rfl

example : path mixed.steps = [.decided .skipped .absent, .decided .done (.kept [(2, some 6)]),
    .wouldCall 4 [some 6, some 0]] ∧
    (drive (initial accountData) 0 (mixed.steps.map Instruction.node)).rows.map Row.decision =
      [.skipped, .done, .incident .call] ∧
    path [testCompute [(2, ⟨[], .null⟩)] (some ⟨[.out 0 2], .isNull (.inp 0)⟩), waiting] =
      [.decided .ended (.kept [(2, none)])] := by decide +kernel

private def request (k : Target) (vs : List Val) : Instruction :=
  ⟨.ordinary ⟨none, vs, none, false, false⟩, k⟩

-- The account lacks field 1 and runs at time 0. The trial at time 1 reads only field 0.
private def inputOnly : Version := ⟨5, [request (.call 3) [rv (.input 0)]]⟩

example :
    let D := { accountData with inp := fun f => (fields none f).join }
    ¬ Covers (fields (some (some 8))) (fields none) ∧ D.inst 0 ≠ 1 ∧
    ∃ p, (preview inputOnly .stored 1 1 masked).1 = .told p ∧
      Follows (initial D) 0 inputOnly.steps p.path
        (drive (initial D) 0 (inputOnly.steps.map Instruction.node)).rows := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro h
    exact absurd (h 1 (some 8) rfl) (by decide +kernel)
  apply preview_is_the_run inputOnly .stored 1 0 1 masked (fields (some (some 8))) (fields none)
  · rfl
  · exact congrArg List.head? (projected _)
  · intro x hx f hf q h
    simp only [inputOnly, List.mem_singleton] at hx
    subst x
    have hf0 : f = 0 := by simpa [refsOf, request, lower, rv] using hf
    subst f
    exact h
  · rfl
  · intro j x hx hn
    have hm := List.mem_of_getElem? hx
    simp only [inputOnly, List.mem_singleton] at hm
    subst x
    simp [refsOf, request, lower, rv] at hn

-- A false conjunct lets the run skip a guard that reads a skipped step's output.
private def skipThen : Version := ⟨6, [
  ⟨.ordinary ⟨some (amtGt 10), [], none, false, false⟩, .call 1⟩,
  ⟨.ordinary ⟨some ⟨[.out 0 0], .all [.any [], .isNull (.inp 0)]⟩, [], none, false, false⟩, .call 2⟩,
  ⟨.ordinary ⟨none, [rv (.input 0)], none, false, false⟩, .call 3⟩]⟩

example : path skipThen.steps =
      [.decided .skipped .absent, .blocked ⟨.guard, .missingOutput (.out 0 0)⟩] ∧
    (drive (initial { accountData with ok := fun _ => true }) 0
      (skipThen.steps.map Instruction.node)).rows.map Row.decision =
      [.skipped, .skipped, .done] := by decide +kernel

example : path [request .list [], waiting] = [.listing] ∧
    path [request .table [], waiting] = [.table] ∧
    path [request (.call 0) [fault, rv (.input 1)]] =
      [.blocked ⟨.argument 1, .notShown (.input 1)⟩] ∧
    path [request (.call 0) [rv (.out 4 0)]] =
      [.blocked ⟨.argument 0, .missingOutput (.out 4 0)⟩] := by decide +kernel

-- First failing argument and provenance are part of equality, even with a tail.
example : (preview ⟨3, [request (.call 2) [rv .now, fault, fault], waiting]⟩ .stored 0 0 masked).1 =
    .told ⟨3, 0, false, 2, [⟨0, .decided (.incident .value) .absent, [], some (.argument 1)⟩]⟩ ∧
    (preview mixed .stored 0 0 masked).1 = .told ⟨2, 0, false, 4,
      [⟨0, .decided .skipped .absent, [], none⟩,
       ⟨1, .decided .done (.kept [(2, some 6)]), [(.cell 2, [.input 0])], none⟩,
       ⟨2, .wouldCall 4 [some 6, some 0], [(.argument 0, [.out 1 2]), (.argument 1, [.now])],
        none⟩]⟩ := by decide +kernel

-- A changed clock or an account missing even one used field can change the body.
example : body z0 accountData 0 (fun _ => false) [rv .now] ≠
      body z0 (withInst accountData (fun _ => 1)) 0 (fun _ => false) [rv .now] ∧
    body z0 accountData 0 (fun _ => false) [rv (.input 0)] ≠
      body z0 { accountData with inp := fun _ => none } 0 (fun _ => false) [rv (.input 0)] :=
  by decide +kernel

example : path [⟨.ordinary ⟨none, [fault], none, true, false⟩, .call 0⟩] =
    [.decided (.incident .value) .absent] ∧
    path [⟨.ordinary ⟨none, [rv (.input 1)], none, true, false⟩, .call 0⟩] =
      [.blocked ⟨.argument 0, .notShown (.input 1)⟩] := by decide +kernel

-- A trial that queues the predicted send changes the store even before dispatch.
private def enqueue (result : Answer × Store) : Store :=
  match (statuses result.1).getLast? with
  | some (.wouldCall _ qs) => { result.2 with outbox := result.2.outbox ++ [qs] }
  | _ => result.2

example : (preview mixed .stored 0 0 masked).2 = masked ∧
    (enqueue (preview mixed .stored 0 0 masked)).outbox = [[some 7], [some 6, some 0]] ∧
    enqueue (preview mixed .stored 0 0 masked) ≠ masked := by
  refine ⟨preview_writes_nothing .., by decide +kernel, fun h => ?_⟩
  exact (by decide +kernel : (enqueue (preview mixed .stored 0 0 masked)).outbox ≠
    masked.outbox) (congrArg Store.outbox h)

end Z0laws.FlowPreview

import Z0laws.FlowSteps
import Z0laws.FlowEach
import Z0laws.FlowSettle

/-!
# Named cells in a flow

Names are interned numbers ordered by the original name. Each cell is a FlowSteps term. The order on names
resolves ties between failures. A computed row supplies the outputs for the
step's own end and for the rest of the run. Its local success bit lets dec1
pass the call check without consulting any external answer. The projection
to runFrom gives the existing order, stopping and prefix laws for mixed runs.

Go tests should reject duplicate names, sibling and forward references, calls
and compensation on compute. Keep one decided_at and one whole row per
(run, item path, step, try) atomically. Race two drives and restart between
rows. Check a NULL, zero, false and empty text separately. Reverse two failing
cells and compare the reported textual name. Interning must preserve the
same order across parses, independent of encounter order. Check that division
by zero and a skipped source stop a following send.
Check distinct items, no send or settlement and an unchanged undo plan.
Test a body cell reading a step before the each, both done and skipped.
Check that the next item cannot read the previous item's cells.

As in FlowSteps the values are nullable rationals. Save checks, wire types,
persistence, and atomicity of the row write are outside the model. The each
body runs on an already stored snapshot with item fields bound as inputs.
Each item starts with no steps marked done, so reads of steps before the
each are outside the model. So are operator retries (a new try and instant
can change the value of `now`) and the 64 KiB limit, which can fail the
whole step without naming a cell.
-/

namespace Z0laws.FlowCompute

open FlowSteps

abbrev Cells := List (ℕ × Val)
abbrev Values := List (ℕ × Option ℚ)

def ordered (cs : Cells) := cs.insertionSort fun a b => a.1 ≤ b.1

inductive Node
  | ordinary (s : Step)
  | compute (guard : Option Cnd) (cells : Cells) (finish : Option Cnd)

def lower : Node → Step
  | .ordinary s => s
  | .compute w cs e => ⟨w, (ordered cs).map Prod.snd, e, false, false⟩

structure State where
  data : Data
  ran : ℕ → Bool

def initial (D : Data) : State := ⟨D, fun _ => false⟩

inductive Result
  | absent
  | failed (name : ℕ)
  | kept (values : Values)
  deriving DecidableEq

def output : Result → ℕ → Option ℚ
  | .kept vs => fun o => (vs.lookup o).join
  | _ => fun _ => none

def enabled (s : State) (i : ℕ) (w : Option Cnd) : Bool :=
  (w.map (holds3 s.data i s.ran)).getD (some true) == some true

/-- The first failure in name order discards the whole vector. -/
def evaluate (s : State) (i : ℕ) (w : Option Cnd) (cs : Cells) : Result :=
  if enabled s i w then
    let values := (ordered cs).map fun c => (c.1, evV s.data i s.ran c.2)
    match values.find? (fun c => c.2.isNone) with
    | some bad => .failed bad.1
    | none => .kept (values.map fun c => (c.1, c.2.join))
  else .absent

/-- Replace any external answer at this index with the computed row. -/
def install (D : Data) (i : ℕ) (r : Result) : Data :=
  { D with out := Function.update D.out i (output r), ok := Function.update D.ok i true,
           wo := Function.update D.wo i none }

structure Row where
  index : ℕ
  instant : ℚ
  decision : Dec
  cells : Result
  sent : Bool

def Row.key (r : Row) := (r.index, r.decision)

def record (s : State) (i : ℕ) : Node → Row
  | .ordinary step =>
    let d := dec1 z0 s.data i step s.ran
    ⟨i, s.data.inst i, d, .absent,
      !step.wait && enabled s i step.when? && (body z0 s.data i s.ran step.vals).isSome⟩
  | .compute w cs e =>
    let r := evaluate s i w cs
    ⟨i, s.data.inst i, dec1 z0 (install s.data i r) i (lower (.compute w cs e)) s.ran, r, false⟩

/-- A restart reads this row, including its saved instant and cells. -/
def restore (s : State) (n : Node) (r : Row) : State :=
  let D := match n with
    | .ordinary _ => s.data
    | .compute .. => install s.data r.index r.cells
  ⟨withInst D (Function.update D.inst r.index r.instant),
   if r.decision = .done then upd s.ran r.index else s.ran⟩

structure Drive where
  rows : List Row
  last : State

def drive (s : State) (i : ℕ) : List Node → Drive
  | [] => ⟨[], s⟩
  | n :: ns =>
    let r := record s i n
    let next := restore s n r
    if stops r.decision then ⟨[r], next⟩
    else
      let tail := drive next (i + 1) ns
      ⟨r :: tail.rows, tail.last⟩

variable (s : State) (i : ℕ) (w : Option Cnd) (cs : Cells) (e : Option Cnd)

private theorem perm_ordered : (ordered cs).Perm cs := List.perm_insertionSort _ _

private theorem lookup_mem {α : Type} {l : List (ℕ × α)} {o : ℕ} {v : α}
    (hn : (l.map Prod.fst).Nodup) (hm : (o, v) ∈ l) : l.lookup o = some v := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with rfl | h
    · simp
    · have ne : o ≠ x.1 := fun he => hn.1 (he ▸ List.mem_map_of_mem h)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih hn.2 h]

private theorem sorted_ordered (l : Cells) : (ordered l).Pairwise (fun x y => x.1 ≤ y.1) := by
  let rel := fun a b : ℕ × Val => a.1 ≤ b.1
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans _ rel := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort rel l

/-- "The order of the cells changes nothing", including the failed name. -/
theorem order_independent (cs' : Cells) (hn : (cs.map Prod.fst).Nodup) (hp : cs.Perm cs') :
    record s i (.compute w cs e) = record s i (.compute w cs' e) := by
  have h : ordered cs = ordered cs' := by
    refine List.Perm.eq_of_pairwise ?_ (sorted_ordered cs) (sorted_ordered cs')
      ((perm_ordered cs).trans (hp.trans (perm_ordered cs').symm))
    rintro ⟨a, v⟩ ⟨b, u⟩ ha hb hab hba
    have eq : a = b := le_antisymm hab hba
    subst b
    have hv := lookup_mem hn ((perm_ordered cs).mem_iff.mp ha)
    have hu := lookup_mem hn (hp.mem_iff.mpr ((perm_ordered cs').mem_iff.mp hb))
    rw [hv] at hu
    rw [Option.some.inj hu]
  simp only [record, evaluate, lower, h]

/-- "Every cell is read from the state before the step ... and no cell reads another."
The successful vector is exactly all the pre-state evaluations at this instant.
An actual failed name witnesses the value incident, with no vector kept. -/
theorem all_or_nothing (hi : s.ran i = false) (hw : enabled s i w = true) :
    let r := record s i (.compute w cs e)
    (∃ name v, (name, v) ∈ cs ∧ evV s.data i s.ran v = none ∧
      r.decision = .incident .value ∧ r.cells = .failed name) ∨
    (∃ vs, r.cells = .kept vs ∧ (r.decision = .done ∨ r.decision = .ended ∨
      r.decision = .incident .end_) ∧
      List.Forall₂ (fun c x => c.1 = x.1 ∧ evAt s.data r.instant s.ran c.2 = some x.2)
        (ordered cs) vs) := by
  let r := evaluate s i w cs
  let D := install s.data i r
  let step := lower (.compute w cs e)
  have bind : bindT D (D.inst i) s.ran = bindT s.data (s.data.inst i) s.ran := by
    apply bindT_congr D s.data _ _ rfl
    intro j hj
    have ne : j ≠ i := by rintro rfl; simp [hi] at hj
    simp [D, install, ne]
  have ev : evV D i s.ran = evV s.data i s.ran := by
    funext v
    simp only [evV, evAt, bind]
  have tail : dec1 z0 D i step s.ran = tail1 z0 D i step s.ran := by
    have hj : judgeM z0 D i s.ran = holds3 s.data i s.ran := by
      funext k
      simp only [judgeM_z0, holds3, bindR, bind]
    simp only [dec1, step, lower, hj]
    cases h : w.map (holds3 s.data i s.ran) with
    | none => rfl
    | some b =>
      have hb : b = some true := by simpa [enabled, h] using hw
      rw [hb]
  have bad : body z0 D i s.ran step.vals = none ↔
      ∃ c ∈ ordered cs, evV s.data i s.ran c.2 = none := by
    rw [(body_spec _ _ _ _).2, ev]
    simp only [step, lower, List.mem_map]
    grind
  let f := fun c : ℕ × Val => (c.1, evV s.data i s.ran c.2)
  cases h : ((ordered cs).map f).find? (fun c => c.2.isNone) with
  | some x =>
    obtain ⟨c, hc, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    subst x
    have fail : evV s.data i s.ran c.2 = none := by simpa [f] using List.find?_some h
    refine Or.inl ⟨c.1, c.2, (perm_ordered cs).mem_iff.mp hc, fail, ?_, ?_⟩
    · exact tail.trans ((tail1_value _ _ _ _).2 (bad.mpr ⟨c,hc,fail⟩))
    · change r = .failed c.1
      simp only [r, evaluate, hw, ite_true, f] at h ⊢
      rw [h]
  | none =>
    have good : ∀ c ∈ ordered cs, evV s.data i s.ran c.2 ≠ none := by
      intro c hc
      simpa [f] using List.find?_eq_none.mp h (f c) (List.mem_map_of_mem hc)
    let vs := ((ordered cs).map f).map fun c => (c.1, c.2.join)
    refine Or.inr ⟨vs, ?_, ?_, ?_⟩
    · change r = .kept vs
      simp only [r, evaluate, hw, ite_true, f, vs] at h ⊢
      rw [h]
    · have hb : body z0 D i s.ran step.vals ≠ none :=
        fun he => (bad.mp he).elim fun c hc => good c hc.1 hc.2
      obtain ⟨qs,hq⟩ := Option.ne_none_iff_exists'.mp hb
      have ha : answered D i step = none := by simp [answered, D, install, step, lower]
      change dec1 z0 D i step s.ran = _ ∨ dec1 z0 D i step s.ran = _ ∨ dec1 z0 D i step s.ran = _
      rw [tail, tail1, hq, ha]
      simp only
      split <;> simp
    · change List.Forall₂ (fun c x => c.1 = x.1 ∧ evV s.data i s.ran c.2 = some x.2) (ordered cs) vs
      unfold vs
      generalize ordered cs = l at good ⊢
      clear h bad
      induction l with
      | nil => exact .nil
      | cons c l ih =>
        refine .cons ⟨rfl, ?_⟩ (ih (fun x hx => good x (List.mem_cons_of_mem _ hx)))
        obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (good c (by simp))
        simp [f, hq]

/-- The reported name is the least among all cells whose evaluation failed. -/
theorem least_failure (n : ℕ) (h : evaluate s i w cs = .failed n) :
    ∀ c ∈ cs, evV s.data i s.ran c.2 = none → n ≤ c.1 := by
  intro c hc hf
  unfold evaluate at h
  split at h
  · simp only at h
    split at h
    · rename_i bad hb
      cases h
      have hp := sorted_ordered cs
      have hm := (perm_ordered cs).mem_iff.mpr hc
      generalize ordered cs = l at hb hp hm
      induction l with
      | nil => cases hm
      | cons x l ih =>
        simp only [List.map_cons, List.find?_cons] at hb
        split at hb
        · cases hb
          rcases List.mem_cons.1 hm with rfl | h'
          · exact le_rfl
          · exact (List.pairwise_cons.1 hp).1 c h'
        · rename_i hx
          rcases List.mem_cons.1 hm with rfl | h'
          · simp [hf] at hx
          · exact ih hb (List.pairwise_cons.1 hp).2 h'
    · cases h
  · cases h

/-- "A cell that is NULL is kept as NULL and is no failure."
On an enabled step, either some cell fails and is named, or looking up any
declared name yields precisely its evaluation, including a present NULL. -/
theorem cell_value (hi : s.ran i = false) (hw : enabled s i w = true)
    (hn : (cs.map Prod.fst).Nodup) (o : ℕ) (v : Val) (hv : (o, v) ∈ cs) :
    let r := record s i (.compute w cs e)
    (∃ name u, (name, u) ∈ cs ∧ evV s.data i s.ran u = none ∧
      r.decision = .incident .value ∧ r.cells = .failed name) ∨
    ∃ vs q, r.cells = .kept vs ∧ vs.lookup o = some q ∧ evV s.data i s.ran v = some q := by
  rcases all_or_nothing s i w cs e hi hw with h | ⟨vs, hvs, -, h⟩
  · exact .inl h
  right
  have mem := (perm_ordered cs).mem_iff.mpr hv
  have nd := ((perm_ordered cs).map Prod.fst).nodup_iff.mpr hn
  refine ⟨vs, ?_⟩
  change List.Forall₂ (fun c x => c.1 = x.1 ∧ evV s.data i s.ran c.2 = some x.2) (ordered cs) vs at h
  suffices ∃ q, vs.lookup o = some q ∧ evV s.data i s.ran v = some q by
    obtain ⟨q, he⟩ := this
    exact ⟨q, hvs, he⟩
  clear hvs
  generalize ordered cs = l at h nd mem
  induction h with
  | nil => simp at mem
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | hm
    · have ho : o = b.1 := hab.1
      exact ⟨b.2, by simp [List.lookup, ho], hab.2⟩
    · have ne : o ≠ b.1 := by
        rw [← hab.1]
        exact fun he => nd.1 (he ▸ List.mem_map_of_mem hm)
      obtain ⟨q, hq, he⟩ := ih nd.2 hm
      exact ⟨q, by simp [List.lookup, beq_eq_false_iff_ne.mpr ne, hq], he⟩

/-- "No cell reads another." Even a reference to an earlier name in this
same vector makes a flow term fail. Another failure may be reported first. -/
theorem no_sibling (hi : s.ran i = false) (hw : enabled s i w = true)
    (hn : (cs.map Prod.fst).Nodup) (o : ℕ) (v : Val) (hv : (o, v) ∈ cs)
    (k name : ℕ) (hf : flowE v.e = true) (hr : readsI k v.e = true)
    (hk : v.refs[k]? = some (.out i name)) :
    let r := record s i (.compute w cs e)
    r.decision = .incident .value ∧ ∃ bad, r.cells = .failed bad := by
  have fail : evV s.data i s.ran v = none := by
    apply evE_fails _ _ _ _ k _ v.e hf hr
    simp [Cond3.Env.get, Cond3.Env.getS, List.getElem?_map, hk, bindT, hi, Cond3.Slot.val]
  rcases cell_value s i w cs e hi hw hn o v hv with ⟨bad, _, -, -, hd, he⟩ | ⟨_, _, -, -, he⟩
  · exact ⟨hd, bad, he⟩
  · simp [fail] at he

private def earlier (a b : State) (i : ℕ) : Prop :=
  a.data.inp = b.data.inp ∧ ∀ j < i,
    a.ran j = b.ran j ∧ a.data.inst j = b.data.inst j ∧ a.data.ok j = b.data.ok j ∧
    a.data.out j = b.data.out j ∧ a.data.wo j = b.data.wo j

private abbrev afterRow (n : Node) := restore s n (record s i n)

private theorem index_eq (n : Node) : (record s i n).index = i := by cases n <;> rfl

private theorem advance (n : Node) :
    earlier s (afterRow s i n) i ∧
    (afterRow s i n).ran = (if (record s i n).decision = .done then upd s.ran i else s.ran) ∧
    (record s i n).decision = dec1 z0 (afterRow s i n).data i (lower n) s.ran := by
  refine ⟨?_, by simp only [afterRow, restore, index_eq], ?_⟩
  · constructor
    · cases n <;> rfl
    intro j hj
    have ne := hj.ne
    cases n <;> simp only [afterRow, restore, index_eq, withInst, install,
      Function.update_of_ne ne] <;> split <;> simp [upd, ne]
  · cases n <;> simp [afterRow, restore, record, install, withInst, lower]

private theorem preserves (ns : List Node) : earlier s (drive s i ns).last i := by
  induction ns generalizing s i with
  | nil => exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons n ns ih =>
    have h := (advance s i n).1
    simp only [drive]
    split
    · exact h
    · have t := ih (afterRow s i n) (i+1)
      refine ⟨h.1.trans t.1, fun j hj => ?_⟩
      obtain ⟨a,b,c,d,e⟩ := h.2 j hj
      obtain ⟨f,g,k,l,m⟩ := t.2 j (by omega)
      exact ⟨a.trans f, b.trans g, c.trans k, d.trans l, e.trans m⟩

private theorem project_from (ns : List Node) (fresh : ∀ j, i ≤ j → s.ran j = false) :
    (drive s i ns).rows.map Row.key =
    runFrom z0 (drive s i ns).last.data i (ns.map lower) s.ran := by
  induction ns generalizing s i with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨-, hr, hd⟩ := advance s i n
    have hi := index_eq s i n
    simp only [drive]
    split
    · rename_i stop
      simp only [List.map_cons, List.map_nil, Row.key, hi, runFrom, ← hd, stop, ite_true]
    · rename_i go
      have h := preserves (afterRow s i n) (i+1) ns
      have same := (step_reads_only _ _ i (lower n) s.ran h.1
        (fun j hj => (h.2 j (by
          rcases hj with hj | rfl
          · by_contra! hge
            rw [fresh j (by omega)] at hj
            contradiction
          · omega)).2.2.2)
        (h.2 i (by omega)).2.2.1 (h.2 i (by omega)).2.1).1
      have hf : ∀ j, i+1 ≤ j → (afterRow s i n).ran j = false := by
        intro j hj
        rw [hr]
        split <;> simp [upd, show j ≠ i by omega, fresh j (by omega)]
      have ht := ih _ _ hf
      rw [hr] at ht
      have eq := hd.trans same
      simp only [List.map_cons, Row.key, hi, runFrom, ← eq, go, ite_false]
      exact congrArg ((i, (record s i n).decision) :: ·) ht

/-- "A later step reads a kept cell" including NULL. -/
theorem reads_kept (vs : Values) (h : (record s i (.compute w cs e)).cells = .kept vs)
    (hd : (record s i (.compute w cs e)).decision = .done)
    (o : ℕ) (q : Option ℚ) (hv : vs.lookup o = some q)
    (j : ℕ) (clock : ℕ → ℚ) (rest : List Node) :
    let saved := record s i (.compute w cs e)
    let next := restore { s with data := withInst s.data clock } (.compute w cs e) saved
    let later := (drive next (i+1) rest).last
    later.data.inst i = s.data.inst i ∧
    evV later.data j later.ran (rv (.out i o)) = some q := by
  intro saved next later
  obtain ⟨hr, ht, -, ho, hw⟩ := (preserves next (i+1) rest).2 i (by omega)
  rw [← ht]
  have hi : saved.index = i := rfl
  have time : saved.instant = s.data.inst i := rfl
  change saved.cells = _ at h
  change saved.decision = _ at hd
  simp [evV, evAt, rv, Cond3.evE, Cond3.Env.get, Cond3.Env.getS, Cond3.Slot.val,
    bindT, later, ← hr, ← ho, ← hw]
  simp [next, restore, h, hi, time, hd, withInst, install, upd, output, hv, Cond3.Slot.val]

/-- "Of a step that was skipped it cannot be told (as for any step)." -/
theorem skipped_unreadable (n : Node) (hi : s.ran i = false)
    (h : (record s i n).decision = .skipped) (o j : ℕ) (rest : List Node) :
    let later := (drive (restore s n (record s i n)) (i+1) rest).last
    evV later.data j later.ran (rv (.out i o)) = none := by
  let next := restore s n (record s i n)
  have hr := ((preserves next (i+1) rest).2 i (by omega)).1
  have hf : (drive next (i+1) rest).last.ran i = false := by
    rw [← hr]
    simp [next, restore, h, hi]
  change evV (drive next (i+1) rest).last.data j (drive next (i+1) rest).last.ran (rv (.out i o)) = none
  simp [evV, evAt, rv, Cond3.evE, Cond3.Env.get, Cond3.Env.getS, Cond3.Slot.val, bindT, hf]

/-- "The laws that are there (order, nothing after an end or an incident, decided once)
hold with the new kind." Use decided_in_order, nothing_after_end,
nothing_after_incident and decision_binds_prefix on the right hand side. -/
theorem projects (D : Data) (ns : List Node) :
    let d := drive (initial D) 0 ns
    d.rows.map Row.key = run (ns.map lower) d.last.data := by
  exact project_from (initial D) 0 ns (fun _ _ => rfl)

def atClock (f : ℕ → ℚ) : State := { s with data := withInst s.data f }

private theorem same_record (n : Node) (f : ℕ → ℚ) (hf : f i = s.data.inst i) :
    record (atClock s f) i n = record s i n := by
  have judge : holds3 (withInst s.data f) i s.ran = holds3 s.data i s.ran := by
    funext k
    simp only [holds3, bindR, bindT_withInst, show (withInst s.data f).inst i = _ from hf]
  have en (g : Option Cnd) : enabled (atClock s f) i g = enabled s i g := by
    simp only [enabled, atClock, judge]
  cases n with
  | ordinary step =>
    simp only [record, en]
    simp only [atClock, dec1_inst z0 s.data f i step _ hf,
      body_inst z0 s.data f i _ _ hf, show (withInst s.data f).inst i = _ from hf]
  | compute g c fin =>
    have ev : evV (withInst s.data f) i s.ran = evV s.data i s.ran := by
      funext v
      simp only [evV, evAt, bindT_withInst, show (withInst s.data f).inst i = _ from hf]
    have calcEq : evaluate (atClock s f) i g c = evaluate s i g c := by
      simp only [evaluate, en]
      simp only [atClock, ev]
    have dec (r : Result) :
        dec1 z0 (install (withInst s.data f) i r) i (lower (.compute g c fin)) s.ran =
        dec1 z0 (install s.data i r) i (lower (.compute g c fin)) s.ran :=
      dec1_inst z0 (install s.data i r) f i _ _ hf
    simp only [record, calcEq]
    simp only [atClock, dec, show (withInst s.data f).inst i = _ from hf]

/-- "A drive that goes on gives the same cells, whatever its own instant is."
All stored rows, including failed names, skipped steps and decisions, form
a prefix when the later drive keeps their instants and uses any clock beyond. -/
theorem redrive (ns : List Node) (p : ℕ) (f : ℕ → ℚ)
    (h : ∀ j, i ≤ j → j < i + p → f j = s.data.inst j) :
    (drive s i (ns.take p)).rows <+: (drive (atClock s f) i ns).rows := by
  induction ns generalizing s i p with
  | nil => simp [drive]
  | cons n ns ih =>
    cases p with
    | zero => simp [drive]
    | succ p =>
      have hf := h i le_rfl (by omega)
      have same := same_record s i n f hf
      have next : restore (atClock s f) n (record s i n) = atClock (afterRow s i n) f := by
        have eq : Function.update f i (s.data.inst i) = f := by rw [← hf]; simp
        cases n <;> simp [atClock, afterRow, restore, record, install, withInst, eq]
      have t := ih (afterRow s i n) (i+1) p (by
        intro j hj hj'
        have he : (afterRow s i n).data.inst j = s.data.inst j := by
          cases n <;> simp [afterRow, restore, record, install, withInst, show j ≠ i by omega]
        rw [he]
        exact h j (by omega) (by omega))
      simp only [List.take_succ_cons, drive, same, next]
      split
      · exact List.prefix_refl _
      · obtain ⟨l, hl⟩ := t
        exact ⟨l, by rw [List.cons_append]; exact congrArg (_ :: ·) hl⟩

/-- A call's send and positive answer are the observations relevant to
settlement and compensation. Ignore send counts, times and payloads here.
A sent call with a call incident may still have an unknown outcome. -/
def asTry (r : Row) : FlowTry.Row :=
  let answered := r.decision == .done || r.decision == .ended || r.decision == .incident .end_
  { FlowTry.row0 with
    first := if r.sent then some 0 else none
    sends := if r.sent then 1 else 0
    out := if r.sent && answered then some (.ok 0) else none
    fin := if answered then some true else none }

def undo (d : FlowTry.CDef) (rows : List Row) :=
  FlowTry.plan FlowTry.cz d (FlowTry.recOf FlowTry.cz (rows.map fun r => (r.index, asTry r)))

/-- "It has no answer to settle and nothing to undo: the plan of an undoing is the same with and without it."
Compare histories with the other rows and their node ids fixed. Here `record`
sets `sent` to false for compute. The remaining conclusions hold for every
unsent row. The engine must store `sends = 0` for compute and build the undo
plan from sent rows only. -/
theorem no_effect (P : FlowTry.Pm) (world : FlowTry.TW) (d : FlowTry.CDef) (before rest : List Row) :
    let r := record s i (.compute w cs e)
    r.sent = false ∧ FlowSettle.settleOK FlowSettle.sz P world (asTry r) = false ∧
      undo d (before ++ r :: rest) = undo d (before ++ rest) := by
  intro r
  have h : r.sent = false := rfl
  refine ⟨h, by simp [FlowSettle.settleOK, FlowSettle.sz, asTry, h], ?_⟩
  let history := fun rows : List Row =>
    FlowTry.commitsOf (FlowTry.recOf FlowTry.cz (rows.map fun x => (x.index, asTry x)))
  suffices he : history (before ++ r :: rest) = history (before ++ rest) by
    exact congrArg (fun l : List ℕ => (l.filter (FlowTry.declares d)).reverse) he
  induction before with
  | nil => simp [history, FlowTry.commitsOf, FlowTry.recOf, FlowTry.commitR,
      FlowTry.cz, FlowTry.committedRow, asTry, h]
  | cons x xs ih =>
    simp only [history, List.cons_append, List.map_cons, FlowTry.recOf,
      FlowTry.commitsOf, List.filterMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]

abbrev Item := ℕ → Option ℚ

/-- Item fields occupy the input slots here. Each body position has its own
stored instant, even for two identical snapshot entries. -/
def itemDrive (env : ℕ → Data) (time : FlowEach.Pos → ℚ) (nodes : List Node)
    (base : ℕ) (item : Item) : Drive :=
  drive (initial { env base with inp := item, inst := fun k => time (base, k) }) 0 nodes

def incident (d : Drive) := outcome (d.rows.map Row.key) == .incident

/-- As in the engine, a saved body has no end. -/
def each (env : ℕ → Data) (time : FlowEach.Pos → ℚ) (nodes : List Node) (base : ℕ) :
    List Item → List Drive
  | [] => []
  | item :: tail =>
    let d := itemDrive env time nodes base item
    d :: (if incident d then [] else each env time nodes (base+1) tail)

/-- "In the body of an each it is a step of each item."
The whole mixed body is driven on exactly the snapshot entries up to and
including the first incident. Outputs and instants belong to that item. -/
theorem item_body (env : ℕ → Data) (time : FlowEach.Pos → ℚ) (nodes : List Node)
    (base : ℕ) (items : List Item) (j : ℕ) (d : Drive) :
    (each env time nodes base items)[j]? = some d ↔
    (∃ item, items[j]? = some item ∧ d = itemDrive env time nodes (base+j) item) ∧
    ∀ k < j, ∀ x, items[k]? = some x → incident (itemDrive env time nodes (base+k) x) = false := by
  induction items generalizing j base with
  | nil => simp [each]
  | cons item items ih =>
    cases j with
    | zero =>
      rw [each]
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero,
        Nat.not_lt_zero, false_implies, implies_true, and_true]
      constructor
      · intro h
        exact ⟨item, rfl, h.symm⟩
      · rintro ⟨_, rfl, h⟩
        exact h.symm
    | succ j =>
      simp only [each, List.getElem?_cons_succ]
      split
      · rename_i stop
        refine iff_of_false (by simp) ?_
        intro h
        have h0 := h.2 0 (by omega) item rfl
        simp [stop] at h0
      · rename_i go
        rw [ih]
        have eq (k : ℕ) : base + 1 + k = base + (k+1) := by omega
        simp only [eq]
        apply and_congr_right
        intro _
        constructor
        · intro h k hk x hx
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst x
            simpa using go
          | succ k => exact h k (by omega) x hx
        · intro h k hk x hx
          exact h (k+1) (by omega) x hx

/-! ## Witnesses and controls -/

private def sample := initial (datO 3 1 (some 99) 12)
private def fields : Cells := [(7, rv .now), (2, ⟨[], .null⟩), (4, rv (.input 0))]
private def computed := Node.compute none fields none
private def saved := record sample 1 computed
private def pay := Node.ordinary ⟨none, [rv (.out 1 7)], none, false, false⟩

-- Restart with another clock. Recomputing at that clock would change the cell.
example : saved.cells = .kept [(2, none), (4, some 3), (7, some 12)] ∧
    saved.decision = .done ∧
    (record (initial (datO 3 1 (some 99) 53)) 1 computed).cells ≠ saved.cells := by decide +kernel

example : let later := (drive (restore (initial (datO 3 1 (some 99) 53)) computed saved) 2 [pay]).last
    later.data.inst 1 = 12 ∧ evV later.data 3 later.ran (rv (.out 1 7)) = some (some 12) :=
  reads_kept sample 1 none fields none [(2, none), (4, some 3), (7, some 12)] (by decide +kernel) (by decide +kernel) 7 (some 12)
    (by decide +kernel) 3 (datO 3 1 (some 99) 53).inst [pay]

-- Read the NULL through a second compute. The supplied call answer would be 99.
example : let next := Node.compute none [(8, rv (.out 1 2))] none
    ((drive sample 1 [computed, next]).rows.map Row.cells) =
      [saved.cells, .kept [(8, none)]] := by decide +kernel

private def badCells : Cells :=
  [(1, rv .now), (3, rv (.out 1 1)), (5, ⟨[], .ar .div (.lit 5) (.lit 0)⟩)]

example : record sample 1 (.compute none badCells none) =
    record sample 1 (.compute none badCells.reverse none) :=
  order_independent sample 1 none badCells none _ (by decide +kernel) (List.reverse_perm _).symm

-- Sequential publication of the first cell would make the sibling readable.
-- Dropping just the sibling still leaves the division failure, with a new name.
example : let n := Node.compute none badCells none
    (record sample 1 n).cells = .failed 3 ∧
    (drive sample 1 [n, pay]).rows.map Row.key = [(1, .incident .value)] ∧
    (record sample 1 (.compute none (badCells.take 1 ++ badCells.drop 2) none)).cells = .failed 5 ∧
    evV (install sample.data 1 (.kept [(1, some 12)])) 1 (upd sample.ran 1) (rv (.out 1 1)) =
      some (some 12) := by decide +kernel

private def skipped := Node.compute (some (amtGt 20)) fields none
example : let reader := Node.compute none [(8, rv (.out 1 2))] none
    (drive sample 1 [skipped, reader, pay]).rows.map (fun r => (r.decision, r.cells)) =
      [(.skipped, .absent), (.incident .value, .failed 8)] := by decide +kernel

-- The end sees the computed value, even with a refusing external answer.
example : let s := initial { sample.data with ok := fun _ => false }
    let n := Node.compute none fields (some ⟨[.out 1 7], .cmp .eq (.inp 0) (.lit 12)⟩)
    (drive s 1 [n, pay]).rows.map Row.key = [(1, .ended)] := by decide +kernel

-- A sent and answered call, then a completed compute. Treating all done rows
-- as committed would add node 1 to a nonempty plan.
example : let call := record sample 0 (.ordinary ⟨none, [], none, false, false⟩)
    let rows := [call, saved]
    let g : FlowTry.CEng := { fromDone := true }
    undo FlowTry.dShop rows = [0] ∧
    FlowTry.plan g FlowTry.dShop (FlowTry.recOf g (rows.map fun r => (r.index, asTry r))) = [1, 0] := by
  decide +kernel

example : let items : List Item := [fun _ => some 3, fun _ => some 7]
    let nodes := [computed, .compute none [(1, rv (.out 0 4))] none]
    let ds := each (fun _ => sample.data) (fun p => if p.1 = 0 then 12 else 19) nodes 0 items
    ds.map (fun d => d.rows.map Row.cells) =
      [[.kept [(2, none), (4, some 3), (7, some 12)], .kept [(1, some 3)]],
       [.kept [(2, none), (4, some 7), (7, some 19)], .kept [(1, some 7)]]] := by decide +kernel

example : (record sample 1 (.compute none badCells none)).decision = .incident .value :=
  (no_sibling sample 1 none badCells none rfl rfl (by decide +kernel) 3 (rv (.out 1 1))
    (by simp [badCells]) 0 1 rfl rfl rfl).1

example : let nodes := [computed, pay]
    (drive sample 1 (nodes.take 1)).rows <+:
      (drive (atClock sample (fun j => if j = 1 then 12 else 53)) 1 nodes).rows :=
  redrive sample 1 _ 1 _ (by
    intro j hj h
    have : j = 1 := by omega
    subst j
    rfl)

example : let env := fun _ : ℕ => sample.data
    let items : List Item := [fun _ => some 2, fun _ => some 0, fun _ => some 7]
    let n := Node.compute none [(0, ⟨[.input 0], .ar .div (.lit 10) (.inp 0)⟩)] none
    (each env (fun _ => 0) [n] 0 items).map (fun d => d.rows.map Row.cells) =
      [[.kept [(0, some 5)]], [.failed 0]] := by decide +kernel

-- Removing name uniqueness permits different values under the first lookup.
example : let dup : Cells := [(1, rv .now), (1, rv (.input 0))]
    evaluate sample 1 none dup ≠ evaluate sample 1 none dup.reverse := by decide +kernel

-- A pending send would allow settlement. A compute never sends, even on failure.
example : let unknown := (record sample 1 (.compute none badCells none))
    let sent := { unknown with sent := true }
    let world := { FlowTry.tw0 with now := 100, row := asTry sent }
    FlowSettle.settleOK FlowSettle.sz FlowTry.P0 world (asTry sent) = true ∧
    FlowSettle.settleOK FlowSettle.sz FlowTry.P0 { world with row := asTry unknown } (asTry unknown) =
      false := by decide +kernel

end Z0laws.FlowCompute

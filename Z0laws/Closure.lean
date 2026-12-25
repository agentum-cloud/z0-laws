import Mathlib.Tactic
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The maintained closure of a hierarchy, and the fold kept over it

A hierarchy is a parent column `par : V → Option V`. Its ancestors are the recursive relation (Datalog)

    anc(x, y) :- parent(x, y).        anc(x, z) :- parent(x, y), anc(y, z).

which is `C par`, the transitive closure of the parent relation `R par`. The store keeps that relation as a table, the
closure, and changes it in the write that gives a record `c` a new parent `q`, with two statements:

1. cut: delete every pair `(x, y)` with `x` at or under `c` and `y` a (strict) ancestor of `c`;
2. paste: insert every pair `(x, y)` with `x` at or under `c` and `y` the new parent or above it.

`maintain_iff` is the theorem that these two statements, applied to the closure of the old parents, give the closure
of the new ones, if the old hierarchy has no cycle and the new parent does not lie at or under `c` (the cycle guard
of `acyclic_withEdge_iff` below, which the store holds by the key and the check of the closure table). So the
closure is never recomputed, and it equals the recursive definition after every step.

A fold over the hierarchy sums the rows of a unit and of every unit under it (the fibres overlap). `hfold_move` is
the delta of a move: the fold of the moved unit leaves the ancestors it leaves and joins those it joins, and no other
fold changes. The deltas of a row (insert, erase) are `HFold.hfold_insert` and `Unify.mfold_erase`, and a maximum
has no inverse (`Unify.max_not_invertible`), so only a sum is kept; those three and `HFold` are in the modules removed
from this repository, at the git tag `z0laws-pre-tidy`.

Negative controls: `no_cut_stale` (a move without the cut keeps a pair that no longer holds), `cycle_move_wrong`
(the paste under a record inside the moved subtree gives a pair the new hierarchy lacks) and `fold_unmoved` (a move
that does not move the fold leaves a unit above with the sum of rows no longer under it).
-/

namespace Z0Laws.Closure

open Relation Function

variable {V : Type*} [DecidableEq V]

/-- `y` is the parent of `x`. -/
def R (par : V → Option V) (x y : V) : Prop := par x = some y

/-- The closure: `y` lies strictly above `x`. This is the recursive definition. -/
def C (par : V → Option V) : V → V → Prop := TransGen (R par)

/-- No record lies above itself. -/
def Acyc (par : V → Option V) : Prop := ∀ x, ¬ C par x x

/-- `x` is `c` or lies under it. -/
def Under (par : V → Option V) (c x : V) : Prop := x = c ∨ C par x c

/-- `y` is the new parent `q` or lies above it. -/
def Up (par : V → Option V) (q : Option V) (y : V) : Prop := ∃ p, q = some p ∧ (y = p ∨ C par p y)

/-- The pairs after giving `c` the parent `q`: the old pairs but those of the cut, and the pasted ones. -/
def maintain (par : V → Option V) (c : V) (q : Option V) (x y : V) : Prop :=
  (C par x y ∧ ¬ (Under par c x ∧ C par c y)) ∨ (Under par c x ∧ Up par q y)

variable {par : V → Option V}

omit [DecidableEq V] in
theorem R_functional {x y z : V} (h₁ : R par x y) (h₂ : R par x z) : y = z := by
  unfold R at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

omit [DecidableEq V] in
/-- The first step of a path. -/
theorem C_head {x z : V} : C par x z ↔ R par x z ∨ ∃ b, R par x b ∧ C par b z := by
  unfold C
  constructor
  · intro h
    obtain ⟨b, hb, hbz⟩ := TransGen.head'_iff.mp h
    rcases reflTransGen_iff_eq_or_transGen.mp hbz with rfl | hbz'
    · exact Or.inl hb
    · exact Or.inr ⟨b, hb, hbz'⟩
  · rintro (h | ⟨b, hb, hbz⟩)
    · exact TransGen.single h
    · exact TransGen.head hb hbz

omit [DecidableEq V] in
/-- The ancestors of a record are ordered: two of them are equal or one lies above the other. -/
theorem chain_linear {x y z : V} (hy : C par x y) (hz : C par x z) :
    y = z ∨ C par y z ∨ C par z y := by
  induction hy using TransGen.head_induction_on generalizing z with
  | single h =>
    rcases C_head.mp hz with h' | ⟨b, hb, hbz⟩
    · exact Or.inl (R_functional h h')
    · exact Or.inr (Or.inl (R_functional h hb ▸ hbz))
  | head h hby ih =>
    rcases C_head.mp hz with h' | ⟨b', hb, hbz⟩
    · have := R_functional h h'
      subst this
      exact Or.inr (Or.inr hby)
    · have := R_functional h hb
      subst this
      exact ih hbz


section Move

variable (c : V) (q : Option V)

theorem R_update_ne {x : V} (hx : x ≠ c) (b : V) : R (update par c q) x b ↔ R par x b := by
  simp [R, hx]

theorem R_update_eq (b : V) : R (update par c q) c b ↔ q = some b := by
  simp [R]

omit [DecidableEq V] in
theorem not_under_step {x b : V} (hx : ¬ Under par c x) (h : R par x b) : ¬ Under par c b := by
  rintro (rfl | hb)
  · exact hx (Or.inr (TransGen.single h))
  · exact hx (Or.inr (TransGen.head h hb))

/-- A record that is not at or under `c` has the same ancestors after the move. -/
theorem unmoved {x : V} (hx : ¬ Under par c x) (y : V) :
    C (update par c q) x y ↔ C par x y := by
  constructor
  · intro h
    induction h using TransGen.head_induction_on with
    | single h =>
      exact TransGen.single ((R_update_ne c q (fun e => hx (Or.inl e)) _).mp h)
    | head h _ ih =>
      have h' := (R_update_ne c q (fun e => hx (Or.inl e)) _).mp h
      exact TransGen.head h' (ih (not_under_step c hx h'))
  · intro h
    induction h using TransGen.head_induction_on with
    | single h =>
      exact TransGen.single ((R_update_ne c q (fun e => hx (Or.inl e)) _).mpr h)
    | head h _ ih =>
      exact TransGen.head ((R_update_ne c q (fun e => hx (Or.inl e)) _).mpr h) (ih (not_under_step c hx h))

/-- The moved record itself has the new parent and its ancestors. -/
theorem moved_root (hq : ∀ p, q = some p → ¬ Under par c p) (y : V) :
    C (update par c q) c y ↔ Up par q y := by
  rw [C_head (par := update par c q)]
  constructor
  · rintro (h | ⟨b, hb, hby⟩)
    · rw [R_update_eq] at h
      exact ⟨y, h, Or.inl rfl⟩
    · rw [R_update_eq] at hb
      exact ⟨b, hb, Or.inr ((unmoved c q (hq b hb) y).mp hby)⟩
  · rintro ⟨p, hp, rfl | hpy⟩
    · exact Or.inl ((R_update_eq c q _).mpr hp)
    · exact Or.inr ⟨p, (R_update_eq c q _).mpr hp, (unmoved c q (hq p hp) y).mpr hpy⟩

omit [DecidableEq V] in
theorem C_trans {x y z : V} (h₁ : C par x y) (h₂ : C par y z) : C par x z := TransGen.trans h₁ h₂

/-- A record under the moved one has the ancestors it had up to it, and then the new parent and its ancestors. -/
theorem moved_below (hA : Acyc par) (hq : ∀ p, q = some p → ¬ Under par c p) {x : V}
    (hxc : C par x c) (y : V) :
    C (update par c q) x y ↔ (C par x y ∧ Under par c y) ∨ Up par q y := by
  induction hxc using TransGen.head_induction_on with
  | @single a h =>
    have hac : a ≠ c := by
      rintro rfl
      exact hA _ (TransGen.single h)
    have step : ∀ b, R (update par c q) a b ↔ b = c := fun b =>
      (R_update_ne c q hac b).trans
        ⟨fun hb => (R_functional h hb).symm, fun e => by rw [e]; exact h⟩
    have up : ∀ y, C par a y ↔ y = c ∨ C par c y := fun y => by
      rw [C_head]
      constructor
      · rintro (h' | ⟨b, hb, hby⟩)
        · exact Or.inl (R_functional h h').symm
        · exact Or.inr ((R_functional h hb) ▸ hby)
      · rintro (rfl | hcy)
        · exact Or.inl h
        · exact Or.inr ⟨c, h, hcy⟩
    rw [C_head (par := update par c q)]
    constructor
    · rintro (h' | ⟨b, hb, hby⟩)
      · have := (step y).mp h'
        rw [this]
        exact Or.inl ⟨(up c).mpr (Or.inl rfl), Or.inl rfl⟩
      · rw [step] at hb
        rw [hb] at hby
        exact Or.inr ((moved_root c q hq y).mp hby)
    · rintro (⟨hxy, hy⟩ | hup)
      · rcases (up y).mp hxy with rfl | hcy
        · exact Or.inl ((step _).mpr rfl)
        · rcases hy with rfl | hyc
          · exact (hA _ hcy).elim
          · exact (hA _ (C_trans hcy hyc)).elim
      · exact Or.inr ⟨c, (step c).mpr rfl, (moved_root c q hq y).mpr hup⟩
  | @head a b h hbc ih =>
    have hac : a ≠ c := by
      rintro rfl
      exact hA _ (TransGen.head h hbc)
    have step : ∀ b', R (update par c q) a b' ↔ b' = b := fun b' =>
      (R_update_ne c q hac b').trans
        ⟨fun hb => (R_functional h hb).symm, fun e => by rw [e]; exact h⟩
    have up : ∀ y, C par a y ↔ y = b ∨ C par b y := fun y => by
      rw [C_head]
      constructor
      · rintro (h' | ⟨b', hb, hby⟩)
        · exact Or.inl (R_functional h h').symm
        · exact Or.inr ((R_functional h hb) ▸ hby)
      · rintro (rfl | hby)
        · exact Or.inl h
        · exact Or.inr ⟨b, h, hby⟩
    have hbu : Under par c b := Or.inr hbc
    rw [C_head (par := update par c q)]
    constructor
    · rintro (h' | ⟨b', hb, hby⟩)
      · have := (step y).mp h'
        rw [this]
        exact Or.inl ⟨(up b).mpr (Or.inl rfl), hbu⟩
      · rw [step] at hb
        rw [hb] at hby
        rcases ih.mp hby with ⟨hby', hy⟩ | hup
        · exact Or.inl ⟨(up y).mpr (Or.inr hby'), hy⟩
        · exact Or.inr hup
    · rintro (⟨hxy, hy⟩ | hup)
      · rcases (up y).mp hxy with rfl | hby
        · exact Or.inl ((step _).mpr rfl)
        · exact Or.inr ⟨b, (step b).mpr rfl, ih.mpr (Or.inl ⟨hby, hy⟩)⟩
      · exact Or.inr ⟨b, (step b).mpr rfl, ih.mpr (Or.inr hup)⟩

/-- **The closure is maintained.** Cutting the pairs of the moved subtree with the ancestors it leaves and pasting it
under the new parent and its ancestors gives the closure of the new parents, which is the recursive definition. -/
theorem maintain_iff (hA : Acyc par) (hq : ∀ p, q = some p → ¬ Under par c p) (x y : V) :
    maintain par c q x y ↔ C (update par c q) x y := by
  by_cases hx : Under par c x
  · rcases hx with rfl | hxc
    · rw [moved_root x q hq y]
      unfold maintain
      constructor
      · rintro (⟨h, hn⟩ | ⟨_, hup⟩)
        · exact (hn ⟨Or.inl rfl, h⟩).elim
        · exact hup
      · exact fun hup => Or.inr ⟨Or.inl rfl, hup⟩
    · rw [moved_below c q hA hq hxc y]
      unfold maintain
      constructor
      · rintro (⟨hxy, hn⟩ | ⟨_, hup⟩)
        · refine Or.inl ⟨hxy, ?_⟩
          rcases chain_linear hxy hxc with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hn ⟨Or.inr hxc, h⟩).elim
        · exact Or.inr hup
      · rintro (⟨hxy, hy⟩ | hup)
        · refine Or.inl ⟨hxy, fun ⟨_, hcy⟩ => ?_⟩
          rcases hy with rfl | hyc
          · exact hA _ hcy
          · exact hA _ (C_trans hyc hcy)
        · exact Or.inr ⟨Or.inr hxc, hup⟩
  · rw [unmoved c q hx y]
    unfold maintain
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact (hx h).elim
    · exact fun h => Or.inl ⟨h, fun ⟨h, _⟩ => hx h⟩

end Move

section Fold

open scoped Classical

variable {D : Type*} (c : V) (q : Option V)

/-- The fold of the unit `a`: the sum of `amount` over the rows whose unit is `a` or lies under it, so a row is in the
fold of every ancestor of its unit and the folds overlap. -/
noncomputable def hfold (par : V → Option V) (unit : D → V) (amount : D → ℕ) (W : Finset D) (a : V) : ℕ :=
  ∑ d ∈ W.filter (fun d => unit d = a ∨ C par (unit d) a), amount d

omit [DecidableEq V] in
theorem not_up_of_under (hq : ∀ p, q = some p → ¬ Under par c p) {a : V}
    (ha : Under par c a) : ¬ Up par q a := by
  rintro ⟨p, hp, h⟩
  refine hq p hp ?_
  rcases ha with rfl | hac
  · rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  · rcases h with rfl | h
    · exact Or.inr hac
    · exact Or.inr (C_trans h hac)

omit [DecidableEq V] in
theorem not_up_parent_of_under (hA : Acyc par) {a : V} (ha : Under par c a) : ¬ Up par (par c) a := by
  rintro ⟨p, hp, h⟩
  have hcp : C par c p := TransGen.single hp
  rcases ha with rfl | hac
  · rcases h with rfl | h
    · exact hA _ hcp
    · exact hA _ (C_trans hcp h)
  · rcases h with rfl | h
    · exact hA _ (C_trans hcp hac)
    · exact hA _ (C_trans hcp (C_trans h hac))

omit [DecidableEq V] in
/-- Above the moved record, a record under it has the ancestors the moved one has. -/
theorem under_above {u a : V} (hu : Under par c u) (ha : ¬ Under par c a) :
    C par u a ↔ Up par (par c) a := by
  have hc : C par c a ↔ Up par (par c) a := by
    rw [C_head]
    constructor
    · rintro (h | ⟨b, hb, hba⟩)
      · exact ⟨a, h, Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr hba⟩
    · rintro ⟨p, hp, rfl | hpa⟩
      · exact Or.inl hp
      · exact Or.inr ⟨p, hp, hpa⟩
  rw [← hc]
  rcases hu with rfl | huc
  · exact Iff.rfl
  · constructor
    · intro h
      rcases chain_linear h huc with e | h' | h'
      · exact absurd (Or.inl e) ha
      · exact absurd (Or.inr h') ha
      · exact h'
    · exact fun h => C_trans huc h

/-- Under the moved record, the ancestors after the move are those below the moved one and the new chain. -/
theorem moved_under (hA : Acyc par) (hq : ∀ p, q = some p → ¬ Under par c p) {u : V}
    (hu : Under par c u) (a : V) :
    C (update par c q) u a ↔ (C par u a ∧ Under par c a) ∨ Up par q a := by
  rcases hu with e | huc
  · rw [e, moved_root c q hq a]
    constructor
    · exact Or.inr
    · rintro (⟨h, ha⟩ | h)
      · rcases ha with e' | hac
        · rw [e'] at h
          exact (hA _ h).elim
        · exact (hA _ (C_trans h hac)).elim
      · exact h
  · exact moved_below c q hA hq huc a

/-- **A fold follows a move.** Giving the record `c` the parent `q` leaves the fold of every unit under `c` as it
was, takes the fold of `c` from the ancestors it leaves and gives it to those it joins, and changes no other: this
is what the trigger of a move does, never recomputing a fold. -/
theorem hfold_move (hA : Acyc par) (hq : ∀ p, q = some p → ¬ Under par c p) (unit : D → V)
    (amount : D → ℕ) (W : Finset D) (a : V) :
    hfold (update par c q) unit amount W a +
        (if Up par (par c) a then hfold par unit amount W c else 0) =
      hfold par unit amount W a + (if Up par q a then hfold par unit amount W c else 0) := by
  have hc : hfold par unit amount W c = ∑ d ∈ W, if Under par c (unit d) then amount d else 0 := by
    unfold hfold
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun d _ => if_congr Iff.rfl rfl rfl)
  have point : ∀ d ∈ W,
      (if unit d = a ∨ C (update par c q) (unit d) a then amount d else 0) +
          (if Up par (par c) a then (if Under par c (unit d) then amount d else 0) else 0) =
        (if unit d = a ∨ C par (unit d) a then amount d else 0) +
          (if Up par q a then (if Under par c (unit d) then amount d else 0) else 0) := by
    intro d _
    by_cases hu : Under par c (unit d)
    · by_cases ha : Under par c a
      · have h1 := not_up_of_under c q hq ha
        have h2 := not_up_parent_of_under c hA ha
        have key : (unit d = a ∨ C (update par c q) (unit d) a) ↔ (unit d = a ∨ C par (unit d) a) := by
          rw [moved_under c q hA hq hu a]
          constructor
          · rintro (h | ⟨h, _⟩ | h)
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h h1
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h, ha⟩)
        simp [key, h1, h2]
      · have key : (unit d = a ∨ C (update par c q) (unit d) a) ↔ Up par q a := by
          rw [moved_under c q hA hq hu a]
          constructor
          · rintro (h | ⟨_, h⟩ | h)
            · exact (ha (h ▸ hu)).elim
            · exact absurd h ha
            · exact h
          · exact fun h => Or.inr (Or.inr h)
        have key2 : (unit d = a ∨ C par (unit d) a) ↔ Up par (par c) a := by
          rw [← under_above c hu ha]
          exact ⟨fun h => h.resolve_left (fun e => ha (e ▸ hu)), Or.inr⟩
        simp [key, key2, hu, add_comm]
    · have key : C (update par c q) (unit d) a ↔ C par (unit d) a := unmoved c q hu a
      simp [key, hu]
  have hsum := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [hc]
  unfold hfold
  rw [Finset.sum_filter, Finset.sum_filter]
  simpa [Finset.sum_ite_irrel] using hsum

end Fold

omit [DecidableEq V] in
/-- A rank that falls from a record to its parent shows there is no cycle. -/
theorem acyc_of_rank (f : V → ℕ) (h : ∀ x y, R par x y → f y < f x) : Acyc par := by
  have : ∀ x y, C par x y → f y < f x := fun x y hxy => by
    induction hxy with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact lt_trans (h _ _ h') ih
  exact fun x hx => lt_irrefl _ (this x x hx)

section Controls

/-- The paste without the cut: stale pairs stay. -/
def noCut (par : V → Option V) (c : V) (q : Option V) (x y : V) : Prop :=
  C par x y ∨ (Under par c x ∧ Up par q y)

/-- Negative control: without the cut, a record moved to the root keeps its old ancestor. -/
theorem no_cut_stale :
    ∃ (par : Fin 2 → Option (Fin 2)) (c : Fin 2) (q : Option (Fin 2)) (y : Fin 2),
      Acyc par ∧ (∀ p, q = some p → ¬ Under par c p) ∧
        noCut par c q c y ∧ ¬ C (update par c q) c y := by
  refine ⟨fun x => if x = 1 then some 0 else none, 1, none, 0, ?_, ?_, ?_, ?_⟩
  · exact acyc_of_rank (fun x => x.val) (by
      intro x y h
      unfold R at h
      revert h
      revert x y
      decide)
  · simp
  · exact Or.inl (TransGen.single (by simp [R]))
  · intro h
    rcases C_head.mp h with h | ⟨b, hb, _⟩
    · simp [R] at h
    · simp [R] at hb

/-- `a ← c ← d`: record 1 is under 0, and 2 under 1. -/
def exPar : Fin 3 → Option (Fin 3) := fun x => if x = 1 then some 0 else if x = 2 then some 1 else none

theorem exPar_acyc : Acyc exPar := by
  refine acyc_of_rank (fun x => x.val) ?_
  intro x y h
  unfold R at h
  revert h
  revert x y
  decide

/-- Negative control for the fold: a move that is not followed by the fold leaves the unit above the moved one
with the sum of rows that are no longer under it. `a ← c ← d`, one row in `d`, `c` moved to the root. -/
theorem fold_unmoved :
    hfold (update exPar 1 none) (fun _ : Unit => (2 : Fin 3)) (fun _ => 1) Finset.univ 0 ≠
      hfold exPar (fun _ : Unit => (2 : Fin 3)) (fun _ => 1) Finset.univ 0 := by
  have h1 : C exPar 2 0 :=
    TransGen.trans (TransGen.single (by simp [R, exPar] : R exPar 2 1))
      (TransGen.single (by simp [R, exPar] : R exPar 1 0))
  have h2 : ¬ C (update exPar 1 none) 2 0 := by
    have step : ∀ x y : Fin 3, R (update exPar 1 none) x y → x = 2 ∧ y = 1 := by
      intro x y
      unfold R
      revert x y
      decide
    have closed : ∀ x z, C (update exPar 1 none) x z → x = 2 → z = 1 := by
      intro x z h
      induction h with
      | single h' => exact fun hx => (step _ _ h').2
      | tail _ h' ih =>
        intro hx
        have h1' := ih hx
        exact absurd (step _ _ h').1 (by rw [h1']; decide)
    exact fun h => absurd (closed 2 0 h rfl) (by decide)
  simp [hfold, h1, h2]

/-- Negative control: a move under a record of the moved subtree gives a pair the new hierarchy lacks (the
cycle guard is needed). Moving `c = 1` under `d = 2` keeps `(c, a)` by the paste, which the new parents do not
give: `c` and `d` are each other's parent. -/
theorem cycle_move_wrong :
    ∃ (par : Fin 3 → Option (Fin 3)) (c : Fin 3) (q : Option (Fin 3)) (y : Fin 3),
      Acyc par ∧ ¬ (∀ p, q = some p → ¬ Under par c p) ∧
        maintain par c q c y ∧ ¬ C (update par c q) c y := by
  refine ⟨exPar, 1, some 2, 0, exPar_acyc, ?_, ?_, ?_⟩
  · intro h
    exact h 2 rfl (Or.inr (TransGen.single (by simp [R, exPar])))
  · refine Or.inr ⟨Or.inl rfl, 2, rfl, Or.inr ?_⟩
    exact TransGen.trans (TransGen.single (by simp [R, exPar] : R exPar 2 1))
      (TransGen.single (by simp [R, exPar] : R exPar 1 0))
  · intro h
    have step : ∀ x y : Fin 3, R (update exPar 1 (some 2)) x y → (x = 1 ∨ x = 2) → (y = 1 ∨ y = 2) := by
      intro x y
      unfold R
      revert x y
      decide
    have closed : ∀ x z, C (update exPar 1 (some 2)) x z → (x = 1 ∨ x = 2) → (z = 1 ∨ z = 2) := by
      intro x z hxz
      induction hxz with
      | single h' => exact fun hx => step _ _ h' hx
      | tail _ h' ih => exact fun hx => step _ _ h' (ih hx)
    have := closed 1 0 h (Or.inl rfl)
    omega

end Controls

section Acyclic

variable {W : Type*} (E : W → W → Prop)

/-- The relation with one more edge `c → p`. -/
def withEdge (c p : W) (x y : W) : Prop := E x y ∨ (x = c ∧ y = p)

variable {E}

theorem transGen_withEdge {c p x y : W} (h : TransGen (withEdge E c p) x y) :
    TransGen E x y ∨ (ReflTransGen E x c ∧ ReflTransGen E p y) := by
  induction h with
  | single h =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact Or.inl (TransGen.single h)
    · exact Or.inr ⟨ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ h ih =>
    rcases h with h | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inl (ih.tail h)
      · exact Or.inr ⟨h1, h2.tail h⟩
    · rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inr ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
      · exact Or.inr ⟨h1, ReflTransGen.refl⟩

/-- The whole cycle guard of a hierarchy write: setting the parent of `c` to `p` keeps the tree acyclic iff
`p` does not reach `c` through parent links. One reachability query, no scan of the table. -/
theorem acyclic_withEdge_iff (h : ∀ x, ¬ TransGen E x x) (c p : W) :
    (∀ x, ¬ TransGen (withEdge E c p) x x) ↔ ¬ ReflTransGen E p c := by
  constructor
  · intro hall hpc
    refine hall c ?_
    exact TransGen.head' (Or.inr ⟨rfl, rfl⟩) (ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hpc)
  · intro hn x hx
    rcases transGen_withEdge hx with hx' | ⟨h1, h2⟩
    · exact h x hx'
    · exact hn (h2.trans h1)

end Acyclic

end Z0Laws.Closure

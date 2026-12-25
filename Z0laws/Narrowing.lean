import Mathlib.Tactic

/-!
# Settings that narrow

A setting marked `narrows` is resolved from the nearest container above the subject that sets it, else the
default. Values are ordered, `v ≤ w` meaning `v` is at least as tight as `w` (a smaller limit, a stricter flag).
A path is the chain of containers above a subject, nearest first; a tree is the family of its paths, so a law
for every path is a law for the tree.

1. `narrowing`: if every explicit value is within the value resolved above its container (`Valid`), then
   along any chain the resolved value only tightens: `resolve l ≤ resolve (l.drop k)`, down to the default.
2. `write_preserves`: the write rule that keeps `Valid`: the new value is within what the container inherits,
   AND every explicit value below the container is within the new value. The first alone is not enough.
3. `resolve_eq_meet`: under `Valid` the nearest value is the meet of all values above (`effMeet`), and
   `effMeet_narrows` holds with no write check at all; resolving by meet makes narrowing structural.
4. Negative controls: `loosen_without_check` (a department loosens its tenant's value) and
   `parent_tightens_later` (the child-side check alone lets a later tightening of the parent leave the child
   looser than the parent).
-/

namespace Z0Laws.Narrowing

variable {N α : Type*}

section
variable [Preorder α]

/-- The value a subject sees: the nearest explicit value on the chain, else the default `d`. -/
def resolve (set : N → Option α) (d : α) : List N → α
  | [] => d
  | x :: rest => (set x).getD (resolve set d rest)

/-- Every explicit value is within what its container inherits. -/
def Valid (set : N → Option α) (d : α) : List N → Prop
  | [] => True
  | x :: rest => (∀ v, set x = some v → v ≤ resolve set d rest) ∧ Valid set d rest

theorem narrowing_step {set : N → Option α} {d : α} {x : N} {rest : List N}
    (h : Valid set d (x :: rest)) : resolve set d (x :: rest) ≤ resolve set d rest := by
  simp only [resolve]
  cases hx : set x with
  | none => exact le_rfl
  | some v => exact h.1 v hx

/-- Down the chain a resolved value only tightens, and ends within the default. -/
theorem narrowing {set : N → Option α} {d : α} :
    ∀ {l : List N}, Valid set d l → ∀ k, resolve set d l ≤ resolve set d (l.drop k) := by
  intro l
  induction l with
  | nil => intro _ k; simp [resolve]
  | cons x rest ih =>
    intro h k
    cases k with
    | zero => exact le_rfl
    | succ k => exact (narrowing_step h).trans (ih h.2 k)

end

section
variable [Preorder α] [DecidableEq N]

theorem resolve_update_notMem {set : N → Option α} {d : α} {c : N} {o : Option α} :
    ∀ {l : List N}, c ∉ l → resolve (Function.update set c o) d l = resolve set d l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    simp only [resolve, Function.update_of_ne hx, ih (fun m => h (List.mem_cons_of_mem _ m))]

theorem valid_update_notMem {set : N → Option α} {d : α} {c : N} {o : Option α} :
    ∀ {l : List N}, c ∉ l → Valid set d l → Valid (Function.update set c o) d l := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons x rest ih =>
    intro h hv
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hr : c ∉ rest := fun m => h (List.mem_cons_of_mem _ m)
    refine ⟨fun v hv' => ?_, ih hr hv.2⟩
    rw [Function.update_of_ne hx] at hv'
    rw [resolve_update_notMem hr]
    exact hv.1 v hv'

/-- Below the container, the new resolved value is the written one if nobody sets in between, else unchanged. -/
theorem resolve_below {set : N → Option α} {d : α} {c : N} {v : α} {above : List N} (_hc : c ∉ above) :
    ∀ {pre : List N}, (∀ x ∈ pre, x ≠ c) →
      resolve (Function.update set c (some v)) d (pre ++ c :: above) =
        if ∀ x ∈ pre, set x = none then v else resolve set d (pre ++ c :: above) := by
  intro pre
  induction pre with
  | nil => intro _; simp [resolve]
  | cons x pre ih =>
    intro h
    have hx : x ≠ c := h x List.mem_cons_self
    have ih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hsx : set x with
    | none =>
      simp only [List.cons_append, resolve, Function.update_of_ne hx, hsx, Option.getD_none] at ih ⊢
      rw [ih]
      simp [hsx]
    | some w => simp [resolve, Function.update_of_ne hx, hsx]

/-- The write rule that keeps `Valid`: the new value `v` for `c` is within what `c` inherits, and every explicit
value below `c` (`pre`) is within `v`. -/
theorem write_preserves {set : N → Option α} {d : α} {c : N} {v : α} {pre above : List N}
    (hc : c ∉ above) (hpre : ∀ x ∈ pre, x ≠ c) (hv : Valid set d (pre ++ c :: above))
    (hcheck : v ≤ resolve set d above) (hdesc : ∀ x ∈ pre, ∀ w, set x = some w → w ≤ v) :
    Valid (Function.update set c (some v)) d (pre ++ c :: above) := by
  induction pre with
  | nil =>
    refine ⟨fun w hw => ?_, valid_update_notMem hc hv.2⟩
    simp only [Function.update_self, Option.some.injEq] at hw
    subst hw
    rwa [resolve_update_notMem hc]
  | cons x pre ih =>
    have hxc : x ≠ c := hpre x List.mem_cons_self
    have hpre' : ∀ y ∈ pre, y ≠ c := fun y hy => hpre y (List.mem_cons_of_mem _ hy)
    refine ⟨fun w hw => ?_, ih hpre' hv.2 (fun y hy => hdesc y (List.mem_cons_of_mem _ hy))⟩
    rw [Function.update_of_ne hxc] at hw
    show w ≤ resolve _ d (pre ++ c :: above)
    rw [resolve_below hc hpre']
    split_ifs
    · exact hdesc x List.mem_cons_self w hw
    · exact hv.1 w hw

end

section
variable [LinearOrder α]

/-- The meet of every explicit value on the chain and the default. -/
def effMeet (set : N → Option α) (d : α) : List N → α
  | [] => d
  | x :: rest => (set x).elim (effMeet set d rest) (fun v => min v (effMeet set d rest))

/-- Resolving by meet narrows with no write check at all. -/
theorem effMeet_narrows (set : N → Option α) (d : α) :
    ∀ (l : List N) (k : ℕ), effMeet set d l ≤ effMeet set d (l.drop k) := by
  intro l
  induction l with
  | nil => intro k; simp [effMeet]
  | cons x rest ih =>
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k =>
      refine le_trans ?_ (ih k)
      simp only [effMeet]
      cases set x <;> simp

/-- Under `Valid` the nearest value is the meet, so the check and the meet agree. -/
theorem resolve_eq_meet {set : N → Option α} {d : α} :
    ∀ {l : List N}, Valid set d l → resolve set d l = effMeet set d l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [resolve, effMeet]
    rw [← ih h.2]
    cases hx : set x with
    | none => rfl
    | some v => simpa using (min_eq_left (h.1 v hx)).symm

end

/-! ## Negative controls

Containers: `true` is the tenant, `false` a department under it; chain `[false, true]`; default 100. Smaller is
tighter. -/

def loose : Bool → Option ℕ
  | true => some 5
  | false => some 10

/-- Without the narrowing check the department sets 10 under its tenant's 5 and sees 10. -/
theorem loosen_without_check :
    ¬ Valid loose 100 [false, true] ∧ ¬ resolve loose 100 [false, true] ≤ resolve loose 100 [true] := by
  simp [Valid, resolve, loose]

def calm : Bool → Option ℕ
  | true => some 10
  | false => some 8

/-- The child-side check alone: the department's 8 is valid under the tenant's 10, the tenant then tightens
to 5, which is within what the tenant inherits (100), and the department is looser than its tenant. -/
theorem parent_tightens_later :
    Valid calm 100 [false, true] ∧ (5 : ℕ) ≤ resolve calm 100 [] ∧
    ¬ Valid (Function.update calm true (some 5)) 100 [false, true] ∧
    ¬ (∀ x ∈ [false], ∀ w, calm x = some w → w ≤ 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Valid, resolve, calm]
  · simp [resolve]
  · simp [Valid, resolve, calm, Function.update]
  · simp [calm]

end Z0Laws.Narrowing

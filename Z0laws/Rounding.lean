import Mathlib.Tactic

/-!
# Where rounding happens

Amounts are integers in minor units. A conversion multiplies by a rate `r : ℚ`; a declared rounding rule
`rnd : ℚ → ℤ` brings the product back to minor units. A computation sums converted lines, possibly in groups
(a line, a document, a day, a batch).

1. `end_rounding_free`: if rounding is applied once, to the exact sum, the result does not depend on the order of the
   lines or on how they are grouped (`exact_append`, `exact_perm`, `exact_groups`).
2. `per_group_depends` (negative control): rounding at each group and adding gives a result that depends on the
   grouping, with a concrete counterexample: two lines of 1 at rate 1/2 under round-half-up give 1 when rounded once and 2
   when rounded per line. The sum of per-group results is still independent of the order of the groups, so the
   dependence is on where rounding happens, not on the order of lines. The core must state where.
3. `integral_agree`: when every converted line is already in whole minor units (and the rule fixes integers) every
   placement agrees; the dispute arises only for products that are not.
4. `rdiv_iff`: the one division of the expression language, half-even on integers, in the integer form that Go and
   SQL meet (no rational in the statement). `halfEven_unique`: the result is the only integer within half a unit
   that is even on a tie. Control `ctl_half_up_differs`: half-up gives another value on a tie, and that value is within
   half a unit and fails only the parity clause of `rdiv_iff`. World guarantee: Go and the generated SQL must both
   implement half-even; PostgreSQL's `round(numeric)` rounds a tie away from zero, so it is not it.
-/

namespace Z0Laws.Rounding

/-- The exact value of converting the lines at rate `r`. -/
def exact (r : ℚ) (xs : List ℤ) : ℚ := (xs.map fun x : ℤ => r * (x : ℚ)).sum

/-- Rounding once, at the end. -/
def atEnd (rnd : ℚ → ℤ) (r : ℚ) (xs : List ℤ) : ℤ := rnd (exact r xs)

/-- Rounding at each group and adding. -/
def perGroup (rnd : ℚ → ℤ) (r : ℚ) (gs : List (List ℤ)) : ℤ := (gs.map fun g => rnd (exact r g)).sum

theorem exact_append (r : ℚ) (xs ys : List ℤ) : exact r (xs ++ ys) = exact r xs + exact r ys := by
  simp [exact]

theorem exact_perm (r : ℚ) {xs ys : List ℤ} (h : xs.Perm ys) : exact r xs = exact r ys := by
  unfold exact
  exact (h.map (fun x : ℤ => r * (x : ℚ))).sum_eq

/-- The exact value of a list of groups, added group by group, is that of the flattened lines. -/
theorem exact_groups (r : ℚ) (gs : List (List ℤ)) : (gs.map (exact r)).sum = exact r gs.flatten := by
  induction gs with
  | nil => simp [exact]
  | cons g gs ih => rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, exact_append]

/-- Rounding once is independent of order and of grouping. -/
theorem end_rounding_free (rnd : ℚ → ℤ) (r : ℚ) {xs ys : List ℤ} (h : xs.Perm ys) :
    atEnd rnd r xs = atEnd rnd r ys := by
  simp [atEnd, exact_perm r h]

theorem end_rounding_groups (rnd : ℚ → ℤ) (r : ℚ) (gs : List (List ℤ)) :
    rnd ((gs.map (exact r)).sum) = atEnd rnd r gs.flatten := by
  rw [exact_groups]; rfl

/-- Per-group rounding does not depend on the order of the groups. -/
theorem perGroup_perm (rnd : ℚ → ℤ) (r : ℚ) {gs hs : List (List ℤ)} (h : gs.Perm hs) :
    perGroup rnd r gs = perGroup rnd r hs := by
  unfold perGroup
  exact (h.map (fun g : List ℤ => rnd (exact r g))).sum_eq

/-- Round half up. -/
def halfUp (q : ℚ) : ℤ := ⌊q + 1 / 2⌋

/-- Half-even on a rational: the nearest integer, a tie to the even one. -/
def halfEven (q : ℚ) : ℤ :=
  if q - ⌊q⌋ < 1 / 2 then ⌊q⌋ else if 1 / 2 < q - ⌊q⌋ then ⌊q⌋ + 1 else if ⌊q⌋ % 2 = 0 then ⌊q⌋ else ⌊q⌋ + 1

/-- The one division of the expression language: integers in, an integer out, no value for a zero divisor. -/
def rdiv (a b : ℤ) : Option ℤ := if b = 0 then none else some (halfEven ((a : ℚ) / b))

theorem halfEven_near (q : ℚ) : |(halfEven q : ℚ) - q| ≤ 1 / 2 := by
  have h1 := Int.floor_le q
  have h2 := Int.lt_floor_add_one q
  unfold halfEven
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith

theorem halfEven_tie (q : ℚ) (h : |(halfEven q : ℚ) - q| = 1 / 2) : Even (halfEven q) := by
  have h1 := Int.floor_le q
  have h2 := Int.lt_floor_add_one q
  unfold halfEven at h ⊢
  split_ifs at h ⊢ with ha hb hc
  · rw [abs_of_nonpos (by linarith)] at h; linarith
  · push_cast at h; rw [abs_of_nonneg (by linarith)] at h; linarith
  · exact Int.even_iff.2 hc
  · exact Int.even_iff.2 (by omega)

theorem halfEven_int (n : ℤ) : halfEven n = n := by simp [halfEven]

theorem halfEven_unique (q : ℚ) (r : ℤ) (h1 : |(r : ℚ) - q| ≤ 1 / 2) (h2 : |(r : ℚ) - q| = 1 / 2 → Even r) :
    r = halfEven q := by
  have hn := halfEven_near q
  have ht := halfEven_tie q
  rw [abs_le] at h1 hn
  have hd : |(r : ℚ) - halfEven q| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hn.1, hn.2]
  have hz : |r - halfEven q| ≤ 1 := by exact_mod_cast hd
  rw [abs_le] at hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e : halfEven q = r + 1 := by omega
    have eq1 : (halfEven q : ℚ) = r + 1 := by exact_mod_cast e
    have hr : |(r : ℚ) - q| = 1 / 2 := by rw [abs_of_nonpos (by linarith [hn.2])]; linarith [hn.2, h1.1]
    have hh : |(halfEven q : ℚ) - q| = 1 / 2 := by rw [abs_of_nonneg (by linarith [h1.1])]; linarith [hn.2, h1.1]
    have := h2 hr; have := ht hh
    rw [Int.even_iff] at *; omega
  · have e : r = halfEven q + 1 := by omega
    have eq1 : (r : ℚ) = halfEven q + 1 := by exact_mod_cast e
    have hr : |(r : ℚ) - q| = 1 / 2 := by rw [abs_of_nonneg (by linarith [hn.1])]; linarith [hn.1, h1.2]
    have hh : |(halfEven q : ℚ) - q| = 1 / 2 := by rw [abs_of_nonpos (by linarith [h1.2])]; linarith [hn.1, h1.2]
    have := h2 hr; have := ht hh
    rw [Int.even_iff] at *; omega

/-- The integer form, the one Go and SQL can be tested against: no rational in the statement. -/
theorem rdiv_iff {a b r : ℤ} (hb : b ≠ 0) :
    rdiv a b = some r ↔ 2 * |r * b - a| ≤ |b| ∧ (2 * |r * b - a| = |b| → Even r) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hpos : (0 : ℚ) < |(b : ℚ)| := abs_pos.2 hbq
  have key : ∀ s : ℤ, |(s : ℚ) - a / b| = |(s : ℚ) * b - a| / |(b : ℚ)| := fun s => by
    rw [← abs_div]; congr 1; field_simp
  have le_iff : ∀ s : ℤ, |(s : ℚ) - a / b| ≤ 1 / 2 ↔ 2 * |s * b - a| ≤ |b| := fun s => by
    rw [key, div_le_iff₀ hpos]
    constructor
    · intro h; have : ((2 * |s * b - a| : ℤ) : ℚ) ≤ ((|b| : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : ((2 * |s * b - a| : ℤ) : ℚ) ≤ ((|b| : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  have eq_iff : ∀ s : ℤ, |(s : ℚ) - a / b| = 1 / 2 ↔ 2 * |s * b - a| = |b| := fun s => by
    rw [key, div_eq_iff hpos.ne']
    constructor
    · intro h; have : ((2 * |s * b - a| : ℤ) : ℚ) = ((|b| : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : ((2 * |s * b - a| : ℤ) : ℚ) = ((|b| : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  simp only [rdiv, hb, ite_false, Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨(le_iff _).1 (halfEven_near _), fun h => halfEven_tie _ ((eq_iff _).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact (halfEven_unique _ r ((le_iff r).2 h1) fun h => h2 ((eq_iff r).1 h)).symm

/-- Control: half-up differs on a tie, and its value 3 of `5/2` satisfies the integer form of `rdiv_iff` except the clause
that a tie goes to the even neighbour. -/
theorem ctl_half_up_differs : halfEven (5/2) = 2 ∧ halfUp (5/2) = 3 ∧
    (2 * |(3 : ℤ) * 2 - 5| ≤ |(2 : ℤ)| ∧ ¬ (2 * |(3 : ℤ) * 2 - 5| = |(2 : ℤ)| → Even (3 : ℤ))) := by
  refine ⟨by decide +kernel, ?_, by decide, by decide⟩
  norm_num [halfUp]

/-- Negative control: the same two lines, the same rate, the same rule, different grouping. -/
theorem per_group_depends :
    atEnd halfUp (1 / 2) [1, 1] = 1 ∧ perGroup halfUp (1 / 2) [[1], [1]] = 2 ∧
    perGroup halfUp (1 / 2) [[1, 1]] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [atEnd, perGroup, exact, halfUp]
    norm_num [Int.floor_eq_iff]

/-- When each group converts to whole minor units and the rule fixes integers, every placement agrees. -/
theorem integral_agree (rnd : ℚ → ℤ) (hr : ∀ n : ℤ, rnd n = n) (r : ℚ) (gs : List (List ℤ))
    (h : ∀ g ∈ gs, ∃ n : ℤ, exact r g = n) : perGroup rnd r gs = atEnd rnd r gs.flatten := by
  have key : ∃ m : ℤ, exact r gs.flatten = m ∧ perGroup rnd r gs = m := by
    induction gs with
    | nil => exact ⟨0, by simp [exact], by simp [perGroup]⟩
    | cons g gs ih =>
      obtain ⟨n, hn⟩ := h g List.mem_cons_self
      obtain ⟨m, hm, hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨n + m, ?_, ?_⟩
      · rw [List.flatten_cons, exact_append, hn, hm]; push_cast; ring
      · rw [perGroup] at hp ⊢
        rw [List.map_cons, List.sum_cons, hp, hn, hr]
  obtain ⟨m, hm, hp⟩ := key
  rw [hp, atEnd, hm, hr]

/-- `integral_agree` for half-even: an instance of it, not a new law. -/
example (r : ℚ) (gs : List (List ℤ)) (h : ∀ g ∈ gs, ∃ n : ℤ, exact r g = n) :
    perGroup halfEven r gs = atEnd halfEven r gs.flatten := integral_agree halfEven halfEven_int r gs h

end Z0Laws.Rounding

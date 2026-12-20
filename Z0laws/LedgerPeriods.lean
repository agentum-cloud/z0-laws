import Z0laws.Ledger

/-!
# Ledger: closed periods and as-of balances

Entries carry a date. A closed period is a ceiling `c` on entry dates: a new entry must be dated after `c`. The
as-of balance of an account at instant `t` is the fold of the entries dated at or before `t`.

1. `asof_eq`: the as-of balance kept by one delta per entry dated `≤ t` equals the balance recomputed from the
   lines of those entries.
2. `closed_stable`: an entry the ceiling allows changes no as-of balance at or before the ceiling.
3. `closing_keeps_before`: closing a period at `T` (closing entries dated `T`, ceiling raised to `T`) changes no
   as-of balance before `T`; `reachable_stable`: along any run of postings and closings, every as-of balance at or
   before the first ceiling stays what it was.
4. Negative control: `backdated_changes_closed`: a backdated entry in a closed period changes a closed balance.
-/

namespace Z0Laws.Ledger

variable {A : Type*} [DecidableEq A]

structure Dated (A : Type*) where
  date : ℕ
  lines : Entry A

/-- The as-of balance as a fold of deltas over the entries dated `≤ t`. -/
def asof (J : List (Dated A)) (a : A) (t : ℕ) : ℤ :=
  (J.map fun e => if e.date ≤ t then delta e.lines a else 0).sum

theorem asof_cons (e : Dated A) (J : List (Dated A)) (a : A) (t : ℕ) :
    asof (e :: J) a t = (if e.date ≤ t then delta e.lines a else 0) + asof J a t := by
  simp [asof]

/-- The fold equals the balance recomputed from the lines of the entries dated `≤ t`. -/
theorem asof_eq (J : List (Dated A)) (a : A) (t : ℕ) :
    asof J a t = balance ((J.filter (·.date ≤ t)).map (·.lines)) a := by
  induction J with
  | nil => simp [asof, balance]
  | cons e J ih =>
    rw [asof_cons, ih]
    by_cases h : e.date ≤ t
    · simp [h, balance_cons]
    · simp [h]

/-- An entry dated after `t` changes no as-of balance at `t`. -/
theorem asof_late {e : Dated A} {t : ℕ} (h : t < e.date) (J : List (Dated A)) (a : A) :
    asof (e :: J) a t = asof J a t := by
  have : ¬ e.date ≤ t := by omega
  simp [asof_cons, this]

/-- Entries dated after `t` change nothing at `t`. -/
theorem asof_append_late {ces : List (Dated A)} {t : ℕ} (h : ∀ e ∈ ces, t < e.date)
    (J : List (Dated A)) (a : A) : asof (ces ++ J) a t = asof J a t := by
  induction ces with
  | nil => rfl
  | cons e ces ih =>
    rw [List.cons_append, asof_late (h e List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The posting rule: balanced, and dated after the ceiling. -/
def CanPost (c : ℕ) (e : Dated A) : Prop := c < e.date ∧ Balanced e.lines

/-- A balance at or before the ceiling never changes by an allowed posting. -/
theorem closed_stable {c t : ℕ} (ht : t ≤ c) {e : Dated A} (h : CanPost c e) (J : List (Dated A)) (a : A) :
    asof (e :: J) a t = asof J a t :=
  asof_late (by have := h.1; omega) J a

/-- The ledger and its ceiling. Posting needs `CanPost`; closing at `T > c` posts balanced entries dated `T`. -/
structure Book (A : Type*) where
  journal : List (Dated A)
  ceiling : ℕ

inductive Move : Book A → Book A → Prop
  | post (b : Book A) (e : Dated A) : CanPost b.ceiling e → Move b ⟨e :: b.journal, b.ceiling⟩
  | close (b : Book A) (T : ℕ) (ces : List (Dated A)) : b.ceiling < T → (∀ e ∈ ces, e.date = T ∧ Balanced e.lines) →
      Move b ⟨ces ++ b.journal, T⟩

/-- Closing a period changes no as-of balance before its end. -/
theorem closing_keeps_before {b : Book A} {T : ℕ} {ces : List (Dated A)} (hces : ∀ e ∈ ces, e.date = T)
    {t : ℕ} (ht : t < T) (a : A) : asof (ces ++ b.journal) a t = asof b.journal a t :=
  asof_append_late (fun e he => by rw [hces e he]; exact ht) _ a

/-- Along any run, every as-of balance at or before the first ceiling stays what it was. -/
theorem reachable_stable {b₀ b : Book A} (h : Relation.ReflTransGen Move b₀ b) :
    b₀.ceiling ≤ b.ceiling ∧ ∀ a, ∀ t ≤ b₀.ceiling, asof b.journal a t = asof b₀.journal a t := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ _ _ => rfl⟩
  | @tail mid _ _ hm ih =>
    cases hm with
    | post e hp =>
      refine ⟨ih.1, fun a t ht => ?_⟩
      rw [closed_stable (ht.trans ih.1) hp, ih.2 a t ht]
    | close T ces hT hces =>
      refine ⟨ih.1.trans hT.le, fun a t ht => ?_⟩
      rw [closing_keeps_before (fun e he => (hces e he).1) (by have := ih.1; omega), ih.2 a t ht]

/-- Negative control: ceiling 5, a backdated entry dated 3 debiting account `()` by 1. It is refused by `CanPost`,
and without that rule it changes the closed balance at 5 from 0 to 1. -/
theorem backdated_changes_closed :
    let e : Dated Unit := ⟨3, [⟨(), 1, 0⟩]⟩
    ¬ CanPost 5 e ∧ asof [] () 5 = 0 ∧ asof [e] () 5 = 1 := by
  intro e
  refine ⟨fun h => by have := h.1; simp [e] at this, by simp [asof], ?_⟩
  simp [asof, e, delta, Line.net]

end Z0Laws.Ledger

import Mathlib.Tactic

/-!
# A double-entry ledger

A line posts a debit and a credit amount to an account; an entry is a list of lines; the journal is a list of
entries, never edited, only added to. A balance is the sum of debits minus credits over an account's lines.

1. `trial_zero`: if every entry is balanced (debits = credits), the net over all lines is zero, and so is the sum
   of the balances over any set of accounts that holds every line's account (`sum_balances`).
2. `balance_eq_sum_delta`: balances kept by one delta per entry equal balances recomputed from all lines.
3. `reversal_restores`: a reversal entry (debit and credit swapped) is balanced if the original is, and the
   balances after it are those before the original was posted.
4. `trial_iff` (negative control): with the books in balance, posting an entry keeps them in balance exactly
   when the entry is balanced; `unbalanced_breaks` gives a concrete one-line entry.
-/

namespace Z0Laws.Ledger

structure Line (A : Type*) where
  acct : A
  debit : ℕ
  credit : ℕ

variable {A : Type*}

def Line.net (l : Line A) : ℤ := (l.debit : ℤ) - l.credit

abbrev Entry (A : Type*) := List (Line A)

def Balanced (e : Entry A) : Prop := (e.map Line.debit).sum = (e.map Line.credit).sum

/-- The net of an entry over all accounts. -/
def entryNet (e : Entry A) : ℤ := (e.map Line.net).sum

/-- The net of the whole journal: the trial balance. -/
def total (J : List (Entry A)) : ℤ := (J.flatten.map Line.net).sum

section
variable [DecidableEq A]

/-- The change one entry makes to an account. -/
def delta (e : Entry A) (a : A) : ℤ := (e.map fun l => if l.acct = a then l.net else 0).sum

/-- The balance of an account, recomputed from every line. -/
def balance (J : List (Entry A)) (a : A) : ℤ :=
  (J.flatten.map fun l => if l.acct = a then l.net else 0).sum

theorem balance_cons (e : Entry A) (J : List (Entry A)) (a : A) :
    balance (e :: J) a = delta e a + balance J a := by
  simp [balance, delta, List.flatten_cons]

/-- Balances kept by deltas, one per entry, equal balances recomputed from all lines. -/
theorem balance_eq_sum_delta (J : List (Entry A)) (a : A) :
    balance J a = (J.map fun e => delta e a).sum := by
  induction J with
  | nil => simp [balance]
  | cons e J ih => rw [balance_cons, ih, List.map_cons, List.sum_cons]

/-- The stored balance after posting an entry is the old one plus the entry's delta. -/
theorem post_delta {B : A → ℤ} {J : List (Entry A)} (hB : ∀ a, B a = balance J a)
    (e : Entry A) (a : A) : B a + delta e a = balance (e :: J) a := by
  rw [balance_cons, hB, add_comm]

/-- Summed over a set of accounts holding every line, the balances are the trial balance. -/
theorem sum_balances (S : Finset A) (J : List (Entry A)) (h : ∀ l ∈ J.flatten, l.acct ∈ S) :
    ∑ a ∈ S, balance J a = total J := by
  unfold balance total
  generalize J.flatten = L at h
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [Finset.sum_ite_eq, h l List.mem_cons_self]
end

theorem entryNet_eq (e : Entry A) :
    entryNet e = ((e.map Line.debit).sum : ℤ) - (e.map Line.credit).sum := by
  induction e with
  | nil => simp [entryNet]
  | cons l e ih =>
    simp only [entryNet, List.map_cons, List.sum_cons, Line.net] at ih ⊢
    rw [ih, Nat.cast_add, Nat.cast_add]
    ring

theorem total_cons (e : Entry A) (J : List (Entry A)) : total (e :: J) = entryNet e + total J := by
  simp [total, entryNet, List.flatten_cons]

theorem balanced_net_zero {e : Entry A} (h : Balanced e) : entryNet e = 0 := by
  rw [entryNet_eq, h]
  ring

/-- Balanced entries keep the trial balance at zero. -/
theorem trial_zero : ∀ J : List (Entry A), (∀ e ∈ J, Balanced e) → total J = 0 := by
  intro J
  induction J with
  | nil => intro _; simp [total]
  | cons e J ih =>
    intro h
    rw [total_cons, balanced_net_zero (h e List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), add_zero]

/-- Negative control: with the books in balance, posting an entry keeps them so exactly when it is balanced. -/
theorem trial_iff {J : List (Entry A)} (hJ : total J = 0) (e : Entry A) :
    total (e :: J) = 0 ↔ Balanced e := by
  rw [total_cons, hJ, add_zero, entryNet_eq, sub_eq_zero]
  exact ⟨fun h => by exact_mod_cast h, fun h => by rw [h]⟩

theorem unbalanced_breaks :
    total [[(⟨(), 1, 0⟩ : Line Unit)]] ≠ 0 := by
  simp [total, Line.net]

/-- The reversal of an entry: debits and credits swapped. -/
def reverse (e : Entry A) : Entry A := e.map fun l => ⟨l.acct, l.credit, l.debit⟩

theorem reverse_balanced {e : Entry A} (h : Balanced e) : Balanced (reverse e) := by
  unfold Balanced reverse at *
  simpa [Function.comp_def] using h.symm

theorem delta_reverse [DecidableEq A] (e : Entry A) (a : A) : delta (reverse e) a = - delta e a := by
  induction e with
  | nil => simp [delta, reverse]
  | cons l e ih =>
    simp only [delta, reverse, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : l.acct = a
    · simp [h, Line.net]; ring
    · simp [h]

/-- Posting a reversal after an entry restores every balance. -/
theorem reversal_restores [DecidableEq A] (e : Entry A) (J : List (Entry A)) (a : A) :
    balance (reverse e :: e :: J) a = balance J a := by
  rw [balance_cons, balance_cons, delta_reverse]
  ring

end Z0Laws.Ledger

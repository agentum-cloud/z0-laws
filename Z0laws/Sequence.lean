import Mathlib.Tactic

/-!
# Gapless document numbers

A sequence has a counter. A command that commits takes, for each sequence it numbers, the next number from the
counter in the same transaction and issues it; a refused or rolled-back command leaves the state as it was. SERIALIZABLE
makes the outcome that of some serial order of the committed commands, so a history is a chain of such steps.

1. `reachable_inv`: in every reachable state the numbers issued for a sequence are exactly `1..counter`, each once.
2. Negative controls: `outside_gap` (the number is taken from the counter before the refusal, so it is consumed and
   never issued: a gap) and `stale_duplicate` (a number computed from a counter read before another command
   committed, which is what running without SERIALIZABLE (a stale read) allows: a duplicate).
3. `seq_serializable`: a history of such commands, committed in a serializable order, ends in a state with exactly the
   numbers `1..counter` per sequence.

The serial runs and the SERIALIZABLE assumption (`History`, `Serializable`, `inv_history`, with the control
`write_skew`) were moved here, names and statements unchanged, from the pre-restart `Spec/Runtime.lean` (tag
`z0laws-pre-restart`).
-/

namespace Z0Laws.Spec.Runtime

/-! ## Serial histories keep invariants -/

section serial
variable {σ C : Type} (step : C → σ → σ)

/-- A serial run: commands applied one after the other. -/
def serial (s : σ) (l : List C) : σ := l.foldl (fun s c => step c s) s

theorem inv_serial {I : σ → Prop} (h : ∀ c s, I s → I (step c s)) {s : σ} (hs : I s) (l : List C) :
    I (serial step s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons c l ih => exact ih (h c s hs)

/-- An invariant that every command of a list preserves, while the command satisfies `P`, holds after the run. -/
theorem serial_inv_mem {P : C → Prop} {I : σ → Prop} (h : ∀ c s, P c → I s → I (step c s)) {s : σ}
    (hs : I s) (l : List C) (hl : ∀ c ∈ l, P c) : I (serial step s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons c l ih => exact ih (h c s (hl c List.mem_cons_self) hs) (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))

/-- A concurrent history: the commands that committed and the state the database ended in. -/
structure History (σ C : Type) where
  committed : List C
  final : σ

/-- The assumption about PostgreSQL's SERIALIZABLE level: the outcome is that of some serial order of the
committed commands. -/
def Serializable (s : σ) (h : History σ C) : Prop :=
  ∃ l, l.Perm h.committed ∧ h.final = serial step s l

theorem inv_history {I : σ → Prop} (h : ∀ c s, I s → I (step c s)) {s : σ} (hs : I s) {H : History σ C}
    (hH : Serializable step s H) : I H.final := by
  obtain ⟨l, -, hf⟩ := hH
  rw [hf]
  exact inv_serial step h hs l

/-- Negative control: write skew. Two accounts, invariant "the sum is not negative". The command `drawX` takes 2
from `x` if the sum is at least 2 (and `drawY` likewise from `y`); each preserves the invariant. Both run on the
snapshot `(1, 1)` and commit `(-1, -1)`. No serial order gives that, so the history is not serializable: the
assumption is what rules it out. -/
def draw : Bool → ℤ × ℤ → ℤ × ℤ
  | true, s => if 2 ≤ s.1 + s.2 then (s.1 - 2, s.2) else s
  | false, s => if 2 ≤ s.1 + s.2 then (s.1, s.2 - 2) else s

theorem write_skew :
    (∀ c s, 0 ≤ s.1 + s.2 → 0 ≤ (draw c s).1 + (draw c s).2) ∧
    ¬ Serializable draw (1, 1) ⟨[true, false], (-1, -1)⟩ ∧ ¬ (0 ≤ (-1 : ℤ) + -1) := by
  refine ⟨fun c s hs => ?_, ?_, by norm_num⟩
  · cases c <;> simp only [draw] <;> split <;> omega
  · rintro ⟨l, hp, hf⟩
    have h2 : l.length = 2 := by simpa using hp.length_eq
    match l, h2 with
    | [a, b], _ =>
      have hm : ∀ x, x ∈ [a, b] ↔ x ∈ [true, false] := fun x => hp.mem_iff
      have ha := (hm a).1 (by simp)
      have hb := (hm b).1 (by simp)
      have hat := (hm true).2 (by simp)
      have haf := (hm false).2 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hat haf
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [serial, draw]

end serial

end Z0Laws.Spec.Runtime

namespace Z0Laws.Sequence

variable {S : Type*} [DecidableEq S]

structure St (S : Type*) where
  counter : S → ℕ
  issued : List (S × ℕ)

/-- The invariant: issued numbers have no duplicate and are exactly `1..counter` for each sequence. -/
def Inv (st : St S) : Prop :=
  st.issued.Nodup ∧ ∀ s n, (s, n) ∈ st.issued ↔ 1 ≤ n ∧ n ≤ st.counter s

/-- Issue number `k + 1` of `s` and advance the counter to it. -/
def assignWith (st : St S) (s : S) (k : ℕ) : St S :=
  ⟨Function.update st.counter s (k + 1), (s, k + 1) :: st.issued⟩

/-- The transaction numbers `s` from the current counter. -/
def assign (st : St S) (s : S) : St S := assignWith st s (st.counter s)

/-- A committed command numbers each sequence in its list, in order. -/
def run : St S → List S → St S
  | st, [] => st
  | st, s :: ss => run (assign st s) ss

/-- A step of the serial system: a command commits, or it is refused and changes nothing. -/
inductive Step : St S → St S → Prop
  | commit (st : St S) (ss : List S) : Step st (run st ss)
  | refuse (st : St S) : Step st st

def init : St S := ⟨fun _ => 0, []⟩

omit [DecidableEq S] in
theorem init_inv : Inv (init : St S) := by
  refine ⟨List.nodup_nil, fun s n => ?_⟩
  simp only [init, List.not_mem_nil, false_iff, not_and]
  omega

theorem assign_inv {st : St S} (h : Inv st) (s : S) : Inv (assign st s) := by
  obtain ⟨hnd, hmem⟩ := h
  refine ⟨?_, fun t n => ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hin => ?_, hnd⟩
    have := ((hmem s (st.counter s + 1)).mp hin).2
    omega
  · simp only [assign, assignWith, List.mem_cons, Prod.mk.injEq]
    by_cases hts : t = s
    · subst hts
      rw [Function.update_self, hmem]
      simp only [true_and]
      omega
    · rw [Function.update_of_ne hts, hmem]
      simp [hts]

theorem run_inv {ss : List S} : ∀ {st : St S}, Inv st → Inv (run st ss) := by
  induction ss with
  | nil => intro st h; exact h
  | cons s ss ih => intro st h; exact ih (assign_inv h s)

theorem step_inv {a b : St S} (h : Step a b) (ha : Inv a) : Inv b := by
  cases h with
  | commit ss => exact run_inv ha
  | refuse => exact ha

/-- Every state reached in a serial order has exactly the numbers `1..counter` per sequence, each once. -/
theorem reachable_inv {st : St S} (h : Relation.ReflTransGen Step init st) : Inv st := by
  induction h with
  | refl => exact init_inv
  | tail _ hs ih => exact step_inv hs ih

omit [DecidableEq S] in
theorem exactly_range {st : St S} (h : Inv st) (s : S) :
    {n | (s, n) ∈ st.issued} = Set.Icc 1 (st.counter s) := by
  ext n
  simpa using h.2 s n

/-- Negative control: taking the number before the refusal consumes it. The next command then issues number 2
and number 1 is never issued. -/
theorem outside_gap :
    let taken : St Unit := ⟨Function.update init.counter () 1, []⟩
    ¬ Inv (assign taken ()) := by
  intro taken h
  have := (h.2 () 1).mpr ⟨le_rfl, by simp [assign, assignWith, taken, init]⟩
  simp [assign, assignWith, taken, init] at this

/-- Negative control: two commands that both read counter 0 before either committed issue number 1 twice. -/
theorem stale_duplicate :
    let st1 := assignWith (init : St Unit) () 0
    ¬ (assignWith st1 () 0).issued.Nodup := by
  intro st1
  simp [assignWith, st1]

open Z0Laws.Spec.Runtime in
/-- A history of commands that each number some sequences, committed in a serializable order, ends in a state with
exactly the numbers `1..counter` per sequence. -/
theorem seq_serializable {S : Type} [DecidableEq S] {H : History (St S) (List S)}
    (hH : Serializable (fun ss st => run st ss) init H) : Inv H.final :=
  inv_history (fun ss st => run st ss) (fun _ _ h => run_inv h) init_inv hH

end Z0Laws.Sequence

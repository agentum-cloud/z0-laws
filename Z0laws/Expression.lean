import Z0laws.Cond3

/-!
# Numeric intermediates and a value table shared by active flows and live runs

The model uses the exact arithmetic of Cond3. An expression has a value (possibly NULL)
and, separately, a computability flag. Both renderers must measure the canonical finite
decimal text including any sign, excluding redundant zeroes and a trailing point.
The parameter `fits` is this test. The arithmetic law applies to any shared test.
It does not establish the fidelity of PostgreSQL's decimal printer or any wire codec.

Only committed transitions matter here. The database must serialize checks and changes,
include waiting and retryable runs among the readers, keep flow and run keys distinct,
and check every changed reader and producer. An unregistered or opaque dependency cannot
be ignored. A version has one immutable signature. The identity of a version is distinct
from the identity of the table it implements. A signature stands for the complete maps of
named input and output descriptors, including type, domain and nullability. A read assumes
a successful exact decode of the column of the version that produced the answer.
Authentication, authorization, rounding inside built-ins and external effects are separate.
-/

namespace Z0laws.Expression
open Cond3

inductive Term where
  | leaf (v : Option (Option ℚ))
  | calc (op : Ar) (a b : Term)

def within (fits : ℚ → Bool) : Option ℚ → Bool
  | none => true
  | some x => fits x

/-- An absent outer option means failed evaluation. An absent inner option is SQL NULL. -/
def eval (fits : ℚ → Bool) : Term → Option (Option ℚ)
  | .leaf v => v
  | .calc op a b => (arE op (eval fits a) (eval fits b)).filter (within fits)

/-- SQL still has a value component even if a sub-expression failed. -/
structure Cell where
  value : Option ℚ
  ok : Bool

def Cell.read (c : Cell) : Option (Option ℚ) := if c.ok then some c.value else none

def rendered (fits : ℚ → Bool) : Term → Cell
  | .leaf v => ⟨v.join, v.isSome⟩
  | .calc op a b =>
    let x := rendered fits a
    let y := rendered fits b
    let v := arV op x.value y.value
    ⟨v, x.ok && y.ok && !(decide (op = .div ∧ y.value = some 0)) && within fits v⟩

/-- Rule: "Kiểm trần 1.003 ký tự theo dạng decimal của core kể cả dấu ở từng kết quả trung gian."
The law is parametric in the common predicate and compares only the arithmetic tree. -/
theorem every_intermediate (fits : ℚ → Bool) (t : Term) :
    (rendered fits t).read = eval fits t := by
  induction t with
  | leaf v => cases v <;> rfl
  | «calc» op a b ia ib =>
    rw [eval, ← ia, ← ib, rendered]
    generalize rendered fits a = x
    generalize rendered fits b = y
    obtain ⟨a, xok⟩ := x
    obtain ⟨b, yok⟩ := y
    cases xok <;> cases yok <;> simp [Cell.read, arE]
    by_cases hz : op = .div ∧ b = some 0
    · simp [hz]
    · have good : op ≠ .div ∨ b ≠ some 0 := by tauto
      simp [hz, good, Option.filter]

/-- Even the final value 5 does not repair the intermediate 15 under a one-digit bound. -/
example : let t := Term.calc .div (.calc .mul (.leaf (some (some 5))) (.leaf (some (some 3))))
              (.leaf (some (some 3)))
          let fits := fun x : ℚ => decide (|x| < 10)
          (rendered fits t).read = none ∧ (rendered fits t).value = some 5 ∧
            (rendered (fun _ => true) t).read = some (some 5) := by
  norm_num [Cell.read, rendered, arV, divT, tz, sc, within]

example : (rendered (fun _ => true) (.calc .div (.leaf (some (some 1))) (.leaf (some none)))).read =
    some none ∧
    (rendered (fun _ => true) (.calc .div (.leaf (some none)) (.leaf (some (some 0))))).read = none := by
  decide

inductive Reader where
  | active (flow : ℕ)
  | live (run : ℕ)
  deriving DecidableEq

structure Signature where
  inputs : ℕ → Option ℕ
  outputs : ℕ → Option ℕ

structure Version where
  id : ℕ
  signature : Signature

abbrev Needs := ℕ → Option Signature

structure State where
  producer : ℕ → Option Version
  consumer : Reader → Needs

def Compatible (s : State) : Prop :=
  ∀ r table sig, s.consumer r table = some sig →
    (s.producer table).map Version.signature = some sig

/-- Setting an entry to none removes a decision. An empty demand map releases a reader. -/
inductive Change : State → State → Prop where
  | offer (s : State) (k : ℕ) (v : Option Version)
      (check : ∀ r sig, s.consumer r k = some sig → v.map Version.signature = some sig) :
      Change s {s with producer := Function.update s.producer k v}
  | require (s : State) (i : Reader) (d : Needs)
      (check : ∀ k sig, d k = some sig → (s.producer k).map Version.signature = some sig) :
      Change s {s with consumer := Function.update s.consumer i d}

/-- Rule: "every active Flow and each live run carries required table signatures (input/output maps; exact equality)."
The two guards preserve compatibility through any serialized sequence, starting compatible. -/
theorem active_and_live {s t : State} (h : Compatible s) (steps : Relation.ReflTransGen Change s t) :
    Compatible t := by
  induction steps with
  | refl => exact h
  | tail _ step ih =>
    intro r k typ req
    cases step with
    | offer key v check =>
      by_cases same : k = key
      · subst k
        simpa using check r typ req
      · simpa [same] using ih r k typ req
    | require reader d check =>
      by_cases same : r = reader
      · subst r
        exact check k typ (by simpa using req)
      · exact ih r k typ (by simpa [same] using req)

/-- Rule: "Bảng nhận phải nhận đúng số qua cả hai cách tham chiếu."
This covers signature alignment for any returned column before conversion. It assumes the
answer is from the producer selected by this snapshot. It does not prove the codecs. -/
theorem matching_column {s t : State} (h : Compatible s) (steps : Relation.ReflTransGen Change s t)
    {r : Reader} {table col ty : ℕ} {wanted : Signature} {actual : Version}
    (requested : t.consumer r table = some wanted) (selected : t.producer table = some actual)
    (typed : wanted.outputs col = some ty) : actual.signature.outputs col = some ty := by
  have same := active_and_live h steps r table wanted requested
  rw [selected, Option.map_some, Option.some.injEq] at same
  rw [same, typed]

private def sig (n : ℕ) : Signature := ⟨fun _ => none, fun k => if k = 2 then some n else none⟩
private def waiting : State := ⟨fun _ => some ⟨1, sig 5⟩,
    fun r _ => if r = .live 9 then some (sig 5) else none⟩

/-- A new version with the same signature is allowed while a run waits. -/
example : Compatible waiting ∧ Change waiting
    {waiting with producer := Function.update waiting.producer 3 (some ⟨2, sig 5⟩)} := by
  constructor
  · intro r t s req
    simp [waiting] at req ⊢
    exact req.2
  · apply Change.offer
    intro r s req
    simp [waiting] at req ⊢
    exact req.2

/-- Checking only the active flow misses a pending run even if the flow has no active version. -/
example : (∀ k, waiting.consumer (.active k) 3 = none) ∧
    ¬Compatible {waiting with producer := Function.update waiting.producer 3 (some ⟨2, sig 6⟩)} := by
  constructor
  · simp [waiting]
  · intro h
    have e := h (.live 9) 3 (sig 5) (by simp [waiting])
    have diff : sig 6 ≠ sig 5 := by
      intro eq
      have wrong := congrArg (fun x : Signature => x.outputs 2) eq
      simp [sig] at wrong
    exact diff (by simpa using e)

/-- A number has already passed the wire decoder. Text is distinct even if it looks numeric. -/
inductive Wire where
  | num (x : ℚ)
  | text (s : String)
  | null

def direct : Option Wire → Option ℚ
  | some (.num x) => some x
  | _ => none

/-- Descriptor 5 represents a required, non-null decimal. -/
def asTerm (v : Version) (column : ℕ) (w : Option Wire) : Term :=
  if v.signature.outputs column = some 5 then .leaf ((direct w).map some) else .leaf none

/-- Rule: "Bảng nhận phải nhận đúng số qua cả hai cách tham chiếu."
A required decimal passes directly and as an operand with its exact value. Rejection means
absent, NULL or nonnumeric wire data here. Encoding, parsing and lookup must be tested. -/
theorem operand_agrees {s t : State} (h : Compatible s) (steps : Relation.ReflTransGen Change s t)
    {r : Reader} {table col : ℕ} {wanted : Signature} {actual : Version}
    (requested : t.consumer r table = some wanted) (selected : t.producer table = some actual)
    (typed : wanted.outputs col = some 5) (w : Option Wire) (fits : ℚ → Bool) :
    (rendered fits (asTerm actual col w)).read = (direct w).map some := by
  rw [every_intermediate, asTerm, matching_column h steps requested selected typed]
  rfl

/-- A changed descriptor is not interchangeable with a different version of the same descriptor. -/
example : let w := some (Wire.num (21 / 2))
          direct w = some (21 / 2) ∧
          (rendered (fun _ => true) (.calc .add (asTerm ⟨2, sig 5⟩ 2 w)
            (.leaf (some (some 1))))).read = some (some (23 / 2)) ∧
          (rendered (fun _ => true) (asTerm ⟨2, sig 6⟩ 2 w)).read = none := by
  norm_num [direct, asTerm, sig, rendered, arV, Cell.read, within]

end Z0laws.Expression

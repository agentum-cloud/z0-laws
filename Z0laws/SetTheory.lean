import Mathlib.Tactic
import Z0laws.Cond3
import Z0laws.Intersects

/-!
# SetTheory: `not`, the set predicates and the set values, three-valued, with SQL twins (story 18.20, owner decision)

Owner decision (Calvin, 2026-12-10, "Bổ sung cho đủ set theory đi"; hub `docs/epics/18-design/18.20.md`, "Owner
decision"): "The condition language gets the whole of set theory, so no rule needs a workaround." "Every operator is
three-valued, as SQL is: a NULL set or element gives NULL, so an allow row closes and a deny row fires. Each one has a
SQL twin on PostgreSQL's native array operators." It adds `{"not": node}` ("`NOT NULL` is NULL"); `subset`,
`superset`, and `eq`/`ne` on sets ("order and duplicates do not count"; emptiness is `eq []`); the set values `union`,
`intersection`, `difference` and `size`. It extends `Intersects` (z0-laws 0fe736b1), whose `mk`, `inter`, `sqlMk` and
`pgOv` it reuses unchanged.

Part 1, `not` in Cond3. `neg` is Cond3's `not`, written without a new constructor: it pushes the NOT to the atoms,
each of which has its complement in Cond3 (`eq`/`ne`, `lt`/`le` with the sides swapped, `isNull`/`notNull`,
`isIn`/`notIn`, `inL`/`notInL`, `has`/`lacks`, `all`/`any`). So Cond3's compile and its laws stand as they are.
* `neg_sound`: the Go judge of `neg c` is the Kleene NOT of `c`'s, on every record, NULL and "cannot be computed"
  included (both stay NULL).
* `compile_not_faithful`: the SQL of `neg c` is the Kleene NOT of the Go judge of `c` (Cond3's `compile_faithful`).
* `de_morgan_all`, `de_morgan_any` (Kleene folds) and `not_all_is_any_not`: NOT over `all` is `any` over the NOTs.
Control: `not_two_valued_opens` (a NOT that reads NULL as "not TRUE" admits a record whose field is NULL).

Part 2, sets. A set term (`STm`) is a constructor (`Intersects.El`, `mk`) or `union`, `intersection` (`meet`) or
`difference` of two terms; `gv` is Go's value (NULL in, NULL out), `sv` the SQL twin, each value guarded by
`CASE WHEN a IS NULL OR b IS NULL THEN NULL ELSE … END`: `a || b`, `ARRAY(SELECT unnest(a) INTERSECT SELECT unnest(b))`,
`ARRAY(SELECT unnest(a) EXCEPT SELECT unnest(b))` (INTERSECT and EXCEPT drop duplicates; their order is not
specified and nothing here reads it). `size` is the number of distinct members: Go `dedup.length`, SQL
`CASE WHEN a IS NULL THEN NULL ELSE cardinality(ARRAY(SELECT DISTINCT unnest(a))) END`. A predicate (`SP`) is
`intersects` (`&&`), `subset` (`a <@ b`), `superset` (`a @> b`), `eq` (`a <@ b AND a @> b`), `ne`
(`NOT (a <@ b AND a @> b)`), `not`, `all`, `any`; `goP` is Go's Kleene judge, `sqlP` PostgreSQL's.
* `same_sv`: the SQL value of every term has exactly the members of Go's, and no NULL element; NULL exactly when Go's
  is NULL (`Same`).
* `pred_twin`: every predicate equals its SQL twin, NULL included. `size_twin`: `size` equals its twin.
* `value_null_iff`, `atom_null_iff`: a NULL operand makes a set value NULL and an atom NULL (and only then), so a
  deny fires and an allow closes.
* `mem_union`, `mem_meet`, `mem_diff`, `subset_iff`, `eq_iff`: the Go values and predicates are the set operations.
* `eq_empty_iff`: `eq []` is TRUE exactly for the known empty set and is `NOT (x intersects x)`.
* `pred_de_morgan`: NOT over `all` is `any` over the NOTs, for set predicates too.
Non-vacuity: `witness` (each value and predicate TRUE, FALSE and NULL on both sides).

Controls:
* `array_eq_breaks`: PostgreSQL's `=` on arrays (or Go's list equality) counts order and duplicates.
* `size_dups_breaks`: `cardinality(a)` counts duplicates.
* `unguarded_breaks`: without the `CASE`, `a || NULL` is `a`, `unnest(NULL)` yields no row (INTERSECT gives `{}`), and
  the size of NULL is 0, where Go gives NULL.

What these laws do NOT say: parsing and the save check (a set operator on a scalar is refused at save); text
collation (equality of ids is exact); counting distinct eyes (18.21); that the Go is this model.

The world the Go must make true (each a Go test): every set value and `size` emits its `CASE` guard; `eq`/`ne` on
sets never compile to array `=`; PostgreSQL 18 facts assumed here: `<@` and `@>` are strict and a NULL element is
never contained; `NOT` is Kleene; INTERSECT and EXCEPT over `unnest` keep each member once; `unnest(NULL)` yields no
row; `cardinality` counts every element.
-/

namespace Z0laws.SetTheory

open Z0laws.Cond3 Z0laws.Intersects

/-! ## Part 1: `not` in Cond3 -/

section NotCond3

variable {F R : Type}

mutual
/-- `{"not": c}`: the NOT pushed to Cond3's atoms. -/
def neg : Cond F R → Cond F R
  | .cmp .eq a b => .cmp .ne a b
  | .cmp .ne a b => .cmp .eq a b
  | .cmp .lt a b => .cmp .le b a
  | .cmp .le a b => .cmp .lt b a
  | .isNull a => .notNull a
  | .notNull a => .isNull a
  | .isIn a bs => .notIn a bs
  | .notIn a bs => .isIn a bs
  | .inL a i => .notInL a i
  | .notInL a i => .inL a i
  | .has f a => .lacks f a
  | .lacks f a => .has f a
  | .all cs => .any (negL cs)
  | .any cs => .all (negL cs)
def negL : List (Cond F R) → List (Cond F R)
  | [] => []
  | c :: cs => neg c :: negL cs
end

lemma knot_knot (x : Option Bool) : knot (knot x) = x := by
  rcases x with _ | _ | _ <;> rfl

lemma knot_kAnd (a b : Option Bool) : knot (kAnd a b) = kOr (knot a) (knot b) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl

lemma knot_kOr (a b : Option Bool) : knot (kOr a b) = kAnd (knot a) (knot b) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl

/-- De Morgan in three values: NOT over `all` is `any` over the NOTs. -/
theorem de_morgan_all (bs : List (Option Bool)) : knot (allK bs) = anyK (bs.map knot) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allK, anyK, List.foldr_cons, List.map_cons] at *; rw [knot_kAnd, ih]

theorem de_morgan_any (bs : List (Option Bool)) : knot (anyK bs) = allK (bs.map knot) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allK, anyK, List.foldr_cons, List.map_cons] at *; rw [knot_kOr, ih]

lemma cmp_ne (x y : Option ℚ) : cmpV .ne x y = knot (cmpV .eq x y) := by
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

lemma cmp_le (x y : Option ℚ) : cmpV .le y x = knot (cmpV .lt x y) := by
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

lemma cmp_lt (x y : Option ℚ) : cmpV .lt y x = knot (cmpV .le x y) := by
  rcases x with _ | x <;> rcases y with _ | y <;>
    first | rfl | simp only [cmpV, Cmp.test, knot, Option.map_some, ← decide_not, not_le]

lemma map_ne (a : Option ℚ) (l : List (Option ℚ)) :
    l.map (cmpV .ne a) = (l.map (cmpV .eq a)).map knot := by
  simp [List.map_map, Function.comp_def, cmp_ne]

lemma allK_ne (a : Option ℚ) (l : List (Option ℚ)) :
    allK (l.map (cmpV .ne a)) = knot (anyK (l.map (cmpV .eq a))) := by
  rw [map_ne, de_morgan_any]

lemma anyK_eq (a : Option ℚ) (l : List (Option ℚ)) :
    anyK (l.map (cmpV .eq a)) = knot (allK (l.map (cmpV .ne a))) := by
  rw [allK_ne, knot_knot]

lemma allK_ne' {β : Type} (a : Option ℚ) (g : β → Option ℚ) (l : List β) :
    allK (l.map fun x => cmpV .ne a (g x)) = knot (anyK (l.map fun x => cmpV .eq a (g x))) := by
  have : (l.map fun x => cmpV .ne a (g x)) = (l.map fun x => cmpV .eq a (g x)).map knot := by
    simp [List.map_map, Function.comp_def, cmp_ne]
  rw [this, de_morgan_any]

lemma anyK_eq' {β : Type} (a : Option ℚ) (g : β → Option ℚ) (l : List β) :
    anyK (l.map fun x => cmpV .eq a (g x)) = knot (allK (l.map fun x => cmpV .ne a (g x))) := by
  rw [allK_ne', knot_knot]

lemma bind_knot {β : Type} (s : Option β) (f : β → Option Bool) :
    knot (s.bind f) = s.bind (fun x => knot (f x)) := by
  rcases s <;> rfl

mutual
/-- The Go judge of `neg c` is the Kleene NOT of `c`'s. -/
theorem neg_sound (env : Env) (db : DB F R) (o r : Rec F) :
    ∀ c : Cond F R, evC env db o r (neg c) = knot (evC env db o r c)
  | .cmp .eq a b => by simp only [neg, evC, cmp_ne]
  | .cmp .ne a b => by simp only [neg, evC, cmp_ne, knot_knot]
  | .cmp .lt a b => by simp only [neg, evC, cmp_le]
  | .cmp .le a b => by simp only [neg, evC, cmp_lt]
  | .isNull a => by simp only [neg, evC]; rcases evE env db o r a with _ | _ | _ <;> rfl
  | .notNull a => by simp only [neg, evC]; rcases evE env db o r a with _ | _ | _ <;> rfl
  | .isIn a bs => by simp only [neg, evC, allK_ne]
  | .notIn a bs => by simp only [neg, evC, anyK_eq]
  | .inL a i => by
      simp only [neg, evC, bind_knot]; congr 1; funext l; exact allK_ne' _ some _
  | .notInL a i => by
      simp only [neg, evC, bind_knot]; congr 1; funext l; exact anyK_eq' _ some _
  | .has f a => by
      simp only [neg, evC, lacksV, hasV, bind_knot]; congr 1; funext l; exact allK_ne' _ some _
  | .lacks f a => by
      simp only [neg, evC, lacksV, hasV, bind_knot]; congr 1; funext l; exact anyK_eq' _ some _
  | .all cs => by simp only [neg, evC, negL_sound env db o r cs, de_morgan_all]
  | .any cs => by simp only [neg, evC, negL_sound env db o r cs, de_morgan_any]
theorem negL_sound (env : Env) (db : DB F R) (o r : Rec F) :
    ∀ cs : List (Cond F R), evL env db o r (negL cs) = (evL env db o r cs).map knot
  | [] => rfl
  | c :: cs => by simp only [negL, evL, List.map_cons, neg_sound env db o r c, negL_sound env db o r cs]
end

/-- NOT over `all` is `any` over the NOTs, on Cond3's judge. -/
theorem not_all_is_any_not (env : Env) (db : DB F R) (o r : Rec F) (cs : List (Cond F R)) :
    knot (evC env db o r (.all cs)) = evC env db o r (.any (negL cs)) := by
  simp only [evC, negL_sound, de_morgan_all]

/-- The SQL of `neg c` is the Kleene NOT of the Go judge of `c`. -/
theorem compile_not_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv)
    (c : Cond F R) (r : Rec F) : sql3 db o r (compile senv (neg c)) = knot (evC env db o r c) := by
  rw [compile_faithful db o env senv hA, neg_sound]

/-- A NOT read two-valued: NULL is "not TRUE", so its NOT is TRUE. -/
def not2 (x : Option Bool) : Option Bool := some (x != some true)

/-- Control: `not (f = 1)` on a record whose `f` is NULL: z0 gives NULL (an allow row closes), the two-valued NOT
gives TRUE (it admits). -/
theorem not_two_valued_opens :
    let c : Cond Unit Unit := .cmp .eq (.col ()) (.lit 1)
    let r : Rec Unit := ⟨fun _ => none, fun _ => none⟩
    evC [] (fun _ => []) r r (neg c) = none ∧ not2 (evC [] (fun _ => []) r r c) = some true := by
  simp [neg, evC, evE, cmpV, not2]

end NotCond3

/-! ## Part 2: sets -/

/-- A set term: a constructor, or a set value of two terms. -/
inductive STm (α : Type)
  | set (es : List (El α))
  | union (a b : STm α)
  | meet (a b : STm α)
  | diff (a b : STm α)

variable {α : Type} [DecidableEq α]

/-- NULL in, NULL out (Go), and the `CASE WHEN a IS NULL OR b IS NULL THEN NULL ELSE … END` guard (SQL). -/
def lift2 {β : Type} (f : List β → List β → List β) : Option (List β) → Option (List β) → Option (List β)
  | some a, some b => some (f a b)
  | _, _ => none

def gv : STm α → Option (List α)
  | .set es => mk es
  | .union a b => lift2 (· ++ ·) (gv a) (gv b)
  | .meet a b => lift2 (fun x y => x.filter (· ∈ y)) (gv a) (gv b)
  | .diff a b => lift2 (fun x y => x.filter (· ∉ y)) (gv a) (gv b)

/-- The SQL twin: `a || b`, `INTERSECT`, `EXCEPT` over `unnest` (NULL elements not distinct), each guarded. -/
def sv : STm α → SArr α
  | .set es => sqlMk (es.map El.toS)
  | .union a b => lift2 (· ++ ·) (sv a) (sv b)
  | .meet a b => lift2 (fun x y => (x.filter (· ∈ y)).dedup) (sv a) (sv b)
  | .diff a b => lift2 (fun x y => (x.filter (· ∉ y)).dedup) (sv a) (sv b)

/-- A SQL array and a Go set agree: both NULL, or the same members and no NULL element. -/
def Same : SArr α → Option (List α) → Prop
  | none, none => True
  | some l, some m => ∀ x, x ∈ l ↔ ∃ v ∈ m, x = some v
  | _, _ => False

omit [DecidableEq α] in
lemma same_map (g : Option (List α)) : Same (g.map (·.map some)) g := by
  rcases g with _ | m
  · trivial
  · intro x; simp [eq_comm]

omit [DecidableEq α] in
lemma some_mem {l : List (Option α)} {m : List α} (h : ∀ x, x ∈ l ↔ ∃ v ∈ m, x = some v) (v : α) :
    some v ∈ l ↔ v ∈ m := by
  rw [h]; simp

theorem same_sv : ∀ t : STm α, Same (sv t) (gv t)
  | .set es => by simp only [sv, gv]; rw [sqlMk_toS]; exact same_map _
  | .union a b => by
      have ha := same_sv a; have hb := same_sv b
      simp only [sv, gv]
      rcases hs : sv a with _ | l1 <;> rcases hg : gv a with _ | m1 <;> rw [hs, hg] at ha <;>
        rcases hs' : sv b with _ | l2 <;> rcases hg' : gv b with _ | m2 <;> rw [hs', hg'] at hb <;>
        simp only [lift2, Same] at *
      intro x; simp only [List.mem_append]; constructor
      · rintro (h | h)
        · obtain ⟨v, hv, rfl⟩ := (ha x).1 h; exact ⟨v, Or.inl hv, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := (hb x).1 h; exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ((ha _).2 ⟨v, hv, rfl⟩)
        · exact Or.inr ((hb _).2 ⟨v, hv, rfl⟩)
  | .meet a b => by
      have ha := same_sv a; have hb := same_sv b
      simp only [sv, gv]
      rcases hs : sv a with _ | l1 <;> rcases hg : gv a with _ | m1 <;> rw [hs, hg] at ha <;>
        rcases hs' : sv b with _ | l2 <;> rcases hg' : gv b with _ | m2 <;> rw [hs', hg'] at hb <;>
        simp only [lift2, Same] at *
      intro x; simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨v, hv, rfl⟩ := (ha x).1 h1
        exact ⟨v, ⟨hv, (some_mem hb v).1 h2⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hv2⟩, rfl⟩
        exact ⟨(ha _).2 ⟨v, hv, rfl⟩, (some_mem hb v).2 hv2⟩
  | .diff a b => by
      have ha := same_sv a; have hb := same_sv b
      simp only [sv, gv]
      rcases hs : sv a with _ | l1 <;> rcases hg : gv a with _ | m1 <;> rw [hs, hg] at ha <;>
        rcases hs' : sv b with _ | l2 <;> rcases hg' : gv b with _ | m2 <;> rw [hs', hg'] at hb <;>
        simp only [lift2, Same] at *
      intro x; simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨v, hv, rfl⟩ := (ha x).1 h1
        exact ⟨v, ⟨hv, fun h => h2 ((some_mem hb v).2 h)⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hv2⟩, rfl⟩
        exact ⟨(ha _).2 ⟨v, hv, rfl⟩, fun h => hv2 ((some_mem hb v).1 h)⟩

/-! ### Predicates -/

/-- Go's `subset`. -/
def subG : Option (List α) → Option (List α) → Option Bool
  | some a, some b => some (a.all fun x => decide (x ∈ b))
  | _, _ => none

/-- PostgreSQL's `a <@ b`: strict; a NULL element is never contained. -/
def pgSub : SArr α → SArr α → Option Bool
  | some a, some b => some (a.all fun x => x.isSome && decide (x ∈ b))
  | _, _ => none

inductive SP (α : Type)
  | inter (a b : STm α)
  | sub (a b : STm α)
  | sup (a b : STm α)
  | eq (a b : STm α)
  | ne (a b : STm α)
  | not (p : SP α)
  | all (ps : List (SP α))
  | any (ps : List (SP α))

mutual
def goP : SP α → Option Bool
  | .inter a b => inter (gv a) (gv b)
  | .sub a b => subG (gv a) (gv b)
  | .sup a b => subG (gv b) (gv a)
  | .eq a b => kAnd (subG (gv a) (gv b)) (subG (gv b) (gv a))
  | .ne a b => knot (kAnd (subG (gv a) (gv b)) (subG (gv b) (gv a)))
  | .not p => knot (goP p)
  | .all ps => allK (goPL ps)
  | .any ps => anyK (goPL ps)
def goPL : List (SP α) → List (Option Bool)
  | [] => []
  | p :: ps => goP p :: goPL ps
end

mutual
/-- PostgreSQL: `&&`, `<@`, `@>`, `a <@ b AND a @> b`, its `NOT`, `NOT`, `AND`, `OR`. -/
def sqlP : SP α → Option Bool
  | .inter a b => pgOv (sv a) (sv b)
  | .sub a b => pgSub (sv a) (sv b)
  | .sup a b => pgSub (sv b) (sv a)
  | .eq a b => sAnd [pgSub (sv a) (sv b), pgSub (sv b) (sv a)]
  | .ne a b => knot (sAnd [pgSub (sv a) (sv b), pgSub (sv b) (sv a)])
  | .not p => knot (sqlP p)
  | .all ps => sAnd (sqlPL ps)
  | .any ps => sOr (sqlPL ps)
def sqlPL : List (SP α) → List (Option Bool)
  | [] => []
  | p :: ps => sqlP p :: sqlPL ps
end

lemma pgOv_eq (a b : List (Option α)) :
    pgOv (some a) (some b) = some (a.any fun x => x.isSome && decide (x ∈ b)) := by
  simp only [pgOv, Option.some.injEq]
  congr 1; funext x; rcases x <;> simp

lemma ov_same {s1 s2 : SArr α} {g1 g2 : Option (List α)} (h1 : Same s1 g1) (h2 : Same s2 g2) :
    pgOv s1 s2 = inter g1 g2 := by
  rcases s1 with _ | l1 <;> rcases g1 with _ | m1 <;> rcases s2 with _ | l2 <;> rcases g2 with _ | m2 <;>
    (try simp only [Same] at h1 h2) <;> try rfl
  rw [pgOv_eq]; simp only [inter, Option.some.injEq]; apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, -, hx2⟩
    obtain ⟨v, hv, rfl⟩ := (h1 x).1 hx
    exact ⟨v, hv, (some_mem h2 v).1 hx2⟩
  · rintro ⟨v, hv, hv2⟩
    exact ⟨some v, (h1 _).2 ⟨v, hv, rfl⟩, rfl, (some_mem h2 v).2 hv2⟩

lemma sub_same {s1 s2 : SArr α} {g1 g2 : Option (List α)} (h1 : Same s1 g1) (h2 : Same s2 g2) :
    pgSub s1 s2 = subG g1 g2 := by
  rcases s1 with _ | l1 <;> rcases g1 with _ | m1 <;> rcases s2 with _ | l2 <;> rcases g2 with _ | m2 <;>
    (try simp only [Same] at h1 h2) <;> try rfl
  simp only [pgSub, subG, Option.some.injEq]; apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · intro h v hv
    obtain ⟨-, hx⟩ := h _ ((h1 _).2 ⟨v, hv, rfl⟩)
    exact (some_mem h2 v).1 hx
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := (h1 x).1 hx
    exact ⟨⟨v, rfl⟩, (some_mem h2 v).2 (h v hv)⟩

lemma kAnd_some (a b : Bool) : kAnd (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

lemma kAnd_none_none : kAnd none none = none := rfl

lemma sAnd_pair (a b : Option Bool) : sAnd [a, b] = kAnd a b := by
  rw [sAnd_eq]; rcases b with _ | _ | _ <;> rcases a with _ | _ | _ <;> rfl

mutual
/-- Every set predicate equals its SQL twin, NULL included. -/
theorem pred_twin : ∀ p : SP α, sqlP p = goP p
  | .inter a b => by simp only [sqlP, goP]; exact ov_same (same_sv a) (same_sv b)
  | .sub a b => by simp only [sqlP, goP]; exact sub_same (same_sv a) (same_sv b)
  | .sup a b => by simp only [sqlP, goP]; exact sub_same (same_sv b) (same_sv a)
  | .eq a b => by
      simp only [sqlP, goP, sAnd_pair, sub_same (same_sv a) (same_sv b), sub_same (same_sv b) (same_sv a)]
  | .ne a b => by
      simp only [sqlP, goP, sAnd_pair, sub_same (same_sv a) (same_sv b), sub_same (same_sv b) (same_sv a)]
  | .not p => by simp only [sqlP, goP, pred_twin p]
  | .all ps => by simp only [sqlP, goP, predL_twin ps, sAnd_eq]
  | .any ps => by simp only [sqlP, goP, predL_twin ps, sOr_eq]
theorem predL_twin : ∀ ps : List (SP α), sqlPL ps = goPL ps
  | [] => rfl
  | p :: ps => by simp only [sqlPL, goPL, pred_twin p, predL_twin ps]
end

/-! ### `size` -/

/-- Go's `size`: the number of distinct members. -/
def sizeG (g : Option (List α)) : Option ℕ := g.map fun l => l.dedup.length

/-- `CASE WHEN a IS NULL THEN NULL ELSE cardinality(ARRAY(SELECT DISTINCT unnest(a))) END`. -/
def sizeS (s : SArr α) : Option ℕ := s.map fun l => l.dedup.length

lemma size_same {s : SArr α} {g : Option (List α)} (h : Same s g) : sizeS s = sizeG g := by
  rcases s with _ | l <;> rcases g with _ | m <;> (try simp only [Same] at h) <;> try rfl
  simp only [sizeS, sizeG, Option.map_some, Option.some.injEq]
  have hf : l.toFinset = (m.map some).toFinset := by
    ext x; simp only [List.mem_toFinset, h x, List.mem_map]; constructor <;> rintro ⟨v, hv, e⟩ <;> exact ⟨v, hv, e.symm⟩
  rw [← List.card_toFinset, hf, List.card_toFinset, List.dedup_map_of_injective (Option.some_injective α),
    List.length_map]

/-- `size` equals its SQL twin. -/
theorem size_twin (t : STm α) : sizeS (sv t) = sizeG (gv t) := size_same (same_sv t)

/-! ### NULL, the set laws, emptiness, De Morgan -/

/-- A set value is NULL exactly when an operand is. -/
theorem value_null_iff (a b : STm α) :
    (gv (.union a b) = none ↔ gv a = none ∨ gv b = none) ∧
    (gv (.meet a b) = none ↔ gv a = none ∨ gv b = none) ∧
    (gv (.diff a b) = none ↔ gv a = none ∨ gv b = none) := by
  simp only [gv]; rcases gv a <;> rcases gv b <;> simp [lift2]

/-- An atom is NULL exactly when an operand is: a deny row fires, an allow row closes. -/
theorem atom_null_iff (a b : STm α) :
    (goP (.inter a b) = none ↔ gv a = none ∨ gv b = none) ∧
    (goP (.sub a b) = none ↔ gv a = none ∨ gv b = none) ∧
    (goP (.eq a b) = none ↔ gv a = none ∨ gv b = none) ∧
    (goP (.ne a b) = none ↔ gv a = none ∨ gv b = none) := by
  simp only [goP]; rcases gv a <;> rcases gv b <;> simp [inter, subG, kAnd_some, kAnd_none_none, knot]

theorem mem_union (a b : STm α) (la lb : List α) (ha : gv a = some la) (hb : gv b = some lb) (x : α) :
    ∃ l, gv (.union a b) = some l ∧ (x ∈ l ↔ x ∈ la ∨ x ∈ lb) := by
  simp [gv, ha, hb, lift2]

theorem mem_meet (a b : STm α) (la lb : List α) (ha : gv a = some la) (hb : gv b = some lb) (x : α) :
    ∃ l, gv (.meet a b) = some l ∧ (x ∈ l ↔ x ∈ la ∧ x ∈ lb) := by
  simp [gv, ha, hb, lift2]

theorem mem_diff (a b : STm α) (la lb : List α) (ha : gv a = some la) (hb : gv b = some lb) (x : α) :
    ∃ l, gv (.diff a b) = some l ∧ (x ∈ l ↔ x ∈ la ∧ x ∉ lb) := by
  simp [gv, ha, hb, lift2]

theorem subset_iff (a b : STm α) (la lb : List α) (ha : gv a = some la) (hb : gv b = some lb) :
    goP (.sub a b) = some true ↔ ∀ x ∈ la, x ∈ lb := by
  simp [goP, subG, ha, hb]

theorem eq_iff (a b : STm α) (la lb : List α) (ha : gv a = some la) (hb : gv b = some lb) :
    goP (.eq a b) = some true ↔ ∀ x, x ∈ la ↔ x ∈ lb := by
  simp only [goP, subG, ha, hb, kAnd_true_iff, Option.some.injEq, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

/-- `eq []` is TRUE exactly for the known empty set, and it is `NOT (x intersects x)`. -/
theorem eq_empty_iff (t : STm α) :
    (goP (.eq t (.set [])) = some true ↔ gv t = some []) ∧
    goP (.eq t (.set [])) = knot (inter (gv t) (gv t)) := by
  have he : gv (.set [] : STm α) = some [] := by simp [gv, mk]
  simp only [goP, he]
  rcases gv t with _ | (_ | ⟨y, ys⟩) <;> simp [subG, kAnd, knot, inter]

/-- De Morgan for set predicates. -/
theorem pred_de_morgan (ps : List (SP α)) : goP (.not (.all ps)) = goP (.any (ps.map .not)) := by
  have h : ∀ ps : List (SP α), goPL (ps.map .not) = (goPL ps).map knot := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, goPL, goP, ih]
  simp only [goP, h, de_morgan_all]

/-! ## Witnesses and controls -/

theorem witness :
    let a : STm ℕ := .set [.many (some [1, 2, 2])]
    let b : STm ℕ := .set [.many (some [2, 3])]
    let n : STm ℕ := .set [.one none]
    sv (.union a b) = some [some 1, some 2, some 2, some 2, some 3] ∧ sv (.meet a b) = some [some 2] ∧
    sv (.diff a b) = some [some 1] ∧ sv (.union a n) = none ∧
    goP (.inter a b) = some true ∧ goP (.sub a b) = some false ∧ goP (.sub (.meet a b) b) = some true ∧
    goP (.eq a (.union (.meet a b) (.diff a b))) = some true ∧ goP (.ne a b) = some true ∧
    goP (.sub a n) = none ∧ sqlP (.eq a (.union (.meet a b) (.diff a b))) = some true ∧
    sqlP (.sub n a) = none ∧ sizeS (sv a) = some 2 ∧ sizeG (gv n) = none := by
  decide

/-- PostgreSQL's array `=` (Go's list equality) counts order and duplicates. -/
theorem array_eq_breaks :
    let a : STm ℕ := .set [.many (some [1, 2])]
    let b : STm ℕ := .set [.many (some [2, 1, 1])]
    goP (.eq a b) = some true ∧ sv a ≠ sv b ∧ gv a ≠ gv b := by
  decide

/-- `cardinality(a)` counts duplicates. -/
theorem size_dups_breaks :
    let a : STm ℕ := .set [.many (some [1, 1])]
    sizeG (gv a) = some 1 ∧ (sv a).map List.length = some 2 := by
  decide

/-- Without the `CASE`: `a || NULL` is `a`, INTERSECT over `unnest(NULL)` is `{}`, the size of NULL is 0. -/
theorem unguarded_breaks :
    let a : SArr ℕ := some [some 1]
    let n : SArr ℕ := none
    gv (.union (.set [.many (some [1])]) (.set [.one none])) = none ∧ some ((a.getD []) ++ (n.getD [])) = a ∧
    gv (.meet (.set [.many (some [1])]) (.set [.one none])) = none ∧
      some (((a.getD []).filter (· ∈ n.getD [])).dedup) = some [] ∧
    sizeG (gv (.set [.one (none : Option ℕ)])) = none ∧ some ((n.getD []).dedup.length) = some 0 := by
  decide

end Z0laws.SetTheory

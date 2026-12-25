import Mathlib.Tactic

/-!
# Compile: a list equals the filter of the check, over SQL's three-valued truth (round table 22, `compile_faithful`)

A Rule answers a condition on records (a scope: an AND of filters, with `z0.Any` an OR, as a bounded tree). A list
runs it as a SQL `WHERE`; a get, a write and the memory store judge one record with a check in Go. The two must agree
on every record, NULL fields included (docs/round-table-22/algebra.md section 4: a two-valued check disagreed with
SQLite in 4,471 of 27,000 random authorities; an empty `IN` must be FALSE even for NULL; PostgreSQL 18 agrees:
`NULL = ANY('{}')` is false). The ruling that follows: no `Not` in core, conditions are positive only.

Model. A record maps each field to a value or NULL (`none`). `Cond` is z0's condition language: an equality, a
membership in a list (`In`), AND, OR; there is no NOT. `check` is the Go check, two-valued: a NULL matches no atom.
`SExpr` is SQL's boolean expression with NOT, and `sql3` its three-valued (Kleene) truth, with PostgreSQL's
`x = ANY('{}')` false even when `x` is NULL. `compile` is the translation of a condition to SQL; `sqlRows` keeps a
row when its `WHERE` is TRUE (FALSE and UNKNOWN both drop it).

Law. `compile_faithful`: for every condition and every list of records, the rows SQL keeps are exactly the records
the Go check accepts, in the same order; `In` over an empty list is FALSE in SQL for every record, NULL included; the
compiled expression holds no NOT. Part 2 (the empty `IN`) is not a law: it is the model's assumption about
PostgreSQL, read off `sql3`'s definition and checked on PostgreSQL 18 (`NULL = ANY('{}')` is false); part 3 holds
by construction of `compile`. The work is in `sql3_compile`: a positive condition is TRUE in three-valued logic
exactly when the two-valued check says so, because a NULL makes an atom UNKNOWN and UNKNOWN propagates through AND
and OR without ever turning TRUE. Non-vacuity: `faithful_witness` (a NULL row and a non-matching row dropped, a
matching one kept, on both sides).

Controls: `not_breaks_faithful` (a NOT in the language, with its two-valued check: `NOT (unit = 1)` lets a NULL unit
in where SQL drops it), `empty_in_matches_all` (a Go check that reads `In(f, [])` as "no restriction" lets every
record in while SQL keeps none), `null_as_zero` (a Go check that reads a NULL as the zero value: `unit = 0` lets a NULL
unit in where SQL leaves it UNKNOWN).

What it does NOT say: that z0's Go compiler is `compile` (a storetest property must compare the memory store and
PostgreSQL on random trees: the risk is the Go, round-table-22/fit.md section 1); anything about `Ne`, `Exists`,
sorting, paging or the bounds on the tree's size; anything with NOT (the controls show why NOT is out); anything of
the values' own comparison (equality of values is exact here; collation and numeric types are not modeled).

The world the Go must make true: the SQL emitted for `In(f, [])` is FALSE (`f = ANY('{}')`, or the literal), never
an omitted clause; the Go check and the memory store read a NULL (a missing or nil value) as matching no atom, never
as Go's zero value; the two-valued scope language modelled here (`Cond`) has no NOT: the three-valued `{"not": …}`
of 18.20 is a `Cond3` condition, judged by Kleene logic and compiled by its own twin (`Intersects`), and never reaches
this language.
-/

namespace Z0laws.Compile

abbrev Fld := Nat
abbrev Val := Nat
/-- A record: each field holds a value or NULL. -/
abbrev Rec := Fld → Option Val

/-- z0's condition: positive only (no NOT). -/
inductive Cond
  | eq (f : Fld) (v : Val)
  | isIn (f : Fld) (vs : List Val)
  | and (p q : Cond)
  | or (p q : Cond)

/-- The Go check, two-valued: a NULL matches no atom. -/
def check : Cond → Rec → Bool
  | .eq f v, r => decide (r f = some v)
  | .isIn f vs, r => match r f with
    | some x => decide (x ∈ vs)
    | none => false
  | .and p q, r => check p r && check q r
  | .or p q, r => check p r || check q r

/-- SQL's boolean expression. -/
inductive SExpr
  | eq (f : Fld) (v : Val)
  | isIn (f : Fld) (vs : List Val)
  | and (a b : SExpr)
  | or (a b : SExpr)
  | not (a : SExpr)

/-- Kleene AND and OR (`none` is UNKNOWN). -/
def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- SQL's three-valued truth; `x = ANY('{}')` is FALSE even for a NULL `x` (PostgreSQL 18). -/
def sql3 : SExpr → Rec → Option Bool
  | .eq f v, r => (r f).map fun x => decide (x = v)
  | .isIn f vs, r => if vs = [] then some false else (r f).map fun x => decide (x ∈ vs)
  | .and a b, r => kand (sql3 a r) (sql3 b r)
  | .or a b, r => kor (sql3 a r) (sql3 b r)
  | .not a, r => (sql3 a r).map (!·)

/-- The translation of a condition to SQL. -/
def compile : Cond → SExpr
  | .eq f v => .eq f v
  | .isIn f vs => .isIn f vs
  | .and p q => .and (compile p) (compile q)
  | .or p q => .or (compile p) (compile q)

/-- The rows a `WHERE` keeps: those where it is TRUE. -/
def sqlRows (e : SExpr) (rows : List Rec) : List Rec := rows.filter fun r => sql3 e r = some true

/-- No NOT anywhere in an expression. -/
def notFree : SExpr → Bool
  | .eq .. | .isIn .. => true
  | .and a b | .or a b => notFree a && notFree b
  | .not _ => false

theorem kand_true {a b : Option Bool} : kand a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kand]

theorem kor_true {a b : Option Bool} : kor a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kor]

/-- A positive condition is TRUE in three-valued logic exactly when the two-valued check accepts. -/
theorem sql3_compile (p : Cond) (r : Rec) : sql3 (compile p) r = some true ↔ check p r = true := by
  induction p with
  | eq f v => cases h : r f <;> simp [sql3, compile, check, h]
  | isIn f vs =>
    by_cases hv : vs = []
    · subst hv; cases h : r f <;> simp [sql3, compile, check, h]
    · cases h : r f <;> simp [sql3, compile, check, h, hv]
  | and p q ihp ihq => simp [sql3, compile, check, kand_true, ihp, ihq]
  | or p q ihp ihq => simp [sql3, compile, check, kor_true, ihp, ihq]

theorem notFree_compile (p : Cond) : notFree (compile p) = true := by
  induction p <;> simp_all [compile, notFree]

/-- Rule: "a list equals the filter of the check, over SQL's three-valued logic; an empty IN is FALSE even for NULL;
no NOT in core". -/
theorem compile_faithful (p : Cond) (rows : List Rec) :
    sqlRows (compile p) rows = rows.filter (check p) ∧
    (∀ f r, sql3 (.isIn f []) r = some false) ∧
    notFree (compile p) = true := by
  refine ⟨?_, fun f r => by simp [sql3], notFree_compile p⟩
  unfold sqlRows
  congr 1
  funext r
  by_cases h : check p r = true
  · simp [h, (sql3_compile p r).2 h]
  · have : ¬ sql3 (compile p) r = some true := fun h' => h ((sql3_compile p r).1 h')
    simp [h, this]

/-! ## Witnesses and controls (field 0 is `unit`, 1 is `amount`) -/

def north : Rec := fun f => if f = 0 then some 1 else some 500
def south : Rec := fun f => if f = 0 then some 2 else some 500
def noUnit : Rec := fun f => if f = 0 then none else some 500

/-- Non-vacuity: `unit = 1 AND amount IN (500, 900)` keeps the north order and drops the south one and the one with a
NULL unit, on both sides. -/
theorem faithful_witness :
    sqlRows (compile (.and (.eq 0 1) (.isIn 1 [500, 900]))) [north, south, noUnit] = [north] ∧
    [north, south, noUnit].filter (check (.and (.eq 0 1) (.isIn 1 [500, 900]))) = [north] := by
  constructor <;> rfl

/-- A language with NOT, and its two-valued check. -/
inductive CondN
  | eq (f : Fld) (v : Val)
  | not (p : CondN)

def checkN : CondN → Rec → Bool
  | .eq f v, r => decide (r f = some v)
  | .not p, r => !checkN p r

def compileN : CondN → SExpr
  | .eq f v => .eq f v
  | .not p => .not (compileN p)

/-- Control (no NOT): "`NOT (unit = 1)`: the two-valued check lets the record with a NULL unit in, SQL drops it". -/
theorem not_breaks_faithful :
    sqlRows (compileN (.not (.eq 0 1))) [noUnit] = [] ∧
    [noUnit].filter (checkN (.not (.eq 0 1))) = [noUnit] := by
  constructor <;> rfl

/-- A Go check that reads an empty `In` as "no restriction". -/
def checkE : Cond → Rec → Bool
  | .isIn _ [], _ => true
  | p, r => check p r

/-- Control (empty IN): "with `In(unit, [])` read as no restriction the check lets every record in; SQL keeps none". -/
theorem empty_in_matches_all :
    sqlRows (compile (.isIn 0 [])) [north, noUnit] = [] ∧
    [north, noUnit].filter (checkE (.isIn 0 [])) = [north, noUnit] := by
  constructor <;> rfl

/-- A Go check that reads a NULL as the zero value. -/
def checkZ : Cond → Rec → Bool
  | .eq f v, r => decide ((r f).getD 0 = v)
  | p, r => check p r

/-- Control (NULL is no value): "with a NULL read as 0, `unit = 0` lets the record with a NULL unit in; SQL drops it". -/
theorem null_as_zero :
    sqlRows (compile (.eq 0 0)) [noUnit] = [] ∧ [noUnit].filter (checkZ (.eq 0 0)) = [noUnit] := by
  constructor <;> rfl

end Z0laws.Compile

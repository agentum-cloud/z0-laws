import Mathlib.Tactic

/-!
# ValueBounds: a value table is bounded by its bytes and its reads, counted at save (item P29; output terms)

The rule: "a value table is bounded the way a permission table is: by the 256 KiB
document plus the reads its rows make, counted at save. It no longer has a 64-row cap." The law: the byte bound plus
the per-table read bound, counted at save, bound the work of `value` at run time; a table that passes the save check
never makes more reads at run time than the bound allows, whatever its row count.

This is a COST model. What a row means (its three values, aggregates, lists, FIRST and PRIORITY) is `Cond3`'s; here a
condition keeps only what decides the work: which nodes survive the bind, and which of them read core.

Model (z0's `internal/decision`).
* A condition `C` is a tree of: a constant (`lit`, three-valued), a value the request gives (`given i`: a caller
  input of the table's `Params`, or a `$request`/`$actor` fact; a literal at run time), a computed input
  (`inp i`, `$input.i`), a READ of core (`agg w`: an aggregate, an `exists`, a `values` or a `path` list, a subquery
  whose `where` is `w`), and `all`, `any`, `not`.
* A row's output may be a term of the inputs (`outs`; a literal output is `lit none`). A term node is `op`
  (arithmetic or a built-in), whose bind computes two constants (`fOp`). An output term is computed on its bound tree
  (`outRun`): a constant reads nothing, else at most one store call per distinct read, carrying its nodes. Which rows'
  outputs are computed is any sublist `S` of the rows (FIRST: the winner; PRIORITY: those it ranks); `work` is
  `value`'s work plus theirs.
* The table's computed inputs `ins` are inlined in order (`expand`, `subst`): input `i` may name inputs before it;
  a name past the list is NULL (save refuses it). This is `withRelated(env, cat, e.computed)` with
  `env.Inputs = e.computed` in `Evaluator.row` (evaluate.go:524): an input's aggregate is a node of the row's tree.
* `bind ρ` is the bind and fold of `rowTri` (eval.go:212): a `given` becomes its literal, an `all` with a FALSE child
  is FALSE, an `any` with a TRUE child TRUE, a TRUE child of an `all` and a FALSE child of an `any` drop, a group of
  constants is a constant; a read stays a read (its `where` bound inside).
* `rowRun st c`: a bound row that is a constant reads nothing; else it asks the store whether the record meets it,
  then whether it meets its negation (`triOn`, eval.go:259): one or two `Reader.List` calls ("statements" below),
  each carrying the residual tree.
  The store `st` is any function. A statement's cost is its distinct reads (`aggsF`, a `Finset`: a read written twice
  in one tree is asked once, as `Expr.Canon` and the hoisted lateral do) and its nodes (`size`).
* `value t ρ st` (evaluate.go:597) judges EVERY row in order (no early exit) and gives each row's three values. Which
  row wins (FIRST, PRIORITY, the default) reads nothing more and is `Cond3`'s; only the cost is a law here. `cost`
  sums, over the rows, the rows judged, the statements, the reads and the nodes of the bound rows.
* The save check (`saveOK`): the document's bytes at most `MaxBytes` = 262,144 (`condition.MaxBytes`), the distinct
  reads of each row's `when` and of each of its output terms as WRITTEN (every computed input inlined, a caller input or a fact a name, never a value; nested
  reads counted; correlated or not) summed over the rows with no dedup across rows, at most `MaxAggs` = 16
  (`model.MaxScopeAggregates`), and the nodes of every row that reads, each copy counted, summed, at most
  `MaxNodes` = 327 (`model.MaxScopeNodes`). Neither is `ScopeCount`'s nor `Plan.Worst`'s count. The old check (`oldSaveOK`): the bytes and at most 64 rows.
* A row's encoding is at least `RowMin` = 26 bytes (`{"key":"a","then":{"o":0}}`: `key` and `then` are required, a
  `then` holds every output), and the rows' encodings are disjoint parts of the document (`docBytes` sums them: a
  LOWER bound of the document's length, so the Go's `len(data) ≤ MaxBytes` implies `docBytes ≤ MaxBytes`).

Laws.
* `value_work_bounded`: for a well-formed table that passes `saveOK`, for every caller input and fact `ρ`, every
  store `st` and every choice `S` of the rows whose output terms are computed: the rows judged are at most `MaxBytes / RowMin` = 10,082, and the `List` calls, the reads and the
  nodes of the bound rows are at most 32, 32 and 654: none depends on the row count. `sql_bounded`: with one `Members`
  query per read, at most 64 SQL round trips; with the `Unless` and `id eq` nodes, at most 750 nodes sent. `work_cost_le` is the general form (each at most twice
  the count at save; `value_cost_le` and `when_cost_le` the `when`s alone) and `bind_aggs_card`, `bind_size`, `bind_noagg` its three facts about the bind.
* `literal_rows_read_nothing`: a table whose rows and outputs read nothing makes no statement, whatever its size.
* Witness `tax_output_saves` (`(gross - 10000) * 0.2 + 1500` over `gross = sum(amount)`: 2 reads at save, 3 at
  run time when the row wins); control `output_escapes_count` (the earlier count, `when`s only: one row whose
  output holds 33 reads passes it and makes 33 statements; one row whose output reads a computed input holding 33
  reads passes it, a count of the outputs without inlining sees 0, and it makes 33 reads when it wins, under FIRST).
  The count sums the outputs of every row, though FIRST computes one row's: sound, stricter than needed.

Non-vacuity: `thousand_literal_rows_save` (`tLit 1000`, 1,000 literal rows: saved, refused by the old cap, no read);
`bound_reached` (16 one-read rows: saved, and a store that answers "no" twice makes exactly 32 statements and reads:
the factor 2 is needed and the bound is reached); `nested_reads_count` (an input reading an earlier input counts 2).

Controls: `row_cap_without_reads_exceeds` (64 one-read rows pass the old check, make 128 statements and reads, and
`saveOK` refuses them); `zero_literal_dedup_undercounts` (counting each row's distinct reads after binding the caller
inputs to the zero literals that `Inputs` holds at save lets 16 rows pass that make 64 reads at run time; counted as
written they are 32 and refused); `inputs_not_inlined_undercounts` (counting each row as written without inlining its
computed inputs sees 0 reads in 64 rows `$input.n > 0` that make 128 reads at run time); `null_fact_dedup_undercounts`
(the same with the facts bound to NULL, as `worstRows` does); `go_counters_undercount` (`ScopeCount`'s correlated
count is 0 and `Worst`'s union over the rows is 1 on 64 rows sharing one read, which make 128 reads);
`nodes_clause_needed` (one row with 1 read and 332 nodes fails `saveOK` by its nodes alone and sends 664 nodes).

Not modelled: what a row means and which row wins (`Cond3`), an output term's value (`ValueOut`); the document's
bytes are those the save measured, the run re-check must use the same encoder (Go-must); a store error, which ends `value` early (fewer reads); the Go-side work of
binding a literal row (its inlined inputs are shared values, bounded by the inputs' own checks at save); the planning
cost of one statement beyond its nodes and reads; the version's lookup and the caller's gets in `evaluate`.

The world the Go must make true: the save check counts the bytes and the reads as `work` does, and `value` makes
at most the reads it counts.
-/

namespace Z0laws.ValueBounds

/-! ## Conditions, inputs, the bind -/

/-- A condition of a value-table row, as a cost model sees it. -/
inductive C where
  | lit (b : Option Bool)
  | given (i : ℕ)
  | inp (i : ℕ)
  | agg (w : C)
  | all (a b : C)
  | any (a b : C)
  | not (a : C)
  /-- A term node: arithmetic or a built-in applied, in a value table's output term. A unary built-in has a
  literal second child; `split_part` nests two. -/
  | op (a b : C)
  deriving DecidableEq, Repr, Inhabited

/-- Put the inlined inputs `E` in place of `$input.i`; a name past the list is NULL. -/
def subst (E : List C) : C → C
  | .lit b => .lit b
  | .given i => .given i
  | .inp i => E.getD i (.lit none)
  | .agg w => .agg (subst E w)
  | .all a b => .all (subst E a) (subst E b)
  | .any a b => .any (subst E a) (subst E b)
  | .not a => .not (subst E a)
  | .op a b => .op (subst E a) (subst E b)

/-- The computed inputs inlined in order: input `k` sees the inputs before it. -/
def expandAux : List C → List C → List C
  | acc, [] => acc
  | acc, e :: es => expandAux (acc ++ [subst acc e]) es

def expand (ins : List C) : List C := expandAux [] ins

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

/-- The fold of an `all` of two bound children. -/
def fAll : C → C → C
  | .lit (some false), _ => .lit (some false)
  | _, .lit (some false) => .lit (some false)
  | .lit (some true), b => b
  | a, .lit (some true) => a
  | .lit a, .lit b => .lit (kand a b)
  | a, b => .all a b

/-- The fold of an `any` of two bound children. -/
def fAny : C → C → C
  | .lit (some true), _ => .lit (some true)
  | _, .lit (some true) => .lit (some true)
  | .lit (some false), b => b
  | a, .lit (some false) => a
  | .lit a, .lit b => .lit (kor a b)
  | a, b => .any a b

def fNot : C → C
  | .lit b => .lit (b.map (!·))
  | a => .not a

/-- The fold of a term node: two constants are computed at bind (`walker.arith`, `closedCall`); its value is not a
cost, so the model keeps `lit none`. -/
def fOp : C → C → C
  | .lit _, .lit _ => .lit none
  | a, b => .op a b

/-- The bind of `rowTri`: the request's values become literals, the constants fold, a read stays a read. -/
def bind (ρ : ℕ → Option Bool) : C → C
  | .lit b => .lit b
  | .given i => .lit (ρ i)
  | .inp _ => .lit none
  | .agg w => .agg (bind ρ w)
  | .all a b => fAll (bind ρ a) (bind ρ b)
  | .any a b => fAny (bind ρ a) (bind ρ b)
  | .not a => fNot (bind ρ a)
  | .op a b => fOp (bind ρ a) (bind ρ b)

/-- The distinct reads of a tree, nested ones included. -/
def aggsF : C → Finset C
  | .agg w => insert (.agg w) (aggsF w)
  | .all a b => aggsF a ∪ aggsF b
  | .any a b => aggsF a ∪ aggsF b
  | .not a => aggsF a
  | .op a b => aggsF a ∪ aggsF b
  | _ => ∅

/-- The nodes of a tree. -/
def size : C → ℕ
  | .agg w => 1 + size w
  | .all a b => 1 + size a + size b
  | .any a b => 1 + size a + size b
  | .not a => 1 + size a
  | .op a b => 1 + size a + size b
  | _ => 1

def isLit : C → Bool
  | .lit _ => true
  | _ => false

/-! ## The table and `value` -/

structure Row where
  /-- the row's condition as written (an absent `when` is `lit (some true)`) -/
  when : C
  /-- the bytes of the row's encoding in the document -/
  bytes : ℕ
  /-- the row's output terms as written (DMN output entries); a literal output is `lit none` -/
  outs : List C
  deriving Inhabited

structure Table where
  ins : List C
  rows : List Row

/-- A row's condition with every computed input inlined. -/
def inl (t : Table) (r : Row) : C := subst (expand t.ins) r.when

structure Cost where
  rows : ℕ
  stmts : ℕ
  aggs : ℕ
  nodes : ℕ

/-- One row judged on its bound tree `c`: a constant reads nothing; else `triOn`, one or two statements. -/
def rowRun (st : C → Bool) (c : C) : Option Bool × Cost :=
  match c with
  | .lit b => (b, ⟨1, 0, 0, 0⟩)
  | c =>
    if st c then (some true, ⟨1, 1, (aggsF c).card, size c⟩)
    else if st (.not c) then (some false, ⟨1, 2, 2 * (aggsF c).card, 2 * size c⟩)
    else (none, ⟨1, 2, 2 * (aggsF c).card, 2 * size c⟩)

/-- Every row judged, in order. -/
def judged (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) : List (Option Bool × Cost) :=
  t.rows.map fun r => rowRun st (bind ρ (inl t r))

def cost (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) : Cost :=
  let js := judged t ρ st
  ⟨(js.map (·.2.rows)).sum, (js.map (·.2.stmts)).sum, (js.map (·.2.aggs)).sum, (js.map (·.2.nodes)).sum⟩

/-- `value` of evaluate.go:597: every row's three-valued answer, in order, and what they cost. Which row wins (FIRST,
PRIORITY, the default) is `Cond3`'s `firstD` and `prioD`, and reads nothing more: it is not restated here. -/
def value (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) : List (Option Bool) × Cost :=
  ((judged t ρ st).map (·.1), cost t ρ st)

/-! ## The save check -/

def MaxBytes : ℕ := 262144
def MaxAggs : ℕ := 16
def MaxNodes : ℕ := 327
def RowMin : ℕ := 26

def docBytes (t : Table) : ℕ := (t.rows.map Row.bytes).sum

/-- The distinct reads of each row as written, its `when` and each output term with every computed input inlined,
summed over the rows and the outputs (an output term's reads are the row's too). -/
def readAggs (t : Table) : ℕ :=
  (t.rows.map fun r => (aggsF (inl t r)).card + (r.outs.map fun o => (aggsF (subst (expand t.ins) o)).card).sum).sum

/-- The nodes of every `when` and every output term that reads, summed. -/
def readNodes (t : Table) : ℕ :=
  (t.rows.map fun r => (if aggsF (inl t r) = ∅ then 0 else size (inl t r)) +
    (r.outs.map fun o => if aggsF (subst (expand t.ins) o) = ∅ then 0 else size (subst (expand t.ins) o)).sum).sum

/-- The parts of the count: the rows' `when`s (the whole earlier count) and their outputs. -/
def wAggs (t : Table) : ℕ := (t.rows.map fun r => (aggsF (inl t r)).card).sum
def wNodes (t : Table) : ℕ := (t.rows.map fun r => if aggsF (inl t r) = ∅ then 0 else size (inl t r)).sum
def oAggs (t : Table) : ℕ := (t.rows.map fun r => (r.outs.map fun o => (aggsF (subst (expand t.ins) o)).card).sum).sum
def oNodes (t : Table) : ℕ :=
  (t.rows.map fun r => (r.outs.map fun o =>
    if aggsF (subst (expand t.ins) o) = ∅ then 0 else size (subst (expand t.ins) o)).sum).sum

lemma readAggs_split (t : Table) : readAggs t = wAggs t + oAggs t := by
  simp [readAggs, wAggs, oAggs, List.sum_map_add]

lemma readNodes_split (t : Table) : readNodes t = wNodes t + oNodes t := by
  simp [readNodes, wNodes, oNodes, List.sum_map_add]

/-- What the JSON reader gives: every row's encoding is at least `RowMin` bytes. -/
def WellFormed (t : Table) : Prop := ∀ r ∈ t.rows, RowMin ≤ r.bytes

def saveOK (t : Table) : Prop := docBytes t ≤ MaxBytes ∧ readAggs t ≤ MaxAggs ∧ readNodes t ≤ MaxNodes

/-- Today's check: the bytes and at most 64 rows, no read counted. -/
def oldSaveOK (t : Table) : Prop := docBytes t ≤ MaxBytes ∧ t.rows.length ≤ 64

/-! ## Facts about the bind -/

lemma fAll_cases (a b : C) : (∃ x, fAll a b = .lit x) ∨ fAll a b = a ∨ fAll a b = b ∨ fAll a b = .all a b := by
  unfold fAll; split <;> simp_all

lemma fAny_cases (a b : C) : (∃ x, fAny a b = .lit x) ∨ fAny a b = a ∨ fAny a b = b ∨ fAny a b = .any a b := by
  unfold fAny; split <;> simp_all

lemma fNot_cases (a : C) : (∃ x, fNot a = .lit x) ∨ fNot a = .not a := by
  unfold fNot; split <;> simp_all

lemma fOp_cases (a b : C) : (∃ x, fOp a b = .lit x) ∨ fOp a b = .op a b := by
  unfold fOp; split <;> simp_all

lemma fAll_aggs (a b : C) : aggsF (fAll a b) ⊆ aggsF a ∪ aggsF b := by
  rcases fAll_cases a b with ⟨x, h⟩ | h | h | h <;> rw [h] <;> simp [aggsF]

lemma fAny_aggs (a b : C) : aggsF (fAny a b) ⊆ aggsF a ∪ aggsF b := by
  rcases fAny_cases a b with ⟨x, h⟩ | h | h | h <;> rw [h] <;> simp [aggsF]

lemma fNot_aggs (a : C) : aggsF (fNot a) ⊆ aggsF a := by
  rcases fNot_cases a with ⟨x, h⟩ | h <;> rw [h] <;> simp [aggsF]

lemma fOp_aggs (a b : C) : aggsF (fOp a b) ⊆ aggsF a ∪ aggsF b := by
  rcases fOp_cases a b with ⟨x, h⟩ | h <;> rw [h] <;> simp [aggsF]

lemma size_pos (c : C) : 1 ≤ size c := by cases c <;> simp [size] <;> omega

lemma fAll_size (a b : C) : size (fAll a b) ≤ 1 + size a + size b := by
  rcases fAll_cases a b with ⟨x, h⟩ | h | h | h <;> rw [h] <;> first | omega | (simp only [size]; omega)

lemma fAny_size (a b : C) : size (fAny a b) ≤ 1 + size a + size b := by
  rcases fAny_cases a b with ⟨x, h⟩ | h | h | h <;> rw [h] <;> first | omega | (simp only [size]; omega)

lemma fNot_size (a : C) : size (fNot a) ≤ 1 + size a := by
  rcases fNot_cases a with ⟨x, h⟩ | h <;> rw [h] <;> simp [size]

lemma fOp_size (a b : C) : size (fOp a b) ≤ 1 + size a + size b := by
  rcases fOp_cases a b with ⟨x, h⟩ | h <;> rw [h] <;> first | omega | (simp only [size]; omega)

/-- Every read the bound tree asks is the bind of a read the tree as written asks. -/
theorem bind_aggs (ρ : ℕ → Option Bool) : ∀ c : C, aggsF (bind ρ c) ⊆ (aggsF c).image (bind ρ)
  | .lit _ => by simp [bind, aggsF]
  | .given _ => by simp [bind, aggsF]
  | .inp _ => by simp [bind, aggsF]
  | .agg w => by
      intro x hx
      simp only [bind, aggsF, Finset.mem_insert] at hx
      simp only [aggsF, Finset.image_insert, Finset.mem_insert]
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (bind_aggs ρ w hx)
  | .all a b => by
      refine (fAll_aggs _ _).trans ?_
      simp only [aggsF, Finset.image_union]
      exact Finset.union_subset_union (bind_aggs ρ a) (bind_aggs ρ b)
  | .any a b => by
      refine (fAny_aggs _ _).trans ?_
      simp only [aggsF, Finset.image_union]
      exact Finset.union_subset_union (bind_aggs ρ a) (bind_aggs ρ b)
  | .not a => (fNot_aggs _).trans (bind_aggs ρ a)
  | .op a b => by
      refine (fOp_aggs _ _).trans ?_
      simp only [aggsF, Finset.image_union]
      exact Finset.union_subset_union (bind_aggs ρ a) (bind_aggs ρ b)

/-- The bind never adds a read: its distinct reads are at most the tree's as written. -/
theorem bind_aggs_card (ρ : ℕ → Option Bool) (c : C) : (aggsF (bind ρ c)).card ≤ (aggsF c).card :=
  (Finset.card_le_card (bind_aggs ρ c)).trans Finset.card_image_le

/-- The bind never grows a tree. -/
theorem bind_size (ρ : ℕ → Option Bool) : ∀ c : C, size (bind ρ c) ≤ size c
  | .lit _ => by simp [bind, size]
  | .given _ => by simp [bind, size]
  | .inp _ => by simp [bind, size]
  | .agg w => by simpa [bind, size] using bind_size ρ w
  | .all a b => (fAll_size _ _).trans (by simp only [size]; have := bind_size ρ a; have := bind_size ρ b; omega)
  | .any a b => (fAny_size _ _).trans (by simp only [size]; have := bind_size ρ a; have := bind_size ρ b; omega)
  | .not a => (fNot_size _).trans (by simp only [size]; have := bind_size ρ a; omega)
  | .op a b => (fOp_size _ _).trans (by simp only [size]; have := bind_size ρ a; have := bind_size ρ b; omega)

lemma fAll_lit (x y : Option Bool) : ∃ z, fAll (.lit x) (.lit y) = .lit z := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [fAll]

lemma fAny_lit (x y : Option Bool) : ∃ z, fAny (.lit x) (.lit y) = .lit z := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [fAny]

lemma fOp_lit (x y : Option Bool) : ∃ z, fOp (.lit x) (.lit y) = .lit z := ⟨none, rfl⟩

/-- A tree that reads nothing binds to a constant: it makes no statement. -/
theorem bind_noagg (ρ : ℕ → Option Bool) : ∀ c : C, aggsF c = ∅ → ∃ b, bind ρ c = .lit b
  | .lit b, _ => ⟨b, rfl⟩
  | .given i, _ => ⟨ρ i, rfl⟩
  | .inp _, _ => ⟨none, rfl⟩
  | .agg w, h => by simp [aggsF] at h
  | .all a b, h => by
      simp only [aggsF, Finset.union_eq_empty] at h
      obtain ⟨x, hx⟩ := bind_noagg ρ a h.1
      obtain ⟨y, hy⟩ := bind_noagg ρ b h.2
      simp only [bind, hx, hy]; exact fAll_lit x y
  | .any a b, h => by
      simp only [aggsF, Finset.union_eq_empty] at h
      obtain ⟨x, hx⟩ := bind_noagg ρ a h.1
      obtain ⟨y, hy⟩ := bind_noagg ρ b h.2
      simp only [bind, hx, hy]; exact fAny_lit x y
  | .not a, h => by
      obtain ⟨x, hx⟩ := bind_noagg ρ a h
      exact ⟨x.map (!·), by simp [bind, hx, fNot]⟩
  | .op a b, h => by
      simp only [aggsF, Finset.union_eq_empty] at h
      obtain ⟨x, hx⟩ := bind_noagg ρ a h.1
      obtain ⟨y, hy⟩ := bind_noagg ρ b h.2
      simp only [bind, hx, hy]; exact fOp_lit x y

/-! ## The work of one row -/

lemma rowRun_rows (st : C → Bool) (c : C) : (rowRun st c).2.rows = 1 := by
  unfold rowRun; split
  · rfl
  · split_ifs <;> rfl

/-- One row's statements, reads and nodes are at most twice its count at save. -/
theorem row_cost_le (ρ : ℕ → Option Bool) (st : C → Bool) (c : C) :
    (rowRun st (bind ρ c)).2.stmts ≤ 2 * (aggsF c).card ∧
    (rowRun st (bind ρ c)).2.aggs ≤ 2 * (aggsF c).card ∧
    (rowRun st (bind ρ c)).2.nodes ≤ 2 * (if aggsF c = ∅ then 0 else size c) := by
  have hc := bind_aggs_card ρ c
  have hs := bind_size ρ c
  by_cases h0 : aggsF c = ∅
  · obtain ⟨b, hb⟩ := bind_noagg ρ c h0
    simp [hb, rowRun, h0]
  · have h1 : 1 ≤ (aggsF c).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    simp only [h0, ite_false]
    unfold rowRun; split
    · simp
    · split_ifs <;> simp only <;> omega

lemma sum_le_sum_map {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma sum_map_mul {α : Type} (l : List α) (f : α → ℕ) : (l.map fun a => 2 * f a).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-! ## The law -/

/-- The rows' `when`s: `value` judges each row once, and its statements, reads and nodes are each at most twice what
the save counted of the `when`s. -/
theorem when_cost_le (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) :
    (value t ρ st).2.rows = t.rows.length ∧
    (value t ρ st).2.stmts ≤ 2 * wAggs t ∧
    (value t ρ st).2.aggs ≤ 2 * wAggs t ∧
    (value t ρ st).2.nodes ≤ 2 * wNodes t := by
  simp only [value, cost, judged, List.map_map, wAggs, wNodes]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ∀ r ∈ t.rows, ((·.2.rows) ∘ fun r => rowRun st (bind ρ (inl t r))) r = 1 := fun r _ => rowRun_rows _ _
    rw [List.map_congr_left this]; simp
  · rw [← sum_map_mul]; exact sum_le_sum_map _ _ _ fun r _ => (row_cost_le ρ st _).1
  · rw [← sum_map_mul]; exact sum_le_sum_map _ _ _ fun r _ => (row_cost_le ρ st _).2.1
  · rw [← sum_map_mul]; exact sum_le_sum_map _ _ _ fun r _ => (row_cost_le ρ st _).2.2

/-- The general form for the `when`s: at most twice the whole count. -/
theorem value_cost_le (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) :
    (value t ρ st).2.rows = t.rows.length ∧
    (value t ρ st).2.stmts ≤ 2 * readAggs t ∧
    (value t ρ st).2.aggs ≤ 2 * readAggs t ∧
    (value t ρ st).2.nodes ≤ 2 * readNodes t := by
  have := when_cost_le t ρ st
  rw [readAggs_split, readNodes_split]
  omega

/-! ## Output terms -/

/-- One output term computed on its bound tree `c`: a constant (a literal, or a closed term computed at bind) reads
nothing; else at most one store call per distinct read of the bound term (`Reader.Aggregate` or `Members`; one statement
for the whole term costs less), carrying the term's nodes. No row is judged. -/
def outRun (c : C) : Cost :=
  match c with
  | .lit _ => ⟨0, 0, 0, 0⟩
  | c => ⟨0, (aggsF c).card, (aggsF c).card, size c⟩

/-- The output terms of the rows `S` computed, each bound by `ρ` with the computed inputs inlined. `S` is any choice:
FIRST computes the winner's outputs, PRIORITY those it ranks. -/
def outCost (t : Table) (ρ : ℕ → Option Bool) (S : List Row) : Cost :=
  ⟨0,
   (S.map fun r => (r.outs.map fun o => (outRun (bind ρ (subst (expand t.ins) o))).stmts).sum).sum,
   (S.map fun r => (r.outs.map fun o => (outRun (bind ρ (subst (expand t.ins) o))).aggs).sum).sum,
   (S.map fun r => (r.outs.map fun o => (outRun (bind ρ (subst (expand t.ins) o))).nodes).sum).sum⟩

/-- `value`'s whole work: every row judged, and the output terms of the rows `S` computed. -/
def work (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) (S : List Row) : Cost :=
  ⟨(value t ρ st).2.rows, (value t ρ st).2.stmts + (outCost t ρ S).stmts,
   (value t ρ st).2.aggs + (outCost t ρ S).aggs, (value t ρ st).2.nodes + (outCost t ρ S).nodes⟩

/-- One output term's statements and reads are at most its distinct reads at save, its nodes at most its nodes at save
when it reads, and nothing when it reads nothing. -/
lemma outRun_le (ρ : ℕ → Option Bool) (c : C) :
    (outRun (bind ρ c)).stmts ≤ (aggsF c).card ∧ (outRun (bind ρ c)).aggs ≤ (aggsF c).card ∧
    (outRun (bind ρ c)).nodes ≤ (if aggsF c = ∅ then 0 else size c) := by
  have hc := bind_aggs_card ρ c
  have hs := bind_size ρ c
  by_cases h0 : aggsF c = ∅
  · obtain ⟨b, hb⟩ := bind_noagg ρ c h0
    simp [hb, outRun, h0]
  · simp only [h0, ite_false]
    unfold outRun; split
    · simp
    · exact ⟨hc, hc, hs⟩

lemma sum_sublist_le {α : Type} {l₁ l₂ : List α} (h : l₁.Sublist l₂) (f : α → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

/-- The outputs of any rows of the table cost at most what the save counted of all the outputs. -/
lemma outCost_le (t : Table) (ρ : ℕ → Option Bool) (S : List Row) (hS : S.Sublist t.rows) :
    (outCost t ρ S).stmts ≤ oAggs t ∧ (outCost t ρ S).aggs ≤ oAggs t ∧ (outCost t ρ S).nodes ≤ oNodes t := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (sum_le_sum_map _ _ _ fun r _ => sum_le_sum_map _ _ _ fun o _ => (outRun_le ρ _).1)
      (sum_sublist_le hS _)
  · exact le_trans (sum_le_sum_map _ _ _ fun r _ => sum_le_sum_map _ _ _ fun o _ => (outRun_le ρ _).2.1)
      (sum_sublist_le hS _)
  · exact le_trans (sum_le_sum_map _ _ _ fun r _ => sum_le_sum_map _ _ _ fun o _ => (outRun_le ρ _).2.2)
      (sum_sublist_le hS _)

/-- The general form: `value` judges each row once, and with the output terms of any rows computed, its
statements, reads and nodes are each at most twice what the save counted, `when`s and outputs together. -/
theorem work_cost_le (t : Table) (ρ : ℕ → Option Bool) (st : C → Bool) (S : List Row) (hS : S.Sublist t.rows) :
    (work t ρ st S).rows = t.rows.length ∧
    (work t ρ st S).stmts ≤ 2 * readAggs t ∧
    (work t ρ st S).aggs ≤ 2 * readAggs t ∧
    (work t ρ st S).nodes ≤ 2 * readNodes t := by
  have hw := when_cost_le t ρ st
  have ho := outCost_le t ρ S hS
  rw [readAggs_split, readNodes_split]
  simp only [work]
  omega

/-- The rows of a well-formed table are bounded by its bytes. -/
theorem rows_le_bytes (t : Table) (hw : WellFormed t) : RowMin * t.rows.length ≤ docBytes t := by
  have := sum_le_sum_map t.rows (fun _ => RowMin) Row.bytes hw
  simpa [docBytes, mul_comm] using this

/-- **P29**, with output terms. A well-formed value table that passes the save check (bytes; reads and nodes of
every `when` and every output term, the computed inputs inlined) is judged by `value`, with the output terms of any of
its rows computed, for every caller input, fact and store, in at most 10,082 rows, 32 statements, 32 reads and 654
nodes: bounds that do not depend on its row count. -/
theorem value_work_bounded (t : Table) (hw : WellFormed t) (hs : saveOK t) (ρ : ℕ → Option Bool) (st : C → Bool)
    (S : List Row) (hS : S.Sublist t.rows) :
    (work t ρ st S).rows ≤ MaxBytes / RowMin ∧
    (work t ρ st S).stmts ≤ 2 * MaxAggs ∧
    (work t ρ st S).aggs ≤ 2 * MaxAggs ∧
    (work t ρ st S).nodes ≤ 2 * MaxNodes := by
  obtain ⟨hr, hst, hag, hn⟩ := work_cost_le t ρ st S hS
  obtain ⟨hb, ha, hnd⟩ := hs
  have hrb := rows_le_bytes t hw
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [hr, Nat.le_div_iff_mul_le (by decide)]
  rw [mul_comm]; exact hrb.trans hb

/-- A table whose rows and outputs read nothing makes no statement and reads nothing, whatever its size and whatever
outputs are computed. -/
theorem literal_rows_read_nothing (t : Table) (h : readAggs t = 0) (ρ : ℕ → Option Bool) (st : C → Bool)
    (S : List Row) (hS : S.Sublist t.rows) :
    (work t ρ st S).stmts = 0 ∧ (work t ρ st S).aggs = 0 := by
  have := work_cost_le t ρ st S hS
  omega

/-- What the bound means in SQL. Each `List` call runs one statement, plus at most one `Members` query for each read it
carries: in a value table every `values` or `path` read is uncorrelated, and `laterals.bind` asks it before the main
statement; an output term's reads are each one call. So the SQL round trips are at most 64. Each statement also carries
`Unless(All(), ·)` and `id eq`, at most 3 nodes beyond the row's bound tree, so the nodes sent are at most 750. Neither
bound depends on the row count. -/
theorem sql_bounded (t : Table) (hw : WellFormed t) (hs : saveOK t) (ρ : ℕ → Option Bool) (st : C → Bool)
    (S : List Row) (hS : S.Sublist t.rows) :
    (work t ρ st S).stmts + (work t ρ st S).aggs ≤ 4 * MaxAggs ∧
    (work t ρ st S).nodes + 3 * (work t ρ st S).stmts ≤ 2 * MaxNodes + 6 * MaxAggs := by
  have := value_work_bounded t hw hs ρ st S hS
  omega

/-! ## Non-vacuity -/

/-- A literal row: `when` reads a caller input, `then` is a literal; 60 bytes. -/
def litRow : Row := ⟨.all (.given 0) (.lit (some true)), 60, []⟩

def tLit (n : ℕ) : Table := ⟨[], List.replicate n litRow⟩

lemma tLit_aggs (n : ℕ) : readAggs (tLit n) = 0 := by
  simp [readAggs, tLit, litRow, inl, expand, expandAux, subst, aggsF]

lemma tLit_nodes (n : ℕ) : readNodes (tLit n) = 0 := by
  simp [readNodes, tLit, litRow, inl, expand, expandAux, subst, aggsF]

lemma tLit_bytes (n : ℕ) : docBytes (tLit n) = n * 60 := by
  simp [docBytes, tLit, litRow]

lemma tLit_wf (n : ℕ) : WellFormed (tLit n) := by
  intro r hr; simp [tLit] at hr; simp [hr, litRow, RowMin]

/-- A price list of 1,000 literal rows saves, the old 64-row cap refuses it, and it reads nothing at run time. -/
theorem thousand_literal_rows_save :
    WellFormed (tLit 1000) ∧ saveOK (tLit 1000) ∧ ¬ oldSaveOK (tLit 1000) ∧
    ∀ ρ st S, S.Sublist (tLit 1000).rows → (work (tLit 1000) ρ st S).stmts = 0 ∧ (work (tLit 1000) ρ st S).aggs = 0 := by
  refine ⟨tLit_wf _, ⟨?_, ?_, ?_⟩, ?_, fun ρ st S hS => literal_rows_read_nothing _ (tLit_aggs _) ρ st S hS⟩
  · rw [tLit_bytes]; simp [MaxBytes]
  · simp [tLit_aggs, MaxAggs]
  · simp [tLit_nodes, MaxNodes]
  · rintro ⟨_, h⟩; simp only [tLit, List.length_replicate] at h; omega

/-- A row that reads once: `count(...) > 0` as one read node. -/
def readRow : Row := ⟨.agg (.lit (some true)), 60, []⟩

def tReads (n : ℕ) : Table := ⟨[], List.replicate n readRow⟩

lemma tReads_aggs (n : ℕ) : readAggs (tReads n) = n := by
  simp [readAggs, tReads, readRow, inl, expand, expandAux, subst, aggsF]

lemma tReads_cost (n : ℕ) :
    (value (tReads n) (fun _ => none) (fun _ => false)).2.stmts = 2 * n ∧
    (value (tReads n) (fun _ => none) (fun _ => false)).2.aggs = 2 * n := by
  simp [value, cost, judged, tReads, readRow, inl, expand, expandAux, subst, bind, rowRun, aggsF]
  omega

/-- 16 one-read rows save, and a store that answers "no" to both statements makes exactly 32 statements and 32 reads:
the bound is reached, and the factor 2 of `triOn` is needed. -/
theorem bound_reached :
    WellFormed (tReads 16) ∧ saveOK (tReads 16) ∧
    (value (tReads 16) (fun _ => none) (fun _ => false)).2.stmts = 2 * MaxAggs ∧
    (value (tReads 16) (fun _ => none) (fun _ => false)).2.aggs = 2 * MaxAggs := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr; simp [tReads] at hr; simp [hr, readRow, RowMin]
  · simp [docBytes, tReads, readRow, MaxBytes]
  · simp [tReads_aggs, MaxAggs]
  · simp [readNodes, tReads, readRow, inl, expand, expandAux, subst, aggsF, size, MaxNodes]
  · rw [(tReads_cost 16).1]; rfl
  · rw [(tReads_cost 16).2]; rfl

/-! ## Controls -/

/-- **Control.** Today's 64-row cap without a read count: 64 one-read rows pass it, and at run time make 128
statements and 128 reads, four times the bound; the save check with the reads refuses them. -/
theorem row_cap_without_reads_exceeds :
    WellFormed (tReads 64) ∧ oldSaveOK (tReads 64) ∧ ¬ saveOK (tReads 64) ∧
    (value (tReads 64) (fun _ => none) (fun _ => false)).2.stmts > 2 * MaxAggs ∧
    (value (tReads 64) (fun _ => none) (fun _ => false)).2.aggs > 2 * MaxAggs := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr; simp [tReads] at hr; simp [hr, readRow, RowMin]
  · simp [docBytes, tReads, readRow, MaxBytes]
  · simp [tReads]
  · rintro ⟨_, ha, _⟩; rw [tReads_aggs] at ha; simp [MaxAggs] at ha
  · rw [(tReads_cost 64).1]; simp [MaxAggs]
  · rw [(tReads_cost 64).2]; simp [MaxAggs]

/-- A row with two reads that differ only by a caller input: `count(x > $input.a) > 0 or count(x > $input.b) > 0`. -/
def twoRow : Row := ⟨.any (.agg (.given 0)) (.agg (.given 1)), 80, []⟩

def tTwo : Table := ⟨[], List.replicate 16 twoRow⟩

/-- The count a Go check would make by binding each row with the zero literals `Inputs` holds at save, then counting
its distinct reads. -/
def boundAggs (ρ₀ : ℕ → Option Bool) (t : Table) : ℕ := (t.rows.map fun r => (aggsF (bind ρ₀ (inl t r))).card).sum

def zeroAggs : Table → ℕ := boundAggs fun _ => some false

/-- **Control.** Counting a row's distinct reads after binding the caller inputs to zero literals merges reads that
differ at run time: 16 such rows count 16 and pass, and with `a ≠ b` they make 64 reads, twice the bound. Counted as
written they are 32 and refused. -/
theorem zero_literal_dedup_undercounts :
    zeroAggs tTwo ≤ MaxAggs ∧ ¬ saveOK tTwo ∧
    (value tTwo (fun i => if i = 0 then some true else some false) (fun _ => false)).2.aggs > 2 * MaxAggs := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zeroAggs, boundAggs, tTwo, twoRow, inl, expand, expandAux, subst, bind, fAny, aggsF, MaxAggs]
  · rintro ⟨_, ha, _⟩
    simp [readAggs, tTwo, twoRow, inl, expand, expandAux, subst, aggsF, MaxAggs] at ha
  · simp [value, cost, judged, tTwo, twoRow, inl, expand, expandAux, subst, bind, fAny, rowRun, aggsF, MaxAggs]

/-- A row that reads only through a computed input: `$input.n > 0`, input `n` = `count(...)`. -/
def tInp (n : ℕ) : Table := ⟨[.agg (.lit (some true))], List.replicate n ⟨.inp 0, 60, []⟩⟩

/-- The count a Go check would make on each row's tree as written, without inlining the computed inputs. -/
def rawAggs (t : Table) : ℕ := (t.rows.map fun r => (aggsF r.when).card).sum

/-- **Control.** Counting the rows without inlining the computed inputs sees no read in a row that reads through
`$input.n`: 64 such rows count 0 and pass, and make 128 reads at run time. Counted with the inputs inlined they
are 64 and refused. -/
theorem inputs_not_inlined_undercounts :
    rawAggs (tInp 64) = 0 ∧ ¬ saveOK (tInp 64) ∧
    (value (tInp 64) (fun _ => none) (fun _ => false)).2.aggs > 2 * MaxAggs := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rawAggs, tInp, aggsF]
  · rintro ⟨_, ha, _⟩
    simp [readAggs, tInp, inl, expand, expandAux, subst, aggsF, MaxAggs] at ha
  · simp [value, cost, judged, tInp, inl, expand, expandAux, subst, bind, rowRun, aggsF, MaxAggs]

/-- **Control.** The same with the facts: a count that binds the row with every fact NULL (`Facts{}`, as `worstRows`
does) merges `count(owner_id eq $actor.id)` and `count(owner_id eq $request.approval_request)` into one read (`given`
stands for a fact too). 16 such rows count 16 and pass, and make 64 reads at run time. -/
theorem null_fact_dedup_undercounts :
    boundAggs (fun _ => none) tTwo ≤ MaxAggs ∧ ¬ saveOK tTwo ∧
    (value tTwo (fun i => if i = 0 then some true else some false) (fun _ => false)).2.aggs > 2 * MaxAggs := by
  refine ⟨?_, (zero_literal_dedup_undercounts).2.1, (zero_literal_dedup_undercounts).2.2⟩
  simp [boundAggs, tTwo, twoRow, inl, expand, expandAux, subst, bind, fAny, aggsF, MaxAggs]

/-- The count over the UNION of all rows' reads, as `Plan.Worst` counts one tree with one `seen` map. -/
def crossAggs (t : Table) : ℕ := ((t.rows.map fun r => aggsF (inl t r)).foldr (· ∪ ·) ∅).card

/-- `ScopeCount`'s read count keeps only the reads that name the record judged. A value table judges no record
(`e.row` puts a nil record in hand), so none of its reads is: the count is 0. -/
def correlated (_ : C) : Bool := false

def corrAggs (t : Table) : ℕ := (((t.rows.map fun r => aggsF (inl t r)).foldr (· ∪ ·) ∅).filter
  fun c => correlated c).card

lemma union_replicate (S : Finset C) (n : ℕ) : (List.replicate (n + 1) S).foldr (· ∪ ·) ∅ = S := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Finset.union_self]

/-- **Control.** The two counters the Go already has, on 64 rows that share one read: `ScopeCount`'s correlated count
is 0, and `Worst`'s union over the rows is 1. Both pass, and the rows make 128 reads at run time, because `AskOnce`
is per `List` call, not per evaluate. The per-row sum is 64 and refuses them. -/
theorem go_counters_undercount :
    corrAggs (tReads 64) = 0 ∧ crossAggs (tReads 64) = 1 ∧ ¬ saveOK (tReads 64) ∧
    (value (tReads 64) (fun _ => none) (fun _ => false)).2.aggs > 2 * MaxAggs := by
  have hu : ((tReads 64).rows.map fun r => aggsF (inl (tReads 64) r)).foldr (· ∪ ·) ∅
      = aggsF (.agg (.lit (some true))) := by
    have : ((tReads 64).rows.map fun r => aggsF (inl (tReads 64) r))
        = List.replicate (63 + 1) (aggsF (.agg (.lit (some true)))) := by
      simp [tReads, readRow, inl, expand, expandAux, subst]
    rw [this, union_replicate]
  refine ⟨?_, ?_, (row_cap_without_reads_exceeds).2.2.1, (row_cap_without_reads_exceeds).2.2.2.2⟩
  · rw [corrAggs, hu]; simp [correlated]
  · rw [crossAggs, hu]; simp [aggsF]

/-- An input that reads an earlier computed input: `n = count(...)`, `m = count(... where y > $input.n)`; the row
is `$input.m > 0`. Its reads are 2: the nested one counts. -/
def tNest : Table := ⟨[.agg (.lit (some true)), .agg (.inp 0)], [⟨.inp 1, 60, []⟩]⟩

/-- A read nested in a read's `where` counts at save, and runs at run time. -/
theorem nested_reads_count :
    readAggs tNest = 2 ∧ (value tNest (fun _ => none) (fun _ => false)).2.aggs = 4 := by
  constructor
  · simp [readAggs, tNest, inl, expand, expandAux, subst, aggsF]
  · simp [value, cost, judged, tNest, inl, expand, expandAux, subst, bind, rowRun, aggsF]

/-- One read written `k + 1` times under `all`: 1 distinct read, `2 + 3k` nodes. -/
def rep : ℕ → C
  | 0 => .agg (.lit (some true))
  | k + 1 => .all (.agg (.lit (some true))) (rep k)

lemma rep_aggs (k : ℕ) : aggsF (rep k) = {.agg (.lit (some true))} := by
  induction k with
  | zero => simp [rep, aggsF]
  | succ k ih => simp [rep, aggsF, ih]

lemma rep_size (k : ℕ) : size (rep k) = 2 + 3 * k := by
  induction k with
  | zero => simp [rep, size]
  | succ k ih => simp [rep, size, ih]; ring

lemma rep_bind (ρ : ℕ → Option Bool) (k : ℕ) : bind ρ (rep k) = rep k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep, bind, ih]
    cases k <;> simp [rep, fAll]

lemma subst_rep (E : List C) (k : ℕ) : subst E (rep k) = rep k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep, subst, ih]

lemma rep_not_lit (k : ℕ) : isLit (rep k) = false := by cases k <;> rfl

lemma rowRun_no (c : C) (h : isLit c = false) :
    rowRun (fun _ => false) c = (none, ⟨1, 2, 2 * (aggsF c).card, 2 * size c⟩) := by
  cases c <;> simp_all [rowRun, isLit]

def tRep (k : ℕ) : Table := ⟨[], [⟨rep k, 4000, []⟩]⟩

lemma tRep_nodes (k : ℕ) : readNodes (tRep k) = 2 + 3 * k := by
  simp [readNodes, tRep, inl, expand, expandAux, rep_aggs, rep_size, subst_rep]

/-- **Control.** The nodes clause is needed: one row holding one read 111 times has 1 read, 332 nodes and 4,000 bytes,
so it fails `saveOK` by its nodes alone, and at run time its two statements carry 664 nodes, past 2 · 327. With 109
copies (326 nodes) it saves. -/
theorem nodes_clause_needed :
    docBytes (tRep 110) ≤ MaxBytes ∧ readAggs (tRep 110) ≤ MaxAggs ∧ ¬ saveOK (tRep 110) ∧
    (value (tRep 110) (fun _ => none) (fun _ => false)).2.nodes > 2 * MaxNodes ∧ saveOK (tRep 108) := by
  refine ⟨by simp [docBytes, tRep, MaxBytes], ?_, ?_, ?_, ⟨by simp [docBytes, tRep, MaxBytes], ?_, ?_⟩⟩
  · simp [readAggs, tRep, inl, expand, expandAux, subst_rep, rep_aggs, MaxAggs]
  · rintro ⟨_, _, hn⟩; rw [tRep_nodes] at hn; simp [MaxNodes] at hn
  · simp only [value, cost, judged, tRep, inl, expand, expandAux, subst_rep, rep_bind, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [rowRun_no _ (rep_not_lit _), rep_size]; simp [MaxNodes]
  · simp [readAggs, tRep, inl, expand, expandAux, subst_rep, rep_aggs, MaxAggs]
  · rw [tRep_nodes]; simp [MaxNodes]

/-! ## Output terms: witness and controls -/

/-- The example's output `(gross - 10000) * 0.2 + 1500` as a cost tree: three term nodes over `$input.0`. -/
def taxOut : C := .op (.op (.op (.inp 0) (.lit none)) (.lit none)) (.lit none)

/-- `gross` is the computed input `sum(amount)` (one read); row 1 is `gross > 10000` with the term output, row 2
`true` with the literal output 0. -/
def taxRow : Row := ⟨.inp 0, 120, [taxOut]⟩
def tTax : Table := ⟨[.agg (.lit (some true))], [taxRow, ⟨.lit (some true), 40, [.lit none]⟩]⟩

/-- Witness: the term output's read counts at save (2 reads: the `when`'s and the output's), the table saves, and
when row 1 wins on a store that answers "no" twice it makes 3 statements and 3 reads: 2 for the `when`, 1 for the
output. -/
theorem tax_output_saves :
    WellFormed tTax ∧ saveOK tTax ∧ readAggs tTax = 2 ∧
    (work tTax (fun _ => none) (fun _ => false) [taxRow]).stmts = 3 ∧
    (work tTax (fun _ => none) (fun _ => false) [taxRow]).aggs = 3 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr; simp [tTax, taxRow] at hr; rcases hr with rfl | rfl <;> simp [RowMin]
  · simp [docBytes, tTax, taxRow, MaxBytes]
  · simp [readAggs, tTax, taxRow, taxOut, inl, expand, expandAux, subst, aggsF, MaxAggs]
  · simp [readNodes, tTax, taxRow, taxOut, inl, expand, expandAux, subst, aggsF, size, MaxNodes]
  · simp [readAggs, tTax, taxRow, taxOut, inl, expand, expandAux, subst, aggsF]
  · simp [work, value, cost, judged, outCost, tTax, taxRow, taxOut, inl, expand, expandAux, subst, bind, fOp, rowRun,
      outRun, aggsF]
  · simp [work, value, cost, judged, outCost, tTax, taxRow, taxOut, inl, expand, expandAux, subst, bind, fOp, rowRun,
      outRun, aggsF]

/-- The save check of z0-laws cda0e47eca: the bytes and the reads and nodes of the rows' `when`s only. -/
def whenSaveOK (t : Table) : Prop := docBytes t ≤ MaxBytes ∧ wAggs t ≤ MaxAggs ∧ wNodes t ≤ MaxNodes

/-- A chain of `k + 1` reads, each nested in the next one's `where`: `k + 1` distinct reads. -/
def chain : ℕ → C
  | 0 => .agg (.lit (some true))
  | k + 1 => .agg (chain k)

lemma size_aggs_le : ∀ (x c : C), c ∈ aggsF x → size c ≤ size x
  | .agg w, c, h => by
      simp only [aggsF, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_refl _
      · have := size_aggs_le w c h; simp only [size]; omega
  | .all a b, c, h => by
      simp only [aggsF, Finset.mem_union] at h
      rcases h with h | h
      · have := size_aggs_le a c h; simp only [size]; omega
      · have := size_aggs_le b c h; simp only [size]; omega
  | .any a b, c, h => by
      simp only [aggsF, Finset.mem_union] at h
      rcases h with h | h
      · have := size_aggs_le a c h; simp only [size]; omega
      · have := size_aggs_le b c h; simp only [size]; omega
  | .op a b, c, h => by
      simp only [aggsF, Finset.mem_union] at h
      rcases h with h | h
      · have := size_aggs_le a c h; simp only [size]; omega
      · have := size_aggs_le b c h; simp only [size]; omega
  | .not a, c, h => by simp only [aggsF] at h; have := size_aggs_le a c h; simp only [size]; omega
  | .lit _, c, h => by simp [aggsF] at h
  | .given _, c, h => by simp [aggsF] at h
  | .inp _, c, h => by simp [aggsF] at h

lemma chain_aggs (k : ℕ) : (aggsF (chain k)).card = k + 1 := by
  induction k with
  | zero => simp [chain, aggsF]
  | succ k ih =>
      have hn : chain (k + 1) ∉ aggsF (chain k) := fun h => by
        have := size_aggs_le _ _ h; simp only [chain, size] at this; omega
      simp only [chain] at hn ⊢
      rw [aggsF, Finset.card_insert_of_notMem hn, ih]

lemma chain_bind (ρ : ℕ → Option Bool) (k : ℕ) : bind ρ (chain k) = chain k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chain, bind, ih]

lemma chain_subst (E : List C) (k : ℕ) : subst E (chain k) = chain k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chain, subst, ih]

lemma chain_size (k : ℕ) : size (chain k) = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chain, size, ih]; omega

/-- One row, `when` true, whose output term holds 33 distinct reads (`chain 32`, 34 nodes). -/
def outRow : Row := ⟨.lit (some true), 200, [chain 32]⟩
def tOut : Table := ⟨[], [outRow]⟩

/-- One row, `when` true, whose output `$input.0 * 2` reads only through the computed input `$input.0 = chain 32`
(FIRST: the winner's output alone). -/
def inRow : Row := ⟨.lit (some true), 60, [.op (.inp 0) (.lit none)]⟩
def tOutInp : Table := ⟨[chain 32], [inRow]⟩

/-- The count of the outputs as written, without inlining the computed inputs. -/
def rawOutAggs (t : Table) : ℕ := (t.rows.map fun r => (r.outs.map fun o => (aggsF o).card).sum).sum

/-- **Control** ("a term output escapes the read count"). Counting only the `when`s, as the check of cda0e47eca does:
(1) one row whose output holds 33 reads passes it, is refused by `saveOK`, and when it wins (FIRST) its output alone
makes 33 statements and reads, past 32; (2) one row whose output reads `$input.0`, a computed input holding 33 reads,
passes it, and so does a count of the outputs without inlining the input (0), while `saveOK` refuses it; when it wins
(FIRST) its output makes 33 reads. -/
theorem output_escapes_count :
    whenSaveOK tOut ∧ ¬ saveOK tOut ∧
      (work tOut (fun _ => none) (fun _ => false) [outRow]).stmts > 2 * MaxAggs ∧
      (work tOut (fun _ => none) (fun _ => false) [outRow]).aggs > 2 * MaxAggs ∧
    whenSaveOK tOutInp ∧ rawOutAggs tOutInp = 0 ∧ ¬ saveOK tOutInp ∧
      (work tOutInp (fun _ => none) (fun _ => false) [inRow]).aggs > 2 * MaxAggs := by
  have hc : (aggsF (chain 32)).card = 33 := chain_aggs 32
  have hop : (aggsF (C.op (chain 32) (.lit none))).card = 33 := by simp [aggsF, hc]
  have hi : subst (expand [chain 32]) (.op (.inp 0) (.lit none)) = .op (chain 32) (.lit none) := by
    simp [expand, expandAux, subst, chain_subst]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [docBytes, tOut, outRow, MaxBytes]
  · simp [wAggs, tOut, outRow, inl, expand, expandAux, subst, aggsF]
  · simp [wNodes, tOut, outRow, inl, expand, expandAux, subst, aggsF]
  · rintro ⟨_, ha, _⟩
    simp only [readAggs, tOut, outRow, inl, expand, expandAux, subst, chain_subst, hc, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, aggsF, Finset.card_empty] at ha
    simp [MaxAggs] at ha
  · simp only [work, value, cost, judged, outCost, tOut, outRow, inl, expand, expandAux, subst, chain_subst, bind,
      chain_bind, rowRun, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : (outRun (chain 32)).stmts = 33 := by
      rw [show chain 32 = .agg (chain 31) from rfl]; simp only [outRun]; rw [← show chain 32 = .agg (chain 31) from rfl, hc]
    rw [this]; simp [MaxAggs]
  · simp only [work, value, cost, judged, outCost, tOut, outRow, inl, expand, expandAux, subst, chain_subst, bind,
      chain_bind, rowRun, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : (outRun (chain 32)).aggs = 33 := by
      rw [show chain 32 = .agg (chain 31) from rfl]; simp only [outRun]; rw [← show chain 32 = .agg (chain 31) from rfl, hc]
    rw [this]; simp [MaxAggs]
  · simp [docBytes, tOutInp, inRow, MaxBytes]
  · simp [wAggs, tOutInp, inRow, inl, expand, expandAux, subst, aggsF]
  · simp [wNodes, tOutInp, inRow, inl, expand, expandAux, subst, aggsF]
  · simp [rawOutAggs, tOutInp, inRow, aggsF]
  · rintro ⟨_, ha, _⟩
    simp only [readAggs, tOutInp, inRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi, hop] at ha
    simp [inl, subst, aggsF, MaxAggs] at ha
  · have hb : bind (fun _ => none) (C.op (chain 32) (.lit none)) = .op (chain 32) (.lit none) := by
      simp only [bind, chain_bind]; rfl
    simp only [work, value, cost, judged, outCost, tOutInp, inRow, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hi, hb]
    simp [inl, subst, bind, rowRun, outRun, hop, MaxAggs]

end Z0laws.ValueBounds

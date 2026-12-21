import Mathlib.Tactic
import Z0laws.Path

/-!
# Cond3: decision tables, one three-valued judge for a get and a list

Model. `V := ℚ`. A record maps a field to a value or NULL (empty), and a set field (`scopes`, `via`, `z0_writers`) to
a list of values or NULL. `DB := Res → List Rec`. Fact refs (`$request $actor $old $new`, `now`) and caller inputs
(`type`) are substituted by Bind before judging, so they are literals or NULL. An expression is a literal, NULL, a
field of the nearest row (`col`), a field of the record decided (`outer`, `$record.f`), an input `$input.i` (`inp i`,
by position), arithmetic, or an aggregate over the rows of a resource whose `where` is TRUE.

A table declares ordered named inputs; input `i` is an expression over the record, the context and the inputs before it
(a later one cannot be computed). Its rows read the inputs and the context. A value is computed, empty (NULL), or
cannot be computed (`evE : Option (Option ℚ)`, outer `none`): an aggregate other than `count` that meets a NULL cannot
be computed; `count` and `sum` of no row are 0; `min`, `max`, `mean`, `median` of no row cannot be computed; arithmetic carries the failure, NULL in gives NULL out, a division by
zero cannot be computed (a NULL divisor gives NULL), a division is truncated at 12 places. A comparison with an empty value or one that cannot be
computed is NULL; `eq null` (`isNull`) is TRUE on an empty value and NULL on one that cannot be computed.

A table: ordered rows `{when, out, fields}`, hit FIRST or PRIORITY, the output values in priority order, an optional
default. There is no result (refused) when a row that cannot be computed could change it. The list output `fields` is the
union over the TRUE rows of the winning value. Permission is data: output `effect`, order `[deny, allow]`, PRIORITY,
default deny.

Request lists: `$actor.via` of a present actor is bound as a list of literals (empty when direct); of an
absent actor it is NULL (`Intersects.viaFact`; eval.go) (`viaIn`, `viaNotIn`; laws
`via_in_spec`, `via_sql_agrees`, the section at the end).

Laws: `compile_faithful` (with `compileE_faithful`, `okS_faithful`: all three values, every tree, inputs inlined as
subqueries), `fold_sound`, `fold_closed`; `agg_meets_null`, `count_empty`, `empty_sum_zero`; `first_spec`, `unknown_before_refuses`,
`prio_spec`, `no_match_refuses_value`; `list_is_get` (for every table and value `v`, the SQL of "the result is v" keeps
exactly the records the judge gives `v`); for permission tables, as corollaries, `decide_spec`, `no_match_refuses`,
`deny_wins`, `unknown_refuses`, `unknown_allow_inert`. Controls: `empty_sum_sql_breaks`, `first_skip_breaks`,
`two_valued_deny_breaks`, `int_div_breaks`, `round_div_breaks`, `skip_null_breaks`, `is_null_breaks`,
`div_zero_breaks`. Witnesses: `empty_sum_story`, `other_lines_story`, `refund_story`, `fee_story`, `null_story`.

The empty sum. SQL of `sum(f)`: `CASE WHEN <no row errs> THEN CASE WHEN count(*) = count(f) THEN coalesce(sum(f), 0) END
END`, its "it can be computed" `<no row errs> AND count(*) = count(f)` (`okNN`); `min`, `max`, `mean`, `median` keep the
guard `count(*) = count(f) AND count(*) > 0` (`okAg`). A deny row `sum(x) gt L` with `L ≥ 0` over no matching record is
FALSE (`empty_sum_zero`, its docstring gives the argument). Assumed of z0, not proved: an aggregate of the judge reads
every live record of its resource, whatever the caller may read (the model's `db res` is the whole store); only then
does "no row matched" mean "no record exists". A flow value holds no aggregate (`FlowSteps.flowE`), so no flow law moves.
Go must test, in the judge and in its SQL (get and list agree): the empty sum is 0 over an empty table and over a table
holding only other records' rows, each `where` FALSE (`count_empty`, `empty_sum_zero`, `empty_sum_story`,
`other_lines_story`); a sum with a NULL member stays unknown (`agg_meets_null`, `skip_null_breaks`); `min`, `max`,
`mean`, `median` of no row stay unknown (`count_empty`); a sum over a store where a row's `where` errs (is NULL) stays
unknown (`where_unknown_refuses`, `other_lines_story`); the aggregate reads records the caller cannot read (the
assumption above).

Hoisted inputs: an input read twice or more is one `CROSS JOIN LATERAL (SELECT v, ok OFFSET 0)`;
`lateral_agrees`, `lateral_faithful`, `lateral_list_is_get` (the judge never reads the lateral columns: `avoids_evC`);
witness `lateral_witness` (`lRow_off`); controls `lateral_value_only_breaks`, `lateral_uncorrelated_breaks`, `lateral_order_free`,
`lateral_array_agg_breaks`. The NULL guard: `guard_decides`, witness `guard_witness`. Counting inputs once and the bounds are checks at save, no law.

Lists. An input is an expression or a list: `values` (`vals r f w`: the non-empty values of
field `f` over the rows of `r` whose `where` is TRUE) or `path` (`pathE`, `pathL`: `from`, a value or a list input, and
every ancestor along the edge `idf → par`; `Path.lean`). Two forms (`walk`): a self
edge walks every row of the store, soft-deleted ones included; a join resource (`idf` the child edge, `par` the parent
edge, `dl = some d`) walks only the link rows whose deletion mark `d` is empty. A list is read only by
`a in $input.i` and `a not_in $input.i` (`inL`, `notInL`), in a row or in any `where`. SQL:
`CASE WHEN ok THEN a = ANY(ARRAY(q)) END` and `<> ALL`, `q` the subquery (`SQ`). Depth: a
path walks at most `K` steps (`Path.pathK`); a node not yet seen at step `K + 1` makes it not computable, like a `from`
that cannot be computed. `down` (`dn`) walks the edge the other way (`pathEdges`). SQL: the level query
(`SQ.path`, `Path.levelCTE`: one row per level, the frontier and the result as arrays), its members `unnest(r)` of the
top row when `d <= K`, its "it can be computed" the `from`'s and `pathOk` (the top row's `d <= K`;
`Path.levelCTE_agrees`, `Path.level_agree`). Laws: `inL_spec`, `notInL_spec`
(three values), `values_spec`, `walk_edges_spec` (the edges each form walks), `pathEdges_spec` (the direction),
`path_input_spec`, `pathL_input_spec` (the list is the bounded walk; when it can be computed, the closure),
`path_from_fails`, `path_too_deep_fails`; `Path.path_stops` holds on every list of edges, so on both forms;
`compile_faithful` and `list_is_get` cover tables with lists, both forms, both directions, every `K`. Witnesses:
`folder_story`, `dept_story`, `down_story`, `path_too_deep_refuses` (a deny over a too-deep walk refuses where the
truncated walk would let the record through; an allow over it is inert).
Controls: `cut_chain_breaks` (the join form's filter on a self edge lifts a deny when a parent is deleted),
`unlink_breaks` (walking deleted link rows keeps an inherited right after an unlink; its first half is the join
witness, two parents), `null_row_breaks` (a subquery without `IS NOT NULL` turns `not_in` NULL); in `Path.lean`,
`union_all_breaks`, `depth_limit_breaks`, `pathK_truncate_breaks`, `pathK_rounds_K_breaks`, `level_except_breaks`, `level_flag_round_breaks`,
`down_live_only_breaks`, `reparent_parent_only_breaks`.

A `where` that cannot be computed. Every NULL
a `where` meets is an unknown: an input or a nested aggregate that cannot be computed, a division by zero, a record's
empty field compared by anything but `eq null`/`ne null`. A row errs (`errC`) when its `where` is neither TRUE nor FALSE
(Kleene: a FALSE child of `all` decides it). An aggregate (`count` included) or a `values` over a store with a row that
errs cannot be computed: never the `0` or `[]` of "no record matches", which would lift a deny. `unknown_complete`: a
row TRUE for some value of the inputs that cannot be computed is TRUE or errs (`cond_rf`); `may_sharp_cmp`,
`may_sharp_inL`, `may_sharp_notInL`: exact for an input read directly. Over-approximation left (it refuses): the same
unknown twice (`$0 = 1` and `$0 = 2` under `all`, `$0 < $0`), an unknown under arithmetic that no value makes TRUE
(`$0 * 0 = 1`). SQL: `CASE WHEN NOT EXISTS (SELECT 1 FROM r WHERE (w) IS NULL) THEN agg END` (`rowsOk`, `rowsOk_sem`);
a `values` list's "it can be computed" is that guard. Laws: `where_unknown_refuses`, `values_spec` (no row errs),
`unknown_complete`, `compile_faithful`, `list_is_get`. Controls: `where_unknown_breaks`, `nested_agg_breaks`,
`row_div_breaks`, `null_field_refuses`; `notin_false_inert` (a row FALSE for every value does not err). `NULL in []`
is FALSE and `NULL not_in []` TRUE (`inL_spec`, `notInL_spec`). `unknown_complete` covers inputs and the row's empty
fields (`RecLe`), outside `eq null`/`ne null` on a field.
The guard narrowed to an index by a conjunct `column = v` (under `all`, any depth), counting only rows with
`column = v OR column IS NULL OR v IS NULL`, decides what the full guard decides, NULL column or value included:
`rowsOk_narrow`, `rowsOk_narrow_compiled`; witness `narrow_witness`; controls `narrow_no_col_breaks`,
`narrow_no_val_breaks` (each drops one IS NULL arm), `narrow_under_or_breaks` (the conjunct under `any`).

Not modeled (checks at save, no law): rows hold no aggregate, the permission table's output and hit, types.

Assumed of PostgreSQL 18, checked by a Go test, not proved (they are the definitions of the `S*` semantics below):
`NULL = ANY('{}')` is FALSE, `NULL <> ALL('{}')` is TRUE, numeric `+ - *` and `div` are exact, `div(y, x)` truncates
toward zero, an aggregate over no row (or only NULL inputs) is NULL except `count`, `coalesce(a, b)` is `a` when `a` is
not NULL and `b` otherwise, `count(f)` counts non-NULL values,
`x = ANY(ARRAY(q))` and `x <> ALL(ARRAY(q))` are `sAnyEq`, `sAllNe` over the rows of `q`, and so are `x IN (q)` and
`x NOT IN (q)` when no row of `q` is NULL (`values` and `path` say `IS NOT NULL`; `null_row_breaks` stays the control;
the `CASE WHEN ok` around them stays), a correlated subquery
(recursive CTE included) is evaluated per record decided, the level query is `Path.levelCTE` (its assumptions are in
`Path.lean`), `percentile_disc(0.5)` is the element at position `⌈n/2⌉` of the sorted inputs, `CASE WHEN g THEN e END` is `e` when
`g` is TRUE and NULL otherwise, `IS NULL` is never NULL, a `LATERAL (... OFFSET 0)` column is its subquery's value for
each outer row (`latRow`; `ARRAY(q)` is never NULL and holds the rows of `q` in no order, read by `x IN (SELECT unnest(iN.v))`,
`SQ.outerL`; the model reads a NULL array as `x = ANY(NULL)`, NULL, where `unnest` reads no row: never met, `ARRAY(q)` is
never NULL). `div(y, 0)` raises in PostgreSQL; the model returns 0, a
non-NULL value, so a compile that forgets `NULLIF` is not faithful; `okS` adds "the divisor is not 0". The scale step is `* 1e-12`: PostgreSQL's `/ 1e12`
rounds a large quotient (`div(123456789012345678e12, 7) / 1e12` = 17636684144620811.1429 on PG 18).
-/

namespace Z0laws.Cond3

/-! ## Values and Kleene logic -/

/-- Truncation toward zero (PostgreSQL `div`, `trunc`). -/
def tz (x : ℚ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- The scale of a division: 12 digits. -/
def sc : ℚ := 10 ^ 12

/-- `div` of the policy model: truncated toward zero at scale 12. -/
def divT (a b : ℚ) : ℚ := (tz (a * sc / b) : ℚ) / sc

inductive Ar | add | sub | mul | div
  deriving DecidableEq
inductive Ag | count | sum | min | max | mean | median
  deriving DecidableEq
/-- Comparisons; `gt gte` are `lt le` with the sides swapped. -/
inductive Cmp | eq | ne | lt | le
  deriving DecidableEq

def Cmp.test : Cmp → ℚ → ℚ → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- A comparison with a NULL side is NULL. -/
def cmpV (c : Cmp) : Option ℚ → Option ℚ → Option Bool
  | some x, some y => some (c.test x y)
  | _, _ => none

def kAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def allK (bs : List (Option Bool)) : Option Bool := bs.foldr kAnd (some true)
def anyK (bs : List (Option Bool)) : Option Bool := bs.foldr kOr (some false)

/-- Arithmetic on computed or empty values: NULL in, NULL out; `div` by 0 is NULL here, and `arE` makes it a failure. -/
def arV : Ar → Option ℚ → Option ℚ → Option ℚ
  | .add, some x, some y => some (x + y)
  | .sub, some x, some y => some (x - y)
  | .mul, some x, some y => some (x * y)
  | .div, some x, some y => if y = 0 then none else some (divT x y)
  | _, _, _ => none

/-- The median: the middle of the sorted values, or the mean of the two middles. -/
def median (vs : List ℚ) : Option ℚ :=
  let s := vs.insertionSort (· ≤ ·)
  if s.length = 0 then none else some ((s.getD ((s.length - 1) / 2) 0 + s.getD (s.length / 2) 0) / 2)

/-- The value of an aggregate other than `count` over the non-empty list of values `vs`. -/
def aggOf (g : Ag) (vs : List ℚ) : Option ℚ :=
  match g with
  | .count => some vs.length
  | .sum => some vs.sum
  | .min => vs.min?
  | .max => vs.max?
  | .mean => some (divT vs.sum vs.length)
  | .median => median vs

/-- An aggregate of the Go judge over the matched rows `rs`: `count` counts them; `sum` of no row is 0, its identity;
any other aggregate (`sum` included) that meets a NULL cannot be computed (`none`), and `min`, `max`, `mean`, `median`,
which have no identity, cannot be computed over no row. -/
def aggV {F : Type} (g : Ag) (f : F) (rs : List (F → Option ℚ)) : Option (Option ℚ) :=
  let vs := rs.filterMap (· f)
  match g with
  | .count => some (some rs.length)
  | .sum => if vs.length = rs.length then some (some vs.sum) else none
  | g => if vs.length = rs.length ∧ 0 < rs.length then some (aggOf g vs) else none

/-- Arithmetic of the Go judge: a failure on either side fails, a division by zero cannot be computed. -/
def arE (op : Ar) : Option (Option ℚ) → Option (Option ℚ) → Option (Option ℚ)
  | some a, some b => if op = .div ∧ b = some 0 then none else some (arV op a b)
  | _, _ => none

/-! ## Records and the tree -/

structure Rec (F : Type) where
  v : F → Option ℚ
  s : F → Option (List ℚ)

abbrev DB (F R : Type) := R → List (Rec F)

mutual
inductive Ex (F R : Type) where
  | lit (q : ℚ)
  | null
  | col (f : F)
  | outer (f : F)
  /-- `$input.i`: the input at position `i`. -/
  | inp (i : ℕ)
  | ar (o : Ar) (a b : Ex F R)
  | ag (g : Ag) (r : R) (of : F) (w : Cond F R)
inductive Cond (F R : Type) where
  | cmp (c : Cmp) (a b : Ex F R)
  /-- `eq null`; `ne null` is `notNull`. -/
  | isNull (a : Ex F R)
  | notNull (a : Ex F R)
  | isIn (a : Ex F R) (bs : List (Ex F R))
  | notIn (a : Ex F R) (bs : List (Ex F R))
  /-- `a in $input.i`, `a not_in $input.i`: input `i` is a list (`values`, `path`). -/
  | inL (a : Ex F R) (i : ℕ)
  | notInL (a : Ex F R) (i : ℕ)
  | has (f : F) (a : Ex F R)
  | lacks (f : F) (a : Ex F R)
  | all (cs : List (Cond F R))
  | any (cs : List (Cond F R))
end

variable {F R : Type}

/-- `has`: the set field holds the value. A NULL set is NULL. -/
def hasV (s : Option (List ℚ)) (a : Option ℚ) : Option Bool :=
  s.bind fun l => anyK (l.map fun x => cmpV .eq a (some x))

def lacksV (s : Option (List ℚ)) (a : Option ℚ) : Option Bool :=
  s.bind fun l => allK (l.map fun x => cmpV .ne a (some x))

/-! ## The Go judge -/

/-- The value of an input: a value (computed, empty, or that cannot be computed), or a list (`values`, `path`) or one
that cannot be computed (`none`). -/
inductive Slot
  | one (v : Option (Option ℚ))
  | many (l : Option (List ℚ))

def Slot.val : Slot → Option (Option ℚ)
  | .one v => v
  | .many _ => none

def Slot.lst : Slot → Option (List ℚ)
  | .many l => l
  | .one _ => none

/-- The values of the inputs before; a position outside it, or of the other kind, cannot be computed. -/
abbrev Env := List Slot

def Env.getS (env : Env) (i : ℕ) : Slot := (env[i]?).getD (.one none)
def Env.get (env : Env) (i : ℕ) : Option (Option ℚ) := (env.getS i).val
def Env.getL (env : Env) (i : ℕ) : Option (List ℚ) := (env.getS i).lst

-- `evE`, `evC` judge. Every NULL a `where` meets is an unknown: an
-- input or a nested aggregate that cannot be computed, a division by zero, a record's empty field compared by anything
-- but `eq null`/`ne null`. A row errs (`errC`) when its `where` is neither TRUE nor FALSE (Kleene: a FALSE child of
-- `all` decides it); an aggregate (`count` included) or `values` over a store with such a row cannot be computed
-- `unknown_complete`: every row TRUE for some value of the inputs that cannot be computed is TRUE or errs;
-- `may_sharp_*`: exact for an input read directly. Over-approximation (it refuses): the same unknown twice (`$0 = 1`
-- and `$0 = 2` under `all`, `$0 < $0`), an unknown under arithmetic that no value makes TRUE (`$0 * 0 = 1`).
mutual
def evE (env : Env) (db : DB F R) (o r : Rec F) : Ex F R → Option (Option ℚ)
  | .lit q => some (some q)
  | .null => some none
  | .col f => some (r.v f)
  | .outer f => some (o.v f)
  | .inp i => env.get i
  | .ar op a b => arE op (evE env db o r a) (evE env db o r b)
  | .ag g res f w =>
      if (db res).all (fun x => (evC env db o x w).isSome)
      then aggV g f (((db res).filter fun x => evC env db o x w = some true).map Rec.v) else none
def evC (env : Env) (db : DB F R) (o r : Rec F) : Cond F R → Option Bool
  | .cmp c a b => cmpV c (evE env db o r a).join (evE env db o r b).join
  | .isNull a => (evE env db o r a).map Option.isNone
  | .notNull a => (evE env db o r a).map Option.isSome
  | .isIn a bs => anyK ((evEs env db o r bs).map (cmpV .eq (evE env db o r a).join))
  | .notIn a bs => allK ((evEs env db o r bs).map (cmpV .ne (evE env db o r a).join))
  | .inL a i => (env.getL i).bind fun l => anyK (l.map fun x => cmpV .eq (evE env db o r a).join (some x))
  | .notInL a i => (env.getL i).bind fun l => allK (l.map fun x => cmpV .ne (evE env db o r a).join (some x))
  | .has f a => hasV (r.s f) (evE env db o r a).join
  | .lacks f a => lacksV (r.s f) (evE env db o r a).join
  | .all cs => allK (evL env db o r cs)
  | .any cs => anyK (evL env db o r cs)
def evEs (env : Env) (db : DB F R) (o r : Rec F) : List (Ex F R) → List (Option ℚ)
  | [] => []
  | a :: as => (evE env db o r a).join :: evEs env db o r as
def evL (env : Env) (db : DB F R) (o r : Rec F) : List (Cond F R) → List (Option Bool)
  | [] => []
  | c :: cs => evC env db o r c :: evL env db o r cs
end

/-- A row of the store errs: its `where` is neither TRUE nor FALSE. -/
abbrev errC (env : Env) (db : DB F R) (o x : Rec F) (w : Cond F R) : Bool := (evC env db o x w).isNone

/-- An input is computed at the record decided: at its top `col` is the record, so it becomes `outer`. -/
def lift : Ex F R → Ex F R
  | .col f => .outer f
  | .ar op a b => .ar op (lift a) (lift b)
  | e => e

/-- An input: an expression (`one`), or a list. `vals r f w`: the non-empty values of field `f` of the rows of `r`
whose `w` is TRUE. `pathE r idf par dl dn K e`, `pathL r idf par dl dn K j`: the value of `e`, or the members of list
input `j`, and every ancestor along the edge from field `idf` to field `par` of `r` (every descendant when `dn`, the
`down` form), at most `K` steps away (`z0.policy.path_depth`, read when the table is bound). For a path,
`r` names every row of the resource, soft-deleted ones included; for `vals` the live rows. `dl` is the form (`walk`):
`none`, a self edge, walks every row (deleting a parent does not change the chain); `some d`, a join resource
(`idf` the child edge, `par` the parent edge), walks only the rows whose deletion mark `d` is empty (unlinking deletes
the link row). -/
inductive Inp (F R : Type) where
  | one (e : Ex F R)
  | vals (r : R) (f : F) (w : Cond F R)
  | pathE (r : R) (idf par : F) (dl : Option F) (dn : Bool) (K : ℕ) (e : Ex F R)
  | pathL (r : R) (idf par : F) (dl : Option F) (dn : Bool) (K : ℕ) (j : ℕ)
  /-- A list core binds from the request (`$actor.chain`): the set field `f` of the record decided, NULL when unset.
  SQL: a bound array parameter, `x = ANY($n)` (`SQ.outerL`). -/
  | req (f : F)

instance : Coe (Ex F R) (Inp F R) := ⟨.one⟩

/-- The `(id, parent)` pairs of the rows; a row with an empty id or parent gives none. -/
def edges (rs : List (Rec F)) (idf par : F) : List (ℚ × ℚ) :=
  rs.filterMap fun x => match x.v idf, x.v par with
    | some a, some b => some (a, b)
    | _, _ => none

/-- The rows a path walks: every row of a self edge (`none`), the live rows of a join resource (`some d`: the deletion
mark `d`, `deleted_at`, is empty; SQL `AND p.d IS NULL` in the recursive term). -/
def walk (rs : List (Rec F)) : Option F → List (Rec F)
  | none => rs
  | some d => rs.filter fun x => (x.v d).isNone

/-- The edges a path walks in its direction: `(id, parent)` up, `(parent, id)` down (`Path.down_reverses`). -/
def pathEdges (rs : List (Rec F)) (idf par : F) (dl : Option F) (dn : Bool) : List (ℚ × ℚ) :=
  if dn then (edges (walk rs dl) idf par).map Prod.swap else edges (walk rs dl) idf par

/-- One input at the record decided `o`, over the inputs before it. A path whose `from` cannot be computed cannot be
computed; an empty `from` gives the empty list; a walk that finds a row not yet seen at step `K + 1` cannot be
computed (`Path.pathK`). -/
def evIn (db : DB F R) (o : Rec F) (env : Env) : Inp F R → Slot
  | .one e => .one (evE env db o o e)
  | .vals res f w => .many (if (db res).all (fun x => (evC env db o x w).isSome)
      then some (((db res).filter fun x => evC env db o x w = some true).filterMap fun x => x.v f) else none)
  | .pathE res idf par dl dn K e =>
      .many ((evE env db o o e).bind fun v => Path.pathK (pathEdges (db res) idf par dl dn) v.toList K)
  | .pathL res idf par dl dn K j =>
      .many ((env.getL j).bind fun l => Path.pathK (pathEdges (db res) idf par dl dn) l K)
  | .req f => .many (o.s f)

/-- The inputs, in order, each over the ones before it, at the record decided `o`. -/
def evIns (db : DB F R) (o : Rec F) : List (Inp F R) → Env → Env
  | [], env => env
  | e :: es, env => evIns db o es (env ++ [evIn db o env e])

/-! ## SQL -/

/-- SQL aggregates the compile uses. `pdiscA` and `pdiscD` are `percentile_disc(0.5)` ascending and descending. -/
inductive SAg | count | sum | min | max | countOf | pdiscA | pdiscD

mutual
inductive SEx (F R : Type) where
  | lit (q : ℚ)
  | null
  | col (f : F)
  | outer (f : F)
  | add (a b : SEx F R)
  | sub (a b : SEx F R)
  | mul (a b : SEx F R)
  /-- PostgreSQL `div(y, x)`. -/
  | pdiv (a b : SEx F R)
  /-- PostgreSQL numeric `/`, rounded half away from zero at scale 16 (used by a control only). -/
  | rdiv (a b : SEx F R)
  | nullif (a b : SEx F R)
  /-- `coalesce(a, b)`: `a` when it is not NULL, else `b`. -/
  | coalesce (a b : SEx F R)
  | agg (g : SAg) (r : R) (of : F) (w : SCond F R)
  /-- `CASE WHEN g THEN e END`. -/
  | caseE (g : SCond F R) (e : SEx F R)
inductive SCond (F R : Type) where
  | cmp (c : Cmp) (a b : SEx F R)
  | isNull (a : SEx F R)
  /-- `CASE WHEN g THEN c END`. -/
  | caseC (g c : SCond F R)
  | anyEq (a : SEx F R) (bs : List (SEx F R))
  | allNe (a : SEx F R) (bs : List (SEx F R))
  | colAnyEq (f : F) (a : SEx F R)
  | colAllNe (f : F) (a : SEx F R)
  | and (cs : List (SCond F R))
  | or (cs : List (SCond F R))
  | isFalse (c : SCond F R)
  /-- `a = ANY(ARRAY(q))`, `a <> ALL(ARRAY(q))`. -/
  | inQ (a : SEx F R) (q : SQ F R)
  | notInQ (a : SEx F R) (q : SQ F R)
  /-- The walk `path r idf par dl dn K s` is computable: the level query's flag, the top row's `d <= K`
  (`Path.levelCTE`, `isSome`). -/
  | pathOk (r : R) (idf par : F) (dl : Option F) (dn : Bool) (K : ℕ) (s : SQ F R)
/-- A subquery returning one column. `one e`: `SELECT e`. `vals r f w`: `SELECT f FROM r WHERE w`.
`path r idf par dl dn K s`: the level query `Path.levelCTE` from the non-NULL rows of `s` over the edges `idf → par` of `r`
(`pathEdges`: `AND p.d IS NULL` when `dl = some d`; `idf` and `par` swapped when `dn`), its members `unnest(r)` of the top
row when `d <= K`. -/
inductive SQ (F R : Type) where
  | one (e : SEx F R)
  | vals (r : R) (f : F) (w : SCond F R)
  | path (r : R) (idf par : F) (dl : Option F) (dn : Bool) (K : ℕ) (s : SQ F R)
  /-- `SELECT unnest(f)` of the record decided: an array column of the joined row (a hoisted list, `x IN (SELECT unnest(iN.v))`). A
  NULL array reads as one NULL element: `x = ANY(NULL)` and `x <> ALL(NULL)` are NULL, as `x = ANY('{NULL}')` (`unnest`
  would read no row; never met, the column is `ARRAY(q)`, never NULL). -/
  | outerL (f : F)
end

/-- PostgreSQL `x = ANY(array)`: TRUE if one element equals, FALSE if every comparison is FALSE (an empty array
included), NULL otherwise. -/
def sAnyEq (a : Option ℚ) (vs : List (Option ℚ)) : Option Bool :=
  if vs.any (fun v => cmpV .eq a v == some true) then some true
  else if vs.all (fun v => cmpV .eq a v == some false) then some false else none

/-- PostgreSQL `x <> ALL(array)`. -/
def sAllNe (a : Option ℚ) (vs : List (Option ℚ)) : Option Bool :=
  if vs.any (fun v => cmpV .ne a v == some false) then some false
  else if vs.all (fun v => cmpV .ne a v == some true) then some true else none

/-- SQL `AND` of a list: FALSE if one is FALSE, TRUE if all are TRUE, NULL otherwise. -/
def sAnd (bs : List (Option Bool)) : Option Bool :=
  if bs.any (· == some false) then some false else if bs.all (· == some true) then some true else none

def sOr (bs : List (Option Bool)) : Option Bool :=
  if bs.any (· == some true) then some true else if bs.all (· == some false) then some false else none

def sBin (f : ℚ → ℚ → ℚ) : Option ℚ → Option ℚ → Option ℚ
  | some x, some y => some (f x y)
  | _, _ => none

/-- `percentile_disc(0.5)` over sorted values: the element at position `⌈n/2⌉`. -/
def pdisc (s : List ℚ) : Option ℚ := if s.length = 0 then none else some (s.getD ((s.length + 1) / 2 - 1) 0)

def sAggV (g : SAg) (f : F) (rs : List (F → Option ℚ)) : Option ℚ :=
  let vs := rs.filterMap (· f)
  match g with
  | .count => some rs.length
  | .sum => if vs = [] then none else some vs.sum
  | .min => vs.min?
  | .max => vs.max?
  | .countOf => some vs.length
  | .pdiscA => pdisc (vs.insertionSort (· ≤ ·))
  | .pdiscD => pdisc (vs.insertionSort (· ≥ ·))

mutual
def sqlE (db : DB F R) (o r : Rec F) : SEx F R → Option ℚ
  | .lit q => some q
  | .null => none
  | .col f => r.v f
  | .outer f => o.v f
  | .add a b => sBin (· + ·) (sqlE db o r a) (sqlE db o r b)
  | .sub a b => sBin (· - ·) (sqlE db o r a) (sqlE db o r b)
  | .mul a b => sBin (· * ·) (sqlE db o r a) (sqlE db o r b)
  | .pdiv a b => sBin (fun x y => (tz (x / y) : ℚ)) (sqlE db o r a) (sqlE db o r b)
  | .rdiv a b => sBin (fun x y => (round (x / y * 10 ^ 16) : ℚ) / 10 ^ 16) (sqlE db o r a) (sqlE db o r b)
  | .nullif a b => if sqlE db o r a = sqlE db o r b then none else sqlE db o r a
  | .coalesce a b => match sqlE db o r a with
    | some x => some x
    | none => sqlE db o r b
  | .agg g res f w => sAggV g f (((db res).filter fun x => sql3 db o x w = some true).map Rec.v)
  | .caseE g e => if sql3 db o r g = some true then sqlE db o r e else none
def sql3 (db : DB F R) (o r : Rec F) : SCond F R → Option Bool
  | .cmp c a b => cmpV c (sqlE db o r a) (sqlE db o r b)
  | .isNull a => some (sqlE db o r a).isNone
  | .caseC g c => if sql3 db o r g = some true then sql3 db o r c else none
  | .anyEq a bs => sAnyEq (sqlE db o r a) (sqlEs db o r bs)
  | .allNe a bs => sAllNe (sqlE db o r a) (sqlEs db o r bs)
  | .colAnyEq f a => (r.s f).bind fun l => sAnyEq (sqlE db o r a) (l.map some)
  | .colAllNe f a => (r.s f).bind fun l => sAllNe (sqlE db o r a) (l.map some)
  | .and cs => sAnd (sqlL db o r cs)
  | .or cs => sOr (sqlL db o r cs)
  | .isFalse c => some (sql3 db o r c == some false)
  | .inQ a q => sAnyEq (sqlE db o r a) (sqlQ db o q)
  | .notInQ a q => sAllNe (sqlE db o r a) (sqlQ db o q)
  | .pathOk res idf par dl dn K s =>
      some (Path.levelCTE (pathEdges (db res) idf par dl dn) ((sqlQ db o s).filterMap id) K).isSome
/-- The rows of a subquery correlated with the record decided `o`; the recursive one as `Path.levelCTE` evaluates it
(PostgreSQL's `UNION ALL` evaluation, `Path.level_stops`). -/
def sqlQ (db : DB F R) (o : Rec F) : SQ F R → List (Option ℚ)
  | .one e => [sqlE db o o e]
  | .vals res f w => ((db res).filter fun x => sql3 db o x w = some true).map fun x => x.v f
  | .path res idf par dl dn K s =>
      ((Path.levelCTE (pathEdges (db res) idf par dl dn) ((sqlQ db o s).filterMap id) K).getD []).map some
  | .outerL f => match o.s f with
    | some l => l.map some
    | none => [none]
def sqlEs (db : DB F R) (o r : Rec F) : List (SEx F R) → List (Option ℚ)
  | [] => []
  | a :: as => sqlE db o r a :: sqlEs db o r as
def sqlL (db : DB F R) (o r : Rec F) : List (SCond F R) → List (Option Bool)
  | [] => []
  | c :: cs => sql3 db o r c :: sqlL db o r cs
end

/-! ## Compile -/

/-- The division z0 uses: `div(a * 1e12, NULLIF(b, 0)) * 1e-12`. -/
def divS (a b : SEx F R) : SEx F R :=
  .mul (.pdiv (.mul a (.lit sc)) (.nullif b (.lit 0))) (.lit sc⁻¹)

/-- An input inlined: its value (a subquery) or its list (a subquery), and the SQL of "it can be computed". -/
inductive SSlot (F R : Type) where
  | one (p : SEx F R × SCond F R)
  | many (p : SQ F R × SCond F R)

def SSlot.val : SSlot F R → SEx F R × SCond F R
  | .one p => p
  | .many _ => (.null, .or [])

def SSlot.lst : SSlot F R → SQ F R × SCond F R
  | .many p => p
  | .one _ => (.one .null, .or [])

abbrev SEnv (F R : Type) := List (SSlot F R)

def SEnv.getS (senv : SEnv F R) (i : ℕ) : SSlot F R := (senv[i]?).getD (.one (.null, .or []))
def SEnv.get (senv : SEnv F R) (i : ℕ) : SEx F R × SCond F R := (senv.getS i).val
def SEnv.getL (senv : SEnv F R) (i : ℕ) : SQ F R × SCond F R := (senv.getS i).lst

/-- `c IS TRUE`, never NULL: `CASE WHEN c THEN FALSE END IS FALSE`. -/
def isT (c : SCond F R) : SCond F R := .isFalse (.caseC c (.or []))

/-- No row of `r` errs: `NOT EXISTS (SELECT 1 FROM r WHERE (c) IS NULL)`, here
`(SELECT count(*) FROM r WHERE NOT (c IS TRUE) AND (c IS NOT FALSE)) = 0`; `c` is the compiled `where`. -/
def rowsOk (r : R) (f : F) (c : SCond F R) : SCond F R :=
  .cmp .eq (.agg .count r f (.and [.isFalse (isT c), .isFalse (.isFalse c)])) (.lit 0)

/-- "No matched row has `f` NULL": `count(*) = count(f)`; the guard of `sum`. -/
def okNN (r : R) (f : F) (w : SCond F R) : SCond F R :=
  .cmp .eq (.agg .count r f w) (.agg .countOf r f w)

/-- "`min`, `max`, `mean`, `median` can be computed": `count(*) = count(f) AND count(*) > 0`. -/
def okAg (r : R) (f : F) (w : SCond F R) : SCond F R :=
  .and [.cmp .eq (.agg .count r f w) (.agg .countOf r f w), .cmp .lt (.lit 0) (.agg .count r f w)]

-- `compileE dv senv` translates an expression (the inputs inlined from `senv`), `okS` gives the SQL of "it can be
-- computed", `compileWith` a tree; `dv` is the translation of a division; `compile := compileWith divS`.
mutual
def compileE (dv : SEx F R → SEx F R → SEx F R) (senv : SEnv F R) : Ex F R → SEx F R
  | .lit q => .lit q
  | .null => .null
  | .col f => .col f
  | .outer f => .outer f
  | .inp i => (senv.get i).1
  | .ar .add a b => .add (compileE dv senv a) (compileE dv senv b)
  | .ar .sub a b => .sub (compileE dv senv a) (compileE dv senv b)
  | .ar .mul a b => .mul (compileE dv senv a) (compileE dv senv b)
  | .ar .div a b => dv (compileE dv senv a) (compileE dv senv b)
  | .ag .count r f w => .caseE (rowsOk r f (compileWith dv senv w)) (.agg .count r f (compileWith dv senv w))
  | .ag .sum r f w => .caseE (rowsOk r f (compileWith dv senv w))
      (.caseE (okNN r f (compileWith dv senv w)) (.coalesce (.agg .sum r f (compileWith dv senv w)) (.lit 0)))
  | .ag .min r f w => .caseE (rowsOk r f (compileWith dv senv w))
      (.caseE (okAg r f (compileWith dv senv w)) (.agg .min r f (compileWith dv senv w)))
  | .ag .max r f w => .caseE (rowsOk r f (compileWith dv senv w))
      (.caseE (okAg r f (compileWith dv senv w)) (.agg .max r f (compileWith dv senv w)))
  | .ag .mean r f w => .caseE (rowsOk r f (compileWith dv senv w)) (.caseE (okAg r f (compileWith dv senv w))
      (dv (.agg .sum r f (compileWith dv senv w)) (.agg .countOf r f (compileWith dv senv w))))
  | .ag .median r f w => .caseE (rowsOk r f (compileWith dv senv w)) (.caseE (okAg r f (compileWith dv senv w))
      (.mul (.add (.agg .pdiscA r f (compileWith dv senv w)) (.agg .pdiscD r f (compileWith dv senv w))) (.lit (1 / 2))))
def okS (dv : SEx F R → SEx F R → SEx F R) (senv : SEnv F R) : Ex F R → SCond F R
  | .inp i => (senv.get i).2
  | .ar .div a b => .and [okS dv senv a, okS dv senv b,
      .or [.isNull (compileE dv senv b), .isFalse (.cmp .eq (compileE dv senv b) (.lit 0))]]
  | .ar _ a b => .and [okS dv senv a, okS dv senv b]
  | .ag .count r f w => rowsOk r f (compileWith dv senv w)
  | .ag .sum r f w => .and [rowsOk r f (compileWith dv senv w), okNN r f (compileWith dv senv w)]
  | .ag _ r f w => .and [rowsOk r f (compileWith dv senv w), okAg r f (compileWith dv senv w)]
  | _ => .and []
def compileWith (dv : SEx F R → SEx F R → SEx F R) (senv : SEnv F R) : Cond F R → SCond F R
  | .cmp c a b => .cmp c (compileE dv senv a) (compileE dv senv b)
  | .isNull a => .caseC (okS dv senv a) (.isNull (compileE dv senv a))
  | .notNull a => .caseC (okS dv senv a) (.isFalse (.isNull (compileE dv senv a)))
  | .isIn a bs => .anyEq (compileE dv senv a) (compileEs dv senv bs)
  | .notIn a bs => .allNe (compileE dv senv a) (compileEs dv senv bs)
  | .inL a i => .caseC (senv.getL i).2 (.inQ (compileE dv senv a) (senv.getL i).1)
  | .notInL a i => .caseC (senv.getL i).2 (.notInQ (compileE dv senv a) (senv.getL i).1)
  | .has f a => .colAnyEq f (compileE dv senv a)
  | .lacks f a => .colAllNe f (compileE dv senv a)
  | .all cs => .and (compileL dv senv cs)
  | .any cs => .or (compileL dv senv cs)
def compileEs (dv : SEx F R → SEx F R → SEx F R) (senv : SEnv F R) : List (Ex F R) → List (SEx F R)
  | [] => []
  | a :: as => compileE dv senv a :: compileEs dv senv as
def compileL (dv : SEx F R → SEx F R → SEx F R) (senv : SEnv F R) : List (Cond F R) → List (SCond F R)
  | [] => []
  | c :: cs => compileWith dv senv c :: compileL dv senv cs
end

abbrev compile (senv : SEnv F R) : Cond F R → SCond F R := compileWith divS senv

/-- "The bound array `f` is not NULL": `CASE WHEN (0 = ANY(f) OR 0 <> ALL(f)) THEN 1 END IS NOT NULL`. -/
def okSet (f : F) : SCond F R :=
  .isFalse (.isNull (.caseE (.or [.inQ (.lit 0) (.outerL f), .notInQ (.lit 0) (.outerL f)]) (.lit 1)))

/-- One input inlined over the ones before it (its top `col` lifted to `$record`). A `values` list drops the empty
values (`AND f IS NOT NULL`) and can be computed when the inputs its `where` reads can; a path can be computed when its
`from` can and its depth flag is not set (`pathOk`). -/
def sIn (senv : SEnv F R) : Inp F R → SSlot F R
  | .one e => .one (compileE divS senv (lift e), okS divS senv (lift e))
  | .vals res f w => .many (.vals res f (.and [compile senv w, .isFalse (.isNull (.col f))]),
      rowsOk res f (compile senv w))
  | .pathE res idf par dl dn K e =>
      .many (.path res idf par dl dn K (.one (compileE divS senv (lift e))),
        .and [okS divS senv (lift e), .pathOk res idf par dl dn K (.one (compileE divS senv (lift e)))])
  | .pathL res idf par dl dn K j => .many (.path res idf par dl dn K (senv.getL j).1,
      .and [(senv.getL j).2, .pathOk res idf par dl dn K (senv.getL j).1])
  | .req f => .many (.outerL f, okSet f)

/-- The inputs inlined, in order, each compiled over the ones before it. -/
def sIns : List (Inp F R) → SEnv F R → SEnv F R
  | [], senv => senv
  | e :: es, senv => sIns es (senv ++ [sIn senv e])

/-! ### Lemmas: SQL's list connectives are Kleene folds -/

lemma kAnd_false_iff (a b : Option Bool) : kAnd a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kAnd]

lemma kAnd_true_iff (a b : Option Bool) : kAnd a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kAnd]

lemma kOr_true_iff (a b : Option Bool) : kOr a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kOr]

lemma kOr_false_iff (a b : Option Bool) : kOr a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kOr]

lemma allK_false_iff (bs : List (Option Bool)) : allK bs = some false ↔ some false ∈ bs := by
  induction bs with
  | nil => simp [allK]
  | cons b bs ih => simp only [allK, List.foldr_cons] at *; rw [kAnd_false_iff, ih]; simp [eq_comm]

lemma allK_true_iff (bs : List (Option Bool)) : allK bs = some true ↔ ∀ b ∈ bs, b = some true := by
  induction bs with
  | nil => simp [allK]
  | cons b bs ih => simp only [allK, List.foldr_cons] at *; rw [kAnd_true_iff, ih]; simp

lemma anyK_true_iff (bs : List (Option Bool)) : anyK bs = some true ↔ some true ∈ bs := by
  induction bs with
  | nil => simp [anyK]
  | cons b bs ih => simp only [anyK, List.foldr_cons] at *; rw [kOr_true_iff, ih]; simp [eq_comm]

lemma anyK_false_iff (bs : List (Option Bool)) : anyK bs = some false ↔ ∀ b ∈ bs, b = some false := by
  induction bs with
  | nil => simp [anyK]
  | cons b bs ih => simp only [anyK, List.foldr_cons] at *; rw [kOr_false_iff, ih]; simp

/-- Two `Option Bool` agree when they agree on `some true` and `some false`. -/
lemma tri_ext {a b : Option Bool} (ht : a = some true ↔ b = some true) (hf : a = some false ↔ b = some false) :
    a = b := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all

lemma sAnd_eq (bs : List (Option Bool)) : sAnd bs = allK bs := by
  unfold sAnd
  split_ifs with h1 h2
  · simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1; exact ((allK_false_iff _).2 hx).symm
  · exact ((allK_true_iff _).2 (by simpa using h2)).symm
  · simp only [List.any_eq_true, beq_iff_eq, List.all_eq_true, not_exists, not_and, not_forall] at h1 h2
    obtain ⟨x, hx, hne⟩ := h2
    rcases h : allK bs with _ | _ | _
    · rfl
    · exact absurd rfl (h1 _ ((allK_false_iff _).1 h))
    · exact absurd ((allK_true_iff _).1 h x hx) hne

lemma sOr_eq (bs : List (Option Bool)) : sOr bs = anyK bs := by
  unfold sOr
  split_ifs with h1 h2
  · simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1; exact ((anyK_true_iff _).2 hx).symm
  · exact ((anyK_false_iff _).2 (by simpa using h2)).symm
  · simp only [List.any_eq_true, beq_iff_eq, List.all_eq_true, not_exists, not_and, not_forall] at h1 h2
    obtain ⟨x, hx, hne⟩ := h2
    rcases h : anyK bs with _ | _ | _
    · rfl
    · exact absurd ((anyK_false_iff _).1 h x hx) hne
    · exact absurd rfl (h1 _ ((anyK_true_iff _).1 h))

lemma anyK_map_mem {β : Type} (g : β → Option Bool) (xs ys : List β) (h : ∀ v, v ∈ xs ↔ v ∈ ys) :
    anyK (xs.map g) = anyK (ys.map g) :=
  tri_ext (by simp only [anyK_true_iff, List.mem_map, h]) (by simp only [anyK_false_iff, List.mem_map, h])

lemma allK_map_mem {β : Type} (g : β → Option Bool) (xs ys : List β) (h : ∀ v, v ∈ xs ↔ v ∈ ys) :
    allK (xs.map g) = allK (ys.map g) :=
  tri_ext (by simp only [allK_true_iff, List.mem_map, h]) (by simp only [allK_false_iff, List.mem_map, h])

lemma sAnyEq_eq (a : Option ℚ) (vs : List (Option ℚ)) : sAnyEq a vs = anyK (vs.map (cmpV .eq a)) := by
  unfold sAnyEq; rw [← sOr_eq]; unfold sOr; simp [List.any_map, List.all_map, Function.comp_def]

lemma sAllNe_eq (a : Option ℚ) (vs : List (Option ℚ)) : sAllNe a vs = allK (vs.map (cmpV .ne a)) := by
  unfold sAllNe; rw [← sAnd_eq]; unfold sAnd; simp [List.any_map, List.all_map, Function.comp_def]

/-! ### Lemmas: division, mean, median -/

lemma divS_sem (db : DB F R) (o r : Rec F) (a b : SEx F R) :
    sqlE db o r (divS a b) = arV .div (sqlE db o r a) (sqlE db o r b) := by
  simp only [divS, sqlE]
  rcases sqlE db o r a with _ | x <;> rcases sqlE db o r b with _ | y <;> simp [sBin, arV]
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy, divT, div_eq_mul_inv, mul_comm, mul_assoc]

lemma insertionSort_ge (l : List ℚ) :
    l.insertionSort (· ≥ ·) = (l.insertionSort (· ≤ ·)).reverse := by
  rw [← List.reverse_reverse (l.insertionSort (· ≥ ·))]
  congr 1
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (List.pairwise_insertionSort _ l) ?_
  · rw [List.pairwise_reverse]; exact List.pairwise_insertionSort (· ≥ ·) l
  · exact (List.reverse_perm _).trans ((List.perm_insertionSort _ l).trans (List.perm_insertionSort _ l).symm)

lemma median_eq (vs : List ℚ) :
    median vs = sBin (· * ·) (sBin (· + ·) (pdisc (vs.insertionSort (· ≤ ·))) (pdisc (vs.insertionSort (· ≥ ·))))
      (some (1 / 2)) := by
  rw [insertionSort_ge]
  unfold median pdisc
  set s := vs.insertionSort (· ≤ ·)
  by_cases h : s.length = 0
  · simp [h, sBin]
  · have hi : (s.length + 1) / 2 - 1 < s.length := by omega
    have e1 : (s.length + 1) / 2 - 1 = (s.length - 1) / 2 := by omega
    have e2 : s.length - 1 - ((s.length + 1) / 2 - 1) = s.length / 2 := by omega
    simp only [h, List.length_reverse, ite_false, sBin]
    rw [List.getD_eq_getElem?_getD (l := s.reverse), List.getElem?_reverse hi, ← List.getD_eq_getElem?_getD, e2, e1]
    ring_nf

/-! ### Lemmas: inputs, aggregates -/

/-- An inlined input agrees with the judge's: at every row the SQL value is the judge's value (NULL when it cannot be
computed), the SQL of "it can be computed" is never NULL and says so, for the value and for the list, and a list's
subquery returns exactly the judge's members. -/
def SAgree (db : DB F R) (o : Rec F) (s : Slot) (ss : SSlot F R) : Prop :=
  ∀ r, sqlE db o r ss.val.1 = s.val.join ∧ sql3 db o r ss.val.2 = some s.val.isSome ∧
    sql3 db o r ss.lst.2 = some s.lst.isSome ∧ ∀ l, s.lst = some l → ∀ v, v ∈ sqlQ db o ss.lst.1 ↔ v ∈ l.map some

/-- The inlined inputs agree with the judge's: same length, and at every position. -/
def Agree (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) : Prop :=
  senv.length = env.length ∧ ∀ i, SAgree db o (env.getS i) (senv.getS i)

lemma sql_and2 (db : DB F R) (o r : Rec F) (x y : SCond F R) (a b : Bool) (hx : sql3 db o r x = some a)
    (hy : sql3 db o r y = some b) : sql3 db o r (.and [x, y]) = some (a && b) := by
  cases a <;> cases b <;> simp [sql3, sqlL, sAnd, hx, hy]

lemma isT_sem (db : DB F R) (o r : Rec F) (c : SCond F R) :
    sql3 db o r (isT c) = some (sql3 db o r c == some true) := by
  rcases h : sql3 db o r c with _ | _ | _ <;> simp [isT, sql3, sqlL, sOr, h]

/-- **rowsOk_sem.** The SQL guard says no row of the store has a `where` that is NULL, as the judge does, when `c`
agrees with `evC` at every row. -/
lemma rowsOk_sem (db : DB F R) (o r : Rec F) (res : R) (f : F) (c : SCond F R) (C : Rec F → Option Bool)
    (hc : ∀ x, sql3 db o x c = C x) :
    sql3 db o r (rowsOk res f c) = some ((db res).all fun x => (C x).isSome) := by
  have hx : ∀ x, sql3 db o x (.and [.isFalse (isT c), .isFalse (.isFalse c)]) = some (C x).isNone := by
    intro x
    rcases hC : C x with _ | _ | _ <;> simp [sql3, sqlL, sAnd, isT_sem, hc, hC]
  have key : ∀ rows : List (Rec F),
      (rows.filter fun x => sql3 db o x (.and [.isFalse (isT c), .isFalse (.isFalse c)]) = some true).length = 0 ↔
        (rows.all fun x => (C x).isSome) = true := by
    intro rows; induction rows with
    | nil => simp
    | cons x xs ih => rcases hC : C x with _ | _ | _ <;> simp_all
  show cmpV .eq (sAggV .count f (((db res).filter fun x =>
    sql3 db o x (.and [.isFalse (isT c), .isFalse (.isFalse c)]) = some true).map Rec.v)) (some 0) = _
  simp only [sAggV, List.length_map, cmpV, Cmp.test]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.cast_eq_zero]; exact key (db res)

lemma okAg_sem (db : DB F R) (o r : Rec F) (res : R) (f : F) (w : SCond F R) :
    sql3 db o r (okAg res f w) = some (decide
      (((((db res).filter fun x => sql3 db o x w = some true).map Rec.v).filterMap (· f)).length =
        (((db res).filter fun x => sql3 db o x w = some true).map Rec.v).length ∧
        0 < (((db res).filter fun x => sql3 db o x w = some true).map Rec.v).length)) := by
  simp only [okAg, sql3, sqlL, sqlE, sAggV, cmpV, Cmp.test]
  generalize ((db res).filter fun x => sql3 db o x w = some true).map Rec.v = rs
  by_cases h1 : (rs.filterMap (· f)).length = rs.length <;> by_cases h2 : 0 < rs.length <;>
    simp [sAnd, h1, h2, eq_comm (a := (rs.length : ℚ))]

lemma okNN_sem (db : DB F R) (o r : Rec F) (res : R) (f : F) (w : SCond F R) :
    sql3 db o r (okNN res f w) = some (decide
      (((((db res).filter fun x => sql3 db o x w = some true).map Rec.v).filterMap (· f)).length =
        (((db res).filter fun x => sql3 db o x w = some true).map Rec.v).length)) := by
  simp only [okNN, sql3, sqlE, sAggV, cmpV, Cmp.test]
  generalize ((db res).filter fun x => sql3 db o x w = some true).map Rec.v = rs
  by_cases h1 : (rs.filterMap (· f)).length = rs.length <;> simp [h1, eq_comm (a := (rs.length : ℚ))]

/-- The SQL of `sum`, `coalesce(sum(f), 0)`, is the sum of the non-NULL values, 0 when there is none. -/
lemma coalesce_sum (db : DB F R) (o r : Rec F) (res : R) (f : F) (w : SCond F R) :
    sqlE db o r (.coalesce (.agg .sum res f w) (.lit 0)) =
      some ((((db res).filter fun x => sql3 db o x w = some true).map Rec.v).filterMap (· f)).sum := by
  simp only [sqlE, sAggV]
  generalize ((((db res).filter fun x => sql3 db o x w = some true).map Rec.v).filterMap (· f)) = vs
  by_cases h : vs = [] <;> simp [h]

/-- **agg_meets_null.** An aggregate other than `count` over matched rows one of which is NULL cannot be computed. -/
theorem agg_meets_null (g : Ag) (hg : g ≠ .count) (f : F) (rs : List (F → Option ℚ)) (x : F → Option ℚ)
    (hx : x ∈ rs) (hn : x f = none) : aggV g f rs = none := by
  have hlt : (rs.filterMap (· f)).length < rs.length :=
    List.length_filterMap_lt_length_iff_exists.2 ⟨x, hx, hn⟩
  cases g <;> simp_all [aggV]

/-- **count_empty.** Over no row, `count` is 0 and `sum` is 0, the identity of `+`; `min`, `max`, `mean` and `median`
have no identity and cannot be computed. -/
theorem count_empty (g : Ag) (f : F) :
    aggV g f [] = if g = .count ∨ g = .sum then some (some 0) else none := by
  cases g <;> simp [aggV]

/-- **empty_sum_zero.** A `sum` whose `where` is FALSE on every row of the store (no row errs, none matches) is 0, and
a row `L < sum` (`sum gt L`) with `L ≥ 0` is FALSE.

Why this is safe for a deny row `sum(x) gt L` (`L ≥ 0`): over no matching record it now reads FALSE, not unknown, so it
no longer refuses. No record matches, so the sum is truly 0: reading it as unknown refused a request that no data could
deny. A set the judge cannot fully decide is not "no record": a row whose `where` errs makes every aggregate, `sum`
included, unknown (`where_unknown_refuses`), and a NULL member makes it unknown (`agg_meets_null`). The argument
assumes that the judge's aggregate reads every live record of the resource, never through the caller's read filter
(`db res` is the whole store): an aggregate over only the readable records would turn "I cannot see any" into 0. -/
theorem empty_sum_zero (env : Env) (db : DB F R) (o r : Rec F) (res : R) (f : F) (w : Cond F R)
    (hf : ∀ x ∈ db res, evC env db o x w = some false) :
    evE env db o r (.ag .sum res f w) = some (some 0) ∧
      ∀ L : ℚ, 0 ≤ L → evC env db o r (.cmp .lt (.lit L) (.ag .sum res f w)) = some false := by
  have hall : ((db res).all fun x => (evC env db o x w).isSome) = true := by
    simp only [List.all_eq_true]; intro x hx; simp [hf x hx]
  have hnil : ((db res).filter fun x => evC env db o x w = some true) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hf x hx]
  have h0 : evE env db o r (.ag .sum res f w) = some (some 0) := by
    rw [evE, if_pos hall, hnil]
    simp [aggV]
  refine ⟨h0, fun L hL => ?_⟩
  rw [evC, h0]
  simp [evE, cmpV, Cmp.test, not_lt.2 hL]

/-! ## Law 1: the compile is faithful, all three values -/

-- **compile_faithful.** For every tree, every database, every record decided `o` and row `r`, and inputs inlined so
-- that they agree with the judge's: SQL's truth of the compiled `WHERE` is the Go judge's value, TRUE, FALSE and NULL
-- alike; an expression's SQL value is the judge's (NULL when it cannot be computed) and its `okS` says whether it can.
mutual
theorem compileE_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (e : Ex F R) (r : Rec F), sqlE db o r (compileE divS senv e) = (evE env db o r e).join
  | .lit _, _ => by simp [compileE, sqlE, evE]
  | .null, _ => by simp [compileE, sqlE, evE]
  | .col _, _ => by simp [compileE, sqlE, evE]
  | .outer _, _ => by simp [compileE, sqlE, evE]
  | .inp i, r => by simp only [compileE, evE]; exact (hA.2 i r).1
  | .ar .add a b, r => by
      simp only [compileE, sqlE, evE, compileE_faithful db o env senv hA a r, compileE_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | _ <;> rcases evE env db o r b with _ | _ | _ <;> rfl
  | .ar .sub a b, r => by
      simp only [compileE, sqlE, evE, compileE_faithful db o env senv hA a r, compileE_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | _ <;> rcases evE env db o r b with _ | _ | _ <;> rfl
  | .ar .mul a b, r => by
      simp only [compileE, sqlE, evE, compileE_faithful db o env senv hA a r, compileE_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | _ <;> rcases evE env db o r b with _ | _ | _ <;> rfl
  | .ar .div a b, r => by
      simp only [compileE, evE, divS_sem, compileE_faithful db o env senv hA a r,
        compileE_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | x <;> rcases evE env db o r b with _ | _ | y <;> try rfl
      all_goals by_cases hy : y = 0 <;> simp [arE, arV, hy]
  | .ag g res f w, r => by
      have hw : ∀ x, sql3 db o x (compileWith divS senv w) = evC env db o x w :=
        fun x => compile_faithful db o env senv hA w x
      have hrd := rowsOk_sem db o r res f _ _ hw
      cases hc : (db res).all fun x => (evC env db o x w).isSome
      · cases g <;> simp [compileE, sqlE, evE, hrd, hc]
      cases g
      · simp [compileE, sqlE, evE, sAggV, aggV, hw, hrd, hc]
      · simp only [compileE, evE, aggV, hc, ite_true]
        rw [sqlE, hrd, hc, if_pos rfl, sqlE, okNN_sem, coalesce_sum]
        simp only [hw]
        generalize ((db res).filter fun x => evC env db o x w = some true).map Rec.v = rs
        by_cases h : (rs.filterMap (· f)).length = rs.length <;> simp [h]
      all_goals
        simp only [compileE, sqlE, evE, okAg_sem, hw, aggV, divS_sem, hrd, hc, ite_true]
        generalize ((db res).filter fun x => evC env db o x w = some true).map Rec.v = rs
        by_cases h : (rs.filterMap (· f)).length = rs.length ∧ 0 < rs.length
        · have hne : rs.filterMap (· f) ≠ [] := by
            intro h0; rw [h0] at h; simp at h; omega
          simp only [h, Option.join, id, aggOf, sAggV, hne, ite_false]
          try simp [arV, sBin, median_eq, List.ne_nil_of_length_pos h.2]
        · simp only [h, decide_false, ite_false]; rfl
theorem okS_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (e : Ex F R) (r : Rec F), sql3 db o r (okS divS senv e) = some (evE env db o r e).isSome
  | .lit _, _ => by simp [okS, sql3, sqlL, sAnd, evE]
  | .null, _ => by simp [okS, sql3, sqlL, sAnd, evE]
  | .col _, _ => by simp [okS, sql3, sqlL, sAnd, evE]
  | .outer _, _ => by simp [okS, sql3, sqlL, sAnd, evE]
  | .inp i, r => by simp only [okS, evE]; exact (hA.2 i r).2.1
  | .ar .div a b, r => by
      simp only [okS, sql3, sqlL, sqlE, evE, okS_faithful db o env senv hA a r, okS_faithful db o env senv hA b r,
        compileE_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | _ <;> rcases evE env db o r b with _ | _ | y <;> try simp [sAnd, sOr, arE]
      all_goals by_cases hy : y = 0 <;> simp [cmpV, Cmp.test, hy]
  | .ar .add a b, r | .ar .sub a b, r | .ar .mul a b, r => by
      simp only [okS, sql3, sqlL, evE, okS_faithful db o env senv hA a r, okS_faithful db o env senv hA b r]
      rcases evE env db o r a with _ | _ | _ <;> rcases evE env db o r b with _ | _ | _ <;> simp [sAnd, arE]
  | .ag g res f w, r => by
      have hw : ∀ x, sql3 db o x (compileWith divS senv w) = evC env db o x w :=
        fun x => compile_faithful db o env senv hA w x
      have hrd := rowsOk_sem db o r res f _ _ hw
      cases g
      · cases hc : (db res).all fun x => (evC env db o x w).isSome <;> simp [okS, evE, aggV, hrd, hc]
      · simp only [okS, evE, aggV]
        rw [sql_and2 _ _ _ _ _ _ _ hrd (okNN_sem _ _ _ _ _ _)]
        simp only [hw]
        cases (db res).all fun x => (evC env db o x w).isSome <;> simp only [Bool.false_and, Bool.true_and, ite_true, ite_false, Bool.false_eq_true]
        · rfl
        · split_ifs <;> simp_all
      all_goals
        simp only [okS, evE, aggV]
        rw [sql_and2 _ _ _ _ _ _ _ hrd (okAg_sem _ _ _ _ _ _)]
        simp only [hw]
        cases (db res).all fun x => (evC env db o x w).isSome <;> simp only [Bool.false_and, Bool.true_and, ite_true, ite_false, Bool.false_eq_true]
        · rfl
        · split_ifs <;> simp_all
theorem compile_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (c : Cond F R) (r : Rec F), sql3 db o r (compileWith divS senv c) = evC env db o r c
  | .cmp _ a b, r => by
      simp [compileWith, sql3, evC, compileE_faithful db o env senv hA a r, compileE_faithful db o env senv hA b r]
  | .isNull a, r => by
      simp only [compileWith, sql3, evC, okS_faithful db o env senv hA a r, compileE_faithful db o env senv hA a r]
      rcases evE env db o r a with _ | _ | _ <;> rfl
  | .notNull a, r => by
      simp only [compileWith, sql3, evC, okS_faithful db o env senv hA a r, compileE_faithful db o env senv hA a r]
      rcases evE env db o r a with _ | _ | _ <;> rfl
  | .isIn a bs, r => by
      simp [compileWith, sql3, evC, compileE_faithful db o env senv hA a r, compileEs_faithful db o env senv hA bs r,
        sAnyEq_eq]
  | .notIn a bs, r => by
      simp [compileWith, sql3, evC, compileE_faithful db o env senv hA a r, compileEs_faithful db o env senv hA bs r,
        sAllNe_eq]
  | .inL a i, r => by
      obtain ⟨-, -, hok, hq⟩ := hA.2 i r
      simp only [compileWith, sql3, evC, SEnv.getL, Env.getL, hok, compileE_faithful db o env senv hA a r]
      rcases h : (env.getS i).lst with _ | l
      · simp
      · simp only [Option.isSome_some, ite_true, Option.bind_some, sAnyEq_eq]
        rw [anyK_map_mem _ _ _ (hq l h)]; simp [Function.comp_def]
  | .notInL a i, r => by
      obtain ⟨-, -, hok, hq⟩ := hA.2 i r
      simp only [compileWith, sql3, evC, SEnv.getL, Env.getL, hok, compileE_faithful db o env senv hA a r]
      rcases h : (env.getS i).lst with _ | l
      · simp
      · simp only [Option.isSome_some, ite_true, Option.bind_some, sAllNe_eq]
        rw [allK_map_mem _ _ _ (hq l h)]; simp [Function.comp_def]
  | .has f a, r => by
      simp only [compileWith, sql3, evC, compileE_faithful db o env senv hA a r, hasV, sAnyEq_eq, List.map_map]; rfl
  | .lacks f a, r => by
      simp only [compileWith, sql3, evC, compileE_faithful db o env senv hA a r, lacksV, sAllNe_eq, List.map_map]; rfl
  | .all cs, r => by simp [compileWith, sql3, evC, compileL_faithful db o env senv hA cs r, sAnd_eq]
  | .any cs, r => by simp [compileWith, sql3, evC, compileL_faithful db o env senv hA cs r, sOr_eq]
theorem compileEs_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (es : List (Ex F R)) (r : Rec F), sqlEs db o r (compileEs divS senv es) = evEs env db o r es
  | [], _ => by simp [compileEs, sqlEs, evEs]
  | e :: es, r => by
      simp [compileEs, sqlEs, evEs, compileE_faithful db o env senv hA e r, compileEs_faithful db o env senv hA es r]
theorem compileL_faithful (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (cs : List (Cond F R)) (r : Rec F), sqlL db o r (compileL divS senv cs) = evL env db o r cs
  | [], _ => by simp [compileL, sqlL, evL]
  | c :: cs, r => by
      simp [compileL, sqlL, evL, compile_faithful db o env senv hA c r, compileL_faithful db o env senv hA cs r]
end

/-! ## Fold: constant atoms decided before SQL -/

/-- TRUE, FALSE and NULL as trees. -/
def ofTri : Option Bool → Cond F R
  | some true => .all []
  | some false => .any []
  | none => .cmp .eq .null .null

/-- Recognizes the three constant trees. -/
def asTri : Cond F R → Option (Option Bool)
  | .all [] => some (some true)
  | .any [] => some (some false)
  | .cmp .eq .null .null => some none
  | _ => none

/-- A closed expression: no field, no `$record`, no aggregate. -/
def Ex.closed : Ex F R → Bool
  | .lit _ => true
  | .null => true
  | .ar _ a b => a.closed && b.closed
  | _ => false

/-- The value of a closed expression. -/
def evClosed : Ex F R → Option (Option ℚ)
  | .lit q => some (some q)
  | .null => some none
  | .ar op a b => arE op (evClosed a) (evClosed b)
  | _ => none

mutual
/-- A closed tree: every atom compares closed expressions (no `has`, `lacks`: their set side is a field). -/
def Cond.closed : Cond F R → Bool
  | .cmp _ a b => a.closed && b.closed
  | .isIn a bs => a.closed && bs.all Ex.closed
  | .notIn a bs => a.closed && bs.all Ex.closed
  | .inL _ _ => false
  | .notInL _ _ => false
  | .has _ _ => false
  | .lacks _ _ => false
  | .isNull _ => false
  | .notNull _ => false
  | .all cs => closedL cs
  | .any cs => closedL cs
def closedL : List (Cond F R) → Bool
  | [] => true
  | c :: cs => c.closed && closedL cs
end

lemma closedL_iff (cs : List (Cond F R)) : closedL cs = true ↔ ∀ c ∈ cs, c.closed = true := by
  induction cs with
  | nil => simp [closedL]
  | cons c cs ih => simp [closedL, ih]

def mkAll (cs : List (Cond F R)) : Cond F R :=
  if cs.all (fun c => (asTri c).isSome) then ofTri (allK (cs.map fun c => (asTri c).getD none))
  else if cs.any (fun c => asTri c == some (some false)) then .any [] else .all cs

def mkAny (cs : List (Cond F R)) : Cond F R :=
  if cs.all (fun c => (asTri c).isSome) then ofTri (anyK (cs.map fun c => (asTri c).getD none))
  else if cs.any (fun c => asTri c == some (some true)) then .all [] else .any cs

mutual
/-- `fold`: an atom over closed sides becomes TRUE, FALSE or NULL; an `all` with a FALSE child is FALSE, an `any`
with a TRUE child is TRUE, a group of constants is a constant. Aggregates' `where` trees are left as they are. -/
def fold : Cond F R → Cond F R
  | .cmp c a b => if a.closed && b.closed then ofTri (cmpV c (evClosed a).join (evClosed b).join) else .cmp c a b
  | .isIn a bs => if a.closed && bs.all Ex.closed
      then ofTri (anyK (bs.map fun b => cmpV .eq (evClosed a).join (evClosed b).join)) else .isIn a bs
  | .notIn a bs => if a.closed && bs.all Ex.closed
      then ofTri (allK (bs.map fun b => cmpV .ne (evClosed a).join (evClosed b).join)) else .notIn a bs
  | .inL a i => .inL a i
  | .notInL a i => .notInL a i
  | .has f a => .has f a
  | .lacks f a => .lacks f a
  | .isNull a => .isNull a
  | .notNull a => .notNull a
  | .all cs => mkAll (foldL cs)
  | .any cs => mkAny (foldL cs)
def foldL : List (Cond F R) → List (Cond F R)
  | [] => []
  | c :: cs => fold c :: foldL cs
end

lemma evL_eq (env : Env) (db : DB F R) (o r : Rec F) (cs : List (Cond F R)) :
    evL env db o r cs = cs.map (evC env db o r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [evL, ih]

lemma evEs_eq (env : Env) (db : DB F R) (o r : Rec F) (es : List (Ex F R)) :
    evEs env db o r es = es.map fun e => (evE env db o r e).join := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [evEs, ih]

lemma sqlL_eq (db : DB F R) (o r : Rec F) (cs : List (SCond F R)) : sqlL db o r cs = cs.map (sql3 db o r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [sqlL, ih]

lemma evC_ofTri (env : Env) (db : DB F R) (o r : Rec F) (t : Option Bool) : evC env db o r (ofTri t) = t := by
  rcases t with _ | _ | _ <;> simp [ofTri, evC, evL, allK, anyK, evE, cmpV]

lemma asTri_sound (env : Env) (db : DB F R) (o r : Rec F) (c : Cond F R) (t : Option Bool) (h : asTri c = some t) :
    evC env db o r c = t := by
  unfold asTri at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [evC, evL, allK, anyK, evE, cmpV]

lemma asTri_getD (env : Env) (db : DB F R) (o r : Rec F) (c : Cond F R) (h : (asTri c).isSome) :
    (asTri c).getD none = evC env db o r c := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht, asTri_sound env db o r c t ht]; rfl

lemma asTri_ofTri (t : Option Bool) : asTri (ofTri t : Cond F R) = some t := by
  rcases t with _ | _ | _ <;> rfl

lemma evClosed_eq (env : Env) (db : DB F R) (o r : Rec F) :
    ∀ (e : Ex F R), e.closed → evE env db o r e = evClosed e
  | .lit _, _ => rfl
  | .null, _ => rfl
  | .ar op a b, h => by
      simp only [Ex.closed, Bool.and_eq_true] at h
      simp [evE, evClosed, arE, evClosed_eq env db o r a h.1, evClosed_eq env db o r b h.2]
  | .col _, h | .outer _, h | .inp _, h | .ag _ _ _ _, h => by simp [Ex.closed] at h

lemma mkAll_sound (env : Env) (db : DB F R) (o r : Rec F) (cs : List (Cond F R)) :
    evC env db o r (mkAll cs) = allK (cs.map (evC env db o r)) := by
  unfold mkAll
  split_ifs with h1 h2
  · rw [evC_ofTri]; congr 1
    simp only [List.all_eq_true] at h1
    exact List.map_congr_left fun c hc => asTri_getD env db o r c (h1 c hc)
  · simp only [List.any_eq_true, beq_iff_eq] at h2
    obtain ⟨c, hc, hf⟩ := h2
    rw [(allK_false_iff _).2 (List.mem_map.2 ⟨c, hc, asTri_sound env db o r c _ hf⟩)]
    simp [evC, evL, anyK]
  · simp [evC, evL_eq]

lemma mkAny_sound (env : Env) (db : DB F R) (o r : Rec F) (cs : List (Cond F R)) :
    evC env db o r (mkAny cs) = anyK (cs.map (evC env db o r)) := by
  unfold mkAny
  split_ifs with h1 h2
  · rw [evC_ofTri]; congr 1
    simp only [List.all_eq_true] at h1
    exact List.map_congr_left fun c hc => asTri_getD env db o r c (h1 c hc)
  · simp only [List.any_eq_true, beq_iff_eq] at h2
    obtain ⟨c, hc, hf⟩ := h2
    rw [(anyK_true_iff _).2 (List.mem_map.2 ⟨c, hc, asTri_sound env db o r c _ hf⟩)]
    simp [evC, evL, allK]
  · simp [evC, evL_eq]

-- **fold_sound.** Folding never changes the judge's value, for every database and row: constant atoms are decided
-- before SQL (this replaces `requestTri`).
mutual
theorem fold_sound (env : Env) (db : DB F R) (o r : Rec F) : ∀ (c : Cond F R), evC env db o r (fold c) = evC env db o r c
  | .cmp c a b => by
      unfold fold
      split_ifs with h
      · simp only [Bool.and_eq_true] at h
        rw [evC_ofTri]; simp [evC, evClosed_eq env db o r a h.1, evClosed_eq env db o r b h.2]
      · rfl
  | .isIn a bs => by
      unfold fold
      split_ifs with h
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        rw [evC_ofTri]; simp only [evC, evEs_eq, evClosed_eq env db o r a h.1, List.map_map]
        congr 1; exact List.map_congr_left fun b hb => by simp [evClosed_eq env db o r b (h.2 b hb)]
      · rfl
  | .notIn a bs => by
      unfold fold
      split_ifs with h
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        rw [evC_ofTri]; simp only [evC, evEs_eq, evClosed_eq env db o r a h.1, List.map_map]
        congr 1; exact List.map_congr_left fun b hb => by simp [evClosed_eq env db o r b (h.2 b hb)]
      · rfl
  | .inL _ _ => rfl
  | .notInL _ _ => rfl
  | .has _ _ => rfl
  | .lacks _ _ => rfl
  | .isNull _ => rfl
  | .notNull _ => rfl
  | .all cs => by
      simp only [fold, mkAll_sound, ← evL_eq, foldL_sound env db o r cs, evC]
  | .any cs => by
      simp only [fold, mkAny_sound, ← evL_eq, foldL_sound env db o r cs, evC]
theorem foldL_sound (env : Env) (db : DB F R) (o r : Rec F) :
    ∀ (cs : List (Cond F R)), evL env db o r (foldL cs) = evL env db o r cs
  | [] => rfl
  | c :: cs => by simp only [foldL, evL, fold_sound env db o r c, foldL_sound env db o r cs]
end

-- **fold_closed.** A closed tree (every atom but `eq null` and `ne null` over literals, NULLs and their arithmetic: what
-- Bind leaves of such a condition on `$request`, `$actor`, `$old`, `$new` and `now` alone) folds to TRUE, FALSE or
-- NULL: it never reaches SQL. A closed `eq null`, `ne null` is not folded; SQL judges it the same (compile_faithful).
mutual
theorem fold_closed : ∀ (c : Cond F R), c.closed → ∃ t, fold c = ofTri t
  | .cmp c a b, h => by
      simp only [Cond.closed] at h; simp only [fold, h, ite_true]; exact ⟨_, rfl⟩
  | .isIn a bs, h => by
      simp only [Cond.closed] at h; simp only [fold, h, ite_true]; exact ⟨_, rfl⟩
  | .notIn a bs, h => by
      simp only [Cond.closed] at h; simp only [fold, h, ite_true]; exact ⟨_, rfl⟩
  | .inL _ _, h => by simp [Cond.closed] at h
  | .notInL _ _, h => by simp [Cond.closed] at h
  | .has _ _, h => by simp [Cond.closed] at h
  | .lacks _ _, h => by simp [Cond.closed] at h
  | .isNull _, h => by simp [Cond.closed] at h
  | .notNull _, h => by simp [Cond.closed] at h
  | .all cs, h => by
      have hc := foldL_closed cs (by simpa [Cond.closed, closedL_iff] using h)
      have : (foldL cs).all (fun c => (asTri c).isSome) := by
        simp only [List.all_eq_true]; intro c hm; obtain ⟨t, rfl⟩ := hc c hm; simp [asTri_ofTri]
      simp only [fold, mkAll, this, ite_true]; exact ⟨_, rfl⟩
  | .any cs, h => by
      have hc := foldL_closed cs (by simpa [Cond.closed, closedL_iff] using h)
      have : (foldL cs).all (fun c => (asTri c).isSome) := by
        simp only [List.all_eq_true]; intro c hm; obtain ⟨t, rfl⟩ := hc c hm; simp [asTri_ofTri]
      simp only [fold, mkAny, this, ite_true]; exact ⟨_, rfl⟩
theorem foldL_closed : ∀ (cs : List (Cond F R)), (∀ c ∈ cs, c.closed) → ∀ c ∈ foldL cs, ∃ t, c = ofTri t
  | [], _ => by simp [foldL]
  | c :: cs, h => by
      intro d hd
      simp only [foldL, List.mem_cons] at hd
      rcases hd with rfl | hd
      · obtain ⟨t, ht⟩ := fold_closed c (h c (by simp)); exact ⟨t, ht⟩
      · exact foldL_closed cs (fun c hc => h c (by simp [hc])) d hd
end

/-! ## Decision tables: one kind, FIRST or PRIORITY -/

inductive Hit | first | priority

/-- A row: when `when` is TRUE it gives the value `out` (an expression over the same inputs) and the list `fields`. -/
structure TRow (F R : Type) where
  when : Cond F R
  out : Ex F R
  fields : List F := []

/-- A table: its inputs in order, its hit policy, its output values in priority order (PRIORITY ranks by the first
position), an optional default, its rows in order. -/
structure Table (F R : Type) where
  inputs : List (Inp F R) := []
  hit : Hit
  order : List ℚ := []
  dflt : Option ℚ := none
  rows : List (TRow F R)

/-- A row as judged: the value of `when`, the value of `out`, the fields. -/
abbrev Ev (F : Type) := Option Bool × Option ℚ × List F

/-- FIRST: the first TRUE row gives its value; a NULL row before it, or a TRUE row whose value cannot be computed,
gives no result; no TRUE row gives the default. -/
def firstD (d : Option ℚ) : List (Ev F) → Option (ℚ × List F)
  | [] => d.map (·, [])
  | (some false, _, _) :: xs => firstD d xs
  | (some true, some v, fs) :: _ => some (v, fs)
  | _ :: _ => none

/-- The rank of a value: its first position in the order; a value outside it has none. -/
def rk (order : List ℚ) (o : Option ℚ) : Option ℕ :=
  o.bind fun v => if v ∈ order then some (order.idxOf v) else none

/-- The best rank among the TRUE rows. -/
def best (order : List ℚ) (xs : List (Ev F)) : Option ℕ :=
  (xs.filterMap fun x => if x.1 = some true then rk order x.2.1 else none).min?

/-- PRIORITY: every row FALSE gives the default; else the best-ranked value of the TRUE rows, unless a row not FALSE
could rank above it (a NULL row ranked above, any row whose value is not in the order); the fields are the union over
the TRUE rows of the winning rank. -/
def prioD (order : List ℚ) (d : Option ℚ) (xs : List (Ev F)) : Option (ℚ × List F) :=
  if xs.all (·.1 == some false) then d.map (·, []) else
  match best order xs with
  | none => none
  | some k =>
      if xs.all (fun x => x.1 == some false || (rk order x.2.1).any (k ≤ ·)) then
        some (order.getD k 0, (xs.filter fun x => x.1 == some true && rk order x.2.1 == some k).flatMap (·.2.2))
      else none

def decideD (h : Hit) (order : List ℚ) (d : Option ℚ) (xs : List (Ev F)) : Option (ℚ × List F) :=
  match h with
  | .first => firstD d xs
  | .priority => prioD order d xs

/-- The rows judged on record `r` with the inputs `env`; a value that cannot be computed is NULL here. -/
def evRows (env : Env) (db : DB F R) (r : Rec F) (rows : List (TRow F R)) : List (Ev F) :=
  rows.map fun x => (evC env db r r x.when, (evE env db r r x.out).join, x.fields)

/-- The judge of a table on record `r`: its inputs in order, then its rows; `none` is no result, refused. -/
def judge (t : Table F R) (db : DB F R) (r : Rec F) : Option (ℚ × List F) :=
  decideD t.hit t.order t.dflt (evRows (evIns db r t.inputs []) db r t.rows)

/-! ### FIRST -/

/-- **first_spec.** FIRST gives `(v, fs)` exactly when some row is TRUE with value `v` and fields `fs` and every row
before it is FALSE, or every row is FALSE and the default is `v`. -/
theorem first_spec (d : Option ℚ) (xs : List (Ev F)) (v : ℚ) (fs : List F) :
    firstD d xs = some (v, fs) ↔
      (∃ pre post, xs = pre ++ (some true, some v, fs) :: post ∧ ∀ y ∈ pre, y.1 = some false) ∨
      ((∀ y ∈ xs, y.1 = some false) ∧ d = some v ∧ fs = []) := by
  induction xs with
  | nil =>
      constructor
      · intro h; right; rcases d with _ | d <;> simp_all [firstD]
      · rintro (⟨pre, post, h, -⟩ | ⟨-, rfl, rfl⟩)
        · simp at h
        · rfl
  | cons x xs ih =>
      obtain ⟨w, o, gs⟩ := x
      constructor
      · intro h
        rcases w with _ | _ | _
        · simp [firstD] at h
        · rcases (ih.1 (by simpa [firstD] using h)) with ⟨pre, post, rfl, hp⟩ | ⟨ha, hd, hf⟩
          · left
            refine ⟨(some false, o, gs) :: pre, post, by simp, fun y hy => ?_⟩
            rcases List.mem_cons.1 hy with rfl | hy
            · rfl
            · exact hp y hy
          · right; exact ⟨by simpa using ha, hd, hf⟩
        · rcases o with _ | o
          · simp [firstD] at h
          · simp only [firstD, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            left; exact ⟨[], xs, by simp, by simp⟩
      · rintro (⟨pre, post, h, hp⟩ | ⟨ha, hd, hf⟩)
        · rcases pre with _ | ⟨y, pre⟩
          · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h; rfl
          · simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hw : w = some false := hp _ List.mem_cons_self
            subst hw
            exact ih.2 (Or.inl ⟨pre, post, rfl, fun y hy => hp y (by simp [hy])⟩)
        · have hw : w = some false := ha _ List.mem_cons_self
          subst hw
          exact ih.2 (Or.inr ⟨fun y hy => ha y (by simp [hy]), hd, hf⟩)

/-- **unknown_before_refuses.** Under FIRST a NULL row before every TRUE row gives no result. -/
theorem unknown_before_refuses (d : Option ℚ) (pre post : List (Ev F)) (o : Option ℚ) (fs : List F)
    (hp : ∀ y ∈ pre, y.1 = some false) : firstD d (pre ++ (none, o, fs) :: post) = none := by
  induction pre with
  | nil => rfl
  | cons y pre ih =>
      obtain ⟨w, o', gs⟩ := y
      have hw : w = some false := hp _ List.mem_cons_self
      subst hw
      exact ih fun z hz => hp z (by simp [hz])

/-! ### PRIORITY -/

lemma rk_eq_some (order : List ℚ) (o : Option ℚ) (k : ℕ) :
    rk order o = some k ↔ ∃ u ∈ order, o = some u ∧ order.idxOf u = k := by
  rcases o with _ | u <;> simp only [rk, Option.bind]
  · simp
  · split_ifs with h <;> simp [h, eq_comm]

/-- **prio_spec.** PRIORITY gives the value `v` exactly when every row is FALSE and the default is `v`, or `v` is a
declared value, some row is TRUE with value `v`, and every row not FALSE has a declared value ranked no higher. -/
theorem prio_spec (order : List ℚ) (d : Option ℚ) (xs : List (Ev F)) (v : ℚ) :
    (prioD order d xs).map Prod.fst = some v ↔
      ((∀ y ∈ xs, y.1 = some false) ∧ d = some v) ∨
      (v ∈ order ∧ (∃ x ∈ xs, x.1 = some true ∧ x.2.1 = some v) ∧
        ∀ y ∈ xs, y.1 = some false ∨ ∃ u ∈ order, y.2.1 = some u ∧ order.idxOf v ≤ order.idxOf u) := by
  unfold prioD
  by_cases hall : xs.all (·.1 == some false)
  · have ha : ∀ y ∈ xs, y.1 = some false := by simpa using hall
    simp only [hall, ite_true, Option.map_map]
    constructor
    · intro h; left; refine ⟨ha, ?_⟩; rcases d <;> simp_all
    · rintro (⟨-, rfl⟩ | ⟨-, ⟨x, hx, ht, -⟩, -⟩)
      · rfl
      · rw [ha x hx] at ht; cases ht
  · have hnot : ¬ ∀ y ∈ xs, y.1 = some false := by simpa using hall
    simp only [hall, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      right
      split at h
      · simp at h
      · rename_i k hk
        split_ifs at h with hc <;> [skip; simp at h]
        simp only [Option.map_some, Option.some.injEq] at h
        rw [best, List.min?_eq_some_iff] at hk
        obtain ⟨hkm, hkmin⟩ := hk
        obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.1 hkm
        split_ifs at hxk with hxt
        obtain ⟨u, hu, hxu, hku⟩ := (rk_eq_some _ _ _).1 hxk
        have hv : v = u := by
          rw [← h, ← hku, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu)]
          simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)]
        subst hv
        refine ⟨hu, ⟨x, hx, hxt, hxu⟩, fun y hy => ?_⟩
        have := List.all_eq_true.1 hc y hy
        simp only [Bool.or_eq_true, beq_iff_eq, Option.any_eq_true_iff_get, decide_eq_true_eq] at this
        rcases this with hf | ⟨hs, hle⟩
        · exact Or.inl hf
        · right
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
          obtain ⟨u', hu', hyu, hr'⟩ := (rk_eq_some _ _ _).1 hr
          refine ⟨u', hu', hyu, ?_⟩
          simp only [hr, Option.get_some] at hle; omega
    · rintro (⟨ha, -⟩ | ⟨hv, ⟨x, hx, hxt, hxv⟩, hy⟩)
      · exact absurd ha hnot
      · have hxk : rk order x.2.1 = some (order.idxOf v) := (rk_eq_some _ _ _).2 ⟨v, hv, hxv, rfl⟩
        have hb : best order xs = some (order.idxOf v) := by
          rw [best, List.min?_eq_some_iff]
          refine ⟨List.mem_filterMap.2 ⟨x, hx, by simp [hxt, hxk]⟩, fun b hb => ?_⟩
          obtain ⟨y, hy', hyb⟩ := List.mem_filterMap.1 hb
          split_ifs at hyb with hyt
          rcases hy y hy' with hf | ⟨u, hu, hyu, hle⟩
          · rw [hf] at hyt; cases hyt
          · obtain ⟨u', -, hyu', rfl⟩ := (rk_eq_some _ _ _).1 hyb
            rw [hyu] at hyu'; cases hyu'; exact hle
        rw [hb]
        simp only
        split_ifs with hc
        · simp only [Option.map_some, Option.some.injEq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv)]
          simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
        · refine absurd (List.all_eq_true.2 fun y hy' => ?_) hc
          rcases hy y hy' with hf | ⟨u, hu, hyu, hle⟩
          · simp [hf]
          · have : rk order y.2.1 = some (order.idxOf u) := (rk_eq_some _ _ _).2 ⟨u, hu, hyu, rfl⟩
            simp [this, hle]

/-- **no_match_refuses_value.** No TRUE row and (a NULL row, or no default): no result, under either hit policy. -/
theorem no_match_refuses_value (h : Hit) (order : List ℚ) (d : Option ℚ) (xs : List (Ev F))
    (hn : ∀ y ∈ xs, y.1 ≠ some true) (hu : (∃ y ∈ xs, y.1 = none) ∨ d = none) : decideD h order d xs = none := by
  cases h
  · simp only [decideD]
    induction xs with
    | nil => rcases hu with ⟨_, h, _⟩ | rfl <;> simp_all [firstD]
    | cons x xs ih =>
        obtain ⟨w, o, gs⟩ := x
        rcases w with _ | _ | _
        · rfl
        · apply ih (fun y hy => hn y (by simp [hy]))
          rcases hu with ⟨y, hy, hyn⟩ | hd
          · simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp at hyn
            · exact Or.inl ⟨y, hy, hyn⟩
          · exact Or.inr hd
        · exact absurd rfl (hn _ List.mem_cons_self)
  · simp only [decideD, prioD]
    have hb : best order xs = none := by
      rw [best, List.min?_eq_none_iff, List.filterMap_eq_nil_iff]
      intro y hy; simp [hn y hy]
    rcases hu with ⟨y, hy, hyn⟩ | rfl
    · have : ¬ xs.all (·.1 == some false) := by simp only [List.all_eq_true, beq_iff_eq, not_forall]; exact ⟨y, hy, by simp [hyn]⟩
      simp [this, hb]
    · split_ifs <;> simp [hb]

/-! ### SQL of "the table's result is v", and the list -/

/-- The rows SQL keeps: those whose `WHERE` is TRUE (FALSE and NULL drop it). -/
def sqlRows (s : SCond F R) (db : DB F R) (rs : List (Rec F)) : List (Rec F) :=
  rs.filter fun r => sql3 db r r s = some true

def wS (senv : SEnv F R) (x : TRow F R) : SCond F R := compile senv (fold x.when)
def isV (senv : SEnv F R) (x : TRow F R) (v : ℚ) : SCond F R := .cmp .eq (compileE divS senv x.out) (.lit v)

/-- FIRST, "the result is v": `(W₁ AND out₁ = v) OR (W₁ IS FALSE AND (…the rest…))`, the default at the end. -/
def firstIs (senv : SEnv F R) (d : Option ℚ) (v : ℚ) : List (TRow F R) → SCond F R
  | [] => if d = some v then .and [] else .or []
  | x :: xs => .or [.and [wS senv x, isV senv x v], .and [.isFalse (wS senv x), firstIs senv d v xs]]

/-- PRIORITY, "the result is v": a row is TRUE with value `v` and every row is FALSE or has a declared value ranked
no higher (`out = ANY(…)`), or every row is FALSE and the default is `v`. -/
def prioIs (senv : SEnv F R) (order : List ℚ) (d : Option ℚ) (v : ℚ) (rows : List (TRow F R)) : SCond F R :=
  .or [if v ∈ order then
        .and [.or (rows.map fun x => .and [wS senv x, isV senv x v]),
          .and (rows.map fun x => .or [.isFalse (wS senv x),
            .anyEq (compileE divS senv x.out) ((order.filter fun u => order.idxOf v ≤ order.idxOf u).map .lit)])]
      else .or [],
    if d = some v then .and (rows.map fun x => .isFalse (wS senv x)) else .or []]

/-- The SQL of "the result is v": the inputs inlined as subqueries, then the rows. -/
def tableIs (t : Table F R) (v : ℚ) : SCond F R :=
  match t.hit with
  | .first => firstIs (sIns t.inputs []) t.dflt v t.rows
  | .priority => prioIs (sIns t.inputs []) t.order t.dflt v t.rows

/-! ### The inlined inputs agree with the judge's -/

lemma lift_ev (env : Env) (db : DB F R) (o r : Rec F) : ∀ (e : Ex F R), evE env db o r (lift e) = evE env db o o e
  | .lit _ => rfl
  | .null => rfl
  | .col _ => rfl
  | .outer _ => rfl
  | .inp _ => rfl
  | .ar op a b => by simp only [lift, evE, lift_ev env db o r a, lift_ev env db o r b]
  | .ag _ _ _ _ => rfl

lemma agree_out (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (i : ℕ) (he : env.length ≤ i)
    (hs : senv.length ≤ i) : SAgree db o (env.getS i) (senv.getS i) := by
  intro r
  simp [Env.getS, SEnv.getS, List.getElem?_eq_none he, List.getElem?_eq_none hs, Slot.val, Slot.lst, SSlot.val,
    SSlot.lst, sqlE, sql3, sqlL, sOr]

lemma agree_nil (db : DB F R) (o : Rec F) : Agree db o [] ([] : SEnv F R) :=
  ⟨rfl, fun i => agree_out db o [] [] i (by simp) (by simp)⟩

lemma agree_snoc (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv)
    (s : Slot) (ss : SSlot F R) (hs : SAgree db o s ss) : Agree db o (env ++ [s]) (senv ++ [ss]) := by
  refine ⟨by simp [hA.1], fun i => ?_⟩
  rcases lt_trichotomy i env.length with h | rfl | h
  · have h' : i < senv.length := hA.1 ▸ h
    simp only [Env.getS, SEnv.getS, List.getElem?_append_left h, List.getElem?_append_left h']
    exact hA.2 i
  · have h1 : (env ++ [s])[env.length]? = some s := by simp
    have h2 : (senv ++ [ss])[env.length]? = some ss := by rw [← hA.1]; simp
    simp only [Env.getS, SEnv.getS, h1, h2, Option.getD_some]; exact hs
  · have := hA.1
    exact agree_out db o _ _ i (by simp; omega) (by simp; omega)

lemma in_agree (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv) :
    ∀ (e : Inp F R), SAgree db o (evIn db o env e) (sIn senv e)
  | .one e, r => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [evIn, sIn, Slot.val, SSlot.val]; rw [compileE_faithful db o env senv hA, lift_ev]
      · simp only [evIn, sIn, Slot.val, SSlot.val]; rw [okS_faithful db o env senv hA, lift_ev]
      · simp [evIn, sIn, Slot.lst, SSlot.lst, sql3, sqlL, sOr]
      · simp [evIn, Slot.lst]
  | .vals res f w, r => by
      have hrd := rowsOk_sem db o r res f _ _ (fun x => compile_faithful db o env senv hA w x)
      refine ⟨by simp [evIn, sIn, Slot.val, SSlot.val, sqlE], by simp [evIn, sIn, Slot.val, SSlot.val, sql3, sqlL, sOr],
        by cases hc : (db res).all fun x => (evC env db o x w).isSome <;>
          simp [evIn, sIn, Slot.lst, SSlot.lst, hrd, hc], ?_⟩
      intro l hl v
      cases hc : (db res).all fun x => (evC env db o x w).isSome <;>
        simp only [evIn, Slot.lst, hc, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq, Option.some.injEq] at hl
      subst hl
      have hx : ∀ x, sql3 db o x (.and [compile senv w, .isFalse (.isNull (.col f))]) = some true ↔
          (evC env db o x w = some true ∧ (x.v f).isSome) := by
        intro x
        rcases hc : evC env db o x w with _ | _ | _ <;> rcases hv : x.v f <;>
          simp [sql3, sqlL, sAnd, sqlE, compile_faithful db o env senv hA w x, hc, hv]
      simp only [sIn, SSlot.lst, sqlQ, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq, hx]
      constructor
      · rintro ⟨x, ⟨hm, hc, hs⟩, rfl⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨q, ⟨x, ⟨hm, hc⟩, hq⟩, hq.symm⟩
      · rintro ⟨q, ⟨x, ⟨hm, hc⟩, hq⟩, rfl⟩
        exact ⟨x, ⟨hm, hc, by simp [hq]⟩, hq⟩
  | .pathE res idf par dl dn K e, r => by
      have hu : [sqlE db o o (compileE divS senv (lift e))].filterMap id = ((evE env db o o e).join).toList := by
        rw [compileE_faithful db o env senv hA, lift_ev]; cases (evE env db o o e).join <;> rfl
      have hok : sql3 db o r (okS divS senv (lift e)) = some (evE env db o o e).isSome := by
        rw [okS_faithful db o env senv hA, lift_ev]
      have hp : sql3 db o r (.pathOk res idf par dl dn K (.one (compileE divS senv (lift e)))) =
          some (Path.levelCTE (pathEdges (db res) idf par dl dn) ((evE env db o o e).join.toList) K).isSome := by
        simp only [sql3, sqlQ, hu]
      refine ⟨by simp [evIn, sIn, Slot.val, SSlot.val, sqlE], by simp [evIn, sIn, Slot.val, SSlot.val, sql3, sqlL, sOr],
        ?_, ?_⟩
      · simp only [evIn, sIn, Slot.lst, SSlot.lst]
        rw [sql_and2 db o r _ _ _ _ hok hp]
        cases hev : evE env db o o e with
        | none => simp
        | some u =>
            simp only [Option.isSome_some, Bool.true_and, Option.join_some, Option.bind_some]
            rw [(Path.level_agree _ _ _ (fun _ => Iff.rfl) K).1]
      · intro l hl v
        simp only [evIn, Slot.lst, Option.bind_eq_some_iff] at hl
        obtain ⟨u, hu', hl⟩ := hl
        change v ∈ sqlQ db o (.path res idf par dl dn K (.one (compileE divS senv (lift e)))) ↔ _
        simp only [sqlQ, hu, hu', Option.join_some, List.mem_map]
        have hm := (Path.level_agree (pathEdges (db res) idf par dl dn) _ _ (fun _ => Iff.rfl) K).2 l hl
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).1 hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).2 hy, rfl⟩
  | .pathL res idf par dl dn K j, r => by
      obtain ⟨-, -, hok, hq⟩ := hA.2 j r
      have hst : ∀ l0, (env.getS j).lst = some l0 →
          ∀ a, a ∈ (sqlQ db o (senv.getS j).lst.1).filterMap id ↔ a ∈ l0 := by
        intro l0 h0 a; rw [List.mem_filterMap]; simp [hq l0 h0]
      refine ⟨by simp [evIn, sIn, Slot.val, SSlot.val, sqlE], by simp [evIn, sIn, Slot.val, SSlot.val, sql3, sqlL, sOr],
        ?_, ?_⟩
      · change sql3 db o r (.and [(senv.getS j).lst.2, .pathOk res idf par dl dn K (senv.getS j).lst.1]) =
          some (((env.getS j).lst).bind fun l => Path.pathK (pathEdges (db res) idf par dl dn) l K).isSome
        have hp : sql3 db o r (.pathOk res idf par dl dn K (senv.getS j).lst.1) = some (Path.levelCTE
            (pathEdges (db res) idf par dl dn) ((sqlQ db o (senv.getS j).lst.1).filterMap id) K).isSome := by
          simp only [sql3]
        rw [sql_and2 db o r _ _ _ _ hok hp]
        cases hl0 : (env.getS j).lst with
        | none => simp
        | some l0 =>
            simp only [Option.isSome_some, Bool.true_and, Option.bind_some]
            rw [(Path.level_agree _ _ _ (hst l0 hl0) K).1]
      · intro l hl v
        change ((env.getS j).lst).bind (fun l => Path.pathK (pathEdges (db res) idf par dl dn) l K) = some l at hl
        obtain ⟨l0, h0, hl⟩ := Option.bind_eq_some_iff.1 hl
        have hm := (Path.level_agree _ _ _ (hst l0 h0) K).2 l hl
        change v ∈ sqlQ db o (.path res idf par dl dn K (senv.getS j).lst.1) ↔ _
        simp only [sqlQ, List.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).1 hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).2 hy, rfl⟩
  | .req f, r => by
      refine ⟨by simp [evIn, sIn, Slot.val, SSlot.val, sqlE], by simp [evIn, sIn, Slot.val, SSlot.val, sql3, sqlL, sOr],
        ?_, fun l hl v => ?_⟩
      · simp only [evIn, sIn, Slot.lst, SSlot.lst]
        cases hs : o.s f with
        | none => simp [okSet, sql3, sqlE, sqlL, sOr, sqlQ, hs, sAnyEq, sAllNe, cmpV]
        | some l =>
            by_cases h0 : (0 : ℚ) ∈ l
            · simp [okSet, sql3, sqlE, sqlL, sOr, sqlQ, hs, sAnyEq, sAllNe, cmpV, Cmp.test, h0]
            · simp [okSet, sql3, sqlE, sqlL, sOr, sqlQ, hs, sAnyEq, sAllNe, cmpV, Cmp.test, h0]
      · simp only [evIn, Slot.lst] at hl
        simp [sIn, SSlot.lst, sqlQ, hl]

lemma ins_agree (db : DB F R) (o : Rec F) :
    ∀ (es : List (Inp F R)) (env : Env) (senv : SEnv F R), Agree db o env senv →
      Agree db o (evIns db o es env) (sIns es senv)
  | [], _, _, h => h
  | e :: es, env, senv, h => ins_agree db o es _ _ (agree_snoc db o env senv h _ _ (in_agree db o env senv h e))

section sqlTruth
variable (db : DB F R) (o r : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv)

lemma sql_and_true (cs : List (SCond F R)) : sql3 db o r (.and cs) = some true ↔ ∀ c ∈ cs, sql3 db o r c = some true := by
  simp [sql3, sqlL_eq, sAnd_eq, allK_true_iff]

lemma sql_or_true (cs : List (SCond F R)) : sql3 db o r (.or cs) = some true ↔ ∃ c ∈ cs, sql3 db o r c = some true := by
  rw [sql3, sqlL_eq, sOr_eq, anyK_true_iff]; simp [eq_comm]

lemma sql_isFalse_true (c : SCond F R) : sql3 db o r (.isFalse c) = some true ↔ sql3 db o r c = some false := by
  simp [sql3]

include hA in
lemma wS_eq (x : TRow F R) : sql3 db o r (wS senv x) = evC env db o r x.when := by
  rw [wS, compile, compile_faithful db o env senv hA, fold_sound]

include hA in
lemma isV_true (x : TRow F R) (v : ℚ) :
    sql3 db o r (isV senv x v) = some true ↔ (evE env db o r x.out).join = some v := by
  rw [isV, sql3, compileE_faithful db o env senv hA]; simp only [sqlE]
  rcases (evE env db o r x.out).join <;> simp [cmpV, Cmp.test]

lemma anyEq_true (a : SEx F R) (us : List ℚ) :
    sql3 db o r (.anyEq a (us.map .lit)) = some true ↔ ∃ u ∈ us, sqlE db o r a = some u := by
  have : sqlEs db o r (us.map .lit) = us.map some := by induction us <;> simp_all [sqlEs, sqlE]
  rw [sql3, this, sAnyEq_eq, anyK_true_iff]
  rcases sqlE db o r a with _ | q
  · simp [cmpV]
  · simp only [List.map_map, List.mem_map, Function.comp_def, cmpV, Cmp.test, Option.some.injEq]
    constructor <;> rintro ⟨u, hu, h⟩ <;> exact ⟨u, hu, by simp_all⟩

end sqlTruth

lemma firstIs_true (db : DB F R) (r : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db r env senv)
    (d : Option ℚ) (v : ℚ) (rows : List (TRow F R)) :
    sql3 db r r (firstIs senv d v rows) = some true ↔ (firstD d (evRows env db r rows)).map Prod.fst = some v := by
  induction rows with
  | nil => unfold firstIs; split_ifs with h <;> simp [h, sql3, sqlL, sAnd, sOr, evRows, firstD]
  | cons x xs ih =>
      simp only [firstIs, sql_or_true, sql_and_true, List.mem_cons, List.not_mem_nil,
        exists_eq_or_imp, forall_eq_or_imp, exists_eq_left, forall_eq, or_false, sql_isFalse_true,
        wS_eq db r r env senv hA, isV_true db r r env senv hA, ih, evRows, List.map_cons]
      simp only [evRows] at ih
      rcases evC env db r r x.when with _ | _ | _
      · simp [firstD]
      · simp [firstD]
      · rcases (evE env db r r x.out).join with _ | u <;> simp [firstD]

lemma prioIs_true (db : DB F R) (r : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db r env senv)
    (order : List ℚ) (d : Option ℚ) (v : ℚ) (rows : List (TRow F R)) :
    sql3 db r r (prioIs senv order d v rows) = some true ↔
      (prioD order d (evRows env db r rows)).map Prod.fst = some v := by
  rw [prio_spec]
  simp only [prioIs, sql_or_true, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left]
  rw [or_comm]
  apply or_congr
  · split_ifs with hd
    · simp [sql_and_true, sql_isFalse_true, wS_eq db r r env senv hA, evRows, hd]
    · simp [sql3, sqlL, sOr, hd]
  · split_ifs with hv
    · simp only [sql_and_true, sql_or_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and,
        wS_eq db r r env senv hA, isV_true db r r env senv hA, evRows]
      simp [hv, and_assoc, sql_isFalse_true, wS_eq db r r env senv hA, anyEq_true,
        compileE_faithful db r env senv hA]
      intro _ _ _ _
      exact forall₂_congr fun _ _ => or_congr_right (exists_congr fun _ => and_congr_right fun _ => and_comm)
    · simp [sql3, sqlL, sOr, hv]

/-- **list_is_get.** For every table, value, database and resource: the rows whose SQL "the result is v" (the inputs
inlined as subqueries) is TRUE are exactly the records the judge gives the value `v`, in the same order. -/
theorem list_is_get (t : Table F R) (v : ℚ) (db : DB F R) (res : R) :
    sqlRows (tableIs t v) db (db res) = (db res).filter fun r => (judge t db r).map Prod.fst == some v := by
  unfold sqlRows
  congr 1; funext r
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  have hA := ins_agree db r t.inputs [] [] (agree_nil db r)
  obtain ⟨ins, h, order, d, rows⟩ := t
  cases h
  · exact firstIs_true db r _ _ hA d v rows
  · exact prioIs_true db r _ _ hA order d v rows

/-! ## Permission is data: output `effect`, order `[deny, allow]`, PRIORITY, default deny -/

def deny : ℚ := 0
def allow : ℚ := 1

/-- A permission table from inputs and rows `(is allow, when)`. -/
def perm (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) : Table F R :=
  ⟨ins, .priority, [deny, allow], some deny, rows.map fun x => ⟨x.2, .lit (if x.1 then allow else deny), []⟩⟩

/-- The inputs of a table computed at record `r`. -/
abbrev envOf (ins : List (Inp F R)) (db : DB F R) (r : Rec F) : Env := evIns db r ins []

abbrev admits (t : Table F R) (db : DB F R) (r : Rec F) : Prop := (judge t db r).map Prod.fst = some allow

/-- **decide_spec.** A permission table admits exactly when an allow row is TRUE and every deny row is FALSE. -/
theorem decide_spec (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) (db : DB F R) (r : Rec F) :
    admits (perm ins rows) db r ↔ (∃ a ∈ rows, a.1 = true ∧ evC (envOf ins db r) db r r a.2 = some true) ∧
      ∀ d ∈ rows, d.1 = false → evC (envOf ins db r) db r r d.2 = some false := by
  unfold admits judge perm
  simp only [decideD]
  rw [prio_spec]
  simp only [evRows, List.map_map, List.mem_map, Function.comp_def, evE, Option.join_some, deny, allow]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, ⟨_, ⟨a, ha, rfl⟩, ht, hv⟩, hy⟩)
    · norm_num at h
    · refine ⟨⟨a, ha, ?_, ht⟩, fun d hd hdf => ?_⟩
      · cases h : a.1 <;> simp_all
      · rcases hy _ ⟨d, hd, rfl⟩ with hf | ⟨u, hu, hdu, hle⟩
        · exact hf
        · simp only [hdf] at hdu; simp at hu; rcases hu with rfl | rfl <;> simp_all
  · rintro ⟨⟨a, ha, hat, ht⟩, hd⟩
    right
    refine ⟨by simp, ⟨_, ⟨a, ha, rfl⟩, ht, by simp [hat]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    cases hyb : y.1
    · exact Or.inl (hd y hy hyb)
    · right; exact ⟨1, by simp, by simp, le_refl _⟩

/-- **no_match_refuses.** No allow row TRUE: refused. -/
theorem no_match_refuses (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) (db : DB F R) (r : Rec F)
    (h : ∀ a ∈ rows, a.1 = true → evC (envOf ins db r) db r r a.2 ≠ some true) : ¬ admits (perm ins rows) db r := fun hj =>
  let ⟨⟨a, ha, he, ht⟩, _⟩ := (decide_spec ins rows db r).1 hj
  h a ha he ht

/-- **deny_wins.** A deny row TRUE refuses, whatever the allow rows say. -/
theorem deny_wins (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) (db : DB F R) (r : Rec F) (d : Bool × Cond F R) (hd : d ∈ rows)
    (he : d.1 = false) (ht : evC (envOf ins db r) db r r d.2 = some true) : ¬ admits (perm ins rows) db r := fun hj => by
  have := ((decide_spec ins rows db r).1 hj).2 d hd he
  rw [ht] at this; cases this

/-- **unknown_refuses.** A deny row whose value cannot be computed (NULL) refuses. -/
theorem unknown_refuses (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) (db : DB F R) (r : Rec F) (d : Bool × Cond F R)
    (hd : d ∈ rows) (he : d.1 = false) (hn : evC (envOf ins db r) db r r d.2 = none) : ¬ admits (perm ins rows) db r := fun hj => by
  have := ((decide_spec ins rows db r).1 hj).2 d hd he
  rw [hn] at this; cases this

/-- **unknown_allow_inert.** An allow row at NULL never admits: adding it changes no decision. -/
theorem unknown_allow_inert (ins : List (Inp F R)) (rows : List (Bool × Cond F R)) (db : DB F R) (r : Rec F) (c : Cond F R)
    (hn : evC (envOf ins db r) db r r c = none) : admits (perm ins (rows ++ [(true, c)])) db r ↔ admits (perm ins rows) db r := by
  rw [decide_spec, decide_spec]
  simp [hn, or_imp, forall_and]

/-! ## Controls: each shows a rule of the design is needed -/

/-- A purchase order and a database with no line. -/
def po : Rec Unit := ⟨fun _ => some 1, fun _ => none⟩
def noLines : DB Unit Unit := fun _ => []
/-- Input 0: `sum(po_lines.amount)`. -/
def sumLines : Ex Unit Unit := .ag .sum () () (.all [])
/-- `within-limit`: `5000 >= $input.0`. -/
def withinLimit : Cond Unit Unit := .cmp .le (.inp 0) (.lit 5000)
/-- `no-agent-over-10k`: `$input.0 > 10000`. -/
def overTenK : Cond Unit Unit := .cmp .lt (.lit 10000) (.inp 0)

/-- **empty_sum_story.** An order with no line: the sum is 0, so `within-limit` (`5000 >= 0`) is TRUE, admitted and
listed; the deny row `no-agent-over-10k` (`sum > 10000`) is FALSE, in the judge and in SQL. -/
theorem empty_sum_story :
    admits (perm [sumLines] [(true, withinLimit)]) noLines po ∧
      (sqlRows (tableIs (perm [sumLines] [(true, withinLimit)]) allow) noLines [po]).length = 1 ∧
      evC (envOf [sumLines] noLines po) noLines po po overTenK = some false ∧
      sql3 noLines po po (compile (sIns [sumLines] []) overTenK) = some false := by
  decide +kernel

/-- A store holding one line of another order: order 2 (the model's one field is the line's order here). -/
def otherLines : DB Unit Unit := fun _ => [⟨fun _ => some 2, fun _ => none⟩]
/-- A store holding one line whose order is NULL. -/
def nullOrder : DB Unit Unit := fun _ => [⟨fun _ => none, fun _ => none⟩]
/-- Input 0: the sum over the lines of the record decided, `where line.order = $record.id`. -/
def sumMine : Ex Unit Unit := .ag .sum () () (.cmp .eq (.col ()) (.outer ()))

/-- **other_lines_story.** Order 1, the store holds only a line of order 2: no line matches, the sum is 0;
`within-limit` is admitted and listed, `no-agent-over-10k` is FALSE in SQL, and PRIORITY `[allow, deny over-10k]`
admits. A line whose order is NULL makes the `where` NULL: the sum cannot be computed, refused and not listed. -/
theorem other_lines_story :
    admits (perm [sumMine] [(true, withinLimit)]) otherLines po ∧
      (sqlRows (tableIs (perm [sumMine] [(true, withinLimit)]) allow) otherLines [po]).length = 1 ∧
      sql3 otherLines po po (compile (sIns [sumMine] []) overTenK) = some false ∧
      admits (perm [sumMine] [(true, .all []), (false, overTenK)]) otherLines po ∧
      ¬ admits (perm [sumMine] [(true, withinLimit)]) nullOrder po ∧
      (sqlRows (tableIs (perm [sumMine] [(true, withinLimit)]) allow) nullOrder [po]).length = 0 := by
  decide +kernel

/-- **empty_sum_sql_breaks.** An order with no line: the judge says `within-limit` is TRUE. SQL's plain `sum`, without
`coalesce`, is NULL over no row, and so is `coalesce(sum, 0)` under the guard `count(*) > 0` of `min` and `max`: either
compile makes the row NULL and drops from the list an order the get admits. -/
theorem empty_sum_sql_breaks :
    evC (envOf [sumLines] noLines po) noLines po po withinLimit = some true ∧
      sql3 noLines po po (.cmp .le (.caseE (okNN () () (.and [])) (.agg .sum () () (.and []))) (.lit 5000)) = none ∧
      sql3 noLines po po
        (.cmp .le (.caseE (okAg () () (.and [])) (.coalesce (.agg .sum () () (.and [])) (.lit 0))) (.lit 5000)) = none := by
  decide +kernel

/-- A judge that skips an unknown row: it reads NULL as FALSE. -/
def skipU (xs : List (Ev F)) : List (Ev F) := xs.map fun x => (some (x.1.getD false), x.2)

/-- **first_skip_breaks.** FIRST, a NULL row before a TRUE row: no result; skipping it gives the second row's value. -/
theorem first_skip_breaks :
    firstD (F := Unit) none [(none, some 1, []), (some true, some 2, [])] = none ∧
      firstD (F := Unit) none (skipU [(none, some 1, []), (some true, some 2, [])]) = some (2, []) := by
  decide +kernel

/-- Two lines: 5 and one with no amount. -/
def nullLines : DB Unit Unit := fun _ => [⟨fun _ => some 5, fun _ => none⟩, ⟨fun _ => none, fun _ => none⟩]

/-- **two_valued_deny_breaks.** PRIORITY: an agent approves an order with a line that has no amount, so the sum and
`no-agent-over-10k` are NULL. The table gives no result (refused) and the list drops the order; a judge that skips the
NULL deny row admits. -/
theorem two_valued_deny_breaks :
    (judge (perm [sumLines] [(true, .all []), (false, overTenK)]) nullLines po).map Prod.fst = none ∧
      (sqlRows (tableIs (perm [sumLines] [(true, .all []), (false, overTenK)]) allow) nullLines [po]).length = 0 ∧
      (prioD [deny, allow] (some deny) (skipU (evRows (envOf [sumLines] nullLines po) nullLines po
        (perm [sumLines] [(true, .all []), (false, overTenK)]).rows))).map Prod.fst = some allow := by
  decide +kernel

/-- Integer `/` in SQL: `div(a, NULLIF(b, 0))`, no scale. -/
def intDiv (a b : SEx Unit Unit) : SEx Unit Unit := .pdiv a (.nullif b (.lit 0))

/-- **int_div_breaks.** `7 / 2 = 3.5`: the judge says TRUE, a compile with integer division says FALSE (7/2 = 3). -/
theorem int_div_breaks :
    evC [] noLines po po (.cmp .eq (.ar .div (.lit 7) (.lit 2)) (.lit (7 / 2))) = some true ∧
      sql3 noLines po po (compileWith intDiv [] (.cmp .eq (.ar .div (.lit 7) (.lit 2)) (.lit (7 / 2)))) =
        some false := by
  decide +kernel

/-- **round_div_breaks.** `0.666666666666 < 2 / 3`: truncated at scale 12 the judge says FALSE; PostgreSQL's `/`,
rounded at scale 16, says TRUE. -/
theorem round_div_breaks :
    evC [] noLines po po (.cmp .lt (.lit (666666666666 / 10 ^ 12)) (.ar .div (.lit 2) (.lit 3))) = some false ∧
      sql3 noLines po po
        (compileWith .rdiv [] (.cmp .lt (.lit (666666666666 / 10 ^ 12)) (.ar .div (.lit 2) (.lit 3)))) = some true := by
  decide +kernel

/-- `eq null` on `1 / 0`. -/
def divZeroNull : Cond Unit Unit := .isNull (.ar .div (.lit 1) (.lit 0))

/-- **div_zero_breaks.** `1 / 0 eq null`: the division cannot be computed, so the row is NULL, refused and not listed;
a compile whose `okS` forgets "the divisor is not 0" (`NULLIF` alone, the value NULL) says TRUE. -/
theorem div_zero_breaks :
    ¬ admits (perm [] [(true, divZeroNull)]) noLines po ∧
      (sqlRows (tableIs (perm [] [(true, divZeroNull)]) allow) noLines [po]).length = 0 ∧
      sql3 noLines po po (.caseC (.and [.and [], .and []]) (.isNull (divS (.lit 1) (.lit 0)))) = some true := by
  decide +kernel

/-- **skip_null_breaks.** A line with no amount: the sum meets a NULL and cannot be computed, `within-limit` is NULL,
refused and not listed; SQL's plain `sum`, which skips the NULL, says `5 <= 5000` and would list it. -/
theorem skip_null_breaks :
    ¬ admits (perm [sumLines] [(true, withinLimit)]) nullLines po ∧
      (sqlRows (tableIs (perm [sumLines] [(true, withinLimit)]) allow) nullLines [po]).length = 0 ∧
      sql3 nullLines po po (.cmp .le (.agg .sum () () (.and [])) (.lit 5000)) = some true := by
  decide +kernel

/-- **is_null_breaks.** `$input.0 eq null` on a sum that cannot be computed is NULL, not TRUE: refused, not listed. An
`IS NULL` without the `CASE` on "it can be computed" says TRUE. -/
theorem is_null_breaks :
    ¬ admits (perm [sumLines] [(true, .isNull (.inp 0))]) nullLines po ∧
      (sqlRows (tableIs (perm [sumLines] [(true, .isNull (.inp 0))]) allow) nullLines [po]).length = 0 ∧
      sql3 nullLines po po (.isNull ((sIns [sumLines] []).get 0).1) = some true := by
  decide +kernel

/-! ## Witnesses -/

inductive RF | id | amount | version | refundId | refundVersion
  deriving DecidableEq
inductive RR | refunds | approvals

/-- Refund 1 at version 3. -/
def refund (amt : ℚ) : Rec RF :=
  ⟨fun | .id => some 1 | .amount => some amt | .version => some 3 | _ => none, fun _ => none⟩

/-- An approval of refund 1 at version `v`. -/
def appr (v : ℚ) : Rec RF := ⟨fun | .refundId => some 1 | .refundVersion => some v | _ => none, fun _ => none⟩

def refundDB (amt : ℚ) (vs : List ℚ) : DB RF RR
  | .refunds => [refund amt]
  | .approvals => vs.map appr

/-- Input 0, `approvals`: the approvals of `$record.id` at `$old.version`, bound to 3. -/
def approvals : Ex RF RR :=
  .ag .count .approvals .id (.all [.cmp .eq (.col .refundId) (.outer .id), .cmp .eq (.col .refundVersion) (.lit 3)])

/-- The example refund rows bound for an `approve` (`$request.action eq approve` is TRUE, `eq cancel` FALSE). -/
def refundRows : List (Bool × Cond RF RR) :=
  [(true, .all [ofTri (some true), .cmp .le (.col .amount) (.lit 500), .cmp .le (.lit 1) (.inp 0)]),
   (true, .all [ofTri (some true), .cmp .le (.lit 2) (.inp 0)]),
   (false, .all [ofTri (some false), .cmp .eq .null (.lit 0)])]

/-- **refund_story.** 400 with one approval at the current version: admitted, and listed. The approval at an older
version does not count: refused, and not listed. 600 needs two: one is refused, two are admitted. -/
theorem refund_story :
    admits (perm [approvals] refundRows) (refundDB 400 [3]) (refund 400) ∧
      (sqlRows (tableIs (perm [approvals] refundRows) allow) (refundDB 400 [3]) [refund 400]).length = 1 ∧
      ¬ admits (perm [approvals] refundRows) (refundDB 400 [2]) (refund 400) ∧
      (sqlRows (tableIs (perm [approvals] refundRows) allow) (refundDB 400 [2]) [refund 400]).length = 0 ∧
      ¬ admits (perm [approvals] refundRows) (refundDB 600 [3]) (refund 600) ∧
      admits (perm [approvals] refundRows) (refundDB 600 [3, 3]) (refund 600) := by
  decide +kernel

/-- A FIRST table returning a computed value: a fee of 0 up to 100, else 1% of the amount up to 1000, else none. -/
def feeTable : Table RF RR :=
  ⟨[], .first, [], none, [⟨.cmp .le (.col .amount) (.lit 100), .lit 0, []⟩,
    ⟨.cmp .le (.col .amount) (.lit 1000), .ar .mul (.col .amount) (.lit (1 / 100)), []⟩]⟩

/-- **fee_story.** 50 pays 0, 400 pays 4 (get and list agree), 2000 has no row and no default, a NULL amount has no
result. -/
theorem fee_story :
    judge feeTable (refundDB 50 []) (refund 50) = some (0, []) ∧
      judge feeTable (refundDB 400 []) (refund 400) = some (4, []) ∧
      (sqlRows (tableIs feeTable 4) (refundDB 400 []) [refund 400]).length = 1 ∧
      judge feeTable (refundDB 2000 []) (refund 2000) = none ∧
      judge feeTable (refundDB 0 []) ⟨fun _ => none, fun _ => none⟩ = none := by
  decide +kernel

/-- A record with no amount. -/
def blank : Rec RF := ⟨fun | .id => some 1 | _ => none, fun _ => none⟩

/-- A PRIORITY table: `allow` with the field `amount` when the amount is empty, `allow` with `version` when input 1 is 0,
where input 0 counts the approvals and input 1 is input 0 times 2; input 2 reads input 3, which comes after it. -/
def nullTable : Table RF RR :=
  ⟨[.one approvals, .one (.ar .mul (.inp 0) (.lit 2)), .one (.inp 3)], .priority, [deny, allow], some deny,
    [⟨.isNull (.col .amount), .lit allow, [.amount]⟩, ⟨.cmp .eq (.inp 1) (.lit 0), .lit allow, [.version]⟩,
     ⟨.notNull (.col .amount), .lit deny, []⟩]⟩

/-- **null_story.** A record with no amount and no approval: `amount eq null` is TRUE, `ne null` FALSE; `count` of
nothing is 0, so input 1 is 0; the fields are the union of both allow rows; get and list agree. The same rows with
`$input.2 eq null` (a later input) give no result, and so does `ne null`. -/
theorem null_story :
    judge nullTable (refundDB 0 []) blank = some (allow, [.amount, .version]) ∧
      (sqlRows (tableIs nullTable allow) (refundDB 0 []) [blank]).length = 1 ∧
      judge { nullTable with rows := [⟨.isNull (.inp 2), .lit allow, []⟩] } (refundDB 0 []) blank = none ∧
      judge { nullTable with rows := [⟨.notNull (.inp 2), .lit allow, []⟩] } (refundDB 0 []) blank = none := by
  decide +kernel

/-! ## Lists: `values` and `path` -/

lemma anyK_null (l : List ℚ) :
    anyK (l.map fun x => cmpV .eq none (some x)) = if l = [] then some false else none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons, anyK, List.foldr_cons] at ih ⊢
      rw [ih]; split_ifs <;> simp_all [kOr, cmpV]

lemma anyK_val (q : ℚ) (l : List ℚ) : anyK (l.map fun x => cmpV .eq (some q) (some x)) = some (decide (q ∈ l)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons, anyK, List.foldr_cons] at ih ⊢
      rw [ih]
      by_cases h : q = x
      · simp [kOr, cmpV, Cmp.test, h]
      · have hb : (q == x) = false := beq_false_of_ne h
        simp only [cmpV, Cmp.test, hb, List.mem_cons, h, false_or]
        generalize decide (q ∈ l) = b; cases b <;> rfl

lemma allK_ne (a : Option ℚ) (l : List ℚ) :
    allK (l.map fun x => cmpV .ne a (some x)) = (anyK (l.map fun x => cmpV .eq a (some x))).map not := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons, allK, anyK, List.foldr_cons] at ih ⊢
      rw [ih]
      generalize List.foldr kOr (some false) _ = t
      rcases a with _ | q
      · rcases t with _ | _ | _ <;> rfl
      · by_cases h : q = x
        · subst h; rcases t with _ | _ | _ <;> simp [kAnd, kOr, cmpV, Cmp.test]
        · have hb : (q == x) = false := beq_false_of_ne h
          have hn : (q != x) = true := by simp [h]
          rcases t with _ | _ | _ <;> simp only [kAnd, kOr, cmpV, Cmp.test, hb, hn] <;> rfl

/-- **inL_spec.** `a in $input.i`, all three values: NULL when the list cannot be computed; else TRUE or FALSE by
membership when `a` has a value; when `a` is empty or cannot be computed, FALSE on the empty list and NULL otherwise
(PostgreSQL's `NULL = ANY('{}')`). -/
theorem inL_spec (env : Env) (db : DB F R) (o r : Rec F) (a : Ex F R) (i : ℕ) :
    evC env db o r (.inL a i) = (env.getL i).bind fun l => match (evE env db o r a).join with
      | some q => some (decide (q ∈ l))
      | none => if l = [] then some false else none := by
  simp only [evC]
  rcases env.getL i with _ | l
  · rfl
  · simp only [Option.bind_some]
    rcases (evE env db o r a).join with _ | q
    · exact anyK_null l
    · exact anyK_val q l

/-- **notInL_spec.** `a not_in $input.i` is the Kleene negation of `a in $input.i`: NULL stays NULL. -/
theorem notInL_spec (env : Env) (db : DB F R) (o r : Rec F) (a : Ex F R) (i : ℕ) :
    evC env db o r (.notInL a i) = (evC env db o r (.inL a i)).map not := by
  simp only [evC]
  rcases env.getL i with _ | l
  · rfl
  · exact allK_ne _ l

/-- **values_spec.** A `values` input none of whose rows errs (every `where` TRUE or FALSE) can be computed; its members
are the non-empty values of the field over the rows whose `where` is TRUE. -/
theorem values_spec (db : DB F R) (o : Rec F) (env : Env) (res : R) (f : F) (w : Cond F R)
    (h : ∀ x ∈ db res, errC env db o x w = false) :
    ∃ l, (evIn db o env (.vals res f w)).lst = some l ∧
      ∀ y, y ∈ l ↔ ∃ x ∈ db res, evC env db o x w = some true ∧ x.v f = some y := by
  have hall : ((db res).all fun x => (evC env db o x w).isSome) = true := by
    rw [List.all_eq_true]; intro x hx
    have := h x hx; simp only [errC, Option.isNone_eq_false_iff] at this; exact this
  refine ⟨_, by simp only [evIn, Slot.lst, hall, ite_true]; rfl, fun y => ?_⟩
  simp only [List.mem_filterMap, List.mem_filter, decide_eq_true_eq, and_assoc]

/-- **where_unknown_refuses.** An aggregate (`count` included) or a `values` over a store with a row that errs (`errC`:
its `where` is neither TRUE nor FALSE; by `unknown_complete` every row TRUE for some value of its unknowns is TRUE or errs) cannot be computed: never the `0` or `[]` of "no record matches". So a deny row over it (`count >= 1`,
`x in $input.v`) is NULL and refuses (`unknown_refuses`); it is never FALSE. -/
theorem where_unknown_refuses (db : DB F R) (o r : Rec F) (env : Env) (res : R) (f : F) (w : Cond F R)
    (h : ∃ x ∈ db res, errC env db o x w = true) :
    (∀ g, evE env db o r (.ag g res f w) = none) ∧ (evIn db o env (.vals res f w)).lst = none ∧
      ∀ a, evC (env ++ [evIn db o env (.vals res f w)]) db o r (.inL a env.length) = none := by
  have hall : ((db res).all fun x => (evC env db o x w).isSome) = false := by
    obtain ⟨x, hx, he⟩ := h
    rw [Bool.eq_false_iff]; intro ha
    have := List.all_eq_true.1 ha x hx; simp_all [errC]
  refine ⟨fun g => by simp [evE, hall], by simp [evIn, Slot.lst, hall], fun a => ?_⟩
  simp [evC, Env.getL, Env.getS, evIn, Slot.lst, hall]

/-- **walk_edges_spec.** The edges a path walks: `x → y` is an edge iff a row of the store has `idf = x` and
`par = y` and, for a join resource (`dl = some d`), an empty deletion mark: a self edge keeps a deleted row's pair, a
join resource drops an unlinked row's. -/
theorem walk_edges_spec (rs : List (Rec F)) (idf par : F) (dl : Option F) (x y : ℚ) :
    (x, y) ∈ edges (walk rs dl) idf par ↔
      ∃ row ∈ rs, (∀ d ∈ dl, row.v d = none) ∧ row.v idf = some x ∧ row.v par = some y := by
  have key : ∀ row : Rec F, (match row.v idf, row.v par with
      | some a, some b => some (a, b) | _, _ => none) = some (x, y) ↔ row.v idf = some x ∧ row.v par = some y := by
    intro row; rcases row.v idf <;> rcases row.v par <;> simp
  cases dl <;> simp [edges, walk, List.mem_filterMap, key, Option.isNone_iff_eq_none, and_assoc]

/-- **pathEdges_spec.** The edges a walk takes: up, the stored `(id, parent)` pairs (`walk_edges_spec`); down, the same
pairs reversed, so a walk down from `x` reaches `r` iff the walk up from `r` reaches `x` (`Path.down_reverses`). -/
theorem pathEdges_spec (rs : List (Rec F)) (idf par : F) (dl : Option F) (dn : Bool) (x y : ℚ) :
    (x, y) ∈ pathEdges rs idf par dl dn ↔
      if dn then (y, x) ∈ edges (walk rs dl) idf par else (x, y) ∈ edges (walk rs dl) idf par := by
  cases dn <;> simp [pathEdges]

/-- **path_input_spec.** A path from a value `u` (empty or not) is the walk bounded by `K` over the edges of its form
and direction; when it can be computed its members are exactly `u` and every node reached from `u`. -/
theorem path_input_spec (db : DB F R) (o : Rec F) (env : Env) (res : R) (idf par : F) (dl : Option F) (dn : Bool)
    (K : ℕ) (e : Ex F R) (u : Option ℚ) (h : evE env db o o e = some u) :
    (evIn db o env (.pathE res idf par dl dn K e)).lst = Path.pathK (pathEdges (db res) idf par dl dn) u.toList K ∧
      ∀ l, Path.pathK (pathEdges (db res) idf par dl dn) u.toList K = some l →
        ∀ y, y ∈ l ↔ Path.Reach (pathEdges (db res) idf par dl dn) u.toList y :=
  ⟨by simp [evIn, Slot.lst, h], fun l hl y => (Path.pathK_agrees _ _ _ l hl).2 y⟩

/-- **pathL_input_spec.** A path from a list input: the bounded walk from the list's members; when it can be computed,
the members and every node reached from them. -/
theorem pathL_input_spec (db : DB F R) (o : Rec F) (env : Env) (res : R) (idf par : F) (dl : Option F) (dn : Bool)
    (K j : ℕ) (l0 : List ℚ) (h : env.getL j = some l0) :
    (evIn db o env (.pathL res idf par dl dn K j)).lst = Path.pathK (pathEdges (db res) idf par dl dn) l0 K ∧
      ∀ l, Path.pathK (pathEdges (db res) idf par dl dn) l0 K = some l →
        ∀ y, y ∈ l ↔ Path.Reach (pathEdges (db res) idf par dl dn) l0 y :=
  ⟨by simp [evIn, Slot.lst, h], fun l hl y => (Path.pathK_agrees _ _ _ l hl).2 y⟩

/-- **path_from_fails.** A path whose `from` cannot be computed cannot be computed: `in` and `not_in` over it are NULL
(refused by a deny row, inert in an allow row), never the FALSE and TRUE of an empty list. -/
theorem path_from_fails (db : DB F R) (o r : Rec F) (env : Env) (res : R) (idf par : F) (dl : Option F) (dn : Bool)
    (K : ℕ) (e a : Ex F R) (h : evE env db o o e = none) :
    evC (env ++ [evIn db o env (.pathE res idf par dl dn K e)]) db o r (.inL a env.length) = none ∧
      evC (env ++ [evIn db o env (.pathE res idf par dl dn K e)]) db o r (.notInL a env.length) = none := by
  simp [evC, Env.getL, Env.getS, evIn, h, Slot.lst]

/-- **path_too_deep_fails.** A walk that finds a node not yet seen at step `K + 1` cannot be computed: `in` and `not_in`
over it are NULL, never the FALSE or TRUE of the truncated list. -/
theorem path_too_deep_fails (db : DB F R) (o r : Rec F) (env : Env) (res : R) (idf par : F) (dl : Option F)
    (dn : Bool) (K : ℕ) (e a : Ex F R) (u : Option ℚ) (h : evE env db o o e = some u)
    (hK : Path.pathK (pathEdges (db res) idf par dl dn) u.toList K = none) :
    evC (env ++ [evIn db o env (.pathE res idf par dl dn K e)]) db o r (.inL a env.length) = none ∧
      evC (env ++ [evIn db o env (.pathE res idf par dl dn K e)]) db o r (.notInL a env.length) = none := by
  simp [evC, Env.getL, Env.getS, evIn, h, hK, Slot.lst]

/-! ### Erring against "TRUE for some value of the inputs that cannot be computed" -/

/-- `a'` refines `a`: a computed value stays. -/
def Rf {α : Type} (a a' : Option α) : Prop := ∀ v, a = some v → a' = some v

/-- `env'` keeps every slot `env` computes (as a value and as a list) and may give a value to one it cannot. -/
def EnvLe (env env' : Env) : Prop := ∀ i, Rf (env.get i) (env'.get i) ∧ Rf (env.getL i) (env'.getL i)

lemma rf_join {a a' : Option (Option ℚ)} (h : Rf a a') : Rf a.join a'.join := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ : ∃ u, a = some u ∧ u = some v := by rcases a with _ | u <;> simp_all
  simp [h _ hu]

lemma rf_map {α β : Type} (g : α → β) {a a' : Option α} (h : Rf a a') : Rf (a.map g) (a'.map g) := by
  intro v hv; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv; simp [h u hu]

lemma rf_bind {α β : Type} {a a' : Option α} {g g' : α → Option β} (h : Rf a a') (hg : ∀ l, Rf (g l) (g' l)) :
    Rf (a.bind g) (a'.bind g') := by
  intro v hv; rcases a with _ | u
  · simp at hv
  · simp only [Option.bind_some] at hv; simp [h u rfl, hg u v hv]

lemma cmpV_rf (c : Cmp) {a a' b b' : Option ℚ} (ha : Rf a a') (hb : Rf b b') : Rf (cmpV c a b) (cmpV c a' b') := by
  intro v hv
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [cmpV, reduceCtorEq] at hv
  rw [ha _ rfl, hb _ rfl]; exact hv

lemma kAnd_rf {a a' b b' : Option Bool} (ha : Rf a a') (hb : Rf b b') : Rf (kAnd a b) (kAnd a' b') := by
  intro v hv
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases a' with _ | _ | _ <;> rcases b' with _ | _ | _ <;>
    simp_all [Rf, kAnd]

lemma kOr_rf {a a' b b' : Option Bool} (ha : Rf a a') (hb : Rf b b') : Rf (kOr a b) (kOr a' b') := by
  intro v hv
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases a' with _ | _ | _ <;> rcases b' with _ | _ | _ <;>
    simp_all [Rf, kOr]

lemma allK_rf {l l' : List (Option Bool)} (h : List.Forall₂ Rf l l') : Rf (allK l) (allK l') := by
  induction h with
  | nil => exact fun _ hv => hv
  | cons hab _ ih => exact kAnd_rf hab ih

lemma anyK_rf {l l' : List (Option Bool)} (h : List.Forall₂ Rf l l') : Rf (anyK l) (anyK l') := by
  induction h with
  | nil => exact fun _ hv => hv
  | cons hab _ ih => exact kOr_rf hab ih

lemma forall₂_cmp (c : Cmp) {a a' : Option ℚ} (ha : Rf a a') {l l' : List (Option ℚ)} (h : List.Forall₂ Rf l l') :
    List.Forall₂ Rf (l.map (cmpV c a)) (l'.map (cmpV c a')) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (cmpV_rf c ha hab) ih

lemma forall₂_same {α β : Type} (l : List β) (g g' : β → Option α) (h : ∀ x, Rf (g x) (g' x)) :
    List.Forall₂ Rf (l.map g) (l.map g') := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x) ih

-- **cond_rf.** Under a refinement of the inputs, every computed value and every TRUE or FALSE stays.
mutual
theorem evE_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') :
    ∀ (e : Ex F R) (x : Rec F), Rf (evE env db o x e) (evE env' db o x e)
  | .lit _, _ | .null, _ | .col _, _ | .outer _, _ => fun _ hv => hv
  | .inp i, _ => (h i).1
  | .ar op a b, x => by
      intro v hv
      simp only [evE] at hv ⊢
      rcases ha : evE env db o x a with _ | u
      · rw [ha] at hv; simp [arE] at hv
      rcases hb : evE env db o x b with _ | u'
      · rw [ha, hb] at hv; simp [arE] at hv
      rw [evE_rf db o env env' h a x u ha, evE_rf db o env env' h b x u' hb]; rw [ha, hb] at hv; exact hv
  | .ag g res f w, x => by
      intro v hv
      simp only [evE] at hv ⊢
      by_cases hG : (db res).all (fun y => (evC env db o y w).isSome) = true
      · rw [if_pos hG] at hv
        have same : ∀ y ∈ db res, evC env' db o y w = evC env db o y w := fun y hy => by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hG y hy)
          rw [hb, cond_rf db o env env' h w y b hb]
        rw [if_pos (List.all_eq_true.2 fun y hy => by rw [same y hy]; exact List.all_eq_true.1 hG y hy)]
        rw [List.filter_congr (q := fun y => decide (evC env db o y w = some true))
          (fun y hy => by rw [same y hy])]
        exact hv
      · rw [if_neg hG] at hv; simp at hv
theorem evEs_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') :
    ∀ (bs : List (Ex F R)) (x : Rec F), List.Forall₂ Rf (evEs env db o x bs) (evEs env' db o x bs)
  | [], _ => .nil
  | b :: bs, x => .cons (rf_join (evE_rf db o env env' h b x)) (evEs_rf db o env env' h bs x)
theorem cond_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') :
    ∀ (c : Cond F R) (x : Rec F), Rf (evC env db o x c) (evC env' db o x c)
  | .cmp c a b, x => cmpV_rf c (rf_join (evE_rf db o env env' h a x)) (rf_join (evE_rf db o env env' h b x))
  | .isNull a, x | .notNull a, x => rf_map _ (evE_rf db o env env' h a x)
  | .isIn a bs, x => anyK_rf (forall₂_cmp _ (rf_join (evE_rf db o env env' h a x)) (evEs_rf db o env env' h bs x))
  | .notIn a bs, x => allK_rf (forall₂_cmp _ (rf_join (evE_rf db o env env' h a x)) (evEs_rf db o env env' h bs x))
  | .inL a i, x => rf_bind (h i).2 fun l => anyK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (rf_join (evE_rf db o env env' h a x)) fun _ hv => hv)
  | .notInL a i, x => rf_bind (h i).2 fun l => allK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (rf_join (evE_rf db o env env' h a x)) fun _ hv => hv)
  | .has f a, x => rf_bind (fun _ hv => hv) fun l => anyK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (rf_join (evE_rf db o env env' h a x)) fun _ hv => hv)
  | .lacks f a, x => rf_bind (fun _ hv => hv) fun l => allK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (rf_join (evE_rf db o env env' h a x)) fun _ hv => hv)
  | .all cs, x => allK_rf (condL_rf db o env env' h cs x)
  | .any cs, x => anyK_rf (condL_rf db o env env' h cs x)
theorem condL_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') :
    ∀ (cs : List (Cond F R)) (x : Rec F), List.Forall₂ Rf (evL env db o x cs) (evL env' db o x cs)
  | [], _ => .nil
  | c :: cs, x => .cons (cond_rf db o env env' h c x) (condL_rf db o env env' h cs x)
end

/-- **input_complete.** If an environment that keeps every computed input and fills the others makes the `where` TRUE
at a row, the row is TRUE or errs. -/
theorem input_complete (db : DB F R) (o x : Rec F) (env env' : Env) (w : Cond F R) (h : EnvLe env env')
    (hT : evC env' db o x w = some true) : evC env db o x w = some true ∨ errC env db o x w = true := by
  rcases hc : evC env db o x w with _ | b
  · simp [errC, hc]
  · have := cond_rf db o env env' h w x b hc; rw [hT] at this; simp_all

/-- `x'` fills empty fields of `x`: every value and every set `x` holds stays. -/
def RecLe (x x' : Rec F) : Prop := ∀ f, Rf (x.v f) (x'.v f) ∧ Rf (x.s f) (x'.s f)

/-- The expression reads a field of the row (outside an aggregate). -/
def Ex.readsCol : Ex F R → Bool
  | .col _ => true
  | .ar _ a b => a.readsCol || b.readsCol
  | _ => false

mutual
/-- No `eq null`/`ne null` on a field of the row: there an empty field is a definite fact, not an unknown. -/
def Cond.nullTestFree : Cond F R → Bool
  | .isNull a => !a.readsCol
  | .notNull a => !a.readsCol
  | .all cs => nullTestFreeL cs
  | .any cs => nullTestFreeL cs
  | _ => true
def nullTestFreeL : List (Cond F R) → Bool
  | [] => true
  | c :: cs => c.nullTestFree && nullTestFreeL cs
end

lemma evE_noCol (env : Env) (db : DB F R) (o x x' : Rec F) :
    ∀ (e : Ex F R), e.readsCol = false → evE env db o x e = evE env db o x' e
  | .lit _, _ | .null, _ | .outer _, _ | .inp _, _ | .ag _ _ _ _, _ => rfl
  | .col _, h => by simp [Ex.readsCol] at h
  | .ar op a b, h => by
      simp only [Ex.readsCol, Bool.or_eq_false_iff] at h
      simp only [evE, evE_noCol env db o x x' a h.1, evE_noCol env db o x x' b h.2]

lemma evJ_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') (x x' : Rec F) (hx : RecLe x x') :
    ∀ (e : Ex F R), Rf (evE env db o x e).join (evE env' db o x' e).join
  | .lit _ | .null | .outer _ => fun _ hv => hv
  | .col f => (hx f).1
  | .inp i => rf_join (h i).1
  | .ag g res f w => rf_join (evE_rf db o env env' h (.ag g res f w) x)
  | .ar op a b => by
      intro v hv
      have ha' := evJ_rf db o env env' h x x' hx a
      have hb' := evJ_rf db o env env' h x x' hx b
      simp only [evE] at hv ⊢
      rcases ea : evE env db o x a with _ | _ | qa <;> rcases eb : evE env db o x b with _ | _ | qb <;>
        rw [ea, eb] at hv <;> cases op <;> simp [arE, arV] at hv <;> (try split_ifs at hv) <;> (try simp at hv)
      all_goals
        rw [ea] at ha'; rw [eb] at hb'
        have e1 : evE env' db o x' a = some (some qa) := by
          have := ha' qa rfl; rcases h' : evE env' db o x' a with _ | _ | _ <;> simp_all
        have e2 : evE env' db o x' b = some (some qb) := by
          have := hb' qb rfl; rcases h' : evE env' db o x' b with _ | _ | _ <;> simp_all
        rw [e1, e2]; simp_all [arE, arV]

lemma evJs_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') (x x' : Rec F) (hx : RecLe x x')
    (bs : List (Ex F R)) : List.Forall₂ Rf (evEs env db o x bs) (evEs env' db o x' bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .cons (evJ_rf db o env env' h x x' hx b) ih

mutual
theorem condX_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') (x x' : Rec F) (hx : RecLe x x') :
    ∀ (c : Cond F R), c.nullTestFree = true → Rf (evC env db o x c) (evC env' db o x' c)
  | .cmp c a b, _ => cmpV_rf c (evJ_rf db o env env' h x x' hx a) (evJ_rf db o env env' h x x' hx b)
  | .isNull a, hn | .notNull a, hn => by
      simp only [Cond.nullTestFree, Bool.not_eq_true'] at hn
      simp only [evC, evE_noCol env' db o x' x a hn]; exact rf_map _ (evE_rf db o env env' h a x)
  | .isIn a bs, _ => anyK_rf (forall₂_cmp _ (evJ_rf db o env env' h x x' hx a) (evJs_rf db o env env' h x x' hx bs))
  | .notIn a bs, _ => allK_rf (forall₂_cmp _ (evJ_rf db o env env' h x x' hx a) (evJs_rf db o env env' h x x' hx bs))
  | .inL a i, _ => rf_bind (h i).2 fun l => anyK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (evJ_rf db o env env' h x x' hx a) fun _ hv => hv)
  | .notInL a i, _ => rf_bind (h i).2 fun l => allK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (evJ_rf db o env env' h x x' hx a) fun _ hv => hv)
  | .has f a, _ => rf_bind (hx f).2 fun l => anyK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (evJ_rf db o env env' h x x' hx a) fun _ hv => hv)
  | .lacks f a, _ => rf_bind (hx f).2 fun l => allK_rf (forall₂_same l _ _ fun _ =>
      cmpV_rf _ (evJ_rf db o env env' h x x' hx a) fun _ hv => hv)
  | .all cs, hn => allK_rf (condXL_rf db o env env' h x x' hx cs hn)
  | .any cs, hn => anyK_rf (condXL_rf db o env env' h x x' hx cs hn)
theorem condXL_rf (db : DB F R) (o : Rec F) (env env' : Env) (h : EnvLe env env') (x x' : Rec F) (hx : RecLe x x') :
    ∀ (cs : List (Cond F R)), nullTestFreeL cs = true → List.Forall₂ Rf (evL env db o x cs) (evL env' db o x' cs)
  | [], _ => .nil
  | c :: cs, hn => by
      simp only [nullTestFreeL, Bool.and_eq_true] at hn
      exact .cons (condX_rf db o env env' h x x' hx c hn.1) (condXL_rf db o env env' h x x' hx cs hn.2)
end

/-- **unknown_complete.** The unknowns are the inputs that cannot be computed and the row's empty fields. If filling them (an environment that keeps every computed input, a record that keeps every
value and set of the row) makes the `where` TRUE, the row is TRUE or errs: erring is never weaker than "TRUE for some
value of the unknowns". Outside: `eq null`/`ne null` on a field of the row, a definite test (`nullTestFree`); a nested
aggregate or a division by zero is not filled. -/
theorem unknown_complete (db : DB F R) (o x x' : Rec F) (env env' : Env) (w : Cond F R) (h : EnvLe env env')
    (hx : RecLe x x') (hn : w.nullTestFree = true) (hT : evC env' db o x' w = some true) :
    evC env db o x w = some true ∨ errC env db o x w = true := by
  rcases hc : evC env db o x w with _ | b
  · simp [errC, hc]
  · have := condX_rf db o env env' h x x' hx w hn b hc; rw [hT] at this; simp_all

lemma envLe_set (env : Env) (i : ℕ) (s : Slot) (hv : env.get i = none) (hl : env.getL i = none) :
    EnvLe env (env.set i s) := by
  intro j
  by_cases hj : j = i
  · subst hj; exact ⟨fun v h => by simp [hv] at h, fun v h => by simp [hl] at h⟩
  · have : Env.getS (env.set i s) j = env.getS j := by simp [Env.getS, Ne.symm hj]
    exact ⟨fun v h => by simpa [Env.get, this] using h, fun v h => by simpa [Env.getL, this] using h⟩

lemma getS_set (env : Env) (i : ℕ) (s : Slot) (hi : i < env.length) : Env.getS (env.set i s) i = s := by
  simp [Env.getS, List.getElem?_set_self hi]

/-- **may_sharp_cmp.** Exact for an input read directly: `$input.i c b`, the input a value that cannot be computed
and `b` computed and not empty, is TRUE for some value of the input. -/
theorem may_sharp_cmp (db : DB F R) (o x : Rec F) (env : Env) (c : Cmp) (i : ℕ) (b : Ex F R) (q : ℚ)
    (hi : i < env.length) (hs : env.getS i = .one none) (hb : evE env db o x b = some (some q)) :
    ∃ v : ℚ, EnvLe env (env.set i (.one (some (some v)))) ∧
      evC (env.set i (.one (some (some v)))) db o x (.cmp c (.inp i) b) = some true := by
  have hle : ∀ v : ℚ, EnvLe env (env.set i (.one (some (some v)))) := fun v =>
    envLe_set env i _ (by simp [Env.get, hs, Slot.val]) (by simp [Env.getL, hs, Slot.lst])
  have hv : ∀ v : ℚ, evE (env.set i (.one (some (some v)))) db o x (.inp i) = some (some v) := fun v => by
    simp [evE, Env.get, getS_set env i _ hi, Slot.val]
  have hb' : ∀ v : ℚ, evE (env.set i (.one (some (some v)))) db o x b = some (some q) := fun v =>
    evE_rf db o env _ (hle v) b x _ hb
  cases c
  · exact ⟨q, hle q, by simp [evC, hv, hb', cmpV, Cmp.test]⟩
  · exact ⟨q + 1, hle _, by simp [evC, hv, hb', cmpV, Cmp.test]⟩
  · exact ⟨q - 1, hle _, by simp [evC, hv, hb', cmpV, Cmp.test]⟩
  · exact ⟨q, hle q, by simp [evC, hv, hb', cmpV, Cmp.test]⟩

/-- **may_sharp_inL.** `a in $input.i`, the list cannot be computed and `a` is computed and not empty: TRUE for the
list `[a]`. -/
theorem may_sharp_inL (db : DB F R) (o x : Rec F) (env : Env) (a : Ex F R) (i : ℕ) (q : ℚ)
    (hi : i < env.length) (hs : env.getS i = .many none) (ha : evE env db o x a = some (some q)) :
    EnvLe env (env.set i (.many (some [q]))) ∧ evC (env.set i (.many (some [q]))) db o x (.inL a i) = some true := by
  have hle := envLe_set env i (.many (some [q])) (by simp [Env.get, hs, Slot.val]) (by simp [Env.getL, hs, Slot.lst])
  refine ⟨hle, ?_⟩
  simp [evC, Env.getL, getS_set env i _ hi, Slot.lst, evE_rf db o env _ hle a x _ ha, anyK, kOr, cmpV, Cmp.test]

/-- **may_sharp_notInL.** `a not_in $input.i`, the list cannot be computed and `a` computed (empty or not): TRUE for
the list `[]`. -/
theorem may_sharp_notInL (db : DB F R) (o x : Rec F) (env : Env) (a : Ex F R) (i : ℕ) (u : Option ℚ)
    (hi : i < env.length) (hs : env.getS i = .many none) (ha : evE env db o x a = some u) :
    EnvLe env (env.set i (.many (some []))) ∧ evC (env.set i (.many (some []))) db o x (.notInL a i) = some true := by
  have hle := envLe_set env i (.many (some [])) (by simp [Env.get, hs, Slot.val]) (by simp [Env.getL, hs, Slot.lst])
  exact ⟨hle, by simp [evC, Env.getL, getS_set env i _ hi, Slot.lst, allK]⟩

/-! ### Witnesses and controls of the lists -/

/-- `del`: the deletion mark (`deleted_at`), empty on a live row; `child`: a link row's child edge. -/
inductive PF | id | parent | folder | user | dept | del | child
  deriving DecidableEq
/-- `folders`, `links`: every row, soft-deleted ones included. -/
inductive PR | folders | grants | denies | members | depts | links

/-- Folder `i` with parent `p`. -/
def fold' (i : ℚ) (p : Option ℚ) : Rec PF := ⟨fun | .id => some i | .parent => p | _ => none, fun _ => none⟩
/-- A file in folder `f`, owned by department `d`. -/
def file (f : ℚ) (d : ℚ) : Rec PF := ⟨fun | .id => some 100 | .folder => some f | .dept => some d | _ => none, fun _ => none⟩
/-- A grant (or a deny, or a membership) of user `u` on folder (or department) `f`. -/
def grant (u f : ℚ) : Rec PF := ⟨fun | .user => some u | .folder => some f | .dept => some f | _ => none, fun _ => none⟩

/-- A link row: group `c` under group `p`; `dead`: unlinked (soft-deleted). -/
def link (c p : ℚ) (dead : Bool) : Rec PF :=
  ⟨fun | .child => some c | .parent => some p | .del => (if dead then some 1 else none) | _ => none, fun _ => none⟩

/-- `/` is 1; `/HR` is 2 under 1; `/HR/Pay` is 3 under 2; `/Sales` is 4 under 1. `/HR` (2) is soft-deleted (its
`del` is set). User 7 holds a grant on `/HR` and a deny on `/`. Department 20 is under 10; user 7 is a member of 20.
Group 3 is linked under 1 and was unlinked from 2; 2 is under 5. -/
def treeDB : DB PF PR
  | .folders => [fold' 1 none, ⟨fun | .id => some 2 | .parent => some 1 | .del => some 1 | _ => none, fun _ => none⟩,
      fold' 3 (some 2), fold' 4 (some 1)]
  | .links => [link 3 1 false, link 3 2 true, link 2 5 false]
  | .grants => [grant 7 2]
  | .denies => [grant 7 1]
  | .members => [grant 7 20]
  | .depts => [fold' 10 none, fold' 20 (some 10)]

/-- `up`: the file's folder and its ancestors; `granted`: user 7's grants on a folder `in $input.up` (a list inside the
`where` of a count). Allow when `granted >= 1`. The stories walk at most `K = 3` steps (above the depth 2 of `treeDB`)
unless they say otherwise. -/
def grantTable (K : ℕ := 3) : Table PF PR :=
  perm [.pathE .folders .id .parent none false K (.col .folder),
        .one (.ag .count .grants .id (.all [.cmp .eq (.col .user) (.lit 7), .inL (.col .folder) 0]))]
    [(true, .cmp .le (.lit 1) (.inp 1))]

/-- **folder_story.** A file in `/HR/Pay` is admitted through the grant on `/HR` two levels up; a file in `/Sales` is
not; get and list agree on both. -/
theorem folder_story :
    admits grantTable treeDB (file 3 0) ∧ (sqlRows (tableIs grantTable allow) treeDB [file 3 0]).length = 1 ∧
      ¬ admits grantTable treeDB (file 4 0) ∧ (sqlRows (tableIs grantTable allow) treeDB [file 4 0]).length = 0 := by
  decide +kernel

/-- `mine`: the departments user 7 is a member of (`values`); `mine_up`: those and their ancestors (`path` from a list).
Allow when the file's department is `in $input.mine_up`. -/
def deptTable : Table PF PR :=
  perm [.vals .members .dept (.cmp .eq (.col .user) (.lit 7)), .pathL .depts .id .parent none false 3 0]
    [(true, .inL (.col .dept) 1)]

/-- **dept_story.** A member of department 20 reaches a file of department 10 (the parent) and of 20, not of 30; get
and list agree. -/
theorem dept_story :
    admits deptTable treeDB (file 0 10) ∧ admits deptTable treeDB (file 0 20) ∧ ¬ admits deptTable treeDB (file 0 30) ∧
      (sqlRows (tableIs deptTable allow) treeDB [file 0 10, file 0 20, file 0 30]).length = 2 := by
  decide +kernel

/-- Allow everything, except a deny on a folder `in $input.up`; `up` walks `folders` in the form `dl`, at most `K` steps. -/
def denyTable (dl : Option PF) (K : ℕ := 3) : Table PF PR :=
  perm [.pathE .folders .id .parent dl false K (.col .folder),
        .one (.ag .count .denies .id (.all [.cmp .eq (.col .user) (.lit 7), .inL (.col .folder) 0]))]
    [(true, .all []), (false, .cmp .le (.lit 1) (.inp 1))]

/-- **cut_chain_breaks.** `/HR` is soft-deleted. The self-edge form walks every row: the deny on `/` still reaches a
file in `/HR/Pay`, refused and not listed. The join form's filter on the self edge (`deleted_at IS NULL` in the
recursive term) stops at `/HR`, never reaches `/`, and admits it: deleting a folder would lift a deny set above it. -/
theorem cut_chain_breaks :
    ¬ admits (denyTable none) treeDB (file 3 0) ∧
      (sqlRows (tableIs (denyTable none) allow) treeDB [file 3 0]).length = 0 ∧
      admits (denyTable (some .del)) treeDB (file 3 0) := by
  decide +kernel

/-- User 7 is a member of group 3. -/
def linkDB : DB PF PR
  | .members => [grant 7 3]
  | p => treeDB p

/-- `mine`: user 7's groups; `up`: those and every group above them along `links` (`key: child`, `edge: parent`) in
the form `dl`. Allow a file of a group `in $input.up`. -/
def groupTable (dl : Option PF) : Table PF PR :=
  perm [.vals .members .dept (.cmp .eq (.col .user) (.lit 7)), .pathL .links .child .parent dl false 3 0]
    [(true, .inL (.col .dept) 1)]

/-- **unlink_breaks.** Group 3 is linked under 1 and was unlinked from 2 (2 is under 5). The join form walks the live
links: a member of 3 reaches files of 3 and 1, not of 2 or 5, and get and list agree. Walking every link row, deleted
ones included, still reaches 2 and 5: an unlink would never lift the right inherited through it. -/
theorem unlink_breaks :
    admits (groupTable (some .del)) linkDB (file 0 1) ∧ admits (groupTable (some .del)) linkDB (file 0 3) ∧
      ¬ admits (groupTable (some .del)) linkDB (file 0 2) ∧ ¬ admits (groupTable (some .del)) linkDB (file 0 5) ∧
      (sqlRows (tableIs (groupTable (some .del)) allow) linkDB [file 0 1, file 0 2, file 0 3, file 0 5]).length = 2 ∧
      admits (groupTable none) linkDB (file 0 2) ∧ admits (groupTable none) linkDB (file 0 5) := by
  decide +kernel

/-- **path_too_deep_refuses.** A file in `/HR/Pay` (3 under 2 under 1). With `K = 1` the walk up finds `/` (1) at step
2: it cannot be computed. The deny on `/` then refuses the file and the list leaves it out, where the walk truncated at
`K` (3 and 2 only) would have missed `/` and admitted it; with `K = 2` the deny is reached and refuses too. The grant on
`/HR` admits the file with `K = 2` and is inert with `K = 1`: `/HR` is one step up, but the walk as a whole cannot be
computed, so the file is not admitted and not listed. -/
theorem path_too_deep_refuses :
    ¬ admits (denyTable none 1) treeDB (file 3 0) ∧
      (sqlRows (tableIs (denyTable none 1) allow) treeDB [file 3 0]).length = 0 ∧
      ¬ admits (denyTable none 2) treeDB (file 3 0) ∧
      admits (grantTable 2) treeDB (file 3 0) ∧ ¬ admits (grantTable 1) treeDB (file 3 0) ∧
      (sqlRows (tableIs (grantTable 1) allow) treeDB [file 3 0]).length = 0 := by
  decide +kernel

/-- `managed_down`: department 10 (the actor's, a literal after binding) and every department below it (`down`). Allow
a file whose department is `in $input.managed_down`. -/
def downTable : Table PF PR :=
  perm [.pathE .depts .id .parent none true 3 (.lit 10)] [(true, .inL (.col .dept) 0)]

/-- **down_story.** Department 20 is under 10: the manager of 10 reaches files of 10 and 20, not of 30; get and list
agree. -/
theorem down_story :
    admits downTable treeDB (file 0 10) ∧ admits downTable treeDB (file 0 20) ∧ ¬ admits downTable treeDB (file 0 30) ∧
      (sqlRows (tableIs downTable allow) treeDB [file 0 10, file 0 20, file 0 30]).length = 2 := by
  decide +kernel

/-- Members with an empty department: user 7 in 20, user 8 in none. -/
def nullMembers : DB PF PR := fun _ => [grant 7 20, ⟨fun | .user => some 8 | _ => none, fun _ => none⟩]

/-- `taken`: the departments of every member; allow when the file's department is `not_in $input.taken`. -/
def freeTable : Table PF PR := perm [.vals .members .dept (.all [])] [(true, .notInL (.col .dept) 0)]

/-- **null_row_breaks.** The judge's `values` holds no empty value, so department 30 is `not_in` it: admitted and
listed. A subquery without `AND f IS NOT NULL` returns a NULL row and `30 <> ALL(…)` is NULL: it would not list it. -/
theorem null_row_breaks :
    admits freeTable nullMembers (file 0 30) ∧
      (sqlRows (tableIs freeTable allow) nullMembers [file 0 30]).length = 1 ∧
      sql3 nullMembers (file 0 30) (file 0 30) (.notInQ (.lit 30) (.vals .members .dept (.and []))) = none := by
  decide +kernel

/-- `denyTable none` with `up` from a `from` that cannot be computed (`$record.folder / 0`). -/
def unkTable : Table PF PR :=
  perm [.pathE .folders .id .parent none false 3 (.ar .div (.col .folder) (.lit 0)),
        .one (.ag .count .denies .id (.all [.cmp .eq (.col .user) (.lit 7), .inL (.col .folder) 0]))]
    [(true, .all []), (false, .cmp .le (.lit 1) (.inp 1))]

/-- The old judge's `count`: the rows whose `where` is TRUE, a `where` that reads an input that cannot be computed
included. -/
def oldCount (env : Env) (db : DB F R) (o : Rec F) (res : R) (f : F) (w : Cond F R) : Option (Option ℚ) :=
  aggV .count f (((db res).filter fun x => evC env db o x w = some true).map Rec.v)

/-- User 7's deny has no folder. -/
def nullDenies : DB PF PR
  | .denies => [⟨fun | .user => some 7 | _ => none, fun _ => none⟩]
  | p => treeDB p

/-- **where_unknown_breaks.** The deny's `where` reads `up`, which cannot be computed: the count cannot be computed, the
deny row is NULL, the file is refused and not listed. The old judge drops every row whose `where` is NULL, counts 0 and
admits: an input that cannot be computed would lift the deny. -/
theorem where_unknown_breaks :
    ¬ admits unkTable treeDB (file 3 0) ∧ (sqlRows (tableIs unkTable allow) treeDB [file 3 0]).length = 0 ∧
      oldCount (envOf (unkTable.inputs.take 1) treeDB (file 3 0)) treeDB (file 3 0) .denies .id
        (.all [.cmp .eq (.col .user) (.lit 7), .inL (.col .folder) 0]) = some (some 0) ∧
      admits (perm [] [(true, .all []), (false, .cmp .le (.lit 1) (.lit 0))]) treeDB (file 3 0) := by
  decide +kernel

/-- User 7's denies on a folder at most `max(folders.id where id = 99)`: no folder 99, so the nested `max` cannot be
computed for its own reason (it reads no input). -/
def aggW : Cond PF PR :=
  .all [.cmp .eq (.col .user) (.lit 7), .cmp .le (.col .folder) (.ag .max .folders .id (.cmp .eq (.col .id) (.lit 99)))]
def aggTable : Table PF PR :=
  perm [.one (.ag .count .denies .id aggW)] [(true, .all []), (false, .cmp .le (.lit 1) (.inp 0))]

/-- **nested_agg_breaks.** User 7's deny row errs through the nested `max`: the count cannot be computed, the file is
refused and not listed. The old judge counts 0 and admits. -/
theorem nested_agg_breaks :
    ¬ admits aggTable treeDB (file 3 0) ∧ (sqlRows (tableIs aggTable allow) treeDB [file 3 0]).length = 0 ∧
      oldCount [] treeDB (file 3 0) .denies .id aggW = some (some 0) := by
  decide +kernel

/-- User 7's denies with `1 / folder > 0`. -/
def divW : Cond PF PR := .all [.cmp .eq (.col .user) (.lit 7), .cmp .lt (.lit 0) (.ar .div (.lit 1) (.col .folder))]
def divTable : Table PF PR :=
  perm [.one (.ag .count .denies .id divW)] [(true, .all []), (false, .cmp .le (.lit 1) (.inp 0))]
/-- One deny, of user `u`, on folder 0. -/
def zeroDenies (u : ℚ) : DB PF PR
  | .denies => [grant u 0]
  | p => treeDB p

/-- **row_div_breaks.** User 7's deny on folder 0 errs (`1 / 0`): the count cannot be computed, refused and not
listed; the old judge counts 0 and admits. The same row of user 8 is FALSE on `user = 7` and does not err: the count
is 0 and the file is admitted and listed (a bad row of another user blocks nothing). -/
theorem row_div_breaks :
    ¬ admits divTable (zeroDenies 7) (file 3 0) ∧
      (sqlRows (tableIs divTable allow) (zeroDenies 7) [file 3 0]).length = 0 ∧
      oldCount [] (zeroDenies 7) (file 3 0) .denies .id divW = some (some 0) ∧
      admits divTable (zeroDenies 8) (file 3 0) ∧
      (sqlRows (tableIs divTable allow) (zeroDenies 8) [file 3 0]).length = 1 := by
  decide +kernel

/-- Input 0 cannot be computed (`1 / 0`). -/
def badIn : Inp PF PR := .one (.ar .div (.lit 1) (.lit 0))
/-- User 7's denies on a folder `not_in [1, $input.0]`. -/
def notInW : Cond PF PR := .all [.cmp .eq (.col .user) (.lit 7), .notIn (.col .folder) [.lit 1, .inp 0]]
def notInTable : Table PF PR :=
  perm [badIn, .one (.ag .count .denies .id notInW)] [(true, .all []), (false, .cmp .le (.lit 1) (.inp 1))]

/-- **notin_false_inert.** User 7's deny on folder 1: `1 not_in [1, $input.0]` is FALSE for every value of the input,
so the row does not err; the count is 0, the file is admitted and listed. -/
theorem notin_false_inert :
    errC (envOf [badIn] treeDB (file 3 0)) treeDB (file 3 0) (grant 7 1) notInW = false ∧
      admits notInTable treeDB (file 3 0) ∧ (sqlRows (tableIs notInTable allow) treeDB [file 3 0]).length = 1 := by
  decide +kernel

/-- User 7's denies on a folder `= $input.0`. -/
def eqInW : Cond PF PR := .all [.cmp .eq (.col .user) (.lit 7), .cmp .eq (.col .folder) (.inp 0)]
/-- User 7's denies on folder 5. -/
def eqLitW : Cond PF PR := .all [.cmp .eq (.col .user) (.lit 7), .cmp .eq (.col .folder) (.lit 5)]
def eqLitTable : Table PF PR :=
  perm [.one (.ag .count .denies .id eqLitW)] [(true, .all []), (false, .cmp .le (.lit 1) (.inp 0))]
/-- User 8's deny with no folder. -/
def nullDenies8 : DB PF PR
  | .denies => [⟨fun | .user => some 8 | _ => none, fun _ => none⟩]
  | p => treeDB p

/-- **null_field_refuses.** User 7's deny with no folder (an empty field compared is an
unknown, it could be 5): `folder = 5` is NULL, the row errs, the count cannot be computed, the file is refused and not
listed. The old judge counts 0 and admits: an empty field would lift the deny. The same with `folder = $input.0` that
cannot be computed (a counterexample) errs. User 8's deny with no folder is FALSE on `user = 7` and does
not err: admitted and listed. -/
theorem null_field_refuses :
    ¬ admits eqLitTable nullDenies (file 3 0) ∧ (sqlRows (tableIs eqLitTable allow) nullDenies [file 3 0]).length = 0 ∧
      oldCount [] nullDenies (file 3 0) .denies .id eqLitW = some (some 0) ∧
      errC (envOf [badIn] nullDenies (file 3 0)) nullDenies (file 3 0)
        ⟨fun | .user => some 7 | _ => none, fun _ => none⟩ eqInW = true ∧
      admits eqLitTable nullDenies8 (file 3 0) ∧
      (sqlRows (tableIs eqLitTable allow) nullDenies8 [file 3 0]).length = 1 := by
  decide +kernel


/-! ## The narrowed guard

PostgreSQL narrows the guard "no row's `where` is NULL" to an index: for a conjunct `column = v` of the `where` (under
`all`, at any depth of nested `all`), the rows counted are also filtered by `(column = v OR column IS NULL OR v IS NULL)`.
No assumption that `column` or `v` is NOT NULL. -/

/-- `c` is a conjunct of `w`: `w` itself, or a conjunct of a child of an `AND`. -/
inductive Conj : SCond F R → SCond F R → Prop
  | self (c : SCond F R) : Conj c c
  | and {c d : SCond F R} {cs : List (SCond F R)} : d ∈ cs → Conj c d → Conj c (.and cs)

/-- The same over a `where` before compiling: under `all`, at any depth. -/
inductive CConj : Cond F R → Cond F R → Prop
  | self (c : Cond F R) : CConj c c
  | all {c d : Cond F R} {cs : List (Cond F R)} : d ∈ cs → CConj c d → CConj c (.all cs)

/-- The narrowing filter of a conjunct `g = e`. -/
def narrowF (g : F) (e : SEx F R) : SCond F R := .or [.cmp .eq (.col g) e, .isNull (.col g), .isNull e]

/-- `rowsOk` with the rows counted narrowed by `n`. -/
def rowsOkN (n : SCond F R) (r : R) (f : F) (c : SCond F R) : SCond F R :=
  .cmp .eq (.agg .count r f (.and [n, .isFalse (isT c), .isFalse (.isFalse c)])) (.lit 0)

/-- A FALSE conjunct makes the whole FALSE. -/
lemma conj_false {db : DB F R} {o x : Rec F} {c w : SCond F R} (h : Conj c w)
    (hc : sql3 db o x c = some false) : sql3 db o x w = some false := by
  induction h with
  | self => exact hc
  | and hd _ ih => rw [sql3, sqlL_eq, sAnd_eq, allK_false_iff]; exact List.mem_map.2 ⟨_, hd, ih⟩

lemma compileL_mem {dv : SEx F R → SEx F R → SEx F R} {senv : SEnv F R} {d : Cond F R} {cs : List (Cond F R)}
    (h : d ∈ cs) : compileWith dv senv d ∈ compileL dv senv cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
      rw [compileL]; rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

lemma compile_conj {dv : SEx F R → SEx F R → SEx F R} {senv : SEnv F R} {c w : Cond F R} (h : CConj c w) :
    Conj (compileWith dv senv c) (compileWith dv senv w) := by
  induction h with
  | self => exact .self _
  | all hd _ ih => rw [compileWith]; exact .and (compileL_mem hd) ih

/-- Per row: the narrowing changes nothing. A row whose `c` is NULL has no FALSE conjunct, so `g = e` is TRUE, or NULL
because `g` or `e` is NULL. -/
lemma narrow_row (db : DB F R) (o x : Rec F) (g : F) (e : SEx F R) (c : SCond F R)
    (h : Conj (.cmp .eq (.col g) e) c) :
    sql3 db o x (.and [narrowF g e, .isFalse (isT c), .isFalse (.isFalse c)]) =
      sql3 db o x (.and [.isFalse (isT c), .isFalse (.isFalse c)]) := by
  have key : ∀ a q : Option ℚ, cmpV .eq a q ≠ some false →
      sOr [cmpV .eq a q, some a.isNone, some q.isNone] = some true := by
    intro a q; rcases a with _ | a <;> rcases q with _ | q <;> simp [cmpV, sOr]
  rcases hc : sql3 db o x c with _ | b
  · have hn : sql3 db o x (narrowF g e) = some true := by
      have hne : cmpV .eq (x.v g) (sqlE db o x e) ≠ some false := fun hf =>
        absurd (conj_false (db := db) (o := o) (x := x) h (by simpa [sql3, sqlE] using hf)) (by simp [hc])
      simp only [narrowF, sql3, sqlL, sqlE]; exact key _ _ hne
    simp [sql3, sqlL, hn, hc, isT, sAnd, sOr]
  · cases b <;> simp [sql3, sqlL, hc, isT, sAnd, sOr]

/-- **rowsOk_narrow.** The narrowed guard decides exactly what the full guard decides, for every store, every row and
every NULL: the column, the value, or both. -/
theorem rowsOk_narrow (db : DB F R) (o r : Rec F) (res : R) (f g : F) (e : SEx F R) (c : SCond F R)
    (h : Conj (.cmp .eq (.col g) e) c) :
    sql3 db o r (rowsOkN (narrowF g e) res f c) = sql3 db o r (rowsOk res f c) := by
  have hx : ∀ x, sAnd (sqlL db o x [narrowF g e, .isFalse (isT c), .isFalse (.isFalse c)]) =
      sAnd (sqlL db o x [.isFalse (isT c), .isFalse (.isFalse c)]) := fun x => by
    simpa only [sql3] using narrow_row db o x g e c h
  simp only [rowsOkN, rowsOk, sql3, sqlE, hx]; rfl

/-- **rowsOk_narrow_compiled.** The same for a compiled `where` with a conjunct `column = e` under `all`, at any
depth. -/
theorem rowsOk_narrow_compiled (db : DB F R) (o r : Rec F) (senv : SEnv F R) (res : R) (f g : F) (e : Ex F R)
    (w : Cond F R) (h : CConj (.cmp .eq (.col g) e) w) :
    sql3 db o r (rowsOkN (narrowF g (compileE divS senv e)) res f (compile senv w)) =
      sql3 db o r (rowsOk res f (compile senv w)) :=
  rowsOk_narrow db o r res f g _ _ (by simpa [compileWith, compileE] using compile_conj (dv := divS) (senv := senv) h)

/-! Witness and controls: `F = R = Unit`, one row `y` in the store. -/

/-- The narrowing filter without the arm `column IS NULL`. -/
def narrowNoCol (g : Unit) (e : SEx Unit Unit) : SCond Unit Unit := .or [.cmp .eq (.col g) e, .isNull e]
/-- The narrowing filter without the arm `v IS NULL`. -/
def narrowNoVal (g : Unit) (e : SEx Unit Unit) : SCond Unit Unit := .or [.cmp .eq (.col g) e, .isNull (.col g)]

def nullRec : Rec Unit := ⟨fun _ => none, fun _ => none⟩
def oneRec : Rec Unit := ⟨fun _ => some 1, fun _ => none⟩
def twoRec : Rec Unit := ⟨fun _ => some 2, fun _ => none⟩
def oneDB (y : Rec Unit) : DB Unit Unit := fun _ => [y]

/-- `column = 1` over a row with an empty column. -/
def eqOneW : SCond Unit Unit := .and [.cmp .eq (.col ()) (.lit 1)]
/-- `column = $record.f` over a record decided with an empty `f`. -/
def eqOuterW : SCond Unit Unit := .and [.cmp .eq (.col ()) (.outer ())]

/-- **narrow_witness.** Not vacuous: a row with an empty column errs, both guards count it and refuse (FALSE); and a
NULL value (`$record.f` empty) the same. -/
theorem narrow_witness :
    sql3 (oneDB nullRec) nullRec nullRec (rowsOkN (narrowF () (.lit 1)) () () eqOneW) = some false ∧
      sql3 (oneDB nullRec) nullRec nullRec (rowsOk () () eqOneW) = some false ∧
      sql3 (oneDB oneRec) nullRec nullRec (rowsOkN (narrowF () (.outer ())) () () eqOuterW) = some false := by
  decide +kernel

/-- **narrow_no_col_breaks.** Without `column IS NULL`, a row with an empty column that errs is not counted: the
narrowed guard says TRUE (computable) where the full guard says FALSE, an empty field would lift a deny. -/
theorem narrow_no_col_breaks :
    sql3 (oneDB nullRec) nullRec nullRec (rowsOkN (narrowNoCol () (.lit 1)) () () eqOneW) = some true ∧
      sql3 (oneDB nullRec) nullRec nullRec (rowsOk () () eqOneW) = some false := by
  decide +kernel

/-- **narrow_no_val_breaks.** Without `v IS NULL`, a NULL value (`$record.f` empty) is not counted: TRUE against
FALSE. -/
theorem narrow_no_val_breaks :
    sql3 (oneDB oneRec) nullRec nullRec (rowsOkN (narrowNoVal () (.outer ())) () () eqOuterW) = some true ∧
      sql3 (oneDB oneRec) nullRec nullRec (rowsOk () () eqOuterW) = some false := by
  decide +kernel

/-- `column = 1 OR $record.f = 0`: `column = 1` is not a conjunct. -/
def eqUnderOrW : SCond Unit Unit := .or [.cmp .eq (.col ()) (.lit 1), .cmp .eq (.outer ()) (.lit 0)]

/-- **narrow_under_or_breaks.** The premise `Conj` is needed: under `any`, `column = 1` is FALSE on a row that errs
(column 2, `$record.f` empty), the narrowed guard drops it: TRUE against FALSE. -/
theorem narrow_under_or_breaks :
    sql3 (oneDB twoRec) nullRec nullRec (rowsOkN (narrowF () (.lit 1)) () () eqUnderOrW) = some true ∧
      sql3 (oneDB twoRec) nullRec nullRec (rowsOk () () eqUnderOrW) = some false := by
  decide +kernel

/-! ## Hoisted inputs: one `CROSS JOIN LATERAL` per input read twice or more

Every SQL that renders a scope may hoist an input into `CROSS JOIN LATERAL (SELECT <v> AS v, <ok> AS ok OFFSET 0) AS iN`,
in the inputs' order (an input reads only earlier ones); its uses read `iN.v`, `iN.ok`. `<v>` and `<ok>` are the
inlined input's SQL (`sIn`) over the inputs before it, themselves hoisted or inlined; a list is `ARRAY(q)`, read by
`x IN (SELECT unnest(iN.v))` (`SQ.outerL`). The joined row is the record decided with the columns `lv k`, `lok k` of each hoisted
`k` (`hz k`). Assumed of PostgreSQL 18 (`latRow`, checked by a Go test in P1): a `LATERAL (... OFFSET 0)` column is its
subquery's value for each outer row, the subquery reading that row (and the columns of the laterals before it); an
array column is `ARRAY(q)`: never NULL (`'{}'` over no row; `array_agg` is NULL there), its members those of `q` in no
order.

Laws: `lateral_agrees` (the hoisted inputs agree with the judge's at the joined row, so `compile_faithful` covers
them), `lateral_faithful` (the hoisted SQL of any tree at the joined row is the judge's value at the record),
`lateral_list_is_get`. The judge never reads the lateral columns (`Cond.avoids`, `avoids_evC`: fresh names `iN`).
Witness `lateral_witness` (a list and a count reading it, both hoisted). Controls `lateral_value_only_breaks` (`ok`
dropped), `lateral_uncorrelated_breaks` (computed once per statement), `lateral_array_agg_breaks` (a NULL array);
`lateral_order_free` (`latRow` holds for either order of `ARRAY(q)`). -/

/-- Records `x`, `y` agree outside the fields `p` (the lateral columns). -/
def Off (p : F → Bool) (x y : Rec F) : Prop := ∀ f, p f = false → x.v f = y.v f ∧ x.s f = y.s f

lemma off_refl (p : F → Bool) (x : Rec F) : Off p x x := fun _ _ => ⟨rfl, rfl⟩

mutual
/-- The expression reads no field `p` of the record decided or the row (`col`, `outer`, `has`, `lacks`). -/
def Ex.avoids (p : F → Bool) : Ex F R → Bool
  | .col f => !p f
  | .outer f => !p f
  | .ar _ a b => a.avoids p && b.avoids p
  | .ag _ _ _ w => w.avoids p
  | _ => true
def Cond.avoids (p : F → Bool) : Cond F R → Bool
  | .cmp _ a b => a.avoids p && b.avoids p
  | .isNull a => a.avoids p
  | .notNull a => a.avoids p
  | .isIn a bs => a.avoids p && avoidsEs p bs
  | .notIn a bs => a.avoids p && avoidsEs p bs
  | .inL a _ => a.avoids p
  | .notInL a _ => a.avoids p
  | .has f a => !p f && a.avoids p
  | .lacks f a => !p f && a.avoids p
  | .all cs => avoidsL p cs
  | .any cs => avoidsL p cs
def avoidsEs (p : F → Bool) : List (Ex F R) → Bool
  | [] => true
  | e :: es => e.avoids p && avoidsEs p es
def avoidsL (p : F → Bool) : List (Cond F R) → Bool
  | [] => true
  | c :: cs => c.avoids p && avoidsL p cs
end

def Inp.avoids (p : F → Bool) : Inp F R → Bool
  | .one e => e.avoids p
  | .vals _ _ w => w.avoids p
  | .pathE _ _ _ _ _ _ e => e.avoids p
  | .pathL _ _ _ _ _ _ _ => true
  | .req f => !p f

-- **avoids_evC.** The judge of a tree that reads no field `p` is the same on records that agree outside `p`.
mutual
theorem avoids_evE (p : F → Bool) (env : Env) (db : DB F R) (o o' : Rec F) (ho : Off p o o') :
    ∀ (e : Ex F R) (r r' : Rec F), Off p r r' → e.avoids p = true → evE env db o r e = evE env db o' r' e
  | .lit _, _, _, _, _ => rfl
  | .null, _, _, _, _ => rfl
  | .col f, _, _, hr, h => by simp only [Ex.avoids, Bool.not_eq_true'] at h; simp [evE, (hr f h).1]
  | .outer f, _, _, _, h => by simp only [Ex.avoids, Bool.not_eq_true'] at h; simp [evE, (ho f h).1]
  | .inp _, _, _, _, _ => rfl
  | .ar op a b, r, r', hr, h => by
      simp only [Ex.avoids, Bool.and_eq_true] at h
      simp only [evE, avoids_evE p env db o o' ho a r r' hr h.1, avoids_evE p env db o o' ho b r r' hr h.2]
  | .ag g res f w, _, _, _, h => by
      simp only [Ex.avoids] at h
      have hw : ∀ x, evC env db o x w = evC env db o' x w :=
        fun x => avoids_evC p env db o o' ho w x x (off_refl p x) h
      simp only [evE, hw]
theorem avoids_evC (p : F → Bool) (env : Env) (db : DB F R) (o o' : Rec F) (ho : Off p o o') :
    ∀ (c : Cond F R) (r r' : Rec F), Off p r r' → c.avoids p = true → evC env db o r c = evC env db o' r' c
  | .cmp _ a b, r, r', hr, h => by
      simp only [Cond.avoids, Bool.and_eq_true] at h
      simp only [evC, avoids_evE p env db o o' ho a r r' hr h.1, avoids_evE p env db o o' ho b r r' hr h.2]
  | .isNull a, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evE p env db o o' ho a r r' hr h]
  | .notNull a, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evE p env db o o' ho a r r' hr h]
  | .isIn a bs, r, r', hr, h => by
      simp only [Cond.avoids, Bool.and_eq_true] at h
      simp only [evC, avoids_evE p env db o o' ho a r r' hr h.1, avoids_evEs p env db o o' ho bs r r' hr h.2]
  | .notIn a bs, r, r', hr, h => by
      simp only [Cond.avoids, Bool.and_eq_true] at h
      simp only [evC, avoids_evE p env db o o' ho a r r' hr h.1, avoids_evEs p env db o o' ho bs r r' hr h.2]
  | .inL a _, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evE p env db o o' ho a r r' hr h]
  | .notInL a _, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evE p env db o o' ho a r r' hr h]
  | .has f a, r, r', hr, h => by
      simp only [Cond.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [evC, avoids_evE p env db o o' ho a r r' hr h.2, (hr f h.1).2]
  | .lacks f a, r, r', hr, h => by
      simp only [Cond.avoids, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [evC, avoids_evE p env db o o' ho a r r' hr h.2, (hr f h.1).2]
  | .all cs, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evL p env db o o' ho cs r r' hr h]
  | .any cs, r, r', hr, h => by simp only [Cond.avoids] at h; simp only [evC, avoids_evL p env db o o' ho cs r r' hr h]
theorem avoids_evEs (p : F → Bool) (env : Env) (db : DB F R) (o o' : Rec F) (ho : Off p o o') :
    ∀ (es : List (Ex F R)) (r r' : Rec F), Off p r r' → avoidsEs p es = true → evEs env db o r es = evEs env db o' r' es
  | [], _, _, _, _ => rfl
  | e :: es, r, r', hr, h => by
      simp only [avoidsEs, Bool.and_eq_true] at h
      simp only [evEs, avoids_evE p env db o o' ho e r r' hr h.1, avoids_evEs p env db o o' ho es r r' hr h.2]
theorem avoids_evL (p : F → Bool) (env : Env) (db : DB F R) (o o' : Rec F) (ho : Off p o o') :
    ∀ (cs : List (Cond F R)) (r r' : Rec F), Off p r r' → avoidsL p cs = true → evL env db o r cs = evL env db o' r' cs
  | [], _, _, _, _ => rfl
  | c :: cs, r, r', hr, h => by
      simp only [avoidsL, Bool.and_eq_true] at h
      simp only [evL, avoids_evC p env db o o' ho c r r' hr h.1, avoids_evL p env db o o' ho cs r r' hr h.2]
end

lemma avoids_evIns (p : F → Bool) (db : DB F R) (o o' : Rec F) (ho : Off p o o') :
    ∀ (ins : List (Inp F R)) (env : Env), (∀ e ∈ ins, e.avoids p = true) → evIns db o ins env = evIns db o' ins env
  | [], _, _ => rfl
  | e :: es, env, h => by
      have he : evIn db o env e = evIn db o' env e := by
        have h0 := h e (by simp)
        cases e with
        | one a => simp only [Inp.avoids] at h0; simp only [evIn, avoids_evE p env db o o' ho a o o' ho h0]
        | vals res f w =>
            simp only [Inp.avoids] at h0
            simp only [evIn, fun x => avoids_evC p env db o o' ho w x x (off_refl p x) h0]
        | pathE res idf par dl dn K a =>
            simp only [Inp.avoids] at h0; simp only [evIn, avoids_evE p env db o o' ho a o o' ho h0]
        | pathL => rfl
        | req f => simp only [Inp.avoids, Bool.not_eq_true'] at h0; simp only [evIn, (ho f h0).2]
      simp only [evIns, he]
      exact avoids_evIns p db o o' ho es _ (fun x hx => h x (by simp [hx]))

/-- The boolean column `iN.ok` as the joined row holds it: TRUE 1, FALSE 0, NULL empty; read as `iN.ok = 1`. -/
def okQ (b : Option Bool) : Option ℚ := b.map fun t => if t then 1 else 0

/-- A hoisted input as its uses read it: `iN.v` (an array for a list) and `iN.ok`, columns `lv k`, `lok k`. -/
def latSlot (lv lok : ℕ → F) (k : ℕ) : SSlot F R → SSlot F R
  | .one _ => .one (.outer (lv k), .cmp .eq (.outer (lok k)) (.lit 1))
  | .many _ => .many (.outerL (lv k), .cmp .eq (.outer (lok k)) (.lit 1))

/-- Input `k = senv.length`: hoisted when `hz k`, else inlined, over the inputs before it. -/
def latStep (hz : ℕ → Bool) (lv lok : ℕ → F) (senv : SEnv F R) (e : Inp F R) : SSlot F R :=
  if hz senv.length then latSlot lv lok senv.length (sIn senv e) else sIn senv e

def latIns (hz : ℕ → Bool) (lv lok : ℕ → F) : List (Inp F R) → SEnv F R → SEnv F R
  | [], senv => senv
  | e :: es, senv => latIns hz lv lok es (senv ++ [latStep hz lv lok senv e])

/-- The columns of hoisted input `k` in the joined row `o`: the subquery `ss = sIn senv e` evaluated at `o`. `ok` is its
"can be computed"; `v` its value, or, when `ok` is TRUE, the array `ARRAY(q)` of its list subquery: never NULL (`ARRAY`
over no row is `'{}'`; `array_agg` would be NULL) and holding the rows of `q` as a set, in no order (PostgreSQL promises
none for `ARRAY(q)` without `ORDER BY`). -/
def latCol (db : DB F R) (o : Rec F) (lv lok : ℕ → F) (k : ℕ) : SSlot F R → Bool
  | .one (v, ok) => o.v (lok k) == okQ (sql3 db o o ok) && o.v (lv k) == sqlE db o o v
  | .many (q, ok) => o.v (lok k) == okQ (sql3 db o o ok) &&
      (sql3 db o o ok != some true || (o.s (lv k)).isSome &&
        (sqlQ db o (.outerL (lv k))).all (fun v => decide (v ∈ sqlQ db o q)) &&
        (sqlQ db o q).all (fun v => decide (v ∈ sqlQ db o (.outerL (lv k)))))

/-- PostgreSQL's LATERAL: the joined row `o` holds, for every hoisted input, its subquery's value at `o`. -/
def latRow (db : DB F R) (o : Rec F) (hz : ℕ → Bool) (lv lok : ℕ → F) : List (Inp F R) → SEnv F R → Bool
  | [], _ => true
  | e :: es, senv => (!hz senv.length || latCol db o lv lok senv.length (sIn senv e)) &&
      latRow db o hz lv lok es (senv ++ [latStep hz lv lok senv e])

lemma latSlot_agree (db : DB F R) (o : Rec F) (lv lok : ℕ → F) (k : ℕ) (s : Slot) (ss : SSlot F R)
    (hS : SAgree db o s ss) (hc : latCol db o lv lok k ss = true) : SAgree db o s (latSlot lv lok k ss) := by
  have hok : ∀ (ok : SCond F R) (b : Bool), sql3 db o o ok = some b → o.v (lok k) = okQ (sql3 db o o ok) →
      ∀ r, sql3 db o r (.cmp .eq (.outer (lok k)) (.lit 1)) = some b := by
    intro ok b hb hv r; cases b <;> simp [sql3, sqlE, hv, hb, okQ, cmpV, Cmp.test]
  rcases ss with ⟨v, ok⟩ | ⟨q, ok⟩
  · simp only [latCol, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨h1o, h2o, -, -⟩ := hS o
    intro r
    obtain ⟨-, -, h3, h4⟩ := hS r
    exact ⟨by simpa [latSlot, SSlot.val, sqlE, hc.2] using h1o, hok ok _ h2o hc.1 r, h3, h4⟩
  · simp only [latCol, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨-, -, h3o, h4o⟩ := hS o
    intro r
    obtain ⟨h1, h2, -, -⟩ := hS r
    refine ⟨h1, h2, hok ok _ h3o hc.1 r, ?_⟩
    intro l hl x
    have ht : sql3 db o o ok = some true := by
      simp only [SSlot.lst] at h3o; rw [h3o, hl]; rfl
    have heq : x ∈ sqlQ db o (.outerL (lv k)) ↔ x ∈ sqlQ db o q := by
      rcases hc.2 with h | ⟨⟨-, h1⟩, h2⟩
      · exact absurd ht h
      · simp only [List.all_eq_true, decide_eq_true_eq] at h1 h2
        exact ⟨h1 x, h2 x⟩
    have := h4o l hl x
    simp only [SSlot.lst] at this
    simp only [latSlot, SSlot.lst]
    exact heq.trans this

lemma lat_agree (db : DB F R) (o : Rec F) (hz : ℕ → Bool) (lv lok : ℕ → F) :
    ∀ (es : List (Inp F R)) (env : Env) (senv : SEnv F R), Agree db o env senv →
      latRow db o hz lv lok es senv = true → Agree db o (evIns db o es env) (latIns hz lv lok es senv)
  | [], _, _, h, _ => h
  | e :: es, env, senv, h, hl => by
      simp only [latRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
      refine lat_agree db o hz lv lok es _ _ (agree_snoc db o env senv h _ _ ?_) hl.2
      unfold latStep
      split_ifs with hk
      · exact latSlot_agree db o lv lok _ _ _ (in_agree db o env senv h e) (by simpa [hk] using hl.1)
      · exact in_agree db o env senv h e

/-- **lateral_agrees.** The rule: "an `SEnv` whose slots read columns of a lateral row computed at the record
decided with the inlined slot's value, ok and list agrees with the judge (`Agree`), so `compile_faithful` covers the
hoisted SQL." For every set of hoisted positions and every joined row whose lateral columns hold their subqueries'
values at that row (`latRow`), the inputs, hoisted or inlined, agree with the judge's inputs at that row. -/
theorem lateral_agrees (ins : List (Inp F R)) (db : DB F R) (o : Rec F) (hz : ℕ → Bool) (lv lok : ℕ → F)
    (hl : latRow db o hz lv lok ins [] = true) : Agree db o (envOf ins db o) (latIns hz lv lok ins []) :=
  lat_agree db o hz lv lok ins [] [] (agree_nil db o) hl

/-- **lateral_faithful.** The SQL of any tree with its inputs hoisted, at the joined row `o'` (the record `o` and its
lateral columns `p`), is the judge's value at `o`, TRUE, FALSE and NULL alike, when neither the tree nor the inputs read
a lateral column. -/
theorem lateral_faithful (p : F → Bool) (ins : List (Inp F R)) (db : DB F R) (o o' : Rec F) (hz : ℕ → Bool)
    (lv lok : ℕ → F) (ho : Off p o o') (hl : latRow db o' hz lv lok ins [] = true)
    (hi : ∀ e ∈ ins, e.avoids p = true) (c : Cond F R) (hc : c.avoids p = true) :
    sql3 db o' o' (compile (latIns hz lv lok ins []) c) = evC (envOf ins db o) db o o c := by
  rw [compile_faithful db o' _ _ (lateral_agrees ins db o' hz lv lok hl) c o']
  simp only [envOf]
  rw [← avoids_evIns p db o o' ho ins [] hi, ← avoids_evC p _ db o o' ho c o o' ho hc]

/-- The SQL of "the table's result is v" over the inputs `senv`. -/
def tableIsS (senv : SEnv F R) (t : Table F R) (v : ℚ) : SCond F R :=
  match t.hit with
  | .first => firstIs senv t.dflt v t.rows
  | .priority => prioIs senv t.order t.dflt v t.rows

/-- **lateral_list_is_get.** For every table, value, database and resource, every set of hoisted inputs and every join
`J` of a record with its lateral row: the records whose hoisted SQL "the result is v" is TRUE at the joined row are
exactly the records the judge gives `v`, in the same order. -/
theorem lateral_list_is_get (p : F → Bool) (hz : ℕ → Bool) (lv lok : ℕ → F) (t : Table F R) (v : ℚ) (db : DB F R)
    (res : R) (J : Rec F → Rec F) (hJ : ∀ r ∈ db res, Off p r (J r) ∧ latRow db (J r) hz lv lok t.inputs [] = true)
    (hi : ∀ e ∈ t.inputs, e.avoids p = true) (hr : ∀ x ∈ t.rows, x.when.avoids p = true ∧ x.out.avoids p = true) :
    (db res).filter (fun r => sql3 db (J r) (J r) (tableIsS (latIns hz lv lok t.inputs []) t v) = some true) =
      (db res).filter fun r => (judge t db r).map Prod.fst == some v := by
  apply List.filter_congr
  intro r hm
  obtain ⟨ho, hl⟩ := hJ r hm
  have hA := lateral_agrees t.inputs db (J r) hz lv lok hl
  have hE : evRows (envOf t.inputs db (J r)) db (J r) t.rows = evRows (envOf t.inputs db r) db r t.rows := by
    simp only [envOf]
    rw [← avoids_evIns p db r (J r) ho t.inputs [] hi]
    simp only [evRows, List.map_inj_left]
    intro x hx
    rw [avoids_evC p _ db r (J r) ho x.when r (J r) ho (hr x hx).1,
      avoids_evE p _ db r (J r) ho x.out r (J r) ho (hr x hx).2]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  obtain ⟨ins, h, order, d, rows⟩ := t
  cases h
  · exact (firstIs_true db (J r) _ _ hA d v rows).trans (by rw [hE]; rfl)
  · exact (prioIs_true db (J r) _ _ hA order d v rows).trans (by rw [hE]; rfl)

/-! Witness and controls: a store of denies, the lateral columns `v0 ok0` (input 0) and `v1 ok1` (input 1). -/

inductive LF | id | user | folder | v0 | ok0 | v1 | ok1
  deriving DecidableEq
inductive LR | denies

/-- The lateral columns. -/
def lp : LF → Bool
  | .v0 | .ok0 | .v1 | .ok1 => true
  | _ => false
def lv : ℕ → LF := fun k => if k = 0 then .v0 else .v1
def lok : ℕ → LF := fun k => if k = 0 then .ok0 else .ok1

/-- A deny of user `u` on folder `f` (empty: no folder). -/
def lDeny (u : ℚ) (f : Option ℚ) : Rec LF := ⟨fun | .user => some u | .folder => f | _ => none, fun _ => none⟩
def lDB (xs : List (Rec LF)) : DB LF LR := fun _ => xs
/-- The record decided, of user `u` in folder `f`, joined with the lateral values `a0 ok0 a1 ok1` and the array `s0`. -/
def lRow (u f : ℚ) (a0 k0 a1 k1 : Option ℚ) (s0 : Option (List ℚ)) : Rec LF :=
  ⟨fun | .id => some 1 | .user => some u | .folder => some f | .v0 => a0 | .ok0 => k0 | .v1 => a1 | .ok1 => k1,
   fun | .v0 => s0 | _ => none⟩
/-- The record alone. -/
def lDoc (u f : ℚ) : Rec LF := lRow u f none none none none none

/-- Every joined row agrees with its record outside the lateral columns. -/
lemma lRow_off (u f : ℚ) (a0 k0 a1 k1 : Option ℚ) (s0 : Option (List ℚ)) :
    Off lp (lDoc u f) (lRow u f a0 k0 a1 k1 s0) := by
  intro g hg; cases g <;> simp_all [lp, lRow, lDoc]

/-- Input 0: the users who deny the record's folder; input 1: the denies of those users (it reads input 0). The record
is denied when its user is among them and they hold one deny or more. -/
def chainT : Table LF LR :=
  perm [.vals .denies .user (.cmp .eq (.col .folder) (.outer .folder)),
      .one (.ag .count .denies .id (.inL (.col .user) 0))]
    [(true, .all []), (false, .all [.inL (.col .user) 0, .cmp .le (.lit 1) (.inp 1)])]
def chainDB : DB LF LR := lDB [lDeny 7 (some 5), lDeny 8 (some 6)]
def allHz : ℕ → Bool := fun _ => true

/-- **lateral_witness.** Both inputs hoisted, the second reading the first's column: user 7 in folder 5 (input 0 =
[7], input 1 = 1) is refused and not listed; user 9 in folder 5 is admitted and listed. Each joined row holds its
lateral values (`latRow`), so the hypotheses of `lateral_list_is_get` are met. -/
theorem lateral_witness :
    latRow chainDB (lRow 7 5 none (some 1) (some 1) (some 1) (some [7])) allHz lv lok chainT.inputs [] = true ∧
      ¬ admits chainT chainDB (lDoc 7 5) ∧
      sql3 chainDB (lRow 7 5 none (some 1) (some 1) (some 1) (some [7]))
        (lRow 7 5 none (some 1) (some 1) (some 1) (some [7]))
        (tableIsS (latIns allHz lv lok chainT.inputs []) chainT allow) = some false ∧
      latRow chainDB (lRow 9 5 none (some 1) (some 1) (some 1) (some [7])) allHz lv lok chainT.inputs [] = true ∧
      admits chainT chainDB (lDoc 9 5) ∧
      sql3 chainDB (lRow 9 5 none (some 1) (some 1) (some 1) (some [7]))
        (lRow 9 5 none (some 1) (some 1) (some 1) (some [7]))
        (tableIsS (latIns allHz lv lok chainT.inputs []) chainT allow) = some true := by
  decide +kernel

/-- User 7's deny with no folder: every `where` on the folder errs. -/
def errDB : DB LF LR := lDB [lDeny 7 none]
/-- The users who deny folder 5 (a list); user 7's deny errs, so it cannot be computed. -/
def listT : Table LF LR := perm [.vals .denies .user (.cmp .eq (.col .folder) (.lit 5))] [(true, .notInL (.col .user) 0)]
/-- The denies on folder 5 (a count); it cannot be computed. Deny when it is not null and at least 1 (the guard of
`guard_decides` on an input). -/
def cntT : Table LF LR :=
  perm [.one (.ag .count .denies .id (.cmp .eq (.col .folder) (.lit 5)))]
    [(true, .all []), (false, .all [.notNull (.inp 0), .cmp .le (.lit 1) (.inp 0)])]
/-- Input 0 hoisted with its value column only, `ok` dropped (read as TRUE). -/
def valueOnlyOne : SEnv LF LR := [.one (.outer .v0, .and [])]
def valueOnlyMany : SEnv LF LR := [.many (.outerL .v0, .and [])]
/-- User 8 in folder 1 joined with its lateral row: `ok` FALSE, the value NULL, the array empty. -/
def errRow : Rec LF := lRow 8 1 none (some 0) none none (some [])

/-- **lateral_value_only_breaks.** `ok` dropped: an input that cannot be computed (user 7's deny errs) reads as
computed. The list reads `[]`, so `user not_in []` is TRUE and the allow row lifts the default deny; the count reads
NULL with `ne null` FALSE, so the deny row is FALSE and the record is admitted. The judge refuses both, and so does the
hoisted SQL with `ok` (`latRow` holds). -/
theorem lateral_value_only_breaks :
    ¬ admits listT errDB (lDoc 8 1) ∧ latRow errDB errRow allHz lv lok listT.inputs [] = true ∧
      sql3 errDB errRow errRow (tableIsS (latIns allHz lv lok listT.inputs []) listT allow) ≠ some true ∧
      sql3 errDB errRow errRow (tableIsS valueOnlyMany listT allow) = some true ∧
      ¬ admits cntT errDB (lDoc 8 1) ∧ latRow errDB errRow allHz lv lok cntT.inputs [] = true ∧
      sql3 errDB errRow errRow (tableIsS (latIns allHz lv lok cntT.inputs []) cntT allow) ≠ some true ∧
      sql3 errDB errRow errRow (tableIsS valueOnlyOne cntT allow) = some true := by
  decide +kernel

/-- The denies of the record's own user (correlated); deny at 1 or more. -/
def ownT : Table LF LR :=
  perm [.one (.ag .count .denies .id (.cmp .eq (.col .user) (.outer .user)))]
    [(true, .all []), (false, .cmp .le (.lit 1) (.inp 0))]
def ownDB : DB LF LR := lDB [lDeny 7 (some 1)]

/-- **lateral_uncorrelated_breaks.** The lateral computed once per statement (at user 8's record, count 0) and joined to
every record: user 7, who holds a deny, is admitted. Computed per record (`latRow` holds at each), user 7 is refused and
user 8 admitted, as the judge; the row computed once fails `latRow` at user 7. -/
theorem lateral_uncorrelated_breaks :
    ¬ admits ownT ownDB (lDoc 7 1) ∧ admits ownT ownDB (lDoc 8 1) ∧
      latRow ownDB (lRow 7 1 (some 1) (some 1) none none none) allHz lv lok ownT.inputs [] = true ∧
      sql3 ownDB (lRow 7 1 (some 1) (some 1) none none none) (lRow 7 1 (some 1) (some 1) none none none)
        (tableIsS (latIns allHz lv lok ownT.inputs []) ownT allow) ≠ some true ∧
      latRow ownDB (lRow 8 1 (some 0) (some 1) none none none) allHz lv lok ownT.inputs [] = true ∧
      latRow ownDB (lRow 7 1 (some 0) (some 1) none none none) allHz lv lok ownT.inputs [] = false ∧
      sql3 ownDB (lRow 7 1 (some 0) (some 1) none none none) (lRow 7 1 (some 0) (some 1) none none none)
        (tableIsS (latIns allHz lv lok ownT.inputs []) ownT allow) = some true := by
  decide +kernel

/-- Users 7 and 9 deny folder 5. -/
def twoDB : DB LF LR := lDB [lDeny 7 (some 5), lDeny 9 (some 5)]

/-- **lateral_order_free.** `ARRAY(q)` has no order: the joined row of user 8 holding `{7,9}` and the one holding
`{9,7}` both meet `latRow` and both list user 8, as the judge admits; user 9 with `{9,7}` is refused, as the judge.
An array with a member `q` does not return, or missing one, fails `latRow`. -/
theorem lateral_order_free :
    admits listT twoDB (lDoc 8 1) ∧ ¬ admits listT twoDB (lDoc 9 1) ∧
      latRow twoDB (lRow 8 1 none (some 1) none none (some [7, 9])) allHz lv lok listT.inputs [] = true ∧
      latRow twoDB (lRow 8 1 none (some 1) none none (some [9, 7])) allHz lv lok listT.inputs [] = true ∧
      sql3 twoDB (lRow 8 1 none (some 1) none none (some [9, 7])) (lRow 8 1 none (some 1) none none (some [9, 7]))
        (tableIsS (latIns allHz lv lok listT.inputs []) listT allow) = some true ∧
      latRow twoDB (lRow 9 1 none (some 1) none none (some [9, 7])) allHz lv lok listT.inputs [] = true ∧
      sql3 twoDB (lRow 9 1 none (some 1) none none (some [9, 7])) (lRow 9 1 none (some 1) none none (some [9, 7]))
        (tableIsS (latIns allHz lv lok listT.inputs []) listT allow) ≠ some true ∧
      latRow twoDB (lRow 8 1 none (some 1) none none (some [7, 9, 3])) allHz lv lok listT.inputs [] = false ∧
      latRow twoDB (lRow 8 1 none (some 1) none none (some [7])) allHz lv lok listT.inputs [] = false := by
  decide +kernel

/-- No deny at all. -/
def noDB : DB LF LR := lDB []

/-- **lateral_array_agg_breaks.** `array_agg` over no row is NULL, not `'{}'`: user 8 with no deny on folder 5 is
admitted by the judge (`user not_in []`), but the joined row holding a NULL array (`ok` TRUE) reads `8 <> ALL(NULL)`,
NULL, and refuses. That row fails `latRow`; the row holding `'{}'` (`ARRAY(q)`) meets it and admits. -/
theorem lateral_array_agg_breaks :
    admits listT noDB (lDoc 8 1) ∧
      latRow noDB (lRow 8 1 none (some 1) none none none) allHz lv lok listT.inputs [] = false ∧
      sql3 noDB (lRow 8 1 none (some 1) none none none) (lRow 8 1 none (some 1) none none none)
        (tableIsS (latIns allHz lv lok listT.inputs []) listT allow) ≠ some true ∧
      latRow noDB (lRow 8 1 none (some 1) none none (some [])) allHz lv lok listT.inputs [] = true ∧
      sql3 noDB (lRow 8 1 none (some 1) none none (some [])) (lRow 8 1 none (some 1) none none (some []))
        (tableIsS (latIns allHz lv lok listT.inputs []) listT allow) = some true := by
  decide +kernel

/-! ## The NULL guard -/

lemma allK_false (bs : List (Option Bool)) (h : some false ∈ bs) : allK bs = some false := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp [allK, kAnd]
      · have : allK bs = some false := ih h
        simp only [allK, List.foldr_cons] at this ⊢
        rw [this]; rcases b with _ | _ | _ <;> rfl

/-- **guard_decides.** The rule: "with `f` NULL, `all [f ne null, f op v]` is FALSE, never NULL, so the where
does not err". For every expression `a` and every `all cs` holding the guard `a ne null` anywhere in `cs`: when `a` is
empty the `all` is FALSE whatever the other members read (Kleene AND), so a row of the store does not err; when `a`
holds a value the guard is transparent (`all [a ne null, c]` is `c`). The unguarded atom errs: `null_field_refuses`. -/
theorem guard_decides (env : Env) (db : DB F R) (o x : Rec F) (a : Ex F R) (c : Cond F R) (cs : List (Cond F R))
    (hg : .notNull a ∈ cs) :
    (evE env db o x a = some none → evC env db o x (.all cs) = some false ∧ errC env db o x (.all cs) = false) ∧
      ∀ q, evE env db o x a = some (some q) → evC env db o x (.all [.notNull a, c]) = evC env db o x c := by
  refine ⟨fun h => ?_, fun q h => ?_⟩
  · have hm : some false ∈ evL env db o x cs := by
      clear c
      induction cs with
      | nil => simp at hg
      | cons d ds ih =>
          rcases List.mem_cons.mp hg with rfl | hg
          · simp [evL, evC, h]
          · exact List.mem_cons_of_mem _ (ih hg)
    have : evC env db o x (.all cs) = some false := by simp only [evC]; exact allK_false _ hm
    exact ⟨this, by simp [errC, this]⟩
  · rcases hc : evC env db o x c with _ | _ | _ <;> simp [evC, evL, allK, h, hc, kAnd]

/-- User 7's denies on folder 5, guarded: `all [user = 7, all [folder ne null, folder = 5]]`. -/
def eqGuardW : Cond PF PR :=
  .all [.cmp .eq (.col .user) (.lit 7), .all [.notNull (.col .folder), .cmp .eq (.col .folder) (.lit 5)]]
def eqGuardTable : Table PF PR :=
  perm [.one (.ag .count .denies .id eqGuardW)] [(true, .all []), (false, .cmp .le (.lit 1) (.inp 0))]

/-- **guard_witness.** The table of `null_field_refuses` with the guard the warning names: user 7's deny with no
folder is FALSE, the count is 0, the file is admitted and listed (unguarded it is refused). A deny on folder 5 still
denies. -/
theorem guard_witness :
    admits eqGuardTable nullDenies (file 3 0) ∧
      (sqlRows (tableIs eqGuardTable allow) nullDenies [file 3 0]).length = 1 ∧
      ¬ admits eqLitTable nullDenies (file 3 0) ∧
      ¬ admits eqGuardTable (fun | .denies => [grant 7 5] | p => treeDB p) (file 3 0) := by
  decide +kernel

/-! ## `$actor.via` as a bound list

`{"field":"created_by","in":{"ref":"$actor.via"}}`: a record field against the agents the request came through. The Go
binds `$actor.via` once per request as a list (`Principal.Via`; never NULL, `[]` when the request came through no agent
or has no actor), so the row is `a in [v₁, …, vₙ]` (`viaIn`, `viaNotIn`), and the SQL reads the list as one bound array,
`a = ANY($n)` and `a <> ALL($n)`: `anyEq`, `allNe` over the list's literals (`sAnyEq`, `sAllNe`). A field with
a value is TRUE or FALSE by membership; an empty field is FALSE `in []`, TRUE `not_in []`, and NULL otherwise (`inVia`).

Laws: `via_in_spec`, `via_notIn_spec` (the judge is `inVia`), `inVia_none_iff` (NULL exactly for an empty field and a
non-empty list), `via_slot_agrees` (bound as a list slot, `inL`/`notInL`, the judge is the same), `via_sql_agrees` (the
compiled SQL is the same, all three values). Witness `via_trial` (the AI approves its own refund acting for sam: refused;
sam directly: admitted; get and list agree). Controls: `via_empty_as_null_breaks` (`[]` bound as NULL, `x = ANY(NULL)`:
sam's direct approval is refused), `via_null_field_false_breaks` (an empty field read as FALSE: an approval through the
AI of a refund whose creator is empty is admitted).
-/

/-- The model of `a in $actor.via`: membership for a value; an empty `a` is FALSE on `[]`, NULL otherwise. -/
def inVia (a : Option ℚ) (l : List ℚ) : Option Bool :=
  match a with
  | some q => some (decide (q ∈ l))
  | none => if l = [] then some false else none

/-- The bound row: the ref replaced by the list's literals. -/
def viaIn (a : Ex F R) (l : List ℚ) : Cond F R := .isIn a (l.map .lit)
def viaNotIn (a : Ex F R) (l : List ℚ) : Cond F R := .notIn a (l.map .lit)

lemma evEs_lits (env : Env) (db : DB F R) (o r : Rec F) (l : List ℚ) :
    evEs env db o r (l.map .lit) = l.map some := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [evEs, evE, ih]

/-- **via_in_spec.** The judge of `a in $actor.via` is `inVia`. -/
theorem via_in_spec (env : Env) (db : DB F R) (o r : Rec F) (a : Ex F R) (l : List ℚ) :
    evC env db o r (viaIn a l) = inVia (evE env db o r a).join l := by
  simp only [viaIn, evC, evEs_lits, List.map_map, Function.comp_def]
  rcases (evE env db o r a).join with _ | q
  · exact anyK_null l
  · exact anyK_val q l

/-- **via_notIn_spec.** `a not_in $actor.via` is the Kleene negation of `a in $actor.via`. -/
theorem via_notIn_spec (env : Env) (db : DB F R) (o r : Rec F) (a : Ex F R) (l : List ℚ) :
    evC env db o r (viaNotIn a l) = (inVia (evE env db o r a).join l).map not := by
  rw [← via_in_spec]
  simp only [viaIn, viaNotIn, evC, evEs_lits, List.map_map, Function.comp_def]
  exact allK_ne _ l

/-- **inVia_none_iff.** The row is NULL exactly when the field is empty and the list is not: a direct request (`[]`)
always decides it. -/
theorem inVia_none_iff (a : Option ℚ) (l : List ℚ) : inVia a l = none ↔ a = none ∧ l ≠ [] := by
  rcases a with _ | q <;> by_cases h : l = [] <;> simp [inVia, h]

/-- **via_slot_agrees.** Bound as a list slot (`a in $input.i`, the slot holding the list), the judge is the same. -/
theorem via_slot_agrees (env : Env) (db : DB F R) (o r : Rec F) (a : Ex F R) (i : ℕ) (l : List ℚ)
    (hi : env.getS i = .many (some l)) :
    evC env db o r (.inL a i) = evC env db o r (viaIn a l) ∧
      evC env db o r (.notInL a i) = evC env db o r (viaNotIn a l) := by
  have hl : env.getL i = some l := by simp [Env.getL, hi, Slot.lst]
  have h1 : evC env db o r (.inL a i) = evC env db o r (viaIn a l) := by
    rw [inL_spec, hl, via_in_spec]
    rcases (evE env db o r a).join with _ | q <;> rfl
  refine ⟨h1, ?_⟩
  rw [notInL_spec, h1, via_in_spec, via_notIn_spec]

/-- **via_sql_agrees.** The compiled SQL (`a = ANY($n)`, `a <> ALL($n)`) gives the judge's value, all three, under
any inlined inputs that agree. -/
theorem via_sql_agrees (db : DB F R) (o r : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv)
    (a : Ex F R) (l : List ℚ) :
    sql3 db o r (compile senv (viaIn a l)) = inVia (evE env db o r a).join l ∧
      sql3 db o r (compile senv (viaNotIn a l)) = (inVia (evE env db o r a).join l).map not := by
  rw [compile_faithful db o env senv hA, compile_faithful db o env senv hA, via_in_spec, via_notIn_spec]
  exact ⟨rfl, rfl⟩

/-! ### Witness and controls: ca 5 of the trial company -/

inductive VF | id | createdBy
  deriving DecidableEq
inductive VR | refunds

/-- The AI's id; sam's request through it binds `[vBot]`. -/
def vBot : ℚ := 7

/-- A refund created by `by`. -/
def vRefund (by_ : Option ℚ) : Rec VF := ⟨fun | .id => some 1 | .createdBy => by_, fun _ => none⟩
def vDB (by_ : Option ℚ) : DB VF VR := fun _ => [vRefund by_]

/-- The approve rows bound for a request whose chain is `l`: allow, and deny when the creator is in `$actor.via`. -/
def viaRows (in_ : Ex VF VR → List ℚ → Cond VF VR) (l : List ℚ) : List (Bool × Cond VF VR) :=
  [(true, .all []), (false, in_ (.col .createdBy) l)]

def viaT (l : List ℚ) : Table VF VR := perm [] (viaRows viaIn l)

/-- **via_trial.** The AI's refund approved by sam through the AI: refused, and not listed. Sam directly: admitted and
listed. Through another agent: admitted. An empty creator: admitted directly (`NULL in []` is FALSE), refused through
the AI (NULL). -/
theorem via_trial :
    ¬ admits (viaT [vBot]) (vDB (some vBot)) (vRefund (some vBot)) ∧
      (sqlRows (tableIs (viaT [vBot]) allow) (vDB (some vBot)) [vRefund (some vBot)]).length = 0 ∧
      admits (viaT []) (vDB (some vBot)) (vRefund (some vBot)) ∧
      (sqlRows (tableIs (viaT []) allow) (vDB (some vBot)) [vRefund (some vBot)]).length = 1 ∧
      admits (viaT [9]) (vDB (some vBot)) (vRefund (some vBot)) ∧
      admits (viaT []) (vDB none) (vRefund none) ∧
      ¬ admits (viaT [vBot]) (vDB none) (vRefund none) := by
  decide +kernel

/-- `[]` bound as a NULL array: `a = ANY(NULL)`, one NULL element. -/
def viaInN (a : Ex VF VR) (l : List ℚ) : Cond VF VR := if l = [] then .isIn a [.null] else viaIn a l

/-- **via_empty_as_null_breaks.** With `[]` bound as NULL, sam's direct approval of the AI's refund is refused. -/
theorem via_empty_as_null_breaks :
    admits (viaT []) (vDB (some vBot)) (vRefund (some vBot)) ∧
      ¬ admits (perm [] (viaRows viaInN [])) (vDB (some vBot)) (vRefund (some vBot)) := by
  decide +kernel

/-- An empty field read as FALSE (`if field == nil { return false }`). -/
def viaInF (a : Ex VF VR) (l : List ℚ) : Cond VF VR := .all [.notNull a, viaIn a l]

/-- **via_null_field_false_breaks.** With an empty creator read as FALSE, an approval through the AI is admitted where
the judge refuses (the creator is unknown, so it may be the AI). -/
theorem via_null_field_false_breaks :
    ¬ admits (viaT [vBot]) (vDB none) (vRefund none) ∧
      admits (perm [] (viaRows viaInF [vBot])) (vDB none) (vRefund none) := by
  decide +kernel

/-! ## Bound lists (Partition v2, round L5)

The partition list `$request.z0_partitions` is computed in Go inside the judged transaction and
bound as ONE array parameter: the input `Inp.req f` (the set field `f` of the record decided), compiled to
`SQ.outerL f` with `okSet f` (`sIn`). `bound_list_agrees`: when core binds exactly the list the `values` input
computes on the same store, the bound form agrees with it (`SAgree`), so `compile_faithful`, unchanged in statement,
covers the bound list. `isFalse_notInQ_eq_inQ`: the deny atom's SQL `(x <> ALL(L)) IS FALSE` equals the positive
`x = ANY(L)` when `x` is not NULL and `L` holds no NULL (the partition column is NOT NULL, the list is a list of ids):
the form V3b emits. `positive_rewrite_nullable_breaks` (control): on a NULL `x` the two differ. -/

section BoundList
variable {F R : Type}

/-- **bound_list_agrees.** A list bound as one array parameter agrees with the judge's `values` input that computes
the same list on the same store. -/
theorem bound_list_agrees (db : DB F R) (o : Rec F) (env : Env) (senv : SEnv F R) (hA : Agree db o env senv)
    (res : R) (g : F) (w : Cond F R) (f : F) (l : List ℚ) (hv : evIn db o env (.vals res g w) = .many (some l))
    (hf : o.s f = some l) : SAgree db o (evIn db o env (.vals res g w)) (sIn senv (.req f)) := by
  have h := in_agree db o env senv hA (.req f)
  simp only [evIn, hf] at h
  rw [hv]
  exact h

lemma allK_ne_some (v : ℚ) : ∀ vs : List (Option ℚ), (∀ a ∈ vs, a.isSome) →
    allK (vs.map (cmpV .ne (some v))) = some (!(vs.contains (some v)))
  | [], _ => rfl
  | a :: vs, h => by
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
      have ih := allK_ne_some v vs fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, allK, List.foldr_cons] at ih ⊢
      rw [ih]
      by_cases hy : v = y
      · subst hy; simp [kAnd, cmpV, Cmp.test]
      · have hb : (v != y) = true := by simpa using hy
        have hb' : (some v == some y) = false := by simpa using hy
        simp only [cmpV, Cmp.test, hb, List.contains_cons, hb', Bool.false_or]
        cases vs.contains (some v) <;> rfl

lemma anyK_eq_some (v : ℚ) : ∀ vs : List (Option ℚ), (∀ a ∈ vs, a.isSome) →
    anyK (vs.map (cmpV .eq (some v))) = some (vs.contains (some v))
  | [], _ => rfl
  | a :: vs, h => by
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
      have ih := anyK_eq_some v vs fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, anyK, List.foldr_cons] at ih ⊢
      rw [ih]
      by_cases hy : v = y
      · subst hy; simp [kOr, cmpV, Cmp.test]
      · have hb : (v == y) = false := by simpa using hy
        have hb' : (some v == some y) = false := by simpa using hy
        simp only [cmpV, Cmp.test, hb, List.contains_cons, hb', Bool.false_or]
        cases vs.contains (some v) <;> rfl

/-- **isFalse_notInQ_eq_inQ.** For `x` not NULL and a list with no NULL: `(x <> ALL(L)) IS FALSE` is `x = ANY(L)`. -/
theorem isFalse_notInQ_eq_inQ (db : DB F R) (o r : Rec F) (x : SEx F R) (q : SQ F R) (v : ℚ)
    (hx : sqlE db o r x = some v) (hq : ∀ a ∈ sqlQ db o q, a.isSome) :
    sql3 db o r (.isFalse (.notInQ x q)) = sql3 db o r (.inQ x q) := by
  simp only [sql3, hx, sAllNe_eq, sAnyEq_eq, allK_ne_some v _ hq, anyK_eq_some v _ hq]
  cases (sqlQ db o q).contains (some v) <;> rfl

end BoundList

/-- **positive_rewrite_nullable_breaks.** Control (the positive rewrite on a nullable column): `x` NULL and the list
`{1}`: `(x <> ALL(L)) IS FALSE` is FALSE, `x = ANY(L)` is NULL, so the equation of `isFalse_notInQ_eq_inQ` fails (the
first two conjuncts are the control). The last two only show that a NULL atom and a FALSE atom differ under any
further `IS FALSE` the SQL around it may apply. -/
theorem positive_rewrite_nullable_breaks :
    sql3 (fun _ => []) po po (.isFalse (.notInQ (.null : SEx Unit Unit) (.one (.lit 1)))) = some false ∧
      sql3 (fun _ => []) po po (.inQ (.null : SEx Unit Unit) (.one (.lit 1))) = none ∧
      sql3 (fun _ => []) po po (.isFalse (.isFalse (.notInQ (.null : SEx Unit Unit) (.one (.lit 1))))) = some true ∧
      sql3 (fun _ => []) po po (.isFalse (.inQ (.null : SEx Unit Unit) (.one (.lit 1)))) = some false := by
  decide +kernel

end Z0laws.Cond3

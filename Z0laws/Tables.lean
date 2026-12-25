import Z0laws.Conditions
import Z0laws.Grants
import Z0laws.Policy
import Z0laws.Approval

/-!
# Tables: the laws of the policy decision tables (story L93, round tables 33 and 34)

An app's policy is a set of decision tables, as in DMN (docs/round-table-33/synthesis.md sections 3 to 5): a table
about a resource has columns, each row says "when these cells hold, allow" or "deny"; any matching deny wins, no
match denies, and the order of rows and tables means nothing. The active version compiles into one ordinary Rule per
resource, so a list stays one SQL query.

Model. Values, records and the condition atoms are Conditions' (`V`, `Rec`, `BCond`, `checkB`, `compileX`, `sqlX`).
A column (`Col`) is a source and a field: `req` (`$request` and `$actor`, judged once in Go), `own` (the record's
field: SQL for a list, Go for one record) or `ex` (an `exists` on a related resource, opaque: its field is the id of
the query, its answer `Ex` the store's). A cell (`Cell`) is a 9.11 atom without its field: `any` (`-`), `eq t` (`t`
a literal or `$actor.id`), `isIn vs`, `cmp o v`, `btw a b` (`gte a` and `lte b`); the sugar `ne v`, `notIn vs`,
stored AS WRITTEN; and `includesActor` on `$request.writers` (round table 34). `holds me c x` is a cell's meaning on
a value; `cellB_check`: `checkB` of the cell's atom is `holds`. A sugar cell is expanded at COMPILE time over the
RUNNING catalogue's domain of its column (`expand`), never at save: a domain a later release grows is read as it is
now. A row: cells, effect, `fields` (a patch may touch only these), `disabled`, `mode`. A table: resource, rows,
`disabled`, `mode`. `Cat` is the running catalogue as the resource being compiled sees it: its resources, `ok` on a
(column, cell) pair (field, action value, type; `$request.writers` exists only on a resource that keeps writers), the
closed domain of a column (`dom`), and the actions on which `req.Writers` is nil (`readActs`: get, list, create).
`rowOK` refuses: a pair `ok` refuses; an `exists` column on a deny row; `ne`/`not_in` on a column with no closed
domain; `cmp` on a string or `between` over two kinds (an empty value set: on a deny row a deny that never fires);
`includes_actor` off `$request`, or on a row whose action cell does not exclude `readActs`; `mode: audit` on an allow
row; a cell whose expanded value set is empty (`cellNonempty`, exact by `cellNonempty_sound`: `between 5 1`, `In []`,
an empty complement). `compile` (the Go compiler; `Cfg` switches, all z0's by default, each control turns one): `none` (CLOSED, a
health flag) when any row of any table of the resource, disabled ones included, fails `rowOK` or the resource is
unknown; else keep the enabled rows of the enabled tables whose request cells hold (allow rows: whose `fields` take
the patch; deny rows: row and table in enforce mode); no allow row kept, or a kept deny row with no record cell:
`deny`; else `unless A D`, the OR of the ANDs of the kept rows' record atoms. THE NULL RULE (Calvin, 2026-12-02): a
cell has a three-valued value `h3` (UNKNOWN on a NULL field, on `$actor.id` with no actor, on the writers cell with no
recorded writers or no requester ids); an allow row matches when every cell is TRUE (`holds`); a deny row FIRES when
no cell is FALSE (`fires3`, `colFires`): a deny row whose cell cannot be evaluated denies, an allow row whose cell
cannot be evaluated does not match. Go judges `unless A D` as `A` TRUE and `D` neither TRUE nor unknown (`goOut`,
`goDisjF`), SQL as `(A) AND ((D) IS FALSE)` (`sqlUnless`, Compile's Kleene `kand`/`kor`). The independent meaning
`admits` is on SETS: some enabled allow row of an enabled table of the resource has every cell holding (and its fields
take the patch), and no enforce-mode deny row fires. `toAnswer` maps the answer to Policy's: `unless A D` to `.scope`, and `deny` and
the CLOSED `none` both to `.deny` (Policy's `pol = none` is closed too since L96b, `Policy.deny_by_default`);
Policy's laws are parametric in the scope, so they apply unchanged. The generic combine (round table 34): `outs` is
the LIST of the outputs of the rows that fire, a combine `f` reads it, `SetOnly f` says it reads only its members.
The combine restates the MEANING (`admits`), not the compiler: only `effC` reaches `compile` (`effect_denotes`); a
`value` or `score` kind needs its own denotes law (`outs` is a list of effects).

Model choices the brief did not state: `$request` and `$actor` fields are fields of one request record (`Req.f`; the
actor's id at field 2); `Req.ids` (actor and `Via`) and `Req.writers` (every writer's actor and `Via`) are given
lists. `$actor.id` appears only in `eq`; with no actor it is a constant UNKNOWN, FOLDED at compile time (`unkMe`,
`reqPart`, `reqPartF`, `atomsOf`): an allow row with it is not kept, a deny row drops the atom and fires on it; it
never reaches the shared compiler, which would bind it to the empty `In` (FALSE). An `exists`
column's non-`-` cell means "the query holds". `now-d` is a literal (Conditions' `bind_once_now`). A table's `mode:
audit` silences its deny rows only: its ALLOW rows keep granting (`ex_audit_table_allows`; an AI writing an audit
table as a dry run widens access: L94 reports enforce to audit as a version difference, not by reading `mode`). Range
ends are integers in the field's SMALLEST UNIT, so `lt z` is `lte z-1`: a decimal's scale (Conditions models a
decimal as the integer of that unit), a Time's stored precision (microseconds in PostgreSQL, while Go's time is in
nanoseconds), a Date's day; Conditions' World items on decimals, time zones and collation apply. `Cat.ok` is abstract:
the catalogue's own correctness is not modelled, and `fields` names are not judged (a removed field in `fields` only
narrows). Two cells on one field are an AND (a deny row with `eq mona` and `eq clara` never fires); a zero-cell allow
row lets everyone do everything, the anonymous included (L94 flags it), a zero-cell deny row denies everything;
duplicate row keys change no answer. A patch's changed fields `Req.chg` are given; a move that edits another field is
asked again as `patch` (`moveAns`), the move itself with `chg := []`, so `fields` on a move row is never read.

Laws.
* `table_denotes`: `compile` is `none` exactly when the catalogue check fails; when it answers, the Go judgement of
  its answer is exactly `admits`; a permutation of the tables, or of a table's rows, gives the same compile result
  and answers. The work is `ans_iff`. `table_denotes_combine`: for EVERY combine of the set of the matched outputs
  (`SetOnly`), permuting tables or rows changes nothing; `effect_instance`: the `effect` combine (`effC`: deny above
  allow, no match denies) of the outputs is `admits`, so `effect_denotes` (= `ans_iff`) is the instance.
* `allow_monotone` / `deny_antitone`: adding an allow row the catalogue accepts keeps the resource open as before and
  never removes an answer; adding a deny row never adds one. Both add one row at the head of a table; repeated, and
  at any position by the row permutation of `table_denotes`, they cover any rows; a whole new table is `drop_same`
  with an empty table.
* `unless_faithful`: for every OR-of-ANDs `A` and `D` of `Bound` atoms (every compiled answer: `actor_unknown_folded`)
  and every record, NULLs included, SQL's `(A) AND ((D) IS FALSE)` is TRUE exactly when Go's `A` holds and Go's
  three-valued `D` is FALSE; built on `sqlAtom_cell` (the SQL of a bound cell's atom, wholly through Conditions'
  `cellB`/`compileX`/`sqlX` and Compile's `sql3`, IS its three-valued value `h3`); it adds the
  two-valued `IS FALSE`, the empty AND and OR and the two-valued `EXISTS`. `unless_rows`: the list SQL keeps is the list
  Go keeps. `null_denies`: a deny conjunction that fires (each atom TRUE or unknown) denies the record in Go and SQL.
  `and_not_same`: `(A) AND NOT (D)` is the same filter (no longer a control).
* `actor_unknown_folded`: no compiled atom is `$actor.id` with no actor, so the shared compiler never binds it to the
  empty `In`; control `anon_bound_empty_in_opens`.
* `null_fires_deny`: a deny cell that cannot be evaluated FIRES: a NULL record field, a NULL request field (an
  anonymous actor, a NULL `$actor.*`, a NULL kind), `$actor.id` with no actor, the writers cell with no recorded writers
  or no requester ids; and `nullableDeny`, the predicate L94 reports as a LOCK-OUT risk (not a hole), flags such a row.
  It holds by `h3`'s values on NULL (the content is `unless_faithful` and the controls `is_not_true_escapes`,
  `empty_writers_denies`). `holds_fires3`/`colHolds_fires`: a cell that holds fires.
* `sugar_exact`: `ne`/`not_in` on a column the running catalogue gives no closed domain are refused; on a closed one
  their expansion holds exactly when the field is not NULL and differs from `v` (is outside `vs`). Its hypothesis is
  the running release's: the field holds only values of the domain read at compile time.
* `cells_exact`: value-set overlap and inclusion (`overlap`, `incl` on the normal form `nf`) agree with `holds`, i.e.
  with `checkB` by `cellB_check`, NULL included; exact on every pair but a range in a finite list, where `incl` is
  still SOUND (`incl_sound`: true only for an empty range), which L94's `masked` needs. `holds` is not the meaning of
  unexpanded sugar nor of the writers cell (`nf` maps them to the empty set): L94 runs `overlap` and `incl` on
  `expand (cat.dom col) c` and treats `includes_actor` as opaque, or a `ne` deny row reads as never firing and the
  writers row as masked by anything.
* `deny_reads_no_data`: when `compile` answers `unless A D`, `D` (Go and SQL) gives the same answer under any two
  `exists` stores.
* `disabled_inert`: a disabled table or row the catalogue accepts gives the same compile result and answers as the
  tables without it. `audit_mode_never_decides`: an audit-mode deny row changes nothing; an audit table answers as the
  table with only its allow rows (so enforce to audit is a widening, by `deny_antitone`). `audit_allow_refused`.
* `unknown_name_denies`: an unknown resource, a pair the catalogue refuses or an `exists` on a deny row, in any row of
  the resource, closes it. The definition of `compile`'s first test; its content is `drop_broken_deny_opens`.
* `closed_is_deny`: `toAnswer` of `none` is `.deny`; only an `unless` is a scope; `toPolicy` is never `none`.
  Definitional (true by `toAnswer`'s equations); its content is the World item that the Go does the same.
* `writers_cell_closes_delegate_door`: four-eyes on `$request.writers includes_actor` refuses every pay whose
  requester's ids meet the writers' ids, so it refuses what Approval's `zrule` refuses (`meets_zrule`; the law about
  `zrule` is `Approval.no_self_approval`, cited, not restated).

Non-vacuity: the Order policy of synthesis section 11 (`orderT`): `ex_order`, `ex_admin_row` (Ada pays Clara's order,
never her own), `ex_four_eyes_added`, `ex_disabled_audit`, `ex_unknown`, `ex_unless`, `ex_sugar`, `ex_cells`,
`ex_move`, `ex_anon_pay`, `ex_audit_table_allows`, `ex_writers` (Mona acting through Bob pays her own order: deny).

Controls (each a theorem that the bad design breaks a law): `no_match_allows`, `first_hit_depends_on_order` and
`first_combine_not_set_only` (FIRST reads the list: not `SetOnly`, and answers allow then deny as the rows swap),
`anon_bound_empty_in_opens` (`$actor.id` with no actor bound to the empty `In`: SQL lists Clara's order to the
anonymous while Go denies; z0 folds it and the anonymous list and pay compile to `.deny`), `is_not_true_escapes` (round table 33's `(A) AND (D) IS NOT TRUE` lets Mona pay the
order with no creator; `IS FALSE` denies it), `snapshot_complement_opens_deny` (a deny row's complement taken at save lets the release's
new `contractor` pay; expanded over the running catalogue it stops him), `ne_on_open_domain` (`ne` on a column with
no closed domain closes the resource; `<>` on NULL is `not_breaks_faithful`), `range_inclusion_ignores_ends`,
`deny_with_exists_cut` (Grants' `deny_rows_open_when_cut`), `disabled_still_counts`, `audit_deny_enforced`,
`drop_broken_deny_opens`, `move_row_carries_edit`, `fields_ignore_stamps`, `created_by_door` (four-eyes on
`created_by = $actor.id`: Bob acting for Mona pays her order; Approval's `delegate_door`), `writers_cell_on_read`
(the cell on a list reads nil writers and fires on every read: a lock-out, refused), `empty_writers_denies` (a cell
where an empty set matches nothing lets Mona pay her own old order; z0's fires), `writers_cell_off_request` (the cell on a record column never holds: the deny
never fires), `writers_cell_on_get` (the `eq get` shape), `empty_deny_cell_closes` (an empty cell on a deny row never
fires; z0 closes the resource for `between` over two kinds, reversed, `In []`, `cmp` on a string).

What it does NOT say: the analysis and its findings (masked, cut, widens, budgets, `nullableDeny`'s report: L94); the
head, approvals, activation, rollback, the trail and the meta section's authority (L95); `value` and `score` tables
and the DAG of tables (one combine instance only); `layers_conjoin`; that the Go's JSON codec, its sugar expansion and
its compiler are these functions (Go tests against the cases here); the limits (64 conditions, depth 4, 8 `Exists`,
12 columns, 64 rows); `now` beyond a bound constant; `exists` beyond an opaque answer; writes (Policy's
`write_within_scope`, unchanged); the writers set's content beyond a given list (that the engine records every
writer: Approval); delegation chains beyond one `Via`.

The world the Go must make true:
* the active version compiles to ONE ordinary `Rule` per resource; the request, the list and the probe ask it, with
  no fast path for buttons; a deny answer and a CLOSED resource are `Deny()` (or an error) on every request, the same answer
  as the absence of a rule, closed too (`Policy.deny_by_default`);
* request cells are judged once in Go before any SQL; only record cells reach SQL, with `$actor.id` bound to a
  constant; with no actor the cell is FOLDED at compile time, never bound to an empty `In` (FALSE, which opens a deny
  row in the list): an allow row with it is not kept, a deny row drops the atom and fires on it (`actor_unknown_folded`);
  so an anonymous request whose allow rows all need `$actor.id`, or whose deny row fires on it, compiles to `Deny()`,
  and a start probe never reads "open" for a scope that admits nothing;
* the list filter is the one new node `z0.Unless(A, D)`: SQL `WHERE (A) AND ((D) IS FALSE)`, with explicit
  parentheses (a `D` that is an OR misparses without them), Go `A` (a NULL, i.e. a missing key, a nil, a JSON null
  after decoding, matches no allow atom) and `D` neither TRUE nor unknown (a NULL on a deny atom denies); this is the
  ONE exception to Compile's World item (a NULL matches no atom): `z0.Unless` judges `D` three-valued; on both stores,
  tested against each other on random tables; an empty AND is TRUE, an empty OR FALSE, an empty `In` FALSE, emitted as
  `= ANY('{}')` or the literal FALSE, never `IN ()` (a syntax error in PostgreSQL 18), as Compile's World item says; Go's `exists` equals SQL's `EXISTS`
  on the same snapshot;
* `ne`/`not_in` are stored as written and expanded at compile time over the RUNNING catalogue's domain (Enum, Bool,
  action, kind); refused on a column with no closed domain; a NULL does not match them on an allow row and fires them
  on a deny row; `ne` on text or numbers, `is_null`, LIKE, regex, functions, arithmetic and two-column comparisons are refused;
* a NULL field (record or request), `$actor.id` with no actor, and an empty writers set or empty requester ids FIRE
  every deny row that tests them (closed by default): the zero kind and a missing actor are NULL, never `""` (a `""`
  would be FALSE and escape), and no enum domain contains `""`; `check` reports every deny row that can fire on a NULL
  as a lock-out risk (`nullableDeny`, finding `null_denies`) and every zero-cell allow row; `nullable` is derived, not
  declared: every record column without NOT NULL (a field a release just added is NULL on every old record, so a
  deny row on it closes them all), every `$actor.*` field, and every request field some action leaves unset;
* range ends are computed in the field's unit (a decimal's scale, the stored time precision, the day), with no int64
  overflow (`gt MaxInt64` must not wrap to "everything"); a literal with more digits than the scale is refused;
  `cmp` on a string and `between` over two kinds are refused;
* a cell is a 9.11 condition atom without its field: one condition language, one Go check, one SQL compiler;
* deny rows read no data (no `exists`, no membership) except `$request.writers`, which is read RAW (no scope, no
  limit) from the target record's own row inside the write's SERIALIZABLE transaction, the set every accepted write
  appends its actor and chain to in that transaction (Approval.lean, World items l.50-53); a short read of it opens
  the deny as Grants' `deny_rows_open_when_cut` shows; `Req.writers` is independent of the record in the model, so
  that it IS the record's set is a Go test; `exists` is on allow rows only, at most 2 per table; `Req.ids` always
  contains `$actor.id` (and the `Via`);
* `disabled` and `mode: audit` change no decision; audit logs "would deny"; `mode: audit` on an allow row is refused
  at save; an audit table's allow rows keep granting (the docs say so);
* a name the running catalogue lacks (a field removed or retyped in a release, an action, a resource, a column
  source), in any row of the resource, closes the resource with a health flag, also in a rolling deploy where two
  releases read one version: each release judges with its own catalogue; activation re-checks against the running
  catalogue, and run time still closes if it changed after; save refuses a table whose resource is unknown (at run
  time such a table is a health flag); the JSON decoder refuses an unknown column source;
* a table that can compile past 64 conditions, depth 4 or 8 `Exists` is refused at `check`, never a 403 at run time;
* rows and tables are sets: no hit-policy or default field is stored, no order, no first match; duplicate row keys are
  refused at save (they change no answer, but the trail names rows by key);
* a patch's changed fields are the user fields whose value differs between Old and New, z0's stamps excluded, every
  user field compared; a move that edits another field is asked again as `patch` with those fields; `fields` on a
  move row is refused at save;
* the writers cell is judged in Go before SQL, only on writes (its row's action cell excludes get, list and create),
  only on a resource that keeps writers (`Writers()` true); its ids are the actor and `Via` of the requester and of
  each writer; an empty writers set (or empty requester ids) FIRES the deny row, and `check` reports it as `null_denies`;
* the compiled Rule is read inside the request's SERIALIZABLE transaction from the active version it names; each
  retry recompiles from the version it re-reads; a cache is keyed by the version id.
-/

namespace Z0laws.Tables

open Z0laws.Compile (Fld kand kor kand_true kor_true)
open Z0laws.Conditions (V Op Rec Res BCond checkB cmpV SX sqlX compileX sqlX_true)

/-! ## Cells -/

/-- A value in a cell: a literal or `$actor.id`. -/
inductive Tm
  | lit (v : V)
  | me
  deriving DecidableEq

/-- A cell: a 9.11 atom without its field, or `any` (`-`). -/
inductive Cell
  | any
  | eq (t : Tm)
  | isIn (vs : List V)
  | cmp (o : Op) (v : V)
  | btw (a b : V)
  | ne (v : V)
  | notIn (vs : List V)
  | includesActor
  deriving DecidableEq

def tval (me : Option V) : Tm → Option V
  | .lit v => some v
  | .me => me

/-- The meaning of a cell on a value (NULL is `none`). -/
def holds (me : Option V) : Cell → Option V → Bool
  | .any, _ => true
  | .eq t, x => match tval me t with
    | some v => decide (x = some v)
    | none => false
  | .isIn vs, x => match x with
    | some y => decide (y ∈ vs)
    | none => false
  | .cmp o v, x => cmpV o x (some v)
  | .btw a b, x => cmpV .ge x (some a) && cmpV .le x (some b)
  | .ne _, _ => false
  | .notIn _, _ => false
  | .includesActor, _ => false

/-- The 9.11 atom a cell is, on field `f` (`any` is never asked: it is no atom). -/
def cellB (me : Option V) (f : Fld) : Cell → BCond
  | .any => .isIn f []
  | .eq t => match tval me t with
    | some v => .eq f v
    | none => .isIn f []
  | .isIn vs => .isIn f vs
  | .cmp o v => .cmp o f v
  | .btw a b => .all (.cmp .ge f a) (.cmp .le f b)
  | .ne _ => .isIn f []
  | .notIn _ => .isIn f []
  | .includesActor => .isIn f []

/-- A cell is judged as its atom: `holds` is Conditions' `checkB` (Compile's `check` extended by comparisons). -/
theorem cellB_check (me : Option V) (f : Fld) (c : Cell) (st : Conditions.Store) (r : Rec) (hc : c ≠ .any) :
    checkB st (cellB me f c) r = holds me c (r f) := by
  cases c with
  | any => exact absurd rfl hc
  | eq t => cases h : tval me t <;> cases hr : r f <;> simp [cellB, holds, checkB, h, hr]
  | isIn vs => cases hr : r f <;> simp [cellB, holds, checkB, hr]
  | cmp o v => simp [cellB, holds, checkB]
  | btw a b => simp [cellB, holds, checkB]
  | ne v => cases hr : r f <;> simp [cellB, holds, checkB, hr]
  | notIn vs => cases hr : r f <;> simp [cellB, holds, checkB, hr]
  | includesActor => cases hr : r f <;> simp [cellB, holds, checkB, hr]

theorem cellB_compiles (me : Option V) (f : Fld) (c : Cell) : ∃ e, compileX (cellB me f c) = some e := by
  cases c with
  | eq t => cases h : tval me t <;> simp [cellB, compileX, h]
  | _ => simp [cellB, compileX]

theorem holds_null (me : Option V) (c : Cell) (hc : c ≠ .any) : holds me c none = false := by
  cases c with
  | any => exact absurd rfl hc
  | eq t => cases h : tval me t <;> simp [holds, h]
  | _ => simp [holds, cmpV]

/-- A cell's THREE-valued value on a value, as SQL reads it: `none` is UNKNOWN (a NULL field, or `$actor.id` with no
actor); `In []` is FALSE even on NULL (PostgreSQL). An unexpanded sugar cell and the writers cell (on a value) are
FALSE. `holds` is "TRUE" (`holds_iff_h3`). -/
def h3 (me : Option V) : Cell → Option V → Option Bool
  | .any, _ => some true
  | .eq t, x => match tval me t with
    | none => none
    | some v => x.map fun y => decide (y = v)
  | .isIn vs, x => if vs = [] then some false else x.map fun y => decide (y ∈ vs)
  | .cmp o v, x => x.map fun y => cmpV o (some y) (some v)
  | .btw a b, x => x.map fun y => cmpV .ge (some y) (some a) && cmpV .le (some y) (some b)
  | .ne _, _ => some false
  | .notIn _, _ => some false
  | .includesActor, _ => some false

theorem holds_iff_h3 (me : Option V) (c : Cell) (x : Option V) : holds me c x = true ↔ h3 me c x = some true := by
  cases c with
  | any => simp [holds, h3]
  | eq t => cases h : tval me t <;> cases x <;> simp [holds, h3, h]
  | isIn vs => by_cases hv : vs = [] <;> cases x <;> simp [holds, h3, hv]
  | cmp o v => cases x <;> simp [holds, h3, cmpV]
  | btw a b => cases x <;> simp [holds, h3, cmpV]
  | _ => simp [holds, h3]

/-- A deny cell FIRES unless it is FALSE: TRUE, or cannot be evaluated (Calvin, 2026-12-02: a NULL field in a deny
row denies). -/
def fires3 (me : Option V) (c : Cell) (x : Option V) : Bool := !decide (h3 me c x = some false)

theorem holds_fires3 (me : Option V) (c : Cell) (x : Option V) (h : holds me c x = true) : fires3 me c x = true := by
  rw [holds_iff_h3] at h; simp [fires3, h]

/-- The sugar as written (`ne v`, `not_in vs`) expanded at COMPILE time over the RUNNING catalogue's domain `d` of
the column: the `In` of the complement. A sugar cell is never judged unexpanded (`holds` is false on it); a column
with no closed domain refuses it (`sugarOK`). -/
def expand (d : Option (List V)) : Cell → Cell
  | .ne v => .isIn ((d.getD []).filter fun y => decide (y ≠ v))
  | .notIn vs => .isIn ((d.getD []).filter fun y => decide (y ∉ vs))
  | c => c

theorem expand_any (d : Option (List V)) : expand d .any = .any := rfl

theorem expand_ne_any (d : Option (List V)) (c : Cell) (hc : c ≠ .any) : expand d c ≠ .any := by
  cases c <;> simp_all [expand]

/-! ## cells_exact: value sets -/

inductive RK
  | int
  | inst
  deriving DecidableEq

def num : RK → V → Option ℤ
  | .int, .int z => some z
  | .inst, .inst z => some z
  | _, _ => none

def mk : RK → ℤ → V
  | .int, z => .int z
  | .inst, z => .inst z

/-- A cell's value set: everything (NULL included), a finite set, or the values of one kind in a closed range. -/
inductive NF
  | top
  | fin (vs : List V)
  | rng (k : RK) (lo hi : Option ℤ)

def loOK : Option ℤ → ℤ → Bool
  | none, _ => true
  | some a, z => decide (a ≤ z)

def hiOK : Option ℤ → ℤ → Bool
  | none, _ => true
  | some b, z => decide (z ≤ b)

def nfHolds : NF → Option V → Bool
  | .top, _ => true
  | .fin vs, some y => decide (y ∈ vs)
  | .fin _, none => false
  | .rng k lo hi, some y => match num k y with
    | some z => loOK lo z && hiOK hi z
    | none => false
  | .rng .., none => false

/-- The closed ends of a one-sided comparison (integers: `lt z` is `lte z-1`). -/
def bnd : Op → ℤ → Option ℤ × Option ℤ
  | .lt, z => (none, some (z - 1))
  | .le, z => (none, some z)
  | .gt, z => (some (z + 1), none)
  | .ge, z => (some z, none)

def nfC (bd : Op → ℤ → Option ℤ × Option ℤ) (me : Option V) : Cell → NF
  | .any => .top
  | .eq t => .fin (tval me t).toList
  | .isIn vs => .fin vs
  | .cmp o (.int z) => .rng .int (bd o z).1 (bd o z).2
  | .cmp o (.inst z) => .rng .inst (bd o z).1 (bd o z).2
  | .cmp _ (.str _) => .fin []
  | .btw (.int a) (.int b) => .rng .int (some a) (some b)
  | .btw (.inst a) (.inst b) => .rng .inst (some a) (some b)
  | .btw _ _ => .fin []
  | .ne _ => .fin []
  | .notIn _ => .fin []
  | .includesActor => .fin []

def nf (me : Option V) : Cell → NF := nfC bnd me

theorem nf_holds (me : Option V) (c : Cell) (x : Option V) : nfHolds (nf me c) x = holds me c x := by
  cases c with
  | any => simp [nf, nfC, nfHolds, holds]
  | eq t => cases h : tval me t <;> cases x <;> simp [nf, nfC, nfHolds, holds, h, eq_comm]
  | isIn vs => cases x <;> simp [nf, nfC, nfHolds, holds]
  | cmp o v =>
    rcases v with z | z | s <;> rcases x with _ | (w | w | w) <;> rcases o <;>
      simp [nf, nfC, bnd, nfHolds, holds, cmpV, Conditions.Op.eval, num, loOK, hiOK]
  | btw a b =>
    rcases a with a | a | a <;> rcases b with b | b | b <;> rcases x with _ | (w | w | w) <;>
      simp [nf, nfC, nfHolds, holds, cmpV, Conditions.Op.eval, num, loOK, hiOK]
  | ne v => cases x <;> simp [nf, nfC, nfHolds, holds]
  | notIn vs => cases x <;> simp [nf, nfC, nfHolds, holds]
  | includesActor => cases x <;> simp [nf, nfC, nfHolds, holds]

def leO : Option ℤ → Option ℤ → Bool
  | some a, some b => decide (a ≤ b)
  | _, _ => true

def maxLo : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

def minHi : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def geLo : Option ℤ → Option ℤ → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (b ≤ a)

def leHi : Option ℤ → Option ℤ → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

def nonempty : NF → Bool
  | .top => true
  | .fin vs => !vs.isEmpty
  | .rng _ lo hi => leO lo hi

/-- Some value satisfies both cells. -/
def overlap : NF → NF → Bool
  | .top, d => nonempty d
  | .fin vs, d => vs.any fun v => nfHolds d (some v)
  | .rng _ lo hi, .top => leO lo hi
  | .rng k lo hi, .fin ws => ws.any fun w => nfHolds (.rng k lo hi) (some w)
  | .rng k lo hi, .rng k' lo' hi' => decide (k = k') && leO (maxLo lo lo') (minHi hi hi')

/-- Every value satisfying the first satisfies the second (a range in a finite list: outside the law). -/
def incl : NF → NF → Bool
  | _, .top => true
  | .top, _ => false
  | .fin vs, d => vs.all fun v => nfHolds d (some v)
  | .rng _ lo hi, .fin _ => !leO lo hi
  | .rng k lo hi, .rng k' lo' hi' => !leO lo hi || (decide (k = k') && geLo lo lo' && leHi hi hi')

theorem num_eq (k : RK) (y : V) (z : ℤ) : num k y = some z ↔ y = mk k z := by
  cases k <;> cases y <;> simp [num, mk, eq_comm]

theorem rng_holds (k : RK) (lo hi : Option ℤ) (x : Option V) :
    nfHolds (.rng k lo hi) x = true ↔ ∃ z, x = some (mk k z) ∧ loOK lo z = true ∧ hiOK hi z = true := by
  cases x with
  | none => simp [nfHolds]
  | some y =>
    simp only [nfHolds, Option.some.injEq]
    cases h : num k y with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro z hz; rw [← num_eq] at hz; rw [hz] at h; cases h
    | some z =>
      have hy := (num_eq k y z).1 h
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨z, hy, h1, h2⟩
      · rintro ⟨z', hz', h1, h2⟩
        rw [hy] at hz'
        have : z = z' := by cases k <;> simp [mk] at hz' <;> exact hz'
        subst this; exact ⟨h1, h2⟩

theorem mk_inj {k k' : RK} {z z' : ℤ} : mk k z = mk k' z' ↔ k = k' ∧ z = z' := by
  cases k <;> cases k' <;> simp [mk]

theorem leO_iff (lo hi : Option ℤ) : leO lo hi = true ↔ ∃ z, loOK lo z = true ∧ hiOK hi z = true := by
  constructor
  · intro h
    rcases lo with _ | a <;> rcases hi with _ | b
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨b, rfl, by simp [hiOK]⟩
    · exact ⟨a, by simp [loOK], rfl⟩
    · exact ⟨a, by simp [loOK], by simpa [hiOK, leO] using h⟩
  · rintro ⟨z, h1, h2⟩
    rcases lo with _ | a <;> rcases hi with _ | b <;> simp_all [leO, loOK, hiOK]
    omega

theorem loOK_max (a b : Option ℤ) (z : ℤ) : loOK (maxLo a b) z = (loOK a z && loOK b z) := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [maxLo, loOK]

theorem hiOK_min (a b : Option ℤ) (z : ℤ) : hiOK (minHi a b) z = (hiOK a z && hiOK b z) := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [minHi, hiOK]

/-- Integer ranges: inclusion is "empty, or the ends inside", ends compared closed. -/
theorem rng_incl (lo hi lo' hi' : Option ℤ) :
    (∀ z, loOK lo z = true → hiOK hi z = true → loOK lo' z = true ∧ hiOK hi' z = true) ↔
      (leO lo hi = false ∨ (geLo lo lo' = true ∧ leHi hi hi' = true)) := by
  constructor
  · intro h
    by_cases he : leO lo hi = true
    · right
      constructor
      · rcases lo' with _ | b
        · rfl
        · rcases lo with _ | a
          · exfalso
            let z : ℤ := match hi with | some c => min (b - 1) c | none => b - 1
            have hz := h z rfl (by rcases hi with _ | c <;> simp [z, hiOK])
            have : z ≤ b - 1 := by rcases hi with _ | c <;> simp [z]
            simp [loOK] at hz; omega
          · have := (h a (by simp [loOK]) (by rcases hi with _ | c <;> simp_all [hiOK, leO])).1
            simpa [geLo, loOK] using this
      · rcases hi' with _ | b
        · cases hi <;> rfl
        · rcases hi with _ | a
          · exfalso
            let z : ℤ := match lo with | some c => max (b + 1) c | none => b + 1
            have hz := h z (by rcases lo with _ | c <;> simp [z, loOK]) rfl
            have : b + 1 ≤ z := by rcases lo with _ | c <;> simp [z]
            simp [hiOK] at hz; omega
          · have := (h a (by rcases lo with _ | c <;> simp_all [loOK, leO]) (by simp [hiOK])).2
            simpa [leHi, hiOK] using this
    · left; simpa using he
  · rintro (h | ⟨h1, h2⟩) z hl hh
    · exact absurd ((leO_iff lo hi).2 ⟨z, hl, hh⟩) (by simp [h])
    · constructor
      · rcases lo with _ | a <;> rcases lo' with _ | b <;> simp_all [geLo, loOK]; omega
      · rcases hi with _ | a <;> rcases hi' with _ | b <;> simp_all [leHi, hiOK]; omega

theorem nonempty_iff (d : NF) : nonempty d = true ↔ ∃ x, nfHolds d x = true := by
  cases d with
  | top => simp [nonempty, nfHolds]
  | fin vs =>
    simp only [nonempty, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨v, hv⟩; exact ⟨some v, by simp [nfHolds, hv]⟩
    · rintro ⟨_ | v, h⟩
      · simp [nfHolds] at h
      · exact ⟨v, by simpa [nfHolds] using h⟩
  | rng k lo hi =>
    simp only [nonempty, leO_iff, rng_holds]
    constructor
    · rintro ⟨z, h1, h2⟩; exact ⟨_, z, rfl, h1, h2⟩
    · rintro ⟨_, z, -, h1, h2⟩; exact ⟨z, h1, h2⟩

theorem fin_exists (vs : List V) (P : Option V → Bool) :
    (vs.any fun v => P (some v)) = true ↔ ∃ x, nfHolds (.fin vs) x = true ∧ P x = true := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨some v, by simp [nfHolds, hv], h⟩
  · rintro ⟨_ | v, h, hp⟩
    · simp [nfHolds] at h
    · exact ⟨v, by simpa [nfHolds] using h, hp⟩

theorem nf_overlap (c d : NF) : overlap c d = true ↔ ∃ x, nfHolds c x = true ∧ nfHolds d x = true := by
  cases c with
  | top => simp [overlap, nonempty_iff, nfHolds]
  | fin vs => exact fin_exists vs _
  | rng k lo hi =>
    cases d with
    | top => simp only [overlap, nfHolds, and_true]; exact (nonempty_iff (.rng k lo hi))
    | fin ws => rw [overlap, fin_exists]; simp only [and_comm]
    | rng k' lo' hi' =>
      simp only [overlap, Bool.and_eq_true, decide_eq_true_eq, rng_holds]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨z, h1, h2⟩ := (leO_iff _ _).1 h
        simp only [loOK_max, hiOK_min, Bool.and_eq_true] at h1 h2
        exact ⟨_, ⟨z, rfl, h1.1, h2.1⟩, ⟨z, rfl, h1.2, h2.2⟩⟩
      · rintro ⟨_, ⟨z, rfl, h1, h2⟩, ⟨z', hz, h1', h2'⟩⟩
        obtain ⟨rfl, rfl⟩ := mk_inj.1 (Option.some.inj hz)
        exact ⟨rfl, (leO_iff _ _).2 ⟨z, by simp [loOK_max, h1, h1'], by simp [hiOK_min, h2, h2']⟩⟩

theorem nf_incl (c d : NF) (hx : ∀ k lo hi ws, ¬ (c = .rng k lo hi ∧ d = .fin ws)) :
    incl c d = true ↔ ∀ x, nfHolds c x = true → nfHolds d x = true := by
  cases d with
  | top => cases c <;> simp [incl, nfHolds]
  | fin ws =>
    cases c with
    | top => simp only [incl, Bool.false_eq_true, false_iff, not_forall]; exact ⟨none, by simp [nfHolds]⟩
    | fin vs =>
      simp only [incl, List.all_eq_true]
      constructor
      · rintro h (_ | v) hv
        · simp [nfHolds] at hv
        · exact h v (by simpa [nfHolds] using hv)
      · intro h v hv; exact h (some v) (by simp [nfHolds, hv])
    | rng k lo hi => exact absurd ⟨rfl, rfl⟩ (hx k lo hi ws)
  | rng k' lo' hi' =>
    cases c with
    | top => simp only [incl, Bool.false_eq_true, false_iff, not_forall]; exact ⟨none, by simp [nfHolds]⟩
    | fin vs =>
      simp only [incl, List.all_eq_true]
      constructor
      · rintro h (_ | v) hv
        · simp [nfHolds] at hv
        · exact h v (by simpa [nfHolds] using hv)
      · intro h v hv; exact h (some v) (by simp [nfHolds, hv])
    | rng k lo hi =>
      simp only [incl, rng_holds]
      have key : (∀ x, (∃ z, x = some (mk k z) ∧ loOK lo z = true ∧ hiOK hi z = true) →
          ∃ z, x = some (mk k' z) ∧ loOK lo' z = true ∧ hiOK hi' z = true) ↔
          ∀ z, loOK lo z = true → hiOK hi z = true → k = k' ∧ loOK lo' z = true ∧ hiOK hi' z = true := by
        constructor
        · intro h z h1 h2
          obtain ⟨z', hz, h1', h2'⟩ := h _ ⟨z, rfl, h1, h2⟩
          obtain ⟨rfl, rfl⟩ := mk_inj.1 (Option.some.inj hz)
          exact ⟨rfl, h1', h2'⟩
        · rintro h _ ⟨z, rfl, h1, h2⟩
          obtain ⟨rfl, h1', h2'⟩ := h z h1 h2
          exact ⟨z, rfl, h1', h2'⟩
      rw [key]
      by_cases hk : k = k'
      · subst hk
        have := rng_incl lo hi lo' hi'
        simp only [true_and, decide_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
        rw [this]
      · simp only [hk, decide_false, false_and, Bool.false_and, Bool.or_false, Bool.not_eq_true', imp_false]
        constructor
        · intro h z h1 h2; exact absurd ((leO_iff lo hi).2 ⟨z, h1, h2⟩) (by simp [h])
        · intro h
          cases hl : leO lo hi
          · rfl
          · obtain ⟨z, h1, h2⟩ := (leO_iff lo hi).1 hl; exact absurd h2 (h z h1)

/-- `incl` is sound on every pair: on a range in a finite list it is true only for an empty range. -/
theorem incl_sound (c d : NF) (h : incl c d = true) : ∀ x, nfHolds c x = true → nfHolds d x = true := by
  by_cases hx : ∃ k lo hi ws, c = .rng k lo hi ∧ d = .fin ws
  · obtain ⟨k, lo, hi, ws, rfl, rfl⟩ := hx
    intro x hc
    simp only [incl, Bool.not_eq_true'] at h
    obtain ⟨z, -, h1, h2⟩ := (rng_holds k lo hi x).1 hc
    exact absurd ((leO_iff lo hi).2 ⟨z, h1, h2⟩) (by simp [h])
  · exact (nf_incl c d (fun k lo hi ws h' => hx ⟨k, lo, hi, ws, h'⟩)).1 h

/-- Rule: "value-set overlap and inclusion of two cells agree with the real check" (`holds` is `checkB` of the
cell's atom by `cellB_check`). -/
theorem cells_exact (me : Option V) (c d : Cell) :
    (overlap (nf me c) (nf me d) = true ↔ ∃ x, holds me c x = true ∧ holds me d x = true) ∧
    ((∀ k lo hi ws, ¬ (nf me c = .rng k lo hi ∧ nf me d = .fin ws)) →
      (incl (nf me c) (nf me d) = true ↔ ∀ x, holds me c x = true → holds me d x = true)) ∧
    (incl (nf me c) (nf me d) = true → ∀ x, holds me c x = true → holds me d x = true) := by
  refine ⟨by simp only [nf_overlap, nf_holds], fun hx => by rw [nf_incl _ _ hx]; simp only [nf_holds], fun h x hc => ?_⟩
  rw [← nf_holds] at hc ⊢; exact incl_sound _ _ h x hc

/-! ## Rows, tables, the catalogue -/

inductive Src
  | req
  | own
  | ex
  deriving DecidableEq

structure Col where
  src : Src
  f : Fld

inductive Eff
  | allow
  | deny
  deriving DecidableEq

inductive Mode
  | enforce
  | audit
  deriving DecidableEq

structure Row where
  cells : List (Col × Cell)
  eff : Eff
  fields : Option (List Fld) := none
  disabled : Bool := false
  mode : Mode := .enforce

structure Table where
  res : Res
  rows : List Row
  disabled : Bool := false
  mode : Mode := .enforce

/-- A request: the `$request` and `$actor` fields, and the user fields a patch changes. -/
structure Req where
  f : Rec
  chg : List Fld := []
  /-- The requester's ids: its actor and its `Via` (its chain in v0.5.0). -/
  ids : List V := []
  /-- `$request.writers`: the ids (actor and `Via`) of every stored writer of the record. -/
  writers : List V := []

def actorF : Fld := 2
def Req.me (q : Req) : Option V := q.f actorF

/-- The store's answer to an `exists` query on a record. -/
abbrev Ex := Fld → Rec → Bool

/-- The RUNNING catalogue: the resources, the judgement of a (column, cell) pair (field, action value, type), and the
closed domain of a column (`none`: open). -/
structure Cat where
  res : Res → Bool
  ok : Col → Cell → Bool
  dom : Col → Option (List V)
  /-- The actions on which `req.Writers` is nil: get, list, create. -/
  readActs : List V

/-- The compiler's switches; z0's are the defaults. Each control turns one. -/
structure Cfg where
  honorDisabled : Bool := true
  honorAudit : Bool := true
  checkValid : Bool := true
  dropInvalid : Bool := false
  denyEx : Bool := false
  noMatchAllows : Bool := false
  writersAnyAction : Bool := false
  writersAnyCol : Bool := false
  nullEscapes : Bool := false
  allowEmpty : Bool := false

/-- The ids meet. -/
def meets (a b : List V) : Bool := a.any fun x => decide (x ∈ b)

/-- A request cell, judged once in Go: `includes_actor` on `$request.writers`, or a cell on a request field. -/
def reqCell (cat : Cat) (q : Req) (p : Col × Cell) : Bool :=
  if p.2 = .includesActor then meets q.ids q.writers else holds q.me (expand (cat.dom p.1) p.2) (q.f p.1.f)

/-! ## The independent meaning, on sets -/

def colHolds (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell) : Bool :=
  match p.1.src with
  | .req => reqCell cat q p
  | .own => holds q.me (expand (cat.dom p.1) p.2) (r p.1.f)
  | .ex => decide (p.2 = .any) || ex p.1.f r

/-- A request cell on a DENY row: the writers cell fires on an empty writers set or empty requester ids (it cannot be
evaluated); another cell fires unless FALSE. -/
def reqFires (cat : Cat) (q : Req) (p : Col × Cell) : Bool :=
  if p.2 = .includesActor then q.ids.isEmpty || q.writers.isEmpty || meets q.ids q.writers
  else fires3 q.me (expand (cat.dom p.1) p.2) (q.f p.1.f)

/-- A cell of a DENY row: it fires unless it is FALSE. -/
def colFires (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell) : Bool :=
  match p.1.src with
  | .req => reqFires cat q p
  | .own => fires3 q.me (expand (cat.dom p.1) p.2) (r p.1.f)
  | .ex => decide (p.2 = .any) || ex p.1.f r

theorem colHolds_fires (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell)
    (h : colHolds cat ex q r p = true) : colFires cat ex q r p = true := by
  obtain ⟨⟨s, f⟩, c⟩ := p
  cases s
  · simp only [colHolds, colFires, reqCell, reqFires] at h ⊢
    split_ifs at h ⊢
    · simp [h]
    · exact holds_fires3 _ _ _ h
  · exact holds_fires3 _ _ _ h
  · exact h

def fieldsOK (q : Req) (x : Row) : Bool :=
  match x.fields with
  | none => true
  | some fs => q.chg.all fun f => decide (f ∈ fs)

def allowP (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (t : Table) : Prop :=
  t.res = res ∧ t.disabled = false ∧ ∃ x ∈ t.rows, x.eff = .allow ∧ x.disabled = false ∧ fieldsOK q x = true ∧
    ∀ p ∈ x.cells, colHolds cat ex q r p = true

def denyP (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (t : Table) : Prop :=
  t.res = res ∧ t.disabled = false ∧ t.mode = .enforce ∧ ∃ x ∈ t.rows, x.eff = .deny ∧ x.disabled = false ∧
    x.mode = .enforce ∧ ∀ p ∈ x.cells, colFires cat ex q r p = true

/-- Some allow row matches and no deny row does; row and table order play no part. -/
def admits (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) : Prop :=
  (∃ t ∈ T, allowP cat res ex q r t) ∧ ¬ ∃ t ∈ T, denyP cat res ex q r t

/-! ## The compiler -/

/-- A cell whose value set (after the sugar's expansion) is empty is refused: on a deny row it would be a deny that
never fires (`cmp` on a string, `between` over two kinds or reversed, `In []`, an empty complement). `eq $actor.id`
and the writers cell are judged per request, so they pass. -/
def cellNonempty (d : Option (List V)) : Cell → Bool
  | .eq .me => true
  | .includesActor => true
  | c => nonempty (nf none (expand d c))

/-- What `cellNonempty` guarantees: some value (NULL included) satisfies the expanded cell. -/
theorem cellNonempty_sound (d : Option (List V)) (c : Cell) (hc : cellNonempty d c = true)
    (hm : c ≠ .eq .me) (hw : c ≠ .includesActor) : ∃ x, holds none (expand d c) x = true := by
  have : nonempty (nf none (expand d c)) = true := by
    cases c with
    | eq t => cases t with
      | me => exact absurd rfl hm
      | lit v => exact hc
    | includesActor => exact absurd rfl hw
    | _ => exact hc
  obtain ⟨x, hx⟩ := (nonempty_iff _).1 this
  exact ⟨x, by rw [← nf_holds]; exact hx⟩

/-- `ne`/`not_in` only on a column the running catalogue gives a closed domain. -/
def sugarOK (d : Option (List V)) : Cell → Bool
  | .ne _ => d.isSome
  | .notIn _ => d.isSome
  | _ => true

def cellOK (c : Cfg) (cat : Cat) (e : Eff) (p : Col × Cell) : Bool :=
  cat.ok p.1 p.2 && (c.denyEx || decide (e = .allow) || decide (p.1.src ≠ .ex)) &&
    (sugarOK (cat.dom p.1) p.2 && (c.allowEmpty || cellNonempty (cat.dom p.1) p.2) &&
      (c.writersAnyCol || decide (p.2 ≠ .includesActor) || decide (p.1.src = .req)))

def usesW (x : Row) : Bool := x.cells.any fun p => decide (p.2 = .includesActor)

/-- The row's action cell excludes every action on which `req.Writers` is nil. -/
def onlyWrites (cat : Cat) (x : Row) : Bool :=
  x.cells.any fun p => decide (p.1.src = .req) && decide (p.1.f = 0) &&
    match expand (cat.dom p.1) p.2 with
    | .eq (.lit v) => decide (v ∉ cat.readActs)
    | .isIn vs => vs.all fun v => decide (v ∉ cat.readActs)
    | _ => false

/-- A row the running catalogue accepts; `mode: audit` only on a deny row. -/
def rowOK (c : Cfg) (cat : Cat) (x : Row) : Bool :=
  (decide (x.eff = .deny) || decide (x.mode = .enforce)) && x.cells.all (cellOK c cat x.eff) &&
    (c.writersAnyAction || !usesW x || onlyWrites cat x)

def tOK (c : Cfg) (cat : Cat) (res : Res) (t : Table) : Bool :=
  !decide (t.res = res) || t.rows.all (rowOK c cat)

def valid (c : Cfg) (cat : Cat) (T : List Table) (res : Res) : Bool :=
  cat.res res && T.all (tOK c cat res)

def live (c : Cfg) (cat : Cat) (res : Res) (T : List Table) : List (Mode × Row) :=
  T.flatMap fun t => if decide (t.res = res) && (!c.honorDisabled || !t.disabled) then
    (t.rows.filter fun x => (!c.honorDisabled || !x.disabled) && (!c.dropInvalid || rowOK c cat x)).map
      fun x => (t.mode, x)
  else []

/-- A record cell `$actor.id` with no actor: a constant UNKNOWN, folded at compile time (never bound to `In []`). -/
def unkMe (q : Req) (p : Col × Cell) : Bool := decide (p.1.src = .own) && decide (p.2 = .eq .me) && q.me.isNone

/-- What Go judges of a cell before SQL, on an allow row: a request cell holds; a folded cell matches nothing. -/
def reqPart (cat : Cat) (q : Req) (p : Col × Cell) : Bool := if p.1.src = .req then reqCell cat q p else !unkMe q p

/-- The same on a deny row: a request cell fires; a folded cell fires (it is UNKNOWN). -/
def reqPartF (cat : Cat) (q : Req) (p : Col × Cell) : Bool := if p.1.src = .req then reqFires cat q p else true

def reqOK (cat : Cat) (q : Req) (x : Row) : Bool := x.cells.all (reqPart cat q)

def reqFiresRow (cat : Cat) (q : Req) (x : Row) : Bool := x.cells.all (reqPartF cat q)

/-- A compiled atom: a record cell with `$actor.id` bound, or an `exists` query. -/
inductive At
  | cell (me : Option V) (f : Fld) (c : Cell)
  | ex (q : Fld)
  deriving DecidableEq

def atomsOf (cat : Cat) (q : Req) (p : Col × Cell) : List At :=
  match p.1.src with
  | .req => []
  | .own => if p.2 = .any ∨ (p.2 = .eq .me ∧ q.me = none) then [] else [.cell q.me p.1.f (expand (cat.dom p.1) p.2)]
  | .ex => if p.2 = .any then [] else [.ex p.1.f]

/-- An atom SQL can judge through the shared compiler: never `$actor.id` with no actor (that one is folded). -/
def At.bound : At → Bool
  | .cell me _ c => decide (¬ (c = .eq .me ∧ me = none))
  | .ex _ => true

def Bound (A : List (List At)) : Prop := ∀ k ∈ A, ∀ a ∈ k, a.bound = true

def recAtoms (cat : Cat) (q : Req) (x : Row) : List At := x.cells.flatMap (atomsOf cat q)

inductive Out
  | deny
  | unless (A D : List (List At))
  deriving DecidableEq

def keptA (cat : Cat) (q : Req) (m : Mode × Row) : Bool := decide (m.2.eff = .allow) && reqOK cat q m.2 && fieldsOK q m.2

def keptD (c : Cfg) (cat : Cat) (q : Req) (m : Mode × Row) : Bool :=
  decide (m.2.eff = .deny) && (!c.honorAudit || (decide (m.1 = .enforce) && decide (m.2.mode = .enforce))) &&
    (if c.nullEscapes then reqOK cat q m.2 else reqFiresRow cat q m.2)

def outOf (c : Cfg) (cat : Cat) (q : Req) (As Ds : List (Mode × Row)) : Out :=
  if As.isEmpty then (if c.noMatchAllows then .unless [[]] [] else .deny)
  else if Ds.any (fun m => (recAtoms cat q m.2).isEmpty) then .deny
  else .unless (As.map fun m => recAtoms cat q m.2) (Ds.map fun m => recAtoms cat q m.2)

def compile (c : Cfg) (cat : Cat) (T : List Table) (res : Res) (q : Req) : Option Out :=
  if c.checkValid && !valid c cat T res then none
  else some (outOf c cat q ((live c cat res T).filter (keptA cat q)) ((live c cat res T).filter (keptD c cat q)))

/-! ## Go and SQL of the answer -/

def goAtom (ex : Ex) : At → Rec → Bool
  | .cell me f c, r => holds me c (r f)
  | .ex q, r => ex q r

def goConj (ex : Ex) (k : List At) (r : Rec) : Bool := k.all fun a => goAtom ex a r
def goDisj (ex : Ex) (A : List (List At)) (r : Rec) : Bool := A.any fun k => goConj ex k r

/-- Go's judgement of the deny part: an atom fires unless FALSE. -/
def goAtomF (ex : Ex) : At → Rec → Bool
  | .cell me f c, r => fires3 me c (r f)
  | .ex q, r => ex q r

def goConjF (ex : Ex) (k : List At) (r : Rec) : Bool := k.all fun a => goAtomF ex a r
def goDisjF (ex : Ex) (D : List (List At)) (r : Rec) : Bool := D.any fun k => goConjF ex k r

def goOut (ex : Ex) : Out → Rec → Bool
  | .deny, _ => false
  | .unless A D, r => goDisj ex A r && !goDisjF ex D r

def ans (c : Cfg) (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) : Bool :=
  match compile c cat T res q with
  | some o => goOut ex o r
  | none => false

/-- SQL of an atom: the cell's atom through Conditions' shared compiler (`cellB`, `compileX`, `sqlX`); `EXISTS` is
two-valued. -/
def sqlAtom (ex : Ex) : At → Rec → Option Bool
  | .cell me f c, r => if c = .any then some true else
    match compileX (cellB me f c) with
    | some e => sqlX e r
    | none => some false
  | .ex q, r => some (ex q r)

def sqlConj (ex : Ex) (k : List At) (r : Rec) : Option Bool := k.foldr (fun a acc => kand (sqlAtom ex a r) acc) (some true)
def sqlDisj (ex : Ex) (A : List (List At)) (r : Rec) : Option Bool :=
  A.foldr (fun k acc => kor (sqlConj ex k r) acc) (some false)

/-- `(A) AND (D) IS FALSE`. -/
def sqlUnless (ex : Ex) (A D : List (List At)) (r : Rec) : Option Bool :=
  kand (sqlDisj ex A r) (some (decide (sqlDisj ex D r = some false)))

/-! ## unless_faithful -/

theorem kand_none : kand none none = none := rfl

theorem kand_some (a b : Bool) : kand (some a) (some b) = some (a && b) := by cases a <;> cases b <;> rfl

theorem kand_false {a b : Option Bool} : kand a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kand]

theorem kor_false {a b : Option Bool} : kor a b = some false ↔ a = some false ∧ b = some false := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp [kor]

/-- The SQL of a cell's atom is its three-valued value (built on Conditions' `compileX`/`sqlX` and Compile's `sql3`). -/
theorem sqlAtom_cell (ex : Ex) (me : Option V) (f : Fld) (c : Cell) (r : Rec) (hb : ¬ (c = .eq .me ∧ me = none)) :
    sqlAtom ex (.cell me f c) r = h3 me c (r f) := by
  cases c with
  | any => simp [sqlAtom, h3]
  | eq t =>
    cases t with
    | lit v => cases hr : r f <;> simp [sqlAtom, h3, tval, cellB, compileX, sqlX, Compile.sql3, Compile.compile,
        Conditions.encRec, hr, Conditions.enc_inj.eq_iff]
    | me => cases me with
      | none => exact absurd ⟨rfl, rfl⟩ hb
      | some v => cases hr : r f <;> simp [sqlAtom, h3, tval, cellB, compileX, sqlX, Compile.sql3, Compile.compile,
          Conditions.encRec, hr, Conditions.enc_inj.eq_iff]
  | isIn vs => cases hr : r f <;> simp [sqlAtom, h3, cellB, compileX, sqlX, Compile.sql3, Compile.compile,
      Conditions.encRec, hr, Conditions.enc_inj.eq_iff]
  | cmp o v => cases hr : r f <;> simp [sqlAtom, h3, cellB, compileX, sqlX, hr]
  | btw a b => cases hr : r f <;> simp [sqlAtom, h3, cellB, compileX, sqlX, hr, kand_some, kand_none]
  | ne v => simp [sqlAtom, h3, cellB, compileX, sqlX, Compile.sql3, Compile.compile]
  | notIn vs => simp [sqlAtom, h3, cellB, compileX, sqlX, Compile.sql3, Compile.compile]
  | includesActor => simp [sqlAtom, h3, cellB, compileX, sqlX, Compile.sql3, Compile.compile]

theorem sqlAtom_true (ex : Ex) (a : At) (r : Rec) (hb : a.bound = true) :
    sqlAtom ex a r = some true ↔ goAtom ex a r = true := by
  cases a with
  | ex q => simp [sqlAtom, goAtom]
  | cell me f c => simp only [sqlAtom_cell ex me f c r (of_decide_eq_true hb), goAtom, holds_iff_h3]

theorem sqlAtom_false (ex : Ex) (a : At) (r : Rec) (hb : a.bound = true) :
    sqlAtom ex a r = some false ↔ goAtomF ex a r = false := by
  cases a with
  | ex q => simp [sqlAtom, goAtomF]
  | cell me f c => simp [sqlAtom_cell ex me f c r (of_decide_eq_true hb), goAtomF, fires3]

theorem sqlConj_false (ex : Ex) (r : Rec) :
    ∀ k : List At, (∀ a ∈ k, a.bound = true) → (sqlConj ex k r = some false ↔ goConjF ex k r = false)
  | [], _ => by simp [sqlConj, goConjF]
  | a :: k, hb => by
    have ih := sqlConj_false ex r k (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    simp only [sqlConj, goConjF, List.foldr_cons, List.all_cons] at ih ⊢
    rw [kand_false, sqlAtom_false ex a r (hb a (List.mem_cons_self ..)), ih, Bool.and_eq_false_iff]

theorem sqlDisj_false (ex : Ex) (r : Rec) :
    ∀ D : List (List At), Bound D → (sqlDisj ex D r = some false ↔ goDisjF ex D r = false)
  | [], _ => by simp [sqlDisj, goDisjF]
  | k :: D, hb => by
    have ih := sqlDisj_false ex r D (fun k' hk => hb k' (List.mem_cons_of_mem _ hk))
    simp only [sqlDisj, goDisjF, List.foldr_cons, List.any_cons] at ih ⊢
    rw [kor_false, sqlConj_false ex r k (hb k (List.mem_cons_self ..)), ih, Bool.or_eq_false_iff]

theorem sqlConj_true (ex : Ex) (r : Rec) :
    ∀ k : List At, (∀ a ∈ k, a.bound = true) → (sqlConj ex k r = some true ↔ goConj ex k r = true)
  | [], _ => by simp [sqlConj, goConj]
  | a :: k, hb => by
    have ih := sqlConj_true ex r k (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    simp only [sqlConj, goConj, List.foldr_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [kand_true, sqlAtom_true ex a r (hb a (List.mem_cons_self ..)), ih]

theorem sqlDisj_true (ex : Ex) (r : Rec) :
    ∀ A : List (List At), Bound A → (sqlDisj ex A r = some true ↔ goDisj ex A r = true)
  | [], _ => by simp [sqlDisj, goDisj]
  | k :: A, hb => by
    have ih := sqlDisj_true ex r A (fun k' hk => hb k' (List.mem_cons_of_mem _ hk))
    simp only [sqlDisj, goDisj, List.foldr_cons, List.any_cons, Bool.or_eq_true] at ih ⊢
    rw [kor_true, sqlConj_true ex r k (hb k (List.mem_cons_self ..)), ih]

/-- Rule: "`(A) AND (D) IS FALSE` keeps exactly what Go keeps: `A` TRUE, and `D` neither TRUE nor unknown (a NULL on
a deny atom denies)". -/
theorem unless_faithful (ex : Ex) (A D : List (List At)) (r : Rec) (hA : Bound A) (hD : Bound D) :
    sqlUnless ex A D r = some true ↔ goDisj ex A r = true ∧ goDisjF ex D r = false := by
  simp only [sqlUnless, kand_true, sqlDisj_true ex r A hA, Option.some.injEq, decide_eq_true_eq,
    sqlDisj_false ex r D hD]

theorem unless_rows (ex : Ex) (A D : List (List At)) (rows : List Rec) (hA : Bound A) (hD : Bound D) :
    rows.filter (fun r => decide (sqlUnless ex A D r = some true)) = rows.filter (goOut ex (.unless A D)) := by
  congr 1; funext r
  by_cases h : goDisj ex A r = true ∧ goDisjF ex D r = false
  · simp [(unless_faithful ex A D r hA hD).2 h, goOut, h.1, h.2]
  · have : ¬ sqlUnless ex A D r = some true := fun h' => h ((unless_faithful ex A D r hA hD).1 h')
    simp only [this, decide_false, goOut]
    cases hA : goDisj ex A r <;> cases hD : goDisjF ex D r <;> simp_all

/-- Rule: "a deny conjunction that fires (each atom TRUE or unknown) denies the record, in Go and in SQL"; with
`null_fires_deny`, a record NULL in a deny field is denied. -/
theorem null_denies (ex : Ex) (A D : List (List At)) (r : Rec) (hA : Bound A) (hD : Bound D) (k : List At) (hk : k ∈ D)
    (h : ∀ a ∈ k, goAtomF ex a r = true) : sqlUnless ex A D r ≠ some true ∧ goOut ex (.unless A D) r = false := by
  have hF : goDisjF ex D r = true := List.any_eq_true.2 ⟨k, hk, List.all_eq_true.2 h⟩
  refine ⟨fun h' => ?_, by simp [goOut, hF]⟩
  have := ((unless_faithful ex A D r hA hD).1 h').2
  rw [hF] at this; cases this

/-! ## The compiled answer is `admits` -/

theorem col_split (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell) :
    colHolds cat ex q r p = (reqPart cat q p && (atomsOf cat q p).all (fun a => goAtom ex a r)) := by
  obtain ⟨⟨s, f⟩, c⟩ := p
  cases s
  · simp [colHolds, reqPart, atomsOf]
  · by_cases h : c = .any
    · subst h; simp [colHolds, reqPart, unkMe, atomsOf, holds, expand]
    · by_cases hm : c = .eq .me ∧ q.me = none
      · obtain ⟨rfl, hq⟩ := hm; simp [colHolds, reqPart, unkMe, atomsOf, holds, expand, tval, hq]
      · have hm' : ¬c = .eq .me ∨ q.me ≠ none := not_and_or.1 hm
        simp [colHolds, reqPart, unkMe, atomsOf, goAtom, h, hm, Option.isSome_iff_ne_none]
        try (intro _; exact hm')
  · by_cases h : c = .any
    · subst h; simp [colHolds, reqPart, unkMe, atomsOf]
    · simp [colHolds, reqPart, unkMe, atomsOf, goAtom, h]

theorem row_split (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (x : Row) :
    (∀ p ∈ x.cells, colHolds cat ex q r p = true) ↔
      reqOK cat q x = true ∧ goConj ex (recAtoms cat q x) r = true := by
  simp only [col_split, Bool.and_eq_true, reqOK, goConj, recAtoms, List.all_eq_true, List.mem_flatMap]
  constructor
  · intro h; exact ⟨fun p hp => (h p hp).1, fun a ⟨p, hp, ha⟩ => (h p hp).2 a ha⟩
  · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 p hp, fun a ha => h2 a ⟨p, hp, ha⟩⟩

theorem colF_split (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell) :
    colFires cat ex q r p = (reqPartF cat q p && (atomsOf cat q p).all (fun a => goAtomF ex a r)) := by
  obtain ⟨⟨s, f⟩, c⟩ := p
  cases s
  · simp [colFires, reqPartF, atomsOf]
  · by_cases h : c = .any
    · subst h; simp [colFires, reqPartF, atomsOf, fires3, h3, expand]
    · by_cases hm : c = .eq .me ∧ q.me = none
      · obtain ⟨rfl, hq⟩ := hm; simp [colFires, reqPartF, atomsOf, fires3, h3, expand, tval, hq]
      · simp [colFires, reqPartF, atomsOf, goAtomF, h, hm]
  · by_cases h : c = .any
    · subst h; simp [colFires, reqPartF, atomsOf]
    · simp [colFires, reqPartF, atomsOf, goAtomF, h]

theorem rowF_split (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (x : Row) :
    (∀ p ∈ x.cells, colFires cat ex q r p = true) ↔
      reqFiresRow cat q x = true ∧ goConjF ex (recAtoms cat q x) r = true := by
  simp only [colF_split, Bool.and_eq_true, reqFiresRow, goConjF, recAtoms, List.all_eq_true, List.mem_flatMap]
  constructor
  · intro h; exact ⟨fun p hp => (h p hp).1, fun a ⟨p, hp, ha⟩ => (h p hp).2 a ha⟩
  · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 p hp, fun a ha => h2 a ⟨p, hp, ha⟩⟩

theorem atomsOf_bound (cat : Cat) (q : Req) (p : Col × Cell) : ∀ a ∈ atomsOf cat q p, a.bound = true := by
  obtain ⟨⟨s, f⟩, c⟩ := p
  intro a ha
  cases s <;> simp only [atomsOf] at ha
  · simp at ha
  · split_ifs at ha with h
    · simp at ha
    · simp only [List.mem_singleton] at ha; subst ha
      simp only [At.bound, decide_eq_true_eq]
      rintro ⟨h1, h2⟩
      apply h; right; refine ⟨?_, h2⟩
      cases c <;> simp_all [expand]
  · split_ifs at ha
    · simp at ha
    · simp only [List.mem_singleton] at ha; subst ha; rfl

/-- Rule: "`$actor.id` with no actor is folded at compile time: no compiled atom is one the shared compiler would bind
to the empty `In` (FALSE); a deny row with it fires on it, an allow row with it is not kept". With `Bound`, the
SQL laws (`unless_faithful`, `unless_rows`, `null_denies`) apply to every compiled answer. -/
theorem actor_unknown_folded (cat : Cat) (T : List Table) (res : Res) (q : Req) (A D : List (List At))
    (h : compile {} cat T res q = some (.unless A D)) : Bound A ∧ Bound D := by
  have key : ∀ (L : List (Mode × Row)), Bound (L.map fun m => recAtoms cat q m.2) := by
    intro L k hk a ha
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hk
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 ha
    exact atomsOf_bound cat q p a hp
  unfold compile outOf at h
  split_ifs at h <;> cases h
  all_goals first | exact ⟨key _, key _⟩ | simp [Bound]

theorem mem_live (cat : Cat) (res : Res) (T : List Table) (m : Mode × Row) :
    m ∈ live {} cat res T ↔ ∃ t ∈ T, t.res = res ∧ t.disabled = false ∧ m.2 ∈ t.rows ∧ m.2.disabled = false ∧
      m.1 = t.mode := by
  obtain ⟨mo, x⟩ := m
  simp only [live, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hm⟩
    simp at hm
    obtain ⟨⟨h1, h2⟩, ⟨hx, hd⟩, he⟩ := hm
    exact ⟨t, ht, h1, h2, hx, hd, he.symm⟩
  · rintro ⟨t, ht, hr, hd, hx, hxd, he⟩
    exact ⟨t, ht, by simp [hr, hd, hx, hxd, he]⟩

theorem allow_ex (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) :
    (∃ t ∈ T, allowP cat res ex q r t) ↔
      ∃ m ∈ (live {} cat res T).filter (keptA cat q), goConj ex (recAtoms cat q m.2) r = true := by
  constructor
  · rintro ⟨t, ht, hres, hd, x, hx, he, hxd, hf, hc⟩
    obtain ⟨hq, hg⟩ := (row_split cat ex q r x).1 hc
    exact ⟨(t.mode, x), List.mem_filter.2 ⟨(mem_live cat res T _).2 ⟨t, ht, hres, hd, hx, hxd, rfl⟩,
      by simp [keptA, he, hq, hf]⟩, hg⟩
  · rintro ⟨⟨mo, x⟩, hm, hg⟩
    obtain ⟨hl, hk⟩ := List.mem_filter.1 hm
    obtain ⟨t, ht, hres, hd, hx, hxd, -⟩ := (mem_live cat res T _).1 hl
    simp only [keptA, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨t, ht, hres, hd, x, hx, hk.1.1, hxd, hk.2, (row_split cat ex q r x).2 ⟨hk.1.2, hg⟩⟩

theorem deny_ex (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) :
    (∃ t ∈ T, denyP cat res ex q r t) ↔
      ∃ m ∈ (live {} cat res T).filter (keptD {} cat q), goConjF ex (recAtoms cat q m.2) r = true := by
  constructor
  · rintro ⟨t, ht, hres, hd, hmo, x, hx, he, hxd, hxm, hc⟩
    obtain ⟨hq, hg⟩ := (rowF_split cat ex q r x).1 hc
    exact ⟨(t.mode, x), List.mem_filter.2 ⟨(mem_live cat res T _).2 ⟨t, ht, hres, hd, hx, hxd, rfl⟩,
      by simp [keptD, he, hq, hmo, hxm]⟩, hg⟩
  · rintro ⟨⟨mo, x⟩, hm, hg⟩
    obtain ⟨hl, hk⟩ := List.mem_filter.1 hm
    obtain ⟨t, ht, hres, hd, hx, hxd, hmo⟩ := (mem_live cat res T _).1 hl
    simp only [keptD, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hk
    exact ⟨t, ht, hres, hd, hmo ▸ hk.1.2.1, x, hx, hk.1.1, hxd, hk.1.2.2, (rowF_split cat ex q r x).2 ⟨hk.2, hg⟩⟩

theorem outOf_go (cat : Cat) (ex : Ex) (q : Req) (As Ds : List (Mode × Row)) (r : Rec) :
    goOut ex (outOf {} cat q As Ds) r = true ↔
      (∃ m ∈ As, goConj ex (recAtoms cat q m.2) r = true) ∧ ¬ ∃ m ∈ Ds, goConjF ex (recAtoms cat q m.2) r = true := by
  unfold outOf
  by_cases h1 : As.isEmpty = true
  · rw [List.isEmpty_iff] at h1; subst h1; simp [goOut]
  · by_cases h2 : Ds.any (fun m => (recAtoms cat q m.2).isEmpty) = true
    · obtain ⟨m, hm, he⟩ := List.any_eq_true.1 h2
      rw [List.isEmpty_iff] at he
      simp only [h1, h2, ite_true, ite_false, goOut, Bool.false_eq_true, false_iff, not_and, not_not]
      exact fun _ => ⟨m, hm, by simp [goConjF, he]⟩
    · simp only [h1, h2, ite_false, Bool.false_eq_true, goOut, goDisj, goDisjF, Bool.and_eq_true, Bool.not_eq_true',
        List.any_map, List.any_eq_true, List.any_eq_false, Function.comp_def, not_exists, not_and]

/-- `compile` closes the resource exactly when the catalogue check fails. -/
theorem compile_none (cat : Cat) (T : List Table) (res : Res) (q : Req) :
    compile {} cat T res q = none ↔ valid {} cat T res = false := by
  unfold compile; cases valid {} cat T res <;> simp

/-- The work of `table_denotes`: the Go answer of the compiled Rule is the catalogue check and `admits`. -/
theorem ans_iff (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) :
    ans {} cat T res ex q r = true ↔ valid {} cat T res = true ∧ admits cat T res ex q r := by
  cases hv : valid {} cat T res
  · have : compile {} cat T res q = none := (compile_none cat T res q).2 hv
    simp [ans, this]
  · have hc : compile {} cat T res q = some (outOf {} cat q ((live {} cat res T).filter (keptA cat q))
        ((live {} cat res T).filter (keptD {} cat q))) := by simp [compile, hv]
    simp only [ans, hc, outOf_go, admits, allow_ex cat, deny_ex cat, true_and]

/-! ## Same answers, and the table-level lemmas -/

/-- Two sets of tables are the same policy for a resource: closed together, and the same answers. -/
def Same (cat : Cat) (res : Res) (T T' : List Table) : Prop :=
  ∀ q, (compile {} cat T res q = none ↔ compile {} cat T' res q = none) ∧
    ∀ ex r, ans {} cat T res ex q r = ans {} cat T' res ex q r

theorem same_of {cat : Cat} {res : Res} {T T' : List Table} (hv : valid {} cat T res = valid {} cat T' res)
    (ha : ∀ ex q r, admits cat T res ex q r ↔ admits cat T' res ex q r) : Same cat res T T' := by
  intro q
  refine ⟨by rw [compile_none, compile_none, hv], fun ex r => ?_⟩
  apply Bool.eq_iff_iff.2
  rw [ans_iff, ans_iff, hv, ha]

theorem ex_mid {P : Table → Prop} {T₁ T₂ : List Table} {t : Table} :
    (∃ u ∈ T₁ ++ t :: T₂, P u) ↔ (∃ u ∈ T₁, P u) ∨ P t ∨ ∃ u ∈ T₂, P u := by
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨u, (h | rfl | h), hp⟩
    · exact Or.inl ⟨u, h, hp⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨u, h, hp⟩)
  · rintro (⟨u, h, hp⟩ | hp | ⟨u, h, hp⟩)
    · exact ⟨u, Or.inl h, hp⟩
    · exact ⟨t, Or.inr (Or.inl rfl), hp⟩
    · exact ⟨u, Or.inr (Or.inr h), hp⟩

theorem ex_app {P : Table → Prop} {T₁ T₂ : List Table} :
    (∃ u ∈ T₁ ++ T₂, P u) ↔ (∃ u ∈ T₁, P u) ∨ ∃ u ∈ T₂, P u := by
  simp only [List.mem_append, or_and_right, exists_or]

theorem swap_same {cat : Cat} {res : Res} {T₁ T₂ : List Table} {t t' : Table}
    (hv : tOK {} cat res t = tOK {} cat res t')
    (ha : ∀ ex q r, allowP cat res ex q r t ↔ allowP cat res ex q r t')
    (hd : ∀ ex q r, denyP cat res ex q r t ↔ denyP cat res ex q r t') :
    Same cat res (T₁ ++ t :: T₂) (T₁ ++ t' :: T₂) := by
  apply same_of
  · simp [valid, List.all_append, hv]
  · intro ex q r; simp only [admits, ex_mid, ha, hd]

theorem drop_same {cat : Cat} {res : Res} {T₁ T₂ : List Table} {t : Table} (hv : tOK {} cat res t = true)
    (ha : ∀ ex q r, ¬ allowP cat res ex q r t) (hd : ∀ ex q r, ¬ denyP cat res ex q r t) :
    Same cat res (T₁ ++ t :: T₂) (T₁ ++ T₂) := by
  apply same_of
  · simp [valid, List.all_append, hv]
  · intro ex q r; simp only [admits, ex_mid, ex_app]; simp [ha, hd]

/-! ## The laws -/

/-- Rule: "a record is admitted exactly when some allow row and no deny row match, under any row order". -/
theorem table_denotes (cat : Cat) (T : List Table) (res : Res) (q : Req) :
    (compile {} cat T res q = none ↔ valid {} cat T res = false) ∧
    (∀ o, compile {} cat T res q = some o → ∀ ex r, goOut ex o r = true ↔ admits cat T res ex q r) ∧
    (∀ T', T.Perm T' → Same cat res T T') ∧
    (∀ T₁ T₂ t rs, T = T₁ ++ t :: T₂ → t.rows.Perm rs → Same cat res T (T₁ ++ { t with rows := rs } :: T₂)) := by
  refine ⟨compile_none cat T res q, fun o ho ex r => ?_, fun T' hp => ?_, fun T₁ T₂ t rs hT hp => ?_⟩
  · have hv : valid {} cat T res = true := by
      cases h : valid {} cat T res
      · rw [← compile_none cat T res q] at h; rw [h] at ho; cases ho
      · rfl
    have := ans_iff cat T res ex q r
    simp only [ans, ho, hv, true_and] at this
    exact this
  · apply same_of
    · simp only [valid]; congr 1
      exact Bool.eq_iff_iff.2 (by rw [List.all_eq_true, List.all_eq_true]; exact forall_congr' fun t => by rw [hp.mem_iff])
    · intro ex q r; simp only [admits, hp.mem_iff]
  · subst hT
    apply swap_same
    · simp only [tOK]; congr 1
      exact Bool.eq_iff_iff.2 (by rw [List.all_eq_true, List.all_eq_true]; exact forall_congr' fun t => by rw [hp.mem_iff])
    · intro ex q r; simp only [allowP, hp.mem_iff]
    · intro ex q r; simp only [denyP, hp.mem_iff]

/-- Rule: "an allow row never removes access from anyone". -/
theorem allow_monotone (cat : Cat) (res : Res) (T₁ T₂ : List Table) (t : Table) (x : Row)
    (he : x.eff = .allow) (hx : rowOK {} cat x = true) (q : Req) :
    (compile {} cat (T₁ ++ { t with rows := x :: t.rows } :: T₂) res q = none ↔
      compile {} cat (T₁ ++ t :: T₂) res q = none) ∧
    ∀ ex r, ans {} cat (T₁ ++ t :: T₂) res ex q r = true →
      ans {} cat (T₁ ++ { t with rows := x :: t.rows } :: T₂) res ex q r = true := by
  have hv : valid {} cat (T₁ ++ { t with rows := x :: t.rows } :: T₂) res = valid {} cat (T₁ ++ t :: T₂) res := by
    simp [valid, tOK, List.all_append, hx]
  refine ⟨by rw [compile_none, compile_none, hv], fun ex r h => ?_⟩
  rw [ans_iff] at h ⊢
  obtain ⟨h0, ha, hd⟩ := h
  refine ⟨hv ▸ h0, ?_, ?_⟩
  · rw [ex_mid] at ha ⊢
    rcases ha with ha | ⟨h1, h2, y, hy, hy'⟩ | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ⟨h1, h2, y, List.mem_cons_of_mem _ hy, hy'⟩)
    · exact Or.inr (Or.inr ha)
  · rw [ex_mid] at hd ⊢
    rintro (h | ⟨h1, h2, h3, y, hy, hy'⟩ | h)
    · exact hd (Or.inl h)
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [he] at hy'; exact Eff.noConfusion hy'.1
      · exact hd (Or.inr (Or.inl ⟨h1, h2, h3, y, hy, hy'⟩))
    · exact hd (Or.inr (Or.inr h))

/-- Rule: "a deny row never adds access". -/
theorem deny_antitone (cat : Cat) (res : Res) (T₁ T₂ : List Table) (t : Table) (x : Row)
    (he : x.eff = .deny) (q : Req) (ex : Ex) (r : Rec) :
    ans {} cat (T₁ ++ { t with rows := x :: t.rows } :: T₂) res ex q r = true →
      ans {} cat (T₁ ++ t :: T₂) res ex q r = true := by
  intro h
  rw [ans_iff] at h ⊢
  obtain ⟨h0, ha, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have h0' := h0
    simp only [valid, List.all_append, List.all_cons, Bool.and_eq_true] at h0' ⊢
    obtain ⟨hr, h1, h2, h3⟩ := h0'
    refine ⟨hr, h1, ?_, h3⟩
    simp only [tOK, List.all_cons, Bool.or_eq_true, Bool.and_eq_true] at h2 ⊢
    rcases h2 with h2 | ⟨-, h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
  · rw [ex_mid] at ha ⊢
    rcases ha with ha | ⟨h1, h2, y, hy, hy'⟩ | ha
    · exact Or.inl ha
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [he] at hy'; exact Eff.noConfusion hy'.1
      · exact Or.inr (Or.inl ⟨h1, h2, y, hy, hy'⟩)
    · exact Or.inr (Or.inr ha)
  · rw [ex_mid] at hd ⊢
    rintro (h | ⟨h1, h2, h3, y, hy, hy'⟩ | h)
    · exact hd (Or.inl h)
    · exact hd (Or.inr (Or.inl ⟨h1, h2, h3, y, List.mem_cons_of_mem _ hy, hy'⟩))
    · exact hd (Or.inr (Or.inr h))

/-- Rule: "a disabled row or table gives the same answers as the tables without it". -/
theorem disabled_inert (cat : Cat) (res : Res) (T₁ T₂ : List Table) (t : Table) (x : Row) :
    (t.disabled = true → tOK {} cat res t = true → Same cat res (T₁ ++ t :: T₂) (T₁ ++ T₂)) ∧
    (x.disabled = true → rowOK {} cat x = true →
      Same cat res (T₁ ++ { t with rows := x :: t.rows } :: T₂) (T₁ ++ t :: T₂)) := by
  refine ⟨fun hd hv => drop_same hv (fun ex q r h => ?_) (fun ex q r h => ?_), fun hd hx => swap_same ?_ ?_ ?_⟩
  · rw [h.2.1] at hd; cases hd
  · rw [h.2.1] at hd; cases hd
  · simp [tOK, hx]
  · intro ex q r; simp [allowP, hd]
  · intro ex q r; simp [denyP, hd]

/-- Rule: "an audit-mode deny row (or table) never decides". -/
theorem audit_mode_never_decides (cat : Cat) (res : Res) (T₁ T₂ : List Table) (t : Table) (x : Row) :
    (x.eff = .deny → x.mode = .audit → rowOK {} cat x = true →
      Same cat res (T₁ ++ { t with rows := x :: t.rows } :: T₂) (T₁ ++ t :: T₂)) ∧
    ((∀ y ∈ t.rows, rowOK {} cat y = true) →
      Same cat res (T₁ ++ { t with mode := .audit } :: T₂)
        (T₁ ++ { t with rows := t.rows.filter fun y => decide (y.eff = .allow) } :: T₂)) := by
  refine ⟨fun he hm hx => swap_same ?_ ?_ ?_, fun hall => swap_same ?_ ?_ ?_⟩
  · simp [tOK, hx]
  · intro ex q r; simp [allowP, he]
  · intro ex q r; simp [denyP, hm]
  · have : ∀ y ∈ t.rows.filter (fun y => decide (y.eff = .allow)), rowOK {} cat y = true :=
      fun y hy => hall y (List.mem_filter.1 hy).1
    simp only [tOK, List.all_eq_true.2 hall, List.all_eq_true.2 this, Bool.or_true]
  · intro ex q r; simp only [allowP, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, y, hy, he, h⟩; exact ⟨h1, h2, y, ⟨hy, he⟩, he, h⟩
    · rintro ⟨h1, h2, y, ⟨hy, -⟩, he, h⟩; exact ⟨h1, h2, y, hy, he, h⟩
  · intro ex q r; simp only [denyP, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨-, -, h, -⟩; cases h
    · rintro ⟨-, -, -, y, ⟨-, he⟩, he', -⟩; rw [he] at he'; cases he'

/-- Rule: "a name the running catalogue lacks, or an `exists` on a deny row, closes the resource". -/
theorem unknown_name_denies (cat : Cat) (T : List Table) (res : Res) (q : Req)
    (h : cat.res res = false ∨ ∃ t ∈ T, t.res = res ∧ ∃ x ∈ t.rows, ∃ p ∈ x.cells,
      cat.ok p.1 p.2 = false ∨ (x.eff = .deny ∧ p.1.src = .ex)) :
    compile {} cat T res q = none ∧ ∀ ex r, ans {} cat T res ex q r = false := by
  have hv : valid {} cat T res = false := by
    rcases h with h | ⟨t, ht, hr, x, hx, p, hp, hb⟩
    · simp [valid, h]
    · cases hv : valid {} cat T res
      · rfl
      · exfalso
        have h1 := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hv).2 t ht
        simp only [tOK, hr, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
        have h1x := h1 x hx
        simp only [rowOK, Bool.and_eq_true] at h1x
        have h2 := List.all_eq_true.1 h1x.1.2 p hp
        simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases hb with hb | ⟨he, hs⟩
        · rw [hb] at h2; exact Bool.false_ne_true h2.1.1
        · rcases h2.1.2 with (h2 | h2) | h2
          · exact Bool.false_ne_true h2
          · rw [he] at h2; cases h2
          · exact h2 hs
  have hc := (compile_none cat T res q).2 hv
  exact ⟨hc, fun ex r => by simp [ans, hc]⟩

def At.isCell : At → Bool
  | .cell .. => true
  | .ex _ => false

theorem conj_congr (ex₁ ex₂ : Ex) (r : Rec) :
    ∀ k : List At, (∀ a ∈ k, a.isCell = true) → goConjF ex₁ k r = goConjF ex₂ k r ∧ sqlConj ex₁ k r = sqlConj ex₂ k r
  | [], _ => by simp [goConjF, sqlConj]
  | a :: k, h => by
    obtain ⟨h1, h2⟩ := conj_congr ex₁ ex₂ r k (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (List.mem_cons_self ..)
    simp only [goConjF, sqlConj, List.all_cons, List.foldr_cons] at h1 h2 ⊢
    cases a with
    | cell me f c =>
      constructor
      · rw [h1]; rfl
      · rw [h2]; rfl
    | ex _ => simp [At.isCell] at ha

/-- Rule: "a deny row reads no data: the deny part of the compiled Rule answers the same under any `exists` store". -/
theorem deny_reads_no_data (cat : Cat) (T : List Table) (res : Res) (q : Req) (A D : List (List At))
    (h : compile {} cat T res q = some (.unless A D)) (ex₁ ex₂ : Ex) (r : Rec) :
    goDisjF ex₁ D r = goDisjF ex₂ D r ∧ sqlDisj ex₁ D r = sqlDisj ex₂ D r := by
  have hv : valid {} cat T res = true := by
    cases hv : valid {} cat T res
    · rw [(compile_none cat T res q).2 hv] at h; cases h
    · rfl
  have hcells : ∀ k ∈ D, ∀ a ∈ k, a.isCell = true := by
    simp only [compile, hv, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Option.some.injEq,
      outOf] at h
    split_ifs at h with h1 h2
    cases h
    intro k hk a ha
    obtain ⟨⟨mo, x⟩, hm, rfl⟩ := List.mem_map.1 hk
    obtain ⟨hl, hkd⟩ := List.mem_filter.1 hm
    obtain ⟨t, ht, hres, -, hx, -, -⟩ := (mem_live cat res T _).1 hl
    have hdeny : x.eff = .deny := by simp only [keptD, Bool.and_eq_true, decide_eq_true_eq] at hkd; exact hkd.1.1
    have h1 := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hv).2 t ht
    simp only [tOK, hres, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 ha
    have h1x := h1 x hx
    simp only [rowOK, Bool.and_eq_true] at h1x
    have h2 := List.all_eq_true.1 h1x.1.2 p hp
    simp only [cellOK, hdeny, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
    have hs : p.1.src ≠ .ex := by
      rcases h2.1.2 with (h | h) | h
      · cases h
      · cases h
      · exact h
    revert ha
    unfold atomsOf
    cases hsrc : p.1.src
    · simp
    · split_ifs <;> simp_all [At.isCell]
    · exact absurd hsrc hs
  clear h
  constructor
  · simp only [goDisjF]
    induction D with
    | nil => rfl
    | cons k D ih =>
      simp only [List.any_cons]
      rw [(conj_congr ex₁ ex₂ r k (hcells k (List.mem_cons_self ..))).1,
        ih (fun k hk => hcells k (List.mem_cons_of_mem _ hk))]
  · simp only [sqlDisj]
    induction D with
    | nil => rfl
    | cons k D ih =>
      simp only [List.foldr_cons]
      rw [(conj_congr ex₁ ex₂ r k (hcells k (List.mem_cons_self ..))).2,
        ih (fun k hk => hcells k (List.mem_cons_of_mem _ hk))]

/-! ## sugar_exact -/

/-- Rule: "`ne`/`not_in` are refused on a column with no closed domain in the running catalogue; on a closed one, their
expansion over that domain holds exactly when the field is not NULL and differs from `v` (is outside `vs`)". `hx` is
the running release's guarantee that the field holds only values of its domain (an enum column's constraint): the
domain is read at compile time, so a value a later release adds is in it (control `snapshot_complement_opens_deny`). -/
theorem sugar_exact (me : Option V) (d : List V) (x : Option V) (hx : ∀ y, x = some y → y ∈ d)
    (c : Cfg) (cat : Cat) (e : Eff) (col : Col) :
    (cat.dom col = none → ∀ v vs, cellOK c cat e (col, .ne v) = false ∧ cellOK c cat e (col, .notIn vs) = false) ∧
    (∀ v, holds me (expand (some d) (.ne v)) x = true ↔ x ≠ none ∧ x ≠ some v) ∧
    (∀ vs, holds me (expand (some d) (.notIn vs)) x = true ↔ ∃ y, x = some y ∧ y ∉ vs) := by
  refine ⟨fun h v vs => by simp [cellOK, sugarOK, h], fun v => ?_, fun vs => ?_⟩
  · cases x with
    | none => simp [expand, holds]
    | some y => simp [expand, holds, List.mem_filter, hx y rfl]
  · cases x with
    | none => simp [expand, holds]
    | some y => simp [expand, holds, List.mem_filter, hx y rfl]

/-! ## NULL request fields, and the closed answer as a Policy rule -/

/-- The predicate L94 reports as a LOCK-OUT risk (not a hole): a deny row that can fire on a NULL, with a non-`-` cell
on a field that can be NULL (`nullable`: a nullable record field, `$actor.*`, `$request.kind`), testing `$actor.id`,
or the writers cell (empty writers, empty requester ids). -/
def nullableDeny (nullable : Col → Bool) (x : Row) : Bool :=
  decide (x.eff = .deny) && x.cells.any fun p =>
    decide (p.2 ≠ .any) && (nullable p.1 || decide (p.2 = .eq .me) || decide (p.2 = .includesActor))

/-- An accepted cell (not the writers cell) FIRES on a NULL value. -/
theorem null_cell_fires (d : Option (List V)) (me : Option V) (c : Cell) (hc : cellNonempty d c = true)
    (hw : c ≠ .includesActor) : fires3 me (expand d c) none = true := by
  cases c with
  | eq t => cases h : tval me t <;> simp [fires3, h3, expand, h]
  | isIn vs =>
    have : vs ≠ [] := by
      intro h; subst h; simp [cellNonempty, nonempty, nf, nfC, expand] at hc
    simp [fires3, h3, expand, this]
  | ne v =>
    simp only [cellNonempty, nonempty, nf, nfC, expand, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hc
    obtain ⟨y, hy⟩ := hc
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    simp [fires3, h3, expand]; exact ⟨y, hy.1, hy.2⟩
  | notIn vs =>
    simp only [cellNonempty, nonempty, nf, nfC, expand, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hc
    obtain ⟨y, hy⟩ := hc
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    simp [fires3, h3, expand]; exact ⟨y, hy.1, hy.2⟩
  | includesActor => exact absurd rfl hw
  | _ => simp [fires3, h3, expand]

/-- Rule: "a deny cell that cannot be evaluated FIRES (Calvin, 2026-12-02): a NULL record field, a NULL request field
(an anonymous actor, a NULL `$actor.*`, a NULL kind), `$actor.id` with no actor, and the writers cell with no recorded
writers or no requester ids; and `nullableDeny` flags such a row for L94". -/
theorem null_fires_deny (cat : Cat) (ex : Ex) (q : Req) (r : Rec) (p : Col × Cell)
    (hc : cellNonempty (cat.dom p.1) p.2 = true) :
    (p.1.src = .own → p.2 ≠ .includesActor → r p.1.f = none → colFires cat ex q r p = true) ∧
    (p.1.src = .req → p.2 ≠ .includesActor → q.f p.1.f = none → colFires cat ex q r p = true) ∧
    (p.1.src = .own → p.2 = .eq .me → q.me = none → colFires cat ex q r p = true) ∧
    (p.1.src = .req → p.2 = .includesActor → (q.ids = [] ∨ q.writers = []) → colFires cat ex q r p = true) ∧
    (∀ (nullable : Col → Bool) (x : Row), x.eff = .deny → p ∈ x.cells → p.2 ≠ .any →
      (nullable p.1 = true ∨ p.2 = .eq .me ∨ p.2 = .includesActor) → nullableDeny nullable x = true) := by
  refine ⟨fun hs hw hr => ?_, fun hs hw hq => ?_, fun hs hm hq => ?_, fun hs hw he => ?_,
    fun nullable x hd hp ha hn => ?_⟩
  · simp only [colFires, hs, hr]; exact null_cell_fires _ _ _ hc hw
  · simp only [colFires, hs, reqFires, hw, ↓reduceIte, hq]; exact null_cell_fires _ _ _ hc hw
  · simp [colFires, hs, hm, expand, fires3, h3, tval, hq]
  · rcases he with he | he <;> simp [colFires, reqFires, hs, hw, he]
  · simp only [nullableDeny, hd, decide_true, Bool.true_and, List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    rcases hn with h | h | h <;> simp [ha, h]

/-- The answer as Policy's: `unless A D` is a scope (Policy's laws are parametric in the scope); `deny` and the
CLOSED resource (`none`) are `.deny`, the answer Policy's `pol = none` gives too (`Policy.deny_by_default`). -/
def toAnswer (j : List (List At) → List (List At) → Z0Laws.Policy.Scope) : Option Out → Z0Laws.Policy.Answer
  | some (.unless A D) => .scope (j A D)
  | _ => .deny

def toPolicy (j : List (List At) → List (List At) → Z0Laws.Policy.Scope)
    (f : Z0Laws.Policy.Actor → Z0Laws.Policy.Op → Option Z0Laws.Reference.Rec → Option Z0Laws.Reference.Rec →
      Option Out) : Z0Laws.Policy.Policy :=
  some fun a op o n => toAnswer j (f a op o n)

/-- Rule: "a closed resource denies; only an `unless` is a scope; the tables always give a rule". -/
theorem closed_is_deny (j : List (List At) → List (List At) → Z0Laws.Policy.Scope) :
    toAnswer j none = .deny ∧ (∀ o p, toAnswer j o = .scope p → ∃ A D, o = some (.unless A D)) ∧
    ∀ f, toPolicy j f ≠ none := by
  refine ⟨rfl, fun o p h => ?_, fun f => by simp [toPolicy]⟩
  rcases o with _ | _ | ⟨A, D⟩
  · simp [toAnswer] at h
  · simp [toAnswer] at h
  · exact ⟨A, D, rfl⟩

/-! ## The Order policy of examples/flow (synthesis section 11): non-vacuity -/

def sGet : V := .str 1
def sList : V := .str 2
def sCreate : V := .str 3
def sShip : V := .str 4
def sCancel : V := .str 5
def sPay : V := .str 6
def sReopen : V := .str 7
def sPatch : V := .str 8
def mona : V := .str 20
def clara : V := .str 21
def ada : V := .str 22
def bot : V := .str 23

def cAct : Col := ⟨.req, 0⟩
def cAnon : Col := ⟨.req, 1⟩
def cWho : Col := ⟨.req, 2⟩
/-- `order.created_by`; `amount` is field 4, `receipt` 5, the stamp `updated_at` 6. -/
def cBy : Col := ⟨.own, 3⟩

def rStaff : Row := { cells := [(cAct, .isIn [sCreate, sShip, sCancel]), (cWho, .isIn [clara, mona])], eff := .allow }
def rPay : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .eq (.lit mona))], eff := .allow }
def rReceipt : Row :=
  { cells := [(cAct, .eq (.lit sPatch)), (cWho, .eq (.lit bot))], eff := .allow, fields := some [5] }
def orderAccess : Table := { res := 1, rows := [
  { cells := [(cAct, .eq (.lit sGet)), (cAnon, .eq (.lit (.int 1)))], eff := .allow },
  { cells := [(cAct, .isIn [sGet, sList]), (cAnon, .eq (.lit (.int 0)))], eff := .allow },
  rStaff, rPay,
  { cells := [(cAct, .eq (.lit sReopen)), (cWho, .eq (.lit ada))], eff := .allow },
  rReceipt] }
def rOwn : Row := { cells := [(cAct, .eq (.lit sPay)), (cBy, .eq .me)], eff := .deny }
def fourEyes : Table := { res := 1, rows := [rOwn] }
def orderT : List Table := [orderAccess, fourEyes]

def catAll : Cat := ⟨fun _ => true, fun _ _ => true, fun _ => none, [sGet, sList, sCreate]⟩
def noEx : Ex := fun _ _ => false

def rq (act who : V) (chg : List Fld := []) : Req :=
  { f := fun i => if i = 0 then some act else if i = 1 then some (.int 0) else if i = 2 then some who else none,
    chg := chg }
def ord (by_ : Option V) : Rec := fun i => if i = 3 then by_ else if i = 4 then some (.int 100) else none

/-- Non-vacuity of `table_denotes`: Mona pays Clara's order, not her own, nor one with no creator (the NULL rule; flow.go
lets that one through and changes with 9.31);
Clara pays nothing; the compiled answer is an `unless` with one deny conjunction. -/
theorem ex_order :
    ans {} catAll orderT 1 noEx (rq sPay mona) (ord (some clara)) = true ∧
    ans {} catAll orderT 1 noEx (rq sPay mona) (ord (some mona)) = false ∧
    ans {} catAll orderT 1 noEx (rq sPay mona) (ord none) = false ∧
    ans {} catAll orderT 1 noEx (rq sPay clara) (ord (some mona)) = false ∧
    compile {} catAll orderT 1 (rq sPay mona) = some (.unless [[]] [[.cell (some mona) 3 (.eq .me)]]) := by
  decide

/-- Non-vacuity of `allow_monotone`: "admins may pay" lets Ada pay Clara's order, and four-eyes still wins. -/
def rAdaPays : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .eq (.lit ada))], eff := .allow }
def orderAda : Table := { orderAccess with rows := rAdaPays :: orderAccess.rows }

theorem ex_admin_row :
    ans {} catAll ([] ++ orderAccess :: [fourEyes]) 1 noEx (rq sPay ada) (ord (some clara)) = false ∧
    ans {} catAll ([] ++ orderAda :: [fourEyes]) 1 noEx (rq sPay ada) (ord (some clara)) = true ∧
    ans {} catAll ([] ++ orderAda :: [fourEyes]) 1 noEx (rq sPay ada) (ord (some ada)) = false := by
  decide

/-- Non-vacuity of `deny_antitone`: adding the four-eyes row to an empty guardrail table takes Mona's own order away. -/
theorem ex_four_eyes_added :
    ans {} catAll ([orderAccess] ++ { fourEyes with rows := [] } :: []) 1 noEx (rq sPay mona) (ord (some mona)) = true ∧
    ans {} catAll ([orderAccess] ++ { fourEyes with rows := rOwn :: [] } :: []) 1 noEx (rq sPay mona)
      (ord (some mona)) = false := by
  decide

/-- Non-vacuity of `disabled_inert` and `audit_mode_never_decides`: the four-eyes row disabled, or in audit mode,
lets Mona pay her own order, as the tables without it. -/
theorem ex_disabled_audit :
    ans {} catAll [orderAccess, { fourEyes with rows := [{ rOwn with disabled := true }] }] 1 noEx (rq sPay mona)
      (ord (some mona)) = true ∧
    ans {} catAll [orderAccess, { fourEyes with disabled := true }] 1 noEx (rq sPay mona) (ord (some mona)) = true ∧
    ans {} catAll [orderAccess, { fourEyes with rows := [{ rOwn with mode := .audit }] }] 1 noEx (rq sPay mona)
      (ord (some mona)) = true ∧
    ans {} catAll [orderAccess, { fourEyes with mode := .audit }] 1 noEx (rq sPay mona) (ord (some mona)) = true ∧
    ans {} catAll [orderAccess] 1 noEx (rq sPay mona) (ord (some mona)) = true := by
  decide

/-- A catalogue where `created_by` was removed in a release. -/
def catNoBy : Cat := ⟨fun _ => true, fun col _ => decide (col.f ≠ 3), fun _ => none, [sGet, sList, sCreate]⟩

/-- Non-vacuity of `unknown_name_denies`: the Order tables under that catalogue close `order`. -/
theorem ex_unknown : compile {} catNoBy orderT 1 (rq sPay mona) = none := by decide

/-- Non-vacuity of `unless_faithful`: on Mona's pay, SQL keeps Clara's and the creator-less order, drops hers. -/
theorem ex_unless :
    [ord (some clara), ord (some mona), ord none].map
      (fun r => sqlUnless noEx [[]] [[.cell (some mona) 3 (.eq .me)]] r) = [some true, some false, some false] ∧
    goDisjF noEx [[.cell (some mona) 3 (.eq .me)]] (ord none) = true := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Non-vacuity of `sugar_exact`: `ne pay` over the closed action domain holds on `get`, not on `pay`, not on NULL. -/
theorem ex_sugar :
    expand (some [sGet, sList, sPay]) (.ne sPay) = .isIn [sGet, sList] ∧
    holds none (.isIn [sGet, sList]) (some sGet) = true ∧ holds none (.isIn [sGet, sList]) (some sPay) = false ∧
    holds none (.isIn [sGet, sList]) none = false := by
  decide

/-- Non-vacuity of `cells_exact`: `> 5` and `< 7` overlap (at 6), `> 5` and `< 6` do not; `between 1 3` is inside
`<= 3`, `<= 3` is not inside `< 3`. -/
theorem ex_cells :
    overlap (nf none (.cmp .gt (.int 5))) (nf none (.cmp .lt (.int 7))) = true ∧
    overlap (nf none (.cmp .gt (.int 5))) (nf none (.cmp .lt (.int 6))) = false ∧
    incl (nf none (.btw (.int 1) (.int 3))) (nf none (.cmp .le (.int 3))) = true ∧
    incl (nf none (.cmp .le (.int 3))) (nf none (.cmp .lt (.int 3))) = false := by
  decide

/-! ## Controls -/

/-- Control (no match denies): "a compiler that reads no allow row kept as everything lets Mona pay her own order
under the four-eyes table alone; the tables let nothing in". -/
theorem no_match_allows :
    ans { noMatchAllows := true } catAll [fourEyes] 1 noEx (rq sPay mona) (ord (some clara)) = true ∧
    ans {} catAll [fourEyes] 1 noEx (rq sPay mona) (ord (some clara)) = false ∧
    ¬ admits catAll [fourEyes] 1 noEx (rq sPay mona) (ord (some clara)) := by
  refine ⟨by decide, by decide, fun ⟨⟨t, ht, h⟩, _⟩ => ?_⟩
  simp only [List.mem_singleton] at ht; subst ht
  obtain ⟨-, -, x, hx, he, -⟩ := h
  simp only [fourEyes, List.mem_singleton] at hx; subst hx; cases he

/-- DMN's FIRST hit policy: the effect of the first row that matches. -/
def firstHit (ex : Ex) (q : Req) (r : Rec) (rows : List Row) : Option Eff :=
  (rows.find? fun x => x.cells.all (colHolds catAll ex q r)).map Row.eff

/-- Control (rows are a set): "FIRST answers allow then deny for Mona paying her own order as the rows swap; the
compiled tables deny in both orders". -/
theorem first_hit_depends_on_order :
    firstHit noEx (rq sPay mona) (ord (some mona)) [rPay, rOwn] = some .allow ∧
    firstHit noEx (rq sPay mona) (ord (some mona)) [rOwn, rPay] = some .deny ∧
    ans {} catAll [{ res := 1, rows := [rPay, rOwn] }] 1 noEx (rq sPay mona) (ord (some mona)) = false ∧
    ans {} catAll [{ res := 1, rows := [rOwn, rPay] }] 1 noEx (rq sPay mona) (ord (some mona)) = false := by
  decide

/-- `(A) AND NOT (D)`, Kleene NOT. -/
def sqlAndNot (ex : Ex) (A D : List (List At)) (r : Rec) : Option Bool :=
  kand (sqlDisj ex A r) ((sqlDisj ex D r).map (!·))

/-- Under the NULL rule `(A) AND NOT (D)` is the same filter as `(A) AND ((D) IS FALSE)` (Kleene NOT of UNKNOWN is
UNKNOWN, which a `WHERE` drops): either text compiles z0's filter. Not a control: under round table 33's
`IS NOT TRUE` it was one. -/
theorem and_not_same (ex : Ex) (A D : List (List At)) (r : Rec) :
    sqlAndNot ex A D r = some true ↔ sqlUnless ex A D r = some true := by
  unfold sqlAndNot sqlUnless
  generalize sqlDisj ex A r = a
  generalize sqlDisj ex D r = d
  rcases a with _ | _ | _ <;> rcases d with _ | _ | _ <;> simp [kand]

def sAdmin : V := .str 30
def sStaff : V := .str 31
def sContractor : V := .str 32
/-- `$actor.role`. -/
def cRole : Col := ⟨.req, 9⟩
/-- This release's catalogue: the role is an enum `[admin, staff, contractor]` (`contractor` added by the release). -/
def catRoles : Cat := ⟨fun _ => true, fun _ _ => true, fun col => if col.f = 9 then some [sAdmin, sStaff, sContractor] else none,
  [sGet, sList, sCreate]⟩
def rqRole (role : Option V) : Req :=
  { f := fun i => if i = 0 then some sPay else if i = 2 then some mona else if i = 9 then role else none }
/-- "Only admins pay", stored as written. -/
def rNotAdmin : Row := { cells := [(cAct, .eq (.lit sPay)), (cRole, .notIn [sAdmin])], eff := .deny }
/-- The same row stored as the complement taken at save over the old domain `[admin, staff]`. -/
def rSnapshot : Row := { cells := [(cAct, .eq (.lit sPay)), (cRole, .isIn [sStaff])], eff := .deny }
def tSugar : List Table := [{ res := 1, rows := [rPay] }, { res := 1, rows := [rNotAdmin] }]
def tSnap : List Table := [{ res := 1, rows := [rPay] }, { res := 1, rows := [rSnapshot] }]

/-- Control (the domain is read at compile time): "a deny row whose complement was taken at save lets the new
`contractor` pay; the sugar expanded over the running catalogue stops it, and staff, and lets the admin through". The
NULL role is denied (`null_fires_deny`). -/
theorem snapshot_complement_opens_deny :
    ans {} catRoles tSnap 1 noEx (rqRole (some sContractor)) (ord (some clara)) = true ∧
    ans {} catRoles tSugar 1 noEx (rqRole (some sContractor)) (ord (some clara)) = false ∧
    ans {} catRoles tSugar 1 noEx (rqRole (some sStaff)) (ord (some clara)) = false ∧
    ans {} catRoles tSugar 1 noEx (rqRole (some sAdmin)) (ord (some clara)) = true ∧
    ans {} catRoles tSugar 1 noEx (rqRole none) (ord (some clara)) = false := by
  decide

/-- Round table 33's `(A) AND (D) IS NOT TRUE`. -/
def sqlUnlessOld (ex : Ex) (A D : List (List At)) (r : Rec) : Option Bool :=
  kand (sqlDisj ex A r) (some (decide (sqlDisj ex D r ≠ some true)))

/-- Control (a NULL deny field denies): "`(A) AND (D) IS NOT TRUE` lets Mona pay the order with no creator; `IS FALSE`
denies it, as Go does". -/
theorem is_not_true_escapes :
    sqlUnlessOld noEx [[]] [[.cell (some mona) 3 (.eq .me)]] (ord none) = some true ∧
    sqlUnless noEx [[]] [[.cell (some mona) 3 (.eq .me)]] (ord none) = some false ∧
    ans {} catAll orderT 1 noEx (rq sPay mona) (ord none) = false := by
  decide

/-- Control (closed domains only): "a complement over a snapshot of an open text field refuses a value `ne` means to
let in; z0 refuses `ne` on a column with no closed domain, closing the resource". `ne` compiled as `<>` disagreeing
with Go on NULL is Compile's `not_breaks_faithful`. -/
theorem ne_on_open_domain :
    holds none (.isIn [clara]) (some ada) = false ∧ (some ada ≠ none ∧ some ada ≠ some mona) ∧
    compile {} catAll [{ res := 1, rows := [rPay] }, { res := 1, rows := [{ cells := [(cWho, .ne mona)], eff := .deny }] }]
      1 (rqRole none) = none := by
  decide

/-- An anonymous request (no actor) and an allow row that lets anyone pay. -/
def rqAnon : Req := { f := fun i => if i = 0 then some sPay else none }
def rPayAny : Row := { cells := [(cAct, .eq (.lit sPay))], eff := .allow }

/-- Non-vacuity of `null_fires_deny`: an anonymous pay (no actor) fires four-eyes and is denied, as Mona's own pay is;
L94's predicate flags the four-eyes row. -/
theorem ex_anon_pay :
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyes] 1 noEx rqAnon (ord (some mona)) = false ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyes] 1 noEx (rq sPay mona) (ord (some mona)) = false ∧
    nullableDeny (fun _ => false) rOwn = true := by
  decide

/-- `mode: audit` on an allow row is refused (it would grant: audit only silences deny rows). -/
theorem audit_allow_refused (c : Cfg) (cat : Cat) (x : Row) (he : x.eff = .allow) (hm : x.mode = .audit) :
    rowOK c cat x = false := by
  simp [rowOK, he, hm]

/-- A table's `mode: audit` leaves its allow rows enforcing: an audit table holding the pay row still lets Mona pay. -/
theorem ex_audit_table_allows :
    ans {} catAll [{ res := 1, rows := [rPay], mode := .audit }] 1 noEx (rq sPay mona) (ord (some clara)) = true := by
  decide

/-- A normal form that reads `lt` as `lte` and `gt` as `gte`. -/
def bndLoose : Op → ℤ → Option ℤ × Option ℤ
  | .lt, z => (none, some z)
  | .le, z => (none, some z)
  | .gt, z => (some z, none)
  | .ge, z => (some z, none)

/-- Control (open and closed ends): "with `lt` read as `lte`, `<= 3` is said inside `< 3`; 3 satisfies the first
and not the second". -/
theorem range_inclusion_ignores_ends :
    incl (nfC bndLoose none (.cmp .le (.int 3))) (nfC bndLoose none (.cmp .lt (.int 3))) = true ∧
    holds none (.cmp .le (.int 3)) (some (.int 3)) = true ∧ holds none (.cmp .lt (.int 3)) (some (.int 3)) = false := by
  decide

/-- Payroll: Mona pays any order; a deny row "unless the order's approver group still holds a member" read through
`exists` query 7. -/
def cGroup : Col := ⟨Src.ex, 7⟩
def rGroup : Row := { cells := [(cGroup, .eq (.lit (.int 1)))], eff := .deny }
def exDenyT : List Table :=
  [{ res := 1, rows := [rPay] }, { res := 1, rows := [rGroup] }]
def exFull : Ex := fun _ _ => true
def exCut : Ex := fun _ _ => false

/-- Control (deny rows read no data): "a compiler that accepts `exists` on a deny row denies on the full read and
allows on a cut one" (as Grants' `deny_rows_open_when_cut`); z0's compiler closes the resource. -/
theorem deny_with_exists_cut :
    ans { denyEx := true } catAll exDenyT 1 exFull (rq sPay mona) (ord none) = false ∧
    ans { denyEx := true } catAll exDenyT 1 exCut (rq sPay mona) (ord none) = true ∧
    compile {} catAll exDenyT 1 (rq sPay mona) = none := by
  decide

/-- Control: "a compiler that ignores `disabled` lets a disabled four-eyes row decide". -/
theorem disabled_still_counts :
    ans { honorDisabled := false } catAll [orderAccess, { fourEyes with rows := [{ rOwn with disabled := true }] }] 1
      noEx (rq sPay mona) (ord (some mona)) = false ∧
    ans {} catAll [orderAccess] 1 noEx (rq sPay mona) (ord (some mona)) = true := by
  decide

/-- Control: "a compiler that ignores `mode: audit` lets an audit-mode deny row decide". -/
theorem audit_deny_enforced :
    ans { honorAudit := false } catAll [orderAccess, { fourEyes with rows := [{ rOwn with mode := .audit }] }] 1
      noEx (rq sPay mona) (ord (some mona)) = false ∧
    ans {} catAll [orderAccess] 1 noEx (rq sPay mona) (ord (some mona)) = true := by
  decide

/-- Control (fail closed): "a compiler that drops the row naming the removed `created_by` drops four-eyes and lets
Mona pay her own order"; z0's closes `order`. -/
theorem drop_broken_deny_opens :
    ans { checkValid := false, dropInvalid := true } catNoBy orderT 1 noEx (rq sPay mona) (ord (some mona)) = true ∧
    ans {} catAll orderT 1 noEx (rq sPay mona) (ord (some mona)) = false ∧
    ans {} catNoBy orderT 1 noEx (rq sPay mona) (ord (some mona)) = false := by
  decide

/-- The same request as a plain `patch`. -/
def asPatch (q : Req) : Req := { q with f := Function.update q.f 0 (some sPatch) }

/-- A move that also edits fields is asked again as `patch` with those fields. -/
def moveAns (c : Cfg) (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) : Bool :=
  ans c cat T res ex { q with chg := [] } r && (q.chg.isEmpty || ans c cat T res ex (asPatch q) r)

/-- Non-vacuity of the dispatch: a `pay` that edits nothing passes; the bot's receipt patch passes. -/
theorem ex_move :
    moveAns {} catAll orderT 1 noEx (rq sPay mona) (ord (some clara)) = true ∧
    ans {} catAll orderT 1 noEx (rq sPatch bot [5]) (ord (some clara)) = true := by
  decide

/-- Control: "a dispatch that asks only the move lets Mona's `pay` also change `amount`". -/
theorem move_row_carries_edit :
    ans {} catAll orderT 1 noEx (rq sPay mona [4]) (ord (some clara)) = true ∧
    moveAns {} catAll orderT 1 noEx (rq sPay mona [4]) (ord (some clara)) = false := by
  decide

/-- The changed fields of a patch over the field list `fs`. -/
def chgOf (fs : List Fld) (o n : Rec) : List Fld := fs.filter fun f => decide (o f ≠ n f)

def oldR : Rec := ord (some clara)
/-- The bot writes the receipt; `updated_at` (6) moves. -/
def newR : Rec := fun i => if i = 5 then some (.str 99) else if i = 6 then some (.int 1) else oldR i
/-- The bot writes the receipt and changes the amount. -/
def newR2 : Rec := fun i => if i = 4 then some (.int 1) else newR i

/-- Control (fields compare user fields, all of them): "with the stamp compared the receipt patch is refused; with
`amount` skipped the bot changes it". -/
theorem fields_ignore_stamps :
    ans {} catAll orderT 1 noEx (rq sPatch bot (chgOf [3, 4, 5] oldR newR)) oldR = true ∧
    ans {} catAll orderT 1 noEx (rq sPatch bot (chgOf [3, 4, 5, 6] oldR newR)) oldR = false ∧
    ans {} catAll orderT 1 noEx (rq sPatch bot (chgOf [3, 5] oldR newR2)) oldR = true ∧
    ans {} catAll orderT 1 noEx (rq sPatch bot (chgOf [3, 4, 5] oldR newR2)) oldR = false := by
  decide

/-! ## The generic combine (round table 34) -/

/-- An allow row's cells hold; a deny row's cells fire. -/
def colAs : Eff → Cat → Ex → Req → Rec → Col × Cell → Bool
  | .allow => colHolds
  | .deny => colFires

/-- A row fires: enabled, in an enabled table of the resource, every cell holding; an allow row's `fields` take
the patch; a deny row, and its table, in enforce mode. -/
def fires (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (t : Table) (x : Row) : Prop :=
  t.res = res ∧ t.disabled = false ∧ x.disabled = false ∧ (x.eff = .allow → fieldsOK q x = true) ∧
    (x.eff = .deny → t.mode = .enforce ∧ x.mode = .enforce) ∧ ∀ p ∈ x.cells, colAs x.eff cat ex q r p = true

instance (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (t : Table) (x : Row) :
    Decidable (fires cat res ex q r t x) := by unfold fires; infer_instance

/-- The outputs of the rows that fire, as a LIST (in the order of the tables and rows). -/
def outs (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (T : List Table) : List Eff :=
  T.flatMap fun t => (t.rows.filter fun x => decide (fires cat res ex q r t x)).map Row.eff

theorem mem_outs (cat : Cat) (res : Res) (ex : Ex) (q : Req) (r : Rec) (T : List Table) (o : Eff) :
    o ∈ outs cat res ex q r T ↔ ∃ t ∈ T, ∃ x ∈ t.rows, fires cat res ex q r t x ∧ x.eff = o := by
  simp only [outs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

/-- A combine reads the SET of the outputs (the list's members), with its value on `[]` the answer for no match. -/
def SetOnly {R : Type} (f : List Eff → R) : Prop := ∀ l l' : List Eff, (∀ o, o ∈ l ↔ o ∈ l') → f l = f l'

/-- Rule: "for every combine of the set of the matched outputs, the order of tables and rows means nothing". -/
theorem table_denotes_combine {R : Type} (f : List Eff → R) (hf : SetOnly f) (cat : Cat) (res : Res) (ex : Ex)
    (q : Req) (r : Rec) :
    (∀ T T' : List Table, T.Perm T' → f (outs cat res ex q r T) = f (outs cat res ex q r T')) ∧
    (∀ T₁ T₂ t rs, t.rows.Perm rs →
      f (outs cat res ex q r (T₁ ++ t :: T₂)) = f (outs cat res ex q r (T₁ ++ { t with rows := rs } :: T₂))) := by
  refine ⟨fun T T' hp => hf _ _ fun o => ?_, fun T₁ T₂ t rs hp => hf _ _ fun o => ?_⟩
  · simp only [mem_outs, hp.mem_iff]
  · simp only [mem_outs, ex_mid, fires, hp.mem_iff]

/-- The `effect` kind: deny above allow, no match denies. -/
def effC (l : List Eff) : Bool := decide (Eff.allow ∈ l) && !decide (Eff.deny ∈ l)

theorem effC_setOnly : SetOnly effC := fun l l' h => by simp only [effC, h]

/-- Rule: "the `effect` table is the instance": its combine of the matched outputs is `admits`, so with `ans_iff`
the audited `table_denotes` is this combine's (`effect_denotes`). -/
theorem effect_instance (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) :
    effC (outs cat res ex q r T) = true ↔ admits cat T res ex q r := by
  simp only [effC, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, mem_outs,
    admits, allowP, denyP, fires]
  constructor
  · rintro ⟨⟨t, ht, x, hx, ⟨h1, h2, h3, h4, -, h6⟩, he⟩, hn⟩
    refine ⟨⟨t, ht, h1, h2, x, hx, he, h3, h4 he, fun p hp => by have := h6 p hp; rw [he] at this; exact this⟩, ?_⟩
    rintro ⟨u, hu, g1, g2, g3, y, hy, ge, g4, g5, g6⟩
    exact hn ⟨u, hu, y, hy, ⟨g1, g2, g4, (fun h => by rw [ge] at h; cases h), fun _ => ⟨g3, g5⟩,
      fun p hp => by rw [ge]; exact g6 p hp⟩, ge⟩
  · rintro ⟨⟨t, ht, h1, h2, x, hx, he, h3, h4, h6⟩, hn⟩
    refine ⟨⟨t, ht, x, hx, ⟨h1, h2, h3, fun _ => h4, (fun h => by rw [he] at h; cases h),
      fun p hp => by rw [he]; exact h6 p hp⟩, he⟩, ?_⟩
    rintro ⟨u, hu, y, hy, ⟨g1, g2, g3, -, g5, g6⟩, ge⟩
    exact hn ⟨u, hu, g1, g2, (g5 ge).1, y, hy, ge, g3, (g5 ge).2, fun p hp => by have := g6 p hp; rw [ge] at this; exact this⟩

theorem effect_denotes (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec) :
    ans {} cat T res ex q r = true ↔ valid {} cat T res = true ∧ effC (outs cat res ex q r T) = true := by
  rw [ans_iff, effect_instance]

/-- FIRST: the output of the first row that fires. -/
def firstC (l : List Eff) : Option Eff := l.head?

/-- Control (a combine of the LIST): "FIRST is not a combine of the set: on Mona paying her own order it answers
allow, then deny, as the rows swap". -/
theorem first_combine_not_set_only :
    ¬ SetOnly firstC ∧
    firstC (outs catAll 1 noEx (rq sPay mona) (ord (some mona)) [{ res := 1, rows := [rPay, rOwn] }]) = some .allow ∧
    firstC (outs catAll 1 noEx (rq sPay mona) (ord (some mona)) [{ res := 1, rows := [rOwn, rPay] }]) = some .deny := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  have := h [.allow, .deny] [.deny, .allow] (fun o => by cases o <;> simp)
  simp [firstC] at this

/-! ## The writers cell (round table 34): four-eyes without the delegate door -/

def sBob : V := .str 24
/-- `$request.writers`. -/
def cWriters : Col := ⟨.req, 10⟩
/-- Four-eyes on the writers: nobody pays an order they or their agent wrote. -/
def rOwnW : Row := { cells := [(cAct, .eq (.lit sPay)), (cWriters, .includesActor)], eff := .deny }
def fourEyesW : Table := { res := 1, rows := [rOwnW] }
def orderW : List Table := [orderAccess, fourEyesW]
def rqW (act who : V) (ids writers : List V) : Req := { rq act who with ids := ids, writers := writers }

/-- The requester's ids meet the writers' exactly when Approval's `zrule` refuses (ids as strings). -/
theorem meets_zrule (s : Approval.St) (p : Approval.Principal) :
    meets (p.ids.map V.str) (s.writers.map V.str) = !Approval.zrule s p := by
  rw [Bool.eq_iff_iff]
  simp [meets, Approval.zrule, List.any_eq_true]

/-- Rule: "the four-eyes row on the writers refuses every pay whose requester's ids (actor and `Via`) meet the
writers' ids, so it refuses on the move what Approval's `zrule` refuses" (whose law is `Approval.no_self_approval`). -/
theorem writers_cell_closes_delegate_door (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (r : Rec)
    (t : Table) (ht : t ∈ T) (hr : t.res = res) (hd : t.disabled = false) (hm : t.mode = .enforce)
    (hx : rOwnW ∈ t.rows) (hp : q.f 0 = some sPay) :
    (meets q.ids q.writers = true → ans {} cat T res ex q r = false) ∧
    ∀ (s : Approval.St) (pr : Approval.Principal), q.ids = pr.ids.map V.str → q.writers = s.writers.map V.str →
      Approval.zrule s pr = false → ans {} cat T res ex q r = false := by
  have key : meets q.ids q.writers = true → ans {} cat T res ex q r = false := by
    intro hw
    cases h : ans {} cat T res ex q r
    · rfl
    · exfalso
      obtain ⟨-, -, hn⟩ := (ans_iff cat T res ex q r).1 h
      apply hn
      refine ⟨t, ht, hr, hd, hm, rOwnW, hx, rfl, rfl, rfl, ?_⟩
      intro p hp'
      simp only [rOwnW, List.mem_cons, List.mem_nil_iff, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp [colFires, reqFires, cAct, expand, fires3, h3, tval, hp]
      · simp [colFires, reqFires, cWriters, hw]
  refine ⟨key, fun s pr hi hw hz => key ?_⟩
  rw [hi, hw, meets_zrule, hz]; rfl

/-- Non-vacuity: Mona acting through Bob pays her own order: deny (the case of round table 34); Mona pays Clara's:
allowed; the catalogue of a resource that keeps no writers lacks `$request.writers` and closes it. -/
theorem ex_writers :
    ans {} catAll orderW 1 noEx (rqW sPay mona [mona, sBob] [mona]) (ord (some mona)) = false ∧
    ans {} catAll orderW 1 noEx (rqW sPay mona [mona] [clara]) (ord (some clara)) = true ∧
    compile {} { catAll with ok := fun col _ => decide (col.f ≠ 10) } orderW 1 (rqW sPay mona [mona] [mona]) = none := by
  decide

/-- Control (the delegate door, Approval's `delegate_door`): "with four-eyes on `created_by = $actor.id`, Bob acting
for Mona pays the order Mona created; on the writers he cannot". -/
theorem created_by_door :
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyes] 1 noEx (rqW sPay sBob [sBob, mona] [mona])
      (ord (some mona)) = true ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx (rqW sPay sBob [sBob, mona] [mona])
      (ord (some mona)) = false := by
  decide

def rReadAll : Row := { cells := [(cAct, .isIn [sGet, sList])], eff := .allow }
/-- The writers cell on a row that covers reads. -/
def rListW : Row := { cells := [(cAct, .isIn [sGet, sList]), (cWriters, .includesActor)], eff := .deny }

/-- Control (writes only; part 2 discriminates, part 1 is a lock-out, now a health flag rather than a hole): "the
writers cell allowed on a list reads `req.Writers`, nil there, and fires on every read:
nobody may list, not even Mona her own order (a lock-out); z0 refuses the row, closing the resource". -/
theorem writers_cell_on_read :
    ans { writersAnyAction := true } catAll [{ res := 1, rows := [rReadAll, rListW] }] 1 noEx
      (rqW sList mona [mona] []) (ord (some mona)) = false ∧
    compile {} catAll [{ res := 1, rows := [rReadAll, rListW] }] 1 (rqW sList mona [mona] []) = none := by
  decide

/-- Control (an empty writers set fires): "a cell where an empty set matches nothing (a NULL that escapes) lets Mona
pay her own old order, written before writers were kept; z0 denies it" (`null_fires_deny`; `check` reports the row as
`null_denies` through `nullableDeny`). -/
theorem empty_writers_denies :
    ans {} catAll orderW 1 noEx (rqW sPay mona [mona] []) (ord (some mona)) = false ∧
    ans { nullEscapes := true } catAll orderW 1 noEx (rqW sPay mona [mona] []) (ord (some mona)) = true ∧
    ans {} catAll orderW 1 noEx (rqW sPay mona [] [mona]) (ord (some clara)) = false := by
  decide

/-- Four-eyes with the writers cell put on a RECORD column. -/
def rOwnWrec : Row := { cells := [(cAct, .eq (.lit sPay)), (⟨.own, 10⟩, .includesActor)], eff := .deny }
/-- The writers cell on a row whose action is `get` alone. -/
def rGetW : Row := { cells := [(cAct, .eq (.lit sGet)), (cWriters, .includesActor)], eff := .deny }

/-- Control (the writers cell only on `$request`): "on a record column it is a cell that never holds: the deny never
fires and Mona pays her own order; z0 refuses the row, closing the resource". -/
theorem writers_cell_off_request :
    ans { writersAnyCol := true } catAll [orderAccess, { res := 1, rows := [rOwnWrec] }] 1 noEx
      (rqW sPay mona [mona] [mona]) (ord (some mona)) = true ∧
    compile {} catAll [orderAccess, { res := 1, rows := [rOwnWrec] }] 1 (rqW sPay mona [mona] [mona]) = none := by
  decide

/-- Control (writes only, the `eq` shape): "the writers cell on a `get` row reads nil writers and fires on every get
(a lock-out under the NULL rule); z0 refuses the row, closing the resource with a health flag". Part 2 is the one that
discriminates. -/
theorem writers_cell_on_get :
    ans { writersAnyAction := true } catAll [{ res := 1, rows := [rReadAll, rGetW] }] 1 noEx
      (rqW sGet mona [mona] []) (ord (some mona)) = false ∧
    compile {} catAll [{ res := 1, rows := [rReadAll, rGetW] }] 1 (rqW sGet mona [mona] []) = none := by
  decide

/-- Deny rows with an empty value set: `between` over two kinds, reversed, `In []`, `cmp` on a string. -/
def denyAmt (c : Cell) : Table := { res := 1, rows := [{ cells := [(cAct, .eq (.lit sPay)), (⟨.own, 4⟩, c)], eff := .deny }] }

/-- Control (F4, empty cells refused): "a compiler that accepts an empty cell on a deny row has a deny that never
fires (Mona pays an order of amount 100 that `amount` between 1 and 200 would stop; here it is written over two kinds);
z0 closes the resource for each empty shape". -/
theorem empty_deny_cell_closes :
    ans { allowEmpty := true } catAll [orderAccess, denyAmt (.btw (.int 1) (.inst 200))] 1 noEx (rq sPay mona)
      (ord (some clara)) = true ∧
    ans {} catAll [orderAccess, denyAmt (.btw (.int 1) (.int 200))] 1 noEx (rq sPay mona) (ord (some clara)) = false ∧
    compile {} catAll [orderAccess, denyAmt (.btw (.int 1) (.inst 200))] 1 (rq sPay mona) = none ∧
    compile {} catAll [orderAccess, denyAmt (.btw (.int 5) (.int 1))] 1 (rq sPay mona) = none ∧
    compile {} catAll [orderAccess, denyAmt (.isIn [])] 1 (rq sPay mona) = none ∧
    compile {} catAll [orderAccess, denyAmt (.cmp .gt (.str 1))] 1 (rq sPay mona) = none := by
  decide

/-- The four-eyes row on lists: nobody lists an order they created. -/
def rOwnList : Row := { cells := [(cAct, .eq (.lit sList)), (cBy, .eq .me)], eff := .deny }
def rqAnonList : Req := { f := fun i => if i = 0 then some sList else none }

/-- Control (the fold): "binding `$actor.id` with no actor through the shared binder to the empty `In` makes the deny
atom FALSE: SQL lists Clara's order to the anonymous while Go's get denies it (the list is the open side); z0 folds
the atom, so the anonymous list compiles to `.deny`, and so does the anonymous pay (a start probe sees no false
`open`)". -/
theorem anon_bound_empty_in_opens :
    sqlUnless noEx [[]] [[.cell none 3 (.eq .me)]] (ord (some clara)) = some true ∧
    goOut noEx (.unless [[]] [[.cell none 3 (.eq .me)]]) (ord (some clara)) = false ∧
    compile {} catAll [{ res := 1, rows := [rReadAll, rOwnList] }] 1 rqAnonList = some .deny ∧
    compile {} catAll [{ res := 1, rows := [rPayAny] }, fourEyes] 1 rqAnon = some .deny := by
  decide

end Z0laws.Tables

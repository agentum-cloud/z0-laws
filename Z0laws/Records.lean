import Z0laws.Sources

/-!
# Records: `$actor.direct`, the record reference `$record.<field>` in an `exists`, `in` on `$actor.id`, `ne` on an open column (story L102); ordered references (L117)

Two things the shipped templates could not say, and the two small gaps of E3c; L117 (story POLICY-COMPARE) gives the
reference an operator.

Model. `$actor.direct` is a request field (`directF`, lowered by Sources' `lowerG`, the one lowering): `direct p` is
NULL with no actor, else `1` exactly when the chain is KNOWN and empty AND the token is a login kind (`login`:
session, access, key, oauth; L-158d), else `0`: closed both ways. It is in Sources' `OnSource`, so `absent_source_folded` folds it for the anonymous request. An
`exists` cell is now a query `XQ` (`res`, conditions `(g, t)`), `t` a constant (`lit`; `cmp o v` a constant order),
`$actor.id` or `$record.<field>` with its operator (`XT.field o f`, `o` `eq` or an order `gt gte lt lte`: "related
`s.g` o record `r.f`", the related field on the LEFT; a field of THE record judged; today's join on the record's id is
`.field .eq idF`). Go's judgement `goEx`: some related record on which, for every condition, Tables' `holds` of the
cell bound to the record's value (`xcell`) is TRUE: equality, or `cmpV` for an order (two ints or two instants; NULL
or mixed kinds FALSE). SQL: `compileEx` is `EXISTS (SELECT 1 FROM res s WHERE c₁ AND … AND cₙ)`, a constant atom
through the SHARED compiler (`cellB`, `compileX`, `sqlX`; `$actor.id` its parameter), a record reference the
CORRELATED atom `s.g o t.f` (`CX.outer`, PostgreSQL's operator `sqlOp`: UNKNOWN on a NULL; on two strings PostgreSQL
ORDERS them, `sqlOrd`, where Go says FALSE; two declared types are not planned, `sqlTyOK`), Kleene AND; `sqlExists`
keeps an inner row whose `WHERE` is TRUE. `wt ty st r q` (L117): each ORDERED reference has both fields declared of one
`Ty`, `int` or `inst`, and the stored values of that `Ty`; with no ordered reference it always holds (`wt_of_eq`).
Tables' opaque `Ex` becomes `exGo st me Q` (Go) and `exSql st me Q` (the list's SQL), `Q` mapping an `exists` column
to its query. `judged` says which records a request judges; `allowedOp` asks the Rule on each.

Laws.
* `direct_exact`: `$actor.direct` is `via = some []` and a login token for a present actor, NULL without one; `eq true`/`eq false` exact
  and disjoint; no SQL atom. `direct_folded`: `absent_source_folded` at `directCol` (an instance).
* `settings_direct_rows`, `flow_direct_rows`: for EVERY Principal, the rows below pass a confirm or reject (settings),
  a high-impact activation (flow), exactly when the kind (`readKind`) is `person`, there is an actor, the chain is
  known and empty and the token a login kind. `direct_rows_on_decisions`: on every Kinds decision (as the Principal Go
  judges, with an access token) the rows pass
  exactly `kind = person` and an empty chain. `floor_person` reads Kinds' `floorCheck` person conjunct (the kind
  only); `floor_admits_person_via` shows the Lean Kinds model passes a person token through an agent: Kinds lags Go
  here (Go's `lifecycle.Judge` already refuses a person-only move whose `Via` is not empty); the template rows are the
  layer for settings and flow.
* `correlated_exact`: the correlated SQL subquery IS `goEx`, every operator, snapshot, actor and record, NULLs
  included, under `wt` (built on `sqlX_true`, `cellB_check`, hence `Compile.sql3_compile`). `correlated_list`: the
  list's SQL (compiled `unless`, its `exists` atoms correlated) keeps a record exactly when the get's Go judgement
  (`ans`, = `admits` by `ans_iff`) allows it (with `unless_faithful`), under `wt` on that record.
* `null_ref_no_match`: every operator: a NULL record field: the cell is FALSE in Go and SQL whatever the store; the
  allow cell fails; a related record NULL there is not matched (Go FALSE, SQL UNKNOWN). No typing needed.
* `exists_bound_on_write`: every operator: a write binds the record's values as constants (`bindC`: `(g, o, field f)`
  becomes the constant cell `g o r.f`): the bound query reads no record field and answers, in Go and as a plain
  subquery, what the cell answers on the record, with no typing hypothesis; a NULL reference: no match.
* `which_record` (definitional on `judged` but its list half): list and get the candidate row (`correlated_list`),
  create the NEW record, update BOTH new and old, delete the old. Its controls, one per half: `update_checks_new_only`,
  `update_checks_old_only`, `wrong_record_judged` (create, delete, get).
* `ref_one_condition`: a reference compiles to ONE atom and no nested subquery: the compiled `WHERE` has one atom per
  condition, so the limits (64 conditions, depth 4, 2 `exists` per table) count it as a constant.
* `deny_reads_no_record`: `deny_reads_no_data` at the correlated stores (an instance): `exists` stays on ALLOW rows
  (`rowOK` unchanged: on a deny row it closes the resource), so the deny part reads no data. Why closed: a deny row that
  reads a related table opens when the read is short (Grants' `deny_rows_open_when_cut`), and a NULL there would deny
  or not by data the actor may not see.
* `in_actor_exact`: `in` on `$actor.id` is exactly the OR of `eq` cells, on allow (`holds`) and deny (`fires3`) rows,
  no actor included. Proved: the cell `$actor.id in [v₁, …]` (constants) in Tables' engine (`ans` accepts it;
  `in_actor_rows`: one `in` row answers as the rows per actor, the anonymous included). Refused: an empty list
  (`cellNonempty`). Not modelled: an `in` list holding a reference. The E3c flow seed keeps one row per actor.
* `ne_open_exact`, `ne_open_unless`: a SIDE RESULT, NOT WIRED: the engine refuses `ne` on an open column (Tables'
  `holds .ne = false`, `h3 .ne = some false`; `ne_on_open_domain` stands). Recorded for a later Tables story: over a
  separate atom type `NA` (no bridge to Tables' `Cell`, `compile` or `ans`), `col <> v` (Compile's `NOT (col = v)`) is
  TRUE exactly when an allow cell that fails on NULL holds, FALSE exactly when a deny cell that fires on NULL does not
  fire; `g_unless_faithful` lifts it to `(A) AND ((D) IS FALSE)`. Not proved: `ne` against `$actor.id` (`Cell.ne`
  takes a constant) and its folding with no actor.

Templates (record columns bare, request sources with `$`; the `exists` conditions as round table 36 writes them):
```json
{"key":"person-decides","effect":"allow","when":{"action":{"in":["confirm","reject"]},"kind":{"eq":"person"},
  "$actor.direct":{"eq":true}}}
{"key":"high-impact-direct","effect":"deny","when":{"action":{"eq":"activate"},"$actor.direct":{"eq":false},
  "high_impact":{"eq":true}}}
{"key":"members","effect":"allow","when":{"action":{"in":["get","list","create","update","patch"]},
  "member":{"exists":[{"field":"team_id","eq":{"ref":"$record.team_id"}},{"field":"user","eq":{"ref":"$actor.id"}},
  {"field":"active","eq":true}]}}}
{"key":"managers","effect":"allow","when":{"action":{"in":["delete","restore"]},
  "manager":{"exists":[{"field":"team_id","eq":{"ref":"$record.team_id"}},{"field":"user","eq":{"ref":"$actor.id"}},
  {"field":"active","eq":true},{"field":"role","eq":"manager"}]}}}
{"key":"ann-write","effect":"allow","when":{"action":{"in":["create","update","patch"]},"$actor.id":{"eq":"ann"},
  "company":{"in":["acme","beta"]},"client":{"exists":[{"field":"id","eq":{"ref":"$record.client_id"}},
  {"field":"company","eq":{"ref":"$record.company"}}]}}}
```
The first is `z0/settings-approval`'s row with the new cell; the second is added to `z0/flow-approval` (its
`high-impact-person` row stays); `members`/`managers` are `z0/team` with the reference (examples/memberships, whose
membership field is `user`: the converted seed sets `z0/team`'s `person_field` parameter to `user`; the
`members` row of `z0/team` today joins on the record's id instead); `ann-write` (and `ann-read`, `bob-*` alike) are
examples/relations' `Job`. Memberships' 200-row cap of the Go rule is a limit, not a rule: not in the data.

L117, ordered references in an `exists` (story POLICY-COMPARE, rule 3 of the policy spike: `approval_limit gte
$record.amount`): the laws above are stated for every operator. Non-vacuity `ex_limit` (limit 750: 500 holds, 1000 not,
750 `gte` holds and `gt` not, a NULL limit or amount not; Go and SQL; `wt` holds, `wt_limit`). Controls
`flipped_cmp_disagrees` (compiling `s.g >= t.f` as `t.f >= s.g` refuses the 500 invoice, well typed),
`str_order_disagrees` (two strings: SQL orders, Go refuses; no `ty` makes it `wt`: why the check refuses an order on a
string), `mixed_ty_disagrees` (an int against an instant: PostgreSQL does not plan it, Go answers FALSE; not `wt`).
Check and widening: their laws (`Check`, `Widen`) were dropped with the Go `check` in story 15.6; they are at the
tag `z0laws-pre-156`. `record.id eq $actor.id` (item 3): no new theorem: Tables' `.eq .me` cell is kind-agnostic (`V` is untyped) and
`in_actor_exact` (with `holds`, `fires3`) covers allow and deny rows with and without an actor; a non-UUID actor id
folds to a value no record holds (World).

Non-vacuity: `ex_direct_refuses`, `floor_admits_person_via` (parts 3-4), `ex_team`, `ex_relations` (parts 1-4),
`in_actor_rows`, `ne_open_witness` (parts 1-3); the general rows laws hold on every Principal.

Controls: `direct_row_removed` (today's rows: Mona through her AI confirms and activates), `floor_admits_person_via`
(parts 1-2: the Lean Kinds `floorCheck` alone passes her), `update_checks_new_only` (Bob moves A's doc, which he cannot
see, into B), `update_checks_old_only` (Mona moves A's doc into B, not her team), `wrong_record_judged` (a create judged
on no record lets Bob create in A; a delete or a get judged on the request's values lets Clara delete, Mona read, B's
doc by naming A), `null_ref_matches` (NULL = NULL: Mona's team-less
membership gives her every team-less doc), `ex_relations` part 5 (no target cell: an acme job with beta's client),
`in_actor_rows` part 5 (an empty `in` is refused at save), `ne_open_witness` parts 4-5 (side result: a two-valued
deny lets the NULL record through while SQL denies it).

What it does NOT say: liveness; the speed of the correlated subquery (an index on the related field is the app's);
tenancy; a reference through two hops (`XT.field` is one field of THE record); the limits themselves (L94's check:
only that a reference is one condition); that the Go's codec, validator and compiler are these functions (tests);
`Cat.ok`'s field and type check of a reference (World); that the `in`-collapsed seed equals the per-actor rows beyond
the requests `in_actor_rows` enumerates (the cell law is general); patch, named moves, restore and batches (World
items, not `WOp` cases); that a write's `exists` reads inside the write's transaction (`exists_bound_on_write` takes
the store as a parameter: World item with its tests); `ne` on an open column in the engine (refused, side result only);
Kinds lags Go here: the Lean `floorCheck` reads the token's kind and not the chain, while Go's `lifecycle.Judge`
refuses a person-only move with a non-empty `Via`; the template rows are the layer for settings and flow (a later
Kinds story may read the chain); `ref_one_condition` has no control (structural on `CX`).

The world the Go must make true:
* (E1e-c) `resolve` knows `$actor.direct`: a boolean, `true` exactly for a present actor whose `Via` is empty (Go's
  `""` is `[]`), never NULL with an actor, folded for the anonymous request, request-only (never SQL); tests: the two
  rows laws' cases;
* (E1e-c) an `exists` condition accepts `{"ref":"$record.<field>"}`; validation refuses a field the governed resource
  lacks or of another type than the related field; list and get compile it to a correlated `EXISTS` whose outer alias
  is the governed table (`s.g = t.f`), constants and `$actor.id` as parameters; a write binds the values of the record
  it judges as constants; a NULL field does not match; a property test compares SQL and Go on random records with
  NULLs; a self-join test: an `exists` on the governed resource itself (its outer alias differs from the inner);
* (E1e-c) the write's `exists` reads on the write's own SERIALIZABLE transaction, never another connection or a cache
  (`exists_bound_on_write` takes the store as given); two tests tell it apart: in ONE transaction insert Mona's
  membership of team A, then create a doc of team A: allowed; in ONE transaction deactivate it, then update that
  doc: refused;
* (E1e-c) a request judges (`which_record`): list and get the candidate row; create the new record; update the new AND
  the old; a patch the stored record MERGED with the patch (an unpatched `team_id` keeps its stored value, never
  NULL) AND the old; a named move (`Request.Move`) the new AND the old, as update; delete and restore the old; a batch
  each item as its operation, on the snapshot after the earlier items, in the same transaction; `exists` stays refused
  on deny rows;
* (L117) an `exists` condition accepts `{"field":g,"<op>":{"ref":"$record.f"}}`, `op` in eq gt gte lt lte (`in` stays
  refused); an order only when both fields are of one ordered type (int, decimal, time, date; Lean's `int`/`inst`,
  `wt`), refused at save on a string, enum, bool, ref or id (`str_order_disagrees`) or two types
  (`mixed_ty_disagrees`); the SQL is `s.g <op> t.f` with the related field on the LEFT (`flipped_cmp_disagrees`); a
  write binds `g <op> r.f` as a constant (`exists_bound_on_write`), a value read from the record compared as the
  number it is (no scale refusal); tests: a store-agreement property test with random ops and NULLs, the boundaries
  of `ex_limit` on both stores;
* (L117, item 3) `record.id eq $actor.id`: no stored id or ref equals the value a non-UUID actor folds to (the nil
  UUID): no write stores it in an id or a ref; the list answers 200, not a 22P02;
* (E1e-c) `in` on `$actor.id` with a constant list is accepted (an OR of `eq`), an empty list refused; `ne` on an
  open record column stays REFUSED (`ne_on_open_domain`; `ne_open_*` are not wired);
* (E2) `check` enumerates `$actor.direct` true, false and NULL (no actor); it treats a record-referenced `exists` as an
  opaque allow, as today's `exists` (sound, may widen);
* (E3d) the two direct rows go into `z0/settings-approval` and `z0/flow-approval`;
  `TestTemplateJudgeAPersonThroughAnAgentAsAPerson` becomes `...AsNotAPerson`; `z0/team` gets the reference;
  examples/memberships and examples/relations convert to `policy/seed.json`; the goldens of relations are unchanged
  (it now also judges the OLD job on update: they hold while a stored job's client is of its company, `company` of
  Client being immutable); those of memberships change in two answers, declared in the Go CHANGELOG: a signed-in person
  with no right on a doc gets 404 where the Go rule answered 403, and a member who is not a manager of the team and
  deletes or restores a doc of their team, which they can read, gets 404 where the Go rule answered 403 (a row for the
  action exists, the managers', and its filter leaves the doc out; a team table with no managers' row answers 403);
  flow's seed keeps one row per actor.
-/

namespace Z0laws.Records

open Z0laws.Compile (Fld kand kor kand_true kor_true)
open Z0laws.Conditions (V Rec Res Store compileX sqlX sqlX_true SX enc encRec enc_inj Op Ty cmpV)
open Z0laws.Tables
open Z0laws.Sources

/-! ## 1. `$actor.direct` -/

theorem lower_direct (keys : List (SetSrc × V)) (base : Req) (p : Prin) : (lower keys base p).f directF = direct p := by
  simp [lower, lowerG, directF, actorF, kindF, tokF, presF]

theorem direct_one (p : Prin) : direct p = some (.int 1) ↔ p.id ≠ none ∧ p.via = some [] ∧ login p = true := by
  cases hi : p.id <;> by_cases hv : p.via = some [] <;> cases hl : login p <;> simp [direct, hi, hv, hl, bv]

theorem direct_zero (p : Prin) : direct p = some (.int 0) ↔ p.id ≠ none ∧ ¬ (p.via = some [] ∧ login p = true) := by
  cases hi : p.id <;> by_cases hv : p.via = some [] <;> cases hl : login p <;> simp [direct, hi, hv, hl, bv]

/-- Rule: "`$actor.direct` is TRUE exactly when the actor's chain is the KNOWN empty chain and its token a login kind,
FALSE otherwise for a present actor (a chain holding anyone or not known, no token, a run's or a delegation's: closed
both ways), and NULL only with no actor"; `eq true` and `eq false` never
overlap (`cells_exact`); a request cell: it gives no SQL atom (`set_cells_request_only`). -/
theorem direct_exact (keys : List (SetSrc × V)) (base : Req) (p : Prin) (me : Option V) (cat : Cat) (c : Cell) :
    (p.id ≠ none → (lower keys base p).f directF = some (bv (decide (p.via = some []) && login p))) ∧
    (p.id = none → (lower keys base p).f directF = none) ∧
    (p.id ≠ none → (h3 me hasC ((lower keys base p).f directF) = some true ↔ p.via = some [] ∧ login p = true) ∧
      (h3 me lacksC ((lower keys base p).f directF) = some true ↔ ¬ (p.via = some [] ∧ login p = true)) ∧
      h3 me hasC ((lower keys base p).f directF) ≠ none ∧ h3 me lacksC ((lower keys base p).f directF) ≠ none) ∧
    overlap (nf me hasC) (nf me lacksC) = false ∧
    atomsOf cat (lower keys base p) (directCol, c) = [] := by
  rw [lower_direct]
  refine ⟨fun h => ?_, fun h => by simp [direct, h], fun h => ?_, ?_, rfl⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h; simp [direct, hx]
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
    by_cases hv : p.via = some [] <;> cases hl : login p <;> simp [direct, hx, hv, hl, h3, hasC, lacksC, tval, bv]
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨x, h1, h2⟩ := ((cells_exact me hasC lacksC).1).1 h
    cases x <;> simp_all [holds, hasC, lacksC, tval]

/-- `absent_source_folded` at `$actor.direct` (its `OnSource` holds `directCol`): for the anonymous request an allow
row with a cell on `$actor.direct` is not kept and a deny row fires on it. An instance, named for the source. -/
theorem direct_folded (cat : Cat) (keys : List (SetSrc × V)) (base : Req) (x : Row) (c : Cell)
    (hp : (directCol, c) ∈ x.cells) (ha : c ≠ .any) (hw : c ≠ .includesActor)
    (hc : cellNonempty (cat.dom directCol) c = true) :
    reqOK cat (lower keys base anon) x = false ∧ reqPartF cat (lower keys base anon) (directCol, c) = true :=
  let h := absent_source_folded cat keys base x (directCol, c) hp (Or.inr (Or.inl rfl)) ha hw hc
  ⟨h.1, h.2.1⟩

/-! ### The direct-person rows of `z0/settings-approval` and `z0/flow-approval` -/

def sConfirm : V := .str 80
def sReject : V := .str 81
def sActivate : V := .str 82
def sPublish : V := .str 83

/-- `z0/settings-approval`'s `person-decides` row with the cell `$actor.direct eq true`. -/
def rDecide : Row :=
  { cells := [(cAct, .isIn [sConfirm, sReject]), (kindCol, .eq (.lit (kindV .person))), (directCol, hasC)],
    eff := .allow }
def settingsDT : List Table := [{ res := setRes, rows := [rDecide] }]

def flowRes : Res := 7
def cHigh : Col := ⟨.own, 17⟩
def rPubAct : Row :=
  { cells := [(cAct, .isIn [sPublish, sActivate]), (kindCol, .isIn [kindV .person, kindV .agent])], eff := .allow }
def rHighPerson : Row :=
  { cells := [(cAct, .eq (.lit sActivate)), (kindCol, .ne (kindV .person)), (cHigh, .eq (.lit (bv true)))],
    eff := .deny }
/-- `z0/flow-approval`'s new row `high-impact-direct`: `$actor.direct eq false` on a high-impact activation. -/
def rHighDirect : Row :=
  { cells := [(cAct, .eq (.lit sActivate)), (directCol, lacksC), (cHigh, .eq (.lit (bv true)))], eff := .deny }
def flowDT : List Table := [{ res := flowRes, rows := [rPubAct, rHighPerson, rHighDirect] }]
def flowRec (hi : Bool) : Rec := fun i => if i = 17 then some (bv hi) else none

theorem lower0 (p : Prin) (a : V) : (lower [] (rqR a) p).f 0 = some a := by
  rw [lower_low [] (rqR a) p 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- Rule (the instance `z0/settings-approval`): "only a DIRECT person confirms or rejects": for EVERY Principal, a
confirm or a reject passes the rows exactly when the kind (read by `readKind`) is `person`, there is an actor, and its
chain is known and empty. Mona through her AI is refused; Mona herself passes. -/
theorem settings_direct_rows (p : Prin) (a : V) (ha : a = sConfirm ∨ a = sReject) (ex : Ex) (r : Rec) :
    ans {} catS settingsDT setRes ex (lower [] (rqR a) p) r = true ↔
      readKind p.kind = kindV .person ∧ p.id ≠ none ∧ p.via = some [] ∧ login p = true := by
  have h0 := lower0 p a
  have hk := lower_kind [] (rqR a) p
  have hd := lower_direct [] (rqR a) p
  rw [ans_iff]
  constructor
  · rintro ⟨-, ⟨t, ht, -, -, x, hx, -, -, -, hc⟩, -⟩
    simp only [settingsDT, List.mem_singleton] at ht; subst ht
    simp only [List.mem_singleton] at hx; subst hx
    have c2 := hc (kindCol, .eq (.lit (kindV .person))) (by simp [rDecide])
    have c3 := hc (directCol, hasC) (by simp [rDecide])
    simp [colHolds, reqCell, expand, holds, tval, kindCol, hk, hasC, directCol, hd] at c2 c3
    exact ⟨c2, (direct_one p).1 c3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by decide, ⟨_, List.mem_singleton_self _, rfl, rfl, rDecide, List.mem_singleton_self _, rfl, rfl, rfl,
      fun c hc => ?_⟩, ?_⟩
    · simp only [rDecide, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp only [colHolds, reqCell, cAct, h0]
        rcases ha with rfl | rfl <;> simp [expand, holds, catS, kindF, tokF, sConfirm, sReject]
      · simp [colHolds, reqCell, kindCol, expand, holds, tval, hk, h1]
      · simp [colHolds, reqCell, directCol, expand, holds, tval, hasC, hd, (direct_one p).2 h2]
    · rintro ⟨t, ht, -, -, -, x, hx, hxe, -⟩
      simp only [settingsDT, List.mem_singleton] at ht; subst ht
      simp only [List.mem_singleton] at hx; subst hx; simp [rDecide] at hxe

/-- Rule (the instance `z0/flow-approval`): "a high-impact flow is activated by a DIRECT person only": for EVERY
Principal, an activation of a high-impact flow passes exactly when the kind is `person`, there is an actor, and its
chain is known and empty. -/
theorem flow_direct_rows (p : Prin) (ex : Ex) :
    ans {} catS flowDT flowRes ex (lower [] (rqR sActivate) p) (flowRec true) = true ↔
      readKind p.kind = kindV .person ∧ p.id ≠ none ∧ p.via = some [] ∧ login p = true := by
  have h0 := lower0 p sActivate
  have hk := lower_kind [] (rqR sActivate) p
  have hd := lower_direct [] (rqR sActivate) p
  have hdom : catS.dom ⟨.req, kindF⟩ = some kindDom := rfl
  rw [ans_iff]
  constructor
  · rintro ⟨-, ⟨t, ht, -, -, x, hx, hxe, -, -, hc⟩, hn⟩
    simp only [flowDT, List.mem_singleton] at ht; subst ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have c2 := hc (kindCol, .isIn [kindV .person, kindV .agent]) (by simp [rPubAct])
      simp [colHolds, reqCell, expand, holds, kindCol, hk] at c2
      have hkp : readKind p.kind = kindV .person := by
        rcases c2 with h | h
        · exact h
        · exfalso; apply hn
          refine ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rHighPerson, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
          simp only [rHighPerson, List.mem_cons, List.mem_nil_iff, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · simp [colFires, reqFires, cAct, expand, fires3, h3, tval, h0]
          · simp only [colFires, reqFires, kindCol, hdom, expand, hk, h]; simp [fires3, h3, kindDom, kindV]
          · simp [colFires, cHigh, expand, fires3, h3, tval, flowRec]
      refine ⟨hkp, ?_⟩
      by_contra hne
      apply hn
      refine ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rHighDirect, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
      simp only [rHighDirect, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp [colFires, reqFires, cAct, expand, fires3, h3, tval, h0]
      · simp only [colFires, reqFires, directCol, hd, lacksC, expand, fires3]
        cases hdp : direct p with
        | none => simp [h3, tval]
        | some v =>
          have : v ≠ .int 1 := fun hv => hne ((direct_one p).1 (hv ▸ hdp))
          by_cases h0' : v = .int 0
          · simp [h3, tval, h0']
          · exfalso
            simp only [direct, Option.map_eq_some_iff] at hdp
            obtain ⟨-, -, rfl⟩ := hdp
            unfold bv at this h0'; split_ifs at this h0' <;> simp_all
      · simp [colFires, cHigh, expand, fires3, h3, tval, flowRec]
    · simp [rHighPerson] at hxe
    · simp [rHighDirect] at hxe
  · rintro ⟨h1, h2⟩
    have hd1 := (direct_one p).2 h2
    refine ⟨by decide, ⟨_, List.mem_singleton_self _, rfl, rfl, rPubAct, by simp, rfl, rfl, rfl, fun c hc => ?_⟩, ?_⟩
    · simp only [rPubAct, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [colHolds, reqCell, cAct, h0]; simp [expand, holds, catS, kindF, tokF, sActivate, sPublish]
      · simp [colHolds, reqCell, kindCol, expand, holds, hk, h1]
    · rintro ⟨t, ht, -, -, -, x, hx, hxe, -, -, hc⟩
      simp only [flowDT, List.mem_singleton] at ht; subst ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simp [rPubAct] at hxe
      · have := hc (kindCol, .ne (kindV .person)) (by simp [rHighPerson])
        simp only [colFires, reqFires, kindCol, hdom, expand, hk, h1] at this; simp [fires3, h3, kindDom, kindV] at this
      · have := hc (directCol, lacksC) (by simp [rHighDirect])
        simp [colFires, reqFires, directCol, hd, hd1, lacksC, expand, fires3, h3, tval] at this

/-! ### Against Kinds' person-only judgement -/

/-- A Kinds decision as the Principal Go judges: its actor, its token's kind, its chain (known). -/
def ofDec (d : Kinds.Dec) : Prin := ⟨some (.str d.by_.actor), kindV d.kind, some (d.by_.chain.map V.str), some [], some tAccess⟩

theorem kindV_ne_empty (k : Kinds.Kind) : kindV k ≠ kEmpty := by cases k <;> decide

/-- The person conjunct of `Kinds.floorCheck` (the ONE check of every decision move): a move the meta rows keep to
persons is accepted only for a token of kind `person`. Read off `floorCheck`'s definition. -/
theorem floor_person (g : Kinds.FEng) (M : Kinds.MetaRules) (k : Kinds.Cls) (c : Kinds.Change) (d : Kinds.Dec)
    (h : Kinds.floorCheck g M k c d = true) (hp : M.person d.mv = true) : d.kind = .person := by
  simp only [Kinds.floorCheck, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- Rule: "the direct-person rows on decisions": on every Kinds decision (as the Principal Go judges, `ofDec`), the
settings rows pass a confirm exactly when the token's kind is `person` AND the chain is empty; the flow rows the same
for a high-impact activation. (`settings_direct_rows`/`flow_direct_rows` at `ofDec`.) `ofDec` gives EVERY decision an
access token (a login kind), so this does not cover a person-kind decision made with a delegation token: there
`$actor.direct` is FALSE and the rows refuse (`settings_direct_rows` with `login p = false`). -/
theorem direct_rows_on_decisions (d : Kinds.Dec) (ex : Ex) (r : Rec) :
    (ans {} catS settingsDT setRes ex (lower [] (rqR sConfirm) (ofDec d)) r = true ↔
      d.kind = .person ∧ d.by_.chain = []) ∧
    (ans {} catS flowDT flowRes ex (lower [] (rqR sActivate) (ofDec d)) (flowRec true) = true ↔
      d.kind = .person ∧ d.by_.chain = []) := by
  have hk : readKind (kindV d.kind) = kindV .person ↔ d.kind = .person := by
    simp only [readKind, kindV_ne_empty, ite_false]
    exact ⟨fun h => by cases hh : d.kind <;> simp_all [kindV], fun h => by rw [h]⟩
  have hv : (some (d.by_.chain.map V.str) = some []) ↔ d.by_.chain = [] := by simp
  have hl : login (ofDec d) = true := by simp [login, ofDec, loginKinds]
  rw [settings_direct_rows _ _ (.inl rfl), flow_direct_rows]
  simp only [hl, and_true]
  simp only [ofDec, hk, hv, ne_eq, reduceCtorEq, not_false_eq_true, true_and]

/-- Meta rows: one confirmation, no four-eyes, every move confirms, every move person-only. -/
def mP : Kinds.MetaRules := ⟨none, fun _ => 1, fun _ => false, fun _ _ => true, fun _ => true⟩
def chg0 : Kinds.Change := ⟨.settings, ⟨2, []⟩, [], none, []⟩
/-- Mona (1) through her AI (7): her token, kind person; and Mona direct. -/
def dVia : Kinds.Dec := ⟨.settings, .approve, ⟨1, [7]⟩, .person⟩
def dDirect : Kinds.Dec := ⟨.settings, .approve, ⟨1, []⟩, .person⟩

/-- Witness: "the Lean Kinds `floorCheck` accepts Mona's confirm through her AI with her person token; the
direct-person rows refuse it and pass Mona herself". Kinds lags Go here: Go's `lifecycle.Judge` already refuses a
person-only move whose `Via` is not empty; the template rows are the layer for settings and flow. -/
theorem floor_admits_person_via :
    Kinds.floorCheck Kinds.fz0 mP .ordinary chg0 dVia = true ∧
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) (ofDec dVia)) (fun _ => none) = false ∧
    Kinds.floorCheck Kinds.fz0 mP .ordinary chg0 dDirect = true ∧
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) (ofDec dDirect)) (fun _ => none) = true := by
  decide

def monaVia : Prin := ⟨some mona, kindV .person, some [bot], some [], none⟩

/-- Non-vacuity: "Mona directly confirms and activates a high-impact flow; Mona through her AI does neither; her AI
publishes and activates a flow that is not high impact; the anonymous and the bot do not confirm". -/
theorem ex_direct_refuses :
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) (prin mona (kindV .person) (some tAccess))) (fun _ => none) = true ∧
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) monaVia) (fun _ => none) = false ∧
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) anon) (fun _ => none) = false ∧
    ans {} catS settingsDT setRes noEx (lower [] (rqR sConfirm) (prin bot (kindV .agent) none)) (fun _ => none) = false ∧
    ans {} catS flowDT flowRes noEx (lower [] (rqR sActivate) (prin mona (kindV .person) (some tAccess))) (flowRec true) = true ∧
    ans {} catS flowDT flowRes noEx (lower [] (rqR sActivate) monaVia) (flowRec true) = false ∧
    ans {} catS flowDT flowRes noEx (lower [] (rqR sActivate) monaVia) (flowRec false) = true ∧
    ans {} catS flowDT flowRes noEx (lower [] (rqR sActivate) anon) (flowRec true) = false := by
  decide

/-- Control: "without the `$actor.direct` cell (today's shipped rows) Mona through her AI confirms a setting and
activates a high-impact flow". -/
theorem direct_row_removed :
    ans {} catS [{ res := setRes, rows := [{ rDecide with cells := rDecide.cells.take 2 }] }] setRes noEx
      (lower [] (rqR sConfirm) monaVia) (fun _ => none) = true ∧
    ans {} catS [{ res := flowRes, rows := [rPubAct, rHighPerson] }] flowRes noEx
      (lower [] (rqR sActivate) monaVia) (flowRec true) = true := by
  decide

/-! ## 2. The record reference `$record.<field>` in an `exists` -/

/-- The operator of a record reference (L117): `eq`, or an order `gt`, `gte`, `lt`, `lte` (Conditions' `Op`). -/
inductive XO
  | eq
  | ord (o : Op)
  deriving DecidableEq

/-- A term of an `exists` condition: a constant (`lit`, equality; `cmp o v`, a constant order: what a write binds an
ordered reference to), `$actor.id`, or `$record.<field>` with its operator (`field o f`, a field of THE record judged,
"related `s.g` o record `r.f`", the related field on the LEFT; L102's reference is `o = .eq`). -/
inductive XT
  | lit (v : V)
  | me
  | cmp (o : Op) (v : V)
  | field (o : XO) (f : Fld)
  deriving DecidableEq

/-- An `exists` cell: "some record of `res` that meets every condition `(g, t)`". Today's `exists` (the related records
whose reference is THIS record's id) is the case `[(ref, .field .eq idF), ...]`. -/
structure XQ where
  res : Res
  conds : List (Fld × XT)
  deriving DecidableEq

/-- The value of a term (the operator dropped): used by the NULL-equals-NULL control only. -/
def xval (me : Option V) (r : Rec) : XT → Option V
  | .lit v => some v
  | .me => me
  | .cmp _ v => some v
  | .field _ f => r f

/-- The cell a condition puts on the related field, the record's value bound: Tables' `Cell`; `none` when the record's
field is NULL. -/
def xcell (r : Rec) : XT → Option Cell
  | .lit v => some (.eq (.lit v))
  | .me => some (.eq .me)
  | .cmp o v => some (.cmp o v)
  | .field .eq f => (r f).map fun v => .eq (.lit v)
  | .field (.ord o) f => (r f).map (.cmp o)

/-- One condition on the related record `s`, in Go: Tables' `holds` of the bound cell on `s.g` (an order is `cmpV`:
two ints or two instants, NULL or mixed kinds FALSE). A NULL on either side does not match. -/
def xmatch (me : Option V) (r s : Rec) (c : Fld × XT) : Bool :=
  match xcell r c.2 with
  | some k => holds me k (s c.1)
  | none => false

theorem xmatch_ord (me : Option V) (r s : Rec) (g f : Fld) (o : Op) :
    xmatch me r s (g, .field (.ord o) f) = cmpV o (s g) (r f) := by
  cases hr : r f <;> simp [xmatch, xcell, hr, holds]
  rcases s g with _ | ⟨_ | _ | _⟩ <;> rfl

/-- Go's judgement of the cell on the record `r`, on the snapshot `st`. -/
def goEx (st : Store) (me : Option V) (q : XQ) (r : Rec) : Bool :=
  (st q.res).any fun s => q.conds.all (xmatch me r s)

/-- The SQL of the subquery's `WHERE`: an atom with a constant (`$actor.id` bound to its parameter) goes through the
SHARED compiler (`cellB`, `compileX`, `sqlX`); `outer o g f` is the CORRELATED `s.g o t.f` (PostgreSQL's operator:
UNKNOWN when either side is NULL); Kleene AND; `tt` the empty AND. -/
inductive CX
  | base (e : SX)
  | outer (o : XO) (g f : Fld)
  | and (a b : CX)
  | tt

/-- PostgreSQL's order on two values of one type: integers and instants as numbers, and strings too (text is ordered:
the collation is modelled by the code), where Go's `cmpV` says FALSE. Two kinds: PostgreSQL does not plan the query
(`sqlTyOK`); the value here is never read under `wt`. -/
def sqlOrd (o : Op) : V → V → Bool
  | .int a, .int b => o.eval a b
  | .inst a, .inst b => o.eval a b
  | .str a, .str b => o.eval (a : ℤ) (b : ℤ)
  | _, _ => false

def sqlOp : XO → V → V → Bool
  | .eq, a, b => decide (a = b)
  | .ord o, a, b => sqlOrd o a b

/-- PostgreSQL's three-valued value of the `WHERE` on the inner row `s` for the outer row `r`. -/
def sqlCX : CX → Rec → Rec → Option Bool
  | .base e, _, s => sqlX e s
  | .outer o g f, r, s => match s g, r f with
    | some a, some b => some (sqlOp o a b)
    | _, _ => none
  | .and a b, r, s => kand (sqlCX a r s) (sqlCX b r s)
  | .tt, _, _ => some true

/-- A constant atom through the shared compiler (always compiles: `cellB_compiles`; `$actor.id` with no actor is
`cellB`'s `In []`, FALSE: sound on an allow cell, and `exists` is on allow rows only). -/
def cAtom (me : Option V) (g : Fld) (k : Cell) : CX :=
  match compileX (cellB me g k) with
  | some e => .base e
  | none => .base (.base (.isIn g []))

def compileC (me : Option V) (g : Fld) : XT → CX
  | .lit v => cAtom me g (.eq (.lit v))
  | .me => cAtom me g (.eq .me)
  | .cmp o v => cAtom me g (.cmp o v)
  | .field o f => .outer o g f

/-- The compiled subquery: `EXISTS (SELECT 1 FROM res s WHERE c₁ AND … AND cₙ)`. -/
def compileEx (me : Option V) (q : XQ) : CX := q.conds.foldr (fun c acc => .and (compileC me c.1 c.2) acc) .tt

/-- `EXISTS` keeps an inner row when its `WHERE` is TRUE (two-valued). -/
def sqlExists (st : Store) (me : Option V) (q : XQ) (r : Rec) : Bool :=
  (st q.res).any fun s => decide (sqlCX (compileEx me q) r s = some true)

/-- PostgreSQL plans the subquery only when both sides of each reference are of one declared type (`ty`; no operator
`bigint >= timestamptz`). -/
def sqlTyOK (ty : Fld → Ty) (q : XQ) : Bool :=
  q.conds.all fun c => match c.2 with
    | .field _ f => decide (ty c.1 = ty f)
    | _ => true

/-- One condition well typed on the related record `s` (L117): an ORDERED reference has both fields declared of one
`Ty`, `int` or `inst` (an order on a string is refused at save), and the values there of that `Ty`. -/
def wtC (ty : Fld → Ty) (r s : Rec) (c : Fld × XT) : Prop :=
  ∀ o f, c.2 = .field (.ord o) f →
    ty c.1 = ty f ∧ ty c.1 ≠ .str ∧ (∀ v, s c.1 = some v → v.ty = ty c.1) ∧ (∀ v, r f = some v → v.ty = ty f)

/-- The query is well typed for the record `r` on the snapshot `st` (L117): every ordered reference declared of one
`Ty`, `int` or `inst`, and the values stored on both sides of that `Ty` (PostgreSQL's typed columns; the check refuses
the rest at save). Equality needs nothing (`wt_of_eq`). -/
def wt (ty : Fld → Ty) (st : Store) (r : Rec) (q : XQ) : Prop :=
  ∀ c ∈ q.conds, ∀ o f, c.2 = .field (.ord o) f → ty c.1 = ty f ∧ ty c.1 ≠ .str ∧
    (∀ s ∈ st q.res, ∀ v, s c.1 = some v → v.ty = ty c.1) ∧ (∀ v, r f = some v → v.ty = ty f)

/-- A query with no ordered reference (every L102 query) is well typed for any types, store and record. -/
theorem wt_of_eq (ty : Fld → Ty) (st : Store) (r : Rec) (q : XQ)
    (h : ∀ c ∈ q.conds, ∀ o f, c.2 ≠ .field (.ord o) f) : wt ty st r q :=
  fun c hc o f he => absurd he (h c hc o f)

theorem sqlOrd_cmpV (o : Op) (a b : V) (hab : a.ty = b.ty) (hs : a.ty ≠ .str) :
    sqlOrd o a b = cmpV o (some a) (some b) := by
  cases a <;> cases b <;> simp_all [V.ty, sqlOrd, cmpV]

theorem cAtom_true (me : Option V) (g : Fld) (k : Cell) (hk : k ≠ .any) (r s : Rec) :
    sqlCX (cAtom me g k) r s = some true ↔ holds me k (s g) = true := by
  obtain ⟨e, he⟩ := cellB_compiles me g k
  simp only [cAtom, he, sqlCX]
  rw [sqlX_true _ e he (fun _ => []) s, cellB_check me g k _ s hk]

theorem compileC_true (ty : Fld → Ty) (me : Option V) (r s : Rec) (c : Fld × XT) (hw : wtC ty r s c) :
    sqlCX (compileC me c.1 c.2) r s = some true ↔ xmatch me r s c = true := by
  obtain ⟨g, t⟩ := c
  cases t with
  | lit v => exact cAtom_true me g (.eq (.lit v)) (by simp) r s
  | me => exact cAtom_true me g (.eq .me) (by simp) r s
  | cmp o v => exact cAtom_true me g (.cmp o v) (by simp) r s
  | field o f =>
    cases o with
    | eq =>
      simp only [compileC, sqlCX, xmatch, xcell]
      cases hs : s g <;> cases hr : r f <;> simp [sqlOp, holds, tval, eq_comm]
    | ord o =>
      obtain ⟨h1, h2, h3, h4⟩ := hw o f rfl
      rw [xmatch_ord]
      simp only [compileC, sqlCX]
      cases hs : s g with
      | none => simp [cmpV]
      | some a =>
        cases hr : r f with
        | none => cases a <;> simp [cmpV]
        | some b =>
          simp only [sqlOp, Option.some.injEq]
          rw [sqlOrd_cmpV o a b (by rw [h3 a hs, h4 b hr, h1]) (by rw [h3 a hs]; exact h2)]

theorem compileEx_true (ty : Fld → Ty) (me : Option V) (r s : Rec) :
    ∀ cs : List (Fld × XT), (∀ c ∈ cs, wtC ty r s c) →
      (sqlCX (compileEx me ⟨0, cs⟩) r s = some true ↔ cs.all (xmatch me r s) = true)
  | [], _ => by simp [compileEx, sqlCX]
  | c :: cs, hw => by
    have ih := compileEx_true ty me r s cs (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    simp only [compileEx, List.foldr_cons, sqlCX, kand_true, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [compileC_true ty me r s c (hw c List.mem_cons_self), ih]

/-- A TRUE `WHERE` makes every one of its atoms TRUE (Kleene AND), whatever the types. -/
theorem compileEx_atom (me : Option V) (r s : Rec) :
    ∀ cs : List (Fld × XT), sqlCX (compileEx me ⟨0, cs⟩) r s = some true →
      ∀ c ∈ cs, sqlCX (compileC me c.1 c.2) r s = some true
  | [], _ => by simp
  | c :: cs, h => by
    simp only [compileEx, List.foldr_cons, sqlCX, kand_true] at h
    have ih := compileEx_atom me r s cs h.2
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact h.1
    · exact ih c' hc'

/-- Rule: "the correlated subquery is the Go judgement, for every operator": for every snapshot, actor, record (NULLs
included) and `exists` cell well typed (`wt`: each ordered reference on two `int` or two `inst` fields, the values of
that type), PostgreSQL's `EXISTS (SELECT 1 FROM res s WHERE …)` with each `$record.<field>` the outer column under its
operator and each constant through the shared compiler (`sqlX_true`, `cellB_check`, hence `Compile.sql3_compile`)
answers exactly Go's `goEx`. With no ordered reference `wt` always holds (`wt_of_eq`): L102's law. -/
theorem correlated_exact (ty : Fld → Ty) (st : Store) (me : Option V) (q : XQ) (r : Rec) (hw : wt ty st r q) :
    sqlExists st me q r = goEx st me q r := by
  unfold sqlExists goEx
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have hc : ∀ c ∈ q.conds, wtC ty r s c := fun c hc o f he =>
    let h := hw c hc o f he; ⟨h.1, h.2.1, h.2.2.1 s hs, h.2.2.2⟩
  have : sqlCX (compileEx me q) r s = some true ↔ q.conds.all (xmatch me r s) = true :=
    compileEx_true ty me r s q.conds hc
  rw [decide_eq_true_iff, this]

/-- The store's answer to the `exists` columns (Tables' `Ex`): the cell on column field `i` is the query `Q i`. In Go
(a get, a write) and as the list's SQL. -/
def exGo (st : Store) (me : Option V) (Q : Fld → XQ) : Ex := fun i r => goEx st me (Q i) r
def exSql (st : Store) (me : Option V) (Q : Fld → XQ) : Ex := fun i r => sqlExists st me (Q i) r

/-- The list's SQL: the compiled `(A) AND ((D) IS FALSE)` with each `exists` atom the correlated subquery. -/
def sqlList (cat : Cat) (T : List Table) (res : Res) (st : Store) (Q : Fld → XQ) (q : Req) (r : Rec) : Bool :=
  match compile {} cat T res q with
  | some (.unless A D) => decide (sqlUnless (exSql st q.me Q) A D r = some true)
  | _ => false

/-- The filter on `r` reads the `exists` answers on `r` only. -/
theorem sqlUnless_at (e₁ e₂ : Ex) (A D : List (List At)) (r : Rec) (h : ∀ i, e₁ i r = e₂ i r) :
    sqlUnless e₁ A D r = sqlUnless e₂ A D r := by
  have ha : ∀ a, sqlAtom e₁ a r = sqlAtom e₂ a r := by intro a; cases a <;> simp [sqlAtom, h]
  have hk : ∀ k, sqlConj e₁ k r = sqlConj e₂ k r := by
    intro k; induction k with
    | nil => rfl
    | cons a k ih => simp only [sqlConj, List.foldr_cons] at ih ⊢; rw [ha, ih]
  have hd : ∀ A, sqlDisj e₁ A r = sqlDisj e₂ A r := by
    intro A; induction A with
    | nil => rfl
    | cons k A ih => simp only [sqlDisj, List.foldr_cons] at ih ⊢; rw [hk, ih]
  unfold sqlUnless; rw [hd, hd]

/-- Rule: "a list with a record-referenced `exists` keeps exactly the records a get through the same Rule allows":
for every catalogue, tables, request, snapshot and record (NULLs included) whose queries are well typed (`wt`, always
true without an ordered reference), the list's SQL (the compiled `unless`, its `exists` atoms correlated) keeps `r`
exactly when Go's judgement `ans` with the same cells allows it; by `ans_iff` that is `admits`, the meaning on sets.
Built on `correlated_exact` and `unless_faithful`. -/
theorem correlated_list (ty : Fld → Ty) (cat : Cat) (T : List Table) (res : Res) (st : Store) (Q : Fld → XQ) (q : Req)
    (r : Rec) (hw : ∀ i, wt ty st r (Q i)) :
    sqlList cat T res st Q q r = ans {} cat T res (exGo st q.me Q) q r := by
  have hx : ∀ i, exSql st q.me Q i r = exGo st q.me Q i r := fun i => correlated_exact ty st q.me (Q i) r (hw i)
  unfold sqlList ans
  cases h : compile {} cat T res q with
  | none => rfl
  | some o =>
    rcases o with _ | ⟨A, D⟩
    · rfl
    · obtain ⟨hA, hD⟩ := actor_unknown_folded cat T res q A D h
      simp only [sqlUnless_at _ _ A D r hx, goOut]
      by_cases hu : goDisj (exGo st q.me Q) A r = true ∧ goDisjF (exGo st q.me Q) D r = false
      · simp [(unless_faithful _ A D r hA hD).2 hu, hu.1, hu.2]
      · have : ¬ sqlUnless (exGo st q.me Q) A D r = some true := fun h' => hu ((unless_faithful _ A D r hA hD).1 h')
        simp only [this, decide_false]
        cases h1 : goDisj (exGo st q.me Q) A r <;> cases h2 : goDisjF (exGo st q.me Q) D r <;> simp_all

/-- Rule: "a NULL on either side of a reference does not match, for every operator": a NULL record field makes the
cell FALSE in Go and in SQL whatever the store (even a related record with a NULL there), so an allow row with it does
not match; a related record with a NULL there is not matched (Go FALSE, SQL UNKNOWN) on any record. No typing needed. -/
theorem null_ref_no_match (st : Store) (me : Option V) (q : XQ) (r : Rec) (g : Fld) (o : XO) (f : Fld)
    (hc : (g, XT.field o f) ∈ q.conds) (hn : r f = none) (cat : Cat) (Q : Fld → XQ) (qq : Req) (i : Fld) (hi : Q i = q)
    (c : Cell) (ha : c ≠ .any) :
    goEx st me q r = false ∧ sqlExists st me q r = false ∧ colHolds cat (exGo st me Q) qq r (⟨.ex, i⟩, c) = false ∧
    ∀ r' s : Rec, s g = none → xmatch me r' s (g, .field o f) = false ∧ sqlCX (.outer o g f) r' s = none := by
  have hg : goEx st me q r = false := by
    simp only [goEx, List.any_eq_false, List.all_eq_true, not_forall]
    exact fun s _ => ⟨_, hc, by cases o <;> simp [xmatch, xcell, hn]⟩
  have hs : sqlExists st me q r = false := by
    simp only [sqlExists, List.any_eq_false, decide_eq_true_eq]
    intro s _ h
    have := compileEx_atom me r s q.conds h _ hc
    simp [compileC, sqlCX, hn] at this
  refine ⟨hg, hs, by simp [colHolds, ha, exGo, hi, hg], fun r' s hs' => ⟨?_, by simp [sqlCX, hs']⟩⟩
  cases o with
  | eq => cases hr : r' f <;> simp [xmatch, xcell, hr, holds, tval, hs']
  | ord o => rw [xmatch_ord, hs']; rfl

/-! ### Writes: the record values bound as constants -/

/-- A reference bound to the record's value: `eq` to the constant `lit`, an order to the constant cell `cmp o`. -/
def bindT (r : Rec) : XT → Option XT
  | .field .eq f => (r f).map .lit
  | .field (.ord o) f => (r f).map (.cmp o)
  | t => some t

/-- The conditions with every `$record.<field>` replaced by the record's value; `none` when one is NULL. -/
def bindC (r : Rec) : List (Fld × XT) → Option (List (Fld × XT))
  | [] => some []
  | c :: cs => match bindT r c.2, bindC r cs with
    | some t, some cs' => some ((c.1, t) :: cs')
    | _, _ => none

theorem bindT_xmatch (me : Option V) (r r' s : Rec) (g : Fld) (t t' : XT) (ht : bindT r t = some t') :
    (∀ o f, t' ≠ .field o f) ∧ xmatch me r' s (g, t') = xmatch me r s (g, t) := by
  cases t with
  | field o f =>
    cases o with
    | eq =>
      simp only [bindT, Option.map_eq_some_iff] at ht; obtain ⟨v, hv, rfl⟩ := ht
      exact ⟨by simp, by simp [xmatch, xcell, hv]⟩
    | ord o =>
      simp only [bindT, Option.map_eq_some_iff] at ht; obtain ⟨v, hv, rfl⟩ := ht
      exact ⟨by simp, by simp [xmatch, xcell, hv]⟩
  | lit v => simp [bindT] at ht; subst ht; exact ⟨by simp, rfl⟩
  | me => simp [bindT] at ht; subst ht; exact ⟨by simp, rfl⟩
  | cmp o v => simp [bindT] at ht; subst ht; exact ⟨by simp, rfl⟩

theorem bindC_some (me : Option V) (r : Rec) :
    ∀ (cs cs' : List (Fld × XT)), bindC r cs = some cs' →
      (∀ c ∈ cs', ∀ o f, c.2 ≠ .field o f) ∧ ∀ s r', cs'.all (xmatch me r' s) = cs.all (xmatch me r s)
  | [], cs', h => by simp [bindC] at h; subst h; simp
  | c :: cs, cs', h => by
    obtain ⟨g, t⟩ := c
    simp only [bindC] at h
    split at h
    · rename_i t' cs'' ht hcs
      cases h
      obtain ⟨h1, h2⟩ := bindC_some me r cs cs'' hcs
      refine ⟨fun c hc o f => ?_, fun s r' => ?_⟩
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact (bindT_xmatch me r r r g t t' ht).1 o f
        · exact h1 c hc o f
      · simp only [List.all_cons, h2 s r', (bindT_xmatch me r r' s g t t' ht).2]
    · cases h

theorem bindC_none (me : Option V) (r s : Rec) :
    ∀ cs : List (Fld × XT), bindC r cs = none → cs.all (xmatch me r s) = false
  | [], h => by simp [bindC] at h
  | c :: cs, h => by
    obtain ⟨g, t⟩ := c
    simp only [bindC] at h
    simp only [List.all_cons, Bool.and_eq_false_iff]
    split at h
    · cases h
    · rename_i hn
      cases ht : bindT r t with
      | none =>
        left
        cases t with
        | field o f =>
          cases o <;> simp only [bindT, Option.map_eq_none_iff] at ht <;> simp [xmatch, xcell, ht]
        | _ => simp [bindT] at ht
      | some t' =>
        right; cases hc : bindC r cs with
        | none => exact bindC_none me r s cs hc
        | some cs' => exact (hn t' cs' ht hc).elim

/-- Rule: "a write judges the cell with the record's values bound as constants, for every operator": `bindC` turns
the reference `(g, o, field f)` into the constant cell `g o r.f` (`lit` for `eq`, `cmp o` for an order); when no
referenced field is NULL the bound query refers to no record field, answers for any record what the cell answers on
`r` (Go), and its plain (uncorrelated) SQL subquery answers the same, with no typing hypothesis (the shared compiler's
`cmp` is `cmpV`); when one is NULL the cell does not match. With `wt` the correlated cell answers the same too
(`correlated_exact`). Go runs it inside the write's SERIALIZABLE transaction, on the snapshot `st` the write reads
(World). -/
theorem exists_bound_on_write (st : Store) (me : Option V) (q : XQ) (r : Rec) :
    (∀ o f v, r f = some v → bindT r (.field (.ord o) f) = some (.cmp o v) ∧ bindT r (.field .eq f) = some (.lit v)) ∧
    (∀ cs, bindC r q.conds = some cs → (∀ c ∈ cs, ∀ o f, c.2 ≠ .field o f) ∧
      ∀ r', goEx st me ⟨q.res, cs⟩ r' = goEx st me q r ∧ sqlExists st me ⟨q.res, cs⟩ r' = goEx st me q r) ∧
    (bindC r q.conds = none → goEx st me q r = false) := by
  refine ⟨fun o f v hv => by simp [bindT, hv], fun cs h => ⟨(bindC_some me r _ _ h).1, fun r' => ?_⟩, fun h => ?_⟩
  · have hg : goEx st me ⟨q.res, cs⟩ r' = goEx st me q r := by
      simp only [goEx, (bindC_some me r _ _ h).2]
    refine ⟨hg, ?_⟩
    rw [correlated_exact (fun _ => .int) st me _ r' (wt_of_eq _ _ _ _ fun c hc o f => (bindC_some me r _ _ h).1 c hc _ f),
      hg]
  · simp only [goEx, List.any_eq_false]
    intro s _; simp [bindC_none me r s _ h]

/-- Rule (bounds): "a record reference counts as one condition, whatever its operator": the compiled `WHERE` has
exactly one atom per condition, a reference included, and no subquery of its own (`CX` has none), so the existing
limits (64 conditions, depth 4, 2 `exists` per table: L94's `check`) count it as they count a constant. -/
def CX.size : CX → Nat
  | .base _ => 1
  | .outer .. => 1
  | .and a b => a.size + b.size
  | .tt => 0

theorem ref_one_condition (me : Option V) (q : XQ) :
    (compileEx me q).size = q.conds.length ∧ ∀ g t, (compileC me g t).size = 1 := by
  have h1 : ∀ g t, (compileC me g t).size = 1 := by
    intro g t; cases t <;> simp only [compileC, cAtom] <;> (try split) <;> rfl
  refine ⟨?_, h1⟩
  obtain ⟨res, cs⟩ := q
  simp only [compileEx]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, CX.size, h1, ih, List.length_cons]; omega


/-- The deny side reads no data, a record-referenced `exists` included: `exists` stays on ALLOW rows (`rowOK`
unchanged: on a deny row it closes the resource, `unknown_name_denies`), so the compiled deny part answers the same on
any two snapshots. An instance of `deny_reads_no_data` at the correlated stores. -/
theorem deny_reads_no_record (cat : Cat) (T : List Table) (res : Res) (q : Req) (A D : List (List At))
    (h : compile {} cat T res q = some (.unless A D)) (st st' : Store) (Q Q' : Fld → XQ) (r : Rec) :
    goDisjF (exGo st q.me Q) D r = goDisjF (exGo st' q.me Q') D r ∧
    sqlDisj (exSql st q.me Q) D r = sqlDisj (exSql st' q.me Q') D r :=
  ⟨(deny_reads_no_data cat T res q A D h _ _ r).1, (deny_reads_no_data cat T res q A D h _ _ r).2⟩

/-! ### Which record each operation judges -/

inductive WOp
  | list
  | get
  | create
  | update
  | delete
  deriving DecidableEq

/-- The records a request judges (`o` the stored record, `n` the new values): list and get the candidate row, create
the NEW record, update BOTH the new and the old, delete the old (patch, moves, restore, batches: World). -/
def judged : WOp → Rec → Rec → List Rec
  | .list, o, _ => [o]
  | .get, o, _ => [o]
  | .create, _, n => [n]
  | .update, o, n => [n, o]
  | .delete, o, _ => [o]

/-- A request passes when the Rule allows every record it judges (`j`: z0's is `judged`). -/
def allowedOp (j : WOp → Rec → Rec → List Rec) (cat : Cat) (T : List Table) (res : Res) (st : Store)
    (Q : Fld → XQ) (q : Req) (op : WOp) (o n : Rec) : Bool :=
  (j op o n).all fun r => ans {} cat T res (exGo st q.me Q) q r

/-- Rule: "which record each operation judges": an update passes only when the Rule allows the new values AND the old
record; a create reads only the new, a delete only the old; a get judges the candidate as the list's SQL keeps it
(`correlated_list`, its queries well typed on the candidate). Definitional on `judged` except the list half; the
content is in its controls `update_checks_new_only`, `update_checks_old_only` and `wrong_record_judged`. Patch, named
moves, restore and batches are World items (the module docstring). -/
theorem which_record (ty : Fld → Ty) (cat : Cat) (T : List Table) (res : Res) (st : Store) (Q : Fld → XQ) (q : Req)
    (o n : Rec) (hw : ∀ i, wt ty st o (Q i)) :
    allowedOp judged cat T res st Q q .update o n =
      (ans {} cat T res (exGo st q.me Q) q n && ans {} cat T res (exGo st q.me Q) q o) ∧
    allowedOp judged cat T res st Q q .create o n = ans {} cat T res (exGo st q.me Q) q n ∧
    allowedOp judged cat T res st Q q .delete o n = ans {} cat T res (exGo st q.me Q) q o ∧
    allowedOp judged cat T res st Q q .get o n = sqlList cat T res st Q q o ∧
    allowedOp judged cat T res st Q q .list o n = sqlList cat T res st Q q o := by
  simp [allowedOp, judged, correlated_list ty _ _ _ st Q q o hw]


/-! ### The instance `z0/team` with the record reference (examples/memberships) -/

def docRes : Res := 8
def memRes : Res := 9
def teamF : Fld := 20
def mTeam : Fld := 21
def mUser : Fld := 22
def mActive : Fld := 23
def mRole : Fld := 24
def teamA : V := .str 70
def teamB : V := .str 71
def sManager : V := .str 72
def sMember : V := .str 73
def sUpdate : V := .str 84
def sDelete : V := .str 85
def sRestore : V := .str 86

/-- `membership: {team_id: {"ref":"$record.team_id"}, user: {"ref":"$actor.id"}, active: true}`. -/
def qMember : XQ := ⟨memRes, [(mTeam, .field .eq teamF), (mUser, .me), (mActive, .lit (bv true))]⟩
/-- The same with `role: manager`. -/
def qManager : XQ := ⟨memRes, qMember.conds ++ [(mRole, .lit sManager)]⟩
def Qteam : Fld → XQ := fun i => if i = 1 then qManager else qMember
def cMember : Col := ⟨.ex, 0⟩
def cManager : Col := ⟨.ex, 1⟩
/-- An `exists` cell that is not `-`: "the query holds". -/
def isT : Cell := .eq (.lit (bv true))
def rMembers : Row := { cells := [(cAct, .isIn [sGet, sList, sCreate, sUpdate, sPatch]), (cMember, isT)], eff := .allow }
def rManagers : Row := { cells := [(cAct, .isIn [sDelete, sRestore]), (cManager, isT)], eff := .allow }
def teamT : List Table := [{ res := docRes, rows := [rMembers, rManagers] }]

def doc (t : Option V) : Rec := fun i => if i = teamF then t else none
def mem (t : Option V) (p : V) (act : Bool) (role : V) : Rec := fun i =>
  if i = mTeam then t else if i = mUser then some p else if i = mActive then some (bv act)
  else if i = mRole then some role else none
/-- Mona a member of A, Clara a manager of A, Bob a member of B, Ada an INACTIVE member of B. -/
def stT : Store := fun res => if res = memRes then
  [mem (some teamA) mona true sMember, mem (some teamA) clara true sManager, mem (some teamB) sBob true sMember,
   mem (some teamB) ada false sMember] else []

def teamAns (who act : V) (r : Rec) : Bool := ans {} catAll teamT docRes (exGo stT (some who) Qteam) (rq act who) r
def teamOp (j : WOp → Rec → Rec → List Rec) (who act : V) (op : WOp) (o n : Rec) : Bool :=
  allowedOp j catAll teamT docRes stT Qteam (rq act who) op o n

/-- Non-vacuity (`z0/team`, examples/memberships' rule): "Mona reads A's doc, not B's nor a team-less one; Ada, an
inactive member of B, reads nothing of B; Clara (manager of A) deletes A's doc, Mona does not; the list's correlated
SQL keeps A's doc for Mona and drops B's; Mona edits A's doc within A; neither Mona nor Bob moves it from A to B". -/
theorem ex_team :
    teamAns mona sGet (doc (some teamA)) = true ∧ teamAns mona sGet (doc (some teamB)) = false ∧
    teamAns mona sGet (doc none) = false ∧ teamAns ada sGet (doc (some teamB)) = false ∧
    teamAns clara sDelete (doc (some teamA)) = true ∧ teamAns mona sDelete (doc (some teamA)) = false ∧
    sqlList catAll teamT docRes stT Qteam (rq sList mona) (doc (some teamA)) = true ∧
    sqlList catAll teamT docRes stT Qteam (rq sList mona) (doc (some teamB)) = false ∧
    teamOp judged mona sUpdate .update (doc (some teamA)) (doc (some teamA)) = true ∧
    teamOp judged mona sUpdate .update (doc (some teamA)) (doc (some teamB)) = false ∧
    teamOp judged sBob sUpdate .update (doc (some teamA)) (doc (some teamB)) = false := by
  decide

def judgedNew : WOp → Rec → Rec → List Rec
  | .update, _, n => [n]
  | op, o, n => judged op o n
def judgedOld : WOp → Rec → Rec → List Rec
  | .update, o, _ => [o]
  | op, o, n => judged op o n

/-- Control (`which_record`): "an update judged on the NEW values only lets Bob (a member of B) move A's doc, which
he could not see, out of A into B"; z0 refuses it. -/
theorem update_checks_new_only :
    teamOp judgedNew sBob sUpdate .update (doc (some teamA)) (doc (some teamB)) = true ∧
    teamAns sBob sGet (doc (some teamA)) = false ∧
    teamOp judged sBob sUpdate .update (doc (some teamA)) (doc (some teamB)) = false := by
  decide

/-- Control (`which_record`): "an update judged on the OLD record only lets Mona move A's doc into B, a team she is
not in"; z0 refuses it. -/
theorem update_checks_old_only :
    teamOp judgedOld mona sUpdate .update (doc (some teamA)) (doc (some teamB)) = true ∧
    teamOp judged mona sUpdate .update (doc (some teamA)) (doc (some teamB)) = false := by
  decide

/-- `judged` with the records of ONE operation replaced (a wrong record judged). -/
def judgedAt (op : WOp) (f : Rec → Rec → List Rec) : WOp → Rec → Rec → List Rec :=
  fun op' o n => if op' = op then f o n else judged op' o n

/-- Controls (`which_record`'s create, delete and get halves): "a create judged on no record lets Bob (a member of B)
create a doc in A, and judged on the (empty) old record refuses Mona's create in her own team A; a delete judged on the
request's values lets Clara (manager of A) delete B's doc by naming A; a get judged on the request's values lets Mona
read B's doc by naming A"; z0's `judged` gives the opposite each time. -/
theorem wrong_record_judged :
    teamOp (judgedAt .create fun _ _ => []) sBob sCreate .create (doc none) (doc (some teamA)) = true ∧
    teamOp judged sBob sCreate .create (doc none) (doc (some teamA)) = false ∧
    teamOp (judgedAt .create fun o _ => [o]) mona sCreate .create (doc none) (doc (some teamA)) = false ∧
    teamOp judged mona sCreate .create (doc none) (doc (some teamA)) = true ∧
    teamOp (judgedAt .delete fun _ n => [n]) clara sDelete .delete (doc (some teamB)) (doc (some teamA)) = true ∧
    teamOp judged clara sDelete .delete (doc (some teamB)) (doc (some teamA)) = false ∧
    teamOp (judgedAt .get fun _ n => [n]) mona sGet .get (doc (some teamB)) (doc (some teamA)) = true ∧
    teamOp judged mona sGet .get (doc (some teamB)) (doc (some teamA)) = false := by
  decide

/-- A Go judgement where NULL equals NULL (Go's `==` on two absent values, SQL `IS NOT DISTINCT FROM`). -/
def goExNaive (st : Store) (me : Option V) (q : XQ) (r : Rec) : Bool :=
  (st q.res).any fun s => q.conds.all fun c => decide (s c.1 = xval me r c.2)

/-- A membership of Mona with NO team. -/
def stNull : Store := fun res => if res = memRes then [mem none mona true sMember] else []

/-- Control (`null_ref_no_match`): "with NULL matching NULL, Mona's team-less membership gives her EVERY team-less
doc"; z0's Go and the correlated SQL give her none. -/
theorem null_ref_matches :
    (∀ r : Rec, r teamF = none → goExNaive stNull (some mona) qMember r = true) ∧
    goEx stNull (some mona) qMember (doc none) = false ∧ sqlExists stNull (some mona) qMember (doc none) = false := by
  refine ⟨fun r hr => ?_, by decide, by decide⟩
  simp [goExNaive, stNull, qMember, xval, mem, hr, mTeam, mUser, mActive, memRes]

/-! ### The instance examples/relations: the edge's target belongs to the record's company -/

def jobRes : Res := 10
def clientRes : Res := 11
def jCompany : Fld := 30
def jClient : Fld := 31
def acme : V := .str 74
def beta : V := .str 75
def client (id c : V) : Rec := fun i => if i = 0 then some id else if i = jCompany then some c else none
def stR : Store := fun res => if res = clientRes then [client (.str 90) acme, client (.str 91) beta] else []
/-- `client: {id: {"ref":"$record.client_id"}, company: {"ref":"$record.company"}}`: the target the edge names is of
the record's company. -/
def qClient : XQ := ⟨clientRes, [(0, .field .eq jClient), (jCompany, .field .eq jCompany)]⟩
def cTarget : Col := ⟨.ex, 2⟩
def cComp : Col := ⟨.own, jCompany⟩
def rReadOf (who : V) (cs : List V) : Row :=
  { cells := [(cAct, .isIn [sGet, sList, sDelete]), (cWho, .eq (.lit who)), (cComp, .isIn cs)], eff := .allow }
def rWriteOf (who : V) (cs : List V) : Row :=
  { cells := [(cAct, .isIn [sCreate, sUpdate, sPatch]), (cWho, .eq (.lit who)), (cComp, .isIn cs), (cTarget, isT)],
    eff := .allow }
/-- Ann (`mona`) in acme and beta, Bob in beta: one row pair per actor (the `Member` map as data). -/
def jobT (target : Bool) : List Table := [{ res := jobRes, rows :=
  [rReadOf mona [acme, beta], rReadOf sBob [beta]] ++
  if target then [rWriteOf mona [acme, beta], rWriteOf sBob [beta]] else
    [{ rWriteOf mona [acme, beta] with cells := (rWriteOf mona [acme, beta]).cells.take 3 },
     { rWriteOf sBob [beta] with cells := (rWriteOf sBob [beta]).cells.take 3 }] }]
def job (c cl : V) : Rec := fun i => if i = jCompany then some c else if i = jClient then some cl else none
def jobAns (target : Bool) (who act : V) (r : Rec) : Bool :=
  ans {} catAll (jobT target) jobRes (exGo stR (some who) (fun _ => qClient)) (rq act who) r

/-- Non-vacuity (examples/relations' `Job`): "Ann creates an acme job for acme's client, not for beta's client; Bob
creates no acme job; Ann reads a beta job"; control: "without the target cell Ann creates an acme job whose client
is beta's". -/
theorem ex_relations :
    jobAns true mona sCreate (job acme (.str 90)) = true ∧ jobAns true mona sCreate (job acme (.str 91)) = false ∧
    jobAns true sBob sCreate (job acme (.str 90)) = false ∧ jobAns true mona sGet (job beta (.str 91)) = true ∧
    jobAns false mona sCreate (job acme (.str 91)) = true := by
  decide

/-! ### Ordered references (L117): `approval_limit gte $record.amount` -/

def seatRes : Res := 12
def sRoleF : Fld := 40
def sLimitF : Fld := 41
def amountF : Fld := 42
/-- A seat (membership) of role `role` with the approval limit `lim`. -/
def seat (role : V) (lim : Option V) : Rec := fun i => if i = sRoleF then some role else if i = sLimitF then lim else none
/-- The judged record: an invoice of amount `a`. -/
def inv (a : Option V) : Rec := fun i => if i = amountF then a else none
/-- `seat: {role: manager, approval_limit: {"gte"|…: {"ref":"$record.amount"}}}` (rule 3 of the policy spike). -/
def qLimit (o : Op) : XQ := ⟨seatRes, [(sRoleF, .lit sManager), (sLimitF, .field (.ord o) amountF)]⟩
def stLim (lim : Option V) : Store := fun res => if res = seatRes then [seat sManager lim] else []
/-- The declared types: the limit and the amount are integers. -/
def tyLim : Fld → Ty := fun i => if i = sRoleF then .str else .int

/-- The hypothesis `wt` holds on the instance: integer limit and amount (NULLs allowed), for every operator. -/
theorem wt_limit (o : Op) (lim a : Option V) (hl : ∀ v, lim = some v → v.ty = .int) (ha : ∀ v, a = some v → v.ty = .int) :
    wt tyLim (stLim lim) (inv a) (qLimit o) := by
  intro c hc o' f he
  simp only [qLimit, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · cases he
  · cases he
    refine ⟨rfl, by simp [tyLim, sLimitF, sRoleF], fun s hs v hv => ?_, fun v hv => ?_⟩
    · simp only [stLim, qLimit, seatRes, ite_true, List.mem_singleton] at hs; subst hs
      exact hl v (by simpa [seat, sRoleF, sLimitF] using hv)
    · exact ha v (by simpa [inv] using hv)

/-- Non-vacuity (`correlated_exact` at an order, rule 3): "a manager seat with limit 750 approves an amount of 500 and
not 1000; at 750 `gte` holds and `gt` does not; a NULL limit or a NULL amount approves nothing"; Go and the correlated
SQL give each answer, and `wt` holds on each. -/
theorem ex_limit :
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 500))) = true ∧
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 1000))) = false ∧
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 750))) = true ∧
    goEx (stLim (some (.int 750))) none (qLimit .gt) (inv (some (.int 750))) = false ∧
    goEx (stLim none) none (qLimit .ge) (inv (some (.int 500))) = false ∧
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv none) = false ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 500))) = true ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 1000))) = false ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 750))) = true ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .gt) (inv (some (.int 750))) = false ∧
    sqlExists (stLim none) none (qLimit .ge) (inv (some (.int 500))) = false ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .ge) (inv none) = false ∧
    wt tyLim (stLim (some (.int 750))) (inv (some (.int 500))) (qLimit .ge) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, wt_limit _ _ _ ?_ ?_⟩ <;> rintro v ⟨⟩ <;> rfl

/-- The reference compiled the wrong way round: `t.f o s.g` (the record's field on the LEFT), the other atoms as z0
compiles them. -/
def sqlFlip (st : Store) (me : Option V) (q : XQ) (r : Rec) : Bool :=
  (st q.res).any fun s => q.conds.all fun c => match c.2 with
    | .field o f => match r f, s c.1 with
      | some a, some b => sqlOp o a b
      | _, _ => false
    | t => decide (sqlCX (compileC me c.1 t) r s = some true)

/-- Control (`correlated_exact`, the side of the operands): "compiling `s.limit >= t.amount` as `t.amount >= s.limit`
refuses the 500 invoice the 750 manager may approve", well typed (`wt` holds): only the side differs. -/
theorem flipped_cmp_disagrees :
    sqlFlip (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 500))) = false ∧
    sqlExists (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 500))) = true ∧
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.int 500))) = true ∧
    wt tyLim (stLim (some (.int 750))) (inv (some (.int 500))) (qLimit .ge) :=
  ⟨by decide, by decide, by decide, ex_limit.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Control (`wt`, no order on a string): "two strings, PostgreSQL orders them (`'b' > 'a'`), Go's `cmpV` says FALSE":
the list keeps the record, the get refuses it; and no declared types make it well typed (the check refuses an order on
a string at save). -/
theorem str_order_disagrees :
    sqlExists (stLim (some (.str 2))) none (qLimit .gt) (inv (some (.str 1))) = true ∧
    goEx (stLim (some (.str 2))) none (qLimit .gt) (inv (some (.str 1))) = false ∧
    ∀ ty, ¬ wt ty (stLim (some (.str 2))) (inv (some (.str 1))) (qLimit .gt) := by
  refine ⟨by decide, by decide, fun ty hw => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := hw (sLimitF, .field (.ord .gt) amountF) (by simp [qLimit]) .gt amountF rfl
  exact h2 (h3 (seat sManager (some (.str 2))) (by simp [stLim, qLimit]) (.str 2) (by simp [seat, sRoleF, sLimitF])).symm

def tyMix : Fld → Ty := fun i => if i = amountF then .inst else if i = sRoleF then .str else .int

/-- Control (`wt`, one type on both sides): "an integer limit against an instant amount: PostgreSQL does not plan the
query (no `bigint >= timestamptz`: the list fails) while Go's `cmpV` answers FALSE (the get refuses)"; `wt` excludes it. -/
theorem mixed_ty_disagrees :
    sqlTyOK tyMix (qLimit .ge) = false ∧
    goEx (stLim (some (.int 750))) none (qLimit .ge) (inv (some (.inst 500))) = false ∧
    ¬ wt tyMix (stLim (some (.int 750))) (inv (some (.inst 500))) (qLimit .ge) := by
  refine ⟨by decide, by decide, fun hw => ?_⟩
  have := (hw (sLimitF, .field (.ord .ge) amountF) (by simp [qLimit]) .ge amountF rfl).1
  exact absurd this (by decide)

/-! ## 3. The two small gaps -/

/-- Rule: "`in` on `$actor.id` (a finite constant list) is exactly an OR of `eq`": allowed as a cell; on an allow row
it holds, and on a deny row it fires, exactly when one of the `eq` cells would, NULL (no actor) included: no actor
matches no allow and fires every non-empty deny, like `eq`. -/
theorem in_actor_exact (me : Option V) (vs : List V) (x : Option V) :
    holds me (.isIn vs) x = vs.any (fun v => holds me (.eq (.lit v)) x) ∧
    fires3 me (.isIn vs) x = vs.any (fun v => fires3 me (.eq (.lit v)) x) := by
  constructor
  · cases x <;> simp [holds, tval] <;> rw [Bool.eq_iff_iff] <;> simp [List.any_eq_true]
  · cases x with
    | none => cases vs <;> simp [fires3, h3, tval]
    | some y =>
      by_cases hv : vs = []
      · subst hv; simp [fires3, h3]
      · simp [fires3, h3, tval, hv]; rw [Bool.eq_iff_iff]; simp [List.any_eq_true]

/-- flow's seed collapsed: one `in` row in place of one row per actor. -/
def rPayIn : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .isIn [mona, clara])], eff := .allow }
def rPayMona : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .eq (.lit mona))], eff := .allow }
def rPayClara : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .eq (.lit clara))], eff := .allow }
def rNoIn : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .isIn [ada])], eff := .deny }
def rNoEq : Row := { cells := [(cAct, .eq (.lit sPay)), (cWho, .eq (.lit ada))], eff := .deny }

/-- Non-vacuity and control of `in_actor_exact`: "one `in` row answers as the rows per actor, the anonymous
included; a deny `in` fires on the anonymous like a deny `eq`; an empty `in` is refused at save (`cellNonempty`)". -/
theorem in_actor_rows :
    (∀ who : Option V, ans {} catAll [{ res := 1, rows := [rPayIn] }, { res := 1, rows := [rNoIn] }] 1 noEx
        { f := fun i => if i = 0 then some sPay else if i = 2 then who else none } (ord none) =
      ans {} catAll [{ res := 1, rows := [rPayMona, rPayClara] }, { res := 1, rows := [rNoEq] }] 1 noEx
        { f := fun i => if i = 0 then some sPay else if i = 2 then who else none } (ord none)) ∧
    ans {} catAll [{ res := 1, rows := [rPayIn] }] 1 noEx (rq sPay clara) (ord none) = true ∧
    ans {} catAll [{ res := 1, rows := [rPayIn] }] 1 noEx (rq sPay ada) (ord none) = false ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, { res := 1, rows := [rNoIn] }] 1 noEx rqAnon (ord none) = false ∧
    cellNonempty none (.isIn []) = false := by
  refine ⟨fun who => ?_, by decide, by decide, by decide, by decide⟩
  rcases who with _ | v
  · decide
  · by_cases h1 : v = mona
    · subst h1; decide
    · by_cases h2 : v = clara
      · subst h2; decide
      · by_cases hc3 : v = ada
        · subst hc3; decide
        · simp [ans, compile, valid, tOK, rowOK, cellOK, live, outOf, keptA, keptD, reqOK, reqFiresRow, reqPart,
            reqPartF, reqCell, reqFires, fieldsOK, recAtoms, atomsOf, catAll, rPayIn, rPayMona, rPayClara, rNoIn, rNoEq,
            cAct, cWho, holds, tval, expand, fires3, h3, h1, h2, hc3, cellNonempty, sugarOK, usesW, goOut, goDisj,
            goDisjF, unkMe, Req.me, actorF, nf, nfC, nonempty]

/-- `col <> v` on an OPEN column, as Go judges it on an allow row (a NULL does not match) and on a deny row (a NULL
fires). -/
def holdsNe (v : V) : Option V → Bool
  | some y => decide (y ≠ v)
  | none => false
def firesNe (v : V) : Option V → Bool
  | some y => decide (y ≠ v)
  | none => true

/-- Side result, NOT WIRED (the engine refuses `ne` on an open column: `ne_on_open_domain`): PostgreSQL's
`col <> v` (Compile's `NOT (col = v)`, `sql3`) is TRUE exactly when `holdsNe` holds, FALSE exactly when `firesNe`
does not fire; a NULL fails the allow and fires the deny. `v` is a constant; `ne $actor.id` is not modelled. -/
theorem ne_open_exact (f : Fld) (v : V) (r : Rec) :
    (Compile.sql3 (.not (.eq f (enc v))) (encRec r) = some true ↔ holdsNe v (r f) = true) ∧
    (Compile.sql3 (.not (.eq f (enc v))) (encRec r) = some false ↔ firesNe v (r f) = false) ∧
    (r f = none → holdsNe v (r f) = false ∧ firesNe v (r f) = true) := by
  refine ⟨?_, ?_, fun h => by simp [h, holdsNe, firesNe]⟩ <;>
    cases h : r f <;> simp [Compile.sql3, encRec, h, holdsNe, firesNe, enc_inj.eq_iff]

/-! ### The filter with `ne` atoms: `(A) AND ((D) IS FALSE)` over any atoms judged three-valued -/

section Generic
variable {α : Type} (sq : α → Rec → Option Bool) (go goF : α → Rec → Bool) (P : α → Prop)

def gConj (k : List α) (r : Rec) : Option Bool := k.foldr (fun a acc => kand (sq a r) acc) (some true)
def gDisj (A : List (List α)) (r : Rec) : Option Bool := A.foldr (fun k acc => kor (gConj sq k r) acc) (some false)
def gUnless (A D : List (List α)) (r : Rec) : Option Bool :=
  kand (gDisj sq A r) (some (decide (gDisj sq D r = some false)))

variable {sq go goF P}

theorem gConj_true (hT : ∀ a, P a → ∀ r, sq a r = some true ↔ go a r = true) (r : Rec) :
    ∀ k : List α, (∀ a ∈ k, P a) → (gConj sq k r = some true ↔ k.all (go · r) = true)
  | [], _ => by simp [gConj]
  | a :: k, hp => by
    have ih := gConj_true hT r k (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simp only [gConj, List.foldr_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [kand_true, hT a (hp a List.mem_cons_self) r, ih]

theorem gConj_false (hF : ∀ a, P a → ∀ r, sq a r = some false ↔ goF a r = false) (r : Rec) :
    ∀ k : List α, (∀ a ∈ k, P a) → (gConj sq k r = some false ↔ k.all (goF · r) = false)
  | [], _ => by simp [gConj]
  | a :: k, hp => by
    have ih := gConj_false hF r k (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simp only [gConj, List.foldr_cons, List.all_cons] at ih ⊢
    rw [kand_false, hF a (hp a List.mem_cons_self) r, ih, Bool.and_eq_false_iff]

theorem gDisj_true (hT : ∀ a, P a → ∀ r, sq a r = some true ↔ go a r = true) (r : Rec) :
    ∀ A : List (List α), (∀ k ∈ A, ∀ a ∈ k, P a) → (gDisj sq A r = some true ↔ A.any (fun k => k.all (go · r)) = true)
  | [], _ => by simp [gDisj]
  | k :: A, hp => by
    have ih := gDisj_true hT r A (fun k' hk => hp k' (List.mem_cons_of_mem _ hk))
    simp only [gDisj, List.foldr_cons, List.any_cons, Bool.or_eq_true] at ih ⊢
    rw [kor_true, gConj_true hT r k (hp k List.mem_cons_self), ih]

theorem gDisj_false (hF : ∀ a, P a → ∀ r, sq a r = some false ↔ goF a r = false) (r : Rec) :
    ∀ D : List (List α), (∀ k ∈ D, ∀ a ∈ k, P a) → (gDisj sq D r = some false ↔ D.any (fun k => k.all (goF · r)) = false)
  | [], _ => by simp [gDisj]
  | k :: D, hp => by
    have ih := gDisj_false hF r D (fun k' hk => hp k' (List.mem_cons_of_mem _ hk))
    simp only [gDisj, List.foldr_cons, List.any_cons] at ih ⊢
    rw [kor_false, gConj_false hF r k (hp k List.mem_cons_self), ih, Bool.or_eq_false_iff]

/-- `unless_faithful` for ANY atoms whose SQL is their three-valued value (TRUE: Go's allow; FALSE: Go's deny does
not fire). -/
theorem g_unless_faithful (hT : ∀ a, P a → ∀ r, sq a r = some true ↔ go a r = true)
    (hF : ∀ a, P a → ∀ r, sq a r = some false ↔ goF a r = false) (A D : List (List α)) (r : Rec)
    (hA : ∀ k ∈ A, ∀ a ∈ k, P a) (hD : ∀ k ∈ D, ∀ a ∈ k, P a) :
    gUnless sq A D r = some true ↔
      A.any (fun k => k.all (go · r)) = true ∧ D.any (fun k => k.all (goF · r)) = false := by
  simp only [gUnless, kand_true, gDisj_true hT r A hA, Option.some.injEq, decide_eq_true_eq, gDisj_false hF r D hD]

end Generic

/-- A compiled atom of Tables, or `col <> v` on an open column. -/
inductive NA
  | t (a : At)
  | ne (f : Fld) (v : V)

def sqlNA (ex : Ex) : NA → Rec → Option Bool
  | .t a, r => sqlAtom ex a r
  | .ne f v, r => Compile.sql3 (.not (.eq f (enc v))) (encRec r)
def goNA (ex : Ex) : NA → Rec → Bool
  | .t a, r => goAtom ex a r
  | .ne f v, r => holdsNe v (r f)
def goNAF (ex : Ex) : NA → Rec → Bool
  | .t a, r => goAtomF ex a r
  | .ne f v, r => firesNe v (r f)
def NA.bound : NA → Prop
  | .t a => a.bound = true
  | .ne .. => True

/-- Side result, NOT WIRED (no bridge from `NA` to Tables' `Cell`, `compile` or `ans`; the engine refuses `ne` on an
open column): for every OR-of-ANDs of Tables' bound atoms and `<>` atoms and every record, NULLs included,
`(A) AND ((D) IS FALSE)` keeps exactly what `goNA`/`goNAF` keep. By `sqlAtom_true`/`sqlAtom_false` and
`ne_open_exact`. -/
theorem ne_open_unless (ex : Ex) (A D : List (List NA)) (r : Rec) (hA : ∀ k ∈ A, ∀ a ∈ k, a.bound)
    (hD : ∀ k ∈ D, ∀ a ∈ k, a.bound) :
    gUnless (sqlNA ex) A D r = some true ↔
      A.any (fun k => k.all (goNA ex · r)) = true ∧ D.any (fun k => k.all (goNAF ex · r)) = false := by
  refine g_unless_faithful (P := NA.bound) (fun a ha r => ?_) (fun a ha r => ?_) A D r hA hD
  · cases a with
    | t a => exact sqlAtom_true ex a r ha
    | ne f v => exact (ne_open_exact f v r).1
  · cases a with
    | t a => exact sqlAtom_false ex a r ha
    | ne f v => exact (ne_open_exact f v r).2.1

def cRegion : Fld := 25
def north : V := .str 76
def regRec (x : Option V) : Rec := fun i => if i = cRegion then x else none

/-- Side result, NOT WIRED. Non-vacuity and control (`ne_open_unless`): "allow pay, deny `region <> north`: a north record passes, a south one
and one with NULL region are denied, in SQL and in Go; a Go that judges the deny `<>` two-valued (NULL does not fire)
lets the NULL-region record through, while SQL denies it". -/
theorem ne_open_witness :
    gUnless (sqlNA noEx) [[]] [[.ne cRegion north]] (regRec (some north)) = some true ∧
    gUnless (sqlNA noEx) [[]] [[.ne cRegion north]] (regRec (some (.str 77))) ≠ some true ∧
    gUnless (sqlNA noEx) [[]] [[.ne cRegion north]] (regRec none) ≠ some true ∧
    [[NA.ne cRegion north]].any (fun k => k.all (goNAF noEx · (regRec none))) = true ∧
    [[NA.ne cRegion north]].any (fun k => k.all (goNA noEx · (regRec none))) = false := by
  decide

end Z0laws.Records

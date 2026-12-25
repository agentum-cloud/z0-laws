import Z0laws.Records
import Z0laws.Cond3

/-!
# FlowAuthority: each flow is its own account; a step is one request judged once by the target's table (story L90, rewritten by L118, L-158 and L-158c)

The owner's model (plan FLOW-2, 2026-12-04, binding): a flow only chains API requests; each step is one request
through the app's `api`, judged like any caller's. Each flow is its own account: the run's Principal is `{Actor: F (the
flow's id), Kind: service, Via: the run's chain, token kind run, run_id the run}`, no scopes (L-158c, after the 15.8
reviews: the chain is the accounts the starter acted through, then the starter). The publisher plays no
part (its Principal is stored for audit only). The id, not the name. A flow holds nothing until a row names it;
activation grants nothing. A run's write keeps BOTH the flow and its chain among the record's writers (the lead,
2026-12-04). L-158 (plan-158 §3 item 2): a step is judged by `Cond3`, the active permission table of the TARGET
resource (`Decisions`), not by the deleted `Engine`.

Model.
1. `runPrin F ch`: actor `F`, kind `service`, `Via` the chain `ch`, scopes the known empty set, token kind `tRun`, a
   NEW value of the closed token domain (`tokDomR = tokDom ++ [tRun]`). The chain of a run started by a request of `p`
   is `startChain p = p.via ++ [p.id]` (Go: `started_via ++ [started_by]`); a flow B started by flow A's write gets
   `A's chain ++ [A]` (`chainAt`); a schedule's run has the empty chain. The request `lowerRunG ob keys base F r ch` is
   `lower` of it with the claim `run_id` (`runF`) the run `r`, and the requester's ids `F` and the chain.
2. Bind (`bindQ`): the request's fields and the record's fields become the fields `req i` and `own i` of one
   `Cond3.Rec` (`enc : V → ℚ` is injective: `int z ↦ 3z`, `inst t ↦ 3t+1`, `str s ↦ 3s+2`), so a row reads
   `$request.*`, `$actor.*` and `$record.*` as literals, as `Decisions` binds them.
3. The state a step's transaction reads, `W`: the stored versions (`FVer`: the flow's id, its name, its publisher, and
   a GHOST, the tables at the publish, read only by the `cache` control), the active table of each resource (`tabs`; a
   resource with no table is closed), the store the rows' aggregates read (`db`), the answers logged.
4. A step `stepOKg g keys w i r ch x` of run `r` of chain `ch` on version `i`, call `x` to the resource `x.c.1`:
   `judgeRun`, i.e. `Cond3.admits` of `w.tabs x.c.1` on `bindQ` of the run's request. Events: `publish`, `step`,
   `table res t` (a decision version activated on `res`: its life is `Decisions`), `data d` (any write to the store).

Laws, each at the event that makes it hold.
* `run_never_a_person` (any chain: the token `run` is no login kind, L-158d), `run_token_closed`, `run_is_its_writers` (Tables' `ans`).
* chain (L-158c): `agent_stays_in_chain`: an agent in the starter's chain (or the starter) is among the ids and reads
  `$actor.via has` TRUE in every request of the run and of every run started down a line of flows, so a deny row on it
  refuses every such step. `chain_bound`: past `maxChain` (8) flows the run is the incident `chain`: it makes no
  request of its steps (`driveStep`; Go checks it in `drive`, not in `trigger`). Witnesses `old_chain_loses_agent` (with control `whole` off), `cycle_stops_at_bound`; control
  `old_direct_rule_opens`.
* step: `step_judged_once`: a `step` event logs exactly ONE answer, `Cond3.admits` of the target's active table on the
  run's bound request in the state the step reads; no table: refused. `holds_nothing` (via `Cond3.no_match_refuses`):
  a permission table every allow row of which has a conjunct (`exclC`: `eq` on `$actor.id` naming another id, on
  `$request.kind` naming no service, on `$request.token` naming another token, `$actor.direct` eq true, `$request.kind
  in` a list without service) the run cannot meet refuses it; `step_holds_nothing` at the event.
  `run_refused_by_deny_rows` (via `Cond3.deny_wins`): a deny row `all` of `$actor.direct ne true` and conjuncts TRUE
  refuses every run, whatever the allow rows; instance `dNotDirect` on `confirm` and `reject`.
* publish: `publish_grants_nothing`: a `publish` changes no table and no store; a step of the version it stores is
  refused under a table naming nothing the run meets, and with no table.
* `publisher_irrelevant`: two states whose versions at `i` have the same flow id and whose tables and store agree decide
  every step alike.
* table and data: `recheck_every_step`, `recheck_along_run`, `recheck_at_step`: after any events, a step's answer is
  the one on the stored version with TODAY's tables and store.
* wait (L-158b, draft §5 item 12): `waker_not_in_run_request`: the writer of the waking record is neither among the
  ids of the run's request nor its actor, unless it is the flow or in the run's chain (control
  `starter_waker_in_ids`: the exception is real). A step after a wake is a step of the run (`stepOKg` has no waker
  argument), so `step_judged_once` covers it, and the wait's read of its target is such a read; no separate law is
  stated for either (they would restate `step_judged_once`). Witness `person_approves_run_pays` (scenario 18 as one
  run): an agent starts the refund's run, the agent cannot approve, a person approves, the pay row reading
  `approved_kind eq person` on the record refuses the step before and allows it after. Its World hypothesis:
  `approved_kind` is written by the server, in the approve move's transaction, from the approver's stored
  `Principal.kind` (the kind of the writer of a move is a stored, server-written field, never a body field); no client
  value sets it, so an agent cannot set the mark itself.

Non-vacuity: `flow_holds_its_rows`, `person_only_closed`, `second_judgement_refuses` (part 1), `id_not_name` (part 1),
`doc_narrowed_stops_step`, `store_changed_stops_step`, `run_own_request_bites` (parts 1-2), `chain_dropped_approves`
(part 1), `starter_kept_as_writer` (parts 1, 3), `null_token_fires_deny_rows` (part 1), `seed_keeps_flow_id` (both parts). Controls: `seed_new_id_refused`, `bare_row_admits_flow`,
`deny_row_dropped_opens`, `second_judgement_refuses` (part 2), `id_not_name` (part 2), `decided_at_publish_outlives`,
`run_own_request_bites` (part 3), `chain_dropped_approves` (part 2), `starter_kept_as_writer` (part 2),
`null_token_fires_deny_rows` (part 2). `old_chain_loses_agent` (parts 5-6), `old_direct_rule_opens`. Each control turns one switch of `SEng` or changes one input.

What it does NOT say. That the rows never give a service more than a person: a row on `$request.kind = service` may;
`holds_nothing` says only that a row has to name the run, and a row on the chain alone (`$actor.via has ana` with
`$request.kind eq service`) names every run Ana starts, of EVERY flow. `$actor.direct` is an empty chain AND a
login token kind (Sources' `direct`, L-158d), so a run is never direct, whatever its chain; under the old rule (an
empty chain alone) a run with an empty chain was (`old_direct_rule_opens`). The bound is checked when a run is driven (`driveStep`), not in `wstep`.
That a cycle of flows is refused at save (it is not: each run is made, and the bound ends it). A row with no kind, actor or direct conjunct
admits every caller, a run included (`bare_row_admits_flow`). `holds_nothing` is stated for permission tables
(`Cond3.perm`; the output and hit are checked at save, `Cond3` "not modeled"), and `exclC` recognises the conjunct
only with the column on the left. The person-only moves are closed only by the rows the templates carry: on `Cond3`
the settings `confirm`/`reject` door is `person_only_closed`; the high-impact `activate` of `z0/flow-approval` and the
`approve` of `z0/person-only` are not restated here (no law carries them on `Cond3`). A listed move (the settings
`confirm`/`reject`, a policy move) is a step like any other: it is judged once by the active table of its own resource,
and the template's `person_only` rows and its deny row on `$actor.direct ne true` are rows of that table; a run acts as
the flow's service principal, which is never direct, so that deny row refuses it (`person_only_closed`,
`run_refused_by_deny_rows`, `deny_row_dropped_opens`). The writers laws and the four-eyes
row stay on Tables' `ans`: `bindQ` binds no set field, so a `Cond3` row cannot read the run's ids or the writers.
`bindQ` binds no `$old`, no `$new`, no `$input`. Version life (draft, approve, activate, retire) is `Decisions`; here a
`table` event is an activation already accepted. How a version of a flow is published or activated is not judged. The
liveness of the flow's account, Idempotent retries (FlowTry), and who the starter is (the event's `data.actor`, the
client) are given.

The world the Go must make true (each a test):
* (TA1) every request the engine makes under a run is built as `principalOf(run)`: actor the flow's id, kind service,
  `Via` the chain `started_via ++ [started_by]`, claims token kind `run` (never NULL) and `run_id`, no scopes; a write
  of the run records the flow and EACH id of the chain among the writers (Go's writers must split a writer's `Via`).
* (TA7, L-158c) an event start: the run's chain is the writer's chain then the writer (the `via:` tag); a manual start:
  the starter's chain then the starter; `$actor.via` reads each id; a chain over `MaxChain` = 8 ids is the incident
  `chain` before any step (the trigger's read and the run's row still happen). An actor id never holds `model.ViaSep`
  (`startChain` takes `p.id` as ONE id; Go's `Chain` splits every part, so an id `x\x1eana` would put `ana` in the
  chain and an allow row `$actor.via has ana` would accept the run): admission must refuse it in an id too. Tests: TestAgentForPersonStaysInTheRunChain, TestFlowStartedByFlowCarriesTheChain,
  TestManualStartKeepsTheStartersChain, TestFlowsThatStartEachOtherStopAtTheChainBound.
* (TA8, L-158d) `$actor.direct` is TRUE only for an empty chain AND a token kind in {session, access, key, oauth}; no
  token, a run's, a delegation's or any other is never direct (`run_never_a_person`, `old_direct_rule_opens`).
* (TA2) the step is judged ONCE, by the active table of the target resource, in the step's SERIALIZABLE transaction,
  reading the active version and the store there; a resource with no active table: 403; refused: the run `incident`.
* (TA3) the publisher is never read. (TA4) rows name the flow by id. (TA5) a Hook's Writer write in a step is judged as
  the flow's account. (TA6) publishing or activating a flow writes no table and no row.
* (TA9, `seed_keeps_flow_id`, 18.60) a seed flow's id is minted ONCE, at the first install (`Create(flow, {name})`
  before any table that names it); every later seed's version is a version of the SAME flow, found by its name
  (`flowID`), never a second `Create(flow)` for a name that is stored (a flow not found by name is minted, a new flow
  version of a stored flow is not), so rows naming the id keep admitting it. A seed table that names a flow by
  name stores the minted id. A flow is in force at the install only when the tables of what it calls were seeded with
  it (else a draft: TA2 refuses a step on a resource with no table); a later seed is a draft, never put in force by the
  seed. Tests: TestALaterSeedIsADraftOfTheSameFlow, TestASeedTableNamesASeedFlowByName,
  TestASeedFlowCallingAnUnseededResourceIsADraft. An owner-renamed flow is outside the law (`seed_new_id_refused`: the
  next seed's minted flow is a new id and holds no row).
* The template `z0/settings-approval` carries the deny row `dNotDirect` (`$actor.direct ne true` on confirm, reject).
* Bind encodes values injectively (`enc_inj`); a field absent from the request is NULL, never a default.
-/

namespace Z0laws.FlowAuthority

open Z0laws.Conditions (V Rec)
open Z0laws.Tables
open Z0laws.Sources
open Z0laws.Records

/-! ## The run's Principal -/

/-- The token kind of a flow run: a new value of the closed token domain. -/
def tRun : V := .str 55
def tokDomR : List V := tokDom ++ [tRun]

/-- The claim `run_id` of a run's request (Go: `Claims["run_id"]`), a request field. -/
def runF : Nat := 18

/-- The flow's account acting through the chain `ch` (L-158c): actor the flow's id `F`, kind service, `Via` the run's
chain (Go: `started_via ++ [started_by]`, `principalOf`), scopes the known empty set, token kind `run`. -/
def runPrin (F : V) (ch : List V) : Prin := ⟨some F, kindV .service, some ch, some [], some tRun⟩

/-- The run's request for a call `base`: `lower` of `runPrin F ch`, the claim `run_id` the run `r`; its ids are `F` and
the chain; `ob` (z0: on) keeps the chain among the ids, off drops it (the control of `run_is_its_writers`). -/
def lowerRunG (ob : Bool) (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) : Req :=
  { lower keys base (runPrin F ch) with
    f := fun i => if i = runF then some r else (lower keys base (runPrin F ch)).f i,
    ids := F :: (if ob then ch else []) }

def lowerRun (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) : Req := lowerRunG true keys base F r ch

theorem run_f (ob : Bool) (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) (i : Nat) (h : i ≠ runF) :
    (lowerRunG ob keys base F r ch).f i = (lower keys base (runPrin F ch)).f i := by
  simp [lowerRunG, h]

theorem readKind_kindV (k : Kinds.Kind) : readKind (kindV k) = kindV k := by
  cases k <;> decide

theorem run_fields (ob : Bool) (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) :
    (lowerRunG ob keys base F r ch).f actorF = some F ∧
    (lowerRunG ob keys base F r ch).f kindF = some (kindV .service) ∧
    (lowerRunG ob keys base F r ch).f tokF = some tRun ∧
    (lowerRunG ob keys base F r ch).f directF = some (bv false) ∧
    (lowerRunG ob keys base F r ch).f runF = some r ∧
    (lowerRunG ob keys base F r ch).f 0 = base.f 0 ∧
    (lowerRunG ob keys base F r ch).writers = base.writers ∧
    (lowerRunG ob keys base F r ch).ids = F :: (if ob then ch else []) := by
  refine ⟨?_, ?_, ?_, ?_, by simp [lowerRunG], ?_, by simp [lowerRunG, lower, lowerG], rfl⟩
  · rw [run_f _ _ _ _ _ _ _ (by decide)]; simp [lower, lowerG, runPrin]
  · rw [run_f _ _ _ _ _ _ _ (by decide), lower_kind]; simp [runPrin, readKind_kindV]
  · rw [run_f _ _ _ _ _ _ _ (by decide), lower_tok]; rfl
  · rw [run_f _ _ _ _ _ _ _ (by decide), lower_direct]; simp [direct, runPrin, login, loginKinds, tRun, tSession, tAccess, tKey, tOauth]
  · rw [run_f _ _ _ _ _ _ _ (by decide)]
    exact lower_low keys base _ 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Rule: "a run is never a person, and never acts directly": the request Go judges has the kind `service`,
`$actor.direct` FALSE whatever its chain (the token `run` is no login kind), `$actor.id` the flow's id, the claim
`run_id` the run, and the token kind `run`, a value of the extended closed domain that is not one of the five login
kinds. Control `old_direct_rule_opens`: under the old rule an empty chain alone was direct. -/
theorem run_never_a_person (F r : V) (ch : List V) (keys : List (SetSrc × V)) (base : Req) :
    (lowerRun keys base F r ch).f kindF = some (kindV .service) ∧ kindV .service ≠ kindV .person ∧
    (lowerRun keys base F r ch).f directF = some (bv false) ∧ (lowerRun keys base F r ch).me = some F ∧
    (lowerRun keys base F r ch).f runF = some r ∧
    (lowerRun keys base F r ch).f tokF = some tRun ∧ tRun ∈ tokDomR ∧ tRun ∉ tokDom := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := run_fields true keys base F r ch
  exact ⟨h2, by decide, h4, h1, h5, h3, by decide, by decide⟩

/-- Rule (the token decision): "`run` is a value of the closed token domain": with the catalogue's token domain
extended by `tRun`, `ne` and `not_in` on `$request.token` are exact for a run's request (`kind_closed_domain`), the
token is never NULL, and the request judged reads the same token. -/
theorem run_token_closed (cat : Cat) (F r : V) (ch : List V) (keys : List (SetSrc × V)) (base : Req)
    (hd : cat.dom tokCol = some tokDomR) :
    (lowerRun keys base F r ch).f tokF = (lower keys base (runPrin F ch)).f tokF ∧
    (lower keys base (runPrin F ch)).f tokF ≠ none ∧
    (∀ v, holds (lower keys base (runPrin F ch)).me (expand (cat.dom tokCol) (.ne v))
      ((lower keys base (runPrin F ch)).f tokCol.f) = true ↔
      (lower keys base (runPrin F ch)).f tokCol.f ≠ none ∧ (lower keys base (runPrin F ch)).f tokCol.f ≠ some v) ∧
    (∀ vs, holds (lower keys base (runPrin F ch)).me (expand (cat.dom tokCol) (.notIn vs))
      ((lower keys base (runPrin F ch)).f tokCol.f) = true ↔
      ∃ y, (lower keys base (runPrin F ch)).f tokCol.f = some y ∧ y ∉ vs) := by
  have ht : (lower keys base (runPrin F ch)).f tokF = some tRun := by rw [lower_tok]; rfl
  obtain ⟨h1, h2, -⟩ := kind_closed_domain cat keys base (runPrin F ch) tokCol tokDomR hd
    (fun y hy => by simp only [tokCol, ht, Option.some.injEq] at hy; subst hy; decide)
  exact ⟨run_f _ _ _ _ _ _ _ (by decide), by rw [ht]; simp, h1, h2⟩


/-! ## Bind: the run's request as one Cond3 record -/

/-- Values as rationals, one residue class per type: injective (`enc_inj`). -/
def enc : V → ℚ
  | .int z => ((3 * z : ℤ) : ℚ)
  | .inst t => ((3 * t + 1 : ℤ) : ℚ)
  | .str s => ((3 * (s : ℤ) + 2 : ℤ) : ℚ)

theorem enc_inj : Function.Injective enc := by
  intro a b h
  cases a <;> cases b <;> simp only [enc, Int.cast_inj] at h <;> first | omega | (congr 1; omega)

/-- A field of the bound record: a request field (`$request.*`, `$actor.*`) or a field of the record decided. -/
inductive AF
  | req (i : ℕ)
  | own (i : ℕ)

abbrev PT := Cond3.Table AF ℕ
abbrev PDB := Cond3.DB AF ℕ
abbrev PC := Cond3.Cond AF ℕ

def bindQ (q : Req) (rd : Rec) : Cond3.Rec AF :=
  ⟨fun | .req i => (q.f i).map enc | .own i => (rd i).map enc, fun _ => none⟩

/-- The answer of the active table of resource `res` on the request `q` and the record `rd`; no table: refused. -/
def judgeRun (tabs : ℕ → Option PT) (db : PDB) (res : ℕ) (q : Req) (rd : Rec) : Bool :=
  match tabs res with
  | none => false
  | some t => (Cond3.judge t db (bindQ q rd)).map Prod.fst == some Cond3.allow

theorem judgeRun_iff (tabs : ℕ → Option PT) (db : PDB) (res : ℕ) (q : Req) (rd : Rec) :
    judgeRun tabs db res q rd = true ↔ ∃ t, tabs res = some t ∧ Cond3.admits t db (bindQ q rd) := by
  unfold judgeRun
  cases tabs res <;> simp [Cond3.admits]

/-- `$request.f eq v`. -/
def eqReq (f : ℕ) (v : V) : PC := .cmp .eq (.col (.req f)) (.lit (enc v))
/-- `$request.action in as`. -/
def actIn (as : List V) : PC := .isIn (.col (.req 0)) (as.map fun a => .lit (enc a))

/-! ## holds_nothing: a row must name the run -/

/-- A conjunct the run's request never meets: `$actor.id` naming another id, `$request.kind` naming no service,
`$request.token` naming another token, `$actor.direct` TRUE, `$request.kind in` a list of literals without service. -/
def exclC (F : V) : PC → Bool
  | .cmp .eq (.col (.req f)) (.lit y) =>
      (decide (f = actorF) && decide (y ≠ enc F)) || (decide (f = kindF) && decide (y ≠ enc (kindV .service))) ||
      (decide (f = tokF) && decide (y ≠ enc tRun)) || (decide (f = directF) && decide (y = enc (.int 1)))
  | .isIn (.col (.req f)) ys => decide (f = kindF) && ys.all fun
      | .lit y => decide (y ≠ enc (kindV .service))
      | _ => false
  | _ => false

/-- A row the run cannot meet: the row itself, or a conjunct of its `all`. -/
def rowExcl (F : V) (c : PC) : Bool :=
  exclC F c || match c with
    | .all cs => cs.any (exclC F)
    | _ => false

/-- Every allow row of the permission table carries such a conjunct. -/
def namesNothing (F : V) (rows : List (Bool × PC)) : Bool := rows.all fun a => !a.1 || rowExcl F a.2

/-- The run's bound record. -/
abbrev runRec (ob : Bool) (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) (rd : Rec) : Cond3.Rec AF :=
  bindQ (lowerRunG ob keys base F r ch) rd

theorem exclC_false (env : Cond3.Env) (db : PDB) (rd : Rec) (ob : Bool) (keys : List (SetSrc × V)) (base : Req)
    (F r : V) (ch : List V) (c : PC) (h : exclC F c = true) :
    Cond3.evC env db (runRec ob keys base F r ch rd) (runRec ob keys base F r ch rd) c = some false := by
  obtain ⟨hA, hK, hT, hD, -⟩ := run_fields ob keys base F r ch
  rcases c with ⟨o, a, b⟩ | _ | _ | ⟨a, bs⟩ | _ | _ | _ | _ | _ | _ | _
  all_goals try (simp [exclC] at h; done)
  · rcases o <;> rcases a with _ | _ | ⟨_ | f⟩ | _ | _ | _ | _ <;> rcases b with y | _ | _ | _ | _ | _ | _
    all_goals try (simp [exclC] at h; done)
    simp only [exclC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((⟨rfl, hy⟩ | ⟨rfl, hy⟩) | ⟨rfl, hy⟩) | ⟨rfl, rfl⟩
    · simp [Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hA, Ne.symm hy]
    · simp [Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hK, Ne.symm hy]
    · simp [Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hT, Ne.symm hy]
    · simp [Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hD, bv, enc]
  · rcases a with _ | _ | ⟨_ | f⟩ | _ | _ | _ | _
    all_goals try (simp [exclC] at h; done)
    simp only [exclC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨rfl, hl⟩ := h
    simp only [Cond3.evC, Cond3.evEs_eq, List.map_map, Cond3.anyK_false_iff, List.mem_map, Function.comp_def]
    rintro _ ⟨e, he, rfl⟩
    have := hl e he
    rcases e with y | _ | _ | _ | _ | _ | _
    all_goals try (simp at this; done)
    simp only [decide_eq_true_eq] at this
    simp [Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hK, Ne.symm this]

theorem rowExcl_false (env : Cond3.Env) (db : PDB) (rd : Rec) (ob : Bool) (keys : List (SetSrc × V)) (base : Req)
    (F r : V) (ch : List V) (c : PC) (h : rowExcl F c = true) :
    Cond3.evC env db (runRec ob keys base F r ch rd) (runRec ob keys base F r ch rd) c = some false := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact exclC_false env db rd ob keys base F r ch c h
  · cases c with
    | all cs =>
      simp only [List.any_eq_true] at h
      obtain ⟨c, hc, he⟩ := h
      simp only [Cond3.evC, Cond3.evL_eq, Cond3.allK_false_iff, List.mem_map]
      exact ⟨c, hc, exclC_false env db rd ob keys base F r ch c he⟩
    | _ => simp at h

/-- Rule: "a flow holds nothing until a row names it": a permission table (any inputs, any store) every allow row of
which carries a conjunct the run cannot meet (`rowExcl`) refuses the run's request, for every flow, run, starter and
record (`Cond3.no_match_refuses`). -/
theorem holds_nothing (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC)) (db : PDB) (rd : Rec) (ob : Bool)
    (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) (h : namesNothing F rows = true) :
    ¬ Cond3.admits (Cond3.perm ins rows) db (runRec ob keys base F r ch rd) :=
  Cond3.no_match_refuses ins rows db _ fun a ha he ht => by
    have h1 := List.all_eq_true.1 h a ha
    simp only [he, Bool.not_true, Bool.false_or] at h1
    rw [rowExcl_false _ db rd ob keys base F r ch a.2 h1] at ht
    cases ht

/-- `$actor.direct ne true`: TRUE on a run (FALSE), NULL with no actor (a deny row at NULL refuses too:
`Cond3.unknown_refuses`). -/
def notDirect : PC := .cmp .ne (.col (.req directF)) (.lit (enc (.int 1)))

/-- `z0/settings-approval`'s deny row: `confirm` or `reject` by an actor not direct. -/
def dNotDirect : Bool × PC := (false, .all [actIn [sConfirm, sReject], notDirect])

theorem run_not_direct (env : Cond3.Env) (db : PDB) (rd : Rec) (ob : Bool) (keys : List (SetSrc × V)) (base : Req)
    (F r : V) (ch : List V) :
    Cond3.evC env db (runRec ob keys base F r ch rd) (runRec ob keys base F r ch rd) notDirect = some true := by
  have hd := (run_fields ob keys base F r ch).2.2.2.1
  simp [notDirect, Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hd, bv, enc]

/-- Rule: "a deny row on `$actor.direct ne true` refuses every run": a permission table holding a deny row `all cs`
whose conjuncts other than `notDirect` are TRUE on the run's request refuses it, whatever its allow rows
(`Cond3.deny_wins`). Instance: `dNotDirect` on a request for `confirm` or `reject`. -/
theorem run_refused_by_deny_rows (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC)) (db : PDB) (rd : Rec)
    (ob : Bool) (keys : List (SetSrc × V)) (base : Req) (F r : V) (ch : List V) :
    (∀ cs, (false, Cond3.Cond.all cs) ∈ rows → (∀ c ∈ cs, c = notDirect ∨ Cond3.evC (Cond3.envOf ins db
        (runRec ob keys base F r ch rd)) db (runRec ob keys base F r ch rd) (runRec ob keys base F r ch rd) c = some true) →
      ¬ Cond3.admits (Cond3.perm ins rows) db (runRec ob keys base F r ch rd)) ∧
    (dNotDirect ∈ rows → ∀ a, (a = sConfirm ∨ a = sReject) → base.f 0 = some a →
      ¬ Cond3.admits (Cond3.perm ins rows) db (runRec ob keys base F r ch rd)) := by
  have key : ∀ cs, (false, Cond3.Cond.all cs) ∈ rows → (∀ c ∈ cs, c = notDirect ∨ Cond3.evC (Cond3.envOf ins db
        (runRec ob keys base F r ch rd)) db (runRec ob keys base F r ch rd) (runRec ob keys base F r ch rd) c = some true) →
      ¬ Cond3.admits (Cond3.perm ins rows) db (runRec ob keys base F r ch rd) := by
    intro cs hm hc
    refine Cond3.deny_wins ins rows db _ _ hm rfl ?_
    simp only [Cond3.evC, Cond3.evL_eq, Cond3.allK_true_iff, List.mem_map]
    rintro _ ⟨c, hc', rfl⟩
    rcases hc c hc' with rfl | h
    · exact run_not_direct _ db rd ob keys base F r ch
    · exact h
  refine ⟨key, fun hx a ha hq => key _ hx fun c hc => ?_⟩
  have h0 := (run_fields ob keys base F r ch).2.2.2.2.2.1
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · right
    rcases ha with rfl | rfl <;> simp [actIn, Cond3.evC, Cond3.evE, Cond3.evEs_eq, Cond3.anyK_true_iff, Cond3.cmpV,
      Cond3.Cmp.test, bindQ, h0, hq, sConfirm, sReject, enc] <;> norm_num
  · left; rfl

/-! ## The world a step reads, the decision, the events -/

/-- A stored flow version: the flow's id and name, its publisher (audit only), and a GHOST, the tables at the publish,
read only by the `cache` control. -/
structure FVer where
  fid : V
  name : V
  pub : Prin
  tabs0 : ℕ → Option PT

/-- The state a transaction reads: the stored versions, the active table of each resource, the store, the answers of
the steps (a ghost log). -/
structure W where
  vers : List FVer
  tabs : ℕ → Option PT
  db : PDB
  log : List Bool

/-- A step's call: its target `(resource, control)`, the request Go builds for it (action, record ids, writers), the
record judged. -/
structure Call where
  c : Nat × Nat
  q : Req
  rd : Rec

/-- The engine's switches; z0: the defaults. Each control turns one: `asPub` (the run judged as its publisher
unchanged), `pub` (the publisher judged too), `byName` (the run's actor is the flow's name), `ob` (the starter among
the run's ids), `cache` (the decision reads the tables at the publish), `whole` (off: the run's `Via` is its starter
alone, the shape before L-158c, Go's `Via: ev.Actor`). -/
structure SEng where
  asPub : Bool := false
  pub : Bool := false
  byName : Bool := false
  ob : Bool := true
  cache : Bool := false
  whole : Bool := true

def sz0 : SEng := {}

/-- A step of the run `r` started by `s`, of version `i`, decided in the state `w` its transaction reads: the active
table of the target resource `x.c.1`. -/
def stepOKg (g : SEng) (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) : Bool :=
  match w.vers[i]? with
  | none => false
  | some v =>
    judgeRun (if g.cache then v.tabs0 else w.tabs) w.db x.c.1
        (if g.asPub then lower keys x.q v.pub
          else lowerRunG g.ob keys x.q (if g.byName then v.name else v.fid) r
            (if g.whole then ch else ch.getLast?.toList)) x.rd &&
      (!g.pub || judgeRun (if g.cache then v.tabs0 else w.tabs) w.db x.c.1 (lower keys x.q v.pub) x.rd)

/-- The events: a publish of flow `F` (name `n`) by `P`, a step, a table activated on a resource, a write to the
store. -/
inductive FEv
  | publish (P : Prin) (F n : V)
  | step (i : Nat) (r : V) (ch : List V) (x : Call)
  | table (res : ℕ) (t : PT)
  | data (d : PDB)

def wstep (g : SEng) (keys : List (SetSrc × V)) (w : W) : FEv → Option W
  | .publish P F n => some { w with vers := w.vers ++ [⟨F, n, P, w.tabs⟩] }
  | .step i r ch x => some { w with log := w.log ++ [stepOKg g keys w i r ch x] }
  | .table res t => some { w with tabs := fun j => if j = res then some t else w.tabs j }
  | .data d => some { w with db := d }

def wrun (g : SEng) (keys : List (SetSrc × V)) : W → List FEv → Option W
  | w, [] => some w
  | w, e :: es => (wstep g keys w e).bind fun w' => wrun g keys w' es

/-! ## step_judged_once, publisher_irrelevant, publish_grants_nothing -/

theorem stepOK_eq (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) :
    stepOKg sz0 keys w i r ch x = match w.vers[i]? with
      | none => false
      | some v => judgeRun w.tabs w.db x.c.1 (lowerRun keys x.q v.fid r ch) x.rd := by
  unfold stepOKg
  cases w.vers[i]? <;> simp [sz0, lowerRun]

/-- Rule (the `step` event): "a step is one request judged once": the event appends exactly ONE answer to the log and
changes nothing else, and that answer is `Cond3.admits` of the active table of the call's target resource, in the
state the step reads, on the run's bound request; a resource with no active table refuses; a version not stored
refuses. -/
theorem step_judged_once (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) :
    wstep sz0 keys w (.step i r ch x) = some { w with log := w.log ++ [stepOKg sz0 keys w i r ch x] } ∧
    (w.vers[i]? = none → stepOKg sz0 keys w i r ch x = false) ∧
    ∀ v, w.vers[i]? = some v →
      (stepOKg sz0 keys w i r ch x = true ↔
        ∃ t, w.tabs x.c.1 = some t ∧ Cond3.admits t w.db (bindQ (lowerRun keys x.q v.fid r ch) x.rd)) := by
  refine ⟨rfl, fun h => by rw [stepOK_eq, h], fun v hv => ?_⟩
  rw [stepOK_eq, hv]
  exact judgeRun_iff _ _ _ _ _

/-- Rule (at the `step` event): a step of a version of flow `F` whose target's active table is a permission table
naming nothing the run meets is refused. -/
theorem step_holds_nothing (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) (v : FVer)
    (hv : w.vers[i]? = some v) (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC))
    (ht : w.tabs x.c.1 = some (Cond3.perm ins rows)) (hn : namesNothing v.fid rows = true) :
    stepOKg sz0 keys w i r ch x = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨t, ht', ha⟩ := ((step_judged_once keys w i r ch x).2.2 v hv).1 h
  rw [ht] at ht'; cases ht'
  exact holds_nothing ins rows w.db x.rd true keys x.q v.fid r ch hn ha

/-- Rule: "the publisher plays no part": two states whose versions at `i` have the same flow id (any publishers and
names) and whose tables and store agree decide every step alike. -/
theorem publisher_irrelevant (keys : List (SetSrc × V)) (w w' : W) (i : Nat) (r : V) (ch : List V) (x : Call)
    (v v' : FVer) (hv : w.vers[i]? = some v) (hv' : w'.vers[i]? = some v') (hf : v.fid = v'.fid)
    (ht : w.tabs = w'.tabs) (hd : w.db = w'.db) :
    stepOKg sz0 keys w i r ch x = stepOKg sz0 keys w' i r ch x := by
  simp only [stepOK_eq, hv, hv', hf, ht, hd]

/-- Rule (the `publish` event): "activation grants nothing": a publish changes no table and no store, and a step of the
version it stores is refused when the target resource has no table, or a permission table naming nothing the run
meets. -/
theorem publish_grants_nothing (keys : List (SetSrc × V)) (w w' : W) (P : Prin) (F n : V)
    (h : wstep sz0 keys w (.publish P F n) = some w') :
    w'.tabs = w.tabs ∧ w'.db = w.db ∧ ∀ r ch (x : Call),
      (w.tabs x.c.1 = none → stepOKg sz0 keys w' w.vers.length r ch x = false) ∧
      (∀ ins rows, w.tabs x.c.1 = some (Cond3.perm ins rows) → namesNothing F rows = true →
        stepOKg sz0 keys w' w.vers.length r ch x = false) := by
  simp only [wstep, Option.some.injEq] at h
  subst h
  refine ⟨rfl, rfl, fun r ch x => ⟨fun hn => ?_, fun ins rows ht hn =>
    step_holds_nothing keys _ _ r ch x ⟨F, n, P, w.tabs⟩ (by simp) ins rows ht hn⟩⟩
  rw [stepOK_eq]
  simp [judgeRun, hn]

/-! ## recheck_every_step -/

/-- Rule: "a step reads only its stored version and the tables and store of ITS state": two states that agree on those
decide every step alike. -/
theorem recheck_every_step (keys : List (SetSrc × V)) (w w' : W) (i : Nat) (r : V) (ch : List V) (x : Call)
    (hv : w.vers[i]? = w'.vers[i]?) (ht : w.tabs = w'.tabs) (hd : w.db = w'.db) :
    stepOKg sz0 keys w i r ch x = stepOKg sz0 keys w' i r ch x := by
  rw [stepOK_eq, stepOK_eq, hv, ht, hd]

/-- The stored versions only grow: no event changes a stored version. -/
theorem versions_only_grow (g : SEng) (keys : List (SetSrc × V)) :
    ∀ (es : List FEv) (w w' : W), wrun g keys w es = some w' →
      ∀ i, i < w.vers.length → w'.vers[i]? = w.vers[i]?
  | [], w, w', h => by cases h; exact fun _ _ => rfl
  | e :: es, w, w', h => by
    simp only [wrun, Option.bind_eq_some_iff] at h
    obtain ⟨w1, h1, h2⟩ := h
    have hl : w.vers.length ≤ w1.vers.length ∧ ∀ i, i < w.vers.length → w1.vers[i]? = w.vers[i]? := by
      cases e with
      | publish P F n =>
        simp only [wstep, Option.some.injEq] at h1; subst h1
        exact ⟨by simp, fun i hi => List.getElem?_append_left hi⟩
      | step i r ch x => simp only [wstep, Option.some.injEq] at h1; subst h1; exact ⟨le_rfl, fun _ _ => rfl⟩
      | table res t => simp only [wstep, Option.some.injEq] at h1; subst h1; exact ⟨le_rfl, fun _ _ => rfl⟩
      | data d => simp only [wstep, Option.some.injEq] at h1; subst h1; exact ⟨le_rfl, fun _ _ => rfl⟩
    intro i hi
    rw [versions_only_grow g keys es w1 w' h2 i (lt_of_lt_of_le hi hl.1), hl.2 i hi]

/-- Rule: "every step re-checks NOW": after ANY events from `w`, a step of a version stored in `w` is decided exactly as
on `w`'s stored versions with today's tables and store: nothing else of the history (the tables at the publish, earlier
answers) plays a part. -/
theorem recheck_along_run (keys : List (SetSrc × V)) (es : List FEv) (w w' : W)
    (h : wrun sz0 keys w es = some w') (i : Nat) (hi : i < w.vers.length) (r : V) (ch : List V) (x : Call) :
    stepOKg sz0 keys w' i r ch x = stepOKg sz0 keys { w with tabs := w'.tabs, db := w'.db } i r ch x :=
  recheck_every_step keys _ _ i r ch x (versions_only_grow sz0 keys es w w' h i hi) rfl rfl

theorem wrun_append (g : SEng) (keys : List (SetSrc × V)) :
    ∀ (es fs : List FEv) (w : W), wrun g keys w (es ++ fs) = (wrun g keys w es).bind fun w' => wrun g keys w' fs
  | [], fs, w => by simp [wrun]
  | e :: es, fs, w => by
    simp only [List.cons_append, wrun]
    cases wstep g keys w e with
    | none => rfl
    | some w1 => simp only [Option.bind_some]; exact wrun_append g keys es fs w1

/-- Rule (at the `step` event after any history): the answer a step event logs is the one on the version stored at
the start with the tables and store of the state the step reads. -/
theorem recheck_at_step (keys : List (SetSrc × V)) (es : List FEv) (w w'' : W) (i : Nat) (r : V) (ch : List V)
    (x : Call) (hi : i < w.vers.length) (h : wrun sz0 keys w (es ++ [.step i r ch x]) = some w'') :
    ∃ w', wrun sz0 keys w es = some w' ∧
      w''.log = w'.log ++ [stepOKg sz0 keys { w with tabs := w'.tabs, db := w'.db } i r ch x] := by
  rw [wrun_append, Option.bind_eq_some_iff] at h
  obtain ⟨w', h1, h2⟩ := h
  simp only [wrun, wstep, Option.bind_some, Option.some.injEq] at h2
  subst h2
  exact ⟨w', h1, by rw [recheck_along_run keys es w w' h1 i hi]⟩

/-! ## run_is_its_writers -/

/-- Rule: "a run is its flow and its chain": the run's ids are the flow's id and the run's chain (its starter and the
accounts behind the starter), and a write of the run records them as its writers. So a four-eyes row on the writers
refuses the run on a record any of them wrote (`Tables.writers_cell_closes_delegate_door`); and on a record the run
wrote, it refuses every Principal of anyone in the chain and every run of the flow, whoever starts it. World: Go's
writers hold each id of a writer's chain (a writer's `Via` split by `model.ViaIDs`), not the chain as one string. -/
theorem run_is_its_writers (F r : V) (ch : List V) (keys : List (SetSrc × V)) (base : Req) :
    (lowerRun keys base F r ch).ids = F :: ch ∧
    (∀ (cat : Cat) (T : List Table) (res : Z0laws.Conditions.Res) (ex : Ex) (rec : Rec) (t : Table), t ∈ T →
      t.res = res → t.disabled = false → t.mode = .enforce → rOwnW ∈ t.rows → base.f 0 = some sPay →
      ∀ y ∈ base.writers, (y = F ∨ y ∈ ch) → ans {} cat T res ex (lowerRun keys base F r ch) rec = false) ∧
    (∀ (cat : Cat) (T : List Table) (res : Z0laws.Conditions.Res) (ex : Ex) (rec : Rec) (t : Table), t ∈ T →
      t.res = res → t.disabled = false → t.mode = .enforce → rOwnW ∈ t.rows →
      ∀ (b : Req), b.f 0 = some sPay → b.writers = (lowerRun keys base F r ch).ids →
      (∀ (p : Prin) (keys' : List (SetSrc × V)) (a : V), a ∈ ch → p.id = some a →
        ans {} cat T res ex (lower keys' b p) rec = false) ∧
      ∀ (r' : V) (ch' : List V), ans {} cat T res ex (lowerRun keys b F r' ch') rec = false) := by
  have hids : (lowerRun keys base F r ch).ids = F :: ch := by
    simp [lowerRun, lowerRunG]
  refine ⟨hids, fun cat T res ex rec t ht hr hd hm hx h0 y hy hyw => ?_,
    fun cat T res ex rec t ht hr hd hm hx b h0 hb => ⟨fun p keys' a ha hp => ?_, fun r' ch' => ?_⟩⟩
  · obtain ⟨-, -, -, -, -, hf0, hw, -⟩ := run_fields true keys base F r ch
    refine (writers_cell_closes_delegate_door cat T res ex _ rec t ht hr hd hm hx (hf0.trans h0)).1 ?_
    simp only [meets, List.any_eq_true, decide_eq_true_eq, lowerRun, hw]
    refine ⟨y, ?_, hy⟩
    rw [← lowerRun, hids]
    rcases hyw with rfl | h <;> simp [*]
  · refine (writers_cell_closes_delegate_door cat T res ex _ rec t ht hr hd hm hx ?_).1 ?_
    · exact (lower_low keys' b p 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
    · simp only [meets, List.any_eq_true, decide_eq_true_eq]
      refine ⟨a, by simp [lower, lowerG, hp], ?_⟩
      change a ∈ b.writers
      rw [hb, hids]; simp [ha]
  · obtain ⟨-, -, -, -, -, hf0, hw, hi⟩ := run_fields true keys b F r' ch'
    refine (writers_cell_closes_delegate_door cat T res ex _ rec t ht hr hd hm hx (hf0.trans h0)).1 ?_
    simp only [meets, List.any_eq_true, decide_eq_true_eq]
    refine ⟨F, by simp [lowerRun, hi], ?_⟩
    rw [hw, hb, hids]; simp

/-! ## Witnesses and controls -/

def ana : V := .str 30
def run1 : V := .str 95
def run2 : V := .str 92
/-- Two flow ids and two names. -/
def fF : V := .str 96
def fF2 : V := .str 97
def nm : V := .str 98
def nm2 : V := .str 93
/-- Ana, a person, signed in directly. -/
def anaP : Prin := ⟨some ana, kindV .person, some [], some [], some tAccess⟩

def w0 : W := ⟨[], fun _ => none, fun _ => [], []⟩
def noRec : Rec := fun _ => none

/-- The settings door: a direct person may confirm or reject; a service may too (an added row); `dNotDirect` when
`deny`. -/
def rPersonDecide : Bool × PC :=
  (true, .all [actIn [sConfirm, sReject], eqReq kindF (kindV .person), eqReq directF (.int 1)])
def rSvcConf : Bool × PC := (true, .all [actIn [sConfirm, sReject], eqReq kindF (kindV .service)])
def tSet (deny : Bool) : PT := Cond3.perm [] ([rPersonDecide, rSvcConf] ++ if deny then [dNotDirect] else [])
def xConf : Call := ⟨(setRes, 80), rqR sConfirm, noRec⟩
def confRun (g : SEng) (t : PT) : Option (List Bool) :=
  (wrun g [] w0 [.table setRes t, .publish anaP fF nm, .step 0 run1 [ana] xConf]).map (·.log)

/-- Witness (the settings door, `holds_nothing` and `run_refused_by_deny_rows`): "Ana publishes a flow that calls
`settings.confirm` and starts it: under the person row alone its step is refused; with an added row for a service and
the deny row, still refused; Ana herself confirms". -/
theorem person_only_closed :
    confRun sz0 (Cond3.perm [] [rPersonDecide]) = some [false] ∧ confRun sz0 (tSet true) = some [false] ∧
    judgeRun (fun _ => some (tSet true)) (fun _ => []) setRes (lower [] (rqR sConfirm) anaP) noRec = true := by
  decide +kernel

/-- Control (`run_refused_by_deny_rows`): "the same table without the deny row lets the run confirm through the
service row: one data row reopens the door". -/
theorem deny_row_dropped_opens : confRun sz0 (tSet false) = some [true] := by decide +kernel

/-- The pay world (resource 1). -/
def xPay : Call := ⟨(1, 1), rqP, noRec⟩
/-- Pay, by anyone. -/
def tPay : PT := Cond3.perm [] [(true, eqReq 0 sPay)]
/-- Pay, by the flow `y`'s account. -/
def tOn (y : V) : PT := Cond3.perm [] [(true, .all [eqReq 0 sPay, eqReq actorF y])]
/-- Pay, by a person. -/
def tPerson : PT := Cond3.perm [] [(true, .all [eqReq 0 sPay, eqReq kindF (kindV .person)])]
/-- No row: every request refused. -/
def tNone : PT := Cond3.perm [] []
def seed (t : PT) : FEv := .table 1 t
def payRun (g : SEng) (t : PT) (more : List FEv) : Option (List Bool) :=
  (wrun g [] w0 ([seed t, .publish anaP fF nm, .step 0 run1 [ana] xPay] ++ more)).map (·.log)

/-- Witness (`holds_nothing`, `step_judged_once`): "a row naming the flow lets its run pay; a person-only row, a row on
another flow, or no table, does not". -/
theorem flow_holds_its_rows :
    payRun sz0 (tOn fF) [] = some [true] ∧ payRun sz0 tPerson [] = some [false] ∧
    payRun sz0 (tOn fF2) [] = some [false] ∧
    (wrun sz0 [] w0 [.publish anaP fF nm, .step 0 run1 [ana] xPay]).map (·.log) = some [false] ∧
    namesNothing fF [(true, .all [eqReq 0 sPay, eqReq kindF (kindV .person)]),
      (true, .all [eqReq 0 sPay, eqReq actorF fF2])] = true := by
  decide +kernel

/-- Control (`holds_nothing`, rule 5's caveat): "a row on the action alone admits the run". -/
theorem bare_row_admits_flow : payRun sz0 tPay [] = some [true] ∧ namesNothing fF [(true, eqReq 0 sPay)] = false := by
  decide +kernel

/-- Witness and control (`publisher_irrelevant`, TA3): "Ana may not pay; a row lets her flow pay: z0's step pays; an
engine that also judges the publisher refuses it". -/
theorem second_judgement_refuses :
    payRun sz0 (tOn fF) [] = some [true] ∧
    judgeRun (fun _ => some (tOn fF)) (fun _ => []) 1 (lower [] rqP anaP) noRec = false ∧
    payRun { pub := true } (tOn fF) [] = some [false] := by
  decide +kernel

/-- Three versions: the flow `fF` named `nm`; the same flow renamed `nm2`; a new flow `fF2` made under the name `nm`;
one step of each. -/
def renameRun (g : SEng) (t : PT) : Option (List Bool) :=
  (wrun g [] w0 [seed t, .publish anaP fF nm, .publish anaP fF nm2, .publish anaP fF2 nm,
    .step 0 run1 [] xPay, .step 1 run1 [] xPay, .step 2 run1 [] xPay]).map (·.log)

/-- Witness and control (TA4): "a row on `fF` admits `fF` renamed and refuses the flow made again under its name; an
engine keyed by the name, under the same row written on the name, drops the renamed flow and admits the remade one". -/
theorem id_not_name :
    renameRun sz0 (tOn fF) = some [true, true, false] ∧ renameRun { byName := true } (tOn nm) = some [true, false, true] := by
  decide +kernel

/-- The installer of a seed (core's own principal). TA3: the publisher is never read, so any principal serves. -/
def seedP : Prin := ⟨some (.str 99), kindV .service, some [], some [], some tAccess⟩

/-- The id a seed installer gives the flow named `n`: the id of a stored version of that name (Go's `flowID`), else the
freshly minted `F` (Go's `Create(flow, {name})`). `find := false`: an installer that always mints. -/
def seedFid (find : Bool) (w : W) (n F : V) : V :=
  match (if find then w.vers.find? (·.name == n) else none) with
  | some v => v.fid
  | none => F

/-- A seed flow's life (18.60): the table of its resource is seeded; the install, offered `fF`, publishes under `nm` and a
step runs; a later start's installer, offered the fresh id `fF2`, publishes under `nm` again and a step of that version
runs. Returns the flow ids of the stored versions and the answers of the two steps. -/
def seedRun (find : Bool) (t : PT) : Option (List V × List Bool) :=
  (wrun sz0 [] w0 [seed t]).bind fun w1 =>
  (wrun sz0 [] w1 [.publish seedP (seedFid find w1 nm fF) nm, .step 0 run1 [] xPay]).bind fun w2 =>
  (wrun sz0 [] w2 [.publish seedP (seedFid find w2 nm fF2) nm, .step 1 run1 [] xPay]).map
    fun w => (w.vers.map (·.fid), w.log)

/-- Instance (TA4, `id_not_name`; 18.60, seed flows): "a seed publishes the flow under `nm` at the install; the later
installer, offered `fF2`, finds `fF` by the name (the Go finds the flow by name and never mints a second one): both
versions carry the id `fF`, and once activated a row on `fF` admits the step of the later version as it admitted the
first; with no row neither is admitted, so the answers come from the table". -/
theorem seed_keeps_flow_id :
    seedRun true (tOn fF) = some ([fF, fF], [true, true]) ∧
    seedRun true tNone = some ([fF, fF], [false, false]) := by
  decide +kernel

/-- Control (TA4, `id_not_name`): "an installer that always mints (no lookup by the name) makes a new flow `fF2` under
the same name `nm` at the later start; the row on `fF` refuses it: the later version has another id; the row written for
`fF2` would let it pass and refuse the first, so the refusal is the id, not the table". -/
theorem seed_new_id_refused :
    seedRun false (tOn fF) = some ([fF, fF2], [true, false]) ∧
    seedRun false (tOn fF2) = some ([fF, fF2], [false, true]) := by
  decide +kernel

/-- Pay by anyone, and a deny row on the run's token kind. -/
def tPayNoRun : PT := Cond3.perm [] [(true, eqReq 0 sPay), (false, eqReq tokF tRun)]

/-- Witness and control (the token decision): "a row can name the run's token kind: `deny when $request.token = run`
refuses the run where the table without it pays; judged as the publisher, the row is not seen". -/
theorem run_own_request_bites :
    payRun sz0 tPayNoRun [] = some [false] ∧ payRun sz0 tPay [] = some [true] ∧
    payRun { asPub := true } tPayNoRun [] = some [true] := by
  decide +kernel

/-- A new version of resource 1's table, with no row, activated (`Decisions.activate`). -/
def narrow : List FEv := [.table 1 tNone]

/-- Witness (`recheck_every_step`, the `table` event): "the flow pays; a version without the row is activated; the
next step is refused". -/
theorem doc_narrowed_stops_step :
    payRun sz0 tPay (narrow ++ [.step 0 run1 [ana] xPay]) = some [true, false] := by
  decide +kernel

/-- Control (`recheck_every_step`): "a decision that reads the tables at the publish still allows after the
narrowing". -/
theorem decided_at_publish_outlives :
    payRun { cache := true } tPay (narrow ++ [.step 0 run1 [ana] xPay]) = some [true, true] := by
  decide +kernel

/-- Pay while resource 2 holds no record (`count` over the store). -/
def tPayIfEmpty : PT := Cond3.perm [] [(true, .all [eqReq 0 sPay, .cmp .eq (.ag .count 2 (.own 0) (.all [])) (.lit 0)])]
def oneHold : PDB := fun j => if j = 2 then [⟨fun _ => some 1, fun _ => none⟩] else []

/-- Witness (`recheck_every_step`, the `data` event): "the flow pays while no hold is stored; a hold is written; the
next step is refused: the step reads the store of its own state". -/
theorem store_changed_stops_step :
    payRun sz0 tPayIfEmpty [.data oneHold, .step 0 run1 [ana] xPay] = some [true, false] := by
  decide +kernel

/-- The four-eyes rows on an approve action (Tables). -/
def sAppr : V := .str 88
def tAppr : Table := { res := 1, rows := [{ cells := [(cAct, .eq (.lit sAppr))], eff := .allow }] }
def tFour : Table := { res := 1, rows := [{ cells := [(cAct, .eq (.lit sAppr)), (cWriters, .includesActor)], eff := .deny }] }
/-- Approve a draft Ana wrote. -/
def rqAppr : Req := { rqR sAppr with writers := [ana] }

/-- Witness and control (`run_is_its_writers`, Tables' `ans`): "Ana wrote the draft; the flow's run Ana started cannot
approve it; with the starter left out of the run's ids, the run approves it". -/
theorem chain_dropped_approves :
    ans {} catS [tAppr, tFour] 1 noEx (lowerRunG true [] rqAppr fF run1 [ana]) noRec = false ∧
    ans {} catS [tAppr, tFour] 1 noEx (lowerRunG false [] rqAppr fF run1 [ana]) noRec = true := by
  decide +kernel

/-- The record the run (started by Ana) wrote, to be approved, its writers as given. -/
def wrote (ws : List V) : Req := { rqR sAppr with writers := ws }

/-- Witness and control (the lead's change: a run's write keeps the flow AND the starter among the writers): "the run
Ana started wrote a record; Ana cannot approve it, nor can another run of the flow started by someone else; with the
flow alone recorded as the writer, Ana approves what the run wrote for her". -/
theorem starter_kept_as_writer :
    ans {} catS [tAppr, tFour] 1 noEx (lower [] (wrote (lowerRun [] rqP fF run1 [ana]).ids) anaP) noRec = false ∧
    ans {} catS [tAppr, tFour] 1 noEx (lower [] (wrote [fF]) anaP) noRec = true ∧
    ans {} catS [tAppr, tFour] 1 noEx
      (lowerRun [] (wrote (lowerRun [] rqP fF run1 [ana]).ids) fF run2 [bot]) noRec = false := by
  decide +kernel

/-- Control (the token decision, Tables' `ans`): "a NULL token fires every deny row on the token": under `deny when
$request.token = key`, the run with the token `run` pays; the same run with no token is refused
(`Sources.null_source_fires_deny`). -/
theorem null_token_fires_deny_rows :
    ans {} catS [{ res := 1, rows := [rPayAny] }, { res := 1, rows := [{ cells := [(tokCol, .eq (.lit tKey))], eff := .deny }] }]
      1 noEx (lower [] rqP (runPrin fF [ana])) noRec = true ∧
    ans {} catS [{ res := 1, rows := [rPayAny] }, { res := 1, rows := [{ cells := [(tokCol, .eq (.lit tKey))], eff := .deny }] }]
      1 noEx (lower [] rqP { runPrin fF [ana] with token := none }) noRec = false := by
  decide +kernel

/-! ## The wait's read and its waker (L-158b) -/

/-- Rule: "Run vẫn là account của flow, thay mặt người khởi động; ... người ghi bản ghi (người duyệt) không vào chuỗi
quyền của run": the writer of the waking record is neither the actor nor among the ids of the run's request (unless it
is the flow or in the run's chain). -/
theorem waker_not_in_run_request (keys : List (SetSrc × V)) (F : V) (r : V) (ch : List V) (base : Req) (y : V) :
    y ≠ F → y ∉ ch →
      y ∉ (lowerRun keys base F r ch).ids ∧ (lowerRun keys base F r ch).f actorF ≠ some y := by
  refine fun h1 h2 => ⟨?_, ?_⟩
  · have hF : F ≠ y := Ne.symm h1
    simp [lowerRun, lowerRunG, h1, h2]
  · rw [lowerRun, (run_fields true keys base F r ch).1]; simpa using Ne.symm h1

/-- An agent (its id `agt`), the refund's approve action, the record's `approved_kind` (field 5). -/
def agt : V := .str 31
def agentP : Prin := ⟨some agt, kindV .agent, some [], some [], some tAccess⟩
def apprKindF : Nat := 5
/-- Approve: a person; pay: the flow `fF`'s account, on a record whose `approved_kind` is person. -/
def tRefund : PT := Cond3.perm []
  [(true, .all [eqReq 0 sAppr, eqReq kindF (kindV .person)]),
   (true, .all [eqReq 0 sPay, eqReq actorF fF, .cmp .eq (.col (.own apprKindF)) (.lit (enc (kindV .person)))])]
def recAppr : Rec := fun i => if i = apprKindF then some (kindV .person) else none
def xPayOn (rd : Rec) : Call := ⟨(1, 1), rqP, rd⟩

/-- Witness (draft §5 item 12, trial scenario 18 as one run): "agent tạo phiếu, người duyệt, chi một lần, agent tự đặt dấu
duyệt thì bị từ chối": the agent may not approve, Ana (a person) may; the run the agent started is refused the payout
on the record before the approval and allowed on the record Ana approved, judged as the run whoever woke it.
World hypothesis (not proved here): the record's `approved_kind` is written by the server in the approve move's
transaction from the approver's stored `Principal.kind`, never from a client value; otherwise the agent writes
`person` into it by an update and the run pays. Go test: an agent's update or approve body setting `approved_kind` is
refused or ignored. -/
theorem person_approves_run_pays :
    judgeRun (fun _ => some tRefund) (fun _ => []) 1 (lower [] (rqR sAppr) agentP) noRec = false ∧
      judgeRun (fun _ => some tRefund) (fun _ => []) 1 (lower [] (rqR sAppr) anaP) noRec = true ∧
      (wrun sz0 [] w0 [.table 1 tRefund, .publish agentP fF nm, .step 0 run1 [agt] (xPayOn noRec),
        .step 0 run1 [agt] (xPayOn recAppr)]).map (·.log) = some [false, true] := by
  decide +kernel

/-- Control (`waker_not_in_run_request`, the hypothesis `y ∉ ch` dropped): when the waker is the run's starter (the
agent), it IS among the ids of the run's request: the exception of the law is not empty. -/
theorem starter_waker_in_ids : agt ∈ (lowerRun [] (rqR sAppr) fF run1 [agt]).ids := by
  decide +kernel

/-! ## The chain of a run (L-158c) -/

/-- The chain a run started by a request of `p` carries: the accounts `p` acts through, then `p` itself. Go: the event
carries the writer's `Via` in its tag and `trigger` gives the run `model.Chain(via, ev.Actor)` (`started_via` the
writer's chain, `started_by` the writer); a manual start stores the starter's `Via` and the starter. -/
def startChain (p : Prin) : List V := p.via.getD [] ++ p.id.toList

/-- The chain of the last run when the run of chain `ch` writes the trigger of the flow `F₁`, whose run writes the
trigger of `F₂`, and so on: each write is a request of `runPrin Fᵢ` with the chain of its run. -/
def chainAt : List V → List V → List V
  | ch, [] => ch
  | ch, F :: fs => chainAt (startChain (runPrin F ch)) fs

theorem chainAt_eq : ∀ (ch fs : List V), chainAt ch fs = ch ++ fs
  | ch, [] => by simp [chainAt]
  | ch, F :: fs => by simp [chainAt, startChain, runPrin, chainAt_eq _ fs]

/-- The deny row `$actor.via has a` (`has` compiles to `eq 1` on the slot of `(via, a)`). -/
def dVia (keys : List (SetSrc × V)) (a : V) : Bool × PC := (false, eqReq (slot keys (.via, a)) (.int 1))

/-- Rule (L-158c, the chain): "an agent in the starter's chain is in `$actor.via` of EVERY request the run makes,
through any depth of flows": for a starter `p` acting through `a` (or `a` itself), and any flows `fs` each started by
the previous run's write, the request of every step of the last run holds `a` among its ids and reads
`$actor.via has a` TRUE; so a deny row on it refuses every such step, whatever the allow rows (`Cond3.deny_wins`). -/
theorem agent_stays_in_chain (p : Prin) (a : V) (ha : a ∈ p.via.getD [] ∨ p.id = some a) (fs : List V)
    (keys : List (SetSrc × V)) (hk : (SetSrc.via, a) ∈ keys) (base : Req) (F r : V) :
    a ∈ (lowerRun keys base F r (chainAt (startChain p) fs)).ids ∧
    (lowerRun keys base F r (chainAt (startChain p) fs)).f (slot keys (.via, a)) = some (bv true) ∧
    ∀ (w : W) (i : Nat) (x : Call) (v : FVer) (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC)),
      w.vers[i]? = some v → w.tabs x.c.1 = some (Cond3.perm ins rows) → dVia keys a ∈ rows →
      stepOKg sz0 keys w i r (chainAt (startChain p) fs) x = false := by
  have hin : a ∈ chainAt (startChain p) fs := by
    rw [chainAt_eq]
    refine List.mem_append_left _ ?_
    rcases ha with h | h <;> simp [startChain, h]
  have hslot : ∀ (base' : Req) (F' : V), (lowerRun keys base' F' r (chainAt (startChain p) fs)).f
      (slot keys (.via, a)) = some (bv true) := fun base' F' => by
    have hne : slot keys (.via, a) ≠ runF := fun h => absurd (h ▸ Nat.le_add_right 100 (keys.idxOf (SetSrc.via, a)) : 100 ≤ runF) (by decide)
    rw [lowerRun, run_f _ _ _ _ _ _ _ hne, lower_slot _ _ _ _ hk]
    simp [mem3, Prin.set, runPrin, hin]
  refine ⟨by simp [lowerRun, lowerRunG, hin], hslot base F, fun w i x v ins rows hv ht hd => ?_⟩
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨t, ht', hadm⟩ := ((step_judged_once keys w i r _ x).2.2 v hv).1 h
  rw [ht] at ht'; cases ht'
  refine Cond3.deny_wins ins rows w.db _ _ hd rfl ?_ hadm
  simp [dVia, eqReq, Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hslot x.q v.fid, bv, enc]

/-- The most ids a run's chain holds (Go: `fl.MaxChain`). -/
def maxChain : Nat := 8

/-- A driven step of a run of chain `ch`: `none` is the run ended in the incident `chain` before its step makes any
request (Go: `drive` checks `MaxChain` before each step; `trigger` does NOT check it, so the run beyond the bound is
still made: the trigger's read of the record and the run's row happen); else the step judged as `stepOKg`. What the
bound bounds: a run beyond it makes no request of its own. -/
def driveStep (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) : Option Bool :=
  if ch.length ≤ maxChain then some (stepOKg sz0 keys w i r ch x) else none

/-- Rule (L-158c, the bound): "a chain longer than the maximum ends the run in an incident before any step": flows
that start one another from a starter with an id end at the bound: after at least `maxChain` flows started by the
previous run's write, every step of the run is the incident, whatever the tables; below the bound a step is judged.
NOT said: that no request is made for that run at all. Go checks the bound in `drive` only, so the 9th run's trigger
still reads the record as the flow (with the over-long chain) and creates the run row; only its steps are refused. -/
theorem chain_bound (p : Prin) (hp : p.id.isSome) (fs : List V) (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V)
    (x : Call) :
    (maxChain ≤ fs.length → driveStep keys w i r (chainAt (startChain p) fs) x = none) ∧
    ((chainAt (startChain p) fs).length ≤ maxChain →
      driveStep keys w i r (chainAt (startChain p) fs) x = some (stepOKg sz0 keys w i r (chainAt (startChain p) fs) x)) := by
  refine ⟨fun h => ?_, fun h => by simp [driveStep, h]⟩
  have : (chainAt (startChain p) fs).length > maxChain := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hp
    simp [chainAt_eq, startChain, ha]; omega
  simp [driveStep, Nat.not_le.2 this]

/-- An agent `agt` acting for Ana (`{Actor: ana, Via: agt}`, policy.md: an agent for a person). -/
def anaViaAgt : Prin := ⟨some ana, kindV .person, some [agt], some [], some tAccess⟩
def viaK : List (SetSrc × V) := [(.via, agt)]
/-- Pay by anyone, and the deny row `$actor.via has agt`: the agent's limit. -/
def tAgentDeny : PT := Cond3.perm [] [(true, eqReq 0 sPay), dVia viaK agt]
def agentRun (g : SEng) (ch : List V) : Option (List Bool) :=
  (wrun g viaK w0 [seed tAgentDeny, .publish anaP fF nm, .step 0 run1 ch xPay]).map (·.log)

/-- Witness and control (`agent_stays_in_chain`): "the agent acting for Ana starts the flow; its run pays nothing, nor
does the run of a second flow its write starts; with the old shape (the run's `Via` its starter alone) the agent is
lost: Ana's run pays, and so does the second flow's". The last two conjuncts: on the old shape the run's `Via` is the
starter alone, `[ana]` and `[fF]` (the old law), and it holds no `agt`. -/
theorem old_chain_loses_agent :
    startChain anaViaAgt = [agt, ana] ∧ chainAt (startChain anaViaAgt) [fF] = [agt, ana, fF] ∧
    agentRun sz0 (startChain anaViaAgt) = some [false] ∧
    agentRun sz0 (chainAt (startChain anaViaAgt) [fF]) = some [false] ∧
    agentRun { whole := false } (startChain anaViaAgt) = some [true] ∧
    agentRun { whole := false } (chainAt (startChain anaViaAgt) [fF]) = some [true] ∧
    (startChain anaViaAgt).getLast?.toList = [ana] ∧ (chainAt (startChain anaViaAgt) [fF]).getLast?.toList = [fF] ∧
    agt ∉ (startChain anaViaAgt).getLast?.toList ∧ agt ∉ (chainAt (startChain anaViaAgt) [fF]).getLast?.toList := by
  decide +kernel

/-- Two flows that start each other with no end, from Ana: A, B, A, B, ... -/
def cyc (k : Nat) : List V := (List.range k).map fun j => if j % 2 = 0 then fF else fF2

/-- Witness (`chain_bound`, Go's TestFlowsThatStartEachOtherStopAtTheChainBound: 9 runs, 8 done, 1 incident): the
k-th run of the cycle (k = 0..8) has a chain of k+1 ids; the first 8 are judged, the 9th is the incident. -/
theorem cycle_stops_at_bound :
    (List.range 9).map (fun k => (driveStep [] (⟨[⟨fF, nm, anaP, fun _ => none⟩], fun _ => some tPay, fun _ => [], []⟩)
      0 run1 (chainAt (startChain anaP) (cyc k)) xPay).isSome) =
      [true, true, true, true, true, true, true, true, false] := by
  decide +kernel

/-- The rule before L-158d: `$actor.direct` is an empty chain alone, whatever the token. -/
def oldDirect (p : Prin) : Option V := p.id.map fun _ => bv (decide (p.via = some []))

/-- The request under the old rule. -/
def lowerOld (keys : List (SetSrc × V)) (base : Req) (p : Prin) : Req :=
  { lower keys base p with f := fun i => if i = directF then oldDirect p else (lower keys base p).f i }

/-- A service principal with no token and an empty chain (a verifier that sets no kind of token). -/
def svcNoTok : Prin := ⟨some bot, kindV .service, some [], some [], none⟩

/-- Control (`run_never_a_person`, Sources' `direct`): "under the old rule a principal with no login token and an empty
chain, a run with an empty chain or a service with no token, reads `$actor.direct` TRUE, and the settings door (the
service row and the deny row `dNotDirect`) lets it confirm; under z0's rule (an empty chain AND a login kind) both are
refused, and Ana, direct with her access token, still confirms". -/
theorem old_direct_rule_opens :
    (lowerOld [] (rqR sConfirm) (runPrin fF [])).f directF = some (bv true) ∧
    judgeRun (fun _ => some (tSet true)) (fun _ => []) setRes (lowerOld [] (rqR sConfirm) (runPrin fF [])) noRec = true ∧
    judgeRun (fun _ => some (tSet true)) (fun _ => []) setRes (lowerOld [] (rqR sConfirm) svcNoTok) noRec = true ∧
    (lowerRun [] (rqR sConfirm) fF run1 []).f directF = some (bv false) ∧
    (wrun sz0 [] w0 [.table setRes (tSet true), .publish anaP fF nm, .step 0 run1 [] xConf]).map (·.log) = some [false] ∧
    judgeRun (fun _ => some (tSet true)) (fun _ => []) setRes (lower [] (rqR sConfirm) svcNoTok) noRec = false ∧
    judgeRun (fun _ => some (tSet true)) (fun _ => []) setRes (lower [] (rqR sConfirm) anaP) noRec = true := by
  decide +kernel

end Z0laws.FlowAuthority

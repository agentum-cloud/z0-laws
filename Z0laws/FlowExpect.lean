import Z0laws.FlowSteps

/-!
# FlowExpect: a call step's `expect` names a row

The design: "`expect: [{"row": "<key>"}]`, matched against the table in force; a renamed row is an incident. Never a
bare `not_allowed`: a flow that lost its grant would quietly branch". `expected` refuses 401/403/404 on purpose
(`flow_driver.go:954-956`: "If `default`/`not_allowed` could be expected, a flow that lost its grant would quietly take
its business branch"). Before, `expect` could not take a row's refusal (the gl-lock race). The rules:
1. "`expect: [{"row": "<key>"}]` matches a refusal by that row of the table in force when the step ran; any other
   refusal (another row, the default, a missing grant, a scope) stays an incident. A row renamed or removed since the
   flow was saved: the expect matches nothing and the refusal is an incident (never a silent branch)."
2. "A bare `not_allowed` is never an expect outcome (refused at save)."
3. "The match reads the refusing row from the same judgement that refused the step (one transaction, no second read)."
4. "The flow's run authority is unchanged: an expected refusal grants nothing and writes nothing of the refused step."
And: (R3) "the stored outcome is the pair (`not_allowed`, row key); a later step reads `code` and `row`. Two row
entries differ by `row`"; (R4) "The match keeps only a refusal of the step's own call's top-level judgement (the write
the step sent, or its pre-check). A refusal of a Hook's queued write or any nested judgement is an incident even with
the same resource and row: the answer carries a top-level mark, set only by that judgement"; (R5) "The driver stores the
match's verdict (kept or incident) with the step's result when it judges; a re-drive reads that stored verdict and
never matches a stored row again."

This module extends `FlowSteps` (where the wait's `expect` is): it does not fork the run. `FlowSteps` sees a
call only as `Data.ok` (answered or not) and `Data.out` (what later steps read of it); here a call's answer is made by
the judge, the driver stores its verdict, and `lift` gives `FlowSteps.run` the `ok` and `out` of that stored verdict.
Every law of `FlowSteps` (order, `decision_binds_prefix`, `undetermined_is_incident`, the wait) holds of the lifted run.

Model.
* A permission table (`List (Row Q)`) of the step's target resource: each row has its key as the wire writes it, deny
  or allow, and its condition's three values on a request (`ev`, Cond3's answer, abstract here). The key `dflt` (`0`)
  is the string `default`, which the table schema's key pattern (`^[a-z][a-z0-9_-]{0,63}$`) also admits, so a row may
  carry it: the wire cannot tell that row from the default.
* `judge` is `Plan.refusal` (`internal/decision/judge.go:631`) with its allow path: the first deny row TRUE refuses
  `not_allowed` naming its key; else the first deny row unknown refuses `undetermined` naming its key; else an allow row
  TRUE allows; else the first allow row unknown refuses `undetermined` naming its key; else the default refuses
  `not_allowed` naming `default`. A refusal (`Refusal`) carries the resource whose table refused, the row and the code.
* A call's answer (`callAns`): the driver's check before the send (`MayCall`, `internal/flow/driver/driver.go:790`) is
  one judgement (`pre`, the table in force and the request in that check's transaction); allowed, the send is judged
  again in the call's own transaction (`send`); allowed there too, the store answers (`land : Land`: `ok`, a refusal
  of state with its code `fault c`, a refusal by policy of a NESTED judgement inside the call (`nested r`: a Hook's
  queued write, of any resource, the target's own included), or `other`: a 401, a 404, `insufficient_scope`, a Hook's
  own refusal, `operation_gone`, `not_landed`). A refusal by policy in the answer (`Ans.policy r top`) carries the
  top-level mark `top`: `callAns` sets it on the refusals of `pre` and `send` only; a nested one never has it (a `Land`
  cannot carry it). A check before the send that is no table judgement (`Before.noRow`: no table in force, a request
  not shaped, a deleted record, or the read before the check refused, `read_refused`) answers `other` (`callAnsB`).
* An `expect` entry (`Entry`) is a code (`.code c`, Go's `Expectable`: `action_refused`, `unique_conflict`,
  `precondition_failed`) or a row (`.row k`). `matchG` is the driver's match when it judges: a code entry takes a
  refusal of state with that code; a row entry takes a refusal by policy with the top-level mark, of the step's own
  target resource, code `not_allowed`, naming that key. `kept` is the first entry that matches; it reads the answer
  alone (no table, no second read).
* `saveOk` is the save check: a code entry only from `expectable` (so never `not_allowed`), a row entry never
  `default`.
* The stored verdict (`Stored`, rule R5): `store` keeps, when the driver judges, `ok`, or `kept e` (the entry the
  match kept), or `refused code row?` (not kept; the row it names is kept for the reader, as the worst case). A
  re-drive reads it by `keptRow`, which takes only `kept e`.
* What a later step reads (`outs`, rule R3): a kept code entry `c` gives `code = c` and `row` empty; a kept row entry
  `k` gives `code = not_allowed` and `row = k`. `codeO` is FlowSteps' output `code`, `rowO` the output `row`.
* `lift C W` is the `FlowSteps.Data` of a world `W` (the input, each call's outputs and answer, the waits, the instants)
  under the steps' targets and expects `C`, read from the stored verdict: a call answered when it stored `ok` or
  `kept`; a kept refusal's outputs are `outs e`; an `ok` answer's `code` and `row` are empty.

Laws.
* `judge_refuse_res`, `named_refusal_is_true_deny` (a `not_allowed` refusal naming a key other than `default` is a deny
  row of that key TRUE on the request in that judgement), `true_deny_named`, `judge_default`.
* `kept_policy_iff`: a refusal by policy is kept exactly by the entry `.row` of its row, listed, when it has the
  top-level mark, is of the step's target and `not_allowed`. `kept_ok`, `kept_other`: never kept.
* Law 1 and 3: `expect_row_iff`: the step keeps `.row k` iff it lists it and the judgement that refused it (the check
  before the send, or the send's when the check allowed) refused `not_allowed` by `k` for the target, whatever the
  store answered after; `kept_row_is_true_deny`: then a deny row keyed `k` of THAT judgement's table held TRUE on THAT
  judgement's request; `removed_row_never_kept`: a key no row of either judgement's table carries is never kept (a row
  renamed or removed since the save); `nested_never_kept`: a nested refusal is never kept, whatever its resource and
  row; `unexpected_never_kept`: under a saved expect, the default (a lost grant), `undetermined`, and a refusal of
  another table are never kept; `no_row_before_never_kept`: a refusal before the send that is no table judgement is
  never kept.
* Law 2: `saved_no_bare` (a saved expect lists neither `not_allowed` nor `{"row": "default"}`);
  `no_true_deny_never_kept` (under a saved expect, a refusal by policy with no deny row TRUE in either judgement, a lost
  grant among them, is never kept).
* Law 4: `ok_needs_both_allow` (an `ok` answer, the only one with an effect, needs both judgements to allow and the
  store to answer `ok`; `callAns` takes no expect, so this holds by its signature for every expect: the Go-list item
  6 is its check); `kept_never_ok` (a kept refusal is never `ok`: the step applied nothing).
* Rule R5: `stored_read_agrees` (the stored verdict read back is the verdict the match gave when it judged);
  `store_ok_iff`.
* Rule R3: `outs_read_apart` (two different entries differ in `code` or in `row`).
* On the run: `call_expected_goes_on` (a call whose refusal is kept (entry `e`), not skipped, its `when` determined,
  its values bound, no `end`, is decided `done`; every later step reads its outputs as `outs e`, and so tells `e` from
  every other entry); `call_unexpected_is_incident` (a call not `ok` whose refusal is not kept is `incident` `call`);
  `call_completes_needs_ok_or_kept`.
Witnesses: `gl_lock_race_goes_on` (the check before the send allowed, the lock row TRUE in the send's
transaction: with `{"row": locked}` the run takes the lock branch and ends `done`; without it, `incident`; no race:
the close branch); `refused_before_send_goes_on` (a refusal before the send); `two_rows_read_apart` (two row entries: the later
steps read which row refused); `renamed_row_incident`; `lost_grant_incident` (the grant removed; and an allow row
unknown); `other_table_incident`; `nested_same_table_incident` (the step's own judgements allow, a Hook's write of
another record of the same resource is refused by the listed row: `incident`); `no_row_before_incident`;
`action_only_row_incident` (under an allow row alone the second lock is refused by `default`).
Controls: `bare_not_allowed_branches`; `default_row_branches`; `key_only_takes_undetermined`; `second_read_branches`
(the row read again from a later judgement: a lost grant branches); `deep_match_branches` (the match without the
top-level mark: the nested refusal branches); `rematch_stored_row_keeps` (a re-drive matching the stored row again,
which has no resource and no mark: the nested refusal and the other table's, refused when judged, come back kept).

What it does NOT say. The rows' conditions are abstract (`ev`); Cond3 judges them. A refusal by the fields an allow
row gives (the allow row TRUE, the fields refused) names `default` in Go and is not modelled apart: it is the default
here, never kept. A record the run cannot get answers 404 (`other`), never kept. The step-up 401 (a run has no `amr`,
`flow_host.go:49-51`) is `other`. How the driver sends, retries and settles (`FlowTry`, `FlowSettle`), compensation
(`FlowMoves`: a step whose row is `failed` is no target). That a refused call writes nothing: its transaction rolls
back whole (`Replay.inner_refusal_rolls_back`); here "applied nothing" is "the answer is not `ok`". The save of the
table (row keys unique within a version: `Row.key` is the row's identity, and a key reused by a new row is that row).
The run laws hold for any `W.ans`; the witnesses compose `callAns` by hand.

The world the Go must make true (each a test):
1. The driver's match reads the refusing row and code from the answer of the judgement that refused the step: the
   send's, and for the check before the send the `Why` of `MayCall`'s own judgement, through an internal path
   (`flow_host.go:30` asks the public `z0.Allowed`, which strips the row, `internal/engine/allowed.go:103`), never a
   second judgement or a read of the table.
2. That answer carries the refusing table's resource and the top-level mark, set only by the step's own call's
   top-level judgement (the request the step sent, no Outer, depth 0; or its pre-check); a Hook's queued write
   (`internal/engine/writer.go:142-166`, whose refusal `settle` returns as the call's, `handle.go:209-218`) never sets
   it. A row entry matches only a refusal with the mark, code `not_allowed`, not a step-up, of the step's target,
   naming the key; never `undetermined`, `default`, `insufficient_scope`, a Hook's refusal, a 401 or a 404
   (`expected`, `internal/flow/driver/driver.go:917`). Tests: a Hook of the target resource writes another record of
   it, refused by the listed row: `incident`; an other-table refusal naming the listed key: `incident`.
3. A refusal with no `Why` (no table in force, a request not shaped, a deleted record, `read_refused`) is never
   matched. Docs: a deny row that also matches `get` makes the read before the check `read_refused` (and the send's
   refusal a 404), so an `expect` of it is unreachable.
4. The save refuses (`bad_code`) a bare `not_allowed`, `undetermined`, `insufficient_scope`, `read_refused`,
   `operation_gone`, `not_landed`, `{"row": "default"}` and a key not of the table key's form; a code entry stays
   within `Expectable`.
5. The driver stores the verdict with the step's result when it judges: a kept refusal stays `failed` (never
   `completed`: no compensation target), and stores the entry it kept; a re-drive (`Kept`, `internal/flow/judge.go:73`)
   reads that stored verdict and never matches a stored row again (`CallRefusals`' bar on `not_allowed` is lifted for
   a stored kept row entry only). Test: an other-table 403 naming the listed key, and the nested one, re-driven: still
   `incident`.
6. Later steps read a kept row entry as `code = not_allowed` and `row = <key>`, a kept code entry as `code = <code>`
   and `row` empty, every other output empty; `outputsOf` (`judge.go:127-129`) declares `row` with `expect`, and a
   step with `expect` declares no output of its own named `code` or `row` (the model reserves both, `codeO`, `rowO`);
   the row keeps no table name, version or `near`.
7. A renamed or removed row: the refusal names another key or `default`, and the run is `incident`.
8. The expect changes no judgement: the run's account, its `Via` and its scopes are the same with and without it.
-/

namespace Z0laws.FlowExpect

open Z0laws.FlowSteps Z0laws.Cond3

/-- A row of a permission table: its key as the wire writes it (`dflt` is the string `default`), deny or allow, and
its condition's three values on a request. -/
structure Row (Q : Type) where
  key : ℕ
  deny : Bool
  ev : Q → Option Bool

/-- The wire key `default`: the row a refusal names when no row refused. -/
def dflt : ℕ := 0

/-- The code of a refusal by policy: `not_allowed` (a deny row TRUE, or the default) or `undetermined`. -/
inductive PCode | notAllowed | undetermined
  deriving DecidableEq

/-- A refusal by policy as its answer carries it: the resource whose table refused, the row it names, the code. -/
structure Refusal where
  res : ℕ
  row : ℕ
  code : PCode
  deriving DecidableEq

inductive Verdict | allow | refuse (r : Refusal)
  deriving DecidableEq

/-- `Plan.refusal` with its allow path: the judgement of a request `q` by the table `T` of resource `res`. -/
def judge {Q : Type} (res : ℕ) (T : List (Row Q)) (q : Q) : Verdict :=
  match T.find? (fun r => r.deny && decide (r.ev q = some true)) with
  | some r => .refuse ⟨res, r.key, .notAllowed⟩
  | none =>
    match T.find? (fun r => r.deny && decide (r.ev q = none)) with
    | some r => .refuse ⟨res, r.key, .undetermined⟩
    | none =>
      if T.any (fun r => !r.deny && decide (r.ev q = some true)) then .allow
      else match T.find? (fun r => !r.deny && decide (r.ev q = none)) with
        | some r => .refuse ⟨res, r.key, .undetermined⟩
        | none => .refuse ⟨res, dflt, .notAllowed⟩

/-- One judgement: the table in force in the judging transaction, and the request as it judges it. -/
structure Shot (Q : Type) where
  T : List (Row Q)
  q : Q

/-- A call's answer: a refusal by policy with its top-level mark, a refusal of state with its code, another end
(`other`), or `ok`. -/
inductive Ans | ok | policy (r : Refusal) (top : Bool) | fault (c : ℕ) | other
  deriving DecidableEq

/-- What the store answers once both judgements allowed: `ok`, a refusal of state, a refusal by policy of a nested
judgement (a Hook's queued write), or another end. It carries no top-level mark. -/
inductive Land | ok | nested (r : Refusal) | fault (c : ℕ) | other
  deriving DecidableEq

def Land.ans : Land → Ans
  | .ok => .ok
  | .nested r => .policy r false
  | .fault c => .fault c
  | .other => .other

/-- The answer of a call to resource `res`: the check before the send, then the send's own judgement (each refusal
with the top-level mark), then the store. -/
def callAns {Q : Type} (res : ℕ) (pre send : Shot Q) (land : Land) : Ans :=
  match judge res pre.T pre.q with
  | .refuse r => .policy r true
  | .allow =>
    match judge res send.T send.q with
    | .refuse r => .policy r true
    | .allow => land.ans

/-- The check before the send: a table judgement, or a refusal that is none (no table in force, a request not shaped,
a deleted record, the read before it refused). -/
inductive Before (Q : Type) | judged (pre : Shot Q) | noRow

def callAnsB {Q : Type} (res : ℕ) : Before Q → Shot Q → Land → Ans
  | .judged pre, send, land => callAns res pre send land
  | .noRow, _, _ => .other

/-- An entry of `expect`: a code, or `{"row": k}`. -/
inductive Entry | code (c : ℕ) | row (k : ℕ)
  deriving DecidableEq

/-- The codes: `action_refused` 1, `unique_conflict` 2, `precondition_failed` 3 (Go `Expectable`), `not_allowed` 4,
`undetermined` 5. -/
def notAllowedC : ℕ := 4
def expectable : List ℕ := [1, 2, 3]
def wireCode : PCode → ℕ
  | .notAllowed => 4
  | .undetermined => 5

/-- Switches for the controls; z0 is all off. `bare`: a code entry also matches a refusal by policy of that code.
`keyOnly`: a row entry matches the row named whatever the code. `deep`: a row entry matches without the top-level
mark. -/
structure Mode where
  bare : Bool := false
  keyOnly : Bool := false
  deep : Bool := false

def z0m : Mode := {}

/-- The driver's match of one entry against the answer, for a step whose target is `res`. -/
def matchG (g : Mode) (res : ℕ) : Entry → Ans → Bool
  | .code c, .fault c' => c == c'
  | .code c, .policy r _ => g.bare && c == wireCode r.code
  | .row k, .policy r top => (g.deep || top) && r.res == res && r.row == k && (g.keyOnly || r.code == .notAllowed)
  | _, _ => false

/-- A call step's target resource and its `expect`. -/
structure Call where
  res : ℕ
  expect : List Entry

/-- The entry the step keeps: the first that matches the answer; `none`: the refusal is not expected. -/
def keptG (g : Mode) (c : Call) (a : Ans) : Option Entry := c.expect.find? (fun e => matchG g c.res e a)

abbrev kept := keptG z0m

/-- The save check of an `expect`. -/
def saveOk (e : List Entry) : Bool :=
  e.all fun
    | .code c => expectable.contains c
    | .row k => k != dflt

/-- The verdict the driver stores with the step's result when it judges (rule R5). -/
inductive Stored | ok | kept (e : Entry) | refused (code : ℕ) (row : Option ℕ)
  deriving DecidableEq

def storeG (g : Mode) (c : Call) (a : Ans) : Stored :=
  match keptG g c a with
  | some e => .kept e
  | none =>
    match a with
    | .ok => .ok
    | .policy r _ => .refused (wireCode r.code) (some r.row)
    | .fault f => .refused f none
    | .other => .refused 0 none

abbrev store := storeG z0m

/-- A re-drive reads the stored verdict: only a stored `kept` is kept. -/
def keptRow : Stored → Option Entry
  | .kept e => some e
  | _ => none

def okOf : Stored → Bool
  | .refused _ _ => false
  | _ => true

/-- The output `row` of a call step (FlowSteps' `codeO` is `code`). -/
def rowO : ℕ := 2

/-- What a later step reads of a kept entry (rule R3): a code entry, `code` and no `row`; a row entry, `code =
not_allowed` and `row`. -/
def outs : Entry → ℕ → Option ℚ
  | .code c, o => if o = codeO then some (c : ℚ) else none
  | .row k, o => if o = codeO then some (notAllowedC : ℚ) else if o = rowO then some (k : ℚ) else none

/-- The world a run meets: the input, each call's outputs (when `ok`), each call's answer, the waits, the instants. -/
structure World where
  inp : ℕ → Option ℚ
  out : ℕ → ℕ → Option ℚ
  ans : ℕ → Ans
  wo : ℕ → Option Bool
  inst : ℕ → ℚ

/-- What `FlowSteps` sees of the world: each call's verdict stored when judged, read back. -/
def liftG (g : Mode) (C : ℕ → Call) (W : World) : Data :=
  ⟨W.inp,
   fun i o =>
    match storeG g (C i) (W.ans i) with
    | .ok => if o = codeO ∨ o = rowO then none else W.out i o
    | .kept e => outs e o
    | .refused _ _ => none,
   fun i => okOf (storeG g (C i) (W.ans i)),
   W.wo, W.inst⟩

abbrev lift := liftG z0m

/-! ## The judge -/

theorem judge_refuse_res {Q : Type} (res : ℕ) (T : List (Row Q)) (q : Q) (r : Refusal)
    (h : judge res T q = .refuse r) : r.res = res := by
  unfold judge at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h <;> (cases h; rfl)

/-- A refusal `not_allowed` naming a key other than `default` is a deny row of that key, TRUE on the request. -/
theorem named_refusal_is_true_deny {Q : Type} (res : ℕ) (T : List (Row Q)) (q : Q) (res' k : ℕ)
    (h : judge res T q = .refuse ⟨res', k, .notAllowed⟩) (hk : k ≠ dflt) :
    ∃ r ∈ T, r.deny = true ∧ r.key = k ∧ r.ev q = some true := by
  unfold judge at h
  split at h
  · rename_i r hr
    cases h
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨r, List.mem_of_find?_eq_some hr, hp.1, rfl, hp.2⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact absurd rfl hk

/-- The first deny row TRUE refuses, naming its key. -/
theorem true_deny_named {Q : Type} (res : ℕ) (T : List (Row Q)) (q : Q) (r : Row Q)
    (h : T.find? (fun r => r.deny && decide (r.ev q = some true)) = some r) :
    judge res T q = .refuse ⟨res, r.key, .notAllowed⟩ := by
  simp [judge, h]

/-- With no row TRUE or unknown (a lost grant: no allow row holds, no deny row does), the default refuses. -/
theorem judge_default {Q : Type} (res : ℕ) (T : List (Row Q)) (q : Q) (h : ∀ r ∈ T, r.ev q = some false) :
    judge res T q = .refuse ⟨res, dflt, .notAllowed⟩ := by
  have h1 : T.find? (fun r => r.deny && decide (r.ev q = some true)) = none :=
    List.find?_eq_none.2 fun r hr => by simp [h r hr]
  have h2 : T.find? (fun r => r.deny && decide (r.ev q = none)) = none :=
    List.find?_eq_none.2 fun r hr => by simp [h r hr]
  have h3 : T.any (fun r => !r.deny && decide (r.ev q = some true)) = false :=
    List.any_eq_false.2 fun r hr => by simp [h r hr]
  have h4 : T.find? (fun r => !r.deny && decide (r.ev q = none)) = none :=
    List.find?_eq_none.2 fun r hr => by simp [h r hr]
  simp [judge, h1, h2, h3, h4]

/-! ## The match -/

theorem match_policy (c : Call) (r : Refusal) (top : Bool) (e : Entry) :
    matchG z0m c.res e (.policy r top) = true ↔
      e = .row r.row ∧ top = true ∧ r.res = c.res ∧ r.code = .notAllowed := by
  cases e with
  | code k => simp [matchG, z0m]
  | row k =>
    simp only [matchG, z0m, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Entry.row.injEq]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; exact ⟨h2.symm, h0, h1, h3⟩
    · rintro ⟨h1, h0, h2, h3⟩; exact ⟨⟨⟨h0, h2⟩, h1.symm⟩, h3⟩

/-- A refusal by policy is kept exactly by the entry `.row` of its row, listed, when it has the top-level mark, is of
the step's target and `not_allowed`. -/
theorem kept_policy_iff (c : Call) (r : Refusal) (top : Bool) (e : Entry) :
    kept c (.policy r top) = some e ↔
      e = .row r.row ∧ Entry.row r.row ∈ c.expect ∧ top = true ∧ r.res = c.res ∧ r.code = .notAllowed := by
  change c.expect.find? (fun e => matchG z0m c.res e (.policy r top)) = some e ↔ _
  constructor
  · intro h
    have hp : matchG z0m c.res e (.policy r top) = true :=
      List.find?_some (p := fun e => matchG z0m c.res e (.policy r top)) h
    obtain ⟨rfl, h1, h2, h3⟩ := (match_policy c r top e).1 hp
    exact ⟨rfl, List.mem_of_find?_eq_some h, h1, h2, h3⟩
  · rintro ⟨rfl, hm, h1, h2, h3⟩
    have hs : (c.expect.find? (fun e => matchG z0m c.res e (.policy r top))).isSome = true :=
      List.find?_isSome.2 ⟨_, hm, (match_policy c r top _).2 ⟨rfl, h1, h2, h3⟩⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hs
    have hp : matchG z0m c.res e' (.policy r top) = true :=
      List.find?_some (p := fun e => matchG z0m c.res e (.policy r top)) he'
    rw [he', ((match_policy c r top e').1 hp).1]

/-- An answer `ok` is never kept. -/
theorem kept_ok (g : Mode) (c : Call) : keptG g c .ok = none :=
  List.find?_eq_none.2 fun e _ => by cases e <;> simp [matchG]

theorem kept_other (g : Mode) (c : Call) : keptG g c .other = none :=
  List.find?_eq_none.2 fun e _ => by cases e <;> simp [matchG]

/-- Law 4: a kept refusal is never `ok`: the step applied nothing. -/
theorem kept_never_ok (g : Mode) (c : Call) (a : Ans) (e : Entry) (h : keptG g c a = some e) : a ≠ .ok := by
  rintro rfl; rw [kept_ok] at h; cases h

/-- Law 4: an answer `ok`, the only one with an effect, needs both judgements to allow and the store to answer `ok`. -/
theorem ok_needs_both_allow {Q : Type} (res : ℕ) (pre send : Shot Q) (land : Land) (h : callAns res pre send land = .ok) :
    judge res pre.T pre.q = .allow ∧ judge res send.T send.q = .allow ∧ land = .ok := by
  unfold callAns at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 _ h2; refine ⟨h1, h2, ?_⟩; cases land <;> first | rfl | cases h

/-- Law 1 (rule R4): a refusal of a nested judgement (a Hook's queued write) is never kept, whatever its resource and
row. -/
theorem nested_never_kept (c : Call) (r : Refusal) : kept c (Land.nested r).ans = none := by
  rcases hk : kept c (.policy r false) with _ | e
  · exact hk
  · cases ((kept_policy_iff c r false e).1 hk).2.2.1

theorem land_row_never_kept (c : Call) (land : Land) (k : ℕ) : kept c land.ans ≠ some (.row k) := by
  intro h
  cases land with
  | ok =>
    have h0 : kept c .ok = none := kept_ok z0m c
    rw [show Land.ans .ok = .ok from rfl, h0] at h; cases h
  | other =>
    have h0 : kept c .other = none := kept_other z0m c
    rw [show Land.ans .other = .other from rfl, h0] at h; cases h
  | nested r => rw [nested_never_kept] at h; cases h
  | fault f =>
    have h' : c.expect.find? (fun e => matchG z0m c.res e (.fault f)) = some (.row k) := h
    simpa [matchG] using List.find?_some h'

/-- Law 1 and 3: the step keeps `{"row": k}` iff it lists it and the judgement that refused it (the check before the
send; or, that check allowing, the send's own) refused `not_allowed` naming `k` for the step's target, whatever the
store answered after. -/
theorem expect_row_iff {Q : Type} (c : Call) (pre send : Shot Q) (land : Land) (k : ℕ) :
    kept c (callAns c.res pre send land) = some (.row k) ↔ Entry.row k ∈ c.expect ∧
      (judge c.res pre.T pre.q = .refuse ⟨c.res, k, .notAllowed⟩ ∨
        (judge c.res pre.T pre.q = .allow ∧ judge c.res send.T send.q = .refuse ⟨c.res, k, .notAllowed⟩)) := by
  unfold callAns
  rcases hp : judge c.res pre.T pre.q with _ | ⟨rr, rk, rc⟩
  · dsimp only
    rcases hs : judge c.res send.T send.q with _ | ⟨sr, sk, sc⟩
    · dsimp only
      constructor
      · intro h; exact absurd h (land_row_never_kept c land k)
      · rintro ⟨-, h | ⟨-, h⟩⟩ <;> cases h
    · have := judge_refuse_res _ _ _ _ hs
      simp only at this; subst this
      rw [kept_policy_iff]
      constructor
      · rintro ⟨⟨⟩, hm, -, -, rfl⟩; exact ⟨hm, .inr ⟨rfl, rfl⟩⟩
      · rintro ⟨hm, h | ⟨-, h⟩⟩
        · cases h
        · cases h; exact ⟨rfl, hm, rfl, rfl, rfl⟩
  · dsimp only
    have := judge_refuse_res _ _ _ _ hp
    simp only at this; subst this
    rw [kept_policy_iff]
    constructor
    · rintro ⟨⟨⟩, hm, -, -, rfl⟩; exact ⟨hm, .inl rfl⟩
    · rintro ⟨hm, h | ⟨h, -⟩⟩
      · cases h; exact ⟨rfl, hm, rfl, rfl, rfl⟩
      · cases h

/-- Law 1 and 3: a kept `{"row": k}` (not `default`) was a deny row keyed `k` of the table in force in the judgement
that refused, TRUE on that judgement's request. -/
theorem kept_row_is_true_deny {Q : Type} (c : Call) (pre send : Shot Q) (land : Land) (k : ℕ) (hk : k ≠ dflt)
    (h : kept c (callAns c.res pre send land) = some (.row k)) :
    (∃ r ∈ pre.T, r.deny = true ∧ r.key = k ∧ r.ev pre.q = some true) ∨
      (judge c.res pre.T pre.q = .allow ∧ ∃ r ∈ send.T, r.deny = true ∧ r.key = k ∧ r.ev send.q = some true) := by
  rcases ((expect_row_iff c pre send land k).1 h).2 with h1 | ⟨h0, h1⟩
  · exact .inl (named_refusal_is_true_deny _ _ _ _ _ h1 hk)
  · exact .inr ⟨h0, named_refusal_is_true_deny _ _ _ _ _ h1 hk⟩

/-- Law 1: a key that no row of either judgement's table carries (a row renamed or removed since the save) is never
kept. -/
theorem removed_row_never_kept {Q : Type} (c : Call) (pre send : Shot Q) (land : Land) (k : ℕ) (hk : k ≠ dflt)
    (hpre : ∀ r ∈ pre.T, r.key ≠ k) (hsend : ∀ r ∈ send.T, r.key ≠ k) :
    kept c (callAns c.res pre send land) ≠ some (.row k) := by
  intro h
  rcases kept_row_is_true_deny c pre send land k hk h with ⟨r, hr, -, hrk, -⟩ | ⟨-, r, hr, -, hrk, -⟩
  · exact hpre r hr hrk
  · exact hsend r hr hrk

/-- Law 1 (L3): a refusal before the send that is no table judgement is never kept. -/
theorem no_row_before_never_kept {Q : Type} (c : Call) (send : Shot Q) (land : Land) :
    kept c (callAnsB c.res (.noRow : Before Q) send land) = none :=
  kept_other z0m c

/-- Law 2: a saved expect lists neither a bare `not_allowed` nor `{"row": "default"}`. -/
theorem saved_no_bare (e : List Entry) (h : saveOk e = true) :
    Entry.code notAllowedC ∉ e ∧ Entry.row dflt ∉ e := by
  simp only [saveOk, List.all_eq_true] at h
  exact ⟨fun hm => by simpa [expectable, notAllowedC] using h _ hm, fun hm => by simpa using h _ hm⟩

/-- Law 1 and 2: under a saved expect, the default (a lost grant), `undetermined`, and a refusal by another resource's
table are never kept, whatever the expect lists. -/
theorem unexpected_never_kept (c : Call) (hs : saveOk c.expect = true) (r : Refusal) (top : Bool)
    (h : r.row = dflt ∨ r.code = .undetermined ∨ r.res ≠ c.res) : kept c (.policy r top) = none := by
  rcases hk : kept c (.policy r top) with _ | e
  · rfl
  · obtain ⟨-, hm, -, h2, h3⟩ := (kept_policy_iff c r top e).1 hk
    rcases h with h | h | h
    · exact absurd (h ▸ hm) (saved_no_bare _ hs).2
    · rw [h3] at h; cases h
    · exact absurd h2 h

/-- Law 2: under a saved expect, a refusal by policy with no deny row TRUE in either judgement (a lost grant, an allow
row unknown, the default) is never kept, whatever the expect lists: the step is an incident, never a branch. -/
theorem no_true_deny_never_kept {Q : Type} (c : Call) (hs : saveOk c.expect = true) (pre send : Shot Q)
    (land : Land) (r : Refusal) (top : Bool) (hpol : callAns c.res pre send land = .policy r top)
    (hpre : ∀ x ∈ pre.T, x.deny = true → x.ev pre.q ≠ some true)
    (hsend : ∀ x ∈ send.T, x.deny = true → x.ev send.q ≠ some true) :
    kept c (callAns c.res pre send land) = none := by
  rcases hk : kept c (callAns c.res pre send land) with _ | e
  · rfl
  · rw [hpol] at hk
    obtain ⟨rfl, hm, -, -, -⟩ := (kept_policy_iff c r top e).1 hk
    have hd : r.row ≠ dflt := fun h => (saved_no_bare _ hs).2 (h ▸ hm)
    rw [← hpol] at hk
    rcases kept_row_is_true_deny c pre send land r.row hd hk with ⟨x, hx, hd', -, ht⟩ | ⟨-, x, hx, hd', -, ht⟩
    · exact absurd ht (hpre x hx hd')
    · exact absurd ht (hsend x hx hd')

/-! ## The stored verdict (rule R5) and what a later step reads (rule R3) -/

/-- Rule R5: the stored verdict read back is the verdict the match gave when it judged. -/
theorem stored_read_agrees (g : Mode) (c : Call) (a : Ans) : keptRow (storeG g c a) = keptG g c a := by
  unfold storeG
  rcases h : keptG g c a with _ | e
  · cases a <;> rfl
  · rfl

theorem store_ok_iff (g : Mode) (c : Call) (a : Ans) : storeG g c a = .ok ↔ a = .ok := by
  unfold storeG
  rcases h : keptG g c a with _ | e
  · cases a <;> simp
  · simp only [reduceCtorEq, false_iff]; exact kept_never_ok g c a e h

theorem okOf_store (c : Call) (a : Ans) : okOf (store c a) = (decide (a = .ok) || (kept c a).isSome) := by
  unfold store storeG
  rcases h : keptG z0m c a with _ | e
  · cases a <;> simp [okOf, h]
  · have h' : kept c a = some e := h
    simp [okOf, kept_never_ok z0m c a e h, h']

/-- Rule R3: two different entries are read apart, by `code` or by `row`. -/
theorem outs_read_apart (e e' : Entry) (h : e ≠ e') : ∃ o, outs e o ≠ outs e' o := by
  cases e with
  | code c =>
    cases e' with
    | code c' => exact ⟨codeO, by simpa [outs] using fun h' => h (by rw [h'])⟩
    | row k => exact ⟨rowO, by simp [outs, codeO, rowO]⟩
  | row k =>
    cases e' with
    | code c => exact ⟨rowO, by simp [outs, codeO, rowO]⟩
    | row k' => exact ⟨rowO, by simpa [outs, codeO, rowO] using fun h' => h (by rw [h'])⟩

/-! ## On the run -/

theorem lift_ok (C : ℕ → Call) (W : World) (i : ℕ) :
    (lift C W).ok i = (decide (W.ans i = .ok) || (kept (C i) (W.ans i)).isSome) :=
  okOf_store (C i) (W.ans i)

/-- A call completes (its `answered` is `none`) only when it is `ok` or its refusal is kept. -/
theorem call_answered (C : ℕ → Call) (W : World) (i : ℕ) (s : Step) (hw : s.wait = false) :
    answered (lift C W) i s = none ↔ (W.ans i = .ok ∨ (kept (C i) (W.ans i)).isSome = true) := by
  simp only [answered, hw, lift_ok, Bool.false_eq_true, ite_false]
  split_ifs with h <;> simp_all

/-- Law (the run): a call completes (`done` or `ended`) only when its answer is `ok` or its refusal is kept. -/
theorem call_completes_needs_ok_or_kept (d : List Step) (C : ℕ → Call) (W : World) (x : ℕ × Dec)
    (hx : x ∈ run d (lift C W)) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = false → x.2 = .done ∨ x.2 = .ended →
      W.ans x.1 = .ok ∨ (kept (C x.1) (W.ans x.1)).isSome = true) := by
  obtain ⟨s, hs, -, hc⟩ := undetermined_is_incident d (lift C W) x hx
  exact ⟨s, hs, fun hw hd => (call_answered C W x.1 s hw).1 (hc hd).2.2.1⟩

/-- Law 1 (the run): a call whose answer is not `ok` and whose refusal is not kept, not skipped, its `when`
determined and its values bound, is `incident` (`call`). -/
theorem call_unexpected_is_incident (d : List Step) (C : ℕ → Call) (W : World) (x : ℕ × Dec)
    (hx : x ∈ run d (lift C W)) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = false → W.ans x.1 ≠ .ok → kept (C x.1) (W.ans x.1) = none →
      x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
      (body z0 (lift C W) x.1 (ranBefore (run d (lift C W)) x.1) s.vals).isSome = true → x.2 = .incident .call) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d (lift C W) x hx
  refine ⟨s, hs, fun hw hok hk hsk hwh hv => ?_⟩
  have ha : answered (lift C W) x.1 s = some .call := by
    simp [answered, hw, lift_ok, hok, hk]
  obtain ⟨vs, hb⟩ := Option.isSome_iff_exists.1 hv
  have ht : tail1 z0 (lift C W) x.1 s (ranBefore (run d (lift C W)) x.1) = .incident .call := by
    simp [tail1, ha, hb]
  rw [he] at hsk hwh ⊢
  rcases dec1_cases (lift C W) x.1 s (ranBefore (run d (lift C W)) x.1) with
    ⟨-, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩
  · rw [h, ht]
  · exact absurd h hwh
  · exact absurd h hsk
  · rw [h, ht]

/-- Law 1, 4 and rule R3 (the run): a call whose refusal is kept (entry `e`), not skipped, its `when` determined, its
values bound and with no `end`, is decided `done`; every later step reads its outputs as `outs e` (a row entry:
`code = not_allowed` and `row`; a code entry: its `code`), so it tells `e` from every other entry, and reads nothing
of the refusal beyond it. The world gives a call no wait outcome (`hwo`, as `FlowSteps` assumes). -/
theorem call_expected_goes_on (d : List Step) (C : ℕ → Call) (W : World) (x : ℕ × Dec)
    (hx : x ∈ run d (lift C W)) (hwo : W.wo x.1 = none) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = false → ∀ e, kept (C x.1) (W.ans x.1) = some e →
      x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
      (body z0 (lift C W) x.1 (ranBefore (run d (lift C W)) x.1) s.vals).isSome = true → s.end? = none →
      x.2 = .done ∧ ∀ i, x.1 < i →
        (∀ o, bindR (lift C W) i (ranBefore (run d (lift C W)) i) (.out x.1 o) = .one (some (outs e o))) ∧
        ∀ e', e' ≠ e → ∃ o, bindR (lift C W) i (ranBefore (run d (lift C W)) i) (.out x.1 o) ≠
          .one (some (outs e' o))) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d (lift C W) x hx
  refine ⟨s, hs, fun hw e hk hsk hwh hv hend => ?_⟩
  have ha : answered (lift C W) x.1 s = none :=
    (call_answered C W x.1 s hw).2 (.inr (by rw [hk]; rfl))
  obtain ⟨vs, hb⟩ := Option.isSome_iff_exists.1 hv
  have ht : tail1 z0 (lift C W) x.1 s (ranBefore (run d (lift C W)) x.1) = .done := by
    simp [tail1, ha, hb, hend]
  have hd : x.2 = .done := by
    rw [he] at hsk hwh ⊢
    rcases dec1_cases (lift C W) x.1 s (ranBefore (run d (lift C W)) x.1) with
      ⟨-, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩
    · rw [h, ht]
    · exact absurd h hwh
    · exact absurd h hsk
    · rw [h, ht]
  have hm : (x.1, Dec.done) ∈ run d (lift C W) := by rw [← hd]; exact hx
  have hst : store (C x.1) (W.ans x.1) = .kept e := by
    have hk' : keptG z0m (C x.1) (W.ans x.1) = some e := hk
    simp [store, storeG, hk']
  have hread : ∀ i, x.1 < i → ∀ o,
      bindR (lift C W) i (ranBefore (run d (lift C W)) i) (.out x.1 o) = .one (some (outs e o)) := by
    intro i hi o
    have hr : ranBefore (run d (lift C W)) i x.1 = true := by simp [ranBefore, hi, hm]
    simp only [bindR, bindT, hr, ite_true]
    have hst' : storeG z0m (C x.1) (W.ans x.1) = .kept e := hst
    simp [lift, liftG, hwo, hst']
  refine ⟨hd, fun i hi => ⟨hread i hi, fun e' hne => ?_⟩⟩
  obtain ⟨o, ho⟩ := outs_read_apart e e' (Ne.symm hne)
  exact ⟨o, by rw [hread i hi o]; simpa using ho⟩

/-! ## Witnesses: the gl-lock race and a refusal before the send -/

/-- The period's table (resource 1): the deny row `locked` (key 7) holds when the period is locked (the request `q`),
then the allow row `poster` (key 2) for the run. -/
def tLock : List (Row Bool) := [⟨7, true, fun q => some q⟩, ⟨2, false, fun _ => some true⟩]

/-- The same table after the deny row was renamed `locked_v2` (key 8). -/
def tRenamed : List (Row Bool) := [⟨8, true, fun q => some q⟩, ⟨2, false, fun _ => some true⟩]

/-- The same table after the run's grant was removed (no allow row). -/
def tLost : List (Row Bool) := [⟨7, true, fun q => some q⟩]

/-- The run's grant an allow row that cannot be judged (a field it reads is missing). -/
def tLostU : List (Row Bool) := [⟨7, true, fun q => some q⟩, ⟨2, false, fun _ => none⟩]

/-- An allow row alone, whose condition is the move's `From` (the period not yet locked). -/
def tActionOnly : List (Row Bool) := [⟨2, false, fun q => some !q⟩]

/-- The deny row `locked` unknown on the request (a field it reads is missing). -/
def tUnknown : List (Row Bool) := [⟨7, true, fun _ => none⟩, ⟨2, false, fun _ => some true⟩]

/-- Two deny rows: `locked` (7) when the period is locked, `frozen` (9) when it is not; then the allow row. -/
def tTwo : List (Row Bool) := [⟨7, true, fun q => some q⟩, ⟨9, true, fun q => some !q⟩, ⟨2, false, fun _ => some true⟩]

/-- The flow: lock the period (a call to resource 1); notify when the lock was refused (`code ne null`); close when it
went through (`code eq null`). -/
def glFlow : List Step :=
  [⟨none, [], none, false, false⟩,
   ⟨some ⟨[.out 0 codeO], .notNull (.inp 0)⟩, [], none, false, false⟩,
   ⟨some ⟨[.out 0 codeO], .isNull (.inp 0)⟩, [], none, false, false⟩]

/-- The steps' targets and expects: the lock lists `ex`; the others list nothing. -/
def glC (ex : List Entry) : ℕ → Call := fun i => if i = 0 then ⟨1, ex⟩ else ⟨2, []⟩

/-- The world: the lock answers `a`; every other call answers `ok`. -/
def glW (a : Ans) : World :=
  ⟨fun _ => none, fun _ _ => none, fun i => if i = 0 then a else .ok, fun _ => none, fun _ => 0⟩

/-- Witness (the gl-lock race): the check before the send read the period open and allowed; in the send's own
transaction the period is locked and the row `locked` refuses. With `{"row": locked}` the run takes the notify branch
and ends `done`; without it, the spurious `incident` of the earlier engine; with no race, the close branch. -/
theorem gl_lock_race_goes_on :
    callAns 1 ⟨tLock, false⟩ ⟨tLock, true⟩ .ok = .policy ⟨1, 7, .notAllowed⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, true⟩ .ok))) =
        [(0, .done), (1, .done), (2, .skipped)] ∧
      outcome (run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, true⟩ .ok)))) = .done ∧
      run glFlow (lift (glC []) (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, true⟩ .ok))) = [(0, .incident .call)] ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ .ok))) =
        [(0, .done), (1, .skipped), (2, .done)] := by
  decide +kernel

/-- Witness (a refusal before the send): the check before the send is refused by the listed row; nothing is sent and the run
takes its exit without a person. -/
theorem refused_before_send_goes_on :
    callAns 1 ⟨tLock, true⟩ ⟨tLock, false⟩ .ok = .policy ⟨1, 7, .notAllowed⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLock, true⟩ ⟨tLock, false⟩ .ok))) =
        [(0, .done), (1, .done), (2, .skipped)] := by
  decide +kernel

/-- The flow with two row entries: lock; then a step when `row eq 7`, a step when `row eq 9`, a step when
`code eq not_allowed`. -/
def twoFlow : List Step :=
  [⟨none, [], none, false, false⟩,
   ⟨some ⟨[.out 0 rowO], .cmp .eq (.inp 0) (.lit 7)⟩, [], none, false, false⟩,
   ⟨some ⟨[.out 0 rowO], .cmp .eq (.inp 0) (.lit 9)⟩, [], none, false, false⟩,
   ⟨some ⟨[.out 0 codeO], .cmp .eq (.inp 0) (.lit 4)⟩, [], none, false, false⟩]

/-- Witness (rule R3): `expect: [{"row": locked}, {"row": frozen}]`; refused by `frozen`: both read `code =
not_allowed`, and the later steps tell which row refused by `row`. -/
theorem two_rows_read_apart :
    run twoFlow (lift (glC [.row 7, .row 9]) (glW (callAns 1 ⟨tTwo, false⟩ ⟨tTwo, false⟩ .ok))) =
        [(0, .done), (1, .skipped), (2, .done), (3, .done)] ∧
      run twoFlow (lift (glC [.row 7, .row 9]) (glW (callAns 1 ⟨tTwo, true⟩ ⟨tTwo, true⟩ .ok))) =
        [(0, .done), (1, .done), (2, .skipped), (3, .done)] := by
  decide +kernel

/-- Witness (law 1): the row renamed since the flow was saved: the refusal names `locked_v2`, the expect matches
nothing, the run is `incident`. -/
theorem renamed_row_incident :
    callAns 1 ⟨tRenamed, false⟩ ⟨tRenamed, true⟩ .ok = .policy ⟨1, 8, .notAllowed⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tRenamed, false⟩ ⟨tRenamed, true⟩ .ok))) =
        [(0, .incident .call)] := by
  decide +kernel

/-- Witness (law 2): the run's grant removed: the default refuses; the grant an allow row unknown: `undetermined`
naming it. The expect of the lock row matches neither: `incident`. -/
theorem lost_grant_incident :
    callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok = .policy ⟨1, dflt, .notAllowed⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok))) =
        [(0, .incident .call)] ∧
      callAns 1 ⟨tLostU, false⟩ ⟨tLostU, false⟩ .ok = .policy ⟨1, 2, .undetermined⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLostU, false⟩ ⟨tLostU, false⟩ .ok))) =
        [(0, .incident .call)] := by
  decide +kernel

/-- Witness (law 1): a refusal by a row of the same key of another resource's table (resource 9): never kept. The
answer is built by hand (`.policy ⟨9, 7, .notAllowed⟩ true`), not derived by `callAns` from two judgements. -/
theorem other_table_incident :
    run glFlow (lift (glC [.row 7]) (glW (.policy ⟨9, 7, .notAllowed⟩ true))) = [(0, .incident .call)] := by
  decide +kernel

/-- Witness (rule R4): both judgements of the step allow (the period open); a Hook's queued
write of another period of the same resource is refused by the row `locked`. The refusal names the step's resource
and the listed row, but has no top-level mark: never kept, `incident`. -/
theorem nested_same_table_incident :
    callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ (.nested ⟨1, 7, .notAllowed⟩) = .policy ⟨1, 7, .notAllowed⟩ false ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ (.nested ⟨1, 7, .notAllowed⟩)))) =
        [(0, .incident .call)] := by
  decide +kernel

/-- Witness (L3): a refusal before the send that is no table judgement (no table in force, the read refused): never
kept, `incident`. -/
theorem no_row_before_incident :
    run glFlow (lift (glC [.row 7]) (glW (callAnsB 1 (.noRow : Before Bool) ⟨tLock, true⟩ .ok))) =
      [(0, .incident .call)] := by
  decide +kernel

/-- Witness: under an allow row alone the second lock is refused by `default`, never kept: the
app names a deny row to expect it. -/
theorem action_only_row_incident :
    callAns 1 ⟨tActionOnly, false⟩ ⟨tActionOnly, true⟩ .ok = .policy ⟨1, dflt, .notAllowed⟩ true ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tActionOnly, false⟩ ⟨tActionOnly, true⟩ .ok))) =
        [(0, .incident .call)] := by
  decide +kernel

/-! ## Controls -/

/-- **Control** (law 2, a bare `not_allowed` matched by its code): the run's grant removed, the default refuses, and
the expect `not_allowed` takes it: the run goes down the notify branch and ends `done`, nobody told the grant is gone.
z0 (`lost_grant_incident`) stops `incident`; z0's save refuses the entry (`saved_no_bare`). -/
theorem bare_not_allowed_branches :
    saveOk [.code notAllowedC] = false ∧
      run glFlow (liftG { bare := true } (glC [.code notAllowedC])
          (glW (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok))) = [(0, .done), (1, .done), (2, .skipped)] ∧
      outcome (run glFlow (liftG { bare := true } (glC [.code notAllowedC])
          (glW (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok)))) = .done := by
  decide +kernel

/-- **Control** (law 2, `{"row": "default"}` admitted): z0's own match takes the default by its wire key: the lost
grant branches. Only the save check (`saveOk` false) keeps it out. -/
theorem default_row_branches :
    saveOk [.row dflt] = false ∧
      run glFlow (lift (glC [.row dflt]) (glW (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok))) =
        [(0, .done), (1, .done), (2, .skipped)] := by
  decide +kernel

/-- **Control** (law 1, a row matched by its key whatever the code): the lock row cannot be judged (a field it reads is
missing), the refusal is `undetermined` naming it, and the key-only match branches. z0 stops `incident`. -/
theorem key_only_takes_undetermined :
    callAns 1 ⟨tUnknown, false⟩ ⟨tUnknown, false⟩ .ok = .policy ⟨1, 7, .undetermined⟩ true ∧
      run glFlow (liftG { keyOnly := true } (glC [.row 7]) (glW (callAns 1 ⟨tUnknown, false⟩ ⟨tUnknown, false⟩ .ok))) =
        [(0, .done), (1, .done), (2, .skipped)] ∧
      run glFlow (lift (glC [.row 7]) (glW (callAns 1 ⟨tUnknown, false⟩ ⟨tUnknown, false⟩ .ok))) =
        [(0, .incident .call)] := by
  decide +kernel

/-- **Control** (rule R4, the match without the top-level mark): the nested refusal by the listed row of the step's
own resource is kept, and the run takes the "already locked" branch while the step's own period was open. z0
(`nested_same_table_incident`) stops `incident`. -/
theorem deep_match_branches :
    run glFlow (liftG { deep := true } (glC [.row 7])
        (glW (callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ (.nested ⟨1, 7, .notAllowed⟩)))) =
      [(0, .done), (1, .done), (2, .skipped)] := by
  decide +kernel

/-- The match with a second read: a refusal by policy is matched against the table read again at a later judgement
(`later`), not against the refusal's own row. -/
def keptAgain {Q : Type} (c : Call) (later : Shot Q) (a : Ans) : Option Entry :=
  match a with
  | .policy _ _ =>
    match judge c.res later.T later.q with
    | .refuse r => kept c (.policy r true)
    | .allow => none
  | a => kept c a

/-- **Control** (law 3, the row read again): in the send's transaction the run's grant is gone and the default refuses;
a second read after the period was locked finds the row `locked` and the step keeps it: the lost grant branches. The
match on the refusal's own row (z0, `kept`) keeps nothing. -/
theorem second_read_branches :
    keptAgain (glC [.row 7] 0) ⟨tLock, true⟩ (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok) = some (.row 7) ∧
      kept (glC [.row 7] 0) (callAns 1 ⟨tLost, false⟩ ⟨tLost, false⟩ .ok) = none := by
  decide +kernel

/-- A re-drive that matches the stored row again (Go's `Kept` re-matching `outcome.no`), which keeps no resource and no
top-level mark: a stored `not_allowed` naming a listed row is taken. -/
def rematch (c : Call) : Stored → Option Entry
  | .kept e => some e
  | .refused 4 (some k) => if Entry.row k ∈ c.expect then some (.row k) else none
  | _ => none

/-- **Control** (rule R5): the nested refusal and the other table's refusal were not kept when the
driver judged, and their stored verdict reads back as not kept (`stored_read_agrees`); matching the stored row again
on a re-drive takes both. -/
theorem rematch_stored_row_keeps :
    keptRow (store (glC [.row 7] 0) (callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ (.nested ⟨1, 7, .notAllowed⟩))) = none ∧
      rematch (glC [.row 7] 0) (store (glC [.row 7] 0)
        (callAns 1 ⟨tLock, false⟩ ⟨tLock, false⟩ (.nested ⟨1, 7, .notAllowed⟩))) = some (.row 7) ∧
      keptRow (store (glC [.row 7] 0) (.policy ⟨9, 7, .notAllowed⟩ true)) = none ∧
      rematch (glC [.row 7] 0) (store (glC [.row 7] 0) (.policy ⟨9, 7, .notAllowed⟩ true)) = some (.row 7) := by
  decide +kernel

end Z0laws.FlowExpect

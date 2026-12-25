import Z0laws.Replay
import Z0laws.ApprovalRequest
import Z0laws.Outbox
import Z0laws.ModuleWrite

/-!
# OverridePaths: an override on every path

The rule: an override runs
through the same dispatch on REST, MCP `tools/call` and `/batch`, and binds `Approval-Request`; a bulk requeue is a
`/batch` of retries. Acceptance: each path refused or accepted alike; four eyes passes on an override; a request is used
once.

Model. Part 1 reuses `Replay`'s override (`overrideRun`: `AsOperation` asks the row's names of the token, then the
module's Do runs under the mark naming the request's principal) and first run (`firstRun`, a plain write). An `Item` is
what a path hands the dispatch: a plain write or an override. REST runs one item (`run1`). MCP `tools/call` reaches a
route only through a control the document offers (`mcpRun`, `none` = "not offered now"), then runs it in process
through the same REST route; z0 offers an override's control on its row's scope alone (`offerOv`), since the row's
rules judge the Do's writes, which no question about the row foresees. `/batch` admits plain items and core's own
override routes only (`batchZ`, the admission rule: the outbox moves; a module's override, a Route of a handler's
`Only`, is refused 400 before anything runs, since a module may commit a refusal that a batch's rollback would undo),
then (`batchX`) runs each item as REST runs it alone, in order, in one transaction: the first refusal refuses the batch
and nothing commits (`batchEff`).
Part 2 reuses `ApprovalRequest`: an override citing request `i` (`XEv.ov`) binds it in ONE transaction, the
`ApprovalRequest` `run` (the check of the request, the votes counted under the policy in force, the used mark); its effect
(the business write the binding authorised, a `Done`) exists iff that transaction committed. Any other event of the
world interleaves (`XEv.ev`). Part 3 reuses `Outbox`: a `/batch` of retries is the statements of `requeue` on its rows,
in order, in ONE READ COMMITTED transaction that the first row found not dead rolls back (`reqAll`, `reqBatch`).

Laws.
* `mcp_as_rest`, `batch_as_alone`, `batch_of_one` (path equivalence): MCP accepts an override iff REST does, with the
  same effect; it offers no control exactly where the token lacks a row name (the row's scope alone decides), and there
  REST refuses for scope, naming row names the token lacks; a batch commits iff every item would commit alone, its
  refusal is the first refused item's own answer, its effect is the items' effects in order or nothing (the third
  conjunct is `batchEff` unfolded); a batch of one is REST. These are laws of `batchX`, the batches z0 runs: every
  override in them is one of core's routes (`batch_refuses_module_override`). `override_do_is_inner` holds on each
  path, since each runs `run1` (`paths_inner`: for a Do that begins with the row's write, REST and MCP commit iff the
  row's first run with the rest of the Do as inner requests does; on `/batch` that holds for core's override routes,
  and a module's override is refused, `batchZ_of_one`).
* A route may carry the mark "my handler asks the rows this action, as the caller, on this record" (`Hd`, `offerZ`).
  `marked_as_rest`: its control is there exactly where the token holds the row's names and the rows, asked by core, say
  yes; MCP admits iff REST does; where it is absent REST refuses, for scope or with the rows' no. `hidden_is_refused`: the
  same of any wider offer. `unmarked_as_before`: with no mark the scope alone decides. `owner_asks_what_core_asks`: core's
  question (`coreAsk`) and `z0.Allowed` in the owner's own Do are one (`ModuleWrite.only_owner_asks`);
  `unknown_offers_nothing`; `question_opens_no_write`: a claimed write is refused as before to everybody but its owner. The
  mark is a promise that only the handler keeps: `core_first_needs_no_promise` (core asks before it calls the handler: then
  no mark can be false), `deny_one_question_finds_a_false_mark` (one table finds it), `no_refusal_no_difference` (a mount
  cannot). Witnesses and controls `marks_cases`, `question_cases`.
* `batch_refuses_module_override`, `batchZ_of_one` (the admission rule): a batch holding an override that is not core's is
  refused 400 before anything runs and has no effect, whatever the token and the rows; a batch that runs holds only
  plain items and core's override routes and answers as `batchX`; a batch of one is REST's answer if admitted, else
  refused.
* `batch_one_isolation` (the isolation rule): a batch runs iff all its items need one isolation (`Iso`: SERIALIZABLE, or READ
  COMMITTED for an outbox item), else it is refused before anything runs (400); a batch that runs answers as `batchX`,
  and a refused one commits nothing of any item (under the admission rule every override item is a statement of core's outbox
  moves, and no Do runs in a batch).
* `binds_row_write_only` (the bind rule): in a Do of the override, a write carries the approval only if it is the row's own
  operation on the row's resource, as the request's principal.
* `override_effect_is_bound`, `override_used_once`, `override_four_eyes`, `override_uncited_needs_none`: after any trace
  of overrides and other events (votes, withdrawals, edits, other runs, aborts), every override's effect is a logged
  run; at most one effect cites a request, and it cites it iff the request is used; an effect citing `i` has `i`'s
  principal, operation, target, input and content, ran before the expiry, and counted `need` voters, pairwise separate
  accounts, allowed by `who`, none an author unless `selfOk`; an effect citing nothing ran under a policy that needs no
  vote. These are `ApprovalRequest`'s `used_once`, `run_binds`, `uncited_needs_none` and `never_widens`, read through
  the binding (Part 2 is `ApprovalRequest` under a renaming): what this module adds is that an override has an effect
  only through its binding (`xstep`), which is the Go's duty (item 7 below).
* `outbox_right_revision` (`override_four_eyes`' right revision for an outbox target): the binding compares the
  request's stamp with the run's View's, and the READ COMMITTED statement carries the View's stamp in its WHERE; with a
  stamp that never repeats on a row, a statement that applies finds the row exactly as it was at the request (no
  statement ran on it since), so the state acted on is the state approved. No SERIALIZABLE transaction reads
  `z0_outbox`: the request's stamp and the run's are read in REPEATABLE READ Views, the request's before its create's
  transaction begins (Go-must 6). `outbox_moved_fails`, `outbox_right_revision` read backwards: a row whose
  history grew after the request's read fails the binding's compare, and one that grew after the View fails the
  statement's (the create's commit and the outcomes are Go-must 7's tests).
* `req_batch_is_the_retries`, `req_batch_all_or_none` (with `reqAll_spec`), `req_batch_ok_iff`: a batch of retries that
  commits is the per-row `requeue` statements in order (`requeue_only_dead` on each: only dead rows, each made pending,
  nothing else touched); it commits iff every row is dead and no row is named twice; otherwise nothing changes.
Witnesses and controls.
* `paths_cases` (the narrowed login of `Replay.override_cases`): REST, MCP and `batchX` commit it alike (z0's `/batch`
  refuses it first, `h2_cases`); control
  `mcpUnmarked` (MCP runs `AsOperation` but skips the mark): refused the mail create; control `mcpDirect` (MCP calls the
  module's handler with no `rest.override`): refused too; control `offerByQuestion` (the control offered on the row's
  question, which an action claimed by `Only` refuses for a client's own request): MCP refuses what REST accepts. An
  offer to every token breaks `mcp_as_rest`'s third conjunct.
* `batch_cases`: retry of row `a` and discard of row `b` (outbox_message, two names): a token holding retry's name
  only is refused the batch, naming discard's; control `batchOnce` (`AsOperation` asked once, of the first override):
  it commits both.
* `batch_iso_cases`: identity's override then a plain write whose name the login lacks: refused naming it, nothing
  committed (the override's mark covers no plain item); control `nestedEff` (the override's Do in its own nested
  transaction): its move and mail stay; an outbox item with a SERIALIZABLE item: refused before anything runs. Under
  the admission rule `/batch` refuses that batch before anything runs (`h2_cases`), so the case is of `batchX` only: it shows
  what the admission keeps out.
* `h2_cases`: identity's `change_password`, which REST admits, is refused by `/batch`, alone and with a plain write,
  with no effect; core's bulk retry and discard runs as `batchX`; control (`batchIso`, the admission dropped): `/batch`
  commits identity's override.
* `binds_cases`: a Do that writes the row's move and then a `patch` of the same record: z0 binds the move only; control
  `bindsNoOp` (`Citation.Bind` before the bind rule, resource and principal): it binds the patch too.
* `override_cases_approval` (Alice's agent proposes a refund, Alice confirms, the agent runs the override): one effect,
  a second override citing the same request has none, an override citing nothing has none (policy 0 needs a vote), an
  aborted binding leaves the request open and the retry has one; control (item 5, `split` with no mark: a binding that
  checks the request and marks nothing, as `approval.Readable` does): two effects from one request.
* `outbox_bind_cases`: a row approved dead at 5 attempts, requeued by someone else, dead again at 5: the history's length
  refuses the old approval; control `viewVersion` (the view's `version`, `attempts * 4 + rank`, which a requeue resets):
  it applies; control `oxNoCompare` (no compare in the binding): it applies.
* `req_batch_cases`: a batch of two dead rows makes both pending; a dead and a pending row: nothing changes; the same
  row twice: nothing changes; control `perRow` (each retry its own transaction, stop at the first refusal): the dead
  row stays pending though the batch was refused.

What it does NOT say. The rows are held fixed for a batch, as in `Replay.batchRun` (an item's rows in z0 may read what an
earlier item wrote). A module that commits a refusal (a Do that commits, then a 4xx) is not modelled: `run1`'s refusal
commits nothing, which holds for core's outbox moves and not for every module, so the admission rule keeps every module's
override out of `/batch` (must 3), where a rollback would undo the committed refusal. Pool connections are not
modelled: must 6 reads before the create's transaction. An override's own Hook writes and its other Dos (each its own transaction, `Replay`'s note).
MCP's plain items. The binding's check of the content is
`ApprovalRequest`'s (`check`, `sameBody`); the override's body is what is compared. Part 2 logs one `Done` per override,
so a second write of the Do that would carry the approval is not in it: the bind rule is `binds_row_write_only`, a law of the
bind alone, and item 8 is its guard. The path of the citation (REST header, MCP `approval_request`, batch member)
is not modelled; items 7 and 9 carry it. A visitor: `Tok` `none` is an unchecked token, not a visitor; item 2's
"not to a visitor" is a Go test only. In the Go the outbox override's action question stays checked (`qctx`,
`outbox_message.go`), where the model's Do runs with the check off under the mark: no harm, since `AsOperation` asked
the same single name. `batch_one_isolation` and `binds_row_write_only` are z0's batch and bind unfolded: their
content is in the controls (`nestedEff`, the 400 case, `bindsNoOp`); isolation itself is not modelled, so item 4 (the
400 of a mixed batch; under the admission rule no Do runs on a batch's transaction) and item 3 (the admission) are the guard. `binds_row_write_only` limits a citation to the row's operation, not to one write; item 8 makes it one
write. `outbox_right_revision` is a lemma on row histories, not wired into `ApprovalRequest`'s `revRun`: it is
`override_four_eyes`' revision for an outbox target by the reading above, and its hypotheses (`req <+: view <+: now`, the
length as the stamp) are item 7's counter. For an override whose effect is a READ COMMITTED statement (outbox_message's retry and
discard), the effect is not in the binding's transaction (no SERIALIZABLE transaction reads `z0_outbox`): the binding commits first and reads the row only as the View judged it (`Old`, and the stamp, never
re-read); the statement runs after it with the judged values and the stamp in its WHERE, so the model's effect is
"authorised", and a statement that then finds the row changed (409 stale) or a crash between leaves the request used
with nothing done (fails closed; `ApprovalRequest.split_breaks`' last part is that state). The judged values of a
requeue (`attempts`, `last_error`, `due_at`) beyond the status. A READ COMMITTED batch is one step of `Outbox` only
because every judgement is made first in one REPEATABLE READ snapshot and each UPDATE then reads and locks its own row
to the commit (`Outbox.row_comm` orders it with the statements of other rows): item 6.

The world the Go must make true (the Go test list):
1. One dispatch. MCP `tools/call` of an override runs the REST route in process (`rest.override`: `AsOperation`, then
   the mark), never the module's handler directly. Test: a login narrowed to `users:change_password`, through MCP,
   gets the 204 and one `password_changed` mail row, as on REST; one without the row's name is refused naming it, the
   handler not run.
2. The offer. Without the mark of 2b the document offers an override's control on the row's scope for the token alone (and not to a visitor),
   never on the question of the row's rules (an `Only` action refuses a client's own request). Test: identity's
   `change_password` and `link`, and `retry_outbox_message`, appear as controls for a token holding their names, and
   MCP runs them; a token without the name gets no control, and REST answers it 403 naming it; a visitor gets none.
2b. The mark. Core asks for a marked route, and for no other, when it draws a document: the request's own principal with
   its login, the action, the stored record, an empty body, no handler's mark, as the owner's question passes the claim of
   `Only` (`AsOnlyOwner`: read by questions alone), in the document's own View. The context that carries the pass of `Only`
   is the question's alone; the handler gets the request's own. Offered: the scope and a yes, or a no that only a stronger
   login lifts (REST's 401; `hidden_is_refused` allows it, and hidden, the person would never meet the challenge). Any
   other no, a rule that errs and rows that do not decide offer nothing; an error of the database is the read's. A
   visitor gets none, unasked.
   A FALSE mark widens nothing: the route does not read it. A handler that does not ask, or asks as itself, as another, about
   another action or record, or with what the body gives, has its control hidden where it works, or offered where it refuses
   (`marks_cases`). So core asks the same question in the route before it calls the handler: what is hidden is then refused
   whatever the handler does, and the handler's own question in its Do stays, for what changes in between.
   Core reads the stored record first: none, or one the caller's get refuses, is the 404 of core's own actions. Only then
   is a no the 403, or the 401 of a stronger login. Test: an unknown id and an unreadable record answer alike.
   On a marked route both questions, core's and the owner's, are asked with the request's citation checked read-only, as a
   get binds it; the first write still binds and uses it. Until that is so, a marked action gives no word that it waits for
   an approval. Test: item 7's cited run on a marked route.
   The start can refuse a mark on a route that is no action of a record, that is `NoControl` or that declares a `Body` (its
   question may need it). It cannot see whether the handler asks: nothing is asked at a mount. A test can: a table that
   refuses this person this action on this record and nothing else, in which the route otherwise answers 2xx: the call must
   be refused with nothing written, and with that row gone answer 2xx. It is one test for each marked route, and it speaks for
   the requests it makes.
   Tests: a marked route with a yes, a no, undecided rows, a rule that errs, a token without the scope: the control, and the
   answers of REST and MCP; an unmarked route whose handler writes under rows that name it is offered as before; drawing the
   document writes nothing, and `PATCH` and the client's own question of the action are refused as before.
3. The admission rule. `/batch` admits an override item only of core's own override routes (the outbox moves `retry` and
   `discard`; the bulk requeue is a batch of retries); a module's override (a Route of a handler's `Only`, a Do-based
   override) is refused 400 before any item runs: no `AsOperation`, no handler, no Do (`batch_refuses_module_override`).
   Each admitted item asks `AsOperation` of its own row's names and sets the mark for its own statement; the mark of one
   item never covers another item. Tests: a batch of `retry` of `a` and `discard` of `b` with a token holding
   `outbox_messages:retry` only is 403 naming `outbox_messages:discard`, and `a` stays dead; identity's
   `remove_factor` with a wrong code through `/batch` is 400 and its handler is not called (its failure count is kept
   on the route only); identity's `change_password` through `/batch`, alone or with a plain write, is 400 and
   commits nothing (`h2_cases`); a module handler that creates a row then answers 403 keeps its row on REST and is
   400 on `/batch`.
4. The isolation rule, for the batches that run. Every override item of a batch is one of core's outbox moves, so no Do runs on
   a batch's transaction (the `inTx` path of a Do-based override item goes with the admission rule). A batch whose items need
   two isolations (an outbox item, READ COMMITTED, with any SERIALIZABLE item) is refused 400 before anything runs.
   Test: retry of a dead row with a plain create: 400, the row dead, no record.
5. Bulk requeue. The outbox items of one batch: every item judged first, in ONE REPEATABLE READ snapshot, as
   `outboxAct` judges it (the get, then the action, per row, as the principal of the request); then their statements,
   in order, in ONE READ COMMITTED transaction, each `UPDATE ... WHERE message_id = $1 AND <judged values>`, which reads
   and locks its own row only; the first statement that changes no row rolls the whole transaction back and answers
   that item's 404 or 409. Tests: three dead rows: 200, all pending with attempts 0; two dead and one pending: 409 for
   the pending one, all three as they were; the same row twice: 409 for the second, the row dead; a row the get hides:
   404, none changed. `dry_run` rolls the READ COMMITTED transaction back.
6. No SERIALIZABLE transaction reads `z0_outbox` on the cited path: the request's create stamps an outbox
   target's stamp from a REPEATABLE READ View (as `outboxAct`'s `st.View`) made and ended BEFORE the create's
   transaction begins, the record handed to the create's Hook, never a View opened while the create's transaction holds
   its connection (one request waiting for a second pool connection stalls the pool). Test: 16 concurrent
   `POST /approval_requests` for `retry_outbox_message` with a pool of 4 connections all answer within the deadline;
   a row moved between that read and the run is refused at the binding (`outbox_moved_fails`). The
   binding reads `approval_request`, `approval` and the policy only, asks the action's question with `Old` the View's
   record, never re-read. That View asks the get question as the requester, as `approval.target` does: a row the
   requester may not read is `unknown_reference`, the same answer as a row that is not there. Tests: a cited
   retry and the creation of its request run with the store refusing any read of `z0_outbox` in a write; both succeed;
   a request on a row the get hides answers `unknown_reference`, as on a missing row.
7. The binding. An override cites a request on REST (header) and MCP (`approval_request` of `run`, as the header); a
   batch item (`approval_request` member) only for core's outbox moves (the admission rule). A Do-based override binds it in the transaction of its first Do as the
   request's own actor and Via, whose first write is the row's own (`Replay`'s `hw`): `approval.check` before the
   write, the used mark after it, both in that Do; its later Dos cite nothing. A cited override whose first Do is as
   another principal, or does not begin with the row's own write, is refused `approval_refused` with nothing run (test: a module handler that first writes another record under a citation: 409, the request open, no write). An
   outbox override binds it in one SERIALIZABLE transaction (check, the stamp compared with the View's, votes counted by
   the action's question, used mark) that commits before its READ COMMITTED statement (fail closed). The
   stamp is one that never repeats on a row: a counter on `z0_outbox` that every UPDATE of the row bumps and none sets
   (claim and batch claim, lease extend, Retry, Wait, Bury, Done, Requeue: a `BEFORE UPDATE` trigger
   `NEW.<counter> := OLD.<counter> + 1`), never reset, on a `message_id` never reused, carried in the statement's WHERE
   (test: an extend changes the stamp). The view's `version` is not one (a requeue resets
   `attempts`, Wait lowers it: `outbox_bind_cases`), nor are the judged values alone (with one attempt a claim then Bury
   leaves `due_at` as it was). Tests: Alice's agent's override with Alice's vote: 2xx and the request used; the same
   request again: 409 `approval_refused`, no second effect; a four-eyes row on the override with no request: 403; an
   aborted Do (a row of its mail create refuses): the request stays open; two concurrent overrides citing one request:
   one effect; a request on a dead row whose row is requeued and dies again before the run: refused, the row untouched;
   a request on a dead row whose row is requeued between the create's read and the create's commit: refused at the run
   (`outbox_moved_fails`).
8. The bind rule. The citation binds the row's own write only, and one write: `Citation` carries the row's operation, and
   `Bind` requires the request's resource, operation and principal; the mark is taken off after the row's write (or the
   engine binds only a request it reads still open), so a second write of the same operation in the Do binds nothing
   Tests: an override whose Do writes the row's move and then a `patch` of the same record, under a row on
   `patch` that asks `$request.approval_request`: the patch is refused; a Do that writes the row's move twice under a
   four-eyes row on that move: the second write is refused.
9. A batch's citations. The batch header `Approval-Request` stays refused (400); a batch item's citation binds that
   item only, and a cited item is one of core's outbox moves (a module's override is refused 400 by must 3, cited or
   not). A batch of cited outbox items binds all its requests in ONE SERIALIZABLE transaction, after every item's
   `AsOperation` and judgement passed and before the READ COMMITTED transaction: a refused binding leaves every request
   open, and only a 409 in the READ COMMITTED transaction leaves them used with nothing done. Test: a batch of two
   cited retries whose second request is cancelled answers `approval_refused`, both requests as they were, both rows dead.
-/

namespace Z0laws.OverridePaths

open Z0Laws.Replay

/-! ## Part 1: one dispatch on every path -/

/-- What a path hands the dispatch: a plain write (its outer operation and the requests core makes for it) or an
override (its row and the Do its handler makes). -/
inductive Item
  | plain (o : Outer) (inner : List InReq)
  | ov (o : Outer) (d : DoAs)

/-- The one dispatch, REST's: a plain write's first run, an override's `rest.override`, for the request's token `tok`
and principal `who`. -/
def run1 (rows : InReq → Bool) (tok : Tok) (who : Who) : Item → TxR
  | .plain o inner => firstRun rows tok o inner
  | .ov o d => overrideRun rows tok who o d

/-- What an item commits run alone: everything, or nothing. -/
def eff1 (rows : InReq → Bool) (tok : Tok) (who : Who) : Item → List InReq
  | .plain o inner => committed rows tok o inner
  | .ov o d => if overrideRun rows tok who o d = .ok then d.ws else []

/-- z0's offer of an override's control: the row's scope for the token, nothing else. -/
def offerOv (tok : Tok) (o : Outer) : Bool := allHeld tok o.names

/-- MCP `tools/call` of an override: the control, if `offer` offers it, then the REST route in process; `none` is
MCP's "not offered now". -/
def mcpRun (offer : Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) : Option TxR :=
  if offer then some (run1 rows tok who (.ov o d)) else none

/-- What MCP commits. -/
def mcpEff (offer : Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) : List InReq :=
  if offer then eff1 rows tok who (.ov o d) else []

/-- Rule: "MCP refuses or admits an override as REST does": with z0's offer, MCP admits iff REST does, commits
what REST commits, offers nothing exactly where the token lacks a row name (the row's scope alone decides the offer),
and where it offers nothing REST refuses for scope, naming row names the token lacks. -/
theorem mcp_as_rest (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) :
    (mcpRun (offerOv tok o) rows tok who o d = some .ok ↔ run1 rows tok who (.ov o d) = .ok) ∧
    mcpEff (offerOv tok o) rows tok who o d = eff1 rows tok who (.ov o d) ∧
    (mcpRun (offerOv tok o) rows tok who o d = none ↔ allHeld tok o.names = false) ∧
    (mcpRun (offerOv tok o) rows tok who o d = none →
      ∃ m, run1 rows tok who (.ov o d) = .insufficient m ∧ m ≠ [] ∧ ∀ n ∈ m, n ∈ o.names ∧ holds tok n = false) := by
  have hno : offerOv tok o = false → run1 rows tok who (.ov o d) = .insufficient (o.names.filter fun n => !holds tok n) := by
    intro h; simp only [offerOv] at h; simp [run1, overrideRun, overrideWith, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : offerOv tok o
    · simp [mcpRun, hno h]
    · simp [mcpRun]
  · cases h : offerOv tok o
    · simp [mcpEff, eff1, run1] at hno ⊢; simp [hno h]
    · simp [mcpEff]
  · have : offerOv tok o = allHeld tok o.names := rfl
    cases h : offerOv tok o <;> simp_all [mcpRun]
  · intro hn
    cases h : offerOv tok o
    · refine ⟨_, hno h, ?_, fun n hn => ?_⟩
      · simp only [offerOv, allHeld] at h
        obtain ⟨n, hn, hl⟩ := List.all_eq_false.mp h
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hn, by simpa using hl⟩)
      · obtain ⟨hn, hl⟩ := List.mem_filter.mp hn
        exact ⟨hn, by simpa using hl⟩
    · simp [mcpRun, h] at hn

/-- Items run in order by `f`, in one transaction: the first refusal refuses all. -/
def batchWith (f : Item → TxR) : List Item → TxR
  | [] => .ok
  | it :: its => match f it with
    | .ok => batchWith f its
    | r => r

/-- `/batch` (one transaction): each item dispatched as it is alone, in order; the first refusal refuses the batch. -/
def batchX (rows : InReq → Bool) (tok : Tok) (who : Who) : List Item → TxR := batchWith (run1 rows tok who)

/-- What a batch commits: every item's effect, in order, or nothing. -/
def batchEff (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) : List InReq :=
  if batchX rows tok who items = .ok then items.flatMap (eff1 rows tok who) else []

theorem eff1_ok {rows : InReq → Bool} {tok : Tok} {who : Who} {it : Item} (h : run1 rows tok who it = .ok) :
    eff1 rows tok who it = match it with | .plain o inner => o.ops.map (o.res, ·) ++ inner | .ov _ d => d.ws := by
  cases it with
  | plain o inner => simp [run1] at h; simp [eff1, committed, h]
  | ov o d => simp [run1] at h; simp [eff1, h]

theorem batchX_ok (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) :
    batchX rows tok who items = .ok ↔ ∀ it ∈ items, run1 rows tok who it = .ok := by
  induction items with
  | nil => simp [batchX, batchWith]
  | cons it its ih =>
    simp only [batchX, batchWith, List.mem_cons, forall_eq_or_imp] at ih ⊢
    cases h : run1 rows tok who it <;> simp [ih]

theorem batchX_first (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item)
    (hn : batchX rows tok who items ≠ .ok) : ∃ pre it post, items = pre ++ it :: post ∧
      (∀ x ∈ pre, run1 rows tok who x = .ok) ∧ run1 rows tok who it ≠ .ok ∧
      batchX rows tok who items = run1 rows tok who it := by
  induction items with
  | nil => simp [batchX, batchWith] at hn
  | cons it its ih =>
    simp only [batchX] at ih hn ⊢
    cases h : run1 rows tok who it with
    | ok =>
      have hn' : batchWith (run1 rows tok who) its ≠ .ok := by simpa [batchWith, h] using hn
      obtain ⟨pre, x, post, he, hp, hx, hr⟩ := ih hn'
      refine ⟨it :: pre, x, post, by simp [he], ?_, hx, by simp [batchWith, h, hr]⟩
      simpa [h] using hp
    | denied => exact ⟨[], it, its, rfl, by simp, by simp [h], by simp [batchWith, h]⟩
    | insufficient m => exact ⟨[], it, its, rfl, by simp, by simp [h], by simp [batchWith, h]⟩

/-- Rule: "a batch item is refused or admitted as it is alone": a batch commits iff every item would commit
alone; a refused batch answers the first refused item's own answer, every item before it admitted; a batch's effect is
its items' effects in order, or nothing. These are laws of `batchX`, which z0 runs only for a batch it admits (plain
items and core's override routes, `batch_refuses_module_override`). -/
theorem batch_as_alone (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) :
    (batchX rows tok who items = .ok ↔ ∀ it ∈ items, run1 rows tok who it = .ok) ∧
    (batchX rows tok who items ≠ .ok → ∃ pre it post, items = pre ++ it :: post ∧
      (∀ x ∈ pre, run1 rows tok who x = .ok) ∧ run1 rows tok who it ≠ .ok ∧
      batchX rows tok who items = run1 rows tok who it) ∧
    batchEff rows tok who items =
      if ∀ it ∈ items, run1 rows tok who it = .ok then items.flatMap (eff1 rows tok who) else [] :=
  ⟨batchX_ok rows tok who items, batchX_first rows tok who items, by simp only [batchEff, batchX_ok]⟩

/-- Rule: "a batch of one is REST": same answer, same effect. -/
theorem batch_of_one (rows : InReq → Bool) (tok : Tok) (who : Who) (it : Item) :
    batchX rows tok who [it] = run1 rows tok who it ∧ batchEff rows tok who [it] = eff1 rows tok who it := by
  have h1 : batchX rows tok who [it] = run1 rows tok who it := by
    simp only [batchX, batchWith]; cases run1 rows tok who it <;> rfl
  refine ⟨h1, ?_⟩
  simp only [batchEff, h1]
  cases h : run1 rows tok who it
  · simp
  · cases it <;> simp_all [eff1, run1, committed]
  · cases it <;> simp_all [eff1, run1, committed]

/-- Rule: "`override_do_is_inner` holds on each path": for a Do as the request's principal whose
writes begin with the row's own, REST, MCP (with z0's offer) and `batchX` of it commit iff the row's first run with the
rest of the Do as inner requests does. z0's `/batch` runs `batchX` of it only for core's override routes and refuses a
module's (`batchZ_of_one`, the admission rule). -/
theorem paths_inner (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (inner : List InReq) (d : DoAs)
    (hd : d.who = who) (hw : d.ws = o.ops.map (o.res, ·) ++ inner) :
    (run1 rows tok who (.ov o d) = .ok ↔ firstRun rows tok o inner = .ok) ∧
    (mcpRun (offerOv tok o) rows tok who o d = some .ok ↔ firstRun rows tok o inner = .ok) ∧
    (batchX rows tok who [.ov o d] = .ok ↔ firstRun rows tok o inner = .ok) := by
  have h := (override_do_is_inner rows tok who o inner d hd hw).1
  refine ⟨h, (mcp_as_rest rows tok who o d).1.trans h, ?_⟩
  rw [(batch_of_one rows tok who _).1]; exact h

/-! ### Witnesses and controls of Part 1 -/

/-- Control: MCP runs `AsOperation` but skips the mark. -/
def mcpUnmarked (rows : InReq → Bool) (tok : Tok) (o : Outer) (d : DoAs) : TxR := overrideWith none rows tok o d

/-- Control: MCP calls the module's handler directly: no `AsOperation`, no mark; the Do rebuilds the token. -/
def mcpDirect (rows : InReq → Bool) (d : DoAs) : TxR := doRun rows d.tok d

/-- Control: the control offered on the row's question for a client's own request (`ask`: an action claimed by `Only`
answers no). -/
def offerByQuestion (ask : Bool) (tok : Tok) (o : Outer) : Bool := ask && allHeld tok o.names

/-- Witness and controls (identity's change_password, `Replay`'s `oPw`, `dPw`, the login narrowed to the row's name):
1. REST, MCP and `batchX` of it commit it alike: the user's move and the mail create (z0's `/batch` refuses it before
   `batchX`, the admission rule, `h2_cases`);
2. control `mcpUnmarked`: refused the mail create by its own name;
3. control `mcpDirect`: refused alike;
4. control `offerByQuestion` (`Only` answers the question no): MCP offers nothing, REST admits;
5. a token without the row's name: REST refused naming it, MCP not offered, a batch refused alike. -/
theorem paths_cases :
    run1 rowsAll tokPw (7, 0) (.ov oPw (dPw (7, 0))) = .ok ∧
      mcpRun (offerOv tokPw oPw) rowsAll tokPw (7, 0) oPw (dPw (7, 0)) = some .ok ∧
      batchX rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0))] = .ok ∧
      batchEff rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0))] = [(0, .move "change_password"), (1, .create)] ∧
    mcpUnmarked rowsAll tokPw oPw (dPw (7, 0)) = .insufficient [(1, .create)] ∧
    mcpDirect rowsAll (dPw (7, 0)) = .insufficient [(1, .create)] ∧
    mcpRun (offerByQuestion false tokPw oPw) rowsAll tokPw (7, 0) oPw (dPw (7, 0)) = none ∧
    run1 rowsAll (some [(1, .create)]) (7, 0) (.ov oPw (dPw (7, 0))) = .insufficient [(0, .move "change_password")] ∧
      mcpRun (offerOv (some [(1, .create)]) oPw) rowsAll (some [(1, .create)]) (7, 0) oPw (dPw (7, 0)) = none ∧
      batchX rowsAll (some [(1, .create)]) (7, 0) [.ov oPw (dPw (7, 0))] =
        .insufficient [(0, .move "change_password")] := by
  decide

/-- Control: a batch that asks `AsOperation` once, of its first override's names, then runs every override's Do under
the mark (plain items as alone). -/
def batchOnce (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) : TxR :=
  let under : Item → TxR := fun
    | .plain o inner => firstRun rows tok o inner
    | .ov _ d => doRun rows (doTok (some who) d) d
  match items.findSome? (fun | .ov o _ => some o | .plain .. => none) with
  | some o => if allHeld tok o.names then batchWith under items else .insufficient (o.names.filter fun n => !holds tok n)
  | none => batchWith under items

/-- outbox_message (resource `2`): retry of row `a`, discard of row `b`, each an override whose Do is its own action. -/
def oRetry : Outer := ⟨2, .move "retry", []⟩
def oDiscard : Outer := ⟨2, .move "discard", []⟩
def tokRetry : Tok := some [(2, .move "retry")]
def bulk : List Item :=
  [.ov oRetry ⟨(7, 0), tokRetry, [(2, .move "retry")]⟩, .ov oDiscard ⟨(7, 0), tokRetry, [(2, .move "discard")]⟩]

/-- Witness and control of the batch: a token holding retry's name only is refused the batch of a retry and a discard,
naming discard's, and commits nothing; with both names it commits both; control `batchOnce` commits both with retry's
name only. -/
theorem batch_cases :
    batchX rowsAll tokRetry (7, 0) bulk = .insufficient [(2, .move "discard")] ∧
      batchEff rowsAll tokRetry (7, 0) bulk = [] ∧
    batchEff rowsAll (some [(2, .move "retry"), (2, .move "discard")]) (7, 0) bulk =
      [(2, .move "retry"), (2, .move "discard")] ∧
    batchOnce rowsAll tokRetry (7, 0) bulk = .ok := by
  decide

/-! ### A route marked "my handler asks the rows this action, as the caller, on this record" -/

section Marked

variable {Q : Type}

/-- What the code of an override does: the question it asks the rows before its Do (`none`: it asks none), refusing on a
no, and its Do. A question names who asks, the action, the record and what the body gives. -/
structure Hd (Q : Type) where
  asks : Option Q
  d : DoAs

/-- The route: `AsOperation`, then the handler's question on the rows' answers `J`, then its Do. -/
def hRun (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (h : Hd Q) : TxR :=
  if allHeld tok o.names && !h.asks.all J then .denied else overrideRun rows tok who o h.d

def hEff (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (h : Hd Q) : List InReq :=
  if hRun J rows tok who o h = .ok then h.d.ws else []

/-- z0's offer: the row's scope for the token; and on a marked route the rows' yes to `q`, which core asks itself: the
request's principal, the action, the record of the document, no body. -/
def offerZ (marked : Bool) (J : Q → Bool) (tok : Tok) (o : Outer) (q : Q) : Bool :=
  offerOv tok o && (!marked || J q)

/-- MCP runs the same route, for a control that is offered. -/
def mcpH (offer : Bool) (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (h : Hd Q) : Option TxR :=
  if offer then some (hRun J rows tok who o h) else none

theorem hRun_lacks {J : Q → Bool} {rows : InReq → Bool} {tok : Tok} {who : Who} {o : Outer} {h : Hd Q}
    (hs : allHeld tok o.names = false) :
    hRun J rows tok who o h = .insufficient (o.names.filter fun n => !holds tok n) := by
  simp [hRun, overrideRun, overrideWith, hs]

/-- Rule: "nothing that works is hidden": where the mark is true (the handler asks `q`), an offer that shows at least what
the scope and a yes allow hides only what REST refuses, with nothing committed. An offer may be wider: a no that a stronger
login lifts may stay offered. -/
theorem hidden_is_refused (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (h : Hd Q) (q : Q)
    (ht : h.asks = some q) (offer : Bool) (hw : offerZ true J tok o q = true → offer = true) (hn : offer = false) :
    hRun J rows tok who o h ≠ .ok ∧ hEff J rows tok who o h = [] ∧ mcpH offer J rows tok who o h = none := by
  have h0 : hRun J rows tok who o h ≠ .ok := by
    cases hs : allHeld tok o.names
    · rw [hRun_lacks hs]; simp
    · have hj : J q = false := by
        cases hj : J q
        · rfl
        · rw [hw (by simp [offerZ, offerOv, hs, hj])] at hn; cases hn
      simp [hRun, hs, ht, hj]
  exact ⟨h0, by simp [hEff, h0], by simp [mcpH, hn]⟩

/-- Rule (`mcp_as_rest` for a marked route): the control is there exactly where the token holds the row's names and the rows
say yes; MCP admits iff REST does; and where the control is absent REST refuses: for scope, or with the rows' own no. -/
theorem marked_as_rest (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (h : Hd Q) (q : Q)
    (ht : h.asks = some q) :
    (offerZ true J tok o q = true ↔ allHeld tok o.names = true ∧ J q = true) ∧
    (mcpH (offerZ true J tok o q) J rows tok who o h = some .ok ↔ hRun J rows tok who o h = .ok) ∧
    (mcpH (offerZ true J tok o q) J rows tok who o h = none →
      hRun J rows tok who o h = .insufficient (o.names.filter fun n => !holds tok n) ∨
        hRun J rows tok who o h = .denied) := by
  refine ⟨by simp [offerZ, offerOv], ?_, fun hn => ?_⟩
  · cases ho : offerZ true J tok o q
    · have := (hidden_is_refused J rows tok who o h q ht _ (fun h => h) ho).1
      simp [mcpH, this]
    · simp [mcpH]
  · cases hs : allHeld tok o.names
    · exact Or.inl (hRun_lacks hs)
    · cases hj : J q
      · right; simp [hRun, hs, ht, hj]
      · simp [mcpH, offerZ, offerOv, hs, hj] at hn

/-- Rule: "without a mark nothing changes": the offer is the scope's alone, whatever the rows say, and a handler that asks
nothing runs as `overrideRun`, so `mcp_as_rest` is its law. -/
theorem unmarked_as_before (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) (q : Q) :
    offerZ false J tok o q = offerOv tok o ∧ hRun J rows tok who o ⟨none, d⟩ = overrideRun rows tok who o d := by
  simp [offerZ, hRun]

/-- The mark kept by core: on a marked route core asks `q` before it calls the handler. -/
def coreFirst (marked : Bool) (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (q : Q) (h : Hd Q) :
    TxR :=
  if allHeld tok o.names && marked && !J q then .denied else hRun J rows tok who o h

/-- Rule: "a mark that core keeps cannot be false": whatever the handler asks, or if it asks nothing, a control that is not
offered is refused on the route; and to a handler whose mark is true, and to an unmarked one, core's question changes
nothing. -/
theorem core_first_needs_no_promise (J : Q → Bool) (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (q : Q)
    (h : Hd Q) :
    (offerZ true J tok o q = false → coreFirst true J rows tok who o q h ≠ .ok) ∧
    (h.asks = some q → coreFirst true J rows tok who o q h = hRun J rows tok who o h) ∧
    coreFirst false J rows tok who o q h = hRun J rows tok who o h := by
  refine ⟨fun ho => ?_, fun ht => ?_, by simp [coreFirst]⟩
  · cases hs : allHeld tok o.names
    · simp only [coreFirst, hs, Bool.false_and, Bool.false_eq_true, ite_false]; rw [hRun_lacks hs]; simp
    · have hj : J q = false := by simpa [offerZ, offerOv, hs] using ho
      simp [coreFirst, hs, hj]
  · cases hs : allHeld tok o.names <;> cases hj : J q <;> simp [coreFirst, hRun, hs, hj, ht]

/-- What a test can find: rows that say no to `q` and yes to every other question, in a setting where the Do itself passes.
Under them the route refuses exactly when the handler asks `q`: one that asks nothing, or asks as another, about another
action or another record, answers 2xx. -/
theorem deny_one_question_finds_a_false_mark [DecidableEq Q] (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer)
    (h : Hd Q) (q : Q) (hok : overrideRun rows tok who o h.d = .ok) :
    hRun (fun x => decide (x ≠ q)) rows tok who o h = .denied ↔ h.asks = some q := by
  have hs : allHeld tok o.names = true := by
    by_contra hs; simp [overrideRun, overrideWith, hs] at hok
  cases ha : h.asks with
  | none => simp [hRun, ha, hok]
  | some x =>
    by_cases hx : x = q
    · simp [hRun, hs, ha, hx]
    · simp [hRun, hs, ha, hx, hok]

/-- What a mount cannot find: where the rows refuse nothing, and a mount has no rows and nobody who asks, every handler of
one Do is the same route. -/
theorem no_refusal_no_difference (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) (a b : Option Q) :
    hRun (fun _ => true) rows tok who o ⟨a, d⟩ = hRun (fun _ => true) rows tok who o ⟨b, d⟩ := by
  cases a <;> cases b <;> simp [hRun]

/-- The question as the tests put it: who asks, about which record. -/
abbrev Ask := Who × ℕ
/-- Person `(7, 0)` on record 1; the module itself on it. -/
def qCaller : Ask := ((7, 0), 1)
def qModule : Ask := ((0, 7), 1)

/-- Witnesses and controls, on identity's `oPw` and its Do, whose writes the rows allow the handler:
1. a true mark: with the rows' yes the control is there and REST and MCP answer 2xx; with their no it is not and REST
refuses;
2. control `offerByQuestion` on an UNMARKED route: the handler asks nothing and writes under rows that name the handler,
which say no to the person's question; REST does it, and an offer by the question hides it; z0's offers it;
3. a FALSE mark, a handler that asks nothing: the control is hidden and REST does it; where core asks first REST refuses;
4. a FALSE mark, a handler that asks as the module: hidden though it works, or offered though it is refused. -/
theorem marks_cases :
    let honest : Hd Ask := ⟨some qCaller, dPw (7, 0)⟩
    let silent : Hd Ask := ⟨none, dPw (7, 0)⟩
    let itself : Hd Ask := ⟨some qModule, dPw (7, 0)⟩
    let no : Ask → Bool := fun _ => false
    let yes : Ask → Bool := fun _ => true
    let only (q : Ask) : Ask → Bool := fun x => decide (x = q)
    (offerZ true yes tokPw oPw qCaller = true ∧ hRun yes rowsAll tokPw (7, 0) oPw honest = .ok ∧
      mcpH (offerZ true yes tokPw oPw qCaller) yes rowsAll tokPw (7, 0) oPw honest = some .ok ∧
      offerZ true no tokPw oPw qCaller = false ∧ hRun no rowsAll tokPw (7, 0) oPw honest = .denied) ∧
    (offerZ false no tokPw oPw qCaller = true ∧ hRun no rowsAll tokPw (7, 0) oPw silent = .ok ∧
      offerByQuestion (no qCaller) tokPw oPw = false) ∧
    (offerZ true no tokPw oPw qCaller = false ∧ hRun no rowsAll tokPw (7, 0) oPw silent = .ok ∧
      coreFirst true no rowsAll tokPw (7, 0) oPw qCaller silent = .denied) ∧
    (offerZ true (only qModule) tokPw oPw qCaller = false ∧ hRun (only qModule) rowsAll tokPw (7, 0) oPw itself = .ok ∧
      offerZ true (only qCaller) tokPw oPw qCaller = true ∧
      hRun (only qCaller) rowsAll tokPw (7, 0) oPw itself = .denied) := by
  decide

end Marked

/-! #### The question itself: `Handler.Only` stays as it is -/

section CoreAsk

variable {St W : Type}

/-- The question core asks for a document: the token's scope and the rows, on the request of the login `v` as its verifier
gave it, with no handler's mark, the action as if nobody claimed it. Not the write path: `guarded`, which every write
meets, asks `Only` first. It answers and leaves no state. -/
def coreAsk (rows : ModuleWrite.Stage St W) (scope : ModuleWrite.Req → W → Bool) (t : ℕ) (v : ModuleWrite.Prin) (s : St)
    (w : W) : Bool :=
  scope (ModuleWrite.loginReq t v) w && ModuleWrite.judge [rows] (ModuleWrite.loginReq t v) none s w

/-- Rule: "the mark says what `z0.Allowed` does": the owner of the action that asks about it in its own `AsHandlerFor` Do,
for the principal of the request, gets on the same store exactly core's answer (`ModuleWrite.only_owner_asks`). -/
theorem owner_asks_what_core_asks (r : ModuleWrite.Reg) (t : ℕ) (o : ModuleWrite.Only) (res op : W → ℕ)
    (act : W → Option ℕ) (rows : ModuleWrite.Stage St W) (scope : ModuleWrite.Req → W → Bool) (h : ModuleWrite.Handle)
    (p v : ModuleWrite.Prin) (c : ModuleWrite.DoCtx) (s : St) (w : W)
    (hc : ModuleWrite.startDo r t (some v) (.asModuleFor h p) = some c)
    (hown : ModuleWrite.owners o res op act w ≠ []) (hall : ∀ m ∈ ModuleWrite.owners o res op act w, m = h.name)
    (who : ModuleWrite.Prin) (ha : ModuleWrite.actsFor c.q who = true) (hr : ModuleWrite.recOk c.recd who = true) :
    ModuleWrite.allowedFor o res op act rows scope t c who s w = coreAsk rows scope t v s w :=
  (ModuleWrite.only_owner_asks r t o res op act rows scope h p (some v) c s w hc hown hall).2.2 v rfl who ha hr

/-- Rule: "an unknown answer offers nothing": rows that do not decide are a no. -/
theorem unknown_offers_nothing (rows : ModuleWrite.Stage St W) (scope : ModuleWrite.Req → W → Bool) (t : ℕ)
    (v : ModuleWrite.Prin) (s : St) (w : W) (hu : rows (ModuleWrite.loginReq t v) none s w = none) :
    coreAsk rows scope t v s w = false := by
  simp [coreAsk, ModuleWrite.judge, hu]

/-- Rule: "the question loosens nothing": whatever it answers, a write of a claimed action is refused to every request that
does not carry the mark of its owner, before the rows are asked. -/
theorem question_opens_no_write (o : ModuleWrite.Only) (res op : W → ℕ) (act : W → Option ℕ)
    (rows : ModuleWrite.Stage St W) (q : ModuleWrite.Req) (via : Option W) (s : St) (w : W)
    (hown : ∃ m ∈ ModuleWrite.owners o res op act w, q.handler ≠ some m) :
    ModuleWrite.guarded o res op act rows q via s w = false := by
  obtain ⟨m, hm, hq⟩ := hown
  have : (ModuleWrite.owners o res op act w).all (fun m => decide (q.handler = some m)) = false := by
    simp only [List.all_eq_false, decide_eq_true_eq]; exact ⟨m, hm, hq⟩
  simp [ModuleWrite.guarded, ModuleWrite.judge, ModuleWrite.onlyStage, this]

/-- Witness and control: `rebase` is claimed by module 7. The admin's login gets core's yes from a row on the admin, and
the admin's own write of it stays refused. A row on module 7's mark alone gives core no yes: the question carries no mark,
so a route whose handler works by such a row is not to be marked. -/
theorem question_cases :
    coreAsk ModuleWrite.aliceRows (fun _ _ => true) 5 ModuleWrite.admMfa 0 ModuleWrite.eR = true ∧
      ModuleWrite.guarded ModuleWrite.oOnly ModuleWrite.OW.res ModuleWrite.OW.op ModuleWrite.OW.act ModuleWrite.aliceRows
        (ModuleWrite.loginReq 5 ModuleWrite.admMfa) none 0 ModuleWrite.eR = false ∧
      coreAsk ModuleWrite.markRows (fun _ _ => true) 5 ModuleWrite.admMfa 0 ModuleWrite.eR = false := by decide

end CoreAsk

/-! ### The isolation rule: one transaction per batch, one isolation per batch -/

/-- The isolation an item's statements need: a SERIALIZABLE write (a plain write) or a READ COMMITTED statement (an
outbox override, the only override `/batch` admits under the admission rule). -/
inductive Iso | serial | rc
  deriving DecidableEq

/-- `/batch`'s isolation check (the isolation rule), after the admission (`batchZ` is `/batch` as z0 runs it): a batch whose items
need two isolations is refused 400 before anything runs (`none`); otherwise every item runs in the batch's one
transaction (`batchX`). -/
def batchIso (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) : Option TxR :=
  match items with
  | [] => some .ok
  | it :: its => if its.all (fun x => iso x = iso it) then some (batchX rows tok who items) else none

/-- Rule (the isolation rule): "a batch that mixes a READ COMMITTED item with a SERIALIZABLE one is refused, and a batch runs in
one transaction": a batch runs iff all its items need one isolation, and a batch that runs answers as `batchX`, whose
refusal commits nothing of any item. -/
theorem batch_one_isolation (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) :
    ((batchIso iso rows tok who items).isSome ↔ ∀ x ∈ items, ∀ y ∈ items, iso x = iso y) ∧
    (∀ r, batchIso iso rows tok who items = some r → r = batchX rows tok who items) ∧
    (batchX rows tok who items ≠ .ok → batchEff rows tok who items = []) := by
  refine ⟨?_, ?_, fun h => by simp [batchEff, h]⟩
  · cases items with
    | nil => simp [batchIso]
    | cons it its =>
      simp only [batchIso]
      split_ifs with h
      · simp only [Option.isSome_some, true_iff]
        simp only [List.all_eq_true, decide_eq_true_eq] at h
        intro x hx y hy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact (h y hy).symm
        · exact h x hx
        · exact (h x hx).trans (h y hy).symm
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
        simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at h
        obtain ⟨x, hx, hne⟩ := h
        exact ⟨x, List.mem_cons_of_mem _ hx, it, List.mem_cons_self, hne⟩
  · intro r hr
    cases items with
    | nil => simp [batchIso] at hr; simp [← hr, batchX, batchWith]
    | cons it its =>
      simp only [batchIso] at hr
      split_ifs at hr
      exact (Option.some.inj hr).symm

/-! ### The admission rule: `/batch` admits core's own override routes only -/

/-- `/batch`'s admission: a plain item, or an override of one of core's own override routes (`core`:
the outbox moves `retry` and `discard`, and the bulk requeue made of retries); a module's override (a Route of a
handler's `Only`) is no batch item. -/
def admits (core : Outer → Bool) : Item → Bool
  | .plain .. => true
  | .ov o _ => core o

/-- `/batch` as z0 runs it: an item outside `admits` refuses the batch 400 before anything runs (`none`); otherwise
`batchIso` (the isolation rule). -/
def batchZ (core : Outer → Bool) (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok) (who : Who) (items : List Item) :
    Option TxR :=
  if items.all (admits core) then batchIso iso rows tok who items else none

/-- What `/batch` commits as z0 runs it: the items' effects in order when it answers ok, else nothing. -/
def batchZEff (core : Outer → Bool) (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok) (who : Who)
    (items : List Item) : List InReq :=
  if batchZ core iso rows tok who items = some .ok then items.flatMap (eff1 rows tok who) else []

/-- Rule (the admission rule): "`/batch` refuses a module's override, with no effect": a batch holding an override that is not
one of core's own routes is refused 400 before anything runs (no item is dispatched, so no module handler runs and no
Do commits), whatever the token, the principal and the rows; a batch whose items are all admitted (plain items and
core's override routes) goes on to the isolation check (`batchIso`, the isolation rule), so it runs as `batchX` when its items
need one isolation; and a batch z0 runs holds only admitted items and answers as `batchX`. So `batch_as_alone`,
`batch_of_one` and `batch_one_isolation` describe exactly the batches that run. Control: `batchIso` without the
admission commits identity's `change_password`; witness: a batch of plain writes commits (`h2_cases`). -/
theorem batch_refuses_module_override (core : Outer → Bool) (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok)
    (who : Who) (items : List Item) :
    ((∃ o d, Item.ov o d ∈ items ∧ core o = false) →
      batchZ core iso rows tok who items = none ∧ batchZEff core iso rows tok who items = []) ∧
    ((∀ it ∈ items, admits core it = true) → batchZ core iso rows tok who items = batchIso iso rows tok who items) ∧
    (∀ r, batchZ core iso rows tok who items = some r →
      (∀ it ∈ items, admits core it = true) ∧ r = batchX rows tok who items) := by
  refine ⟨fun ⟨o, d, hm, hc⟩ => ?_, fun ha => by simp [batchZ, List.all_eq_true.2 ha], fun r hr => ?_⟩
  · have : items.all (admits core) = false :=
      List.all_eq_false.2 ⟨_, hm, by simp [admits, hc]⟩
    simp [batchZEff, batchZ, this]
  · simp only [batchZ] at hr
    split_ifs at hr with ha
    exact ⟨List.all_eq_true.1 ha, (batch_one_isolation iso rows tok who items).2.1 r hr⟩

/-- Rule (the admission rule, `batch_of_one` under the admission): a batch of one item runs as REST runs it if `/batch` admits
the item, and is refused 400 (`none`) otherwise. So `paths_inner`'s `/batch` conjunct is of core's override routes. -/
theorem batchZ_of_one (core : Outer → Bool) (iso : Item → Iso) (rows : InReq → Bool) (tok : Tok) (who : Who)
    (it : Item) :
    batchZ core iso rows tok who [it] = if admits core it then some (run1 rows tok who it) else none := by
  cases h : admits core it <;> simp [batchZ, batchIso, h, (batch_of_one rows tok who it).1]

/-- Control (m2): each override item commits its Do in its own transaction, nested under the batch's: what it wrote
stays when a later item refuses the batch. -/
def nestedEff (rows : InReq → Bool) (tok : Tok) (who : Who) : List Item → List InReq
  | [] => []
  | it :: its => match it, run1 rows tok who it with
    | .ov _ d, .ok => d.ws ++ nestedEff rows tok who its
    | _, .ok => nestedEff rows tok who its
    | _, _ => []

/-- A plain create of resource `3` the narrowed token holds no name for. -/
def plainNo : Item := .plain ⟨3, .create, []⟩ []

/-- Witness and controls of the isolation rule: identity's override then a plain write whose name the login lacks: the batch is
refused naming that name and commits nothing (the mark of the override covers no plain item: it asks its own name);
control `nestedEff`: the override's move and mail stay; an outbox item with a SERIALIZABLE one is refused before
anything runs. -/
theorem batch_iso_cases :
    batchX rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0)), plainNo] = .insufficient [(3, .create)] ∧
      batchEff rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0)), plainNo] = [] ∧
      nestedEff rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0)), plainNo] = [(0, .move "change_password"), (1, .create)] ∧
    batchIso (fun | .ov o _ => if o.res = 2 then .rc else .serial | .plain .. => .serial) rowsAll tokPw (7, 0)
      [.ov oRetry ⟨(7, 0), tokRetry, [(2, .move "retry")]⟩, plainNo] = none := by
  decide

/-- Core's own override routes: the outbox moves (resource `2`, outbox_message, here). -/
def coreOx (o : Outer) : Bool := decide (o.res = 2)

/-- The isolation of the witnesses: an outbox move is READ COMMITTED, everything else SERIALIZABLE. -/
def isoOx : Item → Iso
  | .ov o _ => if o.res = 2 then .rc else .serial
  | .plain .. => .serial

/-- Witness and control of the admission rule:
1. identity's `change_password`, which REST admits, is refused by `/batch` (400, nothing runs, no effect), alone and
   with a plain write (the batch of `batch_iso_cases`);
2. the bulk retry and discard (core's outbox moves) runs as `batchX`: with both names it commits both, with retry's
   name only it is refused naming discard's;
3. control (`batchIso`, the admission dropped): `/batch` runs identity's override and commits its move and its mail;
4. a batch of two plain creates, with a token holding their name, runs and commits both (the admission takes plain
   items: a `/batch` that refused them would fail here). -/
theorem h2_cases :
    run1 rowsAll tokPw (7, 0) (.ov oPw (dPw (7, 0))) = .ok ∧
      batchZ coreOx isoOx rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0))] = none ∧
      batchZEff coreOx isoOx rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0))] = [] ∧
      batchZ coreOx isoOx rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0)), plainNo] = none ∧
    batchZEff coreOx isoOx rowsAll (some [(2, .move "retry"), (2, .move "discard")]) (7, 0) bulk =
      [(2, .move "retry"), (2, .move "discard")] ∧
      batchZ coreOx isoOx rowsAll tokRetry (7, 0) bulk = some (.insufficient [(2, .move "discard")]) ∧
    batchIso isoOx rowsAll tokPw (7, 0) [.ov oPw (dPw (7, 0))] = some .ok ∧
    batchZ coreOx isoOx rowsAll (some [(3, .create)]) (7, 0) [plainNo, plainNo] = some .ok ∧
      batchZEff coreOx isoOx rowsAll (some [(3, .create)]) (7, 0) [plainNo, plainNo] = [(3, .create), (3, .create)] := by
  decide

/-! ### The bind rule: a citation binds the row's own write only -/

/-- A citation as core checked it (`model.Citation`): the resource, the operation (the bind rule) and the principal. The record
is left out: every write here is of one record. -/
structure Cite where
  res : RName
  op : Z0laws.Scopes.Op
  who : Who

/-- The citation an override checked: its row, for the request's principal. -/
def citeOf (o : Outer) (who : Who) : Cite := ⟨o.res, o.op, who⟩

/-- z0's bind (the bind rule): a write of the covered Do carries the approval iff its resource, its operation and its
principal are the citation's. -/
def binds (c : Cite) (who : Who) (w : InReq) : Bool := c.res = w.1 && c.op = w.2 && c.who = who

/-- Control (`Citation.Bind` before the bind rule): resource and principal only. -/
def bindsNoOp (c : Cite) (who : Who) (w : InReq) : Bool := c.res = w.1 && c.who = who

/-- Rule (the bind rule): "the approval binds the row's own write only": in a Do of the override, a write carries the
approval only if it is the row's own operation on the row's resource, as the request's principal. -/
theorem binds_row_write_only (o : Outer) (who who' : Who) (w : InReq) (h : binds (citeOf o who) who' w = true) :
    w = (o.res, o.op) ∧ who' = who := by
  obtain ⟨r, op⟩ := w
  simp only [binds, citeOf, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨by rw [of_decide_eq_true h1, of_decide_eq_true h2], (of_decide_eq_true h3).symm⟩

/-- Witness and control: an override of `publish` on resource `0` whose Do writes the move, then a `patch` of the same
record: z0 binds the move only; `bindsNoOp` binds the patch too. -/
theorem binds_cases :
    ([(0, .move "publish"), (0, .patch)] : List InReq).map (binds (citeOf ⟨0, .move "publish", []⟩ (7, 0)) (7, 0)) =
      [true, false] ∧
    ([(0, .move "publish"), (0, .patch)] : List InReq).map (bindsNoOp (citeOf ⟨0, .move "publish", []⟩ (7, 0)) (7, 0)) =
      [true, true] := by
  decide

end Z0laws.OverridePaths

/-! ## Part 2: an override binds `Approval-Request`, used once, four eyes -/

namespace Z0laws.OverridePaths.Bind

open Z0laws.ApprovalRequest
open Z0laws.Approval (Actor Principal)

/-- An event of the world with overrides: any event of `ApprovalRequest`, or an override by `p` of operation `op` on
target `t` with input `inp`, citing `i` or nothing, whose binding transaction aborts when `abort`. -/
inductive XEv
  | ev (e : Ev)
  | ov (p : Principal) (op t inp : ℕ) (i : Option ℕ) (abort : Bool)

/-- The binding of an override is `ApprovalRequest`'s run (one transaction: the request checked, the votes counted, the
used mark). -/
def XEv.toEv : XEv → Ev
  | .ev e => e
  | .ov p op t inp i a => .run p op t inp i a

/-- One event: the state, and the effects of the overrides so far (the business write each binding authorised). An
override has its effect iff its binding committed. -/
def xstep (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (w : St × List Done) : XEv → St × List Done
  | .ev e => ((step g P sc w.1 e).getD w.1, w.2)
  | .ov p op t inp i a => match step g P sc w.1 (.run p op t inp i a) with
    | some s' => (s', w.2 ++ s'.log.drop w.1.log.length)
    | none => w

def xexec (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (w : St × List Done) (es : List XEv) :
    St × List Done := es.foldl (xstep g P sc) w

/-- The world's state is `ApprovalRequest`'s, the overrides being their bindings. -/
theorem xexec_fst (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (es : List XEv) :
    ∀ w : St × List Done, (xexec g P sc w es).1 = exec g P sc w.1 (es.map XEv.toEv) := by
  induction es with
  | nil => intro w; rfl
  | cons e es ih =>
    intro w
    simp only [xexec, List.foldl_cons, List.map_cons, exec] at ih ⊢
    rw [ih]
    congr 1
    cases e with
    | ev e => rfl
    | ov p op t inp i a =>
      simp only [xstep, XEv.toEv]
      cases step g P sc w.1 (.run p op t inp i a) <;> rfl

/-- A step only appends to the log. -/
theorem step_log {g : Eng} {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s s' : St} {e : Ev}
    (h : step g P sc s e = some s') : s.log <+: s'.log := by
  cases e <;> simp only [step] at h <;> (repeat' split at h) <;>
    first | (obtain rfl := Option.some.inj h; simp) | simp at h

/-- The effects are a sublist of the log. -/
theorem effects_sub (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (es : List XEv) :
    ∀ w : St × List Done, w.2.Sublist w.1.log → (xexec g P sc w es).2.Sublist (xexec g P sc w es).1.log := by
  induction es with
  | nil => intro w h; exact h
  | cons e es ih =>
    intro w h
    simp only [xexec, List.foldl_cons] at ih ⊢
    apply ih
    cases e with
    | ev e =>
      simp only [xstep]
      cases hs : step g P sc w.1 e with
      | none => exact h
      | some s' => exact h.trans (step_log hs).sublist
    | ov p op t inp i a =>
      simp only [xstep]
      cases hs : step g P sc w.1 (.run p op t inp i a) with
      | none => exact h
      | some s' =>
        obtain ⟨l, hl⟩ := step_log hs
        simp only [← hl, List.drop_left]
        exact h.append_right l |>.trans (by rw [hl])

/-- Rule: "an override's effect is a run the binding logged": every effect of an override, after any trace from
a state with no effect, is a business write of the log. -/
theorem override_effect_is_bound (g : Eng) (P : ℕ → Pol) (sc : Principal → ℕ → Bool) (s : St) (es : List XEv) :
    ∀ r ∈ (xexec g P sc (s, []) es).2, r ∈ (exec g P sc s (es.map XEv.toEv)).log := by
  intro r hr
  rw [← xexec_fst g P sc es (s, [])]
  exact (effects_sub g P sc es (s, []) (List.nil_sublist _)).subset hr

/-- Rule: "a request bound to an override is used once": after any trace of overrides and other events
(retries, aborts, concurrent pairs in their serial order), at most one override's effect cites request `i`, and one
does only if `i` is used. -/
theorem override_used_once {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List XEv)
    (i : ℕ) :
    (xexec z0 P sc (s, []) es).2.countP (fun r => r.rq == some i) ≤ 1 ∧
    ((xexec z0 P sc (s, []) es).2.countP (fun r => r.rq == some i) = 1 →
      (exec z0 P sc s (es.map XEv.toEv)).rqs[i]?.map Rq.st = some .used) := by
  have hs : (xexec z0 P sc (s, []) es).2.countP (fun r => r.rq == some i) ≤
      (xexec z0 P sc (s, []) es).1.log.countP (fun r => r.rq == some i) :=
    (effects_sub z0 P sc es (s, []) (List.nil_sublist _)).countP_le
  rw [xexec_fst] at hs
  have hu := used_once hi (es.map XEv.toEv) i
  exact ⟨hs.trans hu.1, fun h1 => hu.2.mp (le_antisymm hu.1 (h1 ▸ hs))⟩

/-- Rule: "four eyes passes on an override, and only with its votes": an override's effect citing `i` has
`i`'s principal, operation, target, input and content, ran before the expiry, and counted at least `need` voters under
the policy then in force, pairwise separate accounts, each allowed by `who`, none with an actor among the request's
authors unless `selfOk`. -/
theorem override_four_eyes {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s) (es : List XEv)
    (r : Done) (hr : r ∈ (xexec z0 P sc (s, []) es).2) (i : ℕ) (hri : r.rq = some i) :
    ∃ q, (exec z0 P sc s (es.map XEv.toEv)).rqs[i]? = some q ∧ q.p = r.p ∧ q.op = r.op ∧ q.tgt = r.tgt ∧
      q.inp = r.inp ∧ q.seen = r.val ∧ r.time < q.expiry ∧ (P r.pol).need r.p r.op r.tgt r.inp ≤ r.voters.length ∧
      r.voters.Pairwise (fun a b => sep a b = true) ∧
      (q.authors = r.au ∧ r.p.ids ⊆ r.au ∧ ∀ o ∈ r.named, ∃ m, o = some m ∧ m.p.ids ⊆ r.au) ∧
      ∀ v ∈ r.voters, (P r.pol).who r.op r.wr v = true ∧ ((P r.pol).selfOk r.op = true ∨ ∀ x ∈ v.ids, x ∉ r.au) :=
  run_binds hi _ r (override_effect_is_bound z0 P sc s es r hr) i hri

/-- Rule: "an override citing no request runs only where the policy needs no vote", and every effect is allowed
by the token's scope and the policy in force. -/
theorem override_uncited_needs_none {P : ℕ → Pol} {sc : Principal → ℕ → Bool} {s : St} (hi : Inv P sc s)
    (es : List XEv) (r : Done) (hr : r ∈ (xexec z0 P sc (s, []) es).2) :
    (r.rq = none → (P r.pol).need r.p r.op r.tgt r.inp = 0) ∧
    sc r.p r.op = true ∧ (P r.pol).allows r.p r.op r.tgt r.inp = true :=
  have h := override_effect_is_bound z0 P sc s es r hr
  ⟨uncited_needs_none hi _ r h, never_widens hi _ r h⟩

/-! ### Witnesses and controls of Part 2 (`ApprovalRequest`'s refund case: Alice's agent `agent` proposes a refund of
500 on order 1, operation 2, and Alice (`pp 1`) votes yes) -/

def xex (g : Eng) (es : List XEv) : St × List Done := xexec g pols sc0 (w0, []) es

def rfx : List XEv := rf.map XEv.ev

/-- Witness and controls:
1. the agent's override citing the request has one effect, with Alice counted, and the request is used;
2. a second override citing it has no effect;
3. an override citing nothing has none (policy 0 needs a vote for a refund);
4. an aborted binding has none and leaves the request open; the retry has one;
5. control: a binding that checks the request and marks nothing (`split`, with no mark after it, as
   `approval.Readable` checks a read): two overrides, two effects from one request. -/
theorem override_cases_approval :
    ((xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) false])).2.map Done.voters = [[pp 1]] ∧
      (xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) false])).1.rqs.map Rq.st = [.used]) ∧
    (xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) false, .ov agent 2 1 500 (some 0) false])).2.length = 1 ∧
    (xex z0 (rfx ++ [.ov agent 2 1 500 none false])).2 = [] ∧
    ((xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) true])).2 = [] ∧
      (xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) true])).1.rqs.map Rq.st = [.pending] ∧
      (xex z0 (rfx ++ [.ov agent 2 1 500 (some 0) true, .ov agent 2 1 500 (some 0) false])).2.length = 1) ∧
    (xex { z0 with split := true }
      (rfx ++ [.ov agent 2 1 500 (some 0) false, .ov agent 2 1 500 (some 0) false])).2.length = 2 := by
  decide

/-! ### The binding of an outbox override: the right revision with no SERIALIZABLE read of `z0_outbox` -/

section Outbox
variable {C : Type}

/-- The outbox binding: `req` is the row's history (every statement on the row appends the row's new
state) when the request's create read it, in a REPEATABLE READ View made and ended BEFORE the create's transaction
begins (never while it is open: one request holding two pool connections), the record handed to the
create's Hook; `view` the history the
run's View judged; `now` the history when the READ COMMITTED statement runs. The binding (SERIALIZABLE, reading
`approval_request`, `approval` and the policy only, with `Old` the View's record) compares the request's stored stamp
with the View's, and the statement carries the View's stamp in its WHERE. `stamp` is what both compare. -/
def oxApplies {K : Type} [DecidableEq K] (stamp : List C → K) (req view now : List C) : Bool :=
  decide (stamp req = stamp view) && decide (stamp view = stamp now)

/-- Rule (`override_four_eyes`'s right revision for an outbox target, where the run's revision is the View's stamp):
"an approved outbox action acts on the row as it was approved": with a stamp that never repeats on a row (the length of
its history: one more per statement), a statement that applies finds the row's history as it was at the request, so no
statement ran on the row since and the state it acts on is the state approved. -/
theorem outbox_right_revision (req view now : List C) (h1 : req <+: view) (h2 : view <+: now)
    (h : oxApplies List.length req view now = true) : view = req ∧ now = req ∧ now.getLast? = req.getLast? := by
  simp only [oxApplies, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv : view = req := (h1.eq_of_length h.1).symm
  have hn : now = req := hv ▸ (h2.eq_of_length h.2).symm
  exact ⟨hv, hn, by rw [hn]⟩

/-- Corollary of `outbox_right_revision`, read backwards (its `view = req` and `now = req` as contrapositives): "a row
that moved after the request's read fails the compare": if the row's history grew between the request's read (`req`)
and the run's View (`view`), the binding's compare is false; if it grew after the View (`now`), the statement's compare
is false. The model has no create commit and no request status: when the move happened relative to the create's
commit, and the outcomes (409 `approval_refused`, the request left open, the row untouched), are Go-must 7's tests;
The read before the create's transaction is Go-must 6 and its test. -/
theorem outbox_moved_fails (req view now : List C) (h1 : req <+: view) (h2 : view <+: now) :
    (view ≠ req → oxApplies List.length req view now = false) ∧
    (now ≠ view → oxApplies List.length req view now = false) := by
  constructor <;> intro hne <;> by_contra hc <;> simp only [Bool.not_eq_false] at hc
  · exact hne (outbox_right_revision req view now h1 h2 hc).1
  · obtain ⟨hv, hn, -⟩ := outbox_right_revision req view now h1 h2 hc
    exact hne (hn.trans hv.symm)

/-- Control: the binding skips the compare (only the statement's WHERE). -/
def oxNoCompare {K : Type} [DecidableEq K] (stamp : List C → K) (view now : List C) : Bool :=
  decide (stamp view = stamp now)

end Outbox

/-- The view's `version` of a row's last state (`model.OutboxView`: `attempts * 4 + rank`, dead's rank 3), a state
being (attempts, rank). -/
def viewVersion (h : List (ℕ × ℕ)) : ℕ := ((h.getLast?.map fun x => x.1 * 4 + x.2).getD 0)

/-- Witness and controls of the outbox binding (a row dead at 5 attempts, approved; someone else requeues it, it is claimed and dies
again at 5 attempts):
1. with the history's length as the stamp, the approval made at the first death does not apply to the second;
2. control `viewVersion` (attempts reset by a requeue, so the stamp repeats): it applies;
3. control `oxNoCompare`: it applies (the case: approved at attempts 5, the row now dead at 9). -/
theorem outbox_bind_cases :
    oxApplies List.length [(5, 3)] [(5, 3), (0, 1), (1, 2), (5, 3)] [(5, 3), (0, 1), (1, 2), (5, 3)] = false ∧
    oxApplies viewVersion [(5, 3)] [(5, 3), (0, 1), (1, 2), (5, 3)] [(5, 3), (0, 1), (1, 2), (5, 3)] = true ∧
    oxNoCompare List.length [(5, 3), (0, 1), (9, 3)] [(5, 3), (0, 1), (9, 3)] = true := by
  decide

end Z0laws.OverridePaths.Bind

/-! ## Part 3: a bulk requeue is a `/batch` of retries -/

namespace Z0laws.OverridePaths.Requeue

open Z0Laws.Outbox

/-- A `/batch` of retries of rows `ms`: the statement of `requeue` on each, in order, in one READ COMMITTED
transaction; the first row found not dead (the statement changes nothing: 409) rolls it back (`none`). -/
def reqAll : DB → List ℕ → Option DB
  | db, [] => some db
  | db, m :: ms => if (db.ob m).map Row.st = some .dead then reqAll (setSt requeueSt db m) ms else none

/-- The database after the batch: its result, or as it was. -/
def reqBatch (db : DB) (ms : List ℕ) : DB := (reqAll db ms).getD db

theorem setSt_requeue_dead {db : DB} {m : ℕ} {row : Row} (hm : db.ob m = some row) (hd : row.st = .dead) :
    setSt requeueSt db m = { db with ob := Function.update db.ob m (some ⟨row.msg, .pending 0 0⟩) } := by
  simp [setSt, hm, hd, requeueSt]

/-- Rule: "a batch of retries is the retries": a batch that commits is the per-row `requeue` steps of
`Outbox`, in order (each `requeue_only_dead`), each finding its row dead. -/
theorem req_batch_is_the_retries (S : Finset ℕ) (nx : Status → Act → Option Status) :
    ∀ (ms : List ℕ) (db db' : DB), reqAll db ms = some db' →
      db' = ms.foldl (fun d m => sstep S nx d (.requeue m)) db := by
  intro ms
  induction ms with
  | nil => intro db db' h; simp [reqAll] at h; simp [h]
  | cons m ms ih =>
    intro db db' h
    simp only [reqAll] at h
    split_ifs at h
    simp only [List.foldl_cons]
    rw [ih _ _ h]
    rfl

/-- Rule: "a batch of retries commits iff every row is dead and none is named twice". -/
theorem req_batch_ok_iff : ∀ (ms : List ℕ) (db : DB),
    (reqAll db ms).isSome ↔ (∀ m ∈ ms, (db.ob m).map Row.st = some .dead) ∧ ms.Nodup := by
  intro ms
  induction ms with
  | nil => simp [reqAll]
  | cons m ms ih =>
    intro db
    simp only [reqAll, List.mem_cons, forall_eq_or_imp, List.nodup_cons]
    by_cases hd : (db.ob m).map Row.st = some .dead
    · obtain ⟨row, hm, hr⟩ : ∃ row, db.ob m = some row ∧ row.st = .dead := by
        cases h : db.ob m <;> simp_all
      have hk : (∀ k ∈ ms, ((setSt requeueSt db m).ob k).map Row.st = some .dead) ↔
          (∀ k ∈ ms, (db.ob k).map Row.st = some .dead) ∧ m ∉ ms := by
        rw [setSt_requeue_dead hm hr]
        constructor
        · intro h1
          refine ⟨fun k hk => ?_, fun hmm => by simpa using h1 m hmm⟩
          by_cases e : k = m
          · subst e; simpa using h1 k hk
          · simpa [Function.update_of_ne e] using h1 k hk
        · rintro ⟨h1, h0⟩ k hk
          have e : k ≠ m := fun e => h0 (e ▸ hk)
          simpa [Function.update_of_ne e] using h1 k hk
      simp only [hd, ite_true, true_and, ih, hk, and_assoc]
    · simp [hd]

/-- What a batch that commits does: the records and the counter as they were; every row it names pending with no attempt,
its message kept; every other row as it was. -/
theorem reqAll_spec : ∀ (ms : List ℕ) (db db' : DB), reqAll db ms = some db' →
    db'.s = db.s ∧ db'.next = db.next ∧
      ∀ k, db'.ob k = if k ∈ ms then (db.ob k).map fun r => ⟨r.msg, .pending 0 0⟩ else db.ob k := by
  intro ms
  induction ms with
  | nil => intro db db' h; simp only [reqAll, Option.some.injEq] at h; subst h; simp
  | cons m ms ih =>
    intro db db' h
    simp only [reqAll] at h
    split_ifs at h with hd
    obtain ⟨row, hm, hr⟩ : ∃ row, db.ob m = some row ∧ row.st = .dead := by
      cases h : db.ob m <;> simp_all
    obtain ⟨h1, h2, h3⟩ := ih _ _ h
    rw [setSt_requeue_dead hm hr] at h1 h2 h3
    refine ⟨h1, h2, fun k => ?_⟩
    rw [h3 k]
    by_cases e : k = m
    · subst e; simp [hm]
    · simp [e]

/-- Rule: "all or none": a batch of retries leaves the database as it was, or every row it names was dead
and is pending with no attempt, its message kept, and nothing else changed. -/
theorem req_batch_all_or_none (ms : List ℕ) (db : DB) :
    reqBatch db ms = db ∨
      ((∀ m ∈ ms, (db.ob m).map Row.st = some .dead) ∧ (reqBatch db ms).s = db.s ∧
        (reqBatch db ms).next = db.next ∧
        ∀ k, (reqBatch db ms).ob k =
          if k ∈ ms then (db.ob k).map fun r => ⟨r.msg, .pending 0 0⟩ else db.ob k) := by
  cases h : reqAll db ms with
  | none => left; simp [reqBatch, h]
  | some db' =>
    right
    have hd := ((req_batch_ok_iff ms db).mp (by simp [h])).1
    simp only [reqBatch, h, Option.getD_some]
    exact ⟨hd, reqAll_spec ms db db' h⟩

/-! ### Witnesses and controls of Part 3 -/

/-- Control: each retry its own transaction (the override dispatched per item, each with its own statement), stopping
at the first refusal: the rows before it stay requeued. -/
def perRow : DB → List ℕ → DB
  | db, [] => db
  | db, m :: ms => if (db.ob m).map Row.st = some .dead then perRow (setSt requeueSt db m) ms else db

/-- A database with row `0` dead, row `1` dead, row `2` pending. -/
def dbW (s : Z0Laws.Reference.St) (msg : Msg) : DB :=
  ⟨s, fun k => if k ≤ 1 then some ⟨msg, .dead⟩ else if k = 2 then some ⟨msg, .pending 1 0⟩ else none, 3⟩

/-- A message (the witnesses are for every message; this one shows there is one). -/
def msgW : Msg := ⟨0, 0, 0, .create, 0, 0⟩

/-- Witness and controls, for every record state and message:
1. a batch of rows `0` and `1`, both dead, makes both pending;
2. rows `0` and `2` (pending): refused, nothing changes;
3. row `0` twice: refused, nothing changes;
4. control `perRow` on rows `0` and `2`: row `0` stays pending though the batch was refused. -/
theorem req_batch_cases (s : Z0Laws.Reference.St) (msg : Msg) :
    ((reqBatch (dbW s msg) [0, 1]).ob 0 = some ⟨msg, .pending 0 0⟩ ∧
      (reqBatch (dbW s msg) [0, 1]).ob 1 = some ⟨msg, .pending 0 0⟩) ∧
    reqAll (dbW s msg) [0, 2] = none ∧
    reqAll (dbW s msg) [0, 0] = none ∧
    (perRow (dbW s msg) [0, 2]).ob 0 = some ⟨msg, .pending 0 0⟩ := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [reqBatch, reqAll, perRow, dbW, setSt, requeueSt, Function.update]

end Z0laws.OverridePaths.Requeue

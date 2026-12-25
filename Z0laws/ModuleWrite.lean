import Z0laws.Seams
import Z0laws.Kinds
import Z0laws.Sources

/-!
# ModuleWrite: one write path for a module's own writes (G1 L1, round table 66 rulings 1 and 3)

tools/briefs/plan-g1.md "The design": a module writes core resources through `z0.Do(ctx, auth, fn)`, ONE
SERIALIZABLE transaction in which `fn` calls `tx.Create/Update/Patch/Delete/Restore/Move` (each RUNS at once through
the engine's Op functions: scope, rule, Hook, Strict move, the Hook's inner writes through the Writer, the outbox) and
`tx.SQL()` for the module's private tables. The authority is `z0.As(p)` (the request the API builds for `p`) or
`z0.AsModule(h)`, where `h` is the handle `z0.WithModule(name)` returned (no actor, kind unknown, `Internal`,
`Handler = name`). Review VERDICT-g1-L1 and the lead's rulings on it (2026-12-08) are folded in.

Model.
* Requests (`Req`: actor, kind, internal, handler, the module's private ctx key `key` (the `mintingKey` pattern), the
  instant `stamp`; since 18.4a also `via` and the token kind, so the request is the ONE Actor value) and where they
  come from (`Src`, the authority): a network request of a principal with any headers (`api`), `As(p)` (`asPrin`),
  `As(p)` inside a module's code with its private ctx key (`asPrinIn h p`), `AsModule(h)` and `AsModuleFor(h, p)`.
  Since 18.4a a handler's write-back is no source: it is one of two transports (`Tr`: the api write-back of a name
  with a Func, or `z0.Do`), and `send` hands the engine the authority's request unchanged; the write-back's default
  authority is `AsModule` of the runner's handle (the old `handler n actor kind` source, kind `service`, is deleted
  with handlerAPI's three branches; `oldWriteBack` keeps it for the controls). A `Handle` is a name and an identity only the
  app's assembly issues (in Go an unexported field: only the module that called `WithModule` holds it). `build` is
  the only maker of requests; the assembly's check `Reg.ok` refuses a second handle of one name. Since 18.2r the
  module is a Handler: one name space, every name with a mark (`modules`), and a name with a Func has the write-back
  path too (`handlers`), so one name may use both paths. Row atoms (`Atom`) read the request: `kind eq k`, `handler eq n`, `internal`,
  `$actor.direct` (Sources' `direct`: an actor, the known empty chain, a login token) and a conjunction of two.
* The engine for one request is Seams' `exec` with every guard reading the Do's request (`ECfg.of`), the Hook
  included: the same guards, the same Hook inner writes, the same depth cap. A store (`Db`) holds the resources'
  state, the log of applied writes (`Via`, state applied to, write), the module's private rows, and the outbox rows
  (`Row`: handler, request, write; one per applied write per selecting handler: `rowsOf`).
* `Chain apply s l s'` (the reviewer's fix, proved as `exec_chain`): each log entry records the state the store had
  just before it, and `s'` is `s` with every entry applied in order. It ties the log to the store: a write judged on
  one snapshot and applied on another, or a resource changed with no log entry, breaks it.
* `fn` is a list of steps, each chosen from the store as it is at that point (fn reads, then writes): a resource
  write, a private row, an error, or a nested Do. `Eng.run` runs them in one transaction; `commit` keeps the result
  or the old store. `Eng.write` is ALSO what the API runs for one write. An `Allowed` question inside `fn` is
  `Eng.allowed` on the store as it is at that point: as Go's `Allowed` (allowed.go), it asks the scope and the rules
  only, not the Hook, Strict or inner writes; a step reads its answer, and it changes nothing. It is not a dry run.
* Reruns (`Eng.retry`, 18.19 as amended after the Lean review): before each attempt other transactions commit (`o`).
  An attempt is its statements (`Stmt`: ok, an error, `ROLLBACK TO SAVEPOINT`) and what `fn` returned (`FnRet`: nil,
  a `PgError`, its own error, that is `errors.As(err, *pgconn.PgError)` fails). PostgreSQL answers them (`trace`:
  25P02 while aborted, a savepoint recovery ends the abort) and commits the attempt exactly when fn returned nil and
  it is not aborted at its end (`pgCommits`), whatever `Run` then answers. `keepFirst` keeps the latest error that is
  not 25P02 (`kept`). `Run`'s answer (`runAnswer` = part B on `kept`, only when err is not nil): a causeless answer
  (`ErrTxCommitRollback`, or 25P02), or the module's own error after a 40001/40P01, is replaced by the kept error; any
  other answer is fn's or COMMIT's. The answer reruns the attempt (40001/40P01, 23505/23P01: `PgCode.reruns`, the
  switch unchanged) or ends the Do. The request (and so its `stamp`) is fixed before the first attempt. Mutants of
  the control: `oldAnswer` (today: classify by fn's return), `litReplaced` (the approved part B read literally), the
  first error always wins.

Laws.
* `do_within_authority`: a committed Do leaves `new` log entries (outer and Hook-inner) such that the resources moved
  from the Do's snapshot along exactly those entries (`Chain`), each entry passed scope, rule, Hook and Strict for
  the Do's request in the state it was applied to, and the outbox grew by exactly `rowsOf` of them.
  `exec_via`: inside one engine write the outer entry carries the caller's `Via` and every inner entry names a write
  of the same log as its `Via` (Outer).
* `judge_in_write_snapshot`: when the rule reads the policy in force in a state, every committed write passed the
  policy in force in the state it was applied to, which by `Chain` is the Do's own snapshot with its earlier writes.
  Controls that FAIL it: `stale_write_fails_law` (judged and logged on the `Allowed` snapshot, applied on a later one
  with a deny-all version in force: the judge part holds, `Chain` does not) and `res_without_log_fails_law` (a
  resource changed with no log entry: a `tx.SQL()` write on a declared table). `ask_then_write_stale`: today's bridge
  commits that write, the Do refuses it. `own_activation_decides`: a version the Do itself activates decides its
  later writes.
* `allowed_in_do`: a write that would pass at a point of the Do (its snapshot with its earlier writes) is answered yes
  by an `Allowed` asked there; the converse is false: control `ask_hook_refuses` (Allowed says yes, the Hook refuses
  the write, and a Do that writes after that yes fails whole). `ask_before_write` (witness): a Do that asks, is told
  no and writes a private row instead commits; asked after its own activation, the answer is no.
* (18.13) `allowed_on_stored`: `Allowed` judges the STORED record, its writers included, and a caller's Old only when
  none is stored (`Eng.allowedGo`); `Eng.allowed` below is that answer when a record is stored (or Old is none), given
  `he` (G5b). Section `Stored` at the end.
* `do_all_or_nothing`: one refused write, an error or a nested Do anywhere in `fn` voids the whole run, whatever
  `fn` does after it: nothing of the resources, the log, the private rows or the outbox is committed.
  Control `autocommit_keeps_private`: each step committing by itself keeps a private row written before a refusal.
* `do_outbox_once`: after any number of reruns between other commits, whatever each attempt answered, the store is a
  state reached by the others' commits alone, or that state plus ONE run of the Do (`Leaves`: its entries, its
  `Chain`, exactly its rows, each row carrying the Do's request); the run of a one-write `fn` is the API's write of
  the same request. Control `outbox_outside_tx`: messages kept from an aborted attempt leave two rows for one write.
* (18.19, the retry contract) `committed_never_rerun`: an attempt PostgreSQL committed answers commit and is not
  rerun, whatever `keepFirst` holds (a 40001 recovered by a savepoint included). `swallowed_serial_retried`: an
  attempt not committed whose kept error is 40001 answers 40001 and is rerun with nothing of it, whatever fn returned
  (nil, its own error, the 40001, a later 25P02). `causeless_answer_replaced`: COMMIT's rollback or a 25P02 answers
  the kept error `f`, rerun only when `f` is a rerun code. `own_error_kept`: fn's own error with no kept 40001 (none,
  a 23505 the module mapped, a 22012) is the answer, and nothing is committed. Witness `retry_contract_witness` (the
  Go tests (a) to (d), (d) with a mapped 23505, the swallowed-40001 Do, the savepoint test, the latest error
  deciding; the second attempt follows another commit, so a rerun shows). Control `classify_by_return`: today's rule
  fails the first three (no rerun, no commit, `ErrTxCommitRollback` for 23514), the literal part B commits the
  savepoint attempt twice, the first-wins rival reruns the mapped 23505. True by construction: `replaced` is part B;
  the laws show what it gives the Do, the controls what it changes. Not modelled: which statements fn's steps issue
  (the statements are given with the attempt, not derived from `fn`'s steps), the per-code budget (40001 within the
  time budget, 23505 once), the logged cause, the outcome-unknown check (`store.go:291-296`, before part B); an error
  of COMMIT itself is the attempt's last statement and gets Go's answer (a direct `PgError`).
* `module_mark_unforgeable`: with the assembly's check, a request carries a name `m` as `handler` only when it was
  built by `AsModule`/`AsModuleFor` of a handle the assembly issued for `m` (18.4a: `m`'s write-back carries that
  authority, so its own disjunct is gone), and the module's private `key` only from a source holding that handle; one
  name has one handle; a network request never has `internal`, a `handler` or a
  `key`, whatever its headers; a forged handle builds nothing; `AsModule`'s request has no actor, kind unknown, so a
  row `kind eq k` for a classified kind never lets it in; a service key never matches `handler eq m`; `internal`
  holds exactly for `AsModule` and `AsModuleFor`. `as_is_api`: `As(p)` builds the API's request for `p`, and
  inside the module only the key differs. Witness `one_name_one_request` (18.4a, replacing 18.2r's `one_name_two_paths`:
  one name with a Func and a handle sends ONE request on both transports; a row on `handler eq m` admits both, a row
  on kind `service` neither). Controls: `second_with_module` (two handles
  for one name: two holders of one authority), `name_only_forges` (an `AsModule(name)` taking a string: any code
  knowing the name builds the mark), `service_kind_mark_leaks` (the module marked by kind `service`: the row the app
  writes for it lets in every API key, and a row for API keys lets in the module).
* (18.2L L2) `module_mark_unforgeable` now covers `AsModuleFor(h, p)` (the module's Do as the person `p`), the only other
  source of the module's `Handler`. `module_mark_person`: a network request and `As(p)` (inside a module's code too)
  carry no `Handler`, a write-back of `n` with no authority in its context only `n` (18.4a, `write_back_default`);
  `AsModuleFor(h, p)` has `p`'s actor and kind (equal, so never a
  higher one), and the mark only for an issued handle; a Hook's Writer builds no request, so for ANY rows every write
  a run of a source other than `AsModule`/`AsModuleFor` leaves, a Hook-inner one included, was let in by a row that
  is no `handler eq m`. Witness `module_for_witness`; controls `module_for_kind_controls` (the kind lifted
  to person: an agent passes a person-only row through the module; `AsModule` applied after `As`: the person is
  lost) and `writer_mints_mark` (a Writer stamping the mark: Alice's client delete, let in by a person row, ends the
  grant by the module's row alone).
* Non-vacuity, `withdraw_witness`: a person withdraws their own grant (one outbox row naming the request); another's
  grant is refused; the module withdraws it; an unregistered handle builds nothing; a service key is refused.
  `raw_write_skips_guards`: today's raw `UPDATE oauth_grants` commits under a deny-all version and leaves no outbox
  row; the Do refuses under it and leaves one row under the allowing version.

* (G1 L2, lead ruling F7) `hook_inner_write_judged_as_module`: under rows judged per resource AND op (`byRows`), every
  write a committed Do leaves, a Hook's inner write included, was let in by a row of its own resource and op holding
  for the Do's request; a write whose Hook asks an inner write no such row lets in is refused whole. For an `AsModule`
  Do the request is the module's (`module_mark_unforgeable`), so a third party's Hook gets no more than the module's
  row for that resource and op. Witness `module_hook_witness` (a client delete ends its grant through the Writer, two
  rows; without the grant-delete row the client delete fails; the third party's write on a resource with no row is
  refused). Control `handler_only_row_leaks` (a row on `$request.handler` alone lets the third party's write in).
  Since 18.4a the write-back's inner writes keep the mark as well (`hook_writes_inherit`; `ForHookWrite` is deleted),
  so the model is exact on both transports. Scope: the hypothesis `he` makes the rule independent of `via`
  (`byRows` reads no `Outer`), so F7 covers rows per resource and op only; a row conditioned on `Outer` (say "grant
  delete only under Outer = client delete") cannot be stated here, and F7 says nothing about such rows.
* (18.2d-1 L4, Calvin 2026-12-10: a verified fact is the module's, never a row's) `only_write_by_handler`: with
  `Handler.Only` checked as the first stage of `ruleScope` (`judge`, stages in order, the first deciding wins) on BOTH
  keys of a write, its op and its action (named or derived; `owners`), for ANY rows, allow-all included, a write in
  Only(m) without m's mark is refused before the rows are asked; a write that is one, or whose Hook asks one, is
  refused whole; every such entry of a committed Do (top-level or Hook-inner) carries m's mark and its Do is built from
  THE handle issued for m (18.4a: m's write-back with no authority in its context is that Do's request,
  `write_back_default`). World line: inside m's own Do a Hook's inner
  write keeps m's mark (F7), so an app Hook there can make an Only create, or a patch deriving an Only move of an Enum;
  that is the app's own Go code. `only_action_hook_inner_is_derived`: the guard's own action key; with a Writer that
  names no move (`hwr`) and only Enum moves derived (`hder`, L1/18.2a), a committed entry whose Only action has no
  Enum edge is a step of fn itself (no `Via`), never a Hook's inner write, even in m's Do. Witness `only_witness`;
  controls `only_guard_after_rows_leaks` (a), `only_guard_by_kind_leaks` (b), `guard_without_action_leaks` (the op
  key alone), `cmp_or_key_leaks` (one key by `cmp.Or`), `writer_action_reaches_only` (`hwr` dropped). Not modelled:
  the assembly's refusal of a bad Only (G16); the three-valued rows beyond `Option Bool` stages (a row's deny is
  `some false`, undecided `none`); `Reg` does not encode that every handler name is also a mark of the same
  registration (a write-back with no handle has no default authority: `send` then carries whatever authority is given).
  L4 guards a write's keys, not the value it writes (VERDICT-18-2d1 F1): the law over the effect is L4b,
  `OnlyEffect.only_effect_by_handler`.
* (18.7, lead ruling B 2026-12-15, review H-1: identity's `factor_reset` override judges the admin by the admin's own
  rows) `only_owner_asks`: `z0.Allowed` (`allowedFor`), asked inside the owner's own `AsHandlerFor` Do (`startDo`,
  which records the principal the verifier produced for the request the Do started from, `DoCtx.recd`) for a `who` the
  Do acts for (actor, kind, `via`) that is the recorded principal (`recOk`: the same actor, kind, `via`, and every login
  claim `who` carries the recorded one), passes the Only gate and answers what the rows answer, the action unclaimed,
  for the RECORDED principal with its login claims (`askReq`; nothing recorded: `As(who)` without login claims), never
  with a handler mark; with a principal recorded the answer is the same for every such `who`. `only_others_no`: for a
  claimed write every other question is no, whatever the rows say; a yes came from THE handle issued for the owner, by
  `AsHandlerFor`. `owner_module_do_no` (L-2): the owner's `AsHandler` Do gets no for every `who`. Witness
  `only_owner_witness`; controls `owner_any_principal_launders`, `owner_ask_with_mark_launders`, `owner_kind_launders`
  and `owner_via_launders` (M-1: the actor alone compared), `owner_login_fabricated_launders` (`who`'s claims judged as
  given), `owner_other_login_launders` (DM-1: the recorded principal compared on login claims alone).
* (18.4a L6, round table 82 §1: one authority) `one_authority_two_transports`: for every authority and write, the
  api write-back and a one-write `z0.Do` send the same request and end in the same store (verdict, log, outbox), each
  new row carrying that request (actor, kind, Via, token, mark, stamp); by construction (Records 3), control
  `old_write_back_two_kinds` on the rival `sendOld`. `write_back_default`: with `Reg.ok` (every Func name has its
  mark), a write-back with no authority in its context (`sendCtx ... none`) sends the request of `AsHandler` of n's
  own handle: no actor, kind unknown, n's mark and key. `handler_own_kind_unknown`: `AsHandler(h)`
  on either transport is no actor, kind unknown, h's mark and key (control kept: `service_kind_mark_leaks`).
  `hook_writes_inherit` (a corollary): every entry of a committed run, Hook-inner included, passed a row holding for
  the ONE request (control of the agreement `hook_clear_splits`: today's `ForHookWrite` fails the write-back where the
  Do commits). `presence_is_direct`: direct only from a source naming a Principal with an actor, the empty chain and
  a login token, whatever its kind; a Principal with no token kind, or `AsHandler`, fails any row that conjoins
  `$actor.direct` (control `presence_mutant`). `code_built_never_direct`, under the one named premise
  `VerifierOnly` (only the verifier sets a token kind; the lead's recommendation to Calvin, dropped if he rules
  otherwise): a Principal code builds is never direct; control `code_token_mutant` (code sets `session`: the confirm
  row admits it). Witness and control `rt82_probe` (kind person alone admits the person built from an agent's event
  on both transports; the confirm row refuses it, admits Alice's own request, refuses her through an agent). No
  deferred-delivery ceiling (rejected by round table 82: vacuous). `actorless_token_refused` (D108) with `actorless_witness`. `handler_create_judged` (D209):
  `Allowed` for `AsHandler` answers by the scope and the rows on the mark; witness and control `d209_witness` (the
  mark dropped as MayCreate did is refused). Control `old_write_back_two_kinds`: today's write-back gives one
  authority two kinds. The request id is NOT in the model (`Req` has none): its inheritance is Go-must A6, outside the
  law; adding it means a context id and a minting counter in `build`, no other change (`rows_carry_request` carries it).
  Dropped (their source `handler n a k` is deleted): `one_name_two_paths` (replaced by `one_name_one_request`; its
  claim "kind service admits the write-back" is false by design and lives on as `old_write_back_two_kinds`), and the
  write-back disjunct of `module_mark_unforgeable`,
  `only_write_by_handler`, `only_action_hook_inner_is_derived` and `OnlyEffect.only_effect_by_handler` (each
  conclusion is the old one with that disjunct removed, so it implies the old one).

Records (VERDICT-g1-L1).
1. Outer: `exec_via` backs Go-must 2, weakly: it says an inner entry's `Via` is the write of SOME entry of the same
   log, which could be a later entry or itself, not "the parent, earlier". The stronger form needs a positional
   invariant over `goAll`'s concatenation (each sub-log split by `List.append_eq_append_iff`), no one-line change;
   Go-must 2 carries the real check. The depth cap lives in Seams and the Go (18.7 dropped the 1000-write cap).
2. The stamp is modelled on the outbox rows only (`Req.stamp`); Go-must 8 carries the rest.
3. True by construction (the specification the Go must follow, as Seams' `writer_within_scope`): `as_is_api`,
   headers ignored by `build`, the one-write = API equality, rows carrying the request, a 40001 attempt keeping
   nothing, inner writes judged with the outer write's request (so they see its `key` exactly when it did), and
   (18.4a) `one_authority_two_transports` and `one_name_one_request` (`send` is `build` on both transports; the
   control `old_write_back_two_kinds` runs the law on the rival `sendOld`). The
   controls `outbox_outside_tx`, `autocommit_keeps_private`, `raw_write_skips_guards`, `stale_write_fails_law` and
   `res_without_log_fails_law` show what each construction rules out.
4. Concurrency inside one attempt is not modelled: others commit only between attempts. "An activation racing the
   Do aborts it with 40001 or is seen by it" is the world's duty (Go-must 6).
5. `kind eq unknown` also lets in network principals of unknown kind, and (since 18.4a) every handler's own
   write-back: identity.md says a row never names the module by kind, only by `$request.handler`.

What these laws do NOT say: which rows an app writes (owner ruling 1: the app adds rows for
`$request.handler = z0_identity`; the start's check that each exists is L2); the three-valued judge (the model's
`rule` is Bool: undecided collapses to refuse, Go-must G3); `CreateIfAbsent` (L2); the signing key start and rotate
under the rows (L2: SigningKeys law 5); a delete Hook's Writer for a client's grants (L2); anything about tokens
(`identity.token` stays private: OAuth `grant_revoke_kills`, L2); the masking of the answer; `created_by` (an AsModule
write has none); who holds a handle (Go visibility, Go-must G8).

Not in this module: the Layers amendment for ErrAsRule on update and patch (VERDICT-frw (a)) is `Layers.as_rule_refuses`
and the amended `Layers.layers_conjoin`, another module.

The world the Go must make true (G1 C1 and C2 tests).
1. A refused Do write rolls back a private insert made earlier in fn; a write refused inside fn fails the Do even if
   fn returns nil (the tx is marked: `do_all_or_nothing` quantifies over every `post`).
2. A Hook-queued write inside a Do runs as the Do's authority, with Outer set (`exec_via`).
3. A forced 40001 leaves the outbox rows once (rows of the final attempt only).
4. AsModule's Request: Internal true, Handler = name, Actor "", KindUnknown; a row `kind eq service` refuses it,
   `handler eq z0_identity` lets it in; a public request with any header never carries Internal, Handler or the
   module's ctx key; one name is given one mark (18.2r: a second Handler of one name is refused); AsModule of a handle the assembly did
   not issue is refused.
5. As(p)'s Request equals Allowed's (questionAs) for p.
6. A version activated by another transaction after an Allowed answer decides the Do (the judge reads the policy in
   the Do's transaction, so an activation racing the Do aborts it with 40001 or is seen by it).
7. Do inside a Hook, inside a question (a write inside a judge evaluation), or inside another Do is refused and
   fails the outer Do (or the question); `Allowed` inside fn is permitted and is not a dry run (G5).
8. Every write of a Do and of its reruns carries z0.At(ctx), fixed before the first attempt.
9. Each tx write calls the same Op function the API calls for that write (no second path), and the outbox row of a
   Do write is written in the Do's transaction.
G1. The `tx.SQL()` given to fn never writes a declared resource's table, and no trigger on a declared table writes
   another declared table (today `oauth_clients_deleted` updates `oauth_grants`; M2 drops it). Enforced by phase F's
   `wrote` analyzer and a migration check for triggers. `res_without_log_fails_law` is what it rules out.
G2. Owner ruling 2: a refused Do write is logged (resource, op, handler); the start's row check is L2, the reset's
   and the CIMD change's logging are M3 and M1 tests.
G3. With no row matching (no row at all, not only a deny row), an AsModule write is refused (undecided = refuse).
G4. `$request.internal` holds for AsModule and AsModuleFor, on either transport (a handler's write-back under its
   default authority included): a row on `internal` alone lets them in (doc in policy.md, one test each).
G5. (Lead rulings 2026-12-08.) An `Allowed` inside fn is permitted: read-only, it answers as the scope and the rules
   do (not the Hook, Strict or inner writes) on the Do's own snapshot, earlier writes of the Do included, and changes
   nothing. It is NOT a dry run: a yes is no promise (`ask_hook_refuses`); a write that passes was answered yes
   (`allowed_in_do`). Tests: a write refused by its Hook after a yes fails the Do; a no for a rule refused. Refused and failing
   the outer Do even if fn swallows the error (`Step.nested`, `Step.fail`): a Do inside a Do, a Do inside a question
   (a test: the question fails), a refused write inside fn.
G5b. (18.13.) `Allowed` judges the STORED record, its `z0_writers` included, once, by core's Go test of the filter
   (`admits`): when the record is stored (a restore reads the deleted row), the caller's Old and `req.Writers` are
   dropped; a caller's Old is judged only when none is stored (the question names a record that is not stored: a get,
   update, delete or restore of one, or an Old with no id; a create carries a New and no Old, "core judges the record
   given"). THE OBLIGATION (`he` of `allowed_on_stored`, at `via = none` only, `Allowed` asking with no outer write): the
   record Allowed reads (`rd.tx.Get`) is the record the write path's `admits`/`Matches` judges, writers included, and a
   rule may read the rest of the store as well (an `Exists`, an input on another table: `ruleOn` takes the store). The
   record is read by the id the question names (`Old["id"]`): the law's `forall old` ranges over the other fields; another
   id reads another record, no id reads none and the given Old is judged. The judge no longer re-tests the record in SQL
   (the `f AND id` List and its second List are deleted). Go's `admits` is the write path's own test (`allowedGo_in_do`);
   an Allowed answer agrees with a List's by `Cond3.compile_faithful` (with `list_is_get`), up to the prefix-fold
   ceiling that 18.53 owns. Today's SQL re-test is `CondUnless(allowed, denied)` with `$request` inputs bound; and
   the Go must bind `$request.writers` from the stored `z0_writers` (FactsOf reads `req.Writers`: putting the writers into Old
   alone is not enough). A refusal with no allow row still reads a row on the record (`onStored`). A deleted record is
   refused unless it is a restore or `IncludeDeleted` (Go only, not modelled, nor `onStored` nor "once"). Tests
   (`allowed_on_stored`, controls `allowed_twice_depends_on_given`, `allowed_twice_stale_writers`):
   `TestAllowedJudgesTheStoredRecordNotTheGivenOld`, `TestAllowedWithStaleWritersJudgesTheStoredWriters`,
   `TestAllowedOfADeletedRecordWithIncludeDeletedJudgesIt` (Go only, not modelled); a stored record outside the scope
   keeps its 403, its row key and `near`.
G6. The module's private ctx key a Hook reads (the `mintingKey` pattern) cannot be set by a public request (an
   unexported key type), and a Hook-inner write sees it exactly when its outer write did (the same ctx).
G7. A policy version activated earlier in the same Do decides that Do's later writes (`own_activation_decides`): the
   judge must not cache compiled policy by committed version across a Do's writes.
G8. `WithModule(name)` returns a handle with an unexported field; only that handle builds AsModule (and the module's
   As(p) with its key); a second `WithModule` of the same name is refused at assembly.
G9. Not-found and invalid inside fn mark the tx as a refusal does (`Step.fail`; no savepoint is used). A 23505 (or
   23P01) aborts the attempt (PostgreSQL, 25P02 after it); the Do reruns it once, as every write is retried once on
   those codes (and on 40001, 40P01 within the budget), and only then fails like a refusal (`PgCode.reruns`; a 23505
   the module maps to its own error is kept, `own_error_kept`). A list-then-delete inside one Do sees no vanished row
   (SERIALIZABLE: a concurrent delete aborts the Do with 40001, which reruns it).
G10. (F7.) Inside an `AsModule` Do a Hook's Writer write keeps the module's mark and is judged with Outer by the rows the
   app wrote for the module on that write's resource and op; a third party's Hook asking a write on a resource the
   module has no row for is refused and the Do fails, loudly (a test). Since 18.4a the same holds for a handler's api
   write-back (A3). docs/policy.md and docs/identity.md tell the app to write a
   module's rows per resource and op, never on `$request.handler` alone.
G11. (18.2L L2.) `AsModuleFor(h, p)`: Actor = p's, Kind = p's (Via kept), Internal and Handler = the module's name, the
   module's key; a handle the app did not issue is refused. A Hook's Writer write carries its outer write's request
   (no Writer sets Internal or Handler): a person's write whose Hook asks a write only the module's row admits is
   refused whole.
G12. (18.2L L2, Via; the model's `Req` has no Via.) `AsModuleFor(h, p)` keeps p's Via as well as its Kind, so
   `Persons()` (Kind and Via) answers for it as for p: the test asserts Kind, Via and Handler.
G13. (18.2L L2, whose p.) The law binds the kind to the `p` the module passes; it cannot bind that `p` to the requester.
   Where a request principal exists, the module passes it, never one it builds (2d-2's registration "as the
   requester"); where none exists (an email-link verification, a sign-up) it acts for a person who is not the
   request's principal. Not a mechanism (lead, 2026-12-10): a docs line and a 2d-2 test.
G14. (18.2r, one name space; 18.4a.) Every Handler has one mark; a name with a Func also has the write-back, which
   carries the same request as its `AsHandler` Do (`one_name_one_request`): a row on `$request.handler` admits both, a
   row on kind `service` neither.
G15. (18.2d-1 L4, lead ruling F3.) The Only check is the FIRST line of `ruleScope`, before `r.Policy == nil` and the
   rows. It checks the op AND the derived action, both: refused when `Only[req.Op]` or `Only[req.Action]` (named or
   derived, a Hook-inner write's included) names a handler other than `req.Handler`; never one key by `cmp.Or`, never
   the kind. Tests (a0): a person's route to an Only action gives 403 under allow-all; `z0.Do(As(p))` Create and Action
   give `ErrForbidden`; `AsHandler(h)` and `AsHandlerFor(h, p)` pass; a Hook of another resource in a person's request
   whose Writer creates an Only resource, or patches one deriving an Only Enum move, is refused whole; a flow step's
   Only create is a run error; a person's PATCH deriving a move on a resource with Only {res, patch} gives 403.
G16. (L4.) `New` refuses an Only entry of no resource, of an op that is neither a write op nor a declared action, and
   one entry claimed by two handlers (`Only` is a function per key: one owner per entry).
G17. (L4, `hwr` and `hder`, lead ruling F2.) A Hook's Writer has no `Action` and names no move (runQueue clears the
   route's named key, writer.go:260); its patch may still DERIVE a move with an Enum edge (ops.go:379), which the guard
   judges. A no-Enum action is never derived (18.2a, L1), so a no-Enum Only action (`proof`, `change`, `factor`,
   `rewrap`) is never a Hook-inner write. Test: a Hook's Writer cannot take a no-Enum Only action.
G18. (L4, review F5.) "Every committed write" means every engine write: no write to a declared resource bypasses the
   engine, except `init --owner`'s `insertUser` (contrib/identity users.go:222-227, raw SQL, may set
   `email_verified_at`), which Only never sees; 18.2d-1 phase a decides whether it stays.
G19. (18.7, ruling B, reviews H-1 and DM-1, DL-1, DL-2; `only_owner_asks`, `only_others_no`, `owner_module_do_no`.)
   (1) `AsHandlerFor(h, p)` records, under an unexported key no module code can set, the principal the edge's verifier
   placed on the request ctx the Do starts from (`PrincipalFrom` of that ctx, before `withoutLogin`), never one an `As`
   or an outer `AsHandlerFor` installed: inside a nested `As` or `AsHandlerFor` Do, and off a request (a job, a purge),
   it records none. `AsHandler` records none and acts for no principal.
   (2) `z0.Allowed(ctx, req, who)` of a claimed (Only) action passes the Only gate exactly when ctx is the owner's own
   `AsHandlerFor` Do (its handler mark is the action's owner, from the issued handle), `who` equals the Do's principal on
   actor, kind and `via`, and, when a principal was recorded, `who` equals it on actor, kind and `via`
   (`owner_other_login_launders`) and every login claim `who` carries (token kind, `amr`, `auth_time`) is the recorded
   one (defence in depth: the rows judge the recorded login whatever `who` claims).
   (3) The action's rows then judge the RECORDED principal with its login claims, never `who`'s claims, with
   `$request.handler`, `internal` and the module key unset, as if the action were not claimed. With nothing recorded they
   judge `As(who)` without login claims, which is closed only if those claims are absent (NULL), never an empty `amr` or
   an `auth_time` of 0 or now: a row that reads a NULL claim is unknown, an unknown allow is inert
   (`Cond3.unknown_allow_inert`), an unknown deny refuses (`Cond3.unknown_refuses`), and a NULL `amr` gets no step-up
   challenge (`StepUp.no_amr_no_challenge`).
   (4) Every other question answers no (403) as today: a person's own request, `As(p)` in a module, another module's Do,
   the owner's `AsHandler` Do, the owner's Do asking about another actor, kind, `via` or login.
   Tests: inside identity's `factor_reset` override (`AsHandlerFor(identity, admin)`), an admin row that needs mfa admits
   an admin who logged in with mfa and refuses one who did not, whatever `who` the module passes (none, or one claiming
   mfa); a row on `$request.handler = identity` alone gives no yes; an agent's Do asking as a person with the same actor
   is no, and so is a Do with another `via`; a Do for the admin started from Bob's request is no; an `AsHandlerFor`
   started inside an `As(p)` Do records none; under `As(who)` `withoutLogin` leaves `amr` and `auth_time` NULL and a row
   "allow when auth_age lt 300" refuses; Allowed for another principal inside the Do is no; the admin outside the Do (an
   `As(admin)` Do, a plain request) and the owner's `AsHandler` Do get no; `TestAnOnlyActionIsNoControlAndAllowedSaysNo`
   kept; an Only action is offered as a control to no one.

The world the Go must make true (18.19, the retry contract; tests of design section 5).
R1. PostgreSQL: after a statement's error every later statement answers 25P02 until `ROLLBACK TO SAVEPOINT`, and
   COMMIT of an aborted transaction answers a rollback (`trace`, `aborts`). `keepFirst` keeps the latest `PgError`
   that is not 25P02 from every statement fn reaches (`Exec`, `Query`, `QueryRow`, rows' `Next`/`Close`, row's
   `Scan`; a Hook's goroutines included), one atomic Store per error (`kept`). A 25P02 is never kept, so the order in
   which overlapping goroutines reach the field cannot put a 25P02 in place of its cause. Other `pgx.Tx` methods are
   not watched (the design's cap).
R2. `Run` replaces fn's answer by the kept error exactly when part B says (`replaced`), before the unchanged switch.
   Tests: `TestASwallowedSerializationFailureIsRetried` ("allowed", "sql": the Do returns nil, fn ran twice, one
   private row committed) and `TestTheFirstErrorDecidesTheAttempt` (a), (c) for `swallowed_serial_retried`; (b) for
   `causeless_answer_replaced`; (d) with a 22012 and with a 23505 the module maps to its own error, for
   `own_error_kept`. Red-first: delete part B's condition (`oldAnswer`), run both, restore; for (d), widen B to
   replace any answer without a `PgError` when a kept error exists (the first-wins mutant): (d) turns red; restore.
R3. `FnRet.own` is an error with no `PgError` in its chain (`errors.As(err, *pgconn.PgError)` fails). A module that
   maps a 23505 but wraps the `PgError` with `%w` returns `FnRet.pg .unique`: the switch reruns it once, then
   returns the 23505. A `PgError` fn returns is one of this attempt's statements (hypothesis `hr` of
   `swallowed_serial_retried`: the 40001 or a later 25P02).
R4. Part B applies only when `err != nil` (`committed_never_rerun`). Test: fn runs `SAVEPOINT s; SELECT once();
   ROLLBACK TO SAVEPOINT s;`, inserts a private row, returns nil. Want: the Do returns nil, fn ran once, one row.

The world the Go must make true (18.4a, one authority; tests).
A1. (`one_authority_two_transports`, `one_name_one_request`.) One constructor builds the Actor (mark included) for
   `As`, `AsHandler`, `AsHandlerFor`; the write-back reads it from the context (default `AsHandler(h)`), `Do` takes it.
   Table test: each authority, one write by the write-back and by `Do`, allowed and refused: the same verdict, the same
   stamp (`created_by`, `created_kind`, Via, handler) and the same outbox event (actor, kind, Via, handler, stamp).
A2. (`write_back_default`, `handler_own_kind_unknown`.) n's write-back with no authority in the context: no actor,
   `KindUnknown`, n's own Handler and no other; `created_kind` empty; `kind eq service` refuses it, `handler eq n`
   admits it. A Handler with a Func and no mark is refused at assembly (`Reg.ok`).
A3. (`hook_writes_inherit`, `hook_clear_splits`.) A write-back of m whose Hook's Writer asks a write only
   `handler eq m` admits commits both; a third party's Hook asking a write m has no row for fails the delivery.
A4. (`presence_is_direct`, `rt82_probe`.) The probe as a test, on `Do(AsHandlerFor)`, `Do(As)` and the write-back:
   the person built from an agent's event passes `kind eq person` alone, fails the confirm row (kind person AND
   `$actor.direct`); the request's own principal passed on passes it; `AsHandler` is never direct. `check` warns on an
   allow row admitting a high-impact action on kind person without `$actor.direct`, and not with it. Premise
   `VerifierOnly` (`code_built_never_direct`, `code_token_mutant`): a Principal code builds with
   `Claims["token_kind"] = "session"`, given to `As`, `AsHandlerFor` or the write-back's authority, is not direct
   (refused or stripped, as Calvin rules); today it passes the confirm row.
A5. (No narrowing.) `WithPrincipal` and its narrowing to service are gone; a flow step acts as `As(run principal)`,
   token kind `run`, so a confirm row refuses it.
A6. (Request id, outside the law: `Req` has no id.) `Do` keeps the context's request id and mints one only when there
   is none: an identity route's event carries the HTTP request's id, a delivery's Do carries `Event.RequestID`, a Do
   from a bare context a fresh one.
A7. (`actorless_token_refused`, D108.) A Principal with no actor and a token is refused by `As`, `AsHandlerFor` and
   the write-back's authority, with no write; one with neither builds the anonymous request.
A8. (`handler_create_judged`, `d209_witness`, D209.) `Allowed(create)` (MayCreate) in an `AsHandler` Do carries
   Internal and Handler: a row `handler eq h` on that create answers yes (allowed.go:72 refuses today); a Hook
   Writer's derived move in m's write-back is judged on m's mark.
A9. (F2 probe; `allowed_in_do`, `judge_in_write_snapshot`, `own_activation_decides`.) A session row reading
   `mfa_confirmed_at` admits the enrol confirm: `Allowed` and the next write inside the Do that set it read the Do's
   own transaction.
A10. (The authority key's confinement; not in the model, like Go-must 4's headers.) `ServeHTTP` drops a
   `WithAuthority` set upstream (a middleware), and a Do's tx context does not pass its authority to a write-back made
   from inside fn.
A11. (Unchanged, not in the model.) The edge's narrowing stays: `authConfig.into` to person at most, stdio to agent.
-/

namespace Z0laws.ModuleWrite

open Z0laws.Seams (Cfg exec goAll Log writer_within_scope)
open Z0laws.Kinds (Kind)
open Z0laws.Conditions (V)
open Z0laws.Sources (tSession tAccess tKey tOauth tDeleg)

/-! ## Requests and the module's mark -/

/-- A module or handler name (`z0_identity`, `z0_flow`). -/
abbrev Name := Nat

/-- A request as the engine judges it. Since 18.4a it is the ONE Actor value both transports carry: who (actor, kind,
`via`, `token`), the mark (`internal`, `handler`, the module's `key`) and the instant. -/
structure Req where
  actor : Option Nat
  kind : Kind
  internal : Bool
  handler : Option Name
  /-- The module's private ctx key (the `mintingKey` pattern), read by its Hooks. -/
  key : Option Name
  /-- `z0.At(ctx)`: the request's instant. -/
  stamp : Nat
  /-- `$actor.via`: the chain of agents (`none`: unknown). -/
  via : Option (List V)
  /-- `token_kind` (`$request.token`): `none` for a Principal built in code. -/
  token : Option V
deriving DecidableEq

/-- A Principal: `actor` is `none` for Go's `Actor: ""`; `token` is the token kind, `none` when code built it. -/
structure Prin where
  actor : Option Nat
  kind : Kind
  via : Option (List V)
  token : Option V
deriving DecidableEq

/-- D108: a Principal with no actor carries no token. -/
def Prin.ok (p : Prin) : Bool := p.actor.isSome || p.token.isNone

/-- What `WithModule(name)` returns: the name and an identity only the assembly issues (Go: an unexported field). -/
structure Handle where
  name : Name
  id : Nat
deriving DecidableEq

/-- Where a request comes from: the authority (18.4a: the edge, `As`, `AsHandler`, `AsHandlerFor`). A handler's
write-back is no source any more: it is a transport (`Tr`) that carries one of these. -/
inductive Src
  /-- A network request of a principal, with any headers. -/
  | api (p : Prin) (hdr : List (Nat × Nat))
  /-- `z0.As(p)`. -/
  | asPrin (p : Prin)
  /-- `z0.As(p)` inside a module's code, with the module's private ctx key. -/
  | asPrinIn (h : Handle) (p : Prin)
  /-- `z0.AsModule(h)` (Go `AsHandler`). -/
  | asModule (h : Handle)
  /-- `z0.AsModuleFor(h, p)` (18.2a; Go `AsHandlerFor` after 18.2r): `As(p)` composed with `AsModule(h)`, the module's Do as
  the person `p`: `p`'s actor and kind, the module's `Internal`, `Handler` and key. -/
  | asModuleFor (h : Handle) (p : Prin)

/-- What an app registered (18.2r, one name space): the marks `WithHandler` issued (`modules`; a Func-less Handler is
the old module), and the names whose Handler has a Func, which have the outbox write-back path too (core's included).
A name may be in both. -/
structure Reg where
  modules : List Handle
  handlers : List Name

/-- The assembly's check: one mark per name, and every name with a Func has its mark (18.2r: every Handler has one;
18.4a: the write-back's default authority is that mark). -/
def Reg.ok (r : Reg) : Prop := (r.modules.map Handle.name).Nodup ∧ ∀ n ∈ r.handlers, n ∈ r.modules.map Handle.name

instance (r : Reg) : Decidable r.ok := by unfold Reg.ok; infer_instance

/-- The only maker of requests; `t` is the request's instant. A Principal's kind, `via` and token pass unchanged (no
narrowing, 18.4a); an actor-less Principal with a token builds nothing (D108). -/
def build (r : Reg) (t : Nat) : Src → Option Req
  | .api p _ => if p.ok then some ⟨p.actor, p.kind, false, none, none, t, p.via, p.token⟩ else none
  | .asPrin p => if p.ok then some ⟨p.actor, p.kind, false, none, none, t, p.via, p.token⟩ else none
  | .asPrinIn h p =>
    if h ∈ r.modules ∧ p.ok then some ⟨p.actor, p.kind, false, none, some h.name, t, p.via, p.token⟩ else none
  | .asModule h => if h ∈ r.modules then some ⟨none, .unknown, true, some h.name, some h.name, t, none, none⟩ else none
  | .asModuleFor h p =>
    if h ∈ r.modules ∧ p.ok then some ⟨p.actor, p.kind, true, some h.name, some h.name, t, p.via, p.token⟩ else none

/-- The two transports (18.4a): a handler's write-back through the api (`n`'s outbox delivery; Idempotency-Key,
If-Match, hypermedia) and `z0.Do` (several writes in one transaction). -/
inductive Tr
  | writeBack (n : Name)
  | do

/-- What a transport hands the engine for a GIVEN authority (`WithAuthority(ctx, a)`, or `Do`'s argument): the
authority's request, unchanged. The write-back exists for a name with a Func only. A given authority's mark is its
handle holder's (`module_mark_unforgeable`), whichever handler's delivery runs it. -/
def send (r : Reg) (t : Nat) : Tr → Src → Option Req
  | .writeBack n, src => if n ∈ r.handlers then build r t src else none
  | .do, src => build r t src

/-- The transport with the authority the context holds, `none` when it holds none: the write-back then acts as
`AsHandler` of n's own handle (the handle the assembly issued for `n`); a Do always names one. -/
def sendCtx (r : Reg) (t : Nat) : Tr → Option Src → Option Req
  | .writeBack n, none =>
    if n ∈ r.handlers then (r.modules.find? fun h => decide (h.name = n)).bind fun h => build r t (.asModule h) else none
  | tr, some src => send r t tr src
  | .do, none => none

/-- The principal a source names, if any. -/
def Src.prin : Src → Option Prin
  | .api p _ => some p
  | .asPrin p => some p
  | .asPrinIn _ p => some p
  | .asModule _ => none
  | .asModuleFor _ p => some p

/-- A row's atoms on the request: `$request.kind eq k`, `$request.handler eq n`, `$request.internal`, `$actor.direct`
(Sources' `direct`, read TRUE), and a conjunction of two. -/
inductive Atom
  | kindEq (k : Kind)
  | handlerEq (n : Name)
  | internal
  | direct
  | both (a b : Atom)

/-- The request as Sources' Principal, for `$actor.direct` (the kind does not enter it). -/
def Req.src (q : Req) : Z0laws.Sources.Prin := ⟨q.actor.map fun a => V.int a, V.int 0, q.via, none, q.token⟩

def Atom.holds (q : Req) : Atom → Bool
  | .kindEq k => decide (q.kind = k)
  | .handlerEq n => decide (q.handler = some n)
  | .internal => q.internal
  | .direct => decide (Z0laws.Sources.direct q.src = some (Z0laws.Sources.bv true))
  | .both a b => a.holds q && b.holds q

/-- What `build` makes, per source. -/
theorem build_eq {r : Reg} {t : Nat} {src : Src} {q : Req} (h : build r t src = some q) :
    match src with
    | .api p _ => p.ok = true ∧ q = ⟨p.actor, p.kind, false, none, none, t, p.via, p.token⟩
    | .asPrin p => p.ok = true ∧ q = ⟨p.actor, p.kind, false, none, none, t, p.via, p.token⟩
    | .asPrinIn g p => g ∈ r.modules ∧ p.ok = true ∧ q = ⟨p.actor, p.kind, false, none, some g.name, t, p.via, p.token⟩
    | .asModule g => g ∈ r.modules ∧ q = ⟨none, .unknown, true, some g.name, some g.name, t, none, none⟩
    | .asModuleFor g p =>
      g ∈ r.modules ∧ p.ok = true ∧ q = ⟨p.actor, p.kind, true, some g.name, some g.name, t, p.via, p.token⟩ := by
  cases src <;> simp only [build] at h <;> split at h <;> simp_all

/-- Rule: "Handler = m only from AsModule (or AsModuleFor) of m's handle; no network request has it; AsModule's kind
is unknown, so a row on kind lets it in never, and a service key never matches a row on the module's handler". The
mark is a handle only the assembly issues, one per name; the module's private key likewise. Since 18.4a the
write-back is no source: m's write-back carries `AsModule` of m's handle (`send`), so that disjunct is gone. -/
theorem module_mark_unforgeable (r : Reg) (hr : r.ok) (t : Nat) :
    (∀ src q m, build r t src = some q → q.handler = some m →
      ∃ h ∈ r.modules, h.name = m ∧ (src = .asModule h ∨ ∃ p, src = .asModuleFor h p)) ∧
    (∀ src q m, build r t src = some q → q.key = some m →
      ∃ h ∈ r.modules, h.name = m ∧ (src = .asModule h ∨ ∃ p, src = .asPrinIn h p ∨ src = .asModuleFor h p)) ∧
    (∀ h₁ ∈ r.modules, ∀ h₂ ∈ r.modules, h₁.name = h₂.name → h₁ = h₂) ∧
    (∀ p hdr q, build r t (.api p hdr) = some q → q.handler = none ∧ q.internal = false ∧ q.key = none) ∧
    (∀ h, h ∉ r.modules → build r t (.asModule h) = none ∧
      ∀ p, build r t (.asPrinIn h p) = none ∧ build r t (.asModuleFor h p) = none) ∧
    (∀ h q, build r t (.asModule h) = some q →
      q.actor = none ∧ q.kind = .unknown ∧ q.internal = true ∧ q.handler = some h.name ∧
      ∀ k, k ≠ .unknown → (Atom.kindEq k).holds q = false) ∧
    (∀ m p hdr q, p.kind = .service → build r t (.api p hdr) = some q → (Atom.handlerEq m).holds q = false) ∧
    (∀ src q, build r t src = some q →
      (Atom.internal.holds q = true ↔ ∃ h, src = .asModule h ∨ ∃ p, src = .asModuleFor h p)) := by
  refine ⟨?_, ?_, fun h₁ h1 h₂ h2 he => List.inj_on_of_nodup_map hr.1 h1 h2 he, ?_, ?_, ?_, ?_, ?_⟩
  · intro src q m h hq
    have hb := build_eq h
    cases src with
    | api p hdr => obtain ⟨-, rfl⟩ := hb; simp at hq
    | asPrin p => obtain ⟨-, rfl⟩ := hb; simp at hq
    | asPrinIn g p => obtain ⟨-, -, rfl⟩ := hb; simp at hq
    | asModule g => obtain ⟨hg, rfl⟩ := hb; exact ⟨g, hg, Option.some.inj hq, .inl rfl⟩
    | asModuleFor g p => obtain ⟨hg, -, rfl⟩ := hb; exact ⟨g, hg, Option.some.inj hq, .inr ⟨p, rfl⟩⟩
  · intro src q m h hq
    have hb := build_eq h
    cases src with
    | api p hdr => obtain ⟨-, rfl⟩ := hb; simp at hq
    | asPrin p => obtain ⟨-, rfl⟩ := hb; simp at hq
    | asPrinIn g p => obtain ⟨hg, -, rfl⟩ := hb; exact ⟨g, hg, Option.some.inj hq, .inr ⟨p, .inl rfl⟩⟩
    | asModule g => obtain ⟨hg, rfl⟩ := hb; exact ⟨g, hg, Option.some.inj hq, .inl rfl⟩
    | asModuleFor g p => obtain ⟨hg, -, rfl⟩ := hb; exact ⟨g, hg, Option.some.inj hq, .inr ⟨p, .inr rfl⟩⟩
  · intro p hdr q h; obtain ⟨-, rfl⟩ := build_eq h; simp
  · intro h hh; exact ⟨by simp [build, hh], fun p => ⟨by simp [build, hh], by simp [build, hh]⟩⟩
  · intro h q hb
    obtain ⟨-, rfl⟩ := build_eq hb
    refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩
    simp only [Atom.holds, decide_eq_false_iff_not]; exact fun h => hk h.symm
  · intro m p hdr q _ h; obtain ⟨-, rfl⟩ := build_eq h; simp [Atom.holds]
  · intro src q h
    have hb := build_eq h
    cases src with
    | api p hdr => obtain ⟨-, rfl⟩ := hb; simp [Atom.holds]
    | asPrin p => obtain ⟨-, rfl⟩ := hb; simp [Atom.holds]
    | asPrinIn g p => obtain ⟨-, -, rfl⟩ := hb; simp [Atom.holds]
    | asModule g => obtain ⟨-, rfl⟩ := hb; exact ⟨fun _ => ⟨g, .inl rfl⟩, fun _ => rfl⟩
    | asModuleFor g p => obtain ⟨-, -, rfl⟩ := hb; exact ⟨fun _ => ⟨g, .inr ⟨p, rfl⟩⟩, fun _ => rfl⟩

/-- Rule: "As(p)'s Request equals Allowed's for p": `As(p)` builds the API's request for `p`; inside the module's
code, with a handle the assembly issued, only the module's private key differs. -/
theorem as_is_api (r : Reg) (t : Nat) (p : Prin) (hdr : List (Nat × Nat)) :
    build r t (.asPrin p) = build r t (.api p hdr) ∧
    ∀ h ∈ r.modules, build r t (.asPrinIn h p) = (build r t (.api p hdr)).map fun q => { q with key := some h.name } := by
  refine ⟨rfl, fun h hh => ?_⟩
  by_cases hp : p.ok <;> simp [build, hh, hp]

/-- Rule (18.4a, D234, review F1): "a write-back with no authority in its context acts as `AsHandler` of its own
handler": with the assembly's check, for every name `n` with a Func, the write-back with no authority sends exactly
what the Do of `AsHandler(h)` sends for the handle `h` the assembly issued for `n`, and it sends a request: no actor,
kind unknown, `n`'s mark and key and no other. -/
theorem write_back_default (r : Reg) (hr : r.ok) (t : Nat) (n : Name) (hn : n ∈ r.handlers) :
    ∃ h ∈ r.modules, h.name = n ∧ sendCtx r t (.writeBack n) none = send r t .do (.asModule h) ∧
      (sendCtx r t (.writeBack n) none).isSome = true ∧
      ∀ q, sendCtx r t (.writeBack n) none = some q →
        q.actor = none ∧ q.kind = .unknown ∧ q.internal = true ∧ q.handler = some n ∧ q.key = some n := by
  obtain ⟨h0, hm0, hn0⟩ := List.mem_map.1 (hr.2 n hn)
  cases hf : r.modules.find? (fun h => decide (h.name = n)) with
  | none =>
    have := List.find?_eq_none.1 hf h0 hm0
    simp [hn0] at this
  | some h =>
    have hm := List.mem_of_find?_eq_some hf
    have hname : h.name = n := by simpa using List.find?_some hf
    have he : sendCtx r t (.writeBack n) none = send r t .do (.asModule h) := by simp [sendCtx, hn, hf, send]
    refine ⟨h, hm, hname, he, by simp [he, send, build, hm], fun q hq => ?_⟩
    rw [he] at hq
    obtain ⟨-, rfl⟩ := build_eq (src := .asModule h) hq
    exact ⟨rfl, rfl, rfl, by rw [hname], by rw [hname]⟩

/-- `z0_identity` is 7 with the handle `idH`; `z0_flow` is 3 with the handle `flH` and a Func. -/
def idH : Handle := ⟨7, 1⟩
def flH : Handle := ⟨3, 2⟩
def reg : Reg := ⟨[idH, flH], [3]⟩
/-- Module 7 with a Func too. -/
def regW : Reg := ⟨[idH, flH], [3, 7]⟩
/-- Alice signed in (a session token, no agent); an API key. -/
def alice : Prin := ⟨some 10, .person, some [], some tSession⟩
def key : Prin := ⟨some 20, .service, some [], some tKey⟩
def qA : Req := ⟨some 10, .person, false, none, none, 5, some [], some tSession⟩
def qAk : Req := ⟨some 10, .person, false, none, some 7, 5, some [], some tSession⟩
def qM : Req := ⟨none, .unknown, true, some 7, some 7, 5, none, none⟩
def qK : Req := ⟨some 20, .service, false, none, none, 5, some [], some tKey⟩

/-- Witness (18.4a; it replaces 18.2r's `one_name_two_paths`, whose write-back source is deleted): a Handler 7 with a
Func and a mark is a sound assembly; its write-back, under its default authority `AsHandler`, and its `AsHandler` Do
send ONE request, `qM`: a row on `handler eq 7` admits both, a row on kind `service` neither (18.2r had it let in the
write-back). A name with no Func has no write-back. -/
theorem one_name_one_request :
    (⟨[idH, flH], [3, 7]⟩ : Reg).ok ∧
    send ⟨[idH, flH], [3, 7]⟩ 5 (.writeBack 7) (.asModule idH) = some qM ∧
    send ⟨[idH, flH], [3, 7]⟩ 5 .do (.asModule idH) = some qM ∧
    (Atom.handlerEq 7).holds qM = true ∧ (Atom.kindEq .service).holds qM = false ∧
    send reg 5 (.writeBack 7) (.asModule idH) = none ∧
    sendCtx ⟨[idH, flH], [3, 7]⟩ 5 (.writeBack 7) none = some qM ∧
    ¬ (⟨[idH], [5]⟩ : Reg).ok := by
  decide

/-- Today's `handlerAPI` (app.go:412), the three branches 18.4a deletes, for a person or agent `p`: with no principal
the mark at kind `service`; under `WithPrincipal(p)` p narrowed to `service` (app.go:421), the mark kept; never the
module's key. -/
def oldWriteBack (n : Name) (t : Nat) : Option Prin → Req
  | none => ⟨none, .service, true, some n, none, t, none, none⟩
  | some p => ⟨p.actor, .service, true, some n, none, t, p.via, p.token⟩

/-- The rival transport: today's write-back (`handlerAPI` builds its own request from the principal it is given). -/
def sendOld (r : Reg) (t : Nat) : Tr → Src → Option Req
  | .writeBack n, src => if n ∈ r.handlers then some (oldWriteBack n t src.prin) else none
  | .do, src => build r t src

/-- Control of `one_authority_two_transports` (review F3, probe P3; the fault of reconcile-2 decision 4): on the rival
transport `sendOld` the law's first conjunct fails for module 7 acting for Alice and for module 7 alone, and one
authority has two kinds: the Do is kind person and passes a `kind eq person` row, the write-back is kind service and
fails it; alone, the write-back passes a row written for API keys (`kind eq service`), the Do does not. -/
theorem old_write_back_two_kinds :
    sendOld regW 5 (.writeBack 7) (.asModuleFor idH alice) ≠ sendOld regW 5 .do (.asModuleFor idH alice) ∧
    sendOld regW 5 (.writeBack 7) (.asModule idH) ≠ sendOld regW 5 .do (.asModule idH) ∧
    ((sendOld regW 5 .do (.asModuleFor idH alice)).map fun q => (Atom.kindEq .person).holds q) = some true ∧
    ((sendOld regW 5 (.writeBack 7) (.asModuleFor idH alice)).map fun q => (Atom.kindEq .person).holds q) =
      some false ∧
    ((sendOld regW 5 .do (.asModule idH)).map fun q => (Atom.kindEq .service).holds q) = some false ∧
    ((sendOld regW 5 (.writeBack 7) (.asModule idH)).map fun q => (Atom.kindEq .service).holds q) = some true := by
  decide

/-- Control (one handle per name): "a second WithModule of the same name": two handles for name 7, both build the
module's mark; the check refuses the assembly. -/
theorem second_with_module :
    ¬ (⟨[idH, ⟨7, 2⟩], [3]⟩ : Reg).ok ∧
    (build ⟨[idH, ⟨7, 2⟩], [3]⟩ 5 (.asModule ⟨7, 2⟩)).map Req.handler = some (some 7) ∧
    (build ⟨[idH, ⟨7, 2⟩], [3]⟩ 5 (.asModule idH)).map Req.handler = some (some 7) := by
  decide

/-- `AsModule` taking a name: any code that knows the name builds the module's request. -/
def byName (r : Reg) (t : Nat) (n : Name) : Option Req :=
  if n ∈ r.modules.map Handle.name then some ⟨none, .unknown, true, some n, some n, t, none, none⟩ else none

/-- Control (the handle): "AsModule by name is callable by any code in the process": `byName 7` builds module 7's
request with no handle; a handle forged with the name 7 builds nothing; the issued handle builds it. -/
theorem name_only_forges :
    byName reg 5 7 = some qM ∧ build reg 5 (.asModule ⟨7, 99⟩) = none ∧ build reg 5 (.asModule idH) = some qM := by
  decide

/-- `AsModule` marked by kind `service` instead of `unknown` and a `handler`. -/
def buildSvc (r : Reg) (t : Nat) : Src → Option Req
  | .asModule h => if h ∈ r.modules then some ⟨none, .service, true, none, none, t, none, none⟩ else none
  | s => build r t s

/-- Control (the module's kind): "KindService for the module: an API key passes the module's row": the row the app
writes to let in a module marked by kind (`kind eq service`) lets in the service key, and the module passes every
row written for service keys. With z0's mark, the row `handler eq 7` lets in the module and refuses the key. -/
theorem service_kind_mark_leaks :
    ((buildSvc reg 5 (.asModule idH)).map fun q => (Atom.kindEq .service).holds q) = some true ∧
      ((build reg 5 (.api key [])).map fun q => (Atom.kindEq .service).holds q) = some true ∧
    ((build reg 5 (.asModule idH)).map fun q => (Atom.handlerEq 7).holds q) = some true ∧
      ((build reg 5 (.api key [(1, 7)])).map fun q => (Atom.handlerEq 7).holds q) = some false ∧
      ((build reg 5 (.asModule idH)).map fun q => (Atom.kindEq .service).holds q) = some false := by
  decide

/-! ## The log ties to the store -/

section Chain

variable {St W : Type}

/-- Each entry records the state just before it; `s'` is `s` with every entry applied in order. -/
def Chain (ap : St → W → St) : St → Log St W → St → Prop
  | s, [], s' => s = s'
  | s, x :: xs, s' => x.2.1 = s ∧ Chain ap (ap s x.2.2) xs s'

theorem chain_append (ap : St → W → St) :
    ∀ (a b : Log St W) s m s', Chain ap s a m → Chain ap m b s' → Chain ap s (a ++ b) s' := by
  intro a; induction a with
  | nil => intro b s m s' h1 h2; simp only [Chain] at h1; subst h1; simpa using h2
  | cons x xs ih => intro b s m s' h1 h2; exact ⟨h1.1, ih b _ m s' h1.2 h2⟩

/-- The engine's log is a chain from the state it starts on to the state it ends on (VERDICT-g1-L1 B1, the
reviewer's proof). -/
theorem exec_chain (c : Cfg St W) (n : Nat) (a : Nat) (via : Option W) (s s' : St) (w : W)
    (l : Log St W) (h : exec c n a via s w = some (s', l)) : Chain c.apply s l s' := by
  induction n generalizing via s s' w l with
  | zero => simp [exec] at h
  | succ n ih =>
    simp only [exec] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      refine ⟨rfl, ?_⟩
      have : ∀ ws t t' l, goAll (exec c n a (some w)) t ws = some (t', l) → Chain c.apply t l t' := by
        intro ws; induction ws with
        | nil => intro t t' l h; simp only [goAll, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
        | cons v vs ihv =>
          intro t t' l h; simp only [goAll] at h
          cases h1 : exec c n a (some w) t v with
          | none => simp [h1] at h
          | some p =>
            obtain ⟨t1, l1⟩ := p
            simp only [h1, Option.map_eq_some_iff] at h
            obtain ⟨⟨t2, l2'⟩, h2', he'⟩ := h
            simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
            exact chain_append _ _ _ _ _ _ (ih _ _ _ _ _ h1) (ihv _ _ _ h2')
      exact this _ _ _ _ h2
    · cases h

/-- Outer: in one engine write the first entry carries the caller's `Via`, and every later (Hook-inner) entry names
as its `Via` a write of the same log. -/
theorem exec_via (c : Cfg St W) (n a : Nat) (via : Option W) (s s' : St) (w : W) (l : Log St W)
    (h : exec c n a via s w = some (s', l)) :
    ∃ rest, l = (via, s, w) :: rest ∧ ∀ e ∈ rest, ∃ p ∈ l, e.1 = some p.2.2 := by
  induction n generalizing via s s' w l with
  | zero => simp [exec] at h
  | succ n ih =>
    simp only [exec] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      refine ⟨l2, rfl, ?_⟩
      have key : ∀ ws t t' L, goAll (exec c n a (some w)) t ws = some (t', L) →
          ∀ e ∈ L, e.1 = some w ∨ ∃ p ∈ L, e.1 = some p.2.2 := by
        intro ws; induction ws with
        | nil => intro t t' L h; simp only [goAll, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
        | cons v vs ihv =>
          intro t t' L h; simp only [goAll] at h
          cases h1 : exec c n a (some w) t v with
          | none => simp [h1] at h
          | some p =>
            obtain ⟨t1, l1⟩ := p
            simp only [h1, Option.map_eq_some_iff] at h
            obtain ⟨⟨t2, l2'⟩, h2', he'⟩ := h
            simp only [Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
            obtain ⟨r1, rfl, hr1⟩ := ih _ _ _ _ _ h1
            intro e he
            rcases List.mem_append.1 he with he | he
            · rcases List.mem_cons.1 he with rfl | he
              · exact .inl rfl
              · obtain ⟨p, hp, hpe⟩ := hr1 e he
                exact .inr ⟨p, List.mem_append_left _ hp, hpe⟩
            · rcases ihv _ _ _ h2' e he with h3 | ⟨p, hp, hpe⟩
              · exact .inl h3
              · exact .inr ⟨p, List.mem_append_right _ hp, hpe⟩
      intro e he
      rcases key _ _ _ _ h2 e he with h3 | ⟨p, hp, hpe⟩
      · exact ⟨(via, s, w), List.mem_cons_self, h3⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, hpe⟩
    · cases h

end Chain

/-! ## One Do -/

section Do

variable {St W H : Type}

/-- The engine's guards and effects, each guard (the Hook included) reading the request. -/
structure ECfg (St W : Type) where
  scope : Req → W → Bool
  rule : Req → Option W → St → W → Bool
  hook : Req → St → W → Bool
  strict : St → W → Bool
  apply : St → W → St
  inner : St → W → List W

/-- Seams' engine for one request: every write, outer or inner, is judged with the same request. -/
def ECfg.of (c : ECfg St W) (q : Req) : Cfg St W :=
  ⟨fun _ => c.scope q, fun _ => c.rule q, c.hook q, c.strict, c.apply, c.inner⟩

/-- An outbox row: the handler, the request (its stamp and `Handler`), the write. -/
structure Row (H W : Type) where
  h : H
  req : Req
  w : W
deriving DecidableEq

/-- One row per applied write per handler that selects it. -/
def rowsOf (hs : List H) (sel : H → W → Bool) (q : Req) (l : Log St W) : List (Row H W) :=
  l.flatMap fun e => (hs.filter fun h => sel h e.2.2).map fun h => ⟨h, q, e.2.2⟩

theorem rowsOf_append (hs : List H) (sel : H → W → Bool) (q : Req) (a b : Log St W) :
    rowsOf hs sel q (a ++ b) = rowsOf hs sel q a ++ rowsOf hs sel q b := by
  simp [rowsOf, List.flatMap_append]

/-- Every row of a Do carries the Do's request: its stamp `z0.At(ctx)` and its `Handler`. -/
theorem rows_carry_request (hs : List H) (sel : H → W → Bool) (q : Req) (l : Log St W) :
    ∀ x ∈ rowsOf hs sel q l, x.req = q := by
  intro x hx; simp only [rowsOf, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, _, _, _, rfl⟩ := hx; rfl

/-- The store: resources, the log of applied writes, the module's private rows, the outbox. -/
structure Db (St W H : Type) where
  res : St
  log : Log St W
  priv : List Nat
  out : List (Row H W)
deriving DecidableEq

/-- A step of `fn`. -/
inductive Step (W : Type)
  /-- `tx.Create/Update/Patch/Delete/Restore/Move`. -/
  | write (w : W)
  /-- `tx.SQL()` on a private table (never a declared resource's table: Go-must G1). -/
  | priv (r : Nat)
  /-- `fn` returns an error, or a tx method answers not-found, invalid or 23505 (Go-must G9). -/
  | fail
  /-- `z0.Do` called inside `fn` (Go-must 7, G5). An `Allowed` question is no step: `Eng.allowed`. -/
  | nested

/-- `fn`: each step chosen from the store as `fn` sees it at that point. -/
abbrev Fn (St W H : Type) := List (Db St W H → Step W)

structure Eng (St W H : Type) where
  c : ECfg St W
  depth : Nat
  hs : List H
  sel : H → W → Bool

/-- One resource write under request `q`: the engine, then its outbox rows. The API runs this for one write. -/
def Eng.write (e : Eng St W H) (q : Req) (db : Db St W H) (w : W) : Option (Db St W H) :=
  (exec (e.c.of q) e.depth 0 none db.res w).map fun p =>
    { db with res := p.1, log := db.log ++ p.2, out := db.out ++ rowsOf e.hs e.sel q p.2 }

def Eng.step (e : Eng St W H) (q : Req) (db : Db St W H) : Step W → Option (Db St W H)
  | .write w => e.write q db w
  | .priv r => some { db with priv := db.priv ++ [r] }
  | .fail => none
  | .nested => none

/-- One attempt of a Do: the steps in one transaction; the first refusal or error stops it. -/
def Eng.run (e : Eng St W H) (q : Req) : Fn St W H → Db St W H → Option (Db St W H)
  | [], db => some db
  | f :: fs, db => (e.step q db (f db)).bind (e.run q fs)

def commit (db : Db St W H) (r : Option (Db St W H)) : Db St W H := r.getD db

/-- The guards a log entry passed under request `q`. -/
def Eng.passed (e : Eng St W H) (q : Req) (x : Option W × St × W) : Prop :=
  e.c.scope q x.2.2 = true ∧ e.c.rule q x.1 x.2.1 x.2.2 = true ∧ e.c.hook q x.2.1 x.2.2 = true ∧
    e.c.strict x.2.1 x.2.2 = true

/-- What a Do under `q` leaves from `db` to `db'`: the new entries `new`, the resources moved along exactly them, the
outbox grown by exactly their rows, each entry judged with `q` in the state it was applied to. -/
def Eng.Leaves (e : Eng St W H) (q : Req) (db db' : Db St W H) (new : Log St W) : Prop :=
  db'.log = db.log ++ new ∧ Chain e.c.apply db.res new db'.res ∧ db'.out = db.out ++ rowsOf e.hs e.sel q new ∧
    ∀ x ∈ new, e.passed q x

/-- Rule: "every resource write a committed Do leaves, outer or Hook-inner, passed scope, rule, hook and Strict for
the Do's authority in the state it was applied to": the resources moved from the Do's snapshot along exactly the new
log entries, each judged with the Do's request in the state just before it; the outbox grew by exactly their rows. -/
theorem do_within_authority (e : Eng St W H) (q : Req) :
    ∀ (fn : Fn St W H) (db db' : Db St W H), e.run q fn db = some db' → ∃ new, e.Leaves q db db' new := by
  intro fn
  induction fn with
  | nil =>
    intro db db' h; simp only [Eng.run, Option.some.injEq] at h; subst h
    exact ⟨[], by simp, by simp [Chain], by simp [rowsOf], by simp⟩
  | cons f fs ih =>
    intro db db' h
    simp only [Eng.run] at h
    cases hs : e.step q db (f db) with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨n2, hl2, hc2, ho2, hg2⟩ := ih mid db' h
      cases hf : f db with
      | write w =>
        rw [hf] at hs
        simp only [Eng.step, Eng.write, Option.map_eq_some_iff] at hs
        obtain ⟨⟨s1, l1⟩, hx, rfl⟩ := hs
        refine ⟨l1 ++ n2, by simp [hl2], chain_append _ _ _ _ s1 _ (exec_chain _ _ _ _ _ _ _ _ hx) hc2,
          by simp [ho2, rowsOf_append], ?_⟩
        intro x hx'
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact writer_within_scope _ _ _ _ _ _ _ _ hx x hx'
        · exact hg2 x hx'
      | priv r =>
        rw [hf] at hs; simp only [Eng.step, Option.some.injEq] at hs; subst hs
        exact ⟨n2, hl2, hc2, ho2, hg2⟩
      | fail => rw [hf] at hs; simp [Eng.step] at hs
      | nested => rw [hf] at hs; simp [Eng.step] at hs

/-- Rule: "the decision is read in the write's snapshot": when the rule reads the policy in force in a state, every
write a committed Do leaves passed the policy in force in the state it was applied to, and that state is the Do's
snapshot with the Do's earlier writes applied (`Chain`). -/
theorem judge_in_write_snapshot {P : Type} (judge : Req → P → Option W → St → W → Bool) (pol : St → P)
    (e : Eng St W H) (he : ∀ q via s w, e.c.rule q via s w = judge q (pol s) via s w)
    (q : Req) (fn : Fn St W H) (db db' : Db St W H) (h : e.run q fn db = some db') :
    ∃ new, db'.log = db.log ++ new ∧ Chain e.c.apply db.res new db'.res ∧
      ∀ x ∈ new, judge q (pol x.2.1) x.1 x.2.1 x.2.2 = true := by
  obtain ⟨new, hl, hc, -, hg⟩ := do_within_authority e q fn db db' h
  exact ⟨new, hl, hc, fun x hx => (he q x.1 x.2.1 x.2.2) ▸ (hg x hx).2.1⟩

/-- Rule: "one refusal or error, and no resource write, no private write, no outbox row is committed": a step that
fails after any prefix voids the run whatever `fn` does after it, and the commit keeps the store as it was. -/
theorem do_all_or_nothing (e : Eng St W H) (q : Req) (pre post : Fn St W H) (f : Db St W H → Step W)
    (db mid : Db St W H) (hpre : e.run q pre db = some mid) (hf : e.step q mid (f mid) = none) :
    e.run q (pre ++ f :: post) db = none ∧ commit db (e.run q (pre ++ f :: post) db) = db := by
  have : ∀ (pre : Fn St W H) db, e.run q pre db = some mid → e.run q (pre ++ f :: post) db = none := by
    intro pre
    induction pre with
    | nil => intro db h; simp only [Eng.run, Option.some.injEq] at h; subst h; simp [Eng.run, hf]
    | cons g gs ih =>
      intro db h
      simp only [Eng.run, List.cons_append] at h ⊢
      cases hs : e.step q db (g db) with
      | none => rfl
      | some m => simp only [hs, Option.bind_some] at h ⊢; exact ih m h
  have hn := this pre db hpre
  exact ⟨hn, by simp [commit, hn]⟩

/-- A write step fails exactly when the engine refuses it (scope, rule, Hook, Strict, an inner write, the depth). -/
theorem refused_write_fails (e : Eng St W H) (q : Req) (db : Db St W H) (w : W) :
    e.step q db (.write w) = none ↔ exec (e.c.of q) e.depth 0 none db.res w = none := by
  simp [Eng.step, Eng.write]

/-- `Allowed` asked inside `fn`, as Go's (allowed.go: "executes nothing"): the scope and the rules on the store as it
is at that point, not the Hook, Strict or inner writes; a Bool, so it writes nothing. Not a dry run. -/
def Eng.allowed (e : Eng St W H) (q : Req) (db : Db St W H) (w : W) : Bool :=
  e.c.scope q w && e.c.rule q none db.res w

/-- Rule (G5): "an Allowed inside fn answers as the rules do on the Do's snapshot": a write that would pass at that
point of the Do (scope, rules, Hook, Strict, inner writes) was answered yes there. The converse fails
(`ask_hook_refuses`). -/
theorem allowed_in_do (e : Eng St W H) (q : Req) (db : Db St W H) (w : W)
    (h : (e.step q db (.write w)).isSome = true) : e.allowed q db w = true := by
  simp only [Eng.step, Eng.write, Option.isSome_map] at h
  obtain ⟨⟨s', l⟩, hx⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨rest, rfl, -⟩ := exec_via _ _ _ _ _ _ _ _ hx
  have hp := writer_within_scope _ _ _ _ _ _ _ _ hx _ List.mem_cons_self
  simp only [Eng.allowed, Bool.and_eq_true]
  exact ⟨hp.1, hp.2.1⟩

/-- Each step committing by itself (a private write outside the Do's transaction); a refused step is dropped. -/
def Eng.runAuto (e : Eng St W H) (q : Req) : Fn St W H → Db St W H → Db St W H
  | [], db => db
  | f :: fs, db => e.runAuto q fs ((e.step q db (f db)).getD db)

/-! ### Reruns (18.19: the retry contract) -/

/-- A PostgreSQL error code: 40001 or 40P01 (`serial`), 23505 or 23P01 (`unique`), 25P02 (`aborted`), any other
(`other n`: 23514, 22012, ...). -/
inductive PgCode
  | serial
  | unique
  | aborted
  | other (n : Nat)
deriving DecidableEq

/-- The codes `Run`'s switch (`store.go:300-319`, unchanged) reruns: 40001/40P01 within the budget, 23505/23P01 once.
The per-code budget is the length of the attempt list, not modelled per code. -/
def PgCode.reruns : PgCode → Bool
  | .serial | .unique => true
  | _ => false

/-- What `fn` returned: nil, a statement's `PgError`, or the module's own error (no `PgError`). -/
inductive FnRet
  | ok
  | pg (c : PgCode)
  | own (n : Nat)
deriving DecidableEq

/-- `Run`'s answer for one attempt: committed, a `PgError`, the module's own error, or `pgx.ErrTxCommitRollback`. -/
inductive RunAns
  | commit
  | pg (c : PgCode)
  | own (n : Nat)
  | commitRollback
deriving DecidableEq

def RunAns.reruns : RunAns → Bool
  | .pg c => c.reruns
  | _ => false

/-- A statement of an attempt as fn issues it: one that succeeds alone, one that fails alone with `c`, or
`ROLLBACK TO SAVEPOINT` (`recover`), which succeeds and ends the aborted state. -/
inductive Stmt
  | ok
  | err (c : PgCode)
  | recover
deriving DecidableEq

/-- PostgreSQL's answers to an attempt's statements (`none` = no error), from the aborted flag: while aborted every
statement but `recover` answers 25P02; an error aborts. -/
def trace : Bool → List Stmt → List (Option PgCode)
  | _, [] => []
  | _, .recover :: t => none :: trace false t
  | false, .ok :: t => none :: trace false t
  | false, .err c :: t => some c :: trace true t
  | true, _ :: t => some .aborted :: trace true t

/-- Whether the attempt is aborted after its statements: then COMMIT answers a rollback. -/
def aborts : Bool → List Stmt → Bool
  | b, [] => b
  | _, .recover :: t => aborts false t
  | b, .ok :: t => aborts b t
  | _, .err _ :: t => aborts true t

/-- What `keepFirst` keeps (amended part A): the latest `PgError` of the attempt that is not 25P02 (one atomic Store
per error; a 25P02 is never kept). When the attempt is aborted at its end, it is the error that aborted it. -/
def kept (raw : List Stmt) : Option PgCode :=
  (((trace false raw).filterMap id).filter fun c => !decide (c = .aborted)).getLast?

/-- Today's rule (the mutant), and `Run`'s `err` before part B: what `fn` returned; on nil, COMMIT's answer. -/
def oldAnswer (raw : List Stmt) : FnRet → RunAns
  | .ok => if aborts false raw then .commitRollback else .commit
  | .pg c => .pg c
  | .own n => .own n

/-- PostgreSQL committed the attempt: fn returned nil and COMMIT succeeded. -/
def pgCommits (raw : List Stmt) (r : FnRet) : Bool := decide (oldAnswer raw r = .commit)

/-- Part B (`store.go:291-297`, amended): only when `err != nil`; with a kept error `f`, the answer is replaced by `f`
when it is 25P02, or carries no `PgError` and is `ErrTxCommitRollback` or `f` is 40001/40P01. -/
def replaced (f : PgCode) : RunAns → Bool
  | .pg .aborted => true
  | .commitRollback => true
  | .own _ => decide (f = .serial)
  | _ => false

/-- The approved part B read literally: a nil `err` "carries no PgError" too, so it is replaced after a 40001. -/
def litReplaced (f : PgCode) : RunAns → Bool
  | .commit => decide (f = .serial)
  | a => replaced f a

/-- Part B with the replacement rule `rep`, on the kept error. -/
def classify (rep : PgCode → RunAns → Bool) (raw : List Stmt) (r : FnRet) : RunAns :=
  match kept raw with
  | some f => if rep f (oldAnswer raw r) then .pg f else oldAnswer raw r
  | none => oldAnswer raw r

/-- The attempt is classified by the error that aborted it (the latest that is not 25P02). -/
def runAnswer : List Stmt → FnRet → RunAns := classify replaced

/-- An attempt: others' commits before it (`o`), its statements as fn issued them, what `fn` returned. -/
abbrev Att (St W H : Type) := (Db St W H → Db St W H) × List Stmt × FnRet

/-- What PostgreSQL leaves of one attempt after others' commits `o`: its run when it committed, else nothing. -/
def Eng.attempt (e : Eng St W H) (q : Req) (fn : Fn St W H) (o : Db St W H → Db St W H) (t : List Stmt) (r : FnRet)
    (db : Db St W H) : Db St W H :=
  if pgCommits t r then commit (o db) (e.run q fn (o db)) else o db

/-- Reruns under the classifier `cls`: before each attempt others commit; PostgreSQL commits the attempt or not,
whatever `Run` answers; the answer reruns it or ends the Do. Out of budget: nothing. -/
def Eng.retryBy (cls : List Stmt → FnRet → RunAns) (e : Eng St W H) (q : Req) (fn : Fn St W H) :
    List (Att St W H) → Db St W H → Db St W H
  | [], db => db
  | (o, t, r) :: as, db =>
    if (cls t r).reruns then e.retryBy cls q fn as (e.attempt q fn o t r db) else e.attempt q fn o t r db

/-- `Run` (18.19): each attempt classified by the error that aborted it. -/
def Eng.retry (e : Eng St W H) : Req → Fn St W H → List (Att St W H) → Db St W H → Db St W H :=
  e.retryBy runAnswer

/-- The others' commits alone. -/
def others (as : List (Att St W H)) (db : Db St W H) : Db St W H :=
  as.foldl (fun d a => a.1 d) db

/-- Rule (18.19, amended part B, R4): "an attempt PostgreSQL committed is committed once": when fn returned nil and
COMMIT succeeded, `Run` answers commit whatever `keepFirst` holds (a 40001 recovered by `ROLLBACK TO SAVEPOINT`
included), and the Do ends with that one run. Control: `litReplaced` in `classify_by_return`. -/
theorem committed_never_rerun (e : Eng St W H) (q : Req) (fn : Fn St W H) (o : Db St W H → Db St W H)
    (raw : List Stmt) (r : FnRet) (as : List (Att St W H)) (db : Db St W H) (hc : pgCommits raw r = true) :
    runAnswer raw r = .commit ∧ e.retry q fn ((o, raw, r) :: as) db = commit (o db) (e.run q fn (o db)) := by
  have ho : oldAnswer raw r = .commit := by simpa [pgCommits] using hc
  have ha : runAnswer raw r = .commit := by
    simp only [runAnswer, classify, ho]
    cases kept raw <;> simp [replaced]
  exact ⟨ha, by simp [Eng.retry, Eng.retryBy, ha, RunAns.reruns, Eng.attempt, hc]⟩

/-- Rule: "a rerun after 40001 leaves the messages of the final run only, one per write per selecting handler, the
same as the API write of the same request". The store after the reruns is a state `s` the others' commits reached
alone, either unchanged by the Do or with ONE run of it (`Leaves`: its entries, its chain, exactly its rows), each
row carrying the Do's request; and a one-write `fn` runs the API's write. -/
theorem do_outbox_once (e : Eng St W H) (q : Req) (fn : Fn St W H) :
    (∀ (as : List (Att St W H)) (db : Db St W H), ∃ k, ∃ s, s = others (as.take k) db ∧
      (e.retry q fn as db = s ∨ ∃ new, e.run q fn s = some (e.retry q fn as db) ∧
        e.Leaves q s (e.retry q fn as db) new ∧ ∀ x ∈ rowsOf e.hs e.sel q new, x.req = q)) ∧
    (∀ w s, e.run q [fun _ => .write w] s = e.write q s w) := by
  refine ⟨fun as => ?_, fun w s => ?_⟩
  · induction as with
    | nil => intro db; exact ⟨0, db, by simp [others], .inl rfl⟩
    | cons a as ih =>
      intro db
      obtain ⟨o, t, r⟩ := a
      by_cases hre : (runAnswer t r).reruns = true
      · have hpc : pgCommits t r = false := by
          cases h : pgCommits t r
          · rfl
          · simp [(committed_never_rerun e q fn o t r as db h).1, RunAns.reruns] at hre
        obtain ⟨k, s, hs, hr⟩ := ih (o db)
        refine ⟨k + 1, s, by simp [hs, others], ?_⟩
        have hstep : e.retry q fn ((o, t, r) :: as) db = e.retry q fn as (o db) := by
          simp [Eng.retry, Eng.retryBy, hre, Eng.attempt, hpc]
        rw [hstep]; exact hr
      · refine ⟨1, o db, by simp [others], ?_⟩
        have hstep : e.retry q fn ((o, t, r) :: as) db = e.attempt q fn o t r db := by
          simp [Eng.retry, Eng.retryBy, hre]
        rw [hstep]
        by_cases hpc : pgCommits t r = true
        · simp only [Eng.attempt, hpc, ite_true, commit]
          cases hr : e.run q fn (o db) with
          | none => exact .inl rfl
          | some d =>
            obtain ⟨new, hL⟩ := do_within_authority e q fn (o db) d hr
            exact .inr ⟨new, rfl, hL, rows_carry_request _ _ _ _⟩
        · left; simp [Eng.attempt, hpc]
  · simp [Eng.run, Eng.step]

/-- Rule (18.19, test (a), (c) and `TestASwallowedSerializationFailureIsRetried`): "a 40001 or 40P01 that fn swallowed
is retried": when `Run`'s err is not nil (`hc`) and the error that aborted the attempt is 40001, whatever fn returns
(nil, its own error, the 40001 itself, a later 25P02: `hr`) the answer is that 40001, and the Do reruns with nothing
of the attempt. A `PgError` fn returns from an earlier error it recovered from by a savepoint is fn's answer
(`replaced` keeps any code but 25P02), outside this law. -/
theorem swallowed_serial_retried (e : Eng St W H) (q : Req) (fn : Fn St W H) (o : Db St W H → Db St W H)
    (raw : List Stmt) (r : FnRet) (as : List (Att St W H)) (db : Db St W H)
    (hr : ∀ c, r = .pg c → c = .serial ∨ c = .aborted) (hk : kept raw = some .serial)
    (hc : pgCommits raw r = false) :
    runAnswer raw r = .pg .serial ∧ e.retry q fn ((o, raw, r) :: as) db = e.retry q fn as (o db) := by
  have ha : runAnswer raw r = .pg .serial := by
    simp only [runAnswer, classify, hk]
    cases r with
    | ok =>
      have : oldAnswer raw .ok = .commitRollback := by
        cases h : aborts false raw <;> simp_all [pgCommits, oldAnswer]
      simp [this, replaced]
    | own n => simp [oldAnswer, replaced]
    | pg c => rcases hr c rfl with rfl | rfl <;> simp [oldAnswer, replaced]
  exact ⟨ha, by simp [Eng.retry, Eng.retryBy, ha, RunAns.reruns, PgCode.reruns, Eng.attempt, hc]⟩

/-- Rule (18.19, test (b)): "a causeless answer is replaced by the error that aborted the attempt": when COMMIT
answers `ErrTxCommitRollback` (fn returned nil on an aborted attempt) or fn returns a 25P02, the answer is the kept
error `f`; the Do reruns only when `f` is a rerun code, else it ends with `f`; nothing of the attempt is kept. -/
theorem causeless_answer_replaced (e : Eng St W H) (q : Req) (fn : Fn St W H) (o : Db St W H → Db St W H)
    (raw : List Stmt) (r : FnRet) (as : List (Att St W H)) (db : Db St W H) (f : PgCode)
    (hc : oldAnswer raw r = .commitRollback ∨ r = .pg .aborted) (hf : kept raw = some f) :
    runAnswer raw r = .pg f ∧
      e.retry q fn ((o, raw, r) :: as) db = if f.reruns then e.retry q fn as (o db) else o db := by
  have ho : oldAnswer raw r = .commitRollback ∨ oldAnswer raw r = .pg .aborted := by
    rcases hc with h | rfl
    · exact .inl h
    · exact .inr rfl
  have hpc : pgCommits raw r = false := by rcases ho with h | h <;> simp [pgCommits, h]
  have ha : runAnswer raw r = .pg f := by
    simp only [runAnswer, classify, hf]
    rcases ho with h | h <;> simp [h, replaced]
  refine ⟨ha, ?_⟩
  cases hfr : f.reruns <;> simp [Eng.retry, Eng.retryBy, ha, RunAns.reruns, hfr, Eng.attempt, hpc]

/-- Rule (18.19, test (d), owner question 1): "a module's own error that is not a retry is kept": when fn returns its
own error (`errors.As(err, *pgconn.PgError)` fails) and the kept error is not 40001/40P01 (none, a 23505 the module
mapped, a 22012), the answer is fn's error, and the Do ends with nothing of the attempt. With a kept 40001:
`swallowed_serial_retried`. -/
theorem own_error_kept (e : Eng St W H) (q : Req) (fn : Fn St W H) (o : Db St W H → Db St W H)
    (raw : List Stmt) (n : Nat) (as : List (Att St W H)) (db : Db St W H)
    (hk : kept raw ≠ some .serial) :
    runAnswer raw (.own n) = .own n ∧ e.retry q fn ((o, raw, .own n) :: as) db = o db := by
  have ha : runAnswer raw (.own n) = .own n := by
    simp only [runAnswer, classify]
    cases h : kept raw with
    | none => rfl
    | some f =>
      have : f ≠ .serial := fun h' => hk (h ▸ h' ▸ rfl)
      simp [oldAnswer, replaced, this]
  exact ⟨ha, by simp [Eng.retry, Eng.retryBy, ha, RunAns.reruns, Eng.attempt, pgCommits, oldAnswer]⟩

/-- Messages written outside the transaction: an aborted attempt's rows are kept. -/
def Eng.retryLeak (e : Eng St W H) (q : Req) (fn : Fn St W H) : List (Att St W H) → Db St W H → Db St W H
  | [], db => db
  | (o, t, r) :: as, db =>
    if (runAnswer t r).reruns then
      e.retryLeak q fn as { o db with out := (o db).out ++ ((e.run q fn (o db)).map fun d => d.out.drop (o db).out.length).getD [] }
    else e.attempt q fn o t r db

/-- Today's raw write (`UPDATE oauth_grants` in `withdrawGrant`): applied with no guard and no outbox row. -/
def rawWrite (e : Eng St W H) (db : Db St W H) (w : W) : Db St W H := { db with res := e.c.apply db.res w }

/-- Today's bridge: `Allowed` answers on its snapshot `ask`, then the module writes raw SQL on `now`. -/
def askThenWrite (e : Eng St W H) (q : Req) (ask now : Db St W H) (w : W) : Option (Db St W H) :=
  if e.c.rule q none ask.res w then some (rawWrite e now w) else none

end Do

/-! ## The grants: non-vacuity and controls -/

/-- (policy version, grants as (owner, live)). A write `i < 100` withdraws grant `i`; the write `100` activates the
deny-all version 1. Version 0 lets a person withdraw their own live grant and the module 7 any live grant, and lets
anyone activate; version 1 refuses all. The Hook of an activation lets it in only under module 7's private key (the
`mintingKey` pattern). One handler selects every write. -/
abbrev GSt := Nat × List (Nat × Bool)

def gJudge (q : Req) (v : Nat) (_ : Option Nat) (s : GSt) (i : Nat) : Bool :=
  decide (v = 0) && if i = 100 then true else match s.2[i]? with
    | some (o, true) => decide (q.actor = some o) || decide (q.handler = some 7)
    | _ => false

def gEng : Eng GSt Nat Nat where
  c := { scope := fun _ _ => true, rule := fun q via s i => gJudge q s.1 via s i,
         hook := fun q _ i => decide (i ≠ 100) || decide (q.key = some 7), strict := fun _ _ => true,
         apply := fun s i => if i = 100 then (1, s.2) else (s.1, s.2.set i ((s.2[i]?.map Prod.fst).getD 0, false)),
         inner := fun _ _ => [] }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

def g0 (v : Nat) : Db GSt Nat Nat := ⟨(v, [(10, true), (11, true)]), [], [], []⟩

/-- Non-vacuity: "a person withdraws their own grant; the same through an unregistered name is refused". Alice (10)
withdraws grant 0, leaving one outbox row with her request; grant 1 (owner 11) is refused to her; the module 7
withdraws it; a handle for an unregistered name 8 builds nothing; the service key is refused. -/
theorem withdraw_witness :
    build reg 5 (.asPrin alice) = some qA ∧
    (gEng.run qA [fun _ => .write 0] (g0 0)).map (fun d => (d.res, d.out)) =
      some ((0, [(10, false), (11, true)]), [⟨0, qA, 0⟩]) ∧
    gEng.run qA [fun _ => .write 1] (g0 0) = none ∧
    build reg 5 (.asModule idH) = some qM ∧
    (gEng.run qM [fun _ => .write 1] (g0 0)).map (fun d => d.out) = some [⟨0, qM, 1⟩] ∧
    build reg 5 (.asModule ⟨8, 1⟩) = none ∧
    build reg 5 (.api key []) = some qK ∧ gEng.run qK [fun _ => .write 1] (g0 0) = none := by
  decide

/-- Control (the guards): "today's UPDATE oauth_grants commits what the rows refuse": under the deny-all version the
raw write withdraws grant 0 while the Do refuses it; under the allowing version the raw write leaves no outbox row,
the Do one. -/
theorem raw_write_skips_guards :
    (rawWrite gEng (g0 1) 0).res = (1, [(10, false), (11, true)]) ∧ gEng.run qA [fun _ => .write 0] (g0 1) = none ∧
    (rawWrite gEng (g0 0) 0).out = [] ∧
      (gEng.run qA [fun _ => .write 0] (g0 0)).map Db.out = some [⟨0, qA, 0⟩] := by
  decide

/-- Control (the snapshot): "Allowed on one snapshot, write on a later one: a version activated between them is
skipped": Alice is allowed under version 0, the deny-all version 1 is activated, the raw write commits; the Do on the
later snapshot refuses. -/
theorem ask_then_write_stale :
    (askThenWrite gEng qA (g0 0) (g0 1) 0).map (·.res) = some (1, [(10, false), (11, true)]) ∧
    gEng.run qA [fun _ => .write 0] (g0 1) = none := by
  decide

/-- A write judged and logged on the snapshot `ask`, applied on `now` (VERDICT-g1-L1 E-A). -/
def stale (ask now : Db GSt Nat Nat) (q : Req) (w : Nat) : Option (Db GSt Nat Nat) :=
  if gEng.c.rule q none ask.res w then
    some { now with res := gEng.c.apply now.res w, log := now.log ++ [(none, ask.res, w)],
                    out := now.out ++ rowsOf gEng.hs gEng.sel q [((none : Option Nat), ask.res, w)] }
  else none

/-- Control that FAILS the law (the snapshot): the stale write commits under the deny-all version; its log entry
passed the judge of the state it records, but no `new` makes it a Do's `Leaves`: the recorded state is not the state
it was applied to. -/
theorem stale_write_fails_law :
    ∃ d, stale (g0 0) (g0 1) qA 0 = some d ∧ d.res = (1, [(10, false), (11, true)]) ∧
      (∀ x ∈ d.log, gJudge qA (x.2.1).1 x.1 x.2.1 x.2.2 = true) ∧ ¬ ∃ new, gEng.Leaves qA (g0 1) d new := by
  refine ⟨_, rfl, by decide, by decide, ?_⟩
  rintro ⟨new, hl, hc, -⟩
  simp only [g0, List.nil_append] at hl
  subst hl
  simp [Chain, g0] at hc

/-- Control that FAILS the law (the log): resources changed with no log entry (a `tx.SQL()` write on a declared
table, VERDICT-g1-L1 E-B) are no Do's `Leaves`. -/
theorem res_without_log_fails_law :
    ¬ ∃ new, gEng.Leaves qA (g0 1) { g0 1 with res := (1, [(10, false), (11, true)]) } new := by
  rintro ⟨new, hl, hc, -⟩
  simp only [g0, List.nil_append] at hl
  subst hl
  simp [Chain, g0] at hc

/-- Witness (G6, G7): the activation's Hook refuses a public request and lets in Alice's `As(p)` inside module 7's
code (its private key); a version the Do activates decides the Do's later write: Alice's own withdrawal, allowed
alone, is refused after it. -/
theorem own_activation_decides :
    build reg 5 (.asPrinIn idH alice) = some qAk ∧
    gEng.run qA [fun _ => .write 100] (g0 0) = none ∧
    (gEng.run qAk [fun _ => .write 100] (g0 0)).map (·.res.1) = some 1 ∧
    (gEng.run qAk [fun _ => .write 0] (g0 0)).isSome = true ∧
    gEng.run qAk [fun _ => .write 100, fun _ => .write 0] (g0 0) = none := by
  decide

/-- Witness (G5): Alice asks whether she may withdraw grant 1 (another's), is told no, writes a private row instead,
and the Do commits; asked after her own activation of the deny-all version, the question about her own grant 0 is
answered no on the Do's snapshot, though it was yes before. -/
theorem ask_before_write :
    (gEng.run qA [fun db => if gEng.allowed qA db 1 then .write 1 else .priv 0] (g0 0)).map (·.priv) = some [0] ∧
    gEng.allowed qAk (g0 0) 0 = true ∧
    (gEng.run qAk [fun _ => .write 100, fun db => if gEng.allowed qAk db 0 then .write 0 else .priv 0] (g0 0)).map
      (fun d => (d.res, d.priv)) = some ((1, [(10, true), (11, true)]), [0]) := by
  decide

/-- Control (not a dry run): "Allowed says yes and the Hook refuses": Alice's public request asks whether she may
activate (write 100); the rules say yes, the activation's Hook refuses her (no module key), and a Do that writes
after that yes fails whole, its earlier private row included. The full engine (second conjunct) says no. -/
theorem ask_hook_refuses :
    gEng.allowed qA (g0 0) 100 = true ∧ (gEng.step qA (g0 0) (.write 100)).isSome = false ∧
    gEng.run qA [fun _ => .priv 9, fun db => if gEng.allowed qA db 100 then .write 100 else .priv 0] (g0 0) = none := by
  decide

/-- Control (one transaction): "each step committing by itself keeps a private row written before a refusal": the
module writes private row 9, then Alice's write of grant 1 is refused; auto-commit keeps row 9, the Do keeps
nothing. -/
theorem autocommit_keeps_private :
    (gEng.runAuto qA [fun _ => .priv 9, fun _ => .write 1] (g0 0)).priv = [9] ∧
    gEng.run qA [fun _ => .priv 9, fun _ => .write 1] (g0 0) = none ∧
    commit (g0 0) (gEng.run qA [fun _ => .priv 9, fun _ => .write 1] (g0 0)) = g0 0 := by
  decide

/-- Control (the outbox in the transaction): "messages kept from an aborted attempt": one 40001, then a commit,
leaves two rows for Alice's one write; with the outbox in the transaction, one. -/
theorem outbox_outside_tx :
    (gEng.retryLeak qA [fun _ => .write 0] [(id, [.err .serial], .pg .serial), (id, [], .ok)] (g0 0)).out =
      [⟨0, qA, 0⟩, ⟨0, qA, 0⟩] ∧
    (gEng.retry qA [fun _ => .write 0] [(id, [.err .serial], .pg .serial), (id, [], .ok)] (g0 0)).out =
      [⟨0, qA, 0⟩] := by
  decide

/-- Another transaction commits private row 5 between two attempts. -/
def oth (d : Db GSt Nat Nat) : Db GSt Nat Nat := { d with priv := d.priv ++ [5] }

/-- Alice's withdrawal of grant 0 committed once, by the attempt after `oth`: the grant ended, one log entry, the
other transaction's row 5, one outbox row. An attempt committed before `oth` leaves no row 5. -/
def gRerun : Db GSt Nat Nat :=
  ⟨(0, [(10, false), (11, true)]), [(none, (0, [(10, true), (11, true)]), 0)], [5], [⟨0, qA, 0⟩]⟩

/-- The savepoint attempt: SAVEPOINT s; SELECT once() (40001); ROLLBACK TO SAVEPOINT s; INSERT. -/
def spRaw : List Stmt := [.ok, .err .serial, .recover, .ok]

/-- Witness (18.19, the Go tests of design section 5 and the amendment), a second attempt after `oth` in the budget:
`TestASwallowedSerializationFailureIsRetried` (40001 swallowed, fn nil): answer 40001, rerun, committed after `oth`;
(a) a swallowed 40001, a later 25P02 returned: the same; (b) a swallowed 23514, fn nil: answer 23514, nothing
committed, no rerun; (c) a swallowed 40001, fn's own error: answer 40001, rerun, committed after `oth`; (d) a
swallowed 22012, fn's own error: kept, nothing committed; (d') a 23505 the module maps to its own error: kept, not
rerun; the savepoint test (fn inserts private row 0 and returns nil after a recovered 40001): commit, fn ran once, one
row; the latest error decides: a recovered 23505 then a swallowed 40001 answers 40001. -/
theorem retry_contract_witness :
    runAnswer [.err .serial] .ok = .pg .serial ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err .serial], .ok), (oth, [.ok], .ok)] (g0 0) = gRerun ∧
    runAnswer [.err .serial, .ok] (.pg .aborted) = .pg .serial ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err .serial, .ok], .pg .aborted), (oth, [.ok, .ok], .ok)] (g0 0) =
      gRerun ∧
    runAnswer [.err (.other 23514)] .ok = .pg (.other 23514) ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err (.other 23514)], .ok), (oth, [], .ok)] (g0 0) = g0 0 ∧
    runAnswer [.err .serial] (.own 1) = .pg .serial ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err .serial], .own 1), (oth, [], .ok)] (g0 0) = gRerun ∧
    runAnswer [.err (.other 22012)] (.own 1) = .own 1 ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err (.other 22012)], .own 1), (oth, [], .ok)] (g0 0) = g0 0 ∧
    runAnswer [.err .unique] (.own 1) = .own 1 ∧
    gEng.retry qA [fun _ => .write 0] [(id, [.err .unique], .own 1), (oth, [], .ok)] (g0 0) = g0 0 ∧
    runAnswer spRaw .ok = .commit ∧
    (gEng.retry qA [fun _ => .priv 0] [(id, spRaw, .ok), (oth, spRaw, .ok)] (g0 0)).priv = [0] ∧
    runAnswer [.err .unique, .recover, .err .serial] .ok = .pg .serial := by
  and_intros <;> decide

/-- Control, three mutants on the same attempts. Today's rule (classify by fn's return, `oldAnswer`): the swallowed
40001 with nil ends as `ErrTxCommitRollback`, neither rerun nor committed, (a) as 25P02, (c) as fn's error, none
rerun (fail `swallowed_serial_retried`); (b) ends as `ErrTxCommitRollback`, not 23514 (fails
`causeless_answer_replaced`). The approved part B read literally (`litReplaced`, a nil err replaced): the savepoint
attempt PostgreSQL committed is answered 40001 and rerun, fn's row written twice with the other's between (fails
`committed_never_rerun`). The first error always wins (question 1's rejected rival): (d) answers 22012, and the
mapped 23505 is rerun and committed (fail `own_error_kept`). -/
theorem classify_by_return :
    oldAnswer [.err .serial] .ok = .commitRollback ∧
    gEng.retryBy oldAnswer qA [fun _ => .write 0] [(id, [.err .serial], .ok), (oth, [.ok], .ok)] (g0 0) = g0 0 ∧
    oldAnswer [.err .serial, .ok] (.pg .aborted) = .pg .aborted ∧
    gEng.retryBy oldAnswer qA [fun _ => .write 0]
      [(id, [.err .serial, .ok], .pg .aborted), (oth, [.ok, .ok], .ok)] (g0 0) = g0 0 ∧
    oldAnswer [.err (.other 23514)] .ok = .commitRollback ∧
    gEng.retryBy oldAnswer qA [fun _ => .write 0] [(id, [.err .serial], .own 1), (oth, [], .ok)] (g0 0) = g0 0 ∧
    classify litReplaced spRaw .ok = .pg .serial ∧
    (gEng.retryBy (classify litReplaced) qA [fun _ => .priv 0] [(id, spRaw, .ok), (oth, spRaw, .ok)] (g0 0)).priv =
      [0, 5, 0] ∧
    classify (fun _ a => decide (a ≠ .commit)) [.err (.other 22012)] (.own 1) = .pg (.other 22012) ∧
    gEng.retryBy (classify fun _ a => decide (a ≠ .commit)) qA [fun _ => .write 0]
      [(id, [.err .unique], .own 1), (oth, [], .ok)] (g0 0) = gRerun := by
  and_intros <;> decide

/-! ## F7: a Hook's inner write inside a module's Do is judged as the module, per resource and op (G1 L2) -/

section F7

variable {St W H : Type}

/-- A row the app writes: the resource, the op, and its atom on the request. -/
abbrev MRow := Nat × Nat × Atom

/-- Rows judged per resource AND op (docs/policy.md, docs/identity.md: a module's rows name the resource and the op,
never `$request.handler` alone): a write passes when a row of its own resource and op holds for the request. -/
def byRows (res op : W → Nat) (rows : List MRow) (q : Req) (w : W) : Bool :=
  rows.any fun r => decide (r.1 = res w) && decide (r.2.1 = op w) && r.2.2.holds q

theorem goAll_none_of_mem (f : St → W → Option (St × Log St W)) (w' : W) (hf : ∀ s, f s w' = none) :
    ∀ (ws : List W) s, w' ∈ ws → goAll f s ws = none := by
  intro ws; induction ws with
  | nil => intro s h; cases h
  | cons v vs ih =>
    intro s h; simp only [goAll]
    rcases List.mem_cons.1 h with rfl | h
    · simp [hf]
    · cases hv : f s v with
      | none => rfl
      | some p => simp [ih p.1 h]

/-- Rule (lead ruling F7 on VERDICT-g1-core-diff, qualifying the spec F1 ruling): "a Hook's Writer write inside an
AsModule Do is admitted only by the module's row for that resource and op; with no such row it is refused, never
admitted by another resource's row". With rows judged per resource and op: every write a committed Do leaves, a Hook's
inner write included (a third party's Hook of another resource too), was let in by a row of ITS OWN resource and op
whose atom holds for the Do's request (`AsModule`'s: its `handler`, `internal`); and a write whose Hook asks for an
inner write that no row of that write's resource and op lets in is refused whole, its own row notwithstanding. -/
theorem hook_inner_write_judged_as_module (e : Eng St W H) (res op : W → Nat) (rows : List MRow) (q : Req)
    (he : ∀ via s w, e.c.rule q via s w = byRows res op rows q w) :
    (∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ x ∈ new, ∃ row ∈ rows, row.1 = res x.2.2 ∧ row.2.1 = op x.2.2 ∧ row.2.2.holds q = true) ∧
    (∀ db w w', w' ∈ e.c.inner db.res w →
      (∀ row ∈ rows, row.1 = res w' → row.2.1 = op w' → row.2.2.holds q = false) →
      e.step q db (.write w) = none) := by
  refine ⟨fun fn db db' h => ?_, fun db w w' hm hno => ?_⟩
  · obtain ⟨new, hL⟩ := do_within_authority e q fn db db' h
    refine ⟨new, hL, fun x hx => ?_⟩
    have hr := (hL.2.2.2 x hx).2.1
    rw [he] at hr
    simp only [byRows, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨row, hrow, ⟨h1, h2⟩, h3⟩ := hr
    exact ⟨row, hrow, h1, h2, h3⟩
  · have hrule : byRows res op rows q w' = false := by
      simp only [byRows, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro row hrow h12; simp [hno row hrow h12.1 h12.2]
    have hf : ∀ n s, exec (e.c.of q) n 0 (some w) s w' = none := by
      intro n s; cases n with
      | zero => rfl
      | succ n =>
        have hok : (e.c.of q).ok 0 (some w) s w' = false := by
          simp only [Cfg.ok, ECfg.of, he, hrule, Bool.and_false, Bool.false_and]
        simp only [exec, hok]; rfl
    simp only [Eng.step, Eng.write, Option.map_eq_none_iff]
    cases hd : e.depth with
    | zero => rfl
    | succ n =>
      simp only [exec]
      split
      · simp only [Option.map_eq_none_iff]
        exact goAll_none_of_mem _ w' (hf n) _ _ hm
      · rfl

/-- The witness's writes: `10 * resource + op`. Resource 1 = `oauth_clients`, 2 = `oauth_grants`, 3 a third party's
resource, 4 another; op 0 = delete, 1 = create. A client delete's Hook asks the grant delete 20; the third party's
Hook on 31 asks 41. -/
def fRes (w : Nat) : Nat := w / 10
def fOp (w : Nat) : Nat := w % 10
/-- The app's rows for module 7: client delete, grant delete, the third party's resource 3 create; nothing on 4. -/
def fRows : List MRow := [(1, 0, .handlerEq 7), (2, 0, .handlerEq 7), (3, 1, .handlerEq 7)]

def fEng (rule : Req → Nat → Bool) : Eng Nat Nat Nat where
  c := { scope := fun _ _ => true, rule := fun q _ _ w => rule q w, hook := fun _ _ _ => true,
         strict := fun _ _ => true, apply := fun s _ => s + 1,
         inner := fun _ w => if w = 10 then [20] else if w = 31 then [41] else [] }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

def f0 {W : Type} : Db Nat W Nat := ⟨0, [], [], []⟩

/-- Witness (F7): the module's client delete ends the grant through the Hook's Writer (two writes, two outbox rows
with the module's request); Alice's request is refused by the same rows; without the module's row for the grant
delete, the client delete is refused whole; the third party's Hook asking a write on resource 4 is refused. -/
theorem module_hook_witness :
    ((fEng (byRows fRes fOp fRows)).run qM [fun _ => .write 10] f0).map (fun d => (d.log.map (·.2.2), d.out)) =
      some ([10, 20], [⟨0, qM, 10⟩, ⟨0, qM, 20⟩]) ∧
    (fEng (byRows fRes fOp fRows)).run qA [fun _ => .write 10] f0 = none ∧
    (fEng (byRows fRes fOp [(1, 0, .handlerEq 7), (3, 1, .handlerEq 7)])).run qM [fun _ => .write 10] f0 = none ∧
    (fEng (byRows fRes fOp fRows)).run qM [fun _ => .write 31] f0 = none := by
  decide

/-- Rows judged on the atom alone (`$request.handler` with no resource or op). -/
def byAtom (rows : List MRow) (q : Req) (_ : Nat) : Bool := rows.any fun r => r.2.2.holds q

/-- Control (per resource and op): "a row on `$request.handler` alone": the third party's Hook gets its write on
resource 4 in, though the app wrote no row for the module there; the law's first part fails for that log (no row of
resource 4). -/
theorem handler_only_row_leaks :
    ((fEng (byAtom fRows)).run qM [fun _ => .write 31] f0).map (fun d => d.log.map (·.2.2)) = some [31, 41] ∧
    ¬ ∃ row ∈ fRows, row.1 = fRes 41 ∧ row.2.1 = fOp 41 := by
  decide

end F7

/-! ## 18.2L L2: the module's mark with a person -/

/-- Rule (18.2L L2): "a network request, an As(p) Do and a Hook's Writer never carry the module's Handler; the
module's Do as p has p's kind, never a higher one". A request built from the network or `As(p)` (inside a module's
code too) carries no `Handler`; a write-back of `n` with no authority in its context carries `n` and no other name
(18.4a: `write_back_default`; with a given authority it carries that authority's request); `AsModuleFor(h, p)` carries
`p`'s actor and kind (equal, so never higher) and the `Handler` only for a handle the assembly issued. A Hook's Writer
builds no request: its writes are judged with the request of the write that asked them (`hw`), so for ANY rows every
write a run of a source other than `AsModule`/`AsModuleFor` leaves, a Hook-inner one included, was let in by a row of
its resource and op that holds for that request and is no `handler eq m`. -/
theorem module_mark_person (r : Reg) (hr : r.ok) (t : Nat) :
    (∀ n q, n ∈ r.handlers → sendCtx r t (.writeBack n) none = some q → q.handler = some n) ∧
    (∀ p hdr q, build r t (.api p hdr) = some q → q.handler = none) ∧
    (∀ p q, build r t (.asPrin p) = some q → q.handler = none) ∧
    (∀ h p q, build r t (.asPrinIn h p) = some q → q.handler = none) ∧
    (∀ h p q, build r t (.asModuleFor h p) = some q →
      h ∈ r.modules ∧ q.actor = p.actor ∧ q.kind = p.kind ∧ q.handler = some h.name) ∧
    (∀ {St W H : Type} (e : Eng St W H) (res op : W → Nat) (rows : List MRow) (src : Src) (q : Req),
      build r t src = some q → (∀ h, src ≠ .asModule h) → (∀ h p, src ≠ .asModuleFor h p) →
      (∀ via s w, e.c.rule q via s w = byRows res op rows q w) →
      ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
        ∀ x ∈ new, ∃ row ∈ rows, row.1 = res x.2.2 ∧ row.2.1 = op x.2.2 ∧ row.2.2.holds q = true ∧
          ∀ m, row.2.2 ≠ .handlerEq m) := by
  have mk := module_mark_unforgeable r hr t
  refine ⟨fun n q hn h => ?_, fun p hdr q h => ?_, fun p q h => ?_, fun g p q h => ?_,
    fun g p q h => ?_, fun e res op rows src q hb hm1 hm2 hw fn db db' hrun => ?_⟩
  · obtain ⟨-, -, -, -, -, hq⟩ := write_back_default r hr t n hn
    exact (hq q h).2.2.2.1
  · obtain ⟨-, rfl⟩ := build_eq h; rfl
  · obtain ⟨-, rfl⟩ := build_eq h; rfl
  · obtain ⟨-, -, rfl⟩ := build_eq h; rfl
  · obtain ⟨hg, -, rfl⟩ := build_eq h; exact ⟨hg, rfl, rfl, rfl⟩
  · obtain ⟨new, hL, hx⟩ := (hook_inner_write_judged_as_module e res op rows q hw).1 fn db db' hrun
    refine ⟨new, hL, fun x hxn => ?_⟩
    obtain ⟨row, hrow, h1, h2, hh⟩ := hx x hxn
    refine ⟨row, hrow, h1, h2, hh, fun m hm => ?_⟩
    rw [hm] at hh
    simp only [Atom.holds, decide_eq_true_eq] at hh
    rcases mk.1 src q m hb hh with ⟨g, -, -, hs | ⟨p, hs⟩⟩
    · exact hm1 g hs
    · exact hm2 g p hs

/-- Bob, an agent; the module's Do as Alice and as Bob. -/
def bob : Prin := ⟨some 30, .agent, some [], some tAccess⟩
def qMA : Req := ⟨some 10, .person, true, some 7, some 7, 5, some [], some tSession⟩
def qMB : Req := ⟨some 30, .agent, true, some 7, some 7, 5, some [], some tAccess⟩

/-- Write 51: resource 5 op 1, the move a row keeps to persons (an `activate`). -/
def pRows : List MRow := [(1, 0, .handlerEq 7), (2, 0, .handlerEq 7), (5, 1, .kindEq .person)]

/-- Witness (L2): the module's Do as Alice is Alice's request with the module's mark; it deletes a client and, through
the Hook's Writer, its grant (two rows with that request); Alice's own request does neither; the person-only row lets in
the module's Do as Alice and refuses it as Bob; an unregistered handle builds nothing. -/
theorem module_for_witness :
    build reg 5 (.asModuleFor idH alice) = some qMA ∧ build reg 5 (.asModuleFor idH bob) = some qMB ∧
    ((fEng (byRows fRes fOp pRows)).run qMA [fun _ => .write 10] f0).map (fun d => (d.log.map (·.2.2), d.out)) =
      some ([10, 20], [⟨0, qMA, 10⟩, ⟨0, qMA, 20⟩]) ∧
    (fEng (byRows fRes fOp pRows)).run qA [fun _ => .write 10] f0 = none ∧
    ((fEng (byRows fRes fOp pRows)).run qMA [fun _ => .write 51] f0).isSome = true ∧
    (fEng (byRows fRes fOp pRows)).run qMB [fun _ => .write 51] f0 = none ∧
    build reg 5 (.asModuleFor ⟨7, 99⟩ alice) = none := by
  decide

/-- `AsModuleFor` that lifts the kind: the module's Do as anyone runs as a person. -/
def buildUp (r : Reg) (t : Nat) : Src → Option Req
  | .asModuleFor h p =>
    if h ∈ r.modules then some ⟨p.actor, .person, true, some h.name, some h.name, t, p.via, p.token⟩ else none
  | s => build r t s

/-- `AsModule` applied after `As` (`module.go:62` sets the zero actor): the module's Do as `p` loses `p`. -/
def buildLate (r : Reg) (t : Nat) : Src → Option Req
  | .asModuleFor h _ => build r t (.asModule h)
  | s => build r t s

/-- Control (the kind): "the module's Do as p with a higher kind": lifted, Bob the agent passes the person-only row
through the module. Composed in the other order, the Do as Alice is the module's request alone: no actor, kind unknown,
and the person-only row refuses her. z0's `build` keeps each one's kind. -/
theorem module_for_kind_controls :
    ((buildUp reg 5 (.asModuleFor idH bob)).map fun q => byRows fRes fOp pRows q 51) = some true ∧
    ((buildUp reg 5 (.asModuleFor idH bob)).map fun q => decide (q.kind.rank ≤ bob.kind.rank)) = some false ∧
    buildLate reg 5 (.asModuleFor idH alice) = some qM ∧
    ((buildLate reg 5 (.asModuleFor idH alice)).map fun q => byRows fRes fOp pRows q 51) = some false ∧
    ((build reg 5 (.asModuleFor idH alice)).map fun q => byRows fRes fOp pRows q 51) = some true ∧
    ((build reg 5 (.asModuleFor idH bob)).map fun q => byRows fRes fOp pRows q 51) = some false := by
  decide

/-- A person's client delete; the module's grant delete. -/
def wRows : List MRow := [(1, 0, .kindEq .person), (2, 0, .handlerEq 7)]

/-- A Writer that stamps its writes with the module's mark (`mint`), against z0's: the Hook's writes judged with the
request of the write that asked them. -/
def wEng (mint : Bool) : Eng Nat Nat Nat where
  c := { scope := fun _ _ => true,
         rule := fun q via _ w =>
           byRows fRes fOp wRows
             (if mint && via.isSome then { q with internal := true, handler := some 7 } else q) w,
         hook := fun _ _ _ => true, strict := fun _ _ => true, apply := fun s _ => s + 1,
         inner := fun _ w => if w = 10 then [20] else [] }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

/-- Control (the Hook's Writer, hypothesis `hw` dropped): a Writer that carries the module's mark lets Alice's own
client delete (let in by the person row) end the grant, though the only row of the grant delete is the module's
`handler eq 7`, which Alice's request never holds: `module_mark_person`'s last conjunct fails for that log. With z0's
Writer her delete is refused whole, and the module's Do as Alice commits both. -/
theorem writer_mints_mark :
    ((wEng true).run qA [fun _ => .write 10] f0).map (fun d => d.log.map (·.2.2)) = some [10, 20] ∧
    (∀ row ∈ wRows, row.1 = fRes 20 → row.2.1 = fOp 20 → row.2.2.holds qA = false) ∧
    (wEng false).run qA [fun _ => .write 10] f0 = none ∧
    ((wEng false).run qMA [fun _ => .write 10] f0).map (fun d => d.log.map (·.2.2)) = some [10, 20] := by
  decide

/-! ## 18.4a: one authority, two transports -/

section One

variable {St W H : Type}

/-- A transport sends what `build` makes. -/
theorem send_build (r : Reg) (t : Nat) (tr : Tr) (src : Src) (q : Req) (h : send r t tr src = some q) :
    build r t src = some q := by
  cases tr with
  | writeBack n =>
    simp only [send] at h
    split at h
    · exact h
    · cases h
  | «do» => exact h

/-- Rule (18.4a, round table 82 §1): "one authority, two transports": for every authority and every write, the api
write-back of a name with a Func and a `z0.Do` of that one write hand the engine the same request and end in the same
store: the same verdict (refused or committed), the same log, the same outbox rows; each new row carries that request,
so the event's actor, kind, Via, token, mark and stamp are the authority's on both. A specification by construction
(Records 3): `send` returns `build` for both transports; its control is `old_write_back_two_kinds` (the rival
`sendOld` breaks the first conjunct). -/
theorem one_authority_two_transports (r : Reg) (t : Nat) (n : Name) (hn : n ∈ r.handlers) (src : Src)
    (e : Eng St W H) (db : Db St W H) (w : W) :
    send r t (.writeBack n) src = send r t .do src ∧
    (send r t (.writeBack n) src).bind (fun q => e.write q db w) =
      (send r t .do src).bind (fun q => e.run q [fun _ => .write w] db) ∧
    ∀ q db', send r t (.writeBack n) src = some q → e.write q db w = some db' →
      ∃ new, db'.out = db.out ++ new ∧ ∀ x ∈ new, x.req = q := by
  have h1 : send r t (.writeBack n) src = send r t .do src := by simp [send, hn]
  refine ⟨h1, ?_, fun q db' _ hw => ?_⟩
  · rw [h1]
    cases send r t .do src with
    | none => rfl
    | some q => simp [Eng.run, Eng.step]
  · obtain ⟨new, -, -, ho, -⟩ := do_within_authority e q [fun _ => .write w] db db' (by simp [Eng.run, Eng.step, hw])
    exact ⟨_, ho, rows_carry_request _ _ _ _⟩

/-- Rule (18.4a, D234: "a handler's own writes are kind unknown"): `AsHandler(h)`, the write-back's default authority,
sends on either transport no actor, kind unknown, h's mark and key; no row on a classified kind lets it in (the
control is `service_kind_mark_leaks`). -/
theorem handler_own_kind_unknown (r : Reg) (t : Nat) (tr : Tr) (h : Handle) (q : Req)
    (hq : send r t tr (.asModule h) = some q) :
    q.actor = none ∧ q.kind = .unknown ∧ q.internal = true ∧ q.handler = some h.name ∧ q.key = some h.name ∧
      ∀ k, k ≠ .unknown → (Atom.kindEq k).holds q = false := by
  obtain ⟨-, rfl⟩ := build_eq (send_build r t tr _ q hq)
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  simp only [Atom.holds, decide_eq_false_iff_not]; exact fun h => hk h.symm

/-- Corollary (18.4a, D234, F7, G10; `send_build` with `hook_inner_write_judged_as_module`): "a Hook's inner write
carries the authority and mark of its outer write, under either transport": with rows judged per resource and op,
every entry a committed run leaves, a Hook's inner write included, was let in by a row of its resource and op holding
for the ONE request the authority builds (for `AsHandler(h)`: h's mark, `handler_own_kind_unknown`). The inheritance
itself is the model's construction (`ECfg.of`, Records 3). Its control, `hook_clear_splits`, is a control of the
transports' agreement, not of this conclusion (with the clearing nothing commits, so the conclusion still holds). -/
theorem hook_writes_inherit (r : Reg) (t : Nat) (tr : Tr) (src : Src) (q : Req) (hq : send r t tr src = some q)
    (e : Eng St W H) (res op : W → Nat) (rows : List MRow) (he : ∀ via s w, e.c.rule q via s w = byRows res op rows q w) :
    build r t src = some q ∧
    ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ x ∈ new, ∃ row ∈ rows, row.1 = res x.2.2 ∧ row.2.1 = op x.2.2 ∧ row.2.2.holds q = true :=
  ⟨send_build r t tr src q hq, (hook_inner_write_judged_as_module e res op rows q he).1⟩

/-- Today's `ForHookWrite` outside an AsHandler Do (system.go:247, the write-back): a Hook's inner write (`via` set)
loses the mark; `clear = false` is 18.4a. -/
def hEng (clear : Bool) : Eng Nat Nat Nat where
  c := { scope := fun _ _ => true,
         rule := fun q via _ w =>
           byRows fRes fOp fRows
             (if clear && via.isSome then { q with internal := false, handler := none, key := none } else q) w,
         hook := fun _ _ _ => true, strict := fun _ _ => true, apply := fun s _ => s + 1,
         inner := fun _ w => if w = 10 then [20] else [] }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

/-- Control of the transports' agreement (`one_authority_two_transports` on Hook-inner writes): with today's clearing,
module 7's write-back of a client delete fails, its Hook's grant delete judged unmarked against the only row of the
grant delete (`handler eq 7`); the Do of the same authority commits both. Without the clearing (18.4a) the write-back
commits both too, so the two transports agree. -/
theorem hook_clear_splits :
    send regW 5 (.writeBack 7) (.asModule idH) = some qM ∧ send regW 5 .do (.asModule idH) = some qM ∧
    (hEng true).write qM f0 10 = none ∧
    ((hEng false).write qM f0 10).map (fun d => d.log.map (·.2.2)) = some [10, 20] ∧
    ((hEng false).run qM [fun _ => .write 10] f0).map (fun d => d.log.map (·.2.2)) = some [10, 20] := by
  decide

/-- `$actor.direct` on the request: an actor, the known empty chain, a login token (Sources' `direct`). -/
theorem direct_holds_iff (q : Req) : Atom.direct.holds q = true ↔
    q.actor.isSome = true ∧ q.via = some [] ∧ q.token.any (fun v => decide (v ∈ Z0laws.Sources.loginKinds)) = true := by
  have bv1 : ∀ b, Z0laws.Sources.bv b = Z0laws.Sources.bv true ↔ b = true := by
    intro b; cases b <;> decide
  rcases q with ⟨a, k, i, h, ke, s, v, tk⟩
  cases a <;> simp [Atom.holds, Req.src, Z0laws.Sources.direct, Z0laws.Sources.login, bv1] <;>
    exact fun _ => ⟨of_decide_eq_true, decide_eq_true⟩

/-- Rule (18.4a, round table 82 §1: presence is `$actor.direct` alone; the law behind `check`'s warning; no ceiling for
a deferred delivery): whatever kind a Principal claims and whichever transport carries it, a request is direct only
when its source names a Principal with an actor, the known empty chain and a login token. So `AsHandler` is never
direct, and a Principal with no token kind is never direct: a row that tests `$actor.direct` beside any other atom
refuses it. That a Principal built in code has no token kind is the premise `VerifierOnly` (`code_built_never_direct`),
not this theorem. -/
theorem presence_is_direct (r : Reg) (t : Nat) (tr : Tr) (src : Src) (q : Req) (hq : send r t tr src = some q) :
    (Atom.direct.holds q = true → ∃ p, src.prin = some p ∧ p.actor.isSome = true ∧ p.via = some [] ∧
      p.token.any (fun v => decide (v ∈ Z0laws.Sources.loginKinds)) = true) ∧
    (∀ p, src.prin = some p → p.token = none → ∀ a, (Atom.both a .direct).holds q = false) := by
  have hb := build_eq (send_build r t tr src q hq)
  have p1 : Atom.direct.holds q = true → ∃ p, src.prin = some p ∧ p.actor.isSome = true ∧ p.via = some [] ∧
      p.token.any (fun v => decide (v ∈ Z0laws.Sources.loginKinds)) = true := by
    intro hd
    rw [direct_holds_iff] at hd
    cases src with
    | api p _ => obtain ⟨-, rfl⟩ := hb; exact ⟨p, rfl, hd⟩
    | asPrin p => obtain ⟨-, rfl⟩ := hb; exact ⟨p, rfl, hd⟩
    | asPrinIn g p => obtain ⟨-, -, rfl⟩ := hb; exact ⟨p, rfl, hd⟩
    | asModule g => obtain ⟨-, rfl⟩ := hb; simp at hd
    | asModuleFor g p => obtain ⟨-, -, rfl⟩ := hb; exact ⟨p, rfl, hd⟩
  refine ⟨p1, fun p hp ht a => ?_⟩
  have hd : Atom.direct.holds q = false := by
    cases hdq : Atom.direct.holds q
    · rfl
    · obtain ⟨p', hp', -, -, hl⟩ := p1 hdq
      rw [hp] at hp'; cases hp'
      simp [ht] at hl
  change (a.holds q && Atom.direct.holds q) = false
  rw [hd, Bool.and_false]

/-- The RT82 probe (adversary.md "The probe"): the handler of an agent's (`bot`, 30) write builds a person from the
event (`Event.Actor`, no chain, no token). -/
def pE : Prin := ⟨some 30, .person, none, none⟩
/-- Alice acting through an agent (`via` names the agent 40). -/
def aliceVia : Prin := ⟨some 10, .person, some [V.int 40], some tAccess⟩
/-- "Confirm by a person": `kind eq person` and `$actor.direct`. -/
def confirmRow : Atom := .both (.kindEq .person) .direct

/-- Witness and control (round table 82, the probe; the `check` warning): the row on `kind eq person` ALONE admits the
person built from the event, through `AsHandlerFor` and through `As`, on both transports: an agent's write comes back
as a person's (no approval hole: the confirm row refuses both). The confirm row admits Alice's own request passed on
(`As`, `AsHandlerFor`), refuses Alice through an agent and refuses `AsHandler`. -/
theorem rt82_probe :
    ((send regW 5 .do (.asModuleFor idH pE)).map fun q => (Atom.kindEq .person).holds q) = some true ∧
    ((send regW 5 (.writeBack 7) (.asPrin pE)).map fun q => (Atom.kindEq .person).holds q) = some true ∧
    ((send regW 5 .do (.asModuleFor idH pE)).map fun q => confirmRow.holds q) = some false ∧
    ((send regW 5 (.writeBack 7) (.asPrin pE)).map fun q => confirmRow.holds q) = some false ∧
    ((send regW 5 .do (.asModuleFor idH alice)).map fun q => confirmRow.holds q) = some true ∧
    ((send regW 5 (.writeBack 7) (.asPrin alice)).map fun q => confirmRow.holds q) = some true ∧
    ((send regW 5 .do (.asPrin aliceVia)).map fun q => confirmRow.holds q) = some false ∧
    ((send regW 5 (.writeBack 7) (.asModule idH)).map fun q => Atom.direct.holds q) = some false := by
  decide

/-- Control of `presence_is_direct` part 1 (review F5, probe P4): a `build` that gives `AsModule` an actor and a login
token makes the request direct while its source names no Principal. -/
def buildM (r : Reg) (t : Nat) : Src → Option Req
  | .asModule h =>
    if h ∈ r.modules then some ⟨some 0, .unknown, true, some h.name, some h.name, t, some [], some tKey⟩ else none
  | s => build r t s

theorem presence_mutant :
    ((buildM regW 5 (.asModule idH)).map fun q => Atom.direct.holds q) = some true ∧ (Src.asModule idH).prin = none := by
  decide

/-- THE PREMISE (review F2; the mechanism the lead recommends to Calvin, to be dropped if he rules otherwise): only the
verifier sets a token kind. `issued p` says the verifier issued `p` in this request (the request's own Principal,
passed on); a Principal given to `As`, `As` in a module or `AsHandlerFor` carries a token kind only if it was issued.
The edge and `AsHandler` are unconstrained (the edge IS the verifier; `AsHandler` has no Principal). -/
def VerifierOnly (issued : Prin → Prop) : Src → Prop
  | .api _ _ => True
  | .asModule _ => True
  | .asPrin p => p.token ≠ none → issued p
  | .asPrinIn _ p => p.token ≠ none → issued p
  | .asModuleFor _ p => p.token ≠ none → issued p

/-- Rule (18.4a, under the premise `VerifierOnly`): "a Principal built in code is never direct": on either transport,
a source of code (not the edge) naming a Principal the verifier did not issue fails every row that tests
`$actor.direct` beside another atom. -/
theorem code_built_never_direct (r : Reg) (t : Nat) (tr : Tr) (src : Src) (q : Req) (hq : send r t tr src = some q)
    (issued : Prin → Prop) (hv : VerifierOnly issued src) (p : Prin) (hp : src.prin = some p) (hc : ¬ issued p)
    (hapi : ∀ hdr, src ≠ .api p hdr) : ∀ a, (Atom.both a .direct).holds q = false := by
  have ht : p.token = none := by
    by_contra hne
    cases src with
    | api p' hdr => simp only [Src.prin, Option.some.injEq] at hp; subst hp; exact hapi hdr rfl
    | asPrin p' => simp only [Src.prin, Option.some.injEq] at hp; subst hp; exact hc (hv hne)
    | asPrinIn g p' => simp only [Src.prin, Option.some.injEq] at hp; subst hp; exact hc (hv hne)
    | asModule g => cases hp
    | asModuleFor g p' => simp only [Src.prin, Option.some.injEq] at hp; subst hp; exact hc (hv hne)
  exact (presence_is_direct r t tr src q hq).2 p hp ht

/-- The handler of the RT82 probe setting a login token kind on the person it built (Go today: `Claims["token_kind"]`
is an exported map; review probe P1). -/
def pF : Prin := ⟨some 30, .person, some [], some tSession⟩

/-- Control of the premise (review F2, P1): code that sets the token kind breaks `code_built_never_direct`: `pF` is
not issued (only Alice is), `VerifierOnly` fails for it, and the confirm row admits it on both transports. -/
theorem code_token_mutant :
    ¬ VerifierOnly (fun p => p = alice) (.asModuleFor idH pF) ∧
    ((send regW 5 .do (.asModuleFor idH pF)).map fun q => confirmRow.holds q) = some true ∧
    ((send regW 5 (.writeBack 7) (.asPrin pF)).map fun q => confirmRow.holds q) = some true := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  exact absurd (h (by decide)) (by decide)

/-- Rule (D108): "an actor-less Principal that carries a token is refused": every source naming one builds nothing, on
either transport. -/
theorem actorless_token_refused (r : Reg) (t : Nat) (tr : Tr) (src : Src) (p : Prin) (hp : src.prin = some p)
    (ha : p.actor = none) (ht : p.token ≠ none) : send r t tr src = none := by
  cases hs : send r t tr src with
  | none => rfl
  | some q =>
    have hb := build_eq (send_build r t tr src q hs)
    have hok : p.ok = false := by
      cases htk : p.token with
      | none => exact absurd htk ht
      | some v => simp [Prin.ok, ha, htk]
    cases src with
    | api p' _ =>
      simp only [Src.prin, Option.some.injEq] at hp; subst hp; obtain ⟨h1, -⟩ := hb; rw [hok] at h1; cases h1
    | asPrin p' =>
      simp only [Src.prin, Option.some.injEq] at hp; subst hp; obtain ⟨h1, -⟩ := hb; rw [hok] at h1; cases h1
    | asPrinIn g p' =>
      simp only [Src.prin, Option.some.injEq] at hp; subst hp; obtain ⟨-, h1, -⟩ := hb; rw [hok] at h1; cases h1
    | asModule g => cases hp
    | asModuleFor g p' =>
      simp only [Src.prin, Option.some.injEq] at hp; subst hp; obtain ⟨-, h1, -⟩ := hb; rw [hok] at h1; cases h1

/-- Witness (D108): an actor-less Principal with a key token is refused by `As`, the edge and `AsHandlerFor`; with no
token it builds (no actor); the same token with an actor builds. -/
theorem actorless_witness :
    send reg 5 .do (.asPrin ⟨none, .service, some [], some tKey⟩) = none ∧
    send reg 5 .do (.api ⟨none, .service, some [], some tKey⟩ []) = none ∧
    send reg 5 .do (.asModuleFor idH ⟨none, .service, some [], some tKey⟩) = none ∧
    (send reg 5 .do (.asPrin ⟨none, .unknown, none, none⟩)).map Req.actor = some none ∧
    (send reg 5 .do (.asPrin key)).isSome = true := by
  decide

/-- Rule (D209): "a module handler's create, and a Hook Writer's move, carry the mark, so the mark's rows judge them,
never refused outright": for the request `AsHandler(h)` sends on either transport, `Allowed` (Go's MayCreate) answers
as the scope and the rows of the write's resource and op do on the mark, and with a row `handler eq h.name` there it is
the scope's answer. A Hook Writer's write is judged with the same request: `hook_writes_inherit`. -/
theorem handler_create_judged (r : Reg) (t : Nat) (tr : Tr) (h : Handle) (q : Req)
    (hq : send r t tr (.asModule h) = some q) (e : Eng St W H) (res op : W → Nat) (rows : List MRow)
    (he : ∀ via s w, e.c.rule q via s w = byRows res op rows q w) (db : Db St W H) (w : W) :
    (Atom.handlerEq h.name).holds q = true ∧
    e.allowed q db w = (e.c.scope q w && byRows res op rows q w) ∧
    ((res w, op w, Atom.handlerEq h.name) ∈ rows → e.allowed q db w = e.c.scope q w) := by
  have hm : (Atom.handlerEq h.name).holds q = true := by
    obtain ⟨-, -, -, h4, -⟩ := handler_own_kind_unknown r t tr h q hq
    simp [Atom.holds, h4]
  have h2 : e.allowed q db w = (e.c.scope q w && byRows res op rows q w) := by simp [Eng.allowed, he]
  refine ⟨hm, h2, fun hr => ?_⟩
  have hby : byRows res op rows q w = true :=
    List.any_eq_true.2 ⟨_, hr, by simp [hm]⟩
  rw [h2, hby, Bool.and_true]

/-- Witness and control (D209): module 7's create of resource 3 (op 1) is answered yes by `Allowed` under its row; with
the mark dropped, as MayCreate did (allowed.go:72), the same row refuses it. -/
theorem d209_witness :
    (fEng (byRows fRes fOp fRows)).allowed qM f0 31 = true ∧
    (fEng (byRows fRes fOp fRows)).allowed { qM with internal := false, handler := none } f0 31 = false := by
  decide

end One

/-! ## 18.2d-1 L4: a write only its handler makes (`Handler.Only`) -/

section Only

variable {St W H : Type}

/-- `Handler.Only` as the assembly fills `model.Resource.Only`: for a resource and a plain op (`op`: create, update,
patch, delete, ...) or an action (`act`), the one handler that alone makes that write. Two maps, so an op and an
action never share a key. -/
structure Only where
  op : Nat → Nat → Option Name
  act : Nat → Nat → Option Name

/-- The owners a write's keys name: its plain op's (`req.Op`) and its action's (`req.Action`: the move a route or
`Tx.Action` names, or the move `derived` gives an update or a patch, a Hook-inner one included: ops.go:362,379). BOTH
keys are asked (lead ruling F3), never one picked by `cmp.Or`. -/
def owners (o : Only) (res op : W → Nat) (act : W → Option Nat) (w : W) : List Name :=
  (o.op (res w) (op w)).toList ++ ((act w).bind (o.act (res w))).toList

/-- One stage of `ruleScope`: `some b` decides, `none` hands on to the next stage. The rows are one stage, ANY stage
(allow-all is `fun _ _ _ _ => some true`). -/
abbrev Stage (St W : Type) := Req → Option W → St → W → Option Bool

/-- `ruleScope`: the stages in order, the first that decides wins; no stage deciding refuses (G3). -/
def judge : List (Stage St W) → Req → Option W → St → W → Bool
  | [], _, _, _, _ => false
  | g :: gs, q, via, s, w =>
    match g q via s w with
    | some b => b
    | none => judge gs q via s w

/-- The Only check: a write one of whose keys names an owner whose mark the request does not carry is refused; any
other write is handed on. -/
def onlyStage (o : Only) (res op : W → Nat) (act : W → Option Nat) : Stage St W := fun q _ _ w =>
  if (owners o res op act w).all (fun m => decide (q.handler = some m)) then none else some false

/-- z0 (18.2d-1 a0): the Only check is the first line of `ruleScope`, before the rows are asked. -/
def guarded (o : Only) (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W) :
    Req → Option W → St → W → Bool :=
  judge [onlyStage o res op act, rows]

/-- Rule (18.2d-1 L4, Calvin 2026-12-10 "a verified fact is the module's, never a row's"): "for ANY rows, allow-all
included, every committed write, top-level or Hook-inner, whose (resource, op) or (resource, action) is in Only(m)
belongs to a run built from m's issued handle (18.4a: m's write-back with no authority is one, `write_back_default`); it
is refused before the rows are asked". The action is the named OR the derived one (`act`), so a Hook-inner patch that
derives an Only move is judged as that move. (1) Without m's mark the judge answers no whatever the rows say. (2) A
write that is such an entry, or whose Hook asks one through its Writer, is refused whole. (3) Every entry of a
committed Do that is in Only(m) by its op or its action carries m's mark, and the Do's source is
`AsModule`/`AsModuleFor` of THE handle the assembly issued for m (one per name), on either transport. World line, not
hidden: a Hook's inner write inside m's own Do carries m's mark (F7), so an app Hook running there can make an Only
create, or a patch deriving an Only move of an Enum (the app's own Go code, trusted as code is); a no-Enum Only action
it never reaches (`only_action_hook_inner_is_derived`). -/
theorem only_write_by_handler (r : Reg) (hr : r.ok) (t : Nat) (e : Eng St W H) (o : Only) (res op : W → Nat)
    (act : W → Option Nat) (rows : Stage St W) (src : Src) (q : Req) (hb : build r t src = some q)
    (he : ∀ via s w, e.c.rule q via s w = guarded o res op act rows q via s w) :
    (∀ m via s w, m ∈ owners o res op act w → q.handler ≠ some m → guarded o res op act rows q via s w = false) ∧
    (∀ db w w' m, (w' = w ∨ w' ∈ e.c.inner db.res w) → m ∈ owners o res op act w' → q.handler ≠ some m →
      e.step q db (.write w) = none) ∧
    (∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ x ∈ new, ∀ m ∈ owners o res op act x.2.2, q.handler = some m ∧
        ∃ h ∈ r.modules, h.name = m ∧ (∀ h' ∈ r.modules, h'.name = m → h' = h) ∧
            (src = .asModule h ∨ ∃ p, src = .asModuleFor h p)) := by
  have mk := module_mark_unforgeable r hr t
  have p1 : ∀ m via s w, m ∈ owners o res op act w → q.handler ≠ some m →
      guarded o res op act rows q via s w = false := by
    intro m via s w ho hq
    have hall : (owners o res op act w).all (fun m => decide (q.handler = some m)) = false := by
      simp only [List.all_eq_false, decide_eq_true_eq]; exact ⟨m, ho, hq⟩
    simp [guarded, judge, onlyStage, hall]
  refine ⟨p1, fun db w w' m hw ho hq => ?_, fun fn db db' hrun => ?_⟩
  · have hf : ∀ n v s, exec (e.c.of q) n 0 v s w' = none := by
      intro n v s; cases n with
      | zero => rfl
      | succ n =>
        have hok : (e.c.of q).ok 0 v s w' = false := by
          simp only [Cfg.ok, ECfg.of, he, p1 m v s w' ho hq, Bool.and_false, Bool.false_and]
        simp only [exec, hok]; rfl
    simp only [Eng.step, Eng.write, Option.map_eq_none_iff]
    rcases hw with rfl | hm
    · exact hf _ _ _
    · cases hd : e.depth with
      | zero => rfl
      | succ n =>
        simp only [exec]
        split
        · simp only [Option.map_eq_none_iff]
          exact goAll_none_of_mem _ w' (hf n (some w)) _ _ hm
        · rfl
  · obtain ⟨new, hL⟩ := do_within_authority e q fn db db' hrun
    refine ⟨new, hL, fun x hx m ho => ?_⟩
    have hq : q.handler = some m := by
      by_contra hne
      have := (hL.2.2.2 x hx).2.1
      rw [he, p1 m _ _ _ ho hne] at this
      cases this
    refine ⟨hq, ?_⟩
    obtain ⟨h, hh, hn, hs⟩ := mk.1 src q m hb hq
    exact ⟨h, hh, hn, fun h' hh' hn' => mk.2.2.1 h' hh' h hh (hn'.trans hn.symm), hs⟩

theorem goAll_mem (P : Option W × St × W → Prop) (f : St → W → Option (St × Log St W)) :
    ∀ ws, (∀ w ∈ ws, ∀ s s' l, f s w = some (s', l) → ∀ x ∈ l, P x) →
      ∀ s s' l, goAll f s ws = some (s', l) → ∀ x ∈ l, P x := by
  intro ws
  induction ws with
  | nil => intro _ s s' l h; simp only [goAll, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | cons w ws ih =>
    intro hf s s' l h x hx
    simp only [goAll] at h
    cases h1 : f s w with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨s1, l1⟩ := p
      simp only [h1, Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he2⟩ := h
      simp only [Prod.mk.injEq] at he2
      rw [← he2.2] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hf w List.mem_cons_self s s1 l1 h1 x hx
      · exact ih (fun v hv => hf v (List.mem_cons_of_mem _ hv)) s1 s2 l2 h2 x hx

/-- Each entry of one engine write is that write with the caller's `Via`, or a write some Hook's Writer asked. -/
theorem exec_inner (c : Cfg St W) (n a : Nat) (via : Option W) (s s' : St) (w : W) (l : Log St W)
    (h : exec c n a via s w = some (s', l)) :
    ∀ x ∈ l, (x.1 = via ∧ x.2.2 = w) ∨ ∃ t u, x.2.2 ∈ c.inner t u := by
  induction n generalizing via s s' w l with
  | zero => simp [exec] at h
  | succ n ih =>
    simp only [exec] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl ⟨rfl, rfl⟩
      · refine .inr (goAll_mem (fun x => ∃ t u, x.2.2 ∈ c.inner t u) _ _ (fun v hv t t' l1 h1 y hy => ?_) _ _ _ h2 x hx)
        rcases ih _ _ _ _ _ h1 y hy with ⟨-, hy⟩ | hy
        · exact ⟨s, w, hy ▸ hv⟩
        · exact hy
    · cases h

/-- The entries a committed Do leaves are fn's own steps (`Via` none: no parent) or writes some Hook's Writer asked. -/
theorem run_entries (e : Eng St W H) (q : Req) : ∀ (fn : Fn St W H) (db db' : Db St W H), e.run q fn db = some db' →
    ∃ new, db'.log = db.log ++ new ∧ ∀ x ∈ new, x.1 = none ∨ ∃ t u, x.2.2 ∈ e.c.inner t u := by
  intro fn
  induction fn with
  | nil => intro db db' h; simp only [Eng.run, Option.some.injEq] at h; subst h; exact ⟨[], by simp, by simp⟩
  | cons f fs ih =>
    intro db db' h
    simp only [Eng.run] at h
    cases hs : e.step q db (f db) with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨n2, hl2, hg2⟩ := ih mid db' h
      cases hf : f db with
      | write w =>
        rw [hf] at hs
        simp only [Eng.step, Eng.write, Option.map_eq_some_iff] at hs
        obtain ⟨⟨s1, l1⟩, hx, rfl⟩ := hs
        refine ⟨l1 ++ n2, by simp [hl2], fun x hx' => ?_⟩
        rcases List.mem_append.1 hx' with hx' | hx'
        · rcases exec_inner _ _ _ _ _ _ _ _ hx x hx' with ⟨h1, -⟩ | hi
          · exact .inl h1
          · exact .inr hi
        · exact hg2 x hx'
      | priv r =>
        rw [hf] at hs; simp only [Eng.step, Option.some.injEq] at hs; subst hs
        exact ⟨n2, hl2, hg2⟩
      | fail => rw [hf] at hs; simp [Eng.step] at hs
      | nested => rw [hf] at hs; simp [Eng.step] at hs

/-- Rule (18.2d-1 L4, the bound of the world line; lead rulings F1, F2): "the guard judges every write's action, named
or derived, a Hook's inner write included; a Hook's Writer names no move and only a move with an Enum edge is derived
(18.2a, L1), so a no-Enum Only action is never a Hook's inner write, even inside m's own Do". `act` is the very key
the judge asks (`he`), so the bound is about the action the guard sees. `named w` says `w` names its move (a route
`POST /{id}/{name}`, `Tx.Action`, `Tx.Move`); `derivable a` says the move `a` has an Enum edge. World (G17), on a
Hook's inner writes only: `hwr`, a Writer write names no move (the Writer has no `Action`; runQueue clears the route's
named key, writer.go:260); `hder`, an action a write does not name is the derived one, so derivable. Then every entry
of a committed Do whose action `a` is in Only(m) carries m's mark and comes from m's issued handle (on either transport);
and when `a` has no Enum edge, the entry has no `Via`: a step of fn itself, never a Hook's inner write. An Enum Only
move CAN be a Hook-inner entry inside m's Do (the world line, `only_witness`); outside it, part (2) of
`only_write_by_handler` refuses it whole. -/
theorem only_action_hook_inner_is_derived (r : Reg) (hr : r.ok) (t : Nat) (e : Eng St W H) (o : Only)
    (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W) (src : Src) (q : Req)
    (hb : build r t src = some q) (he : ∀ via s w, e.c.rule q via s w = guarded o res op act rows q via s w)
    (named : W → Bool) (derivable : Nat → Bool)
    (hwr : ∀ s w w', w' ∈ e.c.inner s w → named w' = false)
    (hder : ∀ s w w' a, w' ∈ e.c.inner s w → act w' = some a → named w' = false → derivable a = true) :
    ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ x ∈ new, ∀ a m, act x.2.2 = some a → o.act (res x.2.2) a = some m →
        q.handler = some m ∧
        (∃ h ∈ r.modules, h.name = m ∧ (src = .asModule h ∨ ∃ p, src = .asModuleFor h p)) ∧
        (derivable a = false → x.1 = none) := by
  intro fn db db' hrun
  obtain ⟨new, hL, h4⟩ := (only_write_by_handler r hr t e o res op act rows src q hb he).2.2 fn db db' hrun
  obtain ⟨new', hl', hi⟩ := run_entries e q fn db db' hrun
  have hn : new' = new := List.append_cancel_left (hl'.symm.trans hL.1)
  subst hn
  refine ⟨new', hL, fun x hx a m ha ho => ?_⟩
  have hm : m ∈ owners o res op act x.2.2 := by simp [owners, ha, ho]
  obtain ⟨hq, hs⟩ := h4 x hx m hm
  refine ⟨hq, ?_, fun hd => ?_⟩
  · obtain ⟨h, hh, hn, -, hs⟩ := hs
    exact ⟨h, hh, hn, hs⟩
  · rcases hi x hx with h1 | ⟨s, w, hw⟩
    · exact h1
    · have h2 := hder s w _ a hw ha (hwr s w _ hw)
      rw [hd] at h2; cases h2

/-- A witness write: its resource, its plain op, its action (named or derived: Go's `req.Action`), and whether it names
its move. -/
structure OW where
  res : Nat
  op : Nat
  act : Option Nat
  named : Bool
deriving DecidableEq

/-- Resources: 6 `errand`, 4 another, 8 `ledger`. Ops: 1 create, 2 patch, 3 an action route, 4 and 5 other ops of
resource 4. Actions: 5 `rebase` (no Enum), 8 `settle` and 9 `close` (Enum edges, derivable). -/
def eC : OW := ⟨6, 1, none, false⟩
/-- `POST /errands/{id}/rebase`. -/
def eR : OW := ⟨6, 3, some 5, true⟩
/-- A PATCH of an errand whose values derive `settle`. -/
def eS : OW := ⟨6, 2, some 8, false⟩
/-- A create of resource 4 whose Hook creates an errand through its Writer. -/
def xC : OW := ⟨4, 1, none, false⟩
/-- A patch of resource 4 whose Hook patches an errand deriving `settle` through its Writer. -/
def xP : OW := ⟨4, 2, none, false⟩
/-- A write in no Only entry. -/
def xN : OW := ⟨4, 4, none, false⟩
/-- A PATCH of a ledger whose values derive `close` (F3). -/
def lP : OW := ⟨8, 2, some 9, false⟩
/-- A write of resource 4 whose Hook would name `rebase` (a Writer with an `Action`, which z0's has not). -/
def xA : OW := ⟨4, 5, none, false⟩

/-- Only(7): the errand create, the ledger patch; the actions `rebase` and `settle` of an errand. -/
def oOnly : Only :=
  ⟨fun r p => if (r = 6 ∧ p = 1) ∨ (r = 8 ∧ p = 2) then some 7 else none,
   fun r a => if r = 6 ∧ (a = 5 ∨ a = 8) then some 7 else none⟩

def oDer (a : Nat) : Bool := decide (a = 8 ∨ a = 9)

def allowAll : Stage Nat OW := fun _ _ _ _ => some true

def oInner (w : OW) : List OW := if w = xC then [eC] else if w = xP then [eS] else []

def oEng (rule : Req → Option OW → Nat → OW → Bool) (inner : OW → List OW) : Eng Nat OW Nat where
  c := { scope := fun _ _ => true, rule := rule, hook := fun _ _ _ => true, strict := fun _ _ => true,
         apply := fun s _ => s + 1, inner := fun _ w => inner w }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

/-- z0's judge: Only(7) on both keys, under the allow-all rows. -/
def oRule : Req → Option OW → Nat → OW → Bool := guarded oOnly OW.res OW.op OW.act allowAll

/-- `z0_flow`'s own write-back (18.4a: its default authority `AsHandler(z0_flow)`): handler 3, kind unknown. -/
def qF : Req := ⟨none, .unknown, true, some 3, some 3, 5, none, none⟩

/-- The log as (Via, write). -/
def oLog (d : Option (Db Nat OW Nat)) : Option (List (Option OW × OW)) := d.map fun d => d.log.map fun x => (x.1, x.2.2)

/-- Witness (L4; a0's PostgreSQL tests): under allow-all rows, Alice's request (her route, or an `As(alice)` Do:
`as_is_api`) can neither create an errand, nor rebase one, nor PATCH one into `settle`, nor PATCH a ledger; module 7's
`AsModule` and `AsModuleFor` (Alice) Dos make the first three; a Hook of resource 4 creating an errand, or patching one
into `settle`, through its Writer is refused whole in Alice's request and commits in module 7's Do (the world line:
Hook-inner entries, `Via` set, the derived `settle` included); z0_flow's own errand create is refused; a write in no
Only entry passes for Alice. `oInner`'s Writer meets `hwr` and `hder`. -/
theorem only_witness :
    build reg 5 (.asPrin alice) = some qA ∧ send reg 5 (.writeBack 3) (.asModule flH) = some qF ∧
    (oEng oRule oInner).run qA [fun _ => .write eC] f0 = none ∧
    (oEng oRule oInner).run qA [fun _ => .write eR] f0 = none ∧
    (oEng oRule oInner).run qA [fun _ => .write eS] f0 = none ∧
    (oEng oRule oInner).run qA [fun _ => .write lP] f0 = none ∧
    oLog ((oEng oRule oInner).run qM [fun _ => .write eC, fun _ => .write eR, fun _ => .write eS] f0) =
      some [(none, eC), (none, eR), (none, eS)] ∧
    oLog ((oEng oRule oInner).run qMA [fun _ => .write eC, fun _ => .write eR, fun _ => .write eS] f0) =
      some [(none, eC), (none, eR), (none, eS)] ∧
    (oEng oRule oInner).run qA [fun _ => .write xC] f0 = none ∧
    (oEng oRule oInner).run qA [fun _ => .write xP] f0 = none ∧
    oLog ((oEng oRule oInner).run qM [fun _ => .write xC] f0) = some [(none, xC), (some xC, eC)] ∧
    oLog ((oEng oRule oInner).run qM [fun _ => .write xP] f0) = some [(none, xP), (some xP, eS)] ∧
    (oEng oRule oInner).run qF [fun _ => .write eC] f0 = none ∧
    ((oEng oRule oInner).run qA [fun _ => .write xN] f0).isSome = true ∧
    (∀ s w w', w' ∈ (oEng oRule oInner).c.inner s w → w'.named = false) ∧
    (∀ s w w' a, w' ∈ (oEng oRule oInner).c.inner s w → w'.act = some a → w'.named = false → oDer a = true) := by
  have hin : ∀ s w w', w' ∈ (oEng oRule oInner).c.inner s w → w' = eC ∨ w' = eS := by
    intro s w w' h
    simp only [oEng, oInner] at h
    split at h
    · exact .inl (List.mem_singleton.1 h)
    · split at h
      · exact .inr (List.mem_singleton.1 h)
      · cases h
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun s w w' h => ?_, fun s w w' a h ha _ => ?_⟩
  · rcases hin s w w' h with rfl | rfl <;> rfl
  · rcases hin s w w' h with rfl | rfl
    · simp [eC] at ha
    · simp only [eS, Option.some.injEq] at ha; subst ha; rfl

/-- z0 with the Only check placed AFTER the rows: a row's allow returns before the check is asked. -/
def guardedAfter (o : Only) (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W) :
    Req → Option W → St → W → Bool :=
  judge [rows, onlyStage o res op act]

/-- Control (a), the guard after the rows: under allow-all rows Alice's `As(alice)` Do creates and rebases an errand,
entries in Only(7) whose request has no mark: `only_write_by_handler`'s third part fails for that log. z0's order
refuses both. -/
theorem only_guard_after_rows_leaks :
    oLog ((oEng (guardedAfter oOnly OW.res OW.op OW.act allowAll) oInner).run qA
      [fun _ => .write eC, fun _ => .write eR] f0) = some [(none, eC), (none, eR)] ∧
    7 ∈ owners oOnly OW.res OW.op OW.act eC ∧ 7 ∈ owners oOnly OW.res OW.op OW.act eR ∧ qA.handler ≠ some 7 ∧
    (oEng oRule oInner).run qA [fun _ => .write eC, fun _ => .write eR] f0 = none := by
  decide

/-- The Only check keyed on the principal's kind (`ks`, the kinds that may make an Only write) instead of the mark. -/
def kindStage (o : Only) (res op : W → Nat) (act : W → Option Nat) (ks : List Kind) : Stage St W := fun q _ _ w =>
  if owners o res op act w ≠ [] ∧ q.kind ∉ ks then some false else none

/-- Control (b), the guard on the kind: keyed on kind `service` (the write-back's), an API key (`qK`, no mark)
creates and rebases an errand under allow-all, while module 7's own `AsModule` Do (kind unknown) is refused; keyed on
"not a person", Bob the agent's `As(bob)` Do creates one. z0's mark refuses the key and Bob and lets the module in. -/
theorem only_guard_by_kind_leaks :
    oLog ((oEng (judge [kindStage oOnly OW.res OW.op OW.act [.service], allowAll]) oInner).run qK
      [fun _ => .write eC, fun _ => .write eR] f0) = some [(none, eC), (none, eR)] ∧
    (oEng (judge [kindStage oOnly OW.res OW.op OW.act [.service], allowAll]) oInner).run qM
      [fun _ => .write eC] f0 = none ∧
    ((oEng (judge [kindStage oOnly OW.res OW.op OW.act [.agent, .service, .unknown, .system], allowAll]) oInner).run
      ⟨some 30, .agent, false, none, none, 5, some [], some tAccess⟩ [fun _ => .write eC] f0).isSome = true ∧
    (oEng oRule oInner).run qK [fun _ => .write eC] f0 = none ∧
    (oEng oRule oInner).run ⟨some 30, .agent, false, none, none, 5, some [], some tAccess⟩ [fun _ => .write eC] f0 =
      none ∧
    ((oEng oRule oInner).run qM [fun _ => .write eC] f0).isSome = true := by
  decide

/-- Control (F1, the reviewer's probe `act := none`): the guard that does not read the action (op key only) lets
Alice's request rebase an errand, and her Hook's Writer patch one into `settle` (a Hook-inner entry), though both are
Only(7) by their action and her request has no mark: `only_write_by_handler`'s third part fails for those logs
against the true keys. z0's guard refuses both (`only_witness`). -/
theorem guard_without_action_leaks :
    oLog ((oEng (guarded oOnly OW.res OW.op (fun _ => none) allowAll) oInner).run qA [fun _ => .write eR] f0) =
      some [(none, eR)] ∧
    oLog ((oEng (guarded oOnly OW.res OW.op (fun _ => none) allowAll) oInner).run qA [fun _ => .write xP] f0) =
      some [(none, xP), (some xP, eS)] ∧
    7 ∈ owners oOnly OW.res OW.op OW.act eR ∧ 7 ∈ owners oOnly OW.res OW.op OW.act eS ∧ qA.handler ≠ some 7 := by
  decide

/-- The Only check with one key picked by `cmp.Or(req.Action, req.Op)`: the action's entry when the write has an
action, else the op's. -/
def cmpOrStage (o : Only) (res op : W → Nat) (act : W → Option Nat) : Stage St W := fun q _ _ w =>
  match (match act w with | some a => o.act (res w) a | none => o.op (res w) (op w)) with
  | some m => if q.handler = some m then none else some false
  | none => none

/-- Control (F3, the `cmp.Or` key): a PATCH of a ledger whose values derive `close` (not Only) is judged on `close`
alone, so the Only entry {ledger, patch} is never asked and Alice's PATCH commits under allow-all; z0's guard asks
both keys and refuses it. -/
theorem cmp_or_key_leaks :
    oLog ((oEng (judge [cmpOrStage oOnly OW.res OW.op OW.act, allowAll]) oInner).run qA [fun _ => .write lP] f0) =
      some [(none, lP)] ∧
    7 ∈ owners oOnly OW.res OW.op OW.act lP ∧ qA.handler ≠ some 7 ∧
    (oEng oRule oInner).run qA [fun _ => .write lP] f0 = none := by
  decide

/-- Control (`hwr` dropped): a Writer that names an action (the Hook of `xA` asks `rebase`, no Enum) makes the Only
action inside module 7's Do as a Hook-inner entry (`Via` xA): `only_action_hook_inner_is_derived`'s last part fails for
that log, while `only_write_by_handler` still holds (the mark is 7's). -/
theorem writer_action_reaches_only :
    oLog ((oEng oRule (fun w => if w = xA then [eR] else [])).run qM [fun _ => .write xA] f0) =
      some [(none, xA), (some xA, eR)] ∧
    eR.named = true ∧ eR.act = some 5 ∧ oOnly.act 6 5 = some 7 ∧ oDer 5 = false := by
  decide


/-! ### 18.7: `Allowed` asked by the owner of an Only action (lead ruling B, 2026-12-15; review H-1) -/

/-- The context `Allowed` is asked in: the Do's request `q`, whether `AsHandlerFor` built it (`acting`: the Do acts for
a principal), and the principal the verifier produced for the request the Do started from (`recd`), which `AsHandlerFor`
records under a key no module code can set (none off a request, and none for any other source). -/
structure DoCtx where
  q : Req
  acting : Bool
  recd : Option Prin

/-- A Do started from a request whose verifier produced `v` (`none`: no request, a job or a purge). -/
def startDo (r : Reg) (t : Nat) (v : Option Prin) (src : Src) : Option DoCtx :=
  (build r t src).map fun q => match src with
    | .asModuleFor _ _ => ⟨q, true, v⟩
    | _ => ⟨q, false, none⟩

/-- The Do acts for `who`: the fields the Do keeps of its principal (Go's `withoutLogin` drops the login claims),
actor, kind and `via`, are `who`'s. -/
def actsFor (q : Req) (p : Prin) : Bool := decide (q.actor = p.actor ∧ q.kind = p.kind ∧ q.via = p.via)

/-- `who` is the recorded principal: the same actor, kind and `via` (`owner_other_login_launders`), and every login
claim `who` carries is the recorded one (`token` stands for the login's claims: its kind, `amr`, `auth_time`; defence in
depth, since the rows judge the recorded login whatever `who` claims). Nothing recorded: no condition. -/
def recOk (rec : Option Prin) (who : Prin) : Bool :=
  match rec with
  | none => true
  | some v => decide (v.actor = who.actor ∧ v.kind = who.kind ∧ v.via = who.via) && (who.token.isNone || who.token == v.token)

/-- The request a verified login makes (its full claims), with no mark. -/
def loginReq (t : Nat) (v : Prin) : Req := ⟨v.actor, v.kind, false, none, none, t, v.via, v.token⟩

/-- Go's `As(who)`: the principal without its login claims, with no mark. -/
def noLoginReq (t : Nat) (who : Prin) : Req := ⟨who.actor, who.kind, false, none, none, t, who.via, none⟩

/-- What the owner's question is judged on: the recorded principal, its login claims included, whatever `who` claims;
with nothing recorded, `As(who)` without login claims (a row that reads them refuses, closed). -/
def askReq (t : Nat) (rec : Option Prin) (who : Prin) : Req :=
  match rec with
  | some v => loginReq t v
  | none => noLoginReq t who

/-- `q` names the owner of the claimed write `w`: `w` is claimed and every owner its keys name is `q`'s handler mark
(only the issued handle sets it, and it sets `internal` with it: `module_mark_unforgeable`). -/
def ownerDo (o : Only) (res op : W → Nat) (act : W → Option Nat) (q : Req) (w : W) : Bool :=
  !(owners o res op act w).isEmpty && (owners o res op act w).all (fun m => decide (q.handler = some m))

/-- The designs of `Allowed` the controls drop into, each a flag: `ownerAsks := false` is the model before 18.7 (the
gate for every question); `anyPrin` passes the gate on the owner's mark for any principal; `withMark` judges the Do's own
request, its mark included; `actorOnly` compares the actor alone; `judgeWho` judges `who`'s login claims as given (and
so does not compare them with the recorded ones); `claimsOnly` compares `who` with the recorded principal on its login
claims alone, not on actor, kind and `via`. -/
structure AskVar where
  ownerAsks : Bool := true
  anyPrin : Bool := false
  withMark : Bool := false
  actorOnly : Bool := false
  judgeWho : Bool := false
  claimsOnly : Bool := false

/-- Go's `z0.Allowed(ctx, req, who)` for the write `w` (ruling B, review H-1). The Only gate is passed exactly when ctx
is the owner's own `AsHandlerFor` Do, `who` is the principal that Do acts for (actor, kind, `via`) and the recorded
principal (`recOk`); the action's rows then judge the RECORDED principal with its login claims (`askReq`), with no
handler mark, as if the action were not claimed. Any other question is `As(who)` through `ruleScope`, the gate first
(`guarded`): no for a claimed write. -/
def allowedForV (a : AskVar) (o : Only) (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W)
    (scope : Req → W → Bool) (t : Nat) (c : DoCtx) (who : Prin) (s : St) (w : W) : Bool :=
  let same := if a.actorOnly then decide (c.q.actor = who.actor) && (match c.recd with
    | some v => decide (v.actor = who.actor) | none => true)
    else actsFor c.q who && (if a.judgeWho then recOk (c.recd.map fun v => { v with token := none }) { who with token := none }
      else if a.claimsOnly then (match c.recd with | none => true | some v => who.token.isNone || who.token == v.token)
      else recOk c.recd who)
  if a.ownerAsks && c.acting && ownerDo o res op act c.q w && (a.anyPrin || same) then
    let jq := if a.withMark then c.q else if a.judgeWho then loginReq t who else askReq t c.recd who
    scope jq w && judge [rows] jq none s w
  else scope (noLoginReq t who) w && guarded o res op act rows (noLoginReq t who) none s w

/-- z0's `Allowed`. -/
def allowedFor (o : Only) (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W) (scope : Req → W → Bool)
    (t : Nat) (c : DoCtx) (who : Prin) (s : St) (w : W) : Bool :=
  allowedForV {} o res op act rows scope t c who s w

/-- **only_owner_asks** (18.7, lead ruling B, review H-1). Inside the owner's own Do (`AsHandlerFor(h, p)`, `h` the
handle of the claimed write's owner, started from a request whose verifier produced `v`), for a `who` the Do acts for
and that is the recorded principal, `Allowed` answers exactly what the rows answer, the action unclaimed, on
`askReq`: the recorded principal with its login claims (a row needing mfa sees the real login), or, with nothing
recorded, `As(who)` without login claims; never a handler mark. With a principal recorded, the answer is the same for
EVERY such `who`: the module cannot choose the claims judged. -/
theorem only_owner_asks (r : Reg) (t : Nat) (o : Only) (res op : W → Nat) (act : W → Option Nat) (rows : Stage St W)
    (scope : Req → W → Bool) (h : Handle) (p : Prin) (v : Option Prin) (c : DoCtx) (s : St) (w : W)
    (hc : startDo r t v (.asModuleFor h p) = some c)
    (hown : owners o res op act w ≠ []) (hall : ∀ m ∈ owners o res op act w, m = h.name) :
    c.recd = v ∧
    (∀ who, actsFor c.q who = true → recOk c.recd who = true →
      allowedFor o res op act rows scope t c who s w =
        (scope (askReq t c.recd who) w && judge [rows] (askReq t c.recd who) none s w)) ∧
    (∀ vv, v = some vv → ∀ who, actsFor c.q who = true → recOk c.recd who = true →
      allowedFor o res op act rows scope t c who s w =
        (scope (loginReq t vv) w && judge [rows] (loginReq t vv) none s w)) := by
  simp only [startDo, build] at hc
  split at hc
  · simp only [Option.map_some, Option.some.injEq] at hc
    subst hc
    have hd : ownerDo o res op act ⟨p.actor, p.kind, true, some h.name, some h.name, t, p.via, p.token⟩ w = true := by
      simp only [ownerDo, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨hown, fun m hm => by rw [hall m hm]⟩
    have key : ∀ who, actsFor ⟨p.actor, p.kind, true, some h.name, some h.name, t, p.via, p.token⟩ who = true →
        recOk v who = true →
        allowedFor o res op act rows scope t ⟨⟨p.actor, p.kind, true, some h.name, some h.name, t, p.via, p.token⟩,
          true, v⟩ who s w = (scope (askReq t v who) w && judge [rows] (askReq t v who) none s w) := by
      intro who ha hr
      simp only [allowedFor, allowedForV, hd, ha, hr, Bool.true_and, Bool.false_or, Bool.and_self, ite_true,
        Bool.false_eq_true, ite_false]
    refine ⟨rfl, key, fun vv hv who ha hr => ?_⟩
    rw [key who ha hr, hv]; rfl
  · simp at hc

/-- **only_others_no** (the gate kept, `TestAnOnlyActionIsNoControlAndAllowedSaysNo`). For a claimed write, an
`Allowed` that says yes was asked in an `AsHandlerFor` Do built from THE handle the assembly issued for the owner, for a
`who` that Do acts for and that is the recorded principal: a person's own request, `As(p)` in a module, another
module's Do, the owner's `AsHandler` Do, the owner's Do asking about another principal or another kind, `via` or login,
all get no, whatever the rows say. -/
theorem only_others_no (r : Reg) (t : Nat) (o : Only) (res op : W → Nat) (act : W → Option Nat)
    (rows : Stage St W) (scope : Req → W → Bool) (v : Option Prin) (src : Src) (c : DoCtx) (who : Prin) (s : St) (w : W)
    (hc : startDo r t v src = some c) (hown : owners o res op act w ≠ [])
    (hy : allowedFor o res op act rows scope t c who s w = true) :
    actsFor c.q who = true ∧ recOk c.recd who = true ∧
      ∃ h ∈ r.modules, ∃ p, src = .asModuleFor h p ∧ ∀ m ∈ owners o res op act w, m = h.name := by
  simp only [allowedFor, allowedForV, Bool.true_and, Bool.false_or, Bool.false_eq_true, ite_false] at hy
  split at hy
  · rename_i hg
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨hac, hd⟩, hsame⟩ := hg
    simp only [ownerDo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
    refine ⟨hsame.1, hsame.2, ?_⟩
    simp only [startDo] at hc
    cases hb : build r t src with
    | none => rw [hb] at hc; cases hc
    | some q =>
      rw [hb] at hc
      cases src with
      | asModuleFor h p =>
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        simp only [build] at hb
        split at hb
        · rename_i hh
          simp only [Option.some.injEq] at hb
          subst hb
          refine ⟨h, hh.1, p, rfl, fun m hm => ?_⟩
          have := hd.2 m hm
          simp only [Option.some.injEq] at this
          exact this.symm
        · cases hb
      | api _ _ => simp only [Option.map_some, Option.some.injEq] at hc; subst hc; cases hac
      | asPrin _ => simp only [Option.map_some, Option.some.injEq] at hc; subst hc; cases hac
      | asPrinIn _ _ => simp only [Option.map_some, Option.some.injEq] at hc; subst hc; cases hac
      | asModule _ => simp only [Option.map_some, Option.some.injEq] at hc; subst hc; cases hac
  · -- `As(who)`: no handler mark, so a claimed write is refused at the gate
    exfalso
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hown
    have hall : (owners o res op act w).all (fun m => decide ((noLoginReq t who).handler = some m)) = false := by
      simp only [List.all_eq_false, decide_eq_true_eq]
      exact ⟨m, hm, by simp [noLoginReq]⟩
    simp [guarded, judge, onlyStage, hall] at hy

/-- **owner_module_do_no** (review L-2). The owner's `AsHandler` Do acts for no principal: its `Allowed` of a claimed write
is no for every `who`, the zero principal included. -/
theorem owner_module_do_no (r : Reg) (t : Nat) (o : Only) (res op : W → Nat) (act : W → Option Nat)
    (rows : Stage St W) (scope : Req → W → Bool) (v : Option Prin) (h : Handle) (c : DoCtx) (who : Prin) (s : St)
    (w : W) (hc : startDo r t v (.asModule h) = some c) (hown : owners o res op act w ≠ []) :
    allowedFor o res op act rows scope t c who s w = false := by
  cases hy : allowedFor o res op act rows scope t c who s w with
  | false => rfl
  | true =>
    obtain ⟨-, -, h', -, p, hs, -⟩ := only_others_no r t o res op act rows scope v _ c who s w hc hown hy
    cases hs

/-- `Allowed` asked in the Do started from `src` with `v` recorded (`false` when the Do is not built). -/
def askIn (a : AskVar) (rows : Stage Nat OW) (v : Option Prin) (src : Src) (who : Prin) : Bool :=
  (startDo reg 5 v src).elim false fun c =>
    allowedForV a oOnly OW.res OW.op OW.act rows (fun _ _ => true) 5 c who 0 eR

/-- An admin (actor 10, a person, direct): logged in with a factor (`tSession` stands for `amr` with mfa), logged in
without one (`tAccess`), the Do's principal (`withoutLogin`: no login claims), the same admin as an agent, and with a
delegation chain. -/
def admMfa : Prin := ⟨some 10, .person, some [], some tSession⟩
def admPwd : Prin := ⟨some 10, .person, some [], some tAccess⟩
def admDo : Prin := ⟨some 10, .person, some [], none⟩
def admAgent : Prin := ⟨some 10, .agent, some [], none⟩
def admVia : Prin := ⟨some 10, .person, some [V.int 40], none⟩

/-- The rows: an admin with a factor in its login; Alice (actor 10) by actor alone; Bob; persons; direct requests; a row
on module 7's mark alone. -/
def mfaRows : Stage Nat OW := fun q _ _ _ => some (decide (q.actor = some 10 ∧ q.token = some tSession))
def aliceRows : Stage Nat OW := fun q _ _ _ => some (decide (q.actor = some 10))
def bobRows : Stage Nat OW := fun q _ _ _ => some (decide (q.actor = some 30))
def personRows : Stage Nat OW := fun q _ _ _ => some (decide (q.kind = .person))
def directRows : Stage Nat OW := fun q _ _ _ => some (decide (q.via = some []))
def markRows : Stage Nat OW := fun q _ _ _ => some (decide (q.handler = some 7))

/-- Witness (`only_owner_asks`, `only_others_no`, `owner_module_do_no`): `rebase` is claimed by module 7. In module 7's
`AsHandlerFor` Do for the admin, a row that needs mfa admits the admin whose login had a factor and refuses the one
whose login had none, whatever `who` the module passes (with no claims, or claiming the factor); Alice's rows let her in
there and Bob's rows do not. Alice's own request, module 7's `AsHandler` Do, the Do asking about Bob, and `z0_flow`'s
Do get no under rows that allow them; before 18.7 (`ownerAsks := false`) the owner's question was no as well. -/
theorem only_owner_witness :
    askIn {} mfaRows (some admMfa) (.asModuleFor idH admDo) admDo = true ∧
    askIn {} mfaRows (some admPwd) (.asModuleFor idH admDo) admDo = false ∧
    askIn {} mfaRows (some admPwd) (.asModuleFor idH admDo) admMfa = false ∧
    askIn {} aliceRows none (.asModuleFor idH admDo) admDo = true ∧
    askIn {} bobRows none (.asModuleFor idH admDo) admDo = false ∧
    askIn {} aliceRows (some alice) (.asPrin alice) alice = false ∧
    askIn {} aliceRows none (.asModule idH) admDo = false ∧
    askIn {} aliceRows none (.asModule idH) ⟨none, .unknown, none, none⟩ = false ∧
    askIn {} bobRows none (.asModuleFor idH admDo) bob = false ∧
    askIn {} aliceRows none (.asModule flH) admDo = false ∧
    askIn { ownerAsks := false } aliceRows none (.asModuleFor idH admDo) admDo = false := by
  decide

/-- Control (`owner_any_principal_launders`): an `Allowed` that passes the gate on the owner's mark for ANY principal.
Module 7, in a Do for the admin, asks about Bob, whom the rows allow: it gets yes, so it acts on Bob's rights while acting
for the admin. z0 answers no. -/
theorem owner_any_principal_launders :
    askIn { anyPrin := true } bobRows none (.asModuleFor idH admDo) bob = true ∧
    askIn {} bobRows none (.asModuleFor idH admDo) bob = false := by
  decide

/-- Control (`owner_ask_with_mark_launders`): an `Allowed` that judges the owner's question with the Do's own request,
its handler mark included: a row on module 7's mark alone answers yes for the admin, whom no row allows. z0 answers no. -/
theorem owner_ask_with_mark_launders :
    askIn { withMark := true } markRows none (.asModuleFor idH admDo) admDo = true ∧
    askIn {} markRows none (.asModuleFor idH admDo) admDo = false := by
  decide

/-- Control (`owner_kind_launders`, review M-1): an agent's Do (the admin's actor, kind agent) asks about the admin as a
person. Comparing the actor alone, the person rows let it in: an agent gets a person's yes. z0 compares the kind and
answers no. -/
theorem owner_kind_launders :
    askIn { actorOnly := true } personRows none (.asModuleFor idH admAgent) admDo = true ∧
    askIn {} personRows none (.asModuleFor idH admAgent) admDo = false := by
  decide

/-- Control (`owner_via_launders`, review M-1): a Do acting through a delegation chain asks about the admin acting
directly. Comparing the actor alone, a row for direct requests admits it. z0 compares `via` and answers no. -/
theorem owner_via_launders :
    askIn { actorOnly := true } directRows none (.asModuleFor idH admVia) admDo = true ∧
    askIn {} directRows none (.asModuleFor idH admVia) admDo = false := by
  decide

/-- Control (`owner_other_login_launders`, review DM-1): module 7 runs `AsHandlerFor(h, admin)` from a request whose
verifier produced Bob, and asks about the admin with no claims. Comparing `who` with the recorded principal on the
login claims alone, the gate passes and the rows judge Bob's login: the admin's question is answered with Bob's rights.
z0 compares actor, kind and `via` with the recorded principal and answers no. -/
theorem owner_other_login_launders :
    askIn { claimsOnly := true } bobRows (some bob) (.asModuleFor idH admDo) admDo = true ∧
    askIn {} bobRows (some bob) (.asModuleFor idH admDo) admDo = false := by
  decide

/-- Control (`owner_login_fabricated_launders`, review H-1): the admin logged in without a factor; the module passes a
`who` with the Do's actor, kind and `via` and a login claim it made up (the factor). Judging `who`'s claims as given, the
mfa row admits it; z0 judges the recorded login and answers no (its refusal of the made-up claim at the gate is defence
in depth: the recorded login decides either way). -/
theorem owner_login_fabricated_launders :
    askIn { judgeWho := true } mfaRows (some admPwd) (.asModuleFor idH admDo) admMfa = true ∧
    askIn {} mfaRows (some admPwd) (.asModuleFor idH admDo) admMfa = false := by
  decide

end Only

/-! ## 18.13: the stored record judged once -/

section Stored

variable {St W H R : Type}

/-- Go's `Allowed` since 18.13 (allowed.go): the scope, then the rules (`ruleOn`, which also reads the store) on the
record the store holds (`stored`: the stored record with its writers, none when not stored); a caller's Old (`old`) only
when none is stored. -/
def Eng.allowedGo (e : Eng St W H) (stored : St → W → Option R) (ruleOn : Req → Option R → St → W → Bool)
    (q : Req) (db : Db St W H) (w : W) (old : Option R) : Bool :=
  e.c.scope q w && ruleOn q ((stored db.res w).or old) db.res w

/-- Today's `Allowed` (before 18.13), the control: the rules (the allow rows and the deny rows) are tested in Go on the
caller's Old, and the filter is tested again in SQL (`sqlOn`; in Go it is `CondUnless(allowed, denied)` with the
`$request` inputs bound, `$request.writers` from the caller's `req.Writers`). The model cannot express "SQL reads the
stored fields with the caller's inputs": `sqlOn` sees the stored record only, so a control states what `sqlOn` stands for. -/
def Eng.allowedTwice (e : Eng St W H) (stored : St → W → Option R) (ruleOn sqlOn : Req → Option R → W → Bool)
    (q : Req) (db : Db St W H) (w : W) (old : Option R) : Bool :=
  e.c.scope q w && ruleOn q old w &&
    (match stored db.res w with | some r => sqlOn q (some r) w | none => true)

/-- Rule (18.13): "a question about a stored record is judged on that record, whatever Old the caller gave" (the other
fields: the record is read by the id the question names, G5b): when the rules, asked with no outer write (`via = none`),
read the record the store holds (`he`; `ruleOn` may read the rest of the store too) and a record is stored, `Allowed`
answers `Eng.allowed` (the scope and the rules on the store), the same for every `old`. The caller's Old decides only
when none is stored. `he` is the obligation on the Go (G5b), not a fact of the model; the controls show what the law
rules out. `Eng.allowed` of `allowed_in_do` is this answer. -/
theorem allowed_on_stored (e : Eng St W H) (stored : St → W → Option R)
    (ruleOn : Req → Option R → St → W → Bool)
    (he : ∀ q s w, e.c.rule q none s w = ruleOn q (stored s w) s w) (q : Req) (db : Db St W H) (w : W) (r : R)
    (hs : stored db.res w = some r) (old : Option R) :
    e.allowedGo stored ruleOn q db w old = e.allowed q db w ∧
    e.allowedGo stored ruleOn q db w old = (e.c.scope q w && ruleOn q (some r) db.res w) ∧
    (∀ g, e.allowedGo stored ruleOn q db w old = e.allowedGo stored ruleOn q db w g) := by
  have h1 : ∀ g, e.allowedGo stored ruleOn q db w g = e.allowed q db w := by
    intro g; simp [Eng.allowedGo, Eng.allowed, he, hs]
  exact ⟨h1 old, by rw [h1, Eng.allowed, he, hs], fun g => by rw [h1, h1]⟩

/-- With no stored record the caller's Old decides: "core judges the record given" (a question about a record that is not
stored). -/
theorem allowed_unstored_uses_given (e : Eng St W H) (stored : St → W → Option R)
    (ruleOn : Req → Option R → St → W → Bool) (q : Req) (db : Db St W H) (w : W) (hs : stored db.res w = none)
    (old : Option R) :
    e.allowedGo stored ruleOn q db w old = (e.c.scope q w && ruleOn q old db.res w) := by
  simp [Eng.allowedGo, hs]

/-- Corollary of `allowed_in_do`: a write that passes at a point of the Do (the record stored there) was answered yes
by Go's `Allowed` whatever Old the caller gave. -/
theorem allowedGo_in_do (e : Eng St W H) (stored : St → W → Option R)
    (ruleOn : Req → Option R → St → W → Bool)
    (he : ∀ q s w, e.c.rule q none s w = ruleOn q (stored s w) s w) (q : Req) (db : Db St W H) (w : W) (r : R)
    (hs : stored db.res w = some r) (h : (e.step q db (.write w)).isSome = true) (old : Option R) :
    e.allowedGo stored ruleOn q db w old = true := by
  rw [(allowed_on_stored e stored ruleOn he q db w r hs old).1]; exact allowed_in_do e q db w h

/-- The control differs from the law only by a stale Old: when the caller's Old is the stored record (and the SQL test
is the rule itself), today's answer is this one. -/
theorem allowedTwice_of_stored_old (e : Eng St W H) (stored : St → W → Option R)
    (ruleOn : Req → Option R → St → W → Bool) (q : Req) (db : Db St W H) (w : W) (r : R)
    (hs : stored db.res w = some r) :
    e.allowedTwice stored (fun q o w => ruleOn q o db.res w) (fun q o w => ruleOn q o db.res w) q db w (some r) =
      e.allowedGo stored ruleOn q db w (some r) := by
  simp [Eng.allowedTwice, Eng.allowedGo, hs]

/-- A one-record engine: the store is the stored record (`none`: nothing stored), every write reads it. -/
def sEng {R : Type} (ruleOn : Req → Option R → Nat → Bool) : Eng (Option R) Nat Nat where
  c := { scope := fun _ _ => true, rule := fun q _ s w => ruleOn q s w, hook := fun _ _ _ => true,
         strict := fun _ _ => true, apply := fun s _ => s, inner := fun _ _ => [] }
  depth := 4
  hs := []
  sel := fun _ _ => true

def sDb {R : Type} (s : Option R) : Db (Option R) Nat Nat := ⟨s, [], [], []⟩

/-- The row `owner eq $actor.id`. -/
def ownRule : Req → Option Nat → Nat → Bool := fun q o _ => decide (o = q.actor)

/-- `ownRule` as the law's `ruleOn` (it reads the record only). -/
def ownOn : Req → Option Nat → Option Nat → Nat → Bool := fun q o _ w => ownRule q o w

/-- The deny row "a writer may not": the record is its writers; the actor among them is refused. -/
def denyWriter : Req → Option (List Nat) → Nat → Bool := fun q o _ =>
  match q.actor, o with
  | some a, some ws => decide (a ∉ ws)
  | _, _ => true

def denyOn : Req → Option (List Nat) → Option (List Nat) → Nat → Bool := fun q o _ w => denyWriter q o w

/-- Witness and control (`TestAllowedJudgesTheStoredRecordNotTheGivenOld`): the stored record's owner is Ann (10), the
caller's Old says Bob (11). The hypothesis `he` of `allowed_on_stored` holds in this engine (by `rfl`, `stored` the
store itself). Ann gets yes (today no: the old Old is tested too), Bob gets no (today no too); with nothing stored the
given Old decides. -/
theorem allowed_twice_depends_on_given :
    (sEng ownRule).allowedGo (fun s _ => s) ownOn qA (sDb (some 10)) 0 (some 11) = true ∧
    (sEng ownRule).allowedTwice (fun s _ => s) ownRule ownRule qA (sDb (some 10)) 0 (some 11) = false ∧
    (sEng ownRule).allowedGo (fun s _ => s) ownOn { qA with actor := some 11 } (sDb (some 10)) 0 (some 11) = false ∧
    (sEng ownRule).allowedTwice (fun s _ => s) ownRule ownRule { qA with actor := some 11 } (sDb (some 10)) 0 (some 11) = false ∧
    (sEng ownRule).allowedGo (fun s _ => s) ownOn qA (sDb none) 0 (some 10) = true ∧
    (sEng ownRule).allowedGo (fun s _ => s) ownOn qA (sDb none) 0 (some 11) = false ∧
    (sEng ownRule).allowedGo (fun s _ => s) ownOn qA (sDb (some 10)) 0 (some 11) =
      (sEng ownRule).allowed qA (sDb (some 10)) 0 := by
  decide

/-- Witness and control (`TestAllowedWithStaleWritersJudgesTheStoredWriters`): the record is the stored writers `[10]`
(Ann among them), the caller's Writers omit her (`some []`), the row denies a writer. Ann gets no, Bob (11, not a
writer) still gets yes on the same stored record. Today the deny row was tested on the given Old, and the SQL re-test read
`$request.writers` bound from the caller's `req.Writers` (the same stale set), which `sqlOn` (constant yes) stands for
here: Ann gets yes. -/
theorem allowed_twice_stale_writers :
    (sEng denyWriter).allowedGo (fun s _ => s) denyOn qA (sDb (some [10])) 0 (some []) = false ∧
    (sEng denyWriter).allowedGo (fun s _ => s) denyOn { qA with actor := some 11 } (sDb (some [10])) 0 (some []) = true ∧
    (sEng denyWriter).allowedTwice (fun s _ => s) denyWriter (fun _ _ _ => true) qA (sDb (some [10])) 0 (some []) = true := by
  decide

end Stored

end Z0laws.ModuleWrite

import Z0laws.FlowTry

/-!
# FlowSettle: a step of unknown outcome settled as landed or not landed

A step whose send had no answer past the window its key is remembered in (`outcome_unknown`) has, today, one way
out: `terminate` (`retry` and the plan of `compensate` are refused, docs/flow.md). z0 adds `settle`: a principal who
looked at the target says the call landed (with what it answered) or did not land. This module states what such a
claim may do to the step row of `FlowTry` without breaking its laws.

Model. `FlowTry`'s try machine under z0's rule (`tz`), and one more action, `.settle a claim` (`SA`): delivery `a`
(the settle's transaction, which read the row) writes the row from a claim, `some o` (landed, output `o`) or `none`
(not landed). z0's settle (`sz`) is taken only when (`settleOK`): the row it read is the current one (`if_match`), the
try's outcome is unknown and the node has not ended (`once`), the try was SENT (`first ≠ none`: the row records the
send, `sent`), and the settle's instant is at or after the node's last send + `land` (`bound`: nothing in flight can
still land). Landed writes the row a read that found the effect writes (`foundRow`: the node COMMITS, done if `until`
holds of `o`, failed after the commit otherwise); not landed writes the row a read of "not done" writes
(`nextTry`: the next try, with its own key `(k + 1, 0)` and no send yet, or the node failed at `max`). So a settle IS
`FlowTry`'s `vread` then `reopen`, with the person's look in place of the adapter's read. The switches `SEng` turn
off one guard each. A claim is TRUE when it is what a read of the vendor's object answers at the settle's instant
(`readOf tz`). The laws assume `truthful`: every claim z0 TAKES is true; a claim on a row z0 refuses may be anything
(a second, contradicting claim; "landed" on a row never sent), so the guards are what keep such a claim out.

Two amendments.
* Moves (`GA`): a person's `retry` or `compensate` opens the node's next try with NO read (Go: the run's try plus one,
  the next row under the next key). z0 takes it only on the current row of a node not ended whose try was never sent
  or stores a refusal (`moveOK`); a try sent with no stored outcome (Go: `active` with `sent_at`, or `failed`
  `outcome_unknown`) is settled first. `unk` off is the old `compensate`; `inflight` off is the guard narrowed to
  `outcome_unknown` (a request still in flight passes). The model's move reads the row and opens the next try in ONE
  step; Go's are two transactions (the move raises the run's try, the driver makes the next row later, and the old row
  may turn unknown between them), so in Go the check sits at the making of the next try's row (Go-musts 9, 10).
* Outputs (`stored`): the output `o` of the try machine is the output the row stores. A landed claim's outputs are a
  claim z0 checks, never stored as given: for a call on a record the request names (`known b`) the claim's `#/id` must
  be `b` and the outputs are re-read from `b` as the flow's account; for a create (`create`) the claim names the record,
  accepted only if the flow's account made it at or after the row's `sent_at` under the step's key, its outputs
  re-read; for a call z0 cannot read back (`outside`, and a create on a target that records neither the key nor the
  request id) landed carries no outputs and is refused when a later step or the undo
  reads one. A landed claim may leave the outputs out: on a known record z0 reads them all the same (`absent`), and on a
  create that records the key it is refused, since the claim has to name the record.
  `OEng` turns off one check each; `storedTrust` is the rule before (the claim
  stored). The try machine's `o` stands for z0's read; `stored` shows that read is the bound record's. The two layers
  are not joined: `truthful` still compares the whole claim (see below).

Laws.
* `settle_is_read_reopen` and `settle_reduces` (the bridge): with z0's guards, a true settle that z0 takes is exactly
  `[.vread a, .reopen a]` of `FlowTry`, and a refused one, true or false, changes nothing; so any run whose taken
  settles are true is a `FlowTry` run.
* `settle_effect_at_most_once` (law 1 and law 2 with settles): for ANY actions whose taken settles are true, at most
  one effect, every key `(k, 0)` with `1 ≤ k ≤ max`, the sends within the budget. A not-landed settle lets the step be
  retried (the next try's key) with no double effect.
* `settle_committed_iff_effect` (B1 with settles): once the node has ended, it committed exactly when the vendor
  applied its effect, and no later action (settles included, false ones refused) changes either: the compensation
  plan, read from the rows (`FlowTry.applied_is_planned`), refunds what was taken and nothing else.
* `settle_refusals_known`: the `sent` and `once` guards refuse only claims the engine can already decide: on a row
  never sent the vendor holds no effect and nothing in flight can land (a landed claim is false:
  `unsent_has_no_effect`); on a row with a stored outcome, the stored outcome is what a read answers
  (`stored_outcome_is_known`).
* `second_settle_loses`: after a settle that took effect, every settle (any delivery, stale or fresh, any claim) is
  refused, and after any further actions whose taken settles are true the node either stays as settled (landed, or
  failed at `max`) or is on a later try: a try is settled at most once. `two_settles_one_wins` is an instance.
* `move_needs_nothing_landed` (H1, with `move_needs_nothing_landed_run`): a move on a try sent with no stored outcome
  changes nothing; a move z0 takes finds no effect of the node at the vendor, and every request of the node still in
  flight can no longer land or lands while the vendor remembers the try's refusal (`landing_remembered`: it applies
  nothing). Witnesses `settle_then_move` (the move refused, settled landed: one effect, nothing sent; settled not
  landed: try 2 once), `refused_move_once` (a re-send of a refused try lands after the move: answered refused, one
  effect). Controls `compensate_unknown_pays_twice` (`unk` off, rev1832-exp3: keys `(1, 0)`, `(2, 0)`, two effects),
  `inflight_move_pays_twice` (`inflight` off, the guard narrowed to `outcome_unknown`: a move while try 1 is in flight;
  both land, two effects).
* `settle_outputs_observed`: after any landed settle z0 accepts, every output stored is the outputs of a record the
  flow's account reads that the step may observe (`bound`: the record the request names; or one the flow's account
  made at or after `sent_at` under the step's key), and a step a later step or the undo reads has outputs stored.
  `blind_step_no_outputs`: an outside call, or a create on a target that records no key, stores no outputs and is
  refused when one is read. `settle_outputs_not_steered`: where the target makes one record per account and key
  (World), two accepted claims store the same outputs (`not_steered_world_met`: that World can hold). Control and witness
  `ann_probe` (rev1832-exp1: trusted, the victim's refund steers `pay`; z0 refuses it, and takes the true claim with
  its outputs re-read); `each_output_check_bites` (one check off each: `idEq`, `reread`, `maker`, `after`, `keyEq`,
  `noOuts`, `unread`); `unkeyed_create_chooses` (`unkeyed` off: on a target that records no key the settler chooses
  between two records of the flow's own account; Go-must 11).
* The claim with no outputs. `absent_is_the_right_claim`: on a known record it is answered as the claim that names that
  record; `absent_refused_unreadable`: where a step declares an output and z0 cannot read it back it stays refused;
  `given_as_before`: a claim
  with outputs, and any claim on a step that names no record, is answered as before. `settle_outputs_observed` and
  `settle_outputs_not_steered` hold of it. Witness and controls `absent_claim_reads_the_record` (the rule before refused
  it, for a step that declares outputs; taken as "no outputs", a later step reads what nobody observed). `naming_catches_the_wrong_record`: what a claim
  with outputs still catches, a person who looked at another record.
Witnesses of the first five: `settle_landed_continues` (the answer lost past the window; settled landed: done, one effect, no send
after), `settle_not_landed_retries_once` (the request lost; settled not landed; try 2 sent and applied: one effect;
the lost request cannot land), `two_settles_one_wins` (a second, FALSE claim refused; `truthful` holds). Controls,
each turning one guard of `SEng` off on a run that is `truthful` for z0, and breaking a law:
`settle_before_landing_pays_twice` (`bound` off: a TRUE "not landed" while the request is in flight; two effects),
`settle_landed_on_unsent` (`sent` off: a FALSE "landed" on a row never sent commits a payment never taken, B1 broken;
z0 refuses it and sends the row as a first send, whatever the clock), `second_settle_overrides_loses_refund` (`once`
off: a second, FALSE claim reopens the settled try; the ended node's row no longer holds the applied effect, B1
broken, no refund planned), `settle_ended_row_rewritten` (`once` off: a FALSE "landed" on a node ended failed with no
stored outcome rewrites it done with no effect), `settle_on_stored_outcome_pays_twice` (`once` off: a FALSE "not
landed" on a row that stores an applied outcome pays twice). The World: `settle_wrong_not_landed_pays_twice` and
`settle_wrong_landed_commits_nothing` (a false claim that every guard takes pays twice, or plans a refund of nothing).

What it does NOT say. That a taken claim is true: z0 cannot read what the person read; the laws assume it
(`truthful`) and the two World controls show what a false claim costs. `truthful` reads the vendor at the settle's
instant; a person who looked BEFORE the last send + L and settles after it may claim "not landed" of a request still in
flight then (Go-must 6). The output layer (`stored`) and the try machine are not joined in one theorem: that z0's
read of the record shows the call's effect is FlowTry's World line on reads; `settle_outputs_not_steered` needs the
target's idempotency (`hu`). A move after a stored refusal leaves a state outside FlowTry's
invariant (a request of the old try may still land), so the laws of `srun` are not stated over `GA`;
`move_needs_nothing_landed` is the step's fact, and the rest is the vendor's memory of the refused key (FlowTry's
World: it remembers a key until the first send + W, and a re-send leaves only while now + L < first + W). WHO may
settle: a row of the `flow_runs` table naming the action, as for every move (`Kinds`, the judge); no principal kind
is modelled. The run's status: the step row is `FlowTry`'s; that a landed settle lets the run go on (`FlowMoves`' `adv` reads the row ended done) and that a
not-landed one leaves the run `incident` for a `retry` (its `again` then the reopen of the next try, already done
here) are Go-musts, not theorems of `FlowMoves` (which has no settle event). The window the Go calls
`outcome_unknown` is not a guard here: the laws hold for a settle at any instant at or after the bound, so they hold
for the narrower Go. The vendor here keeps a key it has seen; a fence on the run's try (Go-must 4b) is not modelled.

The world the Go must make true (each a test; 7 and 8 are `Schedule`'s).
1. `settle` is a move of `flow_runs` (`$request.action` `settle`, scope `flow_runs:settle`), judged by the table like
   `retry` and `terminate`; the seed opens none; no principal kind is hard-coded: an app's row may require
   `$actor.kind` person (docs/flow.md says so). The request names the step row (its node; an `each` item's node,
   flow.go:160; an undo's node `undo:<step>`), not just the run. The step row records who settled (the principal,
   its kind and `via`) and when.
2. It is taken only for a step row whose outcome is unknown (`failed` with `outcome_unknown`, or `active` with
   `sent_at` and no answer: sent, no stored outcome, as `settleOK`'s `once` and `sent`) of an `incident` run, in
   one SERIALIZABLE transaction that reads and writes that row (`if_match`); any second settle of the row, racing or
   later, is 422 (`second_settle_loses`, `two_settles_one_wins`, `second_settle_overrides_loses_refund`,
   `settle_ended_row_rewritten`).
3. The send records on the step row, in a committed transaction BEFORE the request leaves, the first-send instant of
   the try (`sent_at`) and the last send instant (`last_sent_at`), both the database's `now()`; the key window W is
   counted from `sent_at`, never from the row's `created_at`, and the step's try is re-sent under its key only while
   `now() + L < sent_at + W` (FlowTry's `resend_near_window_end_pays_twice`), L the client deadline plus the
   acceptance bound; the client deadline is ABSOLUTE from the committed `last_sent_at`
   (`context.WithDeadline(last_sent_at + Lclient)`, not flow_driver.go:807's `context.WithTimeout` from the send).
   The driver's `wall().After(created_at + keyWindow)` (flow_driver.go:786-787: the instance's clock, from the row's
   making, no L margin) goes. A row with no `sent_at` (made, then the run paused) is never made `outcome_unknown`: at
   resume it is sent under its key as a first send (`unsent_has_no_effect`, `settle_landed_on_unsent`); `settle`
   refuses it (422). docs/flow.md:272-274 ("a pause longer than the window ... makes it `outcome_unknown` at resume,
   and then only `terminate` applies") is rewritten: a row never sent is sent at resume; an unknown one may be
   settled, retried after a "not landed", or terminated.
4. `settle` refuses (422) before `last_sent_at + L`, compared with the database's `now()` in the settle's own
   transaction, never an instance's clock (`settle_before_landing_pays_twice`).
4b. (Recommended, defence in depth) The run's token guard (`TokenGuard`, token.go:43) checks the forward call's try
    against the run's `try`, so a request of an older try still in flight after a "not landed" and a `retry` is refused
    by z0's own api, whatever the clocks; the laws do not rely on it (Go-must 4 is the defence they prove).
5. Landed is stored as the call's answer with the outputs Go-must 6 computes: `until`/`expect` judged on them;
   done: the step `completed`, the run `running` again and woken (`fl.Drives`, flow.go:99, takes `settle` when it
   lands) and driven from the next step; not done: the step failed AFTER it committed (planned and compensated).
   Not landed stores a definite refusal (`failed`, `no` with a code of its own, listed in `CallRefusals`,
   judge.go:44, so that no `expect` walks past it: `stepKept`, flow_driver.go:595); the run stays `incident`; `retry`
   then opens the next try under `run:step:<try+1>`, never the old key, and `compensate` no longer counts the step as
   a target (`settle_not_landed_retries_once`).
6. (rewritten) A landed claim's outputs are a claim z0 checks, never stored as given (settle.go:87 at b93383aa
   stores them as given; rev1832-exp1). In the settle's transaction, read as the flow's account (judged by the rows, as
   any step's read), and `until`/`expect` judged on the outputs so computed (`settle_outputs_observed`,
   `settle_outputs_not_steered`, `ann_probe`, `each_output_check_bites`):
   (a) a call whose request names its target id: a claim with `outputs` left out is taken as it is, and one that gives
       them must have at `#/id` that id, else 422 `bad_claim` (`idEq`); left out is the member absent (or null), never an
       empty object, which is a claim that lacks the outputs the step declares, 422 as before; every output is
       computed from z0's read of that record, as the step's answer would be (a step that declares NO output is not in the
       model: it lands with none and with no read, as before, also when the record is gone, or a true "landed" would be
       refused),
       none from the claim (`reread`); a record the flow's account cannot read is 422; an operation whose answer is
       not the record at `id` (`evaluate`, flow_driver.go:902-907, and any such operation) is (c); with the outputs left
       out nothing says which record the person looked at, so the page that asks names it first
       (`naming_catches_the_wrong_record`; with them only a step that declares an output of the record's `id` says it);
   (b) a create: the claim names the record the call made; z0 reads it and takes it only if the flow's account made it
       (`maker`), at or after the row's `sent_at` by the database's clock (`after`), and under the step's key
       `run:node:try`, or with the step's request id (`keyEq`); the outputs are computed from that read; otherwise
       422, and the person settles "not landed" or leaves the run `incident`; a target that records neither is (c);
       a target that records the key makes one record per account and key (its idempotency, `hu` of
       `settle_outputs_not_steered`: a requirement on the target, FlowTry's key World);
   (c) a call z0 cannot read back (an outside endpoint, no record; a create per 11): landed only with no outputs
       (`noOuts`), and 422 when any `$steps.<node>` reference anywhere in the run's version reads an output of the
       step, item-local ones of an `each` body included (a request, `when`, `end`, an `each` over it, `until`/
       `expect`, a wait's `until` or deadline, the undo), computed by the definition's reference walker
       (`itemReading`'s), never from a hand list (`unread`; `blind_step_no_outputs`).
   The re-read gives the record NOW, not the answer at the call: a field changed since the call is stored at its
   current value (FlowTry's World line on reads); docs/flow.md "Settle" says so.
   docs/flow.md "Settle" says: the person's claim is the landed bit (and, for a create, which record); the person
   looks at the target AFTER the instant z0 shows (`last_sent_at + L`); a wrong "not landed" pays twice, a wrong
   "landed" plans a refund of nothing (`settle_wrong_not_landed_pays_twice`, `settle_wrong_landed_commits_nothing`);
   the outputs are z0's own read, so a row that grants `settle` lends no authority over a record the flow did not
   name or make. Tests: rev1832-exp1 (Ann names the victim's refund: 422, the victim unpaid); one test per check.
9. (H1) A node's next try is never opened while its latest row was SENT with no stored outcome, whatever its status:
   `active` with `sent_at`, or `failed` with `outcome_unknown`, of any try; forward steps, undo nodes (`undo:<step>`)
   and `each` items alike. This is `moveOK`'s guard (`move_needs_nothing_landed`; controls
   `compensate_unknown_pays_twice`, `inflight_move_pays_twice`: a guard narrowed to `failed` `outcome_unknown` pays
   twice). `retry` and `compensate` answer it early: `noUnknownStep` (hooks.go:358 at b93383aa) reads the LATEST row
   of each node (not only `try = run.try`) and refuses (422 `outcome_unknown`) such a row; in `moveRun`'s `compensate`
   (hooks.go:324) it runs first, before `nothingToUndo` and before any wait is cancelled; the engine's retry after a
   landed settle is `retryRun`, with the same check. `terminate`, `pause`, `resume` and `settle` are not refused by
   it: they open no try (`FlowMoves.terminate_sends_nothing`), and `settle` is how the row is resolved (Go-must 2);
   the refusals (and `planning`'s detail) name settle. A move after a stored refusal opens the next try at once: safe
   by the vendor's memory of the refused key (`refused_move_once`; FlowTry's adapter line), and for z0's own api by
   the 4b fence too (the call's row must be `active`, so a request of a try whose row is `failed` is refused).
10. The guard of 9 lives where the next try opens, in the same transaction: the step Hook's create of a node's row at
    a try above its latest row refuses (422 `outcome_unknown`) when that latest row was sent with no stored outcome.
    The move's check alone does not suffice: Go's move and the making of the next row are two transactions (the move
    raises the run's try; `advance`, flow_driver.go:664-668, and `undo`, flow_compensate.go:89-95, re-make the row
    later), and between them an `active` row sent before can turn `outcome_unknown` at its older try (`sent()` past
    the window). The driver turns the Hook's refusal into an incident `outcome_unknown` and does not re-make the row;
    `advance` and `undo` never re-make a lower-try row whose code is `outcome_unknown`. Test: step `a` sent at try 1, its answer lost, the row `active`; the run an incident for another reason (a driver
    fault, flow_driver.go:526, or `operation_gone` with the row kept, :771-774); a `retry` more than W after
    `sent_at` is 422; with that check bypassed (and the same through `undo` with `compensate` after the plan), the
    next row's create is 422, the run is `incident` `outcome_unknown`, and nothing is sent under `run:a:2`.
11. A create on a target that records neither the step's key nor its request id is
    6(c): z0 cannot tell which record the call made, so landed is taken only with no outputs, and 422 when a later
    step or the undo reads one (`blind_step_no_outputs`). No "the only record" rule and no key carried into the
    target. Control `unkeyed_create_chooses` (with 6(b)'s checks alone the settler picks among the flow's own
    records). Test: such a create settled landed with an output read later is 422; with none read, landed with no
    outputs is taken.
-/

namespace Z0laws.FlowSettle

open Z0laws.FlowTry

/-- `FlowTry`'s actions and a settle: delivery `a` writes its row from a claim, `some o` landed with output `o`,
`none` not landed. -/
inductive SA
  | t (x : TA)
  | settle (a : Nat) (claim : Option Nat)

/-- The guards a control turns off, one each: the try's outcome unknown and the node not ended (`once`), the try sent
(`sent`), the settle at or after the last send + `land` (`bound`); a move (`GA.move`) refused on a try sent whose
outcome is not stored (`unk`), also while its request may be in flight (`inflight`; off: only past the window, Go's
`outcome_unknown`). z0: all on. -/
structure SEng where
  once : Bool := true
  sent : Bool := true
  bound : Bool := true
  unk : Bool := true
  inflight : Bool := true

def sz : SEng := {}

/-- The settle is taken: the row read is the current one, and the guards on. -/
def settleOK (e : SEng) (P : Pm) (w : TW) (s : Row) : Bool :=
  fresh tz w s && (!e.once || (s.fin == none && s.out == none)) && (!e.sent || s.first != none) &&
    (!e.bound || decide (s.last + P.land ≤ w.now))

/-- The row a claim writes: landed, the row of a read that found the effect; not landed, the next try. -/
def settleRow (P : Pm) (w : TW) (s : Row) : Option Nat → Row
  | some o => foundRow tz P w s o
  | none => nextTry P w s

def sstep (e : SEng) (P : Pm) (w : TW) : SA → TW
  | .t x => tstep tz P w x
  | .settle a c =>
    match (w.loc a).snap with
    | some s => if settleOK e P w s then put w a (settleRow P w s c) else w
    | none => w

def srun (e : SEng) (P : Pm) (acts : List SA) : TW := acts.foldl (sstep e P) tw0

/-- The action's claim, if the engine takes it, is what a read of the vendor's object answers at its instant. -/
def claimOK (e : SEng) (P : Pm) (w : TW) : SA → Bool
  | .settle a c =>
    match (w.loc a).snap with
    | some s => !settleOK e P w s || c == readOf tz w
    | none => true
  | .t _ => true

/-- Every claim the engine takes is true (a refused claim may be anything). -/
def truthful (e : SEng) (P : Pm) : TW → List SA → Bool
  | _, [] => true
  | w, x :: xs => claimOK e P w x && truthful e P (sstep e P w x) xs

/-! ## The bridge: a true settle is a read and a reopen -/

/-- A true settle that z0 takes is `FlowTry`'s `vread` then `reopen` by the same delivery. -/
theorem rdOK_tz (P : Pm) (s : Row) (t : Nat) (fo : Option Nat) :
    rdOK tz P s (some (t, fo)) = if s.last + P.land ≤ t then some fo else none := by
  simp [rdOK, tz]

theorem settle_is_read_reopen (P : Pm) (w : TW) (a : Nat) (s : Row) (hs : (w.loc a).snap = some s)
    (hok : settleOK sz P w s = true) :
    sstep sz P w (.settle a (readOf tz w)) = [TA.vread a, TA.reopen a].foldl (tstep tz P) w := by
  have hok0 := hok
  simp only [settleOK, sz, fresh_tz, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq] at hok0
  obtain ⟨⟨⟨hv, hfin, hout⟩, hfirst⟩, hb⟩ := hok0
  cases hc : readOf tz w with
  | none =>
    simp [sstep, hs, hok, settleRow, tstep, fresh_tz, hv, hfin, hfirst, reopenRow, tz_read, rdOK_tz, hb, hc, put, nextTry, foundRow_tz,
      Function.update_idem]
  | some o =>
    simp [sstep, hs, hok, settleRow, tstep, fresh_tz, hv, hfin, hfirst, reopenRow, tz_read, rdOK_tz, hb, hc, put, nextTry, foundRow_tz,
      Function.update_idem]

/-- One action whose claim, if z0 takes it, is true is a list of `FlowTry` actions. -/
theorem settle_step (P : Pm) (w : TW) (x : SA) (hx : claimOK sz P w x = true) :
    ∃ tas : List TA, sstep sz P w x = tas.foldl (tstep tz P) w := by
  cases x with
  | t x => exact ⟨[x], rfl⟩
  | settle a c =>
    rcases hs : (w.loc a).snap with _ | s
    · exact ⟨[], by simp [sstep, hs]⟩
    · by_cases hok : settleOK sz P w s = true
      · have hc : c = readOf tz w := by simpa [claimOK, hs, hok] using hx
        subst hc
        exact ⟨_, settle_is_read_reopen P w a s hs hok⟩
      · exact ⟨[], by simp [sstep, hs, hok]⟩

/-- Rule (the bridge): "a settle whose claim is true is a read of the target and a reopen; a refused one changes
nothing". From any state, a run of `SA` whose taken settles are true is a run of `FlowTry`'s actions under z0's rule. -/
theorem settle_reduces (P : Pm) : ∀ (acts : List SA) (w : TW), truthful sz P w acts = true →
    ∃ tas : List TA, acts.foldl (sstep sz P) w = tas.foldl (tstep tz P) w
  | [], w, _ => ⟨[], rfl⟩
  | x :: xs, w, h => by
    simp only [truthful, Bool.and_eq_true] at h
    obtain ⟨t1, h1⟩ := settle_step P w x h.1
    obtain ⟨t2, h2⟩ := settle_reduces P xs _ h.2
    refine ⟨t1 ++ t2, ?_⟩
    rw [List.foldl_cons, h2, h1, List.foldl_append]

theorem srun_trun (P : Pm) (acts : List SA) (h : truthful sz P tw0 acts = true) :
    ∃ tas : List TA, srun sz P acts = trun tz P tas :=
  settle_reduces P acts tw0 h

/-! ## Laws 1, 2 and B1 with settles -/

/-- Rule ("a step settled not landed may be retried without a double effect; one settled landed is not sent
again"): for ANY actions (any deliveries, crashes, vendor answers, instants) whose taken settles are true, with
`land < win` and a validated `max`: the vendor applied at most one effect, every key sent is `(k, 0)` with
`1 ≤ k ≤ max`, the try is between 1 and `max`, and the sends are within the budget. -/
theorem settle_effect_at_most_once (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List SA)
    (ht : truthful sz P tw0 acts = true) :
    (srun sz P acts).eff.length ≤ 1 ∧
    (∀ c ∈ (srun sz P acts).log, c.key.2 = 0 ∧ 1 ≤ c.key.1 ∧ c.key.1 ≤ P.max) ∧
    1 ≤ (srun sz P acts).row.k ∧ (srun sz P acts).row.k ≤ P.max ∧ (srun sz P acts).log.length ≤ P.budget := by
  obtain ⟨tas, e⟩ := srun_trun P acts ht
  rw [e]
  obtain ⟨a, b, -⟩ := node_effect_at_most_once P hLW h1 tas
  obtain ⟨c, d, f, -⟩ := tries_bounded P hLW h1 tas
  exact ⟨a, b, c, d, f⟩

/-- Rule (with settles: "compensation stays consistent"): for ANY actions whose taken settles are true, once the
node has ended (done, failed, settled landed, failed at `max`): the vendor applied an effect for it exactly when its
row holds an applied outcome, and no further actions whose taken settles are true change the effects or the row. -/
theorem settle_committed_iff_effect (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List SA)
    (ht : truthful sz P tw0 acts = true) (hf : (srun sz P acts).row.fin ≠ none) :
    ((srun sz P acts).eff ≠ [] ↔ committedRow (srun sz P acts).row = true) ∧
    ∀ more : List SA, truthful sz P (srun sz P acts) more = true →
      (more.foldl (sstep sz P) (srun sz P acts)).eff = (srun sz P acts).eff ∧
      (more.foldl (sstep sz P) (srun sz P acts)).row = (srun sz P acts).row := by
  obtain ⟨tas, e⟩ := srun_trun P acts ht
  rw [e] at hf ⊢
  obtain ⟨hc, hm⟩ := committed_iff_effect P hLW h1 tas hf
  refine ⟨hc, fun more hmore => ?_⟩
  obtain ⟨mt, hmt⟩ := settle_reduces P more (trun tz P tas) hmore
  rw [hmt, ← trun_append]
  exact hm mt

/-! ## The guards refuse only what the engine knows -/

/-- Rule ("the call row records that nothing was sent"): on a row whose try was never sent, the vendor holds no
effect, a read answers not done, and no request in flight can still land: a claim "landed" is false, and the row can
be sent as a first send, whatever the clock. -/
theorem unsent_has_no_effect {P : Pm} {w : TW} (hi : Inv P w) (hf : w.row.first = none) :
    w.eff = [] ∧ readOf tz w = none ∧ ∀ c ∈ w.fl, c.t0 + P.land ≤ w.now := by
  have he : w.eff = [] := by
    cases hE : w.eff with
    | nil => rfl
    | cons e es =>
      obtain ⟨he1, t, hm⟩ := hi.effK e (by simp [hE])
      rw [he1] at hm
      obtain ⟨-, h2⟩ := hi.mem _ _ _ hm
      obtain ⟨f, hf', -⟩ := h2 rfl
      rw [hf] at hf'; cases hf'
  refine ⟨he, by simp [readOf_tz, he], fun c hc => ?_⟩
  obtain ⟨-, hk, -, hlt, heq⟩ := hi.cp c hc
  by_cases hck : c.key.1 = w.row.k
  · obtain ⟨f, hf', -⟩ := heq hck
    rw [hf] at hf'; cases hf'
  · exact hlt (lt_of_le_of_ne hk hck)

/-- What a read answers when the outcome `r` is the truth. -/
def resRead : Res → Option Nat
  | .ok o => some o
  | .no => none

/-- A stored outcome is what a read answers: `ok o` the output `o`, `no` not done. -/
theorem stored_outcome_is_known {P : Pm} {w : TW} (hi : Inv P w) (h2 : Inv2 P w) {r : Res}
    (ho : w.row.out = some r) : readOf tz w = resRead r := by
  cases r with
  | ok o =>
    obtain ⟨t, hm⟩ := h2.out _ ho
    have hmem := h2.memE t o hm
    have hl := hi.eff
    cases hE : w.eff with
    | nil => rw [hE] at hmem; cases hmem
    | cons e es =>
      cases es with
      | cons _ _ => rw [hE] at hl; simp at hl
      | nil =>
        rw [hE, List.mem_singleton] at hmem
        subst hmem
        simp [readOf_tz, hE, resRead]
  | no =>
    obtain ⟨t, hm⟩ := h2.out _ ho
    have he : w.eff = [] := by
      cases hE : w.eff with
      | nil => rfl
      | cons e es =>
        obtain ⟨he1, t', hm'⟩ := hi.effK e (by simp [hE])
        rw [he1, hm] at hm'
        cases hm'
    simp [readOf_tz, he, resRead]

/-- Rule ("a settle never overrides what z0 knows"): after ANY actions whose taken settles are true, the two guards
that refuse a claim refuse only claims the engine can decide from the row: a row never sent holds no effect and
nothing that can land (`sent`); a row with a stored outcome has its answer (`once`). -/
theorem settle_refusals_known (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List SA)
    (ht : truthful sz P tw0 acts = true) :
    ((srun sz P acts).row.first = none → (srun sz P acts).eff = [] ∧ readOf tz (srun sz P acts) = none ∧
      ∀ c ∈ (srun sz P acts).fl, c.t0 + P.land ≤ (srun sz P acts).now) ∧
    ∀ r, (srun sz P acts).row.out = some r →
      readOf tz (srun sz P acts) = resRead r := by
  obtain ⟨tas, e⟩ := srun_trun P acts ht
  rw [e]
  have hi : Inv P (trun tz P tas) := inv_run P hLW tas tw0 (inv0 P h1)
  have h2 : Inv2 P (trun tz P tas) := inv2_run P hLW tas tw0 (inv0 P h1) (inv2_0 P)
  exact ⟨unsent_has_no_effect hi, fun r ho => stored_outcome_is_known hi h2 ho⟩

/-! ## Once -/

/-- The row a settle wrote refuses every settle: it has ended, or its new try was never sent. -/
theorem settled_row_refuses (P : Pm) {w : TW} (hsn : ∀ b s, (w.loc b).snap = some s → s.ver ≤ w.row.ver)
    {a : Nat} {s : Row} (c : Option Nat) (b : Nat) (c' : Option Nat) :
    sstep sz P (put w a (settleRow P w s c)) (.settle b c') = put w a (settleRow P w s c) := by
  set r := settleRow P w s c with hr
  have hver : r.ver = w.row.ver + 1 := by
    rw [hr]; cases c with
    | some o => simp [settleRow, foundRow_tz]
    | none => simp only [settleRow, nextTry]; split_ifs <;> rfl
  have hend : r.fin ≠ none ∨ r.first = none := by
    rw [hr]; cases c with
    | some o => left; simp [settleRow, foundRow_tz]
    | none =>
      simp only [settleRow, nextTry]
      split_ifs
      · right; rfl
      · left; simp
  by_cases hb : b = a
  · subst hb
    have hsn' : ((put w b r).loc b).snap = some r := by simp [put]
    have : settleOK sz P (put w b r) r = false := by
      rcases hend with h | h
      · simp [settleOK, sz, h]
      · simp [settleOK, sz, h]
    simp only [sstep, hsn', this, Bool.false_eq_true, ↓reduceIte]
  · rcases hs : ((put w a r).loc b).snap with _ | s'
    · simp only [sstep, hs]
    · have hs' : (w.loc b).snap = some s' := by simpa [put, Function.update_of_ne hb] using hs
      have := hsn b s' hs'
      have : settleOK sz P (put w a r) s' = false := by
        simp only [settleOK, fresh_tz, put, hver]
        simp only [Bool.and_eq_false_iff]
        left; left; left; simp; omega
      simp only [sstep, hs, this, Bool.false_eq_true, ↓reduceIte]

/-- Rule ("a step is settled once; a second settle loses"). After ANY actions whose taken settles are true, a settle
that z0 takes leaves a state in which every settle (any delivery, its snapshot stale or fresh, any claim) is refused;
and after any further actions whose taken settles are true, the node either stays exactly as settled and ended, or is on a
LATER try than the one settled: no try is settled twice. -/
theorem second_settle_loses (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List SA)
    (ht : truthful sz P tw0 acts = true) (w : TW) (hw : srun sz P acts = w) (a : Nat) (s : Row)
    (hs : (w.loc a).snap = some s) (hok : settleOK sz P w s = true) :
    (∀ b c', sstep sz P (sstep sz P w (.settle a (readOf tz w))) (.settle b c') =
      sstep sz P w (.settle a (readOf tz w))) ∧
    ∀ more : List SA, truthful sz P (sstep sz P w (.settle a (readOf tz w))) more = true →
      ((more.foldl (sstep sz P) (sstep sz P w (.settle a (readOf tz w)))).row =
          (sstep sz P w (.settle a (readOf tz w))).row ∧ (sstep sz P w (.settle a (readOf tz w))).row.fin ≠ none) ∨
      w.row.k < (more.foldl (sstep sz P) (sstep sz P w (.settle a (readOf tz w)))).row.k := by
  obtain ⟨tas, e⟩ := srun_trun P acts ht
  have hi : Inv P w := by rw [← hw, e]; exact inv_run P hLW tas tw0 (inv0 P h1)
  have hw' : sstep sz P w (.settle a (readOf tz w)) = put w a (settleRow P w s (readOf tz w)) := by
    simp [sstep, hs, hok]
  set w' := sstep sz P w (.settle a (readOf tz w)) with hw'def
  refine ⟨fun b c' => by rw [hw']; exact settled_row_refuses P (fun b s h => (hi.snap b s h).1) _ b c', ?_⟩
  intro more hm
  have hi' : Inv P w' := by
    rw [hw'def, settle_is_read_reopen P w a s hs hok]
    exact inv_run P hLW _ w hi
  obtain ⟨mt, hmt⟩ := settle_reduces P more w' hm
  rw [hmt]
  have hok0 := hok
  simp only [settleOK, sz, fresh_tz, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hok0
  have hsw : s = w.row := (hi.snap a s hs).2 hok0.1.1.1
  have hrow : w'.row = settleRow P w s (readOf tz w) := by rw [hw']; rfl
  have hfin := (outcome_final P hLW hi' mt).2
  cases hc : readOf tz w with
  | some o =>
    have hf : w'.row.fin ≠ none := by rw [hrow, hc]; simp [settleRow, foundRow_tz]
    exact Or.inl ⟨(hfin hf).1, hf⟩
  | none =>
    by_cases hk : s.k < P.max
    · right
      have hk' : w'.row.k = w.row.k + 1 := by rw [hrow, hc, ← hsw]; simp [settleRow, nextTry, hk]
      have := k_mono P hLW hi' mt
      omega
    · left
      have hf : w'.row.fin ≠ none := by rw [hrow, hc]; simp [settleRow, nextTry, hk]
      exact ⟨(hfin hf).1, hf⟩

/-! ## Witnesses and controls -/

/-- Try 1 sent at 0; it lands and is applied (output 5); its answer is lost; the clock passes the window. -/
def lostAnswer : List SA := [.t (.read 0), .t (.send 0), .t (.land 0 (some 5)), .t .tick, .t .tick, .t .tick]

/-- Try 1 sent at 0; the request is lost (it never lands); the clock passes the window. -/
def lostRequest : List SA := [.t (.read 0), .t (.send 0), .t .tick, .t .tick, .t .tick]

/-- Witness (landed continues the run): the answer lost past the window (no re-send allowed: `3 + 1 ≥ 0 + 3`), the
claim "landed, 5" is true; the node is done holding the effect, one effect; a redelivery then sends nothing. -/
theorem settle_landed_continues :
    let acts := lostAnswer ++ [.settle 0 (some 5)]
    truthful sz FlowTry.P0 tw0 acts = true ∧ (srun sz FlowTry.P0 acts).row.fin = some true ∧
    (srun sz FlowTry.P0 acts).row.out = some (.ok 5) ∧ (srun sz FlowTry.P0 acts).eff = [((1, 0), 5)] ∧
    (srun sz FlowTry.P0 (acts ++ [.t (.read 1), .t (.send 1)])).log.length = 1 := by
  decide

/-- Witness (not landed, retried once): the request lost, the claim "not landed" is true; try 2 opens under key
`(2, 0)`, is sent, applied and stored: done, one effect; the lost request of try 1 can no longer land. -/
theorem settle_not_landed_retries_once :
    let acts := lostRequest ++ [.settle 0 none, .t (.send 0), .t (.land 0 (some 6)), .t (.store 0), .t (.land 0 (some 5))]
    truthful sz FlowTry.P0 tw0 acts = true ∧ (srun sz FlowTry.P0 acts).row.fin = some true ∧
    (srun sz FlowTry.P0 acts).eff = [((2, 0), 6)] ∧ (srun sz FlowTry.P0 acts).log.map (·.key) = [(2, 0), (1, 0)] := by
  decide

/-- Witness (once, an instance of `second_settle_loses`): deliveries 0 and 1 read the unknown row; 0 settles landed
(true); 1's settle, "not landed" (FALSE), from its stale snapshot is refused, and so is a third delivery's after it
reads the settled row: the first settle stands, and the run is `truthful` (only taken claims must be true). -/
theorem two_settles_one_wins :
    let a1 := lostAnswer ++ [.t (.read 1), .settle 0 (some 5), .settle 1 none]
    let a2 := lostAnswer ++ [.settle 0 (some 5), .t (.read 2), .settle 2 none]
    truthful sz FlowTry.P0 tw0 a1 = true ∧ truthful sz FlowTry.P0 tw0 a2 = true ∧
    (srun sz FlowTry.P0 a1).row.out = some (.ok 5) ∧ (srun sz FlowTry.P0 a1).row.fin = some true ∧
    (srun sz FlowTry.P0 a2).row.out = some (.ok 5) := by
  decide

/-- Control (`bound` off): a settle at 0, while the request of try 1 is in flight, says "not landed", which is TRUE
then; try 2 is sent; both requests land: two effects. z0 refuses the settle (`0 + 1 ≤ 0` fails), re-sends try 1 under
its key: one effect. -/
theorem settle_before_landing_pays_twice :
    let acts : List SA := [.t (.read 0), .t (.send 0), .settle 0 none, .t (.send 0), .t (.land 0 (some 5)),
      .t (.land 0 (some 6))]
    truthful { bound := false } FlowTry.P0 tw0 acts = true ∧ (srun { bound := false } FlowTry.P0 acts).eff.length = 2 ∧
    truthful sz FlowTry.P0 tw0 acts = true ∧ (srun sz FlowTry.P0 acts).eff.length = 1 := by
  decide

/-- Control (`sent` off): a row made and never sent (the run paused), "landed" (FALSE) claimed after the bound: the
node is done and committed with no effect (B1 broken: a refund of a payment never taken would be planned). z0 refuses
the claim (so the run is `truthful`), and the row, sent as a first send long after it was made, is applied once and
done. -/
theorem settle_landed_on_unsent :
    let acts : List SA := [.t (.read 0), .t .tick, .t .tick, .settle 0 (some 5)]
    truthful sz FlowTry.P0 tw0 acts = true ∧
    committedRow (srun { sent := false } FlowTry.P0 acts).row = true ∧ (srun { sent := false } FlowTry.P0 acts).eff = [] ∧
    (srun { sent := false } FlowTry.P0 acts).row.fin = some true ∧
    (srun sz FlowTry.P0 acts).row = FlowTry.row0 ∧
    (srun sz FlowTry.P0 (acts ++ (List.replicate 30 (.t .tick)) ++
      [.t (.send 0), .t (.land 0 (some 5)), .t (.store 0)])).eff = [((1, 0), 5)] ∧
    (srun sz FlowTry.P0 (acts ++ (List.replicate 30 (.t .tick)) ++
      [.t (.send 0), .t (.land 0 (some 5)), .t (.store 0)])).row.fin = some true := by
  decide

/-- Control (`once` off): after the true "landed" settle, a second claim "not landed" (FALSE) reopens the try: the
node stays ended but its row no longer holds the applied effect (B1 broken), so the plan would not refund the payment
taken. z0 refuses the second claim (the run is `truthful`). -/
theorem second_settle_overrides_loses_refund :
    let acts := lostAnswer ++ [.settle 0 (some 5), .t (.read 1), .settle 1 none]
    truthful sz FlowTry.P0 tw0 acts = true ∧
    (srun { once := false } FlowTry.P0 acts).eff.length = 1 ∧
    (srun { once := false } FlowTry.P0 acts).row.fin ≠ none ∧
    committedRow (srun { once := false } FlowTry.P0 acts).row = false ∧
    committedRow (srun sz FlowTry.P0 acts).row = true := by
  decide

/-- The request of try 1 lost; a read past the bound says not done; the run stops retrying (`giveUp` with `stop`):
the node ended failed with no stored outcome. -/
def endedFailed : List SA := lostRequest ++ [.t (.vread 0), .t (.giveUp 0 true)]

/-- Control (`once` off, the end half): a FALSE "landed" on a node that ended failed with no stored outcome rewrites
it done and committed with no effect (B1 broken); z0 refuses it, because the node has ended. -/
theorem settle_ended_row_rewritten :
    let acts := endedFailed ++ [.settle 0 (some 5)]
    (srun sz FlowTry.P0 endedFailed).row.fin = some false ∧ (srun sz FlowTry.P0 endedFailed).row.out = none ∧
    truthful sz FlowTry.P0 tw0 acts = true ∧
    (srun sz FlowTry.P0 acts).row = (srun sz FlowTry.P0 endedFailed).row ∧
    (srun { once := false } FlowTry.P0 acts).row.fin = some true ∧
    committedRow (srun { once := false } FlowTry.P0 acts).row = true ∧ (srun { once := false } FlowTry.P0 acts).eff = [] := by
  decide

/-- `until` false of output 5. -/
def P1 : Pm := { FlowTry.P0 with done := fun o => o != 5 }

/-- Try 1 applied (output 5) and its answer stored; `until` false below `max`: the row holds `ok 5`, the node not
ended. -/
def storedOk : List SA := [.t (.read 0), .t (.send 0), .t (.land 0 (some 5)), .t (.store 0), .t .tick, .t .tick]

/-- Control (`once` off, the stored-outcome half): a FALSE "not landed" on a row that stores `ok 5` opens try 2, and
a second effect follows; z0 refuses it (the outcome is stored), so the run is `truthful` and has one effect. -/
theorem settle_on_stored_outcome_pays_twice :
    let acts := storedOk ++ [.settle 0 none, .t (.send 0), .t (.land 0 (some 6))]
    (srun sz P1 storedOk).row.out = some (.ok 5) ∧ (srun sz P1 storedOk).row.fin = none ∧
    truthful sz P1 tw0 acts = true ∧ (srun sz P1 acts).eff.length = 1 ∧
    (srun { once := false } P1 acts).eff.length = 2 := by
  decide

/-- Control (the World): every guard on, the claim "not landed" FALSE (the request landed): try 2 pays again. -/
theorem settle_wrong_not_landed_pays_twice :
    let acts := lostAnswer ++ [.settle 0 none, .t (.send 0), .t (.land 0 (some 6))]
    truthful sz FlowTry.P0 tw0 acts = false ∧ (srun sz FlowTry.P0 acts).eff.length = 2 := by
  decide

/-- Control (the World): every guard on, the claim "landed" FALSE (the request was lost): the node commits with no
effect, so a refund of nothing would be planned. -/
theorem settle_wrong_landed_commits_nothing :
    let acts := lostRequest ++ [.settle 0 (some 5)]
    truthful sz FlowTry.P0 tw0 acts = false ∧ (srun sz FlowTry.P0 acts).eff = [] ∧
    committedRow (srun sz FlowTry.P0 acts).row = true ∧ (srun sz FlowTry.P0 acts).row.fin = some true := by
  decide

/-! ## A move never opens a new try of a row that may have landed -/

/-- The actions of the Go engine around a settle: `FlowTry`'s and settles (`SA`), and a person's move that opens the
node's next try (`retry`, `compensate`: Go adds one to the run's try and the driver makes the node's next row under the
next key, with NO read of the target). -/
inductive GA
  | a (x : SA)
  | move (a : Nat)

/-- The move is taken on the row it read: the current one, the node not ended, and its try never sent or answered
refused (a stored `no`). z0 (`unk`) refuses a try sent whose outcome is not stored (Go: `active` with `sent_at`, or
`failed` `outcome_unknown`); `unk` off is the old `compensate`, which opened the next try of such a row; `inflight`
off refuses it only past the key's window (the guard narrowed to `outcome_unknown`). A try that stores an applied
effect is never reopened. -/
def moveOK (e : SEng) (P : Pm) (w : TW) (s : Row) : Bool :=
  fresh tz w s && s.fin == none && (s.first == none || s.out == some .no ||
    (s.out == none && (!e.unk || (!e.inflight && winOK tz P w.now s.first))))

def gstep (e : SEng) (P : Pm) (w : TW) : GA → TW
  | .a x => sstep e P w x
  | .move a =>
    match (w.loc a).snap with
    | some s => if moveOK e P w s then put w a (nextTry P w s) else w
    | none => w

def grun (e : SEng) (P : Pm) (acts : List GA) : TW := acts.foldl (gstep e P) tw0

/-- A landing of a key the vendor remembers applies nothing and leaves its memory. -/
theorem landing_remembered {P : Pm} {w : TW} {fl' : List Cp} {c : Cp} {acc : Option Nat} {t : Nat} {r : Res}
    (hm : w.mem c.key = some (t, r)) (hn : w.now < t + P.win) :
    (landing P w fl' c acc).eff = w.eff ∧ (landing P w fl' c acc).mem = w.mem := by
  simp [landing, hm, hn, answer]

/-- Rule ("no move re-sends a call whose row may have landed"). In any state of `FlowTry`'s invariants (every
state that FlowTry's actions and true settles reach: `move_needs_nothing_landed_run`): a move on a row whose try was
sent and has no stored outcome changes nothing; and a move z0 takes is on a try the vendor has not applied, and every
request of the node still in flight either can no longer land, or lands while the vendor remembers the try's refusal
(so it is answered refused and applies nothing: `landing_remembered`). -/
theorem move_needs_nothing_landed (P : Pm) {w : TW} (hi : Inv P w) (h2 : Inv2 P w) (a : Nat) (s : Row)
    (hs : (w.loc a).snap = some s) :
    (s.first ≠ none → s.out = none → gstep sz P w (.move a) = w) ∧
    (moveOK sz P w s = true → w.eff = [] ∧ ∀ c ∈ w.fl, c.t0 + P.land ≤ w.now ∨
      ∃ t, w.mem c.key = some (t, .no) ∧ c.t0 + P.land < t + P.win) := by
  refine ⟨fun hf ho => ?_, fun hok => ?_⟩
  · have : moveOK sz P w s = false := by
      cases hfs : s.first with
      | none => exact absurd hfs hf
      | some f => simp [moveOK, sz, hfs, ho]
    simp [gstep, hs, this]
  · simp only [moveOK, sz, fresh_tz, Bool.not_true, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_false,
      Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hv, -⟩, hcase⟩ := hok
    have hsw : s = w.row := (hi.snap a s hs).2 hv
    subst hsw
    rcases hcase with hf | ho
    · obtain ⟨he, -, hfl⟩ := unsent_has_no_effect hi hf
      exact ⟨he, fun c hc => Or.inl (hfl c hc)⟩
    · have hr := stored_outcome_is_known hi h2 ho
      have he : w.eff = [] := by
        cases hE : w.eff with
        | nil => rfl
        | cons e es => simp [readOf_tz, hE, resRead] at hr
      refine ⟨he, fun c hc => ?_⟩
      obtain ⟨hk2, hk, -, hlt, heq⟩ := hi.cp c hc
      by_cases hck : c.key.1 = w.row.k
      · right
        obtain ⟨f, hf, hft, hfw⟩ := heq hck
        obtain ⟨t, hm⟩ := h2.out _ ho
        obtain ⟨-, hmf⟩ := hi.mem _ _ _ hm
        obtain ⟨f', hf', hf't⟩ := hmf rfl
        rw [hf] at hf'
        cases hf'
        have hkey : c.key = (w.row.k, 0) := Prod.ext hck hk2
        exact ⟨t, by rw [hkey]; exact hm, by omega⟩
      · exact Or.inl (hlt (lt_of_le_of_ne hk hck))

/-- `move_needs_nothing_landed` at every state FlowTry's actions and true settles reach. -/
theorem move_needs_nothing_landed_run (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List SA)
    (ht : truthful sz P tw0 acts = true) (a : Nat) (s : Row) (hs : ((srun sz P acts).loc a).snap = some s)
    (hok : moveOK sz P (srun sz P acts) s = true) :
    (srun sz P acts).eff = [] ∧ ∀ c ∈ (srun sz P acts).fl, c.t0 + P.land ≤ (srun sz P acts).now ∨
      ∃ t, (srun sz P acts).mem c.key = some (t, .no) ∧ c.t0 + P.land < t + P.win := by
  obtain ⟨tas, e⟩ := srun_trun P acts ht
  rw [e] at hs hok ⊢
  exact (move_needs_nothing_landed P (inv_run P hLW tas tw0 (inv0 P h1))
    (inv2_run P hLW tas tw0 (inv0 P h1) (inv2_0 P)) a s hs).2 hok

/-- Witness (H1: the person settles first). The answer of try 1 lost past the window: the move is refused; settled
landed, the node is done with one effect and a later move and a redelivery send nothing. The request of try 1 lost: the
move is refused; settled not landed, try 2 opens under `(2, 0)`, is sent and applied once. -/
theorem settle_then_move :
    let a1 : List GA := lostAnswer.map .a ++ [.move 0, .a (.settle 0 (some 5)), .move 0, .a (.t (.read 1)),
      .a (.t (.send 1))]
    let a2 : List GA := lostRequest.map .a ++ [.move 0, .a (.settle 0 none), .a (.t (.send 0)),
      .a (.t (.land 0 (some 6))), .a (.t (.store 0))]
    (grun sz FlowTry.P0 (lostAnswer.map .a ++ [.move 0])).row = (grun sz FlowTry.P0 (lostAnswer.map .a)).row ∧
    (grun sz FlowTry.P0 a1).eff = [((1, 0), 5)] ∧ (grun sz FlowTry.P0 a1).log.length = 1 ∧
    (grun sz FlowTry.P0 a1).row.fin = some true ∧
    (grun sz FlowTry.P0 (lostRequest.map .a ++ [.move 0])).row = (grun sz FlowTry.P0 (lostRequest.map .a)).row ∧
    (grun sz FlowTry.P0 a2).eff = [((2, 0), 6)] ∧ (grun sz FlowTry.P0 a2).row.fin = some true := by
  decide

/-- Delivery 0 sends try 1; delivery 1 re-sends it; the re-send lands refused and delivery 1 stores the refusal; a move
opens try 2 at once (no read: Go's retry of a refused step); try 2 is sent; the first request of try 1 lands while the
vendor remembers the refusal; try 2 is applied. -/
def refusedThenMove : List GA :=
  [.a (.t (.read 0)), .a (.t (.send 0)), .a (.t (.read 1)), .a (.t (.send 1)), .a (.t (.land 0 none)),
    .a (.t (.store 1)), .move 1, .a (.t (.send 1)), .a (.t (.land 1 none)), .a (.t (.land 0 (some 6)))]

/-- Witness (a move after a stored refusal, `move_needs_nothing_landed`'s second half): the request of try 1 still in
flight when the move opens try 2 lands after it and is answered refused; one effect, under `(2, 0)`. -/
theorem refused_move_once :
    (grun sz FlowTry.P0 refusedThenMove).eff = [((2, 0), 6)] ∧
    (grun sz FlowTry.P0 refusedThenMove).log.map (·.key) = [(2, 0), (1, 0), (1, 0)] ∧
    (grun sz FlowTry.P0 refusedThenMove).row.k = 2 := by
  decide

/-- Control (`unk` off, the old `compensate`: rev1832-exp3, undo keys `undo:2` and `undo:3`): the answer of try 1 lost
past the window; the move opens try 2 with no read and no settle; try 2 is sent and applied: two effects. z0 refuses
the move: one effect, nothing sent after. -/
theorem compensate_unknown_pays_twice :
    let acts : List GA := lostAnswer.map .a ++ [.move 0, .a (.t (.send 0)), .a (.t (.land 0 (some 6)))]
    (grun { unk := false } FlowTry.P0 acts).eff.length = 2 ∧
    (grun { unk := false } FlowTry.P0 acts).log.map (·.key) = [(2, 0), (1, 0)] ∧
    (grun sz FlowTry.P0 acts).eff.length = 1 ∧ (grun sz FlowTry.P0 acts).log.length = 1 := by
  decide

/-- Control (`inflight` off: the guard narrowed to Go's `outcome_unknown`):
try 1 is sent at 0 and its request is in flight; the run is an incident for another reason, and a move at 0 passes
the narrowed guard (the row is inside its window, not `outcome_unknown`) and opens try 2; try 2 is sent; both land:
two effects. z0 refuses the move: one effect. -/
theorem inflight_move_pays_twice :
    let acts : List GA := [.a (.t (.read 0)), .a (.t (.send 0)), .move 0, .a (.t (.send 0)),
      .a (.t (.land 0 (some 6))), .a (.t (.land 0 (some 5)))]
    (grun { inflight := false } FlowTry.P0 acts).eff.length = 2 ∧
    (grun { inflight := false } FlowTry.P0 acts).log.map (·.key) = [(2, 0), (1, 0)] ∧
    (grun sz FlowTry.P0 acts).eff.length = 1 := by
  decide

/-! ## The outputs a landed settle stores (the settler never steers the flow) -/

/-- A record of the target as the flow's account reads it: its id, the account that made it, the instant it was made,
the key it was made under (`none`: the target records none), one more value (an amount, a status). Assumption: the
call's answer on a known record, or on the record it made, is that record as re-read now (an operation whose answer is
something else is `outside`, Go-must 6(a)). -/
structure Rc where
  id : Nat
  maker : Nat
  made : Nat
  key : Option Nat
  val : Nat
deriving DecidableEq

/-- A step's outputs: the id of its record and one value; later steps and the undo read them. -/
structure Out where
  id : Nat
  val : Nat
deriving DecidableEq

def Rc.out (r : Rc) : Out := ⟨r.id, r.val⟩

/-- What the call targets: a record the request names (`known b`), a record the call makes (`create`), an outside
endpoint with no record z0 can read (`outside`). -/
inductive Tgt
  | known (b : Nat)
  | create
  | outside

/-- The settled step: its target, its key (the idempotency key, or the request id), its row's `sent_at`, whether any
`$steps.<node>` reference of the run's version reads an output of it (a later step, the undo, item-local ones),
and whether the target records the key or the request id on what it
makes (`keyed`). -/
structure Stp where
  tgt : Tgt
  key : Nat
  sentAt : Nat
  read : Bool
  keyed : Bool

/-- The target's records as the flow's account reads them in the settle's transaction (the read is judged by the
rows, as any step's: a record the account may not read is not in it). -/
abbrev View := List Rc

def look (v : View) (i : Nat) : Option Rc := v.find? (·.id == i)

theorem look_mem {v : View} {i : Nat} {r : Rc} (h : look v i = some r) : r ∈ v ∧ r.id = i := by
  unfold look at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The checks of a landed claim's outputs a control turns off, one each: the claim's `#/id` is the bound id
(`idEq`); the outputs are re-read from the record as the flow's account, never taken from the claim (`reread`); a
created record was made by the flow's account (`maker`), at or after the row's `sent_at` (`after`), under the step's
key on a target that records it (`keyEq`); a create on a target that records neither the key nor the request id
counts as an outside call (`unkeyed`); an outside call lands with no outputs
(`noOuts`) and only when nothing reads one (`unread`). z0: all on. `after` is defence in depth: no step reaches a
record of the flow's account under the step's key `run:node:try` made before `sent_at` (the request leaves after
`sent_at` commits, and no one else acts as the flow's account); its control is hand-built. -/
structure OEng where
  idEq : Bool := true
  reread : Bool := true
  maker : Bool := true
  after : Bool := true
  keyEq : Bool := true
  unkeyed : Bool := true
  noOuts : Bool := true
  unread : Bool := true
  /-- A landed claim with no outputs on a known record is taken, its outputs read from that record; off: refused, the rule
  before. -/
  absent : Bool := true
  /-- A control: such a claim is taken and stores no outputs. -/
  absentBlank : Bool := false

def oz : OEng := {}

@[simp] theorem oz_unread : oz.unread = true := rfl
@[simp] theorem oz_idEq : oz.idEq = true := rfl
@[simp] theorem oz_reread : oz.reread = true := rfl
@[simp] theorem oz_noOuts : oz.noOuts = true := rfl
@[simp] theorem oz_absent : oz.absent = true := rfl
@[simp] theorem oz_absentBlank : oz.absentBlank = false := rfl

def keyOK (st : Stp) (r : Rc) : Bool := r.key == some st.key

def madeOK (g : OEng) (fa : Nat) (st : Stp) (r : Rc) : Bool :=
  (!g.maker || r.maker == fa) && (!g.after || decide (st.sentAt ≤ r.made)) &&
    (!g.keyEq || !st.keyed || keyOK st r)

/-- The step's outputs cannot be read back: an outside call, or (`unkeyed`) a create on a target that records no key. -/
def blindT (g : OEng) (st : Stp) : Bool :=
  match st.tgt with
  | .outside => true
  | .create => g.unkeyed && !st.keyed
  | .known _ => false

/-- The outputs a landed settle stores (`some none`: none), or `none`: refused. `fa` is the flow's account, `c` the
outputs claimed (`none`: no outputs). -/
def stored (g : OEng) (fa : Nat) (v : View) (st : Stp) : Option Out → Option (Option Out)
  | none =>
    if blindT g st then (if g.unread && st.read then none else some none)
    else
      match st.tgt with
      | .known b =>
        if g.absentBlank then some none else if g.absent then (look v b).map fun r => some r.out else none
      | _ => none
  | some o =>
    if blindT g st then (if g.noOuts then none else if g.unread && st.read then none else some (some o))
    else
      match st.tgt with
      | .known b =>
        if g.idEq && o.id != b then none
        else if g.reread then (look v o.id).map fun r => some r.out else some (some o)
      | .create =>
        match look v o.id with
        | some r => if madeOK g fa st r then some (some (if g.reread then r.out else o)) else none
        | none => none
      | .outside => none

/-- The rule before this amendment (Go-must 6, "z0 trusts the claim"): the claimed outputs are stored. -/
def storedTrust (c : Option Out) : Option (Option Out) := some c

/-- The record `r` is one the settled step may observe: the record its request names, or, on a target that records
the key, one the flow's account made at or after the row's `sent_at` under the step's key. An outside call, and a
create on a target that records no key, observe none. -/
def bound (fa : Nat) (st : Stp) (r : Rc) : Bool :=
  match st.tgt with
  | .known b => r.id == b
  | .create => st.keyed && r.maker == fa && decide (st.sentAt ≤ r.made) && keyOK st r
  | .outside => false

/-- `o` is the flow's own observation for the step: the outputs of a record of the view that the step may observe. -/
def observed (fa : Nat) (v : View) (st : Stp) (o : Out) : Bool := v.any fun r => r.out == o && bound fa st r

theorem blindT_oz (st : Stp) : blindT oz st = (match st.tgt with
    | .outside => true
    | .create => !st.keyed
    | .known _ => false) := by
  cases h : st.tgt <;> simp [blindT, h, oz]

/-- Rule ("a step whose outputs z0 cannot read back lands with none"). An
outside call, or a create on a target that records neither the key nor the request id: a landed settle z0 accepts
stores no outputs, and is refused when a later step or the undo reads one. -/
theorem blind_step_no_outputs (fa : Nat) (v : View) (st : Stp) (c out : Option Out)
    (hb : st.tgt = .outside ∨ (st.tgt = .create ∧ st.keyed = false)) (h : stored oz fa v st c = some out) :
    out = none ∧ st.read = false := by
  have hbt : blindT oz st = true := by
    rcases hb with hb | ⟨hb, hk⟩
    · simp [blindT_oz, hb]
    · simp [blindT_oz, hb, hk]
  cases c with
  | none =>
    cases hr : st.read
    · simp only [stored, hbt, hr, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨h.symm, rfl⟩
    · simp [stored, hbt, hr] at h
  | some o => simp only [stored, hbt, show oz.noOuts = true from rfl, ↓reduceIte, reduceCtorEq] at h

/-- Rule ("a settle never lets the settler steer the flow; its outputs are a claim z0 checks"). For ANY
view, step and claim: after a landed settle z0 accepts, every output stored is the flow's own observation (the outputs
of a record the flow's account reads, which the request names or which the flow's account made after the send under
the step's key), and a step a later step or the undo reads has outputs stored; a step whose outputs z0 cannot read back
stores none (`blind_step_no_outputs`). -/
theorem settle_outputs_observed (fa : Nat) (v : View) (st : Stp) (c out : Option Out)
    (h : stored oz fa v st c = some out) :
    (st.read = true → out ≠ none) ∧ ∀ o, out = some o → observed fa v st o = true := by
  by_cases hbt : blindT oz st = true
  · have hb : st.tgt = .outside ∨ (st.tgt = .create ∧ st.keyed = false) := by
      rw [blindT_oz] at hbt
      cases ht : st.tgt with
      | outside => exact Or.inl rfl
      | create => exact Or.inr ⟨rfl, by simpa [ht] using hbt⟩
      | known b => simp [ht] at hbt
    obtain ⟨ho, hr⟩ := blind_step_no_outputs fa v st c out hb h
    subst ho
    exact ⟨by simp [hr], by simp⟩
  · simp only [Bool.not_eq_true] at hbt
    cases c with
    | none =>
      cases ht : st.tgt with
      | known b =>
        cases hl : look v b with
        | none => simp [stored, hbt, ht, hl] at h
        | some r =>
          simp only [stored, hbt, ht, hl, oz_absent, oz_absentBlank, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hm, hid⟩ := look_mem hl
          refine ⟨by simp, fun o' ho' => ?_⟩
          cases ho'
          simp only [observed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨r, hm, rfl, by simp [bound, ht, hid]⟩
      | create => simp [stored, hbt, ht] at h
      | outside => simp [stored, hbt, ht] at h
    | some o =>
      simp only [stored, hbt, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : st.tgt with
      | known b =>
        simp only [ht, oz, Bool.true_and, bne_iff_ne, ne_eq, ite_not, ↓reduceIte] at h
        split_ifs at h with hb
        cases hl : look v o.id with
        | none => simp [hl] at h
        | some r =>
          simp only [hl, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hm, hid⟩ := look_mem hl
          refine ⟨by simp, fun o' ho' => ?_⟩
          cases ho'
          simp only [observed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨r, hm, rfl, by simp [bound, ht, hid, hb]⟩
      | create =>
        have hk : st.keyed = true := by simpa [blindT_oz, ht] using hbt
        simp only [ht] at h
        cases hl : look v o.id with
        | none => simp [hl] at h
        | some r =>
          simp only [hl, show oz.reread = true from rfl, ↓reduceIte] at h
          split_ifs at h with hok
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hm, -⟩ := look_mem hl
          refine ⟨by simp, fun o' ho' => ?_⟩
          cases ho'
          simp only [madeOK, oz, hk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
          simp only [observed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          refine ⟨r, hm, rfl, ?_⟩
          simp only [bound, ht, hk, Bool.true_and, Bool.and_eq_true]
          exact hok
      | outside => simp [ht] at h

/-- Rule (the claim does not choose): where the target makes one record per account and key (`hu`, its
idempotency: World), any two landed claims z0 accepts for the same step and view store the same outputs. A claim says
"landed" and, for a create on a target that records the key, names the record; z0's read decides every value. -/
theorem settle_outputs_not_steered (fa : Nat) (v : View) (st : Stp)
    (hu : ∀ r1 ∈ v, ∀ r2 ∈ v, r1.maker = r2.maker → r1.key = r2.key → r1.key ≠ none → r1 = r2)
    (c1 c2 o1 o2 : Option Out) (h1 : stored oz fa v st c1 = some o1) (h2 : stored oz fa v st c2 = some o2) :
    o1 = o2 := by
  by_cases hbt : blindT oz st = true
  · have hb : st.tgt = .outside ∨ (st.tgt = .create ∧ st.keyed = false) := by
      rw [blindT_oz] at hbt
      cases ht : st.tgt with
      | outside => exact Or.inl rfl
      | create => exact Or.inr ⟨rfl, by simpa [ht] using hbt⟩
      | known b => simp [ht] at hbt
    rw [(blind_step_no_outputs fa v st c1 o1 hb h1).1, (blind_step_no_outputs fa v st c2 o2 hb h2).1]
  simp only [Bool.not_eq_true] at hbt
  have known_out : ∀ b c o, st.tgt = .known b → stored oz fa v st c = some o →
      ∃ r, look v b = some r ∧ o = some r.out := by
    intro b c o ht h
    cases c with
    | none =>
      cases hl : look v b with
      | none => simp [stored, hbt, ht, hl] at h
      | some r => exact ⟨r, rfl, by simpa [stored, hbt, ht, hl] using h.symm⟩
    | some x =>
      simp only [stored, hbt, Bool.false_eq_true, ↓reduceIte, ht, show oz.idEq = true from rfl,
        show oz.reread = true from rfl, Bool.true_and, bne_iff_ne, ne_eq, ite_not] at h
      split_ifs at h with hb
      cases hl : look v x.id with
      | none => simp [hl] at h
      | some r =>
        simp only [hl, Option.map_some, Option.some.injEq] at h
        exact ⟨r, by rw [← hb]; exact hl, h.symm⟩
  have create_out : ∀ c o, st.tgt = .create → stored oz fa v st c = some o →
      ∃ r ∈ v, r.maker = fa ∧ r.key = some st.key ∧ o = some r.out := by
    intro c o ht h
    have hk : st.keyed = true := by simpa [blindT_oz, ht] using hbt
    cases c with
    | none => simp [stored, hbt, ht] at h
    | some x =>
      simp only [stored, hbt, Bool.false_eq_true, ↓reduceIte, ht] at h
      cases hl : look v x.id with
      | none => simp [hl] at h
      | some r =>
        simp only [hl, show oz.reread = true from rfl, ↓reduceIte] at h
        split_ifs at h with hok
        simp only [Option.some.injEq] at h
        obtain ⟨hm, -⟩ := look_mem hl
        simp only [madeOK, oz, hk, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, keyOK] at hok
        obtain ⟨⟨hmk, -⟩, hkey⟩ := hok
        exact ⟨r, hm, hmk, hkey, h.symm⟩
  cases ht : st.tgt with
  | known b =>
    obtain ⟨r1, hl1, e1⟩ := known_out b c1 o1 ht h1
    obtain ⟨r2, hl2, e2⟩ := known_out b c2 o2 ht h2
    rw [hl1] at hl2
    cases hl2
    rw [e1, e2]
  | create =>
    obtain ⟨r1, hm1, hf1, hk1, e1⟩ := create_out c1 o1 ht h1
    obtain ⟨r2, hm2, hf2, hk2, e2⟩ := create_out c2 o2 ht h2
    have := hu r1 hm1 r2 hm2 (by rw [hf1, hf2]) (by rw [hk1, hk2]) (by rw [hk1]; simp)
    subst this
    rw [e1, e2]
  | outside => simp [blindT_oz, ht] at hbt

/-- Rule ("a landed settle may leave the outputs out"): for a call on a record its request names, a claim with no outputs
is the claim that names that record: z0 answers both alike, whatever other value the second one gives. So asking for the
outputs decides nothing z0 stores. -/
theorem absent_is_the_right_claim (fa : Nat) (v : View) (st : Stp) {b : Nat} (hb : st.tgt = .known b) (val : Nat) :
    stored oz fa v st none = stored oz fa v st (some ⟨b, val⟩) := by
  simp [stored, blindT_oz, hb]

/-- Rule ("a step whose output cannot be read back stays refused"), of a step that declares an output (every step here
does; one that declares none has nothing to read back and lands as before): with no outputs given, a known record the flow's account
cannot read, a create on a target that records the key (the claim has to name the record), and a step z0 cannot read back
whose output is read, are each refused. -/
theorem absent_refused_unreadable (fa : Nat) (v : View) (st : Stp)
    (h : (∃ b, st.tgt = .known b ∧ look v b = none) ∨ (st.tgt = .create ∧ st.keyed = true) ∨
      ((st.tgt = .outside ∨ (st.tgt = .create ∧ st.keyed = false)) ∧ st.read = true)) :
    stored oz fa v st none = none := by
  rcases h with ⟨b, hb, hl⟩ | ⟨ht, hk⟩ | ⟨ht | ⟨ht, hk⟩, hr⟩
  · simp [stored, blindT_oz, hb, hl]
  · simp [stored, blindT_oz, ht, hk]
  · simp [stored, blindT_oz, ht, hr]
  · simp [stored, blindT_oz, ht, hk, hr]

/-- Rule ("a settle that gives outputs behaves as before"): the rule before (`absent` off) and this one answer every claim
with outputs alike, and every claim on a step that names no record. -/
theorem given_as_before (fa : Nat) (v : View) (st : Stp) (c : Option Out)
    (h : c ≠ none ∨ ∀ b, st.tgt ≠ .known b) : stored oz fa v st c = stored { absent := false } fa v st c := by
  cases c with
  | some o => rfl
  | none =>
    have h := h.resolve_left (by simp)
    cases ht : st.tgt with
    | known b => exact absurd ht (h b)
    | create => simp [stored, blindT, ht, oz]
    | outside => simp [stored, blindT, ht, oz]

/-- Ann's probe (rev1832-exp1). The flow's account is 1. The victim's refund 7 was made by account 2 at 0. The step
`a` reserves (a create, key 11, sent at 5, on a target that records the key) and `pay {id: $steps.a.rid}` reads its
output. The call made reservation 8 (account 1, at 6, key 11). Records the checks refuse: 9, made by account 2 after
the send under its own key 11; 6, the flow's, made before the send under key 11; 10, the flow's, after it under
another key (another run's call). -/
def victim : Rc := ⟨7, 2, 0, none, 40⟩
def resv : Rc := ⟨8, 1, 6, some 11, 40⟩
def other : Rc := ⟨9, 2, 7, some 11, 50⟩
def older : Rc := ⟨6, 1, 2, some 11, 30⟩
def sibling : Rc := ⟨10, 1, 7, some 12, 60⟩
def vAll : View := [victim, resv, other, older, sibling]
def reserve : Stp := ⟨.create, 11, 5, true, true⟩
/-- A call on the known record 8 (`refund {id: 8}`), its outputs read by the undo. -/
def onResv : Stp := ⟨.known 8, 11, 5, true, true⟩

/-- Control (the old rule, Go-must 6 before this amendment) and witness: Ann, who may not pay, settles `a` landed with
`rid` = the victim's refund; trusted, the stored output names a record the flow's account did not make, made before
the send, and `pay` acts on it with the flow's authority. z0 refuses the claim; the true claim, even with a wrong
amount, is accepted and stores what the flow reads of reservation 8. -/
theorem ann_probe :
    storedTrust (some victim.out) = some (some victim.out) ∧ observed 1 vAll reserve victim.out = false ∧
    stored oz 1 vAll reserve (some victim.out) = none ∧
    stored oz 1 vAll reserve (some ⟨8, 999⟩) = some (some resv.out) := by
  decide

/-- Controls (each check bites): with one check off, z0's refusal becomes an accepted claim whose stored outputs are
no observation of the flow (`observed` false): `idEq` (a claim naming the victim's refund on a call on record 8),
`reread` (the amount of the claim), `maker` (account 2's record made after the send), `after` (the flow's record made
before the send), `keyEq` (the flow's record of another call), `noOuts` (an outside call carrying outputs). `unread`
off: a read outside step is accepted with no outputs, so a later step reads a value no one observed. z0 takes an
unread outside step with no outputs. -/
theorem each_output_check_bites :
    stored oz 1 vAll onResv (some victim.out) = none ∧
    stored { idEq := false } 1 vAll onResv (some victim.out) = some (some victim.out) ∧
    observed 1 vAll onResv victim.out = false ∧
    stored { reread := false } 1 vAll onResv (some ⟨8, 999⟩) = some (some ⟨8, 999⟩) ∧
    observed 1 vAll onResv ⟨8, 999⟩ = false ∧
    stored oz 1 vAll reserve (some other.out) = none ∧
    stored { maker := false } 1 vAll reserve (some other.out) = some (some other.out) ∧
    observed 1 vAll reserve other.out = false ∧
    stored oz 1 vAll reserve (some older.out) = none ∧
    stored { after := false } 1 vAll reserve (some older.out) = some (some older.out) ∧
    observed 1 vAll reserve older.out = false ∧
    stored oz 1 vAll reserve (some sibling.out) = none ∧
    stored { keyEq := false } 1 vAll reserve (some sibling.out) = some (some sibling.out) ∧
    observed 1 vAll reserve sibling.out = false ∧
    stored oz 1 vAll ⟨.outside, 11, 5, false, false⟩ (some ⟨99, 1⟩) = none ∧
    stored { noOuts := false } 1 vAll ⟨.outside, 11, 5, false, false⟩ (some ⟨99, 1⟩) = some (some ⟨99, 1⟩) ∧
    observed 1 vAll ⟨.outside, 11, 5, false, false⟩ ⟨99, 1⟩ = false ∧
    stored oz 1 vAll ⟨.outside, 11, 5, true, false⟩ none = none ∧
    stored { unread := false } 1 vAll ⟨.outside, 11, 5, true, false⟩ none = some none ∧
    stored oz 1 vAll ⟨.outside, 11, 5, false, false⟩ none = some none := by
  decide

/-- Witness and controls of a claim with no outputs, on the call on record 8 whose output the undo reads. z0 stores what the
flow reads of record 8; the rule before refused the claim (`absent` off). Taken as "no outputs" (`absentBlank`), the undo
would read a value nobody observed, on a record the flow can read and on one it cannot, where z0 refuses. -/
theorem absent_claim_reads_the_record :
    stored oz 1 vAll onResv none = some (some resv.out) ∧
    stored { absent := false } 1 vAll onResv none = none ∧
    stored { absentBlank := true } 1 vAll onResv none = some none ∧
    stored { absentBlank := true } 1 [victim] onResv none = some none ∧ stored oz 1 [victim] onResv none = none := by
  decide

/-- What a claim with outputs still catches, where one of them is the record's id: a person who looked at another record. Naming it is refused; leaving the
outputs out says nothing of the record looked at, so the page names the record before the claim. -/
theorem naming_catches_the_wrong_record :
    stored oz 1 vAll onResv (some other.out) = none ∧ stored oz 1 vAll onResv none = some (some resv.out) := by
  decide

/-- Witness (the World of `settle_outputs_not_steered` can hold): Ann's view without the records the controls add, one
record per account and key; the true claim is taken, Ann's refused. -/
theorem not_steered_world_met :
    let v : View := [victim, resv]
    (∀ r1 ∈ v, ∀ r2 ∈ v, r1.maker = r2.maker → r1.key = r2.key → r1.key ≠ none → r1 = r2) ∧
    stored oz 1 v reserve (some ⟨8, 7⟩) = some (some resv.out) ∧ stored oz 1 v reserve (some victim.out) = none := by
  decide

/-- Control (`unkeyed` off, why Go-must 11 counts such a create as outside): a target that records no key, on which
the flow's account made two records after the send (this run's call and another run's): with the create's checks
alone, a claim naming either is taken, they store different outputs, and neither is an observation the step may make
(which record the call made is unknown): the settler chooses. z0 refuses both; it takes "landed" with no outputs only
when nothing reads one (`blind_step_no_outputs`). -/
theorem unkeyed_create_chooses :
    let v : View := [⟨8, 1, 6, none, 40⟩, ⟨12, 1, 7, none, 70⟩]
    let st : Stp := ⟨.create, 11, 5, true, false⟩
    stored { unkeyed := false } 1 v st (some ⟨8, 40⟩) = some (some ⟨8, 40⟩) ∧
    stored { unkeyed := false } 1 v st (some ⟨12, 70⟩) = some (some ⟨12, 70⟩) ∧
    observed 1 v st ⟨8, 40⟩ = false ∧
    stored oz 1 v st (some ⟨8, 40⟩) = none ∧ stored oz 1 v st (some ⟨12, 70⟩) = none ∧
    stored oz 1 v st none = none ∧ stored oz 1 v { st with read := false } none = some none := by
  decide

end Z0laws.FlowSettle

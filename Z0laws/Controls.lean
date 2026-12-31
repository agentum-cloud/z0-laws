import Mathlib.Tactic
import Z0laws.Cond3

/-!
# Controls: which write controls a document offers (the probe)

A document (a get, an entry of a list, a target in `_embedded`) offers write controls: update, patch, delete, restore
and the moves (`POST /orders/{id}/approve`). z0 filters them by asking the resource's Rule, read-only, in the
read's snapshot: the PROBE. A control the probe hides is left out of the document, and
MCP `run` does not send it.

Model. A record is a map from fields to values (`Rec F V := F → Option V`, z0's `model.Record`; a field that is not
in the map is `none`). A snapshot is `Snap := Id → Option Rec`, one REPEATABLE READ View. A Rule sees a request
(`Req`: actor, operation, the move's name `action`, `Old`, `New`) and a Reader, which reads the snapshot; it is a
pure function of these, so by its type it reads nothing else. Its answer is a scope (a predicate on the id and the
record), a Deny, an error, a recovered panic, or `InsufficientScope` (the typed refusal that carries a step-up).

* The REAL write of id `i` stored as `r` is accepted by the rule (before commit; a unique index is not modelled) iff
  the rule answers a scope that holds `Old` and `New` (`accepts`): a Deny, an error, a panic and `InsufficientScope`
  all refuse it.
* The PROBE of a control asks the rule ONE request built from the stored record (`probeReq`): update and patch with
  `New = Old` (the write that changes nothing); delete and restore with `New` none, the real request itself; a move
  `(m, f, To, Input)` as a patch with `action = m` and `New = Old ⊕ {f := To}` with the Input fields REMOVED (an
  absent input is unknown). The control is hidden iff that answer is a Deny or a scope that excludes the stored
  record (`Hides`); every other answer keeps it.

Laws:
* `absent_exact_delete`, `absent_exact_restore`: the delete (restore) control is absent iff the real delete (restore)
  at that snapshot is refused by a Deny or by the scope, i.e. for a reason other than an error, a panic or
  `InsufficientScope` (`absent_exact_iff`). True by the definitions: the probe asks the real request and only a Deny
  or an excluding scope hides. Control: `unscoped_probe_breaks_exact` (a probe that reads only Deny keeps delete on a
  record the scope excludes).
* `absent_sound_noop` (`_patch`): for a rule that, on an update or a patch with no move name, allows the no-op write
  whenever it allows some write (`NoopWidest`), an absent update (patch) control means every update (patch) of that
  record is refused, at that snapshot. `newBlind_noopWidest`, `changeGuarded_noopWidest`, `mustSetStatus_noopWidest`:
  a rule that ignores `New`, Strict's state rule "a CHANGED field must take a legal step", and a move rule that denies
  the no-op of a cancel, are `NoopWidest`; non-vacuity: `viewer_hides_update`, `stateRule_offers_update`. Controls:
  `noop_refusing_rule_hides_edit`, `noopRefusing_not_noopWidest` (the hypothesis is needed), `nil_probe_hides_edits`
  (probing with `New` none hides the state rule's update, which accepts a title edit). OUTSIDE the law:
  the `own` rule (`New["owner"] != Actor` → Deny), `own_hides_but_accepts`, `own_not_noopWidest`: another
  actor's update is hidden, yet the update that makes the actor the owner is accepted.
* `absent_create_sound`: create is probed with no `Old` and `New` none and hidden only by a Deny; for a rule that does
  not read `New` on a create, an absent create means every create is refused (`viewer_create_newBlind`,
  `viewer_hides_create`, `viewer_refuses_every_create`). Control:
  `start_draft_hides_create` ("must start in draft" hides create, yet a draft create is accepted; Strict's Default).
* `only_deny_hides`: an error, a panic and `InsufficientScope` keep a control; `hidden_is_deny_or_scope`: a hidden
  control's answer is a Deny or a scope excluding the record, never a step-up; `controls_mono`: a rule whose answers
  are everywhere at least as open (`AnsLe`: a Deny turned into anything, any answer turned into an error, a panic or
  `InsufficientScope`, a scope widened) offers at least the same controls. Control: `hide_any_loses_step_up` (which hid on any refusal, hides delete from a Ledger rule whose real delete answers the 403
  step-up).
* `memo_sound`: a sequence of rule calls through ONE Reader memo filled from one snapshot answers what the unmemoised
  calls answer (`memo_sound_from`, for any calls); its content is the one-snapshot assumption.
  `memo_unsound_in_write`: in a batch whose items write, a memo kept across items answers an item's rule from the
  stale snapshot: a parent lock written by item 1 is missed by item 2, which the SERIALIZABLE order denies.
* `page_independent`: an application gives every id a resource with its own rule and declared controls; a page (its
  entries and their embedded targets) is probed in one call through one shared memo; then, in one View, the controls
  of `j` on a list page (an entry, or a target embedded in any entry) are those of its get (`shown_z0` says what they
  are). Controls, each a document whose record 1 differs from its get: `two_views_break_page` (rows from one View, the
  Reader in another), `parent_rule_breaks_page` (a target probed with its parent's rule),
  `unprobed_embed_breaks_page` (targets not probed).
* `move_probe`: for a move `(m, f, To, Input)` and a rule that, whenever it accepts the move with some candidate
  input, answers the move with the Input fields removed by a scope holding `Old` (`AbsentUnknown`, per move, a
  property of the rule; its request `unknownReq` is written out, not `probeReq`), an absent move control means the
  rule refuses the move for EVERY candidate input. The proof needs the probe's `New` to be exactly `Old ⊕ {f := To}`
  with the Input fields removed: a probe that keeps the inputs, sends `New` none, or omits `f := To` breaks it.
  Instances: `tenant_absentUnknown` (a tenant scope, every move), `changeGuarded_absentUnknown` and
  `stateMove_absentUnknown` (Strict's state rule, every move whose Input does not contain the guarded field),
  `reasonUnknown_absentUnknown` ("a cancel needs a non-empty reason, when the reason is given"); non-vacuity:
  `tenant_offers_cancel`, `stateMove_offers_cancel`, `reasonUnknown_offers_cancel`, `denyAll_move_probe`. Controls:
  `needs_reason_hides_cancel`, `needsReason_not_absentUnknown` (a rule that reads a missing reason as no reason hides
  `cancel`, whose real request with a reason is accepted); `own_field_input_hides_move`,
  `stateMove_not_absentUnknown_own_field` (an Input containing the move's own field: the state rule hides a cancel it
  accepts). The round 1 form `AbsentUnknownAll` (every request and every Input, scope also on `New`) is too strong:
  `tenant_not_absentUnknownAll`, `stateMove_not_absentUnknownAll`.
  For Go: declaring a move whose Input contains its own field is refused (a declaration refusal).
* What waits for a second person (`Waits`). An application asks for an approval with rows that test
  `$request.approval_request`, itself or through an input that counts votes. When a request is refused, core asks its
  question once more, of ONE approved run (`approvedBy`): the same request, citing a request that everybody else approved:
  no vote of who asks, of the chain they act through or of an author of the request. If that run passes, the document (the
  member `_approvable`) or the 403 may say so (`word`). That what waits passes for that run is the definition; that every
  row meets the SAME run (`each_test_by_itself_lies`), and that nobody in it is the asker (`asker_as_voter_lies`), is what
  makes it true. So the word is never false while there are such people to vote, as many as a row counts; it is left out
  where only the asker, an author or nobody could give the vote that a row counts, where a row refuses many votes
  (`unsettled_row_no_word`), and where a test of a vote reads what no vote has yet (`other_vote_field_no_word`).
  `waits_passes_lifted`: what waits passes with the approval's deny rows taken out; `no_word_no_votes`: where that run
  settles the rows, a refused request that does not wait is refused whatever votes a run brings; `needs_votes_settled`:
  the usual row is settled exactly when enough of the run's votes meet its condition; `unanswered_no_word`: a second
  question that cannot be answered, on the stored record or the new one, gives no word; `delete_offered_waits_or_never`:
  the control, the wait and neither are the three cases, and the control does not know the wait. `holds_is_table`: the
  table judged here is `Cond3`'s. Witnesses `approval_row_waits`, `votes_of_non_writers_wait`, `author_gets_no_word`,
  `veto_row_waits`, `allow_by_votes_waits`, `unknown_now_waits`. Controls: `whole_row_lift_lies`,
  `whole_row_lift_hides_unknown` (the row taken out whole), `each_test_by_itself_lies`, `asker_as_voter_lies`,
  `approved_probe_offers_refused`.
* What the word may tell (`tells`). A 403 names one row: the first deny row that is TRUE (`named`). It says so of that row,
  and that no deny row before it is TRUE; nothing of the rows after it, of the allow rows, nor whether an earlier row could
  be judged. `word_tells_nothing_new`: the word is a function of the row named and of the told facts, whatever the untold
  ones are, when each row is settled for the approved run by its told facts (it has no other, or they alone decide it),
  except a deny row before the one named that reads no approval and is never unknown. Controls `word_tells_hidden_hold`:
  an untold row after the one named, an untold ALLOW row standing before it, an untold earlier deny row that may be
  unknown, and the row named itself with an untold half: each tells a hidden value, so "only the rows after" is not
  enough. Witnesses `told_rows_keep_the_word`, `bill_gives_the_word`. `own_writers_test_names_nobody`: a test of
  `$request.writers` against the caller's own ids has one answer whoever the other writers are, so it counts as told; it
  tells of others only that somebody is recorded; `other_writers_test_names_a_person`: against another's id it does not.
  For Go (each a test):
  - the second question is the judge's own on the same table, every row, allow and deny, with two things put in:
    `$request.approval_request` is an id no record has, and each input that counts votes of the cited request is a large
    number when its condition holds of an approving vote by a person who is neither who asks, nor in their chain, nor an
    author, else 0 (a count of rejections is 0). A test of WHO voted (`created_by`, `created_via`) is answered so that such
    a vote counts: TRUE, and FALSE under a `not` (`not {created_by intersects $request.writers}` counts it), except that
    one that only ids of the asker or its chain could meet is answered as for a vote of none of them, and one whose other
    side is NULL is unknown. A test of any other field of the vote is unknown, and so is any other input that reads the
    approval. No row is dropped;
  - it is asked of the same request: the same asks (a move that also edits is two), the same old and new record, the same
    snapshot, transaction, credential and reader memo; it passes only when all of them allow;
  - it is asked only after a refusal of the rows, for one record (a get, the 403), never for a list; a missing scope, a
    refusal that a stronger login lifts, an error of a rule or of the database give no word;
  - no other answer reads it: the control stays out, the code, the row and the status of the 403, the mask, `writable`
    and the ETag are those of the first question; for whom nothing waits the document and the 403 are byte for byte as
    before; the write path never asks it;
  - the word names the operation and the fields and nothing of why, and is given only where each row passes the test of
    `tells`, asked for the row the 403 names or would name. Untold tests are put as UNKNOWN; a row that is then TRUE or
    FALSE is settled (a row for a flow or for another kind of caller costs nothing). Told: a field of the record that the
    caller's get shows; an input over records that they could read in their own list (`Read.told`, below); a test of
    `$request.writers` against their own id or chain; a count whose only test is that a field, never empty, is their own
    id (this one by decision: the word may tell the caller how many records are about them, those that no read shows them
    among them, `bare_own_count_tells`, and nothing of another record, `own_read_of_own_records`). The other side
    of a test of who voted must be told like any other, else that input is unknown; except `$request.writers` under a `not`, whose answer is the same whoever they are. Withheld by WHICH
    tests are untold, never by their values;
  - a list that a caller may see whole may be one whose rows read no field of the records listed (`a count of my own
    memberships is one or more`): it is judged once, as a fact of the caller, not refused for having a condition. This too is
    by decision and beside the rule of `Read.told`, and only where each read of such a row has a test that a field is the
    caller's own id: that the word is missing may tell whether that fact about them holds, which the list itself does not
    say when it is empty (`whole_by_a_fact_tells`).
  Not modelled: that the votes can be had (somebody who may vote, enough of them, votes by two people that one input
  wants, the request itself: `ApprovalRequest` binds its revision, one run, one use); a test that compares the cited id with a
  field; the lists of `fields` of allow rows on a real patch; a create's control (no record); a deny row that reads an
  Input of a move: the probe removes the Inputs, so such a row is unknown and the document has no word, while the 403 of
  the real move has; a request asked on two records at once: `word_tells_nothing_new` is of one question.

* A read of records that the caller could make (`Read.told`). In the two items around this one `told` is a mark on a fact,
  and the laws ask that the marked facts be the same in both worlds (`When.Agree`); for an input over records this earns it.
  A list has a scope and each field a mask (`Scope`); `seen` is what the caller's list shows; a read has the values that its
  top-level tests give to fields (`known`: the caller's id, a literal), its other tests, and the fields it computes with. One
  record on which its condition is UNKNOWN makes the whole read not computable, whosever it is (`Read.answer`), so a known
  field must be one that is never empty, or have a test beside it that it is not (`Read.firm`). The read is told when, by the
  known fields ALONE and every other test UNKNOWN, a test for null too, the list shows the record and a get shows each field
  that is read. `told_read_same`: two worlds whose lists look the same to the caller give one answer; `told_read_agrees`: so
  the marked fact is the same at both, the hypothesis of `word_tells_nothing_new` and `refused_tells_nothing_new`.
  `Read.told` takes no world: that the word is missing tells of the rows and not of a record. `own_read_of_own_records`: all
  that a read with a known field that is never empty can tell, whatever the list shows: the records that hold the value.
  Covered are a count, an aggregate of one field and a list of values, over the LIVE records. A path over an edge is no
  `Read`: over an edge of a resource to itself it goes through deleted records too. The caller's view of it is then the
  whole list, the deleted records with it, which a list shows to whoever asks for them and may read the live ones: the rows
  cannot tell the two apart. So a path is told where that list is whole (`Trial.whole_list_same`).
  A read whose test holds the writer of a record against a list of people read from other records is told where BOTH reads are
  (`told_through_a_told_list`; control `untold_people_tell`: the list is asked by itself, for the read around it does not see
  that it is not told). And a count of VOTES with such a test gives no word at all (`votes_of_a_group_no_word`).
  Witnesses `department_keeps_the_word` (the count of a member's own departments, the directory closed to them),
  `told_by_a_literal`. Controls, each two worlds with one list and two answers, and a looser rule that calls the read told:
  `empty_known_field_tells`, `deny_row_left_out_tells`, `null_test_on_absence_tells`, `masked_field_tells`,
  `null_is_not_known`, `test_under_or_is_not_known`, `other_data_in_the_read_tells`; and `told_by_data_tells`, whose flag
  itself differs. Two further ways to be told are decisions, each with a control that says what it tells:
  `bare_own_count_tells`, `whole_by_a_fact_tells`.
  For Go (each a test):
  - a known field is one that the schema calls required, or a system field that is never empty; of another, an equality is a
    test like any other, unless `ne null` stands beside it at the top;
  - the scope is the one of the list that the caller asks for themselves: nothing of the refused request that a list does not
    have (the handler it came through, the approval it cites) goes into that question;
  - the mask is the one of a LIST: a field is shown where the rows of the get that give it are TRUE, the get's own scope
    included. The mask of a get may leave that scope out, since its record is in it;
  - the mask of a field that no answer holds (the writers of a record, a secret) is never TRUE;
  - a field that is not known is UNKNOWN, and not empty: no record is made up of the known fields and judged;
  - a known value is one that is told, read in the type of its field, and equality is all that a test can see of a value;
  - a path, over an edge of a resource to itself or over a resource of links, is told where the list of the resource it
    walks is whole and a get hides no field of it, and by no known field;
  - the caller's id is not needed by the law: with no known field the rule is that the rows show the whole list.
  Not modelled: the pages and the order of a list; the time an answer takes; that a list tells a hidden field from an empty
  one (it tells more).

* What the document says of a step that the rows refuse (the member `_refused`, `refusedDoc`): the bare word that the step is
  refused, and the row that refuses it. `told_same` is of ONE row, and `word_tells_nothing_new` of the word that a step
  waits; neither says anything of this one. `refused_tells_nothing_new`: the member is a function of the told facts alone,
  its absence included, whatever the untold ones are; no refusal is compared, so a reader who never sent the request learns
  no more than one who computes. `refused_is_so`: where it says a step is refused, it is refused at every point with the same
  told facts, and the rows named are the ones that a 403 there names; `refused_write`: so the write itself is refused, on the
  stored record too when the probe judged the masked one, PROVIDED the same facts are told on both. A document may leave out
  the word that names no row, and have a step only where it is refused by told facts AND its row may be named: that is
  `Option.join` of `refusedDoc`, so both laws hold of it as they stand (the first by `congrArg Option.join`, the second with
  `s = some ns`). The votes on a request that the read cites are told in this model (`When.vote`), the same in both worlds.
  The rule: the word is given where the told facts alone make a deny row TRUE or every allow row FALSE
  (`refusedTold`); the row where every row that decides which one is named is told (`nameTold`: the deny rows up to the one
  that is TRUE; all rows when none is). Controls: `refusal_as_judged_tells` (the word as the probe's refusal has it, left out
  where a row could not be judged: it tells a hidden count, also where the 403 of the two worlds is one and the same, and
  that a hidden field is NULL), `row_guards_needed` (the deny rows `nameTold` asks), `unjudged_step_lies` (the word on a row
  that could not be judged), `input_told_lies`, `told_by_the_masked_record_lies`, `any_record_named_tells` (both records, and
  the allow rows `nameTold` asks). Witnesses `told_rows_are_named`,
  `refused_with_no_row_named`, `step_back_is_refused`.
  For Go (each a test):
  - the word and the row are asked of the told facts, never of the refusal the probe got: not its code, not whether a row
    could be judged. The refusal may only be read where the document shows it already (no control, no `_approvable`);
  - a write is asked on two records (the one it leaves, the stored one): it is refused when ONE of them is, by told facts; a
    row is named only when it is told on BOTH, and is then the one the 403 of the write names. A document that has a step
    only with its row asks both questions still: "may be named" alone puts a step on a row that could not be judged;
  - which facts are told is one answer for the masked record, the stored one and the one the write leaves: what the get
    showed. The mask is not asked again of a masked or a moved record;
  - an input that counts the votes on the cited request is told only where the caller may list them all; else it is a fact
    that is not told;
  - an input of the action is not told: the probe leaves it out and the request brings it;
  - a test that cannot be answered gives no word, and is not a word with no row.

Assumed, not proved (the implementation's tasks): the Go probe's Request is `probeReq`'s (delete and restore: the real
request); the probe is asked in the View the document is built from, before Secrets are hidden; the memo lives in a
read-only View only (no memo in `Do`); a recovered panic is an answer like an error; the declared read set of a call
(`App.rd`) is not derived from the rule (the laws hold for any). Not modelled: the hook (the probe does not run it:
a hook that refuses makes a control offered and refused, `Actions.offered_implies_accepted`); a unique index
at commit; the order of the controls; the cost; a rule with side effects; the clock.
-/

namespace Z0Laws.Controls

abbrev Id := ℕ
abbrev Actor := ℕ
abbrev Name := ℕ

/-- A record: a map from fields to values; an absent field is `none`. -/
abbrev Rec (F V : Type) := F → Option V

/-- A snapshot (one View): what a Reader reads. -/
abbrev Snap (F V : Type) := Id → Option (Rec F V)

inductive Op | create | update | patch | delete | restore
  deriving DecidableEq

/-- What the rule sees: z0's `Request` (a move is a patch with `action` set). -/
structure Req (F V : Type) where
  actor : Actor
  op : Op
  action : Option Name := none
  old : Option (Rec F V)
  new : Option (Rec F V)

inductive Answer (F V : Type)
  | scope (p : Id → Rec F V → Prop)
  | deny
  | error
  | panic
  | insufficient

/-- A rule: a pure function of the request and of the snapshot its Reader reads. -/
abbrev Rule (F V : Type) := Req F V → Snap F V → Answer F V

variable {F V : Type}

/-- The real write of id `i` is accepted (before commit): a scope that holds `Old` and `New`. -/
def accepts (x : Answer F V) (i : Id) (q : Req F V) : Prop :=
  ∃ p, x = .scope p ∧ (∀ o, q.old = some o → p i o) ∧ (∀ n, q.new = some n → p i n)

/-- A probe answer hides the control of record `i` stored as `r`: a Deny, or a scope that excludes `r`. -/
def Hides (x : Answer F V) (i : Id) (r : Rec F V) : Prop :=
  x = .deny ∨ ∃ p, x = .scope p ∧ ¬ p i r

/-- A control a document may offer; a move carries its name, its field, its target value and its Input fields. -/
inductive Ctl (F V : Type)
  | update | patch | delete | restore
  | move (m : Name) (f : F) (tgt : V) (ins : List F)

section Fields
variable [DecidableEq F]

/-- `Old ⊕ {f := To}`. -/
def moved (r : Rec F V) (f : F) (t : V) : Rec F V := Function.update r f (some t)

/-- The Input fields set from `inp`, the others kept. -/
def withInput (r : Rec F V) (ins : List F) (inp : Rec F V) : Rec F V := fun g => if g ∈ ins then inp g else r g

/-- The Input fields removed (unknown). -/
def removed (r : Rec F V) (ins : List F) : Rec F V := withInput r ins fun _ => none

/-- The one request the probe asks for a control of a record stored as `r`. -/
def probeReq (a : Actor) (r : Rec F V) : Ctl F V → Req F V
  | .update => { actor := a, op := .update, old := some r, new := some r }
  | .patch => { actor := a, op := .patch, old := some r, new := some r }
  | .delete => { actor := a, op := .delete, old := some r, new := none }
  | .restore => { actor := a, op := .restore, old := some r, new := none }
  | .move m f t ins => { actor := a, op := .patch, action := some m, old := some r, new := some (removed (moved r f t) ins) }

/-- The control `c` is offered on record `i` stored as `r`, in snapshot `σ`. -/
def Offered (rule : Rule F V) (a : Actor) (σ : Snap F V) (i : Id) (r : Rec F V) (c : Ctl F V) : Prop :=
  ¬ Hides (rule (probeReq a r c) σ) i r

/-! ## 1. Delete and restore: exact -/

omit [DecidableEq F] in
/-- A real request with no `New` whose `Old` is the stored record: the probe asks it as it is. -/
theorem absent_exact_iff {x : Answer F V} {i : Id} {r : Rec F V} {q : Req F V} (ho : q.old = some r)
    (hn : q.new = none) : Hides x i r ↔ ¬ accepts x i q ∧ x ≠ .error ∧ x ≠ .panic ∧ x ≠ .insufficient := by
  unfold Hides accepts
  rw [ho, hn]
  cases x with
  | scope p => simp
  | deny => simp
  | error => simp
  | panic => simp
  | insufficient => simp

/-- The real delete of `i` stored as `r` by actor `a`. -/
def delReq (a : Actor) (r : Rec F V) : Req F V := { actor := a, op := .delete, old := some r, new := none }

/-- The real restore. -/
def resReq (a : Actor) (r : Rec F V) : Req F V := { actor := a, op := .restore, old := some r, new := none }

/-- The delete control is absent iff the real delete at that snapshot is refused by a Deny or the scope. True by the
definitions: the probe asks the real request itself (`probeReq .delete = delReq`, `rfl`) and only a Deny or an
excluding scope hides (`absent_exact_iff`). The implementation's task: the Go probe's Request equals the real delete's. -/
theorem absent_exact_delete (rule : Rule F V) (a : Actor) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ¬ Offered rule a σ i r .delete ↔ ¬ accepts (rule (delReq a r) σ) i (delReq a r) ∧
      rule (delReq a r) σ ≠ .error ∧ rule (delReq a r) σ ≠ .panic ∧ rule (delReq a r) σ ≠ .insufficient := by
  rw [Offered, not_not]; exact absent_exact_iff rfl rfl

/-- As `absent_exact_delete`, for restore; true by the same definitions. -/
theorem absent_exact_restore (rule : Rule F V) (a : Actor) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ¬ Offered rule a σ i r .restore ↔ ¬ accepts (rule (resReq a r) σ) i (resReq a r) ∧
      rule (resReq a r) σ ≠ .error ∧ rule (resReq a r) σ ≠ .panic ∧ rule (resReq a r) σ ≠ .insufficient := by
  rw [Offered, not_not]; exact absent_exact_iff rfl rfl

/-- Soundness and completeness as corollaries: an accepted delete is offered; an absent one is refused. -/
theorem accepted_delete_offered {rule : Rule F V} {a : Actor} {σ : Snap F V} {i : Id} {r : Rec F V}
    (h : accepts (rule (delReq a r) σ) i (delReq a r)) : Offered rule a σ i r .delete :=
  fun hh => ((absent_exact_delete rule a σ i r).1 (not_not.2 hh)).1 h

end Fields

/-! ## 2. Update and patch: sound under `NoopWidest` -/

/-- For an update or a patch with no move name: a rule that allows some write of `Old` allows the write that changes
nothing. -/
def NoopWidest (rule : Rule F V) : Prop :=
  ∀ (q : Req F V) (σ : Snap F V) (i : Id) (o n : Rec F V), q.action = none → (q.op = .update ∨ q.op = .patch) →
    q.old = some o → q.new = some n →
    accepts (rule q σ) i q → accepts (rule { q with new := some o } σ) i { q with new := some o }

section Fields2
variable [DecidableEq F]

omit [DecidableEq F] in
theorem not_accepts_of_hides {x : Answer F V} {i : Id} {r : Rec F V} {q : Req F V} (ho : q.old = some r)
    (h : Hides x i r) : ¬ accepts x i q := by
  rintro ⟨p, rfl, hpo, -⟩
  rcases h with h | ⟨p', hp', hn'⟩
  · cases h
  · cases hp'; exact hn' (hpo r ho)

/-- The real update (patch) of a record stored as `o`, writing `n`. -/
def editReq (a : Actor) (op : Op) (o n : Rec F V) : Req F V := { actor := a, op := op, old := some o, new := some n }

/-- An absent update control: every update of that record is refused at that snapshot (patch: `absent_sound_noop_patch`). -/
theorem absent_sound_noop {rule : Rule F V} (hw : NoopWidest rule) {a : Actor} {σ : Snap F V} {i : Id}
    {o : Rec F V} (h : ¬ Offered rule a σ i o .update) (n : Rec F V) :
    ¬ accepts (rule (editReq a .update o n) σ) i (editReq a .update o n) := fun ha =>
  not_accepts_of_hides (q := probeReq a o .update) rfl (not_not.1 h) (hw _ σ i o n rfl (Or.inl rfl) rfl rfl ha)

theorem absent_sound_noop_patch {rule : Rule F V} (hw : NoopWidest rule) {a : Actor} {σ : Snap F V} {i : Id}
    {o : Rec F V} (h : ¬ Offered rule a σ i o .patch) (n : Rec F V) :
    ¬ accepts (rule (editReq a .patch o n) σ) i (editReq a .patch o n) := fun ha =>
  not_accepts_of_hides (q := probeReq a o .patch) rfl (not_not.1 h) (hw _ σ i o n rfl (Or.inr rfl) rfl rfl ha)

end Fields2

/-- A rule that does not read `New`. -/
def NewBlind (rule : Rule F V) : Prop := ∀ q σ, rule q σ = rule { q with new := none } σ

theorem newBlind_noopWidest {rule : Rule F V} (hb : NewBlind rule) : NoopWidest rule := by
  rintro q σ i o n - - ho hn ⟨p, hp, hpo, -⟩
  refine ⟨p, ?_, fun o' h => hpo o' (by simpa using h), fun n' h => ?_⟩
  · rw [hb]; rw [hb] at hp; exact hp
  · simp only [Option.some.injEq] at h; subst h; exact hpo o ho

/-- The state rule of Strict, as Go writes it: a CHANGED field `f` must take a legal step, else Deny (`New`'s field
is read through the map, so a `New` none reads `none`); otherwise a rule `base` that does not read `New`. -/
def changeGuarded [DecidableEq V] (base : Rule F V) (f : F) (legal : Option V → Option V → Prop) [DecidableRel legal] :
    Rule F V := fun q σ => match q.old with
  | some o => if o f ≠ q.new.bind (· f) ∧ ¬ legal (o f) (q.new.bind (· f)) then .deny else base { q with new := none } σ
  | none => base { q with new := none } σ

theorem changeGuarded_noopWidest [DecidableEq V] (base : Rule F V) (f : F) (legal : Option V → Option V → Prop)
    [DecidableRel legal] : NoopWidest (changeGuarded base f legal) := by
  rintro ⟨act, op, ac, old, new⟩ σ i o n - - ho hn ⟨p, hp, hpo, -⟩
  dsimp only at ho hn; subst ho hn
  have hb : base ⟨act, op, ac, some o, none⟩ σ = .scope p := by
    simp only [changeGuarded] at hp; split_ifs at hp; exact hp
  refine ⟨p, ?_, fun o' h => hpo o' h, fun n' h => ?_⟩
  · simpa [changeGuarded] using hb
  · simp only [Option.some.injEq] at h; subst h; exact hpo o rfl

/-! ### Controls of section 2: concrete records over fields ℕ (0 status, 1 title, 2 reason) and values ℕ -/

/-- Everything in scope. -/
def all : Answer ℕ ℕ := .scope fun _ _ => True

def r0 : Rec ℕ ℕ := fun g => if g = 0 then some 0 else if g = 1 then some 7 else none
def r0t : Rec ℕ ℕ := Function.update r0 1 (some 8)

/-- A rule that refuses a write that leaves the title (field 1) unchanged, and allows a change. -/
def noopRefusing : Rule ℕ ℕ := fun q _ => if q.old.bind (· 1) = q.new.bind (· 1) then .deny else all

theorem noop_refusing_rule_hides_edit :
    ¬ Offered noopRefusing 0 (fun _ => none) 1 r0 .update ∧
      accepts (noopRefusing (editReq 0 .update r0 r0t) fun _ => none) 1 (editReq 0 .update r0 r0t) := by
  refine ⟨fun h => h (Or.inl ?_), ⟨fun _ _ => True, ?_, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · simp [noopRefusing, probeReq]
  · simp [noopRefusing, editReq, r0t, r0]; rfl

/-- The hypothesis is needed: `noopRefusing` is not `NoopWidest`. -/
theorem noopRefusing_not_noopWidest : ¬ NoopWidest noopRefusing := fun hw =>
  noop_refusing_rule_hides_edit.1 fun hh => absent_sound_noop hw (fun h => h hh) r0t noop_refusing_rule_hides_edit.2

/-- The state rule over field 0 with no legal step (a Strict status with no move from 0), base allows all. -/
def stateRule : Rule ℕ ℕ := changeGuarded (fun _ _ => all) 0 (fun _ _ => False)

/-- Probing update with `New` none hides it under the state rule, which accepts a title edit. -/
theorem nil_probe_hides_edits :
    Hides (stateRule { actor := 0, op := .update, old := some r0, new := none } fun _ => none) 1 r0 ∧
      accepts (stateRule (editReq 0 .update r0 r0t) fun _ => none) 1 (editReq 0 .update r0 r0t) := by
  refine ⟨Or.inl ?_, ⟨fun _ _ => True, ?_, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · simp [stateRule, changeGuarded, r0]
  · simp [stateRule, changeGuarded, editReq, r0t]; rfl

/-- Non-vacuity: under the state rule the update is offered on `r0`; under a viewer rule (Deny every write) it is
absent and the hypothesis holds, so every update is refused. -/
theorem stateRule_offers_update : Offered stateRule 0 (fun _ => none) 1 r0 .update := by
  rintro (h | ⟨p, hp, hn⟩)
  · simp [stateRule, changeGuarded, probeReq, all] at h
  · simp [stateRule, changeGuarded, probeReq, all] at hp; subst hp; exact hn trivial

def viewer : Rule ℕ ℕ := fun q _ => if q.op = .create ∨ q.op = .update ∨ q.op = .patch ∨ q.op = .delete ∨
  q.op = .restore then .deny else all

theorem viewer_noopWidest : NoopWidest viewer := newBlind_noopWidest fun _ _ => rfl

theorem viewer_hides_update : ¬ Offered viewer 0 (fun _ => none) 1 r0 .update :=
  fun h => h (Or.inl (by simp [viewer, probeReq]))

/-- The `own` rule (`New["owner"] != Actor` → Deny; owner = field 6) is OUTSIDE `absent_sound_noop`: on a
record owned by actor 1, actor 0's update is hidden, yet the update that sets the owner to 0 is accepted (a take-over
the rule permits). -/
def own : Rule ℕ ℕ := fun q _ =>
  if (q.op = .update ∨ q.op = .patch) ∧ q.new.bind (· 6) ≠ some q.actor then .deny else all
def rx : Rec ℕ ℕ := fun g => if g = 6 then some 1 else none
def rmine : Rec ℕ ℕ := Function.update rx 6 (some 0)

theorem own_hides_but_accepts :
    ¬ Offered own 0 (fun _ => none) 1 rx .update ∧
      accepts (own (editReq 0 .update rx rmine) fun _ => none) 1 (editReq 0 .update rx rmine) := by
  refine ⟨fun h => h (Or.inl ?_), ⟨fun _ _ => True, ?_, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · simp [own, probeReq, rx]
  · simp [own, editReq, rmine]; rfl

theorem own_not_noopWidest : ¬ NoopWidest own := fun hw =>
  own_hides_but_accepts.1 fun hh => absent_sound_noop hw (fun h => h hh) rmine own_hides_but_accepts.2

/-- `NoopWidest` asks nothing of moves: "a cancel (action 5) must set status (field 0) to 9" denies the no-op of a
cancel and is `NoopWidest`. -/
def mustSetStatus : Rule ℕ ℕ := fun q _ =>
  if q.action = some 5 ∧ q.new.bind (· 0) ≠ some 9 then .deny else all

theorem mustSetStatus_noopWidest : NoopWidest mustSetStatus := by
  rintro q σ i o n ha - - - -
  exact ⟨fun _ _ => True, by simp [mustSetStatus, ha]; rfl, fun _ _ => trivial, fun _ _ => trivial⟩

/-! ### Create: probed with no `Old` and `New` none, hidden only by a Deny -/

/-- A create writing `n` (the probe: `n = none`). -/
def createReq (a : Actor) (n : Option (Rec F V)) : Req F V := { actor := a, op := .create, old := none, new := n }

/-- The create control is offered unless the rule Denies its probe (a scope has no stored record to exclude). -/
def CreateOffered (rule : Rule F V) (a : Actor) (σ : Snap F V) : Prop := rule (createReq a none) σ ≠ .deny

/-- For a rule that does not read `New` on a create, an absent create control means every create is refused. -/
theorem absent_create_sound {rule : Rule F V}
    (hb : ∀ q σ, q.op = .create → rule q σ = rule { q with new := none } σ) {a : Actor} {σ : Snap F V}
    (h : ¬ CreateOffered rule a σ) (i : Id) (n : Rec F V) :
    ¬ accepts (rule (createReq a (some n)) σ) i (createReq a (some n)) := by
  rintro ⟨p, hp, -⟩
  rw [hb _ σ rfl] at hp
  have hd : rule (createReq a none) σ = .deny := not_not.1 h
  change rule (createReq a none) σ = _ at hp
  rw [hd] at hp; cases hp

theorem viewer_hides_create : ¬ CreateOffered viewer 0 (fun _ => none) := fun h => h (by simp [viewer, createReq])

/-- `viewer` meets the create law's hypothesis (it does not read `New`)... -/
theorem viewer_create_newBlind : ∀ q σ, q.op = .create → viewer q σ = viewer { q with new := none } σ :=
  fun _ _ _ => rfl

/-- ...so its absent create control means every create is refused. -/
theorem viewer_refuses_every_create (i : Id) (n : Rec ℕ ℕ) :
    ¬ accepts (viewer (createReq 0 (some n)) fun _ => none) i (createReq 0 (some n)) :=
  absent_create_sound viewer_create_newBlind viewer_hides_create i n

/-- Control: "a create must start in draft (status 0)" reads `New`; its probe is denied, yet a draft create is
accepted (the shape that belongs to Strict's Default). -/
def startDraft : Rule ℕ ℕ := fun q _ => if q.op = .create ∧ q.new.bind (· 0) ≠ some 0 then .deny else all

theorem start_draft_hides_create :
    ¬ CreateOffered startDraft 0 (fun _ => none) ∧
      accepts (startDraft (createReq 0 (some r0)) fun _ => none) 1 (createReq 0 (some r0)) :=
  ⟨fun h => h (by simp [startDraft, createReq]),
    ⟨fun _ _ => True, by simp [startDraft, createReq, r0]; rfl, fun _ _ => trivial, fun _ _ => trivial⟩⟩

/-! ## 3. Only a Deny or the scope hides -/

theorem only_deny_hides [DecidableEq F] (rule : Rule F V) (a : Actor) (σ : Snap F V) (i : Id) (r : Rec F V)
    (c : Ctl F V) (h : rule (probeReq a r c) σ = .error ∨ rule (probeReq a r c) σ = .panic ∨
      rule (probeReq a r c) σ = .insufficient) : Offered rule a σ i r c := by
  intro hd
  rcases h with h | h | h <;> rw [h] at hd <;> rcases hd with hd | ⟨p, hd, -⟩ <;> cases hd

theorem hidden_is_deny_or_scope [DecidableEq F] {rule : Rule F V} {a : Actor} {σ : Snap F V} {i : Id}
    {r : Rec F V} {c : Ctl F V} (h : ¬ Offered rule a σ i r c) :
    rule (probeReq a r c) σ = .deny ∨ ∃ p, rule (probeReq a r c) σ = .scope p ∧ ¬ p i r :=
  not_not.1 h

/-- `y` keeps every control `x` keeps: `x` a Deny, `y` an error, a panic or `InsufficientScope`, or a wider scope. -/
def AnsLe (x y : Answer F V) : Prop :=
  x = .deny ∨ y = .error ∨ y = .panic ∨ y = .insufficient ∨
    ∃ p p', x = .scope p ∧ y = .scope p' ∧ ∀ i r, p i r → p' i r

theorem controls_mono [DecidableEq F] {rule rule' : Rule F V} (h : ∀ q σ, AnsLe (rule q σ) (rule' q σ))
    {a : Actor} {σ : Snap F V} {i : Id} {r : Rec F V} {c : Ctl F V} (ho : Offered rule a σ i r c) :
    Offered rule' a σ i r c := by
  intro hd
  apply ho
  rcases h (probeReq a r c) σ with h | h | h | h | ⟨p, p', hp, hp', hpp⟩
  · exact Or.inl h
  all_goals try (rcases hd with hd | ⟨_, hd, -⟩ <;> rw [h] at hd <;> cases hd)
  rcases hd with hd | ⟨q, hq, hn⟩
  · rw [hp'] at hd; cases hd
  · rw [hp'] at hq; cases hq; exact Or.inr ⟨p, hp, fun hpi => hn (hpp _ _ hpi)⟩

/-- The earlier probe: hide on ANY refusal (anything but a scope holding the record). -/
def HidesAny (x : Answer F V) (i : Id) (r : Rec F V) : Prop := ¬ ∃ p, x = .scope p ∧ p i r

/-- A Ledger rule: `InsufficientScope` on writes. -/
def ledger : Rule ℕ ℕ := fun q _ => if q.op = .create ∨ q.op = .update ∨ q.op = .patch ∨ q.op = .delete ∨
  q.op = .restore then .insufficient else all

theorem hide_any_loses_step_up :
    HidesAny (ledger (probeReq 0 r0 .delete) fun _ => none) 1 r0 ∧
      ledger (delReq 0 r0) (fun _ => none) = .insufficient ∧ Offered ledger 0 (fun _ => none) 1 r0 .delete := by
  refine ⟨?_, by simp [ledger, delReq], only_deny_hides _ _ _ _ _ _ (Or.inr (Or.inr (by simp [ledger, probeReq])))⟩
  rintro ⟨p, hp, -⟩; simp [ledger, probeReq] at hp

/-- Control of `absent_exact_delete`: a probe that reads only Deny keeps delete on a record the scope excludes, whose
real delete is refused. -/
def hideOdd : Rule ℕ ℕ := fun _ _ => .scope fun i _ => i % 2 = 0

theorem unscoped_probe_breaks_exact :
    hideOdd (probeReq 0 r0 .delete) (fun _ => none) ≠ .deny ∧
      ¬ accepts (hideOdd (delReq 0 r0) fun _ => none) 1 (delReq 0 r0) := by
  refine ⟨by simp [hideOdd], ?_⟩
  rintro ⟨p, hp, hpo, -⟩; simp [hideOdd] at hp; subst hp; simpa using hpo r0 rfl

/-! ## 4. The Reader memo -/

/-- A memo: what the Reader has read, per id. -/
abbrev Memo (F V : Type) := Id → Option (Option (Rec F V))

/-- The Reader through the memo: a remembered read, else the snapshot. -/
def through (m : Memo F V) (σ : Snap F V) : Snap F V := fun i => (m i).getD (σ i)

/-- After a call that read `rs`, the memo remembers what it read. -/
def fill (m : Memo F V) (σ : Snap F V) (rs : List Id) : Memo F V := fun i =>
  if i ∈ rs then some ((m i).getD (σ i)) else m i

/-- Calls asked in order through ONE memo over the snapshot `σ`: `ask x ρ` answers call `x` with the Reader `ρ`,
`reads x` is the ids it reads (declared). -/
def runMemo {α β : Type} (ask : α → Snap F V → β) (reads : α → List Id) (σ : Snap F V) :
    Memo F V → List α → List β
  | _, [] => []
  | m, x :: xs => ask x (through m σ) :: runMemo ask reads σ (fill m σ (reads x)) xs

/-- The memo agrees with the snapshot. -/
def Agrees (m : Memo F V) (σ : Snap F V) : Prop := ∀ i v, m i = some v → v = σ i

theorem through_agrees {m : Memo F V} {σ : Snap F V} (h : Agrees m σ) : through m σ = σ := by
  funext i; unfold through; cases hm : m i with
  | none => rfl
  | some v => exact h i v hm

theorem fill_agrees {m : Memo F V} {σ : Snap F V} (h : Agrees m σ) (rs : List Id) : Agrees (fill m σ rs) σ := by
  intro i v hv; unfold fill at hv; split_ifs at hv
  · cases hv; rw [← through, through_agrees h]
  · exact h i v hv

theorem agrees_empty {σ : Snap F V} : Agrees (fun _ => none) σ := fun _ _ h => by cases h

theorem memo_sound_from {α β : Type} {ask : α → Snap F V → β} {reads : α → List Id} {σ : Snap F V} {m : Memo F V}
    (h : Agrees m σ) (xs : List α) : runMemo ask reads σ m xs = xs.map fun x => ask x σ := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [runMemo, List.map_cons, through_agrees h, ih (fill_agrees h _)]

/-- A rule call: its request and the ids its Reader reads. -/
structure Call (F V : Type) where
  req : Req F V
  reads : List Id

/-- One memo per document-building call, over one snapshot: the answers of the unmemoised calls. -/
theorem memo_sound (rule : Rule F V) (σ : Snap F V) (cs : List (Call F V)) :
    runMemo (fun c ρ => rule c.req ρ) Call.reads σ (fun _ => none) cs = cs.map fun c => rule c.req σ :=
  memo_sound_from agrees_empty cs

/-- A batch item: a rule call, then its write. -/
structure Item (F V : Type) where
  call : Call F V
  write : Snap F V → Snap F V

/-- A batch with one memo kept across its items. -/
def batchMemo (rule : Rule F V) : Snap F V → Memo F V → List (Item F V) → List (Answer F V)
  | _, _, [] => []
  | σ, m, it :: its => rule it.call.req (through m σ) :: batchMemo rule (it.write σ) (fill m σ it.call.reads) its

/-- The batch as SERIALIZABLE runs it: each item's rule reads the state after the previous items. -/
def batchPlain (rule : Rule F V) : Snap F V → List (Item F V) → List (Answer F V)
  | _, [] => []
  | σ, it :: its => rule it.call.req σ :: batchPlain rule (it.write σ) its

/-- A record with a parent (field 3 holds the parent's id) is editable while its parent is not locked (field 4 of
the parent is 1); the rule reads the parent through the Reader. -/
def lockRule : Rule ℕ ℕ := fun q σ => match q.old with
  | some o => match o 3 with
    | some par => if (σ par).bind (· 4) = some 1 then .deny else all
    | none => all
  | none => all

def child : Rec ℕ ℕ := fun g => if g = 3 then some 2 else none
def parentLocked : Rec ℕ ℕ := fun g => if g = 4 then some 1 else none

/-- Snapshot A: record 0 (no parent), record 1 the child of 2, record 2 unlocked; snapshot B: 2 locked. -/
def σA : Snap ℕ ℕ := fun i => if i = 0 then some (fun _ => none) else if i = 1 then some child else
  if i = 2 then some (fun _ => none) else none
def σB : Snap ℕ ℕ := fun i => if i = 2 then some parentLocked else σA i

def lockParent (σ : Snap ℕ ℕ) : Snap ℕ ℕ := fun i => if i = 2 then some parentLocked else σ i

/-- Item 1 edits the parent 2 (reading it) and locks it; item 2 edits the child 1 and reads its parent: the memo
answers item 2 from the unlocked parent, the batch must see it locked. -/
def items : List (Item ℕ ℕ) :=
  [{ call := { req := { actor := 0, op := .patch, old := some (fun _ => none), new := some parentLocked },
               reads := [2] }, write := lockParent },
   { call := { req := { actor := 0, op := .patch, old := some child, new := some child }, reads := [2] },
     write := id }]

theorem memo_unsound_in_write :
    (batchMemo lockRule σA (fun _ => none) items).getLast? = some all ∧
      (batchPlain lockRule σA items).getLast? = some .deny := by
  constructor
  · simp [batchMemo, items, lockRule, through, fill, child, σA]
  · simp [batchPlain, items, lockRule, lockParent, child, parentLocked]

/-! ## 5. Page independence: one View, one memo, each record's own rule -/

section Pages
variable {Rs : Type} [DecidableEq F]

/-- One probe call of a page: the id, the resource whose rule is asked, the control. -/
abbrev PCall (F V Rs : Type) := Id × Rs × Ctl F V

/-- A built document: each probe call with its answer (offered or not). -/
abbrev Doc (F V Rs : Type) := List (PCall F V Rs × Prop)

/-- The controls a document shows for id `j`. -/
def shown (d : Doc F V Rs) (j : Id) : Set (Ctl F V) := {c | ∃ s P, ((j, s, c), P) ∈ d ∧ P}

/-- The application: each id's resource, each resource's rule, declared controls and expansion, and the ids a rule
call reads (declared). -/
structure App (F V Rs : Type) where
  res : Id → Rs
  rule : Rs → Rule F V
  cs : Rs → List (Ctl F V)
  exp : Rs → Rec F V → List Id
  rd : Rs → Req F V → List Id

/-- How a page is built: the View its rows (`Old`) come from, the View its Reader reads, the resource whose rule
probes target `j` of entry `i`, whether embedded targets are probed. -/
structure Build (F V Rs : Type) where
  rows : Snap F V
  reads : Snap F V
  resT : Id → Id → Rs
  probeT : Bool

/-- z0: one View for rows and reads, each target probed with its own resource's rule. -/
def Build.z0 (A : App F V Rs) (σ : Snap F V) : Build F V Rs := ⟨σ, σ, fun _ j => A.res j, true⟩

/-- The answer of a probe call: the row exists and the rule of `s` does not hide the control on it. -/
def ask (A : App F V Rs) (a : Actor) (rows : Snap F V) (x : PCall F V Rs) (ρ : Snap F V) : Prop :=
  ∃ r, rows x.1 = some r ∧ ¬ Hides (A.rule x.2.1 (probeReq a r x.2.2) ρ) x.1 r

def readsOf (A : App F V Rs) (a : Actor) (rows : Snap F V) (x : PCall F V Rs) : List Id :=
  match rows x.1 with
  | some r => A.rd x.2.1 (probeReq a r x.2.2)
  | none => []

/-- The embedded targets of entry `i`. -/
def tgts (A : App F V Rs) (rows : Snap F V) (i : Id) : List Id := ((rows i).map (A.exp (A.res i))).getD []

def entryCalls (A : App F V Rs) (ids : List Id) : List (PCall F V Rs) :=
  ids.flatMap fun j => (A.cs (A.res j)).map fun c => (j, A.res j, c)

def targetCalls (A : App F V Rs) (B : Build F V Rs) (ids : List Id) : List (PCall F V Rs) :=
  ids.flatMap fun i => (tgts A B.rows i).flatMap fun j => (A.cs (A.res j)).map fun c => (j, B.resT i j, c)

/-- A page of entries `ids` (a list page; a get is `ids = [j]`) and their embedded targets: every probe through ONE
memo over the Reader's View; unprobed targets show every declared control. -/
def page (A : App F V Rs) (a : Actor) (B : Build F V Rs) (ids : List Id) : Doc F V Rs :=
  let ps := entryCalls A ids ++ (if B.probeT then targetCalls A B ids else [])
  ps.zip (runMemo (ask A a B.rows) (readsOf A a B.rows) B.reads (fun _ => none) ps) ++
    (if B.probeT then [] else (targetCalls A B ids).map fun x => (x, True))

/-- The memo is invisible in a page: every call is answered as on the bare Reader View. -/
theorem page_eq (A : App F V Rs) (a : Actor) (B : Build F V Rs) (ids : List Id) :
    page A a B ids =
      (entryCalls A ids ++ (if B.probeT then targetCalls A B ids else [])).zip
        ((entryCalls A ids ++ (if B.probeT then targetCalls A B ids else [])).map fun x => ask A a B.rows x B.reads) ++
      (if B.probeT then [] else (targetCalls A B ids).map fun x => (x, True)) := by
  unfold page; dsimp only; rw [memo_sound_from agrees_empty]

/-- `j` is on the page: an entry, or a target embedded in one. -/
def appears (A : App F V Rs) (rows : Snap F V) (ids : List Id) (j : Id) : Prop :=
  j ∈ ids ∨ ∃ i ∈ ids, j ∈ tgts A rows i

omit [DecidableEq F] in
theorem mem_zip_map {α β : Type} (g : α → β) (l : List α) (x : α) (y : β) :
    (x, y) ∈ l.zip (l.map g) ↔ x ∈ l ∧ y = g x := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h, rfl⟩
    · rintro ⟨rfl | h, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨h, rfl⟩

/-- What z0's page shows for `j`: on the page, a declared control of `j`'s resource, not hidden by its rule in `σ`. -/
theorem shown_z0 (A : App F V Rs) (a : Actor) (σ : Snap F V) (ids : List Id) (j : Id) :
    shown (page A a (Build.z0 A σ) ids) j =
      {c | appears A σ ids j ∧ c ∈ A.cs (A.res j) ∧ ask A a σ (j, A.res j, c) σ} := by
  ext c
  unfold page
  simp only [Build.z0, ite_true, List.append_nil]
  rw [memo_sound_from agrees_empty]
  simp only [shown, Set.mem_ofPred_eq, mem_zip_map, entryCalls, targetCalls, appears, List.mem_append,
    List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s, P, ⟨(⟨i, hi, c', hc, rfl, rfl, rfl⟩ | ⟨i, hi, k, hk, c', hc, rfl, rfl, rfl⟩), rfl⟩, hP⟩
    · exact ⟨Or.inl hi, hc, hP⟩
    · exact ⟨Or.inr ⟨i, hi, hk⟩, hc, hP⟩
  · rintro ⟨hj | ⟨i, hi, hk⟩, hc, hP⟩
    · exact ⟨_, _, ⟨Or.inl ⟨j, hj, c, hc, rfl, rfl, rfl⟩, rfl⟩, hP⟩
    · exact ⟨_, _, ⟨Or.inr ⟨i, hi, j, hk, c, hc, rfl, rfl, rfl⟩, rfl⟩, hP⟩

/-- In one View: a record's controls on a list page (as an entry, or as a target embedded in any entry) are those of
its get, with the whole page probed through one shared memo and every target with its own resource's rule. -/
theorem page_independent (A : App F V Rs) (a : Actor) (σ : Snap F V) (ids : List Id) (j : Id)
    (h : appears A σ ids j) :
    shown (page A a (Build.z0 A σ) ids) j = shown (page A a (Build.z0 A σ) [j]) j := by
  rw [shown_z0, shown_z0]
  ext c
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h2⟩ => ⟨Or.inl (List.mem_singleton_self _), h2⟩, fun ⟨_, h2⟩ => ⟨h, h2⟩⟩

end Pages

/-- Resource 0 (record 0, expands to [1], every write allowed); resource 1 (record 1, `lockRule`). -/
def appL : App ℕ ℕ ℕ :=
  { res := fun i => if i = 1 then 1 else 0, rule := fun s => if s = 1 then lockRule else fun _ _ => all,
    cs := fun _ => [.update], exp := fun s _ => if s = 0 then [1] else [], rd := fun _ _ => [2] }

theorem get1_offered_A : Ctl.update ∈ shown (page appL 0 (Build.z0 appL σA) [1]) 1 := by
  rw [shown_z0]
  refine ⟨Or.inl (List.mem_singleton_self _), by simp [appL], child, rfl, ?_⟩
  rintro (h | ⟨p, hp, hn⟩)
  · simp [appL, lockRule, probeReq, child, σA, all] at h
  · simp [appL, lockRule, probeReq, child, σA, all] at hp; subst hp; exact hn trivial

theorem get1_hidden_B : Ctl.update ∉ shown (page appL 0 (Build.z0 appL σB) [1]) 1 := by
  rw [shown_z0]
  rintro ⟨-, -, r, hr, ho⟩
  simp [σB, σA] at hr; subst hr
  exact ho (Or.inl (by simp [appL, lockRule, probeReq, child, σB, parentLocked]))

/-- Rows from View A, the Reader in View B: record 1 is hidden on the page, offered by its get in A. -/
theorem two_views_break_page :
    Ctl.update ∉ shown (page appL 0 ⟨σA, σB, fun _ j => appL.res j, true⟩ [1]) 1 ∧
      Ctl.update ∈ shown (page appL 0 (Build.z0 appL σA) [1]) 1 := by
  refine ⟨?_, get1_offered_A⟩
  rintro ⟨s, P, hm, hP⟩
  simp [page, entryCalls, targetCalls, tgts, appL, runMemo, σA] at hm
  obtain ⟨rfl, hiff⟩ := hm
  obtain ⟨r, hr, ho⟩ := hiff.1 hP
  simp [σA] at hr; subst hr
  exact ho (Or.inl (by simp [lockRule, probeReq, child, through, σB, parentLocked]))

/-- The embedded target probed with its parent's rule: record 1 shows update on the page of 0, not in its get. -/
theorem parent_rule_breaks_page :
    Ctl.update ∈ shown (page appL 0 ⟨σB, σB, fun i _ => appL.res i, true⟩ [0]) 1 ∧
      Ctl.update ∉ shown (page appL 0 (Build.z0 appL σB) [1]) 1 := by
  refine ⟨?_, get1_hidden_B⟩
  refine ⟨0, ask appL 0 σB (1, 0, .update) σB, ?_, child, by simp [σB, σA], ?_⟩
  · rw [page_eq]; simp [entryCalls, targetCalls, tgts, appL, σB, σA]
  · rintro (h | ⟨p, hp, hn⟩)
    · simp [appL, all, probeReq] at h
    · simp [appL, all, probeReq] at hp; subst hp; exact hn trivial

/-- The earlier probe: embedded targets not probed; record 1 shows update on the page of 0, not in its get. -/
theorem unprobed_embed_breaks_page :
    Ctl.update ∈ shown (page appL 0 ⟨σB, σB, fun _ j => appL.res j, false⟩ [0]) 1 ∧
      Ctl.update ∉ shown (page appL 0 (Build.z0 appL σB) [1]) 1 :=
  ⟨⟨1, True, by simp [page, targetCalls, tgts, appL, σB, σA], trivial⟩, get1_hidden_B⟩

/-! ## 6. A move with input -/

section Moves
variable [DecidableEq F]

/-- The real move `m` (field `f` to `t`, Input `ins`) with input `inp`. -/
def moveReq (a : Actor) (m : Name) (f : F) (t : V) (ins : List F) (o inp : Rec F V) : Req F V :=
  { actor := a, op := .patch, action := some m, old := some o, new := some (withInput (moved o f t) ins inp) }

/-- The move with its Input fields unknown (removed), written out here, independently of `probeReq`. -/
def unknownReq (a : Actor) (m : Name) (f : F) (t : V) (ins : List F) (o : Rec F V) : Req F V :=
  { actor := a, op := .patch, action := some m, old := some o, new := some (removed (moved o f t) ins) }

/-- An absent input is unknown, for the move `(m, f, To, Input)`: whenever the rule accepts the move with some
candidate input, it answers the move with the Input fields REMOVED by a scope holding `Old` (the only part of the answer
`Hides` reads). A property of the rule and the move; the request is written out, not taken from `probeReq`. -/
def AbsentUnknown (rule : Rule F V) (cands : Set (Rec F V)) (m : Name) (f : F) (t : V) (ins : List F) : Prop :=
  ∀ a σ i o, (∃ inp ∈ cands, accepts (rule (moveReq a m f t ins o inp) σ) i (moveReq a m f t ins o inp)) →
    ∃ p, rule (unknownReq a m f t ins o) σ = .scope p ∧ p i o

/-- An absent move control: the rule refuses the move for EVERY candidate input, at that snapshot. The proof needs the
probe's `New` to be exactly `Old ⊕ {f := To}` with the Input fields removed, and its `Old` the stored record. -/
theorem move_probe {rule : Rule F V} {cands : Set (Rec F V)} {m : Name} {f : F} {t : V} {ins : List F}
    (hu : AbsentUnknown rule cands m f t ins) {a : Actor} {σ : Snap F V} {i : Id} {o : Rec F V}
    (h : ¬ Offered rule a σ i o (.move m f t ins)) :
    ∀ inp ∈ cands, ¬ accepts (rule (moveReq a m f t ins o inp) σ) i (moveReq a m f t ins o inp) := by
  intro inp hi ha
  obtain ⟨p, hp, hpo⟩ := hu a σ i o ⟨inp, hi, ha⟩
  apply h
  rintro (hd | ⟨p', hp', hn⟩)
  · simp only [probeReq, unknownReq] at hd hp; rw [hp] at hd; cases hd
  · simp only [probeReq, unknownReq] at hp hp'; rw [hp] at hp'; cases hp'; exact hn hpo

/-- The old, too strong form (round 1): over every request and every `ins`, with the scope asked on the `New` too. -/
def AbsentUnknownAll (rule : Rule F V) (cands : Set (Rec F V)) : Prop :=
  ∀ (q : Req F V) (σ : Snap F V) (i : Id) (n : Rec F V) (ins : List F),
    (∃ inp ∈ cands, accepts (rule { q with new := some (withInput n ins inp) } σ) i
      { q with new := some (withInput n ins inp) }) →
    accepts (rule { q with new := some (removed n ins) } σ) i { q with new := some (removed n ins) }

/-- Strict's state rule meets the hypothesis for every move whose Input does not contain the guarded field (for the
move's own field, a declaration refusal of Go). -/
theorem changeGuarded_absentUnknown [DecidableEq V] (base : Rule F V) (g : F) (legal : Option V → Option V → Prop)
    [DecidableRel legal] (cands : Set (Rec F V)) (m : Name) (f : F) (t : V) (ins : List F) (hg : g ∉ ins) :
    AbsentUnknown (changeGuarded base g legal) cands m f t ins := by
  rintro a σ i o ⟨inp, -, p, hp, hpo, -⟩
  have hk : withInput (moved o f t) ins inp g = removed (moved o f t) ins g := by simp [removed, withInput, hg]
  refine ⟨p, ?_, hpo o rfl⟩
  simp only [moveReq, unknownReq, changeGuarded, Option.bind_some] at hp ⊢
  simp only [hk] at hp; exact hp

end Moves

/-- `cancel` (name 5) moves field 0 to 9 with Input [2] (the reason). -/
def cancel : Ctl ℕ ℕ := .move 5 0 9 [2]

/-- The usual z0 rule: a tenant scope (field 7 = 1); `New` not read. -/
def tenant : Rule ℕ ℕ := fun _ _ => .scope fun _ r => r 7 = some 1
def rt : Rec ℕ ℕ := fun g => if g = 7 then some 1 else if g = 0 then some 0 else none

theorem tenant_absentUnknown (cands : Set (Rec ℕ ℕ)) (m : Name) (f : ℕ) (t : ℕ) (ins : List ℕ) :
    AbsentUnknown tenant cands m f t ins := by
  rintro a σ i o ⟨inp, -, p, hp, hpo, -⟩
  exact ⟨p, by simpa [tenant, unknownReq] using hp, hpo o rfl⟩

/-- Strict's state rule with the step 0 → 9 (cancel). -/
def stateMove : Rule ℕ ℕ := changeGuarded (fun _ _ => all) 0 (fun x y => x = some 0 ∧ y = some 9)

theorem stateMove_absentUnknown (cands : Set (Rec ℕ ℕ)) (m : Name) (f t : ℕ) (ins : List ℕ) (h : 0 ∉ ins) :
    AbsentUnknown stateMove cands m f t ins :=
  changeGuarded_absentUnknown _ _ _ cands m f t ins h

/-- Controls of the OLD form: the tenant rule and the state rule are not `AbsentUnknownAll`. -/
theorem tenant_not_absentUnknownAll : ¬ AbsentUnknownAll tenant Set.univ := by
  intro hu
  obtain ⟨p, hp, -, hpn⟩ := hu { actor := 0, op := .patch, old := some rt, new := none } (fun _ => none) 1 rt [7]
    ⟨fun _ => some 1, trivial, fun _ _ => _, rfl, fun o h => by cases h; rfl, fun n h => by cases h; simp [withInput]⟩
  simp only [tenant, Answer.scope.injEq] at hp; subst hp
  simpa [removed, withInput] using hpn _ rfl

theorem stateMove_not_absentUnknownAll : ¬ AbsentUnknownAll stateMove Set.univ := by
  intro hu
  obtain ⟨p, hp, -⟩ := hu { actor := 0, op := .patch, action := some 5, old := some r0, new := none } (fun _ => none) 1 r0 [0]
    ⟨fun _ => some 9, trivial, fun _ _ => True, by simp [stateMove, changeGuarded, withInput, r0]; rfl,
      fun _ _ => trivial, fun _ _ => trivial⟩
  simp [stateMove, changeGuarded, removed, withInput, r0] at hp

/-- Both offer `cancel` (non-vacuity of the new form's instances). -/
theorem tenant_offers_cancel : Offered tenant 0 (fun _ => none) 1 rt cancel := by
  rintro (h | ⟨p, hp, hn⟩)
  · cases h
  · simp only [tenant, Answer.scope.injEq] at hp; subst hp; exact hn rfl

theorem stateMove_offers_cancel : Offered stateMove 0 (fun _ => none) 1 r0 cancel := by
  rintro (h | ⟨p, hp, hn⟩)
  · simp [stateMove, changeGuarded, cancel, probeReq, removed, withInput, moved, r0, all] at h
  · simp [stateMove, changeGuarded, cancel, probeReq, removed, withInput, moved, r0, all] at hp; subst hp
    exact hn trivial

/-- `f ∉ Input` is needed: a cancel whose Input contains its own field 0 is hidden by the state rule (the probe
removes the status), yet the cancel with input 9 is accepted. -/
theorem own_field_input_hides_move :
    ¬ Offered stateMove 0 (fun _ => none) 1 r0 (.move 5 0 9 [0]) ∧
      accepts (stateMove (moveReq 0 5 0 9 [0] r0 fun _ => some 9) fun _ => none) 1
        (moveReq 0 5 0 9 [0] r0 fun _ => some 9) := by
  refine ⟨fun h => h (Or.inl ?_), ⟨fun _ _ => True, ?_, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · simp [stateMove, changeGuarded, probeReq, removed, withInput, r0]
  · simp [stateMove, changeGuarded, moveReq, withInput, r0]; rfl

theorem stateMove_not_absentUnknown_own_field : ¬ AbsentUnknown stateMove Set.univ 5 0 9 [0] := fun hu =>
  move_probe hu own_field_input_hides_move.1 _ trivial own_field_input_hides_move.2

/-- Reads a missing reason as no reason: Deny a cancel whose reason is missing or empty (0). -/
def needsReason : Rule ℕ ℕ := fun q _ =>
  if q.action = some 5 ∧ (q.new.bind (· 2) = none ∨ q.new.bind (· 2) = some 0) then .deny else all

/-- Reads a missing reason as unknown: Deny only a reason that is given and empty. -/
def reasonUnknown : Rule ℕ ℕ := fun q _ => if q.action = some 5 ∧ q.new.bind (· 2) = some 0 then .deny else all

theorem reasonUnknown_absentUnknown (m : Name) (f t : ℕ) (ins : List ℕ) :
    AbsentUnknown reasonUnknown Set.univ m f t ins := by
  rintro a σ i o ⟨inp, -, p, hp, -, -⟩
  refine ⟨fun _ _ => True, ?_, trivial⟩
  by_cases h2 : 2 ∈ ins
  · exact ite_eq_right_iff.2 fun h => by simp [unknownReq, removed, withInput, h2] at h
  · have hk : removed (moved o f t) ins 2 = withInput (moved o f t) ins inp 2 := by simp [removed, withInput, h2]
    have hnd : ¬ (some m = some 5 ∧ withInput (moved o f t) ins inp 2 = some 0) := fun hc => by
      have : reasonUnknown (moveReq a m f t ins o inp) σ = .deny := ite_eq_left_iff.2 fun h => absurd hc h
      rw [this] at hp; cases hp
    exact ite_eq_right_iff.2 fun h => absurd (by simpa [unknownReq, hk] using h) hnd

/-- Probing without the input (the reason missing) hides `cancel` for `needsReason`, though a cancel with reason 3
is accepted. -/
theorem needs_reason_hides_cancel :
    ¬ Offered needsReason 0 (fun _ => none) 1 r0 cancel ∧
      accepts (needsReason (moveReq 0 5 0 9 [2] r0 fun _ => some 3) fun _ => none) 1
        (moveReq 0 5 0 9 [2] r0 fun _ => some 3) := by
  refine ⟨fun h => h (Or.inl ?_), ⟨fun _ _ => True, ?_, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · simp [needsReason, cancel, probeReq, removed, withInput]
  · simp [needsReason, moveReq, withInput]; rfl

/-- The hypothesis is needed: `needsReason` is not `AbsentUnknown` for `cancel`. -/
theorem needsReason_not_absentUnknown : ¬ AbsentUnknown needsReason Set.univ 5 0 9 [2] := fun hu =>
  move_probe hu needs_reason_hides_cancel.1 _ trivial needs_reason_hides_cancel.2

/-- Non-vacuity of `move_probe`: `reasonUnknown` offers `cancel` on `r0`. -/
theorem reasonUnknown_offers_cancel : Offered reasonUnknown 0 (fun _ => none) 1 r0 cancel := by
  rintro (h | ⟨p, hp, hn⟩)
  · simp [reasonUnknown, cancel, probeReq, removed, withInput, all] at h
  · simp [reasonUnknown, cancel, probeReq, removed, withInput, all] at hp; subst hp; exact hn trivial

/-- Non-vacuity of the conclusion: a rule refusing every write is `AbsentUnknown` and hides `cancel`, so `move_probe`
concludes that every input is refused. -/
theorem denyAll_move_probe : AbsentUnknown (fun _ _ => (.deny : Answer ℕ ℕ)) Set.univ 5 0 9 [2] ∧
    ¬ Offered (fun _ _ => (.deny : Answer ℕ ℕ)) 0 (fun _ => none) 1 r0 cancel :=
  ⟨(by rintro _ _ _ _ ⟨_, -, _, hp, -⟩; cases hp), fun h => h (Or.inl rfl)⟩

/-! ## What waits for a second person

A refused write that only its missing approval refuses says so. Core asks its question once more, of ONE approved run: the
same request, citing an approval request that has its votes. -/

section Waits

/-- A vote on the cited request, as a row counts it: approve or reject, by an author of the request, by a person, whose. -/
structure Vote where
  approve : Bool
  author : Bool := false
  person : Bool := true
  voter : ℕ
  deriving DecidableEq

/-- What a request brings of an approval: it cites no request, or it cites one with these votes. -/
abbrev Votes := Option (List Vote)

/-- The votes of `l` that meet `c`. -/
def meeting (c : Vote → Option Bool) (l : List Vote) : ℕ := (l.filter fun x => c x == some true).length

/-- The tests that read the approval: `$request.approval_request eq null`, and "the votes that meet `c` are fewer than
`n`", UNKNOWN with nothing cited (the count compares with a NULL) and where `c` cannot be judged on a vote (it reads a
field of the vote that `Vote` does not have: its reason, its instant). `ne null` and `gte n` are their `not`. -/
inductive VTest
  | uncited
  | fewer (c : Vote → Option Bool) (n : ℕ)

def VTest.val (u : Votes) : VTest → Option Bool
  | .uncited => some u.isNone
  | .fewer c n => u.bind fun l => if l.all (fun x => (c x).isSome) then some (decide (meeting c l < n)) else none

/-- A row's condition: a test that does not read the approval (`fact`), one that does (`vote`), and Kleene's connectives
(`Cond3`'s; `all` and `any` are folds of these two). `told` says of a fact that this person could compute it by the reads
they may make, or that it speaks of them alone; the judge does not read it, only `tells` does. -/
inductive When (F V : Type)
  | fact (p : Req F V → Snap F V → Id → Rec F V → Option Bool) (told : Bool := true)
  | vote (k : VTest)
  | and (a b : When F V)
  | or (a b : When F V)
  | not (a : When F V)

/-- The judge's value of a condition: TRUE, FALSE, or `none`, it cannot be judged. -/
def When.ev (u : Votes) (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) : When F V → Option Bool
  | .fact p _ => p q σ i r
  | .vote k => k.val u
  | .and a b => Z0laws.Cond3.kAnd (a.ev u q σ i r) (b.ev u q σ i r)
  | .or a b => Z0laws.Cond3.kOr (a.ev u q σ i r) (b.ev u q σ i r)
  | .not a => (a.ev u q σ i r).map (!·)

/-- The value with EACH vote test answered as leads to `want`, by itself (under a `not`, the other way round): the best
that any votes could bring (`lift_best`), and not always what one run brings (`each_test_by_itself_lies`). -/
def When.lift (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) : Bool → When F V → Option Bool
  | _, .fact p _ => p q σ i r
  | want, .vote _ => some want
  | want, .and a b => Z0laws.Cond3.kAnd (a.lift q σ i r want) (b.lift q σ i r want)
  | want, .or a b => Z0laws.Cond3.kOr (a.lift q σ i r want) (b.lift q σ i r want)
  | want, .not a => (a.lift q σ i r (!want)).map (!·)

/-- The condition reads the approval. -/
def When.reads : When F V → Bool
  | .fact _ _ => false
  | .vote _ => true
  | .and a b | .or a b => a.reads || b.reads
  | .not a => a.reads

/-- The one run `u` answers every vote test of the condition as leads to `want`. -/
def When.Settled (u : Votes) : Bool → When F V → Prop
  | _, .fact _ _ => True
  | want, .vote k => k.val u = some want
  | want, .and a b | want, .or a b => a.Settled u want ∧ b.Settled u want
  | want, .not a => a.Settled u (!want)

/-- A row of a permission table: allow or deny. -/
structure Row (F V : Type) where
  allow : Bool
  when : When F V

/-- The table on the rows' values: an allow row TRUE and every deny row FALSE (`holds_is_table`). -/
def holds (T : List (Row F V)) (val : Row F V → Option Bool) : Bool :=
  T.any (fun w => w.allow && val w == some true) && T.all (fun w => w.allow || val w == some false)

/-- `holds` is the judge of `Cond3`'s permission tables: deny wins, a deny row that cannot be judged refuses, an allow row
that cannot be judged allows nothing, no row is a refusal. -/
theorem holds_is_table {G R : Type} (T : List (Row F V)) (val : Row F V → Option Bool) (db : Z0laws.Cond3.DB G R)
    (x : Z0laws.Cond3.Rec G) : holds T val = true ↔
      Z0laws.Cond3.admits (Z0laws.Cond3.perm [] (T.map fun w => (w.allow, Z0laws.Cond3.ofTri (val w)))) db x := by
  have ht : ∀ (e : Z0laws.Cond3.Env) (b : Option Bool), Z0laws.Cond3.evC e db x x (Z0laws.Cond3.ofTri b) = b := by
    intro e b
    rcases b with _ | _ | _ <;>
      simp [Z0laws.Cond3.ofTri, Z0laws.Cond3.evC, Z0laws.Cond3.evE, Z0laws.Cond3.evL, Z0laws.Cond3.cmpV,
        Z0laws.Cond3.allK, Z0laws.Cond3.anyK]
  rw [Z0laws.Cond3.decide_spec]
  simp only [holds, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨⟨w, hw, ha, hv⟩, hd⟩
    refine ⟨⟨_, ⟨w, hw, rfl⟩, ha, by rw [ht]; exact hv⟩, ?_⟩
    rintro _ ⟨d, hdT, rfl⟩ hda
    rw [ht]
    exact (hd d hdT).resolve_left (by simp only at hda; simp [hda])
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, ha, hv⟩, hd⟩
    rw [ht] at hv
    refine ⟨⟨w, hw, ha, hv⟩, fun d hdT => ?_⟩
    cases hda : d.allow
    · right; have := hd _ ⟨d, hdT, rfl⟩ hda; rwa [ht] at this
    · exact Or.inl rfl

/-- A table's rule: the records on which it allows. -/
def tableRule (T : List (Row F V)) (u : Votes) : Rule F V := fun q σ =>
  .scope fun i r => holds T (fun w => w.when.ev u q σ i r) = true

/-- The request `q` on record `i` WAITS for approval: refused with what it brings now, `u`, and allowed to the one run
that brings `v`, a request with its votes. The second question is the judge's own, of every row, allow and deny, on ONE
run: so what is said to wait passes for a run that brings `v`, by definition, and whether `v` can be had is what is left
to know. It is the member of the document when `q` is a control's probe, and the word of a 403 when `q` is the write that
was sent. -/
def Waits (T : List (Row F V)) (u v : Votes) (σ : Snap F V) (i : Id) (q : Req F V) : Prop :=
  ¬ accepts (tableRule T u q σ) i q ∧ accepts (tableRule T v q σ) i q

/-- The run core asks about: every other person approves. `people` are those who may have an account; `own` is who asks,
the chain they act through and the authors of the request, whose votes count for nobody here; there is no other vote. -/
def others (people own : List ℕ) : List Vote :=
  (people.filter fun k => decide (k ∉ own)).map fun k => { approve := true, voter := k }

def approvedBy (people own : List ℕ) : Votes := some (others people own)

theorem others_spec {people own : List ℕ} {x : Vote} (h : x ∈ others people own) :
    x.approve = true ∧ x.author = false ∧ x.person = true ∧ x.voter ∉ own ∧ x.voter ∈ people := by
  simp only [others, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, h2, h1⟩

/-- The refuted variant: the deny rows with each vote test answered by itself, the allow rows as now. -/
def liftRule (T : List (Row F V)) (u : Votes) : Rule F V := fun q σ =>
  .scope fun i r => holds T (fun w => if w.allow then w.when.ev u q σ i r else w.when.lift q σ i r false) = true

/-- The deny rows that read the approval, taken out of the table. -/
def without (T : List (Row F V)) : List (Row F V) := T.filter fun w => w.allow || !w.when.reads

theorem accepts_scope {p : Id → Rec F V → Prop} {i : Id} {q : Req F V} :
    accepts (.scope p) i q ↔ (∀ o, q.old = some o → p i o) ∧ ∀ n, q.new = some n → p i n := by
  constructor
  · rintro ⟨_, h, h1⟩; cases h; exact h1
  · exact fun h => ⟨p, rfl, h⟩

theorem accepts_mono {p p' : Id → Rec F V → Prop} {i : Id} {q : Req F V} (h : ∀ r, p i r → p' i r)
    (ha : accepts (.scope p) i q) : accepts (.scope p') i q := by
  rw [accepts_scope] at *
  exact ⟨fun o ho => h o (ha.1 o ho), fun n hn => h n (ha.2 n hn)⟩

theorem holds_spec {T : List (Row F V)} {val : Row F V → Option Bool} : holds T val = true ↔
    (∃ w ∈ T, w.allow = true ∧ val w = some true) ∧ ∀ w ∈ T, w.allow = false → val w = some false := by
  simp only [holds, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl (forall₂_congr fun w _ => ?_)
  cases w.allow <;> simp

theorem lift_of_not_reads (u : Votes) (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ∀ (w : When F V) (want : Bool), w.reads = false → w.lift q σ i r want = w.ev u q σ i r
  | .fact _ _, _, _ => rfl
  | .vote _, _, h => by simp [When.reads] at h
  | .and a b, want, h => by
    simp only [When.reads, Bool.or_eq_false_iff] at h
    simp [When.lift, When.ev, lift_of_not_reads u q σ i r a want h.1, lift_of_not_reads u q σ i r b want h.2]
  | .or a b, want, h => by
    simp only [When.reads, Bool.or_eq_false_iff] at h
    simp [When.lift, When.ev, lift_of_not_reads u q σ i r a want h.1, lift_of_not_reads u q σ i r b want h.2]
  | .not a, want, h => by
    simp only [When.reads] at h
    simp [When.lift, When.ev, lift_of_not_reads u q σ i r a (!want) h]

theorem ev_of_settled {u : Votes} (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ∀ (w : When F V) (want : Bool), w.Settled u want → w.ev u q σ i r = w.lift q σ i r want
  | .fact _ _, _, _ => rfl
  | .vote _, _, h => h
  | .and a b, want, h => by
    simp [When.lift, When.ev, ev_of_settled q σ i r a want h.1, ev_of_settled q σ i r b want h.2]
  | .or a b, want, h => by
    simp [When.lift, When.ev, ev_of_settled q σ i r a want h.1, ev_of_settled q σ i r b want h.2]
  | .not a, want, h => by simp [When.lift, When.ev, ev_of_settled q σ i r a (!want) h]

/-- No votes do better than the lift: what some votes bring to `want`, the lift brings there. -/
theorem lift_best (u : Votes) (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ∀ (w : When F V) (want : Bool), w.ev u q σ i r = some want → w.lift q σ i r want = some want
  | .fact _ _, _, h => h
  | .vote _, _, _ => rfl
  | .not a, want, h => by
    simp only [When.ev, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    simp [When.lift, lift_best u q σ i r a b hb]
  | .and a b, want, h => by
    have ha := lift_best u q σ i r a want
    have hb := lift_best u q σ i r b want
    simp only [When.ev] at h
    simp only [When.lift]
    revert h ha hb
    generalize a.ev u q σ i r = x, b.ev u q σ i r = y, a.lift q σ i r want = x', b.lift q σ i r want = y'
    revert x y x' y' want
    decide
  | .or a b, want, h => by
    have ha := lift_best u q σ i r a want
    have hb := lift_best u q σ i r b want
    simp only [When.ev] at h
    simp only [When.lift]
    revert h ha hb
    generalize a.ev u q σ i r = x, b.ev u q σ i r = y, a.lift q σ i r want = x', b.lift q σ i r want = y'
    revert x y x' y' want
    decide

/-- Rule: "what is said to wait passes once the deny rows that read `$request.approval_request` are lifted", where no allow
row reads it. -/
theorem waits_passes_lifted {T : List (Row F V)} {u v : Votes} {σ : Snap F V} {i : Id} {q : Req F V}
    (ha : ∀ w ∈ T, w.allow = true → w.when.reads = false) (h : Waits T u v σ i q) :
    accepts (tableRule (without T) u q σ) i q := by
  have same : ∀ (w : When F V) (r : Rec F V), w.reads = false → w.ev u q σ i r = w.ev v q σ i r := fun w r hr =>
    (lift_of_not_reads u q σ i r w true hr).symm.trans (lift_of_not_reads v q σ i r w true hr)
  refine accepts_mono (fun r hr => ?_) h.2
  simp only [holds_spec, without, List.mem_filter] at hr ⊢
  obtain ⟨⟨w, hw, hwa, hv⟩, hd⟩ := hr
  refine ⟨⟨w, ⟨hw, by simp [hwa]⟩, hwa, (same w.when r (ha w hw hwa)).trans hv⟩, fun d hdT hda => ?_⟩
  exact (same d.when r (by simpa [hda] using hdT.2)).trans (hd d hdT.1 hda)

/-- Rule: "a row that refuses this person anyway gives no word", and no word is left out: where the run asked about settles
the vote tests (every one in a deny row as leads to FALSE, in an allow row to TRUE: the usual rows, `needs_votes_settled`),
a request that is refused with no word is refused to EVERY run, whatever votes it brings. -/
theorem no_word_no_votes {T : List (Row F V)} {u v : Votes} {σ : Snap F V} {i : Id} {q : Req F V}
    (hs : ∀ w ∈ T, w.when.Settled v w.allow) (hr : ¬ accepts (tableRule T u q σ) i q)
    (hw : ¬ Waits T u v σ i q) (u' : Votes) : ¬ accepts (tableRule T u' q σ) i q := by
  intro hacc
  refine hw ⟨hr, accepts_mono (fun r h => ?_) hacc⟩
  rw [holds_spec] at h ⊢
  have best : ∀ w ∈ T, w.when.ev u' q σ i r = some w.allow → w.when.ev v q σ i r = some w.allow := fun w hwT he => by
    rw [ev_of_settled q σ i r w.when w.allow (hs w hwT)]
    exact lift_best u' q σ i r w.when w.allow he
  obtain ⟨⟨w, hwT, hwa, hv⟩, hd⟩ := h
  refine ⟨⟨w, hwT, hwa, ?_⟩, fun d hdT hda => ?_⟩
  · have := best w hwT (by rw [hwa]; exact hv); rwa [hwa] at this
  · have := best d hdT (by rw [hda]; exact hd d hdT hda); rwa [hda] at this

/-- "No request is cited, or it has fewer than `n` votes that meet `c`" is settled by a run exactly when `c` can be judged
on each of its votes and `n` of them or more meet it. -/
theorem needs_votes_settled (c : Vote → Option Bool) (n : ℕ) (l : List Vote) :
    (When.or (.vote .uncited) (.vote (.fewer c n)) : When F V).Settled (some l) false ↔
      (∀ x ∈ l, (c x).isSome = true) ∧ n ≤ meeting c l := by
  simp only [When.Settled, VTest.val, Option.isNone_some, true_and, Option.bind_some]
  split_ifs with h
  · simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt]
    exact ⟨fun hn => ⟨by simpa using h, hn⟩, fun hn => hn.2⟩
  · simp only [reduceCtorEq, false_iff]
    exact fun hn => h (by simpa using hn.1)

/-- Rule: "a question that cannot be answered gives no word": on the stored record or on the one the write leaves, a deny
row that is unknown (or true) to the approved run, and no allow row true to it, each leave the word out. -/
theorem unanswered_no_word {T : List (Row F V)} {u v : Votes} {σ : Snap F V} {i : Id} {q : Req F V} {r : Rec F V}
    (hr : q.old = some r ∨ q.new = some r)
    (h : (∃ d ∈ T, d.allow = false ∧ d.when.ev v q σ i r ≠ some false) ∨
      ∀ w ∈ T, w.allow = true → w.when.ev v q σ i r ≠ some true) : ¬ Waits T u v σ i q := by
  rintro ⟨-, hl⟩
  have := hr.elim ((accepts_scope.1 hl).1 r) ((accepts_scope.1 hl).2 r)
  rw [holds_spec] at this
  obtain ⟨⟨w, hw, hwa, hv⟩, hd⟩ := this
  rcases h with ⟨d, hdT, hda, hne⟩ | h
  · exact hne (hd d hdT hda)
  · exact h w hw hwa hv

/-- Rule: "no other answer changes, and the word grants nothing", for the delete, whose probe is the write itself: exactly
one of three. The control is there and the delete is accepted now; or it waits: no control, and the delete sent as it is,
without votes, is refused; or neither, and no votes would let it pass (`no_word_no_votes`' condition). Whether the control
is there is `Offered`, which does not know the word (`absent_exact_delete`). -/
theorem delete_offered_waits_or_never [DecidableEq F] {T : List (Row F V)} {u v : Votes} {σ : Snap F V} {i : Id} {a : Actor}
    {r : Rec F V} (hs : ∀ w ∈ T, w.when.Settled v w.allow) :
    (Offered (tableRule T u) a σ i r .delete ↔ accepts (tableRule T u (delReq a r) σ) i (delReq a r)) ∧
    (Waits T u v σ i (delReq a r) → ¬ Offered (tableRule T u) a σ i r .delete) ∧
    (¬ Offered (tableRule T u) a σ i r .delete → ¬ Waits T u v σ i (delReq a r) →
      ∀ u', ¬ accepts (tableRule T u' (delReq a r) σ) i (delReq a r)) := by
  have hoff : Offered (tableRule T u) a σ i r .delete ↔ accepts (tableRule T u (delReq a r) σ) i (delReq a r) := by
    have := absent_exact_delete (tableRule T u) a σ i r
    simp only [tableRule, ne_eq, reduceCtorEq, not_false_eq_true, and_true] at this
    exact not_iff_not.1 this
  exact ⟨hoff, fun hw h => hw.1 (hoff.1 h), fun h hw => no_word_no_votes hs (fun hc => h (hoff.2 hc)) hw⟩

/-! #### What the word may tell -/

/-- One question asked of the rule: the request, the snapshot, the record. -/
structure Pt (F V : Type) where
  q : Req F V
  σ : Snap F V
  i : Id
  r : Rec F V

def When.at (u : Votes) (x : Pt F V) (w : When F V) : Option Bool := w.ev u x.q x.σ x.i x.r

/-- Some fact of the condition is not told. -/
def When.untold : When F V → Bool
  | .fact _ t => !t
  | .vote _ => false
  | .and a b | .or a b => a.untold || b.untold
  | .not a => a.untold

/-- The value with every untold fact UNKNOWN: what the told ones alone decide. -/
def When.blind (v : Votes) (x : Pt F V) : When F V → Option Bool
  | .fact p t => if t then p x.q x.σ x.i x.r else none
  | .vote k => k.val v
  | .and a b => Z0laws.Cond3.kAnd (a.blind v x) (b.blind v x)
  | .or a b => Z0laws.Cond3.kOr (a.blind v x) (b.blind v x)
  | .not a => (a.blind v x).map (!·)

/-- The told facts of the condition are the same at the two points. -/
def When.Agree (x y : Pt F V) : When F V → Prop
  | .fact p t => t = true → p x.q x.σ x.i x.r = p y.q y.σ y.i y.r
  | .vote _ => True
  | .and a b | .or a b => a.Agree x y ∧ b.Agree x y
  | .not a => a.Agree x y

theorem agree_symm {x y : Pt F V} : ∀ w : When F V, w.Agree x y → w.Agree y x
  | .fact _ _, h => fun t => (h t).symm
  | .vote _, _ => trivial
  | .and a b, h | .or a b, h => ⟨agree_symm a h.1, agree_symm b h.2⟩
  | .not a, h => agree_symm a h

/-- The told facts settle the condition: it has no other, or they alone make it TRUE or FALSE. -/
def When.told (v : Votes) (x : Pt F V) (w : When F V) : Bool := !w.untold || (w.blind v x).isSome

/-- What a 403 names: the deny row that is TRUE and stands first; with none, the first deny row that cannot be judged;
with none and no allow row TRUE, the first allow row that cannot be judged; else no row (`default`). -/
inductive Named
  | pass
  | row (k : ℕ) (undetermined : Bool)
  | default
  deriving DecidableEq

def named (T : List (Row F V)) (val : Row F V → Option Bool) : Named :=
  match T.findIdx? (fun w => !w.allow && val w == some true) with
  | some k => .row k false
  | none => match T.findIdx? (fun w => !w.allow && val w == none) with
    | some k => .row k true
    | none => if T.any (fun w => w.allow && val w == some true) then .pass else
      match T.findIdx? (fun w => w.allow && val w == none) with
      | some k => .row k true
      | none => .default

/-- The row stands before the one named. -/
def Named.after (j : ℕ) : Named → Bool
  | .row k _ => decide (j < k)
  | _ => false

/-- The word may be given: each row is settled for the approved run by told facts alone; or it is a deny row BEFORE the one
the 403 names, reads no approval, and is `sure`, a row that is never unknown (so the 403 has said that it is FALSE). -/
def tells (T : List (Row F V)) (sure : Row F V → Bool) (u v : Votes) (x : Pt F V) : Bool :=
  T.zipIdx.all fun p => p.1.when.told v x ||
    (!p.1.allow && !p.1.when.reads && sure p.1 && (named T fun w => w.when.at u x).after p.2)

/-- The word as it is given: the request waits, and saying so tells nothing new. -/
def word (T : List (Row F V)) (sure : Row F V → Bool) (u v : Votes) (x : Pt F V) : Bool :=
  !holds T (fun w => w.when.at u x) && holds T (fun w => w.when.at v x) && tells T sure u v x

theorem word_waits {T : List (Row F V)} {sure : Row F V → Bool} {u v : Votes} {σ : Snap F V} {i : Id} {a : Actor}
    {r : Rec F V} (h : word T sure u v ⟨delReq a r, σ, i, r⟩ = true) : Waits T u v σ i (delReq a r) := by
  simp only [word, Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold Waits tableRule
  rw [accepts_scope, accepts_scope]
  simp only [delReq, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]
  exact ⟨by simpa [When.at, delReq] using h.1.1, by simpa [When.at, delReq] using h.1.2⟩

theorem blind_agree (v : Votes) {x y : Pt F V} : ∀ w : When F V, w.Agree x y → w.blind v x = w.blind v y
  | .fact p t, h => by cases t <;> simp_all [When.blind, When.Agree]
  | .vote _, _ => rfl
  | .and a b, h => by simp [When.blind, blind_agree v a h.1, blind_agree v b h.2]
  | .or a b, h => by simp [When.blind, blind_agree v a h.1, blind_agree v b h.2]
  | .not a, h => by simp [When.blind, blind_agree v a h]

theorem at_agree (v : Votes) {x y : Pt F V} : ∀ w : When F V, w.Agree x y → w.untold = false → w.at v x = w.at v y
  | .fact p t, h, ht => by simp only [When.untold, Bool.not_eq_false'] at ht; exact h ht
  | .vote _, _, _ => rfl
  | .and a b, h, ht => by
    simp only [When.untold, Bool.or_eq_false_iff] at ht
    have h1 := at_agree v a h.1 ht.1; have h2 := at_agree v b h.2 ht.2
    simp only [When.at] at h1 h2 ⊢; simp only [When.ev, h1, h2]
  | .or a b, h, ht => by
    simp only [When.untold, Bool.or_eq_false_iff] at ht
    have h1 := at_agree v a h.1 ht.1; have h2 := at_agree v b h.2 ht.2
    simp only [When.at] at h1 h2 ⊢; simp only [When.ev, h1, h2]
  | .not a, h, ht => by
    have h1 := at_agree v a h ht
    simp only [When.at] at h1 ⊢; simp only [When.ev, h1]

/-- What the told facts decide is the value, whatever the others are. -/
theorem blind_sound (v : Votes) (x : Pt F V) : ∀ (w : When F V) (b : Bool), w.blind v x = some b → w.at v x = some b
  | .fact p t, b, h => by cases t <;> simp_all [When.blind, When.at, When.ev]
  | .vote _, _, h => h
  | .not a, b, h => by
    simp only [When.blind, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have := blind_sound v x a c hc
    simp only [When.at] at this ⊢; simp [When.ev, this]
  | .and a b, c, h => by
    have ha := blind_sound v x a; have hb := blind_sound v x b
    simp only [When.blind] at h
    simp only [When.at, When.ev] at ha hb ⊢
    revert h ha hb
    generalize a.blind v x = m, b.blind v x = n, a.ev v x.q x.σ x.i x.r = m', b.ev v x.q x.σ x.i x.r = n'
    revert m n m' n' c; decide
  | .or a b, c, h => by
    have ha := blind_sound v x a; have hb := blind_sound v x b
    simp only [When.blind] at h
    simp only [When.at, When.ev] at ha hb ⊢
    revert h ha hb
    generalize a.blind v x = m, b.blind v x = n, a.ev v x.q x.σ x.i x.r = m', b.ev v x.q x.σ x.i x.r = n'
    revert m n m' n' c; decide

theorem told_same (v : Votes) {x y : Pt F V} {w : When F V} (ha : w.Agree x y) (ht : w.told v x = true) :
    w.at v x = w.at v y := by
  simp only [When.told, Bool.or_eq_true, Bool.not_eq_true'] at ht
  rcases ht with h | h
  · exact at_agree v w ha h
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    rw [blind_sound v x w b hb, blind_sound v y w b (by rw [← blind_agree v w ha]; exact hb)]

theorem named_congr {T : List (Row F V)} {val val' : Row F V → Option Bool} (h : ∀ w ∈ T, val w = val' w) :
    named T val = named T val' := by
  have hf : ∀ (p : Row F V → Option Bool → Bool), T.findIdx? (fun w => p w (val w)) = T.findIdx? (fun w => p w (val' w)) :=
    fun p => by
      induction T with
      | nil => rfl
      | cons w T ih =>
        simp only [List.findIdx?_cons, h w List.mem_cons_self, ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
  have hy : (T.any fun w => w.allow && val w == some true) = T.any fun w => w.allow && val' w == some true :=
    Bool.eq_iff_iff.2 (by
      simp only [List.any_eq_true]
      exact exists_congr fun w => and_congr_right fun hw => by rw [h w hw])
  unfold named
  rw [hf fun w v => !w.allow && v == some true, hf fun w v => !w.allow && v == none, hf fun w v => w.allow && v == none, hy]

theorem named_pass {T : List (Row F V)} {val : Row F V → Option Bool} : named T val = .pass ↔ holds T val = true := by
  unfold named
  cases h1 : T.findIdx? (fun w => !w.allow && val w == some true) with
  | some k =>
    simp only [reduceCtorEq, false_iff]
    obtain ⟨hk, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    intro h
    have := (holds_spec.1 h).2 _ (List.getElem_mem hk) hp.1
    rw [hp.2] at this; cases this
  | none =>
    cases h2 : T.findIdx? (fun w => !w.allow && val w == none) with
    | some k =>
      simp only [reduceCtorEq, false_iff]
      obtain ⟨hk, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h2
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
      intro h
      have := (holds_spec.1 h).2 _ (List.getElem_mem hk) hp.1
      rw [hp.2] at this; cases this
    | none =>
      have hd : T.all (fun w => w.allow || val w == some false) = true := by
        rw [List.all_eq_true]; intro w hw
        have a := List.findIdx?_eq_none_iff.1 h1 w hw
        have b := List.findIdx?_eq_none_iff.1 h2 w hw
        revert a b
        cases w.allow <;> cases val w with
        | none => decide
        | some b => cases b <;> decide
      simp only [holds, hd, Bool.and_true]
      cases h : T.any (fun w => w.allow && val w == some true) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, iff_false]
        split <;> simp

/-- No deny row before the one named is TRUE. -/
theorem named_before {T : List (Row F V)} {val : Row F V → Option Bool} {j : ℕ} {w : Row F V} (hj : T[j]? = some w)
    (hw : w.allow = false) (h : (named T val).after j = true) : val w ≠ some true := by
  intro hv
  have hmem : w ∈ T := List.mem_of_getElem? hj
  unfold named at h
  cases h1 : T.findIdx? (fun w => !w.allow && val w == some true) with
  | none =>
    have := List.findIdx?_eq_none_iff.1 h1 w hmem
    simp [hw, hv] at this
  | some k =>
    rw [h1] at h
    simp only [Named.after, decide_eq_true_eq] at h
    obtain ⟨hk, -, hb⟩ := List.findIdx?_eq_some_iff_getElem.1 h1
    have he : T[j]'(h.trans hk) = w := by
      have := List.getElem?_eq_getElem (h.trans hk); rw [hj] at this; exact (Option.some.inj this).symm
    have := hb j h
    simp [he, hw, hv] at this

/-- Rule: "the word tells nothing that the 403 and the told facts do not": of two points at which every told fact is the same
and the refusal names the same row, the word is given at both or at neither, whatever the untold facts are. `sure` rows are
never unknown. -/
theorem word_tells_nothing_new {T : List (Row F V)} {sure : Row F V → Bool} {u v : Votes} {x y : Pt F V}
    (hs : ∀ w ∈ T, sure w = true → ∀ z, w.when.at u z ≠ none) (ha : ∀ w ∈ T, w.when.Agree x y)
    (hr : named T (fun w => w.when.at u x) = named T (fun w => w.when.at u y)) :
    word T sure u v x = word T sure u v y := by
  have hnow : holds T (fun w => w.when.at u x) = holds T (fun w => w.when.at u y) :=
    Bool.eq_iff_iff.2 (by rw [← named_pass, ← named_pass, hr])
  have ht : tells T sure u v x = tells T sure u v y := by
    unfold tells
    rw [hr]
    refine Bool.eq_iff_iff.2 ?_
    rw [List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun p hp => ?_
    have hw : p.1 ∈ T := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hp)
    simp only [When.told, blind_agree v p.1.when (ha p.1 hw)]
  by_cases h : tells T sure u v x = true
  · have hv : ∀ w ∈ T, w.when.at v x = w.when.at v y := by
      intro w hw
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
      have hq := List.all_eq_true.1 h (w, j) (List.mem_zipIdx_iff_getElem?.2 hj)
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hq
      rcases hq with hq | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact told_same v (ha w hw) hq
      · have key : ∀ z, (named T fun w => w.when.at u z).after j = true → w.when.at v z = some false := by
          intro z hz
          have e : w.when.at v z = w.when.at u z :=
            (lift_of_not_reads v z.q z.σ z.i z.r w.when true h2).symm.trans (lift_of_not_reads u z.q z.σ z.i z.r w.when true h2)
          have n1 := named_before hj h1 hz
          have n2 := hs w hw h3 z
          rw [e]
          rcases hh : w.when.at u z with _ | _ | _ <;> simp_all
        rw [key x h4, key y (by rw [← hr]; exact h4)]
    have hvv : holds T (fun w => w.when.at v x) = holds T (fun w => w.when.at v y) := by
      refine Bool.eq_iff_iff.2 ?_
      rw [holds_spec, holds_spec]
      refine and_congr (exists_congr fun w => and_congr_right fun hw => ?_) (forall₂_congr fun w hw => ?_) <;> rw [hv w hw]
    simp only [word, hnow, hvv, ht]
  · have h' : tells T sure u v y = false := by rw [← ht]; simpa using h
    simp only [word, h', by simpa using h, Bool.and_false]

/-- "One of these ids wrote the record", on the ids that did: UNKNOWN where none is recorded. -/
def wroteOne (own writers : List ℕ) : Option Bool := if writers = [] then none else some (own.any fun a => decide (a ∈ writers))

/-- Rule: "a test of the writers against the caller's own ids says something of the caller alone": two records with writers
that hold the same of the caller's ids give one answer, whoever the other writers are. -/
theorem own_writers_test_names_nobody (own W W' : List ℕ) (h : W ≠ []) (h' : W' ≠ []) (hs : ∀ a ∈ own, a ∈ W ↔ a ∈ W') :
    wroteOne own W = wroteOne own W' := by
  simp only [wroteOne, h, h', ite_false, Option.some.injEq]
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact exists_congr fun a => and_congr_right fun ha => hs a ha

/-! #### What the document says of a step that is refused -/

/-- The told facts alone refuse: they make a deny row TRUE, or every allow row FALSE. -/
def refusedTold (T : List (Row F V)) (u : Votes) (x : Pt F V) : Bool :=
  T.any (fun w => !w.allow && w.when.blind u x == some true) ||
    T.all (fun w => !w.allow || w.when.blind u x == some false)

/-- The told facts alone say which row is named: when a deny row is TRUE, it is told and so is each deny row before it; when
none is, every row is told. -/
def nameTold (T : List (Row F V)) (u : Votes) (x : Pt F V) : Bool :=
  match named T fun w => w.when.at u x with
  | .row k false => T.zipIdx.all fun p => p.1.allow || decide (k < p.2) || p.1.when.told u x
  | _ => T.all fun w => w.when.told u x

/-- What the document says of a step asked on the records `xs` (the one the write leaves, the stored one): nothing; that it
is refused; or that and what is named on each record, of which the 403 of the write gives the first that refuses. -/
def refusedDoc (T : List (Row F V)) (u : Votes) (xs : List (Pt F V)) : Option (Option (List Named)) :=
  if xs.any (refusedTold T u) then
    some (if xs.all (nameTold T u) then some (xs.map fun x => named T fun w => w.when.at u x) else none)
  else none

theorem refusedTold_agree {T : List (Row F V)} {u : Votes} {x y : Pt F V} (ha : ∀ w ∈ T, w.when.Agree x y) :
    refusedTold T u x = refusedTold T u y := by
  unfold refusedTold
  refine Bool.eq_iff_iff.2 ?_
  simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true]
  refine or_congr (exists_congr fun w => and_congr_right fun hw => ?_) (forall₂_congr fun w hw => ?_) <;>
    rw [blind_agree u w.when (ha w hw)]

/-- What the told facts refuse is refused. -/
theorem refusedTold_sound {T : List (Row F V)} {u : Votes} {x : Pt F V} (h : refusedTold T u x = true) :
    holds T (fun w => w.when.at u x) = false := by
  rw [← Bool.not_eq_true, holds_spec]
  rintro ⟨⟨w, hw, hwa, hv⟩, hd⟩
  simp only [refusedTold, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h with ⟨d, hdT, hda, hb⟩ | h
  · have := hd d hdT hda; rw [blind_sound u x _ _ hb] at this; cases this
  · rcases h w hw with h | h
    · rw [hwa] at h; cases h
    · rw [blind_sound u x _ _ h] at hv; cases hv

/-- The first deny row that is TRUE is the one named. -/
theorem named_first {T : List (Row F V)} {val : Row F V → Option Bool} {k : ℕ} : named T val = .row k false ↔
    ∃ w, T[k]? = some w ∧ w.allow = false ∧ val w = some true ∧
      ∀ j w', T[j]? = some w' → j < k → w'.allow = false → val w' ≠ some true := by
  have hf : named T val = .row k false ↔ T.findIdx? (fun w => !w.allow && val w == some true) = some k := by
    unfold named
    cases T.findIdx? (fun w => !w.allow && val w == some true) with
    | some j => simp
    | none =>
      simp only [reduceCtorEq, iff_false]
      split
      · simp
      · split
        · simp
        · split <;> simp
  rw [hf, List.findIdx?_eq_some_iff_getElem]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and]
  constructor
  · rintro ⟨hk, ⟨h1, h2⟩, h3⟩
    refine ⟨T[k], List.getElem?_eq_getElem hk, h1, h2, fun j w' hj hjk ha => ?_⟩
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact h3 j hjk ha
  · rintro ⟨w, hw, h1, h2, h3⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    exact ⟨hk, ⟨h1, h2⟩, fun j hj ha => h3 j _ (List.getElem?_eq_getElem (hj.trans hk)) hj ha⟩

/-- Where the told facts say which row is named, it is the one named wherever they are the same. -/
theorem nameTold_named {T : List (Row F V)} {u : Votes} {x y : Pt F V} (ha : ∀ w ∈ T, w.when.Agree x y)
    (h : nameTold T u x = true) : named T (fun w => w.when.at u x) = named T (fun w => w.when.at u y) := by
  have hall : (T.all fun w => w.when.told u x) = true →
      named T (fun w => w.when.at u x) = named T (fun w => w.when.at u y) := by
    intro h
    have hv : ∀ w ∈ T, w.when.at u x = w.when.at u y := fun w hw => told_same u (ha w hw) (List.all_eq_true.1 h w hw)
    exact named_congr hv
  unfold nameTold at h
  split at h
  · next k hk =>
    rw [hk]; symm
    obtain ⟨w, hw, h1, h2, h3⟩ := named_first.1 hk
    have same : ∀ j w', T[j]? = some w' → w'.allow = false → j ≤ k → w'.when.at u x = w'.when.at u y := by
      intro j w' hj hd hjk
      have := List.all_eq_true.1 h (w', j) (List.mem_zipIdx_iff_getElem?.2 hj)
      simp only [hd, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
      exact told_same u (ha w' (List.mem_of_getElem? hj)) (this.resolve_left (by omega))
    refine named_first.2 ⟨w, hw, h1, by rw [← same k w hw h1 le_rfl]; exact h2, fun j w' hj hjk hd => ?_⟩
    rw [← same j w' hj hd hjk.le]
    exact h3 j w' hj hjk hd
  · exact hall h

theorem nameTold_agree {T : List (Row F V)} {u : Votes} {x y : Pt F V} (ha : ∀ w ∈ T, w.when.Agree x y) :
    nameTold T u x = nameTold T u y := by
  have key : ∀ {x y : Pt F V}, (∀ w ∈ T, w.when.Agree x y) → nameTold T u x = true → nameTold T u y = true := by
    intro x y ha h
    have hn := nameTold_named ha h
    have ht : ∀ w ∈ T, w.when.told u x = w.when.told u y := fun w hw => by
      simp only [When.told, blind_agree u w.when (ha w hw)]
    unfold nameTold at h ⊢
    rw [← hn]
    split at h
    · rw [List.all_eq_true] at h ⊢
      intro p hp
      rw [← ht p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hp))]
      exact h p hp
    · rw [List.all_eq_true] at h ⊢
      exact fun w hw => by rw [← ht w hw]; exact h w hw
  exact Bool.eq_iff_iff.2 ⟨key ha, key fun w hw => agree_symm w.when (ha w hw)⟩

/-- Rule: "what the document says of a refused step tells nothing that the told facts do not": of two worlds in which every
told fact is the same, on each record of the write, it says the same, and is silent in both or in neither, whatever the
untold facts are and whatever a 403 would say. -/
theorem refused_tells_nothing_new {T : List (Row F V)} {u : Votes} {xs ys : List (Pt F V)}
    (ha : List.Forall₂ (fun x y => ∀ w ∈ T, w.when.Agree x y) xs ys) : refusedDoc T u xs = refusedDoc T u ys := by
  have h1 : xs.any (refusedTold T u) = ys.any (refusedTold T u) := by
    induction ha with
    | nil => rfl
    | cons h _ ih => simp only [List.any_cons, refusedTold_agree h, ih]
  have h2 : xs.all (nameTold T u) = ys.all (nameTold T u) := by
    clear h1
    induction ha with
    | nil => rfl
    | cons h _ ih => simp only [List.all_cons, nameTold_agree h, ih]
  have h3 : xs.all (nameTold T u) = true →
      (xs.map fun x => named T fun w => w.when.at u x) = ys.map fun x => named T fun w => w.when.at u x := by
    clear h1 h2
    induction ha with
    | nil => exact fun _ => rfl
    | cons h _ ih =>
      intro hn
      simp only [List.all_cons, Bool.and_eq_true] at hn
      simp only [List.map_cons, nameTold_named h hn.1, ih hn.2]
  unfold refusedDoc
  rw [h1, h2] at *
  split
  · split
    · next hn => rw [h3 hn]
    · rfl
  · rfl

/-- Rule: "what it says is so": a step the document calls refused is refused, on one of its records, in every world with the
same told facts (the stored records, when the document was made from the masked ones and the same facts are told on both),
and the rows it names are the ones named there. -/
theorem refused_is_so {T : List (Row F V)} {u : Votes} {xs ys : List (Pt F V)} {s : Option (List Named)}
    (ha : List.Forall₂ (fun x y => ∀ w ∈ T, w.when.Agree x y) xs ys) (h : refusedDoc T u xs = some s) :
    (∃ y ∈ ys, holds T (fun w => w.when.at u y) = false) ∧
      ∀ ns, s = some ns → ns = ys.map fun y => named T fun w => w.when.at u y := by
  rw [refused_tells_nothing_new ha] at h
  unfold refusedDoc at h
  split at h
  · next hr =>
    obtain ⟨y, hy, hyr⟩ := List.any_eq_true.1 hr
    refine ⟨⟨y, hy, refusedTold_sound hyr⟩, ?_⟩
    rintro ns rfl
    split at h
    · simpa using h.symm
    · simp at h
  · cases h

/-- Rule: "a step the document calls refused is refused": the write, on the record it leaves and the stored one, whatever
records with the same told facts the document was made from. -/
theorem refused_write {T : List (Row F V)} {u : Votes} {σ : Snap F V} {i : Id} {q : Req F V} {n o : Rec F V}
    {xs : List (Pt F V)} {s : Option (List Named)} (hn : q.new = some n) (ho : q.old = some o)
    (ha : List.Forall₂ (fun x y => ∀ w ∈ T, w.when.Agree x y) xs [⟨q, σ, i, n⟩, ⟨q, σ, i, o⟩])
    (h : refusedDoc T u xs = some s) : ¬ accepts (tableRule T u q σ) i q := by
  obtain ⟨⟨y, hy, hf⟩, -⟩ := refused_is_so ha h
  intro hc
  have hc := accepts_scope.1 hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · have := hc.2 n hn; simp only [When.at] at hf; rw [hf] at this; cases this
  · have := hc.1 o ho; simp only [When.at] at hf; rw [hf] at this; cases this

/-! #### A read of records that the caller could make

An input that counts records is a told fact where the caller could count them in their own list. Whether they could is said
by the rows in force alone (`Read.told` takes no world), on what the read itself says of each record it picks. -/

section OwnReads
variable [DecidableEq F]

/-- The record with the fields of `S` alone. -/
def only (S : List F) (r : Rec F V) : Rec F V := fun f => if f ∈ S then r f else none

/-- A test in a condition on a listed record: the fields of it that it reads, whether it reads other data too, and its
answer. The caller's own facts are constants of it: one caller asks in every world. -/
structure Test (F V : Type) where
  reads : List F
  data : Bool := false
  val : Option (Snap F V) → Rec F V → Option Bool

/-- The judge's answer: `val` meets no field that the test does not read, and no data unless it reads some. -/
def Test.on (t : Test F V) (σ : Snap F V) (r : Rec F V) : Option Bool :=
  t.val (if t.data then some σ else none) (only t.reads r)

inductive Cnd (F V : Type)
  | test (t : Test F V)
  | and (a b : Cnd F V)
  | or (a b : Cnd F V)
  | not (a : Cnd F V)

def Cnd.ev (σ : Snap F V) (r : Rec F V) : Cnd F V → Option Bool
  | .test t => t.on σ r
  | .and a b => Z0laws.Cond3.kAnd (a.ev σ r) (b.ev σ r)
  | .or a b => Z0laws.Cond3.kOr (a.ev σ r) (b.ev σ r)
  | .not a => (a.ev σ r).map (!·)

def Cnd.reads : Cnd F V → List F
  | .test t => t.reads
  | .and a b | .or a b => a.reads ++ b.reads
  | .not a => a.reads

/-- The condition reads no other data. -/
def Cnd.plain : Cnd F V → Bool
  | .test t => !t.data
  | .and a b | .or a b => a.plain && b.plain
  | .not a => a.plain

/-- What the known fields say a record holds: the fields that are not known are not there. -/
def hand (known : List (F × V)) : Rec F V := fun f => (known.find? fun p => p.1 = f).map (·.2)

/-- The condition judged by the known fields alone: each other test is UNKNOWN, a test for null too. It meets no record and
no data. -/
def Cnd.blind (known : List (F × V)) : Cnd F V → Option Bool
  | .test t => if !t.data && t.reads.all (fun f => (hand known f).isSome) then t.val none (only t.reads (hand known)) else none
  | .and a b => Z0laws.Cond3.kAnd (a.blind known) (b.blind known)
  | .or a b => Z0laws.Cond3.kOr (a.blind known) (b.blind known)
  | .not a => (a.blind known).map (!·)

/-- What the rows leave open: some allow row is TRUE and every deny row FALSE (`holds`; the rows of a side are joined by
`or`). It is the scope of a list, and the mask of a field: the scope of the get's rows that give it. -/
structure Scope (F V : Type) where
  allow : Cnd F V
  deny : Cnd F V

def Scope.sees (s : Scope F V) (val : Cnd F V → Option Bool) : Bool := val s.allow == some true && val s.deny == some false

/-- What the caller's list shows: the records in its scope, and of each the fields that its mask shows; one it hides reads as
empty. (A list that tells a hidden field from an empty one tells more.) -/
def seen (list : Scope F V) (mask : F → Scope F V) (σ : Snap F V) (l : List (Rec F V)) : List (Rec F V) :=
  (l.filter fun r => list.sees (Cnd.ev σ r)).map fun r f => if (mask f).sees (Cnd.ev σ r) then r f else none

/-- A read of records: the top-level tests that a field equals a value (`known`), the top-level tests that a field is not
empty (`present`), the other tests (`rest`), and the fields it computes with (`cols`: none for a count, the field summed for a
sum, the field listed for a list of values). A path over an edge is no `Read`. -/
structure Read (F V : Type) where
  known : List (F × V)
  present : List F := []
  rest : Cnd F V
  cols : List F := []

def Read.fields (R : Read F V) : List F := R.known.map (·.1) ++ R.present ++ R.rest.reads ++ R.cols

/-- The condition of the read on a record, in three values: an equality on an empty field is UNKNOWN. -/
def Read.cond [DecidableEq V] (R : Read F V) (σ : Snap F V) (r : Rec F V) : Option Bool :=
  (R.known.map (fun p => (r p.1).map fun x => decide (x = p.2)) ++ R.present.map fun f => some (r f).isSome).foldr
    Z0laws.Cond3.kAnd (R.rest.ev σ r)

/-- What a count, a sum or a list of values is computed from: the records on which the condition is TRUE, with the fields that
the read reads. ONE record on which it is UNKNOWN makes the read not computable (`none`), whosever it is
(`Cond3.where_unknown_breaks`). `l` is the live records of the resource. -/
def Read.answer [DecidableEq V] (R : Read F V) (σ : Snap F V) (l : List (Rec F V)) : Option (List (Rec F V)) :=
  if l.any fun r => (R.cond σ r).isNone then none
  else some ((l.filter fun r => R.cond σ r == some true).map (only R.fields))

/-- Each known field is never empty where it could make the condition UNKNOWN: it is one of `full`, the fields that no record
leaves empty (a required one), or the read tests beside it that it is not empty. -/
def Read.firm (R : Read F V) (full : List F) : Bool := R.known.all fun p => decide (p.1 ∈ full ∨ p.1 ∈ R.present)

/-- The rule. By the known fields alone, the list shows the record and a get shows each field that the read reads; the read
tests no other data; and no known field may be empty. A function of the rows, the schema and the read: no record is asked. -/
def Read.told (R : Read F V) (full : List F) (list : Scope F V) (mask : F → Scope F V) : Bool :=
  R.firm full && list.sees (Cnd.blind R.known) && R.fields.all (fun f => (mask f).sees (Cnd.blind R.known)) && R.rest.plain

/-- No record leaves a field of `full` empty. -/
def Full (full : List F) (l : List (Rec F V)) : Prop := ∀ r ∈ l, ∀ f ∈ full, (r f).isSome = true

theorem only_congr {S : List F} {r r' : Rec F V} (h : ∀ f ∈ S, r f = r' f) : only S r = only S r' := by
  funext f
  by_cases hf : f ∈ S <;> simp [only, hf, h f]

theorem hand_eq {known : List (F × V)} {r : Rec F V} (hk : ∀ p ∈ known, r p.1 = some p.2) {f : F}
    (h : (hand known f).isSome = true) : r f = hand known f := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hv
  have h1 : p.1 = f := by simpa using List.find?_some hp
  rw [hv, ← h1]
  exact hk p (List.mem_of_find?_eq_some hp)

/-- What the known fields decide is the answer on every record that holds them, whatever else it holds and whatever the data. -/
theorem known_sound {known : List (F × V)} {r : Rec F V} (hk : ∀ p ∈ known, r p.1 = some p.2) (σ : Snap F V) :
    ∀ (c : Cnd F V) (b : Bool), c.blind known = some b → c.ev σ r = some b
  | .test t, b, h => by
    simp only [Cnd.blind] at h
    split at h
    · next ht =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ht
      simp only [Cnd.ev, Test.on, ht.1, Bool.false_eq_true, ite_false]
      rw [only_congr fun f hf => hand_eq hk (ht.2 f hf)]
      exact h
    · cases h
  | .not a, b, h => by
    simp only [Cnd.blind, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    simp [Cnd.ev, known_sound hk σ a c hc]
  | .and a b, c, h => by
    have ha := known_sound hk σ a; have hb := known_sound hk σ b
    simp only [Cnd.blind] at h
    simp only [Cnd.ev]
    revert h ha hb
    generalize a.blind known = m, b.blind known = n, a.ev σ r = m', b.ev σ r = n'
    revert m n m' n' c; decide
  | .or a b, c, h => by
    have ha := known_sound hk σ a; have hb := known_sound hk σ b
    simp only [Cnd.blind] at h
    simp only [Cnd.ev]
    revert h ha hb
    generalize a.blind known = m, b.blind known = n, a.ev σ r = m', b.ev σ r = n'
    revert m n m' n' c; decide

theorem sees_known {known : List (F × V)} {r : Rec F V} (hk : ∀ p ∈ known, r p.1 = some p.2) (σ : Snap F V)
    {s : Scope F V} (h : s.sees (Cnd.blind known) = true) : s.sees (Cnd.ev σ r) = true := by
  simp only [Scope.sees, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨known_sound hk σ _ _ h.1, known_sound hk σ _ _ h.2⟩

theorem plain_congr (σ σ' : Snap F V) {r r' : Rec F V} :
    ∀ c : Cnd F V, c.plain = true → (∀ f ∈ c.reads, r f = r' f) → c.ev σ r = c.ev σ' r'
  | .test t, hp, h => by
    simp only [Cnd.plain, Bool.not_eq_true'] at hp
    simp only [Cnd.ev, Test.on, hp, Bool.false_eq_true, ite_false]
    rw [only_congr (S := t.reads) h]
  | .not a, hp, h => by simp [Cnd.ev, plain_congr σ σ' a hp h]
  | .and a b, hp, h | .or a b, hp, h => by
    simp only [Cnd.plain, Bool.and_eq_true] at hp
    simp only [Cnd.reads, List.mem_append] at h
    simp [Cnd.ev, plain_congr σ σ' a hp.1 fun f hf => h f (.inl hf), plain_congr σ σ' b hp.2 fun f hf => h f (.inr hf)]

variable [DecidableEq V]

/-- The record has the values that the read knows: for a read of one's own records, it is about the caller. -/
def Read.holds (R : Read F V) (r : Rec F V) : Bool := R.known.all fun p => decide (r p.1 = some p.2)

omit [DecidableEq F] in
theorem holds_iff {R : Read F V} {r : Rec F V} : R.holds r = true ↔ ∀ p ∈ R.known, r p.1 = some p.2 := by
  simp [Read.holds]

theorem kAnd_all {ls : List (Option Bool)} {b : Option Bool} :
    (some false ∈ ls → ls.foldr Z0laws.Cond3.kAnd b = some false) ∧
      ((∀ x ∈ ls, x = some true) → ls.foldr Z0laws.Cond3.kAnd b = b) := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    have k1 : ∀ x : Option Bool, Z0laws.Cond3.kAnd x (some false) = some false := by decide
    have k2 : ∀ x : Option Bool, Z0laws.Cond3.kAnd (some false) x = some false := by decide
    have k3 : ∀ x : Option Bool, Z0laws.Cond3.kAnd (some true) x = x := by decide
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · rw [List.foldr_cons, ← h, k2]
      · rw [List.foldr_cons, ih.1 h, k1]
    · rw [List.foldr_cons, h a List.mem_cons_self, k3, ih.2 fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- On a record without the known values the condition is FALSE, and never UNKNOWN. -/
theorem cond_off {R : Read F V} {full : List F} (hf : R.firm full = true) {σ : Snap F V} {r : Rec F V}
    (hr : ∀ f ∈ full, (r f).isSome = true) (h : R.holds r = false) : R.cond σ r = some false := by
  rw [← Bool.not_eq_true, holds_iff] at h
  push Not at h
  obtain ⟨p, hp, hne⟩ := h
  refine kAnd_all.1 (List.mem_append.2 ?_)
  rcases hv : r p.1 with _ | v
  · have := List.all_eq_true.1 hf p hp
    simp only [decide_eq_true_eq] at this
    rcases this with h | h
    · have := hr _ h; rw [hv] at this; cases this
    · exact .inr (List.mem_map.2 ⟨p.1, h, by simp [hv]⟩)
  · refine .inl (List.mem_map.2 ⟨p, hp, ?_⟩)
    have : v ≠ p.2 := fun e => hne (by rw [hv, e])
    simp [hv, this]

theorem cond_congr {R : Read F V} (hp : R.rest.plain = true) (σ σ' : Snap F V) {r r' : Rec F V}
    (h : ∀ f ∈ R.fields, r f = r' f) : R.cond σ r = R.cond σ' r' := by
  simp only [Read.fields, List.mem_append, List.mem_map] at h
  have h1 : R.known.map (fun p => (r p.1).map fun x => decide (x = p.2)) =
      R.known.map (fun p => (r' p.1).map fun x => decide (x = p.2)) :=
    List.map_congr_left fun p hp => by rw [h p.1 (.inl (.inl (.inl ⟨p, hp, rfl⟩)))]
  have h2 : (R.present.map fun f => some (r f).isSome) = R.present.map fun f => some (r' f).isSome :=
    List.map_congr_left fun f hf => by rw [h f (.inl (.inl (.inr hf)))]
  simp only [Read.cond, h1, h2, plain_congr σ σ' R.rest hp fun f hf => h f (.inl (.inr hf))]

/-- The records that hold the known values, with the fields that the read reads: all that its answer depends on. -/
def Read.own (R : Read F V) (l : List (Rec F V)) : List (Rec F V) := (l.filter R.holds).map (only R.fields)

theorem answer_own {R : Read F V} {full : List F} (hf : R.firm full = true) (hp : R.rest.plain = true) (σ σ' : Snap F V)
    {l : List (Rec F V)} (hl : Full full l) : R.answer σ l = R.answer σ' (R.own l) := by
  have key : ∀ r, R.cond σ r = R.cond σ' (only R.fields r) := fun r =>
    cond_congr hp σ σ' fun f hf => by simp [only, hf]
  have idem : ∀ r : Rec F V, only R.fields (only R.fields r) = only R.fields r := fun r =>
    only_congr fun f hf => by simp [only, hf]
  have h1 : (l.any fun r => (R.cond σ r).isNone) = (R.own l).any fun r => (R.cond σ' r).isNone := by
    refine Bool.eq_iff_iff.2 ?_
    simp only [Read.own, List.any_eq_true, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨r, hr, hn⟩
      refine ⟨_, ⟨r, ⟨hr, ?_⟩, rfl⟩, by rw [← key]; exact hn⟩
      by_contra hh
      rw [cond_off hf (hl r hr) (by simpa using hh)] at hn; cases hn
    · rintro ⟨_, ⟨r, ⟨hr, -⟩, rfl⟩, hn⟩
      exact ⟨r, hr, by rw [key]; exact hn⟩
  have h2 : (l.filter fun r => R.cond σ r == some true).map (only R.fields) =
      ((R.own l).filter fun r => R.cond σ' r == some true).map (only R.fields) := by
    simp only [Read.own, List.filter_map, List.map_map, List.filter_filter]
    have h3 : (l.filter fun r => R.cond σ r == some true) =
        l.filter fun r => ((fun r => R.cond σ' r == some true) ∘ only R.fields) r && R.holds r := by
      refine List.filter_congr fun r hr => ?_
      simp only [Function.comp, ← key]
      cases hh : R.holds r
      · rw [cond_off hf (hl r hr) hh]; rfl
      · simp
    rw [h3]
    exact List.map_congr_left fun r _ => (idem r).symm
  unfold Read.answer
  rw [h1, h2]

/-- What a read with a known value can tell at all: the records that hold it, and nothing of another record, whatever the lists
and the masks are. For a count whose only test is that a field, never empty, is the caller's id: how many records are about
them. An application that calls such a count told decides that they may know that number, of the records that their list
hides too (`bare_own_count_tells`); of a field that may be empty it would tell more (`empty_known_field_tells`). -/
theorem own_read_of_own_records {R : Read F V} {full : List F} (hf : R.firm full = true) (hp : R.rest.plain = true)
    {σ σ' : Snap F V} {l l' : List (Rec F V)} (hl : Full full l) (hl' : Full full l')
    (h : l.filter R.holds = l'.filter R.holds) : R.answer σ l = R.answer σ' l' := by
  rw [answer_own hf hp σ σ hl, answer_own hf hp σ' σ hl', Read.own, Read.own, h]

/-- Each record that holds the known values is in the caller's list, with each field that the read reads. -/
def Shows (R : Read F V) (list : Scope F V) (mask : F → Scope F V) (σ : Snap F V) (l : List (Rec F V)) : Prop :=
  ∀ r ∈ l, R.holds r = true → list.sees (Cnd.ev σ r) = true ∧ ∀ f ∈ R.fields, (mask f).sees (Cnd.ev σ r) = true

theorem own_seen {R : Read F V} {list : Scope F V} {mask : F → Scope F V} {σ : Snap F V} :
    ∀ {l : List (Rec F V)}, Shows R list mask σ l → R.own (seen list mask σ l) = R.own l
  | [], _ => rfl
  | r :: l, h => by
    have ih := own_seen (l := l) fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have hr := h r List.mem_cons_self
    simp only [Read.own, seen] at ih ⊢
    by_cases hs : list.sees (Cnd.ev σ r) = true
    · have hh : R.holds (fun f => if (mask f).sees (Cnd.ev σ r) then r f else none) = R.holds r := by
        refine Bool.eq_iff_iff.2 ⟨fun hh => ?_, fun hh => ?_⟩
        · rw [holds_iff] at hh ⊢
          intro p hp
          have := hh p hp
          split at this
          · exact this
          · cases this
        · have hm := (hr hh).2
          rw [holds_iff] at hh ⊢
          intro p hp
          rw [hm p.1 (by simp only [Read.fields, List.mem_append, List.mem_map]; exact .inl (.inl (.inl ⟨p, hp, rfl⟩)))]
          exact hh p hp
      simp only [List.filter_cons, hs, ite_true, List.map_cons, hh]
      split
      · next hy =>
        have ho : only R.fields (fun f => if (mask f).sees (Cnd.ev σ r) then r f else none) = only R.fields r :=
          only_congr fun f hf => by simp [(hr hy).2 f hf]
        simp only [List.map_cons, ih, ho]
      · exact ih
    · have hn : R.holds r = false := by
        rw [← Bool.not_eq_true]; exact fun hh => hs (hr hh).1
      simp only [List.filter_cons, hs, hn, Bool.false_eq_true, ite_false]
      exact ih

/-- Where the caller's list shows all that a read reads, two worlds whose lists look the same give it one answer. That it does
is here a fact of each world: a rule that asks it of the records gives a right answer and tells by its silence
(`told_by_data_tells`, `whole_by_a_fact_tells`). -/
theorem shown_read_same {R : Read F V} {full : List F} {list : Scope F V} {mask : F → Scope F V} (hf : R.firm full = true)
    (hp : R.rest.plain = true) {σ σ' : Snap F V} {l l' : List (Rec F V)} (hl : Full full l) (hl' : Full full l')
    (hs : Shows R list mask σ l) (hs' : Shows R list mask σ' l') (hv : seen list mask σ l = seen list mask σ' l') :
    R.answer σ l = R.answer σ' l' := by
  rw [answer_own hf hp σ σ hl, answer_own hf hp σ' σ hl', ← own_seen hs, ← own_seen hs', hv]

/-- Rule: "a read is told when the caller could make it themselves, and so it tells nothing new": two worlds, whatever else
differs in them, whose lists look the same to the caller give a told read the same answer, "not computable" included. The rows
in force (`list`, `mask`) and the schema (`full`) are the same in both, so whether it is told is too. -/
theorem told_read_same {R : Read F V} {full : List F} {list : Scope F V} {mask : F → Scope F V}
    (h : R.told full list mask = true) {σ σ' : Snap F V} {l l' : List (Rec F V)} (hl : Full full l) (hl' : Full full l')
    (hv : seen list mask σ l = seen list mask σ' l') : R.answer σ l = R.answer σ' l' := by
  simp only [Read.told, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hf, hs⟩, hm⟩, hp⟩ := h
  have shows_ : ∀ (τ : Snap F V) (m : List (Rec F V)), Shows R list mask τ m := fun τ _ _ _ hh =>
    ⟨sees_known (holds_iff.1 hh) τ hs, fun f hf => sees_known (holds_iff.1 hh) τ (hm f hf)⟩
  exact shown_read_same hf hp hl hl' (shows_ σ l) (shows_ σ' l') hv

/-- The flag of a fact, earned: a test `f` of what a read computes, marked told (`t`) only by the rule, is a told fact that
agrees at any two points whose lists look the same to the caller: what `word_tells_nothing_new` and
`refused_tells_nothing_new` ask of it. `rows` is the live records of the resource read. The values that the read compares
with (`R`) and those that its answer is compared with (`f`) may be of the request and of the record asked about: they are told
by a rule of their own, so they are the same at both points (`hR`, `hf`). `list` and `mask` are parameters: the rows in force
are the same at both. -/
theorem told_read_agrees (rows : Snap F V → List (Rec F V)) (R : Req F V → Rec F V → Read F V) {full : List F}
    {list : Scope F V} {mask : F → Scope F V} (f : Req F V → Rec F V → Option (List (Rec F V)) → Option Bool) {t : Bool}
    {x y : Pt F V} (ht : t = true → (R x.q x.r).told full list mask = true) (hR : R x.q x.r = R y.q y.r)
    (hf : f x.q x.r = f y.q y.r) (hl : Full full (rows x.σ)) (hl' : Full full (rows y.σ))
    (hv : seen list mask x.σ (rows x.σ) = seen list mask y.σ (rows y.σ)) :
    (When.fact (fun q σ _ r => f q r ((R q r).answer σ (rows σ))) t).Agree x y :=
  fun h => by simp only [← hR, told_read_same (ht h) hl hl' hv, hf]

/-- Rule: "a count that tests who wrote a record against a list of people is told where both reads are". `P` reads the list (the
members of a group), `R p` the records, its tests made of what `P` gave, `none` too. Two worlds whose lists of BOTH look the
same to the caller give one answer. Whether `R p` is told is asked of the rows, and is one answer for every `p`
(`told_of_the_fields`); that `P` is told is asked beside it (`untold_people_tell`). -/
theorem told_through_a_told_list {P : Read F V} {R : Option (List (Rec F V)) → Read F V} {full full' : List F}
    {list list' : Scope F V} {mask mask' : F → Scope F V} (hP : P.told full list mask = true)
    (hR : ∀ p, (R p).told full' list' mask' = true) {σ σ' : Snap F V} {m m' l l' : List (Rec F V)} (hm : Full full m)
    (hm' : Full full m') (hl : Full full' l) (hl' : Full full' l') (hvm : seen list mask σ m = seen list mask σ' m')
    (hvl : seen list' mask' σ l = seen list' mask' σ' l') :
    (R (P.answer σ m)).answer σ l = (R (P.answer σ' m')).answer σ' l' := by
  rw [told_read_same hP hm hm' hvm]
  exact told_read_same (hR _) hl hl' hvl

omit [DecidableEq V] in
/-- Whether a read is told does not hang on the values that a test of it compares with: only on the fields it reads. -/
theorem told_of_the_fields (known : List (F × V)) (present cols reads : List F)
    (val val' : Option (Snap F V) → Rec F V → Option Bool) (full : List F) (list : Scope F V) (mask : F → Scope F V) :
    Read.told ⟨known, present, .test ⟨reads, false, val⟩, cols⟩ full list mask =
      Read.told ⟨known, present, .test ⟨reads, false, val'⟩, cols⟩ full list mask := rfl

end OwnReads

end Waits

/-! ### Witnesses and controls: status (0), hold (8, hidden from the reader), author (6) -/

def yes : When ℕ ℕ := .fact fun _ _ _ _ => some true
/-- The author of the record is the actor; NULL when the record has none. -/
def author : When ℕ ℕ := .fact fun q _ _ r => (r 6).map fun x => x == q.actor
def held : When ℕ ℕ := .fact (fun _ _ _ r => (r 8).map fun x => x == 1) false
/-- An approving vote that is not by an author. -/
def good (x : Vote) : Option Bool := some (x.approve && !x.author)
def rejected (x : Vote) : Option Bool := some !x.approve
/-- "No request is cited, or it has less than one vote that meets `c`". -/
def lacks (c : Vote → Option Bool) : When ℕ ℕ := .or (.vote .uncited) (.vote (.fewer c 1))
def lacksVotes : When ℕ ℕ := lacks good
/-- A request that cites nothing; the run core asks about when actor 2 asks and ten people have an account. -/
def uncited : Votes := none
def voted : Votes := approvedBy (List.range 10) [2]
def everyone : Row ℕ ℕ := ⟨true, yes⟩
def needsApproval : Row ℕ ℕ := ⟨false, lacksVotes⟩
def σ0 : Snap ℕ ℕ := fun _ => none
/-- A record written by actor 1, not held. -/
def rw1 : Rec ℕ ℕ := fun g => if g = 6 then some 1 else if g = 8 then some 0 else none
def rHeld : Rec ℕ ℕ := Function.update rw1 8 (some 1)
def rNoHold : Rec ℕ ℕ := Function.update rw1 8 none

instance (p : Id → Rec F V → Prop) [∀ i r, Decidable (p i r)] (i : Id) (a : Actor) (r : Rec F V) :
    Decidable (accepts (.scope p) i (delReq a r)) :=
  decidable_of_iff (p i r) (by rw [accepts_scope]; simp [delReq])

instance (T : List (Row F V)) (u : Votes) (σ : Snap F V) (i : Id) (a : Actor) (r : Rec F V) :
    Decidable (accepts (tableRule T u (delReq a r) σ) i (delReq a r)) := by unfold tableRule; infer_instance

instance (T : List (Row F V)) (u : Votes) (σ : Snap F V) (i : Id) (a : Actor) (r : Rec F V) :
    Decidable (accepts (liftRule T u (delReq a r) σ) i (delReq a r)) := by unfold liftRule; infer_instance

instance (T : List (Row F V)) (u v : Votes) (σ : Snap F V) (i : Id) (a : Actor) (r : Rec F V) :
    Decidable (Waits T u v σ i (delReq a r)) := by unfold Waits; infer_instance

/-- Witness: with the approval row alone the delete waits: refused now, accepted with one vote as with many, and refused
again without a citation or with the vote of an author; the run asked about settles the rows. -/
theorem approval_row_waits :
    let T := [everyone, needsApproval]
    Waits T uncited voted σ0 1 (delReq 2 rw1) ∧ accepts (tableRule T (approvedBy [1, 3] [1, 2]) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ¬ accepts (tableRule T uncited (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ¬ accepts (tableRule T (some [⟨true, true, true, 1⟩]) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ∀ w ∈ T, w.when.Settled voted w.allow := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · trivial
  · exact (needs_votes_settled good 1 _).2 (by decide)

/-- Witness (four eyes): a second deny row refuses the author whatever the votes, so the author gets no word; another
person gets it. -/
theorem author_gets_no_word :
    let T := [everyone, needsApproval, ⟨false, author⟩]
    ¬ Waits T uncited voted σ0 1 (delReq 1 rw1) ∧ Waits T uncited voted σ0 1 (delReq 2 rw1) := by decide

/-- Control (the row lifted whole): one row, "refused without votes, or to the author". Taken out of the table it leaves
the author a request that passes, so the author would be told to ask for an approval that no votes make good. The question
asked of one run keeps the author's half: no word. -/
theorem whole_row_lift_lies :
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, .or lacksVotes author⟩]
    accepts (tableRule (without T) uncited (delReq 1 rw1) σ0) 1 (delReq 1 rw1) ∧
      (∀ u', ¬ accepts (tableRule T u' (delReq 1 rw1) σ0) 1 (delReq 1 rw1)) ∧
      ¬ Waits T uncited voted σ0 1 (delReq 1 rw1) ∧ Waits T uncited voted σ0 1 (delReq 2 rw1) := by
  refine ⟨by decide, fun u' h => ?_, by decide, by decide⟩
  have := (accepts_scope.1 h).1 rw1 rfl
  rw [holds_spec] at this
  have := this.2 ⟨false, .or lacksVotes author⟩ (by simp) rfl
  have ht : author.ev u' (delReq 1 rw1) σ0 1 rw1 = some true := rfl
  rw [When.ev, ht] at this
  revert this
  generalize lacksVotes.ev u' (delReq 1 rw1) σ0 1 rw1 = x
  revert x; decide

/-- The same for a half that cannot be judged: the whole row taken out passes, the row with its votes stays unknown and
refuses, and there is no word. -/
theorem whole_row_lift_hides_unknown :
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, .or lacksVotes held⟩]
    accepts (tableRule (without T) uncited (delReq 2 rNoHold) σ0) 1 (delReq 2 rNoHold) ∧
      ¬ accepts (tableRule T voted (delReq 2 rNoHold) σ0) 1 (delReq 2 rNoHold) ∧
      ¬ Waits T uncited voted σ0 1 (delReq 2 rNoHold) := by decide

/-- Control (each test answered by itself, `liftRule`): two tables on which that question passes and EVERY run is refused,
so its word would be false. "Refused with no request cited" beside "refused with one cited"; and an allow row that is true
only while nothing is cited. The question asked of one run gives no word. -/
theorem each_test_by_itself_lies :
    let T1 : List (Row ℕ ℕ) := [everyone, ⟨false, .vote .uncited⟩, ⟨false, .not (.vote .uncited)⟩]
    let T2 : List (Row ℕ ℕ) := [⟨true, .vote .uncited⟩, needsApproval]
    ∀ T ∈ [T1, T2], accepts (liftRule T uncited (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      (∀ u', ¬ accepts (tableRule T u' (delReq 2 rw1) σ0) 1 (delReq 2 rw1)) ∧
      ¬ Waits T uncited voted σ0 1 (delReq 2 rw1) := by
  intro T1 T2 T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · refine ⟨by decide, fun u' h => ?_, by decide⟩
    have := (accepts_scope.1 h).1 rw1 rfl
    rw [holds_spec] at this
    have h1 := this.2 ⟨false, .vote .uncited⟩ (by simp [T1]) rfl
    have h2 := this.2 ⟨false, .not (.vote .uncited)⟩ (by simp [T1]) rfl
    simp only [When.ev, VTest.val, Option.map_some, Option.some.injEq] at h1 h2
    simp [h1] at h2
  · refine ⟨by decide, fun u' h => ?_, by decide⟩
    have := (accepts_scope.1 h).1 rw1 rfl
    rw [holds_spec] at this
    obtain ⟨⟨w, hw, hwa, hv⟩, hd⟩ := this
    have hd := hd needsApproval (by simp [T2]) rfl
    simp only [T2, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · cases u' with
      | none => exact absurd hd (by decide)
      | some l => simp [When.ev, VTest.val] at hv
    · cases hwa

/-- Witness (votes and a veto): "less than two good votes" and "a vote that rejects", two deny rows: it waits, and one
rejecting vote beside the good ones refuses. A vote test under a `not` needs no care of its own. -/
theorem veto_row_waits :
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, .or (.vote .uncited) (.vote (.fewer good 2))⟩,
      ⟨false, .not (.vote (.fewer rejected 1))⟩]
    Waits T uncited voted σ0 1 (delReq 2 rw1) ∧ accepts (tableRule T (approvedBy [3, 4] [2]) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ¬ accepts (tableRule T (some [⟨true, false, true, 1⟩, ⟨true, false, true, 2⟩, ⟨false, false, true, 3⟩]) (delReq 2 rw1) σ0) 1
        (delReq 2 rw1) := by decide

/-- Three-valued: "held, and no votes" on a record whose hold is NULL cannot be judged now, and is FALSE with votes, for
any hold: it waits. The same hold in a row of its own stays unknown: no word. -/
theorem unknown_now_waits :
    Waits [everyone, ⟨false, .and held lacksVotes⟩] uncited voted σ0 1 (delReq 2 rNoHold) ∧
      ¬ Waits [everyone, needsApproval, ⟨false, held⟩] uncited voted σ0 1 (delReq 2 rNoHold) := by decide

/-- Control (the second question in the probe itself): a document drawn from it offers a delete that is refused, which
breaks `absent_exact_delete`; the word is a member of its own. -/
theorem approved_probe_offers_refused :
    let T := [everyone, needsApproval]
    Offered (tableRule T voted) 2 σ0 1 rw1 .delete ∧
      ¬ accepts (tableRule T uncited (delReq 2 rw1) σ0) 1 (delReq 2 rw1) := by
  refine ⟨fun h => ?_, by decide⟩
  rcases h with h | ⟨p, hp, hn⟩
  · simp [tableRule] at h
  · simp only [tableRule, Answer.scope.injEq] at hp
    subst hp
    exact hn (by decide)

/-- A table that grants BY votes, in an allow row: it waits too. -/
theorem allow_by_votes_waits :
    Waits [⟨true, .not lacksVotes⟩] uncited voted σ0 1 (delReq 2 rw1) := by decide

/-- The condition of `no_word_no_votes`: a row that refuses MORE than five votes is not settled by the run asked about, and
leaves the word out although one vote would do. The word is then missing, never false. -/
theorem unsettled_row_no_word :
    let T : List (Row ℕ ℕ) := [everyone, needsApproval, ⟨false, .not (.vote (.fewer good 6))⟩]
    ¬ Waits T uncited voted σ0 1 (delReq 2 rw1) ∧
      accepts (tableRule T (approvedBy [1, 3] [1, 2]) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) := by decide

/-- An approving vote by nobody who wrote the record: `not {created_by intersects $request.writers}`. -/
def notWriter (writers : List ℕ) (x : Vote) : Option Bool := some (x.approve && !x.author && decide (x.voter ∉ writers))

/-- Witness (the usual row: the votes of those who neither asked nor wrote): the record was written by 1, and 2 asks. Of the
others' votes that of 1 does not meet the test and those of the rest do: it waits. Where 1 is the only other person nobody's
vote would count, and there is no word. -/
theorem votes_of_non_writers_wait :
    let c := notWriter [1]
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, .fact fun q _ _ _ => wroteOne [q.actor] [1]⟩, ⟨false, lacks c⟩]
    meeting c (others (List.range 10) [2]) = 8 ∧ Waits T uncited voted σ0 1 (delReq 2 rw1) ∧
      ¬ Waits T uncited (approvedBy [1, 2] [2]) σ0 1 (delReq 2 rw1) ∧
      ¬ Waits T uncited (approvedBy (List.range 10) [1]) σ0 1 (delReq 1 rw1) := by decide

/-- "The vote of the manager", 2, who is no author. -/
def byManager (x : Vote) : Option Bool := some (x.approve && !x.author && x.voter == 2)

/-- Control (a run in which the asker votes): the row wants the manager's vote and the asker IS the manager. The run that
lets everybody approve passes, so its word would be false: a vote of the one who asks is a vote by an author, and every run
in which that is so is refused. The run of the others gives the manager no word, and gives it to anybody else. -/
theorem asker_as_voter_lies :
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, lacks byManager⟩]
    Waits T uncited (approvedBy (List.range 10) []) σ0 1 (delReq 2 rw1) ∧
      (∀ l : List Vote, (∀ x ∈ l, x.voter = 2 → x.author = true) →
        ¬ accepts (tableRule T (some l) (delReq 2 rw1) σ0) 1 (delReq 2 rw1)) ∧
      ¬ Waits T uncited voted σ0 1 (delReq 2 rw1) ∧
      Waits T uncited (approvedBy (List.range 10) [3]) σ0 1 (delReq 3 rw1) := by
  refine ⟨by decide, fun l hl h => ?_, by decide, by decide⟩
  have := (accepts_scope.1 h).1 rw1 rfl
  rw [holds_spec] at this
  have := this.2 ⟨false, lacks byManager⟩ (by simp) rfl
  have h0 : meeting byManager l = 0 := by
    unfold meeting
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    by_cases hv : x.voter = 2
    · simp [byManager, hl x hx hv]
    · simp [byManager, hv]
  have hall : l.all (fun x => (byManager x).isSome) = true := by simp [byManager]
  simp only [lacks, When.ev, VTest.val, Option.bind_some, hall, h0, ite_true, Option.isNone_some] at this
  exact absurd this (by decide)

/-- A test of another field of the vote (its reason) cannot be answered for a vote nobody has given: no word. -/
theorem other_vote_field_no_word :
    ¬ Waits [everyone, ⟨false, lacks fun x => if x.approve then none else some false⟩] uncited voted σ0 1 (delReq 2 rw1) := by
  decide

/-- "A yes by one of the group", `none` where the group is not told to who asks. -/
def byGroup (g : Option (List ℕ)) (x : Vote) : Option Bool :=
  if x.approve && !x.author then g.map fun l => decide (x.voter ∈ l) else some false

/-- The row that wants one yes of a group read from records. The group is not told, so the test of who voted is unknown on a
vote that nobody has given: no word, whoever is in the group, though the vote of a member does pass. Control (such a vote is
taken to count, as the vote of a stranger is where no list is asked): the asker is the one member. The word is given, and
no votes of others pass. -/
theorem votes_of_a_group_no_word :
    let T (c : Vote → Option Bool) : List (Row ℕ ℕ) := [everyone, ⟨false, lacks c⟩]
    ¬ Waits (T (byGroup none)) uncited voted σ0 1 (delReq 2 rw1) ∧
      accepts (tableRule (T (byGroup (some [2, 3]))) voted (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      Waits (T good) uncited voted σ0 1 (delReq 2 rw1) ∧
      ∀ l : List Vote, (∀ x ∈ l, x.voter = 2 → x.author = true) →
        ¬ accepts (tableRule (T (byGroup (some [2]))) (some l) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) := by
  refine ⟨by decide, by decide, by decide, fun l hl h => ?_⟩
  have := (accepts_scope.1 h).1 rw1 rfl
  rw [holds_spec] at this
  have := this.2 ⟨false, lacks (byGroup (some [2]))⟩ (by simp) rfl
  have h0 : meeting (byGroup (some [2])) l = 0 := by
    unfold meeting
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    by_cases hv : x.voter = 2
    · simp [byGroup, hl x hx hv]
    · simp [byGroup, hv]
  have hall : l.all (fun x => (byGroup (some [2]) x).isSome) = true := by
    simp only [List.all_eq_true]; intro x _; unfold byGroup; split_ifs <;> rfl
  simp only [lacks, When.ev, VTest.val, Option.bind_some, hall, h0, ite_true, Option.isNone_some] at this
  exact absurd this (by decide)

/-! ### What the word tells -/

def at2 (r : Rec ℕ ℕ) : Pt ℕ ℕ := ⟨delReq 2 r, σ0, 1, r⟩
/-- No row is known to be never unknown; every row is. -/
def noneSure (_ : Row ℕ ℕ) : Bool := false
def allSure (_ : Row ℕ ℕ) : Bool := true
/-- Nobody holds the record; the hold is not told, and allows. -/
def freeOnly : Row ℕ ℕ := ⟨true, .not held⟩

/-- Controls: four tables on which `Waits` alone says one thing of a free record and another of a held one (or of one whose
hold is NULL), while the 403 names the same row for both and the told facts are the same. The untold row stands AFTER the one
named; it is an ALLOW row, wherever it stands, here before; it is a deny row BEFORE the one named and may be unknown; it is
the row named itself, whose other half is untold. `word` gives none of them a word. -/
theorem word_tells_hidden_hold :
    let after := [everyone, needsApproval, ⟨false, held⟩]
    let allowed := [freeOnly, needsApproval]
    let before := [everyone, ⟨false, held⟩, needsApproval]
    let itself := [everyone, ⟨false, .or lacksVotes held⟩]
    let tells2 (T : List (Row ℕ ℕ)) (r r' : Rec ℕ ℕ) : Prop :=
      named T (fun w => w.when.at uncited (at2 r)) = named T (fun w => w.when.at uncited (at2 r')) ∧
        Waits T uncited voted σ0 1 (delReq 2 r) ∧ ¬ Waits T uncited voted σ0 1 (delReq 2 r') ∧
        word T noneSure uncited voted (at2 r) = false ∧ word T noneSure uncited voted (at2 r') = false
    (∀ g ≠ 8, rw1 g = rHeld g ∧ rw1 g = rNoHold g) ∧ tells2 after rw1 rHeld ∧ tells2 allowed rw1 rHeld ∧
      tells2 before rw1 rNoHold ∧ tells2 itself rw1 rHeld := by
  refine ⟨fun g hg => by simp [rHeld, rNoHold, Function.update, hg], ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Witness: an untold deny row BEFORE the one named that is never unknown costs nothing: the 403 has said it is FALSE. An
untold row that the told facts settle costs nothing either, wherever it stands: a row on the action or the kind of caller
(here one for actor 9 alone), and the row named itself, which its votes make FALSE. -/
theorem told_rows_keep_the_word :
    let sureHeld : Row ℕ ℕ := ⟨false, .fact (fun _ _ _ r => some (r 8 == some 1)) false⟩
    let only9 : When ℕ ℕ := .fact fun q _ _ _ => some (q.actor == 9)
    word [everyone, sureHeld, needsApproval] allSure uncited voted (at2 rw1) = true ∧
      (∀ w ∈ [everyone, sureHeld, needsApproval], ∀ z, w.when.at uncited z ≠ none) ∧
      word [everyone, needsApproval, ⟨false, .and only9 held⟩, ⟨true, .and only9 held⟩] noneSure uncited voted (at2 rw1) = true ∧
      word [everyone, ⟨false, .and held lacksVotes⟩] noneSure uncited voted (at2 rHeld) = true := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro w hw z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact Option.some_ne_none _
  · exact Option.some_ne_none _
  · have h : needsApproval.when.at uncited z = some true := rfl
    rw [h]; exact Option.some_ne_none _

/-- Witness (the shape of a real table, a bill that a manager who wrote nothing approves): an allow row on the caller's own
membership and on the vendor; four eyes on the writers against the caller's own ids; the lines against the amount; over the
limit without a vote by one who neither asked nor wrote; two rows for flows; a later row on the order. With all of them told,
or settled by the caller's kind, the word is given; with the vendor or the order untold it is not. -/
theorem bill_gives_the_word :
    let bill (vendor order : Bool) : List (Row ℕ ℕ) :=
      [⟨true, .and (.fact fun q _ _ _ => some (q.actor == 2)) (.fact (fun _ _ _ _ => some true) vendor)⟩,
        ⟨false, .fact fun q _ _ _ => wroteOne [q.actor] [1]⟩, ⟨false, .fact fun _ _ _ _ => some false⟩,
        ⟨false, .and (.fact fun _ _ _ _ => some true) (lacks (notWriter [1]))⟩,
        ⟨true, .and (.fact fun q _ _ _ => some (q.actor == 9)) held⟩, ⟨false, .fact (fun _ _ _ _ => some false) order⟩]
    word (bill true true) noneSure uncited voted (at2 rw1) = true ∧
      word (bill false true) noneSure uncited voted (at2 rw1) = false ∧
      word (bill true false) noneSure uncited voted (at2 rw1) = false := by decide

/-- Control: a test of the writers against another's id names a person: two records written by others than the caller. -/
theorem other_writers_test_names_a_person :
    wroteOne [2] [1] = wroteOne [2] [3] ∧ wroteOne [1] [1] ≠ wroteOne [1] [3] := by decide

/-! ### What the document says of a refused step -/

/-- The refuted variant: the word is the probe's own refusal, left out where a row could not be judged; the row where it is told. -/
def docAsJudged (T : List (Row F V)) (u : Votes) (x : Pt F V) : Option (Option Named) :=
  match named T fun w => w.when.at u x with
  | .pass | .row _ true => none
  | n => some (if nameTold T u x then some n else none)

/-- A record as its reader sees it: no hold. -/
def masked (r : Rec ℕ ℕ) : Rec ℕ ℕ := Function.update r 8 none
/-- The same request on the same record in a world where the record 5, which the caller may not list, is there. -/
def with5 (x : Pt ℕ ℕ) : Pt ℕ ℕ := { x with σ := fun i => if i = 5 then some (fun _ => none) else none }
/-- "None of those records is there": an input that counts what the caller may not list. -/
def none5 : When ℕ ℕ := .fact (fun _ σ _ _ => some (σ 5).isNone) false
def no : When ℕ ℕ := .fact fun _ _ _ _ => some false
/-- A deny row that is told and TRUE. -/
def never : Row ℕ ℕ := ⟨false, yes⟩

/-- Control: the word as the probe's own refusal has it tells what is hidden. (1) "None of those records is there, or it is
held", on a held record that the document is made from masked: the 403 on the stored record names the same row in both
worlds, no document has the control, and the word is there in one alone: it says whether the hidden records are there, which
not even the 403 says. (2) A hold that is NULL or TRUE, on the stored record: refused both times, the word there in one. In
each pair the told facts are the same, and `refusedDoc` says the same. -/
theorem refusal_as_judged_tells :
    let T := [everyone, ⟨false, .or none5 held⟩]
    let H := [everyone, ⟨false, held⟩]
    let s := at2 rHeld
    let m := at2 (masked rHeld)
    ((∀ w ∈ T, w.when.Agree m (with5 m)) ∧ (∀ w ∈ T, w.when.Agree m s) ∧
      named T (fun w => w.when.at uncited s) = .row 1 false ∧ named T (fun w => w.when.at uncited (with5 s)) = .row 1 false ∧
      holds T (fun w => w.when.at uncited m) = false ∧ holds T (fun w => w.when.at uncited (with5 m)) = false ∧
      docAsJudged T uncited m = some none ∧ docAsJudged T uncited (with5 m) = none ∧
      refusedDoc T uncited [m] = none ∧ refusedDoc T uncited [with5 m] = none) ∧
    (∀ w ∈ H, w.when.Agree s m) ∧ holds H (fun w => w.when.at uncited s) = false ∧
      holds H (fun w => w.when.at uncited m) = false ∧ docAsJudged H uncited s = some none ∧ docAsJudged H uncited m = none ∧
      refusedDoc H uncited [s] = none ∧ refusedDoc H uncited [m] = none := by
  refine ⟨⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, by decide,
    by decide, by decide, by decide, by decide, by decide⟩ <;>
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [everyone, yes, none5, held, When.Agree]

/-- Controls: what `nameTold` asks, one by one. Two records that differ in the hidden hold alone, refused both times by told
facts, and the 403 names another row for each. A hidden deny row BEFORE a told one: the row named on the free record is told
itself, and the one before it is what says that it is this one; on the held record nothing stands before the row named, and
it is hidden itself. With no deny row TRUE by told facts and every allow row FALSE, a hidden deny row decides between itself
and the default. The document has the word each time, and no row. -/
theorem row_guards_needed :
    let before := [everyone, ⟨false, held⟩, never]
    let last := [⟨true, no⟩, ⟨false, held⟩]
    (∀ g ≠ 8, rw1 g = rHeld g) ∧
      named before (fun w => w.when.at uncited (at2 rw1)) = .row 2 false ∧ never.when.told uncited (at2 rw1) = true ∧
      named before (fun w => w.when.at uncited (at2 rHeld)) = .row 1 false ∧ everyone.when.told uncited (at2 rHeld) = true ∧
      refusedDoc before uncited [at2 rw1] = some none ∧ refusedDoc before uncited [at2 rHeld] = some none ∧
      named last (fun w => w.when.at uncited (at2 rw1)) = .default ∧
      named last (fun w => w.when.at uncited (at2 rHeld)) = .row 1 false ∧
      refusedDoc last uncited [at2 rw1] = some none ∧ refusedDoc last uncited [at2 rHeld] = some none :=
  ⟨fun g hg => by simp [rHeld, Function.update, hg], by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Control: a row that could not be judged refuses on the masked record, and the stored one is let through: a deny row on
the hold, and the only allow row. A word for each step that has no control would be false there. -/
theorem unjudged_step_lies :
    let deny := [everyone, ⟨false, held⟩]
    let allow := [freeOnly]
    let lies (T : List (Row ℕ ℕ)) : Prop := holds T (fun w => w.when.at uncited (at2 (masked rw1))) = false ∧
      holds T (fun w => w.when.at uncited (at2 rw1)) = true ∧ refusedDoc T uncited [at2 (masked rw1)] = none
    lies deny ∧ lies allow := by decide

/-- "The request brings no reason" (field 2, an input of the action), told or not. -/
def noReason (t : Bool) : Row ℕ ℕ := ⟨false, .fact (fun _ _ _ r => some (r 2).isNone) t⟩

/-- Control: an input of the action, which the probe leaves out, is no told fact: as one it makes the document say that the
missing reason refuses the step, by its row, to whoever is let through with a reason. -/
theorem input_told_lies :
    let real := at2 (Function.update rw1 2 (some 1))
    refusedDoc [everyone, noReason true] uncited [at2 rw1] = some (some [.row 1 false]) ∧
      holds [everyone, noReason true] (fun w => w.when.at uncited real) = true ∧
      refusedDoc [everyone, noReason false] uncited [at2 rw1] = none := by decide

/-- "Nobody owns it" (field 6), told or not. -/
def noOwner (t : Bool) : Row ℕ ℕ := ⟨false, .fact (fun _ _ _ r => some (r 6).isNone) t⟩

/-- Control: what is told, asked of the masked record: the owner is shown while field 8 is empty, both are set and hidden,
and the masked record has neither. By its own mask the owner is told, and empty: the document says that the missing owner
refuses, and the stored record passes. By the mask of the stored record it is not told, and the document is silent. -/
theorem told_by_the_masked_record_lies :
    let stored : Rec ℕ ℕ := fun g => if g = 6 ∨ g = 8 then some 1 else none
    let seen : Rec ℕ ℕ := fun _ => none
    let T (by_ : Rec ℕ ℕ) := [everyone, noOwner (by_ 8).isNone]
    refusedDoc (T seen) uncited [at2 seen] = some (some [.row 1 false]) ∧
      holds (T stored) (fun w => w.when.at uncited (at2 stored)) = true ∧
      refusedDoc (T stored) uncited [at2 seen] = none := by decide

/-- "The status is `s`", told. -/
def statusIs (s : ℕ) : When ℕ ℕ := .fact fun _ _ _ r => some (r 0 == some s)
def inStatus (s : ℕ) (r : Rec ℕ ℕ) : Rec ℕ ℕ := Function.update r 0 (some s)

/-- Witness: a step back from 1 to 0 that a row on the stored status refuses: the record the write leaves passes, the stored
one does not, and the document says so and names the row. A word asked of BOTH records would be missing. -/
theorem step_back_is_refused :
    let T := [everyone, ⟨false, statusIs 1⟩]
    let new := at2 (inStatus 0 rw1)
    let old := at2 (inStatus 1 rw1)
    refusedDoc T uncited [new, old] = some (some [.pass, .row 1 false]) ∧ refusedTold T uncited new = false := by decide

/-- Control: a row told on ONE of the two records is not enough to name it: the hold refuses the record the write leaves, or
does not, and the 403, which asks it first, names one row or the other. The stored record's row is told both times. So it is
with an ALLOW row on the hold and no deny row TRUE on the record the write leaves: the 403 names the default or row 1. -/
theorem any_record_named_tells :
    let T := [everyone, ⟨false, .and held (statusIs 0)⟩, ⟨false, statusIs 1⟩]
    let new (r : Rec ℕ ℕ) := at2 (inStatus 0 r)
    let old (r : Rec ℕ ℕ) := at2 (inStatus 1 r)
    let A := [freeOnly, ⟨false, statusIs 1⟩]
    named T (fun w => w.when.at uncited (new rHeld)) = .row 1 false ∧ named T (fun w => w.when.at uncited (new rw1)) = .pass ∧
      nameTold T uncited (old rHeld) = true ∧ nameTold T uncited (old rw1) = true ∧
      refusedDoc T uncited [new rHeld, old rHeld] = some none ∧ refusedDoc T uncited [new rw1, old rw1] = some none ∧
      named A (fun w => w.when.at uncited (new rHeld)) = .default ∧ named A (fun w => w.when.at uncited (new rw1)) = .pass ∧
      named A (fun w => w.when.at uncited (old rHeld)) = .row 1 false ∧ nameTold A uncited (old rw1) = true ∧
      refusedDoc A uncited [new rHeld, old rHeld] = some none ∧ refusedDoc A uncited [new rw1, old rw1] = some none := by
  decide

/-- Witnesses: the row is named where it is told: four eyes on the caller's own record, with a hidden row after it and a
hidden allow row; a hidden row that the told facts settle, before it; and the default, where the only allow row is for
actor 9. -/
theorem told_rows_are_named :
    let only9 : When ℕ ℕ := .fact fun q _ _ _ => some (q.actor == 9)
    let own : Row ℕ ℕ := ⟨false, .fact fun q _ _ _ => wroteOne [q.actor] [2]⟩
    refusedDoc [freeOnly, own, ⟨false, held⟩] uncited [at2 (masked rw1)] = some (some [.row 1 false]) ∧
      refusedDoc [everyone, ⟨false, .and only9 held⟩, never] uncited [at2 (masked rw1)] = some (some [.row 2 false]) ∧
      refusedDoc [⟨true, only9⟩, ⟨false, .and only9 held⟩] uncited [at2 (masked rw1)] = some (some [.default]) := by decide

/-- Witness: the hypotheses of the two laws are met by a masked and a stored record, held or not, and the word is given with
no row. -/
theorem refused_with_no_row_named :
    let T := [everyone, ⟨false, held⟩, never]
    (∀ r ∈ [rw1, rHeld, rNoHold], List.Forall₂ (fun x y => ∀ w ∈ T, w.when.Agree x y) [at2 (masked r)] [at2 r]) ∧
      refusedDoc T uncited [at2 (masked rw1)] = some none := by
  refine ⟨fun r _ => .cons (fun w hw => ?_) .nil, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> simp [everyone, never, yes, held, When.Agree]

/-! ### A read of one's own records: memberships with the member (0), the team (1), the state (3) and a review (4) -/

/-- "The field is one of these". -/
def isIn (f : ℕ) (vs : List ℕ) : Cnd ℕ ℕ := .test { reads := [f], val := fun _ r => (r f).map fun x => decide (x ∈ vs) }
def isNull (f : ℕ) : Cnd ℕ ℕ := .test { reads := [f], val := fun _ r => some (r f).isNone }
def always (b : Bool) : Cnd ℕ ℕ := .test { reads := [], val := fun _ _ => some b }
/-- "The record 5 of another resource is there". -/
def other5 : Cnd ℕ ℕ := .test { reads := [], data := true, val := fun σ _ => σ.map fun s => (s 5).isSome }
def σ5 : Snap ℕ ℕ := fun i => if i = 5 then some (fun _ => none) else none

/-- The member, the team and the state are required; the review may be empty. -/
def required : List ℕ := [0, 1, 3]
def open_ : Scope ℕ ℕ := ⟨always true, always false⟩
/-- People list their own memberships; and with a deny row. -/
def ownList : Scope ℕ ℕ := ⟨isIn 0 [2], always false⟩
def ownBut (deny : Cnd ℕ ℕ) : Scope ℕ ℕ := ⟨isIn 0 [2], deny⟩
def showAll (_ : ℕ) : Scope ℕ ℕ := open_
/-- The mask of the field `g` is `s`, and each other field is shown. -/
def maskOf (g : ℕ) (s : Scope ℕ ℕ) : ℕ → Scope ℕ ℕ := fun f => if f = g then s else open_

/-- A membership of `user` in `team`, active, with its review. -/
def member (user team : ℕ) (review : Option ℕ := none) : Rec ℕ ℕ := fun f =>
  if f = 0 then some user else if f = 1 then some team else if f = 3 then some 1 else if f = 4 then review else none
/-- A record of the team with no member: there is none where the member is required. -/
def nobodys : Rec ℕ ℕ := fun f => if f = 1 ∨ f = 3 then some 1 else none

/-- The caller's memberships in one of these teams. -/
def inTeams (vs : List ℕ) : Read ℕ ℕ := { known := [(0, 2)], rest := isIn 1 vs }
/-- What the read computes: the number of records, or `none`; and the sum of a field of them. -/
def count (R : Read ℕ ℕ) (σ : Snap ℕ ℕ) (l : List (Rec ℕ ℕ)) : Option ℕ := (R.answer σ l).map (·.length)
def total (g : ℕ) (R : Read ℕ ℕ) (σ : Snap ℕ ℕ) (l : List (Rec ℕ ℕ)) : Option ℕ :=
  (R.answer σ l).map fun m => (m.map fun r => (r g).getD 0).sum

/-- Two worlds that the schema allows, whose lists look the same to the caller, and what the read computes (`c`) is not the
same: no list of theirs gives it. -/
def Leaks (full : List ℕ) (list : Scope ℕ ℕ) (mask : ℕ → Scope ℕ ℕ) (c : Snap ℕ ℕ → List (Rec ℕ ℕ) → Option ℕ)
    (σ σ' : Snap ℕ ℕ) (l l' : List (Rec ℕ ℕ)) : Prop :=
  Full full l ∧ Full full l' ∧ seen list mask σ l = seen list mask σ' l' ∧ c σ l ≠ c σ' l'

instance (full : List ℕ) (l : List (Rec ℕ ℕ)) : Decidable (Full full l) := by unfold Full; infer_instance

theorem seen_eq {list : Scope ℕ ℕ} {mask : ℕ → Scope ℕ ℕ} {σ σ' : Snap ℕ ℕ} {l l' : List (Rec ℕ ℕ)}
    (h : (l.filter fun r => list.sees (Cnd.ev σ r)) = [] ∧ (l'.filter fun r => list.sees (Cnd.ev σ' r)) = []) :
    seen list mask σ l = seen list mask σ' l' := by simp only [seen, h.1, h.2, List.map_nil]

theorem open_sees (σ : Snap ℕ ℕ) (r : Rec ℕ ℕ) : open_.sees (Cnd.ev σ r) = true := rfl

/-- Witness: a department. People may list their own memberships and nobody's else; the bill asks for one in team 1 or 3, and
for the vote of another. The count is told, and the word is given to a member, though the directory is closed to them;
taken as untold, it takes the word away. A second member of the team, whom they may not see, changes nothing. -/
theorem department_keeps_the_word :
    let R := inTeams [1, 3]
    let none_ (rows : Snap ℕ ℕ → List (Rec ℕ ℕ)) (t : Bool) : Row ℕ ℕ :=
      ⟨false, .fact (fun _ σ _ _ => (count R σ (rows σ)).map (· == 0)) t⟩
    let bill rows t := [everyone, none_ rows t, needsApproval]
    let told := R.told required ownList showAll
    told = true ∧ word (bill (fun _ => [member 2 1]) told) noneSure uncited voted (at2 rw1) = true ∧
      word (bill (fun _ => [member 2 1, member 7 1]) told) noneSure uncited voted (at2 rw1) = true ∧
      word (bill (fun _ => [member 2 5]) told) noneSure uncited voted (at2 rw1) = false ∧
      word (bill (fun _ => [member 2 1]) false) noneSure uncited voted (at2 rw1) = false := by decide

/-- Witnesses: a literal in the read may settle a deny row (`state` is 1, and the list hides the ones that left, 2); a field
that the read computes with must be shown too; a deny row on other data settles nothing; and the caller's own id is not what
the law needs: with no known field, or with a team alone, the read is told where the rows show every such record. -/
theorem told_by_a_literal :
    let active : Read ℕ ℕ := { known := [(0, 2), (3, 1)], rest := isIn 1 [1, 3] }
    active.told required (ownBut (isIn 3 [2])) showAll = true ∧
      (inTeams [1, 3]).told required (ownBut (isIn 3 [2])) showAll = false ∧
      Read.told { active with cols := [4] } required ownList (maskOf 4 (ownBut (isIn 3 [2]))) = true ∧
      (inTeams [1, 3]).told required (ownBut (.and (isIn 0 [2]) other5)) showAll = false ∧
      Read.told { known := [], rest := isIn 1 [1] } [] open_ showAll = true ∧
      Read.told { known := [(1, 1)], rest := isIn 3 [1] } required ⟨isIn 1 [1], always false⟩ showAll = true := by decide

/-- Control: a known field that may be empty. A stranger's record with no member, in the team: the caller's list is the same,
and the read of their own memberships cannot be computed any more, with a second test or with none. With "the member is not
empty" beside it, or where the member is required, it is told, and here it counts the same. -/
theorem empty_known_field_tells :
    let bare : Read ℕ ℕ := { known := [(0, 2)], rest := always true }
    let leaks (R : Read ℕ ℕ) : Prop := Leaks [] ownList showAll (count R) σ0 σ0 [member 2 1] [member 2 1, nobodys] ∧
      R.told required ownList showAll = true ∧ R.told [] ownList showAll = false ∧
      Read.told { R with present := [0] } [] ownList showAll = true ∧
      count { R with present := [0] } σ0 [member 2 1] = some 1 ∧
      count { R with present := [0] } σ0 [member 2 1, nobodys] = some 1
    leaks (inTeams [1]) ∧ leaks bare :=
  ⟨⟨⟨by decide, by decide, rfl, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, rfl, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- The refuted variant: "is there a record of theirs that the list hides?", asked of the records. -/
def toldByData (R : Read ℕ ℕ) (list : Scope ℕ ℕ) (σ : Snap ℕ ℕ) (l : List (Rec ℕ ℕ)) : Bool :=
  l.all fun r => !R.holds r || list.sees (Cnd.ev σ r)

/-- Control: judged by data. The list hides a membership under review. A caller with none is told, one with a hidden one is
not, and their lists are both empty: that the word is missing says that there is something about them. By the rows it is
missing for both. -/
theorem told_by_data_tells :
    let list := ownBut (isIn 4 [1])
    let R := inTeams [1]
    seen list showAll σ0 [] = seen list showAll σ0 [member 2 1 (some 1)] ∧
      toldByData R list σ0 [] = true ∧ toldByData R list σ0 [member 2 1 (some 1)] = false ∧
      R.told required list showAll = false :=
  ⟨seen_eq (by decide), by decide, by decide, by decide⟩

/-- A list that shows every record by a fact of the caller: its rows read no field of the records listed, and are TRUE by the
data as it is. -/
def wholeByFact (list : Scope ℕ ℕ) (σ : Snap ℕ ℕ) : Bool :=
  list.allow.reads.isEmpty && list.deny.reads.isEmpty && list.sees (Cnd.ev σ fun _ => none)

/-- What the second way to be told tells, one that an application takes by decision and by no law of the rows: a list given by
a fact of the caller ("they are a clerk": here, that the record 5, which names them, is there), judged once, by the data.
Where the fact holds
the list shows every record, so the answer is the caller's own (`shown_read_same`: `Shows` holds, the last part). But whether it is
told is itself the fact: with no record to list, the list is empty for a clerk and for another, and the word is there for one
of them. By the rows it is missing for both. So the fact must be the caller's: each read of such a row fixes a field to their
own id, and what the word can tell is about them. The model does not know whose the record 5 is; of a record that names
somebody else, or nobody, the same two worlds would tell that it is there. -/
theorem whole_by_a_fact_tells :
    let list : Scope ℕ ℕ := ⟨other5, always false⟩
    let R : Read ℕ ℕ := { known := [], rest := isIn 1 [1] }
    seen list showAll σ0 [] = seen list showAll σ5 [] ∧ wholeByFact list σ0 = false ∧ wholeByFact list σ5 = true ∧
      R.told required list showAll = false ∧ ∀ l, Shows R list showAll σ5 l :=
  ⟨rfl, by decide, by decide, by decide, fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-- Control: a deny row of the list on another field, left out of account because the known fields do not say it: the count
has the record under review, and the list does not. -/
theorem deny_row_left_out_tells :
    let list := ownBut (isIn 4 [1])
    let R := inTeams [1]
    Leaks required list showAll (count R) σ0 σ0 [] [member 2 1 (some 1)] ∧
      R.told required { list with deny := always false } showAll = true ∧ R.told required list showAll = false :=
  ⟨⟨by decide, by decide, seen_eq (by decide), by decide⟩, by decide, by decide⟩

/-- The refuted variant: the condition judged on the record that has the known fields and nothing else, a field that is not
known taken as empty. -/
def onHand (known : List (ℕ × ℕ)) (c : Cnd ℕ ℕ) : Option Bool := c.ev σ0 (hand known)

/-- Control: a test for null on a field that is not known, answered by its absence: "it has a review" is FALSE of the record in
hand, and the list hides the one that has. -/
theorem null_test_on_absence_tells :
    let list := ownBut (.not (isNull 4))
    let R := inTeams [1]
    Leaks required list showAll (count R) σ0 σ0 [] [member 2 1 (some 1)] ∧ list.sees (onHand R.known) = true ∧
      R.told required list showAll = false :=
  ⟨⟨by decide, by decide, seen_eq (by decide), by decide⟩, by decide, by decide⟩

theorem seen_one {list : Scope ℕ ℕ} {mask : ℕ → Scope ℕ ℕ} {r r' : Rec ℕ ℕ} (h : list.sees (Cnd.ev σ0 r) = true)
    (h' : list.sees (Cnd.ev σ0 r') = true)
    (hf : ∀ f, (if (mask f).sees (Cnd.ev σ0 r) then r f else none) =
      if (mask f).sees (Cnd.ev σ0 r') then r' f else none) :
    seen list mask σ0 [r] = seen list mask σ0 [r'] := by
  simp only [seen, List.filter_cons, h, h', ite_true, List.filter_nil, List.map_cons, List.map_nil, funext hf]

/-- Controls: a field that the read reads is masked, and with the masks left out each read is told. The team, on every record,
as is a field that no answer holds (who wrote the record): one team or another, the same list. The member itself, where a team
shows all its records and hides whose they are: the count says which are the caller's. The team, shown where a get shows the
record, by rows that give a get less than a list (`state` 2 alone): the mask that a GET is given leaves such a field out, since
its record is in the get's scope, and a list's does not. The field that a sum adds up. -/
theorem masked_field_tells :
    let no_ : Scope ℕ ℕ := ⟨always false, always false⟩
    let R := inTeams [1]
    let S := { R with cols := [4] }
    let leaks (R : Read ℕ ℕ) (c : Read ℕ ℕ → Snap ℕ ℕ → List (Rec ℕ ℕ) → Option ℕ) (list : Scope ℕ ℕ) (mask : ℕ → Scope ℕ ℕ)
        (r r' : Rec ℕ ℕ) : Prop := Leaks required list mask (c R) σ0 σ0 [r] [r'] ∧
      R.told required list showAll = true ∧ R.told required list mask = false
    leaks R count ownList (maskOf 1 no_) (member 2 1) (member 2 5) ∧
      leaks R count open_ (maskOf 0 no_) (member 2 1) (member 7 1) ∧
      leaks R count ownList (maskOf 1 (ownBut (.not (isIn 3 [2])))) (member 2 1) (member 2 5) ∧
      leaks S (total 4) ownList (maskOf 4 no_) (member 2 1 (some 1)) (member 2 1 (some 2)) := by
  refine ⟨⟨⟨by decide, by decide, seen_one (by decide) (by decide) fun f => ?_, by decide⟩, by decide, by decide⟩,
    ⟨⟨by decide, by decide, seen_one (by decide) (by decide) fun f => ?_, by decide⟩, by decide, by decide⟩,
    ⟨⟨by decide, by decide, seen_one (by decide) (by decide) fun f => ?_, by decide⟩, by decide, by decide⟩,
    ⟨⟨by decide, by decide, seen_one (by decide) (by decide) fun f => ?_, by decide⟩, by decide, by decide⟩⟩
  · by_cases h : f = 1
    · subst h; decide
    · simp [maskOf, h, member, open_sees]
  · by_cases h : f = 0
    · subst h; decide
    · simp [maskOf, h, member, open_sees]
  · by_cases h : f = 1
    · subst h; decide
    · simp [maskOf, h, member, open_sees]
  · by_cases h : f = 4
    · subst h; decide
    · simp [maskOf, h, member, open_sees]

/-- Control: `known` holds values, and "the review is empty" is none, though it stands at the top of the read. The review is
shown only while it is empty, so a list with a hidden one looks the same; with the empty review taken as known, its mask is
TRUE. -/
theorem null_is_not_known :
    let mask := maskOf 4 (ownBut (.not (isNull 4)))
    let R : Read ℕ ℕ := { known := [(0, 2)], rest := isNull 4 }
    Leaks required ownList mask (count R) σ0 σ0 [member 2 1] [member 2 1 (some 1)] ∧
      (mask 4).sees (onHand R.known) = true ∧ R.told required ownList mask = false := by
  refine ⟨⟨by decide, by decide, seen_one (by decide) (by decide) fun f => ?_, by decide⟩, by decide, by decide⟩
  by_cases h : f = 4
  · subst h; decide
  · simp [maskOf, h, member, open_sees]

/-- Control: a test under an `or` is not known: "theirs, or in team 1" counts the others of the team. -/
theorem test_under_or_is_not_known :
    let either := Cnd.or (isIn 0 [2]) (isIn 1 [1])
    Leaks required ownList showAll (count { known := [], rest := either }) σ0 σ0 [] [member 7 1] ∧
      Read.told { known := [(0, 2)], rest := either } required ownList showAll = true ∧
      Read.told { known := [], rest := either } required ownList showAll = false :=
  ⟨⟨by decide, by decide, seen_eq (by decide), by decide⟩, by decide, by decide⟩

/-- Control: a test of the read that reads other data: the same list, one membership of theirs, and the count says whether the
record 5 is there, which nobody has told them. A rule that looks at the fields of the records alone calls it told, as the read
without that test is: it reads the same fields. -/
theorem other_data_in_the_read_tells :
    let R : Read ℕ ℕ := { known := [(0, 2)], rest := other5 }
    Leaks required ownList showAll (count R) σ0 σ5 [member 2 1] [member 2 1] ∧
      Read.fields { R with rest := always true } = R.fields ∧
      Read.told { R with rest := always true } required ownList showAll = true ∧ R.told required ownList showAll = false :=
  ⟨⟨by decide, by decide, rfl, by decide⟩, rfl, by decide, by decide⟩

/-- Control: the rule does NOT earn the flag of a count whose only test is the caller's id, where the list hides one of
theirs: the number has it. That is what an application decides to tell that calls such a count told, and all of it, where the
field is never empty (`own_read_of_own_records`). -/
theorem bare_own_count_tells :
    let list := ownBut (isIn 4 [1])
    let R : Read ℕ ℕ := { known := [(0, 2)], rest := always true }
    Leaks required list showAll (count R) σ0 σ0 [] [member 2 1 (some 1)] ∧ R.told required list showAll = false ∧
      R.told required ownList showAll = true ∧ count R σ0 [member 2 1] = count R σ0 [member 2 1, member 7 1] :=
  ⟨⟨by decide, by decide, seen_eq (by decide), by decide⟩, by decide, by decide, by decide⟩

/-- The people of team 1, and the records (each with its writer, 6) that one of `p` wrote. -/
def ofTeam : Read ℕ ℕ := { known := [(1, 1)], rest := always true, cols := [0] }
def writtenBy (p : Option (List (Rec ℕ ℕ))) : Read ℕ ℕ :=
  { known := [], rest := .test ⟨[6], false, fun _ r => p.bind fun l => (r 6).map fun x => decide (x ∈ l.filterMap (· 0))⟩ }

/-- Witness and control of `told_through_a_told_list`: everybody may list the records. Where they may list the team, both reads
are told. Where people see their own memberships alone, the read of the records is told still, for every team, and the read of
the team is not: 3 is in the team or is not, all that the caller (2) sees is the same, and the count says which. -/
theorem untold_people_tell :
    (∀ p, (writtenBy p).told [] open_ showAll = true) ∧ ofTeam.told required open_ showAll = true ∧
      ofTeam.told required ownList showAll = false ∧
      seen ownList showAll σ0 [member 3 1] = seen ownList showAll σ0 [member 3 5] ∧
      (let r : Rec ℕ ℕ := fun f => if f = 6 then some 3 else none
       count (writtenBy (ofTeam.answer σ0 [member 3 1])) σ0 [r] = some 1 ∧
         count (writtenBy (ofTeam.answer σ0 [member 3 5])) σ0 [r] = some 0) :=
  ⟨fun _ => rfl, by decide, by decide, seen_eq (by decide), by decide, by decide⟩

end Z0Laws.Controls

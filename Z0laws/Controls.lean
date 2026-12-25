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
  question once more, of ONE approved run (`approvedBy`): the same request, citing a request that has its votes. If that
  run passes, the document (the member `_approvable`) or the 403 says so. That what is said to wait passes for such a run
  is the definition; that every row meets the SAME run is what makes the word true (`each_test_by_itself_lies`).
  `waits_passes_lifted`: what waits passes with the approval's deny rows taken out; `no_word_no_votes`: where that run
  settles the rows, a refused request with no word is refused whatever votes a run brings; `needs_votes_settled`: the
  usual row is settled; `unanswered_no_word`: a second question that cannot be answered, on the stored record or the new
  one, gives no word; `delete_offered_waits_or_never`: the control, the word and neither are the three cases, and the
  control does not know the word. `holds_is_table`: the table judged here is `Cond3`'s. Witnesses `approval_row_waits`,
  `author_gets_no_word`, `veto_row_waits`, `allow_by_votes_waits`, `unknown_now_waits`. Controls: `whole_row_lift_lies`,
  `whole_row_lift_hides_unknown` (the row taken out whole), `each_test_by_itself_lies` (each test answered by itself:
  tests that no one run meets, an allow row that only an uncited request meets), `approved_probe_offers_refused`,
  `unsettled_row_no_word` (a row that wants few votes: the word is missing, never false). `word_tells_hidden_hold`: the
  word is one bit more than the refusal said, and it may rest on a field this person is not shown.
  For Go (each a test):
  - the second question is the judge's own on the same table, every row, allow and deny, with two things put in:
    `$request.approval_request` is an id no record has, and each input that counts votes of the cited request is the
    count over the run's votes: a large number when its condition can hold of an approving vote by a person who is no
    author, else 0 (a count of rejections is 0). A test of WHO voted (`created_by`, `created_via`) is taken as met, unless
    its other side is NULL. Any other input that reads the approval (another aggregate, a read of the request itself)
    cannot be computed: UNKNOWN. No row is dropped and no test is rewritten;
  - it is asked of the same request: the same asks (a move that also edits is two), the same old and new record, the same
    snapshot, transaction, credential and reader memo; it passes only when all of them allow;
  - it is asked only after a refusal of the rows, for one record (a get, the 403), never for a list; a missing scope, a
    refusal that a stronger login lifts, an error of a rule or of the database give no word;
  - no other answer reads it: the control stays out, the code, the row and the status of the 403, the mask, `writable`
    and the ETag are those of the first question; for whom nothing waits the document and the 403 are byte for byte as
    before; the write path never asks it;
  - the word names the operation and the fields and nothing of why; where a row that may judge the request reads a field
    the caller's get does not show, it is withheld by WHICH fields those rows read, whatever their values, as the nearest
    row is named by told tests alone: withheld by value it would give the same bit (`word_tells_hidden_hold`).
  Not modelled: that the votes can be had (somebody who may vote, votes by two people that one input wants, the request
  itself: `ApprovalRequest` binds its revision, one run, one use); a test that compares the cited id with a field; the lists
  of `fields` of allow rows on a real patch; a create's control (no record); a deny row that reads an Input of a move: the
  probe removes the Inputs, so such a row is unknown and the document has no word, while the 403 of the real move has.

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

/-- The tests that read the approval: `$request.approval_request eq null`, and "the votes that meet `c` are fewer than
`n`", UNKNOWN with nothing cited (the count compares with a NULL). `ne null` and `gte n` are their `not`. -/
inductive VTest
  | uncited
  | fewer (c : Vote → Bool) (n : ℕ)

def VTest.val (u : Votes) : VTest → Option Bool
  | .uncited => some u.isNone
  | .fewer c n => u.map fun l => decide ((l.filter c).length < n)

/-- A row's condition: a test that does not read the approval (`fact`), one that does (`vote`), and Kleene's connectives (`Cond3`'s; `all` and `any` are folds of
these two). -/
inductive When (F V : Type)
  | fact (p : Req F V → Snap F V → Id → Rec F V → Option Bool)
  | vote (k : VTest)
  | and (a b : When F V)
  | or (a b : When F V)
  | not (a : When F V)

/-- The judge's value of a condition: TRUE, FALSE, or `none`, it cannot be judged. -/
def When.ev (u : Votes) (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) : When F V → Option Bool
  | .fact p => p q σ i r
  | .vote k => k.val u
  | .and a b => Z0laws.Cond3.kAnd (a.ev u q σ i r) (b.ev u q σ i r)
  | .or a b => Z0laws.Cond3.kOr (a.ev u q σ i r) (b.ev u q σ i r)
  | .not a => (a.ev u q σ i r).map (!·)

/-- The value with EACH vote test answered as leads to `want`, by itself (under a `not`, the other way round): the best
that any votes could bring (`lift_best`), and not always what one run brings (`each_test_by_itself_lies`). -/
def When.lift (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) : Bool → When F V → Option Bool
  | _, .fact p => p q σ i r
  | want, .vote _ => some want
  | want, .and a b => Z0laws.Cond3.kAnd (a.lift q σ i r want) (b.lift q σ i r want)
  | want, .or a b => Z0laws.Cond3.kOr (a.lift q σ i r want) (b.lift q σ i r want)
  | want, .not a => (a.lift q σ i r (!want)).map (!·)

/-- The condition reads the approval. -/
def When.reads : When F V → Bool
  | .fact _ => false
  | .vote _ => true
  | .and a b | .or a b => a.reads || b.reads
  | .not a => a.reads

/-- The one run `u` answers every vote test of the condition as leads to `want`. -/
def When.Settled (u : Votes) : Bool → When F V → Prop
  | _, .fact _ => True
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

/-- The run core asks about: `n` approving votes, each by another person who is no author, and no other vote. -/
def approvedBy (n : ℕ) : Votes := some ((List.range n).map fun k => { approve := true, voter := k })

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
  | .fact _, _, _ => rfl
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
  | .fact _, _, _ => rfl
  | .vote _, _, h => h
  | .and a b, want, h => by
    simp [When.lift, When.ev, ev_of_settled q σ i r a want h.1, ev_of_settled q σ i r b want h.2]
  | .or a b, want, h => by
    simp [When.lift, When.ev, ev_of_settled q σ i r a want h.1, ev_of_settled q σ i r b want h.2]
  | .not a, want, h => by simp [When.lift, When.ev, ev_of_settled q σ i r a (!want) h]

/-- No votes do better than the lift: what some votes bring to `want`, the lift brings there. -/
theorem lift_best (u : Votes) (q : Req F V) (σ : Snap F V) (i : Id) (r : Rec F V) :
    ∀ (w : When F V) (want : Bool), w.ev u q σ i r = some want → w.lift q σ i r want = some want
  | .fact _, _, h => h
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

/-- "No request is cited, or it has fewer than `n` votes that meet `c`" is settled by a run with `m ≥ n` votes that meet it. -/
theorem needs_votes_settled (c : Vote → Bool) {n m : ℕ} (hc : ∀ k, c { approve := true, voter := k } = true) (hm : n ≤ m) :
    (When.or (.vote .uncited) (.vote (.fewer c n)) : When F V).Settled (approvedBy m) false := by
  refine ⟨rfl, ?_⟩
  have : ((List.range m).map fun k => ({ approve := true, voter := k } : Vote)).filter c =
      (List.range m).map fun k => ({ approve := true, voter := k } : Vote) := by
    rw [List.filter_eq_self]; intro x hx; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hc k
  change (VTest.fewer c n).val (approvedBy m) = some false
  simp only [VTest.val, approvedBy, Option.map_some, this, List.length_map, List.length_range, Option.some.injEq,
    decide_eq_false_iff_not, not_lt]
  exact hm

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

end Waits

/-! ### Witnesses and controls: status (0), hold (8, hidden from the reader), author (6) -/

def yes : When ℕ ℕ := .fact fun _ _ _ _ => some true
/-- The author of the record is the actor; NULL when the record has none. -/
def author : When ℕ ℕ := .fact fun q _ _ r => (r 6).map fun x => x == q.actor
def held : When ℕ ℕ := .fact fun _ _ _ r => (r 8).map fun x => x == 1
/-- An approving vote that is not by an author. -/
def good (x : Vote) : Bool := x.approve && !x.author
def rejected (x : Vote) : Bool := !x.approve
/-- "No request is cited, or it has less than one good vote". -/
def lacksVotes : When ℕ ℕ := .or (.vote .uncited) (.vote (.fewer good 1))
/-- A request that cites nothing; the run core asks about. -/
def uncited : Votes := none
def voted : Votes := approvedBy 9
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
    Waits T uncited voted σ0 1 (delReq 2 rw1) ∧ accepts (tableRule T (approvedBy 1) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ¬ accepts (tableRule T uncited (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ¬ accepts (tableRule T (some [⟨true, true, true, 1⟩]) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
      ∀ w ∈ T, w.when.Settled voted w.allow := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · trivial
  · exact needs_votes_settled good (fun _ => rfl) (by decide)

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
      | none => simp [needsApproval, lacksVotes, When.ev, VTest.val, Z0laws.Cond3.kOr] at hd
      | some l => simp [When.ev, VTest.val] at hv
    · cases hwa

/-- Witness (votes and a veto): "less than two good votes" and "a vote that rejects", two deny rows: it waits, and one
rejecting vote beside the good ones refuses. A vote test under a `not` needs no care of its own. -/
theorem veto_row_waits :
    let T : List (Row ℕ ℕ) := [everyone, ⟨false, .or (.vote .uncited) (.vote (.fewer good 2))⟩,
      ⟨false, .not (.vote (.fewer rejected 1))⟩]
    Waits T uncited voted σ0 1 (delReq 2 rw1) ∧ accepts (tableRule T (approvedBy 2) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) ∧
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
      accepts (tableRule T (approvedBy 1) (delReq 2 rw1) σ0) 1 (delReq 2 rw1) := by decide

/-- What the word tells: two records that differ in the hold alone, a field this person is not shown. Both deletes were
refused by the same first row and answered alike; the word is given for the one and not for the other. No theorem here
closes it. -/
theorem word_tells_hidden_hold :
    let T := [everyone, needsApproval, ⟨false, held⟩]
    needsApproval.when.ev uncited (delReq 2 rw1) σ0 1 rw1 = some true ∧
      needsApproval.when.ev uncited (delReq 2 rHeld) σ0 1 rHeld = some true ∧ (∀ g ≠ 8, rw1 g = rHeld g) ∧
      Waits T uncited voted σ0 1 (delReq 2 rw1) ∧ ¬ Waits T uncited voted σ0 1 (delReq 2 rHeld) := by
  refine ⟨by decide, by decide, fun g hg => by simp [rHeld, Function.update, hg], by decide, by decide⟩

end Z0Laws.Controls

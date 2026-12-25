import Mathlib.Tactic

/-!
# Approval: no self-approval, through a delegate, an edit or a line (round table 22, `no_self_approval`)

An approval is a Strict move (`submitted` to `approved`) on the record itself (docs/round-table-22/synthesis.md,
"Changes to Epic 8.2"; threats.md finding 3). Three doors let a person approve what they wrote: through a delegate
(Bob carries Alice's authority and approves Alice's order; the check "actor ≠ created_by" passes), through an edit
(Carol creates, Alice raises the amount, Alice approves), through a child line (Alice adds a line; the line is its own
record). The ruling: a frozen `submitted` state, a rule that refuses everyone who wrote the record or its lines, and
the principal carries its delegation chain (`Claims["on_behalf_of"]`).

Model. One record (the aggregate root) and its lines. Every event is made by a principal (an actor and the chain of
actors it acts for): a create, an edit, a line write (create, update or delete of a line), a submit (a move that
stamps the submitter), a reject (`submitted` back to `draft`), an approve. The engine keeps on the root a set of
`writers`: every write of the record, and every line write (in the same UPDATE that `Part()` already makes of the
root, `Seams.part_bumps_parent`), appends the writer's actor AND its whole chain; a reject keeps the set. `step`
accepts writes and line writes only while `draft` (the frozen `submitted`, and `approved` after it, refuse them),
submit from `draft`, reject from `submitted`, approve from `submitted` when the approve rule allows. `zrule` is z0's
approve rule: no actor of the approving principal (itself and its chain) is in `writers`. `Eng` names the three
choices the controls vary: what a write records, whether a line write reaches the root, whether a reject resets.

Law. `no_self_approval` (the evaluation of the shipped `z0/four-eyes` template's row, `zrule`; round table 36: whether
the approver is apart from the writers is DATA, the row on; `Kinds.four_eyes_no_self_approval` is the instance and
`Kinds.sole_person_approves_own` the run with the row off; in `ApprovalRequest` the same row is a `who` reading
`$target.writers` at the run, `ApprovalRequest.writer_row_excludes`, and the mechanism's `authors` stamp holds no
writers, round table 98): in every run z0's engine accepts under that row, if the record ends approved by principal `P`, then neither
`P`'s actor nor anyone in its chain is the actor or in the chain of any create, edit, line write or submit of the run
(since creation, rejects included); and once submitted, no edit, line write or second submit is accepted.
Non-vacuity: `approval_by_other` (Carol creates, Dan edits, Carol submits, Alice acting for Eve approves), and
`approval_after_reject` (a reject and a second submit, then an approval by an outsider).

Controls (each run is accepted by the weaker engine or rule and refused by z0's): `delegate_door` (the rule compares
the actor with `created_by` only: Bob acting for Alice approves her order), `edit_door` and `edit_door_unstamped` (the
rule refuses `created_by`, `updated_by` and their chain, the round table's proposal: Carol creates, Alice edits,
Carol submits or edits again, Alice approves; the door does not need the submit's stamp), `line_door` (line writes do
not reach the root's set: Alice adds a line and approves), `chain_writer_door` (a write records the actor only: Bob
acting for Alice edits, Alice approves), `submitter_door` (the submit not recorded as a write: Carol creates, Alice
submits, Alice approves; only the invariant breaks, no rule changes), `reset_door` (a reject that resets the set: Alice edits, Carol submits, a
reject, Carol submits unchanged, Alice approves the amount she wrote).

FINDING for the lead: the round table's rule (deny `created_by`, `updated_by` and the chain, threats.md finding 3)
does not close the edit door (`edit_door`, `edit_door_unstamped`). The law holds with the set of EVERY writer of the
record and its lines since creation, chains included, never reset by a reject (`reset_door`). The mechanism modeled:
the set lives on the aggregate root, appended in the root's own writes and in the UPDATE that `Part()` makes for each
line write, so it adds no row, no lock and no conflict. `contrib/history` is not the source (optional, after 0.3.0,
one table per type, it records `z0.actor` only).

What it does NOT say: who may approve at all (the approver's grant is `Grants`); that the lines the approver saw are
the lines approved (`Seams.approval_binds_aggregate`); anything about two records or a write through `Request.Via`
(an inner write as the same principal counts as that principal's write); the set's size (bounded by the distinct
writers); whether the rejecter counts as a writer (it changes no field here).

The world the Go must make true: every accepted write of the record or of one of its lines appends its principal's
actor and chain to the root's writers set in the same transaction (the line's in the `Part()` UPDATE of the root); a
reject never shrinks the set; `submitted` refuses every edit and line write (Strict and the lines' rule); a delegated
principal carries the full chain it acts for, and the approve rule reads it.
-/

namespace Z0laws.Approval

abbrev Actor := Nat

/-- A principal: the actor and the actors it acts for. -/
structure Principal where
  actor : Actor
  chain : List Actor
deriving DecidableEq

def Principal.ids (p : Principal) : List Actor := p.actor :: p.chain

inductive Event
  | create (p : Principal)
  | edit (p : Principal)
  | line (p : Principal)
  | submit (p : Principal)
  | reject (p : Principal)
  | approve (p : Principal)
deriving DecidableEq

inductive Status
  | none | draft | submitted | approved
deriving DecidableEq

structure St where
  status : Status
  createdBy : Actor
  updatedBy : Actor
  writers : List Actor
  approvedBy : Option Principal

def st0 : St := ⟨.none, 0, 0, [], none⟩

/-- The engine's choices: what a write records, whether a line write reaches the root's set, whether a reject resets,
whether a submit is recorded. -/
structure Eng where
  record : Principal → List Actor
  lineRec : Bool
  reset : Bool
  submitRec : Bool

/-- z0's engine. -/
def z0 : Eng := ⟨Principal.ids, true, false, true⟩

/-- The engine, with the approve rule `rule`. -/
def step (g : Eng) (rule : St → Principal → Bool) (s : St) : Event → Option St
  | .create p =>
    if s.status = .none then
      some { s with status := .draft, createdBy := p.actor, updatedBy := p.actor, writers := g.record p ++ s.writers }
    else none
  | .edit p =>
    if s.status = .draft then some { s with updatedBy := p.actor, writers := g.record p ++ s.writers } else none
  | .line p =>
    if s.status = .draft then some { s with writers := (if g.lineRec then g.record p else []) ++ s.writers } else none
  | .submit p =>
    if s.status = .draft then
      some { s with
        status := .submitted, updatedBy := p.actor, writers := (if g.submitRec then g.record p else []) ++ s.writers }
    else none
  | .reject _ =>
    if s.status = .submitted then some { s with status := .draft, writers := if g.reset then [] else s.writers }
    else none
  | .approve p =>
    if s.status = .submitted ∧ rule s p = true then
      some { s with status := .approved, approvedBy := some p }
    else none

def run (g : Eng) (rule : St → Principal → Bool) : St → List Event → Option St
  | s, [] => some s
  | s, e :: es => match step g rule s e with
    | none => none
    | some s' => run g rule s' es

/-- The actors and chains of the writes of a run. -/
def idsOf : List Event → List Actor
  | [] => []
  | .create p :: es | .edit p :: es | .line p :: es | .submit p :: es => p.ids ++ idsOf es
  | .reject _ :: es | .approve _ :: es => idsOf es

/-- z0's approve rule: no actor of the principal is a writer. -/
def zrule (s : St) (p : Principal) : Bool := p.ids.all fun x => decide (x ∉ s.writers)

structure Inv (s : St) (acc : List Actor) : Prop where
  writers : ∀ x, x ∈ s.writers ↔ x ∈ acc
  clean : ∀ p, s.approvedBy = some p → ∀ x ∈ p.ids, x ∉ s.writers
  final : s.approvedBy.isSome → s.status = .approved

theorem inv_step {s s' : St} {acc : List Actor} (hi : Inv s acc) (e : Event) (h : step z0 zrule s e = some s') :
    Inv s' (acc ++ idsOf [e]) := by
  have nf : s.status ≠ .approved → s.approvedBy = none := fun hn => by
    cases ha : s.approvedBy with
    | none => rfl
    | some _ => exact absurd (hi.final (by simp [ha])) hn
  cases e with
  | approve q =>
    simp only [step] at h; split at h <;> cases h
    rename_i hst
    refine ⟨fun x => by simpa [idsOf] using hi.writers x, fun p hp => ?_, fun _ => rfl⟩
    simp only [Option.some.injEq] at hp; subst hp
    intro x hx
    simpa using List.all_eq_true.1 hst.2 x hx
  | reject q =>
    simp only [step] at h; split at h <;> cases h
    rename_i hst
    have hn := nf (by simp [hst])
    exact ⟨fun x => by simpa [z0, idsOf] using hi.writers x, fun p hp => by simp_all, fun hp => by simp_all⟩
  | create q | edit q | line q | submit q =>
    simp only [step] at h; split at h <;> cases h
    rename_i hst
    have hn := nf (by simp [hst])
    refine ⟨fun x => ?_, fun p hp => by simp_all, fun hp => by simp_all⟩
    simp only [z0, idsOf, List.mem_append, List.append_nil, ite_true]
    rw [hi.writers x]; tauto

theorem inv_run (es : List Event) : ∀ (s s' : St) (acc : List Actor), Inv s acc → run z0 zrule s es = some s' →
    Inv s' (acc ++ idsOf es) := by
  induction es with
  | nil => intro s s' acc hi h; cases h; simpa [idsOf] using hi
  | cons e es ih =>
    intro s s' acc hi h
    simp only [run] at h
    cases hs : step z0 zrule s e with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      have := ih s1 s' _ (inv_step hi e hs) h
      have he : idsOf (e :: es) = idsOf [e] ++ idsOf es := by cases e <;> simp [idsOf]
      simpa [he, List.append_assoc] using this

/-- Rule: "no self-approval, three doors closed: a delegate, an edit after another created the record, a child
line": a run z0's engine accepts that ends approved by `P` holds no write (create, edit, line write, submit) whose
actor or chain meets `P`'s actor or chain, since creation; and `submitted` refuses every edit, line write and
submit. -/
theorem no_self_approval :
    (∀ (es : List Event) (s : St) (p : Principal), run z0 zrule st0 es = some s → s.approvedBy = some p →
      ∀ x ∈ p.ids, x ∉ idsOf es) ∧
    (∀ (g : Eng) (rule : St → Principal → Bool) (s : St) (q : Principal), s.status = .submitted →
      step g rule s (.edit q) = none ∧ step g rule s (.line q) = none ∧ step g rule s (.submit q) = none) := by
  refine ⟨fun es s p h hp x hx hm => ?_, fun g rule s q hs => by simp [step, hs]⟩
  have hi := inv_run es st0 s [] ⟨by simp [st0], by simp [st0], by simp [st0]⟩ h
  exact hi.clean p hp x hx ((hi.writers x).2 (by simpa using hm))

/-! ## Witnesses and controls (Alice 1, Bob 2, Carol 3, Dan 4, Eve 5) -/

def P (a : Actor) : Principal := ⟨a, []⟩

/-- Non-vacuity: Carol creates, Dan edits, Carol submits, Alice acting for Eve approves. -/
theorem approval_by_other :
    (run z0 zrule st0 [.create (P 3), .edit (P 4), .submit (P 3), .approve ⟨1, [5]⟩]).map St.approvedBy =
      some (some ⟨1, [5]⟩) := by
  decide

/-- Non-vacuity with a reject: Carol creates and submits, Dan rejects, Carol submits again, Alice approves. -/
theorem approval_after_reject :
    (run z0 zrule st0 [.create (P 3), .submit (P 3), .reject (P 4), .submit (P 3), .approve (P 1)]).map
      St.approvedBy = some (some (P 1)) := by
  decide

/-- The rule "the actor is not the creator". -/
def actorRule (s : St) (p : Principal) : Bool := decide (p.actor ≠ s.createdBy)

/-- Control (the approver's chain): "Bob acting for Alice approves the order Alice created and submitted". -/
theorem delegate_door :
    (run z0 actorRule st0 [.create (P 1), .submit (P 1), .approve ⟨2, [1]⟩]).map St.approvedBy =
      some (some ⟨2, [1]⟩) ∧
    run z0 zrule st0 [.create (P 1), .submit (P 1), .approve ⟨2, [1]⟩] = none := by
  decide

/-- The round table's rule: neither the creator nor the last writer, nor anyone in the chain, is either. -/
def stampRule (s : St) (p : Principal) : Bool :=
  p.ids.all fun x => decide (x ≠ s.createdBy) && decide (x ≠ s.updatedBy)

/-- Control (every writer, not two stamps): "Carol creates, Alice raises the amount, Carol submits, Alice approves:
the stamps say Carol and Carol". -/
theorem edit_door :
    (run z0 stampRule st0 [.create (P 3), .edit (P 1), .submit (P 3), .approve (P 1)]).map St.approvedBy =
      some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .edit (P 1), .submit (P 3), .approve (P 1)] = none := by
  decide

/-- Control (the door needs no submit stamp): "Carol edits after Alice, then submits; Alice approves". -/
theorem edit_door_unstamped :
    (run z0 stampRule st0 [.create (P 3), .edit (P 1), .edit (P 3), .submit (P 3), .approve (P 1)]).map
      St.approvedBy = some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .edit (P 1), .edit (P 3), .submit (P 3), .approve (P 1)] = none := by
  decide

/-- Control (line writes reach the root's set): "with line writes kept off the root, Alice adds a line and
approves". -/
theorem line_door :
    (run ⟨Principal.ids, false, false, true⟩ zrule st0 [.create (P 3), .line (P 1), .submit (P 3), .approve (P 1)]).map
      St.approvedBy = some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .line (P 1), .submit (P 3), .approve (P 1)] = none := by
  decide

/-- Control (a write records the chain): "with the actor only recorded, Bob acting for Alice edits, Alice approves". -/
theorem chain_writer_door :
    (run ⟨fun p => [p.actor], true, false, true⟩ zrule st0
      [.create (P 3), .edit ⟨2, [1]⟩, .submit (P 3), .approve (P 1)]).map St.approvedBy = some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .edit ⟨2, [1]⟩, .submit (P 3), .approve (P 1)] = none := by
  decide

/-- Control (a reject keeps the set): "with a reject that resets it, Alice edits, Carol submits, Dan rejects, Carol
submits unchanged, Alice approves the amount she wrote". -/
theorem reset_door :
    (run ⟨Principal.ids, true, true, true⟩ zrule st0
      [.create (P 3), .edit (P 1), .submit (P 3), .reject (P 4), .submit (P 3), .approve (P 1)]).map
      St.approvedBy = some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .edit (P 1), .submit (P 3), .reject (P 4), .submit (P 3), .approve (P 1)] =
      none := by
  decide

/-- Control (the submitter is a writer): "with the submit not recorded, Carol creates, Alice submits, Alice
approves". -/
theorem submitter_door :
    (run ⟨Principal.ids, true, false, false⟩ zrule st0 [.create (P 3), .submit (P 1), .approve (P 1)]).map
      St.approvedBy = some (some (P 1)) ∧
    run z0 zrule st0 [.create (P 3), .submit (P 1), .approve (P 1)] = none := by
  decide

end Z0laws.Approval

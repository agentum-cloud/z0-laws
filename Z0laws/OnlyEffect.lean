import Z0laws.ModuleWrite

/-!
# OnlyEffect: `Handler.Only` guards the effect, not only the key (18.2d-1 L4b)

VERDICT-18-2d1 F1: a0's Only check (L4, `ModuleWrite.only_write_by_handler`) asks a write's keys, its op and its
action (named or derived), never the value it writes. Two leaks under allow-all rows: E2, a person's create born at an
Only action's To (`derived` gives no action for a create); E3, a person's PATCH of an Input of a no-Enum Only action (a
no-Enum action is never derived). Calvin's rule (2026-12-10, NOTES-18-2d1 "F1 ruled"): for a request that is not the
owner's, and for each action in Only, the action's Enum field acts as Strict (a create starts at the Default; a change
goes only by an edge, which is derived and then hits Only) and its Input fields act as Immutable (changed only by a
write that names an action whose Input holds them). `New` refuses a declaration in which an Only action's effect can
also be made by another owner's action or an unowned one: the same To on its field, a MoveAny of that field included,
or the same Input field.

Model.
* A record is a list of values (`val r f`, absent = 0). A move (`Mv`) is Go's `model.Move`: a name, its Enum field
  (`none`: an action with no Enum), its To (`none`: MoveAny), From, Input. A schema (`Sch`) is a resource's moves, its
  Defaults and its Enum values. `Mv.makes` is `Move.Makes`; `derive` is `Resource.Derive` (move.go:67-100) with its
  errors as `none`: the edges the write makes (`made`), two fields refused, a named action with no Enum refused when an
  edge is made, a named Enum action refused when not made; the answer is the first MoveTo made, else the first made; a
  name the resource does not declare is none. A create derives nothing (a0).
* A write (`EW`) carries its resource, its plain op, the record it ends in (after the Hook) and the action it names.
  The OLD record is read from the store as it is when the write is applied (`get s w`), not carried by the write: so
  the law is about the state each log entry was applied to, which `Chain` (ModuleWrite) ties to the Do's snapshot.
* z0's judge (`guardedE`, `ruleScope`'s stages): the key check of L4 on the op and the derived action (`keyStage`),
  Derive's errors and the 404 of a write with no old record that is not the create op `cr` (`dStage`), the effect
  check (`fxStage`: for each Only action whose owner the request is not, `strictOk` on its Enum field, `immOk` on each
  Input), then ANY rows. `strictOk` is `StrictFault` (move.go:105-127), except that its stale step (a value no longer
  in the Enum back to the Default) is no path to an Only action whose To is the Default (W1). `immOk` is Immutable,
  except that a create sets an Only action's Input only to its Default or empty (W2). a0's judge (`guarded0`) has no
  effect check; `wk = true` is the weaker reading of W1, W2 and D1 the controls run (on a change, an Input compared
  by value with null read as 0).
* `effect sc a old new`: the record holds `a`'s effect that the old record lacked: its Enum field at To (any value but
  the old one, or but the Default for a create, for a MoveAny), or an Input of `a` holding a value the owner did not
  give: changed, or, on a create, neither its Default nor empty. Empty is absent or null (a field past the record's
  end), never the type's zero value (lead, review F5): on a create, and on a change too, where an Input is compared
  by `opt` (null apart from 0, review D1), not by `val`.
* `wfRes` is the `New` check for one resource: `wfEdge` (Calvin: no other owner's or unowned action with an Only
  action's To on its field, a MoveAny included, or with one of its Inputs) and `wfDflt` (W1, lead 2026-12-10: an Only
  MoveTo whose To is the Default needs `{res, create}` Only with the same owner).

Laws.
* `only_effect_by_handler`: under `wf`, for ANY rows, (1) the judge refuses every write, outer or a Hook's inner one,
  after which the record would hold the effect of an Only(m) action whose owner the request is not; (2) every entry of a
  committed Do (fn's steps and Hook-inner writes: a create, a PATCH, a PUT, a Writer's write, a flow step's write) whose
  record holds the effect of an Only(m) action carries m's mark, and the run is built from THE handle issued for m
  (18.4a: on either transport). Every Only action is covered, one whose To is the Default and an Input set by a create included.
* `owner_judge_unchanged`: a request that is the owner of every Only action of the resource is judged as a0 judged it.
  Witness `only_effect_witness`: `reopen` (not Only) stays open to Alice under allow-all and closed under a denying
  row; Alice's close by PATCH, create born closed, PATCH of `ref`, a Hook's Writer closing a chore, a flow step's
  close: all refused; module 7's Dos (AsModule, AsModuleFor Alice) close a chore, and its Hook-inner close commits;
  the witness schema meets `wf`, and the module's committed entry holds close's effect (the law's part (2) is not empty).

  Witnesses `put_restore_witness` (PUT and restore, G28, G29) and `partial_owner_witness` (G24).

Controls (each a weaker rule that leaks).
* `key_only_leaks` (a0, the key guard alone): E2, Alice's create born closed commits; E3, her PATCH of `ref` commits;
  her create at a non-Default value of an Only MoveAny's field commits.
* `no_new_check_leaks` (the effect check without `New`), each leak on the schema whose `¬ wfRes` it proves, each
  failing one clause of `wfEdge` and accepted by Go's `checkMoves`: an unowned `shut` open to closed (close's To); an
  unowned MoveAny `set` of the field; an unowned `note` with `ref` as Input; with an Only MoveAny `setO`, an unowned
  `start` of its field. So `wfEdge` reads "the same To" as Calvin's rule says, and for an Only MoveAny every other
  action of its field must be the same owner's: the effect of a MoveAny is any change (lead confirmed, review F7).
* `default_to_needs_create_only` (W1): with `wfEdge` alone, an Only `reset` whose To is the Default is made by Alice's
  create; with `{chore, create}` Only it is refused; under the weaker reading the stale step to the Default by a PATCH
  that derives nothing makes it; z0 refuses it.
* `create_input_needs_owner` (W2): under the Immutable-only reading Alice's create sets `ref` to 5; z0 refuses it and
  her `ref` at 0 (the zero value, not the Default), and lets her create with `ref` at its Default or absent.
* `no_404_leaks` (G27): without the 404, a PATCH of a missing record is a create no create key judges.
* `null_zero_differ` (G30): read by value, Alice's PATCH of `ref` from null to 0 and her PUT turning the owner's 0
  into null commit; z0 refuses both.

The world the Go must make true (18.2d-1 phase a tests; the Go test each maps to).
G19. (E2.) Only {chore, close}, no Only create: ann's `POST /chores {"stage":"closed"}` is refused (400 action_refused,
   as Strict); `AsHandler(h)`'s create born closed passes. `key_only_leaks`, `only_effect_witness`.
G20. (E3.) Only {chore, rebase} (no Enum, Input `ref`): ann's `PATCH {"ref":"forged"}` is refused (400 immutable);
   `AsHandler(h)`'s `Tx.Action(rebase)` passes. Same theorems.
G21. A non-Strict Enum field of an Only action changed by no edge (ann's PATCH open to closed, no edge from open) is
   refused; the field acts as Strict for a non-owner only, so a non-owner's create at another value than the Default is
   refused too (old-behaviour tests: grep the creates of such resources in the shared suites).
G22. `New` refuses (unit tests on the assembly): another owner's or an unowned action with the same To on an Only
   action's field; a MoveAny of that field (on either side); an action whose Input holds an Only action's Input.
   `no_new_check_leaks` is what each refusal rules out.
G23. A Hook's Writer in ann's request that closes a chore, or changes `ref`, is refused whole (F4's G17 test: an Input
   of a no-Enum Only action is now Immutable for her); inside the owner's Do the Hook-inner close commits; a flow step's
   PATCH of `ref` is a run error.
G24. (The owner's path.) Under allow-all ann's `reopen` (not Only) passes; under a row that denies reopen it is 403;
   the owner's own requests are judged as a0 (`owner_judge_unchanged`): no test change for them. A partial owner (a
   handler that owns m1 on a resource that also has Only(m2) actions) is a non-owner for m2's effects: its creates
   leave m2's field at the Default and m2's Inputs at the Default or empty, and its PATCH of an m2 Input is refused,
   while its m1 action passes (`partial_owner_witness`).
G25. The model judges ONE record per write, the one it ends in (`EW.new`), with the old record of the write's own
   transaction (`get`). So the Go must judge the record after the Hook: the effect check, and the Only key check on
   the action derived from THAT record (not only from the body before the Hook). Test: in ann's request, a Hook that
   moves her PATCH's chore to closed along close's edge is refused. A delete and a restore keep the values.
G26. W1 and W2 (lead 2026-12-10). `New` refuses an Only MoveTo whose To is its field's Default unless `{res, create}`
   is Only with the same owner (unit test); with it, ann's create is refused and AsHandler's passes; ann's PATCH from a
   value no longer in the Enum to that Default is refused (the stale step is closed for her on that field only). ann's
   create setting an Only action's Input to a value that is neither its Default nor empty is refused (400 immutable).
   Empty means absent or null, never the type's zero value: an int Input at 0, a bool at false or a string at "" that
   is not its Default is refused. At the Default, or absent or null, it passes; AsHandler's create with any value
   passes. `default_to_needs_create_only`, `create_input_needs_owner`.
G27. A write with no old record is a create (`dStage`: a PATCH or PUT of a missing record is a 404), so the create op
   key of Only judges every write born without one. `no_404_leaks`.
G28. (PUT, review F4.) ann's PUT that sets `stage` to closed, or changes `ref`, is refused. ann's PUT that leaves `ref`
   out is judged on the stored record after the PUT, whatever Go fills in (refused when that changes `ref`). A PUT to a
   missing id is a 404, not an upsert, for ann and for the owner. `put_restore_witness`.
G29. (Restore, review F6.) ann's restore of a chore the module closed passes, and is judged against the deleted row
   (the old record read for a restore is the deleted row, not none). `put_restore_witness`.
G30. (Null is not zero on a change, review D1.) ann's PATCH of an Only Input from null to its zero value is refused,
   and so is her PUT that turns the owner's 0 into null (the Immutable compare keeps nil apart from 0 after JSON
   decoding). `null_zero_differ`.

## L5 (18.27, round table 81 S2 amended; Calvin 2026-12-10, Q2): the activate is Only, owned by core's route

Model. An Only owner is a sum (`Own`): a handler, or `route`; the assembly adds `{res, activate} ↦ route` for every
Digest resource (`OnlyR`). A write (`RW`) carries its record's id and the core bit of `actionMark`, a mark naming one
record (res, id). The owner the request is for one write (`ownerOf`) is the route when the write is the route's
(`routed`: an outer write, not a Hook's, whose mark names its own record), else `req.Handler`; the rows see the request
unchanged. `Entry` is how a write enters: a body's write (no mark), OpMove (`withAction`, no core bit), or OpActivate,
`activatedAtCreate` and the probe's activate (the core bit on their record). `guardedR` is `guardedE` with `ownerOf`.
Laws. `only_effect_r` (L4b's part (1), any owner); `activate_is_only`: with the entry and `New`, a write that is not
the route's and leaves the record at the activate's To is refused, for ANY rows; `hook_write_not_routed`,
`other_record_not_routed`, `routed_only_activate`, `entry_not_activate_refused` (OpMove included);
`only_effect_do`, `activate_by_route_do` (a committed Do); `wf_activate_same_to` (the New rule 18.27c deletes, derived
from `wfEdge`); `op_claim_kills_activate` (why New refuses a handler's `{res, patch}` claim: the activate could never
run); `lift_agrees` (L4b's judge is `guardedR` on L4b's `Only` for every write that is not the route's, so every L4b
theorem above stands as stated). Witness `activate_is_only_witness`; controls `no_entry_leaks`, `patch_claim_witness`,
`same_to_witness`.
Scope (what the names claim). The law is about writes judged by the engine (`guardedR`). Core's raw writes are outside
it (adversary H4): the decisions seed (`decisions_seed.go:223-250`, a version born active), the digest purge
(`digest.go:196`), `StampRedacted` and `ForceSetting` (`force.go`), and the app's own SQL. Generated, Digest and Hint
fields are not modelled, the digest included. The digest is `SecretDigest`'s: the route's activate puts it
(`activate_makes_active`), and a write that is no create or activate stores none (`digest_nested_none`,
`stored_was_shown`); this model shows only which writes reach the activate's To. The model also over-approximates
the route (an `Entry.activate` with the create op; Go's `named` never names a create), harmless for a law about
non-route writes, and does not model the probe or a Digest resource with no declared activate. `null_zero_differ`
stands.
G31. A person's `PATCH {"status":"active"}` and PUT on a pending key are 403/404; `Tx.Action("activate")` is 403; a
   module's or a flow step's PATCH to active is refused. `activate_is_only_witness`, `entry_not_activate_refused`.
G32. An activate whose Hook's Writer patches another pending key to active is refused whole; so is a PATCH whose Hook
   activates its own key. `hook_write_not_routed`, `activate_is_only_witness`.
G33. The person's OpActivate commits; the probe still offers activate to a person; a person's create judged as activate
   still mints; a person's create born active is refused. `activate_is_only_witness`.
G34. New refuses a handler's `{keys, patch}` claim (`op_claim_kills_activate`, `patch_claim_witness`) and another
   action of the activate's field with its To or no To (`wf_activate_same_to`, `same_to_witness`).
G35. The core bit is set by OpActivate, `activatedAtCreate` and the probe's activate alone, scoped to the record by
   `named`, and cleared for a Hook's writes with `actionKey`; `req.Handler` stays empty. `routed_only_activate`.
-/

namespace Z0laws.OnlyEffect

open Z0laws.ModuleWrite

/-- A record: the value of each field, by position. A field past the end is absent (empty: absent or null); `val`
reads it as 0, as Go's StrictFault reads an absent Enum as "". -/
abbrev Rec := List Nat

def val (r : Rec) (f : Nat) : Nat := r.getD f 0

/-- An Input's value with null kept apart (`none`: absent or null), so 0 is a value and not empty (lead F5, review
D1). -/
def opt (r : Rec) (f : Nat) : Option Nat := r[f]?

/-- Go's `model.Move`: `field` none is an action with no Enum; `to` none is a MoveAny. -/
structure Mv where
  name : Nat
  field : Option Nat
  tgt : Option Nat
  frm : List Nat
  input : List Nat
deriving DecidableEq

/-- A resource's declaration: its moves, the Default and the Enum values of each field. -/
structure Sch where
  moves : List Mv
  dflt : Nat → Nat
  enum : Nat → List Nat

/-- A write: resource, plain op, the record it ends in (after the Hook), the action it names. -/
structure EW where
  res : Nat
  op : Nat
  new : Rec
  named : Option Nat
deriving DecidableEq

/-- `Move.Makes`. -/
def Mv.makes (b : Mv) (x y : Nat) : Bool :=
  decide (y ≠ x) && (match b.tgt with | none => true | some t => decide (y = t) && decide (x ∈ b.frm))

/-- The edges a write of `o` to `n` makes. -/
def made (sc : Sch) (o n : Rec) : List Mv :=
  sc.moves.filter fun b => match b.field with | some f => b.makes (val o f) (val n f) | none => false

/-- Derive's answer: the first MoveTo made, else the first made. -/
def pick (ms : List Mv) : Option Nat :=
  match ms.find? (fun b => b.tgt.isSome) with
  | some b => some b.name
  | none => ms.head?.map Mv.name

/-- `Resource.Derive`; `none` is its error (the write is refused). -/
def derive (sc : Sch) (old : Option Rec) (w : EW) : Option (Option Nat) :=
  match old with
  | none => some none
  | some o =>
    let ms := made sc o w.new
    if ms.all (fun b => decide (b.field = ms.head?.bind Mv.field)) then
      match w.named with
      | none => some (pick ms)
      | some n =>
        match sc.moves.find? (fun b => decide (b.name = n)) with
        | none => some (pick ms)
        | some b =>
          match b.field with
          | none => if ms.isEmpty then some (some n) else none
          | some _ => if ms.any (fun c => decide (c.name = n)) then some (pick ms) else none
    else none

/-- `StrictFault` on field `f`: a create at the Default; a change keeps the value, or goes from a value no longer in the
Enum to the Default (only when `st`), or is an edge. -/
def strictOk (sc : Sch) (st : Bool) (f : Nat) (old : Option Rec) (n : Rec) : Bool :=
  match old with
  | none => decide (val n f = sc.dflt f)
  | some o => decide (val n f = val o f) || (st && decide (val n f = sc.dflt f) && decide (val o f ∉ sc.enum f)) ||
      sc.moves.any (fun b => decide (b.field = some f) && b.makes (val o f) (val n f))

/-- Immutable on field `i` for a non-owner (W2, lead 2026-12-10): a create sets it only to its Default or leaves it
empty (absent or null: `n.length ≤ i`, never the type's zero value, review F5), or to anything when `wk` (the
Immutable-only reading); a change keeps it, or names an action whose Input holds it. -/
def immOk (sc : Sch) (wk : Bool) (i : Nat) (old : Option Rec) (w : EW) : Bool :=
  match old with
  | none => wk || decide (val w.new i = sc.dflt i) || decide (w.new.length ≤ i)
  | some o => (if wk then decide (val w.new i = val o i) else decide (opt w.new i = opt o i)) ||
      sc.moves.any (fun b => decide (w.named = some b.name) && decide (i ∈ b.input))

/-- The effect check: for each Only action whose owner the request is not, its field as Strict (StrictFault's stale
step to the Default is no path to an action whose To is the Default, W1), its Input as Immutable (W2 on a create).
`wk` is the weaker reading the controls run: the stale step always open, a create sets any Input. -/
def guardsWith (wk : Bool) (sc : Sch) (o : Only) (r : Nat) (q : Req) (old : Option Rec) (w : EW) : Bool :=
  sc.moves.all fun a => match o.act r a.name with
    | some m => decide (q.handler = some m) ||
        ((a.field.all fun f => strictOk sc (wk || a.tgt != some (sc.dflt f)) f old w.new) &&
          a.input.all fun i => immOk sc wk i old w)
    | none => true

abbrev guards := guardsWith false

/-- The record holds `a`'s effect that the old record lacked: its Enum field at To (for a MoveAny, at another value
than the old one, or than the Default on a create), or an Input holding a value the owner did not give: changed, or on
a create neither its Default nor empty. -/
def effect (sc : Sch) (a : Mv) (old : Option Rec) (n : Rec) : Bool :=
  (match a.field with
   | none => false
   | some f => match old with
     | none => (a.tgt.isNone && decide (val n f ≠ sc.dflt f)) || decide (a.tgt = some (val n f))
     | some o => decide (val n f ≠ val o f) && (a.tgt.isNone || decide (a.tgt = some (val n f)))) ||
  (match old with
   | none => a.input.any fun i => decide (val n i ≠ sc.dflt i) && decide (i < n.length)
   | some o => a.input.any fun i => decide (opt n i ≠ opt o i))

/-- The `New` check, edges and Inputs (Calvin 2026-12-10): no action of another owner or of none has an Only action's
To on its field (a MoveAny of the field included; an Only MoveAny's effect is any change, so no such action of its
field at all), nor one of its Inputs. -/
def wfEdge (sc : Sch) (o : Only) (r : Nat) : Prop :=
  ∀ a ∈ sc.moves, (o.act r a.name).isSome → ∀ b ∈ sc.moves, o.act r b.name ≠ o.act r a.name →
    (a.field.isSome → a.field = b.field → a.tgt ≠ none ∧ b.tgt ≠ none ∧ a.tgt ≠ b.tgt) ∧ ∀ i ∈ a.input, i ∉ b.input

/-- The `New` check, W1 (lead 2026-12-10): an Only MoveTo whose To is its field's Default needs `{res, create}`
(op `cr`) Only with the same owner: every create makes that effect. -/
def wfDflt (sc : Sch) (o : Only) (r cr : Nat) : Prop :=
  ∀ a ∈ sc.moves, (o.act r a.name).isSome → a.field.isSome → a.tgt = a.field.map sc.dflt →
    o.op r cr = o.act r a.name

def wfRes (sc : Sch) (o : Only) (r cr : Nat) : Prop := wfEdge sc o r ∧ wfDflt sc o r cr

instance (sc : Sch) (o : Only) (r : Nat) : Decidable (wfEdge sc o r) := by unfold wfEdge; infer_instance
instance (sc : Sch) (o : Only) (r cr : Nat) : Decidable (wfDflt sc o r cr) := by unfold wfDflt; infer_instance
instance (sc : Sch) (o : Only) (r cr : Nat) : Decidable (wfRes sc o r cr) := by unfold wfRes; infer_instance

def wf (sch : Nat → Sch) (o : Only) (cr : Nat) : Prop := ∀ r, wfRes (sch r) o r cr

variable {St : Type}

/-- Go's `req.Action`: the derived action, read on the old record of the store. -/
def actD (sch : Nat → Sch) (get : St → EW → Option Rec) (s : St) (w : EW) : Option Nat :=
  (derive (sch w.res) (get s w) w).join

/-- L4's check on the op and the derived action. -/
def keyStage (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) : Stage St EW := fun q v s w =>
  onlyStage o EW.res EW.op (actD sch get s) q v s w

/-- Derive's errors refuse; a write with no old record that is not a create (op `cr`) is a 404. -/
def dStage (sch : Nat → Sch) (get : St → EW → Option Rec) (cr : Nat) : Stage St EW := fun _ _ s w =>
  if (derive (sch w.res) (get s w) w).isSome && ((get s w).isSome || decide (w.op = cr)) then none else some false

def fxStage (wk : Bool) (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) : Stage St EW := fun q _ s w =>
  if guardsWith wk (sch w.res) o w.res q (get s w) w then none else some false

/-- z0 after L4b: the key check, Derive (and the 404), the effect check, then the rows. -/
def guardedE (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) (cr : Nat) (rows : Stage St EW) :
    Req → Option EW → St → EW → Bool :=
  judge [keyStage sch get o, dStage sch get cr, fxStage false sch get o, rows]

/-- a0: the key check and Derive, no effect check. -/
def guarded0 (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) (cr : Nat) (rows : Stage St EW) :
    Req → Option EW → St → EW → Bool :=
  judge [keyStage sch get o, dStage sch get cr, rows]

/-! ## Lemmas -/

theorem makes_to (b : Mv) (x y : Nat) (h : b.makes x y = true) : y ≠ x ∧ (b.tgt = none ∨ b.tgt = some y) := by
  unfold Mv.makes at h
  cases ht : b.tgt with
  | none => simp_all
  | some t => simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, .inr (by rw [h.2.1])⟩

theorem pick_mem (ms : List Mv) (h : ms ≠ []) : ∃ c ∈ ms, pick ms = some c.name := by
  unfold pick
  cases hf : ms.find? (fun b => b.tgt.isSome) with
  | some b => exact ⟨b, List.mem_of_find?_eq_some hf, rfl⟩
  | none =>
    cases ms with
    | nil => exact absurd rfl h
    | cons c cs => exact ⟨c, List.mem_cons_self, rfl⟩

/-- Derive succeeded on a change: the made edges are of one field, and the answer is `pick` when an edge is made, or
the named action with no Enum when none is. -/
theorem derive_some (sc : Sch) (o : Rec) (w : EW) (d : Option Nat) (h : derive sc (some o) w = some d) :
    (∀ b ∈ made sc o w.new, ∀ c ∈ made sc o w.new, b.field = c.field) ∧
    (made sc o w.new ≠ [] → d = pick (made sc o w.new)) ∧
    (∀ n, w.named = some n → (∃ b ∈ sc.moves, b.name = n) →
      d = some n ∧ made sc o w.new = [] ∨ ∃ b ∈ made sc o w.new, b.name = n) := by
  simp only [derive] at h
  split at h
  · rename_i hall
    have hf : ∀ b ∈ made sc o w.new, ∀ c ∈ made sc o w.new, b.field = c.field := by
      intro b hb c hc
      have h1 := List.all_eq_true.1 hall b hb; have h2 := List.all_eq_true.1 hall c hc
      simp only [decide_eq_true_eq] at h1 h2; rw [h1, h2]
    refine ⟨hf, ?_, ?_⟩
    · intro hne
      cases hn : w.named with
      | none => rw [hn] at h; simp only [Option.some.injEq] at h; exact h.symm
      | some n =>
        rw [hn] at h; simp only at h
        split at h
        · simp only [Option.some.injEq] at h; exact h.symm
        · split at h
          · split at h
            · rename_i he; simp only [List.isEmpty_iff] at he; exact absurd he hne
            · cases h
          · split at h
            · simp only [Option.some.injEq] at h; exact h.symm
            · cases h
    · intro n hn ⟨b, hb, hbn⟩
      rw [hn] at h; simp only at h
      split at h
      · rename_i hfd
        have := List.find?_eq_none.1 hfd b hb; simp [hbn] at this
      · split at h
        · split at h
          · rename_i he; simp only [List.isEmpty_iff] at he
            simp only [Option.some.injEq] at h; exact .inl ⟨h.symm, he⟩
          · cases h
        · split at h
          · rename_i ha; simp only [List.any_eq_true, decide_eq_true_eq] at ha; exact .inr ha
          · cases h
  · cases h

/-- Two moves of one field that make the same step to `v`, one Only(m): the other is Only(m) too (`wfEdge`). -/
theorem same_edge_owner (sc : Sch) (o : Only) (r : Nat) (hwf : wfEdge sc o r) (a c : Mv) (ha : a ∈ sc.moves)
    (hc : c ∈ sc.moves) (m : Name) (ho : o.act r a.name = some m) (f v : Nat) (hfa : a.field = some f)
    (hfc : c.field = some f) (hta : a.tgt = none ∨ a.tgt = some v) (htc : c.tgt = none ∨ c.tgt = some v) :
    o.act r c.name = some m := by
  by_contra hne
  have h := (hwf a ha (by rw [ho]; rfl) c hc (by rw [ho]; exact hne)).1 (by rw [hfa]; rfl) (by rw [hfa, hfc])
  rcases hta with hta | hta
  · exact h.1 hta
  · rcases htc with htc | htc
    · exact h.2.1 htc
    · exact h.2.2 (hta.trans htc.symm)

/-- The core of the law, one write: a write the judge lets through holds the effect of no Only(m) action whose owner
the request is not. -/
theorem no_effect (sc : Sch) (o : Only) (r cr : Nat) (hwfR : wfRes sc o r cr) (q : Req) (old : Option Rec) (w : EW)
    (hk : ∀ m, (derive sc old w).join.bind (o.act r) = some m → q.handler = some m)
    (hkop : ∀ m, o.op r w.op = some m → q.handler = some m) (hop : old = none → w.op = cr)
    (hd : (derive sc old w).isSome = true) (hg : guards sc o r q old w = true)
    (a : Mv) (ha : a ∈ sc.moves) (m : Name) (ho : o.act r a.name = some m) (hq : q.handler ≠ some m) :
    effect sc a old w.new = false := by
  have hwf := hwfR.1
  have hga := List.all_eq_true.1 hg a ha
  simp only [ho, Bool.or_eq_true, decide_eq_true_eq, hq, false_or, Bool.and_eq_true] at hga
  obtain ⟨hs, hi⟩ := hga
  -- a derived action that is Only(m) refuses
  have hkey : ∀ c : Mv, (derive sc old w).join = some c.name → o.act r c.name = some m → False := fun c h1 h2 =>
    hq (hk m (by rw [h1]; exact h2))
  obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.1 hd
  -- an edge of a's field made on a change ends in an Only(m) action
  have hedge : ∀ o' f v, old = some o' → a.field = some f → (a.tgt = none ∨ a.tgt = some v) → val w.new f = v →
      ∀ b ∈ made sc o' w.new, b.field = some f → False := by
    intro o' f v hold hfa hta hv b hb hbf
    subst hold
    obtain ⟨hff, hpk, -⟩ := derive_some sc o' w d hdd
    obtain ⟨c, hc, hcp⟩ := pick_mem _ (List.ne_nil_of_mem hb)
    have hcf : c.field = some f := (hff c hc b hb).trans hbf
    have hcm := (List.mem_filter.1 hc)
    simp only [hcf] at hcm
    have htc := (makes_to c _ _ hcm.2).2
    rw [hv] at htc
    have hown := same_edge_owner sc o r hwf a c ha hcm.1 m ho f v hfa hcf hta htc
    exact hkey c (by rw [hdd, hpk (List.ne_nil_of_mem hb), hcp]; rfl) hown
  rw [Bool.eq_false_iff]
  intro he
  simp only [effect, Bool.or_eq_true] at he
  rcases he with he | he
  · cases hfa : a.field with
    | none => simp [hfa] at he
    | some f =>
      simp only [hfa] at he hs
      simp only [Option.all_some] at hs
      cases hold : old with
      | none =>
        simp only [hold, strictOk, decide_eq_true_eq] at hs he
        simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at he
        rcases he with ⟨-, he⟩ | he
        · exact he hs
        · -- W1: an Only MoveTo to the Default: {res, create} is m's, and this write is a create
          rw [hs] at he
          have hc := hwfR.2 a ha (by rw [ho]; rfl) (by rw [hfa]; rfl) (by rw [hfa, he]; rfl)
          rw [ho, ← hop hold] at hc
          exact hq (hkop m hc)
      | some o' =>
        simp only [hold, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Option.isNone_iff_eq_none] at he
        obtain ⟨hne, hta⟩ := he
        simp only [hold, strictOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          Bool.false_or, bne_iff_ne, ne_eq] at hs
        rcases hs with (hs | ⟨⟨hst, hdf⟩, hen⟩) | ⟨b, hb, hbf, hbm⟩
        · exact hne hs
        · rcases hta with hta | hta
          · -- a MoveAny: a itself makes the step
            refine hedge o' f _ hold hfa (.inl hta) rfl a (List.mem_filter.2 ⟨ha, ?_⟩) hfa
            simp only [hfa, Mv.makes, hta, Bool.and_true, decide_eq_true_eq]; exact hne
          · -- W1: the stale step is no path to an action whose To is the Default
            exact hst (by rw [hta, hdf])
        · exact hedge o' f _ hold hfa hta rfl b (List.mem_filter.2 ⟨hb, by simp only [hbf]; exact hbm⟩) hbf
  · cases hold : old with
    | none =>
      -- W2: a create sets an Only action's Input only to its Default or empty
      simp only [hold, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨i, hia, hn1, hn2⟩ := he
      have hii := List.all_eq_true.1 hi i hia
      simp only [hold, immOk, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hii
      rcases hii with hii | hii
      · exact hn1 hii
      · exact absurd hn2 (Nat.not_lt.2 hii)
    | some o' =>
      simp only [hold, List.any_eq_true, decide_eq_true_eq] at he
      obtain ⟨i, hia, hne⟩ := he
      have hii := List.all_eq_true.1 hi i hia
      simp only [hold, immOk, Bool.false_eq_true, ite_false, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hii
      rcases hii with hii | ⟨b, hb, hbn, hbi⟩
      · exact hne hii
      · have hbo : o.act r b.name = some m := by
          by_contra hne'
          exact (hwf a ha (by rw [ho]; rfl) b hb (by rw [ho]; exact hne')).2 i hia hbi
        subst hold
        obtain ⟨hff, hpk, hnm⟩ := derive_some sc o' w d hdd
        rcases hnm b.name hbn ⟨b, hb, rfl⟩ with ⟨hdn, -⟩ | ⟨b', hb', hbn'⟩
        · exact hkey b (by rw [hdd, hdn]; rfl) hbo
        · have hb'm := List.mem_filter.1 hb'
          cases hf' : b'.field with
          | none => simp [hf'] at hb'm
          | some g =>
            simp only [hf'] at hb'm
            obtain ⟨c, hc, hcp⟩ := pick_mem _ (List.ne_nil_of_mem hb')
            have hcf : c.field = some g := (hff c hc b' hb').trans hf'
            have hcm := List.mem_filter.1 hc
            simp only [hcf] at hcm
            have hown' : o.act r b'.name = some m := by rw [hbn']; exact hbo
            have hown := same_edge_owner sc o r hwf b' c hb'm.1 hcm.1 m hown' g (val w.new g) hf' hcf
              (makes_to b' _ _ hb'm.2).2 (makes_to c _ _ hcm.2).2
            exact hkey c (by rw [hdd, hpk (List.ne_nil_of_mem hb'), hcp]; rfl) hown

theorem pass_of (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) (cr : Nat) (rows : Stage St EW)
    (q : Req) (v : Option EW) (s : St) (w : EW) (h : guardedE sch get o cr rows q v s w = true) :
    (∀ m, (derive (sch w.res) (get s w) w).join.bind (o.act w.res) = some m → q.handler = some m) ∧
    (∀ m, o.op w.res w.op = some m → q.handler = some m) ∧
    ((derive (sch w.res) (get s w) w).isSome = true ∧ ((get s w).isSome = true ∨ w.op = cr)) ∧
    guards (sch w.res) o w.res q (get s w) w = true := by
  simp only [guardedE, judge, keyStage, onlyStage, dStage, fxStage] at h
  split at h
  · rename_i b hb
    split at hb
    · cases hb
    · cases hb; cases h
  · rename_i hk
    split at hk
    · rename_i hall
      refine ⟨fun m hm => ?_, fun m hm => ?_, ?_⟩
      · have := List.all_eq_true.1 hall m (by simp [owners, actD, hm])
        simpa using this
      · have := List.all_eq_true.1 hall m (by simp [owners, hm])
        simpa using this
      · split at h
        · rename_i b hb; split at hb
          · cases hb
          · cases hb; cases h
        · rename_i hd; split at hd
          · rename_i hd'
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd'
            refine ⟨hd', ?_⟩
            split at h
            · rename_i b hb; split at hb
              · cases hb
              · cases hb; cases h
            · rename_i hg; split at hg
              · assumption
              · cases hg
          · cases hd
    · cases hk

/-- Rule (18.2d-1 L4b, Calvin 2026-12-10: "Only guards the effect, by reusing Strict and Immutable"): under the `New`
check, for ANY rows, (1) a write the judge lets through (outer, or a Hook's inner write: the same judge) leaves no record
holding the effect of an Only(m) action whose owner the request is not: its Enum field at To, or an Input changed; (2)
every entry of a committed Do whose record holds such an effect (fn's steps, a Hook's Writer's writes, a create, a
PATCH, a PUT, a flow step's write) carries m's mark, and the run is built from THE handle the assembly issued for m
(18.4a: on either transport). The old record is the store's as the entry was applied (`get`, by `Chain` the Do's snapshot
with its earlier writes). Every Only action is covered: one whose To is the Default by `wfDflt` (W1), an Input set by
a create by `immOk` (W2). -/
theorem only_effect_by_handler (r : Reg) (hr : r.ok) (t : Nat) {H : Type} (e : Eng St EW H) (sch : Nat → Sch)
    (get : St → EW → Option Rec) (o : Only) (cr : Nat) (rows : Stage St EW) (src : Src) (q : Req)
    (hb : build r t src = some q) (hwf : wf sch o cr)
    (he : ∀ via s w, e.c.rule q via s w = guardedE sch get o cr rows q via s w) :
    (∀ via s w, guardedE sch get o cr rows q via s w = true → ∀ a ∈ (sch w.res).moves, ∀ m,
      o.act w.res a.name = some m → q.handler ≠ some m → effect (sch w.res) a (get s w) w.new = false) ∧
    (∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ x ∈ new, ∀ a ∈ (sch x.2.2.res).moves, ∀ m, o.act x.2.2.res a.name = some m →
        effect (sch x.2.2.res) a (get x.2.1 x.2.2) x.2.2.new = true →
        q.handler = some m ∧
        ∃ h ∈ r.modules, h.name = m ∧ (∀ h' ∈ r.modules, h'.name = m → h' = h) ∧
            (src = .asModule h ∨ ∃ p, src = .asModuleFor h p)) := by
  have mk := module_mark_unforgeable r hr t
  have p1 : ∀ via s w, guardedE sch get o cr rows q via s w = true → ∀ a ∈ (sch w.res).moves, ∀ m,
      o.act w.res a.name = some m → q.handler ≠ some m → effect (sch w.res) a (get s w) w.new = false := by
    intro via s w hg a ha m ho hq
    obtain ⟨hk, hkop, ⟨hd, hex⟩, hgs⟩ := pass_of sch get o cr rows q via s w hg
    have hop : get s w = none → w.op = cr := fun hn => by
      rcases hex with hx | hx
      · rw [hn] at hx; cases hx
      · exact hx
    exact no_effect _ o w.res cr (hwf w.res) q _ w hk hkop hop hd hgs a ha m ho hq
  refine ⟨p1, fun fn db db' hrun => ?_⟩
  obtain ⟨new, hL⟩ := do_within_authority e q fn db db' hrun
  refine ⟨new, hL, fun x hx a ha m ho hef => ?_⟩
  have hq : q.handler = some m := by
    by_contra hne
    have hp := (hL.2.2.2 x hx).2.1
    rw [he] at hp
    rw [p1 _ _ _ hp a ha m ho hne] at hef
    cases hef
  refine ⟨hq, ?_⟩
  obtain ⟨h, hh, hn, hs⟩ := mk.1 src q m hb hq
  exact ⟨h, hh, hn, fun h' hh' hn' => mk.2.2.1 h' hh' h hh (hn'.trans hn.symm), hs⟩

/-- Rule (item 4: the owner's path is unchanged): a request that is the owner of every Only action of the resource is
judged by z0 after L4b as a0 judged it. Actions outside Only keep their path for everyone: `only_effect_witness`
(`reopen`). -/
theorem owner_judge_unchanged (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) (cr : Nat)
    (rows : Stage St EW) (q : Req) (v : Option EW) (s : St) (w : EW)
    (hown : ∀ a ∈ (sch w.res).moves, ∀ m, o.act w.res a.name = some m → q.handler = some m) :
    guardedE sch get o cr rows q v s w = guarded0 sch get o cr rows q v s w := by
  have hg : guards (sch w.res) o w.res q (get s w) w = true := by
    refine List.all_eq_true.2 fun a ha => ?_
    cases hm : o.act w.res a.name with
    | none => rfl
    | some m => simp [hown a ha m hm]
  simp only [guardedE, guarded0, judge, fxStage, hg, ite_true]

/-! ## Witnesses and controls -/

/-- A chore (resource 6): field 0 `stage` (0 open, the Default; 1 doing; 2 closed), field 3 `ref`. -/
def close : Mv := ⟨10, some 0, some 2, [1], []⟩
def reopen : Mv := ⟨11, some 0, some 1, [2], []⟩
def start : Mv := ⟨12, some 0, some 1, [0], []⟩
/-- `rebase`: no Enum, Input `ref`. -/
def rebase : Mv := ⟨13, none, none, [], [3]⟩
/-- Unowned rivals (`no_new_check_leaks`): `shut` (close's To), `set` (a MoveAny of `stage`), `note` (Input `ref`). -/
def shut : Mv := ⟨14, some 0, some 2, [0], []⟩
def setA : Mv := ⟨16, some 0, none, [], []⟩
def note : Mv := ⟨15, none, none, [], [3]⟩
/-- `reset`: an Only action whose To is the Default (W1). -/
def reset : Mv := ⟨17, some 0, some 0, [2], []⟩

def mkSch (ms : List Mv) : Nat → Sch := fun r =>
  if r = 6 then ⟨ms, fun f => if f = 3 then 4 else 0, fun f => if f = 0 then [0, 1, 2] else []⟩
  else ⟨[], fun _ => 0, fun _ => []⟩

def sch1 : Nat → Sch := mkSch [close, reopen, start, rebase]

/-- `setO`: an Only(7) MoveAny of `stage` (its effect is any change of the field). -/
def setO : Mv := ⟨18, some 0, none, [], []⟩

/-- Only(7): the actions of a chore named 10 (close), 13 (rebase), 17 (reset), 18 (setO); `shut`, `set`, `note`,
`reopen`, `start` are not Only. No plain op is Only. -/
def oE : Only :=
  ⟨fun _ _ => none, fun r a => if r = 6 ∧ (a = 10 ∨ a = 13 ∨ a = 17 ∨ a = 18) then some 7 else none⟩

/-- The store: one record per resource, latest first. -/
abbrev WS := List (Nat × Rec)
def getW (s : WS) (w : EW) : Option Rec := s.lookup w.res

def allowE : Stage WS EW := fun _ _ _ _ => some true
/-- A row that refuses `reopen` (an action outside Only), allows the rest. -/
def denyReopen : Stage WS EW := fun _ _ s w => some (actD sch1 getW s w != some 11)

/-- A create of resource 4 whose Hook closes the chore through its Writer (a PATCH that derives close). -/
def x4 : EW := ⟨4, 1, [], none⟩
def pClose : EW := ⟨6, 2, [2, 0, 0, 0], none⟩

def wEng (rule : Req → Option EW → WS → EW → Bool) : Eng WS EW Nat where
  c := { scope := fun _ _ => true, rule := rule, hook := fun _ _ _ => true, strict := fun _ _ => true,
         apply := fun s w => (w.res, w.new) :: s, inner := fun _ w => if w = x4 then [pClose] else [] }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

def db (s : WS) : Db WS EW Nat := ⟨s, [], [], []⟩

def run1 (rule : Req → Option EW → WS → EW → Bool) (q : Req) (s : WS) (w : EW) :
    Option (Db WS EW Nat) :=
  (wEng rule).run q [fun _ => .write w] (db s)

/-- Op 1 is the create. -/
def zE (sch : Nat → Sch) := guardedE sch getW oE 1 allowE
def z0 (sch : Nat → Sch) := guarded0 sch getW oE 1 allowE
/-- The weaker reading (`wk`): StrictFault's stale step always open, a create sets any Input. -/
def zW (sch : Nat → Sch) (o : Only) :=
  judge [keyStage sch getW o, dStage sch getW 1, fxStage true sch getW o, allowE]

/-- A chore doing; a chore closed. -/
def sDo : WS := [(6, [1, 0, 0, 0])]
def sCl : WS := [(6, [2, 0, 0, 0])]

/-- Witness (L4b; the Go tests G19 to G24): the schema meets `New`; under allow-all, Alice (`As(alice)`, as her
route) cannot close a chore by PATCH, create one born closed, PATCH its `ref`, or close one through a Hook's Writer;
z0_flow's own write-back cannot close one; module 7's `AsModule` and `AsModuleFor` Dos close one, and its Hook-inner close commits,
an entry holding close's effect; Alice reopens a closed chore under allow-all (`reopen` is not Only), not under a row
that refuses it, and creates a chore at the Default with `ref` left empty. -/
theorem only_effect_witness :
    wf sch1 oE 1 ∧
    build reg 5 (.asPrin alice) = some qA ∧ send reg 5 (.writeBack 3) (.asModule flH) = some qF ∧
    run1 (zE sch1) qA sDo pClose = none ∧
    run1 (zE sch1) qA [] ⟨6, 1, [2, 0, 0, 0], none⟩ = none ∧
    run1 (zE sch1) qA sDo ⟨6, 2, [1, 0, 0, 5], none⟩ = none ∧
    run1 (zE sch1) qA sDo x4 = none ∧
    run1 (zE sch1) qF sDo pClose = none ∧
    (run1 (zE sch1) qM sDo pClose).isSome = true ∧
    (run1 (zE sch1) qMA sDo pClose).isSome = true ∧
    (run1 (zE sch1) qM sDo x4).map (fun d => d.log.map fun x => (x.1, x.2.2)) =
      some [(none, x4), (some x4, pClose)] ∧
    effect (sch1 6) close (getW sDo pClose) pClose.new = true ∧
    (run1 (zE sch1) qA sCl ⟨6, 2, [1, 0, 0, 0], none⟩).isSome = true ∧
    run1 (guardedE sch1 getW oE 1 denyReopen) qA sCl ⟨6, 2, [1, 0, 0, 0], none⟩ = none ∧
    (run1 (zE sch1) qA [] ⟨6, 1, [0, 0, 0], none⟩).isSome = true ∧
    (run1 (zE sch1) qM sDo ⟨6, 2, [1, 0, 0, 5], some 13⟩).isSome = true := by
  refine ⟨fun r => ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  by_cases h : r = 6
  · subst h; decide
  · simp only [wfRes, wfEdge, wfDflt, mkSch, sch1, h, ite_false]; simp

/-- Control (a0, the key guard alone; VERDICT-18-2d1 F1): E2, Alice's create born closed commits though `close` is
Only(7) and the create is not; E3, her PATCH of `ref` (rebase's Input, no Enum, never derived) commits; with an Only
MoveAny `setO`, her create at stage 1 (not the Default) commits. Each record holds the effect of an Only(7) action;
z0 after L4b refuses all three. -/
theorem key_only_leaks :
    (run1 (z0 sch1) qA [] ⟨6, 1, [2, 0, 0, 0], none⟩).isSome = true ∧
    effect (sch1 6) close none [2, 0, 0, 0] = true ∧
    (run1 (z0 sch1) qA sDo ⟨6, 2, [1, 0, 0, 5], none⟩).isSome = true ∧
    effect (sch1 6) rebase (some [1, 0, 0, 0]) [1, 0, 0, 5] = true ∧ qA.handler ≠ some 7 ∧
    (run1 (z0 (mkSch [setO, start])) qA [] ⟨6, 1, [1, 0, 0, 0], none⟩).isSome = true ∧
    effect (mkSch [setO, start] 6) setO none [1, 0, 0, 0] = true ∧
    run1 (zE (mkSch [setO, start])) qA [] ⟨6, 1, [1, 0, 0, 0], none⟩ = none := by
  decide

/-- Control (the effect check without `New`), each leak on the schema whose `¬ wfRes` it proves, each schema failing
one clause of `wfEdge` only and accepted by Go's `checkMoves`: an unowned `shut` (open to closed, close's To) is what
Alice's PATCH open to closed derives (`a.tgt ≠ b.tgt`); an unowned MoveAny `set` makes that PATCH too (`b.tgt ≠ none`);
an unowned `note` whose Input is `ref` lets her name it and change `ref` (the Input clause); with an Only MoveAny
`setO`, her PATCH open to doing derives the unowned `start` (`a.tgt ≠ none`). Each record holds an Only(7) effect. -/
theorem no_new_check_leaks :
    (run1 (zE (mkSch [shut, close])) qA [(6, [0, 0, 0, 0])] pClose).isSome = true ∧
    effect (mkSch [shut, close] 6) close (some [0, 0, 0, 0]) [2, 0, 0, 0] = true ∧
    ¬ wfRes (mkSch [shut, close] 6) oE 6 1 ∧
    (run1 (zE (mkSch [close, setA])) qA [(6, [0, 0, 0, 0])] pClose).isSome = true ∧
    effect (mkSch [close, setA] 6) close (some [0, 0, 0, 0]) [2, 0, 0, 0] = true ∧
    ¬ wfRes (mkSch [close, setA] 6) oE 6 1 ∧
    (run1 (zE (mkSch [rebase, note])) qA sDo ⟨6, 2, [1, 0, 0, 5], some 15⟩).isSome = true ∧
    effect (mkSch [rebase, note] 6) rebase (some [1, 0, 0, 0]) [1, 0, 0, 5] = true ∧
    ¬ wfRes (mkSch [rebase, note] 6) oE 6 1 ∧
    (run1 (zE (mkSch [start, setO])) qA [(6, [0, 0, 0, 0])] ⟨6, 2, [1, 0, 0, 0], none⟩).isSome = true ∧
    effect (mkSch [start, setO] 6) setO (some [0, 0, 0, 0]) [1, 0, 0, 0] = true ∧
    ¬ wfRes (mkSch [start, setO] 6) oE 6 1 := by
  decide

def sch3 : Nat → Sch := mkSch [close, reopen, reset]

/-- Only(7) as `oE`, and `{chore, create}` Only(7) too. -/
def oC : Only := ⟨fun r p => if r = 6 ∧ p = 1 then some 7 else none, oE.act⟩

/-- Control W1 (lead 2026-12-10): an Only(7) `reset` whose To is the Default. (a) The `New` check on edges alone
(`wfEdge`) passes with the create not Only, and Alice's create is born at reset's To; `wfDflt` refuses that schema.
(b) With `{chore, create}` Only(7) the schema meets `New`; Alice's create is refused, the module's passes. (c) Under
the weaker reading (StrictFault's stale step open) her PATCH from a stale value (9, no longer in the Enum) to the
Default commits, deriving no action; z0 refuses it. Each leaked record holds reset's effect. -/
theorem default_to_needs_create_only :
    wfEdge (sch3 6) oE 6 ∧ ¬ wfDflt (sch3 6) oE 6 1 ∧
    (run1 (zE sch3) qA [] ⟨6, 1, [0, 0, 0, 0], none⟩).isSome = true ∧
    effect (sch3 6) reset none [0, 0, 0, 0] = true ∧
    wfRes (sch3 6) oC 6 1 ∧
    run1 (guardedE sch3 getW oC 1 allowE) qA [] ⟨6, 1, [0, 0, 0, 0], none⟩ = none ∧
    (run1 (guardedE sch3 getW oC 1 allowE) qM [] ⟨6, 1, [0, 0, 0, 0], none⟩).isSome = true ∧
    (run1 (zW sch3 oC) qA [(6, [9, 0, 0, 0])] ⟨6, 2, [0, 0, 0, 0], none⟩).isSome = true ∧
    effect (sch3 6) reset (some [9, 0, 0, 0]) [0, 0, 0, 0] = true ∧
    run1 (guardedE sch3 getW oC 1 allowE) qA [(6, [9, 0, 0, 0])] ⟨6, 2, [0, 0, 0, 0], none⟩ = none := by
  decide

/-- Control W2 (lead 2026-12-10): under the Immutable-only reading a create sets any Input, so Alice's create of a
chore with `ref` 5 (rebase's Input; its Default is 4) commits, a record holding rebase's effect; z0 refuses it, and
lets her create with `ref` at its Default (4) or empty (absent); `ref` at 0, the zero value but not the Default, is
refused (review F5, lead: empty is absent or null, never the zero value); the module creates with any `ref`. -/
theorem create_input_needs_owner :
    (run1 (zW sch1 oE) qA [] ⟨6, 1, [0, 0, 0, 5], none⟩).isSome = true ∧
    effect (sch1 6) rebase none [0, 0, 0, 5] = true ∧
    run1 (zE sch1) qA [] ⟨6, 1, [0, 0, 0, 5], none⟩ = none ∧
    (run1 (zE sch1) qA [] ⟨6, 1, [0, 0, 0, 4], none⟩).isSome = true ∧
    (run1 (zE sch1) qA [] ⟨6, 1, [0, 0, 0], none⟩).isSome = true ∧
    run1 (zE sch1) qA [] ⟨6, 1, [0, 0, 0, 0], none⟩ = none ∧
    effect (sch1 6) rebase none [0, 0, 0, 0] = true ∧
    (run1 (zE sch1) qM [] ⟨6, 1, [0, 0, 0, 5], none⟩).isSome = true := by
  decide

/-- z0 without the 404 of `dStage`. -/
def noFour (sch : Nat → Sch) (o : Only) := judge [keyStage sch getW o, dStage' sch, fxStage false sch getW o, allowE]
where dStage' (sch : Nat → Sch) : Stage WS EW := fun _ _ s w =>
  if (derive (sch w.res) (getW s w) w).isSome then none else some false

/-- Control G27 (review F3): without the 404, under `oC` ({chore, create} Only), Alice's PATCH (op 2) of a missing
chore is judged as a create by no key and commits, born at reset's To; z0 answers 404. -/
theorem no_404_leaks :
    (run1 (noFour sch3 oC) qA [] ⟨6, 2, [0, 0, 0, 0], none⟩).isSome = true ∧
    effect (sch3 6) reset none [0, 0, 0, 0] = true ∧
    run1 (guardedE sch3 getW oC 1 allowE) qA [] ⟨6, 2, [0, 0, 0, 0], none⟩ = none := by
  decide

/-- Witness (review F4, F6; op 3 is PUT, op 5 restore): Alice's PUT that closes a chore, or changes `ref`, is refused;
her PUT that leaves `ref` out is judged on the record it stores (refused where `ref` held 5, passes where it held
nothing); a PUT of a missing chore is a 404 for her and for the module (no upsert); the module's PUT that closes passes;
her restore of a chore the module closed passes, judged against the stored (deleted) row. -/
theorem put_restore_witness :
    run1 (zE sch1) qA sDo ⟨6, 3, [2, 0, 0, 0], none⟩ = none ∧
    run1 (zE sch1) qA sDo ⟨6, 3, [1, 0, 0, 5], none⟩ = none ∧
    run1 (zE sch1) qA [(6, [1, 0, 0, 5])] ⟨6, 3, [1, 0, 0], none⟩ = none ∧
    (run1 (zE sch1) qA [(6, [1, 0, 0])] ⟨6, 3, [1, 0, 0], none⟩).isSome = true ∧
    run1 (zE sch1) qA [] ⟨6, 3, [1, 0, 0, 0], none⟩ = none ∧
    run1 (zE sch1) qM [] ⟨6, 3, [1, 0, 0, 0], none⟩ = none ∧
    (run1 (zE sch1) qM sDo ⟨6, 3, [2, 0, 0, 0], none⟩).isSome = true ∧
    (run1 (zE sch1) qA sCl ⟨6, 5, [2, 0, 0, 0], none⟩).isSome = true := by
  decide

/-- Close Only(7), rebase Only(8). -/
def oP : Only := ⟨fun _ _ => none, fun r a => if r = 6 ∧ a = 10 then some 7 else if r = 6 ∧ a = 13 then some 8 else none⟩

/-- Witness (review F8, a partial owner): module 7 owns close, not rebase; it closes a chore, but its PATCH of `ref`
and its create with `ref` 5 are refused (it is a non-owner for rebase's effects); its create with `ref` empty passes. -/
theorem partial_owner_witness :
    wfRes (sch1 6) oP 6 1 ∧
    (run1 (guardedE sch1 getW oP 1 allowE) qM sDo pClose).isSome = true ∧
    run1 (guardedE sch1 getW oP 1 allowE) qM sDo ⟨6, 2, [1, 0, 0, 5], none⟩ = none ∧
    run1 (guardedE sch1 getW oP 1 allowE) qM [] ⟨6, 1, [0, 0, 0, 5], none⟩ = none ∧
    (run1 (guardedE sch1 getW oP 1 allowE) qM [] ⟨6, 1, [0, 0, 0], none⟩).isSome = true := by
  decide

/-- Control (review D1, lead F5: null and the zero value are different values on every path): a stored chore whose
`ref` is null takes Alice's PATCH setting it to 0, and a chore whose `ref` the owner set to 0 takes her PUT leaving it
out (null). Read by value (`val`, null as 0, the weaker reading) both commit; each record holds rebase's effect; z0
refuses both. -/
theorem null_zero_differ :
    (run1 (zW sch1 oE) qA [(6, [1, 0, 0])] ⟨6, 2, [1, 0, 0, 0], none⟩).isSome = true ∧
    effect (sch1 6) rebase (some [1, 0, 0]) [1, 0, 0, 0] = true ∧
    run1 (zE sch1) qA [(6, [1, 0, 0])] ⟨6, 2, [1, 0, 0, 0], none⟩ = none ∧
    (run1 (zW sch1 oE) qA [(6, [1, 0, 0, 0])] ⟨6, 3, [1, 0, 0], none⟩).isSome = true ∧
    effect (sch1 6) rebase (some [1, 0, 0, 0]) [1, 0, 0] = true ∧
    run1 (zE sch1) qA [(6, [1, 0, 0, 0])] ⟨6, 3, [1, 0, 0], none⟩ = none := by
  decide

/-! ## L5 (18.27): the activate is Only, owned by core's route; the owner is a sum -/

/-- An Only entry's owner: a handler, or core's route (the assembly adds `{res, activate} ↦ route` for every Digest
resource: OpActivate alone makes the activate). -/
inductive Own
  | handler (n : Name)
  | route
deriving DecidableEq

/-- An owner as a name of L4b's `Only`: the route is 0, handler n is n + 1, so no handler is the route. -/
def Own.code : Own → Name
  | .route => 0
  | .handler n => n + 1

theorem Own.code_inj {a b : Own} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [Own.code]

/-- `model.Resource.Only` with owners of both kinds. -/
structure OnlyR where
  op : Nat → Nat → Option Own
  act : Nat → Nat → Option Own

/-- As L4b's `Only`, by `Own.code`. -/
def OnlyR.enc (o : OnlyR) : Only := ⟨fun r p => (o.op r p).map Own.code, fun r a => (o.act r a).map Own.code⟩

/-- L4b's `Only`: every owner a handler. -/
def OnlyR.lift (o : Only) : OnlyR := ⟨fun r p => (o.op r p).map .handler, fun r a => (o.act r a).map .handler⟩

/-- A write with its record's id and the core bit of its context's `actionMark` (engine/move.go:19), which names one
record (res, id); `none` when the context carries none. -/
structure RW where
  w : EW
  id : Nat
  mark : Option (Nat × Nat)
deriving DecidableEq

/-- The write is the route's: not a Hook's write (`runQueue` and `withoutChain` clear the mark), and the mark names this
write's own record (`named`, engine/move.go:26-32). -/
def routed (via : Option RW) (x : RW) : Bool := via.isNone && decide (x.mark = some (x.w.res, x.id))

/-- The owner the request is for this write: the route if the write is the route's, else its handler (`req.Handler`). -/
def ownerOf (q : Req) (via : Option RW) (x : RW) : Option Own :=
  if routed via x then some .route else q.handler.map .handler

/-- The request as the Only stages see it for this write. The rows see `q` itself: `req.Handler` stays as it was. -/
def view (q : Req) (via : Option RW) (x : RW) : Req := { q with handler := (ownerOf q via x).map Own.code }

/-- `req.Action`, on the old record of this write's own record. -/
def actR (sch : Nat → Sch) (get : St → RW → Option Rec) (s : St) (x : RW) : Option Nat :=
  (derive (sch x.w.res) (get s x) x.w).join

def keyStageR (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) : Stage St RW := fun q via s x =>
  onlyStage o.enc (fun y : RW => y.w.res) (fun y => y.w.op) (actR sch get s) (view q via x) via s x

def dStageR (sch : Nat → Sch) (get : St → RW → Option Rec) (cr : Nat) : Stage St RW := fun _ _ s x =>
  if (derive (sch x.w.res) (get s x) x.w).isSome && ((get s x).isSome || decide (x.w.op = cr)) then none
  else some false

def fxStageR (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) : Stage St RW := fun q via s x =>
  if guards (sch x.w.res) o.enc x.w.res (view q via x) (get s x) x.w then none else some false

/-- z0 after 18.27c: L4b's judge, the owner of each write `ownerOf`. -/
def guardedR (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat) (rows : Stage St RW) :
    Req → Option RW → St → RW → Bool :=
  judge [keyStageR sch get o, dStageR sch get cr, fxStageR sch get o, rows]

theorem pass_ofR (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat) (rows : Stage St RW)
    (q : Req) (via : Option RW) (s : St) (x : RW) (h : guardedR sch get o cr rows q via s x = true) :
    (∀ m, (derive (sch x.w.res) (get s x) x.w).join.bind (o.enc.act x.w.res) = some m →
      (view q via x).handler = some m) ∧
    (∀ m, o.enc.op x.w.res x.w.op = some m → (view q via x).handler = some m) ∧
    ((derive (sch x.w.res) (get s x) x.w).isSome = true ∧ ((get s x).isSome = true ∨ x.w.op = cr)) ∧
    guards (sch x.w.res) o.enc x.w.res (view q via x) (get s x) x.w = true := by
  simp only [guardedR, judge, keyStageR, onlyStage, dStageR, fxStageR] at h
  split at h
  · rename_i b hb
    split at hb
    · cases hb
    · cases hb; cases h
  · rename_i hk
    split at hk
    · rename_i hall
      refine ⟨fun m hm => ?_, fun m hm => ?_, ?_⟩
      · have := List.all_eq_true.1 hall m (by simp [owners, actR, hm])
        simpa using this
      · have := List.all_eq_true.1 hall m (by simp [owners, hm])
        simpa using this
      · split at h
        · rename_i b hb; split at hb
          · cases hb
          · cases hb; cases h
        · rename_i hd; split at hd
          · rename_i hd'
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd'
            refine ⟨hd', ?_⟩
            split at h
            · rename_i b hb; split at hb
              · cases hb
              · cases hb; cases h
            · rename_i hg; split at hg
              · assumption
              · cases hg
          · cases hd
    · cases hk

/-- Rule (L5, the owner as a sum): under `New` (`wf`, on owners of both kinds), for ANY rows, a write the judge lets
through, outer or a Hook's, leaves no record holding the effect of an Only action whose owner is not the one the
request is for this write (`ownerOf`). -/
theorem only_effect_r (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat) (rows : Stage St RW)
    (hwf : wf sch o.enc cr) (q : Req) (via : Option RW) (s : St) (x : RW)
    (hg : guardedR sch get o cr rows q via s x = true) (a : Mv) (ha : a ∈ (sch x.w.res).moves) (m : Own)
    (ho : o.act x.w.res a.name = some m) (hq : ownerOf q via x ≠ some m) :
    effect (sch x.w.res) a (get s x) x.w.new = false := by
  obtain ⟨hk, hkop, ⟨hd, hex⟩, hgs⟩ := pass_ofR sch get o cr rows q via s x hg
  have hop : get s x = none → x.w.op = cr := fun hn => by
    rcases hex with hx | hx
    · rw [hn] at hx; cases hx
    · exact hx
  refine no_effect _ o.enc x.w.res cr (hwf x.w.res) (view q via x) _ x.w hk hkop hop hd hgs a ha m.code
    (by simp [OnlyR.enc, ho]) ?_
  intro h
  simp only [view, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, hcm⟩ := h
  exact hq (by rw [hc, Own.code_inj hcm])

/-- Rule (L5, 18.27 S2: "the activate is Only, owned by core"): with `{res, activate} ↦ route` and `New`, for ANY rows,
the judge refuses every write that is not the route's (`routed`: a PATCH, a PUT, `Tx.Action` and OpMove, a flow
step's write, a create, a Hook's Writer on that record or on another) and leaves the record at the activate's To from
another value, or creates it there. -/
theorem activate_is_only (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat)
    (rows : Stage St RW) (hwf : wf sch o.enc cr) (q : Req) (via : Option RW) (s : St) (x : RW) (a : Mv)
    (ha : a ∈ (sch x.w.res).moves) (hr : o.act x.w.res a.name = some .route) (hn : routed via x = false)
    (hfx : effect (sch x.w.res) a (get s x) x.w.new = true) :
    guardedR sch get o cr rows q via s x = false := by
  rw [Bool.eq_false_iff]
  intro hg
  have h := only_effect_r sch get o cr rows hwf q via s x hg a ha .route hr (by simp [ownerOf, hn])
  rw [h] at hfx
  cases hfx

/-- A Hook's write is never the route's, whatever mark it carries (the parent's included): it does not inherit it. -/
theorem hook_write_not_routed (p x : RW) : routed (some p) x = false := rfl

/-- A mark that names another record than the write's makes no route owner. -/
theorem other_record_not_routed (via : Option RW) (x : RW) (h : x.mark ≠ some (x.w.res, x.id)) :
    routed via x = false := by
  simp [routed, h]

/-- How a write enters the engine, and the mark its context carries. -/
inductive Entry
  /-- A body's write: REST create, PUT, PATCH, delete, restore, a batch item, `z0.Do`'s Create/Update/Patch, a Hook's
  Writer, a flow step's write. It names no action. -/
  | body (w : EW) (id : Nat)
  /-- OpMove: `POST /{id}/{name}` and `Tx.Action(name)`; `withAction` names the action and never sets the core bit. -/
  | move (w : EW) (id : Nat)
  /-- OpActivate, `activatedAtCreate`, the probe's activate branch: the core bit on (res, id). -/
  | activate (w : EW) (id : Nat)
deriving DecidableEq

def Entry.rw : Entry → RW
  | .body w id => ⟨{ w with named := none }, id, none⟩
  | .move w id => ⟨w, id, none⟩
  | .activate w id => ⟨w, id, some (w.res, id)⟩

/-- Only OpActivate's write is the route's, and only as an outer write. -/
theorem routed_only_activate (e : Entry) (via : Option RW) (h : routed via e.rw = true) :
    via = none ∧ ∃ w id, e = .activate w id := by
  cases e <;> simp_all [Entry.rw, routed]

/-- Rule (L5, adversary H3(c): "OpMove never carries the route owner"): every entry that is not OpActivate, as an
outer write or a Hook's, is refused when it makes the route's action's effect. -/
theorem entry_not_activate_refused (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat)
    (rows : Stage St RW) (hwf : wf sch o.enc cr) (q : Req) (via : Option RW) (s : St) (e : Entry)
    (he : ∀ w id, e ≠ .activate w id) (a : Mv) (ha : a ∈ (sch e.rw.w.res).moves)
    (hr : o.act e.rw.w.res a.name = some .route) (hfx : effect (sch e.rw.w.res) a (get s e.rw) e.rw.w.new = true) :
    guardedR sch get o cr rows q via s e.rw = false := by
  have hn : routed via e.rw = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨-, w, id, rfl⟩ := routed_only_activate e via h
    exact he w id rfl
  exact activate_is_only sch get o cr rows hwf q via s e.rw a ha hr hn hfx

theorem route_of_owner {q : Req} {via : Option RW} {x : RW} (h : ownerOf q via x = some .route) :
    routed via x = true := by
  unfold ownerOf at h
  split at h
  · assumption
  · simp at h

/-- Rule (L5, a committed Do): every entry of a committed Do, fn's or a Hook's, whose record holds the effect of an
Only action of owner m was made for m: m is `ownerOf` that entry. For the route: the entry is an outer write whose
mark names its own record (`activate_by_route_do`); for a handler h: the Do's `Handler` is h (and by
`module_mark_unforgeable` the Do is h's). -/
theorem only_effect_do {H : Type} (e : Eng St RW H) (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR)
    (cr : Nat) (rows : Stage St RW) (q : Req) (hwf : wf sch o.enc cr)
    (he : ∀ via s x, e.c.rule q via s x = guardedR sch get o cr rows q via s x) :
    ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ y ∈ new, ∀ a ∈ (sch y.2.2.w.res).moves, ∀ m, o.act y.2.2.w.res a.name = some m →
        effect (sch y.2.2.w.res) a (get y.2.1 y.2.2) y.2.2.w.new = true → ownerOf q y.1 y.2.2 = some m := by
  intro fn db db' hrun
  obtain ⟨new, hL⟩ := do_within_authority e q fn db db' hrun
  refine ⟨new, hL, fun y hy a ha m ho hef => ?_⟩
  by_contra hne
  have hp := (hL.2.2.2 y hy).2.1
  rw [he] at hp
  rw [only_effect_r sch get o cr rows hwf q _ _ _ hp a ha m ho hne] at hef
  cases hef

theorem activate_by_route_do {H : Type} (e : Eng St RW H) (sch : Nat → Sch) (get : St → RW → Option Rec)
    (o : OnlyR) (cr : Nat) (rows : Stage St RW) (q : Req) (hwf : wf sch o.enc cr)
    (he : ∀ via s x, e.c.rule q via s x = guardedR sch get o cr rows q via s x) :
    ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ y ∈ new, ∀ a ∈ (sch y.2.2.w.res).moves, o.act y.2.2.w.res a.name = some .route →
        effect (sch y.2.2.w.res) a (get y.2.1 y.2.2) y.2.2.w.new = true →
        y.1 = none ∧ y.2.2.mark = some (y.2.2.w.res, y.2.2.id) := by
  intro fn db db' hrun
  obtain ⟨new, hL, hall⟩ := only_effect_do e sch get o cr rows q hwf he fn db db' hrun
  refine ⟨new, hL, fun y hy a ha hr hef => ?_⟩
  have h := route_of_owner (hall y hy a ha .route hr hef)
  simp only [routed, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  exact h

/-- The New rule 18.27c deletes (model/move.go:206-207, "another action of the activate's field leads to its To"),
derived from `wfEdge`: with `{res, activate} ↦ route` and no other action of the route, every other action of the
activate's field has a To, and not the activate's. Only :206-207 is derived: `a.tgt ≠ none` follows only when another
action shares the field, and From holding the Default is not touched, so :200-205 (Strict, the activate names its To,
From holds the Default) stay in New. -/
theorem wf_activate_same_to (sc : Sch) (o : OnlyR) (r cr : Nat) (hwf : wfRes sc o.enc r cr) (a : Mv)
    (ha : a ∈ sc.moves) (hr : o.act r a.name = some .route)
    (hone : ∀ b ∈ sc.moves, o.act r b.name = some .route → b.name = a.name) (b : Mv) (hb : b ∈ sc.moves)
    (hn : b.name ≠ a.name) (hf : a.field.isSome) (hbf : b.field = a.field) :
    a.tgt ≠ none ∧ b.tgt ≠ none ∧ b.tgt ≠ a.tgt := by
  have hne : o.enc.act r b.name ≠ o.enc.act r a.name := by
    simp only [OnlyR.enc, hr, Option.map_some]
    intro h
    obtain ⟨c, hc, hcc⟩ := Option.map_eq_some_iff.1 h
    have := Own.code_inj hcc
    subst this
    exact hn (hone b hb hc)
  have h := (hwf.1 a ha (by simp [OnlyR.enc, hr]) b hb hne).1 hf hbf.symm
  exact ⟨h.1, h.2.1, fun e => h.2.2 e.symm⟩

/-- The `{res, patch}` New rule (handlerFault: a handler's claim of the op every action's write carries): with
`{res, activate} ↦ route` and the write's op claimed by a handler h, the judge refuses every write that makes the
activate's effect, the route's own included: the activate could never run. -/
theorem op_claim_kills_activate (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat)
    (rows : Stage St RW) (hwf : wf sch o.enc cr) (q : Req) (via : Option RW) (s : St) (x : RW) (a : Mv)
    (ha : a ∈ (sch x.w.res).moves) (hr : o.act x.w.res a.name = some .route) (h : Name)
    (hp : o.op x.w.res x.w.op = some (.handler h)) (hfx : effect (sch x.w.res) a (get s x) x.w.new = true) :
    guardedR sch get o cr rows q via s x = false := by
  rw [Bool.eq_false_iff]
  intro hg
  have hown : ownerOf q via x = some .route := by
    by_contra hne
    rw [only_effect_r sch get o cr rows hwf q via s x hg a ha .route hr hne] at hfx
    cases hfx
  have hk := (pass_ofR sch get o cr rows q via s x hg).2.1 (Own.handler h).code (by simp [OnlyR.enc, hp])
  simp [view, hown, Own.code] at hk

/-- L4b's judge is the L5 judge on L4b's `Only` (every owner a handler), for every write that is not the route's:
`only_effect_by_handler` and every L4b witness hold of `guardedR` unchanged. -/
theorem lift_agrees (sch : Nat → Sch) (get : St → EW → Option Rec) (o : Only) (cr : Nat) (rows : Stage St EW)
    (q : Req) (via : Option RW) (s : St) (x : RW) (hn : routed via x = false) :
    guardedR sch (fun s y => get s y.w) (OnlyR.lift o) cr (fun q v s y => rows q (v.map RW.w) s y.w) q via s x =
      guardedE sch get o cr rows q (via.map RW.w) s x.w := by
  have hv : (view q via x).handler = q.handler.map (· + 1) := by
    cases hq : q.handler <;> simp [view, ownerOf, hn, hq, Own.code]
  have hc : ∀ k : Option Nat, (k.map Own.handler).map Own.code = k.map (· + 1) := by
    intro k; cases k <;> rfl
  have hd : ∀ m, decide ((view q via x).handler = some (m + 1)) = decide (q.handler = some m) := by
    intro m; rw [hv]; cases q.handler <;> simp
  have h1 : keyStageR sch (fun s y => get s y.w) (OnlyR.lift o) q via s x =
      keyStage sch get o q (via.map RW.w) s x.w := by
    have hl : ∀ l : List Nat, (l.map (· + 1)).all (fun m => decide ((view q via x).handler = some m)) =
        l.all (fun m => decide (q.handler = some m)) := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.all_cons, hd, ih]
    have ho : owners (OnlyR.lift o).enc (fun y : RW => y.w.res) (fun y => y.w.op)
        (actR sch (fun s y => get s y.w) s) x =
        (owners o EW.res EW.op (actD sch get s) x.w).map (· + 1) := by
      have ht : ∀ k : Option Nat, (k.map (· + 1)).toList = k.toList.map (· + 1) := by intro k; cases k <;> rfl
      simp only [owners, OnlyR.enc, OnlyR.lift, hc, actR, actD, List.map_append]
      cases (derive (sch x.w.res) (get s x.w) x.w).join <;> simp [ht]
    simp only [keyStageR, keyStage, onlyStage, ho, hl]
  have h3 : fxStageR sch (fun s y => get s y.w) (OnlyR.lift o) q via s x =
      fxStage false sch get o q (via.map RW.w) s x.w := by
    have hg : guards (sch x.w.res) (OnlyR.lift o).enc x.w.res (view q via x) (get s x.w) x.w =
        guards (sch x.w.res) o x.w.res q (get s x.w) x.w := by
      unfold guards guardsWith
      congr 1
      funext a
      simp only [OnlyR.enc, OnlyR.lift, hc]
      cases o.act x.w.res a.name with
      | none => rfl
      | some m => simp only [Option.map_some, hd]
    simp only [fxStageR, fxStage, hg]
  simp only [guardedR, guardedE, judge, h1, h3]
  rfl

/-! ### L5 witnesses and controls: a key (resource 9) -/

/-- A key: field 0 `status` (0 pending, the Default; 1 active; 2 revoked), field 1 `name`. `mvActivate` pending to
active (the Digest's activate); `mvRevoke` active to revoked. -/
def mvActivate : Mv := ⟨20, some 0, some 1, [0], []⟩
def mvRevoke : Mv := ⟨21, some 0, some 2, [1], []⟩

def schK : Nat → Sch := fun r =>
  if r = 9 then ⟨[mvActivate, mvRevoke], fun _ => 0, fun f => if f = 0 then [0, 1, 2] else []⟩
  else ⟨[], fun _ => 0, fun _ => []⟩

/-- The assembly's entry `{key, activate} ↦ route`. -/
def oK : OnlyR := ⟨fun _ _ => none, fun r a => if r = 9 ∧ a = 20 then some .route else none⟩
/-- The control: no entry. -/
def oK0 : OnlyR := ⟨fun _ _ => none, fun _ _ => none⟩
/-- The entry, and module 7 claiming `{key, patch}` (op 2). -/
def oKP : OnlyR := ⟨fun r p => if r = 9 ∧ p = 2 then some (.handler 7) else none, oK.act⟩

/-- The store: a record per (resource, id), latest first. -/
abbrev KS := List ((Nat × Nat) × Rec)
def getK (s : KS) (x : RW) : Option Rec := s.lookup (x.w.res, x.id)

def allowR : Stage KS RW := fun _ _ _ _ => some true

/-- Op 1 is the create, 2 PATCH, 3 PUT. -/
def zK (o : OnlyR) := guardedR schK getK o 1 allowR

def kEng (o : OnlyR) (inner : KS → RW → List RW) : Eng KS RW Nat where
  c := { scope := fun _ _ => true, rule := zK o, hook := fun _ _ _ => true, strict := fun _ _ => true,
         apply := fun s x => ((x.w.res, x.id), x.w.new) :: s, inner := inner }
  depth := 4
  hs := [0]
  sel := fun _ _ => true

def runK (o : OnlyR) (inner : KS → RW → List RW) (q : Req) (s : KS) (xs : List RW) : Option (Db KS RW Nat) :=
  (kEng o inner).run q (xs.map fun x _ => .write x) ⟨s, [], [], []⟩

def noInner : KS → RW → List RW := fun _ _ => []

/-- Keys 1 and 2, both pending. -/
def sPend : KS := [((9, 1), [0, 0]), ((9, 2), [0, 0])]

/-- OpActivate of key 1; Alice's PATCH and PUT of key 1 to active; `Tx.Action(activate)` (OpMove) on key 1. -/
def actK1 : Entry := .activate ⟨9, 2, [1, 0], some 20⟩ 1
def patchK1 : Entry := .body ⟨9, 2, [1, 0], none⟩ 1
def putK1 : Entry := .body ⟨9, 3, [1, 0], none⟩ 1
def moveK1 : Entry := .move ⟨9, 2, [1, 0], some 20⟩ 1

/-- The activate of key 1, whose Hook's Writer patches key 2 to active, with mark `mk` (the parent's (9, 1), its
own (9, 2), or none). -/
def hookOther (mk : Option (Nat × Nat)) : KS → RW → List RW := fun _ x =>
  if x = actK1.rw then [⟨⟨9, 2, [1, 0], none⟩, 2, mk⟩] else []

/-- Alice's PATCH of key 1's name, whose Hook's Writer activates key 1 with a mark on key 1. -/
def nameK1 : Entry := .body ⟨9, 2, [0, 5], none⟩ 1
def hookSame : KS → RW → List RW := fun _ x =>
  if x = nameK1.rw then [⟨⟨9, 2, [1, 5], none⟩, 1, some (9, 1)⟩] else []

/-- Witness (L5, the Go tests of 18.27c S2): the schema meets `New`; under allow-all Alice's OpActivate of key 1
commits, and her create of key 3 then its activate (`activatedAtCreate`) commit; a write holding the activate's
effect is refused when it is Alice's PATCH, her PUT, her `Tx.Action(activate)` (OpMove), module 7's PATCH, a flow
step's PATCH, her create born active, a write whose mark names another record, the activate's Hook's Writer on key 2
(with the parent's mark, its own, or none), and her PATCH of the name whose Hook's Writer activates key 1; Alice
revokes an active key (revoke is not Only). -/
theorem activate_is_only_witness :
    wf schK oK.enc 1 ∧
    effect (schK 9) mvActivate (some [0, 0]) [1, 0] = true ∧
    (runK oK noInner qA sPend [actK1.rw]).isSome = true ∧
    (runK oK noInner qA [] [(Entry.body ⟨9, 1, [0, 0], none⟩ 3).rw, (Entry.activate ⟨9, 2, [1, 0], some 20⟩ 3).rw]).isSome
      = true ∧
    runK oK noInner qA sPend [patchK1.rw] = none ∧
    runK oK noInner qA sPend [putK1.rw] = none ∧
    runK oK noInner qA sPend [moveK1.rw] = none ∧
    runK oK noInner qM sPend [patchK1.rw] = none ∧
    runK oK noInner qF sPend [patchK1.rw] = none ∧
    runK oK noInner qA [] [(Entry.body ⟨9, 1, [1, 0], none⟩ 3).rw] = none ∧
    runK oK noInner qA sPend [⟨⟨9, 2, [1, 0], some 20⟩, 2, some (9, 1)⟩] = none ∧
    runK oK (hookOther (some (9, 1))) qA sPend [actK1.rw] = none ∧
    runK oK (hookOther (some (9, 2))) qA sPend [actK1.rw] = none ∧
    runK oK (hookOther none) qA sPend [actK1.rw] = none ∧
    runK oK hookSame qA sPend [nameK1.rw] = none ∧
    (runK oK noInner qA [((9, 1), [1, 0])] [(Entry.body ⟨9, 2, [2, 0], none⟩ 1).rw]).isSome = true := by
  refine ⟨fun r => ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  by_cases h : r = 9
  · subst h; decide
  · simp only [wfRes, wfEdge, wfDflt, schK, h, ite_false]; simp

/-- Control (L5, adversary H3; the digest is put by the route's write alone: `give` after OpActivate and
`activatedAtCreate`; a write that is no create or activate stores no digest, `SecretDigest.digest_nested_none` with
`stored_was_shown`, while `activate_makes_active` is the route's half): without the entry, Alice's PATCH of a
pending key to active commits, a record holding the activate's effect from a write that is not the route's, so an
active key with no digest; with the entry it is refused. -/
theorem no_entry_leaks :
    wf schK oK0.enc 1 ∧
    (runK oK0 noInner qA sPend [patchK1.rw]).isSome = true ∧
    effect (schK 9) mvActivate (getK sPend patchK1.rw) patchK1.rw.w.new = true ∧
    routed none patchK1.rw = false ∧
    runK oK noInner qA sPend [patchK1.rw] = none := by
  refine ⟨fun r => ?_, by decide, by decide, by decide, by decide⟩
  by_cases h : r = 9
  · subst h; decide
  · simp only [wfRes, wfEdge, wfDflt, schK, h, ite_false]; simp

/-- Control (the `{res, patch}` rule): with module 7 claiming `{key, patch}` the schema still meets `wfRes`, and the
route's own activate is refused for Alice and for the module: the key could never be activated. -/
theorem patch_claim_witness :
    wf schK oKP.enc 1 ∧
    runK oKP noInner qA sPend [actK1.rw] = none ∧
    runK oKP noInner qM sPend [actK1.rw] = none := by
  refine ⟨fun r => ?_, by decide, by decide⟩
  by_cases h : r = 9
  · subst h; decide
  · simp only [wfRes, wfEdge, wfDflt, schK, h, ite_false]; simp

/-- An unowned `restore` from revoked to active (the activate's To) and an unowned MoveAny `setS` of `status`. -/
def mvRestore : Mv := ⟨22, some 0, some 1, [2], []⟩
def mvSetS : Mv := ⟨23, some 0, none, [], []⟩

/-- The key with other moves. -/
def withK (ms : List Mv) : Nat → Sch := fun r =>
  if r = 9 then ⟨ms, fun _ => 0, fun f => if f = 0 then [0, 1, 2] else []⟩ else ⟨[], fun _ => 0, fun _ => []⟩

def runKS (sch : Nat → Sch) (o : OnlyR) (q : Req) (s : KS) (xs : List RW) : Option (Db KS RW Nat) :=
  ({ (kEng o noInner) with c := { (kEng o noInner).c with rule := guardedR sch getK o 1 allowR } } : Eng KS RW Nat).run
    q (xs.map fun x _ => .write x) ⟨s, [], [], []⟩

/-- Witness and control of `wf_activate_same_to`: the key's schema meets `wfRes` with the entry (`revoke` leads
elsewhere); adding `restore` (the same To) or `setS` (no To) fails it, and without `wfRes` Alice's PATCH of a revoked
key to active, or of a pending key to active, derives the unowned action and commits, a record holding the activate's
effect. -/
theorem same_to_witness :
    wfRes (schK 9) oK.enc 9 1 ∧
    ¬ wfRes ⟨[mvActivate, mvRevoke, mvRestore], fun _ => 0, fun f => if f = 0 then [0, 1, 2] else []⟩ oK.enc 9 1 ∧
    ¬ wfRes ⟨[mvActivate, mvSetS], fun _ => 0, fun f => if f = 0 then [0, 1, 2] else []⟩ oK.enc 9 1 ∧
    runK oK noInner qA [((9, 1), [2, 0])] [(Entry.body ⟨9, 2, [1, 0], none⟩ 1).rw] = none ∧
    (runKS (withK [mvActivate, mvRevoke, mvRestore]) oK qA [((9, 1), [2, 0])]
      [(Entry.body ⟨9, 2, [1, 0], none⟩ 1).rw]).isSome = true ∧
    (runKS (withK [mvActivate, mvSetS]) oK qA [((9, 1), [2, 0])]
      [(Entry.body ⟨9, 2, [1, 0], none⟩ 1).rw]).isSome = true ∧
    runKS (withK [mvActivate, mvSetS]) oK qA sPend [patchK1.rw] = none ∧
    effect (schK 9) mvActivate (some [2, 0]) [1, 0] = true := by
  decide

end Z0laws.OnlyEffect

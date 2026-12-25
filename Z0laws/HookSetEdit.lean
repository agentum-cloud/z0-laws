import Mathlib.Tactic

/-!
# HookSetEdit: a HookSet field is no edit of the request (18.2d-1 L4c)

Calvin's ruling (2026-12-10, option D). The engine asks the rows of a write once for its action; when the record the
write leaves also changes another field, it asks them again for a plain patch ("the move and another edit": z0's
`admits`, internal/engine/policy.go, with `edits`, internal/engine/move.go). From now on a HookSet field is never
counted as such an edit: no request body can write one (`checkGenerated`, internal/engine/prepare.go, refuses it), and
only the resource's Hook gives it a value. So an action whose Hook changes a HookSet field is judged by the action's
rows alone.

What the laws said before: no law modelled which fields count. `Actions.pipe` asks the rule once, with the derived
action; `ScopeRefusal.Challenge` takes the asks of a write as a given list; `Replay` records one name per ask ("a move
that carries another edit asks its rule twice"). None reads the fields a write changes to build its asks.

Model.
* A record is a value or null (`none`) per field. A resource (`Res`) is its declared fields and which are HookSet. An
  action (`Mv`, `model.Move`) is a name, its Enum field (`none`: an action of no Enum) and its Input; `outside` is a
  field that is neither. The action of a write is given (named by the route or derived): only how its asks are built
  is modelled.
* `edits r skip m o n` is `edits` with the fields `skip` leaves out of the count: the declared fields outside `m` that
  `o` and `n` differ in. z0 is `skip = r.hookSet`; the engine before L4c is `skip = fun _ => false`.
* `asks`: the action, then the plain patch when `edits` is not empty. The rows (`Rule`) are ANY function of the ask and
  the old and new record; the write passes when every ask is allowed.
* A write (`Wr`): create or not, the stored record (all null for a create), the client's body (`none`: a field not
  named; `some v`: named with `v`, `none` being null). `genOk` is `checkGenerated` on HookSet fields: on a create any
  value is refused, else a value other than the stored one (a replace may repeat what a get showed). `merged` is the
  patch merge (a replace keeps an omitted HookSet field as stored, `keepSecrets`: the same on HookSet fields). The Hook
  is ANY function of the old record and the merged one (`none`: its refusal).
* `write`: `genOk` (400 generated), the Hook (400 invalid), the asks (403), as z0 orders them for these three.

Laws.
* `action_alone_iff` (z0): a write's asks are its action's alone iff every field outside the action that it changes is
  HookSet. `plain_rows_play_no_part`: so two rule sets that agree on the action answer every such write alike, whatever
  their plain rows say.
* `plain_edit_asked`: a committed write that changed a field that is not HookSet, outside the action, was allowed by
  the plain rows too (the converse: nothing but HookSet is dropped).
* `body_hookset_refused`: a body that names a HookSet field (any value on a create, another value than the stored one
  otherwise) is refused with 400 generated, whatever the rows and the Hook. `hookset_change_is_hooks`: so on a
  committed write the request's merged record holds every HookSet field as stored: a HookSet change is the Hook's.
Controls.
* `count_hookset_refuses`: counting HookSet fields (the engine before L4c) refuses a write that the action's rows allow
  when its Hook re-seals a HookSet field outside the action; z0 accepts it.
* `drop_plain_leaks`: dropping a field that is NOT HookSet from the count (any `skip` true on it) lets a body the
  client may send edit that field under the action's rows alone; z0 asks the plain rows and refuses. That is the leak
  the rule exists to stop.
* `nogen_leaks`: skipping HookSet is sound only because `genOk` refuses a body that names one. Without it (`writeNoGen`),
  a body that sets a HookSet field outside the action passes on the action's rows alone; z0 answers 400 generated.
* Witness `rewrap_witness` (on `chest`, `rewrap` of no Enum and no Input, a Hook that re-seals `seal`): every
  hypothesis above holds of a concrete write; the Go tests below each map to one conjunct.

The world the Go must make true (the Go tests).
H1. An action whose Hook changes a HookSet field (and no other field outside the action) passes on the action's row
    with no patch row: `rewrap_witness` (1), `count_hookset_refuses`.
H2. A body naming the HookSet field with another value is 400 generated, on a patch, a replace, a batch item and a
    create (any value): `rewrap_witness` (5, 7), `body_hookset_refused`; a replace repeating the stored value passes (6).
    The action route refuses a body member that is not an Input before (OpMove): `POST /{id}/rewrap {"seal":8}` is 400
    unknown_field; 400 generated only when the HookSet field is an Input of the action. A PUT that omits a HookSet field
    with a Default, its stored value not the Default, is 200 with the value kept (`merged`; the Go must check the body
    before the Default is filled in, as PrepareCreate does).
H3. An action that changes a plain field still asks the patch rows: `rewrap_witness` (3, 4), `plain_edit_asked`.
H4. `checkGenerated` runs on the body on every path that carries one, before the Hook: REST create, patch, replace,
    batch item, the action route, a Hook's Writer Create/Update/Patch (naming another record's HookSet field with a new
    value fails the outer write) and z0.Do Create/Update/Patch (an error); `edits` reads the record after the Hook.
    Both are assumptions of `write`; `nogen_leaks` shows what the first one carries.
Trust: the Hook is ANY function of the stored and merged records, so a Hook that copies a request value (an Input, say)
into a HookSet field makes that value writable under the action's rows alone. The law holds of that; the HookSet docs
must say the Hook owns that choice.
Not modelled: Generated fields (the database's, kept as stored by `keepSecrets`), a Digest field and its hint, the
scope check of the asks (`ScopeRefusal.Challenge`), the scopes the rows return.

P10 (18.27c, round table 81 §3; Calvin 2026-12-10, Q5): a field-list row reads the changed set `edits` gives, on a
plain PATCH (an action of no Enum and no Input) and on an action's plain ask alike. `writeL` is `write` whose rows
(`LRule`) answer from the changed set a reader `chg` gives; `zl` reads `edits`, `changedAll` is the reading before.
* `p10_reads`: the set holds exactly the changed declared fields that are not HookSet, not the action's field and
  not its Input. `p10_list_sound`: a committed write that changed a field that is not HookSet, outside the action,
  passed a field-list row only if the row lists it. `p10_hook_unread`: what the Hook writes into HookSet fields, the
  action's field or its Input never changes the set.
* Controls: `drop_plain_leaks` and `drop_plain_leaks_list` (H11: the skip is exactly HookSet; another action's Input
  is outside this action and is read). Witnesses `p10_witness`, `p10_input_witness` (the action's Input unread).
H5. A row allowing `patch` of `[name]`: a PATCH of `name` whose Hook sets a HookSet field is 200 (403 before); an
    action whose write also edits `name` passes it, the action's own field unread (403 before); a PATCH of another
    field is 403. `p10_witness`.
H6. A Hook of action m1 that sets an Input of another action m2 still makes the plain ask, which reads that field.
    `drop_plain_leaks_list`.
-/

namespace Z0laws.HookSetEdit

/-- A record: a value or null (`none`) per field. -/
abbrev Rec (F V : Type) := F → Option V

/-- A resource: its declared fields and which are HookSet. -/
structure Res (F : Type) where
  fields : List F
  hookSet : F → Bool

/-- An action (`model.Move`): its name, its Enum field (`none`: an action of no Enum), its Input. -/
structure Mv (F : Type) where
  name : String
  field : Option F
  input : List F

variable {F V : Type} [DecidableEq F] [DecidableEq V]

/-- A field outside the action: neither its Enum field nor one of its Input. -/
def Mv.outside (m : Mv F) (f : F) : Bool := decide (m.field ≠ some f) && decide (f ∉ m.input)

/-- `edits` with the fields `skip` leaves out: the declared fields outside `m` that `o` and `n` differ in. -/
def edits (r : Res F) (skip : F → Bool) (m : Mv F) (o n : Rec F V) : List F :=
  r.fields.filter fun f => m.outside f && !skip f && decide (o f ≠ n f)

/-- One ask of the rows: the action, or the plain patch. -/
inductive Ask | act (name : String) | plain
  deriving DecidableEq

/-- The asks of a write of action `m` from `o` to `n`: the action, then the plain patch when another edit is counted. -/
def asks (r : Res F) (skip : F → Bool) (m : Mv F) (o n : Rec F V) : List Ask :=
  .act m.name :: (if (edits r skip m o n).isEmpty then [] else [.plain])

/-- A write: create or not, the stored record (all null for a create), the client's body (`none`: not named). -/
structure Wr (F V : Type) where
  create : Bool
  old : Rec F V
  body : F → Option (Option V)

/-- `checkGenerated` on the HookSet fields: named on a create, or named with another value than the stored one. -/
def genOk (r : Res F) (w : Wr F V) : Bool :=
  r.fields.all fun f => !r.hookSet f || match w.body f with
    | none => true
    | some v => !w.create && decide (v = w.old f)

/-- The record the request makes before the Hook: the body merged over the stored record. -/
def merged (w : Wr F V) : Rec F V := fun f => (w.body f).getD (w.old f)

/-- The Hook: from the stored record and the merged one, the record to write, or its refusal. -/
abbrev Hook (F V : Type) := Rec F V → Rec F V → Option (Rec F V)
/-- The rows: ANY answer per ask, old and new record. -/
abbrev Rule (F V : Type) := Ask → Rec F V → Rec F V → Bool

inductive Out (F V : Type) | generated | invalid | forbidden | ok (n : Rec F V)

inductive Tag | generated | invalid | forbidden | ok
  deriving DecidableEq

def Out.tag : Out F V → Tag
  | .generated => .generated
  | .invalid => .invalid
  | .forbidden => .forbidden
  | .ok _ => .ok

/-- A write of action `m`, the fields `skip` left out of the count. -/
def write (r : Res F) (skip : F → Bool) (rule : Rule F V) (hook : Hook F V) (m : Mv F) (w : Wr F V) : Out F V :=
  if !genOk r w then .generated else
  match hook w.old (merged w) with
  | none => .invalid
  | some n => if (asks r skip m w.old n).all (fun a => rule a w.old n) then .ok n else .forbidden

/-- z0 (L4c): HookSet fields are not counted. -/
def zw (r : Res F) : Rule F V → Hook F V → Mv F → Wr F V → Out F V := write r r.hookSet

/-! ## Laws -/

theorem asks_eq (r : Res F) (skip : F → Bool) (m : Mv F) (o n : Rec F V) :
    asks r skip m o n = [.act m.name] ↔ ∀ f ∈ r.fields, m.outside f = true → o f ≠ n f → skip f = true := by
  unfold asks edits
  split_ifs with h
  · simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, not_and] at h
    simp only [true_iff]
    intro f hf ho hd
    by_contra hs
    exact h f hf ⟨ho, by simpa using hs⟩ hd
  · simp only [List.cons.injEq, reduceCtorEq, and_false, false_iff, not_forall]
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, not_forall, not_not] at h
    obtain ⟨f, hf, ⟨ho, hs⟩, hd⟩ := h
    exact ⟨f, hf, ho, hd, by simp [hs]⟩

/-- **action_alone_iff.** Under z0 a write's asks are its action's alone iff every field outside the action that it
changes is HookSet. -/
theorem action_alone_iff (r : Res F) (m : Mv F) (o n : Rec F V) :
    asks r r.hookSet m o n = [.act m.name] ↔
      ∀ f ∈ r.fields, m.outside f = true → o f ≠ n f → r.hookSet f = true :=
  asks_eq r r.hookSet m o n

/-- **plain_rows_play_no_part.** Two rule sets that agree on the action answer alike every write whose Hook changes,
outside the action, HookSet fields only: such a write is judged by the action's rows alone. -/
theorem plain_rows_play_no_part (r : Res F) (rule rule' : Rule F V) (hook : Hook F V) (m : Mv F) (w : Wr F V)
    (hagree : ∀ o n, rule (.act m.name) o n = rule' (.act m.name) o n)
    (hset : ∀ n, hook w.old (merged w) = some n →
      ∀ f ∈ r.fields, m.outside f = true → w.old f ≠ n f → r.hookSet f = true) :
    zw r rule hook m w = zw r rule' hook m w := by
  unfold zw write
  split_ifs with hg
  · rfl
  · split
    · rfl
    · rename_i n hn
      rw [(action_alone_iff r m w.old n).2 (hset n hn)]
      simp [hagree]

theorem write_ok {r : Res F} {skip : F → Bool} {rule : Rule F V} {hook : Hook F V} {m : Mv F} {w : Wr F V}
    {n : Rec F V} (h : write r skip rule hook m w = .ok n) :
    genOk r w = true ∧ hook w.old (merged w) = some n ∧ ∀ a ∈ asks r skip m w.old n, rule a w.old n = true := by
  unfold write at h
  split_ifs at h with hg
  split at h
  · cases h
  · rename_i n' hn
    split_ifs at h with ha
    cases h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hg
    exact ⟨hg, hn, by simpa using ha⟩

/-- **plain_edit_asked.** A committed z0 write that changed a field outside the action that is not HookSet was allowed
by the plain rows too: nothing but HookSet is left out of the count. -/
theorem plain_edit_asked {r : Res F} {rule : Rule F V} {hook : Hook F V} {m : Mv F} {w : Wr F V} {n : Rec F V}
    (h : zw r rule hook m w = .ok n) {f : F} (hf : f ∈ r.fields) (hh : r.hookSet f = false)
    (ho : m.outside f = true) (hd : w.old f ≠ n f) :
    rule .plain w.old n = true ∧ rule (.act m.name) w.old n = true := by
  obtain ⟨-, -, ha⟩ := write_ok h
  have hne : (edits r r.hookSet m w.old n).isEmpty = false := by
    simp only [edits, List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff, not_forall]
    exact ⟨f, hf, by simp [ho, hh, hd]⟩
  refine ⟨ha _ ?_, ha _ ?_⟩ <;> simp [asks, hne]

/-- **body_hookset_refused.** A body that names a HookSet field, with any value on a create or another value than the
stored one otherwise, is refused as generated, whatever the rows, the Hook, the action and the count. -/
theorem body_hookset_refused (r : Res F) (skip : F → Bool) (rule : Rule F V) (hook : Hook F V) (m : Mv F)
    (w : Wr F V) {f : F} (hf : f ∈ r.fields) (hh : r.hookSet f = true) {v : Option V} (hb : w.body f = some v)
    (hc : w.create = true ∨ v ≠ w.old f) :
    genOk r w = false ∧ write r skip rule hook m w = .generated := by
  have hg : genOk r w = false := by
    simp only [genOk, List.all_eq_false]
    refine ⟨f, hf, ?_⟩
    rcases hc with hc | hc <;> simp [hh, hb, hc]
  exact ⟨hg, by simp [write, hg]⟩

/-- **hookset_change_is_hooks.** On a committed write the request's merged record holds every HookSet field as
stored: a HookSet field the written record changed was changed by the Hook. -/
theorem hookset_change_is_hooks {r : Res F} {skip : F → Bool} {rule : Rule F V} {hook : Hook F V} {m : Mv F}
    {w : Wr F V} {n : Rec F V} (h : write r skip rule hook m w = .ok n) {f : F} (hf : f ∈ r.fields)
    (hh : r.hookSet f = true) : merged w f = w.old f := by
  obtain ⟨hg, -, -⟩ := write_ok h
  simp only [genOk, List.all_eq_true] at hg
  have := hg f hf
  simp only [merged]
  cases hb : w.body f with
  | none => rfl
  | some v => simp_all

/-! ## Controls -/

/-- The rows of the controls: the action's rows allow, the patch rows deny. -/
def actOnly : Rule F V := fun a _ _ => match a with | .act _ => true | .plain => false

/-- The write of the controls: no body, the stored record all null. -/
def blank : Wr F V := ⟨false, fun _ => none, fun _ => none⟩

/-- A Hook that sets `f` to `v` and keeps the rest. -/
def sets (f : F) (v : V) : Hook F V := fun _ p => some fun g => if g = f then some v else p g

/-- **count_hookset_refuses.** Counting HookSet fields (the engine before L4c): a write whose Hook sets a HookSet field
outside the action, the action's rows allowing, is refused; z0 accepts it. -/
theorem count_hookset_refuses (r : Res F) (m : Mv F) {f : F} (hf : f ∈ r.fields) (hh : r.hookSet f = true)
    (ho : m.outside f = true) (v : V) :
    (write r (fun _ => false) actOnly (sets f v) m (blank : Wr F V)).tag = .forbidden ∧
      (zw r actOnly (sets f v) m (blank : Wr F V)).tag = .ok := by
  have hg : genOk r (⟨false, fun _ => none, fun _ => none⟩ : Wr F V) = true := by simp [genOk]
  have h1 : (edits r (fun _ => false) m (fun _ => none) (fun g => if g = f then some v else none)).isEmpty = false := by
    simp only [edits, List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff, not_forall]
    exact ⟨f, hf, by simp [ho]⟩
  have h2 : (edits r r.hookSet m (fun _ => none) (fun g => if g = f then some v else (none : Option V))).isEmpty
      = true := by
    simp only [edits, List.isEmpty_iff, List.filter_eq_nil_iff]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hh]
  constructor
  · simp [write, hg, sets, merged, blank, asks, h1, actOnly, Out.tag]
  · simp [zw, write, hg, sets, merged, blank, asks, h2, actOnly, Out.tag]

/-- **drop_plain_leaks.** Dropping from the count a field that is NOT HookSet (any `skip` true on it): a body the
client may send (`genOk`) edits that field and passes on the action's rows alone; z0 asks the patch rows and refuses. -/
theorem drop_plain_leaks (r : Res F) (skip : F → Bool) (m : Mv F) {f : F} (hf : f ∈ r.fields)
    (hh : r.hookSet f = false) (hs : skip f = true) (ho : m.outside f = true) (v : V) :
    let w : Wr F V := ⟨false, fun _ => none, fun g => if g = f then some (some v) else none⟩
    genOk r w = true ∧ (write r skip actOnly (fun _ p => some p) m w).tag = .ok ∧
      (zw r actOnly (fun _ p => some p) m w).tag = .forbidden := by
  intro w
  have hg : genOk r w = true := by
    simp only [genOk, List.all_eq_true, w]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hh]
  have hm : merged w = fun g => if g = f then some v else none := by
    funext g; by_cases hgf : g = f <;> simp [merged, w, hgf]
  have h1 : (edits r skip m w.old (merged w)).isEmpty = true := by
    simp only [edits, List.isEmpty_iff, List.filter_eq_nil_iff, hm, w]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hs]
  have h2 : (edits r r.hookSet m w.old (merged w)).isEmpty = false := by
    simp only [edits, List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff, not_forall, hm, w]
    exact ⟨f, hf, by simp [ho, hh]⟩
  refine ⟨hg, ?_, ?_⟩
  · simp [write, hg, asks, h1, actOnly, Out.tag]
  · simp [zw, write, hg, asks, h2, actOnly, Out.tag]

/-- `write` without `genOk`: the control of `nogen_leaks`. -/
def writeNoGen (r : Res F) (skip : F → Bool) (rule : Rule F V) (hook : Hook F V) (m : Mv F) (w : Wr F V) :
    Out F V :=
  match hook w.old (merged w) with
  | none => .invalid
  | some n => if (asks r skip m w.old n).all (fun a => rule a w.old n) then .ok n else .forbidden

/-- **nogen_leaks.** Skipping HookSet is sound only with `genOk`: without it, a body that sets a HookSet field outside
the action to a new value passes on the action's rows alone, HookSet still skipped; z0 answers 400 generated. -/
theorem nogen_leaks (r : Res F) (m : Mv F) {f : F} (hf : f ∈ r.fields) (hh : r.hookSet f = true)
    (ho : m.outside f = true) (v : V) :
    let w : Wr F V := ⟨false, fun _ => none, fun g => if g = f then some (some v) else none⟩
    (writeNoGen r r.hookSet actOnly (fun _ p => some p) m w).tag = .ok ∧ merged w f ≠ w.old f ∧
      (zw r actOnly (fun _ p => some p) m w).tag = .generated := by
  intro w
  have hm : merged w = fun g => if g = f then some v else none := by
    funext g; by_cases hgf : g = f <;> simp [merged, w, hgf]
  have h1 : (edits r r.hookSet m w.old (merged w)).isEmpty = true := by
    simp only [edits, List.isEmpty_iff, List.filter_eq_nil_iff, hm, w]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hh]
  have hg := (body_hookset_refused r r.hookSet actOnly (fun _ p => some p) m w hf hh (v := some v)
    (by simp [w]) (Or.inr (by simp [w]))).2
  refine ⟨?_, by simp [hm, w], ?_⟩
  · simp [writeNoGen, asks, h1, actOnly, Out.tag]
  · simp [zw, hg, Out.tag]

/-! ## Witness: `rewrap` re-seals a chest -/

inductive Fd | stage | seal | ref
  deriving DecidableEq

/-- `chest`: `stage`, the HookSet `seal`, a plain `ref`. -/
def chest : Res Fd := ⟨[.stage, .seal, .ref], fun f => decide (f = .seal)⟩

/-- `rewrap`: an action of no Enum and no Input (Only, identity, in 18.2d-1). -/
def rewrap : Mv Fd := ⟨"rewrap", none, []⟩

def sealed : Rec Fd Nat := fun f => match f with | .stage => some 0 | .seal => some 7 | .ref => some 1

/-- The Hook re-seals: `seal` one more than stored, the rest as the request made it. -/
def reseal : Hook Fd Nat := fun o p => some fun f => if f = .seal then (o .seal).map (· + 1) else p f

def allowAll : Rule Fd Nat := fun _ _ _ => true

def noBody : Wr Fd Nat := ⟨false, sealed, fun _ => none⟩
def refBody : Wr Fd Nat := ⟨false, sealed, fun f => if f = .ref then some (some 2) else none⟩
def sealBody (v : Nat) : Wr Fd Nat := ⟨false, sealed, fun f => if f = .seal then some (some v) else none⟩
def createSeal : Wr Fd Nat := ⟨true, fun _ => none, fun f => if f = .seal then some (some 7) else none⟩

/-- **rewrap_witness.** (1) `rewrap` with no body passes on the action's rows alone, its Hook changing `seal`; (2) the
engine before L4c refuses it; (3) a `rewrap` whose body edits `ref` is refused on the action's rows alone, (4) passes
when the patch rows allow; (5) a body naming `seal` with another value is generated; (6) repeating the stored value
passes; (7) a create naming `seal` is generated. -/
theorem rewrap_witness :
    (zw chest actOnly reseal rewrap noBody).tag = .ok ∧
    (write chest (fun _ => false) actOnly reseal rewrap noBody).tag = .forbidden ∧
    (zw chest actOnly reseal rewrap refBody).tag = .forbidden ∧
    (zw chest allowAll reseal rewrap refBody).tag = .ok ∧
    (zw chest allowAll reseal rewrap (sealBody 8)).tag = .generated ∧
    (zw chest allowAll reseal rewrap (sealBody 7)).tag = .ok ∧
    (zw chest allowAll reseal rewrap createSeal).tag = .generated := by
  decide

/-! ## P10 (18.27c, L5): the changed set a field-list row reads is `edits` -/

/-- The rows as a field-list row reads them: ANY answer per ask, from the set of fields read as changed. -/
abbrev LRule (F : Type) := Ask → List F → Bool

/-- A write of action `m` (a plain PATCH is an action of no Enum and no Input) whose rows read the changed set `chg`;
the asks are z0's (L4c). -/
def writeL (r : Res F) (chg : Mv F → Rec F V → Rec F V → List F) (rule : LRule F) (hook : Hook F V) (m : Mv F)
    (w : Wr F V) : Out F V :=
  if !genOk r w then .generated else
  match hook w.old (merged w) with
  | none => .invalid
  | some n => if (asks r r.hookSet m w.old n).all (fun a => rule a (chg m w.old n)) then .ok n else .forbidden

/-- z0 after P10: every ask reads `edits` (no HookSet field, not the action's field, not its Input). -/
def zl (r : Res F) : LRule F → Hook F V → Mv F → Wr F V → Out F V :=
  writeL r fun m o n => edits r r.hookSet m o n

/-- Before P10 (`Facts.changed`, decision/eval.go:107-118; an action's plain ask on the full records, policy.go:117-125):
every declared field that differs. Scope: the model's records hold declared fields only. Go's `Facts.changed` also
reads every undeclared key of either record (a field-list row then fails closed) while `edits` reads declared fields
only; the law says nothing of undeclared keys, so 18.27c keeps them in the set or pins that a commit stores none. -/
def changedAll (r : Res F) : Mv F → Rec F V → Rec F V → List F := fun _ o n =>
  r.fields.filter fun f => decide (o f ≠ n f)

/-- A row allowing every action ask and the plain patch of the fields `L`. -/
def listRow (L : List F) : LRule F := fun a c => match a with
  | .act _ => true
  | .plain => c.all fun f => decide (f ∈ L)

/-- **p10_reads.** The set a field-list row reads holds exactly the declared fields that changed and are neither
HookSet, nor the action's field, nor one of its Input. -/
theorem p10_reads (r : Res F) (m : Mv F) (o n : Rec F V) (f : F) :
    f ∈ edits r r.hookSet m o n ↔
      f ∈ r.fields ∧ r.hookSet f = false ∧ m.field ≠ some f ∧ f ∉ m.input ∧ o f ≠ n f := by
  simp only [edits, List.mem_filter, Mv.outside, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  tauto

theorem writeL_ok {r : Res F} {chg : Mv F → Rec F V → Rec F V → List F} {rule : LRule F} {hook : Hook F V}
    {m : Mv F} {w : Wr F V} {n : Rec F V} (h : writeL r chg rule hook m w = .ok n) :
    genOk r w = true ∧ hook w.old (merged w) = some n ∧
      ∀ a ∈ asks r r.hookSet m w.old n, rule a (chg m w.old n) = true := by
  unfold writeL at h
  split_ifs at h with hg
  split at h
  · cases h
  · rename_i n' hn
    split_ifs at h with ha
    cases h
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hg
    exact ⟨hg, hn, by simpa using ha⟩

/-- **p10_list_sound.** A committed z0 write that changed a field that is not HookSet, outside the action, passed a
field-list row only if the row lists that field: a field the body may write is never dropped from the row's read. -/
theorem p10_list_sound {r : Res F} {L : List F} {hook : Hook F V} {m : Mv F} {w : Wr F V} {n : Rec F V}
    (h : zl r (listRow L) hook m w = .ok n) {f : F} (hf : f ∈ r.fields) (hh : r.hookSet f = false)
    (ho : m.outside f = true) (hd : w.old f ≠ n f) : f ∈ L := by
  obtain ⟨-, -, ha⟩ := writeL_ok h
  have hfe : f ∈ edits r r.hookSet m w.old n := by simp [edits, hf, ho, hh, hd]
  have hne : (edits r r.hookSet m w.old n).isEmpty = false := by
    simp only [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hfe
  have := ha .plain (by simp [asks, hne])
  simp only [listRow, List.all_eq_true, decide_eq_true_eq] at this
  exact this f hfe

/-- **p10_hook_unread.** What the Hook writes into HookSet fields, the action's field or its Input never changes the
set a row reads: two records that agree elsewhere give one set. -/
theorem p10_hook_unread (r : Res F) (m : Mv F) (o n n' : Rec F V)
    (h : ∀ f ∈ r.fields, m.outside f = true → r.hookSet f = false → n f = n' f) :
    edits r r.hookSet m o n = edits r r.hookSet m o n' := by
  unfold edits
  apply List.filter_congr
  intro f hf
  cases ho : m.outside f
  · simp
  · cases hs : r.hookSet f
    · simp [h f hf ho hs]
    · simp

/-- **drop_plain_leaks_list** (H11: the skip is exactly HookSet). A reader that leaves out a field that is NOT HookSet
(`skip` true on it; another action's Input is such a field): a body that edits it passes a row listing no field; z0's
row reads it and refuses. -/
theorem drop_plain_leaks_list (r : Res F) (skip : F → Bool) (m : Mv F) {f : F} (hf : f ∈ r.fields)
    (hh : r.hookSet f = false) (hs : skip f = true) (ho : m.outside f = true) (v : V) :
    let w : Wr F V := ⟨false, fun _ => none, fun g => if g = f then some (some v) else none⟩
    genOk r w = true ∧ (writeL r (fun m o n => edits r skip m o n) (listRow []) (fun _ p => some p) m w).tag = .ok ∧
      (zl r (listRow []) (fun _ p => some p) m w).tag = .forbidden := by
  intro w
  have hg : genOk r w = true := by
    simp only [genOk, List.all_eq_true, w]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hh]
  have hm : merged w = fun g => if g = f then some v else none := by
    funext g; by_cases hgf : g = f <;> simp [merged, w, hgf]
  have h1 : edits r skip m w.old (merged w) = [] := by
    simp only [edits, List.filter_eq_nil_iff, hm, w]
    intro g _
    by_cases hgf : g = f <;> simp [hgf, hs]
  have hp : ((asks r r.hookSet m w.old (merged w)).all fun a => listRow [] a (edits r skip m w.old (merged w))) =
      true := by
    rw [h1]; exact List.all_eq_true.2 fun a _ => by cases a <;> rfl
  refine ⟨hg, by simp [writeL, hg, hp, Out.tag], ?_⟩
  cases hz : zl r (listRow []) (fun _ p => some p) m w with
  | generated => simp [zl, writeL, hg] at hz; split_ifs at hz
  | invalid => simp [zl, writeL, hg] at hz; split_ifs at hz
  | forbidden => rfl
  | ok n =>
    obtain ⟨-, hn, -⟩ := writeL_ok hz
    simp only [Option.some.injEq] at hn
    have := p10_list_sound hz hf hh ho (by rw [← hn, hm]; simp [w])
    simp at this

/-- A plain PATCH: an action of no Enum and no Input. `advance` moves `stage`. -/
def patchAct : Mv Fd := ⟨"patch", none, []⟩
def advance : Mv Fd := ⟨"advance", some .stage, []⟩

def keepAll : Hook Fd Nat := fun _ p => some p
def stageRef : Wr Fd Nat := ⟨false, sealed, fun f => if f = .stage then some (some 1) else
  if f = .ref then some (some 2) else none⟩
def stageOnly : Wr Fd Nat := ⟨false, sealed, fun f => if f = .stage then some (some 1) else none⟩

/-- **p10_witness** (the Go tests of P10). A row allowing the patch of `[ref]`: (1) a PATCH of `ref` whose Hook re-seals
passes; (2) before P10 (`changedAll`, `seal` read) it is refused; (3) `advance` with an edit of `ref` passes; (4) before
P10 (`stage`, the action's own field, read) it is refused; (5) a PATCH of `stage` is refused (the row is no allow-all);
(6) `rewrap` with no body asks no plain patch, and passes. -/
theorem p10_witness :
    (zl chest (listRow [.ref]) reseal patchAct refBody).tag = .ok ∧
    (writeL chest (changedAll chest) (listRow [.ref]) reseal patchAct refBody).tag = .forbidden ∧
    (zl chest (listRow [.ref]) keepAll advance stageRef).tag = .ok ∧
    (writeL chest (changedAll chest) (listRow [.ref]) keepAll advance stageRef).tag = .forbidden ∧
    (zl chest (listRow [.ref]) keepAll patchAct stageOnly).tag = .forbidden ∧
    (zl chest (listRow []) reseal rewrap noBody).tag = .ok := by
  decide

/-- `chest` with `seal` plain (no HookSet field); `advanceIn` moves `stage` with Input `ref`. -/
def plainChest : Res Fd := ⟨[.stage, .seal, .ref], fun _ => false⟩
def advanceIn : Mv Fd := ⟨"advanceIn", some .stage, [.ref]⟩

/-- A body setting `stage`, `ref` (the Input) and `seal`. -/
def allThree : Wr Fd Nat := ⟨false, sealed, fun f => if f = .stage then some (some 1) else
  if f = .ref then some (some 2) else some (some 8)⟩

/-- A reader that leaves out the action's field and HookSet fields, not its Input. -/
def fieldOnly (r : Res F) : Mv F → Rec F V → Rec F V → List F := fun m o n =>
  r.fields.filter fun f => decide (m.field ≠ some f) && !r.hookSet f && decide (o f ≠ n f)

/-- **p10_input_witness** (review F2: the Input side of `edits`). A row allowing the patch of `[seal]`: `advanceIn`
setting `stage`, its Input `ref` and `seal` passes under z0 (the read set is `[seal]`); it is refused before P10
(`changedAll`) and by a reader that drops the action's field but reads its Input (`fieldOnly`); its plain ask is made
(`seal` is an edit). -/
theorem p10_input_witness :
    (zl plainChest (listRow [.seal]) keepAll advanceIn allThree).tag = .ok ∧
    (writeL plainChest (changedAll plainChest) (listRow [.seal]) keepAll advanceIn allThree).tag = .forbidden ∧
    (writeL plainChest (fieldOnly plainChest) (listRow [.seal]) keepAll advanceIn allThree).tag = .forbidden ∧
    asks plainChest plainChest.hookSet advanceIn sealed (merged allThree) = [.act "advanceIn", .plain] := by
  decide

end Z0laws.HookSetEdit

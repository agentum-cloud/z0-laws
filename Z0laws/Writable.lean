import Z0laws.Cond3

/-!
# Writable: which fields the `patch` control says this caller may change (lane B story C4)

Source: the hub's `tools/briefs/plan-ui.md` C4; `docs/round-table-68/screens.md` B7 and `prototype.md` P1 (the edit form
offered a field the server refused); z0's `docs/policy.md` (an allow row's `fields`: what a get shows and a patch may
change; "The fields a read shows"); the Go `internal/decision/eval.go` `sortRows` and `covers` (`Table.Eval`),
`evaluate.go` `permission`, `judge.go` `givers` and `scopeOf` (the compiled `Plan`), `internal/engine/probe.go` `denies`.

Model. The laws are on the semantics of `Table.Eval` (`sortRows`, `covers`). A permission table's rows as the request
sees them (`PTable`: the inputs and the rows `forRequest` keeps for the patch, or for the get; on a visitor's request
`forRequest` keeps the allow rows whose typed `audience` field names the visitor (18.49, `Audience`), never by
reading the condition's text, and every deny row, so a visitor's member comes from the rows left):
an effect (`allow`), a condition (`Cond3.Cond`, judged three-valued by `Cond3.evC` on the record in hand, `tri`:
`some true`, `some false`, `none` = cannot be judged) and an optional field list (`none`: the row lists no `fields`,
`HasFields` false). Bind is not modelled: `tri` judges a condition whose facts (`$old`, `$new`, `$request`) are already
literals, so the hypotheses on truth values below read in Go as "each row's truth in the patch request, after its own
Bind, equals its truth in the probe request" (at the probe `$new` is the stored record). `judged` judges every row at
one record; `sortRows` is Go's one loop over it: a deny row true, a deny row unknown, an allow row true, an allow row
unknown, `free` (a TRUE allow row lists no fields; an unknown one never frees) and `given` (the union of the lists of
the true allow rows). `covers` and `verdict` are Go's, per record; `permission` judges each record in turn (`patch`: the
record the write leaves, then the stored one). The probe (`probe`) judges the patch rows at its record `p` with New =
Old (`chg = []`; `p` is any record in every law) and returns the sorted rows beside the verdict.

The member (`member U pv sp sg`), the lead's ruling (FAIL CLOSED): `pv` is the probe's verdict, `none` when it reached
none (the rule erred, a scope is missing, a step-up is needed: Go's `denies` keeps the control then). Unless `pv` is
`allow` (a deny row undecided, no allow row decided, no verdict) the member is the EMPTY list `writable: []`: nothing
offered, the server still judges on submit. On `allow`: absent (`none`) exactly when a true allow row of the patch
(`sp`) and a true allow row of the get (`sg`, the mask the document shows) both list no fields; else the declared fields
`U` the patch's true rows give AND the get shows. `listed m f` is what the member says of `f` (absent: every field).

Cost (the decision of this phase): the probe evaluates the patch ONCE for the control's verdict (in Go through the
compiled `Plan`: `admits`, `ruleScope`, `Judge.Rules`, not `sortRows`); that one evaluation returns the given set beside
the verdict: per declared field the scope of the patch's `givers` with its deny rows, matched on the probe's record,
intersected with `MaskOf` of the same decision (as `Plan.mask` does for a get). No extra judge evaluation, no extra rule
call and no extra SQL read per field.

Laws.
* `writable_hint_only`: the member grants nothing; the patch is judged anew. A patch of listed fields only, the probe
  allowing, is refused when a row reading the record the write leaves turns true; a patch of a field the member does not
  list (given by a patch row, hidden by the get) passes. Go-must `TestWritableHintOnly`: a deny row `amount gt 100`,
  `writable` lists `amount`, a PATCH to 200 is 403 with the row's key; a deny row `$new.amount gt $old.amount` lists
  `amount` and refuses an increase; a PATCH of the hidden `note` passes; the write path reads no `writable`; both stores.
* `writable_covers`: when the probe allows, every changed field is listed, and every patch row has the same truth value
  at the record the write leaves and at the stored one as at the probe's record, the patch passes. `writable_tight`: under
  the same hypotheses a changed field that is declared, shown and not listed is refused (exact up to the mask).
  Go-must `TestWritableCovers`: rows `fields: [title, amount]` and `fields: [title]`, a PATCH of every listed field
  passes; a PATCH of a shown unlisted field is 403 (`default`); an allow row that cannot be judged gives no field and
  never frees (`ex_unknown_free`); both stores.
* `writable_fail_closed`: a probe that is not `allow`, or reached no verdict, gives `writable: []`, never absent.
  Go-must `TestWritableFailClosed`: a deny row on a field the record lacks (undecided): the control stays with
  `writable: []` (`ex_undet`); the only allow row false: no control (`ex_no_allow`); a rule error, a missing scope, a
  step-up: the control stays with `writable: []` (`ex_not_judged`).
* `writable_masked_none`: a field the member lists is shown by the get's mask; an absent member has a free mask. It
  holds by `member`'s intersection (content: the controls `unmasked_breaks` and `free_patch_only_breaks`). Go-must
  `TestWritableMasked`: a patch row giving `note`, the get's rows showing `[title, amount, rank]`: `writable` omits
  `note`; a get showing every field and a patch limited to `[title]` lists `[title]`.
* `writable_free`: the member is absent exactly when the probe allows, a true allow row of the patch lists no fields and
  a true allow row of the get lists no fields; then every change is covered and every field shown. Go-must
  `TestWritableFree`: no `fields` on any row: no `writable` key (golden unchanged); a true free row beside a true
  `fields: [title]` row, on both: no key; only limiting true rows on the patch or on the get: the key is present.
* Go-must `TestWritablePlanAgreesEval`: on generated tables and records, the member the probe builds through the `Plan`
  equals `member U (some v) sp sg` computed through `Table.Eval`'s `sortRows` for the patch and the get (`v` its
  verdict). Without it nothing ties the probe's code to these laws.
* Go-must `TestWritableNoExtraWork`: on one table with `fields` toggled, a hypermedia get of one record makes the same
  number of rule calls and SQL reads (no extra `ask` of the rule, no extra read, per probe).

Non-vacuity: `ex_member` (`[amount, title]`: `note` given but hidden, `rank` shown but not given), `ex_free_absent`,
`ex_covers`, `ex_tight` (every hypothesis discharged at `ord 50`), `ex_undet`, `ex_no_allow`, `ex_not_judged`,
`ex_unknown_free`.

Controls: `unmasked_breaks` (without the mask the member lists `note`, which the get hides), `free_patch_only_breaks`
(absent whenever the patch rows are free: the absent member claims `note` while the get hides it),
`all_allow_rows_breaks` (the list from every allow row, an unknown one included: a listed field whose patch is refused
with every truth value unchanged), `trust_member_breaks` (a write path that passes a patch of listed fields unjudged
passes the amount the deny row refuses), `undet_listed_breaks` (a member that ignores the probe's verdict lists `title`
on the undecided probe, and its patch is not allowed).

What it does NOT say: hooks, scopes, step-up and the 404 of an invisible record on the write (judged as before); moves
(a move row's `fields` is refused at save: Tables); how the get's mask is computed (`Mask`, `Cond3`); that `U` is the
resource's declared user fields (stamps and the id are never in a patch: Tables' `fields_ignore_stamps`); Bind; which
record the probe reads (`prober.records` re-reads the stored record only for a hidden Secret field).

The world the Go must make true: the probe's one evaluation returns the given set beside its verdict and the member is
built from it and from the get mask of the same decision; the member is a list of declared field names in schema order;
`writable: []` whenever the probe does not allow or reaches no verdict; absent exactly when the probe allows and a true
allow row of the patch and one of the get list no fields; the write path never reads the member.
-/

namespace Z0laws.Writable

open Z0laws.Cond3 (Rec DB Cond Inp Ex Cmp evC envOf)

variable {F R : Type} [DecidableEq F]

/-- A row of a permission table: allow or deny, its condition, the fields an allow row lists (`none`: no list). -/
structure PRow (F R : Type) where
  allow : Bool
  when : Cond F R
  fields : Option (List F) := none

/-- The rows the request keeps, with the table's inputs. -/
structure PTable (F R : Type) where
  ins : List (Inp F R) := []
  rows : List (PRow F R)

/-- A row judged three-valued at record `x` (Bind done): Cond3's judge. -/
def tri (t : PTable F R) (db : DB F R) (x : Rec F) (w : PRow F R) : Option Bool :=
  evC (envOf t.ins db x) db x x w.when

/-- Every row judged at `x`. -/
def judged (t : PTable F R) (db : DB F R) (x : Rec F) : List (PRow F R × Option Bool) :=
  t.rows.map fun w => (w, tri t db x w)

/-- The rows sorted by what each answers (Go `sorted`). -/
structure Sorted (F : Type) where
  denyTrue : Bool
  denyUnk : Bool
  allowTrue : Bool
  allowUnk : Bool
  free : Bool
  given : List F

/-- Go `sortRows`: one pass over the judged rows. -/
def sortRows (evs : List (PRow F R × Option Bool)) : Sorted F where
  denyTrue := evs.any fun e => !e.1.allow && e.2 == some true
  denyUnk := evs.any fun e => !e.1.allow && e.2 == none
  allowTrue := evs.any fun e => e.1.allow && e.2 == some true
  allowUnk := evs.any fun e => e.1.allow && e.2 == none
  free := evs.any fun e => e.1.allow && e.2 == some true && e.1.fields.isNone
  given := evs.flatMap fun e => if e.1.allow && e.2 == some true then e.1.fields.getD [] else []

/-- Go `covers`: the true allow rows give every changed field. -/
def covers (s : Sorted F) (chg : List F) : Bool := s.free || chg.all (· ∈ s.given)

inductive Res | allow | deny | undet
  deriving DecidableEq

/-- Go `permission` on one record. -/
def verdict (s : Sorted F) (chg : List F) : Res :=
  if s.denyTrue then .deny
  else if s.denyUnk then .undet
  else if !s.allowTrue && s.allowUnk then .undet
  else if !s.allowTrue || !covers s chg then .deny
  else .allow

/-- Go `permission`: each record in turn; the first that does not allow answers. -/
def permission (t : PTable F R) (db : DB F R) (chg : List F) : List (Rec F) → Res
  | [] => .allow
  | x :: xs =>
    match verdict (sortRows (judged t db x)) chg with
    | .allow => permission t db chg xs
    | r => r

/-- A patch: the record the write leaves, then the stored one. -/
def patch (t : PTable F R) (db : DB F R) (old new : Rec F) (chg : List F) : Res := permission t db chg [new, old]

/-- The probe: one judgement at `p` (New = Old, nothing changed); its verdict and the sorted rows beside it. -/
def probe (t : PTable F R) (db : DB F R) (p : Rec F) : Res × Sorted F :=
  let s := sortRows (judged t db p)
  (verdict s [], s)

/-- What the get's mask shows. -/
def shown (sg : Sorted F) (f : F) : Bool := sg.free || f ∈ sg.given

/-- The member on an allowing probe. -/
def listing (U : List F) (sp sg : Sorted F) : Option (List F) :=
  if sp.free && sg.free then none
  else some (U.filter fun f => (sp.free || f ∈ sp.given) && shown sg f)

/-- The control's member: `pv` the probe's verdict (`none`: it reached none). Fail closed: `[]` unless it allows. -/
def member (U : List F) (pv : Option Res) (sp sg : Sorted F) : Option (List F) :=
  if pv = some .allow then listing U sp sg else some []

/-- What the member says of `f`; absent says every field. -/
def listed (m : Option (List F)) (f : F) : Bool := m.all (f ∈ ·)

/-- The member the probe gives: its own verdict, the patch rows it sorted, the get's mask. -/
def probeMember (U : List F) (tp : PTable F R) (db : DB F R) (sg : Sorted F) (p : Rec F) : Option (List F) :=
  member U (some (probe tp db p).1) (probe tp db p).2 sg

/-! ## Laws -/

omit [DecidableEq F] in
lemma judged_congr {t : PTable F R} {db : DB F R} {x p : Rec F} (h : ∀ w ∈ t.rows, tri t db x w = tri t db p w) :
    judged t db x = judged t db p := by
  unfold judged
  exact List.map_congr_left fun w hw => by rw [h w hw]

lemma verdict_of_covers {s : Sorted F} {chg : List F} (hv : verdict s [] = .allow) (hc : covers s chg = true) :
    verdict s chg = .allow := by
  unfold verdict at *
  split_ifs at hv with h1 h2 h3 h4
  simp_all

lemma deny_of_not_covers {s : Sorted F} {chg : List F} (hv : verdict s [] = .allow) (hc : covers s chg = false) :
    verdict s chg = .deny := by
  unfold verdict at *
  split_ifs at hv with h1 h2 h3 h4
  simp_all

lemma covers_of_listed {U : List F} {sp sg : Sorted F} {chg : List F}
    (hl : ∀ c ∈ chg, listed (listing U sp sg) c = true) : covers sp chg = true := by
  unfold covers
  by_cases hf : sp.free = true
  · simp [hf]
  · simp only [hf, Bool.false_or, List.all_eq_true, decide_eq_true_eq]
    intro c hc
    have := hl c hc
    simp only [listed, listing, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_some,
      List.mem_filter, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.1

/-- **writable_covers.** The probe allows; every changed field is listed; every patch row is judged at the record the
write leaves and at the stored one as at the probe's record: the patch passes. -/
theorem writable_covers (tp : PTable F R) (db : DB F R) (U : List F) (sg : Sorted F) (p old new : Rec F)
    (chg : List F) (hv : (probe tp db p).1 = .allow)
    (hl : ∀ c ∈ chg, listed (probeMember U tp db sg p) c = true)
    (hn : ∀ w ∈ tp.rows, tri tp db new w = tri tp db p w) (ho : ∀ w ∈ tp.rows, tri tp db old w = tri tp db p w) :
    patch tp db old new chg = .allow := by
  simp only [probeMember, member, hv, ↓reduceIte] at hl
  have hc : verdict (sortRows (judged tp db p)) chg = .allow := verdict_of_covers hv (covers_of_listed hl)
  simp [patch, permission, judged_congr hn, judged_congr ho, hc]

/-- **writable_tight.** Under the same hypotheses, a changed field that is declared, shown and not listed is refused. -/
theorem writable_tight (tp : PTable F R) (db : DB F R) (U : List F) (sg : Sorted F) (p old new : Rec F)
    (chg : List F) (hv : (probe tp db p).1 = .allow)
    (hn : ∀ w ∈ tp.rows, tri tp db new w = tri tp db p w)
    (c : F) (hc : c ∈ chg) (hU : c ∈ U) (hs : shown sg c = true)
    (hnl : listed (probeMember U tp db sg p) c = false) :
    patch tp db old new chg = .deny := by
  simp only [probeMember, member, hv, ↓reduceIte] at hnl
  set s := sortRows (judged tp db p) with hsd
  change verdict s [] = .allow at hv
  change listed (listing U s sg) c = false at hnl
  have hcov : covers s chg = false := by
    unfold listed listing at hnl
    split_ifs at hnl with hff
    · simp at hnl
    · simp only [Option.all_some, List.mem_filter, hU, hs, Bool.and_true, true_and, decide_eq_false_iff_not,
        Bool.not_eq_true] at hnl
      unfold covers
      simp only [Bool.or_eq_false_iff] at hnl ⊢
      refine ⟨hnl.1, ?_⟩
      simp only [List.all_eq_false, decide_eq_false_iff_not]
      exact ⟨c, hc, by simpa using hnl.2⟩
  have hd := deny_of_not_covers hv hcov
  simp [patch, permission, judged_congr hn, ← hsd, hd]

/-- **writable_fail_closed.** A probe that does not allow, or reached no verdict, gives the empty member: no field
listed, never absent. -/
theorem writable_fail_closed (U : List F) (pv : Option Res) (sp sg : Sorted F) (h : pv ≠ some .allow) :
    member U pv sp sg = some [] ∧ ∀ f, listed (member U pv sp sg) f = false := by
  simp [member, h, listed]

/-- **writable_masked_none.** A field the member lists is shown by the get's mask. -/
theorem writable_masked_none (U : List F) (pv : Option Res) (sp sg : Sorted F) (f : F)
    (h : listed (member U pv sp sg) f = true) : shown sg f = true := by
  unfold member at h
  split_ifs at h with hpv
  · unfold listed listing at h
    split_ifs at h with hff
    · simp only [Bool.and_eq_true] at hff; simp [shown, hff.2]
    · simp only [Option.all_some, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true] at h
      exact h.2.2
  · simp [listed] at h

/-- **writable_free.** The member is absent exactly when the probe allows and the patch's and the get's true allow rows
are both free; then every change is covered and every field shown. -/
theorem writable_free (U : List F) (pv : Option Res) (sp sg : Sorted F) :
    (member U pv sp sg = none ↔ pv = some .allow ∧ sp.free = true ∧ sg.free = true) ∧
      (member U pv sp sg = none → ∀ chg f, covers sp chg = true ∧ shown sg f = true) := by
  have h : member U pv sp sg = none ↔ pv = some .allow ∧ sp.free = true ∧ sg.free = true := by
    unfold member listing; split_ifs with hpv hff <;> simp_all
  refine ⟨h, fun hm chg f => ?_⟩
  obtain ⟨-, h1, h2⟩ := h.1 hm
  simp [covers, shown, h1, h2]

/-! ## Witnesses: an order with an amount, a title, a note and a rank -/

inductive WF | amount | title | note | rank
  deriving DecidableEq

/-- An order: amount `a`, title `t`, note `n`, rank 2. -/
def ord (a : ℚ) (n : Option ℚ := some 1) (t : ℚ := 1) : Rec WF :=
  ⟨fun | .amount => some a | .title => some t | .note => n | .rank => some 2, fun _ => none⟩

def db0 : DB WF Unit := fun _ => []
def U0 : List WF := [.amount, .title, .note, .rank]

/-- `true` -/
def cTrue : Cond WF Unit := .all []
/-- `false` -/
def cFalse : Cond WF Unit := .any []
/-- `amount gt 100` -/
def cBig : Cond WF Unit := .cmp .lt (.lit 100) (.col .amount)
/-- `note eq 1`: unknown on an order with no note. -/
def cNote : Cond WF Unit := .cmp .eq (.col .note) (.lit 1)

/-- The patch rows: allow, giving amount, title and note; deny `amount gt 100`. -/
def tPatch : PTable WF Unit := ⟨[], [⟨true, cTrue, some [.amount, .title, .note]⟩, ⟨false, cBig, none⟩]⟩
/-- The get rows: allow, showing amount, title and rank. -/
def tGet : PTable WF Unit := ⟨[], [⟨true, cTrue, some [.amount, .title, .rank]⟩]⟩
/-- No `fields` anywhere. -/
def tOpen : PTable WF Unit := ⟨[], [⟨true, cTrue, none⟩, ⟨false, cBig, none⟩]⟩

def sP (p : Rec WF) : Sorted WF := (probe tPatch db0 p).2
def sG (p : Rec WF) : Sorted WF := sortRows (judged tGet db0 p)
def sOpen (p : Rec WF) : Sorted WF := sortRows (judged tOpen db0 p)

theorem ex_member : (probe tPatch db0 (ord 50)).1 = .allow ∧
    probeMember U0 tPatch db0 (sG (ord 50)) (ord 50) = some [.amount, .title] := by
  decide +kernel

theorem ex_free_absent : (probe tOpen db0 (ord 50)).1 = .allow ∧
    probeMember U0 tOpen db0 (sOpen (ord 50)) (ord 50) = none := by
  decide +kernel

/-- Both rows of `tPatch` judge alike on two orders of the same amount. -/
lemma same_amount (a : ℚ) (n n' : Option ℚ) (t t' : ℚ) :
    ∀ w ∈ tPatch.rows, tri tPatch db0 (ord a n t) w = tri tPatch db0 (ord a n' t') w := by
  intro w hw
  simp only [tPatch, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rfl

/-- The title patch: the theorem applies at `ord 50` and gives allow. -/
theorem ex_covers : patch tPatch db0 (ord 50) (ord 50 (t := 7)) [.title] = .allow :=
  writable_covers tPatch db0 U0 (sG (ord 50)) (ord 50) (ord 50) (ord 50 (t := 7)) [.title] (by decide +kernel)
    (by decide +kernel) (same_amount 50 _ _ _ _) (same_amount 50 _ _ _ _)

/-- A patch of `rank` (shown, not given) is refused through `writable_tight`. -/
theorem ex_tight :
    patch tPatch db0 (ord 50) (ord 50) [.rank] = .deny :=
  writable_tight tPatch db0 U0 (sG (ord 50)) (ord 50) (ord 50) (ord 50) [.rank] (by decide +kernel)
    (same_amount 50 _ _ _ _) .rank (by simp) (by simp [U0]) (by decide +kernel) (by decide +kernel)

/-- **writable_hint_only.** The member grants nothing: `amount` is listed and the probe allows, yet the patch to 200 is
refused by the deny row reading the record the write leaves; `note` is not listed, yet its patch passes. -/
theorem writable_hint_only :
    (probe tPatch db0 (ord 50)).1 = .allow ∧ listed (probeMember U0 tPatch db0 (sG (ord 50)) (ord 50)) .amount = true ∧
      patch tPatch db0 (ord 50) (ord 200) [.amount] = .deny ∧
      listed (probeMember U0 tPatch db0 (sG (ord 50)) (ord 50)) .note = false ∧
      patch tPatch db0 (ord 50) (ord 50 (some 9)) [.note] = .allow := by
  decide +kernel

/-- Allow, giving title; deny `note eq 1` (undecided on an order with no note). -/
def tUndet : PTable WF Unit := ⟨[], [⟨true, cTrue, some [.title]⟩, ⟨false, cNote, none⟩]⟩

/-- A deny row undecided: the probe is `undet`, the member `[]`, and a title patch with unchanged truths is `undet`. -/
theorem ex_undet :
    (probe tUndet db0 (ord 50 none)).1 = .undet ∧ probeMember U0 tUndet db0 (sG (ord 50 none)) (ord 50 none) = some [] ∧
      patch tUndet db0 (ord 50 none) (ord 50 none 7) [.title] = .undet := by
  decide +kernel

/-- The only allow row is false: the probe denies (no control). -/
def tNone : PTable WF Unit := ⟨[], [⟨true, cFalse, some [.title]⟩]⟩

theorem ex_no_allow : (probe tNone db0 (ord 50)).1 = .deny := by
  decide +kernel

/-- The probe reached no verdict (an error, a missing scope, a step-up): the member is `[]`, even where every row is free. -/
theorem ex_not_judged : member U0 none (sOpen (ord 50)) (sOpen (ord 50)) = some [] := by
  decide +kernel

/-- An unknown allow row without `fields` beside a true `fields: [title]` row; a free get. -/
def tUnkFree : PTable WF Unit := ⟨[], [⟨true, cNote, none⟩, ⟨true, cTrue, some [.title]⟩]⟩

/-- The unknown row does not free: the member is `[title]`, not absent. -/
theorem ex_unknown_free : (probe tUnkFree db0 (ord 50 none)).1 = .allow ∧
    probeMember U0 tUnkFree db0 (sOpen (ord 50 none)) (ord 50 none) = some [.title] := by
  decide +kernel

/-! ## Controls -/

/-- The member without the mask. -/
def memberU (U : List F) (sp : Sorted F) : Option (List F) :=
  if sp.free then none else some (U.filter fun f => f ∈ sp.given)

/-- Control: without the mask the member lists `note`, which the get hides. -/
theorem unmasked_breaks :
    listed (memberU U0 (sP (ord 50))) .note = true ∧ shown (sG (ord 50)) .note = false := by
  decide +kernel

/-- The member absent whenever the patch rows are free, whatever the get shows. -/
def memberP (U : List F) (sp sg : Sorted F) : Option (List F) :=
  if sp.free then none else some (U.filter fun f => f ∈ sp.given && shown sg f)

/-- A patch table free of `fields`, with the get's mask hiding `note`. -/
def tPatchFree : PTable WF Unit := ⟨[], [⟨true, cTrue, none⟩]⟩

/-- Control: absent on a free patch says every field, `note` included, while the get hides it; z0's member lists. -/
theorem free_patch_only_breaks :
    listed (memberP U0 (probe tPatchFree db0 (ord 50)).2 (sG (ord 50))) .note = true ∧ shown (sG (ord 50)) .note = false ∧
      probeMember U0 tPatchFree db0 (sG (ord 50)) (ord 50) = some [.amount, .title, .rank] := by
  decide +kernel

/-- The list from every allow row that is not false (an unknown one included). -/
def givenAny (evs : List (PRow F R × Option Bool)) : List F :=
  evs.flatMap fun e => if e.1.allow && e.2 != some false then e.1.fields.getD [] else []

/-- Allow, giving title; allow when `note eq 1`, giving amount. -/
def tTwo : PTable WF Unit := ⟨[], [⟨true, cTrue, some [.title]⟩, ⟨true, cNote, some [.amount]⟩]⟩

/-- Control: from every allow row, `amount` is listed (the probe allows, every truth value unchanged), yet the patch
is refused; z0's list from the true rows does not list it. -/
theorem all_allow_rows_breaks :
    (probe tTwo db0 (ord 50 none)).1 = .allow ∧ .amount ∈ givenAny (judged tTwo db0 (ord 50 none)) ∧
      patch tTwo db0 (ord 50 none) (ord 70 none) [.amount] = .deny ∧
      listed (probeMember U0 tTwo db0 (sG (ord 50 none)) (ord 50 none)) .amount = false := by
  decide +kernel

/-- A write path that trusts the member: a patch of listed fields passes unjudged. -/
def patchTrusting (tp : PTable F R) (tg : PTable F R) (db : DB F R) (U : List F) (old new : Rec F) (chg : List F) : Res :=
  if chg.all (listed (probeMember U tp db (sortRows (judged tg db old)) old)) then .allow else patch tp db old new chg

/-- Control: trusting the member passes the amount of 200 the deny row refuses. -/
theorem trust_member_breaks :
    patchTrusting tPatch tGet db0 U0 (ord 50) (ord 200) [.amount] = .allow ∧
      patch tPatch db0 (ord 50) (ord 200) [.amount] = .deny := by
  decide +kernel

/-- Control: a member that ignores the probe's verdict lists `title` on the undecided probe, and the title patch with
every truth value unchanged is not allowed; z0's member is `[]`. -/
theorem undet_listed_breaks :
    listed (listing U0 (probe tUndet db0 (ord 50 none)).2 (sG (ord 50 none))) .title = true ∧
      patch tUndet db0 (ord 50 none) (ord 50 none 7) [.title] ≠ .allow ∧
      listed (probeMember U0 tUndet db0 (sG (ord 50 none)) (ord 50 none)) .title = false := by
  decide +kernel

end Z0laws.Writable

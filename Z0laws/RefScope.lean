import Z0laws.Scopes

/-!
# RefScope: what check A asks of a write's Refs

The rule, under the founding rule "one action = one operationId + one scope":

> Core's check A asks the token's scope only for an edge the client's body names; an edge the module's Hook fills is
> part of the action's own operation, and the rows still judge whether the caller may get the record.

and, narrowed:

> Check A judges each Ref the body names or a Hook sets. An unnamed kept Ref is not checked again; a restore checks
> all. "Named" is never "compared by value". A miss answers `unknown_reference` at the pointer, the same for hidden
> and absent. Kept Refs stay live by check B, so writes with Refs stay SERIALIZABLE.

Check A (`Reference`, `Policy`) refuses a written record that names a target the actor cannot get: the rows of the
target's resource, as a get (`Policy.seen`). With z0's scope check (`Scopes`, `ScopeCheck`) a checked token is also
asked, for a target, the read name of its resource (`<plural>:read`, `Scopes.check … .get`). The name is
asked for an edge the client's body names and the write changes, and only then (one action, one scope). Earlier
the rows judged every edge the record names, kept ones too, so a PATCH of one field of a record needed a get grant on
every record it already pointed at: the ERP held 17 `get` rows for that alone, one of them listing every user's
address. Now the rows judge an edge the body names, an edge
whose value the write changes (the Hook's, a default), and every edge of a create or a restore; an edge an update of
a live record keeps unchanged is not judged again: it is live by `Reference.Inv` (`Reference.named_update_eq_step`), and the writer's grant
was judged when the edge was made.

Model. A write as check A sees it (`Wr`): the record's Ref fields, the target resource of each, which fields the
client's body names (`body`, presence of the key, never its value), whether the record before is live (`oldLive`: true for an update of a live record, false for a create and a restore), the record
before (`old`, all `none` on a create) and the record written after the merge and the Hook (`new`). The rows are
`rows r i`: the actor can get record `i` of resource `r` and it is live (the target's own get rule; `Policy.seen` of
the target's resource, held fixed here); a hidden target and an absent one are both `false`. A token is `none` when
it is not checked (no Principal, an outside IdP's token without `CheckScopes`, a write under an override's mark or an
inner write: Replay's G1 and OD) and `some l` for a checked one; `holds` is `Scopes.check` for a checked token and
true otherwise. An edge asks the token (`asksTok`) iff the body names its field and the record changes it from `old`.
An edge is judged by the rows (`judged`) iff the record before is not live (a create, a restore), or the body names
it, or its value differs from `old`: the Hook is read by value, as the engine sees it (a Hook is a function on a map;
the engine has only the value it gave and the value it got back). A kept edge is unnamed and unchanged
(`kept_from_old`). For an edge
the caller's mask hides, "changes" reads "names" (`MaskWrite`). The name asked is per resource (`<plural>:read` of
the field's target), so a Hook that overwrites a value the body named asks the same name as the body's value would.

Laws.
* `checkA_iff`: check A passes iff the rows let the actor get every target of a judged edge and the token holds the
  read name of the target of every edge the body names and changes.
* `rows_judge_named_edges` (was `rows_judge_every_edge` before the narrowing): a write check A passes names, in each judged
  edge, a target the rows let the actor get; `rows_judge_every_edge_of_create_restore`: for a create and a restore
  that is every edge.
* `kept_from_old`, `rows_judge_new_edges`: every edge a written record names is an edge the live record before
  already named in that field, or one the rows allow now: the narrowing adds no edge the rows refuse.
* `checkA_reads_judged_rows`: two rows that agree on the targets of the judged edges give the same answer: check A
  reads nothing of a kept target, its visibility or its liveness (the answer tells the writer nothing of it).
* `checkA_ignores_old` and `missed_ignores_old`: for an unchecked token, the answer and the list of missed fields do
  not depend on the stored value of a field the body names: the body names by presence, so a value sent again is no
  oracle. A field the body does not name is judged by value, so a Hook that maps a request value to a Ref can be one:
  `resolve_cases` (control: a raw read) and `resolve_through_get_no_oracle` (the module's duty: resolve through the
  actor's get). `checkA_none_iff_missed`: that list is empty iff check A passes; the 400 `unknown_reference` names those
  fields, a hidden and an absent target alike (`Policy.reference_invisible_is_unknown`).
* `token_read_through_body_edges`, `one_action_one_scope`, `one_name_suffices`, `body_edge_needs_scope`: the laws,
  unchanged in substance (`rowsOk` judges the judged edges).
Witness and controls: `mint_cases`, `named_cases` and `resolve_cases`, one conjunct each.

What the writer may keep pointing at after its read grant on a target is withdrawn (the hidden-after-link control,
`named_cases` (1) to (6)): exactly the targets its live records already name, through PATCHes that leave the field
out of the body and whose Hook leaves unchanged. It cannot send the target again (a body naming the field is judged,
whatever the value), point another record at it, revive a deleted record that names it (a restore judges all), or
learn whether the target is still visible or live (`checkA_reads_judged_rows`; before the narrowing the 403 on such a PATCH
told it the target was hidden or gone). The delete of the target is refused by check B while the edge is live
(`Reference.kept_target_undeletable`). This widens the writes allowed on the record (before, any write to it was
refused once a target was hidden), not what the writer reaches: no edge to a target the rows refuse is added
(`rows_judge_new_edges`), and the answer reads no kept target.

What the Go must make true (z0 `internal/engine/refs.go` `checkTargets`, the callers of `commit`):
- [ ] the engine keeps, for each outer write, the set of fields the client's body named (the JSON keys of a create,
  PUT or PATCH body, an action's Input, a `/batch` item's body, an MCP `tools/call`'s arguments, a hypermedia form's
  fields), taken before the Hook runs and never from the record the Hook answers; a Hook cannot add a field to it;
- [ ] check A asks the token's read name of a target (the checked `canGet`) only for a Ref field in that set whose
  value the write changes from Old (`asksTok`; a Ref the caller's mask hides: every one the body names, `MaskWrite`
  `ref_by_value_breaks`); every other judged Ref is asked of the target's rule only (`unchecked`);
- [ ] check A skips a Ref exactly when the row before is live (an update or patch; never a create or a
  restore), the body does not name the field, and the value written is the old one (`model.SameValue`): `judged`. A
  body-named field is judged whatever its value, the same value as stored included; a Ref the body does not name whose
  value differs from Old (a Hook's, a replace's default) is judged (`kept_from_old`; controls `named_cases` (9) and
  `Reference.named_update_cases`);
- [ ] a judged miss is 400 `unknown_reference` at `/<field>`, the same for a hidden, a deleted and an absent
  target; the 403 for a kept hidden target goes (no kept target is read);
- [ ] writes of resources with Refs stay SERIALIZABLE: a named edge races a delete of its target
  (`Reference.write_skew_breaks_inv`); a kept one cannot (`Reference.kept_target_undeletable`), given that two
  concurrent updates of one row conflict (first-updater-wins, which SERIALIZABLE gives);
- [ ] a kept target is live only by `Reference.Inv`, no longer by a re-read: every soft delete of a record that
  a Ref may target goes through check B (OpDelete; the Private cascade `deletePrivate` deletes no Ref target). No
  module SQL, migration or raw `deleted_at` write soft-deletes such a record (a test fences it); the `checkTargets`
  comment that the re-read "catches a row a migration left without a live target" goes, and a migration that adds a
  Ref column establishes `Inv` itself (`Reference` header);
- [ ] a Hook that sets a Ref from another request value (a body's text field it resolves) takes the target's read
  scope on itself and resolves through the actor's get, so that a hidden target resolves as an absent one
  (`resolve_through_get_no_oracle`; a raw read is an oracle on the stored target, `resolve_cases`): the module's duty,
  never core's. A line says so in the HookSet row of `docs/schema.md`;
- [ ] the docs state the rule plainly (`docs/identity.md`, the scope section of `docs/schema.md` or `docs/auth.md`): a
  body-named Ref the write changes asks `<target>:read`; a body-named or changed Ref asks the rows; a kept Ref of a
  live record asks nothing; a create and a restore ask the rows of every Ref;
- [ ] an inner write (a Hook's Writer) has no client body: its edges ask no token name (Replay G1: it asks its rows
  only), and its own record decides which are kept;
- [ ] tests: a login narrowed to `{notes:read, api_keys:create, api_keys:activate}` mints a key (201) with no
  `users:read`; a body naming `actor_id` stays 422 (`generated`, the module's refusal); a create whose body names a Ref
  to `user` without `users:read` is refused (400 `unknown_reference`) and with it commits; a mint by a caller whose rows
  do not let them get their own user is refused (400 `unknown_reference`); a PATCH that sends an unchanged Ref again
  commits on a token without `<target>:read`; a `/batch` item and an MCP `tools/call` that name a Ref are asked as a
  direct POST;
- [ ] tests (`named_cases`): after the actor's get grant on a linked target is withdrawn (or the target is
  hidden by its rule), (1) a PATCH of another field commits, the same answer as with the grant, and the record still
  names the target; (3) a PATCH whose body sends the same target again is 400 `unknown_reference` at the field; (4) a
  body guessing the stored hidden target and a body guessing another hidden target get the same 400; (5) a restore of
  the record (deleted after the link) is 400 `unknown_reference`, and commits once the grant is back; (6) a Hook that
  sets the kept Ref to a target the rows refuse is 400; a create always judges every Ref; a DELETE of the target
  stays 409 `referenced`; a PUT that leaves out a Ref with a Default judges it; a restore whose Ref is hidden is 400
  (was 403); the ERP's 17 re-check-only `get` rows are deleted and its suites pass;
- [ ] tests (`resolve_cases`): a Hook (a core fixture) that resolves a body text field to a Ref, on a PATCH after
  the actor's get on the stored target is withdrawn: sending the stored target's code and another hidden target's
  code get the same answer.

Not modelled: the record that names itself (skipped by check A, `Reference`); liveness and deletion of the target
(inside `rows`, as `Policy.seen`; for a kept edge, `Reference`); the field mask; the refusal's text and status
(`Policy.reference_invisible_is_unknown`); the operation's own rows (`Policy`; `Policy`'s check A reads every target
of its write, i.e. its `W.patch` and `W.replace` are writes that name every Ref, the case the narrowing leaves unchanged).

Records. R1: `checkA_iff` and `rows_judge_named_edges` restate the definitions; the
meaning rests on `edgeOkJ`, `judged`, `asksTok` and the two cases theorems, which mutants pin. R2:
`rows` is held fixed whatever the token's check flag; the Go keeps it so only because `unchecked` copies the scope
names (a row reading `$request.scopes` sees the same values). R3: "changed", for the token, is Go `==` on the merged
values; a representation that differs for the same id fails closed (the edge is asked). R4: the Go-must list above is
the test list. R5: the token's "changed" compares values for a field the caller can read (its mask hides it
not), whose stored value the caller already reads; `judged` compares no value of a field the body names, and the
value of any other field (the engine sees a Hook only by values).
-/

namespace Z0laws.RefScope

open Z0laws.Scopes

abbrev Field := ℕ
abbrev Id := ℕ

/-- The request's token: `none` is not checked, `some l` a checked token with its scope names. -/
abbrev Tok := Option (List Scope)

/-- Does the token pass the scope check of `op` on resource `r`: an unchecked token always, a checked one iff it holds
`<plural>:<op>` (`Scopes.check`). -/
def holds : Tok → Res → Op → Bool
  | none, _, _ => true
  | some l, r, op => check l r op

/-- A write as check A sees it: the record's Ref fields, the target resource of each, the fields the client's body
names (by presence), whether the record before is live (an update of a live record; false for a create and a restore),
the record before (`none` on a create) and the record written (after the merge and the Hook). -/
structure Wr where
  fields : List Field
  tgt : Field → Res
  body : Field → Bool
  oldLive : Bool := false
  old : Field → Option Id
  new : Field → Option Id

/-- The rows: the actor can get record `i` of resource `r`, live (the target's own get rule; `Policy.seen`). -/
abbrev Rows := Res → Id → Bool

/-- z0: the token is asked for an edge the client's body names and the write changes. -/
def asksTok (w : Wr) (f : Field) : Bool := w.body f && w.new f != w.old f

/-- An earlier z0: every edge the write changes asks the token, the Hook's included. -/
def asksChanged (w : Wr) (f : Field) : Bool := w.new f != w.old f

/-- Control: no edge asks the token. -/
def asksNone (_ : Wr) (_ : Field) : Bool := false

/-- z0: the rows judge an edge of a create or a restore, an edge the body names (by presence, whatever its value),
and an edge whose value the write changes (the Hook's or a default: the engine sees a Hook only through the values it
gives and gets back, `ops.go` `SameValue`); an edge an update of a live record keeps unchanged and unnamed is not
judged. -/
def judged (w : Wr) (f : Field) : Bool := !w.oldLive || w.body f || w.new f != w.old f

/-- z0 before the narrowing: the rows judge every edge. -/
def judgedAll (_ : Wr) (_ : Field) : Bool := true

/-- Control: "named" by comparing values even for the body (an edge whose value differs from the record before). -/
def judgedByValue (w : Wr) (f : Field) : Bool := !w.oldLive || w.new f != w.old f

/-- Control: the body alone names, a Hook's change is not judged. -/
def judgedBodyOnly (w : Wr) (f : Field) : Bool := !w.oldLive || w.body f

/-- One edge under check A, given the edges the rows judge (`jd`) and those that ask the token (`asks`): nothing to
check for an empty Ref; else the token (if the edge asks it) holds the read name of the target's resource, and the
rows (if the edge is judged) let the actor get the target. -/
def edgeOkJ (jd asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) (f : Field) : Bool :=
  match w.new f with
  | none => true
  | some i => (!asks w f || holds tok (w.tgt f) .get) && (!jd w f || rows (w.tgt f) i)

def edgeOk (asks : Wr → Field → Bool) : Tok → Rows → Wr → Field → Bool := edgeOkJ judged asks

/-- Check A with a given choice of the judged edges and of the edges that ask the token. -/
def checkAJ (jd asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) : Bool :=
  w.fields.all (edgeOkJ jd asks tok rows w)

def checkAWith (asks : Wr → Field → Bool) : Tok → Rows → Wr → Bool := checkAJ judged asks

/-- z0's check A. -/
def checkA : Tok → Rows → Wr → Bool := checkAWith asksTok

/-- A write of operation `op` on resource `r` commits as far as scopes and check A go: the operation's own name, then
check A. -/
def commitJ (jd asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (r : Res) (op : Op) (w : Wr) : Bool :=
  holds tok r op && checkAJ jd asks tok rows w

def commitWith (asks : Wr → Field → Bool) : Tok → Rows → Res → Op → Wr → Bool := commitJ judged asks

def commit : Tok → Rows → Res → Op → Wr → Bool := commitWith asksTok

/-- The rows alone: every target of a judged edge is one the actor can get. -/
def rowsOk (rows : Rows) (w : Wr) : Bool :=
  w.fields.all fun f => !judged w f || match w.new f with
    | none => true
    | some i => rows (w.tgt f) i

/-- The fields the 400 `unknown_reference` names: the judged edges whose target the rows refuse. -/
def missedJ (jd : Wr → Field → Bool) (rows : Rows) (w : Wr) : List Field :=
  w.fields.filter fun f => jd w f && match w.new f with
    | none => false
    | some i => !rows (w.tgt f) i

def missed : Rows → Wr → List Field := missedJ judged

/-- Rule: "a kept edge carries the value of the record before": an edge check A does not judge is unchanged,
by the definition of `judged` (the Go meets it by construction: it skips only an unchanged value). -/
theorem kept_from_old (w : Wr) (f : Field) (h : judged w f = false) : w.oldLive = true ∧ w.new f = w.old f := by
  simp only [judged, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, bne_eq_false_iff_eq] at h
  exact ⟨h.1.1, h.2⟩

lemma edgeOkJ_eq (jd asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) (f : Field) :
    edgeOkJ jd asks tok rows w f = true ↔
      (jd w f = true → ∀ i, w.new f = some i → rows (w.tgt f) i = true) ∧
      (asks w f = true → (w.new f).isSome = true → holds tok (w.tgt f) .get = true) := by
  cases h : w.new f <;> cases ha : asks w f <;> cases hj : jd w f <;> simp [edgeOkJ, h, ha, hj, and_comm]

lemma all_congr_mem {l : List Field} {p q : Field → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l <;> simp_all

/-- Rule: "check A passes iff the rows let the actor get the target of every edge the write names (every edge of a
create or a restore), and the token holds the read name of the target of every edge the client's body names and the
write changes". -/
theorem checkA_iff (tok : Tok) (rows : Rows) (w : Wr) :
    checkA tok rows w = true ↔
      (∀ f ∈ w.fields, judged w f = true → ∀ i, w.new f = some i → rows (w.tgt f) i = true) ∧
      (∀ f ∈ w.fields, w.body f = true → w.new f ≠ w.old f → (w.new f).isSome = true →
        holds tok (w.tgt f) .get = true) := by
  simp only [checkA, checkAWith, checkAJ, List.all_eq_true, edgeOkJ_eq, asksTok, Bool.and_eq_true, bne_iff_ne,
    ne_eq]
  constructor
  · intro h
    exact ⟨fun f hf => (h f hf).1, fun f hf hb hn => (h f hf).2 ⟨hb, hn⟩⟩
  · rintro ⟨h1, h2⟩ f hf
    exact ⟨h1 f hf, fun ⟨hb, hn⟩ => h2 f hf hb hn⟩

/-- Rule: "check A reads the token through the edges the body names only": two tokens that agree on the read name of
the target of every body-named changed edge get the same answer from check A. -/
theorem token_read_through_body_edges (tok tok' : Tok) (rows : Rows) (w : Wr)
    (h : ∀ f ∈ w.fields, asksTok w f = true → holds tok (w.tgt f) .get = holds tok' (w.tgt f) .get) :
    checkA tok rows w = checkA tok' rows w := by
  simp only [checkA, checkAWith, checkAJ]
  apply all_congr_mem
  intro f hf
  unfold edgeOkJ
  cases w.new f with
  | none => rfl
  | some i =>
    cases ha : asksTok w f
    · simp
    · simp [h f hf ha]

/-- Rule (founding rule, "one action = one operationId + one scope"): a write whose client body names no edge it
changes commits iff the token passes the operation's one name and the rows allow every judged target; for a checked
token, iff it holds `<plural>:<op>` and the rows allow. -/
theorem one_action_one_scope (l : List Scope) (rows : Rows) (r : Res) (op : Op) (w : Wr)
    (hb : ∀ f ∈ w.fields, asksTok w f = false) :
    commit (some l) rows r op w = (check l r op && rowsOk rows w) := by
  simp only [commit, commitWith, commitJ, holds]
  congr 1
  simp only [checkAJ, rowsOk]
  apply all_congr_mem
  intro f hf
  unfold edgeOkJ
  cases w.new f <;> simp [hb f hf]

/-- Corollary: the token holding the operation's one name only commits whenever the rows allow. -/
theorem one_name_suffices (rows : Rows) (r : Res) (op : Op) (w : Wr)
    (hb : ∀ f ∈ w.fields, asksTok w f = false) :
    commit (some [(r, scopeOf op)]) rows r op w = rowsOk rows w := by
  rw [one_action_one_scope _ rows r op w hb]; simp [check]

/-- Rule: "a body-named edge still needs its scope": an edge the client's body names and the write changes, whose
target's read name a checked token lacks, is refused, whatever the rows allow. -/
theorem body_edge_needs_scope (l : List Scope) (rows : Rows) (w : Wr) {f : Field} {i : Id}
    (hf : f ∈ w.fields) (hb : w.body f = true) (hi : w.new f = some i) (hn : w.new f ≠ w.old f)
    (hl : (w.tgt f, Verb.read) ∉ l) :
    checkA (some l) rows w = false := by
  by_contra hc
  rw [Bool.not_eq_false, checkA_iff] at hc
  have := hc.2 f hf hb hn (by simp [hi])
  simp [holds, check, scopeOf, hl] at this

/-- Rule: "the rows judge the edges the write names": a write check A passes names, in each edge the body names
or whose value the write changes (every edge of a create or a restore), only a target the rows let the actor get, whatever the token
holds. -/
theorem rows_judge_named_edges (tok : Tok) (rows : Rows) (w : Wr) (h : checkA tok rows w = true) :
    ∀ f ∈ w.fields, judged w f = true → ∀ i, w.new f = some i → rows (w.tgt f) i = true :=
  ((checkA_iff tok rows w).1 h).1

/-- Rule: "a create and a restore judge all": when the record before is not live, check A passing means the
rows let the actor get every target the record names, whoever filled the edge. -/
theorem rows_judge_every_edge_of_create_restore (tok : Tok) (rows : Rows) (w : Wr) (hc : w.oldLive = false)
    (h : checkA tok rows w = true) : ∀ f ∈ w.fields, ∀ i, w.new f = some i → rows (w.tgt f) i = true :=
  fun f hf => rows_judge_named_edges tok rows w h f hf (by simp [judged, hc])

/-- Rule: "the narrowing adds no edge the rows refuse": every edge of a record check A passes is an edge the live record before already named, or one the rows allow. -/
theorem rows_judge_new_edges (tok : Tok) (rows : Rows) (w : Wr) (h : checkA tok rows w = true) :
    ∀ f ∈ w.fields, ∀ i, w.new f = some i → (w.oldLive = true ∧ w.old f = some i) ∨ rows (w.tgt f) i = true := by
  intro f hf i hi
  cases hj : judged w f
  · obtain ⟨h1, h2⟩ := kept_from_old w f hj
    exact .inl ⟨h1, h2 ▸ hi⟩
  · exact .inr (rows_judge_named_edges tok rows w h f hf hj i hi)

/-- Rule: "check A reads nothing of a kept target": two rows that agree on the targets of the judged edges give
the same answer, so a kept target's visibility or liveness never shows in it. -/
theorem checkA_reads_judged_rows (tok : Tok) (rows rows' : Rows) (w : Wr)
    (h : ∀ f ∈ w.fields, judged w f = true → ∀ i, w.new f = some i → rows (w.tgt f) i = rows' (w.tgt f) i) :
    checkA tok rows w = checkA tok rows' w := by
  simp only [checkA, checkAWith, checkAJ]
  apply all_congr_mem
  intro f hf
  unfold edgeOkJ
  cases hn : w.new f with
  | none => rfl
  | some i =>
    cases hj : judged w f
    · simp
    · simp [h f hf hj i hn]

/-- Rule: "the 400 names exactly the missed judged fields": for an unchecked token, check A passes iff no
judged edge misses. -/
theorem checkA_none_iff_missed (rows : Rows) (w : Wr) : checkA none rows w = true ↔ missed rows w = [] := by
  simp only [checkA, checkAWith, checkAJ, missed, missedJ, List.all_eq_true, List.filter_eq_nil_iff]
  refine forall_congr' fun f => imp_congr_right fun _ => ?_
  cases hn : w.new f <;> cases hj : judged w f <;> simp [edgeOkJ, hn, hj, holds]

/-- Rule: "the body names by presence, never by value": the fields the 400 names do not depend on the stored
value of a field the body names (`o` may differ from `old` there, and only there). A field the body does not name
is judged by value; a Hook that maps a request value to a Ref is the module's (`resolve_through_get_no_oracle`). -/
theorem missed_ignores_old (rows : Rows) (w : Wr) (o : Field → Option Id)
    (ho : ∀ f, w.body f = false → o f = w.old f) :
    missed rows { w with old := o } = missed rows w := by
  simp only [missed, missedJ]
  apply List.filter_congr
  intro f _
  cases hb : w.body f
  · simp [judged, hb, ho f hb]
  · simp [judged, hb]

/-- Rule: for an unchecked token, check A's answer does not depend on the stored value of a field the body
names: a body that sends a guess of a hidden stored target is answered the same whether the guess is right or not. -/
theorem checkA_ignores_old (rows : Rows) (w : Wr) (o : Field → Option Id)
    (ho : ∀ f, w.body f = false → o f = w.old f) :
    checkA none rows { w with old := o } = checkA none rows w := by
  rw [Bool.eq_iff_iff, checkA_none_iff_missed, checkA_none_iff_missed, missed_ignores_old rows w o ho]

/-! ## Witness and controls: the mint -/

/-- Resources: `user` 0, `api_key` 1, `note` 2. -/
def user : Res := 0
def apiKey : Res := 1
def note : Res := 2

/-- A login narrowed to `notes:read api_keys:create`. -/
def narrowed : List Scope := [(note, .read), (apiKey, .create)]

/-- The mint: the body names no edge; the Hook sets `actor_id` (field 0, to `user`) to the minter, user 7. -/
def mint : Wr where
  fields := [0]
  tgt := fun _ => user
  body := fun _ => false
  old := fun _ => none
  new := fun f => if f = 0 then some 7 else none

/-- A create of a note whose body names `assignee_id` (field 0, to `user`) as user 7. -/
def assign : Wr := { mint with body := fun _ => true }

/-- A PATCH of that note, live, whose body sends `assignee_id` = 7 again, unchanged. -/
def resend : Wr := { assign with oldLive := true, old := assign.new }

/-- That create, its Hook overwriting the body's user 7 with user 8. -/
def overwrite : Wr := { assign with new := fun f => if f = 0 then some 8 else none }

/-- Rows that let the actor get user 7 (their own record, `own-record`); rows that let them get none. -/
def ownRow : Rows := fun r i => r == user && i == 7
def noRow : Rows := fun _ _ => false

/-- Witness and controls, one conjunct each (the Go test list):
(1) z0: the narrowed login mints with no `users:read`;
(2) an earlier z0 (`asksChanged`) refuses it;
(3) a body-named edge to `user` without `users:read` is refused;
(4) with `users:read` it commits;
(5) control `asksNone`: without the body condition that edge commits without `users:read`;
(6) rows that refuse the get of user 7 refuse the mint, the token holding every name;
(7) an unchecked token is judged by the rows alone: refused under `noRow`, committed under `ownRow`;
(8) a PATCH that sends the edge again unchanged asks no name;
(9) a Hook that overwrites the body-named user 7 with user 8 is still asked: refused without `users:read`, the rows
allowing every get. -/
theorem mint_cases :
    commit (some narrowed) ownRow apiKey .create mint = true ∧
    commitWith asksChanged (some narrowed) ownRow apiKey .create mint = false ∧
    commit (some ((note, .create) :: narrowed)) ownRow note .create assign = false ∧
    commit (some ((user, .read) :: (note, .create) :: narrowed)) ownRow note .create assign = true ∧
    commitWith asksNone (some ((note, .create) :: narrowed)) ownRow note .create assign = true ∧
    commit (some ((user, .read) :: narrowed)) noRow apiKey .create mint = false ∧
    commit none noRow apiKey .create mint = false ∧ commit none ownRow apiKey .create mint = true ∧
    commit (some [(note, .patch)]) ownRow note .patch resend = true ∧
    commit (some ((note, .create) :: narrowed)) (fun _ _ => true) note .create overwrite = false := by
  decide

/-! ## Witness and controls: the hidden-after-link control of the narrowing

The note linked user 7 (`assign`, committed under `ownRow`, `mint_cases` (4)); then the actor's get grant on user 7 is
withdrawn (`noRow`). -/

/-- A PATCH of another field of the linked note: the body names no Ref, the Hook leaves it; the edge to user 7 is
kept. -/
def keep : Wr := { assign with body := fun _ => false, oldLive := true, old := assign.new }

/-- A PATCH whose body names `assignee_id` = 7 while the note names user 8: a wrong guess of the stored target. -/
def guessWrong : Wr := { resend with old := fun f => if f = 0 then some 8 else none }

/-- The restore of the note, deleted after the link: it names user 7 as it did. -/
def revive : Wr := { keep with oldLive := false }

/-- A PATCH of another field whose Hook sets the Ref to user 8. -/
def hookSets : Wr := { keep with new := fun f => if f = 0 then some 8 else none }

/-- Rows that let the actor get user 8 only. -/
def row8 : Rows := fun r i => r == user && i == 8

/-- Witness and controls, one conjunct each (the Go test list):
(1) z0: after the grant is withdrawn a PATCH of another field commits, and (2) with the grant it gets the same answer;
(3) the rule before the narrowing (`judgedAll`) refused it: the re-check the 17 `get` rows existed for;
(4) a body that sends user 7 again is refused: named by presence, whatever the value;
(5) a right guess (`resend`) and a wrong one (`guessWrong`) of the stored hidden target get the same answer;
(6) control `judgedByValue`: named by comparing values, the right guess commits and the wrong one is refused, an
oracle for the stored target;
(7) the restore of the note is refused under `noRow` and commits under `ownRow`: a restore judges all;
(8) a Hook that sets the kept Ref to user 8 is judged: refused under `ownRow`, committed under `row8`;
(9) control `judgedBodyOnly` (a Hook's change not judged): that write commits under `ownRow` and adds an edge to user 8,
which the rows refuse: the value term of `judged` is what `kept_from_old` and `rows_judge_new_edges` rest on. -/
theorem named_cases :
    commit (some [(note, .patch)]) noRow note .patch keep = true ∧
    commit (some [(note, .patch)]) ownRow note .patch keep = true ∧
    commitJ judgedAll asksTok (some [(note, .patch)]) noRow note .patch keep = false ∧
    commit (some [(note, .patch)]) noRow note .patch resend = false ∧
    (commit none noRow note .patch resend = false ∧ commit none noRow note .patch guessWrong = false) ∧
    (commitJ judgedByValue asksTok none noRow note .patch resend = true ∧
      commitJ judgedByValue asksTok none noRow note .patch guessWrong = false) ∧
    (commit (some [(note, .restore)]) noRow note .restore revive = false ∧
      commit (some [(note, .restore)]) ownRow note .restore revive = true) ∧
    (commit (some [(note, .patch)]) ownRow note .patch hookSets = false ∧
      commit (some [(note, .patch)]) row8 note .patch hookSets = true) ∧
    (commitJ judgedBodyOnly asksTok (some [(note, .patch)]) ownRow note .patch hookSets = true ∧
      hookSets.new 0 = some 8 ∧ hookSets.old 0 ≠ some 8 ∧ ownRow user 8 = false) := by
  decide

/-! ## A Hook that resolves a request value to a Ref (the module's duty)

The engine sees a Hook only by the values it gives and gets back, so a Hook that resolves a request value (a body's
text field, a code) to the Ref's stored target leaves the field unchanged, and check A does not judge it. Resolved
through a raw read, that is an oracle on the stored target (`resolve_cases` (1), (2)). Resolved through the actor's
get, a hidden target resolves as an absent one (the Hook's own refusal), and the answer is the same whatever the
stored target (`resolve_through_get_no_oracle`). -/

/-- A PATCH of the note, live, naming user `stored`, whose Hook sets the Ref to user `i`; the body names no Ref. -/
def patchTo (stored i : Id) : Wr where
  fields := [0]
  tgt := fun _ => user
  body := fun _ => false
  oldLive := true
  old := fun f => if f = 0 then some stored else none
  new := fun f => if f = 0 then some i else none

/-- The answer of that PATCH whose Hook resolves `code` through `look` (`none`: the Hook refuses, the code resolves to
nothing; `some b`: check A's answer on the record it writes). -/
def resolving (look rows : Rows) (stored code : Id) : Option Bool :=
  if look user code then some (checkA none rows (patchTo stored code)) else none

/-- Rule: "a Hook that resolves through the actor's get is no oracle": its answer does not depend on the stored
target. -/
theorem resolve_through_get_no_oracle (rows : Rows) (stored stored' code : Id) :
    resolving rows rows stored code = resolving rows rows stored' code := by
  unfold resolving
  cases h : rows user code <;>
    simp [checkA, checkAWith, checkAJ, edgeOkJ, patchTo, judged, asksTok, holds, h]

/-- Controls: (1) a Hook that resolves code 7 by a raw read, after the grant on user 7 is withdrawn, commits when the
note names user 7 and (2) is refused when it names user 8: an oracle on the stored target; (3) resolved through the
actor's get, both are the Hook's refusal. -/
theorem resolve_cases :
    resolving (fun _ _ => true) noRow 7 7 = some true ∧ resolving (fun _ _ => true) noRow 8 7 = some false ∧
    (resolving noRow noRow 7 7 = none ∧ resolving noRow noRow 8 7 = none) := by
  decide

end Z0laws.RefScope

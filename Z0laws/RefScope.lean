import Z0laws.Scopes

/-!
# RefScope: check A asks the token's scope only for an edge the client's body names (G5e review H2, 2026-12-15)

Source: hub `tools/briefs/VERDICT-w5-g5e.md` H2 and the lead's ruling on it (`tools/briefs/plan-w5-g5e.md`, "Lead
rulings on VERDICT-w5-g5e"), under the founding rule "one action = one operationId + one scope":

> Core's check A asks the token's scope only for an edge the client's body names; an edge the module's Hook fills is
> part of the action's own operation, and the rows still judge whether the caller may get the record.

Check A (`Reference`, `Policy`) refuses a written record that names a target the actor cannot get: the rows of the
target's resource, as a get (`Policy.seen`). With z0's scope check (`Scopes`, `ScopeCheck`) a checked token is also
asked, for a target, the read name of its resource (`<plural>:read`, `Scopes.check … .get`). Before this law the
engine asked that name for every edge the write changed, so a Hook that fills an edge (an api key's `actor_id`, set to
the minter) made the mint need `users:read` as well as `api_keys:create`: two scopes for one action. Now the name is
asked for an edge the client's body names, and only then.

Model. A write as check A sees it (`Wr`): the record's Ref fields, the target resource of each, which fields the
client's body names (`body`), the record before (`old`, all `none` on a create) and the record written after the merge
and the Hook (`new`). The rows are `rows r i`: the actor can get record `i` of resource `r` (the target's own get
rule, live; `Policy.seen` of the target's resource, held fixed here). A token is `none` when it is not checked (no
Principal, an outside IdP's token without `CheckScopes`, a write under an override's mark or an inner write: Replay's
G1 and W5-OD) and `some l` for a checked one; `holds` is `Scopes.check` for a checked token and true otherwise. An
edge asks the token (`asksTok`) iff the body names its field and the record changes it from `old`: an edge the Hook
fills, and one kept from `old` (a PATCH that leaves it, a PUT that sends it again unchanged), ask the rows only. The
caller here sees every edge: for an edge the caller's mask hides, "changes" reads "names" (`MaskWrite`). The
name asked is per resource (`<plural>:read` of the field's target), so a Hook that overwrites a value the body named
asks the same name as the body's value would: the edge stays asked.

Laws.
* `checkA_iff`: check A passes iff the rows let the actor get every target the record names (body-named, Hook-filled
  or kept alike) and the token holds the read name of the target of every edge the body names and changes.
* `token_read_through_body_edges`: two tokens that agree on the read name of the targets of the body-named changed
  edges get the same answer: check A reads the token through those edges only.
* `one_action_one_scope`: a write whose body names no edge it changes commits (`commit`: the operation's own name, then
  check A) iff the token holds the operation's one name and the rows allow every target; `one_name_suffices`: the token
  holding that one name only commits whenever the rows allow. Only under that hypothesis: a body that names a Ref and
  changes it needs the operation's name and `<target>:read` (`body_edge_needs_scope`).
* `body_edge_needs_scope`: a body-named changed edge whose target's read name a checked token lacks is refused,
  whatever the rows allow.
* `rows_judge_every_edge`: a write check A passes names only targets the rows let the actor get, whatever the token
  holds and whoever filled the edge.
Witness and controls: `mint_cases` (one conjunct each, below the definitions): a mint on a login narrowed to
`notes:read api_keys:create` commits with no `users:read` (z0 after the ruling), and is refused under `asksChanged`
(z0 w5/g5e 751ebb3f, the finding reproduced); a body-named edge to `user` is refused without `users:read` and commits
with it; `asksNone` (no token asked for any edge) commits that body-named edge without `users:read`, so the body
condition is what keeps it; rows that refuse the get of the user refuse the mint whatever the token holds; an
unchecked token is judged by the rows alone; a PATCH that sends the old value again asks no name; a Hook that overwrites
a body-named value with another target is still asked.

What the Go must make true (z0 `internal/engine/refs.go` `checkTargets`, the callers of `commit`):
- [ ] the engine keeps, for each outer write, the set of fields the client's body named (the JSON keys of a create,
  PUT or PATCH body, an action's Input, a `/batch` item's body, an MCP `tools/call`'s arguments, a hypermedia form's
  fields), taken before the Hook runs and never from the record the Hook answers; a Hook cannot add a field to it;
- [ ] check A asks the token's read name of a target (the checked `canGet`) only for a Ref field in that set whose
  value the write changes from Old (`asksTok`; a Ref the caller's mask hides: every one the body names, `MaskWrite`
  `ref_by_value_breaks`); every other Ref (Hook-filled, kept, a default) is asked of the target's
  rule only (`unchecked`, as `kept` today); the rows are asked for every Ref the record names (`rows_judge_every_edge`);
- [ ] a Hook that sets a Ref from another request value (a body's text field it resolves) takes the target's read
  scope on itself: the module's duty, never core's; the rows still judge the target. A line says so in the HookSet row
  of `docs/schema.md`;
- [ ] the docs state the rule plainly (`docs/identity.md`, the scope section of `docs/schema.md` or `docs/auth.md`): a
  body-named Ref the write changes asks `<target>:read`; a Hook-filled or kept Ref asks the rows only;
- [ ] an inner write (a Hook's Writer) has no client body: its edges ask no token name (Replay G1: it asks its rows only);
- [ ] tests: a login narrowed to `{notes:read, api_keys:create, api_keys:activate}` mints a key (201) with no
  `users:read`; a body naming `actor_id` stays 422 (`generated`, the module's refusal); a create whose body names a Ref
  to `user` without `users:read` is refused (400 `unknown_reference`) and with it commits; a mint by a caller whose rows
  do not let them get their own user is refused (400 `unknown_reference`); `users:read` is removed from the narrowed
  mints of `keys_core_z0_test.go`, `tokens_z0_test.go`, `mint_rows_z0_test.go`, `TestMintRefusesForeignClaims`, and the
  demand from `docs/identity.md`; a PATCH that sends an unchanged Ref again commits on a token without `<target>:read`;
  a `/batch` item and an MCP `tools/call` that name a Ref are asked as a direct POST.

Not modelled: the record that names itself (skipped by check A, `Reference`); liveness and deletion of the target
(inside `rows`, as `Policy.seen`); the field mask; the refusal's text and status (400 `unknown_reference` either way, an
absent target and a hidden one alike, `Policy.reference_invisible_is_unknown`); the operation's own rows (`Policy`).

Records (review rev-lean-w5-g5e2, MERGE). R1: `checkA_iff` and `rows_judge_every_edge` restate the definitions; the
meaning rests on `edgeOk`, `asksTok` and `mint_cases`, which the review's mutants pin. R2: `rows` is held fixed whatever
the token's check flag; the Go keeps it so only because `unchecked` copies the scope names (a row reading
`$request.scopes` sees the same values): a change that clears them there would split the rows of a kept or Hook-filled
edge from those of a body-named one. R3: "changed" is Go `==` on the merged values; a representation that differs for
the same id fails closed (the edge is asked). R4: the Go-must list above is the test list.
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
names, the record before (`none` on a create) and the record written (after the merge and the Hook). -/
structure Wr where
  fields : List Field
  tgt : Field → Res
  body : Field → Bool
  old : Field → Option Id
  new : Field → Option Id

/-- The rows: the actor can get record `i` of resource `r` (the target's own get rule; `Policy.seen`). -/
abbrev Rows := Res → Id → Bool

/-- z0 (ruling H2): the token is asked for an edge the client's body names and the write changes. -/
def asksTok (w : Wr) (f : Field) : Bool := w.body f && w.new f != w.old f

/-- z0 w5/g5e 751ebb3f: every edge the write changes asks the token, the Hook's included. -/
def asksChanged (w : Wr) (f : Field) : Bool := w.new f != w.old f

/-- Control: no edge asks the token. -/
def asksNone (_ : Wr) (_ : Field) : Bool := false

/-- One edge under check A: nothing to check for an empty Ref; else the token (if the edge asks it) holds the read name
of the target's resource, and the rows let the actor get the target. -/
def edgeOk (asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) (f : Field) : Bool :=
  match w.new f with
  | none => true
  | some i => (!asks w f || holds tok (w.tgt f) .get) && rows (w.tgt f) i

/-- Check A with a given choice of the edges that ask the token. -/
def checkAWith (asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) : Bool :=
  w.fields.all (edgeOk asks tok rows w)

/-- z0's check A. -/
def checkA : Tok → Rows → Wr → Bool := checkAWith asksTok

/-- A write of operation `op` on resource `r` commits as far as scopes and check A go: the operation's own name, then
check A. -/
def commitWith (asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (r : Res) (op : Op) (w : Wr) : Bool :=
  holds tok r op && checkAWith asks tok rows w

def commit : Tok → Rows → Res → Op → Wr → Bool := commitWith asksTok

/-- The rows alone: every target the record names is one the actor can get. -/
def rowsOk (rows : Rows) (w : Wr) : Bool :=
  w.fields.all fun f => match w.new f with
    | none => true
    | some i => rows (w.tgt f) i

lemma edgeOk_eq (asks : Wr → Field → Bool) (tok : Tok) (rows : Rows) (w : Wr) (f : Field) :
    edgeOk asks tok rows w f = true ↔
      (∀ i, w.new f = some i → rows (w.tgt f) i = true) ∧
      (asks w f = true → (w.new f).isSome = true → holds tok (w.tgt f) .get = true) := by
  cases h : w.new f <;> cases ha : asks w f <;> simp [edgeOk, h, ha, and_comm]

lemma all_congr_mem {l : List Field} {p q : Field → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l <;> simp_all

/-- Rule: "check A passes iff the rows let the actor get every target the record names, and the token holds the read
name of the target of every edge the client's body names and the write changes". -/
theorem checkA_iff (tok : Tok) (rows : Rows) (w : Wr) :
    checkA tok rows w = true ↔
      (∀ f ∈ w.fields, ∀ i, w.new f = some i → rows (w.tgt f) i = true) ∧
      (∀ f ∈ w.fields, w.body f = true → w.new f ≠ w.old f → (w.new f).isSome = true →
        holds tok (w.tgt f) .get = true) := by
  simp only [checkA, checkAWith, List.all_eq_true, edgeOk_eq, asksTok, Bool.and_eq_true, bne_iff_ne, ne_eq]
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
  simp only [checkA, checkAWith]
  apply all_congr_mem
  intro f hf
  unfold edgeOk
  cases w.new f with
  | none => rfl
  | some i =>
    cases ha : asksTok w f
    · simp
    · simp [h f hf ha]

/-- Rule (founding rule, "one action = one operationId + one scope"): a write whose client body names no edge it
changes commits iff the token passes the operation's one name and the rows allow every target; for a checked token, iff
it holds `<plural>:<op>` and the rows allow. -/
theorem one_action_one_scope (l : List Scope) (rows : Rows) (r : Res) (op : Op) (w : Wr)
    (hb : ∀ f ∈ w.fields, asksTok w f = false) :
    commit (some l) rows r op w = (check l r op && rowsOk rows w) := by
  simp only [commit, commitWith, holds]
  congr 1
  simp only [checkAWith, rowsOk]
  apply all_congr_mem
  intro f hf
  unfold edgeOk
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

/-- Rule: "the rows still judge every edge": a write check A passes names only targets the actor can get, whatever the
token holds and whoever filled the edge (the body, the Hook, or `old`). -/
theorem rows_judge_every_edge (tok : Tok) (rows : Rows) (w : Wr) (h : checkA tok rows w = true) :
    ∀ f ∈ w.fields, ∀ i, w.new f = some i → rows (w.tgt f) i = true :=
  ((checkA_iff tok rows w).1 h).1

/-! ## Witness and controls: the mint of G5e -/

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

/-- A PATCH of that note whose body sends `assignee_id` = 7 again, unchanged. -/
def resend : Wr := { assign with old := assign.new }

/-- That create, its Hook overwriting the body's user 7 with user 8. -/
def overwrite : Wr := { assign with new := fun f => if f = 0 then some 8 else none }

/-- Rows that let the actor get user 7 (their own record, `own-record`); rows that let them get none. -/
def ownRow : Rows := fun r i => r == user && i == 7
def noRow : Rows := fun _ _ => false

/-- Witness and controls, one conjunct each (the Go test list):
(1) z0: the narrowed login mints with no `users:read`;
(2) z0 w5/g5e 751ebb3f (`asksChanged`) refuses it: the finding H2;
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

end Z0laws.RefScope

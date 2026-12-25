import Z0laws.Actions

/-!
# Scopes: the scope check is the exact name `<plural>:<op>` (story 15.7; round table 56 #7)

When an app turns on z0's automatic scope check (an option, off by default), the scope names come from the schema, one
per operation of a resource: `<plural>:read` (get), `list`, `create`, `update` (PUT), `patch`, `delete`, `restore` and
every move Catalogue assembles (`approve`, `pay`, the Digest's `activate` and `regenerate`, a file's `upload_<f>`...)
(docs/deferred.md, "Scope names come from the schema", Calvin 2026-11-30; one operation, one scope: wave 5 G2, Calvin
2026-12-12, which split `list` from `read` and `patch` from `update`). Round table 56 #7 and the owner's ruling of 2026-12-04 (policy-engine-draft §8) keep the check in Go, by
the exact name only: the implied rights of the first draft ("any scope of a resource reads it", "`create` reads its own
records") are deleted. Who may read which record is a row of the resource's table (`$request.scopes` is a fact the
rows read); the scope check grants nothing.

Model. A scope is a pair (resource, `Verb`); a token is a list of scopes. `scopeOf op` is the one name an operation
needs; `check tok r op` is the scope check. `withScopes` puts the check into the engine of `Actions` as the Rule of a
write sent to the endpoint of op `raw` (`needs`: the derived move's name, and `scopeOf raw` too for another edit, a
field outside the move's Input; a write without a move `scopeOf raw`), then the app's own Rule; the visibility of the
write is the app's own, unchanged (the scope check adds no read and takes none away).

Laws.
* `exact_scope`: for every token, resource and operation, the check passes iff the token holds `scopeOf op` of that
  resource by name; a get passes iff the token holds `read` of the resource and a list iff it holds `list`, whatever
  other scopes of it the token holds; the answer depends on that one name only (two tokens that agree on it get the
  same answer).
* `one_op_one_scope` (G2): `scopeOf` is injective: two operations never share a name, so a token granted one
  operation's name is granted no other operation by it. Control: `shared_names_break` (the names before G2: a
  `read` token lists, an `update` token patches).
* `write_needs_its_scope` (G2): every write the engine with the scope check commits was made under a token that holds
  every name of that write (`needs`: the derived move's name, and `patch` for a PATCH that carries another edit; a
  write without a move `check` of its endpoint's op, `patch` for a PATCH, `update` for a PUT), and passed the app's own
  visibility and Rule; the check reads no record.
Non-vacuity: `pay_only_commits` (a token holding only `pay` pays an order someone else created: the scope check does
not stand in for the visibility), `pay_only_reads_nothing` (the same token reads nothing by scope; `read` does not
list), `g2_write_cases` (an `update`-only token is refused a PATCH and commits the PUT; a PATCH that pays and edits
another field needs `pay` and `patch`; inside `pay`'s Input it needs `pay` alone; control `withPreG2`, the rule before
G2, commits both refused PATCHes).
Controls: `implied_read_breaks` (the first draft's implication: a token holding only `orders:pay` passes the read
check of every order, and `orders:create` the read of its own records, where z0's exact check refuses both),
`update_pays_breaks` (a check that asks `update` for every write lets an `update`-only token pay by a raw PATCH;
z0 asks for the derived move's name: 403).

Dropped (ruling rt56 #7): `action_implies_read`, `success_not_hidden`, `mem_implied`, `approve_only_unseen`,
`own_write_hides_success`, `create_hidden_without_own`, `clerk_sees_all`, `write_reads_secret`,
`scope_leaks_resource` and the defs `Right`, `implied`, `canSee`, `view`, `impO`, `crS`, `impC`, `impW`, `impR`,
`imp0` (they state or control the implication; `Secret` keeps the cut of a Secret value at every exit).

What these laws do NOT say: which records a read returns (the table's rows, `Decisions`, `Mask`); that a write's
answer or a later get shows the written record (a create answers 201 with its record; reading it again needs
`<plural>:read`: plan-157 §8); anything when the scope check is off (the default); a key's subset check at mint (Go,
§2.2 of plan-157); which edges of a written record ask the token the read name of their target (`RefScope`:
the edges the client's body names and changes only).

The world the Go must make true: the scope names are derived from Catalogue's operations and nothing else (one
function names them, read by the check, the catalogue's `Scope` column, OpenAPI and the issuer); the check of a
request compares one name, `<plural>:<op>`, with the token's scopes, by equality (no prefix, no implication, no
`own`); the write's name is the derived move's name (Actions' `derive`), so a raw PATCH that makes `approve` needs
`approve`; a get asks `read`, a list `list`, a PUT `update`, a PATCH `patch`; a write that makes a move and edits a
field outside the move's Input also asks its endpoint's op (a PATCH: `patch`); the `Scope` column of one resource's
Catalogue rows holds no name twice (`one_op_one_scope`). Tests: an `update`-only token is refused a PATCH
(`insufficient_scope`, `:patch`); a PATCH that makes an action and edits a field outside its Input with only the
action's name is refused naming `:patch`. There is no `retire` operation (round table 98: `activate` is one write on
the parent, no version is retired); no name is derived for it.

`Actions` does not tell a PATCH from a PUT (a write is a body applied to the old values): the endpoint is the
parameter `raw` of `withScopes`.
-/

namespace Z0laws.Scopes

open Z0laws.Actions

abbrev Res := Nat

/-- The scope names a schema derives for a resource: one per action endpoint. -/
inductive Verb
  | read | list | create | update | patch | delete | restore
  | move (n : Name)
deriving DecidableEq

abbrev Scope := Res × Verb

/-- The operations of a request. -/
inductive Op
  | get | list | create | update | patch | delete | restore
  | move (n : Name)
deriving DecidableEq

/-- The one scope name an operation needs. -/
def scopeOf : Op → Verb
  | .get => .read
  | .list => .list
  | .create => .create
  | .update => .update
  | .patch => .patch
  | .delete => .delete
  | .restore => .restore
  | .move n => .move n

/-- z0's scope check: the exact name, by equality. -/
def check (tok : List Scope) (r : Res) (op : Op) : Bool := decide ((r, scopeOf op) ∈ tok)

/-- Rule: "the scope check passes iff the token holds `<plural>:<op>` by name": a get needs `read` and a list `list`
whatever else the token holds, and the answer depends on that one name only. -/
theorem exact_scope (tok : List Scope) (r : Res) (op : Op) :
    (check tok r op = true ↔ (r, scopeOf op) ∈ tok) ∧
    (op = .get → (check tok r op = true ↔ (r, Verb.read) ∈ tok)) ∧
    (op = .list → (check tok r op = true ↔ (r, Verb.list) ∈ tok)) ∧
    (∀ tok' : List Scope, ((r, scopeOf op) ∈ tok ↔ (r, scopeOf op) ∈ tok') → check tok r op = check tok' r op) := by
  refine ⟨by simp [check], fun h => ?_, fun h => ?_, fun tok' h => ?_⟩
  · subst h; exact decide_eq_true_iff
  · subst h; exact decide_eq_true_iff
  · simp only [check, h]

/-- Rule (G2): "one operation, one scope": two operations of a resource never share a scope name. -/
theorem one_op_one_scope : Function.Injective scopeOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [scopeOf]

/-- The names before G2: `list` asked `read`, `patch` asked `update`. -/
def scopeOfShared : Op → Verb
  | .get | .list => .read
  | .update | .patch => .update
  | op => scopeOf op

/-- Control (G2): "with shared names, a `read` token lists and an `update` token patches": the old map is not
injective; z0's `check` refuses both. -/
theorem shared_names_break :
    scopeOfShared .list = scopeOfShared .get ∧ scopeOfShared .patch = scopeOfShared .update ∧
    ¬ Function.Injective scopeOfShared ∧
    check [(0, .read)] 0 .list = false ∧ check [(0, .update)] 0 .patch = false := by
  refine ⟨rfl, rfl, fun h => ?_, by decide, by decide⟩
  have e : Op.list = Op.get := h (show scopeOfShared .list = scopeOfShared .get from rfl)
  cases e

/-- Another edit of a write that makes move `m`: a field it changes that no move derives and that is not in `m`'s
Input (`Actions.Inputs`). -/
def otherEdit {F V : Type} [DecidableEq F] [DecidableEq V] (s : Schema F V) (ins : Inputs F) (m : Name)
    (q : Req F V) : Bool :=
  s.fields.any fun f => decide (q.old.val f ≠ q.new.val f) && (derive s f (q.old.val f) (q.new.val f)).isNone &&
    decide (f ∉ ins m)

/-- The names a write needs (G2, one operation, one scope), `raw` the op of its endpoint (`update` a PUT, `patch` a
PATCH, `move n` the route of an action, which names an action of no Enum that is never derived): a write that makes
move `m` needs `m`, and `scopeOf raw` too when it carries another edit (a PATCH: `patch`); a write without a move
needs `scopeOf raw`. -/
def needs {F V : Type} [DecidableEq F] [DecidableEq V] (s : Schema F V) (ins : Inputs F) (raw : Op) (q : Req F V) :
    List Verb := match q.action with
  | some m => .move m :: if otherEdit s ins m q then [scopeOf raw] else []
  | none => [scopeOf raw]

/-- The engine of `Actions` with the scope check on resource `r` for token `tok` and a write sent to endpoint `raw`:
the write's Rule asks every name it needs first, then the app's own Rule; the visibility is the app's own. -/
def withScopes {F V : Type} [DecidableEq F] [DecidableEq V] (base : Conf F V) (r : Res) (tok : List Scope)
    (ins : Inputs F) (raw : Op) : Conf F V :=
  { base with rule := fun q d => (needs base.s ins raw q).all (fun v => decide ((r, v) ∈ tok)) && base.rule q d }

/-- Rule: "a committed write was made under the exact names of that write" (G2): the token holds every name it needs
(the derived move's, and the endpoint's op's for another edit), a write without a move passed `check` of its
endpoint's op (a PATCH: `patch`; a PUT: `update`), the app's own visibility and Rule passed, and the scope check read
no record. -/
theorem write_needs_its_scope {F V : Type} [DecidableEq F] [DecidableEq V] (base : Conf F V) (r : Res)
    (tok : List Scope) (ins : Inputs F) (raw : Op) (cmd : Cmd F V) (now : Nat) (σ : St F V) (rec : Rec F V)
    (q : Req F V) (ev : Event F V) (h : engine (withScopes base r tok ins raw) cmd now σ = .ok rec q ev) :
    (∀ v ∈ needs base.s ins raw q, (r, v) ∈ tok) ∧ (q.action = none → check tok r raw = true) ∧
    base.vis cmd.actor σ.row σ.db = true ∧ base.rule q σ.db = true := by
  obtain ⟨hv, _, hr, _⟩ := pipe_ok h
  simp only [withScopes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  refine ⟨hr.1, fun ha => ?_, hv, hr.2⟩
  have := hr.1 (scopeOf raw) (by simp [needs, ha])
  simpa [check] using this

/-! ## Witnesses and controls (the order of `Actions`, resource 0) -/

def payOnly : List Scope := [(0, .move "pay")]
/-- No action declares an Input. -/
def noIns : Inputs Fld := fun _ => []

/-- Non-vacuity of `write_needs_its_scope`: a token holding only `pay` pays an order (the app's visibility opens it). -/
theorem pay_only_commits :
    (engine (withScopes (open_ (shop true)) 0 payOnly noIns (.move "pay")) (actionCmd 2 (.move pay) none_ 1) 0 (at_ .new)).code =
      none := by
  decide

/-- Non-vacuity of `exact_scope`: the same token reads nothing of the orders by scope, and `create` lists nothing. -/
theorem pay_only_reads_nothing :
    check payOnly 0 .get = false ∧ check payOnly 0 .list = false ∧ check [(0, .create)] 0 .list = false ∧
      check [(0, .list)] 0 .list = true ∧ check [(0, .read)] 0 .get = true ∧ check [(0, .read)] 0 .list = false := by
  decide

/-- The first draft's implication: every scope of a resource reads it (`create` its own records only). -/
def impliedRead (tok : List Scope) (r : Res) (createdByMe : Bool) : Bool :=
  tok.any fun p => decide (p.1 = r) && (decide (p.2 ≠ .create) || createdByMe)

/-- Control (rt56 #7): "with the implication, `orders:pay` passes the read check of every order and `orders:create`
of its own"; z0's exact check refuses both. -/
theorem implied_read_breaks :
    impliedRead payOnly 0 false = true ∧ check payOnly 0 .get = false ∧
    impliedRead [(0, .create)] 0 true = true ∧ check [(0, .create)] 0 .list = false := by
  decide

/-- A check that asks `update` for every write. -/
def withUpdate {F V : Type} (base : Conf F V) (r : Res) (tok : List Scope) : Conf F V :=
  { base with rule := fun q d => decide ((r, Verb.update) ∈ tok) && base.rule q d }

/-- Control (the write's name): "with `update` asked for every write, an `update`-only token pays by a raw PATCH";
z0 asks for `pay`: 403. -/
theorem update_pays_breaks :
    (engine (withUpdate (open_ (shop true)) 0 [(0, .update)]) (setStatus .paid) 0 (at_ .new)).code = none ∧
    (engine (withScopes (open_ (shop true)) 0 [(0, .update)] noIns .patch) (setStatus .paid) 0 (at_ .new)).code =
      some .forbidden := by
  decide

/-- `shop` with the note declared, so a write can carry another edit. -/
def shopN : Schema Fld S := { shop true with fields := [.status, .note] }
/-- `pay` declares the note in its Input. -/
def insPay : Inputs Fld := fun x => if x = "pay" then [.note] else []

/-- The rule before G2: the derived move's name, else `update`, whatever the endpoint and another edit. -/
def needPreG2 {F V : Type} (q : Req F V) : Verb := match q.action with
  | some m => .move m
  | none => .update

def withPreG2 {F V : Type} (base : Conf F V) (r : Res) (tok : List Scope) : Conf F V :=
  { base with rule := fun q d => decide ((r, needPreG2 q) ∈ tok) && base.rule q d }

/-- Witness and control of `write_needs_its_scope` (G2, one operation, one scope):
1. a PATCH of the note: a token holding only `update` is refused, one holding only `patch` commits it, and the same
   edit sent as a PUT commits under `update`;
2. a PATCH that pays and edits the note (outside `pay`'s Input): `pay` alone is refused, `pay` and `patch` commit it;
3. with the note in `pay`'s Input, the same PATCH commits under `pay` alone (it is the action's own body);
4. control, the rule before G2: an `update`-only token commits the PATCH of 1 and a `pay`-only token the PATCH of 2. -/
theorem g2_write_cases :
    (engine (withScopes (open_ shopN) 0 [(0, .update)] noIns .patch) (setNote .paid) 0 (at_ .new)).code =
      some .forbidden ∧
    (engine (withScopes (open_ shopN) 0 [(0, .patch)] noIns .patch) (setNote .paid) 0 (at_ .new)).code = none ∧
    (engine (withScopes (open_ shopN) 0 [(0, .update)] noIns .update) (setNote .paid) 0 (at_ .new)).code = none ∧
    (engine (withScopes (open_ shopN) 0 payOnly noIns .patch) setBoth 0 (at_ .new)).code = some .forbidden ∧
    (engine (withScopes (open_ shopN) 0 [(0, .move "pay"), (0, .patch)] noIns .patch) setBoth 0 (at_ .new)).code =
      none ∧
    (engine (withScopes (open_ shopN) 0 payOnly insPay .patch) setBoth 0 (at_ .new)).code = none ∧
    (engine (withPreG2 (open_ shopN) 0 [(0, .update)]) (setNote .paid) 0 (at_ .new)).code = none ∧
    (engine (withPreG2 (open_ shopN) 0 payOnly) setBoth 0 (at_ .new)).code = none := by
  decide

end Z0laws.Scopes

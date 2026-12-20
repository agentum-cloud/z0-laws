import Z0laws.Reference

/-!
# Policy: what an actor may see and write

A resource may have a rule. Given the actor, the operation (get, list, create, replace, patch, delete, restore; get
and list carry `includeDeleted`) and, for a write, the record before (`Old`, the row the write finds, read raw) and
after (`New`, the record a create, replace or patch writes; get and list pass neither), the rule answers a scope (a
predicate on the id and the record; in z0 a list of filters ANDed into the SQL), a denial, or an error. A denial and
an error are both a refusal, and so is a typed refusal for missing token scopes, whose reason only shapes the 403
(`ScopeRefusal`). Closed by default once a policy exists: in an app where some resource has a rule, a
resource with none is closed, and so is an app with no rule at all (an empty policy is closed,
`Kinds.empty_head_closed`). The rule is evaluated in
one place, inside the write transaction, below REST, `/batch` and `/mcp`.

* list: the records in the scope (live ones unless `includeDeleted`); get: the same lookup of one id;
* a write of an id (replace, patch, delete, restore), in z0's engine order: read the row raw (a live one for replace,
  patch and delete, as z0's `GetLive`; any one for restore); no row answers NotFound and asks no rule; build the new
  record; the hook and the field check (below); ask the rule once with `Old` and `New` (the hook's record); the new record must be in the scope (RLS `WITH CHECK`, else a
  refusal); the old record must be in the scope (else NotFound); a restore of a live record answers ok and changes
  nothing (z0's `OpRestore`);
* a create runs the hook and asks the rule with no `Old`; its new record must be in the scope, else Forbidden;
* the hook: a resource may declare one, a pure function of the actor, the operation, `Old` (`none` on a create) and
  the record built (stamped, or merged), answering a refusal (422, `invalid`) or the record to write; then the field
  check (`Check`) of that record (invalid: 422). A create, replace and patch run it, a delete and a restore build no
  record and run none. A resource without one has the identity hook (`no_hook_is_identity`);
* the remap: a refusal (a denial, an error, a new record outside the scope, a refusal of the hook or of the field
  check, as z0's failed merge check) on a row the actor cannot get (outside its
  get scope, or its get refused) answers NotFound, as an absent id does; on a row it can get, Forbidden. Without it
  any rule that denies a write tells an invisible row from an absent one (`drop_hide`);
* check A reads the actor's get scope (seeing is a get), not the scope of the write: a target the actor cannot get is
  `unknown_reference`, as if absent; a refused get hides every target. The model has one resource; in z0 the target
  is usually in another resource, and that target resource's own get policy decides. This check A reads every target
  of the record: a write here names every Ref it writes. z0's engine does not judge again a Ref that
  an update of a live record keeps (the body does not name it, its value is unchanged): `RefScope.judged`,
  `RefScope.rows_judge_new_edges`, and its liveness by `Reference.named_update_eq_step`. A create and a restore are
  unchanged;
* then the step of `Reference` runs: a policy-checked step is a refusal, a no-op or a reference step: it only restricts.

Laws: `list_iff_get`, `invisible_is_absent`, `invisible_status_any_rule`, `reference_invisible_is_unknown`,
`reference_reads_get_scope`, `write_within_scope`, `write_within_scope_after_hook` (the stored record is the hook's
and in the scope), `hook_cannot_widen`, `no_hook_is_identity`, `deny_by_default`,
`policy_only_restricts` (a restore of a live record is the one `ok` that changes nothing), `policy_preserves_inv`,
`locked_unchanged` (a rule that denies on `Old` locks a record), `restore_deleted_as_get` (a restore tells a deleted
record from an absent id only where a get does). Accepted disclosures, proved:
`referenced_ignores_scope` (check B counts invisible referrers) and `create_existing_id_discloses` (with client-chosen
ids a create tells whether an id exists outside the scope, until partition keys exist). Controls: `drop_target_scope`,
`drop_new_check`, `drop_scoped_check`, `drop_default_deny`, `drop_hide`, `drop_seen_deleted`, `scope_before_hook`.

The idempotent replay: a write of a row that takes the key (create, update, patch, delete, restore, a move, a batch)
repeated with the same `Idempotency-Key` of the same actor answers the kept answer, the snapshot of the record the
first request answered, without running the write again. It asks the rule once,
as a get with `includeDeleted` false, and tests the snapshot against that scope: a refused get answers Forbidden, a
snapshot outside the scope NotFound, as a get of an invisible or absent id; with no policy anywhere it answers the
snapshot, as before. Laws: `replay_as_get`, `replay_not_wider_than_get`, `replay_invisible_is_absent`,
`replay_no_policy`; control: `replay_unchecked`. A kept answer with no record (a plain-JSON delete's 204, `replayKept`
of `none`) replays as kept, the rule not asked: it shows nothing, the same answer under every rule
(`replay_none_discloses_nothing`, `replay_kept_not_wider_than_get`); control: `replay_none_scoped`. Not modelled for the replay: the current row (the replay tests the
SNAPSHOT against the scope now and reads no row, so a record changed, moved or deleted since is answered as the
snapshot shows it: a record moved to a team the actor cannot see still replays when the snapshot was in its scope; only
a change on the actor's side, a rule that now answers otherwise, is caught); a batch answer of several records (z0
tests every kept record; the model has one); the 24 h life of the key; the fingerprint (a different body is
`key_reused`, decided before the replay); a refusal keeps the key (the store of keys is not modelled here).
These laws are part (b) of the replay: `Replay.replayTok` first asks that the token hold every
scope name the write needed (kept with the answer), a record-less answer included, then asks `replayKept`; the store
of keys, its owner and `KeyTTL` are modelled there.

Assumed, not proved: whole commands run in one serial order (SERIALIZABLE), as in `Reference`. "Can get" is what a
get returns (`seen`, `seen_iff_get`): a live record through the get scope with `includeDeleted` false, a deleted one
through the get scope with `includeDeleted` true, as z0's get of a deleted id asks the rule a second time. It used to
ask `includeDeleted` false for both, so a rule that allows live reads and refuses deleted ones answered a restore of a
deleted record Forbidden and of an absent id NotFound (`drop_seen_deleted`). What changed with it: the remap, check A
(a deleted target fails it either way) and `WritesSeen` read a deleted record through the `includeDeleted` true scope;
`reference_invisible_is_unknown` takes its target outside the get scope of the target's own liveness (for a live target,
as before). `get` models which rows a get returns, not its Forbidden against NotFound when `includeDeleted` is set:
z0 asks the live scope first and then, for a deleted row, the scope with `includeDeleted`, and a refusal of the second
ask answers NotFound. The hook: it reads the state only through `Old` (`W.hooked_congr`), which its type gives (no
Reader); it may change `refs` only, `live` is the engine's. Not modelled: a Reader in the hook (later, with a
trigger; it would widen what the hook can tell, as a rule that reads the database); the body of the 422 (the hook's
text, which must keep record data out); the field check beyond valid or not; a hook on delete or restore. Not modelled either: a rule that reads the database (grants as user
resources, through `z0.Reader`), which can leak invisible rows through its answer; the forms of values a rule sees
(z0 passes `Record` values, an Int as `json.Number`); the merge itself and its checks (patch is modelled by the record
after the merge, so a failed merge check, which z0 also remaps, is not in the model).

World, the closed start: `deny_by_default` says a resource with no rule is closed; it says nothing about whether the
app starts. z0 decides that before it binds a port: it asks every resource's rule, for every declared operation, with
no actor and no record, and an allow (even one that narrows to nothing) counts as open; a failing table is closed; a
database error or a panic of the judge stops the start; under `WithAuth` nothing is asked. An open app asked to
listen outside loopback exits 2 naming the resources, unless `Z0_ALLOW_NO_SIGN_IN=1` (a warning at every start); on
loopback it warns; a closed app says nothing. The probe asks with no record, so a rule that admits only some record
is not seen: only a rule that denies the empty actor first is reliably closed. Go test:
`TestStartProbeDecidesBeforeAnythingIsBound`.

Note: `invisible_is_absent` holds only for rules that keep the write scope inside the get scope (`WritesSeen`). A rule
whose write scope admits a row its get scope does not may write that row, and then its status gives the row away too
(ok or a refusal against the absent id's NotFound), besides the body; `invisible_status_any_rule` names the case.
-/

namespace Z0Laws.Policy

open Z0Laws.Reference

abbrev Actor := ℕ

/-- A scope: the records an actor may see, a predicate on the id and the record. -/
abbrev Scope := Id → Rec → Prop

inductive Op | get (incl : Bool) | list (incl : Bool) | create | replace | patch | delete | restore

/-- A rule's answer: a scope, a denial, an error, or a typed refusal `insufficient scopes` (z0's
`z0.InsufficientScope(scopes...)`: the token lacks the scopes named). The last is a refusal like a denial: it only
shapes the 403 (`ScopeRefusal`). -/
inductive Answer | scope (p : Scope) | deny | error | insufficient (scopes : List String)

/-- A rule sees the actor, the operation, and for a write the record before (`Old`) and after (`New`): `Old` is the
row a targeted write finds, read raw (before any scope), `New` the record a create, replace or patch writes; get and
list pass `none`, `none`. -/
abbrev Rule := Actor → Op → Option Rec → Option Rec → Answer

set_option linter.dupNamespace false in
/-- A resource's policy: `none` is a resource with no rule. -/
abbrev Policy := Option Rule

/-- A refusal of a hook: z0 answers 422 with the hook's text (the body is not modelled). -/
inductive Refusal | invalid

/-- A hook: a pure function of the actor, the operation, the record before (`Old`, `none` on a create) and the record
the engine built (stamped, or merged), answering a refusal or the record to write. It reads nothing else (no Reader):
z0 runs it again when a serialization failure retries the transaction. It may change the user fields only (`refs`);
`live` is the engine's (z0's `deleted_at`), and what the hook answers for it is not written. -/
abbrev Hook := Actor → Op → Option Rec → Rec → Except Refusal Rec

/-- A resource without a hook: the identity hook. -/
def noHook : Hook := fun _ _ _ r => .ok r

/-- The configuration a resource sees: its own policy (`none`: no rule, closed), its hook (the identity when it
declares none) and its field check (`Check`: a record is valid or not; all valid by default). -/
structure Conf where
  pol : Policy
  hook : Hook := noHook
  valid : Rec → Bool := fun _ => true

/-- The guards of the engine; `Guards.all` is z0's engine, each other value drops one guard. -/
structure Guards where
  (target newRec refA closed hide deleted afterHook : Bool := true)

def Guards.all : Guards := {}

lemma Guards.all_target : Guards.all.target = true := rfl
lemma Guards.all_newRec : Guards.all.newRec = true := rfl
lemma Guards.all_refA : Guards.all.refA = true := rfl
lemma Guards.all_hide : Guards.all.hide = true := rfl
lemma Guards.all_deleted : Guards.all.deleted = true := rfl
lemma Guards.all_afterHook : Guards.all.afterHook = true := rfl

/-- The scope of an operation, `none` for a refusal: no rule (closed), a denial, an error. -/
def scopeOf (g : Guards) (c : Conf) (a : Actor) (op : Op) (o n : Option Rec) : Option Scope :=
  match c.pol with
  | none => if g.closed = true then none else some fun _ _ => True
  | some rule => match rule a op o n with
    | .scope p => some p
    | .deny => none
    | .error => none
    | .insufficient _ => none

open Classical in
/-- The state as the scope shows it: a record outside the scope looks absent. -/
noncomputable def view (p : Scope) (s : St) : St := fun i => (s i).bind fun r => if p i r then some r else none

inductive GetR | found (r : Rec) | notFound | forbidden

/-- A get of `i`: the lookup with the scope. -/
noncomputable def get (c : Conf) (a : Actor) (s : St) (incl : Bool) (i : Id) : GetR :=
  match scopeOf Guards.all c a (.get incl) none none with
  | none => .forbidden
  | some p => match view p s i with
    | some r => if r.live = true ∨ incl = true then .found r else .notFound
    | none => .notFound

/-- A list: the ids of the records in the scope, or `none` for a refusal. -/
def list (c : Conf) (a : Actor) (s : St) (incl : Bool) : Option (Set Id) :=
  (scopeOf Guards.all c a (.list incl) none none).map fun p => {i | ∃ r, view p s i = some r ∧ (r.live = true ∨ incl = true)}

/-- A write command; `patch i refs` carries the record after the merge. -/
inductive W
  | create (i : Id) (refs : List Id) | replace (i : Id) (refs : List Id) | patch (i : Id) (refs : List Id)
  | delete (i : Id) | restore (i : Id)

def W.op : W → Op
  | .create .. => .create | .replace .. => .replace | .patch .. => .patch | .delete _ => .delete | .restore _ => .restore

def W.id : W → Id
  | .create i _ | .replace i _ | .patch i _ | .delete i | .restore i => i

/-- The command of `Reference` it runs. -/
def W.cmd : W → Cmd
  | .create i refs => .create i refs | .replace i refs | .patch i refs => .update i refs
  | .delete i => .delete i | .restore i => .restore i

/-- The new record a create, replace or patch writes. -/
def W.new : W → Option Rec
  | .create _ refs | .replace _ refs | .patch _ refs => some ⟨true, refs⟩
  | .delete _ | .restore _ => none

/-- The targets check A reads in the state `v`: the new record's, or those of the record a restore makes live. -/
def W.refs : W → Option Rec → List Id
  | .create _ refs, _ | .replace _ refs, _ | .patch _ refs, _ => refs
  | .delete _, _ => []
  | .restore _, some r => if r.live = true then [] else r.refs
  | .restore _, none => []

/-- The target rows a write finds: a live one for replace, patch and delete (`GetLive`), any one for restore. -/
def W.sees : W → Rec → Bool
  | .restore _, _ => true
  | _, r => r.live

/-- A restore whose target is live: answered ok with nothing changed. -/
def W.restoresLive : W → Option Rec → Bool
  | .restore _, some r => r.live
  | _, _ => false

/-- Every write but a create looks up a target. -/
def W.targeted : W → Bool
  | .create .. => false
  | _ => true

/-- The answer of a write; only `ok` carries a new state. `refused` is check A (400) or a refusal of `Reference`;
`invalid` is a refusal of the hook or of the field check (422). -/
inductive WR | ok (s : St) | notFound | forbidden | refused | invalid

def lift : Res → WR
  | .ok s => .ok s
  | .refused => .refused

lemma lift_ok {r : Res} {s : St} : lift r = .ok s ↔ r = .ok s := by cases r <;> simp [lift]

open Classical in
/-- What the actor can get, row by row: a live record through the get scope with `includeDeleted` false, a deleted
record through the get scope with `includeDeleted` true (as z0's get of a deleted id asks the rule again); a refused
get shows nothing. Guard `deleted` false asks `includeDeleted` false for a deleted record too (the law before). -/
noncomputable def seen (g : Guards) (c : Conf) (a : Actor) (s : St) : St := fun i => (s i).bind fun r =>
  match scopeOf g c a (.get (g.deleted && !r.live)) none none with
  | some pg => if pg i r then some r else none
  | none => none

lemma view_some {p : Scope} {s : St} {i : Id} {r : Rec} (h : view p s i = some r) : s i = some r := by
  rcases hs : s i with _ | r' <;> simp [view, hs] at h ⊢; exact h.2

lemma seen_some {g : Guards} {c : Conf} {a : Actor} {s : St} {i : Id} {r : Rec} (h : seen g c a s i = some r) :
    s i = some r := by
  rcases hs : s i with _ | r' <;> simp only [seen, hs, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  split at h <;> [split_ifs at h; skip] <;> simp_all

lemma get_found {c : Conf} {a : Actor} {s : St} {incl : Bool} {i : Id} {r : Rec}
    (h : get c a s incl i = .found r) : s i = some r := by
  unfold get at h; split at h
  · cases h
  rename_i p _
  rcases hv : view p s i with _ | r' <;> simp only [hv] at h
  · cases h
  · split_ifs at h; cases h; exact view_some hv

/-- "Can get" is "get returns it": the actor sees `r` at `i` exactly when a get of `i`, with `includeDeleted` true
for a deleted record and false for a live one, returns `r`. -/
lemma seen_iff_get {c : Conf} {a : Actor} {s : St} {i : Id} {r : Rec} :
    seen Guards.all c a s i = some r ↔ get c a s (!r.live) i = .found r := by
  constructor
  · intro h
    have hs := seen_some h
    simp only [seen, get, hs, view, Option.bind_some, Guards.all_deleted, Bool.true_and] at h ⊢
    cases hg : scopeOf Guards.all c a (.get !r.live) none none <;> simp only [hg] at h ⊢
    · cases h
    · split_ifs at h ⊢; simp_all
  · intro h
    have hs := get_found h
    simp only [seen, get, hs, view, Option.bind_some, Guards.all_deleted, Bool.true_and] at h ⊢
    cases hg : scopeOf Guards.all c a (.get !r.live) none none <;> simp only [hg] at h ⊢
    · cases h
    · split_ifs at h ⊢; simp_all

/-- Reference's own check A, over all rows, passes once check A over what the actor can get has passed. -/
lemma checkA_of_seen {g : Guards} {c : Conf} {a : Actor} {s : St} {i : Id} {refs : List Id}
    (h : CheckA (seen g c a s) i refs) : CheckA s i refs := fun t ht hti =>
  let ⟨r, h1, h2⟩ := h t ht hti; ⟨r, seen_some h1, h2⟩

/-- The row a write finds, read raw (no scope): a live one for replace, patch and delete, any one for restore; a
create finds none. This is the rule's `Old`. -/
def W.old (w : W) (s : St) : Option Rec := if w.targeted = true then (s w.id).filter w.sees else none

/-- The answer of a refusal `x` (Forbidden for a denial, an error, a new record outside the scope; `invalid` for a
refusal of the hook or of the field check): NotFound on a target the actor cannot get (the remap, guard `hide`), as for
an absent id; `x` otherwise. One remap for both, as z0's `hide` in `target`. -/
noncomputable def refusal (g : Guards) (c : Conf) (a : Actor) (s : St) (w : W) (x : WR := .forbidden) : WR :=
  if g.hide = true ∧ w.targeted = true ∧ seen g c a s w.id = none then .notFound else x

/-- The same write with the record `refs` names (a create, replace or patch); a delete and a restore are unchanged. -/
def W.withRefs : W → List Id → W
  | .create i _, refs => .create i refs | .replace i _, refs => .replace i refs | .patch i _, refs => .patch i refs
  | w, _ => w

/-- The write after the hook and the field check, `none` for a refusal of either: a create, replace or patch runs the
hook with the actor, the operation, `Old` (read raw) and the record built, then checks the record it answers; a
delete and a restore build no record and run no hook. -/
def W.hooked (w : W) (c : Conf) (a : Actor) (s : St) : Option W :=
  match w.new with
  | none => some w
  | some n => match c.hook a w.op (w.old s) n with
    | .error _ => none
    | .ok h => if c.valid ⟨true, h.refs⟩ = true then some (w.withRefs h.refs) else none

open Classical in
/-- The tail of a write once its new record is known: the rule is asked once with `Old` and `nq` (the record the
rule sees as `New`); `nq` must be in the scope (else a refusal); the old record must be in the scope (else
NotFound); check A over what the actor can get; then `Reference` (whose own check A then always passes,
`checkA_of_seen`). -/
noncomputable def core (g : Guards) (c : Conf) (a : Actor) (s : St) (w : W) (nq : Option Rec) : WR :=
  match scopeOf g c a w.op (w.old s) nq with
  | none => refusal g c a s w
  | some p =>
    if g.newRec = true ∧ ∃ n, nq = some n ∧ ¬ p w.id n then refusal g c a s w
    else if g.target = true ∧ ∃ r, w.old s = some r ∧ ¬ p w.id r then .notFound
    else if w.restoresLive (w.old s) = true then .ok s
    else if g.refA = true ∧ ¬ CheckA (seen g c a s) w.id (w.refs (w.old s)) then .refused
    else lift (step Checks.all s w.cmd)

/-- A policy-checked write, in z0's engine order: a target with no row answers NotFound (no hook and no rule is
asked); the hook and the field check (a refusal of either is `invalid`, remapped as any refusal); then `core` with the
hook's record as `New`. Guard `afterHook` false asks the rule with the record before the hook and writes the hook's
(the scope tested before the hook). -/
noncomputable def pstep (g : Guards) (c : Conf) (a : Actor) (s : St) (w : W) : WR :=
  if w.targeted = true ∧ w.old s = none then .notFound else
  match w.hooked c a s with
  | none => refusal g c a s w .invalid
  | some w' => core g c a s w' (if g.afterHook = true then w'.new else w.new)

@[simp] lemma W.withRefs_id (w : W) (refs : List Id) : (w.withRefs refs).id = w.id := by cases w <;> rfl
@[simp] lemma W.withRefs_op (w : W) (refs : List Id) : (w.withRefs refs).op = w.op := by cases w <;> rfl
@[simp] lemma W.withRefs_targeted (w : W) (refs : List Id) : (w.withRefs refs).targeted = w.targeted := by cases w <;> rfl
@[simp] lemma W.withRefs_old (w : W) (refs : List Id) (s : St) : (w.withRefs refs).old s = w.old s := by cases w <;> rfl
@[simp] lemma W.withRefs_restoresLive (w : W) (refs : List Id) (o : Option Rec) :
    (w.withRefs refs).restoresLive o = w.restoresLive o := by cases w <;> rfl

/-- The hooked write is the same write (id, operation, target) with, at most, other refs. -/
lemma W.hooked_some {w w' : W} {c : Conf} {a : Actor} {s : St} (h : w.hooked c a s = some w') :
    ∃ refs, w' = w.withRefs refs := by
  unfold W.hooked at h; split at h
  · cases h; exact ⟨[], by cases w <;> simp_all [W.new, W.withRefs]⟩
  · split at h
    · cases h
    · split_ifs at h; cases h; exact ⟨_, rfl⟩

/-- The hook reads the state only through `Old`. -/
lemma W.hooked_congr {w : W} {c : Conf} {a : Actor} {s t : St} (h : w.old s = w.old t) :
    w.hooked c a s = w.hooked c a t := by simp [W.hooked, h]

/-- The new record of a hooked write: the one the hook answered, with `live` stamped, and valid. -/
lemma W.hooked_new {w w' : W} {c : Conf} {a : Actor} {s : St} {n : Rec} (hn : w.new = some n)
    (h : w.hooked c a s = some w') :
    ∃ hr, c.hook a w.op (w.old s) n = .ok hr ∧ c.valid ⟨true, hr.refs⟩ = true ∧ w'.new = some ⟨true, hr.refs⟩ := by
  unfold W.hooked at h; rw [hn] at h; simp only at h; split at h
  · cases h
  · rename_i hr hh; split_ifs at h with hv; cases h
    exact ⟨hr, hh, hv, by cases w <;> simp_all [W.new, W.withRefs]⟩

/-- A resource without a hook and with every record valid: the hook changes nothing. -/
lemma W.hooked_noHook {w : W} {c : Conf} {a : Actor} {s : St} (hh : c.hook = noHook)
    (hv : c.valid = fun _ => true) : w.hooked c a s = some w := by
  cases w <;> simp [W.hooked, W.new, noHook, W.withRefs, hh, hv]

/-- Rule: "a resource without a hook is the identity hook: today's behaviour is the special case". With no hook and
every record valid, a write is the engine before the hook: the target lookup, then `core` with the record built as
`New`, whatever the guards. -/
theorem no_hook_is_identity {g : Guards} {c : Conf} {a : Actor} {s : St} {w : W} (hh : c.hook = noHook)
    (hv : c.valid = fun _ => true) :
    pstep g c a s w = if w.targeted = true ∧ w.old s = none then .notFound else core g c a s w w.new := by
  simp only [pstep, W.hooked_noHook hh hv, ite_self]

/-- Rule: "an id is in the list of an actor exactly when get returns it under the same scope". -/
theorem list_iff_get {c : Conf} {a : Actor} {s : St} {incl : Bool} {p : Scope}
    (hl : scopeOf Guards.all c a (.list incl) none none = some p)
    (hg : scopeOf Guards.all c a (.get incl) none none = some p) :
    list c a s incl = some {i | ∃ r, get c a s incl i = .found r} := by
  simp only [list, hl, Option.map_some, Option.some.injEq]
  ext i; simp only [Set.mem_ofPred_eq, get, hg]
  cases view p s i <;> simp; split_ifs <;> simp_all

lemma W.old_restore {s : St} {i : Id} : (W.restore i).old s = s i := by
  cases h : s i <;> simp [W.old, W.targeted, W.id, h, Option.filter, W.sees]

lemma W.old_refs (w : W) (s : St) : w.refs (w.old s) = w.refs (s w.id) := by
  cases w with
  | restore i => rw [W.old_restore]; rfl
  | _ => rfl

lemma W.old_restoresLive (w : W) (s : St) : w.restoresLive (w.old s) = w.restoresLive (s w.id) := by
  cases w with
  | restore i => rw [W.old_restore]; rfl
  | _ => simp [W.restoresLive]

lemma W.old_some {w : W} {s : St} {r : Rec} (h : w.old s = some r) : s w.id = some r := by
  unfold W.old at h; split at h
  · rcases hs : s w.id with _ | r' <;> simp_all [Option.filter]
  · cases h

lemma W.old_congr {w : W} {s t : St} (h : s w.id = t w.id) : w.old s = w.old t := by simp [W.old, h]

lemma refusal_ne_ok {g : Guards} {c : Conf} {a : Actor} {s s' : St} {w : W} : refusal g c a s w ≠ .ok s' := by
  unfold refusal; split_ifs <;> simp

lemma refusal_invalid_ne_ok {g : Guards} {c : Conf} {a : Actor} {s s' : St} {w : W} :
    refusal g c a s w .invalid ≠ .ok s' := by
  unfold refusal; split_ifs <;> simp

/-- A write past the target lookup and the hook is `core` of the hooked write. -/
lemma pstep_core {g : Guards} {c : Conf} {a : Actor} {s : St} {w w' : W}
    (h0 : ¬ (w.targeted = true ∧ w.old s = none)) (hw : w.hooked c a s = some w') :
    pstep g c a s w = core g c a s w' (if g.afterHook = true then w'.new else w.new) := by
  simp only [pstep, if_neg h0, hw]

/-- A successful write passed the target lookup and the hook, and `core` of the hooked write answered ok. -/
lemma pstep_ok {g : Guards} {c : Conf} {a : Actor} {s s' : St} {w : W} (h : pstep g c a s w = .ok s') :
    ∃ w', w.hooked c a s = some w' ∧ core g c a s w' (if g.afterHook = true then w'.new else w.new) = .ok s' := by
  unfold pstep at h
  by_cases h0 : w.targeted = true ∧ w.old s = none
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  rcases hw : w.hooked c a s with _ | w' <;> rw [hw] at h
  · exact absurd h refusal_invalid_ne_ok
  · exact ⟨w', rfl, h⟩

/-- `core` answers Forbidden only on a create or on a target the actor can get (or with the remap dropped). -/
lemma core_forbidden {g : Guards} {c : Conf} {a : Actor} {s : St} {w : W} {nq : Option Rec}
    (h : core g c a s w nq = .forbidden) : ¬ (g.hide = true ∧ w.targeted = true ∧ seen g c a s w.id = none) := by
  intro hc
  have hr : refusal g c a s w = .notFound := ite_eq_left hc
  unfold core at h; rw [hr] at h
  rcases hsc : scopeOf g c a w.op (w.old s) nq with _ | p <;> rw [hsc] at h
  · cases h
  · simp only at h; split_ifs at h; first | cases h | (cases hs : step Checks.all s w.cmd; all_goals simp [hs, lift] at h)

/-- A write answers Forbidden only on a create or on a target the actor can get (or with the remap dropped). -/
lemma pstep_forbidden {g : Guards} {c : Conf} {a : Actor} {s : St} {w : W} (h : pstep g c a s w = .forbidden) :
    ¬ (g.hide = true ∧ w.targeted = true ∧ seen g c a s w.id = none) := by
  intro hc
  unfold pstep at h
  by_cases h0 : w.targeted = true ∧ w.old s = none
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  rcases hw : w.hooked c a s with _ | w' <;> rw [hw] at h
  · simp [refusal, hc] at h
  · obtain ⟨refs, rfl⟩ := W.hooked_some hw
    exact core_forbidden h (by simpa using hc)

/-- The rule lets the actor write only records it can get: a record in a write scope, for any `Old` and `New`, that
the operation can find (a live one, or any one for a restore) is in the actor's get scope (with `includeDeleted` true
for a deleted record, as `seen`). -/
def WritesSeen (c : Conf) (a : Actor) (op : Op) : Prop :=
  ∀ o n p i r, scopeOf Guards.all c a op o n = some p → p i r → (r.live = true ∨ op = .restore) →
    ∃ pg, scopeOf Guards.all c a (.get !r.live) none none = some pg ∧ pg i r

/-- The row a write finds is live, unless the write is a restore. -/
lemma W.old_live {w : W} {s : St} {r : Rec} (h : w.old s = some r) : r.live = true ∨ w.op = .restore := by
  cases w <;> simp_all [W.old, W.targeted, W.sees, W.op]

/-- A targeted write of a row the actor cannot get answers NotFound, whatever the hook answers, unless the rule's own
write scope, asked with that row as `Old` and the hook's record as `New`, contains the row. -/
lemma invisible_target {c : Conf} {a : Actor} {s : St} {w : W} (ht : w.targeted = true)
    (hv : seen Guards.all c a s w.id = none) :
    pstep Guards.all c a s w = .notFound ∨
      ∃ w' p r, w.hooked c a s = some w' ∧ scopeOf Guards.all c a w.op (w.old s) w'.new = some p ∧
        w.old s = some r ∧ p w.id r := by
  rcases ho : w.old s with _ | r
  · left; simp [pstep, ht, ho]
  have h0 : ¬ (w.targeted = true ∧ w.old s = none) := by simp [ho]
  rcases hw : w.hooked c a s with _ | w'
  · left; simp [pstep, ht, ho, hw, refusal, hv, Guards.all_hide]
  obtain ⟨refs, rfl⟩ := W.hooked_some hw
  rw [pstep_core h0 hw, Guards.all_afterHook, if_pos rfl]
  rcases hsc : scopeOf Guards.all c a w.op (some r) (w.withRefs refs).new with _ | p
  · left; simp [core, ho, hsc, refusal, ht, hv, Guards.all_hide]
  · by_cases hp : p w.id r
    · exact .inr ⟨_, p, r, rfl, ho ▸ hsc, rfl, hp⟩
    · left; simp [core, ho, hsc, refusal, ht, hv, Guards.all_hide, Guards.all_newRec, Guards.all_target, hp]
      exact ite_self _

lemma invisible_target_ws {c : Conf} {a : Actor} {s : St} {w : W} (ht : w.targeted = true)
    (hv : seen Guards.all c a s w.id = none) (hw : WritesSeen c a w.op) : pstep Guards.all c a s w = .notFound := by
  rcases invisible_target ht hv with h | ⟨_, p, r, _, hsc, ho, hp⟩
  · exact h
  · obtain ⟨pg, hg, hpg⟩ := hw _ _ _ _ _ hsc hp (W.old_live ho)
    have hs := W.old_some ho
    simp [seen, Guards.all_deleted, hg, hs, hpg] at hv

/-- Rule: "two states that agree on the records inside the scope give identical answers to get/update/delete: the
answer for an invisible id equals the answer for a nonexistent id". Get answers are equal when the states agree on the
get scope. A write answers NotFound in one state exactly when in the other, and Forbidden likewise, when the states
agree on what the actor can get and the rule lets the actor write only records it can get (`WritesSeen`): the rule
now reads `Old` raw, so a rule whose write scope is wider than its get scope can write a row the actor cannot read
(`invisible_status_any_rule`). It holds for every hook: the hook reads the state only through `Old`, and its refusal
on a row the actor cannot get is remapped as any refusal. Not claimed: a visible target's `ok` against `refused`,
which `Reference` decides over all rows (`referenced_ignores_scope`, `create_existing_id_discloses`). -/
theorem invisible_is_absent {c : Conf} {a : Actor} {s t : St} :
    (∀ incl pg i, scopeOf Guards.all c a (.get incl) none none = some pg → view pg s = view pg t →
      get c a s incl i = get c a t incl i) ∧
    (∀ w, seen Guards.all c a s = seen Guards.all c a t → WritesSeen c a w.op →
      (pstep Guards.all c a s w = .notFound ↔ pstep Guards.all c a t w = .notFound) ∧
      (pstep Guards.all c a s w = .forbidden ↔ pstep Guards.all c a t w = .forbidden)) := by
  refine ⟨fun incl pg i hg hag => by simp only [get, hg, hag], fun w hseen hw => ?_⟩
  by_cases hinv : w.targeted = true ∧ seen Guards.all c a s w.id = none
  · rw [invisible_target_ws hinv.1 hinv.2 hw, invisible_target_ws hinv.1 (hseen ▸ hinv.2) hw]; simp
  · have hold : w.old t = w.old s := by
      by_cases ht : w.targeted = true
      · rcases hs : seen Guards.all c a s w.id with _ | r
        · exact absurd ⟨ht, hs⟩ hinv
        · exact W.old_congr ((seen_some (hseen ▸ hs)).trans (seen_some hs).symm)
      · simp [W.old, ht]
    unfold pstep; rw [hold, W.hooked_congr hold]
    rcases hk : w.hooked c a s with _ | w'
    · simp [refusal, ← hseen]
    · obtain ⟨refs, rfl⟩ := W.hooked_some hk
      classical
      unfold core refusal
      simp only [W.withRefs_old, W.withRefs_op, hold, ← hseen, Guards.all_afterHook, eq_self_iff_true, ite_true, ↓reduceIte]
      rcases hsc : scopeOf Guards.all c a w.op (w.old s) (w.withRefs refs).new with _ | p <;>
        simp only [hsc] <;>
        (try simp only [W.withRefs_id, W.withRefs_targeted, W.withRefs_old, W.withRefs_restoresLive]) <;>
        (try split_ifs) <;> cases step Checks.all s (w.withRefs refs).cmd <;>
        cases step Checks.all t (w.withRefs refs).cmd <;> simp [lift]

/-- Rule: "a refusal on a row the actor cannot get is never Forbidden, whatever the rule: no rule turns 403 against
404 into a test of existence; the answer is the absent id's NotFound unless the rule lets the actor write that row".
For a replace, patch, delete or restore of a row the actor cannot get, under any rule and any hook: the answer is
never Forbidden (nor the hook's 422); it is NotFound, the answer for the absent id, unless the rule's own write scope,
asked with that row as `Old`, contains the row (a rule that lets the actor write what it cannot read); and the absent
id answers NotFound. -/
theorem invisible_status_any_rule {c : Conf} {a : Actor} {s : St} {w : W} (ht : w.targeted = true)
    (hv : seen Guards.all c a s w.id = none) :
    pstep Guards.all c a s w ≠ .forbidden ∧
    (pstep Guards.all c a s w = .notFound ∨
      ∃ w' p r, w.hooked c a s = some w' ∧ scopeOf Guards.all c a w.op (w.old s) w'.new = some p ∧
        w.old s = some r ∧ p w.id r) ∧
    pstep Guards.all c a (Function.update s w.id none) w = .notFound := by
  exact ⟨fun h => pstep_forbidden h ⟨Guards.all_hide, ht, hv⟩, invisible_target ht hv, by simp [pstep, ht, W.old]⟩


lemma view_hide {p : Scope} {s : St} {i : Id} {r : Rec} (hs : s i = some r) (hp : ¬ p i r) :
    view p s = view p (Function.update s i none) := by
  funext j; by_cases hj : j = i
  · subst hj; simp [view, hs, hp]
  · simp [view, hj]

lemma refs_restoresLive {w : W} {o : Option Rec} {t : Id} (h : t ∈ w.refs o) : w.restoresLive o = false := by
  cases w <;> rcases o with _ | r <;> simp_all [W.refs, W.restoresLive]

/-- Rule: "a create, replace, patch or restore naming an id the actor cannot get is refused, exactly as if the id were
absent": its answer is the one of the state without that row, and it is never `ok`. The id is named by the record
the hook answered (`w'`, the hooked write), and is outside the actor's get scope, or the actor's get is refused; the
scope of the write itself does not decide. This is the answer of every judged Ref (`RefScope.judged`:
a create's, a restore's, and a replace's or patch's Ref that the body names or whose value changes); a Ref an update of a
live record keeps is not read (`RefScope.checkA_reads_judged_rows`). -/
theorem reference_invisible_is_unknown {c : Conf} {a : Actor} {s : St} {w w' : W} {t : Id} {r : Rec}
    (hw : w.hooked c a s = some w') (ht : t ∈ w'.refs (w.old s)) (hti : t ≠ w.id) (hs : s t = some r)
    (hv : ∀ pg, scopeOf Guards.all c a (.get !r.live) none none = some pg → ¬ pg t r) :
    pstep Guards.all c a s w = pstep Guards.all c a (Function.update s t none) w ∧
    ∀ s', pstep Guards.all c a s w ≠ .ok s' := by
  have e1 : w.old (Function.update s t none) = w.old s := W.old_congr (by simp [hti.symm])
  have hst : seen Guards.all c a s t = none := by
    simp only [seen, hs, Option.bind_some, Guards.all_deleted, Bool.true_and]
    cases hg : scopeOf Guards.all c a (.get !r.live) none none
    · rfl
    · simp [hv _ hg]
  have e2 : seen Guards.all c a (Function.update s t none) = seen Guards.all c a s := by
    funext j; by_cases hj : j = t
    · subst hj; rw [hst]; simp [seen]
    · simp [seen, hj]
  obtain ⟨refs, rfl⟩ := W.hooked_some hw
  have hA : ¬ CheckA (seen Guards.all c a s) w.id ((w.withRefs refs).refs (w.old s)) := fun h => by
    obtain ⟨_, h1, _⟩ := h t ht hti; simp [hst] at h1
  have hR := refs_restoresLive ht
  have hA' : Guards.all.refA = true ∧ ¬ CheckA (seen Guards.all c a s) w.id ((w.withRefs refs).refs (w.old s)) :=
    ⟨rfl, hA⟩
  unfold pstep; rw [e1, ← W.hooked_congr e1.symm, hw]
  classical
  unfold core refusal
  simp only [W.withRefs_old, W.withRefs_op, e1, e2, Guards.all_afterHook, eq_self_iff_true, ite_true, ↓reduceIte]
  simp only [W.withRefs_restoresLive] at hR
  rcases hsc : scopeOf Guards.all c a w.op (w.old s) (w.withRefs refs).new with _ | p <;>
    simp only [hsc] <;>
    (try simp only [W.withRefs_id, W.withRefs_targeted, W.withRefs_old, W.withRefs_restoresLive]) <;>
    (try simp only [hR, ite_eq_left hA', Bool.false_eq_true, ↓reduceIte]) <;>
    refine ⟨trivial, fun s' => ?_⟩ <;> split_ifs <;> simp

lemma step_new {s s' : St} {w : W} {n : Rec} (hn : w.new = some n) (h : step Checks.all s w.cmd = .ok s') :
    s' w.id = some n := by
  cases w <;> simp only [W.new, Option.some.injEq, reduceCtorEq] at hn <;> subst hn <;>
    simp only [W.cmd, step, W.id] at h ⊢
  · split_ifs at h; cases h; simp
  all_goals (split at h <;> [split_ifs at h; cases h]; cases h; simp)

/-- Rule: "a successful create/replace/patch leaves a record that satisfies the scope", the scope the rule answered
for that write's `Old` and `New` (the record the hook answered, `w'` being the hooked write), and the actor reads it
back with get when its get scope is the same. -/
theorem write_within_scope {c : Conf} {a : Actor} {s s' : St} {w w' : W} {p : Scope} {n : Rec}
    (hw : w.hooked c a s = some w') (hp : scopeOf Guards.all c a w.op (w.old s) w'.new = some p)
    (hn : w'.new = some n) (h : pstep Guards.all c a s w = .ok s') :
    s' w.id = some n ∧ p w.id n ∧
    (scopeOf Guards.all c a (.get false) none none = some p → get c a s' false w.id = .found n) := by
  obtain ⟨w'', hw', h⟩ := pstep_ok h
  rw [hw] at hw'; cases hw'
  obtain ⟨refs, rfl⟩ := W.hooked_some hw
  simp only [Guards.all_afterHook, eq_self_iff_true, ite_true, ↓reduceIte] at h
  have hr : w.restoresLive (w.old s) = false := by cases w <;> simp_all [W.new, W.restoresLive, W.withRefs]
  classical
  unfold core at h
  simp only [Guards.all_afterHook, ↓reduceIte, W.withRefs_old, W.withRefs_op, hp] at h
  simp only [W.withRefs_id, W.withRefs_old, W.withRefs_restoresLive, hr, Guards.all_newRec, Guards.all_target,
    Guards.all_refA, true_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3 <;> try (first | exact absurd h refusal_ne_ok | cases h)
  have hs := step_new hn (lift_ok.mp h)
  have hpn : p w.id n := by by_contra hc; exact h1 ⟨n, hn, hc⟩
  have hl : n.live = true := by cases w <;> simp only [W.new, W.withRefs, Option.some.injEq,
      reduceCtorEq] at hn <;> subst hn <;> rfl
  simp only [W.withRefs_id] at hs
  exact ⟨hs, hpn, fun hg => by simp [get, hg, view, hs, hpn, hl]⟩

/-- Rule: "the stored record is hook(rec) and satisfies the scope". A successful create, replace or patch of the
record `n` (stamped, or merged) ran the hook with the actor, the operation, `Old` and `n`; the hook answered a record
`hr`; `hr` (with `live` stamped) is valid; the rule was asked with it as `New`; it is the record stored; and it is in
the scope the rule answered. -/
theorem write_within_scope_after_hook {c : Conf} {a : Actor} {s s' : St} {w : W} {n : Rec} (hn : w.new = some n)
    (h : pstep Guards.all c a s w = .ok s') :
    ∃ hr p, c.hook a w.op (w.old s) n = .ok hr ∧ c.valid ⟨true, hr.refs⟩ = true ∧
      scopeOf Guards.all c a w.op (w.old s) (some ⟨true, hr.refs⟩) = some p ∧
      s' w.id = some ⟨true, hr.refs⟩ ∧ p w.id ⟨true, hr.refs⟩ := by
  obtain ⟨w', hw, hc⟩ := pstep_ok h
  obtain ⟨hr, hh, hv, hnew⟩ := W.hooked_new hn hw
  rcases hsc : scopeOf Guards.all c a w.op (w.old s) (some ⟨true, hr.refs⟩) with _ | p
  · obtain ⟨refs, rfl⟩ := W.hooked_some hw
    simp [core, Guards.all_afterHook, hnew, hsc] at hc; exact absurd hc refusal_ne_ok
  · obtain ⟨h1, h2, -⟩ := write_within_scope hw (hnew ▸ hsc) hnew h
    exact ⟨hr, p, hh, hv, hsc, h1, h2⟩
/-- Rule: "a hook cannot widen what the actor sees". When the rule lets the actor write only records it can get
(`WritesSeen`), whatever the hook: a successful create, replace or patch stores a record the actor can get (the hook
cannot store one outside the get scope, because the rule is asked with the hook's record and it must be in the write
scope), and a replace, patch, delete or restore of a row the actor cannot get answers NotFound, as the absent id, for
every hook (its refusal is remapped and its record never reaches the store). The hook needs nothing beyond its type:
a function of the actor, the operation, `Old` and the record built. -/
theorem hook_cannot_widen {c : Conf} {a : Actor} {s : St} {w : W} (hws : WritesSeen c a w.op) :
    (∀ s' n, w.new = some n → pstep Guards.all c a s w = .ok s' →
      ∃ r, s' w.id = some r ∧ seen Guards.all c a s' w.id = some r) ∧
    (w.targeted = true → seen Guards.all c a s w.id = none → ∀ hk : Hook,
      pstep Guards.all { c with hook := hk } a s w = .notFound ∧
      pstep Guards.all { c with hook := hk } a (Function.update s w.id none) w = .notFound) := by
  refine ⟨fun s' n hn h => ?_, fun ht hv hk => ⟨invisible_target_ws (c := { c with hook := hk }) ht hv hws,
    by simp [pstep, ht, W.old]⟩⟩
  obtain ⟨hr, p, -, -, hsc, hs', hp⟩ := write_within_scope_after_hook hn h
  obtain ⟨pg, hg, hpg⟩ := hws _ _ _ _ _ hsc hp (.inl rfl)
  have hg' : scopeOf Guards.all c a (.get false) none none = some pg := hg
  exact ⟨_, hs', by simp [seen, hs', hg', hpg, Guards.all_deleted]⟩

/-- Rule: "a resource without a rule (in every app: an empty policy is closed), or with a rule that refuses or fails on every request,
refuses every operation and leaves the state unchanged" (no refusal carries a state). A rule that refuses on every
request is one that never answers a scope: it denies, errs or asks for token scopes (`ScopeRefusal`). What changed with `Old` and
`New`: a create still answers Forbidden, but a replace, patch, delete or restore now answers NotFound, as for an
absent id: the actor can get nothing, so every target is invisible and the remap applies. With the hook, which runs
before the rule: a create the hook (or the field check) refuses answers its 422 (`invalid`). -/
theorem deny_by_default {c : Conf} {a : Actor}
    (h : c.pol = none ∨
      ∃ rule, c.pol = some rule ∧ ∀ op o n p, rule a op o n ≠ .scope p) :
    (∀ s incl i, get c a s incl i = .forbidden) ∧ (∀ s incl, list c a s incl = none) ∧
    (∀ s w, w.targeted = false → pstep Guards.all c a s w = .forbidden ∨ pstep Guards.all c a s w = .invalid) ∧
    (∀ s w, w.targeted = true → pstep Guards.all c a s w = .notFound) := by
  have hn : ∀ op o n, scopeOf Guards.all c a op o n = none := by
    obtain ⟨pol, hook, valid⟩ := c; simp only at h; intro op o n; rcases h with rfl | ⟨rule, rfl, hr⟩
    · simp [scopeOf, Guards.all]
    · cases h : rule a op o n with
      | scope p => exact absurd h (hr op o n p)
      | _ => simp [scopeOf, h]
  have hs : ∀ s, seen Guards.all c a s = fun _ => none := fun s => by
    funext i; cases s i <;> simp [seen, hn]
  refine ⟨fun s incl i => by simp [get, hn], fun s incl => by simp [list, hn], fun s w ht => ?_, fun s w ht => ?_⟩
  · rcases hw : w.hooked c a s with _ | w'
    · right; simp [pstep, ht, hw, refusal]
    · obtain ⟨refs, rfl⟩ := W.hooked_some hw
      left; simp [pstep, ht, hw, core, hn, refusal]
  · by_cases ho : w.old s = none
    · simp [pstep, ht, ho]
    rcases hw : w.hooked c a s with _ | w'
    · simp [pstep, ht, ho, hw, refusal, hs, Guards.all_hide]
    · obtain ⟨refs, rfl⟩ := W.hooked_some hw
      simp [pstep, ht, ho, hw, core, hn, refusal, hs, Guards.all_hide]

lemma view_true (s : St) : view (fun _ _ => True) s = s := by funext i; cases h : s i <;> simp [view, h]

lemma step_checkA {s : St} {w : W} (h : ¬ CheckA s w.id (w.refs (s w.id))) : step Checks.all s w.cmd = .refused := by
  cases w with
  | delete i => simp [W.refs, CheckA] at h
  | create i refs => simp_all [W.refs, W.id, W.cmd, step, Checks.all]
  | restore i =>
    classical
    simp only [W.id, W.cmd, step] at h ⊢
    rcases hs : s i with _ | r <;> simp only [hs, W.refs] at h ⊢
    refine ite_eq_right_iff.mpr fun ⟨hl, hc⟩ => absurd (hc rfl) ?_
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h; exact h
  | _ => simp only [W.refs, W.id, W.cmd, step] at h ⊢; split <;> simp_all [Checks.all]

/-- Rule: "a policy-checked step is either a refusal (state unchanged) or a step of the reference model, so a policy
can only restrict", whatever the guards and the hook: the reference step is the one of the hooked write `w'` (the same
id and operation, with the record the hook answered); the one `ok` that is no reference step is a restore of a live
record, which changes nothing. -/
theorem policy_only_restricts {g : Guards} {c : Conf} {a : Actor} {s s' : St} {w : W}
    (h : pstep g c a s w = .ok s') :
    ∃ w', w.hooked c a s = some w' ∧
      (step Checks.all s w'.cmd = .ok s' ∨ (s' = s ∧ w.restoresLive (s w.id) = true)) := by
  obtain ⟨w', hw, h⟩ := pstep_ok h
  refine ⟨w', hw, ?_⟩
  obtain ⟨refs, rfl⟩ := W.hooked_some hw
  classical
  unfold core at h
  rcases hsc : scopeOf g c a (w.withRefs refs).op ((w.withRefs refs).old s)
    (if g.afterHook = true then (w.withRefs refs).new else w.new) with _ | p <;> rw [hsc] at h
  all_goals (try simp only at h)
  all_goals (try split_ifs at h)
  all_goals first
    | exact absurd h refusal_ne_ok
    | (cases h; done)
    | (cases h; exact .inr ⟨rfl, by simp_all [W.old_restoresLive]⟩)
    | exact .inl (lift_ok.mp h)

/-- States reached from the empty state by successful policy-checked writes; each step may have its own policy and
actor (a policy may change between commands). -/
inductive PReach (g : Guards) : St → Prop
  | empty : PReach g empty
  | step {s s' : St} (c : Conf) (a : Actor) (w : W) : PReach g s → pstep g c a s w = .ok s' → PReach g s'

/-- Rule: "under any policy, reachable states keep Reference's INV", with any hook. Check B in z0 counts ALL live
referrers, visible or not, so a delete can answer 409 `referenced` because of an invisible record
(`referenced_ignores_scope`). -/
theorem policy_preserves_inv {g : Guards} {s : St} (h : PReach g s) : Inv s := by
  suffices Reach Checks.all s from reachable_inv this
  induction h with
  | empty => exact .empty
  | step _ _ w _ hst ih =>
    rcases policy_only_restricts hst with ⟨w', -, h | ⟨rfl, _⟩⟩
    · exact .step w'.cmd ih h
    · exact ih


/-! ## Concrete traces: `sC` (customer `2` naming nothing) and `sOC` (plus order `1` naming `2`) of `Reference` -/

/-- A scope that shows only records naming nothing: the customer, not the order. -/
def noRefs : Scope := fun _ r => r.refs = []

/-- A rule answering `noRefs` to every actor and operation. -/
def pol1 : Conf := { pol := some fun _ _ _ _ => .scope noRefs }

/-- A scope hiding record `1`, and a rule answering it. -/
def hide1 : Scope := fun i _ => i ≠ 1
def pol2 : Conf := { pol := some fun _ _ _ _ => .scope hide1 }

lemma view_sOC_sC : view noRefs sOC = view noRefs sC := by
  rw [show sC = Function.update sOC 1 none by funext j; by_cases h : j = 1 <;> simp [sOC, sC, empty, h]]
  exact view_hide (r := ⟨true, [2]⟩) (by simp [sOC]) (by simp [noRefs])

/-- Rule: "check B counts all live referrers, visible or not: a delete can answer 409 `referenced` because of an
invisible record", a known and accepted disclosure. `sOC` and `sC` agree on the scope `noRefs` (the order is
invisible), yet the delete of the customer is refused in `sOC` and succeeds in `sC`. -/
theorem referenced_ignores_scope :
    view noRefs sOC = view noRefs sC ∧ pstep Guards.all pol1 0 sOC (.delete 2) = .refused ∧
    pstep Guards.all pol1 0 sC (.delete 2) = .ok (Function.update sC 2 (some ⟨false, []⟩)) := by
  have hc : sC 2 = some ⟨true, []⟩ := by simp [sC]
  have hc' : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
  have hB : ¬ CheckB sOC 2 := fun h => h 1 ⟨true, [2]⟩ (by simp [sOC]) rfl (by simp) (by simp)
  have hB' : CheckB sC 2 := by
    intro j r hj _ _; by_cases h2 : j = 2
    · subst h2; simp only [hc, Option.some.injEq] at hj; subst hj; simp
    · simp [sC, h2, empty] at hj
  refine ⟨view_sOC_sC, ?_, ?_⟩
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.sees, W.restoresLive, seen,
      Guards.all, hc', noRefs, step,
      hB, Checks.all, lift, CheckA]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.sees, W.restoresLive, seen,
      Guards.all, hc, noRefs, step,
      hB', Checks.all, lift, CheckA]

/-- Rule: "a create of an id that exists outside the scope is refused while the same create of an absent id
succeeds", a known and accepted disclosure (ids are chosen by the client; until partition keys exist). `sOC` and
`sC` agree on the scope; `create 1 []` is refused in `sOC` (the invisible order holds id `1`) and succeeds in `sC`. -/
theorem create_existing_id_discloses :
    view noRefs sOC = view noRefs sC ∧ pstep Guards.all pol1 0 sOC (.create 1 []) = .refused ∧
    pstep Guards.all pol1 0 sC (.create 1 []) = .ok (Function.update sC 1 (some ⟨true, []⟩)) := by
  refine ⟨view_sOC_sC, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen,
      Guards.all, noRefs, step, sOC, sC,
      empty, CheckA, lift]

/-- Control: "drop the scope on the target lookup of update/delete, then an actor changes an invisible row". The order
`1` is invisible under `noRefs`; with the guard its delete and its replace answer NotFound, without it both succeed. -/
theorem drop_target_scope :
    view noRefs sOC 1 = none ∧
    pstep Guards.all pol1 0 sOC (.delete 1) = .notFound ∧ pstep Guards.all pol1 0 sOC (.replace 1 []) = .notFound ∧
    pstep { target := false } pol1 0 sOC (.delete 1) = .ok sOd ∧
    pstep { target := false } pol1 0 sOC (.replace 1 []) = .ok (Function.update sOC 1 (some ⟨true, []⟩)) := by
  have h1 : sOC 1 = some ⟨true, [2]⟩ := by simp [sOC]
  have hv : view noRefs sOC 1 = none := by simp [view, h1, noRefs]
  refine ⟨hv, ?_, ?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, W.sees, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, 
      noRefs, step, h1,
      checkB_sOC_1, CheckA, Checks.all, lift, sOd]

/-- Control: "drop the check on the new record, then a write moves a record out of the actor's own scope, and it is
then unreadable by the actor". The customer `2` is readable; replacing it to name itself is Forbidden with the check;
without it the write succeeds and the actor's get answers NotFound. -/
theorem drop_new_check :
    get pol1 0 sC false 2 = .found ⟨true, []⟩ ∧ pstep Guards.all pol1 0 sC (.replace 2 [2]) = .forbidden ∧
    ∃ s', pstep { newRec := false } pol1 0 sC (.replace 2 [2]) = .ok s' ∧ get pol1 0 s' false 2 = .notFound := by
  have hc : sC 2 = some ⟨true, []⟩ := by simp [sC]
  refine ⟨by simp [get, pol1, scopeOf, view, hc, noRefs], ?_, Function.update sC 2 (some ⟨true, [2]⟩), ?_, ?_⟩
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, refusal, seen, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.sees, Guards.all, view, hc, noRefs]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.sees, W.restoresLive, seen, hc,
      noRefs, step, CheckA, lift]
  · simp [get, pol1, scopeOf, view, noRefs]

/-- Control: "drop the scoped check A, then a write links to a record the actor cannot get". Under `hide1` (get scope
included) the order `1` is invisible: `create 3 [1]` is refused in `sOC` as in `sC` (where `1` is absent); without the guard it succeeds
in `sOC` (`Reference`'s check A sees all rows). -/
theorem drop_scoped_check :
    pstep Guards.all pol2 0 sOC (.create 3 [1]) = .refused ∧ pstep Guards.all pol2 0 sC (.create 3 [1]) = .refused ∧
    pstep { refA := false } pol2 0 sOC (.create 3 [1]) = .ok (Function.update sOC 3 (some ⟨true, [1]⟩)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol2, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all,
      hide1, view, step, sOC,
      sC, empty, CheckA, Live, lift]

/-- Control: "no default deny: an unconfigured resource is open although a policy exists elsewhere". With a policy in
the app and none on the resource, a create is Forbidden; without the closed default it succeeds. -/
theorem drop_default_deny :
    pstep Guards.all { pol := none } 0 empty (.create 1 []) = .forbidden ∧
    pstep { closed := false } { pol := none } 0 empty (.create 1 []) = .ok (Function.update empty 1 (some ⟨true, []⟩)) := by
  constructor <;> simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, refusal, scopeOf, Guards.all, W.targeted, W.new, W.cmd, W.refs, W.restoresLive, seen,
      step, empty, CheckA, lift]

/-- Non-vacuity: under `pol1` the list of `sOC` holds the customer and not the order, a create in the scope succeeds,
and the scope `noRefs` is answered to list and get alike, so `list_iff_get` and `write_within_scope` apply; the
hypothesis of `invisible_is_absent` holds of `sOC` and `sC`. -/
example : (get pol1 0 sOC false 1 = get pol1 0 sC false 1) ∧ list pol1 0 sOC false = some {i | ∃ r, get pol1 0 sOC false i = .found r} ∧
    get pol1 0 sOC false 2 = .found ⟨true, []⟩ ∧ get pol1 0 sOC false 1 = .notFound ∧
    pstep Guards.all pol1 0 sC (.create 3 []) = .ok (Function.update sC 3 (some ⟨true, []⟩)) := by
  refine ⟨invisible_is_absent.1 false noRefs 1 rfl view_sOC_sC, list_iff_get rfl rfl, ?_, ?_, ?_⟩
  · simp [get, pol1, scopeOf, view, sOC, sC, noRefs]
  · simp [get, pol1, scopeOf, view, sOC, noRefs]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol1, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen,
      Guards.all, noRefs, step, sC, empty,
      CheckA, lift]

/-- Non-vacuity of `reference_invisible_is_unknown`: its hypotheses hold of `create 3 [1]` in `sOC` under `hide1`. -/
example : pstep Guards.all pol2 0 sOC (.create 3 [1]) =
    pstep Guards.all pol2 0 (Function.update sOC 1 none) (.create 3 [1]) :=
  (reference_invisible_is_unknown (t := 1) (r := ⟨true, [2]⟩) (W.hooked_noHook rfl rfl) (by simp [W.refs]) (by simp [W.id])
    (by simp [sOC]) (by rintro pg ⟨⟩; simp [hide1])).1

/-- A rule whose get scope shows every record and whose write scope hides record `1`, and a rule that refuses get. -/
def pol3 : Conf := { pol := some fun _ op _ _ => match op with | .get _ => .scope fun _ _ => True | _ => .scope hide1 }
def pol4 : Conf := { pol := some fun _ op _ _ => match op with | .get _ => .deny | _ => .scope fun _ _ => True }

/-- Rule: "check A reads the actor's get scope, not the scope of the write": under `pol3` the order `1` is outside the
create scope but the actor can get it, so `create 3 [1]` in `sOC` succeeds; under `pol4` the get is refused, so every
target is invisible: `create 3 [2]` in `sC` is refused while `create 3 []` succeeds. -/
theorem reference_reads_get_scope :
    pstep Guards.all pol3 0 sOC (.create 3 [1]) = .ok (Function.update sOC 3 (some ⟨true, [1]⟩)) ∧
    pstep Guards.all pol4 0 sC (.create 3 [2]) = .refused ∧
    pstep Guards.all pol4 0 sC (.create 3 []) = .ok (Function.update sC 3 (some ⟨true, []⟩)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol3, pol4, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all,
      hide1, view, step, sOC, sC, empty, CheckA, Live, lift]

/-- Non-vacuity under all guards and the real policy `hide1`: a replace and a patch of the visible customer in `sOC`
succeed, a create naming it succeeds, and in `sBoth` the deleted customer is visible to its scope (get with
`includeDeleted`) and its restore succeeds. -/
example : pstep Guards.all pol2 0 sOC (.replace 2 []) = .ok (Function.update sOC 2 (some ⟨true, []⟩)) ∧
    pstep Guards.all pol2 0 sOC (.patch 2 [2]) = .ok (Function.update sOC 2 (some ⟨true, [2]⟩)) ∧
    pstep Guards.all pol2 0 sOC (.create 3 [2]) = .ok (Function.update sOC 3 (some ⟨true, [2]⟩)) ∧
    get pol2 0 sBoth true 2 = .found ⟨false, []⟩ ∧ get pol2 0 sBoth false 2 = .notFound ∧
    pstep Guards.all pol2 0 sBoth (.restore 2) = .ok (Function.update sBoth 2 (some ⟨true, []⟩)) := by
  have h2 : sBoth 2 = some ⟨false, []⟩ := by simp [sBoth]
  have h3 : (W.restore 2).old sBoth = some ⟨false, []⟩ := W.old_restore.trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (rw [no_hook_is_identity rfl rfl]; unfold core; rw [h3])
  all_goals
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, get, pol2, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.sees, W.restoresLive, seen,
      Guards.all, hide1, view, step,
      sOC, sC, empty, CheckA, Live, lift, h2]

/-! ## The rule sees `Old`: a locked record, and the remap -/

lemma step_other {s s' : St} {w : W} {k : Id} (h : step Checks.all s w.cmd = .ok s') (hk : k ≠ w.id) :
    s' k = s k := by
  cases w <;> simp only [W.cmd, step, W.id] at h hk
  · split_ifs at h; cases h; simp [hk]
  all_goals (split at h <;> [split_ifs at h; cases h]; cases h; simp [hk])

open Classical in
/-- A rule that denies every write whose `Old` is locked (`L`, a field of the user's record such as `locked`), and
answers as `base` otherwise. -/
noncomputable def lockRule (L : Rec → Prop) (base : Rule) : Rule :=
  fun a op o n => if ∃ r, o = some r ∧ L r then .deny else base a op o n

/-- Writes run one after another under one configuration, by any actors; a write that is not ok changes nothing. -/
noncomputable def run (g : Guards) (c : Conf) : St → List (Actor × W) → St
  | s, [] => s
  | s, (a, w) :: ws => match pstep g c a s w with
    | .ok s' => run g c s' ws
    | _ => run g c s ws

/-- Rule: "a rule that denies on `Old.locked` leaves a locked record unchanged". Under a rule that denies every write
whose `Old` is locked, a record that is locked stays exactly as it is through any sequence of writes by any actors,
whatever the rule answers otherwise and whatever the guards: an edit, a delete or a restore of it is refused (the rule
sees it as `Old`), a create of its id is refused by `Reference`, and a write of another id does not touch it. -/
theorem locked_unchanged {g : Guards} {L : Rec → Prop} {base : Rule} {s : St} {i : Id} {r : Rec}
    (hs : s i = some r) (hL : L r) (ws : List (Actor × W)) :
    run g { pol := some (lockRule L base) } s ws i = some r := by
  induction ws generalizing s with
  | nil => exact hs
  | cons aw ws ih =>
    obtain ⟨a, w⟩ := aw
    simp only [run]
    cases h : pstep g { pol := some (lockRule L base) } a s w with
    | notFound => exact ih hs
    | forbidden => exact ih hs
    | refused => exact ih hs
    | invalid => exact ih hs
    | ok s' =>
      apply ih
      by_cases hi : i = w.id
      · exfalso; subst hi
        by_cases ht : w.targeted = true
        · rcases ho : w.old s with _ | r'
          · simp [pstep, core, W.hooked, noHook, W.withRefs, ht, ho] at h
          · have hr' : r' = r := by simpa [hs] using (W.old_some ho).symm
            subst hr'
            have hn : ∀ n, scopeOf g { pol := some (lockRule L base) } a w.op (w.old s) n = none :=
              fun n => by simp [scopeOf, lockRule, ho, hL]
            obtain ⟨w', hw, hc⟩ := pstep_ok h
            obtain ⟨refs, rfl⟩ := W.hooked_some hw
            simp only [core, W.withRefs_op, W.withRefs_old, hn] at hc; exact refusal_ne_ok hc
        · obtain ⟨w', hw, h' | ⟨_, h'⟩⟩ := policy_only_restricts h
          · obtain ⟨refs, rfl⟩ := W.hooked_some hw
            cases w <;> simp_all [W.targeted, W.cmd, W.id, W.withRefs, step]
          · cases w <;> simp_all [W.targeted, W.restoresLive]
      · obtain ⟨w', hw, h' | ⟨rfl, _⟩⟩ := policy_only_restricts h
        · obtain ⟨refs, rfl⟩ := W.hooked_some hw
          rw [step_other h' (by simpa using hi), hs]
        · exact hs

/-- The user's "locked" stands for a record naming `2`; the base rule is open. -/
def locked : Rec → Prop := fun r => r.refs = [2]
noncomputable def polLock : Conf := { pol := some (lockRule locked fun _ _ _ _ => .scope fun _ _ => True) }

/-- Non-vacuity of `locked_unchanged`: under `polLock` the unlocked customer `2` of `sC` can be edited and can be
locked (replaced to name `2`); once locked, an edit is Forbidden (the actor can get it), and over the trace
lock, edit, delete the record stays locked. -/
example : pstep Guards.all polLock 0 sC (.replace 2 []) = .ok (Function.update sC 2 (some ⟨true, []⟩)) ∧
    pstep Guards.all polLock 0 sC (.replace 2 [2]) = .ok (Function.update sC 2 (some ⟨true, [2]⟩)) ∧
    pstep Guards.all polLock 0 (Function.update sC 2 (some ⟨true, [2]⟩)) (.replace 2 []) = .forbidden ∧
    run Guards.all polLock sC [(0, .replace 2 [2]), (0, .replace 2 []), (0, .delete 2)] 2 = some ⟨true, [2]⟩ := by
  have hc : sC 2 = some ⟨true, []⟩ := by simp [sC]
  have hl : run Guards.all polLock sC [(0, .replace 2 [2]), (0, .replace 2 []), (0, .delete 2)] =
      run Guards.all polLock (Function.update sC 2 (some ⟨true, [2]⟩)) [(0, .replace 2 []), (0, .delete 2)] := by
    have h : pstep Guards.all polLock 0 sC (.replace 2 [2]) = .ok (Function.update sC 2 (some ⟨true, [2]⟩)) := by
      simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, W.sees, seen, polLock, lockRule, locked, scopeOf, W.op, W.targeted, W.id,
        W.new, W.cmd, W.refs, W.restoresLive, step, hc, CheckA, lift]
    rw [run, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, W.sees, seen, polLock, lockRule, locked, scopeOf, W.op, W.targeted, W.id,
      W.new, W.cmd, W.refs, W.restoresLive, step, hc, CheckA, lift]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, W.sees, seen, polLock, lockRule, locked, scopeOf, W.op, W.targeted, W.id,
      W.new, W.cmd, W.refs, W.restoresLive, step, hc, CheckA, lift]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, refusal, W.sees, seen, view, polLock, lockRule, locked, scopeOf, W.op, W.targeted, W.id,
      W.new, Guards.all]
  · rw [hl]; exact locked_unchanged (g := Guards.all) (L := locked)
      (base := fun _ _ _ _ => .scope fun _ _ => True) (i := 2) (r := ⟨true, [2]⟩) (by simp) rfl _

/-- A rule whose get scope hides record `1` and that denies every write of an existing record (it decides on `Old`). -/
def pol5 : Conf := { pol := some fun _ op o _ => match op, o with
  | .get _, _ => .scope hide1
  | _, some _ => .deny
  | _, none => .scope fun _ _ => True }

/-- Control: "drop the remap, then any rule that denies a write tells an invisible row from an absent one by status"
(a rule that decides on `Old`, as `pol5`, is one case; a rule that denies every write leaks the same way). Under `pol5` the order `1` of `sOC` is invisible and absent in `sC`. With the remap a replace of `1` answers NotFound
in both; without it, Forbidden in `sOC` and NotFound in `sC`, so 403 against 404 tells that `1` exists. The visible
customer `2` answers Forbidden with the remap: only invisible rows are remapped. -/
theorem drop_hide :
    pstep Guards.all pol5 0 sOC (.replace 1 []) = .notFound ∧ pstep Guards.all pol5 0 sC (.replace 1 []) = .notFound ∧
    pstep { hide := false } pol5 0 sOC (.replace 1 []) = .forbidden ∧
    pstep { hide := false } pol5 0 sC (.replace 1 []) = .notFound ∧
    pstep Guards.all pol5 0 sOC (.replace 2 []) = .forbidden := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, refusal, W.sees, seen, view, pol5, hide1, scopeOf, W.op, W.targeted, W.id, W.new,
      Guards.all, sOC, sC, empty, Option.filter_some]

/-- Non-vacuity of `invisible_is_absent` and `invisible_status_any_rule`: `pol1` lets the actor write only what it can
get, and under `pol5` the hypotheses of `invisible_status_any_rule` hold of the replace of the invisible order `1`. -/
example : (∀ op, WritesSeen pol1 0 op) ∧ seen Guards.all pol5 0 sOC 1 = none ∧
    pstep Guards.all pol5 0 sOC (.replace 1 []) ≠ .forbidden := by
  refine ⟨fun op o n p i r hp hr _ => ⟨noRefs, rfl, ?_⟩, ?_, ?_⟩
  · simp only [scopeOf, pol1, Option.some.injEq] at hp; exact hp ▸ hr
  · simp [seen, pol5, scopeOf, view, hide1, sOC]
  · exact (invisible_status_any_rule (w := .replace 1 []) rfl (by simp [seen, pol5, scopeOf, view, hide1, sOC, W.id])).1

/-! ## A restore of a deleted record: "can get" is what GET returns -/

/-- Rule: "a restore tells a deleted record from an absent id only where a get of it does". For a restore of a deleted
record `r` at `i`: when the actor's get with `includeDeleted` true does not return it (the get refused, or `r`
outside that scope) and the rule refuses to restore it (a refusal, or a scope without it), the restore answers
NotFound, as the restore of the absent id does; when that get returns it and the rule refuses (a denial or an
error), Forbidden, while a restore scope without it answers NotFound (the check of `Old`); when the rule's restore
scope holds it, neither NotFound nor Forbidden (ok, or `refused` by check A or `Reference`). -/
theorem restore_deleted_as_get {c : Conf} {a : Actor} {s : St} {i : Id} {r : Rec}
    (hs : s i = some r) (hl : r.live = false) :
    (get c a s true i ≠ .found r → (∀ p, scopeOf Guards.all c a .restore (some r) none = some p → ¬ p i r) →
      pstep Guards.all c a s (.restore i) = .notFound ∧
      pstep Guards.all c a (Function.update s i none) (.restore i) = .notFound) ∧
    (get c a s true i = .found r → scopeOf Guards.all c a .restore (some r) none = none →
      pstep Guards.all c a s (.restore i) = .forbidden) ∧
    (∀ p, scopeOf Guards.all c a .restore (some r) none = some p → p i r →
      pstep Guards.all c a s (.restore i) ≠ .notFound ∧ pstep Guards.all c a s (.restore i) ≠ .forbidden) := by
  have ho : (W.restore i).old s = some r := W.old_restore.trans hs
  have hr0 : (W.restore i).hooked c a s = some (W.restore i) := rfl
  refine ⟨fun hg hp => ⟨?_, by simp [pstep, core, W.hooked, noHook, W.withRefs, W.targeted, W.old, W.id]⟩, fun hg hn => ?_, fun p hp hpi => ?_⟩
  · have hv : seen Guards.all c a s (W.restore i).id = none := by
      rcases h : seen Guards.all c a s i with _ | r'
      · exact h
      · have := seen_some h; rw [hs] at this; cases this
        exact absurd (seen_iff_get.mp h) (by simpa [hl] using hg)
    rcases invisible_target rfl hv with h | ⟨w', p, r', hw, hsc, ho', hpr⟩
    · exact h
    · rw [hr0] at hw; cases hw; rw [ho] at ho' hsc; cases ho'; exact absurd hpr (hp p hsc)
  · have hv : seen Guards.all c a s i = some r := seen_iff_get.mpr (by simpa [hl] using hg)
    simp [pstep, core, W.hooked, noHook, W.withRefs, ho, W.targeted, W.op, W.new, hn, refusal, W.id, hv]
  · have hr : (W.restore i).restoresLive (some r) = false := by simp [W.restoresLive, hl]
    rw [pstep_core (by simp [ho]) hr0]; unfold core; rw [ho]
    simp only [W.targeted, W.op, W.new, hp, hr, W.id, Guards.all_target, Guards.all_newRec, Guards.all_refA,
      Guards.all_afterHook, ↓reduceIte, ite_self]
    simp only [reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte, Option.some.injEq, exists_eq_left', hpi,
      not_true, Bool.false_eq_true, true_and]
    by_cases hA : CheckA (seen Guards.all c a s) i ((W.restore i).refs (some r)) <;>
      cases step Checks.all s (W.restore i).cmd <;> simp [hA, lift]

/-- Live reads allowed, reads of deleted records and every write refused (the case of the Go review); the same with
every get allowed; and a rule that allows everything. -/
def pol6 : Conf := { pol := some fun _ op _ _ => match op with | .get false => .scope fun _ _ => True | _ => .deny }
def pol7 : Conf := { pol := some fun _ op _ _ => match op with | .get _ => .scope fun _ _ => True | _ => .deny }
def pol8 : Conf := { pol := some fun _ _ _ _ => .scope fun _ _ => True }

/-- Non-vacuity of `restore_deleted_as_get`: in `sOd` the order `1` is deleted. Under `pol6` a live get of it answers
NotFound and a get with `includeDeleted` does not return it, and its restore answers NotFound, as the restore of the absent
`1` in `sC`; under `pol7` (the get shows it) the refused restore is Forbidden; under `pol8` the restore succeeds. -/
example : get pol6 0 sOd false 1 = .notFound ∧ get pol6 0 sOd true 1 ≠ .found ⟨false, [2]⟩ ∧
    pstep Guards.all pol6 0 sOd (.restore 1) = .notFound ∧ pstep Guards.all pol6 0 sC (.restore 1) = .notFound ∧
    pstep Guards.all pol7 0 sOd (.restore 1) = .forbidden ∧
    pstep Guards.all pol8 0 sOd (.restore 1) = .ok (Function.update sOd 1 (some ⟨true, [2]⟩)) := by
  have h1 : sOd 1 = some ⟨false, [2]⟩ := by simp [sOd]
  have h2 : sOd 2 = some ⟨true, []⟩ := by simp [sOd, sOC, sC]
  have hA := restore_deleted_as_get (c := pol6) (a := 0) h1 rfl
  have hB := restore_deleted_as_get (c := pol7) (a := 0) h1 rfl
  refine ⟨by simp [get, pol6, scopeOf, view, h1], by simp [get, pol6, scopeOf], ?_, ?_, ?_, ?_⟩
  · exact (hA.1 (by simp [get, pol6, scopeOf]) (by simp [pol6, scopeOf])).1
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.targeted, W.old, W.id, sC, empty]
  · exact hB.2.1 (by simp [get, pol7, scopeOf, view, h1]) (by simp [pol7, scopeOf])
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, pol8, scopeOf, W.op, W.targeted, W.id, W.new, W.cmd, W.refs, W.sees, W.restoresLive, seen,
      Guards.all, step, h1, h2, CheckA, Live, lift, Option.filter_some]

/-- Everything allowed except reads that include deleted records (the "hide-deleted" rule). -/
def polX : Conf := { pol := some fun _ op _ _ => match op with | .get true => .deny | _ => .scope fun _ _ => True }

/-- Non-vacuity of `WritesSeen` for replace, patch and delete under the "hide-deleted" rule: they never find a deleted
row, so `invisible_is_absent` covers them; `sOd` and `sC` agree on what the actor can get (the deleted order `1` is
hidden), and a replace of `1` answers NotFound in both. -/
example : WritesSeen polX 0 .replace ∧ WritesSeen polX 0 .patch ∧ WritesSeen polX 0 .delete ∧
    seen Guards.all polX 0 sOd = seen Guards.all polX 0 sC ∧
    pstep Guards.all polX 0 sOd (.replace 1 []) = .notFound ∧ pstep Guards.all polX 0 sC (.replace 1 []) = .notFound := by
  have ws : ∀ op, op = .replace ∨ op = .patch ∨ op = .delete → WritesSeen polX 0 op := by
    rintro op hop o n p i r - - hl
    have hl' : r.live = true := by rcases hl with h | h <;> [exact h; (rcases hop with rfl | rfl | rfl <;> cases h)]
    exact ⟨fun _ _ => True, by simp [polX, scopeOf, hl'], trivial⟩
  have hseen : seen Guards.all polX 0 sOd = seen Guards.all polX 0 sC := by
    funext j; by_cases h1 : j = 1
    · subst h1; simp [seen, polX, scopeOf, sOd, sOC, sC, empty, Guards.all]
    · by_cases h2 : j = 2
      · subst h2; simp [seen, polX, scopeOf, sOd, sOC, sC, Guards.all]
      · simp [seen, sOd, sOC, sC, empty, h1, h2]
  refine ⟨ws _ (.inl rfl), ws _ (.inr (.inl rfl)), ws _ (.inr (.inr rfl)), hseen,
    (invisible_is_absent.2 (.replace 1 []) hseen (ws _ (.inl rfl))).1.mpr ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, noHook, W.withRefs, W.targeted, W.old, W.id, W.sees, sOd, sOC, sC, empty]

/-- Control: "ask the get scope with `includeDeleted` false for a deleted record too (the law before), then a restore
tells a deleted record the actor can never read from an absent id". Under `pol6`, without guard `deleted` the restore
of the deleted order `1` of `sOd` answers Forbidden (the live get scope holds every row), the restore of the absent
`1` of `sC` NotFound: 403 against 404, though a get answers the same for both. -/
theorem drop_seen_deleted :
    pstep { deleted := false } pol6 0 sOd (.restore 1) = .forbidden ∧
    pstep { deleted := false } pol6 0 sC (.restore 1) = .notFound := by
  have h1 : sOd 1 = some ⟨false, [2]⟩ := by simp [sOd]
  constructor
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.old, refusal, seen, pol6, scopeOf, W.op, W.targeted, W.id, W.new, W.sees, h1]
  · simp [pstep, core, W.hooked, noHook, W.withRefs, W.targeted, W.old, W.id, sC, empty]

/-! ## The hook -/

/-- A hook that sets the owner (here: the record names `2`) whatever the client sent, under the scope `noRefs`. -/
def setOwner2 : Hook := fun _ _ _ r => .ok { r with refs := [2] }
def polOwn : Conf := { pol := some fun _ _ _ _ => .scope noRefs, hook := setOwner2 }

/-- Control: "if the scope is tested before the hook, a hook that sets `owner` to another id stores a record outside
the scope". Under `polOwn` a create of `3` naming nothing in `sC` is Forbidden: the rule sees the hook's record,
which names `2`, outside `noRefs`. With the scope tested before the hook (guard `afterHook` false) the same create
succeeds and stores the record naming `2`, while the scope the rule answered is `noRefs`, which does not hold it:
`write_within_scope_after_hook` fails in the controlled model. -/
theorem scope_before_hook :
    pstep Guards.all polOwn 0 sC (.create 3 []) = .forbidden ∧
    pstep { afterHook := false } polOwn 0 sC (.create 3 []) = .ok (Function.update sC 3 (some ⟨true, [2]⟩)) ∧
    Function.update sC 3 (some ⟨true, [2]⟩) 3 = some ⟨true, [2]⟩ ∧
    (∀ n, scopeOf { afterHook := false } polOwn 0 .create none n = some noRefs) ∧ ¬ noRefs 3 ⟨true, [2]⟩ := by
  refine ⟨?_, ?_, by simp, fun _ => rfl, by simp [noRefs]⟩ <;>
    simp [pstep, core, W.hooked, polOwn, setOwner2, W.withRefs, W.old, refusal, scopeOf, W.op, W.targeted, W.id,
      W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, noRefs, step, sC, empty, CheckA, Live, lift]

/-- Owner from the actor: the hook sets the record's refs to `[a]`; the rule shows every record to get and lets an
actor write only the records it owns. -/
def ownerHook : Hook := fun a _ _ r => .ok { r with refs := [a] }
def polOwner : Conf := { pol := some fun a op _ _ => match op with
  | .get _ => .scope fun _ _ => True | _ => .scope fun _ r => r.refs = [a], hook := ownerHook }

/-- A hook that refuses every write, under `hide1` (record `1` invisible). -/
def polRefuse : Conf := { pol := some fun _ _ _ _ => .scope hide1, hook := fun _ _ _ _ => .error .invalid }

/-- Non-vacuity of `write_within_scope_after_hook` and `hook_cannot_widen`: under `polOwner` actor `2` creates `3`
naming nothing and the hook stores it naming `2`, in the scope; the rule lets the actor write only what it can get.
A hook refusal is the 422 on a create and on the visible customer `2`, and NotFound on the invisible order `1`, as on
the absent `1`; without the remap (guard `hide` false) it is 422 on the invisible order: the hook would tell it from
an absent id. -/
example : pstep Guards.all polOwner 2 sC (.create 3 []) = .ok (Function.update sC 3 (some ⟨true, [2]⟩)) ∧
    (∀ op, WritesSeen polOwner 2 op) ∧
    pstep Guards.all polRefuse 0 sOC (.create 3 []) = .invalid ∧
    pstep Guards.all polRefuse 0 sOC (.replace 2 []) = .invalid ∧
    pstep Guards.all polRefuse 0 sOC (.replace 1 []) = .notFound ∧
    pstep Guards.all polRefuse 0 sC (.replace 1 []) = .notFound ∧
    pstep { hide := false } polRefuse 0 sOC (.replace 1 []) = .invalid := by
  refine ⟨?_, fun op o n p i r _ _ _ => ⟨fun _ _ => True, rfl, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, polOwner, ownerHook, polRefuse, W.withRefs, W.old, W.sees, refusal, scopeOf, W.op,
      W.targeted, W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, hide1, step, sOC, sC, empty, CheckA,
      Live, lift]


/-! ## The idempotent replay -/

open Classical in
/-- A replay of the kept answer of a write of a row that takes the key (create, update, patch, delete, restore, a
move, a batch item): the snapshot `r` of record `i` the first request answered. The rule is asked once, as
a get with `includeDeleted` false and no `Old` or `New`; a refusal (no rule, a denial, an
error) answers Forbidden, a snapshot outside the scope NotFound, a snapshot in the scope the kept answer. It reads no
row of the state: it tests the snapshot, not the record as it is now. -/
noncomputable def replay (c : Conf) (a : Actor) (i : Id) (r : Rec) : GetR :=
  match scopeOf Guards.all c a (.get false) none none with
  | none => .forbidden
  | some p => if p i r then .found r else .notFound

/-- An earlier replay: the kept answer, the rule not asked. -/
def replayUnchecked (_i : Id) (r : Rec) : GetR := .found r

/-- Rule: "a replay answers the kept answer only if a get of that kept record by the same actor would be answered
now". The replay is, by its answers, a get of the snapshot: in any state where id `i` holds the live snapshot `r`, the
replay answers what a get of `i` with `includeDeleted` false answers (found, NotFound or Forbidden). `replay` is
defined without the state and without `get`; this is proved from the two definitions and `scopeOf`. -/
theorem replay_as_get {c : Conf} {a : Actor} {s : St} {i : Id} {r : Rec} (hs : s i = some r)
    (hl : r.live = true) : replay c a i r = get c a s false i := by
  unfold replay get
  cases scopeOf Guards.all c a (.get false) none none <;> simp [view, hs, hl]
  split_ifs <;> simp [hl]

/-- Rule: "an idempotent replay is not wider than a get: it never shows what a get refuses". If a replay answers a
record, it is the kept snapshot, and a get of that record now, by the same actor, in any state holding it, answers it
too. -/
theorem replay_not_wider_than_get {c : Conf} {a : Actor} {i : Id} {r r' : Rec} (h : replay c a i r = .found r')
    (hl : r.live = true) (s : St) (hs : s i = some r) : r' = r ∧ get c a s false i = .found r := by
  have hr : r' = r := by
    unfold replay at h; split at h
    · cases h
    · split_ifs at h; cases h; rfl
  subst hr; exact ⟨rfl, (replay_as_get hs hl) ▸ h⟩

/-- Rule: "a snapshot outside the scope answers notFound, the same as a get of an invisible record: it must not tell a
record that exists from one that does not". For every rule whose get scope `p` (the scope the rule gives now) does not
hold the snapshot, the replay answers NotFound, and a get of an absent id answers NotFound too. A rule that refuses the
get answers Forbidden to both (`replay_as_get`, `replay_no_policy`). -/
theorem replay_invisible_is_absent {c : Conf} {a : Actor} {i : Id} {r : Rec} {p : Scope}
    (hp : scopeOf Guards.all c a (.get false) none none = some p) (hn : ¬ p i r) :
    replay c a i r = .notFound ∧ ∀ t : St, t i = none → get c a t false i = .notFound := by
  refine ⟨by simp [replay, hp, hn], fun t ht => by simp [get, hp, view, ht]⟩

/-- Rule: "a resource with no rule is closed (forbidden), as for a get" (an empty policy is closed,
`Kinds.empty_head_closed`). With no rule on the resource the replay answers Forbidden, as a get. -/
theorem replay_no_policy {c : Conf} {a : Actor} {i : Id} {r : Rec} (hp : c.pol = none) :
    replay c a i r = .forbidden ∧ ∀ s, get c a s false i = .forbidden := by
  refine ⟨?_, fun s => ?_⟩ <;> simp [replay, get, scopeOf, hp, Guards.all]

/-- The rule of a team: record `t` is the team, and an actor of team `t` gets and writes the team and the records that
name it (refs `[t]`). A change of the actor's team
(a membership removed) is a change of the rule the actor meets: `polTeam 2`, then `polTeam 3`. -/
def polTeam (t : Id) : Conf := { pol := some fun _ _ _ _ => .scope fun j r => j = t ∨ r.refs = [t] }

/-- Control: "an actor who lost access since still reads the old record by replaying the key". Under `polTeam 2`
actor `0` creates record `4` of team `2` (record `2` of `sC`): the first answer, the snapshot `⟨true, [2]⟩`. Its team
becomes `3`: a get of `4` answers NotFound, the old replay (`replayUnchecked`) still answers the record, the new one
NotFound. Non-vacuity: under the old team the new replay answers the snapshot (`replay_not_wider_than_get`), under the
new one the scope misses it (`replay_invisible_is_absent`). -/
theorem replay_unchecked :
    pstep Guards.all (polTeam 2) 0 sC (.create 4 [2]) = .ok (Function.update sC 4 (some ⟨true, [2]⟩)) ∧
    replay (polTeam 2) 0 4 ⟨true, [2]⟩ = .found ⟨true, [2]⟩ ∧
    get (polTeam 3) 0 (Function.update sC 4 (some ⟨true, [2]⟩)) false 4 = .notFound ∧
    replayUnchecked 4 ⟨true, [2]⟩ = .found ⟨true, [2]⟩ ∧
    replay (polTeam 3) 0 4 ⟨true, [2]⟩ = .notFound := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩ <;>
    simp [pstep, core, W.hooked, polTeam, noHook, W.withRefs, W.old, W.sees, refusal, scopeOf, W.op, W.targeted,
      W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, step, sC, empty, CheckA, Live, lift, replay, get,
      view]


/-- The answer of a replay of any kept answer: the kept answer (`some r` the record, `none` an answer with no record,
a plain-JSON delete's 204), NotFound or Forbidden. -/
inductive ReplayR | kept (k : Option Rec) | notFound | forbidden

/-- A replay of a kept answer `k` of record `i`. With a record it is `replay` (the rule asked, as a get). With no
record (`replayNone`) the kept answer is replayed as kept and the rule is not asked: there is nothing to test against
a scope and nothing to show, as a batch's record-less item already is in z0. -/
noncomputable def replayKept (c : Conf) (a : Actor) (i : Id) : Option Rec → ReplayR
  | none => .kept none
  | some r => match replay c a i r with
    | .found r' => .kept (some r')
    | .notFound => .notFound
    | .forbidden => .forbidden

/-- The replay of a kept answer with no record. -/
noncomputable def replayNone (c : Conf) (a : Actor) (i : Id) : ReplayR := replayKept c a i none

/-- An earlier z0: the single path tests the kept record against the scope with
`model.Matches`, and an absent record never matches, so a record-less kept answer answers NotFound under any scope
(Forbidden on a refused get). -/
noncomputable def replayScoped (c : Conf) (a : Actor) (i : Id) : Option Rec → ReplayR
  | none => match scopeOf Guards.all c a (.get false) none none with
    | none => .forbidden
    | some _ => .notFound
  | some r => replayKept c a i (some r)

/-- Rule: "a replay of a kept answer with no record shows nothing". Its answer is the kept answer, the same for every
configuration (every rule, hook and field check), every actor and every id, so it tells nothing of the rule now nor of
the record; it reads no row by its type (no `St`), so it is the same in every state. Proved by the definition of
`replayNone`; its weight is the control `replay_none_scoped`, where the scoped version answers differently under two
rules. -/
theorem replay_none_discloses_nothing (c c' : Conf) (a a' : Actor) (i i' : Id) :
    replayNone c a i = .kept none ∧ replayNone c a i = replayNone c' a' i' := ⟨rfl, rfl⟩

/-- Rule: "a replay never shows what a get refuses", over every kept answer. If a replay of `k` shows a record `r`,
`k` held `r`, and a get of `i` by the same actor in any state where `i` holds the live `r` answers `r`. A record-less
kept answer shows no record. -/
theorem replay_kept_not_wider_than_get {c : Conf} {a : Actor} {i : Id} {k : Option Rec} {r : Rec}
    (h : replayKept c a i k = .kept (some r)) (hl : r.live = true) (s : St) (hs : s i = some r) :
    k = some r ∧ get c a s false i = .found r := by
  cases k with
  | none => cases h
  | some r0 =>
    have key : ∀ g, replay c a i r0 = g → replayKept c a i (some r0) = .kept (some r) →
        r0 = r ∧ get c a s false i = .found r := by
      intro g hg hk
      cases g with
      | found r' =>
        simp only [replayKept, hg, ReplayR.kept.injEq, Option.some.injEq] at hk
        subst hk
        have h0 : r' = r0 := by
          unfold replay at hg; split at hg
          · cases hg
          · split_ifs at hg; cases hg; rfl
        subst h0
        exact replay_not_wider_than_get hg hl s hs
      | notFound => simp [replayKept, hg] at hk
      | forbidden => simp [replayKept, hg] at hk
    obtain ⟨rfl, hg⟩ := key _ rfl h
    exact ⟨rfl, hg⟩

/-- Control: "testing an absent snapshot against a scope answers NotFound for a delete that was done". Under
`polTeam 2` actor `0` deletes its record `4` of team `2` (answered ok, a 204 with no record kept). Replayed with the
same key under the same rule, today's scoped version (`replayScoped`) answers NotFound, as for an absent id, though
the write was done; `replayNone` answers the kept answer. The scoped version also answers Forbidden under a resource
with no rule: its answer depends on the rule, which `replay_none_discloses_nothing` forbids. -/
theorem replay_none_scoped :
    (∃ s', pstep Guards.all (polTeam 2) 0 (Function.update sC 4 (some ⟨true, [2]⟩)) (.delete 4) = .ok s') ∧
    replayScoped (polTeam 2) 0 4 none = .notFound ∧
    replayNone (polTeam 2) 0 4 = .kept none ∧
    replayScoped { pol := none } 0 4 none = .forbidden := by
  have hB : CheckB (Function.update (Function.update empty 2 (some ⟨true, []⟩)) 4 (some ⟨true, [2]⟩)) 4 := by
    intro j r hj _ hne
    by_cases h2 : j = 2
    · subst h2; simp at hj; subst hj; simp
    · simp [h2, hne, empty] at hj
  refine ⟨?_, ?_, rfl, ?_⟩ <;>
    simp [hB, pstep, core, W.hooked, polTeam, noHook, W.withRefs, W.old, W.sees, refusal, scopeOf, W.op, W.targeted,
      W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, step, sC, empty, CheckA, Live, lift, replayScoped]

end Z0Laws.Policy

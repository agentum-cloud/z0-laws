import Z0laws.Policy
import Z0laws.Scopes

/-!
# Replay: a replay asks the scopes its write needed (round table 77, item A)

At write time the engine records the scope names the write needed (its op, or its move; a move that carries another edit
asks its rule twice and needs both names, as `admits` does) and keeps them with the answer (`Kept`, `keep`), whether or
not the writing token was checked: no kept row has an empty list. A key row kept before the upgrade has no stored names:
its replay asks the row's own name (create, update, delete, restore or the move's name), never the empty list. A repeat
of the write with the same key is answered from what was kept, on ONE path for plain JSON, hypermedia and each `/batch`
item, the representation deciding only what is shown (`Kept.shows`):
* (a) the replaying token holds every kept name (`allHeld`), else Forbidden (z0: 403 `insufficient_scope`);
* (b) a record the representation shows passes today's get check: the token's `read` and the rule's get scope (`shown`,
  z0's `ReplayScope`), the get with deleted records included for a deleted record, as z0 asks the get of a deleted
  record (`Policy.seen`). The kept record of a delete is the record it hid (`live = false`): hypermedia shows it, so it
  asks (b); plain JSON answers a delete with 204 and shows nothing, so it asks (a) only (today's `ReplayDelete`).
The operation's rule is never asked again: it reads current state, which the write changed (adversary A2).

Laws.
* `replay_reads_token_and_kept` (1): the replay reads no row of the target and asks no op rule: two configurations that
  answer the gets alike answer the replay alike, whatever their rules answer for the writes, hooks and checks. Other rows
  matter only through the get rule (a team change is a change of `Conf`). Control: `reask_refuses_its_own_write`.
* `replay_needs_every_stored_scope` (2), `old_row_needs_its_op`, `keep_needs_its_names`: a token lacking one kept name,
  for an old row its op's name, for a kept row the name of any op its write asked, is Forbidden, whatever the get
  allows. Controls: `get_only_replay_lifts_scope`, `empty_names_lift_old_rows`, `empty_kept_names_lift_scope`.
* `replay_tok_not_wider_than_get`, `hyper_delete_not_wider_than_get`, `plain_shows_live` (3): a replayed record is the
  kept one, shown by the representation, the token held every kept name, and the get by the same actor and token, with
  deleted records included iff the record is deleted, answers it now; plain JSON shows no deleted record. Controls:
  `scopes_only_wider_than_get`, `live_get_shows_hidden`, `kept_names_only_shows_hidden`.
* `plain_delete_asks_kept_names_only`: a plain delete replay is kept iff (a) holds, whatever the rule and `read`.
  Witness and control: `delete_only_token_replays_its_delete`.
* G1 (wave 5, Calvin 2026-12-12), the outer operation core authenticated is the one source of scope (`Outer`,
  `firstRun`, `committed`): `first_run_scope_is_outer` (under rows that allow the transaction, the first run commits
  iff the token holds the outer names, whatever the inner requests; a scope refusal names outer names only),
  `inner_refusal_rolls_back` (an inner request its rows refuse leaves nothing committed), `first_run_within_rows` (every
  committed request, outer or inner, was allowed by its own rows), `recorded_is_the_write_check` (restated: (a) on what
  the key of `o` keeps is the first run's scope check, `Scopes.check` of each outer op for a checked token),
  `replay_asks_the_first_run`, `batch_checks_each_item` (`/batch`: each item an outer operation; the batch commits iff
  every item would, and (a) of its replay asks every item's names). Witnesses and controls: `g1_cases` (today's
  per-request check `firstRunEach`, the key that notes inner names `keepNoted`, the inner rows skipped
  `firstRunOuterOnly`), `batch_cases` (the batch as the outer operation, `batchAsOuter`).
* W5-OD (2026-12-15), an override's Do is the row's operation (`overrideRun`, the mark `rest.override` sets after
  `AsOperation`):
  `override_do_is_inner` (a Do as the request's own actor and Via whose writes are the row's write and `inner` commits
  iff `firstRun` of the row's operation with `inner` does: the token holds the row's names and every write's rows
  allow it; a scope refusal names row names only), `override_within_rows` (under any mark every committed write was
  allowed by its own rows), `other_principal_outer` (a Do as another actor or Via runs as outside an override, each
  write held to its own name). Witness and controls: `override_cases` (without the mark, z0 w5/m 95ce6e31, the
  narrowed login is refused the notice's mail create, as `firstRunEach` refuses it; another Via or actor is refused;
  a mail row's deny still denies; a token without the row's name is refused at `AsOperation`).
* `lacking_nil_iff`, `lacking_refuses`, `step_up_once` (the named refusal): one 403 names every kept name lacking and
  `read` if the representation shows a record and it is lacking; a token lacking a named one is refused; a token that
  adds them all passes the token checks. Control: `kept_names_only_challenge_twice`.
* `old_form_same_answer`, `old_form_ends_at_ttl`, `lookup_owner`, `via_splits_keys` (4): the key's owner is the actor
  and its Via; a key kept in the old form (the actor alone) is found by the same actor, any Via, with the same kept
  answer as in the new form, until `KeyTTL`; a found key is a row of the owner, new form, or old form of its actor.
  Control: in `via_splits_keys`, the old form shares the key across Vias.

Not modelled: the field mask (z0 masks with the mask `ReplayScope` returns); the order of the refusals (z0 asks the rules
before the token: a get rule that denies answers the denial; here both are Forbidden); a batch of several records (each
item is one `replayTok`); the fingerprint (`key_reused`); the write that keeps the row and the purge after `KeyTTL`.
G1: `rows : InReq → Bool` is decided per (resource, op), held fixed for the transaction: it cannot refuse one record
of a resource and allow another in the same transaction, and it reads no token (z0's rows read records and
`$request.scopes`); `inner` is not tied to `o` (a Hook may write any target, the client's body may pick it: F1, bounded
by the rows only, `first_run_within_rows`); `batchRun` holds the rows fixed across items, where an item's rows in z0
can read a row an earlier item wrote. Inner rows that read `$request.scopes` see the outer token's scopes (a Go test,
below). A Hook that swallows its Writer's error: here every inner refusal refuses (`firstRun`), z0 must make it so.
W5-OD: one Do per override (several are each their own transaction, each judged as here); a Do's writes' own Hook writes
(inner to each write, `firstRun`); `z0.Allowed` inside the override (a question, never under the mark); the override
keeps no key (it refuses an Idempotency-Key), so it has no replay.
What W5-OD does NOT say: (1) the mark is keyed on actor and Via only: a principal with that actor and Via and other
scopes or CheckScopes is unchecked under it too (trusted module code can build an unchecked authority anyway, and rows
still read that principal's own `$request.scopes`); (2) "the Do is the row's operation" is about commit only, not the
refusal kind: an override asks the token before any row (`overrideWith`), `firstRun` asks the rows first, so a token
lacking the row's name on a row that denies gets 403 insufficient_scope, not forbidden (no Go test asserts forbidden
there); (3) `override_do_is_inner`'s `hw` (the Do's writes begin with the row's own write) is the module's duty, never
checked by core: a Do that skips the row's write still commits under the row's scope, bounded by its rows
(`override_within_rows`); the general shape, for `d.who = who`, `overrideRun … = .ok ↔ allHeld tok o.names ∧
d.ws.all rows`, follows from `doRun_unchecked` and is not stated here (a note for a later story); (4) "inner" in W5-OD
means "asks no scope" (the check off), not the engine's inner write: a Do's writes have no Outer (a row testing
`$request.outer` sees none), note their scopes, and read unchecked under the mark (`readUnder`).

The world the Go must make true: every kept answer stores the names its outer operation asked (never fewer, and none of
an inner request: G1), whether or not its token was checked; the first run's scope check and the stored names come from
one function of the outer operation; an inner request (a Hook's write, nested ones included) asks its rows and no
scope; a refusal anywhere rolls the one SERIALIZABLE transaction back, also when the Hook ignores the error its Writer
returned (the engine marks the transaction failed and the commit fails; test: a Hook that drops the inner write's
error gets a 403 for the whole request, with no row, no outbox row and no key row); the outer marker is bound to its
one transaction and reaches no context that outlives it (an outbox handler, a flow step, a goroutine the Hook starts,
a later `z0.Do`: each is its own outer operation; test: an outbox handler started by activate's commit is checked by
its own name), with one exception (W5-OD): a Do the code of an override makes as the request's own actor and Via is
covered by the row's operation: its writes ask no scope (the check off) and are judged by their rows; they are not inner
in the engine's sense (no Outer is set on them); every entry point where core
authenticates an operation sets its own outer, and only core sets it: a REST operation, each `/batch` item, an MCP
`tools/call`, a hypermedia form, an override (`AsOperation`) (never the HTTP request: `batchAsOuter`; never a caller's
context value). The override's mark (W5-OD): `rest.override` sets it after `AsOperation` returns, for an override route
only, on the checked and the unchecked path alike, naming the request's actor and Via; `AsOperation` itself sets no
mark (upload and download call it too and stay unmarked); its key is core's own, unexported in `internal/model` (no
module can set or forge it); `As` and `AsHandlerFor` turn the check off, after `asPrincipal`, only when the principal
they rebuild has that actor and that Via, keeping the scope names (rows still read `$request.scopes`); the mark is read
before, or survives, `As`'s `model.Unmarked`; the comparison is never in `asPrincipal` or `authConfig.into`, which
`questionAs` shares; the mark lives on the request's context, so it covers every Do of the override, a goroutine it
starts with `context.WithoutCancel` included (the same principal); a Do as any other principal, `z0.Allowed` and
`questionAs` stay checked; a route that is not an override (upload, download, open, a module route) has no mark (tests: a narrowed login's override Does `AsHandlerFor(h,
PrincipalFrom)` and `As(PrincipalFrom)` and creates a record of another resource: 2xx and the row; a deny row on that
resource: 403, no row; `As` of another actor, and of the same actor with another Via, lacking the create's name: 403
insufficient_scope naming it; a token without the row's name: 403 naming it, the handler not run; a module route that
is not an override stays checked, an upload, download and open carry no mark; `Allowed(ctx, req, PrincipalFrom)` inside the override stays checked; identity: a
login narrowed to `users:change_password` gets 204 and one `password_changed` mail row, one narrowed to `users:link`
gets 201, the `login_identity` row and the `linked` mail); inner rows reading `$request.scopes` see the outer token's scopes (test: a row on the
inner resource that asks its own name in `$request.scopes` refuses the action for a token holding only the action's name); reads
core makes inside the action (a Hook's Get or List) follow the same rule as writes (outer scope, own rows), the answer
shows the outer record only and asks `:read` for it; `docs/schema.md` says that a Hook that writes a target the
client's body picks, or puts an inner read into the answer, widens its action to whatever the rows allow (F1, F3);
stored names are never rewritten from the op (a kept move with another edit holds two names, its op gives one: the
replay would be wider than `replay_needs_every_stored_scope` allows); rows kept before G1 or G2 ask the names their
write asked then (fail closed) and expire by `KeyTTL`, or are purged at the migration (F5); there is no `retire`
operation (round table 98: `activate` is one write on the parent, no inner request); each `/batch` item is an outer operation; a row without stored names uses its own op's name; the plain 204 of a delete asks (a) only, the
hypermedia record of a delete asks (b) with deleted records included; one row per (form, owner, key) (a unique index),
the stored owner strings of the two forms never collide; `at_` is the commit time of the first write; the lookup tries
the new form, then the old one, both only while `now < at_ + KeyTTL`.
-/

namespace Z0Laws.Replay

open Z0Laws.Reference Z0Laws.Policy

/-- A resource's name in a scope (`Scopes.Res`). -/
abbrev RName := Z0laws.Scopes.Res

/-- A scope name `<plural>:<op>` (`Scopes.Scope`). -/
abbrev TScope := Z0laws.Scopes.Scope

/-- The token of a request: `none` when its scopes are not checked (no token, or the check off: z0's `checkToken`
lets it through), `some l` its scopes. -/
abbrev Tok := Option (List TScope)

/-- The check of one name (z0's `checkToken`): by equality; an unchecked token passes. -/
def holds : Tok → TScope → Bool
  | none, _ => true
  | some l, n => decide (n ∈ l)

/-- The token holds every name of a list. -/
def allHeld (t : Tok) (ns : List TScope) : Bool := ns.all (holds t)

/-- What a key keeps: the names the write needed (`none`: a row kept before the upgrade, which stored none), the row's
op (its catalogue row: create, update, delete, restore or the move), and the record it answered with: the written
record, or for a delete the record it hid (`live = false`); `none`: an answer with no record. -/
structure Kept where
  names : Option (List TScope)
  op : Z0laws.Scopes.Op
  snap : Option Rec

/-- The names a write records: one per ask of its rule, each the exact name its own scope check asks. -/
def recorded (res : RName) (ops : List Z0laws.Scopes.Op) : List TScope :=
  ops.map fun op => (res, Z0laws.Scopes.scopeOf op)

/-- The names a replay of `k` asks: the stored names, or for a row without stored names its own op's name (never
`[]`). -/
def Kept.needed (res : RName) (k : Kept) : List TScope := k.names.getD (recorded res [k.op])

/-- The representation of an answer. -/
inductive Rep | plain | hyper

/-- Whether a representation shows a record: hypermedia every kept record; plain JSON a live one, and 204 (nothing)
for the record a delete hid. -/
def Rep.shows : Rep → Rec → Bool
  | .hyper, _ => true
  | .plain, r => r.live

/-- The kept record a representation shows. -/
def Kept.shows (rep : Rep) (k : Kept) : Option Rec := k.snap.filter rep.shows

open Classical in
/-- (b), the get check of a kept record `r` of id `i` by actor `a`: the rule's get scope, with deleted records included
iff `r` is deleted; Forbidden on a refusal, NotFound outside the scope. It reads no row of the state. -/
noncomputable def shown (c : Conf) (a : Actor) (i : Id) (r : Rec) : ReplayR :=
  match scopeOf Guards.all c a (.get (!r.live)) none none with
  | none => .forbidden
  | some p => if p i r then .kept (some r) else .notFound

/-- The replay in representation `rep` of kept answer `k` of record `i` of resource `res` by actor `a` with token
`tok`: (a), then (b) for the record the representation shows; nothing shown answers with no record. -/
noncomputable def replayTok (c : Conf) (a : Actor) (rep : Rep) (tok : Tok) (res : RName) (i : Id) (k : Kept) :
    ReplayR :=
  if allHeld tok (k.needed res) = true then
    match k.shows rep with
    | none => .kept none
    | some r => if holds tok (res, .read) = true then shown c a i r else .forbidden
  else .forbidden

/-- Today's get of `i` by actor `a` with token `tok`: the token's `read`, then the rule's get. -/
noncomputable def getTok (c : Conf) (a : Actor) (tok : Tok) (res : RName) (s : St) (incl : Bool) (i : Id) : GetR :=
  if holds tok (res, .read) = true then get c a s incl i else .forbidden

/-- (b) of a live record is Epic 5's `replayKept`: only a deleted record asks the get with deleted records. -/
theorem shown_live {c : Conf} {a : Actor} {i : Id} {r : Rec} (hl : r.live = true) :
    shown c a i r = replayKept c a i (some r) := by
  unfold shown replayKept replay
  rw [hl, Bool.not_true]
  rcases h : scopeOf Guards.all c a (.get false) none none with _ | p <;> simp only [h]
  by_cases hp : p i r <;> simp [hp]

/-! ## Law 1: a replay reads no row of the target and asks no op rule -/

/-- Rule: "a replay depends only on the token, the stored scopes and the kept snapshot". Two configurations whose rule
answers the gets of `a` alike answer every replay of `a` alike, though they may answer every write (with any `Old` and
`New`), hook and field check otherwise: the replay asks no op rule, and it takes no state, so no row of the target is
read. Other rows matter only through the get rule (a change of `Conf`, as `polTeam`). -/
theorem replay_reads_token_and_kept {c c' : Conf} {a : Actor}
    (h : ∀ incl, scopeOf Guards.all c a (.get incl) none none = scopeOf Guards.all c' a (.get incl) none none)
    (rep : Rep) (tok : Tok) (res : RName) (i : Id) (k : Kept) :
    replayTok c a rep tok res i k = replayTok c' a rep tok res i k := by
  simp only [replayTok, shown, h]

/-- A rule that lets a patch through only while the record is a draft (`refs = []`), and everything else. -/
def polDraft : Conf := { pol := some fun _ op o _ => match op, o with
  | .patch, some ⟨_, []⟩ => .scope fun _ _ => True
  | .patch, _ => .deny
  | _, _ => .scope fun _ _ => True }

/-- The mutant: ask the op's rule again at replay, `Old` the row as it is now and `New` the snapshot, then `replayTok`. -/
noncomputable def replayReask (c : Conf) (a : Actor) (tok : Tok) (res : RName) (s : St) (i : Id) (o : Op)
    (k : Kept) : ReplayR :=
  match scopeOf Guards.all c a o (s i) k.snap with
  | none => .forbidden
  | some _ => replayTok c a .hyper tok res i k

noncomputable def sDraft : St := Function.update sC 4 (some ⟨true, []⟩)
noncomputable def sSent : St := Function.update sC 4 (some ⟨true, [2]⟩)
def keptSent : Kept := ⟨some [(0, .update)], .patch, some ⟨true, [2]⟩⟩
def tokUpd : Tok := some [(0, .read), (0, .update)]

/-- Control (adversary A2): "a replay that asks the op's rule again refuses a write it committed". Actor `0` patches
draft `4` to sent under `polDraft` (committed). Replayed with the key, the mutant answers the kept record before the
write and Forbidden after it (the client would retry with a new key and write twice); `replayTok` answers the kept
record. The mutant also breaks law 1's configuration clause: `pol8` answers the gets as `polDraft` does and allows the
patch, and the mutant answers it the kept record in the same state. -/
theorem reask_refuses_its_own_write :
    pstep Guards.all polDraft 0 sDraft (.patch 4 [2]) = .ok sSent ∧
    replayReask polDraft 0 tokUpd 0 sDraft 4 .patch keptSent = .kept (some ⟨true, [2]⟩) ∧
    replayReask polDraft 0 tokUpd 0 sSent 4 .patch keptSent = .forbidden ∧
    replayReask pol8 0 tokUpd 0 sSent 4 .patch keptSent = .kept (some ⟨true, [2]⟩) ∧
    (∀ incl, scopeOf Guards.all polDraft 0 (.get incl) none none = scopeOf Guards.all pol8 0 (.get incl) none none) ∧
    replayTok polDraft 0 .hyper tokUpd 0 4 keptSent = .kept (some ⟨true, [2]⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pstep, core, W.hooked, polDraft, pol8, noHook, W.withRefs, W.old, W.sees, refusal, scopeOf, W.op, W.targeted,
      W.id, W.new, W.cmd, W.refs, W.restoresLive, seen, Guards.all, step, sC, empty, CheckA, Live, lift, replay, Policy.get,
      view, Option.filter, sDraft, sSent, replayReask, replayTok, shown, keptSent, tokUpd, allHeld, holds, Kept.needed,
      Kept.shows, Rep.shows]

/-! ## Law 2: (a) is necessary -/

/-- Rule: "a token lacking any stored scope gets forbidden, whatever the get allows", in every representation, a kept
answer with no record included. -/
theorem replay_needs_every_stored_scope (c : Conf) (a : Actor) (rep : Rep) (tok : Tok) (res : RName) (i : Id)
    (k : Kept) {n : TScope} (hn : n ∈ k.needed res) (hl : holds tok n = false) :
    replayTok c a rep tok res i k = .forbidden := by
  have ha : allHeld tok (k.needed res) = false := by
    simp only [allHeld, List.all_eq_false]
    exact ⟨n, hn, by simp [hl]⟩
  simp [replayTok, ha]

/-- Rule: "a kept row without stored names checks the row's own scope (create, update, delete, restore, or the move's
name), never `[]`". -/
theorem old_row_needs_its_op (c : Conf) (a : Actor) (rep : Rep) (tok : Tok) (res : RName) (i : Id) (k : Kept)
    (hk : k.names = none) (hl : holds tok (res, Z0laws.Scopes.scopeOf k.op) = false) :
    replayTok c a rep tok res i k = .forbidden :=
  replay_needs_every_stored_scope c a rep tok res i k (by simp [Kept.needed, hk, recorded]) hl

def keptApprove : Kept := ⟨some (recorded 0 [.move "approve"]), .move "approve", some ⟨true, [2]⟩⟩
def keptDelete : Kept := ⟨some (recorded 0 [.delete]), .delete, some ⟨false, [2]⟩⟩
def tokRead : Tok := some [(0, .read)]
def tokApprove : Tok := some [(0, .read), (0, .move "approve")]
def tokDel : Tok := some [(0, .read), (0, .delete)]
def tokDelOnly : Tok := some [(0, .delete)]

/-- Control (RFC 6749 §7, adversary A3): "a replay judged as a get only lifts the write's scope". Under `polTeam 2` a
`read` token replays the kept 200 of an `approve` and the kept record a delete hid through `replayKept`; `replayTok`
answers Forbidden to both. Non-vacuity: a token holding `read` and `approve` (or `delete`), and an unchecked token, get
the kept answer. -/
theorem get_only_replay_lifts_scope :
    replayKept (polTeam 2) 0 4 keptApprove.snap = .kept (some ⟨true, [2]⟩) ∧
    replayTok (polTeam 2) 0 .hyper tokRead 0 4 keptApprove = .forbidden ∧
    replayTok (polTeam 2) 0 .hyper tokApprove 0 4 keptApprove = .kept (some ⟨true, [2]⟩) ∧
    replayTok (polTeam 2) 0 .hyper none 0 4 keptApprove = .kept (some ⟨true, [2]⟩) ∧
    replayKept (polTeam 2) 0 4 keptDelete.snap = .kept (some ⟨false, [2]⟩) ∧
    replayTok (polTeam 2) 0 .hyper tokRead 0 4 keptDelete = .forbidden ∧
    replayTok (polTeam 2) 0 .hyper tokDel 0 4 keptDelete = .kept (some ⟨false, [2]⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [replayKept, replay, scopeOf, polTeam, replayTok, shown, keptApprove, keptDelete, tokRead, tokApprove, tokDel,
      allHeld, holds, recorded, Kept.needed, Kept.shows, Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-- A row kept before the upgrade: a delete of record `4`, no stored names. -/
def oldDelete : Kept := ⟨none, .delete, some ⟨false, [2]⟩⟩

/-- The mutant: a row without stored names checks the empty list (accept for 24 h). -/
def Kept.asEmpty (k : Kept) : Kept := { k with names := some (k.names.getD []) }

/-- Control (M2): "an old row checked against `[]` lets a read-only token replay a delete". Under `polTeam 2` a `read`
token replays the old delete row through the mutant (plain JSON: the 204, which today's `ReplayDelete` refuses without
the delete scope); `replayTok` answers Forbidden. Non-vacuity: a token holding `delete` gets the 204. -/
theorem empty_names_lift_old_rows :
    replayTok (polTeam 2) 0 .plain tokRead 0 4 oldDelete.asEmpty = .kept none ∧
    replayTok (polTeam 2) 0 .plain tokRead 0 4 oldDelete = .forbidden ∧
    replayTok (polTeam 2) 0 .plain tokDelOnly 0 4 oldDelete = .kept none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [scopeOf, polTeam, replayTok, shown, oldDelete, Kept.asEmpty, tokRead, tokDelOnly, allHeld, holds, recorded,
      Kept.needed, Kept.shows, Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-- What a write keeps (D2): the names of every op it asked of the rule, its own op first (a move with an edit: both).
They are taken from the ops, not from the token: a write whose token was not checked (a cookie session, the check off)
keeps them too. -/
def keep (res : RName) (op : Z0laws.Scopes.Op) (more : List Z0laws.Scopes.Op) (snap : Option Rec) : Kept :=
  ⟨some (recorded res (op :: more)), op, snap⟩

/-- Rule (D2): "no kept row has an empty list": a write keeps a name for each op it asked, so a later token lacking the
name of any of them is Forbidden in every representation, whatever token wrote. -/
theorem keep_needs_its_names (c : Conf) (a : Actor) (rep : Rep) (tok : Tok) (res : RName) (i : Id)
    (op : Z0laws.Scopes.Op) (more : List Z0laws.Scopes.Op) (snap : Option Rec) :
    (keep res op more snap).names ≠ some [] ∧
    ∀ o ∈ op :: more, holds tok (res, Z0laws.Scopes.scopeOf o) = false →
      replayTok c a rep tok res i (keep res op more snap) = .forbidden :=
  ⟨by simp [keep, recorded],
   fun o ho hl => replay_needs_every_stored_scope c a rep tok res i _ (List.mem_map.mpr ⟨o, ho, rfl⟩) hl⟩

/-- Control (D2): "a row kept with `[]` lifts the op's scope". Under `polTeam 2` a `read` token replays an `approve`
row kept with no names; the row `keep` writes for the same approve is Forbidden to it, and kept for a token holding
`read` and `approve`. -/
theorem empty_kept_names_lift_scope :
    replayTok (polTeam 2) 0 .hyper tokRead 0 4 ⟨some [], .move "approve", some ⟨true, [2]⟩⟩ =
      .kept (some ⟨true, [2]⟩) ∧
    replayTok (polTeam 2) 0 .hyper tokRead 0 4 (keep 0 (.move "approve") [] (some ⟨true, [2]⟩)) = .forbidden ∧
    replayTok (polTeam 2) 0 .hyper tokApprove 0 4 (keep 0 (.move "approve") [] (some ⟨true, [2]⟩)) =
      .kept (some ⟨true, [2]⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [scopeOf, polTeam, replayTok, shown, keep, tokRead, tokApprove, allHeld, holds, recorded, Kept.needed,
      Kept.shows, Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-! ## G1: the outer operation is the one source of scope (wave 5, Calvin 2026-12-12) -/

/-- A request core makes in a transaction: its resource and its op. -/
abbrev InReq := RName × Z0laws.Scopes.Op

/-- The operation core authenticated: its resource, its op, and the other ops its own write asks of the rule (a move
with another edit asks the plain `patch` too). -/
structure Outer where
  res : RName
  op : Z0laws.Scopes.Op
  more : List Z0laws.Scopes.Op

/-- The ops the outer write asks of its rule, its own first. -/
def Outer.ops (o : Outer) : List Z0laws.Scopes.Op := o.op :: o.more

/-- The outer operation's names: what its first run's scope check asks, and what its key keeps. -/
def Outer.names (o : Outer) : List TScope := recorded o.res o.ops

/-- What a run of `o` keeps under its key (G1): the outer operation's names, never the names of the requests core made
to complete it. -/
def Outer.kept (o : Outer) (snap : Option Rec) : Kept := keep o.res o.op o.more snap

/-- The answer of a whole transaction: committed, a denial of the rows, or a lack of scopes (the names). -/
inductive TxR | ok | denied | insufficient (missing : List TScope)
  deriving DecidableEq

/-- The first run of `o` (G1), the rows `rows` (the table's answer for each request, held fixed) and the token `tok`:
the outer write's rows, then the scope check of the outer names (after an allow), then the rows of each request core
makes to complete it (`inner`: the Hook's writes, nested ones included). An inner request asks no scope. Any refusal
refuses the whole transaction. -/
def firstRun (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq) : TxR :=
  if o.ops.all (fun op => rows (o.res, op)) then
    if allHeld tok o.names then
      if inner.all rows then .ok else .denied
    else .insufficient (o.names.filter fun n => !holds tok n)
  else .denied

/-- What a transaction commits: every request of it, or nothing (one SERIALIZABLE transaction). -/
def committed (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq) : List InReq :=
  if firstRun rows tok o inner = .ok then o.ops.map (o.res, ·) ++ inner else []

/-- Rule (G1): "each inner write is still judged by its target's rows, and a refusal rolls back the whole
transaction": an inner request its rows refuse leaves the transaction uncommitted, whatever the token. -/
theorem inner_refusal_rolls_back (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq) {w : InReq}
    (hw : w ∈ inner) (hr : rows w = false) :
    firstRun rows tok o inner ≠ .ok ∧ committed rows tok o inner = [] := by
  have hi : inner.all rows = false := List.all_eq_false.mpr ⟨w, hw, by simp [hr]⟩
  have h : firstRun rows tok o inner ≠ .ok := by
    unfold firstRun
    split_ifs <;> simp_all
  exact ⟨h, by simp [committed, h]⟩

/-- Rule (G1): "the outer scope widens nothing the rows refuse": every request a committed transaction made, the outer
write and each inner one, was allowed by its own rows. -/
theorem first_run_within_rows (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq) :
    ∀ w ∈ committed rows tok o inner, rows w = true := by
  intro w hw
  unfold committed at hw
  split_ifs at hw with h
  · unfold firstRun at h
    split_ifs at h with h1 h2 h3
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
      exact List.all_eq_true.mp h1 op hop
    · exact List.all_eq_true.mp h3 w hw
  · simp at hw

/-- Rule (G1): "the outer operation core authenticated is the one source of scope". Under rows that allow every
request of the transaction, the first run commits iff the token holds the outer operation's names, whatever the inner
requests are; a refusal for scope names outer names the token lacks, never an inner request's. -/
theorem first_run_scope_is_outer (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq)
    (ho : ∀ op ∈ o.ops, rows (o.res, op) = true) (hi : ∀ w ∈ inner, rows w = true) :
    (firstRun rows tok o inner = .ok ↔ allHeld tok o.names = true) ∧
    ∀ m, firstRun rows tok o inner = .insufficient m → m ≠ [] ∧ ∀ n ∈ m, n ∈ o.names ∧ holds tok n = false := by
  have h1 : o.ops.all (fun op => rows (o.res, op)) = true := List.all_eq_true.mpr ho
  have h3 : inner.all rows = true := List.all_eq_true.mpr hi
  refine ⟨?_, fun m hm => ?_⟩
  · cases h2 : allHeld tok o.names <;> simp [firstRun, h1, h2, h3]
  · cases h2 : allHeld tok o.names
    · simp only [firstRun, h1, h2, ite_true, Bool.false_eq_true, ite_false, TxR.insufficient.injEq] at hm
      subst hm
      obtain ⟨n, hn, hl⟩ := List.all_eq_false.mp h2
      refine ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨hn, by simpa using hl⟩), fun k hk => ?_⟩
      obtain ⟨hk, hkl⟩ := List.mem_filter.mp hk
      exact ⟨hk, by simpa using hkl⟩
    · simp [firstRun, h1, h2, h3] at hm

/-- Rule (G1), restated: "(a) of a replay is the first run's scope check". Under rows that allow the transaction, a
token passes (a) on what the key of `o` keeps iff its first run commits, whatever the inner requests; for a checked
token that is `Scopes.check` of each op the outer write asked. -/
theorem recorded_is_the_write_check (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq)
    (snap : Option Rec) (ho : ∀ op ∈ o.ops, rows (o.res, op) = true) (hi : ∀ w ∈ inner, rows w = true) :
    (allHeld tok ((o.kept snap).needed o.res) = true ↔ firstRun rows tok o inner = .ok) ∧
    ∀ l, tok = some l →
      (allHeld tok ((o.kept snap).needed o.res) = true ↔ ∀ op ∈ o.ops, Z0laws.Scopes.check l o.res op = true) := by
  have hk : (o.kept snap).needed o.res = o.names := rfl
  refine ⟨by rw [hk, (first_run_scope_is_outer rows tok o inner ho hi).1], fun l hl => ?_⟩
  subst hl
  simp [hk, Outer.names, allHeld, recorded, holds, Z0laws.Scopes.check]

/-- Rule (G1): "the replay with the same scope": a token whose first run committed passes (a) of the replay, and a
token lacking an outer name is Forbidden on the replay as on the first run (`replay_needs_every_stored_scope` on the
names the key keeps). -/
theorem replay_asks_the_first_run (c : Conf) (a : Actor) (rep : Rep) (rows : InReq → Bool) (tok : Tok) (o : Outer)
    (inner : List InReq) (snap : Option Rec) (i : Id) :
    (firstRun rows tok o inner = .ok → allHeld tok ((o.kept snap).needed o.res) = true) ∧
    ∀ n ∈ o.names, holds tok n = false →
      replayTok c a rep tok o.res i (o.kept snap) = .forbidden ∧ firstRun rows tok o inner ≠ .ok := by
  refine ⟨fun h => ?_, fun n hn hl => ⟨replay_needs_every_stored_scope c a rep tok o.res i _ hn hl, fun h => ?_⟩⟩
  · unfold firstRun at h
    split_ifs at h with h1 h2
    exact h2
  · unfold firstRun at h
    split_ifs at h with h1 h2
    exact absurd (List.all_eq_true.mp h2 n hn) (by simp [hl])

/-! ### `/batch`: each item is an outer operation -/

/-- A `/batch` (one transaction): each item an outer operation with the requests core makes for it, run in order; the
first refused item refuses the batch. The batch itself names no scope. -/
def batchRun (rows : InReq → Bool) (tok : Tok) : List (Outer × List InReq) → TxR
  | [] => .ok
  | it :: its => match firstRun rows tok it.1 it.2 with
    | .ok => batchRun rows tok its
    | r => r

/-- What a batch keeps under its key: every item's outer names. -/
def batchNames (items : List (Outer × List InReq)) : List TScope := items.flatMap (·.1.names)

/-- Rule (G1, G2): "`/batch` checks each item's scope". A batch commits iff every item's first run would; under rows
that allow every request, iff the token holds every item's outer names, and (a) of its replay asks exactly that. -/
theorem batch_checks_each_item (rows : InReq → Bool) (tok : Tok) (items : List (Outer × List InReq)) :
    (batchRun rows tok items = .ok ↔ ∀ it ∈ items, firstRun rows tok it.1 it.2 = .ok) ∧
    ((∀ it ∈ items, (∀ op ∈ it.1.ops, rows (it.1.res, op) = true) ∧ ∀ w ∈ it.2, rows w = true) →
      (batchRun rows tok items = .ok ↔ ∀ it ∈ items, allHeld tok it.1.names = true) ∧
      (allHeld tok (batchNames items) = true ↔ ∀ it ∈ items, allHeld tok it.1.names = true)) := by
  have hb : batchRun rows tok items = .ok ↔ ∀ it ∈ items, firstRun rows tok it.1 it.2 = .ok := by
    induction items with
    | nil => simp [batchRun]
    | cons it its ih =>
      simp only [batchRun, List.mem_cons, forall_eq_or_imp]
      cases h : firstRun rows tok it.1 it.2 <;> simp [ih]
  refine ⟨hb, fun hr => ⟨?_, ?_⟩⟩
  · rw [hb]
    exact forall₂_congr fun it hit => (first_run_scope_is_outer rows tok it.1 it.2 (hr it hit).1 (hr it hit).2).1
  · simp [allHeld, batchNames, List.all_flatMap]

/-! ### Witnesses and controls of G1 (resource `0` decision versions, `1` decisions) -/

/-- The mutant (today's code): every inner request is also checked against the token, by its own name. -/
def firstRunEach (rows : InReq → Bool) (tok : Tok) (o : Outer) (inner : List InReq) : TxR :=
  match firstRun rows tok o inner with
  | .ok =>
    let l := (inner.map fun w => (w.1, Z0laws.Scopes.scopeOf w.2)).filter fun n => !holds tok n
    if l = [] then .ok else .insufficient l
  | r => r

/-- The mutant: "covered by the outer scope" read as "not judged": the inner requests ask no rows either. -/
def firstRunOuterOnly (rows : InReq → Bool) (tok : Tok) (o : Outer) : TxR :=
  if o.ops.all (fun op => rows (o.res, op)) then
    if allHeld tok o.names then .ok else .insufficient (o.names.filter fun n => !holds tok n)
  else .denied

/-- The mutant (today's notes): the key keeps the names of the inner requests too. -/
def Outer.keepNoted (o : Outer) (inner : List InReq) (snap : Option Rec) : Kept :=
  ⟨some (o.names ++ inner.map fun w => (w.1, Z0laws.Scopes.scopeOf w.2)), o.op, snap⟩

/-- The mutant: the batch is the outer operation (it names no scope) and its items' requests are its inner ones. -/
def batchAsOuter (rows : InReq → Bool) (items : List (Outer × List InReq)) : TxR :=
  if (items.flatMap fun it => it.1.ops.map (it.1.res, ·) ++ it.2).all rows then .ok else .denied

/-- An action whose Hook queues an inner write (core's `cancelWaits`, `internal/flow/hooks.go:219`): `cancel` of
resource `0`, its inner request a `patch` of resource `1`. Round table 98: `activate` is one write on the parent and
makes no inner request, so it is no witness here any more. -/
def oCancel : Outer := ⟨0, .move "cancel", []⟩
def innerCancel : List InReq := [(1, .patch)]
/-- A PATCH that makes `publish` and edits a field outside its Input: the move and the plain `patch`. -/
def oPublishEdit : Outer := ⟨0, .move "publish", [.patch]⟩

def rowsAll : InReq → Bool := fun _ => true
/-- Rows that refuse the inner patch. -/
def rowsNoInner : InReq → Bool := fun w => !decide (w = (1, .patch))

def tokCancel : Tok := some [(0, .move "cancel")]
def tokCancelRead : Tok := some [(0, .read), (0, .move "cancel")]
def tokPub : Tok := some [(0, .read), (0, .move "publish")]
def tokPubPatch : Tok := some [(0, .read), (0, .move "publish"), (0, .patch)]

/-- Witness and control of G1 (the acceptance cases):
1. the action (`cancel`) with one scope commits (with the rows), and today's per-request check refuses it, naming the inner names;
2. an inner write its rows refuse rolls the whole transaction back, the token holding everything; the mutant that skips
   the inner rows under the outer scope commits it;
3. the replay with the same scope keeps the answer; the key kept today (inner names noted) refuses that token;
4. a PATCH that makes `publish` and edits another field needs `publish` and `patch`, at first run and at replay. -/
theorem g1_cases :
    firstRun rowsAll tokCancel oCancel innerCancel = .ok ∧
      firstRunEach rowsAll tokCancel oCancel innerCancel = .insufficient [(1, .patch)] ∧
    firstRun rowsNoInner (some [(0, .move "cancel"), (1, .patch)]) oCancel
        innerCancel = .denied ∧
      committed rowsNoInner tokCancel oCancel innerCancel = [] ∧
      firstRunOuterOnly rowsNoInner tokCancel oCancel = .ok ∧
      committed rowsAll tokCancel oCancel innerCancel = [(0, .move "cancel"), (1, .patch)] ∧
    replayTok (polTeam 2) 0 .hyper tokCancelRead 0 4 (oCancel.kept (some ⟨true, [2]⟩)) = .kept (some ⟨true, [2]⟩) ∧
      replayTok (polTeam 2) 0 .hyper tokCancelRead 0 4 (oCancel.keepNoted innerCancel (some ⟨true, [2]⟩)) =
        .forbidden ∧
    firstRun rowsAll tokPub oPublishEdit [] = .insufficient [(0, .patch)] ∧
      firstRun rowsAll tokPubPatch oPublishEdit [] = .ok ∧
      replayTok (polTeam 2) 0 .hyper tokPub 0 4 (oPublishEdit.kept (some ⟨true, [2]⟩)) = .forbidden ∧
      replayTok (polTeam 2) 0 .hyper tokPubPatch 0 4 (oPublishEdit.kept (some ⟨true, [2]⟩)) =
        .kept (some ⟨true, [2]⟩) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide, by decide, ?_, ?_⟩ <;>
    simp [scopeOf, polTeam, replayTok, shown, Outer.kept, Outer.keepNoted, Outer.names, Outer.ops, keep, oCancel,
      innerCancel, oPublishEdit, tokCancelRead, tokPub, tokPubPatch, allHeld, holds, recorded, Kept.needed, Kept.shows,
      Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-- Witness and control of `/batch` (G1, G2): a delete of `0` and a create of `1`. A token holding only the delete's
name is refused the batch (the create's name named), and one holding both commits it; the mutant that makes the batch
the outer operation commits it for a token holding neither name. -/
theorem batch_cases :
    batchRun rowsAll (some [(0, .delete)]) [(⟨0, .delete, []⟩, []), (⟨1, .create, []⟩, [])] =
      .insufficient [(1, .create)] ∧
    batchRun rowsAll (some [(0, .delete), (1, .create)]) [(⟨0, .delete, []⟩, []), (⟨1, .create, []⟩, [])] = .ok ∧
    batchRun rowsAll (some []) [(⟨0, .delete, []⟩, []), (⟨1, .create, []⟩, [])] = .insufficient [(0, .delete)] ∧
    batchAsOuter rowsAll [(⟨0, .delete, []⟩, []), (⟨1, .create, []⟩, [])] = .ok := by
  decide

/-! ### An override: a Do as the request's own principal is inner to the row's operation (W5-OD, 2026-12-15) -/

/-- A principal as the override's mark compares it: its actor and its Via (z0's `Actor.ID` and `Actor.Via`). -/
abbrev Who := ℕ × ℕ

/-- A `z0.Do` the code of an override makes: the principal its authority names (`As` or `AsHandlerFor` of it), the token
that authority rebuilds (`asPrincipal`: checked iff the principal's scopes hold a name of the catalogue), and its writes,
in order. -/
structure DoAs where
  who : Who
  tok : Tok
  ws : List InReq

/-- The token a Do's writes are checked with: none (the check off) when the mark names the Do's principal, actor and
Via, else the token its authority rebuilt. -/
def doTok (mark : Option Who) (d : DoAs) : Tok := if mark = some d.who then none else d.tok

/-- A Do: each write is its own outer operation of one op (its rows, then its own name against the token `tok`), and the
first refusal refuses the Do (one transaction). The inner requests of each write (its Hook's) are left out. -/
def doRun (rows : InReq → Bool) (tok : Tok) (d : DoAs) : TxR :=
  batchRun rows tok (d.ws.map fun w => (⟨w.1, w.2, []⟩, []))

/-- An override (`rest.override`) under the mark `mark`: `AsOperation` checks the row's names `o.names` against the
request's token `tok` (a checked token that lacks one is refused, naming them, before any row), then the module's Do
runs under the mark `rest.override` set. -/
def overrideWith (mark : Option Who) (rows : InReq → Bool) (tok : Tok) (o : Outer) (d : DoAs) : TxR :=
  if allHeld tok o.names then doRun rows (doTok mark d) d
  else .insufficient (o.names.filter fun n => !holds tok n)

/-- The override (W5-OD): after `AsOperation`, `rest.override` marks the context with the request's principal `who`. -/
def overrideRun (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs) : TxR :=
  overrideWith (some who) rows tok o d

/-- A Do with the check off is its rows alone. -/
theorem doRun_unchecked (rows : InReq → Bool) (d : DoAs) :
    doRun rows none d = if d.ws.all rows then .ok else .denied := by
  obtain ⟨who, t, ws⟩ := d
  simp only [doRun]
  induction ws with
  | nil => simp [batchRun]
  | cons w ws ih =>
    have hw : firstRun rows none ⟨w.1, w.2, []⟩ [] = if rows w then .ok else .denied := by
      cases h : rows w <;> simp [firstRun, Outer.ops, allHeld, holds, h]
    cases h : rows w <;>
      simp only [List.map_cons, batchRun, hw, h, ih, List.all_cons, Bool.true_and, Bool.false_and, ite_true, ite_false,
        Bool.false_eq_true]

/-- Rule (W5-OD): "the Do an override makes as the request's own actor and Via is the row's operation: its writes are
inner to it". When the Do's writes are the row's own write and then `inner`, the override commits iff the first run of
the row's operation with `inner` does; under rows that allow them, iff the token holds the row's names; and a refusal for
scope names only row names the token lacks, never one of `inner`. -/
theorem override_do_is_inner (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (inner : List InReq)
    (d : DoAs) (hd : d.who = who) (hw : d.ws = o.ops.map (o.res, ·) ++ inner) :
    (overrideRun rows tok who o d = .ok ↔ firstRun rows tok o inner = .ok) ∧
    ((∀ op ∈ o.ops, rows (o.res, op) = true) → (∀ w ∈ inner, rows w = true) →
      (overrideRun rows tok who o d = .ok ↔ allHeld tok o.names = true)) ∧
    ∀ m, overrideRun rows tok who o d = .insufficient m → m ≠ [] ∧ ∀ n ∈ m, n ∈ o.names ∧ holds tok n = false := by
  have hr : overrideRun rows tok who o d = if allHeld tok o.names then
      (if o.ops.all (fun op => rows (o.res, op)) && inner.all rows then .ok else .denied)
      else .insufficient (o.names.filter fun n => !holds tok n) := by
    simp only [overrideRun, overrideWith, doTok, hd, ite_true, doRun_unchecked]
    rw [hw, List.all_append, List.all_map]
    rfl
  have h1 : overrideRun rows tok who o d = .ok ↔ firstRun rows tok o inner = .ok := by
    rw [hr]; unfold firstRun
    cases allHeld tok o.names <;> cases o.ops.all (fun op => rows (o.res, op)) <;> cases inner.all rows <;> simp
  refine ⟨h1, fun ho hi => by rw [h1, (first_run_scope_is_outer rows tok o inner ho hi).1], fun m hm => ?_⟩
  rw [hr] at hm
  cases h2 : allHeld tok o.names
  · simp only [h2, Bool.false_eq_true, ite_false, TxR.insufficient.injEq] at hm
    subst hm
    obtain ⟨n, hn, hl⟩ := List.all_eq_false.mp h2
    refine ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨hn, by simpa using hl⟩), fun k hk => ?_⟩
    obtain ⟨hk, hkl⟩ := List.mem_filter.mp hk
    exact ⟨hk, by simpa using hkl⟩
  · simp only [h2, ite_true] at hm
    split at hm <;> cases hm

/-- Rule (W5-OD): "the mark widens nothing the rows refuse": every write of a Do an override committed, under any mark,
was allowed by its own rows. -/
theorem override_within_rows (mark : Option Who) (rows : InReq → Bool) (tok : Tok) (o : Outer) (d : DoAs)
    (h : overrideWith mark rows tok o d = .ok) : ∀ w ∈ d.ws, rows w = true := by
  intro w hw
  unfold overrideWith at h
  split_ifs at h
  have hb := (batch_checks_each_item rows (doTok mark d) _).1.mp h (⟨w.1, w.2, []⟩, [])
    (List.mem_map.mpr ⟨w, hw, rfl⟩)
  unfold firstRun at hb
  split_ifs at hb with h1
  simpa [Outer.ops] using h1

/-- Rule (W5-OD): "a Do as another actor or another Via stays checked": the mark is the request's principal only, and a
Do whose principal differs runs as it runs outside an override, each write held to its own name by the token its
authority rebuilt. -/
theorem other_principal_outer (rows : InReq → Bool) (tok : Tok) (who : Who) (o : Outer) (d : DoAs)
    (hd : d.who ≠ who) : overrideRun rows tok who o d = overrideWith none rows tok o d := by
  have h : doTok (some who) d = doTok none d := by
    have hn : ¬ some who = some d.who := fun h => hd (Option.some.inj h).symm
    simp [doTok, hn]
  simp [overrideRun, overrideWith, h]

/-- The witness (contrib/identity's change_password): resource `0` the users, `1` the mails (link's `login_identity`
create is the same shape). -/
def oPw : Outer := ⟨0, .move "change_password", []⟩
def tokPw : Tok := some [(0, .move "change_password")]
def dPw (who : Who) : DoAs := ⟨who, tokPw, [(0, .move "change_password"), (1, .create)]⟩
/-- Rows that refuse the create of a mail. -/
def rowsNoMail : InReq → Bool := fun w => !decide (w = (1, .create))

/-- Witness and controls of W5-OD, for the request of actor `7` with no Via (`(7, 0)`), its login narrowed to the row's
name:
1. the override commits its Do, the notice's mail create inner to the row's operation;
2. control, without the mark (z0 w5/m 95ce6e31): the Do rebuilds the check, and the create is refused by its own name,
   as today's per-request check `firstRunEach` refuses it;
3. control: a Do as the same actor with another Via, or as another actor, holding the same token, is refused by name;
4. a row that refuses the mail's create still denies the override;
5. a token without the row's name is refused at `AsOperation`, naming that name only. -/
theorem override_cases :
    overrideRun rowsAll tokPw (7, 0) oPw (dPw (7, 0)) = .ok ∧
    overrideWith none rowsAll tokPw oPw (dPw (7, 0)) = .insufficient [(1, .create)] ∧
      firstRunEach rowsAll tokPw oPw [(1, .create)] = .insufficient [(1, .create)] ∧
    overrideRun rowsAll tokPw (7, 0) oPw (dPw (7, 1)) = .insufficient [(1, .create)] ∧
      overrideRun rowsAll tokPw (7, 0) oPw (dPw (8, 0)) = .insufficient [(1, .create)] ∧
    overrideRun rowsNoMail tokPw (7, 0) oPw (dPw (7, 0)) = .denied ∧
    overrideRun rowsAll (some [(1, .create)]) (7, 0) oPw (dPw (7, 0)) =
      .insufficient [(0, .move "change_password")] := by
  decide

/-! ## Law 3: nothing wider than a get -/

/-- Rule: "a replay is never wider than the get the same token would get today". If a replay finds record `r`, the
key kept `r`, the representation shows it, the token holds every kept name, and in any state where `i` holds `r` the
get by the same actor and token, with deleted records included iff `r` is deleted, answers `r`. -/
theorem replay_tok_not_wider_than_get {c : Conf} {a : Actor} {rep : Rep} {tok : Tok} {res : RName} {i : Id}
    {k : Kept} {r : Rec} (h : replayTok c a rep tok res i k = .kept (some r)) (s : St) (hs : s i = some r) :
    k.snap = some r ∧ rep.shows r = true ∧ allHeld tok (k.needed res) = true ∧
      getTok c a tok res s (!r.live) i = .found r := by
  unfold replayTok at h
  by_cases ha : allHeld tok (k.needed res) = true
  · simp only [ha, ite_true] at h
    rcases hk : k.shows rep with _ | r0
    · simp [hk] at h
    · by_cases hr : holds tok (res, .read) = true
      · simp only [hk, hr, ite_true] at h
        unfold shown at h
        split at h
        · cases h
        · rename_i p hp
          split_ifs at h with hpi
          · simp only [ReplayR.kept.injEq, Option.some.injEq] at h
            subst h
            have hk' := Option.filter_eq_some_iff.mp hk
            exact ⟨hk'.1, hk'.2, ha, by simp [getTok, hr, Policy.get, hp, view, hs, hpi]⟩
      · simp [hk, hr] at h
  · simp [ha] at h

/-- Rule (D1): "plain JSON never shows a deleted record": a delete's replay answers 204. -/
theorem plain_shows_live {c : Conf} {a : Actor} {tok : Tok} {res : RName} {i : Id} {k : Kept} {r : Rec}
    (h : replayTok c a .plain tok res i k = .kept (some r)) : r.live = true := by
  have h' := (replay_tok_not_wider_than_get h (fun _ => some r) rfl).2.1
  simpa [Rep.shows] using h'

/-- Rule (D1): "the hypermedia replay of a delete is never wider than the get with deleted records": the hidden record
it shows is found now by the get of the same actor and token with deleted records included. -/
theorem hyper_delete_not_wider_than_get {c : Conf} {a : Actor} {tok : Tok} {res : RName} {i : Id} {k : Kept}
    {r : Rec} (h : replayTok c a .hyper tok res i k = .kept (some r)) (hd : r.live = false) (s : St)
    (hs : s i = some r) : getTok c a tok res s true i = .found r := by
  simpa [hd] using (replay_tok_not_wider_than_get h s hs).2.2.2

/-- The mutant: (a) only, the kept record shown as kept. -/
def replayScopesOnly (tok : Tok) (res : RName) (k : Kept) : ReplayR :=
  if allHeld tok (k.needed res) = true then .kept k.snap else .forbidden

def tokApproveOnly : Tok := some [(0, .move "approve")]

/-- Control: "a replay asking the kept names only is wider than a get". A token holding `approve` but not `read`
replays the record through the mutant where its get is Forbidden; after the actor's team changes to `3` the mutant
still shows the record where the get answers NotFound. `replayTok` answers as the get. -/
theorem scopes_only_wider_than_get :
    replayScopesOnly tokApproveOnly 0 keptApprove = .kept (some ⟨true, [2]⟩) ∧
    getTok (polTeam 2) 0 tokApproveOnly 0 sSent false 4 = .forbidden ∧
    replayTok (polTeam 2) 0 .plain tokApproveOnly 0 4 keptApprove = .forbidden ∧
    replayScopesOnly tokApprove 0 keptApprove = .kept (some ⟨true, [2]⟩) ∧
    getTok (polTeam 3) 0 tokApprove 0 sSent false 4 = .notFound ∧
    replayTok (polTeam 3) 0 .plain tokApprove 0 4 keptApprove = .notFound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [replayScopesOnly, getTok, Policy.get, view, sSent, sC, empty, shown, scopeOf, polTeam, Guards.all,
      replayTok, keptApprove, tokApprove, tokApproveOnly, allHeld, holds, recorded, Kept.needed, Kept.shows, Rep.shows,
      Option.filter, Z0laws.Scopes.scopeOf]

/-- A rule that denies the get of deleted records and allows everything else. -/
def polHideDel : Conf := { pol := some fun _ op _ _ => match op with
  | .get true => .deny
  | _ => .scope fun _ _ => True }

/-- The mutant (round 1's (b)): every kept record tested by the get with deleted records left out. -/
noncomputable def replayLive (c : Conf) (a : Actor) (tok : Tok) (res : RName) (i : Id) (k : Kept) : ReplayR :=
  if allHeld tok (k.needed res) = true then
    match k.snap with
    | none => .kept none
    | some r => if holds tok (res, .read) = true then replayKept c a i (some r) else .forbidden
  else .forbidden

def keptHidden : Kept := ⟨some [(0, .delete)], .delete, some ⟨false, []⟩⟩
noncomputable def sHid : St := Function.update sC 4 (some ⟨false, []⟩)

/-- Control (M1): "a deleted record tested by the live get shows what no get shows". Under `polHideDel` the mutant's
hypermedia replay shows the record the delete hid, while the get with deleted records is Forbidden and the live get
NotFound; `replayTok` answers Forbidden. Non-vacuity: under `pol8` the hypermedia replay shows it. -/
theorem live_get_shows_hidden :
    replayLive polHideDel 0 tokDel 0 4 keptHidden = .kept (some ⟨false, []⟩) ∧
    getTok polHideDel 0 tokDel 0 sHid true 4 = .forbidden ∧
    getTok polHideDel 0 tokDel 0 sHid false 4 = .notFound ∧
    replayTok polHideDel 0 .hyper tokDel 0 4 keptHidden = .forbidden ∧
    replayTok pol8 0 .hyper tokDel 0 4 keptHidden = .kept (some ⟨false, []⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [replayLive, replayKept, replay, getTok, Policy.get, view, sHid, sC, empty, shown, scopeOf, polHideDel, pol8,
      Guards.all, replayTok, keptHidden, tokDel, allHeld, holds, Kept.needed, Kept.shows, Rep.shows, Option.filter]

/-- The mutant: plain JSON's rule on hypermedia, the record a delete hid shown after (a) only. -/
noncomputable def replayHyperKeptOnly (c : Conf) (a : Actor) (tok : Tok) (res : RName) (i : Id) (k : Kept) :
    ReplayR :=
  if allHeld tok (k.needed res) = true then
    match k.snap with
    | none => .kept none
    | some r => if r.live = true then replayTok c a .hyper tok res i k else .kept (some r)
  else .forbidden

/-- Control (D1): "a hypermedia delete replay asking the kept names only shows what no get shows". Under `polHideDel`
the mutant shows the record the delete hid, while the get with deleted records is Forbidden; `replayTok` answers
Forbidden. Non-vacuity: under `pol8` the hypermedia replay shows it and the get with deleted records finds it. -/
theorem kept_names_only_shows_hidden :
    replayHyperKeptOnly polHideDel 0 tokDel 0 4 keptHidden = .kept (some ⟨false, []⟩) ∧
    getTok polHideDel 0 tokDel 0 sHid true 4 = .forbidden ∧
    replayTok polHideDel 0 .hyper tokDel 0 4 keptHidden = .forbidden ∧
    replayTok pol8 0 .hyper tokDel 0 4 keptHidden = .kept (some ⟨false, []⟩) ∧
    getTok pol8 0 tokDel 0 sHid true 4 = .found ⟨false, []⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [replayHyperKeptOnly, getTok, Policy.get, view, sHid, sC, empty, shown, scopeOf, polHideDel, pol8,
      Guards.all, replayTok, keptHidden, tokDel, allHeld, holds, Kept.needed, Kept.shows, Rep.shows, Option.filter]

/-! ## A plain delete replay asks (a) only -/

/-- Rule (D1): "a plain JSON replay of a delete asks the kept names only": it shows nothing (204), so it asks neither
`read` nor the get with deleted records; whatever the rule and the token's `read`, it is kept iff (a) holds. -/
theorem plain_delete_asks_kept_names_only (c : Conf) (a : Actor) (tok : Tok) (res : RName) (i : Id) (k : Kept)
    {r : Rec} (hs : k.snap = some r) (hd : r.live = false) :
    replayTok c a .plain tok res i k = if allHeld tok (k.needed res) = true then .kept none else .forbidden := by
  have hn : k.shows .plain = none := by simp [Kept.shows, hs, Rep.shows, hd]
  unfold replayTok
  rw [hn]

/-- Witness and control (D1): under `polTeam 2` a `delete`-only token replays its committed delete in plain JSON (204,
as today's `ReplayDelete`), and under `polHideDel` (the trash hidden) so does a token holding `read` and `delete`; the
plain replay still asks (a): a `read` token is Forbidden. The mutant, round 1b's one path (the plain delete asked
through (b) as hypermedia is), answers Forbidden to both: the client of a committed delete gets 403, then 404 on a new
key, and cannot tell its delete succeeded. -/
theorem delete_only_token_replays_its_delete :
    replayTok (polTeam 2) 0 .plain tokDelOnly 0 4 keptDelete = .kept none ∧
    replayTok polHideDel 0 .plain tokDel 0 4 keptHidden = .kept none ∧
    replayTok (polTeam 2) 0 .plain tokRead 0 4 keptDelete = .forbidden ∧
    replayTok (polTeam 2) 0 .hyper tokDelOnly 0 4 keptDelete = .forbidden ∧
    replayTok polHideDel 0 .hyper tokDel 0 4 keptHidden = .forbidden := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [scopeOf, polTeam, polHideDel, Guards.all, replayTok, shown, keptDelete, keptHidden, tokDelOnly, tokDel,
      tokRead, allHeld, holds, recorded, Kept.needed, Kept.shows, Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-! ## The named refusal -/

/-- The names one 403 of a replay names: every kept name the token lacks, and `read` when the representation shows a
record and the token lacks it. -/
def lacking (rep : Rep) (tok : Tok) (res : RName) (k : Kept) : List TScope :=
  (k.needed res ++ if (k.shows rep).isSome then [(res, Z0laws.Scopes.Verb.read)] else []).filter
    fun n => !holds tok n

/-- Rule: "one 403 names every lacking name": the token passes (a) and the `read` of (b) iff it lacks no name. -/
theorem lacking_nil_iff (rep : Rep) (tok : Tok) (res : RName) (k : Kept) :
    lacking rep tok res k = [] ↔
      allHeld tok (k.needed res) = true ∧ ((k.shows rep).isSome = true → holds tok (res, .read) = true) := by
  cases h : k.shows rep <;> simp [lacking, allHeld, h, List.filter_eq_nil_iff]

/-- Rule: "a token that lacks a name the 403 names is refused": whatever the get allows. -/
theorem lacking_refuses (c : Conf) (a : Actor) (rep : Rep) (tok : Tok) (res : RName) (i : Id) (k : Kept)
    (h : lacking rep tok res k ≠ []) : replayTok c a rep tok res i k = .forbidden := by
  rw [Ne, lacking_nil_iff, not_and_or] at h
  unfold replayTok
  rcases h with h | h
  · simp [h]
  · cases hs : k.shows rep <;> simp_all

/-- Rule: "a step-up meets no second challenge": a token that adds every name the 403 names lacks nothing. -/
theorem step_up_once (rep : Rep) (l : List TScope) (res : RName) (k : Kept) :
    lacking rep (some (l ++ lacking rep (some l) res k)) res k = [] := by
  simp only [lacking, List.filter_eq_nil_iff]
  intro n hn
  by_cases hl : n ∈ l
  · simp [holds, hl]
  · cases hs : k.shows rep <;> simp_all [holds]

/-- The mutant: a refusal naming the kept names only. -/
def lackingKept (tok : Tok) (res : RName) (k : Kept) : List TScope := (k.needed res).filter fun n => !holds tok n

/-- Control (L3): "a refusal naming the kept names only challenges twice". A token holding nothing steps up to the
names the mutant named and is still refused (it lacks `read`); stepped up to `lacking`, it gets the kept record. -/
theorem kept_names_only_challenge_twice :
    replayTok (polTeam 2) 0 .hyper (some ([] ++ lackingKept (some []) 0 keptApprove)) 0 4 keptApprove = .forbidden ∧
    replayTok (polTeam 2) 0 .hyper (some ([] ++ lacking .hyper (some []) 0 keptApprove)) 0 4 keptApprove =
      .kept (some ⟨true, [2]⟩) := by
  refine ⟨?_, ?_⟩ <;>
    simp [lackingKept, lacking, scopeOf, polTeam, replayTok, shown, keptApprove, allHeld, holds, recorded,
      Kept.needed, Kept.shows, Rep.shows, Option.filter, Z0laws.Scopes.scopeOf]

/-! ## Law 4: the key's owner, the old form until `KeyTTL` -/

/-- The owner of a key: the actor (`Stamp.By`) and the Via it acts through (`none`: itself). -/
structure Owner where
  by_ : Actor
  via : Option Actor
deriving DecidableEq

/-- The form a key was kept in: the old one (the actor alone) or the new one (the actor and its Via). -/
inductive Form | old (by_ : Actor) | new (o : Owner)
deriving DecidableEq

/-- A kept key: its form, the client's key, the instant it was kept, and what it keeps. -/
structure KeyRow where
  form : Form
  key : ℕ
  at_ : ℕ
  kept : Kept

/-- Row `r` is the key `key` of form `f`, younger than `ttl` at `now`. -/
def KeyRow.is (f : Form) (key ttl now : ℕ) (r : KeyRow) : Bool :=
  r.form == f && r.key == key && decide (now < r.at_ + ttl)

/-- The lookup of `key` for owner `o`: the new form, else the old one (the actor alone), each until `ttl`. -/
def lookup (ks : List KeyRow) (ttl now : ℕ) (o : Owner) (key : ℕ) : Option Kept :=
  match ks.find? (KeyRow.is (.new o) key ttl now) with
  | some r => some r.kept
  | none => (ks.find? (KeyRow.is (.old o.by_) key ttl now)).map (·.kept)

/-- Rule: "the same token gets the same answer whether the key is read in the old form or the new one, until
`KeyTTL`". A key kept in the old form by `o`'s actor, with no new-form row of `o` for it, is found by `o` with the
kept answer, as the same row kept in the new form is, and every replay of it answers alike. -/
theorem old_form_same_answer (ks : List KeyRow) (o : Owner) (key t ttl now : ℕ) (k : Kept)
    (hnew : ∀ r ∈ ks, r.is (.new o) key ttl now = false) (hlive : now < t + ttl) :
    lookup (⟨.old o.by_, key, t, k⟩ :: ks) ttl now o key = some k ∧
    lookup (⟨.new o, key, t, k⟩ :: ks) ttl now o key = some k ∧
    ∀ c a rep tok res i, (lookup (⟨.old o.by_, key, t, k⟩ :: ks) ttl now o key).map (replayTok c a rep tok res i) =
      (lookup (⟨.new o, key, t, k⟩ :: ks) ttl now o key).map (replayTok c a rep tok res i) := by
  have hn : ks.find? (KeyRow.is (.new o) key ttl now) = none := List.find?_eq_none.mpr fun r hr => by simp [hnew r hr]
  have h1 : lookup (⟨.old o.by_, key, t, k⟩ :: ks) ttl now o key = some k := by
    simp [lookup, KeyRow.is, hn, hlive]
  have h2 : lookup (⟨.new o, key, t, k⟩ :: ks) ttl now o key = some k := by
    simp [lookup, KeyRow.is, hlive]
  exact ⟨h1, h2, fun _ _ _ _ _ _ => by rw [h1, h2]⟩

/-- Rule: "the old form is read until `KeyTTL`, not after": at `t + ttl` the row is not found. -/
theorem old_form_ends_at_ttl (o : Owner) (key t ttl now : ℕ) (k : Kept) (h : t + ttl ≤ now) :
    lookup [⟨.old o.by_, key, t, k⟩] ttl now o key = none := by
  simp [lookup, KeyRow.is, Nat.not_lt.mpr h]

/-- Rule (adversary A4): "the key owner is the actor and its Via". A found key is the kept answer of a row of the
owner: the new form of `o`, or the old form of `o`'s actor. -/
theorem lookup_owner (ks : List KeyRow) (ttl now : ℕ) (o : Owner) (key : ℕ) (k : Kept)
    (h : lookup ks ttl now o key = some k) :
    ∃ r ∈ ks, r.kept = k ∧ (r.form = .new o ∨ r.form = .old o.by_) := by
  unfold lookup at h
  split at h
  · rename_i r hr
    have hm := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp [KeyRow.is] at hp
    exact ⟨r, hm, by simpa using h, Or.inl hp.1.1⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp [KeyRow.is] at hp
    exact ⟨r, hm, rfl, Or.inr hp.1.1⟩

/-- Control of `lookup_owner`: a key the person `0` kept in the new form is found by the person and not by its agent `7`
acting via it; the same key kept in the old form (the actor alone) is found by the agent too, until `KeyTTL`. -/
theorem via_splits_keys (k : Kept) :
    lookup [⟨.new ⟨0, none⟩, 1, 0, k⟩] 10 5 ⟨0, none⟩ 1 = some k ∧
    lookup [⟨.new ⟨0, none⟩, 1, 0, k⟩] 10 5 ⟨0, some 7⟩ 1 = none ∧
    lookup [⟨.old 0, 1, 0, k⟩] 10 5 ⟨0, some 7⟩ 1 = some k := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lookup, KeyRow.is]

end Z0Laws.Replay

import Mathlib.Tactic
import Z0laws.Tokens
import Z0laws.ScopeCheck
import Z0laws.SetWrite

/-!
# Offboard: disable, enable, end_sessions and the factor reset, by revocation marks (stories 18.2d-2, 18.2d-3, 18.7)

Source: hub `docs/epics/18-design/18.2d-3.md` ("The marks", "The cut each verifier reads", "Lean: `Offboard` amended"
and the owner's rulings of 2026-12-11: two marks on `user`, no third; API keys and OAuth grants refused while the user
is disabled and live again after an enable; `end_sessions` keeps them), `docs/research/offboard-2026-12-11.md`,
`docs/research/disable-keys-2026-12-11.md`, round table 82 seat B. ASVS 5.0 V7.4.2 (end every session of a disabled
account), NIST SP 800-63B-4 §4.3 and §4.5 (a lost authenticator is a compromised one). Story 18.7: hub
`docs/round-table-99/synthesis.md` (a) and `docs/epics/18-wave6-plan.md` §2, row 18.7.

> (RT99 a) after the credential cut commits, no oauth_grant, api_key or login_identity of the user stamped at or before
> the cut is live, because the cut deletes them in its own transaction and a grant create at or below the cut is
> refused; the hourly prune stays a backstop.

> at the commit of a disable nothing of the user authenticates, and no session, login token, pending step or code of
> before lives again, an enable included; API keys and OAuth grants are refused while the user is disabled and an
> enable gives them back; end_sessions ends the sessions and keeps keys and grants; at the commit of a factor reset
> the older factor, codes, sessions, tokens, keys and grants are dead for good and a factor confirmed after it lives;
> an issue racing a disable is refused or ends under the mark; the garbage collection after the commit changes no
> answer.

Model. Built on `Tokens`: the store `tk` is Tokens' store of access, refresh and key rows, its Verifier `verify` and its
moves (`step_moves`): every write of this module to `tk` is a Tokens event or an update in place (`Moves.touch`), so
Tokens' invariant `Inv` holds unchanged. Added: the `users` columns `disabled_at` (`dis`), `credentials_changed_at`
(`stamp`, raised by a password change or reset: `credReset`), the two marks `sessions_valid_after`
(`sva`) and `factors_reset_at` (`fra`), the confirmed factor's `confirmed_at` (`fac`; its recovery codes live and die
with it), the maker's instant `τ` of each family (`made`, by family: a login or a mint opens a fresh family; a rotation
adds rows to its parent's family and keeps its instant) and of each other row of the user (`Aux`: a browser session, a
pending step or enrolment challenge, an open code, an OAuth grant). An instant `τ` is the clock of whoever made the
row (`z0.At` of some replica): arbitrary, NOT the serial order. An event is one SERIALIZABLE transaction; the marks
are written at the database instant `t` of the admin's commit; `orun` runs the committed ones in their serial order.

The cuts (one SQL fragment each in the Go): `cutS = max sva fra` for sessions, login tokens, pending steps and codes;
`cutK = max stamp fra` for keys and grants; `fra` for the factor. A row is live when its instant is ABOVE its cut. A
mark is a floor: `raise` sets it to `max OLD (max t (issuedMax + 1))`, `issuedMax` the largest instant of every row of
the user that a cut compares (`issued_max`, read by the BEFORE UPDATE trigger in the mark's transaction). `t` alone
is unsound (`mark_without_floor_breaks`): a row made by a replica whose clock leads stays above it.

The writes (`ostep`): `disable` = `disabled_at` + `sva` raised; `endSessions` = `sva` raised; `factorReset` = `fra`
raised; `credReset` = `credentials_changed_at` raised (a password change or reset); `enable` clears `disabled_at` only; `confirm` sets the factor's confirmed instant; `mfaDelete` (the person's
own `DELETE /mfa`) clears the factor; `gc` (the handler after the commit) revokes or deletes the user's rows under
their cut and clears a dead factor. An issue (a Tokens login, refresh or mint; an `Aux` row; a confirm) is refused when
its user cannot act (`refused`, the L-c guard), and a refresh or mint also when the presented row is under its cut
(`presentedOk`: Go refuses a refresh whose parent is cut, so its row instants stay equal to the family's here). An
`issue .grant` over the id of a grant of the same user that is not deleted, stale or not, widens that row: its instant
becomes the consent's `τ` (`widen`, Go's `writeGrant`); an issue over any other existing id writes nothing.

RT99 (a) (story 18.7): the cut of `cutK` (`factorReset`, `credReset`) also deletes, in its own transaction, the user's
keys, grants and links at or below the new `cutK` (`cutDel`: 18.7's set delete; the predicate is the hourly prune's,
`prune` / `pruneK`, one spelling of the cut); a consent over a grant (a create or a widen) and a link's create (`issue
.grant`) at or below its user's `cutK` are refused in their own transaction (`grantAtCut`), and so is a key's mint
(`mintAtCut`). A link (`login_identities`) is an `Aux` row of kind `grant`, as in `Accounts`: the same cut, the same
delete and refusal; Go never widens one (`Accounts.NoWiden`). "Live" for these rows is "not deleted" (`dead`,
`revoked`): what `GET /oauth_grants`, `GET /api_keys` and the links list show, whatever the verifiers say. The flags
`cutDeletes`, `refuseAtCut`, `refuseMintAtCut` off are the controls' designs. The cut's delete is judged by the
engine (`keyDel`, `auxDel`: ANY function, identity's handler's rows, Hook, cascade and check B on each row): one refusal
refuses the cut's whole transaction, its mark included (`cutTx`, `cut_all_or_nothing`; the lead's ruling on review H-1:
fail closed, the module's `Needs` make a refusal a setup fault); `cutPartial` is the broken design that commits the mark
and the deletes it may.

The authority: `authTok` is Tokens' `verify`, the user can act (`canAct`), and the row's family instant is above its
cut (`markOk`); `authAux` the same for an `Aux` row, not deleted; `facLive` the factor confirmed after `fra`.

Laws.
- `disable_ends_auth` (L-a): at the commit of a disable every session-class row and `Aux` row of the user is under
  `cutS` and the mark is at least `t`; while no enable runs, no token, key and no row of the user is live.
- `enable_revives_nothing` (L-b, narrowed by the ruling of 2026-12-11): after a disable and ANY later run, enables
  and collections included, no session or login token, browser session, pending step or code of before is live. An
  enable writes `disabled_at` only (no mark, no row revived); the factor answers after a disable and an enable as
  before them (the ruling ends sessions and login tokens only; the password is kept too).
- `dead_presented_issues_nothing`, `dead_session_mints_nothing`: a refresh or a mint that presents a row under its
  cut writes nothing; so after `end_sessions` (which keeps keys), a disable or a factor reset, no session of before
  refreshes or mints a key.
- `keys_refused_until_enable`: keys and grants are refused while disabled; after a disable, any collections, an
  enable and any collections, a key or grant of the user authenticates exactly as it did before the disable.
- `racing_issue_refused_or_revoked` (L-c): disable first, the issue is refused (the store unchanged); issue first, its
  row is under the floor (L-b on the state after the issue).
- `factor_reset_is_credential_change` (L-d, for a reset whose delete commits: `cutOk`; one refused writes nothing,
  `cut_all_or_nothing`): at the commit the factor is dead; no token, key or non-grant `Aux` row of
  before lives after any run; every token, key, `Aux` row (grants included) and factor live later was made after the
  reset: no grant made at or before it lives (z0 deletes it at the reset, `cut_ends_all`; where the cut does not
  delete, a grant widened by a later consent may live, `grant_widen_witness`).
- `factor_after_reset_lives`: a factor confirmed after the mark lives, collections included.
- `end_sessions_ends_sessions`: `dis` unchanged; no session-class row of before lives after any run; keys and grants
  answer as before, collections included.
- `gc_changes_no_answer`: a collection changes no `authTok`, `authAux` or `facLive` answer, and a second one writes
  nothing.
- `checked_token_in_scope`, `login_session_unchecked` (the owner decisions on scopes), unchanged.
- `cut_inv` (RT99 a, with `cut_inv_step`, `cut_inv_empty`): `CutInv`, no key, grant or link of any user live at or
  below the user's `cutK`, holds after every committed transaction of any run from a store where it holds (the empty
  store), races included (SERIALIZABLE's serial order: a cut and a consent that race commit in one order).
- `cut_ends_all`: with the floor, at the commit of a cut EVERY key, grant and link of the user is deleted: "all the
  user's rows" and "the rows at or below the cut" are one set.
- `prune_idle`: under `CutInv` the hourly prune deletes no key, grant or link: a backstop for a defect only.
- `cut_all_or_nothing` (review H-1): a cut's transaction commits its mark and its delete (`CutCommits`), or a delete is
  refused and the store is as it was: a reset never half happens. `cut_inv` holds for EVERY `keyDel` and `auxDel`.
- `cut_is_set_delete` (review M-3): the cut's delete is two of 18.7's handler set deletes
  (`SetWrite.handler_set_exact`, `byList := false`), over the user's key rows and over the grants and links: the cut
  commits exactly when both commit, and each leaves exactly the rows `cutDel` deletes.
Witnesses: `offboard_witness`, `keys_witness`, `end_sessions_witness`, `factor_witness`, `racing_mint_witness`,
`grant_widen_witness`, `scope_witness`, `cut_witness`. Controls: `verifier_ignores_mark_breaks` (L-b), `mark_without_floor_breaks`
(L-a, L-b, L-c, L-d, end_sessions), `issue_without_user_read_breaks` (L-c), `mfa_delete_keeps_keys` (L-d),
`gc_by_user_breaks` (keys_refused_until_enable, factor_after_reset_lives, end_sessions_ends_sessions,
gc_changes_no_answer), `presented_unchecked_breaks` (dead_presented_issues_nothing, dead_session_mints_nothing),
`cut_without_delete_breaks` (cut_inv: the grant and key of before stay listed), `create_at_cut_breaks` (cut_inv: a
consent, a create or a widen, stamped below the cut by a lagging replica), `mint_at_cut_breaks` (cut_inv: a key),
`cut_without_floor_keeps` (cut_ends_all), `partial_cut_breaks` (cut_inv, L-d: a cut that commits the mark and the
deletes it may leaves a grant at or below the cut live). Witnesses `refused_cut_witness` (a refused cut writes
nothing), `cut_other_user_witness` (another user's key and grant outlive the cut, review L-1).

What the Go must satisfy (each a hypothesis or a statement of the model; the Go test list of 18.2d-3):
- [ ] every verifier, refresh, code redeem, mint and step reads its cut (`authTok`, `authAux`, `presentedOk`, the table
  of 18.2d-3); a dead row is one whose instant is at or below the cut (`<=`), live strictly above; every comparison
  runs in SQL on stored columns (µs), never in Go between a ns `z0.At` and a mark;
- [ ] a widen of a stale grant is an issue: it reads the user's row and its cutK in its transaction, writes
  `updated_at` from `z0.At` and gives back only the consent's scopes (`widen`);
- [ ] each mark is raised in the action's own transaction by a BEFORE UPDATE trigger to
  `greatest(OLD, NEW, issued_max(user) + 1µs)`, `issued_max` over every instant a cut compares for the user (`raise`);
- [ ] no path lowers a mark or `credentials_changed_at`, clears `revoked_at` or restores a deleted row;
- [ ] `enable` writes `disabled_at = NULL` only; `disable` writes `disabled_at` and `sessions_valid_after` only;
  `end_sessions` writes `sessions_valid_after` only; `factor_reset` writes `factors_reset_at` only; a password change
  or reset raises `credentials_changed_at` by the same floor trigger (`credReset`);
- [ ] every issue reads the user's row in its transaction and refuses a disabled user (`refused`);
- [ ] the collection deletes only what is under its cut, read at delivery: a redelivered, late or reordered one deletes
  no live row and no newer factor (`gc_by_user_breaks`);
- [ ] SERIALIZABLE (retried on 40001/40P01) makes the committed transactions a serial order (`orun`).

What the Go must satisfy for RT99 (a), the Go test list of 18.7 (`cut_inv`, `cut_ends_all`, `prune_idle`,
`cut_all_or_nothing`, `cut_is_set_delete`):
- [ ] the cut's own transaction (`endCredentialsOf`: a password change or reset, the proof of an address that had a
  password; an administrator's `factor_reset`) deletes the user's `api_keys` (pending ones included), `oauth_grants`
  and `login_identities` with 18.7's set delete run by identity's handler (`byList := false`: each row judged, one
  outbox event each, a row the handler cannot see or delete refuses the whole, `cut_is_set_delete`); check B judged
  once for the set, not per row (the model's per-row check is stricter, review D-L2); filtered by the user alone or by the
  cut, the same rows (`cut_ends_all`, by the floor); test: after a reset, a factor reset and a password change,
  `GET /oauth_grants`, `GET /api_keys` and the links list show no row of the user from before, at once;
- [ ] a refused delete refuses the whole cut, mark included, and nothing commits (`cut_all_or_nothing`; never a
  partial cut, `partial_cut_breaks`); identity's `Needs` give its handler the get and delete of the three resources, so
  a refusal is a setup fault, answered and logged as an error; test: a row of the app that refuses identity's delete of
  a grant makes the reset fail, the mark, the grants, the keys and the factor as before;
- [ ] a grant's create and widen (`writeGrant`), a link's create (the link override, verify, accept) and a key's mint
  and activate read the user's `cutK` from the user row in their own transaction, never from a cache (R-2), and are
  refused when their stamp (`updated_at`, `created_at`: `z0.At`) is at or below it (one trigger per table, or a check
  in the one write path); tests: a consent, a widen, a link and a mint stamped at or below a committed cut are refused;
  a cut and a consent racing: one 40001, and the retry is refused or deleted by the cut;
- [ ] a consent after a cut makes a new grant row (`grant_widen_witness`: the deleted id writes nothing); `writeGrant`
  looks up live grants only, and a unique key over (user, client) leaves deleted rows out (R-3; test: a re-consent after
  a reset answers 201, never 23505);
- [ ] disable, enable and `end_sessions` delete no key, grant or link (they do not move `cutK`;
  `keys_refused_until_enable`); another user's rows are untouched (`cut_other_user_witness`);
- [ ] what the invariant makes dead code goes: `endLeftKeys`, `liveKeys`, their call sites, the cutK clause of
  `grantsSQL`, the `leftKeys` deadline option, and `writeGrant`'s `grantStale` branch (no live grant is stale); the
  hourly prune keeps `keysToPrune`, `grantsToPrune`, `linksToPrune` (`prune_idle`: it finds nothing unless a write
  path misses the refusal);
- [ ] no migration: no deployment exists, and `CutInv` holds from the empty store (`cut_inv_empty`, R-6).

Not modelled: a pending key's activate (a key row is made at its mint here; the activate's refusal at or below the
cut is a Go test above); who may act (rows: `$request.auth_age`, `$actor.direct`, kinds, scopes: judged by the table); expiry of
`Aux` rows; the outbox event and the mail; an unconfirmed enrolment begun before the reset (a Go test); the password's hash (only its instant, `credReset`);
a code redeem and a pending step's completion are unconditioned logins here, so that a redeem of a cut code and a
completion of a cut pending step issue nothing is a Go test, not a law.
A JWT access token held by another relying party lives until it expires (outside z0's store).
-/

namespace Z0laws.Offboard

open Z0laws.Tokens

/-- The kinds of the user's rows beside Tokens' rows. -/
inductive AKind | browser | pending | code | grant
  deriving DecidableEq, Repr

/-- Who opened a login family: the person's own login (no chosen scope list), or an OAuth client (a chosen list). -/
inductive Origin | login | client
  deriving DecidableEq, Repr

/-- A browser session, a pending step, an open code or a grant: its id (primary key), kind, user, the maker's instant,
and whether the collection deleted it. -/
structure Aux where
  id : Nat
  kind : AKind
  user : Actor
  /-- `created_at` (a grant's `updated_at`), on the maker's clock. -/
  made : Time
  dead : Bool
  deriving DecidableEq, Repr

/-- The store. -/
@[ext]
structure OSt where
  tk : St
  aux : List Aux
  dis : List Actor
  /-- `credentials_changed_at`. -/
  stamp : Actor → Time
  /-- `sessions_valid_after`. -/
  sva : Actor → Time
  /-- `factors_reset_at`. -/
  fra : Actor → Time
  /-- The confirmed factor's `confirmed_at`, none when the user has none. -/
  fac : Actor → Option Time
  /-- The maker's instant of each family. -/
  made : List (Family × Time)
  /-- The origin of each login family: a person's login, or an OAuth client's (code exchange, delegation). -/
  orig : List (Family × Origin)

/-- The deploy, and the cuts the controls make. -/
structure OCfg where
  c : Conf
  H : Token → Digest
  /-- The issue reads the user's row (the L-c guard). -/
  readUser : Bool := true
  /-- Every verifier and issue reads the mark. -/
  readMark : Bool := true
  /-- A refresh or a mint checks the presented row against its cut (`presentedOk`). -/
  checkPresented : Bool := true
  /-- A mark is raised to the floor `issued_max + 1µs`. -/
  floor : Bool := true
  /-- The collection deletes every row of the user, not only those under a cut (the broken design). -/
  gcByUser : Bool := false
  /-- Identity's default: a key's and an OAuth client's token carry `CheckScopes`. -/
  scopeCheck : Bool := true
  /-- The scope names z0 derives (`ScopeCheck.checked`). -/
  derived : Scope → Bool := fun _ => true
  /-- RT99 (a): a cut of `cutK` (a factor reset, a password change or reset) deletes, in its own transaction, the
  user's keys, grants and links at or below the new `cutK` (18.7's set delete, `pruneK`). -/
  cutDeletes : Bool := true
  /-- RT99 (a): a grant's create or widen (a consent) and a link's create at or below the user's `cutK`, read in the
  write's own transaction, is refused. -/
  refuseAtCut : Bool := true
  /-- A key minted at or below its user's `cutK` is refused. -/
  refuseMintAtCut : Bool := true
  /-- The engine's judgement of identity's delete of a key row and of a grant or link row at the cut (its rows, the
  Hook, the cascade, check B; `SetWrite.handler_set_exact`): ANY function. One refusal refuses the cut's whole
  transaction, its mark included (fail closed: the lead's ruling on review H-1). -/
  keyDel : Row → Bool := fun _ => true
  auxDel : Aux → Bool := fun _ => true
  /-- Whether identity's handler sees the row (its get rows): a row it cannot see refuses the cut too (review D-M1). -/
  keySee : Row → Bool := fun _ => true
  auxSee : Aux → Bool := fun _ => true
  /-- The broken design: a cut that commits its mark and deletes only the rows it may (a partial cut). -/
  cutPartial : Bool := false

inductive OEv
  /-- A Tokens event made at the maker's instant `τ`; `o` is the origin of a family a login opens. -/
  | tok (e : Event) (o : Origin) (τ : Time)
  /-- A new row of kind `k` for user `a`, id `i`, made at `τ`. -/
  | issue (k : AKind) (a : Actor) (i : Nat) (τ : Time)
  | disable (a : Actor)
  | enable (a : Actor)
  | endSessions (a : Actor)
  | factorReset (a : Actor)
  /-- A password change or reset: `credentials_changed_at` raised by the same floor trigger (story G5, Go-must L6). -/
  | credReset (a : Actor)
  /-- A factor confirmed at `τ` (an enrolment, or a re-enrolment over a dead factor). -/
  | confirm (a : Actor) (τ : Time)
  /-- The person's own `DELETE /mfa`. -/
  | mfaDelete (a : Actor)
  /-- The collection for user `a`, after the commit. -/
  | gc (a : Actor)
  /-- The hourly prune's backstop for user `a`: the keys, grants and links at or below `cutK` (`keysToPrune`,
  `grantsToPrune`, `linksToPrune`); the cut runs the same delete in its own transaction (`cutDel`). -/
  | prune (a : Actor)

def canAct (s : OSt) (a : Actor) : Bool := decide (a ∉ s.dis)

/-- The maker's instant of family `f` (0 when none is recorded: under every cut). -/
def madeF (s : OSt) (f : Family) : Time := ((s.made.find? (fun p => decide (p.1 = f))).map (·.2)).getD 0

def cutS (s : OSt) (a : Actor) : Time := max (s.sva a) (s.fra a)
def cutK (s : OSt) (a : Actor) : Time := max (s.stamp a) (s.fra a)

/-- The cut of a token row: `cutK` for a key, `cutS` for an access or refresh row. -/
def cutOf (s : OSt) (k : Kind) (a : Actor) : Time := if k = .key then cutK s a else cutS s a

/-- The cut of an `Aux` row: `cutK` for a grant, `cutS` for the others. -/
def auxCut (s : OSt) (x : Aux) : Time := if x.kind = .grant then cutK s x.user else cutS s x.user

/-- The row's family was made above its cut (or the deploy ignores the marks). -/
def markOk (g : OCfg) (s : OSt) (r : Row) : Bool := !g.readMark || decide (cutOf s r.kind r.actor < madeF s r.family)

/-- The factor (and its recovery codes) is live: confirmed after `factors_reset_at`. -/
def facLive (s : OSt) (a : Actor) : Bool :=
  match s.fac a with
  | some c => decide (s.fra a < c)
  | none => false

/-- `issued_max`: the largest instant of the user's token families, `Aux` rows and factor. -/
def issuedMax (s : OSt) (a : Actor) : Time :=
  ((s.tk.rows.filter (fun r => decide (r.actor = a))).map (fun r => madeF s r.family) ++
    (s.aux.filter (fun x => decide (x.user = a))).map (·.made)).foldr max ((s.fac a).getD 0)

/-- The trigger: a mark of `a` becomes `greatest(OLD, t, issued_max + 1)` (`t` alone without the floor). -/
def raise (g : OCfg) (s : OSt) (m : Actor → Time) (a : Actor) (t : Time) : Actor → Time :=
  Function.update m a (max (m a) (if g.floor then max t (issuedMax s a + 1) else t))

/-- The actor a Tokens event issues for, if it issues. -/
def issuer (g : OCfg) (s : St) (t : Time) : Event → Option Actor
  | .login u _ _ _ _ => some (userActor u)
  | .refresh tok _ _ => (lookup s (g.H tok)).map (·.actor)
  | .refreshConf tok _ _ => (lookup s (g.H tok)).map (·.actor)
  | .mint tok _ => (lookup s (g.H tok)).map (·.actor)
  | _ => none

/-- The L-c guard: the issuing transaction reads the user's row and refuses a user who cannot act. -/
def refused (g : OCfg) (s : OSt) (a : Actor) : Bool := g.readUser && !canAct s a

/-- A refresh or a mint presents a row above its cut. -/
def presentedOk (g : OCfg) (s : OSt) : Event → Bool
  | .refresh tok _ _ | .refreshConf tok _ _ | .mint tok _ =>
    match lookup s.tk (g.H tok) with
    | some r => !g.checkPresented || markOk g s r
    | none => true
  | _ => true

/-- `e` presents the token `tok` (a refresh or a mint). -/
def presents (tok : Token) : Event → Prop
  | .refresh p _ _ | .refreshConf p _ _ | .mint p _ => p = tok
  | _ => False

/-- A consent over a grant row the user already has, not deleted (stale or not), widens the same row: its instant
becomes the maker's `τ` (`writeGrant`, contrib/identity authorize.go: the widen writes `updated_at`). -/
def widen (i : Nat) (τ : Time) (x : Aux) : Aux :=
  if x.id = i ∧ x.kind = .grant then { x with made := τ } else x

/-- A login or mint that succeeded records its fresh family's instant. -/
def newMade (s : OSt) (τ : Time) (e : Event) (ok : Bool) : List (Family × Time) :=
  match e with
  | .login _ _ _ _ _ => if ok then s.made ++ [(s.tk.nextFam, τ)] else s.made
  | .mint _ _ => if ok then s.made ++ [(s.tk.nextFam, τ)] else s.made
  | _ => s.made

/-- A login that succeeded records its family's origin. -/
def newOrig (s : OSt) (e : Event) (o : Origin) (ok : Bool) : List (Family × Origin) :=
  match e with
  | .login _ _ _ _ _ => if ok then s.orig ++ [(s.tk.nextFam, o)] else s.orig
  | _ => s.orig

def okTok (g : OCfg) (s : OSt) (τ t : Time) (e : Event) (o : Origin) : OSt :=
  { s with tk := (step g.c g.H s.tk t e).1, made := newMade s τ e (step g.c g.H s.tk t e).2
           orig := newOrig s e o (step g.c g.H s.tk t e).2 }

/-- The origin of a family (a person's login when none is recorded: keys are checked by their kind). -/
def originF (s : OSt) (f : Family) : Origin := ((s.orig.find? (fun p => decide (p.1 = f))).map (·.2)).getD .login

/-- The collection hits a token row of `b`: under its cut (or any row of `b`, in the broken design). -/
def gcHit (g : OCfg) (s : OSt) (b : Actor) (r : Row) : Bool :=
  decide (r.actor = b) && (g.gcByUser || decide (madeF s r.family ≤ cutOf s r.kind b))

def gcRow (g : OCfg) (s : OSt) (b : Actor) (t : Time) (r : Row) : Row :=
  if gcHit g s b r && r.revoked.isNone then { r with revoked := some t } else r

def gcAux (g : OCfg) (s : OSt) (b : Actor) (x : Aux) : Aux :=
  if decide (x.user = b) && (g.gcByUser || decide (x.made ≤ auxCut s x)) then { x with dead := true } else x

def gcFac (g : OCfg) (s : OSt) (b : Actor) : Actor → Option Time :=
  Function.update s.fac b (if g.gcByUser || !facLive s b then none else s.fac b)

/-- The handler after the commit: what is under the cuts is revoked or deleted, a dead factor cleared. -/
def collect (g : OCfg) (s : OSt) (b : Actor) (t : Time) : OSt :=
  { s with tk := ⟨s.tk.rows.map (gcRow g s b t), s.tk.nextFam⟩, aux := s.aux.map (gcAux g s b), fac := gcFac g s b }

/-- A mint (the only Tokens event that makes a key). -/
def isMint : Event → Bool
  | .mint _ _ => true
  | _ => false

/-- The refusal of a key minted at or below its user's `cutK` (RT99 a). -/
def mintAtCut (g : OCfg) (s : OSt) (a : Actor) (τ : Time) (e : Event) : Bool :=
  g.refuseMintAtCut && isMint e && decide (τ ≤ cutK s a)

/-- The refusal of a consent or a link (`issue .grant`) at or below its user's `cutK` (RT99 a). -/
def grantAtCut (g : OCfg) (s : OSt) (k : AKind) (a : Actor) (τ : Time) : Bool :=
  g.refuseAtCut && decide (k = .grant) && decide (τ ≤ cutK s a)

/-- The prune's delete hits a key of `b` at or below `cutK`. -/
def pkHit (s : OSt) (b : Actor) (r : Row) : Bool :=
  decide (r.actor = b) && decide (r.kind = .key) && decide (madeF s r.family ≤ cutK s b)

def pkRow (s : OSt) (b : Actor) (t : Time) (r : Row) : Row :=
  if pkHit s b r && r.revoked.isNone then { r with revoked := some t } else r

def pkAux (s : OSt) (b : Actor) (x : Aux) : Aux :=
  if decide (x.user = b) && decide (x.kind = .grant) && decide (x.made ≤ cutK s b) then { x with dead := true } else x

/-- The delete of `b`'s keys, grants and links at or below `cutK` (the prune's predicates, one spelling of the cut). -/
def pruneK (s : OSt) (b : Actor) (t : Time) : OSt :=
  { s with tk := ⟨s.tk.rows.map (pkRow s b t), s.tk.nextFam⟩, aux := s.aux.map (pkAux s b) }

/-- The cut's own set delete, on the state `S` its mark was raised in (no delete in the broken design). -/
def cutDel (g : OCfg) (S : OSt) (b : Actor) (t : Time) : OSt :=
  { S with tk := if g.cutDeletes then ⟨S.tk.rows.map (pkRow S b t), S.tk.nextFam⟩ else S.tk
           aux := if g.cutDeletes then S.aux.map (pkAux S b) else S.aux }

/-- The cut's set delete commits: every live key and every live grant or link it deletes may be deleted
(`cut_is_set_delete`: the two handler set deletes of `SetWrite.handler_set_exact` commit). -/
def cutOk (g : OCfg) (S : OSt) (b : Actor) : Bool :=
  !g.cutDeletes ||
    ((S.tk.rows.all fun r => !(r.revoked.isNone && pkHit S b r) || (g.keySee r && g.keyDel r)) &&
      (S.aux.all fun x =>
        !(!x.dead && (decide (x.user = b) && decide (x.kind = .grant) && decide (x.made ≤ cutK S b))) ||
          (g.auxSee x && g.auxDel x)))

/-- The broken design's partial cut: the deletes the engine allows, the rest left. -/
def partialDel (g : OCfg) (S : OSt) (b : Actor) (t : Time) : OSt :=
  { S with tk := ⟨S.tk.rows.map (fun r => if g.keyDel r then pkRow S b t r else r), S.tk.nextFam⟩
           aux := S.aux.map (fun x => if g.auxDel x then pkAux S b x else x) }

/-- The cut's transaction from `s`, its mark raised in `S`: it commits the mark and its delete, or (a delete refused)
aborts and leaves `s` as it was; the broken design commits a partial delete. -/
def cutTx (g : OCfg) (s S : OSt) (b : Actor) (t : Time) : OSt :=
  if cutOk g S b then cutDel g S b t else if g.cutPartial then partialDel g S b t else s

/-- One committed transaction at the database instant `t`. -/
def ostep (g : OCfg) (s : OSt) (t : Time) : OEv → OSt
  | .tok e o τ =>
    match issuer g s.tk t e with
    | some a => if refused g s a || !presentedOk g s e || mintAtCut g s a τ e then s else okTok g s τ t e o
    | none => okTok g s τ t e o
  | .issue k a i τ =>
    if refused g s a || grantAtCut g s k a τ then s
    else match s.aux.find? (fun x => decide (x.id = i)) with
      | none => { s with aux := s.aux ++ [⟨i, k, a, τ, false⟩] }
      | some x =>
        if k = .grant ∧ x.kind = .grant ∧ x.user = a ∧ x.dead = false then { s with aux := s.aux.map (widen i τ) }
        else s
  | .disable a => { s with dis := a :: s.dis, sva := raise g s s.sva a t }
  | .enable a => { s with dis := s.dis.filter (· ≠ a) }
  | .endSessions a => { s with sva := raise g s s.sva a t }
  | .factorReset a => cutTx g s { s with fra := raise g s s.fra a t } a t
  | .credReset a => cutTx g s { s with stamp := raise g s s.stamp a t } a t
  | .confirm a τ => if refused g s a then s else { s with fac := Function.update s.fac a (some τ) }
  | .mfaDelete a => { s with fac := Function.update s.fac a none }
  | .gc a => collect g s a t
  | .prune a => pruneK s a t

def orun (g : OCfg) : OSt → List (Time × OEv) → OSt
  | s, [] => s
  | s, (t, e) :: es => orun g (ostep g s t e) es

/-- The Verifier with the user's row: Tokens' `verify`, the user can act, the family made above its cut. -/
def authTok (g : OCfg) (s : OSt) (t : Time) (tok : Token) (au : Aud) : Option Row :=
  match verify g.H s.tk t tok au with
  | some r => if canAct s r.actor && markOk g s r then some r else none
  | none => none

/-- An `Aux` row is live: found by its id, not deleted, made above its cut, its user can act. -/
def authAux (g : OCfg) (s : OSt) (i : Nat) : Bool :=
  match s.aux.find? (fun x => decide (x.id = i)) with
  | some x => !x.dead && (!g.readMark || decide (auxCut s x < x.made)) && canAct s x.user
  | none => false

/-! ## Frames of one step -/

theorem persist2 {c : Conf} {H : Token → Digest} {s s' : St} (m : Moves c H s s') {z : Row} (hz : z ∈ s.rows) :
    ∃ z' ∈ s'.rows, z'.digest = z.digest ∧ z'.family = z.family ∧ z'.actor = z.actor ∧ z'.kind = z.kind := by
  cases m with
  | same => exact ⟨z, hz, rfl, rfl, rfl, rfl⟩
  | touch f hf => exact ⟨f z, List.mem_map.2 ⟨z, hz, rfl⟩, hf.digest z, hf.family z, hf.actor z, hf.kind z⟩
  | add ns _ _ _ => exact ⟨z, List.mem_append_left _ hz, rfl, rfl, rfl, rfl⟩
  | rot r x y t =>
    have hf := keeps_markUsed r.digest t
    exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩), hf.digest z, hf.family z, hf.actor z, hf.kind z⟩

theorem nextFam_moves {c : Conf} {H : Token → Digest} {s s' : St} (m : Moves c H s s') : s.nextFam ≤ s'.nextFam := by
  cases m <;> first | exact le_refl _ | exact Nat.le_succ _

theorem keeps_gcRow (g : OCfg) (s : OSt) (b : Actor) (t : Time) : Keeps (gcRow g s b t) := by
  constructor <;> intro z <;> simp only [gcRow] <;> split <;> simp_all

theorem keeps_pkRow (s : OSt) (b : Actor) (t : Time) : Keeps (pkRow s b t) := by
  constructor <;> intro z <;> simp only [pkRow] <;> split <;> simp_all

/-- The cut's delete: an update of rows in place, or nothing. -/
theorem cutDel_moves (g : OCfg) (S : OSt) (b : Actor) (t : Time) :
    Moves g.c g.H S.tk (cutDel g S b t).tk := by
  simp only [cutDel]; split
  · exact .touch _ (keeps_pkRow S b t)
  · exact .same

theorem keeps_ite {f : Row → Row} (hf : Keeps f) (p : Row → Bool) : Keeps (fun r => if p r then f r else r) := by
  constructor <;> intro z <;> split
  all_goals first | rfl | exact id | apply hf.digest | apply hf.kind | apply hf.family | apply hf.actor |
    apply hf.scopes | apply hf.aud | apply hf.parent | apply hf.used | apply hf.revoked

/-- The cut's transaction: an update of rows in place, or nothing. -/
theorem cutTx_moves (g : OCfg) (s S : OSt) (b : Actor) (t : Time) (htk : S.tk = s.tk) :
    Moves g.c g.H s.tk (cutTx g s S b t).tk := by
  unfold cutTx; split
  · rw [← htk]; exact cutDel_moves g S b t
  · split
    · rw [← htk]; exact .touch _ (keeps_ite (keeps_pkRow S b t) g.keyDel)
    · exact .same

/-- What the cut's transaction keeps of `s`, whether it commits or aborts. -/
theorem cutTx_frame (g : OCfg) (s S : OSt) (b : Actor) (t : Time) (hdis : S.dis = s.dis) (hfac : S.fac = s.fac)
    (hmd : S.made = s.made) :
    (cutTx g s S b t).dis = s.dis ∧ (cutTx g s S b t).fac = s.fac ∧ (cutTx g s S b t).made = s.made := by
  unfold cutTx; split
  · exact ⟨hdis, hfac, hmd⟩
  · split
    · exact ⟨hdis, hfac, hmd⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- The cut's transaction as two steps of a run: the mark, then (in z0's design) the prune's delete. -/
def cutPre (g : OCfg) (a : Actor) (t : Time) : List (Time × OEv) := if g.cutDeletes then [(t, .prune a)] else []

theorem cutDel_eq (g : OCfg) (S : OSt) (a : Actor) (t : Time) :
    cutDel g S a t = if g.cutDeletes then pruneK S a t else S := by
  cases S; cases hc : g.cutDeletes <;> simp [cutDel, pruneK, hc]

/-- A key-free row stays in the store through the cut's delete. -/
theorem mem_cutDel_nonkey (g : OCfg) (S : OSt) (b : Actor) (t : Time) {z : Row} (hz : z ∈ S.tk.rows)
    (hk : z.kind ≠ .key) : z ∈ (cutDel g S b t).tk.rows := by
  simp only [cutDel]; split
  · exact List.mem_map.2 ⟨z, hz, by simp [pkRow, pkHit, hk]⟩
  · exact hz

theorem ostep_moves (g : OCfg) {s : OSt} (hs : Inv g.c g.H s.tk) (t : Time) :
    ∀ e, Moves g.c g.H s.tk (ostep g s t e).tk
  | .tok e o τ => by
    simp only [ostep]
    split
    · split
      · exact .same
      · exact step_moves hs t e
    · exact step_moves hs t e
  | .issue k a i τ => by simp only [ostep]; (repeat' split) <;> exact .same
  | .disable a => .same
  | .enable a => .same
  | .endSessions a => .same
  | .factorReset a => cutTx_moves g s { s with fra := raise g s s.fra a t } a t rfl
  | .credReset a => cutTx_moves g s { s with stamp := raise g s s.stamp a t } a t rfl
  | .confirm a τ => by simp only [ostep]; split <;> exact .same
  | .mfaDelete a => .same
  | .gc a => .touch (gcRow g s a t) (keeps_gcRow g s a t)
  | .prune a => .touch (pkRow s a t) (keeps_pkRow s a t)

theorem find_append_some {α : Type} (l2 : List α) (p : α → Bool) {x : α} :
    ∀ {l1 : List α}, l1.find? p = some x → (l1 ++ l2).find? p = some x
  | [], h => by simp at h
  | y :: l, h => by
    rw [List.cons_append, List.find?_cons]; rw [List.find?_cons] at h
    cases hy : p y
    · rw [hy] at h; exact find_append_some l2 p h
    · rw [hy] at h; exact h

theorem find_append_none {α : Type} (l2 : List α) (p : α → Bool) (h2 : ∀ x ∈ l2, p x = false) :
    ∀ l1 : List α, (l1 ++ l2).find? p = l1.find? p
  | [] => by
    simp only [List.nil_append, List.find?_nil]
    exact List.find?_eq_none.2 (fun x hx => by simp [h2 x hx])
  | y :: l => by
    rw [List.cons_append, List.find?_cons, List.find?_cons]
    cases p y
    · exact find_append_none l2 p h2 l
    · rfl

theorem find_id_map (f : Aux → Aux) (hf : ∀ x, (f x).id = x.id) (i : Nat) :
    ∀ l : List Aux, (l.map f).find? (fun x => decide (x.id = i)) = (l.find? (fun x => decide (x.id = i))).map f
  | [] => rfl
  | y :: l => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, hf]
    by_cases h : y.id = i
    · simp [h]
    · simp [h, find_id_map f hf i l]

theorem made_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) :
    ∃ l, (ostep g s t e).made = s.made ++ l ∧ ∀ p ∈ l, s.tk.nextFam ≤ p.1 := by
  have hn : ∀ τ e ok, ∃ l, newMade s τ e ok = s.made ++ l ∧ ∀ p ∈ l, s.tk.nextFam ≤ p.1 := by
    intro τ e ok
    cases e <;> simp only [newMade] <;> (try split) <;>
      first | exact ⟨_, rfl, by simp⟩ | exact ⟨[], by simp, by simp⟩
  cases e
  case tok e o τ =>
    simp only [ostep]; split
    · split
      · exact ⟨[], by simp, by simp⟩
      · exact hn _ _ _
    · exact hn _ _ _
  all_goals (simp only [ostep, collect, cutTx, cutDel, partialDel, pruneK]; (repeat' split) <;> exact ⟨[], by simp, by simp⟩)

theorem madeF_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) {f : Family} (hf : f < s.tk.nextFam) :
    madeF (ostep g s t e) f = madeF s f := by
  obtain ⟨l, hl, hp⟩ := made_step g s t e
  unfold madeF; rw [hl, find_append_none]
  intro p hpl; exact decide_eq_false (Nat.ne_of_gt (lt_of_lt_of_le hf (hp p hpl)))

theorem upd_max_ge (st : Actor → Time) (b a : Actor) (t : Time) : st a ≤ Function.update st b (max (st b) t) a := by
  by_cases h : a = b
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem raise_ge (g : OCfg) (s : OSt) (m : Actor → Time) (b : Actor) (t : Time) (a : Actor) :
    m a ≤ raise g s m b t a :=
  upd_max_ge m b a _

theorem raise_at (g : OCfg) (s : OSt) (m : Actor → Time) (a : Actor) (t : Time) :
    raise g s m a t a = max (m a) (if g.floor then max t (issuedMax s a + 1) else t) := by
  simp [raise]

theorem t_le_raise (g : OCfg) (s : OSt) (m : Actor → Time) (a : Actor) (t : Time) : t ≤ raise g s m a t a := by
  rw [raise_at]; split
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_max_right _ _

theorem issued_lt_raise {g : OCfg} (hf : g.floor = true) (s : OSt) (m : Actor → Time) (a : Actor) (t : Time) :
    issuedMax s a < raise g s m a t a := by
  rw [raise_at, if_pos hf]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem sva_step (g : OCfg) (s : OSt) (t : Time) (a : Actor) (e : OEv) : s.sva a ≤ (ostep g s t e).sva a := by
  cases e <;> simp only [ostep, okTok, collect, cutTx, cutDel, partialDel, pruneK] <;> (repeat' split) <;>
    first | exact le_refl _ | exact raise_ge _ _ _ _ _ _

theorem fra_step (g : OCfg) (s : OSt) (t : Time) (a : Actor) (e : OEv) : s.fra a ≤ (ostep g s t e).fra a := by
  cases e <;> simp only [ostep, okTok, collect, cutTx, cutDel, partialDel, pruneK] <;> (repeat' split) <;>
    first | exact le_refl _ | exact raise_ge _ _ _ _ _ _

theorem stamp_step (g : OCfg) (s : OSt) (t : Time) (a : Actor) (e : OEv) : s.stamp a ≤ (ostep g s t e).stamp a := by
  cases e <;> simp only [ostep, okTok, collect, cutTx, cutDel, partialDel, pruneK] <;> (repeat' split) <;>
    first | exact le_refl _ | exact raise_ge _ _ _ _ _ _

theorem cutS_step (g : OCfg) (s : OSt) (t : Time) (a : Actor) (e : OEv) : cutS s a ≤ cutS (ostep g s t e) a :=
  max_le_max (sva_step g s t a e) (fra_step g s t a e)

theorem cutK_step (g : OCfg) (s : OSt) (t : Time) (a : Actor) (e : OEv) : cutK s a ≤ cutK (ostep g s t e) a :=
  max_le_max (stamp_step g s t a e) (fra_step g s t a e)

theorem dis_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) (a : Actor) (ha : a ∈ s.dis) (he : e ≠ .enable a) :
    a ∈ (ostep g s t e).dis := by
  cases e
  case enable b =>
    have hb : b ≠ a := fun h => he (by rw [h])
    simp only [ostep, List.mem_filter, decide_eq_true_eq]
    exact ⟨ha, fun h => hb h.symm⟩
  all_goals (simp only [ostep, okTok, collect, cutTx, cutDel, partialDel, pruneK]; (repeat' split) <;>
    first | exact ha | exact List.mem_cons_of_mem _ ha)

/-- A map of the `Aux` rows that keeps each row's id, user and kind, and the instant of every row but a grant (a grant's
widen writes `updated_at`). -/
def AKeeps (f : Aux → Aux) : Prop :=
  ∀ x, (f x).id = x.id ∧ (f x).user = x.user ∧ (f x).kind = x.kind ∧ (x.kind ≠ .grant → (f x).made = x.made)

theorem akeeps_gcAux (g : OCfg) (s : OSt) (b : Actor) : AKeeps (gcAux g s b) := by
  intro x; unfold gcAux; split <;> simp

theorem akeeps_pkAux (s : OSt) (b : Actor) : AKeeps (pkAux s b) := by
  intro x; unfold pkAux; split <;> simp

theorem akeeps_ite {f : Aux → Aux} (hf : AKeeps f) (p : Aux → Bool) : AKeeps (fun x => if p x then f x else x) := by
  intro x; dsimp only; split
  · exact hf x
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem akeeps_widen (i : Nat) (τ : Time) : AKeeps (widen i τ) := by
  intro x; unfold widen; split
  · rename_i h; exact ⟨rfl, rfl, rfl, fun hk => absurd h.2 hk⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem aux_shape (g : OCfg) (s : OSt) (t : Time) (e : OEv) :
    (ostep g s t e).aux = s.aux ∨ (∃ y, (ostep g s t e).aux = s.aux ++ [y]) ∨
      ∃ f, AKeeps f ∧ (ostep g s t e).aux = s.aux.map f := by
  cases e
  case tok e o τ =>
    left; simp only [ostep]; split
    · split <;> rfl
    · rfl
  case issue k b i τ =>
    simp only [ostep]; split
    · exact .inl rfl
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · split
        · exact .inr (.inr ⟨_, akeeps_widen i τ, rfl⟩)
        · exact .inl rfl
  case confirm b τ => left; simp only [ostep]; split <;> rfl
  case gc b => exact .inr (.inr ⟨_, akeeps_gcAux g s b, rfl⟩)
  case prune b => exact .inr (.inr ⟨_, akeeps_pkAux s b, rfl⟩)
  case factorReset b =>
    simp only [ostep, cutTx, cutDel, partialDel]; (repeat' split)
    · exact .inr (.inr ⟨_, akeeps_pkAux _ b, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨_, akeeps_ite (akeeps_pkAux _ b) g.auxDel, rfl⟩)
    · exact .inl rfl
  case credReset b =>
    simp only [ostep, cutTx, cutDel, partialDel]; (repeat' split)
    · exact .inr (.inr ⟨_, akeeps_pkAux _ b, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨_, akeeps_ite (akeeps_pkAux _ b) g.auxDel, rfl⟩)
    · exact .inl rfl
  all_goals exact .inl rfl

/-- The `Aux` rows after a cut or a prune: each row of before, kept or deleted in place (its id, user, kind and instant
kept). -/
theorem cutAux (g : OCfg) (s : OSt) (t : Time) (e : OEv)
    (he : ∃ b, e = .factorReset b ∨ e = .credReset b ∨ e = .prune b) :
    ∃ f : Aux → Aux, (∀ x, (f x).id = x.id ∧ (f x).user = x.user ∧ (f x).kind = x.kind ∧ (f x).made = x.made) ∧
      (ostep g s t e).aux = s.aux.map f := by
  have hk : ∀ S b x, (pkAux S b x).id = x.id ∧ (pkAux S b x).user = x.user ∧ (pkAux S b x).kind = x.kind ∧
      (pkAux S b x).made = x.made := by
    intro S b x; unfold pkAux; split <;> simp
  have hki : ∀ S b x, ((fun x => if g.auxDel x then pkAux S b x else x) x).id = x.id ∧
      ((fun x => if g.auxDel x then pkAux S b x else x) x).user = x.user ∧
      ((fun x => if g.auxDel x then pkAux S b x else x) x).kind = x.kind ∧
      ((fun x => if g.auxDel x then pkAux S b x else x) x).made = x.made := by
    intro S b x; dsimp only; split
    · exact hk S b x
    · exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨b, rfl | rfl | rfl⟩ := he
  all_goals first
    | exact ⟨_, hk s b, rfl⟩
    | (simp only [ostep, cutTx, cutDel, partialDel]; (repeat' split)
       all_goals first
         | exact ⟨_, hk _ b, rfl⟩
         | exact ⟨id, fun _ => ⟨rfl, rfl, rfl, rfl⟩, (List.map_id _).symm⟩
         | (refine ⟨fun x => if g.auxDel x then pkAux _ b x else x, fun x => ?_, rfl⟩
            dsimp only; split
            · exact hk _ b x
            · exact ⟨rfl, rfl, rfl, rfl⟩))

/-- The row found by id `i` keeps `x`'s user and kind, and its instant unless it is a grant. -/
def Track (s : OSt) (i : Nat) (x : Aux) : Prop :=
  ∃ y, s.aux.find? (fun x => decide (x.id = i)) = some y ∧ y.user = x.user ∧ y.kind = x.kind ∧
    (x.kind ≠ .grant → y.made = x.made)

theorem aux_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) {i : Nat} {x : Aux} (h : Track s i x) :
    Track (ostep g s t e) i x := by
  obtain ⟨y, hy, h1, h2, h3⟩ := h
  unfold Track
  rcases aux_shape g s t e with h | ⟨z, h⟩ | ⟨f, hf, h⟩ <;> rw [h]
  · exact ⟨y, hy, h1, h2, h3⟩
  · exact ⟨y, find_append_some _ _ hy, h1, h2, h3⟩
  · obtain ⟨-, k1, k2, k3⟩ := hf y
    exact ⟨f y, by rw [find_id_map f (fun x => (hf x).1) i, hy]; rfl, k1.trans h1, k2.trans h2,
      fun hk => (k3 (by rw [h2]; exact hk)).trans (h3 hk)⟩

/-! ## Runs -/

theorem orun_append (g : OCfg) :
    ∀ (s : OSt) (l1 l2 : List (Time × OEv)), orun g s (l1 ++ l2) = orun g (orun g s l1) l2
  | _, [], _ => rfl
  | s, (t, e) :: l1, l2 => orun_append g (ostep g s t e) l1 l2

/-- A run after the cut is a run after its mark with the prune's delete first. -/
theorem cutDel_run (g : OCfg) (S : OSt) (a : Actor) (t : Time) (es : List (Time × OEv)) :
    orun g (cutDel g S a t) es = orun g S (cutPre g a t ++ es) := by
  rw [cutDel_eq]; unfold cutPre
  cases g.cutDeletes <;> rfl

theorem orun_track (g : OCfg) {i : Nat} {x : Aux} :
    ∀ (s : OSt) (es : List (Time × OEv)), Track s i x → Track (orun g s es) i x
  | _, [], h => h
  | s, (t, e) :: es, h => orun_track g (ostep g s t e) es (aux_step g s t e h)

/-- The cuts and `factors_reset_at` only rise. -/
theorem orun_cuts (g : OCfg) (a : Actor) : ∀ (s : OSt) (es : List (Time × OEv)),
    cutS s a ≤ cutS (orun g s es) a ∧ cutK s a ≤ cutK (orun g s es) a ∧ s.fra a ≤ (orun g s es).fra a
  | _, [] => ⟨le_refl _, le_refl _, le_refl _⟩
  | s, (t, e) :: es =>
    have ih := orun_cuts g a (ostep g s t e) es
    ⟨le_trans (cutS_step g s t a e) ih.1, le_trans (cutK_step g s t a e) ih.2.1, le_trans (fra_step g s t a e) ih.2.2⟩

theorem orun_cutOf (g : OCfg) (k : Kind) (a : Actor) (s : OSt) (es : List (Time × OEv)) :
    cutOf s k a ≤ cutOf (orun g s es) k a := by
  have h := orun_cuts g a s es
  unfold cutOf; split
  · exact h.2.1
  · exact h.1

theorem orun_auxCut (g : OCfg) (x : Aux) (s : OSt) (es : List (Time × OEv)) :
    auxCut s x ≤ auxCut (orun g s es) x := by
  have h := orun_cuts g x.user s es
  unfold auxCut; split
  · exact h.2.1
  · exact h.1

theorem orun_dis (g : OCfg) (a : Actor) : ∀ (s : OSt) (es : List (Time × OEv)), a ∈ s.dis →
    (∀ te ∈ es, te.2 ≠ .enable a) → a ∈ (orun g s es).dis
  | _, [], h, _ => h
  | s, (t, e) :: es, h, he =>
    orun_dis g a (ostep g s t e) es (dis_step g s t e a h (he (t, e) (by simp)))
      (fun te hte => he te (by simp [hte]))

theorem orun_facts (g : OCfg) :
    ∀ (s : OSt) (es : List (Time × OEv)), Inv g.c g.H s.tk →
    Inv g.c g.H (orun g s es).tk ∧ (∀ f < s.tk.nextFam, madeF (orun g s es) f = madeF s f) ∧
      ∀ z ∈ s.tk.rows, ∃ z' ∈ (orun g s es).tk.rows,
        z'.digest = z.digest ∧ z'.family = z.family ∧ z'.actor = z.actor ∧ z'.kind = z.kind
  | s, [], hs => ⟨hs, fun _ _ => rfl, fun z hz => ⟨z, hz, rfl, rfl, rfl, rfl⟩⟩
  | s, (t, e) :: es, hs => by
    have m := ostep_moves g hs t e
    obtain ⟨hs', hmf, hp⟩ := orun_facts g (ostep g s t e) es (inv_moves hs m)
    refine ⟨hs', fun f hf => ?_, fun z hz => ?_⟩
    · change madeF (orun g (ostep g s t e) es) f = madeF s f
      rw [hmf f (lt_of_lt_of_le hf (nextFam_moves m)), madeF_step g s t e hf]
    · obtain ⟨z1, hz1, h1, h2, h3, h4⟩ := persist2 m hz
      obtain ⟨z2, hz2, h5, h6, h7, h8⟩ := hp z1 hz1
      exact ⟨z2, hz2, h5.trans h1, h6.trans h2, h7.trans h3, h8.trans h4⟩

/-- The core: a token row made at or below its cut never authenticates again, after any run. -/
theorem cut_stays {g : OCfg} (hm : g.readMark = true) {s1 : OSt} (hs : Inv g.c g.H s1.tk) {z : Row}
    (hz : z ∈ s1.tk.rows) (hcut : madeF s1 z.family ≤ cutOf s1 z.kind z.actor) (es : List (Time × OEv))
    (tok : Token) (hzd : z.digest = g.H tok) (t' : Time) (au : Aud) : authTok g (orun g s1 es) t' tok au = none := by
  obtain ⟨hsN, hmf, hp⟩ := orun_facts g s1 es hs
  obtain ⟨z', hz', h1, h2, h3, h4⟩ := hp z hz
  have hc := orun_cutOf g z.kind z.actor s1 es
  unfold authTok
  cases hv : verify g.H (orun g s1 es).tk t' tok au with
  | none => rfl
  | some r =>
    obtain ⟨hr, hrd, -⟩ := verify_some hv
    have e : r = z' := nodup_unique hsN.nodup hr hz' (hrd.trans (hzd.symm.trans h1.symm))
    subst e
    have hmo : markOk g (orun g s1 es) r = false := by
      simp only [markOk, hm, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, not_lt]
      rw [h2, h3, h4, hmf z.family (hs.fam z hz)]; exact le_trans hcut hc
    simp [hmo]

/-- The `Aux` core: a row other than a grant made at or below its cut is never live again, after any run (a grant can
be widened by a new consent: `grant_widen_witness`). -/
theorem aux_cut_stays {g : OCfg} (hm : g.readMark = true) {s1 : OSt} {i : Nat} {x : Aux}
    (hx : s1.aux.find? (fun x => decide (x.id = i)) = some x) (hxk : x.kind ≠ .grant) (hcut : x.made ≤ auxCut s1 x)
    (es : List (Time × OEv)) : authAux g (orun g s1 es) i = false := by
  obtain ⟨y, hy, hu, hk, hmd⟩ := orun_track g s1 es ⟨x, hx, rfl, rfl, fun _ => rfl⟩
  have hyx : auxCut (orun g s1 es) y = auxCut (orun g s1 es) x := by simp only [auxCut, hu, hk]
  have hn : ¬ auxCut (orun g s1 es) y < y.made := by
    rw [hyx, hmd hxk]; exact not_lt.2 (le_trans hcut (orun_auxCut g x s1 es))
  unfold authAux; rw [hy]
  simp [hm, hn]

/-! ## The floor -/

theorem le_foldr_max_of_mem {l : List Time} {x : Time} (b : Time) (h : x ∈ l) : x ≤ l.foldr max b := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_foldr_max_base (l : List Time) (b : Time) : b ≤ l.foldr max b := by
  induction l with
  | nil => exact le_refl _
  | cons y l ih => rw [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

theorem row_le_issued {s : OSt} {a : Actor} {z : Row} (hz : z ∈ s.tk.rows) (ha : z.actor = a) :
    madeF s z.family ≤ issuedMax s a :=
  le_foldr_max_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by simp [ha]⟩, rfl⟩))

theorem aux_le_issued {s : OSt} {a : Actor} {x : Aux} (hx : x ∈ s.aux) (ha : x.user = a) :
    x.made ≤ issuedMax s a :=
  le_foldr_max_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [ha]⟩, rfl⟩))

theorem fac_le_issued {s : OSt} {a : Actor} {c : Time} (h : s.fac a = some c) : c ≤ issuedMax s a := by
  have e : c = (s.fac a).getD 0 := by simp [h]
  rw [e]; exact le_foldr_max_base _ _

theorem le_cutOf_fra (s : OSt) (k : Kind) (a : Actor) : s.fra a ≤ cutOf s k a := by
  unfold cutOf cutK cutS; split <;> exact le_max_right _ _

theorem le_auxCut_fra (s : OSt) (x : Aux) : s.fra x.user ≤ auxCut s x := by
  unfold auxCut cutK cutS; split <;> exact le_max_right _ _

/-- After a write that keeps the rows and raised `sva` above `issued_max`, every session-class row of `a` is cut. -/
theorem row_under_sva {s S : OSt} {a : Actor} (hmd : S.made = s.made) (hlt : issuedMax s a < S.sva a) {z : Row}
    (hz : z ∈ s.tk.rows) (hza : z.actor = a) (hk : z.kind ≠ .key) : madeF S z.family ≤ cutOf S z.kind z.actor := by
  have e : madeF S z.family = madeF s z.family := by unfold madeF; rw [hmd]
  rw [e, hza, cutOf, if_neg hk, cutS]
  exact le_trans (le_of_lt (lt_of_le_of_lt (row_le_issued hz hza) hlt)) (le_max_left _ _)

theorem aux_under_sva {s S : OSt} {a : Actor} (hlt : issuedMax s a < S.sva a) {x : Aux} (hx : x ∈ s.aux)
    (hxa : x.user = a) (hk : x.kind ≠ .grant) : x.made ≤ auxCut S x := by
  rw [auxCut, if_neg hk, cutS, hxa]
  exact le_trans (le_of_lt (lt_of_le_of_lt (aux_le_issued hx hxa) hlt)) (le_max_left _ _)

/-- After a write that keeps the rows and raised `fra` above `issued_max`, every token row of `a` is cut. -/
theorem row_under_fra {s S : OSt} {a : Actor} (hmd : S.made = s.made) (hlt : issuedMax s a < S.fra a) {z : Row}
    (hz : z ∈ s.tk.rows) (hza : z.actor = a) : madeF S z.family ≤ cutOf S z.kind z.actor := by
  have e : madeF S z.family = madeF s z.family := by unfold madeF; rw [hmd]
  rw [e, hza]
  exact le_trans (le_of_lt (lt_of_le_of_lt (row_le_issued hz hza) hlt)) (le_cutOf_fra S z.kind a)

theorem aux_under_fra {s S : OSt} {a : Actor} (hlt : issuedMax s a < S.fra a) {x : Aux} (hx : x ∈ s.aux)
    (hxa : x.user = a) : x.made ≤ auxCut S x :=
  le_trans (le_of_lt (lt_of_le_of_lt (aux_le_issued hx hxa) (hxa ▸ hlt))) (le_auxCut_fra S x)

/-! ## The collection -/

theorem lookup_map {f : Row → Row} (hf : ∀ z, (f z).digest = z.digest) (s : St) (n : Family) (d : Digest) :
    lookup ⟨s.rows.map f, n⟩ d = (lookup s d).map f := by
  have e : ((fun r : Row => decide (r.digest = d)) ∘ f) = fun r => decide (r.digest = d) := by
    funext z; simp [hf]
  simp only [lookup, List.find?_map, e]

theorem verify_collect (g : OCfg) (s : OSt) (b : Actor) (t t' : Time) (tok : Token) (au : Aud) :
    verify g.H (collect g s b t).tk t' tok au =
      (verify g.H s.tk t' tok au).bind (fun z => if gcHit g s b z then none else some z) := by
  have hl : lookup (collect g s b t).tk (g.H tok) = (lookup s.tk (g.H tok)).map (gcRow g s b t) :=
    lookup_map (fun z => (keeps_gcRow g s b t).digest z) _ _ _
  unfold verify; rw [hl]
  cases kindOf tok with
  | none => rfl
  | some k =>
    cases k with
    | refresh => rfl
    | access | key =>
      cases lookup s.tk (g.H tok) with
      | none => rfl
      | some z =>
        by_cases hh : gcHit g s b z <;> by_cases hr : z.revoked.isNone <;>
          simp [gcRow, hh, hr, alive] <;> split <;> simp_all

/-- The answers of the verifier at one state; the collection changes none of them. -/
theorem authTok_collect {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) (s : OSt) (b : Actor)
    (t t' : Time) (tok : Token) (au : Aud) : authTok g (collect g s b t) t' tok au = authTok g s t' tok au := by
  unfold authTok; rw [verify_collect]
  cases verify g.H s.tk t' tok au with
  | none => rfl
  | some z =>
    by_cases hh : gcHit g s b z
    · have hmo : markOk g s z = false := by
        simp only [gcHit, hu, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hh
        simp only [markOk, hm, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, not_lt, hh.1]; exact hh.2
      simp [hh, hmo]
    · simp only [Option.bind_some, hh]; rfl

theorem authAux_collect {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) (s : OSt) (b : Actor)
    (t : Time) (i : Nat) : authAux g (collect g s b t) i = authAux g s i := by
  unfold authAux
  rw [show (collect g s b t).aux = s.aux.map (gcAux g s b) from rfl,
    find_id_map _ (fun x => (akeeps_gcAux g s b x).1) i]
  cases s.aux.find? (fun x => decide (x.id = i)) with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    unfold gcAux
    by_cases hh : (decide (x.user = b) && (g.gcByUser || decide (x.made ≤ auxCut s x))) = true
    · rw [if_pos hh]
      simp only [hu, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hh
      simp [hm, not_lt.2 hh.2]
    · rw [if_neg hh]; rfl

theorem facLive_collect {g : OCfg} (hu : g.gcByUser = false) (s : OSt) (b : Actor) (t : Time) (a : Actor) :
    facLive (collect g s b t) a = facLive s a := by
  by_cases h : a = b
  · subst h
    cases hl : facLive s a
    · have e : (collect g s a t).fac a = none := by simp [collect, gcFac, hu, hl]
      unfold facLive; rw [e]
    · have e : (collect g s a t).fac a = s.fac a := by simp [collect, gcFac, hu, hl]
      rw [← hl]; unfold facLive; rw [e]; rfl
  · unfold facLive; simp [collect, gcFac, Function.update_of_ne h]

theorem collect_twice {g : OCfg} (hu : g.gcByUser = false) (s : OSt) (b : Actor) (t t' : Time) :
    collect g (collect g s b t) b t' = collect g s b t := by
  have hh : gcHit g (collect g s b t) b = gcHit g s b := rfl
  apply OSt.ext
  · show (⟨(s.tk.rows.map (gcRow g s b t)).map (gcRow g (collect g s b t) b t'), s.tk.nextFam⟩ : St) =
      ⟨s.tk.rows.map (gcRow g s b t), s.tk.nextFam⟩
    rw [List.map_map]; congr 1
    apply List.map_congr_left; intro r _
    simp only [Function.comp, gcRow, hh]
    by_cases h1 : gcHit g s b r <;> by_cases h2 : r.revoked.isNone <;> simp [h1, h2]
  · show (s.aux.map (gcAux g s b)).map (gcAux g (collect g s b t) b) = s.aux.map (gcAux g s b)
    rw [List.map_map]
    apply List.map_congr_left; intro x _
    change gcAux g (collect g s b t) b (gcAux g s b x) = gcAux g s b x
    by_cases h1 : (decide (x.user = b) && (g.gcByUser || decide (x.made ≤ auxCut s x))) = true
    · have e1 : gcAux g s b x = { x with dead := true } := by unfold gcAux; exact if_pos h1
      rw [e1]; unfold gcAux; split <;> rfl
    · have e1 : gcAux g s b x = x := by unfold gcAux; exact if_neg h1
      rw [e1]; unfold gcAux; exact if_neg h1
  · rfl
  · rfl
  · rfl
  · rfl
  · funext a
    by_cases h : a = b
    · subst h
      have hf := facLive_collect hu s a t a
      change gcFac g (collect g s a t) a a = gcFac g s a a
      cases hl : facLive s a
      · simp [gcFac, hf, hl, hu]
      · simp only [gcFac, Function.update_self, hf, hl, hu]
        simp [collect, gcFac, hl, hu]
    · change gcFac g (collect g s b t) b a = gcFac g s b a
      simp [gcFac, collect, Function.update_of_ne h]
  · rfl
  · rfl

/-! ## Collections in a run -/

/-- **gc_changes_no_answer.** The collection after the commit changes no answer of the verifier, of an `Aux` row or
of the factor check, at any state; a second delivery writes nothing (a redelivery or a late one is harmless). -/
theorem gc_changes_no_answer {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) (s : OSt) (t : Time)
    (b : Actor) :
    (∀ t' tok au, authTok g (ostep g s t (.gc b)) t' tok au = authTok g s t' tok au) ∧
    (∀ i, authAux g (ostep g s t (.gc b)) i = authAux g s i) ∧
    (∀ a, facLive (ostep g s t (.gc b)) a = facLive s a) ∧
    ∀ t', ostep g (ostep g s t (.gc b)) t' (.gc b) = ostep g s t (.gc b) :=
  ⟨authTok_collect hm hu s b t, authAux_collect hm hu s b t, facLive_collect hu s b t,
    fun t' => collect_twice hu s b t t'⟩

/-- Every event of the list is a collection (of any user). -/
def AllGc (gs : List (Time × OEv)) : Prop := ∀ te ∈ gs, ∃ b, te.2 = .gc b

theorem gcs_no_answer {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) :
    ∀ (s : OSt) (gs : List (Time × OEv)), AllGc gs →
    (∀ t' tok au, authTok g (orun g s gs) t' tok au = authTok g s t' tok au) ∧
    (∀ i, authAux g (orun g s gs) i = authAux g s i) ∧ ∀ a, facLive (orun g s gs) a = facLive s a
  | s, [], _ => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | s, (t, e) :: gs, h => by
    obtain ⟨b, hb⟩ := h (t, e) (by simp)
    simp only at hb; subst hb
    obtain ⟨h1, h2, h3, -⟩ := gc_changes_no_answer hm hu s t b
    obtain ⟨k1, k2, k3⟩ := gcs_no_answer hm hu (ostep g s t (.gc b)) gs (fun te hte => h te (by simp [hte]))
    exact ⟨fun t' tok au => (k1 t' tok au).trans (h1 t' tok au), fun i => (k2 i).trans (h2 i),
      fun a => (k3 a).trans (h3 a)⟩

theorem enable_gc_comm (g : OCfg) (X : OSt) (t t2 : Time) (a b : Actor) :
    ostep g (ostep g X t (.gc b)) t2 (.enable a) = ostep g (ostep g X t2 (.enable a)) t (.gc b) := rfl

theorem orun_gcs_enable (g : OCfg) (t2 : Time) (a : Actor) :
    ∀ (X : OSt) (gs : List (Time × OEv)), AllGc gs →
    orun g (ostep g X t2 (.enable a)) gs = ostep g (orun g X gs) t2 (.enable a)
  | X, [], _ => rfl
  | X, (t, e) :: gs, h => by
    obtain ⟨b, hb⟩ := h (t, e) (by simp)
    simp only at hb; subst hb
    change orun g (ostep g (ostep g X t2 (.enable a)) t (.gc b)) gs =
      ostep g (orun g (ostep g X t (.gc b)) gs) t2 (.enable a)
    rw [← enable_gc_comm]; exact orun_gcs_enable g t2 a _ gs (fun te hte => h te (by simp [hte]))

/-- A key answers the same at two states that differ in neither the rows, the instants, nor `cutK` and `canAct` of
its actor. -/
theorem authTok_key {g : OCfg} {S s : OSt} (htk : S.tk = s.tk) (hmd : S.made = s.made) (hst : S.stamp = s.stamp)
    (hfr : S.fra = s.fra) {t' : Time} {tok : Token} {au : Aud} {r : Row} (hk : r.kind = .key)
    (hc : canAct S r.actor = canAct s r.actor) :
    authTok g S t' tok au = some r ↔ authTok g s t' tok au = some r := by
  have hmo : markOk g S r = markOk g s r := by simp [markOk, cutOf, hk, cutK, hst, hfr, madeF, hmd]
  unfold authTok; rw [htk]
  cases verify g.H s.tk t' tok au with
  | none => simp
  | some r' =>
    by_cases e : r' = r
    · subst e; simp [hc, hmo]
    · constructor <;> intro h <;> split at h <;> simp_all

theorem authAux_grant {g : OCfg} {S s : OSt} (hax : S.aux = s.aux) (hst : S.stamp = s.stamp) (hfr : S.fra = s.fra)
    {i : Nat} {x : Aux} (hx : s.aux.find? (fun x => decide (x.id = i)) = some x) (hk : x.kind = .grant)
    (hc : canAct S x.user = canAct s x.user) : authAux g S i = authAux g s i := by
  unfold authAux; rw [hax, hx]
  simp only [auxCut, hk, if_true, cutK, hst, hfr, hc]

/-! ## A cut that commits -/

/-- A cut (`factorReset a` or `credReset a`) at `t` whose own delete commits (`cutOk`); one that does not aborts and
writes nothing (`cut_all_or_nothing`). -/
def CutCommits (g : OCfg) (s : OSt) (t : Time) (a : Actor) (m : OEv) : Prop :=
  (m = .factorReset a ∧ cutOk g { s with fra := raise g s s.fra a t } a = true) ∨
  (m = .credReset a ∧ cutOk g { s with stamp := raise g s s.stamp a t } a = true)

/-- **cut_all_or_nothing** (the lead's ruling on review H-1). In z0's design a cut's transaction either commits its
mark and its delete, or a delete is refused and it leaves the store as it was (the reset fails, loudly; the module's
`Needs` make such a refusal a setup fault). -/
theorem cut_all_or_nothing {g : OCfg} (hp : g.cutPartial = false) (s : OSt) (t : Time) (a : Actor) {m : OEv}
    (hm : m = .factorReset a ∨ m = .credReset a) : CutCommits g s t a m ∨ ostep g s t m = s := by
  rcases hm with rfl | rfl
  · by_cases h : cutOk g { s with fra := raise g s s.fra a t } a = true
    · exact .inl (.inl ⟨rfl, h⟩)
    · exact .inr (by simp only [ostep, cutTx]; rw [if_neg h, hp]; rfl)
  · by_cases h : cutOk g { s with stamp := raise g s s.stamp a t } a = true
    · exact .inl (.inr ⟨rfl, h⟩)
    · exact .inr (by simp only [ostep, cutTx]; rw [if_neg h, hp]; rfl)

/-- A cut that commits is its mark and its delete: the state `S` of the mark keeps every row, and with the floor its
`cutK` is above every instant the user's rows held. -/
theorem cutCommits_eq {g : OCfg} {s : OSt} {t : Time} {a : Actor} {m : OEv} (h : CutCommits g s t a m) :
    ∃ S : OSt, ostep g s t m = cutDel g S a t ∧ S.tk = s.tk ∧ S.aux = s.aux ∧ S.made = s.made ∧ S.dis = s.dis ∧
      S.fac = s.fac ∧ S.sva = s.sva ∧ (g.floor = true → issuedMax s a < cutK S a) := by
  rcases h with ⟨rfl, hok⟩ | ⟨rfl, hok⟩
  · refine ⟨{ s with fra := raise g s s.fra a t }, by simp only [ostep, cutTx]; rw [if_pos hok], rfl, rfl, rfl, rfl,
      rfl, rfl, fun hf => lt_of_lt_of_le (issued_lt_raise hf s s.fra a t) (le_max_right _ _)⟩
  · refine ⟨{ s with stamp := raise g s s.stamp a t }, by simp only [ostep, cutTx]; rw [if_pos hok], rfl, rfl, rfl, rfl,
      rfl, rfl, fun hf => lt_of_lt_of_le (issued_lt_raise hf s s.stamp a t) (le_max_left _ _)⟩

/-! ## L-a: at the commit of a disable -/

theorem disabled_refuses {g : OCfg} {S : OSt} {a : Actor} (ha : a ∈ S.dis) :
    (∀ t' tok au r, authTok g S t' tok au = some r → r.actor ≠ a) ∧
    (∀ i x, S.aux.find? (fun x => decide (x.id = i)) = some x → authAux g S i = true → x.user ≠ a) := by
  refine ⟨fun t' tok au r hr hra => ?_, fun i x hx hau hxa => ?_⟩
  · unfold authTok at hr
    split at hr
    · split at hr
      · rename_i r' _ h
        cases hr
        simp only [canAct, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1 (by rw [hra]; exact ha)
      · cases hr
    · cases hr
  · unfold authAux at hau
    rw [hx] at hau
    simp only [canAct, Bool.and_eq_true, decide_eq_true_eq] at hau
    exact hau.2 (by rw [hxa]; exact ha)

/-- **disable_ends_auth (L-a).** At the commit of `disable a` at `t`: every session-class token row (access, refresh)
and every `Aux` row but a grant of `a` is made at or below `cutS` (not live: the rows stay until the collection), and
`sessions_valid_after` is at least `t`. Over any later run with no `enable a`, no token, key and no row of `a` is live
(the join on `disabled_at`: keys and grants are refused while disabled). -/
theorem disable_ends_auth {g : OCfg} (hf : g.floor = true) (s : OSt) (t : Time) (a : Actor)
    (es : List (Time × OEv)) (hen : ∀ te ∈ es, te.2 ≠ .enable a) :
    (∀ z ∈ (ostep g s t (.disable a)).tk.rows, z.actor = a → z.kind ≠ .key →
      madeF (ostep g s t (.disable a)) z.family ≤ cutS (ostep g s t (.disable a)) a) ∧
    (∀ x ∈ (ostep g s t (.disable a)).aux, x.user = a → x.kind ≠ .grant →
      x.made ≤ cutS (ostep g s t (.disable a)) a) ∧
    t ≤ (ostep g s t (.disable a)).sva a ∧
    (∀ t' tok au r, authTok g (orun g (ostep g s t (.disable a)) es) t' tok au = some r → r.actor ≠ a) ∧
    (∀ i x, (orun g (ostep g s t (.disable a)) es).aux.find? (fun x => decide (x.id = i)) = some x →
      authAux g (orun g (ostep g s t (.disable a)) es) i = true → x.user ≠ a) := by
  have hlt : issuedMax s a < (ostep g s t (.disable a)).sva a := issued_lt_raise hf s s.sva a t
  have hdis : a ∈ (orun g (ostep g s t (.disable a)) es).dis :=
    orun_dis g a _ es (by simp [ostep]) hen
  refine ⟨fun z hz hza hk => ?_, fun x hx hxa hk => ?_, t_le_raise g s s.sva a t,
    (disabled_refuses hdis).1, (disabled_refuses hdis).2⟩
  · have := row_under_sva (S := ostep g s t (.disable a)) rfl hlt hz hza hk
    rwa [hza, cutOf, if_neg hk] at this
  · have := aux_under_sva (S := ostep g s t (.disable a)) hlt hx hxa hk
    rwa [auxCut, if_neg hk, hxa] at this

/-! ## L-b: an enable revives no session -/

/-- **enable_revives_nothing (L-b).** After `disable a` at `t` and ANY later run (enables, end_sessions, collections
in any order or none), no access or refresh token `a` held before the disable authenticates, and no browser session,
pending step or code `a` held before it is live. No hypothesis on the instants: the floor puts every row of the
snapshot under the mark, whatever clock made it. Keys and grants: `keys_refused_until_enable`. The enable frame (the
ruling ends sessions and login tokens only): an enable at any state writes neither mark, `credentials_changed_at`, the
factor, a token row nor an `Aux` row (it clears `disabled_at` only, so it revives nothing), and the factor (with its
codes) answers after a disable and an enable exactly as before them. -/
theorem enable_revives_nothing {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true) {s : OSt}
    (hs : Inv g.c g.H s.tk) (t : Time) (a : Actor) (es : List (Time × OEv)) :
    (∀ z ∈ s.tk.rows, z.actor = a → z.kind ≠ .key → ∀ tok, z.digest = g.H tok → ∀ t' au,
      authTok g (orun g (ostep g s t (.disable a)) es) t' tok au = none) ∧
    (∀ i x, s.aux.find? (fun x => decide (x.id = i)) = some x → x.user = a → x.kind ≠ .grant →
      authAux g (orun g (ostep g s t (.disable a)) es) i = false) ∧
    (∀ (S : OSt) t2, ostep g S t2 (.enable a) = { S with dis := S.dis.filter (· ≠ a) }) ∧
    (∀ t2 b, facLive (ostep g (ostep g s t (.disable a)) t2 (.enable a)) b = facLive s b) := by
  have hlt : issuedMax s a < (ostep g s t (.disable a)).sva a := issued_lt_raise hf s s.sva a t
  exact ⟨fun z hz hza hk tok hzd t' au =>
      cut_stays (s1 := ostep g s t (.disable a)) hm hs hz (row_under_sva rfl hlt hz hza hk) es tok hzd t' au,
    fun i x hx hxa hk =>
      aux_cut_stays (s1 := ostep g s t (.disable a)) hm hx hk
        (aux_under_sva hlt (List.mem_of_find?_eq_some hx) hxa hk) es,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Keys and grants: refused while disabled, back after an enable -/

/-- **keys_refused_until_enable** (the owner's ruling of 2026-12-11). After `disable a` at `t` and any run `es` with no
`enable a`, no token, key or row of `a` is live (L-a). After `disable a`, any collections `gs1` (delivered before the
enable), `enable a` and any collections `gs2`, a key of `a` authenticates exactly when it did before the disable, and
a grant of `a` answers as before: a disable writes neither `credentials_changed_at` nor `factors_reset_at`, and the
collection deletes no key or grant above `cutK`. -/
theorem keys_refused_until_enable {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) {s : OSt} {a : Actor}
    (ha : a ∉ s.dis) (t t2 : Time) (es gs1 gs2 : List (Time × OEv)) (hen : ∀ te ∈ es, te.2 ≠ .enable a)
    (h1 : AllGc gs1) (h2 : AllGc gs2) :
    (∀ t' tok au r, authTok g (orun g s ((t, .disable a) :: es)) t' tok au = some r → r.actor ≠ a) ∧
    (∀ i x, (orun g s ((t, .disable a) :: es)).aux.find? (fun x => decide (x.id = i)) = some x →
      authAux g (orun g s ((t, .disable a) :: es)) i = true → x.user ≠ a) ∧
    (∀ t' tok au r, r.actor = a → r.kind = .key →
      (authTok g (orun g s ((t, .disable a) :: gs1 ++ (t2, .enable a) :: gs2)) t' tok au = some r ↔
        authTok g s t' tok au = some r)) ∧
    (∀ i x, s.aux.find? (fun x => decide (x.id = i)) = some x → x.user = a → x.kind = .grant →
      authAux g (orun g s ((t, .disable a) :: gs1 ++ (t2, .enable a) :: gs2)) i = authAux g s i) := by
  have hdis : a ∈ (orun g s ((t, .disable a) :: es)).dis :=
    orun_dis g a (ostep g s t (.disable a)) es (by simp [ostep]) hen
  have e : orun g s ((t, .disable a) :: gs1 ++ (t2, .enable a) :: gs2) =
      orun g (orun g (ostep g (ostep g s t (.disable a)) t2 (.enable a)) gs1) gs2 := by
    rw [orun_append]
    change orun g (ostep g (orun g (ostep g s t (.disable a)) gs1) t2 (.enable a)) gs2 = _
    rw [orun_gcs_enable g t2 a _ gs1 h1]
  have hc : canAct (ostep g (ostep g s t (.disable a)) t2 (.enable a)) a = canAct s a := by
    simp [canAct, ostep, ha]
  refine ⟨(disabled_refuses hdis).1, (disabled_refuses hdis).2, fun t' tok au r hra hk => ?_,
    fun i x hx hxa hk => ?_⟩
  · rw [e, (gcs_no_answer hm hu _ gs2 h2).1, (gcs_no_answer hm hu _ gs1 h1).1]
    exact authTok_key (S := ostep g (ostep g s t (.disable a)) t2 (.enable a)) (s := s) rfl rfl rfl rfl hk
      (by rw [hra]; exact hc)
  · rw [e, (gcs_no_answer hm hu _ gs2 h2).2.1, (gcs_no_answer hm hu _ gs1 h1).2.1]
    exact authAux_grant (S := ostep g (ostep g s t (.disable a)) t2 (.enable a)) (s := s) rfl rfl rfl hx hk
      (by rw [hxa]; exact hc)

/-! ## L-c: an issue racing a disable -/

/-- `e` issues for `a` on the state `s` at `t` (a mint's or refresh's user is the presented token's row). -/
def issuesFor (g : OCfg) (s : OSt) (t : Time) (a : Actor) : OEv → Prop
  | .tok e _ _ => issuer g s.tk t e = some a
  | .issue _ b _ _ => b = a
  | .confirm b _ => b = a
  | _ => False

/-- **racing_issue_refused_or_revoked (L-c).** An issue for `a` and a disable of `a` race; SERIALIZABLE commits them in
one of two orders (or aborts one, which writes nothing). Disable first: the issue reads `a`'s row and is refused, the
store unchanged. Issue first: every session-class token and `Aux` row of `a` after the issue, the issued one included,
is never live again after the disable, whatever instant its maker's clock gave it (the floor). -/
theorem racing_issue_refused_or_revoked {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true)
    (hr : g.readUser = true) {s : OSt} (hs : Inv g.c g.H s.tk) {a : Actor} {t1 t2 : Time} {e : OEv}
    (hi : issuesFor g (ostep g s t1 (.disable a)) t2 a e) (es : List (Time × OEv)) :
    ostep g (ostep g s t1 (.disable a)) t2 e = ostep g s t1 (.disable a) ∧
    (∀ z ∈ (ostep g s t1 e).tk.rows, z.actor = a → z.kind ≠ .key → ∀ tok, z.digest = g.H tok → ∀ t' au,
      authTok g (orun g (ostep g (ostep g s t1 e) t2 (.disable a)) es) t' tok au = none) ∧
    (∀ i x, (ostep g s t1 e).aux.find? (fun x => decide (x.id = i)) = some x → x.user = a → x.kind ≠ .grant →
      authAux g (orun g (ostep g (ostep g s t1 e) t2 (.disable a)) es) i = false) := by
  have hb := enable_revives_nothing hm hf (inv_moves hs (ostep_moves g hs t1 e)) t2 a es
  refine ⟨?_, hb.1, hb.2.1⟩
  have hno : refused g (ostep g s t1 (.disable a)) a = true := by
    simp [refused, hr, canAct, ostep]
  generalize ostep g s t1 (.disable a) = S at hi hno ⊢
  cases e with
  | tok ev o τ => simp only [issuesFor] at hi; simp only [ostep, hi, hno, Bool.true_or, ↓reduceIte]
  | issue k b i τ => simp only [issuesFor] at hi; subst hi; simp only [ostep, hno, Bool.true_or, ↓reduceIte]
  | confirm b τ => simp only [issuesFor] at hi; subst hi; simp only [ostep, hno, ↓reduceIte]
  | disable b => exact (hi : False).elim
  | enable b => exact (hi : False).elim
  | endSessions b => exact (hi : False).elim
  | factorReset b => exact (hi : False).elim
  | credReset b => exact (hi : False).elim
  | mfaDelete b => exact (hi : False).elim
  | gc b => exact (hi : False).elim
  | prune b => exact (hi : False).elim

/-! ## A dead session mints and refreshes nothing -/

theorem lookup_of_mem {s : St} (hn : (s.rows.map Row.digest).Nodup) {z : Row} (hz : z ∈ s.rows) :
    lookup s z.digest = some z := by
  unfold lookup
  cases h : s.rows.find? (fun r => decide (r.digest = z.digest)) with
  | none => exact absurd (List.find?_eq_none.1 h z hz) (by simp)
  | some r =>
    have hd : r.digest = z.digest := by simpa using List.find?_some h
    rw [nodup_unique hn (List.mem_of_find?_eq_some h) hz hd]

/-- **dead_presented_issues_nothing.** A refresh, a confidential refresh or a mint that presents a token whose row is
at or below its cut writes nothing (no row, no family, no key). This is what keeps `end_sessions` safe though it keeps
keys and grants: the dead access token cannot mint a key that lives. -/
theorem dead_presented_issues_nothing {g : OCfg} (hm : g.readMark = true) (hp : g.checkPresented = true) {s : OSt}
    (hs : Inv g.c g.H s.tk) {z : Row} (hz : z ∈ s.tk.rows) (hcut : madeF s z.family ≤ cutOf s z.kind z.actor)
    {tok : Token} (hzd : z.digest = g.H tok) {e : Event} (he : presents tok e) (o : Origin) (τ t : Time) :
    ostep g s t (.tok e o τ) = s := by
  have hl : lookup s.tk (g.H tok) = some z := hzd ▸ lookup_of_mem hs.nodup hz
  have hmo : markOk g s z = false := by simp [markOk, hm, hcut]
  cases e with
  | refresh p _ _ => simp only [presents] at he; subst he; simp [ostep, issuer, presentedOk, hl, hp, hmo]
  | refreshConf p _ _ => simp only [presents] at he; subst he; simp [ostep, issuer, presentedOk, hl, hp, hmo]
  | mint p _ => simp only [presents] at he; subst he; simp [ostep, issuer, presentedOk, hl, hp, hmo]
  | _ => exact (he : False).elim

/-- **dead_session_mints_nothing.** After `end_sessions a`, `disable a` or `factorReset a` at `t` and ANY later run, a
refresh or a mint that presents an access or refresh token `a` held before the mark writes nothing. -/
theorem dead_session_mints_nothing {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true)
    (hp : g.checkPresented = true) {s : OSt} (hs : Inv g.c g.H s.tk) (t : Time) (a : Actor) {m : OEv}
    (hmk : m = .endSessions a ∨ m = .disable a ∨
      (m = .factorReset a ∧ cutOk g { s with fra := raise g s s.fra a t } a = true)) (es : List (Time × OEv)) {z : Row}
    (hz : z ∈ s.tk.rows) (hza : z.actor = a) (hk : z.kind ≠ .key) {tok : Token} (hzd : z.digest = g.H tok)
    {e : Event} (he : presents tok e) (o : Origin) (τ t' : Time) :
    ostep g (orun g (ostep g s t m) es) t' (.tok e o τ) = orun g (ostep g s t m) es := by
  have hcut : madeF (ostep g s t m) z.family ≤ cutOf (ostep g s t m) z.kind z.actor := by
    rcases hmk with rfl | rfl | ⟨rfl, hok⟩
    · exact row_under_sva (s := s) (S := ostep g s t (.endSessions a)) rfl (issued_lt_raise hf s s.sva a t) hz hza hk
    · exact row_under_sva (s := s) (S := ostep g s t (.disable a)) rfl (issued_lt_raise hf s s.sva a t) hz hza hk
    · rw [show ostep g s t (.factorReset a) = cutDel g { s with fra := raise g s s.fra a t } a t by
        simp only [ostep, cutTx]; rw [if_pos hok]]
      exact row_under_fra (s := s) (S := cutDel g { s with fra := raise g s s.fra a t } a t) rfl
        (issued_lt_raise hf s s.fra a t) hz hza
  have hs1 : Inv g.c g.H (ostep g s t m).tk := inv_moves hs (ostep_moves g hs t m)
  have hz1 : z ∈ (ostep g s t m).tk.rows := by
    rcases hmk with rfl | rfl | ⟨rfl, hok⟩
    · exact hz
    · exact hz
    · rw [show ostep g s t (.factorReset a) = cutDel g { s with fra := raise g s s.fra a t } a t by
        simp only [ostep, cutTx]; rw [if_pos hok]]
      exact mem_cutDel_nonkey g _ a t hz hk
  obtain ⟨hsN, hmf, hpz⟩ := orun_facts g (ostep g s t m) es hs1
  obtain ⟨z', hz', h1, h2, h3, h4⟩ := hpz z hz1
  refine dead_presented_issues_nothing hm hp hsN hz' ?_ (h1.trans hzd) he o τ t'
  rw [h2, h3, h4, hmf z.family (hs1.fam z hz1)]
  exact le_trans hcut (orun_cutOf g z.kind z.actor _ es)

/-! ## L-d: a factor reset is a credential change -/

/-- **factor_reset_is_credential_change (L-d).** At the commit of `factorReset a` at `t`: the factor (and its codes)
is dead; no token or key `a` held before it authenticates and no `Aux` row of `a` but a grant is live, after any run;
every token, key or `Aux` row of `a` (grants included) live later was made after `t`, and so was every factor live
later. A grant row of before may live again, but only through a consent after `t` that widens it (the widen writes its
instant: `grant_widen_witness`): no grant made at or before `t` lives. -/
theorem factor_reset_is_credential_change {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true) {s : OSt}
    (hs : Inv g.c g.H s.tk) (t : Time) (a : Actor) (hok : cutOk g { s with fra := raise g s s.fra a t } a = true)
    (es : List (Time × OEv)) :
    facLive (ostep g s t (.factorReset a)) a = false ∧
    (∀ z ∈ s.tk.rows, z.actor = a → ∀ tok, z.digest = g.H tok → ∀ t' au,
      authTok g (orun g (ostep g s t (.factorReset a)) es) t' tok au = none) ∧
    (∀ i x, s.aux.find? (fun x => decide (x.id = i)) = some x → x.user = a → x.kind ≠ .grant →
      authAux g (orun g (ostep g s t (.factorReset a)) es) i = false) ∧
    (∀ i x, (orun g (ostep g s t (.factorReset a)) es).aux.find? (fun x => decide (x.id = i)) = some x →
      x.user = a → authAux g (orun g (ostep g s t (.factorReset a)) es) i = true → t < x.made) ∧
    (∀ t' tok au r, authTok g (orun g (ostep g s t (.factorReset a)) es) t' tok au = some r → r.actor = a →
      t < madeF (orun g (ostep g s t (.factorReset a)) es) r.family) ∧
    (facLive (orun g (ostep g s t (.factorReset a)) es) a = true →
      ∃ c, (orun g (ostep g s t (.factorReset a)) es).fac a = some c ∧ t < c) := by
  rw [show ostep g s t (.factorReset a) = cutDel g { s with fra := raise g s s.fra a t } a t by
    simp only [ostep, cutTx]; rw [if_pos hok]]
  simp only [cutDel_run]
  have hlt : issuedMax s a < ({ s with fra := raise g s s.fra a t } : OSt).fra a := issued_lt_raise hf s s.fra a t
  have ht : t ≤ (orun g { s with fra := raise g s s.fra a t } (cutPre g a t ++ es)).fra a :=
    le_trans (t_le_raise g s s.fra a t) (orun_cuts g a { s with fra := raise g s s.fra a t } (cutPre g a t ++ es)).2.2
  refine ⟨?_, fun z hz hza tok hzd t' au =>
      cut_stays (s1 := { s with fra := raise g s s.fra a t }) hm hs hz (row_under_fra (s := s) (S := { s with fra := raise g s s.fra a t }) rfl hlt hz hza) _ tok
        hzd t' au,
    fun i x hx hxa hk =>
      aux_cut_stays (s1 := { s with fra := raise g s s.fra a t }) hm hx hk
        (aux_under_fra hlt (List.mem_of_find?_eq_some hx) hxa) _, fun i x hx hxa hl => ?_, ?_, ?_⟩
  · change facLive { s with fra := raise g s s.fra a t } a = false
    have hfac : ({ s with fra := raise g s s.fra a t } : OSt).fac a = s.fac a := rfl
    unfold facLive; rw [hfac]
    cases h : s.fac a with
    | none => rfl
    | some c => exact decide_eq_false (not_lt.2 (le_of_lt (lt_of_le_of_lt (fac_le_issued h) hlt)))
  · unfold authAux at hl; rw [hx] at hl
    simp only [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact lt_of_le_of_lt (le_trans ht (hxa ▸ le_auxCut_fra _ x)) hl.1.2
  · intro t' tok au r hr hra
    unfold authTok at hr
    split at hr
    · split at hr
      · rename_i r' _ h
        cases hr
        simp only [markOk, hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [hra] at h
        exact lt_of_le_of_lt (le_trans ht (le_cutOf_fra _ _ _)) h.2
      · cases hr
    · cases hr
  · intro hl
    unfold facLive at hl
    split at hl
    · rename_i c hc
      exact ⟨c, hc, lt_of_le_of_lt ht (by simpa using hl)⟩
    · cases hl

/-- **factor_after_reset_lives.** A factor confirmed after `factors_reset_at` (its instant above the mark) by a user who
can act is live, and stays live through any collections, a late or redelivered one included. -/
theorem factor_after_reset_lives {g : OCfg} (hm : g.readMark = true) (hu : g.gcByUser = false) {s : OSt} {a : Actor}
    (ha : a ∉ s.dis) {t t1 τ : Time} (hτ : (ostep g s t (.factorReset a)).fra a < τ) (gs : List (Time × OEv))
    (hgs : AllGc gs) :
    facLive (orun g s ((t, .factorReset a) :: (t1, .confirm a τ) :: gs)) a = true := by
  change facLive (orun g (ostep g (ostep g s t (.factorReset a)) t1 (.confirm a τ)) gs) a = true
  rw [(gcs_no_answer hm hu _ gs hgs).2.2]
  have hfr := cutTx_frame g s { s with fra := raise g s s.fra a t } a t rfl rfl rfl
  have hno : refused g (ostep g s t (.factorReset a)) a = false := by
    simp only [refused, canAct]
    rw [show (ostep g s t (.factorReset a)).dis = s.dis from hfr.1]; simp [ha]
  have e : ostep g (ostep g s t (.factorReset a)) t1 (.confirm a τ) =
      { ostep g s t (.factorReset a) with fac := Function.update (ostep g s t (.factorReset a)).fac a (some τ) } := by
    change (if refused g (ostep g s t (.factorReset a)) a = true then _ else _) = _
    rw [hno]; rfl
  rw [e]; simp [facLive, hτ]

/-! ## end_sessions -/

/-- **end_sessions_ends_sessions.** `end_sessions a` at `t` leaves `disabled_at` as it was; no access or refresh token,
browser session, pending step or code of `a` from before it is live after any run; every key and grant answers as
before it, any collections delivered after it included. -/
theorem end_sessions_ends_sessions {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true)
    (hu : g.gcByUser = false) {s : OSt} (hs : Inv g.c g.H s.tk) (t : Time) (a : Actor) (es gs : List (Time × OEv))
    (hgs : AllGc gs) :
    (ostep g s t (.endSessions a)).dis = s.dis ∧
    (∀ z ∈ s.tk.rows, z.actor = a → z.kind ≠ .key → ∀ tok, z.digest = g.H tok → ∀ t' au,
      authTok g (orun g (ostep g s t (.endSessions a)) es) t' tok au = none) ∧
    (∀ i x, s.aux.find? (fun x => decide (x.id = i)) = some x → x.user = a → x.kind ≠ .grant →
      authAux g (orun g (ostep g s t (.endSessions a)) es) i = false) ∧
    (∀ t' tok au r, r.kind = .key →
      (authTok g (orun g (ostep g s t (.endSessions a)) gs) t' tok au = some r ↔ authTok g s t' tok au = some r)) ∧
    (∀ i x, s.aux.find? (fun x => decide (x.id = i)) = some x → x.kind = .grant →
      authAux g (orun g (ostep g s t (.endSessions a)) gs) i = authAux g s i) := by
  have hlt : issuedMax s a < (ostep g s t (.endSessions a)).sva a := issued_lt_raise hf s s.sva a t
  refine ⟨rfl, fun z hz hza hk tok hzd t' au =>
      cut_stays (s1 := ostep g s t (.endSessions a)) hm hs hz (row_under_sva rfl hlt hz hza hk) es tok hzd t' au,
    fun i x hx hxa hk =>
      aux_cut_stays (s1 := ostep g s t (.endSessions a)) hm hx hk
        (aux_under_sva hlt (List.mem_of_find?_eq_some hx) hxa hk) es,
    fun t' tok au r hk => ?_, fun i x hx hk => ?_⟩
  · rw [(gcs_no_answer hm hu _ gs hgs).1]; exact authTok_key (S := ostep g s t (.endSessions a)) (s := s) rfl rfl rfl rfl hk rfl
  · rw [(gcs_no_answer hm hu _ gs hgs).2.1]; exact authAux_grant (S := ostep g s t (.endSessions a)) (s := s) rfl rfl rfl hx hk rfl

/-! ## RT99 (a): the cut ends the user's keys, grants and links in its own transaction -/

/-- **RT99 (a)'s `Inv`.** No grant or link of a user (an `Aux` row of kind `grant`, not deleted: `GET /oauth_grants`
and the links list it) and no key (a key row, not revoked: `GET /api_keys` lists it) is made at or below the user's
`cutK`. -/
def CutInv (s : OSt) : Prop :=
  (∀ x ∈ s.aux, x.kind = .grant → x.dead = false → cutK s x.user < x.made) ∧
  (∀ r ∈ s.tk.rows, r.kind = .key → r.revoked = none → cutK s r.actor < madeF s r.family)

/-- What a reachable store keeps beside Tokens' `Inv`: every recorded family instant names an issued family, and the
`Aux` ids are distinct (a primary key). -/
def Wf (s : OSt) : Prop := (∀ p ∈ s.made, p.1 < s.tk.nextFam) ∧ (s.aux.map (·.id)).Nodup

theorem keeps_back {f : Row → Row} (hf : Keeps f) {z0 : Row} (hk : (f z0).kind = .key) (hr : (f z0).revoked = none) :
    z0.family = (f z0).family ∧ z0.actor = (f z0).actor ∧ z0.kind = .key ∧ z0.revoked = none := by
  refine ⟨(hf.family z0).symm, (hf.actor z0).symm, (hf.kind z0) ▸ hk, ?_⟩
  cases h : z0.revoked with
  | none => rfl
  | some v =>
    have := hf.revoked z0 (by simp [h])
    rw [hr] at this; cases this

theorem map_keys {f : Row → Row} (hf : Keeps f) {l : List Row} {z : Row} (hz : z ∈ l.map f) (hk : z.kind = .key)
    (hr : z.revoked = none) :
    ∃ z0 ∈ l, z0.family = z.family ∧ z0.actor = z.actor ∧ z0.kind = .key ∧ z0.revoked = none := by
  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
  exact ⟨z0, hz0, keeps_back hf hk hr⟩

theorem lookup_of_verify {H : Token → Digest} {s : St} {t : Time} {tok : Token} {a : Aud} {m : Row}
    (h : verify H s t tok a = some m) : lookup s (H tok) = some m := by
  unfold verify at h
  revert h
  cases kindOf tok with
  | none => simp
  | some k => cases k <;> (cases hl : lookup s (H tok) <;> simp_all)

/-- A key row after a Tokens event: a key row of before, kept in place and not revoked, or the key a successful mint
made, in the fresh family, for the user of the presented token's row. -/
theorem step_keys (c : Conf) (H : Token → Digest) (s : St) (t : Time) (e : Event) {z : Row}
    (hz : z ∈ (step c H s t e).1.rows) (hk : z.kind = .key) (hr : z.revoked = none) :
    (∃ z0 ∈ s.rows, z0.family = z.family ∧ z0.actor = z.actor ∧ z0.kind = .key ∧ z0.revoked = none) ∨
    (∃ tok q m, e = .mint tok q ∧ lookup s (H tok) = some m ∧ (step c H s t e).2 = true ∧ z.family = s.nextFam ∧
      z.actor = m.actor) := by
  have self : z ∈ s.rows →
      ∃ z0 ∈ s.rows, z0.family = z.family ∧ z0.actor = z.actor ∧ z0.kind = .key ∧ z0.revoked = none :=
    fun h => ⟨z, h, rfl, rfl, hk, hr⟩
  cases e with
  | login u sc au ba br =>
    left
    simp only [step, stepLogin] at hz
    split at hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact self hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp [mk] at hk
    · exact self hz
  | refresh tok ba br | refreshConf tok ba br =>
    left
    simp only [step, stepRefresh] at hz
    split at hz
    · split at hz
      · exact self hz
      · split at hz
        · split at hz
          · split at hz
            · exact map_keys (keeps_revokeIn _ _) hz hk hr
            · exact self hz
          · split at hz
            · rename_i s' hrot
              unfold rotate rotateW at hrot
              simp only at hrot
              split at hrot
              · cases hrot
              · split at hrot
                · cases hrot
                  rcases List.mem_append.1 hz with hz | hz
                  · exact map_keys (keeps_markUsed _ _) hz hk hr
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl <;> simp [mk] at hk
                · cases hrot
            · exact self hz
        · exact self hz
    · exact self hz
  | revoke tok =>
    left
    simp only [step] at hz
    split at hz
    · exact self hz
    · exact map_keys (keeps_revokeIn _ _) hz hk hr
  | mint tok q =>
    simp only [step, mintW, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hz ⊢
    split at hz
    · exact .inl (self hz)
    · rename_i m hv
      split at hz
      · rename_i hc
        rcases List.mem_append.1 hz with hz | hz
        · exact .inl (self hz)
        · rw [List.mem_singleton] at hz; subst hz
          refine .inr ⟨tok, q, m, rfl, lookup_of_verify hv, ?_, rfl, rfl⟩
          simp [hc]
      · exact .inl (self hz)
  | reset u =>
    left
    exact map_keys (keeps_revokeIn _ _) hz hk hr
  | change tok =>
    left
    simp only [step] at hz
    split at hz
    · split at hz
      · exact map_keys (keeps_revokeIn _ _) hz hk hr
      · exact self hz
    · exact self hz

theorem login_fresh (c : Conf) (H : Token → Digest) (s : St) (t : Time) (u : Uuid) (sc : List Scope) (au : List Aud)
    (ba br : Token) (h : (step c H s t (.login u sc au ba br)).2 = true) :
    (step c H s t (.login u sc au ba br)).1.nextFam = s.nextFam + 1 := by
  simp only [step, stepLogin] at h ⊢
  split at h <;> simp_all

theorem mint_fresh (c : Conf) (H : Token → Digest) (s : St) (t : Time) (tok : Token) (q : MintReq)
    (h : (step c H s t (.mint tok q)).2 = true) : (step c H s t (.mint tok q)).1.nextFam = s.nextFam + 1 := by
  simp only [step, mintW, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
  split at h
  · simp at h
  · split at h <;> simp_all

theorem newMade_ext (s : OSt) (τ : Time) (e : Event) (ok : Bool) :
    ∃ l, newMade s τ e ok = s.made ++ l ∧ ∀ p ∈ l, s.tk.nextFam ≤ p.1 := by
  cases e <;> simp only [newMade] <;> (try split) <;>
    first | exact ⟨_, rfl, by simp⟩ | exact ⟨[], by simp, by simp⟩

theorem madeF_okTok (g : OCfg) (s : OSt) (τ t : Time) (e : Event) (o : Origin) {f : Family}
    (hf : f < s.tk.nextFam) : madeF (okTok g s τ t e o) f = madeF s f := by
  obtain ⟨l, hl, hp⟩ := newMade_ext s τ e (step g.c g.H s.tk t e).2
  unfold madeF okTok; simp only; rw [hl, find_append_none]
  intro p hpl; exact decide_eq_false (Nat.ne_of_gt (lt_of_lt_of_le hf (hp p hpl)))

/-- A transaction of Tokens keeps `CutInv` and `Wf` when a key it mints is made above its user's `cutK`. -/
theorem cutInv_okTok {g : OCfg} {s : OSt} (hs : Inv g.c g.H s.tk) (hw : Wf s) (hi : CutInv s) (τ t : Time)
    (e : Event) (o : Origin) (hm : ∀ tok q m, e = .mint tok q → lookup s.tk (g.H tok) = some m → cutK s m.actor < τ) :
    CutInv (okTok g s τ t e o) ∧ Wf (okTok g s τ t e o) := by
  have hmv := step_moves hs t e
  refine ⟨⟨fun x hx hk hd => hi.1 x hx hk hd, fun r hr hk hrv => ?_⟩, ⟨fun p hp => ?_, hw.2⟩⟩
  · change cutK s r.actor < madeF (okTok g s τ t e o) r.family
    rcases step_keys g.c g.H s.tk t e hr hk hrv with ⟨z0, hz0, hf, ha, hk0, hr0⟩ | ⟨tok, q, m, rfl, hl, hok, hf, ha⟩
    · have h1 := hi.2 z0 hz0 hk0 hr0
      rw [ha, hf] at h1
      rw [madeF_okTok g s τ t _ o (hf ▸ hs.fam z0 hz0)]; exact h1
    · have h0 : s.made.find? (fun p => decide (p.1 = s.tk.nextFam)) = none :=
        List.find?_eq_none.2 (fun p hp => by simpa using Nat.ne_of_lt (hw.1 p hp))
      have hτ : madeF (okTok g s τ t (.mint tok q) o) r.family = τ := by
        rw [hf]; simp [madeF, okTok, newMade, hok, List.find?_append, h0]
      rw [hτ, ha]; exact hm tok q m rfl hl
  · change p ∈ newMade s τ e (step g.c g.H s.tk t e).2 at hp
    change p.1 < (step g.c g.H s.tk t e).1.nextFam
    have hold : p ∈ s.made → p.1 < (step g.c g.H s.tk t e).1.nextFam :=
      fun h => lt_of_lt_of_le (hw.1 p h) (nextFam_moves hmv)
    cases e
    case login u sc au ba br =>
      simp only [newMade] at hp
      split at hp
      · rename_i hok
        rcases List.mem_append.1 hp with hp | hp
        · exact hold hp
        · rw [List.mem_singleton] at hp; subst hp
          rw [login_fresh _ _ _ _ _ _ _ _ _ hok]; exact Nat.lt_succ_self _
      · exact hold hp
    case mint tok q =>
      simp only [newMade] at hp
      split at hp
      · rename_i hok
        rcases List.mem_append.1 hp with hp | hp
        · exact hold hp
        · rw [List.mem_singleton] at hp; subst hp
          rw [mint_fresh _ _ _ _ _ _ hok]; exact Nat.lt_succ_self _
      · exact hold hp
    all_goals (simp only [newMade] at hp; exact hold hp)

theorem cutK_congr {s S : OSt} (hm : S.stamp = s.stamp) (hf : S.fra = s.fra) (b : Actor) : cutK S b = cutK s b := by
  simp [cutK, hm, hf]

theorem madeF_congr {s S : OSt} (hmd : S.made = s.made) (f : Family) : madeF S f = madeF s f := by
  unfold madeF; rw [hmd]

/-- A transaction that only deletes (a row of after that is live was there before, the marks and instants kept) keeps
`CutInv` and `Wf`. -/
theorem cutInv_kill {s S : OSt} (hm : S.stamp = s.stamp) (hf : S.fra = s.fra) (hmd : S.made = s.made)
    (hn : S.tk.nextFam = s.tk.nextFam) (hax : ∀ y ∈ S.aux, y.dead = false → y ∈ s.aux)
    (hids : S.aux.map (·.id) = s.aux.map (·.id)) (hrows : ∀ r ∈ S.tk.rows, r.revoked = none → r ∈ s.tk.rows)
    (hi : CutInv s) (hw : Wf s) : CutInv S ∧ Wf S := by
  refine ⟨⟨fun y hy hk hd => ?_, fun r hr hk hrv => ?_⟩, ⟨fun p hp => ?_, by rw [hids]; exact hw.2⟩⟩
  · rw [cutK_congr hm hf]; exact hi.1 y (hax y hy hd) hk hd
  · rw [cutK_congr hm hf, madeF_congr hmd]; exact hi.2 r (hrows r hr hrv) hk hrv
  · rw [hn]; exact hw.1 p (hmd ▸ hp)

theorem gcAux_live {g : OCfg} {s : OSt} {b : Actor} {y : Aux} (h : (gcAux g s b y).dead = false) : gcAux g s b y = y := by
  unfold gcAux at h ⊢; split at h <;> simp_all

theorem gcRow_live {g : OCfg} {s : OSt} {b : Actor} {t : Time} {r : Row} (h : (gcRow g s b t r).revoked = none) :
    gcRow g s b t r = r := by
  unfold gcRow at h ⊢; split at h <;> simp_all

theorem pkAux_live {s : OSt} {b : Actor} {y : Aux} (h : (pkAux s b y).dead = false) : pkAux s b y = y := by
  unfold pkAux at h ⊢; split at h <;> simp_all

theorem pkRow_live {s : OSt} {b : Actor} {t : Time} {r : Row} (h : (pkRow s b t r).revoked = none) :
    pkRow s b t r = r := by
  unfold pkRow at h ⊢; split at h <;> simp_all

theorem ids_map {f : Aux → Aux} (hf : ∀ x, (f x).id = x.id) (l : List Aux) : (l.map f).map (·.id) = l.map (·.id) := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hf x)

/-- The cut's delete on the state `S` its mark was raised in: every key, grant and link of `a` left is above the new
`cutK`; another user's are as before. -/
theorem cutInv_prune {s S : OSt} (a : Actor) (t : Time) (htk : S.tk = s.tk) (hax : S.aux = s.aux)
    (hmd : S.made = s.made) (hc : ∀ b, b ≠ a → cutK S b = cutK s b) (hi : CutInv s) (hw : Wf s) :
    CutInv (pruneK S a t) ∧ Wf (pruneK S a t) := by
  refine ⟨⟨fun y hy hk hd => ?_, fun r hr hk hrv => ?_⟩, ⟨fun p hp => ?_, ?_⟩⟩
  · change y ∈ S.aux.map (pkAux S a) at hy
    change cutK S y.user < y.made
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    have e0 := pkAux_live hd
    rw [e0] at hk hd ⊢
    by_cases hu : y0.user = a
    · by_contra hle
      have hle' : y0.made ≤ cutK S a := hu ▸ not_lt.1 hle
      unfold pkAux at e0
      rw [if_pos (by simp [hu, hk, hle'])] at e0
      have := congrArg Aux.dead e0; simp [hd] at this
    · rw [hc _ hu]; exact hi.1 y0 (hax ▸ hy0) hk hd
  · change r ∈ S.tk.rows.map (pkRow S a t) at hr
    change cutK S r.actor < madeF S r.family
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    have e0 := pkRow_live hrv
    rw [e0] at hk hrv ⊢
    by_cases hu : r0.actor = a
    · by_contra hle
      have hle' : madeF S r0.family ≤ cutK S a := hu ▸ not_lt.1 hle
      unfold pkRow at e0
      rw [if_pos (by simp [pkHit, hu, hk, hrv, hle'])] at e0
      have := congrArg Row.revoked e0; simp [hrv] at this
    · rw [hc _ hu, madeF_congr hmd]; exact hi.2 r0 (htk ▸ hr0) hk hrv
  · change p.1 < S.tk.nextFam; rw [htk]; exact hw.1 p (hmd ▸ hp)
  · change (S.aux.map (pkAux S a)).map (·.id) |>.Nodup
    rw [ids_map (fun x => (akeeps_pkAux S a x).1), hax]; exact hw.2

theorem raise_other (g : OCfg) (s : OSt) (m : Actor → Time) {a b : Actor} (t : Time) (hb : b ≠ a) :
    raise g s m a t b = m b := by
  simp [raise, Function.update_of_ne hb]

/-- **cut_inv_step.** In z0's design (the cut's own delete, the refusals of a consent, a link and a key at or below the
cut), every committed transaction keeps `CutInv` (and the bookkeeping `Wf`) of a store with Tokens' `Inv`. -/
theorem cut_inv_step {g : OCfg} (hd : g.cutDeletes = true) (hr : g.refuseAtCut = true)
    (hk : g.refuseMintAtCut = true) (hp : g.cutPartial = false) {s : OSt} (hs : Inv g.c g.H s.tk) (hw : Wf s) (hi : CutInv s) (t : Time)
    (e : OEv) : CutInv (ostep g s t e) ∧ Wf (ostep g s t e) := by
  cases e with
  | tok e o τ =>
    simp only [ostep]
    split
    · rename_i a ha
      split
      · exact ⟨hi, hw⟩
      · rename_i hno
        refine cutInv_okTok hs hw hi τ t e o (fun tok q m he hl => ?_)
        subst he
        have ha' : a = m.actor := by simp [issuer, hl] at ha; exact ha.symm
        simp only [Bool.or_eq_true, not_or] at hno
        have := hno.2
        simp [mintAtCut, hk, isMint] at this
        rw [← ha']; exact this
    · rename_i ha
      refine cutInv_okTok hs hw hi τ t e o (fun tok q m he hl => ?_)
      subst he; simp [issuer, hl] at ha
  | issue k a i τ =>
    simp only [ostep]
    split
    · exact ⟨hi, hw⟩
    · rename_i hno
      simp only [Bool.or_eq_true, not_or] at hno
      have hga : k = .grant → cutK s a < τ := fun hkg => by
        have := hno.2; simp [grantAtCut, hr, hkg] at this; exact this
      split
      · rename_i hn
        have hni : ∀ y ∈ s.aux, y.id ≠ i := fun y hy h => by
          have := List.find?_eq_none.1 hn y hy; simp [h] at this
        refine ⟨⟨fun x hx hkx hdx => ?_, hi.2⟩, ⟨hw.1, ?_⟩⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact hi.1 x hx hkx hdx
          · rw [List.mem_singleton] at hx; subst hx; exact hga hkx
        · change ((s.aux ++ [({ id := i, kind := k, user := a, made := τ, dead := false } : Aux)]).map (·.id)).Nodup
          rw [List.map_append, List.nodup_append]
          refine ⟨hw.2, by simp, ?_⟩
          intro u hu v hv; simp only [List.mem_map] at hu; simp at hv
          obtain ⟨y, hy, rfl⟩ := hu; rw [hv]; exact hni y hy
      · rename_i x hx
        have hxm : x ∈ s.aux := List.mem_of_find?_eq_some hx
        have hxi : x.id = i := by simpa using List.find?_some hx
        split
        · rename_i hc
          refine ⟨⟨fun y hy hky hdy => ?_, hi.2⟩, ⟨hw.1, ?_⟩⟩
          · change y ∈ s.aux.map (widen i τ) at hy
            change cutK s y.user < y.made
            obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
            unfold widen at hky hdy ⊢
            by_cases hyi : y0.id = i ∧ y0.kind = .grant
            · rw [if_pos hyi] at hdy ⊢
              have e0 : y0 = x := List.inj_on_of_nodup_map hw.2 hy0 hxm (hyi.1.trans hxi.symm)
              subst e0
              simp only; rw [hc.2.2.1]; exact hga hc.1
            · rw [if_neg hyi] at hky hdy ⊢
              exact hi.1 y0 hy0 hky hdy
          · change ((s.aux.map (widen i τ)).map (·.id)).Nodup
            rw [ids_map (fun x => (akeeps_widen i τ x).1)]; exact hw.2
        · exact ⟨hi, hw⟩
  | disable a => exact ⟨hi, hw⟩
  | enable a => exact ⟨hi, hw⟩
  | endSessions a => exact ⟨hi, hw⟩
  | factorReset a =>
    by_cases hok : cutOk g { s with fra := raise g s s.fra a t } a = true
    · rw [show ostep g s t (.factorReset a) = cutDel g { s with fra := raise g s s.fra a t } a t by
        simp only [ostep, cutTx]; rw [if_pos hok], cutDel_eq, if_pos hd]
      exact cutInv_prune (s := s) a t rfl rfl rfl (fun b hb => by simp [cutK, raise_other g s s.fra t hb]) hi hw
    · rw [show ostep g s t (.factorReset a) = s by simp only [ostep, cutTx]; rw [if_neg hok, hp]; rfl]
      exact ⟨hi, hw⟩
  | credReset a =>
    by_cases hok : cutOk g { s with stamp := raise g s s.stamp a t } a = true
    · rw [show ostep g s t (.credReset a) = cutDel g { s with stamp := raise g s s.stamp a t } a t by
        simp only [ostep, cutTx]; rw [if_pos hok], cutDel_eq, if_pos hd]
      exact cutInv_prune (s := s) a t rfl rfl rfl (fun b hb => by simp [cutK, raise_other g s s.stamp t hb]) hi hw
    · rw [show ostep g s t (.credReset a) = s by simp only [ostep, cutTx]; rw [if_neg hok, hp]; rfl]
      exact ⟨hi, hw⟩
  | confirm a τ => simp only [ostep]; split <;> exact ⟨hi, hw⟩
  | mfaDelete a => exact ⟨hi, hw⟩
  | gc b =>
    refine cutInv_kill (s := s) (S := ostep g s t (.gc b)) rfl rfl rfl rfl (fun y hy hdy => ?_)
      (ids_map (fun x => (akeeps_gcAux g s b x).1) _)
      (fun r hr hrv => ?_) hi hw
    · change y ∈ s.aux.map (gcAux g s b) at hy
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
      rw [gcAux_live hdy]; exact hy0
    · change r ∈ s.tk.rows.map (gcRow g s b t) at hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
      rw [gcRow_live hrv]; exact hr0
  | prune b =>
    refine cutInv_kill (s := s) (S := ostep g s t (.prune b)) rfl rfl rfl rfl (fun y hy hdy => ?_)
      (ids_map (fun x => (akeeps_pkAux s b x).1) _)
      (fun r hr hrv => ?_) hi hw
    · change y ∈ s.aux.map (pkAux s b) at hy
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
      rw [pkAux_live hdy]; exact hy0
    · change r ∈ s.tk.rows.map (pkRow s b t) at hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
      rw [pkRow_live hrv]; exact hr0

/-- **cut_inv** (RT99 a, the trace invariant). From a store with Tokens' `Inv`, `Wf` and `CutInv` (the empty store:
`cut_inv_empty`), after every committed transaction of any run, no key, grant or link of any user is live at or below
the user's `cutK`: the cut deletes them in its own transaction, and a consent, a link or a key at or below the cut is
refused in its own. -/
theorem cut_inv {g : OCfg} (hd : g.cutDeletes = true) (hr : g.refuseAtCut = true) (hk : g.refuseMintAtCut = true)
    (hp : g.cutPartial = false) :
    ∀ (s : OSt) (es : List (Time × OEv)), Inv g.c g.H s.tk → Wf s → CutInv s → CutInv (orun g s es) ∧ Wf (orun g s es)
  | _, [], _, hw, hi => ⟨hi, hw⟩
  | s, (t, e) :: es, hs, hw, hi =>
    have h1 := cut_inv_step hd hr hk hp hs hw hi t e
    cut_inv hd hr hk hp (ostep g s t e) es (inv_moves hs (ostep_moves g hs t e)) h1.2 h1.1

/-- **cut_ends_all.** With the floor (`identity.mark_floor`), at the commit of a factor reset or a password change or
reset of `a` (`CutCommits`; one whose delete is refused writes nothing, `cut_all_or_nothing`), EVERY key, grant and
link of `a` is deleted, whatever clock made it: the set delete "all of the user's" and "at or below the cut" are the
same rows, so the Go may filter by the user alone. -/
theorem cut_ends_all {g : OCfg} (hd : g.cutDeletes = true) (hf : g.floor = true) (s : OSt) (t : Time) (a : Actor)
    {m : OEv} (hm : CutCommits g s t a m) :
    (∀ x ∈ (ostep g s t m).aux, x.user = a → x.kind = .grant → x.dead = true) ∧
    (∀ r ∈ (ostep g s t m).tk.rows, r.actor = a → r.kind = .key → r.revoked.isSome) := by
  -- the cut of `a` after the mark is above every instant of `a` before it
  obtain ⟨S, hS, htk, hax, hmd, -, -, -, hlt⟩ := cutCommits_eq hm
  have hlt := hlt hf
  rw [hS, cutDel_eq, if_pos hd]
  refine ⟨fun x hx hxa hxk => ?_, fun r hr hra hrk => ?_⟩
  · change x ∈ S.aux.map (pkAux S a) at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    have hu : x0.user = a := by rw [← hxa]; exact ((akeeps_pkAux S a x0).2.1).symm
    have hk0 : x0.kind = .grant := by rw [← hxk]; exact ((akeeps_pkAux S a x0).2.2.1).symm
    have hle : x0.made ≤ cutK S a := le_of_lt (lt_of_le_of_lt (aux_le_issued (hax ▸ hx0) hu) hlt)
    simp [pkAux, hu, hk0, hle]
  · change r ∈ S.tk.rows.map (pkRow S a t) at hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    have ha0 : r0.actor = a := by rw [← hra]; exact ((keeps_pkRow S a t).actor r0).symm
    have hk0 : r0.kind = .key := by rw [← hrk]; exact ((keeps_pkRow S a t).kind r0).symm
    have hle : madeF S r0.family ≤ cutK S a := by
      rw [madeF_congr hmd]; exact le_of_lt (lt_of_le_of_lt (row_le_issued (htk ▸ hr0) ha0) hlt)
    unfold pkRow
    by_cases hrv : r0.revoked.isNone = true
    · simp [pkHit, ha0, hk0, hle, hrv]
    · simp only [Option.isNone_iff_eq_none] at hrv
      split <;> simp_all [Option.isSome_iff_ne_none]

/-- **prune_idle.** On a store where `CutInv` holds, the hourly prune's delete of keys, grants and links finds nothing:
it is a backstop, and in z0's design it never deletes a row (a row it would delete is a defect elsewhere: a write path
that misses the refusal, `create_at_cut_breaks`). -/
theorem prune_idle {g : OCfg} {s : OSt} (hi : CutInv s) (t : Time) (b : Actor) :
    (ostep g s t (.prune b)).tk = s.tk ∧ (ostep g s t (.prune b)).aux = s.aux := by
  refine ⟨?_, ?_⟩
  · change (⟨s.tk.rows.map (pkRow s b t), s.tk.nextFam⟩ : St) = s.tk
    have : s.tk.rows.map (pkRow s b t) = s.tk.rows := by
      conv_rhs => rw [← List.map_id s.tk.rows]
      apply List.map_congr_left
      intro r hr
      unfold pkRow
      split
      · rename_i h
        simp only [pkHit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨ha, hk⟩, hle⟩, hrv⟩ := h
        have := hi.2 r hr hk hrv; rw [ha] at this; exact absurd hle (not_le.2 this)
      · rfl
    rw [this]
  · change s.aux.map (pkAux s b) = s.aux
    conv_rhs => rw [← List.map_id s.aux]
    apply List.map_congr_left
    intro x hx
    unfold pkAux
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hu, hk⟩, hle⟩ := h
      cases hdx : x.dead
      · have := hi.1 x hx hk hdx; rw [hu] at this; exact absurd hle (not_le.2 this)
      · cases x; simp_all
    · rfl

/-- **cut_is_set_delete** (review M-3 and D-M1: the bridge to `SetWrite`). The cut's delete is 18.7's set delete run
by identity's handler (`SetWrite.handler_set_exact`, `byList := false`: a row it cannot see (`keySee`, `auxSee`) or
may not delete (`keyDel`, `auxDel`) refuses the whole, `SetWrite.hidden_row_handler_refuses`): one over the user's
grants and links (live: not deleted; picked: at or below `cutK`), one over the key rows. The cut commits exactly when
both set deletes commit, and each leaves exactly the rows `cutDel` deletes. The handler stores (`storeOf`) carry no
edges, so check B is in each row's `keyDel` / `auxDel`: stricter than the set's (a grant named by a link the same cut
deletes is refused per row, never by the set), fail closed; the Go judges check B once for the set (review D-L2). -/
theorem cut_is_set_delete (g : OCfg) (S : OSt) (b : Actor) (t : Time) (hd : g.cutDeletes = true) :
    let hitA : Aux → Bool := fun x => decide (x.user = b) && decide (x.kind = .grant) && decide (x.made ≤ cutK S b)
    let setA := SetWrite.setV { byList := false } (SetWrite.engOf S.aux g.auxSee g.auxDel)
      (SetWrite.storeOf (fun x => !x.dead) S.aux) (SetWrite.filterOf S.aux hitA) .del
    let setK := SetWrite.setV { byList := false } (SetWrite.engOf S.tk.rows g.keySee g.keyDel)
      (SetWrite.storeOf (fun r => r.revoked.isNone) S.tk.rows) (SetWrite.filterOf S.tk.rows (pkHit S b)) .del
    cutOk g S b = (setK.isSome && setA.isSome) ∧
      (∀ s' o, setA = some (s', o) → s'.map (·.live) = (cutDel g S b t).aux.map (fun x => !x.dead)) ∧
      (∀ s' o, setK = some (s', o) → s'.map (·.live) = (cutDel g S b t).tk.rows.map (fun r => r.revoked.isNone)) := by
  intro hitA setA setK
  obtain ⟨hA1, hA2⟩ := SetWrite.handler_set_exact (fun x : Aux => !x.dead) hitA g.auxSee g.auxDel S.aux
  obtain ⟨hK1, hK2⟩ :=
    SetWrite.handler_set_exact (fun r : Row => r.revoked.isNone) (pkHit S b) g.keySee g.keyDel S.tk.rows
  refine ⟨?_, fun s' o h => ?_, fun s' o h => ?_⟩
  · show cutOk g S b = (setK.isSome && setA.isSome)
    rw [show setK.isSome = _ from hK1, show setA.isSome = _ from hA1]
    simp only [cutOk, hd, Bool.not_true, Bool.false_or]
    rfl
  · rw [hA2 s' o h]
    simp only [cutDel, hd, ite_true, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp, pkAux, hitA]
    by_cases h1 : x.user = b <;> by_cases h2 : x.kind = .grant <;> by_cases h3 : x.made ≤ cutK S b <;>
      simp [h1, h2, h3]
  · rw [hK2 s' o h]
    simp only [cutDel, hd, ite_true, List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, pkRow]
    by_cases h1 : pkHit S b r = true <;> cases h2 : r.revoked <;> simp [h1, h2]

/-! ## Scopes (the owner decision of 2026-12-10) -/

/-- A person's own login session (browser or login pair): no key, a family the person's login opened. -/
def personal (s : OSt) (r : Row) : Bool := decide (r.kind ≠ .key) && decide (originF s r.family = .login)

/-- The Principal the verifier returns for a row: a person's own login session carries no scope list; a key and an
OAuth client's access token carry theirs, with `CheckScopes` when identity's default is on. -/
def princ (g : OCfg) (s : OSt) (r : Row) : ScopeCheck.Principal Scope :=
  { scopes := if personal s r then [] else r.scopes, checkScopes := g.scopeCheck && !personal s r }

/-- An op allowed to a token by scope: core's check (`ScopeCheck.passes` with the one trigger `ScopeCheck.checked`) on
the Principal of its row, the op's exact name needed. -/
def allowOp (g : OCfg) (s : OSt) (t : Time) (tok : Token) (au : Aud) (op : Scope) : Bool :=
  match authTok g s t tok au with
  | some r => ScopeCheck.passes (ScopeCheck.checked g.derived) (princ g s r) [op]
  | none => false

/-- **checked_token_in_scope.** A key or an OAuth client's access token, checked by identity's default OR because it
carries a name z0 derives (the owner decision of 2026-12-10: `ScopeCheck.checked`), allowed an op has the op in its
own scope list, and that list is within what its actor's login may carry (Tokens' `Inv.bound`: never widened). -/
theorem checked_token_in_scope {g : OCfg} {s : OSt} (hs : Inv g.c g.H s.tk) {t : Time}
    {tok : Token} {au : Aud} {op : Scope} {r : Row} (hr : authTok g s t tok au = some r)
    (hc : r.kind = .key ∨ originF s r.family = .client)
    (hck : g.scopeCheck = true ∨ ∃ n ∈ r.scopes, g.derived n = true) (ha : allowOp g s t tok au op = true) :
    op ∈ r.scopes ∧ op ∈ g.c.grant r.actor := by
  have hp : personal s r = false := by
    rcases hc with hk | ho
    · simp [personal, hk]
    · simp [personal, ho]
  have hin : op ∈ r.scopes := by
    simp only [allowOp, hr] at ha
    have htrig : ScopeCheck.checked g.derived (princ g s r) = true := by
      rcases hck with h | h
      · simp [ScopeCheck.checked, princ, hp, h]
      · exact ScopeCheck.checked_of_derived (by simpa [princ, hp] using h)
    simpa [princ, hp] using (ScopeCheck.passes_iff.1 ha) htrig op (by simp)
  refine ⟨hin, ?_⟩
  unfold authTok at hr
  split at hr
  · split at hr
    · rename_i r' hv _
      cases hr
      exact (hs.bound r (verify_some hv).1).1 op hin
    · cases hr
  · cases hr

/-- **login_session_unchecked.** A person's own login session that authenticates is allowed every op by scope, whatever
its row's scopes and the deploy: its Principal carries no scope list and no `CheckScopes`. -/
theorem login_session_unchecked {g : OCfg} {s : OSt} {t : Time} {tok : Token} {au : Aud} {r : Row} (op : Scope)
    (hr : authTok g s t tok au = some r) (hp : personal s r = true) : allowOp g s t tok au op = true := by
  simp [allowOp, hr, ScopeCheck.passes, ScopeCheck.checked, princ, hp]

/-! ## Witnesses and controls (H = id, Tokens' demo deploy `c0`) -/

def g0 : OCfg := { c := c0, H := id }
def A : Actor := userActor alice
def o0 : OSt := ⟨st0, [], [], fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none, [], []⟩

/-- Alice logs in at 1 (`tA`, `tR`, made at 1), mints a key `tK` at 2 with scope 1, and holds a browser session (1), a
pending step (2), a code (3) and a grant (4), and confirms a factor, all made at 2. -/
def setup : List (Time × OEv) :=
  [(1, .tok (.login alice [1] [7] ['a'] ['b']) .login 1), (2, .tok (.mint tA ⟨[1], [7], none, none, ['k']⟩) .login 2),
   (2, .issue .browser A 1 2), (2, .issue .pending A 2 2), (2, .issue .code A 3 2), (2, .issue .grant A 4 2),
   (2, .confirm A 2)]

def w1 : OSt := orun g0 o0 setup

/-- Witness (L-a, L-b, keys_refused_until_enable not vacuous): before the disable every credential is live; at the
disable at 10 none is; after the enable at 11 the access token, browser session, pending step and code stay dead, a
refresh of the old refresh token writes nothing, the key, the grant and the factor are back; a new login at 12 (the
password kept) authenticates. -/
theorem offboard_witness :
    let w2 := orun g0 w1 [(10, .disable A)]
    let w3 := orun g0 w2 [(11, .enable A)]
    let w4 := orun g0 w3 [(12, .tok (.login alice [1] [7] ['c'] ['d']) .login 12)]
    (authTok g0 w1 3 tA 7).isSome = true ∧ (authTok g0 w1 3 tK 7).isSome = true ∧
      authAux g0 w1 1 = true ∧ authAux g0 w1 2 = true ∧ authAux g0 w1 3 = true ∧ authAux g0 w1 4 = true ∧
      facLive w1 A = true ∧
    authTok g0 w2 10 tA 7 = none ∧ authTok g0 w2 10 tK 7 = none ∧
      authAux g0 w2 1 = false ∧ authAux g0 w2 2 = false ∧ authAux g0 w2 3 = false ∧ authAux g0 w2 4 = false ∧
    authTok g0 w3 11 tA 7 = none ∧ authAux g0 w3 1 = false ∧ authAux g0 w3 2 = false ∧ authAux g0 w3 3 = false ∧
      (orun g0 w3 [(11, .tok (.refresh tR ['e'] ['f']) .login 11)]).tk = w3.tk ∧
      (authTok g0 w3 11 tK 7).isSome = true ∧ authAux g0 w3 4 = true ∧ facLive w3 A = true ∧
    (authTok g0 w4 12 tA2 7).isSome = true := by decide

/-- Witness (keys_refused_until_enable with collections, L-d's key half): a disable at 10, its collection at 10, the
enable at 11 and a late collection at 12: the key and the grant are live, the access token dead; a factor reset at 13
ends the key and the grant for good. -/
theorem keys_witness :
    let w3 := orun g0 w1 [(10, .disable A), (10, .gc A), (11, .enable A), (12, .gc A)]
    let w4 := orun g0 w3 [(13, .factorReset A)]
    (authTok g0 w3 12 tK 7).isSome = true ∧ authAux g0 w3 4 = true ∧ authTok g0 w3 12 tA 7 = none ∧
      authTok g0 w4 13 tK 7 = none ∧ authAux g0 w4 4 = false ∧ facLive w4 A = false := by decide

/-- Witness (end_sessions_ends_sessions): `end_sessions` at 10 ends the access token, the browser session, the pending
step and the code; the key and the grant live, before and after the collection; a mint from the old access token at
11 writes nothing (a dead session mints no key). -/
theorem end_sessions_witness :
    let w2 := orun g0 w1 [(10, .endSessions A)]
    let w3 := orun g0 w2 [(10, .gc A)]
    authTok g0 w2 10 tA 7 = none ∧ authAux g0 w2 1 = false ∧ authAux g0 w2 2 = false ∧ authAux g0 w2 3 = false ∧
      (authTok g0 w2 10 tK 7).isSome = true ∧ authAux g0 w2 4 = true ∧ w2.dis = w1.dis ∧
      (authTok g0 w3 10 tK 7).isSome = true ∧ authAux g0 w3 4 = true ∧
      (ostep g0 w2 11 (.tok (.mint tA ⟨[1], [7], none, none, ['m']⟩) .login 11)).tk = w2.tk := by decide

/-- Witness (factor_after_reset_lives not vacuous): a reset at 10, a factor confirmed at 11 (above the mark 10), a
collection at 12: the new factor lives; the old one did not after the reset. -/
theorem factor_witness :
    let w2 := orun g0 w1 [(10, .factorReset A)]
    let w3 := orun g0 w2 [(11, .confirm A 11), (12, .gc A)]
    facLive w2 A = false ∧ w2.fra A = 10 ∧ facLive w3 A = true := by decide

/-- Witness (L-c's disable-first half is not vacuous for a mint): after the disable the mint's user is `A` (the
presented token's row), and the mint writes nothing. -/
theorem racing_mint_witness :
    let w2 := orun g0 w1 [(10, .disable A)]
    issuer g0 w2.tk 11 (.mint tA ⟨[1], [7], none, none, ['m']⟩) = some A ∧
      (ostep g0 w2 11 (.tok (.mint tA ⟨[1], [7], none, none, ['m']⟩) .login 11)).tk = w2.tk := by decide

/-- The key a mint from `tA` with token tail `m` makes. -/
def tM : Token := pre .key ++ ['m']

/-- Control (dead_presented_issues_nothing, dead_session_mints_nothing: `presented_unchecked_breaks`): a mint that does
not check the presented row against its cut, from the access token `end_sessions` at 10 ended, makes a key that lives
(`end_sessions` keeps keys); the design writes nothing and the key never exists. -/
theorem presented_unchecked_breaks :
    let gp : OCfg := { g0 with checkPresented := false }
    let es := [(10, OEv.endSessions A), (11, .tok (.mint tA ⟨[1], [7], none, none, ['m']⟩) .login 11)]
    (authTok gp (orun gp w1 es) 11 tM 7).isSome = true ∧ authTok g0 (orun g0 w1 es) 11 tM 7 = none := by decide

/-- Witness (the widen; `Accounts`' `NoWiden` is load-bearing): where the cut does not delete (`cutDeletes := false`,
the design before RT99), a grant at or below its cut is kept, and a consent at 11 over its id widens the same row, which
lives again. In z0's design the factor reset at 10 deleted it: a consent over its id writes nothing, a new consent (id
5) at 11 lives, a widen of it at 12 keeps it live, and a widen of it stamped 9 (a replica whose clock is behind the
cut) is refused. -/
theorem grant_widen_witness :
    let gk : OCfg := { g0 with cutDeletes := false }
    let k2 := orun gk w1 [(10, .factorReset A)]
    let w2 := orun g0 w1 [(10, .factorReset A)]
    let w3 := orun g0 w2 [(11, .issue .grant A 5 11)]
    authAux gk k2 4 = false ∧ authAux gk (orun gk k2 [(11, .issue .grant A 4 11)]) 4 = true ∧
      authAux g0 w2 4 = false ∧ (orun g0 w2 [(11, .issue .grant A 4 11)]).aux = w2.aux ∧
      authAux g0 w3 5 = true ∧ authAux g0 (orun g0 w3 [(12, .issue .grant A 5 12)]) 5 = true ∧
      (orun g0 w3 [(12, .issue .grant A 5 9)]).aux = w3.aux := by decide

/-- Control (L-b, `verifier_ignores_mark_breaks`): a verifier that does not read the mark lets the enable at 11 revive
the access token and the browser session of before the disable at 10; the design refuses them. -/
theorem verifier_ignores_mark_breaks :
    let gm : OCfg := { g0 with readMark := false }
    let es := [(10, OEv.disable A), (11, .enable A)]
    (authTok gm (orun gm w1 es) 11 tA 7).isSome = true ∧ authAux gm (orun gm w1 es) 1 = true ∧
      authTok g0 (orun g0 w1 es) 11 tA 7 = none ∧ authAux g0 (orun g0 w1 es) 1 = false := by decide

/-- Control (L-a, L-b, L-c, L-d, end_sessions: `mark_without_floor_breaks`): a login committed at 1 by a replica whose
clock reads 20, then `end_sessions` (or a disable and an enable) at 10: a mark set to the admin's instant 10 leaves the
token above it, live; the floor raises the mark to 21 and refuses it. The same for a factor confirmed at 20 and a
reset at 10. -/
theorem mark_without_floor_breaks :
    let gn : OCfg := { g0 with floor := false }
    let pre := [(1, OEv.tok (.login alice [1] [7] ['a'] ['b']) .login 20), (1, .confirm A 20)]
    let es := pre ++ [(10, OEv.endSessions A)]
    let ed := pre ++ [(10, OEv.disable A), (11, .enable A)]
    let ef := pre ++ [(10, OEv.factorReset A)]
    (authTok gn (orun gn o0 es) 11 tA 7).isSome = true ∧ authTok g0 (orun g0 o0 es) 11 tA 7 = none ∧
      (authTok gn (orun gn o0 ed) 11 tA 7).isSome = true ∧ authTok g0 (orun g0 o0 ed) 11 tA 7 = none ∧
      facLive (orun gn o0 ef) A = true ∧ facLive (orun g0 o0 ef) A = false ∧ (orun g0 o0 es).sva A = 21 := by decide

/-- Control (L-c, `issue_without_user_read_breaks`): a login that does not read the user's row commits after the
disable, and its token lives after the enable; the design refuses the login and writes nothing. -/
theorem issue_without_user_read_breaks :
    let gr : OCfg := { g0 with readUser := false }
    let es := [(10, OEv.disable A), (11, .tok (.login alice [1] [7] ['a'] ['b']) .login 11), (12, .enable A)]
    (authTok gr (orun gr o0 es) 12 tA 7).isSome = true ∧ authTok g0 (orun g0 o0 es) 12 tA 7 = none ∧
      (orun g0 o0 (es.take 2)).tk = (orun g0 o0 (es.take 1)).tk := by decide

/-- Control (L-d, `mfa_delete_keeps_keys`): the person's own `DELETE /mfa` removes the factor and keeps the key, the
session and the grant (not a credential change); the admin's factor reset ends them, the pending step and the code
(the key and the grant deleted in the reset's own transaction, RT99 a). -/
theorem mfa_delete_keeps_keys :
    let wd := orun g0 w1 [(10, .mfaDelete A)]
    let wr := orun g0 w1 [(10, .factorReset A)]
    facLive wd A = false ∧ (authTok g0 wd 11 tK 7).isSome = true ∧ (authTok g0 wd 11 tA 7).isSome = true ∧
      authAux g0 wd 4 = true ∧
      facLive wr A = false ∧ authTok g0 wr 11 tK 7 = none ∧ authTok g0 wr 11 tA 7 = none ∧ authAux g0 wr 2 = false ∧
      authAux g0 wr 3 = false ∧ authAux g0 wr 4 = false ∧
      (wr.aux.find? (fun x => decide (x.id = 4))).map (·.dead) = some true := by decide

/-- Control (keys_refused_until_enable, factor_after_reset_lives, end_sessions_ends_sessions, gc_changes_no_answer:
`gc_by_user_breaks`): a collection that deletes every row of the user, not only those under a cut, kills the key and
the grant a disable and an enable should give back, the factor confirmed after a reset (the collection delivered
late), and the key `end_sessions` keeps; the design keeps all three. -/
theorem gc_by_user_breaks :
    let gu : OCfg := { g0 with gcByUser := true }
    let ek := [(10, OEv.disable A), (10, .gc A), (11, .enable A)]
    let ef := [(10, OEv.factorReset A), (11, .confirm A 11), (12, .gc A)]
    let ee := [(10, OEv.endSessions A), (10, .gc A)]
    authTok gu (orun gu w1 ek) 11 tK 7 = none ∧ authAux gu (orun gu w1 ek) 4 = false ∧
      (authTok g0 (orun g0 w1 ek) 11 tK 7).isSome = true ∧ authAux g0 (orun g0 w1 ek) 4 = true ∧
      facLive (orun gu w1 ef) A = false ∧ facLive (orun g0 w1 ef) A = true ∧
      authTok gu (orun gu w1 ee) 11 tK 7 = none ∧ (authTok gu (orun gu w1 [(10, OEv.endSessions A)]) 11 tK 7).isSome ∧
      (authTok g0 (orun g0 w1 ee) 11 tK 7).isSome = true := by decide

/-- Witness (scopes): the key (scope 1) is allowed op 1 and refused op 2, which its actor's login may carry; an OAuth
client's access token `tA2` (scope 1, family opened by a client at 3) is refused op 2; the person's login session token
`tA` (scope 1) is allowed op 2 (not checked: the owner's decision). Without identity's default the key is still
refused op 2: its name 1 is derived (the automatic check). Control: with no default and every name foreign, the key is
allowed op 2. -/
theorem scope_witness :
    let wc := orun g0 w1 [(3, .tok (.login alice [1] [7] ['c'] ['d']) .client 3)]
    allowOp g0 wc 3 tK 7 1 = true ∧ allowOp g0 wc 3 tK 7 2 = false ∧ 2 ∈ c0.grant A ∧
      allowOp g0 wc 3 tA2 7 1 = true ∧ allowOp g0 wc 3 tA2 7 2 = false ∧ allowOp g0 wc 3 tA 7 2 = true ∧
      allowOp { g0 with scopeCheck := false } wc 3 tK 7 2 = false ∧
      allowOp { g0 with scopeCheck := false } wc 3 tA2 7 2 = false ∧
      allowOp { g0 with scopeCheck := false, derived := fun _ => false } wc 3 tK 7 2 = true := by decide

/-- `CutInv` from the empty store: z0's design keeps it over every run (`cut_inv`). -/
theorem cut_inv_empty {g : OCfg} (hd : g.cutDeletes = true) (hr : g.refuseAtCut = true)
    (hk : g.refuseMintAtCut = true) (hp : g.cutPartial = false) (es : List (Time × OEv)) : CutInv (orun g o0 es) :=
  (cut_inv hd hr hk hp o0 es (inv_st0 g.c g.H) ⟨by simp [o0], by simp [o0]⟩ ⟨by simp [o0], by simp [o0, st0]⟩).1

/-- Witness (`cut_inv`, `cut_ends_all`, `prune_idle` not vacuous): before the factor reset at 10 Alice's key and grant
live and `CutInv` holds; at its commit the key is revoked and the grant deleted, and `CutInv` holds; the prune at 11
finds nothing; a new consent (id 5) at 11 lives, and a password reset at 12 deletes it in its own transaction. -/
theorem cut_witness :
    let w2 := orun g0 w1 [(10, .factorReset A)]
    let w3 := orun g0 w2 [(11, .issue .grant A 5 11), (12, .credReset A)]
    CutInv w1 ∧ (authTok g0 w1 3 tK 7).isSome = true ∧ authAux g0 w1 4 = true ∧
      CutInv w2 ∧ (lookup w2.tk tK).map (·.revoked.isSome) = some true ∧
      (w2.aux.find? (fun x => decide (x.id = 4))).map (·.dead) = some true ∧
      (orun g0 w2 [(11, .prune A)]).tk = w2.tk ∧ (orun g0 w2 [(11, .prune A)]).aux = w2.aux ∧
      authAux g0 (orun g0 w2 [(11, .issue .grant A 5 11)]) 5 = true ∧
      CutInv w3 ∧ (w3.aux.find? (fun x => decide (x.id = 5))).map (·.dead) = some true := by
  unfold CutInv; decide

/-- Control (`cut_inv`: `cut_without_delete_breaks`): a cut that does not delete in its own transaction (the design
before RT99: `endLeftKeys` after the commit, the prune within the hour) leaves Alice's grant 4 and key live after the
factor reset at 10, made at or below the cut: `GET /oauth_grants` and `GET /api_keys` list them; `CutInv` fails. -/
theorem cut_without_delete_breaks :
    let gc : OCfg := { g0 with cutDeletes := false }
    let k2 := orun gc w1 [(10, .factorReset A)]
    (k2.aux.find? (fun x => decide (x.id = 4))).map (fun x => (x.dead, decide (x.made ≤ cutK k2 A))) =
        some (false, true) ∧
      (lookup k2.tk tK).map (·.revoked) = some none ∧ ¬ CutInv k2 := by
  unfold CutInv; decide

/-- Control (`cut_inv`: `create_at_cut_breaks`): after the factor reset at 10, a consent committed at 11 whose `z0.At`
is 9 (a replica whose clock is behind the cut) makes grant 5 at or below the cut, live; so does a widen stamped 9 of
grant 5 made at 11. `CutInv` fails; z0 refuses both and keeps it. -/
theorem create_at_cut_breaks :
    let gr : OCfg := { g0 with refuseAtCut := false }
    let ec := [(10, OEv.factorReset A), (11, .issue .grant A 5 9)]
    let ew := [(10, OEv.factorReset A), (11, .issue .grant A 5 11), (12, .issue .grant A 5 9)]
    ¬ CutInv (orun gr w1 ec) ∧ ¬ CutInv (orun gr w1 ew) ∧ CutInv (orun g0 w1 ec) ∧ CutInv (orun g0 w1 ew) ∧
      (orun g0 w1 ec).aux = (orun g0 w1 (ec.take 1)).aux := by
  unfold CutInv; decide

/-- Control (`cut_inv`: `mint_at_cut_breaks`): after the factor reset at 10 and a login at 11, a key minted at 12 whose
`z0.At` is 9 is made at or below the cut, live; z0 refuses the mint and writes nothing. -/
theorem mint_at_cut_breaks :
    let gm : OCfg := { g0 with refuseMintAtCut := false }
    let es := [(10, OEv.factorReset A), (11, .tok (.login alice [1] [7] ['c'] ['d']) .login 11),
      (12, .tok (.mint tA2 ⟨[1], [7], none, none, ['n']⟩) .login 9)]
    ¬ CutInv (orun gm w1 es) ∧ CutInv (orun g0 w1 es) ∧ (orun g0 w1 es).tk = (orun g0 w1 (es.take 2)).tk := by
  unfold CutInv; decide

/-- Control (`cut_ends_all`: `cut_without_floor_keeps`): without the floor, a grant consented at 1 by a replica whose
clock reads 20 is above the factor reset's cut at 10 and survives its delete: "all of the user's rows" and "the rows
at or below the cut" differ, and the Go could not filter by the user alone; with the floor the cut is 21 and the
grant is deleted. -/
theorem cut_without_floor_keeps :
    let gn : OCfg := { g0 with floor := false }
    let es := [(1, OEv.issue .grant A 4 20), (10, .factorReset A)]
    ((orun gn o0 es).aux.find? (fun x => decide (x.id = 4))).map (·.dead) = some false ∧
      ((orun g0 o0 es).aux.find? (fun x => decide (x.id = 4))).map (·.dead) = some true := by
  decide

/-- Witness (`cut_all_or_nothing`, the lead's ruling on H-1): a row of the app refuses identity's delete of Alice's
grant 4. The factor reset at 10 is refused whole: the store is as before it (the factor live, the grant and the key
live, no mark), and `CutInv` holds. The same when the app's rows hide grant 4 from identity's handler (D-M1). -/
theorem refused_cut_witness :
    let gR : OCfg := { g0 with auxDel := fun x => x.id != 4 }
    let wR := orun gR w1 [(10, .factorReset A)]
    let gH : OCfg := { g0 with auxSee := fun x => x.id != 4 }
    let wH := orun gH w1 [(10, .factorReset A)]
    wR.aux = w1.aux ∧ wR.tk = w1.tk ∧ wR.fra A = w1.fra A ∧ facLive wR A = true ∧ CutInv wR ∧
      wH.aux = w1.aux ∧ wH.tk = w1.tk ∧ wH.fra A = w1.fra A ∧ facLive wH A = true := by
  unfold CutInv; decide

/-- Control (`cut_inv`, `factor_reset_is_credential_change`: `partial_cut_breaks`): the same refusal under a cut that
commits partially. The mark is written and the factor is dead, the key is deleted, but grant 4 stays live at or below
the cut: `GET /oauth_grants` lists it and `CutInv` fails. -/
theorem partial_cut_breaks :
    let gP : OCfg := { g0 with auxDel := fun x => x.id != 4, cutPartial := true }
    let wP := orun gP w1 [(10, .factorReset A)]
    facLive wP A = false ∧ (lookup wP.tk tK).map (·.revoked.isSome) = some true ∧
      (wP.aux.find? (fun x => decide (x.id = 4))).map (fun x => (x.dead, decide (x.made ≤ cutK wP A))) =
        some (false, true) ∧ ¬ CutInv wP := by
  unfold CutInv; decide

/-- Bob, a second user. -/
def B : Actor := userActor bob

/-- Bob logs in at 3, mints a key (tail `z`) and holds a grant (id 7). -/
def wB : OSt := orun g0 w1 [(3, .tok (.login bob [1] [7] ['x'] ['y']) .login 3),
  (3, .tok (.mint (pre .access ++ ['x']) ⟨[1], [7], none, none, ['z']⟩) .login 3), (3, .issue .grant B 7 3)]

/-- Witness (review L-1: the cut is the user's alone): Alice's factor reset at 10 deletes her key and grant and leaves
Bob's key and grant live; `CutInv` holds before and after. -/
theorem cut_other_user_witness :
    let w2 := orun g0 wB [(10, .factorReset A)]
    CutInv wB ∧ CutInv w2 ∧ (authTok g0 w2 10 (pre .key ++ ['z']) 7).isSome = true ∧ authAux g0 w2 7 = true ∧
      authTok g0 w2 10 tK 7 = none ∧ authAux g0 w2 4 = false := by
  unfold CutInv; decide

end Z0laws.Offboard

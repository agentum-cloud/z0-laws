import Mathlib.Tactic
import Z0laws.Offboard

/-!
# IdentityPredicates: identity's predicates, one SQL function each

Code read: `contrib/identity` (session.go, browser.go, connected.go, users.go, users_events.go, owner.go, account.go,
authorize.go, mfa.go, mfa_login.go, tokens.go and the migrations `identity_user_marks`, `identity_sessions`).

> The predicates: one SQL function each for "can act", "holds a credential", "the session is live" (with the idle
> limit) and "the login is fresh", and one spelling of the cut. The revoke ends the family's record in its own
> transaction. `endCredentialsOf` moves to SQL, and `markVerified` clears a confirmed factor and its codes.

> One copy of "factor on", on `user`.

> The revoke ends the family's session record in its own transaction, with no read predicate added to list.

> No code survives a verified-address change that would let an old factor in; no live record of an
> ended family; a racing use loses with one 40001.

Model. Not a parallel of Offboard: its marks, floor and cut laws stay Offboard's, bridged here (`cut_is_offboard`,
`factorOn_is_facLive`). Three parts.
1. A row of `users` (`U`) with PostgreSQL's NULLs (`Option`), and the SQL spellings of the cut as SQL evaluates them:
   `greatest` ignores a NULL, `coalesce(.., '-infinity')` is `⊥` (`WithBot ℕ`), a WHERE drops a NULL (`keeps`). The one
   function `cut k u` for `k ∈ {S, K, F}` (`S` a login row, `K` a key, grant or link, `F` the factor); a row stamped
   `x` is live for its cut iff `above k u x` (strictly above). `canAct`, `live` ("the session is live", every kind,
   with the idle term of a browser row read against the setting `idle` of the reading transaction), `fresh` ("the
   login is fresh") are one definition each; each old site is a definition named after it (`browserOld`
   browser.go:46, `browserLiveOld` browser.go:138, `freshBrowserOld` connected.go:36, `reauthOld` account.go:78 and
   authorize.go:410; authorize.go:511 and `unfit` are `fresh` itself).
2. A trace (`St`, `act`, `run`): users, token rows (`Tk`: family, user, `created_at` on the request's clock,
   `revoked`, `expires_at` and `used_at` on the database's) and the records of `session` (`Rec`: id = family, ended,
   `expires_at`). An event is one committed SERIALIZABLE transaction at the database instant `t` (`τ`: the request's
   `z0.At`); `run` is their serial order. A login (one row, its family and record), a refresh (a row of the presented
   live row's family; both insert a row only under an id no row has, `idFree`: `token.id` is the primary key and a
   used id aborts the transaction, so the ids stay a key, `Inv.i5`), a use of a browser session (`used_at` written only if the session is live in the use's own
   transaction; `touchCheck := false` is today's separate touch), a revoke of a family (every revoke path), a mark
   (`end_sessions`, a factor reset, a disable: raised to the floor of `identity.mark_floor`, the trigger
   `users_cut_tokens` revoking the rows at or below it; the model raises `sessions_valid_after` for a factor reset too,
   where the code raises `factors_reset_at`: the same `cut S`, and no trace law reads `cut K` or `cut F`), an enable, a
   user's delete (the cascade and `session_deleted`), the hourly prune under the setting it reads (a record whose
   family has no live row deleted, its family revoked). After each transaction
   the design `Cfg` keeps the records: `settle` (a record whose family has no unrevoked row is ended, its
   `expires_at` the largest of the rest otherwise), or today's triggers (`endRec := false`: `session_extend` raises,
   `session_mirror` lowers to the revoke's `now()`), or a later transaction (`sameTx := false`). A browser row's
   `expires_at` is its absolute limit; `fold := true` is the control's stored-idle form (`least(now() + idle,
   auth_time + absolute)` written at each use with that write's setting). `atCut`: an issue stamped at or below `cut S`
   is refused. `listed now idle r` is the ACCOUNT PAGE's filter (connected.go:211, `ownsLiveSession`): `deleted_at IS
   NULL AND expires_at > now`, and for a browser record `last_used_at > now - idle` (the record keeps its row's last
   use). The resource's own list is `deleted_at IS NULL` alone (`r.del = false`; no read predicate on it).
3. A snapshot of one user's credentials (`Db`: password, tokens, keys, links, today's `identity.mfa` copy, recovery
   codes, open codes): `factorOn` (F11's one copy, `mfa_confirmed_at` above `cut F`), `holds` ("holds a
   credential"), today's `ownerQuery` (`ownerOld`), the proof of an address today (`proofOld`) and in P2
   (`proofNew`), and the factor's writes (`fstep`: a confirm refused at or below `cut F`, a reset, a removal, a proof).

Laws.
- `cut_spellings`: every spelling `x > coalesce(greatest(..), '-infinity')` is `above`, and the prune's, the trigger's
  and the collection's `x <= coalesce(..)` its exact complement: a row is live for every verifier or picked by every
  prune. `cut_is_offboard`: `cut S`, `cut K`, `cut F` are `Offboard.cutS`, `cutK`, `fra` (so Offboard's laws hold of the
  one function). Control `no_coalesce_kills`.
- `key_needs_canAct`: a key's test keeps `canAct` beside its cut (a disable is not in `cut K`).
- `browser_sites_agree`: on a browser row today's `browser()` is `live`. `browserLive_drops_idle`: `browserLive` (no
  idle term) calls live a session `browser()` and `live` refuse. `reauth_boundary`: `tokenOf` and the enrolment's `stale` are `fresh` but
  at `now = auth_time + w`. `freshBrowser_reads_less`: off that instant `freshBrowser` never refuses a fresh login, and it
  accepts an expired session's and a deleted user's.
- `listed_iff_live` (the account page's filter): in every reachable state, at every instant and idle
  setting, a record passes the page's filter iff its family has a live row; `live_family_listed`: every live row's
  family passes it. `prune_leaves_live` (the resource's list): a family ended by a write is off it at the
  write's commit (`revoke_ends_family`, `i4`); one that timed out or expired with no write stays on it, never live,
  until the hourly prune, after which every record on it has a live row. Witness `records_witness`; controls
  `mirror_lists_dead` (today's triggers: listed at a request's `z0.At` behind the revoke's `now()`),
  `later_tx_lists_dead` (the end as a later transaction), `login_at_cut_breaks` (no refusal at the cut: a family born
  dead, listed).
- `revoke_ends_family` (the race): from ANY state, a revoke of a family that has a row ends every row and every record
  of it at its commit, and after any later events none is live or listed: a refresh committed before it made a row of
  the family, which it ends; one after it presents a revoked row and writes nothing.
- The idle limit, read at the check: it is a term of `live` and `listed`, so the laws above
  hold for every setting. Witness `idle_witness` (a lowered setting ends an unused session and its listing at once, a
  use moves the end); control `stored_idle_breaks` (the stored form keeps the session live after the setting is
  lowered). `idle_raise_revives` (the current setting decides both ways): raising the
  setting makes a timed-out session live and on the page again until the hourly prune ends it. Control
  `touch_unchecked_revives`: a use whose write does not test liveness revives a timed-out session.
- `touch_rc_check_sound`: the touch at READ COMMITTED reads its token row at the latest version
  and `users` at an older snapshot; whatever committed in between, a row that passes that check passes the
  serializable one, because every event that takes a row's liveness through `users` ends the row in its own
  transaction (`later_act`, over every event; `later_run`). Witness `touch_rc_witness`; control
  `disable_without_end_breaks_rc_touch` (a disable that ends no row: the stale check passes, the fresh one refuses).
- `owner_old_covers`: today's `ownerQuery` counts everything `holds` counts (never laxer). `owner_old_stricter`: it
  also counts a dead credential (an expired key).
- `proofNew_clears_holds`: the clears of the proof cover every class of `holds`, and no recovery code, factor
  row or open code of the user is left: TRUE BY CONSTRUCTION of `proofNew`, a coverage check (a class added to `holds`
  and not cleared breaks it); the content is the control `proof_keeps_factor` (today's proof leaves a pre-hijacker's
  factor on, its second step asked, its code accepted). A confirm racing the proof is not an event (Go-must 8's race
  test).
- `factor_column_exact` (F11): with the one copy and the confirm refused at or below `cut F`, `mfa_confirmed_at IS NOT
  NULL` is `factorOn` in every reachable state, so a row of `session`, which reads the column raw, reads "factor on".
  Control `lagging_confirm_splits`; bridge `factorOn_is_facLive` (Offboard's `facLive`).

The factor set (section at the end): `factor_on_set`, `remove_one_of_two`, `reset_ends_factors`,
`cut_covers_passkey`, `holds_covers_passkey`, `proof_clears_set`; controls `clear_on_remove_breaks`,
`floor_without_passkeys`, `passkey_under_cutF_survives`. Go-musts: `Passkey` PK-1, PK-2, PK-14.

Findings (state where today's code differs from the one function).
- M (new): `lagging_confirm_splits`. A pending factor row created AFTER a factor reset
  (`created_at > factors_reset_at`) and then confirmed with a stamp at or below the reset (the confirming replica's
  `z0.At` behind the enrolling one's, or a clock stepped back) commits: `users.mfa_confirmed_at` says on,
  `identity.mfa` says off (`confirmed_at > cutF` fails), so the person is told the factor is on and logs in with the
  password alone. The confirm's UPDATE checks the row's `created_at`, not its own stamp (mfa.go:228); a row made
  before the reset is refused already (`mark_floor` puts the reset above it). `Offboard.factor_after_reset_lives`
  assumes the stamp above the mark.
- M (known): `proof_keeps_factor`.
- L (new): `login_at_cut_breaks`. `insAccess`, `insRefresh` and the browser insert check `canActSQL` but not their
  `created_at` against `cutS`: a login stamped by a replica behind a mark commits a dead family with a live record.
- L: `mirror_lists_dead` (the list compares the database's `expires_at` with a request's `z0.At`); an idle browser
  session is listed (the record has no idle term today; `browserLive_drops_idle` is the row's read).
- L: `browserLive_drops_idle` (a real path: issueCode re-reads `browserLive` after /authorize, so a person who sits on
  the consent page past the idle limit gets a code), `freshBrowser_reads_less` (accountEndSession: the user's delete or
  the absolute expiry landing between `browser()` and the transaction), `reauth_boundary` (one microsecond),
  `owner_old_stricter`, `touch_unchecked_revives` (browser.go:64).

The rule: an administrator who lowers `browser_idle` expects it to apply at once, also to a session
not used since: the idle term reads the setting in the checking transaction (`stored_idle_breaks` is the refused form).
A refresh row's limits are read at its rotation in the same form (`RefreshLimits`), its `expires_at` their upper bound. The comparison is strict,
`now < used + idle`, as today's `coalesce(used_at, created_at) > now() - idle`. The current setting
decides both ways, a raise applies to sessions the hourly prune has not yet removed (`idle_raise_revives`).

What it does NOT say. The 40001 itself: the model is the serial order, one transaction after the other; that a rotate
and a revoke of one family conflict (both write the presented row) is PostgreSQL's, a Go test (Go-must 7). Families
hung on a grant (a client's: no record) and the kinds pending and code: `live` is read for them by Go-must 3, the trace
has login and browser families only. A partial revoke of a recorded family is not an event: `settle` covers it (the
largest unrevoked `expires_at`), and Go-must 6 asks it. The touch writes at most once a minute (`browser()`): the idle
limit runs from the last WRITTEN use. `holds` is a snapshot: who issued what after the proof is Offboard's and
Session's. On a reachable state `canAct` in `live` is implied by the invariant (`Inv.i1`: an unrevoked row's user can
act, since a disable and a delete revoke), so no trace law needs that term: it is defence in depth,
and Go-must 2 keeps it in every read. Keys: active or pending alike, their `status` not modelled. Enrolment's pending factor is a row of
`identity.mfa` cleared by the proof (`facs`), not otherwise modelled. "Is verified" (handler.go:248, otp.go:91)
is out of scope.

The world the Go must make true (each a PostgreSQL test).
1. ONE SQL function `cut(kind, user)` = `coalesce(greatest(..), '-infinity')` (`S`: `sessions_valid_after`,
   `factors_reset_at`; `K`: `credentials_changed_at`, `factors_reset_at`; `F`: `factors_reset_at`), read by every
   verifier as `created_at > cut` and by every prune, trigger and collection as `<= cut`; no other spelling (owner.go:56,
   login_identity.go:67, tokens.go:68, link.go:78/82, users_cut_tokens). Test: a user with no mark, every row live;
   a row stamped exactly at the mark is refused by every verifier and picked by every prune.
2. ONE function `can_act(user)` (`disabled_at IS NULL AND deleted_at IS NULL`) in every issuing INSERT, verifier join,
   the key's trigger, cc.go:43 and the Go checks; a key's and a grant's read keep it beside `cut(K)`. Test: a disabled
   user's key is refused, and works after an enable.
3. ONE function `session_live(token, idle)` = `revoked_at IS NULL AND expires_at > now() AND (kind <> 'browser' OR
   coalesce(used_at, created_at) > now() - idle) AND can_act AND created_at > cut(S)`, `idle` the `browser_idle`
   setting read in the same transaction, never a value stored at a write; a browser row's `expires_at` stays its
   absolute limit. The current setting decides both ways: lowering it ends an unused session at once, raising it
   applies to sessions the hourly prune has not yet removed (`idle_raise_revives`). Read by `selAccess`, `tokenOf`,
   `rotateSQL`, `browser()`, `browserLive`, `freshBrowser`, the pending and enrolment reads and `revokeOthers`' count.
   The use's write (browser.go:64) carries `session_live` in its WHERE, in the transaction that writes `used_at` and
   the record's `last_used_at` (`touch_unchecked_revives`). That write runs at READ COMMITTED, one
   statement in a transaction begun explicitly so (`touch_rc_check_sound`), and every write that takes a session's
   liveness through `users` (`end_sessions`, a disable, a factor reset, a password reset, the user's delete) ends the
   user's token rows in its own transaction (`users_cut_tokens`, the cascade), never `disabled_at` alone
   (`disable_without_end_breaks_rc_touch`). Test: a touch blocked on its token row by an uncommitted `end_sessions`
   (the trigger's end of the row), the mark then committed: the touch writes nothing and the session is not live. Test: a browser session unused past the idle limit is
   refused by `browser()`, by the consent's re-read and by `freshBrowser`, and is not on the account page; one used
   within it is live everywhere; with no write in between, lowering `browser_idle` below a session's idle time ends it
   and its listing at the next read; a use racing its own timeout (the setting lowered between the read and the write)
   writes nothing.
4. ONE function `login_fresh(token, w)` = `session_live AND now() <= auth_time + w` (OIDC `max_age`), read by
   `tokenOf`, `freshBrowser`, the enrolment's step-up and the consent's `max_age`. Test: at elapsed = `w` exactly fresh
   at every site; a browser session expired (absolute under 10 minutes) or of a deleted user is not fresh.
5. Every issuing INSERT (`insAccess`, `insRefresh`, the browser row, the pending and enrolment rows, a code) refuses a
   `created_at` (`z0.At`) at or below `cut(S)` of its user, read in its transaction. Test: `end_sessions`, then a login
   with `z0.At` set below the mark: no row, no record; a login and a mark racing: one 40001, and the retry is refused or
   cut.
6. Every transaction that revokes rows of a login or browser family (`/revoke`, a logout, `revokeFamily` at a reuse,
   a refused refresh or a dead grant, `revokeOthers`, `revokeTokensOf`, the mark's trigger, the user's delete, a new
   browser session's end of the old one) ends, in that transaction, the record of each family it left with no unrevoked
   row (`deleted_at`), and every write of a family's rows keeps the record's `expires_at` the largest of its unrevoked
   rows and a browser record's `last_used_at` its row's `used_at` (the use writes both). The shape `listed_iff_live`
   rests on (`Shape`): a browser family has one row (the partial unique index `UNIQUE (family) WHERE kind =
   'browser'`), no non-browser row is ever inserted into a browser family, the record's `kind` matches its family's
   rows, and a login's family id is new (`newUUID`). The lists:
   - the account page (connected.go:211) and `ownsLiveSession` (connected.go:318) read ONE SQL filter, `deleted_at IS
     NULL AND expires_at > now()` and, for a browser record, `last_used_at > now() - idle` with the setting read then
     (with `z0.At` the law holds up to the replica's clock lag at expiry, never at a revoke);
   - the resource's own list and get read `deleted_at IS NULL` alone: a family that timed out or expired with
     no write stays there, refused by every verifier, until the hourly prune;
   - the hourly prune deletes (through the engine, so `session_deleted` revokes the family) every record not ended
     whose family has no `session_live` row under the setting it reads, not only `expires_at <= now()`
     (`prune_leaves_live`).
   Tests: after each revoke path the record is off both lists at once; a used browser session's record follows its
   row; a second insert into a browser family is refused; a session timed out by idle is on the resource list, refused
   by every verifier, and gone after one prune.
7. A refresh and a revoke of one family racing: one 40001, retried; after both, no row of the family verifies and its
   record is ended, in both orders.
8. The proof of an address (`markVerified`, `signup` false, whatever credentials the user holds; `endCredentialsOf`
   as ONE SQL function) deletes the password, stamps `credentials_changed_at` (the credential cut deletes keys, grants, links),
   revokes every row, deletes the open codes, AND deletes every `identity.mfa` row of the user (pending or confirmed)
   and every recovery code and clears `mfa_confirmed_at`, in one transaction. It clears unconditionally (the earlier
   design's "markVerified reads holds a credential" is dropped: a factor on implies `holds`, so the two agree). An
   equivalent Go: the proof also raises `factors_reset_at` through `mark_floor`, which clears the column and
   puts every factor row, recovery code and pending row at or below `cut(F)`; then `Offboard.factor_reset_is_credential_change`
   covers it and the rows go at the collection. Tests: a pre-hijacker's password, confirmed TOTP, recovery codes, key,
   link and session, and a pre-hijacker with a link and a factor but no password: after the owner's proof
   `holds_credential` is false, the old TOTP and recovery codes are refused, and the owner's new password logs in with no
   second step; a pre-hijacker's confirm racing the proof: one 40001, and the factor is off after both orders.
9. ONE function `holds_credential(user)` = password, or `factor_on`, or a `session_live` row, or a key not deleted,
   unexpired, above `cut(K)`, or a link not deleted above `cut(K)`; read by `resolveOwner`. Test: each class alone holds;
   an expired key or a cut row alone does not.
10. F11: one copy, `users.mfa_confirmed_at`; `identity.mfa.confirmed_at` goes; `factor_on(user)` = `mfa_confirmed_at >
    cut(F)`, read by the second step, the recovery check, mfa.go's on/off reads, the owner check and `markFactor`; a
    confirm whose stamp is at or below `cut(F)` is refused in its transaction; a factor reset clears the column
    (`mark_floor`, kept). `factor_column_exact` starts from a state where the column is exact (`ColOk`): the F11
    migration clears `mfa_confirmed_at` where it is at or below `cut(F)`. Test (`lagging_confirm_splits`'s
    case): a factor reset, an enrolment whose pending row's `created_at` is above the mark, then a confirm with `z0.At`
    at or below the mark: refused (a confirm below the mark of a row made before it proves nothing: `created_at`
    refuses it already); one above is on at every reader and in a `session` row reading the column.
-/

namespace Z0laws.IdentityPredicates


/-! ## The cut: one function, `coalesce(greatest(...), '-infinity')` -/

/-- A row of `public.users`, the columns the predicates read. -/
structure U where
  /-- `disabled_at` -/
  dis : Option ℕ := none
  /-- `deleted_at IS NOT NULL` -/
  del : Bool := false
  /-- `sessions_valid_after` -/
  sva : Option ℕ := none
  /-- `factors_reset_at` -/
  fra : Option ℕ := none
  /-- `credentials_changed_at` -/
  cca : Option ℕ := none
  /-- `mfa_confirmed_at`: F11's one copy of "a second factor is on". -/
  mfaAt : Option ℕ := none
  deriving DecidableEq, Repr

/-- The three cuts: `S` for a login row (a token, a browser session, a pending step, a code), `K` for a key, a grant and
a link, `F` for the factor and its recovery codes. -/
inductive Cut | S | K | F
  deriving DecidableEq, Repr

/-- PostgreSQL's `greatest(a, b)`: a NULL argument is ignored; NULL when both are. -/
def greatest : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

/-- The marks a cut takes the greatest of, as the SQL reads them. -/
def raw : Cut → U → Option ℕ
  | .S, u => greatest u.sva u.fra
  | .K, u => greatest u.cca u.fra
  | .F, u => u.fra

def ob : Option ℕ → WithBot ℕ
  | none => ⊥
  | some a => (a : WithBot ℕ)

/-- THE cut: `coalesce(raw, '-infinity')`, `⊥` when no mark is set. -/
def cut (k : Cut) (u : U) : WithBot ℕ := ob (raw k u)

/-- A row stamped `x` is above its cut (live for the cut): strictly. -/
def above (k : Cut) (u : U) (x : ℕ) : Bool := decide (cut k u < (x : WithBot ℕ))

/-- The verifiers' spelling: `x > coalesce(e, '-infinity')`. -/
def sqlAbove (x : ℕ) : Option ℕ → Bool
  | none => true
  | some c => decide (c < x)

/-- The prune's, the trigger's and the collection's spelling: `x <= coalesce(e, '-infinity')`. -/
def sqlAtOrBelow (x : ℕ) : Option ℕ → Bool
  | none => false
  | some c => decide (x ≤ c)

/-- `x > e` with no `coalesce`: SQL's three values, NULL when `e` is. -/
def gt3 (x : ℕ) (e : Option ℕ) : Option Bool := e.map (fun c => decide (c < x))

/-- A WHERE keeps a row iff its condition is TRUE: NULL drops it. -/
def keeps (b : Option Bool) : Bool := b == some true

theorem above_eq (k : Cut) (u : U) (x : ℕ) : above k u x = sqlAbove x (raw k u) := by
  unfold above cut
  cases raw k u <;> simp [ob, sqlAbove]

/-- Every SQL spelling of the cut is the one function: a verifier's `x > coalesce(greatest(...), '-infinity')` is
`above`, and the prune's, the trigger `users_cut_tokens`'s and the collection's `x <= coalesce(...)` is its exact
complement, so a row stamped `x` is live for every verifier or picked by every prune, never both and never neither. -/
theorem cut_spellings (k : Cut) (u : U) (x : ℕ) :
    sqlAbove x (raw k u) = above k u x ∧ sqlAtOrBelow x (raw k u) = !above k u x := by
  rw [above_eq]
  cases raw k u with
  | none => simp [sqlAbove, sqlAtOrBelow]
  | some c =>
    simp only [sqlAbove, sqlAtOrBelow]
    by_cases h : c < x
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.not_lt.1 h]

/-- Control: the spelling without `coalesce` (`x > greatest(sva, fra)`) is NULL for a user with no mark, and the WHERE
drops every row of theirs: every login of a user never cut would be dead. -/
theorem no_coalesce_kills (x : ℕ) : keeps (gt3 x (raw .S {})) = false ∧ above .S {} x = true := by
  simp [keeps, gt3, raw, greatest, above_eq, sqlAbove]

/-- The one function is Offboard's cut: with each mark read as `0` when NULL (Offboard's `Time` default), a row
stamped after the epoch is above `cut S`, `cut K`, `cut F` iff it is above `Offboard.cutS`, `Offboard.cutK` and
`factors_reset_at`: every law of `Offboard` (the floor, `disable_ends_auth`, `cut_inv`, ...) is a law of this cut. -/
theorem cut_is_offboard (s : Offboard.OSt) (a : Tokens.Actor) (u : U) (hS : s.sva a = u.sva.getD 0)
    (hF : s.fra a = u.fra.getD 0) (hK : s.stamp a = u.cca.getD 0) {x : ℕ} (hx : 0 < x) :
    above .S u x = decide (Offboard.cutS s a < x) ∧ above .K u x = decide (Offboard.cutK s a < x) ∧
      above .F u x = decide (s.fra a < x) := by
  simp only [above_eq, raw, Offboard.cutS, Offboard.cutK, hS, hF, hK]
  cases u.sva <;> cases u.fra <;> cases u.cca <;> simp [greatest, sqlAbove, hx, max_lt_iff]

/-! ## "Can act" and "the session is live" -/

/-- THE "can act": `disabled_at IS NULL AND deleted_at IS NULL` (`canActSQL`). -/
def canAct (u : U) : Bool := u.dis.isNone && !u.del

/-- A key's and a grant's test keeps `canAct` beside its cut: a disable is not in `cutK`, so
a disabled user's key is above its cut. -/
theorem key_needs_canAct : above .K { dis := some 1 } 5 = true ∧ canAct { dis := some 1 } = false := by
  simp [above_eq, raw, greatest, sqlAbove, canAct]

inductive TKind | access | refresh | browser
  deriving DecidableEq, Repr

/-- A row of `identity.token`. -/
structure Tk where
  id : ℕ
  kind : TKind
  user : ℕ
  fam : ℕ
  /-- `created_at`: the issuing request's `z0.At`. -/
  made : ℕ
  revoked : Bool := false
  /-- `expires_at`, on the database clock. -/
  exp : ℕ
  /-- `auth_time` -/
  auth : ℕ
  /-- `coalesce(used_at, created_at)`: a browser row writes `used_at = now()` at its insert and at each use. -/
  used : ℕ
  deriving DecidableEq, Repr

/-- THE "session is live", for every kind: not revoked, not expired (`expires_at`; a browser row's is its absolute
limit), a browser row used within the idle limit `idle` READ AT THE CHECK (the setting's value in the reading
transaction: a lowered setting applies at once), its user can act, made above `cut S`. -/
def live (now idle : ℕ) (u : U) (t : Tk) : Bool :=
  !t.revoked && decide (now < t.exp) && (t.kind != .browser || decide (now < t.used + idle)) && canAct u &&
    above .S u t.made

theorem live_iff {now idle : ℕ} {u : U} {t : Tk} : live now idle u t = true ↔ t.revoked = false ∧ now < t.exp ∧
    (t.kind = .browser → now < t.used + idle) ∧ canAct u = true ∧ above .S u t.made = true := by
  simp only [live, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    or_iff_not_imp_left, not_not]
  tauto

/-- THE "login is fresh": live, and its login at most `w` old (OpenID Connect Core 3.1.2.1: a login older than
`max_age` is re-authenticated, one of exactly `max_age` is not). -/
def fresh (now w idle : ℕ) (u : U) (t : Tk) : Bool := live now idle u t && decide (now ≤ t.auth + w)

/-- Today's `browser()` (browser.go:46): not revoked, not expired, `coalesce(used_at, created_at) > now() - idle`
with the setting read at the check, can act, above `cutS`. -/
def browserOld (now idle : ℕ) (u : U) (t : Tk) : Bool :=
  !t.revoked && decide (now < t.exp) && decide (now < t.used + idle) && canAct u && above .S u t.made

/-- Today's `browserLive` (browser.go:138, the consent's re-read in its transaction): no idle term. It is also the
read of the stored-idle form (the idle limit folded into `expires_at` at the last use, `Cfg.fold`). -/
def browserLiveOld (now : ℕ) (u : U) (t : Tk) : Bool :=
  !t.revoked && decide (now < t.exp) && canAct u && above .S u t.made

/-- Today's `freshBrowser` (connected.go:36): not revoked, `auth_time > now() - w`, above `cutS`; no expiry, no idle,
no "can act". -/
def freshBrowserOld (now w : ℕ) (u : U) (t : Tk) : Bool :=
  !t.revoked && decide (now < t.auth + w) && above .S u t.made

/-- Today's `tokenOf` (account.go:78) and the enrolment's `stale` (authorize.go:410): `auth_time > now() - w`. -/
def reauthOld (now w idle : ℕ) (u : U) (t : Tk) : Bool := live now idle u t && decide (now < t.auth + w)

/-- On a browser row today's `browser()` is the one function. -/
theorem browser_sites_agree {now idle : ℕ} {u : U} {t : Tk} (hk : t.kind = .browser) :
    browserOld now idle u t = live now idle u t := by
  simp [browserOld, live, hk]

/-- Today the two browser reads differ: a session unused for longer than the idle limit and not expired is dead to
`browser()` and to the one function, and live to `browserLive`. -/
theorem browserLive_drops_idle :
    browserLiveOld 50 {} ⟨1, .browser, 1, 7, 10, false, 110, 10, 10⟩ = true ∧
      browserOld 50 5 {} ⟨1, .browser, 1, 7, 10, false, 110, 10, 10⟩ = false ∧
      live 50 5 {} ⟨1, .browser, 1, 7, 10, false, 110, 10, 10⟩ = false := by
  simp [browserLiveOld, browserOld, live, canAct, above_eq, raw, greatest, sqlAbove]

/-- `tokenOf` and the enrolment's `stale` are the one function but at the instant `now = auth_time + w` exactly. -/
theorem reauth_boundary (now w idle : ℕ) (u : U) (t : Tk) :
    reauthOld now w idle u t = (fresh now w idle u t && decide (now ≠ t.auth + w)) := by
  unfold reauthOld fresh
  cases live now idle u t
  · rfl
  · simp only [Bool.true_and]
    by_cases h : now < t.auth + w
    · simp [h, h.le, h.ne]
    · by_cases h3 : now ≤ t.auth + w
      · have : now = t.auth + w := by omega
        simp [this]
      · simp [h, h3]

/-- `freshBrowser` reads less than the one function: off the boundary instant it never refuses a fresh login, and it
calls fresh a login whose session has expired (`browser_absolute` under the 10 minutes) and one of a deleted user. -/
theorem freshBrowser_reads_less :
    (∀ now w idle u t, fresh now w idle u t = true → now ≠ t.auth + w → freshBrowserOld now w u t = true) ∧
    (freshBrowserOld 20 600 {} ⟨1, .browser, 1, 7, 10, false, 15, 10, 10⟩ = true ∧
      fresh 20 600 600 {} ⟨1, .browser, 1, 7, 10, false, 15, 10, 10⟩ = false) ∧
    (freshBrowserOld 20 600 { del := true } ⟨1, .browser, 1, 7, 10, false, 900, 10, 10⟩ = true ∧
      fresh 20 600 600 { del := true } ⟨1, .browser, 1, 7, 10, false, 900, 10, 10⟩ = false) := by
  refine ⟨?_, by simp [freshBrowserOld, fresh, live, canAct, above_eq, raw, greatest, sqlAbove],
    by simp [freshBrowserOld, fresh, live, canAct, above_eq, raw, greatest, sqlAbove]⟩
  intro now w idle u t h hne
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hle⟩ := h
  obtain ⟨hr, -, -, -, hab⟩ := live_iff.1 hl
  have : now < t.auth + w := lt_of_le_of_ne hle hne
  simp [freshBrowserOld, hr, hab, this]

/-! ## The family's record: listed iff live, the idle limit -/

/-- A record of `session`: its id is its family. -/
structure Rec where
  id : ℕ
  user : ℕ
  /-- `deleted_at IS NOT NULL` -/
  del : Bool := false
  /-- `expires_at`: the largest of its family's unrevoked rows. -/
  exp : ℕ := 0
  /-- The record of a browser session (`kind`). -/
  browser : Bool := false
  /-- `last_used_at`: the last use of its family's browser row, kept with it. -/
  used : ℕ := 0
  deriving DecidableEq, Repr

structure St where
  users : ℕ → U
  toks : List Tk
  recs : List Rec

/-- The settings and the designs the controls switch. -/
structure Cfg where
  /-- The idle setting each transaction reads (the use's own check of `browser()`). -/
  idle : ℕ
  abs : ℕ
  /-- Control: the stored-idle form, the idle limit folded into the browser row's `expires_at` (`least(now() + idle,
  auth_time + absolute)` at the insert and at each use, as the refresh row's), with the setting of that write. -/
  fold : Bool := false
  /-- An issue stamped at or below `cut S` is refused in its transaction. -/
  atCut : Bool := true
  /-- The record ends (`deleted_at`) when its family's last token is revoked; false: today's mirror, which lowers its
  `expires_at` to the revoke's `now()` and leaves it undeleted. -/
  endRec : Bool := true
  /-- The record's end is in the revoke's transaction; false: a later one (`settleLater`). -/
  sameTx : Bool := true
  /-- A use writes `used_at` only if the session is live in the use's own transaction; false: today's
  separate touch with no liveness test (browser.go:64). -/
  touchCheck : Bool := true

def hasUnrev (ts : List Tk) (f : ℕ) : Bool := ts.any (fun x => x.fam == f && !x.revoked)

/-- The largest `expires_at` of the family's tokens not revoked. -/
def famExp (ts : List Tk) (f : ℕ) : ℕ := ((ts.filter (fun x => x.fam == f && !x.revoked)).map (·.exp)).foldr max 0

/-- The last use of the family's unrevoked browser rows. -/
def famUsed (ts : List Tk) (f : ℕ) : ℕ :=
  ((ts.filter (fun x => x.fam == f && !x.revoked && x.kind == .browser)).map (·.used)).foldr max 0

/-- In the transaction that writes the family's tokens, the record follows them: ended when none is left
unrevoked, its `expires_at` the largest of the rest and its `last_used_at` their last use otherwise. -/
def settleRec (ts : List Tk) (r : Rec) : Rec :=
  if r.del then r else if hasUnrev ts r.id then { r with exp := famExp ts r.id, used := famUsed ts r.id } else
    { r with del := true }

def settle (s : St) : St := { s with recs := s.recs.map (settleRec s.toks) }

/-- Today's triggers: `session_extend` raises `expires_at` (never lowers it), `session_mirror` lowers it to the
revoke's `now()` when no token is left unrevoked; nothing deletes the record. -/
def mirrorRec (t : ℕ) (ts : List Tk) (r : Rec) : Rec :=
  if r.del then r else if hasUnrev ts r.id then { r with exp := max r.exp (famExp ts r.id) } else
    { r with exp := min r.exp t }

def post (g : Cfg) (t : ℕ) (s : St) : St :=
  if g.endRec then (if g.sameTx then settle s else s) else { s with recs := s.recs.map (mirrorRec t s.toks) }

/-- `identity.issued_max` over the user's tokens: the largest `created_at` of the unrevoked ones. -/
def issuedMax (s : St) (a : ℕ) : ℕ := ((s.toks.filter (fun x => x.user == a && !x.revoked)).map (·.made)).foldr max 0

def okIssue (g : Cfg) (s : St) (a : ℕ) (τ : ℕ) : Bool := canAct (s.users a) && (!g.atCut || above .S (s.users a) τ)

def browserExp (g : Cfg) (t auth : ℕ) : ℕ := if g.fold then min (t + g.idle) (auth + g.abs) else auth + g.abs

def setUser (s : St) (a : ℕ) (u : U) : St := { s with users := Function.update s.users a u }

def revokeIf (p : Tk → Bool) (s : St) : St :=
  { s with toks := s.toks.map fun x => if p x then { x with revoked := true } else x }

def newTok (g : Cfg) (t : ℕ) (k : TKind) (a f i : ℕ) (τ e : ℕ) : Tk :=
  ⟨i, k, a, f, τ, false, if k = .browser then browserExp g t t else e, t, t⟩

/-- No row of `token` has the id `i` (`token.id` is the primary key: an insert of a used id fails with 23505 and its
transaction aborts, so it commits nothing). -/
def idFree (s : St) (i : ℕ) : Bool := !(s.toks.any (·.id == i))

def loginOk (g : Cfg) (s : St) (a f : ℕ) (τ : ℕ) : Bool :=
  okIssue g s a τ && !(s.toks.any (·.fam == f)) && !(s.recs.any (·.id == f))

def rotOk (g : Cfg) (s : St) (t τ : ℕ) (x : Tk) : Bool :=
  x.kind == .refresh && live t g.idle (s.users x.user) x && okIssue g s x.user τ

def touchOk (g : Cfg) (s : St) (t : ℕ) (x : Tk) : Bool :=
  x.kind == .browser && (!g.touchCheck || live t g.idle (s.users x.user) x)

/-- The hourly prune at `t` under the setting `idle` it reads picks a record not ended whose family has no live row. -/
def pruneHit (s : St) (t idle : ℕ) (r : Rec) : Bool :=
  !r.del && !(s.toks.any (fun x => x.fam == r.id && live t idle (s.users x.user) x))

/-- A row of a family the prune ends. -/
def prunedFam (s : St) (t idle : ℕ) (x : Tk) : Bool := s.recs.any (fun r => pruneHit s t idle r && r.id == x.fam)

def touchTok (g : Cfg) (t : ℕ) (j : ℕ) (y : Tk) : Tk :=
  if y.id == j then { y with used := t, exp := if g.fold then browserExp g t y.auth else y.exp } else y

def markUser (u : U) (t m : ℕ) (d : Bool) : U :=
  { u with sva := some m, dis := if d then some (u.dis.getD t) else u.dis }

/-- The floor of `identity.mark_floor`: `greatest(OLD, now(), issued_max + 1µs)`. -/
def floorOf (s : St) (a : ℕ) (t : ℕ) : ℕ := max ((s.users a).sva.getD 0) (max t (issuedMax s a + 1))

/-- One committed SERIALIZABLE transaction at the database instant `t` (`τ`: the request's `z0.At`). -/
inductive Ev
  /-- A login: the family `f`'s first token `i` of kind `k` (`e`: an access or refresh row's `expires_at`). -/
  | login (k : TKind) (a f i : ℕ) (τ e : ℕ)
  /-- A refresh presenting token `j`: a new row `i` of its family, and the presented row ended in the same statement
  (a rotation's use stamps `used_at` and `deleted_at`, the model's `revoked`). -/
  | rotate (j i : ℕ) (τ e : ℕ)
  /-- A use of browser session `j` (the touch of `browser()`). -/
  | touch (j : ℕ)
  /-- Any revoke of family `f`: `/revoke`, a logout, a reuse, a refused refresh, `revokeOthers`, the reset's. -/
  | revoke (f : ℕ)
  /-- `end_sessions`, a factor reset (`d = false`) or a disable (`d = true`): the mark raised to the floor, and the
  trigger `users_cut_tokens` revoking the user's tokens at or below the new cut. -/
  | mark (a : ℕ) (d : Bool)
  | enable (a : ℕ)
  /-- The user's delete: the cascade ends the user's records and their families (`session_deleted`). -/
  | udel (a : ℕ)
  /-- Control: the record's end as a later transaction. -/
  | settleLater
  /-- The hourly prune under the setting `idle` (Go-must 6): each record whose family has no live row is deleted, and
  its delete revokes the family (`session_deleted`). -/
  | prune (idle : ℕ)
  /-- Core's delete of the session record `f`, its private child `token` over the edge `token.session`
  (`Cascade()`, in place of `session_deleted`) written by the one statement `UPDATE token SET deleted_at = now() WHERE
  session_id = f AND deleted_at IS NULL` (`SetWrite.const_set_once`; revoked ≡ deleted: the model's `revoked` IS
  `deleted_at`). -/
  | recDel (f : ℕ)
  /-- The cascade of another parent into `token` (a grant's `token.grant`, a client's `token.oauth_client`):
  the one statement `UPDATE token SET deleted_at = now() WHERE <edge> = $id AND deleted_at IS NULL`, `p` the edge's
  match; the session records follow by `session_settle` (on `deleted_at`). -/
  | cascade (p : Tk → Bool)

def act (g : Cfg) (s : St) (t : ℕ) : Ev → St
  | .login k a f i τ e =>
    if loginOk g s a f τ && idFree s i then
      { s with toks := s.toks ++ [newTok g t k a f i τ e], recs := s.recs ++ [{ id := f, user := a, browser := k == .browser }] } else s
  | .rotate j i τ e =>
    match s.toks.find? (·.id == j) with
    | some x => if rotOk g s t τ x && idFree s i then
        { s with toks := (revokeIf (·.id == j) s).toks ++ [⟨i, .refresh, x.user, x.fam, τ, false, e, x.auth, t⟩] }
      else s
    | none => s
  | .touch j =>
    match s.toks.find? (·.id == j) with
    | some x => if touchOk g s t x then { s with toks := s.toks.map (touchTok g t j) } else s
    | none => s
  | .revoke f => revokeIf (·.fam == f) s
  | .mark a d =>
    let u' := markUser (s.users a) t (floorOf s a t) d
    revokeIf (fun x => x.user == a && !above .S u' x.made) (setUser s a u')
  | .enable a => setUser s a { s.users a with dis := none }
  | .udel a =>
    { revokeIf (fun x => x.user == a || s.recs.any (fun r => r.user == a && r.id == x.fam))
        (setUser s a { s.users a with del := true }) with
      recs := s.recs.map (fun r => if r.user == a then { r with del := true } else r) }
  | .settleLater => settle s
  | .prune idle =>
    { revokeIf (prunedFam s t idle) s with
      recs := s.recs.map (fun r => if pruneHit s t idle r then { r with del := true } else r) }
  | .recDel f =>
    { revokeIf (fun x => x.fam == f && !x.revoked) s with
      recs := s.recs.map (fun r => if r.id == f then { r with del := true } else r) }
  | .cascade p => revokeIf (fun x => p x && !x.revoked) s

def step (g : Cfg) (s : St) (te : ℕ × Ev) : St := post g te.1 (act g s te.1 te.2)

def run (g : Cfg) (s : St) (es : List (ℕ × Ev)) : St := es.foldl (step g) s

/-- The account page's filter (connected.go:211, `ownsLiveSession`): `deleted_at IS NULL AND expires_at > now`, and a
browser record used within the idle setting read then (`last_used_at > now - idle`). The resource's own list is
`deleted_at IS NULL` alone (`prune_leaves_live`). -/
def listed (now idle : ℕ) (r : Rec) : Bool :=
  !r.del && decide (now < r.exp) && (!r.browser || decide (now < r.used + idle))

/-- The design. -/
def Sound (g : Cfg) : Prop := g.endRec = true ∧ g.sameTx = true ∧ g.atCut = true

/-! ### Lemmas -/

theorem lt_foldr_max {n : ℕ} : ∀ l : List ℕ, n < l.foldr max 0 ↔ ∃ a ∈ l, n < a
  | [] => by simp
  | a :: l => by simp [lt_foldr_max l, lt_max_iff]

theorem hasUnrev_false {ts : List Tk} {f : ℕ} :
    hasUnrev ts f = false ↔ ∀ x ∈ ts, x.fam = f → x.revoked = true := by
  simp [hasUnrev, List.any_eq_false]

theorem lt_famExp {ts : List Tk} {f now : ℕ} :
    now < famExp ts f ↔ ∃ x ∈ ts, x.fam = f ∧ x.revoked = false ∧ now < x.exp := by
  simp only [famExp, lt_foldr_max, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨_, ⟨x, ⟨hx, hf, hr⟩, rfl⟩, h⟩; exact ⟨x, hx, hf, hr, h⟩
  · rintro ⟨x, hx, hf, hr, h⟩; exact ⟨_, ⟨x, ⟨hx, hf, hr⟩, rfl⟩, h⟩

theorem le_famExp {ts : List Tk} {x : Tk} (hx : x ∈ ts) (hr : x.revoked = false) : x.exp ≤ famExp ts x.fam :=
  Offboard.le_foldr_max_of_mem 0 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hr]⟩, rfl⟩)

theorem foldr_max_le {m : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a ≤ m) → l.foldr max 0 ≤ m
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le l (fun b hb => h b (by simp [hb])))

theorem famUsed_le {ts : List Tk} {f m : ℕ}
    (h : ∀ y ∈ ts, y.fam = f → y.revoked = false → y.kind = .browser → y.used ≤ m) : famUsed ts f ≤ m := by
  apply foldr_max_le
  intro a ha
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ha
  obtain ⟨y, ⟨hy, ⟨hf, hr⟩, hk⟩, rfl⟩ := ha
  exact h y hy hf hr hk

theorem le_famUsed {ts : List Tk} {x : Tk} (hx : x ∈ ts) (hr : x.revoked = false) (hk : x.kind = .browser) :
    x.used ≤ famUsed ts x.fam :=
  Offboard.le_foldr_max_of_mem 0 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hr, hk]⟩, rfl⟩)

theorem made_le_issued {s : St} {a : ℕ} {x : Tk} (hx : x ∈ s.toks) (hu : x.user = a) (hr : x.revoked = false) :
    x.made ≤ issuedMax s a :=
  Offboard.le_foldr_max_of_mem 0 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hu, hr]⟩, rfl⟩)

theorem above_markUser {u : U} {t m x : ℕ} {d : Bool} (hx : x < m) : above .S (markUser u t m d) x = false := by
  rw [above_eq]
  simp only [raw, markUser]
  cases u.fra with
  | none => simp only [greatest, sqlAbove, decide_eq_false_iff_not, not_lt]; omega
  | some q =>
    simp only [greatest, sqlAbove, decide_eq_false_iff_not, not_lt]
    exact le_trans hx.le (le_max_left _ _)

theorem issued_lt_floor (s : St) (a : ℕ) (t : ℕ) : issuedMax s a < floorOf s a t := by
  unfold floorOf
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Every row of `revokeIf p s` is a row of `s`, or that row revoked when `p` picks it. -/
theorem revokeIf_mem {p : Tk → Bool} {s : St} {x : Tk} (hx : x ∈ (revokeIf p s).toks) :
    ∃ y ∈ s.toks, (p y = false ∧ y = x) ∨ (p y = true ∧ x = { y with revoked := true }) := by
  simp only [revokeIf, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, ?_⟩
  cases h : p y <;> simp [h]

theorem revokeIf_of {p : Tk → Bool} {s : St} {y : Tk} (hy : y ∈ s.toks) :
    ∃ x ∈ (revokeIf p s).toks, x.fam = y.fam ∧ (p y = true → x.revoked = true) ∧ (y.revoked = true → x.revoked = true) :=
  ⟨_, List.mem_map_of_mem hy, by cases h : p y <;> simp [h]⟩

/-- The one statement's `AND deleted_at IS NULL` changes nothing: a row already ended stays as it is. -/
theorem revokeIf_live (p : Tk → Bool) (s : St) : revokeIf (fun x => p x && !x.revoked) s = revokeIf p s := by
  unfold revokeIf
  congr 1
  apply List.map_congr_left
  intro x _
  cases x with
  | mk id kind user fam made revoked exp auth used =>
    cases hp : p ⟨id, kind, user, fam, made, revoked, exp, auth, used⟩ <;> cases revoked <;> simp [hp]

theorem act_recDel (g : Cfg) (s : St) (t f : ℕ) : act g s t (.recDel f) =
    { revokeIf (·.fam == f) s with recs := s.recs.map (fun r => if r.id == f then { r with del := true } else r) } := by
  have h := revokeIf_live (·.fam == f) s
  simp only [act]
  rw [h]

theorem act_cascade (g : Cfg) (s : St) (t : ℕ) (p : Tk → Bool) : act g s t (.cascade p) = revokeIf p s :=
  revokeIf_live p s

@[simp] theorem revokeIf_users (p : Tk → Bool) (s : St) : (revokeIf p s).users = s.users := rfl
@[simp] theorem revokeIf_recs (p : Tk → Bool) (s : St) : (revokeIf p s).recs = s.recs := rfl
@[simp] theorem setUser_users (s : St) (a : ℕ) (u : U) : (setUser s a u).users = Function.update s.users a u := rfl
@[simp] theorem setUser_toks (s : St) (a : ℕ) (u : U) : (setUser s a u).toks = s.toks := rfl
@[simp] theorem setUser_recs (s : St) (a : ℕ) (u : U) : (setUser s a u).recs = s.recs := rfl

theorem settleRec_id (ts : List Tk) (r : Rec) : (settleRec ts r).id = r.id := by
  unfold settleRec; split_ifs <;> rfl

theorem post_toks (g : Cfg) (t : ℕ) (s : St) : (post g t s).toks = s.toks := by
  unfold post; split_ifs <;> rfl

theorem post_users (g : Cfg) (t : ℕ) (s : St) : (post g t s).users = s.users := by
  unfold post; split_ifs <;> rfl

theorem post_sound {g : Cfg} (hg : Sound g) (t : ℕ) (s : St) : post g t s = settle s := by
  simp [post, hg.1, hg.2.1]

theorem find_mem {s : St} {j : ℕ} {x : Tk} (h : s.toks.find? (·.id == j) = some x) : x ∈ s.toks :=
  List.mem_of_find?_eq_some h

/-! ### The invariant -/

/-- What every transaction keeps (before the record's settle). -/
structure Pre (s : St) : Prop where
  /-- An unrevoked token's user can act and its row is above `cut S`. -/
  i1 : ∀ x ∈ s.toks, x.revoked = false → canAct (s.users x.user) = true ∧ above .S (s.users x.user) x.made = true
  /-- Every token's family has a record (a login makes it in the issuing transaction). -/
  i2 : ∀ x ∈ s.toks, ∃ r ∈ s.recs, r.id = x.fam
  /-- No unrevoked token of an ended record's family. -/
  i3 : ∀ r ∈ s.recs, r.del = true → ∀ x ∈ s.toks, x.fam = r.id → x.revoked = true

structure Inv (s : St) : Prop extends Pre s where
  /-- A record not ended has an unrevoked token, its `expires_at` is the largest of them, its `last_used_at` their
  last use. -/
  i4 : ∀ r ∈ s.recs, r.del = false →
    hasUnrev s.toks r.id = true ∧ r.exp = famExp s.toks r.id ∧ r.used = famUsed s.toks r.id
  /-- Token ids are a key (`token.id`, the primary key): a login and a rotation insert only an unused id. -/
  i5 : (s.toks.map (·.id)).Nodup

theorem settle_pre {s : St} (h : Pre s) : Pre (settle s) where
  i1 := h.i1
  i2 := by
    intro x hx
    obtain ⟨r, hr, he⟩ := h.i2 x hx
    exact ⟨_, List.mem_map_of_mem hr, by rw [settleRec_id, he]⟩
  i3 := by
    intro r' hr' hd x hx hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    change x ∈ s.toks at hx
    rw [settleRec_id] at hf
    unfold settleRec at hd
    by_cases h1 : r.del = true
    · exact h.i3 r hr h1 x hx hf
    · by_cases h2 : hasUnrev s.toks r.id = true
      · simp [h1, h2] at hd
      · exact hasUnrev_false.1 (by simpa using h2) x hx hf

theorem settle_inv {s : St} (h : Pre s) (hn : (s.toks.map (·.id)).Nodup) : Inv (settle s) where
  toPre := settle_pre h
  i5 := hn
  i4 := by
    intro r' hr' hd
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    change hasUnrev s.toks _ = true ∧ _ = famExp s.toks _ ∧ _ = famUsed s.toks _
    rw [settleRec_id]
    by_cases h1 : r.del = true
    · simp [settleRec, h1] at hd
    · by_cases h2 : hasUnrev s.toks r.id = true
      · simp [settleRec, h1, h2]
      · simp [settleRec, h1, h2] at hd

/-- A frame: users and records kept, each token a token of `s` with its family, user and instant, revoked at least
when that one was. -/
theorem pre_frame {s s' : St} (h : Pre s) (hu : s'.users = s.users) (hr : s'.recs = s.recs)
    (hx : ∀ x ∈ s'.toks, ∃ y ∈ s.toks, x.fam = y.fam ∧ x.user = y.user ∧ x.made = y.made ∧
      (x.revoked = false → y.revoked = false)) : Pre s' where
  i1 := by
    intro x hx' hrv
    obtain ⟨y, hy, hf, hus, hm, hrr⟩ := hx x hx'
    rw [hu, hus, hm]; exact h.i1 y hy (hrr hrv)
  i2 := by
    intro x hx'
    obtain ⟨y, hy, hf, -⟩ := hx x hx'
    obtain ⟨r, hr', he⟩ := h.i2 y hy
    exact ⟨r, hr ▸ hr', he.trans hf.symm⟩
  i3 := by
    intro r hr' hd x hx' hf
    obtain ⟨y, hy, hfy, -, -, hrr⟩ := hx x hx'
    have := h.i3 r (hr ▸ hr') hd y hy (hfy ▸ hf)
    cases hxr : x.revoked
    · simp [hrr hxr] at this
    · rfl

theorem revokeIf_frame {p : Tk → Bool} {s : St} :
    ∀ x ∈ (revokeIf p s).toks, ∃ y ∈ s.toks, x.fam = y.fam ∧ x.user = y.user ∧ x.made = y.made ∧
      (x.revoked = false → y.revoked = false) := by
  intro x hx
  obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
  · exact ⟨y, hy, rfl, rfl, rfl, id⟩
  · exact ⟨y, hy, rfl, rfl, rfl, by simp⟩

theorem pre_act {g : Cfg} (hg : Sound g) {s : St} (h : Pre s) (t : ℕ) : ∀ e, Pre (act g s t e)
  | .login k a f i τ e => by
    simp only [act]
    split_ifs with hok
    · simp only [loginOk, okIssue, hg.2.2, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hca, hab⟩, hnt⟩, hnr⟩, -⟩ := hok
      refine ⟨?_, ?_, ?_⟩
      · intro x hx hrv
        rcases List.mem_append.1 hx with hx | hx
        · exact h.i1 x hx hrv
        · rw [List.mem_singleton.1 hx]; exact ⟨hca, hab⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨r, hr, he⟩ := h.i2 x hx; exact ⟨r, List.mem_append_left _ hr, he⟩
        · rw [List.mem_singleton.1 hx]; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · intro r hr hd x hx hf
        rcases List.mem_append.1 hr with hr | hr
        · rcases List.mem_append.1 hx with hx | hx
          · exact h.i3 r hr hd x hx hf
          · rw [List.mem_singleton.1 hx] at hf
            exact absurd (hf ▸ rfl) (hnr r hr)
        · rw [List.mem_singleton.1 hr] at hd; simp at hd
    · exact h
  | .rotate j i τ e => by
    simp only [act]
    split
    · rename_i x hfx
      split_ifs with hok
      · simp only [rotOk, okIssue, hg.2.2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
        replace hok := hok.1
        have hx := find_mem hfx
        have hxr : x.revoked = false := (live_iff.1 hok.1.2).1
        have h' : Pre (revokeIf (·.id == j) s) := pre_frame h rfl rfl revokeIf_frame
        refine ⟨?_, ?_, ?_⟩
        · intro y hy hrv
          rcases List.mem_append.1 hy with hy | hy
          · exact h'.i1 y hy hrv
          · rw [List.mem_singleton.1 hy]; exact hok.2
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact h'.i2 y hy
          · rw [List.mem_singleton.1 hy]; exact h.i2 x hx
        · intro r hr hd y hy hf
          rcases List.mem_append.1 hy with hy | hy
          · exact h'.i3 r hr hd y hy hf
          · rw [List.mem_singleton.1 hy] at hf
            have := h.i3 r hr hd x hx hf
            simp [hxr] at this
      · exact h
    · exact h
  | .touch j => by
    simp only [act]
    split
    · split_ifs
      · refine pre_frame h rfl rfl ?_
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        refine ⟨y, hy, ?_⟩
        unfold touchTok; split_ifs <;> simp
      · exact h
    · exact h
  | .revoke f => pre_frame h rfl rfl revokeIf_frame
  | .mark a d => by
    simp only [act]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hrv
      obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · simp only [setUser_toks] at hy
        by_cases hya : y.user = a
        · exfalso
          have hle := made_le_issued hy hya hrv
          have hlt := lt_of_le_of_lt hle (issued_lt_floor s a t)
          simp [hya, above_markUser hlt] at hp
        · simp only [revokeIf_users, setUser_users, Function.update_of_ne hya]; exact h.i1 y hy hrv
      · simp at hrv
    · intro x hx
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx <;> exact h.i2 y hy
    · intro r hr hd x hx hf
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · exact h.i3 r hr hd y hy hf
      · rfl
  | .enable a => by
    simp only [act, setUser]
    refine ⟨?_, h.i2, h.i3⟩
    intro x hx hrv
    obtain ⟨hc, hab⟩ := h.i1 x hx hrv
    by_cases hxa : x.user = a
    · subst hxa
      simp only [Function.update_self]
      refine ⟨?_, ?_⟩
      · simp only [canAct, Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢; exact ⟨rfl, hc.2⟩
      · simpa [above_eq, raw] using hab
    · simp only [Function.update_of_ne hxa]; exact ⟨hc, hab⟩
  | .udel a => by
    simp only [act]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hrv
      obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · simp only [setUser_toks, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hy hp
        simp only [revokeIf_users, setUser_users, Function.update_of_ne hp.1]; exact h.i1 y hy hrv
      · simp at hrv
    · intro x hx
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx <;>
      · obtain ⟨r, hr, he⟩ := h.i2 y hy
        refine ⟨_, List.mem_map_of_mem hr, ?_⟩
        split_ifs <;> simpa using he
    · intro r' hr' hd x hx hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · by_cases hra : r.user = a
        · exfalso
          simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at hp
          refine hp.2 r hr ⟨hra, ?_⟩
          simp [hra] at hf; exact hf.symm
        · exact h.i3 r hr (by simpa [hra] using hd) y hy (by simpa [hra] using hf)
      · rfl
  | .settleLater => settle_pre h
  | .prune idle => by
    simp only [act]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hrv
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · exact h.i1 y hy hrv
      · simp at hrv
    · intro x hx
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx <;>
      · obtain ⟨r, hr, he⟩ := h.i2 y hy
        refine ⟨_, List.mem_map_of_mem hr, ?_⟩
        split_ifs <;> simpa using he
    · intro r' hr' hd x hx hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · by_cases hph : pruneHit s t idle r = true
        · exfalso
          simp only [prunedFam, List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at hp
          refine hp r hr ⟨hph, ?_⟩
          simp [hph] at hf; exact hf.symm
        · exact h.i3 r hr (by simpa [hph] using hd) y hy (by simpa [hph] using hf)
      · rfl
  | .recDel f => by
    rw [act_recDel]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hrv
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · exact h.i1 y hy hrv
      · simp at hrv
    · intro x hx
      obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx <;>
      · obtain ⟨r, hr, he⟩ := h.i2 y hy
        refine ⟨_, List.mem_map_of_mem hr, ?_⟩
        split_ifs <;> simpa using he
    · intro r' hr' hd x hx hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
      · by_cases hrf : r.id = f
        · exfalso
          simp only [hrf, beq_self_eq_true, if_true] at hf
          simp [hf] at hp
        · exact h.i3 r hr (by simpa [hrf] using hd) y hy (by simpa [hrf] using hf)
      · rfl
  | .cascade p => by rw [act_cascade]; exact pre_frame h rfl rfl revokeIf_frame

theorem revokeIf_ids (p : Tk → Bool) (s : St) : (revokeIf p s).toks.map (·.id) = s.toks.map (·.id) := by
  simp only [revokeIf, List.map_map]
  congr 1; funext x; simp only [Function.comp_apply]; split_ifs <;> rfl

theorem ids_snoc {s : St} {i : ℕ} (hn : (s.toks.map (·.id)).Nodup) (hf : idFree s i = true) {ts : List Tk}
    (hts : ts.map (·.id) = s.toks.map (·.id)) {y : Tk} (hy : y.id = i) : ((ts ++ [y]).map (·.id)).Nodup := by
  rw [List.map_append, hts]
  refine List.nodup_append.2 ⟨hn, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  rintro rfl
  obtain ⟨x, hx, he⟩ := List.mem_map.1 ha
  simp only [idFree, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hf
  exact hf x hx (he.trans hy)

/-- Token ids stay a key: a login and a rotation insert an id only when no row has it (`idFree`); every other event
keeps the ids. -/
theorem ids_act (g : Cfg) {s : St} (hn : (s.toks.map (·.id)).Nodup) (t : ℕ) :
    ∀ e, ((act g s t e).toks.map (·.id)).Nodup
  | .login k a f i τ e => by
    simp only [act]
    split_ifs with hok
    · exact ids_snoc hn (Bool.and_eq_true _ _ ▸ hok).2 rfl rfl
    · exact hn
  | .rotate j i τ e => by
    simp only [act]
    split
    · split_ifs with hok
      · exact ids_snoc hn (Bool.and_eq_true _ _ ▸ hok).2 (revokeIf_ids _ _) rfl
      · exact hn
    · exact hn
  | .touch j => by
    simp only [act]
    split
    · split_ifs
      · simp only [List.map_map]
        convert hn using 1
        congr 1; funext x; simp only [Function.comp_apply, touchTok]; split_ifs <;> rfl
      · exact hn
    · exact hn
  | .revoke f => by simp only [act]; rw [revokeIf_ids]; exact hn
  | .mark a d => by simp only [act]; rw [revokeIf_ids, setUser_toks]; exact hn
  | .enable a => by simp only [act, setUser_toks]; exact hn
  | .udel a => by simp only [act]; rw [revokeIf_ids, setUser_toks]; exact hn
  | .settleLater => by simp only [act]; exact hn
  | .prune idle => by simp only [act]; rw [revokeIf_ids]; exact hn
  | .recDel f => by simp only [act]; rw [revokeIf_ids]; exact hn
  | .cascade p => by simp only [act]; rw [revokeIf_ids]; exact hn

theorem inv_step {g : Cfg} (hg : Sound g) {s : St} (h : Inv s) (te : ℕ × Ev) : Inv (step g s te) := by
  unfold step; rw [post_sound hg]; exact settle_inv (pre_act hg h.toPre te.1 te.2) (ids_act g h.i5 te.1 te.2)

theorem inv_run {g : Cfg} (hg : Sound g) : ∀ {s : St}, Inv s → ∀ es, Inv (run g s es)
  | _, h, [] => h
  | _, h, te :: es => inv_run hg (inv_step hg h te) es

theorem inv_empty (users : ℕ → U) : Inv ⟨users, [], []⟩ :=
  ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩

/-- The shape of the families: a browser family has one row, and a record says whether its family is a browser's. -/
structure Shape (s : St) : Prop where
  one : ∀ x ∈ s.toks, ∀ y ∈ s.toks, x.fam = y.fam → x.kind = .browser → x = y
  kind : ∀ x ∈ s.toks, ∀ r ∈ s.recs, r.id = x.fam → r.browser = (x.kind == .browser)

theorem shape_map {s s' : St} (h : Shape s) (φ : Tk → Tk) (hφ : ∀ x, (φ x).fam = x.fam ∧ (φ x).kind = x.kind)
    (ψ : Rec → Rec) (hψ : ∀ r, (ψ r).id = r.id ∧ (ψ r).browser = r.browser)
    (ht : s'.toks = s.toks.map φ) (hr : s'.recs = s.recs.map ψ) : Shape s' where
  one := by
    intro x' hx' y' hy' hf hk
    rw [ht] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    rw [(hφ x).1, (hφ y).1] at hf
    rw [(hφ x).2] at hk
    rw [h.one x hx y hy hf hk]
  kind := by
    intro x' hx' r' hr' hi
    rw [ht] at hx'
    rw [hr] at hr'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨r, hr0, rfl⟩ := List.mem_map.1 hr'
    rw [(hψ r).1, (hφ x).1] at hi
    rw [(hψ r).2, (hφ x).2]
    exact h.kind x hx r hr0 hi

theorem shape_revokeIf {p : Tk → Bool} {s : St} (h : Shape s) : Shape (revokeIf p s) :=
  shape_map h (fun x => if p x then { x with revoked := true } else x) (fun x => by split_ifs <;> simp)
    id (fun _ => ⟨rfl, rfl⟩) rfl (by simp)

theorem shape_setUser {s : St} {a : ℕ} {u : U} (h : Shape s) : Shape (setUser s a u) :=
  shape_map h id (fun _ => ⟨rfl, rfl⟩) id (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)

theorem settleRec_browser (ts : List Tk) (r : Rec) : (settleRec ts r).browser = r.browser := by
  unfold settleRec; split_ifs <;> rfl

theorem shape_settle {s : St} (h : Shape s) : Shape (settle s) :=
  shape_map h id (fun _ => ⟨rfl, rfl⟩) (settleRec s.toks) (fun r => ⟨settleRec_id _ r, settleRec_browser _ r⟩)
    (by simp [settle]) rfl

theorem shape_act {g : Cfg} {s : St} (h : Shape s) (t : ℕ) : ∀ e, Shape (act g s t e)
  | .login k a f i τ e => by
    simp only [act]
    split_ifs with hok
    · simp only [loginOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hok
      obtain ⟨⟨⟨-, hnt⟩, hnr⟩, -⟩ := hok
      constructor
      · intro x hx y hy hf hk
        rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
        · exact h.one x hx y hy hf hk
        · rw [List.mem_singleton.1 hy] at hf; exact absurd hf (hnt x hx)
        · rw [List.mem_singleton.1 hx] at hf; exact absurd hf.symm (hnt y hy)
        · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
      · intro x hx r hr hi
        rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hr with hr | hr
        · exact h.kind x hx r hr hi
        · rw [List.mem_singleton.1 hr] at hi; exact absurd hi.symm (hnt x hx)
        · rw [List.mem_singleton.1 hx] at hi; exact absurd hi (hnr r hr)
        · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hr]; simp [newTok]
    · exact h
  | .rotate j i τ e => by
    simp only [act]
    split
    · rename_i x hfx
      split_ifs with hok
      · have hx := find_mem hfx
        have hkx : x.kind = .refresh := by
          simp only [rotOk, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1.1
        have h' := shape_revokeIf (p := (·.id == j)) h
        constructor
        · intro y hy z hz hf hk
          rcases List.mem_append.1 hy with hy | hy <;> rcases List.mem_append.1 hz with hz | hz
          · exact h'.one y hy z hz hf hk
          · rw [List.mem_singleton.1 hz] at hf
            obtain ⟨y0, hy0, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hy <;>
            · have hyx := h.one y0 hy0 x hx hf hk
              have : x.kind = .browser := hyx ▸ hk
              rw [hkx] at this; cases this
          · rw [List.mem_singleton.1 hy] at hk; cases hk
          · rw [List.mem_singleton.1 hy, List.mem_singleton.1 hz]
        · intro y hy r hr hi
          rcases List.mem_append.1 hy with hy | hy
          · exact h'.kind y hy r hr hi
          · rw [List.mem_singleton.1 hy] at hi ⊢
            have := h.kind x hx r hr hi
            rw [hkx] at this
            exact this
      · exact h
    · exact h
  | .touch j => by
    simp only [act]
    split
    · split_ifs
      · exact shape_map h (touchTok g t j) (fun x => by unfold touchTok; split_ifs <;> simp) id
          (fun _ => ⟨rfl, rfl⟩) rfl (by simp)
      · exact h
    · exact h
  | .revoke f => shape_revokeIf h
  | .mark a d => shape_revokeIf (shape_setUser h)
  | .enable a => shape_setUser h
  | .udel a =>
    shape_map h (fun x => if (x.user == a || s.recs.any (fun r => r.user == a && r.id == x.fam)) then
        { x with revoked := true } else x) (fun x => by split_ifs <;> simp)
      (fun r => if r.user == a then { r with del := true } else r) (fun r => by split_ifs <;> simp) rfl rfl
  | .settleLater => shape_settle h
  | .prune idle =>
    shape_map h (fun x => if prunedFam s t idle x then { x with revoked := true } else x)
      (fun x => by split_ifs <;> simp)
      (fun r => if pruneHit s t idle r then { r with del := true } else r) (fun r => by split_ifs <;> simp) rfl rfl
  | .recDel f => by
    rw [act_recDel]
    exact shape_map h (fun x => if x.fam == f then { x with revoked := true } else x) (fun x => by split_ifs <;> simp)
      (fun r => if r.id == f then { r with del := true } else r) (fun r => by split_ifs <;> simp) rfl rfl
  | .cascade p => by rw [act_cascade]; exact shape_revokeIf h

theorem shape_run {g : Cfg} (hg : Sound g) : ∀ {s : St}, Shape s → ∀ es, Shape (run g s es)
  | _, h, [] => h
  | _, h, te :: es => shape_run hg (by unfold step; rw [post_sound hg]; exact shape_settle (shape_act h te.1 te.2)) es

/-! ### The laws -/

/-- The account page's filter: in every reachable state, at every instant and under every idle
setting read at that instant, a record passes the page's filter iff its family has a live token: no live record of an ended family (revoked, cut by a
mark, its user disabled or deleted, expired, idle), and the record of a live family is listed. -/
theorem listed_iff_live {g : Cfg} (hg : Sound g) (users : ℕ → U) (es : List (ℕ × Ev)) (now idle : ℕ) :
    ∀ r ∈ (run g ⟨users, [], []⟩ es).recs, listed now idle r = true ↔
      ∃ x ∈ (run g ⟨users, [], []⟩ es).toks, x.fam = r.id ∧
        live now idle ((run g ⟨users, [], []⟩ es).users x.user) x = true := by
  have h := inv_run hg (inv_empty users) es
  have hs := shape_run hg (s := ⟨users, [], []⟩) ⟨by simp, by simp⟩ es
  generalize run g ⟨users, [], []⟩ es = s at h hs ⊢
  intro r hr
  constructor
  · intro hl
    simp only [listed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hl
    obtain ⟨⟨hd, hlt⟩, hb⟩ := hl
    obtain ⟨-, he, hu⟩ := h.i4 r hr hd
    obtain ⟨x, hx, hf, hrv, hxl⟩ := lt_famExp.1 (he ▸ hlt)
    obtain ⟨hc, hab⟩ := h.i1 x hx hrv
    refine ⟨x, hx, hf, live_iff.2 ⟨hrv, hxl, fun hk => ?_, hc, hab⟩⟩
    have hrb : r.browser = true := by simp [hs.kind x hx r hr hf.symm, hk]
    rcases hb with hb | hb
    · simp [hrb] at hb
    · have hle : famUsed s.toks r.id ≤ x.used :=
        famUsed_le (fun y hy hyf _ hyk => by rw [hs.one y hy x hx (hyf.trans hf.symm) hyk])
      rw [hu] at hb
      omega
  · rintro ⟨x, hx, hf, hl⟩
    obtain ⟨hrv, hlt, hid, -, -⟩ := live_iff.1 hl
    have hd : r.del = false := by
      cases hd : r.del
      · rfl
      · have := h.i3 r hr hd x hx hf; simp [hrv] at this
    obtain ⟨-, he, hu⟩ := h.i4 r hr hd
    have h1 := le_famExp hx hrv
    rw [hf, ← he] at h1
    simp only [listed, hd, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨by omega, ?_⟩
    cases hb : r.browser
    · exact Or.inl rfl
    · right
      have hk : x.kind = .browser := by
        have := hs.kind x hx r hr hf.symm
        rw [hb] at this
        simpa using this.symm
      have h2 := le_famUsed hx hrv hk
      rw [hf, ← hu] at h2
      have := hid hk
      omega

/-- Every live token's family has a listed record. -/
theorem live_family_listed {g : Cfg} (hg : Sound g) (users : ℕ → U) (es : List (ℕ × Ev)) (now idle : ℕ) :
    ∀ x ∈ (run g ⟨users, [], []⟩ es).toks, live now idle ((run g ⟨users, [], []⟩ es).users x.user) x = true →
      ∃ r ∈ (run g ⟨users, [], []⟩ es).recs, r.id = x.fam ∧ listed now idle r = true := by
  intro x hx hl
  obtain ⟨r, hr, he⟩ := (inv_run hg (inv_empty users) es).i2 x hx
  exact ⟨r, hr, he, (listed_iff_live hg users es now idle r hr).2 ⟨x, hx, he.symm, hl⟩⟩

/-- A family ended: it had a token, every token of it is revoked, every record of it ended. -/
def Dead (f : ℕ) (s : St) : Prop :=
  (∃ x ∈ s.toks, x.fam = f) ∧ (∀ x ∈ s.toks, x.fam = f → x.revoked = true) ∧ ∀ r ∈ s.recs, r.id = f → r.del = true

theorem dead_settle {f : ℕ} {s : St} (h : Dead f s) : Dead f (settle s) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro r' hr' hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  rw [settleRec_id] at hi
  have := h.2.2 r hr hi
  simp [settleRec, this]

/-- A settle after every token of a family is revoked ends every record of it. -/
theorem settle_dead {f : ℕ} {s : St} (h1 : ∃ x ∈ s.toks, x.fam = f)
    (h2 : ∀ x ∈ s.toks, x.fam = f → x.revoked = true) : Dead f (settle s) := by
  refine ⟨h1, h2, ?_⟩
  intro r' hr' hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  rw [settleRec_id] at hi
  have hu : hasUnrev s.toks r.id = false := hasUnrev_false.2 (fun x hx hf => h2 x hx (hf.trans hi))
  unfold settleRec
  by_cases h : r.del = true
  · simp [h]
  · simp [h, hu]

theorem dead_revokeIf {f : ℕ} {p : Tk → Bool} {s : St} (h1 : ∃ x ∈ s.toks, x.fam = f)
    (h2 : ∀ x ∈ s.toks, x.fam = f → x.revoked = true ∨ p x = true) : (∃ x ∈ (revokeIf p s).toks, x.fam = f) ∧
      ∀ x ∈ (revokeIf p s).toks, x.fam = f → x.revoked = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hf⟩ := h1
    obtain ⟨x, hx, hxf, -⟩ := revokeIf_of (p := p) hy
    exact ⟨x, hx, hxf.trans hf⟩
  · intro x hx hf
    obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
    · rcases h2 y hy hf with h | h
      · exact h
      · simp [hp] at h
    · rfl

theorem dead_act {g : Cfg} {f : ℕ} {s : St} (h : Dead f s) (t : ℕ) : ∀ e, Dead f (act g s t e)
  | .login k a f' i τ e => by
    simp only [act]
    split_ifs with hok
    · simp only [loginOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hok
      have hne : f' ≠ f := by
        rintro rfl; obtain ⟨x, hx, hf⟩ := h.1; exact hok.1.1.2 x hx hf
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx, hf⟩ := h.1; exact ⟨x, List.mem_append_left _ hx, hf⟩
      · intro x hx hf
        rcases List.mem_append.1 hx with hx | hx
        · exact h.2.1 x hx hf
        · rw [List.mem_singleton.1 hx] at hf; exact absurd hf hne
      · intro r hr hi
        rcases List.mem_append.1 hr with hr | hr
        · exact h.2.2 r hr hi
        · rw [List.mem_singleton.1 hr] at hi; exact absurd hi hne
    · exact h
  | .rotate j i τ e => by
    simp only [act]
    split
    · rename_i x hfx
      split_ifs with hok
      · have hxr : x.revoked = false := by
          simp only [rotOk, Bool.and_eq_true] at hok; exact (live_iff.1 hok.1.1.2).1
        have hne : x.fam ≠ f := fun hf => by simp [h.2.1 x (find_mem hfx) hf] at hxr
        have h' := dead_revokeIf (s := s) (p := (·.id == j)) h.1 (fun y hy hf => Or.inl (h.2.1 y hy hf))
        refine ⟨?_, ?_, h.2.2⟩
        · obtain ⟨y, hy, hf⟩ := h'.1; exact ⟨y, List.mem_append_left _ hy, hf⟩
        · intro y hy hf
          rcases List.mem_append.1 hy with hy | hy
          · exact h'.2 y hy hf
          · rw [List.mem_singleton.1 hy] at hf; exact absurd hf hne
      · exact h
    · exact h
  | .touch j => by
    simp only [act]
    split
    · split_ifs
      · refine ⟨?_, ?_, h.2.2⟩
        · obtain ⟨y, hy, hf⟩ := h.1
          exact ⟨_, List.mem_map_of_mem hy, by unfold touchTok; split_ifs <;> simpa using hf⟩
        · intro x hx hf
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          unfold touchTok at hf ⊢
          split_ifs at hf ⊢ <;> simpa using h.2.1 y hy (by simpa using hf)
      · exact h
    · exact h
  | .revoke f' => by
    have := dead_revokeIf (p := (·.fam == f')) h.1 (fun x hx hf => Or.inl (h.2.1 x hx hf))
    exact ⟨this.1, this.2, h.2.2⟩
  | .mark a d => by
    have := dead_revokeIf (s := setUser s a (markUser (s.users a) t (floorOf s a t) d))
      (p := fun x => x.user == a && !above .S (markUser (s.users a) t (floorOf s a t) d) x.made) h.1
      (fun x hx hf => Or.inl (h.2.1 x hx hf))
    exact ⟨this.1, this.2, h.2.2⟩
  | .enable a => h
  | .udel a => by
    have := dead_revokeIf (s := setUser s a { s.users a with del := true })
      (p := fun x => x.user == a || s.recs.any (fun r => r.user == a && r.id == x.fam)) h.1
      (fun x hx hf => Or.inl (h.2.1 x hx hf))
    refine ⟨this.1, this.2, ?_⟩
    intro r' hr' hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    split_ifs at hi ⊢
    · rfl
    · exact h.2.2 r hr hi
  | .settleLater => dead_settle h
  | .prune idle => by
    have := dead_revokeIf (s := s) (p := prunedFam s t idle) h.1 (fun x hx hf => Or.inl (h.2.1 x hx hf))
    refine ⟨this.1, this.2, ?_⟩
    intro r' hr' hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    split_ifs at hi ⊢
    · rfl
    · exact h.2.2 r hr hi
  | .recDel f' => by
    rw [act_recDel]
    have := dead_revokeIf (s := s) (p := (·.fam == f')) h.1 (fun x hx hf => Or.inl (h.2.1 x hx hf))
    refine ⟨this.1, this.2, ?_⟩
    intro r' hr' hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    split_ifs at hi ⊢
    · rfl
    · exact h.2.2 r hr hi
  | .cascade p => by
    rw [act_cascade]
    have := dead_revokeIf (s := s) (p := p) h.1 (fun x hx hf => Or.inl (h.2.1 x hx hf))
    exact ⟨this.1, this.2, h.2.2⟩

theorem dead_run {g : Cfg} (hg : Sound g) {f : ℕ} : ∀ {s : St}, Dead f s → ∀ es, Dead f (run g s es)
  | _, h, [] => h
  | _, h, te :: es => dead_run hg (by unfold step; rw [post_sound hg]; exact dead_settle (dead_act h te.1 te.2)) es

/-- With its race: a revoke of a family ends it in its own transaction, and nothing after brings it
back. From ANY state in which the family has a token: at the revoke's commit every token of the family is revoked and
every record of it ended, and after any later events no token of it is live and no record of it listed, at every
instant. So a use racing the revoke loses in either serial order: a refresh committed before the revoke made a row of
the family, which the revoke ends; one after it presents a revoked row and writes nothing (`dead_act`). -/
theorem revoke_ends_family {g : Cfg} (hg : Sound g) (s : St) (t : ℕ) (f : ℕ) (hf : ∃ x ∈ s.toks, x.fam = f)
    (es : List (ℕ × Ev)) (now idle : ℕ) :
    (∀ x ∈ (run g (step g s (t, .revoke f)) es).toks, x.fam = f →
      live now idle ((run g (step g s (t, .revoke f)) es).users x.user) x = false) ∧
    ∀ r ∈ (run g (step g s (t, .revoke f)) es).recs, r.id = f → listed now idle r = false := by
  have h0 : Dead f (step g s (t, .revoke f)) := by
    unfold step; rw [post_sound hg]
    have := dead_revokeIf (s := s) (p := (·.fam == f)) hf (fun x _ hx => Or.inr (by simp [hx]))
    exact settle_dead this.1 this.2
  have h := dead_run hg h0 es
  refine ⟨fun x hx hf => by simp [live, h.2.1 x hx hf], fun r hr hi => by simp [listed, h.2.2 r hr hi]⟩

theorem not_hit_of_live {s : St} {t idle : ℕ} {r : Rec} {x : Tk} (hx : x ∈ s.toks) (hf : x.fam = r.id)
    (hl : live t idle (s.users x.user) x = true) : pruneHit s t idle r = false := by
  have : s.toks.any (fun y => y.fam == r.id && live t idle (s.users y.user) y) = true :=
    List.any_eq_true.2 ⟨x, hx, by simp [hf, hl]⟩
  simp [pruneHit, this]

/-- The resource's own list (no read predicate on it) is `deleted_at IS NULL` alone. A family ended
by a write (a revoke, a mark, a disable, the user's delete) has its record off that list at the write's commit
(`revoke_ends_family`, the invariant's `i4`); a family that timed out or expired with no write keeps its record there,
its rows refused by every verifier (`live` is false), until the hourly prune: right after a prune at `t` reading the
setting `idle`, every record on the list has a row live at `t` under `idle`. -/
theorem prune_leaves_live {g : Cfg} (hg : Sound g) (s : St) (t idle : ℕ) :
    ∀ r ∈ (step g s (t, .prune idle)).recs, r.del = false →
      ∃ x ∈ (step g s (t, .prune idle)).toks, x.fam = r.id ∧
        live t idle ((step g s (t, .prune idle)).users x.user) x = true := by
  have e : step g s (t, .prune idle) = settle (act g s t (.prune idle)) := post_sound hg _ _
  rw [e]
  intro r hr hd
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
  have hd0 : r0.del = false := by
    unfold settleRec at hd; split_ifs at hd <;> simp_all
  obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hr0
  have hph : pruneHit s t idle r1 = false := by
    cases hc : pruneHit s t idle r1
    · rfl
    · simp [hc] at hd0
  have hd1 : r1.del = false := by simpa [hph] using hd0
  have hany : s.toks.any (fun y => y.fam == r1.id && live t idle (s.users y.user) y) = true := by
    simpa [pruneHit, hd1] using hph
  obtain ⟨x, hx, hxp⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hxp
  refine ⟨x, ?_, ?_, hxp.2⟩
  · change x ∈ s.toks.map _
    refine List.mem_map.2 ⟨x, hx, ?_⟩
    have : prunedFam s t idle x = false := by
      rw [prunedFam, List.any_eq_false]
      intro r2 _ h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      simp [not_hit_of_live hx h2.2.symm hxp.2] at h2
    simp [this]
  · rw [settleRec_id]; simp [hph, hxp.1]

/-! ### Witnesses and controls -/

def g0 : Cfg := { idle := 5, abs := 100 }
def s0 : St := ⟨fun _ => {}, [], []⟩
def anyListed (now idle : ℕ) (s : St) : Bool := s.recs.any (listed now idle)
def anyLive (now idle : ℕ) (s : St) : Bool := s.toks.any (fun x => live now idle (s.users x.user) x)

/-- Non-vacuity: user 1 logs in at 10 (family 7, refresh row live to 60): at 30 the record is listed and the token
live; after a revoke at 20, neither. -/
theorem records_witness :
    anyListed 30 5 (run g0 s0 [(10, .login .refresh 1 7 1 10 60)]) = true ∧
    anyLive 30 5 (run g0 s0 [(10, .login .refresh 1 7 1 10 60)]) = true ∧
    anyListed 30 5 (run g0 s0 [(10, .login .refresh 1 7 1 10 60), (20, .revoke 7)]) = false ∧
    anyLive 30 5 (run g0 s0 [(10, .login .refresh 1 7 1 10 60), (20, .revoke 7)]) = false := by
  decide

/-- Control (today's mirror, `endRec := false`): the revoke at the database's 20 lowers the record's `expires_at` to 20
and leaves it undeleted; the list compares with a request's `z0.At`, 15 on a replica behind: listed, its family dead. -/
theorem mirror_lists_dead :
    anyListed 15 5 (run { g0 with endRec := false } s0 [(10, .login .refresh 1 7 1 10 60), (20, .revoke 7)]) = true ∧
    anyLive 15 5 (run { g0 with endRec := false } s0 [(10, .login .refresh 1 7 1 10 60), (20, .revoke 7)]) = false := by
  decide

/-- Control (`sameTx := false`): the record ends in a later transaction than the revoke; between the two it is listed
and its family dead, at every instant. -/
theorem later_tx_lists_dead :
    anyListed 30 5 (run { g0 with sameTx := false } s0
      [(10, .login .refresh 1 7 1 10 60), (11, .settleLater), (20, .revoke 7)]) = true ∧
    anyLive 30 5 (run { g0 with sameTx := false } s0
      [(10, .login .refresh 1 7 1 10 60), (11, .settleLater), (20, .revoke 7)]) = false := by
  decide

/-- Control (`atCut := false`, today's issue): after `end_sessions` at 10, a login stamped 5 by a replica behind
commits a family born dead (its row at or below the mark) with a listed record. With the refusal it commits nothing. -/
theorem login_at_cut_breaks :
    anyListed 30 5 (run { g0 with atCut := false } s0 [(10, .mark 1 false), (12, .login .refresh 1 7 1 5 60)]) = true ∧
    anyLive 30 5 (run { g0 with atCut := false } s0 [(10, .mark 1 false), (12, .login .refresh 1 7 1 5 60)]) = false ∧
    (run g0 s0 [(10, .mark 1 false), (12, .login .refresh 1 7 1 5 60)]).recs = [] := by
  decide

/-- The idle limit on a live session, read at the check: a browser session made at 10
(absolute 100) under the setting 5 is live and listed at 12, dead and unlisted at 15; the setting lowered to 1 ends it
at 12 at once, with no write; a use at 13 moves its end to 18. -/
theorem idle_witness :
    anyLive 12 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = true ∧
    anyListed 12 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = true ∧
    anyLive 15 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyListed 15 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyLive 12 1 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyListed 12 1 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyLive 17 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (13, .touch 1)]) = true ∧
    anyListed 17 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (13, .touch 1)]) = true ∧
    anyLive 18 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (13, .touch 1)]) = false := by
  decide

/-- Raising the setting (the current setting decides both ways): a session made at 10
and timed out at 20 under the setting 5 is live and on the page again when the setting is raised to 50, until the
hourly prune ends it: after a prune at 20 under 5, it stays dead under 50. -/
theorem idle_raise_revives :
    anyLive 20 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyLive 20 50 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = true ∧
    anyListed 20 50 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = true ∧
    anyLive 22 50 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (20, .prune 5)]) = false ∧
    anyListed 22 50 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (20, .prune 5)]) = false := by
  decide

/-- Control (`touchCheck := false`, today's separate touch): a session made at 10 has timed out at 20
(setting 5); a use whose write does not test liveness in its own transaction writes `used_at = 20`, and the session is
live again at 22. With the test the write is refused and it stays dead. -/
theorem touch_unchecked_revives :
    anyLive 20 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0)]) = false ∧
    anyLive 22 5 (run { g0 with touchCheck := false } s0 [(10, .login .browser 1 7 1 10 0), (20, .touch 1)]) = true ∧
    anyLive 22 5 (run g0 s0 [(10, .login .browser 1 7 1 10 0), (20, .touch 1)]) = false := by
  decide

/-! ### The touch at READ COMMITTED

The touch is ONE statement, `UPDATE token SET used_at = now() WHERE digest = $1 AND kind = 'browser' AND
identity.session_live(t, $2)`. At READ COMMITTED it reads its own token row at the row's LATEST committed version (a
concurrent writer of the row makes it wait; EvalPlanQual then re-checks the WHERE on the new version), but the
`users` row inside `session_live` (`can_act`, `cut S`) at the statement's snapshot, which may be older than the state
it writes into. `touch_rc_check_sound`: whatever committed in between, a row that passes that mixed check passes the
serializable check (`touchOk`, both reads in one state), because every event that takes a row's liveness away
through `users` (a mark, a disable, the user's delete) ends that row in its own transaction (`later_act`): it writes the
row the touch writes, so the touch meets it as a write-write conflict and re-reads `deleted_at`. A touch whose stale
`users` read refuses a row the fresh one allows (an enable in between) writes nothing: the session is not revived,
only one use goes unwritten. Control `disable_without_end_breaks_rc_touch`: a disable that does not end the rows. -/

/-- The part of `live` the touch reads in `users`: its user can act, and the row is above `cut S`. -/
def userOk (u : U) (made : ℕ) : Bool := canAct u && above .S u made

/-- `s'` came after `s`: each row of `s` is at the same place in `s'` with the same id, user and `created_at`, an
ended row stays ended, and a row not ended in `s'` whose user was ok for it in `s` is still ok in `s'`. -/
def Later (s s' : St) : Prop :=
  s.toks.length ≤ s'.toks.length ∧ ∀ i (h : i < s.toks.length) (h' : i < s'.toks.length),
    s'.toks[i].id = s.toks[i].id ∧ s'.toks[i].user = s.toks[i].user ∧ s'.toks[i].made = s.toks[i].made ∧
    (s.toks[i].revoked = true → s'.toks[i].revoked = true) ∧
    (s'.toks[i].revoked = false → userOk (s.users s.toks[i].user) s.toks[i].made = true →
      userOk (s'.users s.toks[i].user) s.toks[i].made = true)

theorem later_refl (s : St) : Later s s :=
  ⟨le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl, id, fun _ h => h⟩⟩

theorem later_trans {a b c : St} (h1 : Later a b) (h2 : Later b c) : Later a c := by
  refine ⟨h1.1.trans h2.1, fun i ha hc => ?_⟩
  have hb : i < b.toks.length := lt_of_lt_of_le ha h1.1
  obtain ⟨i1, u1, m1, r1, k1⟩ := h1.2 i ha hb
  obtain ⟨i2, u2, m2, r2, k2⟩ := h2.2 i hb hc
  refine ⟨i2.trans i1, u2.trans u1, m2.trans m1, fun h => r2 (r1 h), fun hr hu => ?_⟩
  have hrb : b.toks[i].revoked = false := by
    cases hb' : b.toks[i].revoked
    · rfl
    · rw [r2 hb'] at hr; exact absurd hr (by simp)
  have h3 := k2 hr (by rw [u1, m1]; exact k1 hrb hu)
  rwa [u1, m1] at h3

/-- The map of a write that ends rows by a predicate. -/
def revF (p : Tk → Bool) (x : Tk) : Tk := if p x then { x with revoked := true } else x

theorem revF_keeps (p : Tk → Bool) (x : Tk) :
    (revF p x).id = x.id ∧ (revF p x).user = x.user ∧ (revF p x).made = x.made ∧
      (x.revoked = true → (revF p x).revoked = true) := by
  unfold revF; split <;> simp

theorem revF_live {p : Tk → Bool} {x : Tk} (h : (revF p x).revoked = false) : p x = false := by
  unfold revF at h; split at h
  · simp at h
  · simpa using ‹¬p x = true›

theorem revokeIf_toks (p : Tk → Bool) (s : St) : (revokeIf p s).toks = s.toks.map (revF p) := rfl

/-- A step whose rows are the old ones mapped (ids, users and stamps kept, ends kept) and some new ones after them. -/
theorem later_of_map {s s' : St} (f : Tk → Tk) (extra : List Tk) (ht : s'.toks = s.toks.map f ++ extra)
    (hf : ∀ x, (f x).id = x.id ∧ (f x).user = x.user ∧ (f x).made = x.made ∧ (x.revoked = true → (f x).revoked = true))
    (hu : ∀ x ∈ s.toks, (f x).revoked = false → userOk (s.users x.user) x.made = true →
      userOk (s'.users x.user) x.made = true) :
    Later s s' := by
  have hlen : s.toks.length ≤ s'.toks.length := by rw [ht]; simp
  refine ⟨hlen, fun i h h' => ?_⟩
  have he : s'.toks[i] = f s.toks[i] := by
    rw [List.getElem_of_eq ht h', List.getElem_append_left (by simpa using h)]
    simp
  obtain ⟨a, b, c, d⟩ := hf s.toks[i]
  rw [he]
  exact ⟨a, b, c, d, hu _ (List.getElem_mem h)⟩

theorem le_foldr_max0 : ∀ (l : List ℕ) (n : ℕ), n ∈ l → n ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, n, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max0 l n h) (le_max_right _ _)

theorem made_lt_floor {s : St} {x : Tk} (hx : x ∈ s.toks) (hr : x.revoked = false) (t : ℕ) :
    x.made < floorOf s x.user t := by
  have : x.made ≤ issuedMax s x.user :=
    le_foldr_max0 _ _ (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hr]⟩, rfl⟩)
  unfold floorOf; omega

theorem not_above_mark (u : U) (t m : ℕ) (d : Bool) (x : ℕ) (hx : x < m) :
    above .S (markUser u t m d) x = false := by
  obtain ⟨_, _, _, fra, _, _⟩ := u
  cases fra <;> simp [above, cut, raw, markUser, greatest, ob] <;> omega

/-- **later_act**: every event, any design, is `Later`: in particular every event that makes a row's user not ok for
it (a mark: `end_sessions`, a disable, a factor reset; the user's delete) ends that row in the same transaction. -/
theorem later_act (g : Cfg) (s : St) (t : ℕ) : ∀ e : Ev, Later s (act g s t e)
  | .login k a f i τ e => by
    simp only [act]; split
    · exact later_of_map id [newTok g t k a f i τ e] (by simp) (fun x => ⟨rfl, rfl, rfl, id⟩)
        (fun _ _ _ hu => hu)
    · exact later_refl s
  | .rotate j i τ e => by
    simp only [act]; split
    · split
      · exact later_of_map (revF (·.id == j)) _ (by rw [revokeIf_toks]) (revF_keeps _) (fun _ _ _ hu => hu)
      · exact later_refl s
    · exact later_refl s
  | .touch j => by
    simp only [act]; split
    · split
      · exact later_of_map (touchTok g t j) [] (by simp)
          (fun x => by unfold touchTok; split <;> simp) (fun _ _ _ hu => hu)
      · exact later_refl s
    · exact later_refl s
  | .revoke f => later_of_map (revF (·.fam == f)) [] (by simp only [List.append_nil]; rfl) (revF_keeps _)
      (fun _ _ _ hu => hu)
  | .mark a d => by
    simp only [act]
    refine later_of_map (revF (fun x => x.user == a &&
      !above .S (markUser (s.users a) t (floorOf s a t) d) x.made)) [] (by simp only [List.append_nil]; rfl)
      (revF_keeps _) (fun x hx hr hu => ?_)
    have hp := revF_live hr
    by_cases hxa : x.user = a
    · exfalso
      have hrx : x.revoked = false := by
        cases h : x.revoked
        · rfl
        · have := (revF_keeps (fun x => x.user == a &&
            !above .S (markUser (s.users a) t (floorOf s a t) d) x.made) x).2.2.2 h
          rw [this] at hr; exact absurd hr (by simp)
      have hlt := made_lt_floor hx hrx t
      rw [hxa] at hlt
      have := not_above_mark (s.users a) t (floorOf s a t) d x.made hlt
      simp [hxa, this] at hp
    · simpa [revokeIf, setUser, Function.update_of_ne hxa] using hu
  | .enable a => by
    simp only [act]
    refine later_of_map id [] (by simp [setUser]) (fun x => ⟨rfl, rfl, rfl, id⟩) (fun x _ _ hu => ?_)
    by_cases hxa : x.user = a
    · subst hxa
      simp only [setUser, Function.update_self]
      have hab : above .S { s.users x.user with dis := none } x.made = above .S (s.users x.user) x.made := rfl
      have hc : canAct { s.users x.user with dis := none } = true := by
        have h1 : canAct (s.users x.user) = true := by
          simp only [userOk, Bool.and_eq_true] at hu; exact hu.1
        simp only [canAct, Bool.and_eq_true] at h1 ⊢
        exact ⟨rfl, h1.2⟩
      simp only [userOk, Bool.and_eq_true] at hu ⊢
      exact ⟨hc, by rw [hab]; exact hu.2⟩
    · simpa [setUser, Function.update_of_ne hxa] using hu
  | .udel a => by
    simp only [act]
    refine later_of_map (revF (fun x => x.user == a || s.recs.any fun r => r.user == a && r.id == x.fam)) []
      (by simp only [List.append_nil]; rfl) (revF_keeps _) (fun x _ hr hu => ?_)
    have hp := revF_live hr
    have hxa : x.user ≠ a := fun h => by simp [h] at hp
    simpa [revokeIf, setUser, Function.update_of_ne hxa] using hu
  | .settleLater => later_refl s
  | .prune idle => later_of_map (revF (prunedFam s t idle)) [] (by simp only [List.append_nil]; rfl) (revF_keeps _)
      (fun _ _ _ hu => hu)
  | .recDel f => later_of_map (revF (fun x => x.fam == f && !x.revoked)) [] (by simp only [List.append_nil]; rfl)
      (revF_keeps _) (fun _ _ _ hu => hu)
  | .cascade p => later_of_map (revF (fun x => p x && !x.revoked)) [] (by simp only [List.append_nil]; rfl)
      (revF_keeps _)
      (fun _ _ _ hu => hu)

theorem later_step (g : Cfg) (s : St) (te : ℕ × Ev) : Later s (step g s te) := by
  have h := later_act g s te.1 te.2
  unfold step post settle
  split_ifs <;> exact h

theorem later_run (g : Cfg) : ∀ (es : List (ℕ × Ev)) (s : St), Later s (run g s es)
  | [], s => later_refl s
  | e :: es, s => later_trans (later_step g s e) (later_run g es (step g s e))

/-- **touch_rc_check_sound** (the touch at READ COMMITTED). The `users` row read in an older state
`s0` (the statement's snapshot), the token row read in the state `s` the touch writes into (after any events `es`,
committed in between): if the row passes `live` with `s0`'s user, it passes `live` with `s`'s user. So the touch at
READ COMMITTED writes only what the serializable touch at `s` writes. -/
theorem touch_rc_check_sound (g : Cfg) (s0 : St) (es : List (ℕ × Ev)) (now idle i : ℕ) (hi : i < s0.toks.length) :
    ∃ hi' : i < (run g s0 es).toks.length, (run g s0 es).toks[i].id = s0.toks[i].id ∧
      (live now idle (s0.users (run g s0 es).toks[i].user) (run g s0 es).toks[i] = true →
        live now idle ((run g s0 es).users (run g s0 es).toks[i].user) (run g s0 es).toks[i] = true) := by
  obtain ⟨hlen, hk⟩ := later_run g es s0
  have hi' : i < (run g s0 es).toks.length := lt_of_lt_of_le hi hlen
  obtain ⟨hid, hu, hm, -, hok⟩ := hk i hi hi'
  refine ⟨hi', hid, fun hl => ?_⟩
  rw [live_iff] at hl ⊢
  obtain ⟨hr, he, hb, hc, ha⟩ := hl
  have h0 : userOk (s0.users s0.toks[i].user) s0.toks[i].made = true := by
    rw [← hu, ← hm]; simp [userOk, hc, ha]
  have h1 := hok hr h0
  rw [← hu, ← hm] at h1
  simp only [userOk, Bool.and_eq_true] at h1
  exact ⟨hr, he, hb, h1.1, h1.2⟩

/-- Witness (non-vacuity of `touch_rc_check_sound`). User 1's browser row made at 10; the touch's snapshot is the
state after that login. (a) Another user's login commits in between: the stale check passes and so does the fresh one.
(b) `end_sessions` of user 1 commits in between: the row's latest version is ended, so the check that reads it there
fails, though `users` at the snapshot still said the user was ok for it. -/
theorem touch_rc_witness :
    let a := run g0 s0 [(10, .login .browser 1 7 1 10 0)]
    let b := run g0 a [(11, .login .browser 2 8 2 11 0)]
    let c := run g0 a [(11, .mark 1 false)]
    b.toks.map (fun x => live 12 5 (a.users x.user) x) = [true, true] ∧
      b.toks.map (fun x => live 12 5 (b.users x.user) x) = [true, true] ∧
    a.toks.map (userOk (a.users 1) ·.made) = [true] ∧ c.toks.map (live 12 5 (a.users 1)) = [false] := by
  decide

/-- Control: a disable that does NOT end the user's rows (a plain `disabled_at` write, outside `mark`). A browser row
made at 10, the user disabled after the touch's snapshot: the touch's stale check (`s0`'s user) passes, the
serializable one (the user now) refuses. `touch_rc_check_sound` rests on every such write ending the rows. -/
theorem disable_without_end_breaks_rc_touch :
    let s0 := run g0 s0 [(10, .login .browser 1 7 1 10 0)]
    let s := setUser s0 1 { s0.users 1 with dis := some 11 }
    s.toks.map (live 12 5 (s0.users 1)) = [true] ∧ s.toks.map (live 12 5 (s.users 1)) = [false] := by
  decide

/-- Control (the stored-idle form, `fold := true`): a browser session made at 10 under the setting 50 stores
`expires_at = 60`. The administrator lowers the setting to 5: at 30, unused for 20, the stored form (its read is
`browserLiveOld`) still calls it live; the one function, reading 5, does not. -/
theorem stored_idle_breaks :
    (run { g0 with fold := true, idle := 50 } s0 [(10, .login .browser 1 7 1 10 0)]).toks.any
      (fun x => browserLiveOld 30 {} x && !live 30 5 {} x) = true := by
  decide

/-! ## Revoke ≡ soft delete, and the cascades into `token`

A token's revoke, a rotation's use, the cut, a logout and the prune of an expired row each stamp `deleted_at`
(`revoked_at` goes), so the trace's `revoked` IS `deleted_at` and every verifier (`live`) reads it. The token rows are
`Private()`: no route, no restore, no edge targets them,
and the module's raw SQL and its parents' cascade are their only writers. The rotation ends the presented row in its
own statement (`.rotate`). The relation triggers become `Cascade()` edges: `recDel f` (the session record,
`token.session`) and `cascade p` (a grant, a client: `IdentityWrites.grant_cascade_refines_unconsent`) are the committed
state of the private child's cascade, one judgement and one statement (`SetWrite.const_set_once`). Both are events of
the trace, so `Inv`, `listed_iff_live`, `live_family_listed` and `prune_leaves_live` hold over runs with them: a
grant's or a client's cascade ends the session record of every family it leaves with no live row, in its own
transaction, because `session_settle` follows every write of `deleted_at`.

Laws.
* `cascade_is_revoke`: the session record's cascade IS the family's revoke (the same state), and another parent's
  cascade is `revokeIf` of its edge followed by the settle: the statement's `AND deleted_at IS NULL` changes nothing.
* `cascade_ends_family`: after a cascade whose edge matches a family (a family hangs on one session record, one
  grant, one client), no token of that family is live and no record of it listed, after ANY later events: a rotation
  committed after the cascade, a retry after a 40001 included, presents a deleted row and mints nothing.
  `recDel_ends_family`: the same for the session record's delete.
* `rotate_ends_presented`: a committed rotation ends the presented row and adds one live row of its family; a second
  rotation of the same row writes nothing.
* Reuse detection over the ended row is `Tokens`' Law 4 on the P1b store (`Tokens.reuse_revokes`,
  `Tokens.reuse_grace_cases`, `Tokens.reuse_after_revoke_changes_nothing`, `Tokens.erase_window_keeps_reuse`).
Witness `cascade_witness`. Controls `soft_delete_mints_live` (H2: a parent's soft delete that the verifiers do not read
leaves the token live and lets a rotation mint a live row), `restore_revives` (a restore of a deleted token makes it
live again under a deleted record), `cascade_unsettled_lists_dead` (M6: `session_settle` not fired by the cascade's
`deleted_at` leaves the record listed with its family dead); in `Tokens`, `use_deleted_blinds_reuse` and
`verifier_read_misses_theft` (a reuse path that reads the ended row as the verifiers do misses the theft) and
`early_erase_misses_reuse` (a retention pass that ignores `expires_at`).

The world the Go must make true (the test list; the private child's cascade is `SetWrite`'s):
1. `revoked_at` goes from `identity.token`. Revoke (`/revoke`, logout, `revokeFamily` at a reuse, a refused refresh,
   `revokeOthers`, `revokeTokensOf`), a rotation's use (`used_at` kept as the reason), the cut (`users_cut_tokens`)
   and the hourly prune of expired rows each stamp `deleted_at` (and `deleted_by`) with `AND deleted_at IS NULL`.
   Test: after each path the row has `deleted_at`; no Go or SQL reads `revoked_at` (a literal grep).
2. Every verifier and `session_live` read `deleted_at IS NULL` in place of `revoked_at IS NULL`: `selAccess`,
   `rotateSQL`'s WHERE, `tokenOf`, `browser()`, `browserLive`, `freshBrowser`, mfa_login, the token endpoint,
   `key_minter_check`; `live_iff` is unchanged. Test: a row with `deleted_at` set is refused at every site.
3. The reuse path reads the presented refresh row by digest WHATEVER its `deleted_at` when `used_at` is set (a row
   ended by its use), and revokes its family: at once for a public client and a login family, after the grace for an
   authenticated confidential client, and inside the grace it changes nothing; it never issues (`Tokens.reuse_revokes`,
   `Tokens.found`; controls `Tokens.use_deleted_blinds_reuse`, `Tokens.verifier_read_misses_theft`). A row ended
   WITHOUT a use (`used_at` NULL, its family revoked first) is not read: refused, nothing written. A used row whose
   family was revoked after the use, presented again, writes nothing (`Tokens.reuse_after_revoke_changes_nothing`).
   Test: rotate, then present the old refresh token: the new pair is refused; the grace cases grace-1, grace, grace+1
   as `Tokens.reuse_grace_cases`; after a `/revoke` of the family, the old token is refused with no write.
4. The edges `token.session`, `token.grant` and an Optional `token.oauth_client` are `Cascade()`; `mfa`, `recovery`,
   `password` and `otp` cascade from `user`. The triggers `session_deleted`, `oauth_grants_deleted` (`grant_ended`)
   and `client_deleted` and their hand FKs are dropped (`cascade_is_revoke`, `grant_cascade_refines_unconsent`). Test:
   the delete of a session record, a grant, a client and a user each leaves every live child deleted in its own
   commit; no token of it verifies; a client-credentials token (no grant) dies with its client. Every row of a family
   carries the family's session record, grant and client (a rotation copies them), so an edge matches whole families
   (`cascade_ends_family`'s `hp`). Test: a rotated family's rows all name the first row's grant and client.
5. `session_settle` fires on `deleted_at` of `token` (and on `used_at`, `expires_at` as before), in the writing
   transaction (`listed_iff_live` over `cascade`). Test: a grant's cascade ends the session record of each family
   it leaves with no live row at that commit; the account page does not list it (`cascade_unsettled_lists_dead`).
6. P1a 12 on identity's private tables: every raw insert, and every update of an edge column, reads in its own
   statement the liveness of every parent it names (`Reference.raw_put_preserves`; control
   `Reference.unread_parent_put_breaks`): a token (a login, a rotation, client credentials, a code's redeem) its
   session record and grant `deleted_at IS NULL`, its client live and `can_act` of its user; `mfa` (enrol), `recovery`
   (regenerate), `password` (set, change, reset) and `otp` (issue, when it names a user) `deleted_at IS NULL` and
   `can_act` of the user. An `otp` row that names no user (a sign-up by email) needs no read
   (`Reference.parentless_put_needs_no_read`). So under SERIALIZABLE a write and its parent's cascade conflict. Test
   (per table): the insert and the parent's delete interleaved in two transactions: after both, in both orders, no
   live row names a deleted parent and the retry writes nothing (`soft_delete_mints_live`, `cascade_ends_family`).
7. No restore of a token: it is `Private()`, so it carries P1a 9's no-restore mark, with no restore operation, route,
   scope or tool, and no policy row can add one (`Reference.deleted_stays_deleted`); no module SQL sets `deleted_at =
   NULL` (`restore_revives`, `Tokens.revocation_monotone`). Test: the P1a 9 walk test on `token`; a literal grep of the
   identity SQL and Go.
8. The hourly prune soft-deletes expired rows, `UPDATE token SET deleted_at = now() WHERE expires_at <= now() AND
   deleted_at IS NULL`, in place of the raw `DELETE` (session.go:505-516); a row leaves the table only by core's erase
   after `erase_after@token`. Core's retention pass erases a Private row only when `deleted_at + erase_after` and
   `expires_at` have both passed (`Tokens.eraseDue`). A used refresh row therefore outlives
   `erase_after@token` until its `expires_at`, and its replay revokes the family whatever the settings are
   (`Tokens.erase_window_keeps_reuse`). No check between `erase_after@token` and `identity.token.idle_ttl` or
   `absolute_ttl` is needed. Keep `erase_after@token` ≤ `erase_after@session` (`Reference.Mono`). No other path
   erases or purges a token row. Test: `TestAPrivateRowIsKeptUntilItsExpiresAt`, and identity's
   `TestAUsedRefreshTokenRevokesItsFamilyAfterItsEraseWindow`.
9. The module's raw revoke, use, cut and prune skip check B because `token` is a leaf: it is `Private()`, and start
   refuses any edge targeting it (P1a 4; `Reference.leaf_delete_preserves`). `api_keys.minted_by_token` stays a value
   read by `key_minter_check`, never an edge, so no record can make a revoke refusable: every revoke of the trace
   (`.revoke`, `.mark`, `.udel`, `Tokens.step .revoke`) commits. Test: a key whose minting token is deleted is refused;
   start refuses an app or module edge declared to `token`.
10. The cascade into a private identity table is ONE judgement under `Outer` and ONE UPDATE per edge (P1a 5; its cost
    bounded by the live rows only, since an ended row is no child). The seed tables are data in `identitySeed`, delete
    rows under `Outer` reading the principal and `Outer` only. Test: a user with 36,000 live tokens is deleted in one
    transaction within the request budget; a refusing seed row makes the user's delete 409 with nothing written.
11. The keys of the moved tables survive as uniques: `mfa(user)`, `recovery(user, digest)`, `token(digest)`, the
    singleton `signing_horizon`; a digest is `String("digest").MaxLen(64).Pattern("^[0-9a-f]{64}$").Unique()` spelled
    through `z0.DigestOf`; a list column is a space-separated `String` NOT NULL (a NULL fails closed).
    Test: a second `mfa` row for a user is 23505; a digest bound as bytes is refused by the pattern.
12. The state triggers stay (`mark_floor`, `users_cut_tokens` stamping `deleted_at`, `session_settle`,
    `key_minter_check`, `signing_key_life`) in `identity.SQL()`, one file checked at start by its SHA-256
    (`Plugin.SQL`, P1a 11): `Offboard.raise`, `post_sound` and `SigningKeys.inv_step` quantify over every writer.
    Test: a dropped or edited trigger refuses start.
-/

/-- **cascade_is_revoke**. With revoked ≡ deleted: core's delete of the session record `f`, its cascade
into `token` the one statement over the live children, leaves the state the revoke of family `f` leaves; another
parent's cascade over the edge `p` is `revokeIf p` then the settle (`session_settle` on `deleted_at`). -/
theorem cascade_is_revoke {g : Cfg} (hg : Sound g) (s : St) (t : ℕ) :
    (∀ f, step g s (t, .recDel f) = step g s (t, .revoke f)) ∧
    ∀ p, step g s (t, .cascade p) = settle (revokeIf p s) := by
  refine ⟨fun f => ?_, fun p => by unfold step; rw [post_sound hg, act_cascade]⟩
  unfold step
  simp only [post_sound hg, act_recDel]
  change settle _ = settle (revokeIf (·.fam == f) s)
  unfold settle
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  have hu : hasUnrev (revokeIf (·.fam == f) s).toks f = false := by
    apply hasUnrev_false.2
    intro x hx hf
    obtain ⟨y, hy, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hx
    · simp [hf] at hp
    · rfl
  by_cases hrf : r.id = f
  · subst hrf
    cases r with
    | mk id user del exp browser used =>
      cases del <;> simp [settleRec, hu]
  · simp [hrf]

/-- **cascade_ends_family**. A cascade over an edge that matches family `f` (a family hangs on one parent: `p` reads
only the family) ends it at its commit, and after ANY later events no token of `f` is live and no record of it listed,
at every instant: a rotation after the cascade (a retry after a 40001 included) presents a deleted row and mints
nothing. -/
theorem cascade_ends_family {g : Cfg} (hg : Sound g) (s : St) (t : ℕ) (p : Tk → Bool)
    (hp : ∀ x y, x.fam = y.fam → p x = p y) (f : ℕ) (hf : ∃ x ∈ s.toks, x.fam = f ∧ p x = true)
    (es : List (ℕ × Ev)) (now idle : ℕ) :
    (∀ x ∈ (run g (step g s (t, .cascade p)) es).toks, x.fam = f →
      live now idle ((run g (step g s (t, .cascade p)) es).users x.user) x = false) ∧
    ∀ r ∈ (run g (step g s (t, .cascade p)) es).recs, r.id = f → listed now idle r = false := by
  obtain ⟨x0, hx0, hf0, hp0⟩ := hf
  have h0 : Dead f (step g s (t, .cascade p)) := by
    rw [(cascade_is_revoke hg s t).2 p]
    have := dead_revokeIf (s := s) (p := p) ⟨x0, hx0, hf0⟩
      (fun x _ hx => Or.inr ((hp x x0 (hx.trans hf0.symm)).trans hp0))
    exact settle_dead this.1 this.2
  have h := dead_run hg h0 es
  exact ⟨fun x hx hf => by simp [live, h.2.1 x hx hf], fun r hr hi => by simp [listed, h.2.2 r hr hi]⟩

/-- The session record's delete ends its family for good (`cascade_is_revoke`, `revoke_ends_family`). -/
theorem recDel_ends_family {g : Cfg} (hg : Sound g) (s : St) (t : ℕ) (f : ℕ) (hf : ∃ x ∈ s.toks, x.fam = f)
    (es : List (ℕ × Ev)) (now idle : ℕ) :
    (∀ x ∈ (run g (step g s (t, .recDel f)) es).toks, x.fam = f →
      live now idle ((run g (step g s (t, .recDel f)) es).users x.user) x = false) ∧
    ∀ r ∈ (run g (step g s (t, .recDel f)) es).recs, r.id = f → listed now idle r = false := by
  rw [(cascade_is_revoke hg s t).1 f]
  exact revoke_ends_family hg s t f hf es now idle

/-- **rotate_ends_presented**. A committed rotation of row `j` ends it in its own statement: read
by its id after the commit, the presented row is ended (`deleted_at`); the new row is in the store, live-born in the
presented row's family; and a second rotation of `j`, at any instant and with any new row, writes nothing. -/
theorem rotate_ends_presented {g : Cfg} {s : St} {t τ e j i : ℕ} {x : Tk}
    (hx : s.toks.find? (·.id == j) = some x) (hok : rotOk g s t τ x = true) (hi : idFree s i = true) :
    (act g s t (.rotate j i τ e)).toks.find? (·.id == j) = some { x with revoked := true } ∧
    (⟨i, .refresh, x.user, x.fam, τ, false, e, x.auth, t⟩ : Tk) ∈ (act g s t (.rotate j i τ e)).toks ∧
    ∀ t' τ' e' i', act g (act g s t (.rotate j i τ e)) t' (.rotate j i' τ' e') = act g s t (.rotate j i τ e) := by
  have hj : (x.id == j) = true := by have h0 := List.find?_some hx; simpa using h0
  have ha : act g s t (.rotate j i τ e) = { s with toks := (revokeIf (·.id == j) s).toks ++
      [⟨i, .refresh, x.user, x.fam, τ, false, e, x.auth, t⟩] } := by
    simp [act, hx, hok, hi]
  have hf : ((revokeIf (·.id == j) s).toks).find? (·.id == j) = some { x with revoked := true } := by
    have hc : ∀ y : Tk, ((if (y.id == j) = true then { y with revoked := true } else y).id == j) = (y.id == j) := by
      intro y; by_cases h : (y.id == j) = true <;> simp [h]
    simp only [revokeIf, List.find?_map, Function.comp_def, hc, hx]
    have hj' : x.id = j := by simpa using hj
    simp [hj']
  have hf1 : (act g s t (.rotate j i τ e)).toks.find? (·.id == j) = some { x with revoked := true } := by
    rw [ha]
    simp only [List.find?_append, hf, Option.some_or]
  refine ⟨hf1, by rw [ha]; simp, fun t' τ' e' i' => ?_⟩
  generalize act g s t (.rotate j i τ e) = s1 at hf1 ⊢
  simp only [act, hf1]
  rw [if_neg (by simp [rotOk, live])]

/-- User 1's login at 10: family 7, refresh row 1 live to 60. -/
def sL : St := run g0 s0 [(10, .login .refresh 1 7 1 10 60)]

/-- Witness: the session record's delete at 15 and a grant's cascade over family 7 at 15 each end the family (no live
row, no listed record at 30); a rotation of row 1 at 20 after either mints nothing live; a cascade over another family
leaves family 7 live and listed. -/
theorem cascade_witness :
    anyLive 30 5 sL = true ∧ anyListed 30 5 sL = true ∧
    anyLive 30 5 (run g0 sL [(15, .recDel 7)]) = false ∧ anyListed 30 5 (run g0 sL [(15, .recDel 7)]) = false ∧
    anyLive 30 5 (run g0 sL [(15, .cascade (·.fam == 7))]) = false ∧
    anyListed 30 5 (run g0 sL [(15, .cascade (·.fam == 7))]) = false ∧
    anyLive 30 5 (run g0 sL [(15, .recDel 7), (20, .rotate 1 2 20 80)]) = false ∧
    anyLive 30 5 (run g0 sL [(15, .cascade (·.fam == 7)), (20, .rotate 1 2 20 80)]) = false ∧
    anyLive 30 5 (run g0 sL [(15, .cascade (·.fam == 8))]) = true ∧
    anyListed 30 5 (run g0 sL [(15, .cascade (·.fam == 8))]) = true := by
  decide

/-- A parent's soft delete the verifiers do not read: the record is marked, its tokens untouched. Hand-built: no event
of the trace reaches it (it is the design without the cascade). -/
def softOnly (f : ℕ) (s : St) : St :=
  { s with recs := s.recs.map (fun r => if r.id == f then { r with del := true } else r) }

/-- Control (`soft_delete_mints_live`), on the hand-built state `softOnly`: with the record's soft delete alone (no
cascade into `token`, or one whose mark the verifiers do not read), the token stays live, and a rotation after it
mints a live row; with the cascade both are dead (`cascade_witness`). -/
theorem soft_delete_mints_live :
    anyLive 30 5 (softOnly 7 sL) = true ∧
    (run g0 (softOnly 7 sL) [(20, .rotate 1 2 20 80)]).toks.any (fun x => x.id == 2 && live 30 5 {} x) = true := by
  decide

/-- A restore of token `i`: its deleted mark cleared. Hand-built: no event of the trace reaches it (the no-restore
mark, P1a 9, removes every path that would). -/
def restoreTok (i : ℕ) (s : St) : St :=
  { s with toks := s.toks.map (fun x => if x.id == i then { x with revoked := false } else x) }

/-- Control (`restore_revives`), on the hand-built `restoreTok`: a restore of row 1 after the record's delete makes it
live again, its record still deleted: a private record must never be restored. -/
theorem restore_revives :
    anyLive 30 5 (restoreTok 1 (run g0 sL [(15, .recDel 7)])) = true ∧
    anyListed 30 5 (restoreTok 1 (run g0 sL [(15, .recDel 7)])) = false := by
  decide

/-- Control (`cascade_unsettled_lists_dead`): `session_settle` not fired by the cascade's `deleted_at` (the
record's end in a later transaction): after a grant's cascade over family 7 the record is listed and the family dead. -/
theorem cascade_unsettled_lists_dead :
    anyListed 30 5 (run { g0 with sameTx := false } s0
      [(10, .login .refresh 1 7 1 10 60), (11, .settleLater), (15, .cascade (·.fam == 7))]) = true ∧
    anyLive 30 5 (run { g0 with sameTx := false } s0
      [(10, .login .refresh 1 7 1 10 60), (11, .settleLater), (15, .cascade (·.fam == 7))]) = false := by
  decide

/-! ## "Holds a credential", the proof of an address, F11 -/

structure Key where
  user : ℕ
  made : ℕ
  del : Bool := false
  exp : Option ℕ := none
  deriving DecidableEq, Repr

structure Link where
  user : ℕ
  made : ℕ
  del : Bool := false
  deriving DecidableEq, Repr

/-- A row of `identity.mfa` today: its user and the second copy of "on", `confirmed_at` (F11 drops the copy). -/
structure Fac where
  user : ℕ
  conf : Option ℕ
  deriving DecidableEq, Repr

/-- One snapshot of the user's credentials. -/
structure Db where
  users : ℕ → U
  /-- `identity.password`: the users who have one. -/
  pwd : List ℕ
  toks : List Tk
  keys : List Key
  links : List Link
  facs : List Fac
  /-- `identity.recovery`: (user, used). -/
  codes : List (ℕ × Bool)
  /-- `identity.otp`: the users with an open code. -/
  otps : List ℕ

/-- THE "a second factor is on" (one copy, on `user`): `mfa_confirmed_at` above `cut F`. -/
def factorOn (u : U) : Bool :=
  match u.mfaAt with
  | some c => above .F u c
  | none => false

def keyLive (now : ℕ) (u : U) (k : Key) : Bool := !k.del && above .K u k.made && k.exp.all (fun e => decide (now < e))

/-- THE "holds a credential": a password, a factor on, a live login, a live key, a live link. -/
def holds (now idle : ℕ) (d : Db) (a : ℕ) : Bool :=
  d.pwd.contains a || factorOn (d.users a) ||
  d.toks.any (fun x => x.user == a && live now idle (d.users a) x) ||
  d.keys.any (fun k => k.user == a && keyLive now (d.users a) k) ||
  d.links.any (fun l => l.user == a && !l.del && above .K (d.users a) l.made)

/-- Today's `ownerQuery` (owner.go:51-58). -/
def ownerOld (now : ℕ) (d : Db) (a : ℕ) : Bool :=
  d.pwd.contains a || (d.users a).mfaAt.isSome ||
  d.links.any (fun l => l.user == a && !l.del && above .K (d.users a) l.made) ||
  d.facs.any (fun f => f.user == a && f.conf.any (above .F (d.users a))) ||
  d.toks.any (fun x => x.user == a && !x.revoked && decide (now < x.exp)) ||
  d.keys.any (fun k => k.user == a && !k.del)

theorem factorOn_isSome {u : U} (h : factorOn u = true) : u.mfaAt.isSome = true := by
  unfold factorOn at h; split at h <;> simp_all

/-- Today's owner check is never laxer than the one function: whatever `holds` counts, `ownerQuery` counts (so the
owner of a pre-hijacked address is refused by both). -/
theorem owner_old_covers (now idle : ℕ) (d : Db) (a : ℕ) (h : holds now idle d a = true) :
    ownerOld now d a = true := by
  simp only [holds, Bool.or_eq_true] at h
  simp only [ownerOld, Bool.or_eq_true]
  rcases h with (((hp | hf) | ht) | hk) | hl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (factorOn_isSome hf)))))
  · refine Or.inl (Or.inr ?_)
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 ht
    refine List.any_eq_true.2 ⟨x, hx, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hr, hlt, -⟩ := live_iff.1 hp.2
    simp [hp.1, hr, hlt]
  · refine Or.inr ?_
    obtain ⟨k, hk, hp⟩ := List.any_eq_true.1 hk
    refine List.any_eq_true.2 ⟨k, hk, ?_⟩
    simp only [keyLive, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
    exact ⟨hp.1, hp.2.1.1⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr hl)))

def dEmpty : Db := ⟨fun _ => {}, [], [], [], [], [], [], []⟩

/-- Today's owner check is stricter than the one function on a dead credential: an expired key (not yet pruned) makes
it refuse the owner; `holds` does not count it. -/
theorem owner_old_stricter :
    ownerOld 20 { dEmpty with keys := [⟨1, 5, false, some 10⟩] } 1 = true ∧
      holds 20 5 { dEmpty with keys := [⟨1, 5, false, some 10⟩] } 1 = false := by
  decide

/-- A recovery code is accepted (F11: an unused code of the user while the factor is on). -/
def recoveryOk (d : Db) (a : ℕ) : Bool := d.codes.any (fun c => c.1 == a && !c.2) && factorOn (d.users a)

/-- Today's second step at a login (`pendingStep`, mfa_login.go:45) and `recoveryLive` (mfa.go:264): a row of
`identity.mfa` confirmed above `cut F`. -/
def secondOld (d : Db) (a : ℕ) : Bool := d.facs.any (fun f => f.user == a && f.conf.any (above .F (d.users a)))

def recoveryOld (d : Db) (a : ℕ) : Bool := d.codes.any (fun c => c.1 == a && !c.2) && secondOld d a

/-- Today's proof of an address that had a password (`markVerified`, `signup` false, with the credential cut): the password deleted,
`credentials_changed_at` stamped (its floor puts every key and link at or below it and the credential cut deletes them:
`Offboard.cut_ends_all`), every token revoked, the open codes deleted. -/
def proofOld (d : Db) (a σ : ℕ) : Db :=
  { d with
    users := Function.update d.users a { d.users a with cca := some σ }
    pwd := d.pwd.filter (· != a)
    toks := d.toks.map (fun x => if x.user == a then { x with revoked := true } else x)
    keys := d.keys.map (fun k => if k.user == a then { k with del := true } else k)
    links := d.links.map (fun l => if l.user == a then { l with del := true } else l)
    otps := d.otps.filter (· != a) }

/-- The same, and in the same transaction the factor cleared: its rows (pending or confirmed), its recovery
codes and `mfa_confirmed_at`. -/
def proofNew (d : Db) (a σ : ℕ) : Db :=
  { proofOld d a σ with
    users := Function.update d.users a { d.users a with cca := some σ, mfaAt := none }
    facs := d.facs.filter (·.user != a)
    codes := d.codes.filter (·.1 != a) }

/-- D239: the clears of the proof cover every class of `holds` (a coverage check, true by construction of `proofNew`),
and no recovery code, factor row or open code of the user is left at its commit. A confirm racing the proof is not an
event of this snapshot (Go-must 8). -/
theorem proofNew_clears_holds (d : Db) (a σ now idle : ℕ) :
    holds now idle (proofNew d a σ) a = false ∧ recoveryOk (proofNew d a σ) a = false ∧
      secondOld (proofNew d a σ) a = false ∧ (proofNew d a σ).codes.all (·.1 != a) = true ∧
      (proofNew d a σ).facs.all (·.user != a) = true ∧ (proofNew d a σ).otps.all (· != a) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [holds, Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [proofNew, proofOld]
    · simp [proofNew, factorOn]
    · rw [List.any_eq_false]; intro x hx
      simp only [proofNew, proofOld, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      by_cases hy : y.user = a <;> simp [hy, live]
    · rw [List.any_eq_false]; intro x hx
      simp only [proofNew, proofOld, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      by_cases hy : y.user = a <;> simp [hy, keyLive]
    · rw [List.any_eq_false]; intro x hx
      simp only [proofNew, proofOld, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      by_cases hy : y.user = a <;> simp [hy]
  · simp [recoveryOk, proofNew, List.any_eq_false]
  · simp only [secondOld, proofNew, List.any_eq_false, List.mem_filter, bne_iff_ne]
    intro x hx; simp_all
  · simp [proofNew, List.all_eq_true]
  · simp [proofNew, List.all_eq_true]
  · simp [proofNew, proofOld, List.all_eq_true]

/-- Control (today's `markVerified`): a pre-hijacker's password, confirmed factor and unused recovery code; after the
owner's proof the password is gone, and the factor is still on: the login asks its second step and the code passes. -/
def dHijack : Db :=
  { dEmpty with
    users := fun u => if u = 1 then ({ mfaAt := some 5 } : U) else ({} : U)
    pwd := [1]
    facs := [⟨1, some 5⟩]
    codes := [(1, false)] }

theorem proof_keeps_factor :
    holds 20 5 dHijack 1 = true ∧ holds 20 5 (proofOld dHijack 1 9) 1 = true ∧
      secondOld (proofOld dHijack 1 9) 1 = true ∧ recoveryOld (proofOld dHijack 1 9) 1 = true ∧
      holds 20 5 (proofNew dHijack 1 9) 1 = false := by
  decide

/-- The writes of the factor (F11): a confirm writes the one copy and is refused at or below `cut F`; a factor reset
raises `factors_reset_at` and clears the copy (`identity.mark_floor`); a removal and a proof clear it. -/
inductive FEv | confirm (τ : ℕ) | reset (t : ℕ) | remove | proof

def fstep : U → FEv → U
  | u, .confirm τ => if above .F u τ then { u with mfaAt := some τ } else u
  | u, .reset t => { u with fra := some (max (u.fra.getD 0) t), mfaAt := none }
  | u, .remove => { u with mfaAt := none }
  | u, .proof => { u with mfaAt := none }

/-- The raw column is "factor on": what a row of `session` reads (`mfa_confirmed_at IS NOT NULL`) is `factorOn`. -/
def ColOk (u : U) : Prop := u.mfaAt.isSome = factorOn u

/-- With one copy on `user` and the confirm refused at or below `cut F`, in every reachable state the
column is exactly "factor on": a row of `session`, the second step, the recovery codes and the owner check read one
fact. -/
theorem factor_column_exact : ∀ (u : U), ColOk u → ∀ es : List FEv, ColOk (es.foldl fstep u)
  | _, h, [] => h
  | u, h, e :: es => by
    refine factor_column_exact _ ?_ es
    cases e with
    | confirm τ =>
      simp only [fstep]
      split_ifs with ha
      · simp only [ColOk, factorOn, Option.isSome_some]; exact ha.symm
      · exact h
    | reset t => simp [ColOk, fstep, factorOn]
    | remove => simp [ColOk, fstep, factorOn]
    | proof => simp [ColOk, fstep, factorOn]

/-- Today's confirm: both copies, whatever the stamp (the factor row's `created_at` is above the cut). -/
def confirmOld (d : Db) (a τ : ℕ) : Db :=
  { d with
    users := Function.update d.users a { d.users a with mfaAt := some τ }
    facs := d.facs.map (fun f => if f.user == a then { f with conf := some τ } else f) }

def dReset : Db :=
  { dEmpty with
    users := fun _ => ({ fra := some 10 } : U)
    pwd := [1]
    facs := [⟨1, none⟩] }

/-- Control (today's confirm): after a factor reset at 10, a pending row made after it (its `created_at` above 10, which
`Fac` does not carry: mfa.go:228 checks it) is confirmed with a stamp 8 from a clock behind the enrolling one's, and
commits. The column
`users.mfa_confirmed_at` says on (a row of `session` and the owner check read it so), `identity.mfa` says off at the
second step: the person was told the factor is on and logs in with the password alone. The one copy with the refusal
writes nothing. -/
theorem lagging_confirm_splits :
    ((confirmOld dReset 1 8).users 1).mfaAt.isSome = true ∧ factorOn ((confirmOld dReset 1 8).users 1) = false ∧
      secondOld (confirmOld dReset 1 8) 1 = false ∧ fstep { fra := some 10 } (.confirm 8) = { fra := some 10 } := by
  decide

/-- The one copy is Offboard's factor: with `factors_reset_at` read as `0` when NULL, `factorOn` is `facLive`, so
`Offboard.factor_reset_is_credential_change` and `factor_after_reset_lives` are laws of it. -/
theorem factorOn_is_facLive (s : Offboard.OSt) (a : Tokens.Actor) (u : U) (hF : s.fra a = u.fra.getD 0)
    (hf : s.fac a = u.mfaAt) (hpos : ∀ c, u.mfaAt = some c → 0 < c) : factorOn u = Offboard.facLive s a := by
  unfold factorOn Offboard.facLive
  rw [hf]
  cases hm : u.mfaAt with
  | none => rfl
  | some c =>
    simp only [above_eq, raw, hF]
    cases u.fra <;> simp [sqlAbove, hpos c hm]

/-! ## The factor set: TOTP and passkeys, `factor_on_set`

The rule: "`factor_on_set` (a factor set; the copy is the max; removing one of two leaves it on)".

With passkeys a user's second factors are a SET: the TOTP row of `identity.mfa` (at most one confirmed) and any number
of rows of `identity.passkey`. F11's one copy `users.mfa_confirmed_at` stays the only thing every reader reads
(`factorOn`, a row of `session`, the second step, the owner check); it becomes a fold over the set, recomputed in every
transaction that writes a factor row or a mark of the user (the trigger `mfa_summary` and `identity.mark_floor`, one SQL
function `factor_copy(user)`).

The model. `Fct` is a factor row: kind, user, `confirmed_at` (`conf`; a passkey's is its `created_at`: its registration
confirms it; `none` is a pending TOTP enrolment), deleted. A TOTP lives above `cut F`, as today. A passkey also logs in
ALONE (it is a sign-in credential, as a link), so it lives above `cut K` (`credentials_changed_at` and
`factors_reset_at`): a factor reset, a proof of the address and the credential cut end it, as they end a key and a
link (`fCut`). `copyOf` is the copy: the largest confirmation of the user's live factors, NULL when none. `withCopy`
writes it into the user row.

Laws.
- `factor_on_set`: the column written by `factor_copy` reads "a factor of the set is live" through the one function
  `factorOn` (so every F11 reader reads the set), the copy is the max of the live confirmations, and it is one of them.
  `above_K_F` is the step that makes a live passkey count under `cut F`.
- `remove_one_of_two`: removing one live factor of two (a passkey DELETE or `remove_factor`) leaves the factor on, with
  the copy recomputed. Control `clear_on_remove_breaks` (today's `fstep .remove`: a removal clears the column): with a
  TOTP and a passkey, removing the TOTP turns the factor off while the passkey is live, so the password alone logs in.
- `reset_ends_factors`: a factor reset whose floor reads EVERY factor stamp of the user (`issued_max` over the set) ends
  every factor at its commit. Control `floor_without_passkeys` (today's floor reads the TOTP's stamp only,
  `Offboard.issuedMax`'s `fac`): a passkey stamped by a replica ahead of the reset's `now()` survives it.
- `cut_covers_passkey`: a credential cut (`credentials_changed_at`, with the same floor) ends every passkey of the user.
  Control `passkey_under_cutF_survives`: a passkey judged under `cut F` (a factor only) survives the proof of an
  address, so a pre-hijacker's passkey logs in after the owner's proof.
- `holds_covers_passkey`: a live passkey makes `holds_credential` true, through the column (no new class in `holds`).
  `proof_clears_set`: the proof of an address with the user's factor rows deleted (TOTP and passkeys) leaves nothing
  that holds (`proofNew_clears_holds` with the set).

What it does NOT say. The set's writes as a trace: the copy is recomputed by every writer (`withCopy` after each
write) BY DESIGN, so the column's exactness is the definition of the recompute, and its content is the coverage of the
writers (Go-must PK-2): a writer that skips the recompute is the control's shape. A pending TOTP row (`conf = none`)
never counts. The ceremonies and the write check are `Passkey`'s.
-/

/-- The kinds of a second factor. -/
inductive FKind | totp | passkey
  deriving DecidableEq, Repr

/-- The cut a factor lives above: the TOTP `cut F` (a second factor only); a passkey, which also logs in alone,
`cut K`, as a key and a link. -/
def fCut : FKind → Cut
  | .totp => .F
  | .passkey => .K

/-- A row of the factor set: `identity.mfa` (TOTP) or `identity.passkey`. -/
structure Fct where
  id : ℕ
  user : ℕ
  kind : FKind
  /-- `confirmed_at` (a passkey: its `created_at`); `none`: a pending enrolment. -/
  conf : Option ℕ
  /-- deleted -/
  del : Bool := false
  deriving DecidableEq, Repr

/-- A factor is live under the cut map `k`: not deleted, confirmed above its cut. -/
def fLiveBy (k : FKind → Cut) (u : U) (f : Fct) : Bool := !f.del && f.conf.any (above (k f.kind) u)

/-- THE live factor (the cut map `fCut`). -/
def fLive (u : U) (f : Fct) : Bool := fLiveBy fCut u f

/-- THE "a second factor is on", over the set. -/
def factorOnSet (u : U) (fs : List Fct) (a : ℕ) : Bool := fs.any (fun f => f.user == a && fLive u f)

/-- The confirmations of the user's live factors. -/
def liveConfs (u : U) (fs : List Fct) (a : ℕ) : List ℕ :=
  (fs.filter (fun f => f.user == a && fLive u f)).filterMap (·.conf)

/-- The copy `factor_copy(user)`: the largest confirmation of a live factor, NULL when none. -/
def copyOf (u : U) (fs : List Fct) (a : ℕ) : Option ℕ := (liveConfs u fs a).max?

/-- The user row with the copy written into `mfa_confirmed_at`. -/
def withCopy (u : U) (fs : List Fct) (a : ℕ) : U := { u with mfaAt := copyOf u fs a }

theorem above_withMfa (k : Cut) (u : U) (m : Option ℕ) (x : ℕ) : above k { u with mfaAt := m } x = above k u x := by
  cases k <;> rfl

/-- `cut K` is at least `cut F`: a row above `cut K` is above `cut F`. -/
theorem above_K_F {u : U} {x : ℕ} (h : above .K u x = true) : above .F u x = true := by
  rw [above_eq] at h ⊢
  simp only [raw] at h ⊢
  cases hc : u.cca <;> cases hf : u.fra <;> simp_all [greatest, sqlAbove, max_lt_iff]

theorem fLive_F {u : U} {f : Fct} (h : fLive u f = true) : ∃ c, f.conf = some c ∧ above .F u c = true := by
  simp only [fLive, fLiveBy, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨-, h⟩ := h
  cases hc : f.conf with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only [Option.any_some] at h
    refine ⟨c, rfl, ?_⟩
    cases hk : f.kind <;> simp only [hk, fCut] at h
    · exact h
    · exact above_K_F h

theorem mem_liveConfs {u : U} {fs : List Fct} {a c : ℕ} :
    c ∈ liveConfs u fs a ↔ ∃ f ∈ fs, f.user = a ∧ fLive u f = true ∧ f.conf = some c := by
  unfold liveConfs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, hc⟩
    rw [List.mem_filter] at hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    exact ⟨f, hf.1, hf.2.1, hf.2.2, hc⟩
  · rintro ⟨f, hf, hu, hl, hc⟩
    exact ⟨f, List.mem_filter.2 ⟨hf, by simp [hu, hl]⟩, hc⟩

theorem factorOnSet_iff {u : U} {fs : List Fct} {a : ℕ} :
    factorOnSet u fs a = true ↔ ∃ f ∈ fs, f.user = a ∧ fLive u f = true := by
  simp [factorOnSet, List.any_eq_true]

/-- `factor_on_set`: with the copy written by `factor_copy`, the one function `factorOn` reads
"a factor of the set is live" (so a row of `session`, the second step, the owner check and `markFactor` read the set);
the copy is at least every live confirmation, and it is one of them (the max). -/
theorem factor_on_set (u : U) (fs : List Fct) (a : ℕ) :
    factorOn (withCopy u fs a) = factorOnSet u fs a ∧
    (∀ f ∈ fs, f.user = a → fLive u f = true → ∀ c, f.conf = some c → ∃ m, copyOf u fs a = some m ∧ c ≤ m) ∧
    (∀ m, copyOf u fs a = some m → ∃ f ∈ fs, f.user = a ∧ fLive u f = true ∧ f.conf = some m) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hm : copyOf u fs a with
    | none =>
      have hn : liveConfs u fs a = [] := List.max?_eq_none_iff.1 hm
      simp only [factorOn, withCopy, hm]
      symm
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨f, hf, hu, hl⟩ := factorOnSet_iff.1 h
      obtain ⟨c, hc, -⟩ := fLive_F hl
      have := mem_liveConfs.2 ⟨f, hf, hu, hl, hc⟩
      rw [hn] at this
      simp at this
    | some m =>
      obtain ⟨hmem, -⟩ := List.max?_eq_some_iff.1 hm
      obtain ⟨f, hf, hu, hl, hc⟩ := mem_liveConfs.1 hmem
      obtain ⟨c, hc', hab⟩ := fLive_F hl
      rw [hc] at hc'
      cases hc'
      simp only [factorOn, withCopy, hm, above_withMfa]
      rw [hab]
      exact (factorOnSet_iff.2 ⟨f, hf, hu, hl⟩).symm
  · intro f hf hu hl c hc
    have hmem := mem_liveConfs.2 ⟨f, hf, hu, hl, hc⟩
    cases hm : copyOf u fs a with
    | none =>
      have hn : liveConfs u fs a = [] := List.max?_eq_none_iff.1 hm
      rw [hn] at hmem
      simp at hmem
    | some m => exact ⟨m, rfl, (List.max?_eq_some_iff.1 hm).2 c hmem⟩
  · intro m hm
    exact mem_liveConfs.1 (List.max?_eq_some_iff.1 hm).1

/-- A removal by id (a passkey DELETE, `remove_factor` on the TOTP's row). -/
def removeF (fs : List Fct) (i : ℕ) : List Fct := fs.map (fun f => if f.id == i then { f with del := true } else f)

/-- Removing one live factor of two leaves the factor on, the copy recomputed. -/
theorem remove_one_of_two {u : U} {fs : List Fct} {a : ℕ} {f g : Fct} (hg : g ∈ fs) (hgu : g.user = a)
    (hgl : fLive u g = true) (hne : g.id ≠ f.id) :
    factorOnSet u (removeF fs f.id) a = true ∧ factorOn (withCopy u (removeF fs f.id) a) = true := by
  have hg' : g ∈ removeF fs f.id := List.mem_map.2 ⟨g, hg, by simp [hne]⟩
  have h : factorOnSet u (removeF fs f.id) a = true := factorOnSet_iff.2 ⟨g, hg', hgu, hgl⟩
  exact ⟨h, (factor_on_set u _ a).1.trans h⟩

def fsTwo : List Fct := [⟨1, 1, .totp, some 5, false⟩, ⟨2, 1, .passkey, some 6, false⟩]

/-- Control (today's `fstep .remove`, which clears the column on a removal): user 1 has a TOTP (confirmed 5) and a
passkey (6); `remove_factor` on the TOTP clears `mfa_confirmed_at`, so `factorOn` is false and the password alone logs
in, while the passkey is live; the recompute keeps it on. -/
theorem clear_on_remove_breaks :
    factorOn (withCopy {} fsTwo 1) = true ∧ factorOn (fstep (withCopy {} fsTwo 1) .remove) = false ∧
      factorOnSet {} (removeF fsTwo 1) 1 = true ∧ factorOn (withCopy {} (removeF fsTwo 1) 1) = true := by
  decide

theorem le_foldr_max {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- The floor of the set: the largest stamp of ANY factor row of the user (`issued_max` over TOTP and passkeys). -/
def fStamp (fs : List Fct) (a : ℕ) : ℕ := ((fs.filter (·.user == a)).filterMap (·.conf)).foldr max 0

theorem le_fStamp {fs : List Fct} {a c : ℕ} {f : Fct} (hf : f ∈ fs) (hu : f.user = a) (hc : f.conf = some c) :
    c ≤ fStamp fs a :=
  le_foldr_max (List.mem_filterMap.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hu]⟩, hc⟩)

/-- A factor reset (`identity.mark_floor`): `factors_reset_at` raised to `greatest(OLD, now(), stamp + 1)`, the
column recomputed (it is NULL: `reset_ends_factors`). -/
def resetU (stamp : ℕ) (u : U) (t : ℕ) : U :=
  { u with fra := some (max (u.fra.getD 0) (max t (stamp + 1))), mfaAt := none }

/-- The credential cut (a proof of the address): `credentials_changed_at` raised the same way. -/
def credU (stamp : ℕ) (u : U) (σ : ℕ) : U := { u with cca := some (max (u.cca.getD 0) (max σ (stamp + 1))) }

theorem not_above_of_fra {u : U} {m x : ℕ} (h : u.fra = some m) (hx : x ≤ m) (k : Cut) : above k u x = false := by
  rw [above_eq]
  cases k <;> simp only [raw] <;> rw [h] <;> cases u.sva <;> cases u.cca <;>
    simp [greatest, sqlAbove, max_lt_iff] <;> omega

theorem not_above_K_of_cca {u : U} {m x : ℕ} (h : u.cca = some m) (hx : x ≤ m) : above .K u x = false := by
  rw [above_eq]
  simp only [raw]
  rw [h]
  cases u.fra <;> simp [greatest, sqlAbove, max_lt_iff] <;> omega

/-- A factor reset whose floor reads every factor stamp of the set ends every factor at its commit: the set is off and
the column NULL. -/
theorem reset_ends_factors (u : U) (fs : List Fct) (a t : ℕ) :
    factorOnSet (resetU (fStamp fs a) u t) fs a = false ∧
      factorOn (withCopy (resetU (fStamp fs a) u t) fs a) = false := by
  have h : factorOnSet (resetU (fStamp fs a) u t) fs a = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨f, hf, hu, hl⟩ := factorOnSet_iff.1 h
    obtain ⟨c, hc, hab⟩ := fLive_F hl
    have hle := le_fStamp hf hu hc
    have := not_above_of_fra (u := resetU (fStamp fs a) u t)
      (m := max (u.fra.getD 0) (max t (fStamp fs a + 1))) (x := c) rfl
      (le_max_of_le_right (le_max_of_le_right (by omega))) .F
    rw [hab] at this
    cases this
  exact ⟨h, (factor_on_set _ fs a).1.trans h⟩

/-- Control (today's floor, the TOTP's stamp only): a passkey stamped 50 by a replica ahead survives a factor reset at
40 whose floor read only the TOTP (stamped 10); the floor over the set ends it. -/
theorem floor_without_passkeys :
    factorOnSet (resetU 10 {} 40) [⟨1, 1, .totp, some 10, false⟩, ⟨2, 1, .passkey, some 50, false⟩] 1 = true ∧
    factorOnSet (resetU (fStamp [⟨1, 1, .totp, some 10, false⟩, ⟨2, 1, .passkey, some 50, false⟩] 1) {} 40)
      [⟨1, 1, .totp, some 10, false⟩, ⟨2, 1, .passkey, some 50, false⟩] 1 = false := by
  decide

/-- A credential cut ends every passkey of the user (a passkey lives above `cut K`). -/
theorem cut_covers_passkey (u : U) (fs : List Fct) (a σ : ℕ) :
    ∀ f ∈ fs, f.user = a → f.kind = .passkey → fLive (credU (fStamp fs a) u σ) f = false := by
  intro f hf hu hk
  rw [Bool.eq_false_iff]
  intro hl
  simp only [fLive, fLiveBy, Bool.and_eq_true, hk, fCut] at hl
  obtain ⟨-, hl⟩ := hl
  cases hc : f.conf with
  | none => simp [hc] at hl
  | some c =>
    rw [hc] at hl
    simp only [Option.any_some] at hl
    have hle := le_fStamp hf hu hc
    rw [not_above_K_of_cca (u := credU (fStamp fs a) u σ) (m := max (u.cca.getD 0) (max σ (fStamp fs a + 1)))
      (x := c) rfl (le_max_of_le_right (le_max_of_le_right (by omega)))] at hl
    cases hl

/-- Control (a passkey judged as a factor only, under `cut F`): a pre-hijacker's passkey (stamped 5) survives the
owner's proof of the address at 9 (`credentials_changed_at`), and logs in; under `cut K` it is dead. -/
theorem passkey_under_cutF_survives :
    fLiveBy (fun _ => .F) (credU 5 {} 9) ⟨2, 1, .passkey, some 5, false⟩ = true ∧
      fLive (credU 5 {} 9) ⟨2, 1, .passkey, some 5, false⟩ = false := by
  decide

/-- `holds_credential` with the set: `holds` reading the column written by `factor_copy`. -/
def holdsSet (now idle : ℕ) (d : Db) (fs : List Fct) (a : ℕ) : Bool :=
  holds now idle { d with users := Function.update d.users a (withCopy (d.users a) fs a) } a

/-- A live passkey makes `holds_credential` true, through the column (no new class in `holds`). -/
theorem holds_covers_passkey {now idle : ℕ} {d : Db} {fs : List Fct} {a : ℕ} {f : Fct} (hf : f ∈ fs)
    (hu : f.user = a) (hl : fLive (d.users a) f = true) : holdsSet now idle d fs a = true := by
  have h1 := (factor_on_set (d.users a) fs a).1
  have h2 : factorOnSet (d.users a) fs a = true := factorOnSet_iff.2 ⟨f, hf, hu, hl⟩
  simp only [holdsSet, holds, Function.update_self, Bool.or_eq_true]
  left; left; left; right
  rw [h1, h2]

/-- The proof of an address with the set: `proofNew`, and every factor row of the user deleted (TOTP and passkeys). -/
def proofSet (d : Db) (fs : List Fct) (a σ : ℕ) : Db × List Fct := (proofNew d a σ, fs.filter (·.user != a))

/-- D239 with passkeys: after the proof nothing of the user holds, and no factor of the set is on. True by
construction of `proofSet`, which deletes the rows; its content is `Passkey` Go-must PK-14 (the proof's deletes). -/
theorem proof_clears_set (d : Db) (fs : List Fct) (a σ now idle : ℕ) :
    holdsSet now idle (proofSet d fs a σ).1 (proofSet d fs a σ).2 a = false ∧
      factorOnSet ((proofSet d fs a σ).1.users a) (proofSet d fs a σ).2 a = false := by
  have hs : factorOnSet ((proofNew d a σ).users a) (fs.filter (·.user != a)) a = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨f, hf, hu, -⟩ := factorOnSet_iff.1 h
    simp [hu] at hf
  have hc : copyOf ((proofNew d a σ).users a) (fs.filter (·.user != a)) a = none := by
    rw [copyOf, List.max?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
    intro c hc
    obtain ⟨f, hf, hu, -⟩ := mem_liveConfs.1 hc
    simp [hu] at hf
  have hw : withCopy ((proofNew d a σ).users a) (fs.filter (·.user != a)) a = (proofNew d a σ).users a := by
    rw [withCopy, hc]
    simp [proofNew]
  refine ⟨?_, hs⟩
  simp only [proofSet, holdsSet]
  rw [hw, Function.update_eq_self]
  exact (proofNew_clears_holds d a σ now idle).1

end Z0laws.IdentityPredicates

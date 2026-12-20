import Mathlib.Tactic
import Z0laws.OAuth
import Z0laws.Session

/-!
# Session records: one stored, immutable `session` per login family

A user's delete: the Hook asks the step-up only while the record's user is live (rule (a)); asking it whatever the
user (option (b)) is a control.

Model. Not a parallel model: the state is `OAuth`'s (`OSt`: the token store of `Tokens`, the clients, codes, grants
and the families hung on a grant, `issued`) plus the `session` records (`recs`): a record's id is its family, with its
user (the edge `user_id`), the `amr` and the instant of the login that issued it (`auth_time`), and whether it is ended
(`deleted_at`); plus the deleted users (`gone`, `users.deleted_at`). Every verifier of this model (`rverify`,
`rsession`) is `Tokens.verify` with the join `u.deleted_at IS NULL`: a token whose row names a deleted user is refused.
An event (`REv`) is one SERIALIZABLE transaction at `t`:
- `o e`: any event of `OAuth` (refresh with its reuse detection, `/revoke`, logout and `end_session` (a revoke),
  reset, mint, register, consent, authorize, redeem, disconnect), served as `OAuth.ostep` serves it; it reads and
  writes no record. Its `login` and `change` are not served there: they are the two events below.
- `login`: refused for a deleted user, in the transaction that issues: `canActSQL` in every issuing INSERT, and (after
  G5e) check A on the edge `session.user_id` (the credential check, `account`, runs in its own transaction before, so a
  delete committed between the two is not refused by it). The issue that opens a login or browser family asks the `session` table (`Session.Tbl`, any table) with the person's principal at age 0, and, allowed, issues the family (`Tokens.stepLogin`) and creates its record in the same
  transaction. A family hung on a grant (a redeem, a mint) gets no record.
- `create`: a `POST /sessions` (or any create of `session` but identity's): the resource's Hook refuses it, since
  `req.Handler` is not identity's.
- `del tok i fresh outer`: the core delete of record `i` by the caller of `tok` (any accepted token), direct or asked
  by another write's Hook (`outer`, `Request.Outer` set), judged as `target` in ops.go judges it (`judge`): a live
  record is found (else 404); the delete answer `may` (else 403); then the Hook's `StepUp(600)`, held until the rows
  allow: a family that is not the caller's own needs a fresh login (else 401) while the record's user is live (rule
  (a): the Hook reads the user raw and live); a refusal of a record outside the get scope `vis` is a 404, as an
  absent id. Allowed, the record is ended and its family revoked (`Tokens.revokeFams`, trigger
  `identity.session_deleted`) in the same transaction. `vis`, `may` are ANY functions of the caller's actor and the
  record, `may` also of whether the record's user is live (`$input.user_live`): the rows in force (the seed `read-own`
  is `own`; `end-own` and `ends-with-user` are `own a r || !live`).
- `udel tok u fresh`: the core delete of user `u` by the caller of `tok`: 404 for a deleted user, the rows of `user`
  (`mayU`, else 403, or 404 for a user outside the get scope `visU`, as `target` hides it); then the user is stored deleted and the cascade of the edge `session.user_id` deletes each live
  record of `u` (`kids`) as the same caller, an inner delete judged by `judge` with the user gone; one refusal is a
  409 `referenced` and nothing changes. Allowed, every such record is ended and its family revoked in the same
  transaction.
- `endOthers tok` (`end_other_sessions_user`): the brake `revokeOthers`. The caller must hold an access token of a
  login family (`bearer()`: not a key, not a family hung on a grant); it revokes the caller's user's other login
  families (`OAuth.oOthersFams`), never a key and never a family hung on a grant, and writes no record (records
  mirror).
- `change tok` (`change_password_user`): the same `bearer()` gate, then `OAuth`'s change, a credential cut: every family of the user but the caller's, keys and families hung on a grant included, and the
  user's unused codes; it writes no record. The password write itself is `Tokens`' and `Otp`'s.
The switches of `RW` are the controls; the real engine is `rstep = rstepW {}`.

Laws.
- `delete_refines_revokeFams`: a judged delete that commits ended a live record `i` and revoked exactly the family `i`
  in its own step: its token effect is `revokeFams [i]`, every row of another family stays, and after any later events
  no token of `i` verifies and no row joins `i`. `ended_family_dead`: in every reachable state, after any later events,
  no token of an ended record's family verifies. Control `revoke_later_leaves_live` (the revoke as a later handler).
- `delete_stepup_after_scope` (the carry-over of `OwnLists.end_only_own`, `end_other_notFound`, `end_stale_refused`
  under the seed): in every reachable state a delete, direct or inner, commits only for the caller's own family or
  a fresh request; an absent id answers 404; a refused delete of a record outside `vis` answers 404 whatever the
  freshness; and every answer equals the one of the Hook that asks the step-up whatever the user (rule (a) changes
  nothing for a live user's record: `live_record_live_user`). Controls `hook_first_oracle` (step-up before the scope
  tells another's session from an absent id), `inner_exempt_breaks` (no step-up for any inner delete: a stale token
  ends a live family through another write's Hook).
- `udel_ignores_fresh`: a user's delete answers and does the same whether the caller's login is fresh or not.
  `unseen_notFound`: under rows whose delete of a live user's record implies get (the seed), a delete of a record
  outside the caller's get scope is 404 and changes nothing, whatever the freshness.
- `user_delete_ends_records`: a user's delete that commits was allowed by the `user` rows, and ended
  every live record of the user, each allowed by the `session` rows for the caller with the user gone, no step-up
  asked, revoking exactly those families; after any later events no record of the user is live, every family of a
  record of theirs is dead, and no token whose row is the user's verifies. Controls `stepup_blocks_user_delete` (option
  (b): a caller that is not fresh gets 409 `referenced`), `no_ends_row_blocks_user_delete` (without `ends-with-user`
  the user's delete is 409), `ends_without_count_opens` (`ends-with-user` with no `user_live` condition lets anyone
  end a live user's session).
- `record_only_by_issue`: every record of a reachable state was made by a `login` event of the run, at the record's
  instant, for its user and amr, which the `session` table allowed with that principal; its family holds an access
  token of that user. Control `outside_create_breaks` (H4: the `issue` row judging a client's create).
- `revokeOthers_keeps_current`: `end_other_sessions`, from an access token of a login family, answers ok, keeps every
  row of the caller's family, every key and every family hung on a grant, changes no record, and refuses forever every
  token of the user's other login families. `change_cuts_all_but_caller`: the password change, from the same
  token, answers ok, keeps the caller's family, changes no record, and refuses forever every token of the user in
  another family, keys and connectors included. `revokeOthers_needs_login`: from a token of a family hung on a grant
  both are 403 and change nothing. `brakes_ignore_rows`: no event but the judged delete reads
  the rows of `session`. Controls `client_caller_ends_logins`, `brake_through_delete_fails_open`.
Witnesses: `record_witness`, `user_delete_witness`, `revokeOthers_witness`, `change_witness` (a reachable run: Alice's
two logins, ChatGPT's family, Bob's login; Bob may delete users).

What it does NOT say. The refresh's re-ask and its refused-refresh revoke (`Session.refresh_cuts`), every issue
path asking (`Session.every_issue_asked`): `login` here is that ask. That a family hung on a grant never shares a
record's id (a Go test: no record for a client family; the model makes records only at `login`). The mirror of
`expires_at` and the hot fields (`last_used_at`, `amr`: Generated, written with the token rows): no law reads them.
Who may delete whom: the rows (`vis`, `may`, `mayU`) are any; `OwnLists` holds for the seed. A stolen fresh token
racing a revoke (`dead_token_writes_nothing`) is not modelled. The pages' CSRF, the route table, OpenAPI. Of
a user's delete: only the session records' cascade; the other kids (links, keys, grants, a machine's restrict edge)
and the cascade's depth bound are `Reference.cascade_is_chain`, and a key's or grant's own revoke is not modelled (their
tokens are refused here by the join alone). The `OAuth` events (`.o e`) are served by `OAuth.ostep`, whose own checks do
not read `gone` (Go's `rotateSQL`, `redeemSQL` do): in the model a deleted user's token can still register a client
or consent through `.o e`, which only the Go's join stops; no law here reads what such an event does, and every row
it makes for that user is refused by the join. The last clause of `user_delete_ends_records` (no token of the user
verifies) holds by the definition of `rverify` and `gone_run`: it records the join, not an effect of the delete; the
families hung on the user's grants are not revoked here (`user_delete_witness`: `gA`'s row still verifies under bare
`verify`). `vis` cannot read the user's liveness: a get row of `session` that reads it (an `$input`) is outside the
model; the seed's `read-own` does not.

The world the Go must make true (the test list of G3 step 2):
1. The delete of a session ends the record and revokes `identity.token` rows of that family (`revoked_at`) in the
   SAME transaction: the trigger `identity.session_deleted` (a copy of `grant_ended`), never an outbox handler.
   Test: after `DELETE /sessions/{id}` commits, a token of that family is 401 at once; a forced failure of the
   trigger rolls the delete back.
2. `Verify` reads the token rows only and never the session row; `Session` is Immutable: no update, no restore
   (a restore is refused). Test: `POST /sessions/{id}/restore` and a PATCH are refused; the token stays refused.
3. Order of the delete (`target`): 404 for an absent id, and for any refusal of a record the caller cannot get (the
   seed: another person's), whatever the freshness (a delete the rows allow commits even then: `vis` only hides a
   refusal); then the rows' answer (403); then the Hook's `StepUp(600)` (401 with `max_age`) for a
   family other than the caller's `sid` on a login older than 10 minutes; the caller's own family needs no fresh login.
   The Hook's error is remapped to 404 on an unseen target as any Hook refusal. Tests: stale + another's id = 404 =
   absent id; stale + own other family = 401; stale + own current = 204; fresh + own other = 204.
4. Every login or browser family is issued in a `z0.Do(AsHandler(identity))` that asks the `session` table with the
   person's principal (`askSession`, unchanged) and creates the record (`Tx.Create("session")`, id = family, user,
   `auth_time`) in the same transaction; a refused ask creates neither. The record's `user` is the family's actor.
5. The Hook of `session` refuses every create whose `req.Handler` is not identity (`keys.go:139` pattern); `Only` is
   off, so the rows keep judging the person's question. Test: `POST /sessions` by a person, an agent and another
   module, with the seed's `issue` row allowing every create: refused, no record.
6. `end_other_sessions` and `change_password` call ONE `revokeOthers`: it needs an access token of a login family
   (`bearer()`: a key or a client's token is 403 and nothing changes), and revokes the token rows of the user's other
   login families, never a key, never a family hung on a grant, never the caller's `sid` family; it writes no session
   record. `change_password` adds, in its transaction, `revokeClientTokens` (every token an application holds, a code
   too) and `cutRows` (the keys, grants, links). Tests: after `end_other_sessions` the current token and a connector's
   token verify, the other session's token is 401; after `change_password` the current token verifies and the other
   session's, the key's and the connector's are 401 (`TestPasswordChange`,
   `TestAPasswordChangeEndsTheGrantsAndSoTheApplicationsTokens`); a connector's token calling either is 403.
7. The brakes (reuse detection, a refused refresh, logout, `end_session`, `end_other_sessions`, the password change)
   revoke token rows directly and never run a judged delete: a deny row on `delete` of `session` stops none of them.
   Test: with a deny row on the session delete, a reuse, a logout and `end_other_sessions` still revoke.
8. Delete vs refresh of the same family: one wins (`Tokens.refresh_after_revoke_writes_nothing`: the rotation's
   UPDATE keeps `revoked_at IS NULL`).
9. A user's delete: `session.user_id` is an edge `Immutable().Cascade()` to `user`; the Hook of `session`
   asks no step-up of a delete whose record's user is not live, read raw in the write's transaction
   (`z0.ReaderFrom(ctx).Get("user", ...)`, after the user's delete is stored), and never keys it on `Request.Outer`;
   for a live user's record it answers as before. The row `ends-with-user` (`$input.user_live` = 0) in sessionSeed.
   Every verifier keeps `u.deleted_at IS NULL` (tokens.go selAccess, selKey; session.go rotateSQL; browser.go; the
   redeem), the Hook of `user` refuses a restore, `user` has no delete path but core's `OpDelete`, and a login of a
   deleted user makes no record in the issuing transaction (`canActSQL` in the issuing INSERT, check A on
   `session.user_id`), whatever its credential check read before. Tests: T13 `TestALoginOfADeletedUserMakesNoRecord`
   (a user deleted after the password check and before the issue: no token row, no session record, the answer is
   `errCannotAct`'s; and a module-path create of a `session` naming a deleted user is refused, `unknown_reference`); T5 `TestAUsersDeleteEndsWhatIsTheirs` (an admin's not-fresh OAuth client token deletes Ann: 204,
   every record ended, an outbox row each, every token of hers 401; red without the Hook change: 409); T6
   `TestEndsWithUserOpensNothingWhileTheUserLives` (Bob's delete of Ann's session while she lives: 404, still live);
   `TestTheSessionDeleteAnswersInTheLawsOrder` (unchanged answers for a live user's record).
-/

namespace Z0laws.Session

open Z0laws.Tokens hiding Kind Event step run st0 Weak
open Z0laws.OAuth hiding Weak

/-- A session record: id = the family, the user, the `amr` and instant (`auth_time`) of its login, ended. -/
structure Rec where
  fam : Family
  user : Uuid
  amr : List Mfa.Amr
  iat : Time
  ended : Bool
  deriving DecidableEq

/-- The parameters: `OAuth`'s, the `session` table in force (`Tbl`), the user's id and kind as the table reads them,
the rows of the `session` resource: the get scope `vis` and the delete answer `may` of an actor on a record, `may`
also reading whether the record's user is live (the input `user_live` of `ends-with-user`, a count of live users), and
the rows of `user`: the get scope `visU` and the delete answer `mayU` of an actor on a user. -/
structure REnv where
  E : OAuth.Env
  tbl : Tbl
  uid : Uuid → Mfa.User
  kd : Mfa.User → Mfa.Kind
  vis : Actor → Rec → Bool
  may : Actor → Rec → Bool → Bool
  visU : Actor → Uuid → Bool
  mayU : Actor → Uuid → Bool

/-- The state: `OAuth`'s, the records and the deleted users (`users.deleted_at`). -/
structure RSt where
  o : OSt
  recs : List Rec
  gone : List Uuid

inductive REv
  | o (e : OAuth.Ev)
  | login (u : Uuid) (amr : List Mfa.Amr) (sc : List Scope) (au : List Aud) (ba br : Token)
  | create (tok : Token) (r : Rec)
  | del (tok : Token) (i : Family) (fresh outer : Bool)
  | endOthers (tok : Token)
  | change (tok : Token)
  | udel (tok : Token) (u : Uuid) (fresh : Bool)

inductive Ans | ok | refused | notFound | forbidden | stepUp | unauth | referenced
  deriving DecidableEq, Repr

/-- Weakenings, each a control. -/
structure RW where
  revokeLater : Bool := false
  anyCreate : Bool := false
  hookFirst : Bool := false
  anyCaller : Bool := false
  brakeJudged : Bool := false
  stepUpGone : Bool := false
  outerExempt : Bool := false

@[simp] theorem rw0_revokeLater : ({} : RW).revokeLater = false := rfl
@[simp] theorem rw0_anyCreate : ({} : RW).anyCreate = false := rfl
@[simp] theorem rw0_hookFirst : ({} : RW).hookFirst = false := rfl
@[simp] theorem rw0_anyCaller : ({} : RW).anyCaller = false := rfl
@[simp] theorem rw0_brakeJudged : ({} : RW).brakeJudged = false := rfl
@[simp] theorem rw0_stepUpGone : ({} : RW).stepUpGone = false := rfl
@[simp] theorem rw0_outerExempt : ({} : RW).outerExempt = false := rfl

/-- The principal the `session` table is asked about at a login: the user, its kind, the login's amr, age 0. -/
def spOf (R : REnv) (u : Uuid) (amr : List Mfa.Amr) : SP := ⟨some (R.uid u), R.kd (R.uid u), some amr, some 0⟩

def endIn (fs : List Family) (r : Rec) : Rec := if r.fam ∈ fs then { r with ended := true } else r

def liveRec (s : RSt) (i : Family) : Option Rec := s.recs.find? fun r => decide (r.fam = i) && !r.ended

/-- The user is not deleted (`u.deleted_at IS NULL`). -/
def userLive (s : RSt) (u : Uuid) : Bool := !decide (u ∈ s.gone)

/-- The actor is not a deleted user's. -/
def actorLive (s : RSt) (a : Actor) : Bool := !s.gone.any fun u => decide (userActor u = a)

/-- Every verifier of the module: `Tokens.verify`, and the token's user not deleted (the `JOIN users u ... AND
u.deleted_at IS NULL` of `selAccess`, `selKey`, the browser's). -/
def rverify (R : REnv) (s : RSt) (t : Time) (tok : Token) (a : Aud) : Option Row :=
  (verify R.E.H s.o.tok t tok a).filter fun z => actorLive s z.actor

/-- `OAuth.session` (a verified access token) through the same join. -/
def rsession (R : REnv) (s : RSt) (t : Time) (tok : Token) : Option Row :=
  (OAuth.session R.E s.o t tok).filter fun z => actorLive s z.actor

/-- The caller's family is a login family: not hung on a grant (`bearer()`). -/
def loginFam (s : OSt) (m : Row) : Bool := !s.issued.any fun x => decide (x.fam = m.family)

/-- The live records of user `u`: what the cascade of a user's delete deletes. -/
def kids (s : RSt) (u : Uuid) : List Rec := s.recs.filter fun r => decide (r.user = u) && !r.ended

/-- Whether the Hook asks the step-up of a delete of `r` (another family, not fresh): rule (a), only while the
record's user is live (the Hook reads the user raw and live). `stepUpGone` is (b), always; `outerExempt` skips it for
every inner delete (`Request.Outer` set) instead. -/
def stepAsked (w : RW) (s : RSt) (r : Rec) (outer : Bool) : Bool :=
  if w.outerExempt then !outer else w.stepUpGone || userLive s r.user

/-- The core delete of the live record `r` by the caller row `m` (`target` in ops.go): the rows (`may`, with the
record's user live or not), then the Hook's step-up, held until the rows allow; a refusal of a record the caller cannot
get (`vis`) is a 404, as an absent id. `outer`: the delete is asked by another write (a Hook's Writer, a cascade). -/
def judge (w : RW) (R : REnv) (s : RSt) (m : Row) (r : Rec) (fresh outer : Bool) : Ans :=
  if w.hookFirst && decide (r.fam ≠ m.family) && !fresh then .stepUp
  else if !R.may m.actor r (userLive s r.user) then (if R.vis m.actor r then .forbidden else .notFound)
  else if decide (r.fam ≠ m.family) && !fresh && stepAsked w s r outer then
    (if R.vis m.actor r then .stepUp else .notFound)
  else .ok

/-- The `OAuth` events served as they are; a login and a change are this model's own events. -/
def served : OAuth.Ev → Bool
  | .base (.login ..) => false
  | .base (.change _) => false
  | _ => true

/-- `end_other_sessions`: the brake `revokeOthers`. -/
def brake (w : RW) (R : REnv) (s : RSt) (t : Time) (tok : Token) : RSt × Ans :=
  match rsession R s t tok with
  | none => (s, .unauth)
  | some m =>
    if w.anyCaller || loginFam s.o m then
      if w.brakeJudged then
        let fs := (s.recs.filter fun r =>
          decide (userActor r.user = m.actor) && decide (r.fam ≠ m.family) && R.may m.actor r (userLive s r.user)).map
          (·.fam)
        (⟨revokeO s.o fs t, s.recs.map (endIn fs), s.gone⟩, .ok)
      else (⟨revokeO s.o (oOthersFams s.o m) t, s.recs, s.gone⟩, .ok)
    else (s, .forbidden)

def rstepW (w : RW) (R : REnv) (s : RSt) (t : Time) : REv → RSt × Ans
  | .o e =>
    if served e then ({ s with o := (ostep R.E s.o t e).1 }, if (ostep R.E s.o t e).2 then .ok else .refused)
    else (s, .refused)
  | .login u amr sc au ba br =>
    if decide (u ∈ s.gone) then (s, .refused)
    else if R.tbl t (spOf R u amr) = some true then
      if (ostep R.E s.o t (.base (.login u sc au ba br))).2 then
        (⟨(ostep R.E s.o t (.base (.login u sc au ba br))).1, s.recs ++ [⟨s.o.tok.nextFam, u, amr, t, false⟩], s.gone⟩,
          .ok)
      else (s, .refused)
    else (s, .forbidden)
  | .create _ r => if w.anyCreate then ({ s with recs := s.recs ++ [r] }, .ok) else (s, .refused)
  | .del tok i fresh outer =>
    match rverify R s t tok R.E.c.api with
    | none => (s, .unauth)
    | some m =>
      match liveRec s i with
      | none => (s, .notFound)
      | some r =>
        if judge w R s m r fresh outer = .ok then
          (⟨if w.revokeLater then s.o else revokeO s.o [i] t, s.recs.map (endIn [i]), s.gone⟩, .ok)
        else (s, judge w R s m r fresh outer)
  | .endOthers tok => brake w R s t tok
  | .change tok =>
    match rsession R s t tok with
    | none => (s, .unauth)
    | some m =>
      if w.anyCaller || loginFam s.o m then
        ({ s with o := (ostep R.E s.o t (.base (.change tok))).1 }, if (ostep R.E s.o t (.base (.change tok))).2 then .ok else .refused)
      else (s, .forbidden)
  | .udel tok u fresh =>
    match rverify R s t tok R.E.c.api with
    | none => (s, .unauth)
    | some m =>
      if decide (u ∈ s.gone) then (s, .notFound)
      else if !R.mayU m.actor u then (s, if R.visU m.actor u then .forbidden else .notFound)
      else if (kids s u).all (fun r => judge w R { s with gone := u :: s.gone } m r fresh true = .ok) then
        (⟨revokeO s.o ((kids s u).map (·.fam)) t, s.recs.map (endIn ((kids s u).map (·.fam))), u :: s.gone⟩, .ok)
      else (s, .referenced)

def rstep (R : REnv) := rstepW {} R

def rrunW (w : RW) (R : REnv) : RSt → List (Time × REv) → RSt
  | s, [] => s
  | s, (t, e) :: es => rrunW w R (rstepW w R s t e).1 es

def rrun (R : REnv) := rrunW {} R

def rs0 : RSt := ⟨ost0, [], []⟩

/-! ## The invariant -/

structure RInv (R : REnv) (s : RSt) : Prop where
  o : OInv R.E s.o
  asked : ∀ r ∈ s.recs, R.tbl r.iat (spOf R r.user r.amr) = some true
  owned : ∀ r ∈ s.recs, ∃ z ∈ s.o.tok.rows, z.family = r.fam ∧ z.actor = userActor r.user ∧ z.kind = .access
  dead : ∀ r ∈ s.recs, r.ended = true → Dead [r.fam] s.o.tok
  goneEnded : ∀ r ∈ s.recs, r.user ∈ s.gone → r.ended = true

theorem persist_row {c : Conf} {H : Token → Digest} {s s' : St} (m : Moves c H s s') {z : Row} (hz : z ∈ s.rows) :
    ∃ z' ∈ s'.rows, z'.digest = z.digest ∧ z'.family = z.family ∧ z'.actor = z.actor ∧ z'.kind = z.kind := by
  cases m with
  | same => exact ⟨z, hz, rfl, rfl, rfl, rfl⟩
  | touch f hf => exact ⟨f z, List.mem_map.2 ⟨z, hz, rfl⟩, hf.digest z, hf.family z, hf.actor z, hf.kind z⟩
  | add ns _ _ _ => exact ⟨z, List.mem_append_left _ hz, rfl, rfl, rfl, rfl⟩
  | rot r x y t =>
    have hf := keeps_markUsed r.digest t
    exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩), hf.digest z, hf.family z, hf.actor z, hf.kind z⟩

theorem dead_sub {fs gs : List Family} {s : St} (h : ∀ f ∈ gs, f ∈ fs) (hd : Dead fs s) : Dead gs s :=
  ⟨fun f hf => hd.1 f (h f hf), fun z hz hzf => hd.2 z hz (h _ hzf)⟩

theorem rinv_moves {R : REnv} {s : RSt} (hs : RInv R s) {o' : OSt} (ho : OInv R.E o')
    (m : Moves R.E.c R.E.H s.o.tok o'.tok) : RInv R ⟨o', s.recs, s.gone⟩ where
  o := ho
  asked := hs.asked
  owned := fun r hr => by
    obtain ⟨z, hz, h1, h2, h3⟩ := hs.owned r hr
    obtain ⟨z', hz', -, e1, e2, e3⟩ := persist_row m hz
    exact ⟨z', hz', e1.trans h1, e2.trans h2, e3.trans h3⟩
  dead := fun r hr he => (dead_moves (hs.dead r hr he) m).1
  goneEnded := hs.goneEnded

theorem endIn_spec (fs : List Family) (r : Rec) :
    (endIn fs r).fam = r.fam ∧ (endIn fs r).user = r.user ∧ (endIn fs r).amr = r.amr ∧ (endIn fs r).iat = r.iat ∧
      ((endIn fs r).ended = true → r.ended = true ∨ r.fam ∈ fs) := by
  unfold endIn; split_ifs with h <;> simp_all

theorem endIn_ended {fs : List Family} {r : Rec} (h : r.ended = true ∨ r.fam ∈ fs) : (endIn fs r).ended = true := by
  unfold endIn; split_ifs with h' <;> simp_all

theorem rinv_revoke {R : REnv} {s : RSt} (hs : RInv R s) {fs : List Family} (hf : ∀ f ∈ fs, f < s.o.tok.nextFam)
    (t : Time) {recs' : List Rec} {gone' : List Uuid}
    (hr : ∀ r' ∈ recs', ∃ r ∈ s.recs, r'.fam = r.fam ∧ r'.user = r.user ∧ r'.amr = r.amr ∧ r'.iat = r.iat ∧
      (r'.ended = true → r.ended = true ∨ r.fam ∈ fs))
    (hg : ∀ r ∈ recs', r.user ∈ gone' → r.ended = true) :
    RInv R ⟨revokeO s.o fs t, recs', gone'⟩ ∧ Moves R.E.c R.E.H s.o.tok (revokeO s.o fs t).tok := by
  have m : Moves R.E.c R.E.H s.o.tok (revokeO s.o fs t).tok := Moves.touch _ (keeps_revokeIn fs t)
  have ho : OInv R.E (revokeO s.o fs t) := oinv_tok hs.o m rfl rfl rfl rfl rfl
  have h1 := rinv_moves hs ho m
  refine ⟨⟨ho, ?_, ?_, ?_, hg⟩, m⟩
  · intro r' hr'
    obtain ⟨r, hr, -, e2, e3, e4, -⟩ := hr r' hr'
    rw [e2, e3, e4]; exact hs.asked r hr
  · intro r' hr'
    obtain ⟨r, hr, e1, e2, -⟩ := hr r' hr'
    rw [e1, e2]; exact h1.owned r hr
  · intro r' hr' he
    obtain ⟨r, hr, e1, -, -, -, h5⟩ := hr r' hr'
    rw [e1]
    rcases h5 he with h | h
    · exact h1.dead r hr h
    · exact dead_sub (by simpa using h) (dead_revokeFams t hf)

theorem map_endIn {fs : List Family} {recs : List Rec} :
    ∀ r' ∈ recs.map (endIn fs), ∃ r ∈ recs, r'.fam = r.fam ∧ r'.user = r.user ∧ r'.amr = r.amr ∧ r'.iat = r.iat ∧
      (r'.ended = true → r.ended = true ∨ r.fam ∈ fs) := by
  intro r' h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  exact ⟨r, hr, endIn_spec fs r⟩

theorem map_endIn_gone {fs : List Family} {recs : List Rec} {g : List Uuid}
    (h : ∀ r ∈ recs, r.user ∈ g → r.ended = true) : ∀ r' ∈ recs.map (endIn fs), r'.user ∈ g → r'.ended = true := by
  intro r' hr' hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  rw [(endIn_spec fs r).2.1] at hu
  exact endIn_ended (.inl (h r hr hu))

theorem same_recs {fs : List Family} {recs : List Rec} :
    ∀ r' ∈ recs, ∃ r ∈ recs, r'.fam = r.fam ∧ r'.user = r.user ∧ r'.amr = r.amr ∧ r'.iat = r.iat ∧
      (r'.ended = true → r.ended = true ∨ r.fam ∈ fs) :=
  fun r h => ⟨r, h, rfl, rfl, rfl, rfl, fun e => .inl e⟩

theorem liveRec_some {s : RSt} {i : Family} {r : Rec} (h : liveRec s i = some r) :
    r ∈ s.recs ∧ r.fam = i ∧ r.ended = false := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1.1, h1.2⟩

theorem rec_lt {R : REnv} {s : RSt} (hs : RInv R s) {r : Rec} (hr : r ∈ s.recs) : r.fam < s.o.tok.nextFam := by
  obtain ⟨z, hz, hzf, -⟩ := hs.owned r hr
  rw [← hzf]; exact hs.o.tok.fam z hz

theorem kids_lt {R : REnv} {s : RSt} (hs : RInv R s) (u : Uuid) :
    ∀ f ∈ (kids s u).map (·.fam), f < s.o.tok.nextFam := fun f hf => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
  exact rec_lt hs (List.mem_of_mem_filter hr)

theorem mem_kids {s : RSt} {u : Uuid} {r : Rec} (hr : r ∈ s.recs) (hu : r.user = u) (he : r.ended = false) :
    r ∈ kids s u := List.mem_filter.2 ⟨hr, by simp [hu, he]⟩

/-- The records after a user's delete: every record of `u` ended, the deleted users' records stay ended. -/
theorem udel_gone {R : REnv} {s : RSt} (hs : RInv R s) (u : Uuid) :
    ∀ r ∈ s.recs.map (endIn ((kids s u).map (·.fam))), r.user ∈ u :: s.gone → r.ended = true := by
  intro r' hr' hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  rw [(endIn_spec _ r).2.1] at hu
  apply endIn_ended
  rcases List.mem_cons.1 hu with hu | hu
  · cases he : r.ended
    · exact .inr (List.mem_map.2 ⟨r, mem_kids hr hu he, rfl⟩)
    · exact .inl rfl
  · exact .inl (hs.goneEnded r hr hu)

/-- A live record's user is live (the cascade ended every record of a deleted user, and no login makes a new one). -/
theorem live_record_live_user {R : REnv} {s : RSt} (hs : RInv R s) {i : Family} {r : Rec}
    (h : liveRec s i = some r) : userLive s r.user = true := by
  obtain ⟨hr, -, he⟩ := liveRec_some h
  simp only [userLive, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hu; rw [hs.goneEnded r hr hu] at he; exact absurd he (by decide)

theorem login_access {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {u : Uuid} {sc : List Scope}
    {au : List Aud} {ba br : Token} (h : stepLogin c H s t u sc au ba br = (s', true)) :
    ∃ z ∈ s'.rows, z.family = s.nextFam ∧ z.actor = userActor u ∧ z.kind = .access := by
  unfold stepLogin at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨mk H .access ba s.nextFam (userActor u) sc au (some (t + c.accessTTL)) none, by simp, rfl, rfl, rfl⟩
  · exact absurd (Prod.mk.inj h).2 (by simp)

theorem oOthersFams_lt {E : OAuth.Env} {s : OSt} (hs : OInv E s) (m : Row) :
    ∀ f ∈ oOthersFams s m, f < s.tok.nextFam := fun f h =>
  fams_lt hs.tok _ f (List.mem_of_mem_filter h)

/-- Every step keeps the invariant and is one of `Tokens`' moves on the token store. -/
theorem rstep_ok {R : REnv} {s : RSt} (hs : RInv R s) (t : Time) (e : REv) :
    RInv R (rstep R s t e).1 ∧ Moves R.E.c R.E.H s.o.tok (rstep R s t e).1.o.tok := by
  have same : RInv R s ∧ Moves R.E.c R.E.H s.o.tok s.o.tok := ⟨hs, .same⟩
  cases e with
  | o e =>
    simp only [rstep, rstepW]
    split
    · obtain ⟨ho, m, -⟩ := ostep_ok hs.o t e
      exact ⟨rinv_moves hs ho m, m⟩
    · exact same
  | login u amr sc au ba br =>
    simp only [rstep, rstepW]
    split_ifs with hg htbl hok
    · exact same
    · obtain ⟨ho, m, -⟩ := ostep_ok hs.o t (.base (.login u sc au ba br))
      have h1 := rinv_moves hs ho m
      have hl : stepLogin R.E.c R.E.H s.o.tok t u sc au ba br =
          ((ostep R.E s.o t (.base (.login u sc au ba br))).1.tok, true) := Prod.ext rfl hok
      obtain ⟨z, hz, h2, h3, h4⟩ := login_access hl
      refine ⟨⟨ho, ?_, ?_, ?_, ?_⟩, m⟩ <;> intro r hr <;> rcases List.mem_append.1 hr with hr | hr
      · exact hs.asked r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact htbl
      · exact h1.owned r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨z, hz, h2, h3, h4⟩
      · exact h1.dead r hr
      · simp only [List.mem_singleton] at hr; subst hr; simp
      · exact hs.goneEnded r hr
      · simp only [List.mem_singleton] at hr; subst hr; simpa using hg
    · exact same
    · exact same
  | create tok r => simp only [rstep, rstepW]; exact same
  | del tok i fresh outer =>
    simp only [rstep, rstepW, rw0_revokeLater, Bool.false_eq_true, ite_false]
    split
    · exact same
    · split
      · exact same
      · rename_i r hr
        obtain ⟨hrm, hri, -⟩ := liveRec_some hr
        have hf : ∀ f ∈ [i], f < s.o.tok.nextFam := by
          intro f hf; simp only [List.mem_singleton] at hf; subst hf; rw [← hri]; exact rec_lt hs hrm
        split_ifs
        · exact rinv_revoke hs hf t map_endIn (map_endIn_gone hs.goneEnded)
        · exact same
  | endOthers tok =>
    simp only [rstep, rstepW, brake, Bool.false_or, Bool.false_eq_true, ite_false]
    split
    · exact same
    · rename_i m _
      split_ifs
      · exact rinv_revoke hs (oOthersFams_lt hs.o m) t same_recs hs.goneEnded
      · exact same
  | change tok =>
    obtain ⟨ho, m, -⟩ := ostep_ok hs.o t (.base (.change tok))
    simp only [rstep, rstepW, Bool.false_or]
    split
    · exact same
    · split_ifs
      all_goals first | exact same | exact ⟨rinv_moves hs ho m, m⟩
  | udel tok u fresh =>
    simp only [rstep, rstepW]
    split
    · exact same
    · split_ifs <;> first | exact same | exact rinv_revoke hs (kids_lt hs u) t map_endIn (udel_gone hs u)

theorem rinv_run {R : REnv} {s : RSt} (hs : RInv R s) (es : List (Time × REv)) : RInv R (rrun R s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons te es ih => exact ih (rstep_ok hs te.1 te.2).1

theorem rinv_rs0 (R : REnv) : RInv R rs0 := ⟨oinv_st0 R.E, by simp [rs0], by simp [rs0], by simp [rs0], by simp [rs0]⟩

theorem rdead_run {R : REnv} {fs : List Family} {s : RSt} (hs : RInv R s) (hd : Dead fs s.o.tok)
    (es : List (Time × REv)) : Dead fs (rrun R s es).o.tok ∧ inFs fs (rrun R s es).o.tok = inFs fs s.o.tok := by
  induction es generalizing s with
  | nil => exact ⟨hd, rfl⟩
  | cons te es ih =>
    obtain ⟨hs', m⟩ := rstep_ok hs te.1 te.2
    obtain ⟨hd', hc⟩ := dead_moves hd m
    obtain ⟨h1, h2⟩ := ih hs' hd'
    exact ⟨h1, h2.trans hc⟩

theorem rpersist_run {R : REnv} {s : RSt} (hs : RInv R s) (es : List (Time × REv)) {z : Row}
    (hz : z ∈ s.o.tok.rows) : ∃ z' ∈ (rrun R s es).o.tok.rows, z'.digest = z.digest ∧ z'.family = z.family := by
  induction es generalizing s z with
  | nil => exact ⟨z, hz, rfl, rfl⟩
  | cons te es ih =>
    obtain ⟨hs', m⟩ := rstep_ok hs te.1 te.2
    obtain ⟨w, hw, hwd, hwf, -⟩ := persist_row m hz
    obtain ⟨v, hv, hvd, hvf⟩ := ih hs' hw
    exact ⟨v, hv, hvd.trans hwd, hvf.trans hwf⟩

theorem r_dead_row_refused {R : REnv} {fs : List Family} {s : RSt} (hs : RInv R s) (hd : Dead fs s.o.tok) {z : Row}
    (hz : z ∈ s.o.tok.rows) (hzf : z.family ∈ fs) (es : List (Time × REv)) (tok : Token)
    (hzd : z.digest = R.E.H tok) (t' : Time) (a : Aud) : verify R.E.H (rrun R s es).o.tok t' tok a = none := by
  cases hv : verify R.E.H (rrun R s es).o.tok t' tok a with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨z2, hz2, hz2d, hz2f⟩ := rpersist_run hs es hz
    obtain ⟨hr, hrd, -⟩ := verify_some hv
    have e := nodup_unique (rinv_run hs es).o.tok.nodup hr hz2 (hrd.trans (hzd.symm.trans hz2d.symm))
    exact verify_dead (rdead_run hs hd es).1 hv (by rw [e, hz2f]; exact hzf)

/-! ## A judged delete revokes exactly its family, in its own transaction -/

theorem del_spec {R : REnv} {s s' : RSt} {t : Time} {tok : Token} {i : Family} {fresh outer : Bool}
    (h : rstep R s t (.del tok i fresh outer) = (s', .ok)) :
    ∃ m r, rverify R s t tok R.E.c.api = some m ∧ liveRec s i = some r ∧ judge {} R s m r fresh outer = .ok ∧
      s' = ⟨revokeO s.o [i] t, s.recs.map (endIn [i]), s.gone⟩ := by
  simp only [rstep, rstepW, rw0_revokeLater, Bool.false_eq_true, ite_false] at h
  split at h
  · simp at h
  · rename_i m hm
    split at h
    · simp at h
    · rename_i r hr
      split_ifs at h with hj
      · exact ⟨m, r, hm, hr, hj, (Prod.mk.inj h).1.symm⟩
      · exact absurd (Prod.mk.inj h).2 hj

theorem judge_ok {R : REnv} {s : RSt} {m : Row} {r : Rec} {fresh outer : Bool}
    (h : judge {} R s m r fresh outer = .ok) :
    R.may m.actor r (userLive s r.user) = true ∧ (r.fam = m.family ∨ fresh = true ∨ userLive s r.user = false) := by
  unfold judge stepAsked at h
  simp only [rw0_hookFirst, rw0_outerExempt, rw0_stepUpGone, Bool.false_and, Bool.false_or, Bool.false_eq_true,
    ite_false] at h
  split_ifs at h with h1 h2 h3 h4
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
  refine ⟨by simpa using h1, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at h3
  by_cases hf : r.fam = m.family
  · exact .inl hf
  · cases fresh
    · exact .inr (.inr (by simpa using h3 ⟨hf, rfl⟩))
    · exact .inr (.inl rfl)

theorem judge_hidden {w : RW} {R : REnv} {s : RSt} {m : Row} {r : Rec} {fresh outer : Bool}
    (hv : R.vis m.actor r = false) (hw : w.hookFirst = false) (h : judge w R s m r fresh outer ≠ .ok) :
    judge w R s m r fresh outer = .notFound := by
  unfold judge at h ⊢
  simp only [hv, hw, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- "a judged delete revokes exactly its family in its own transaction": whatever the rows (`vis`, `may`)
and the table, a delete of record `i` that commits found a live record `i`, ended it, and revoked the family `i` in
the same step (its token effect is `revokeFams [i]`; every row of another family is still there, unchanged); after it
and ANY later events no token of family `i` verifies, at any time, and no row joins `i`. -/
theorem delete_refines_revokeFams {R : REnv} {s s' : RSt} (hs : RInv R s) {t : Time} {tok : Token} {i : Family}
    {fresh outer : Bool} (h : rstep R s t (.del tok i fresh outer) = (s', .ok)) :
    s'.o = revokeO s.o [i] t ∧ s'.recs = s.recs.map (endIn [i]) ∧ (∃ r ∈ s.recs, r.fam = i ∧ r.ended = false) ∧
    (∀ z ∈ s.o.tok.rows, z.family ≠ i → z ∈ s'.o.tok.rows) ∧
    ∀ es : List (Time × REv), (∀ t' tok' a r', verify R.E.H (rrun R s' es).o.tok t' tok' a = some r' →
      r'.family ≠ i) ∧ inFs [i] (rrun R s' es).o.tok = inFs [i] s.o.tok := by
  have hs' : RInv R s' := by have := (rstep_ok hs t (.del tok i fresh outer)).1; rwa [h] at this
  obtain ⟨m, r, -, hr, -, rfl⟩ := del_spec h
  obtain ⟨hrm, hri, hre⟩ := liveRec_some hr
  have hf : ∀ f ∈ [i], f < s.o.tok.nextFam := by
    intro f hf; simp only [List.mem_singleton] at hf; subst hf; rw [← hri]; exact rec_lt hs hrm
  refine ⟨rfl, rfl, ⟨r, hrm, hri, hre⟩, fun z hz hzi => revokeFams_other hz (by simpa using hzi), fun es => ?_⟩
  obtain ⟨hd, hc⟩ := rdead_run hs' (dead_revokeFams t hf) es
  exact ⟨fun t' tok' a r' hv => by simpa using verify_dead hd hv, hc.trans (inFs_revokeFams _ _ _)⟩

/-- An ended record's family is dead for good: in every reachable state, after any later events, no token of the
family of an ended record verifies, at any time. -/
theorem ended_family_dead (R : REnv) (es : List (Time × REv)) {r : Rec} (hr : r ∈ (rrun R rs0 es).recs)
    (he : r.ended = true) (es' : List (Time × REv)) (t' : Time) (tok : Token) (a : Aud) (r' : Row)
    (hv : verify R.E.H (rrun R (rrun R rs0 es) es').o.tok t' tok a = some r') : r'.family ≠ r.fam := by
  have hi := rinv_run (rinv_rs0 R) es
  simpa using verify_dead (rdead_run hi (hi.dead r hr he) es').1 hv

/-- The carry-over of `OwnLists.end_only_own`, `end_other_notFound`, `end_stale_refused` under the seed, with the
freshness moved to the Hook's `StepUp(600)`, for every record a direct or inner delete can reach (a live record,
whose user is live in every reachable state): a delete commits only for the caller's own family or a fresh request,
an inner one (`outer`, asked by another write's Hook) too; an absent id answers 404 and changes nothing; a delete of a
record outside the caller's get scope that does not commit answers 404 and changes nothing, whatever the freshness (so
a stale request on another person's session answers what an absent id answers: `unseen_notFound` for every delete
under the seed's rows); and the answer is the one of the Hook
that asks the step-up whatever the user (`stepUpGone`): rule (a) changes nothing for a live user's record. -/
theorem delete_stepup_after_scope {R : REnv} {s : RSt} (hs : RInv R s) {t : Time} {tok : Token} {i : Family}
    {fresh outer : Bool} {m : Row} (hm : rverify R s t tok R.E.c.api = some m) :
    ((rstep R s t (.del tok i fresh outer)).2 = .ok → i = m.family ∨ fresh = true) ∧
    (liveRec s i = none → rstep R s t (.del tok i fresh outer) = (s, .notFound)) ∧
    (∀ r, liveRec s i = some r → R.vis m.actor r = false → (rstep R s t (.del tok i fresh outer)).2 ≠ .ok →
      rstep R s t (.del tok i fresh outer) = (s, .notFound)) ∧
    rstep R s t (.del tok i fresh outer) = rstepW { stepUpGone := true } R s t (.del tok i fresh outer) := by
  refine ⟨fun h => ?_, fun h => by simp [rstep, rstepW, hm, h], fun r h hv hno => ?_, ?_⟩
  · obtain ⟨m', r, hm', hr, hj, -⟩ := del_spec (Prod.ext rfl h : rstep R s t (.del tok i fresh outer) = (_, .ok))
    rw [hm] at hm'; cases hm'
    obtain ⟨-, h1⟩ := judge_ok hj
    rw [live_record_live_user hs hr, (liveRec_some hr).2.1] at h1
    simpa using h1
  · simp only [rstep, rstepW, hm, h, rw0_revokeLater, Bool.false_eq_true, ite_false] at hno ⊢
    split_ifs at hno ⊢ with hj
    · simp at hno
    · rw [judge_hidden hv rw0_hookFirst hj]
  · cases hr : liveRec s i with
    | none => simp [rstep, rstepW, hm, hr]
    | some r =>
      have hl := live_record_live_user hs hr
      simp [rstep, rstepW, hm, hr, judge, stepAsked, hl]

/-- The seed's carry-over of `OwnLists.end_other_notFound` (Go test T6, "stale + another's id = 404 = absent id"): for
rows where a delete of a live user's record is allowed only on a record the caller can get (the seed: `end-own` and
`ends-with-user` are `own a r || !live`, `read-own` is `own`), a delete of a record outside the caller's get scope
answers 404 and changes nothing, whatever the freshness, direct or inner. -/
theorem unseen_notFound {R : REnv} {s : RSt} (hs : RInv R s) {t : Time} {tok : Token} {i : Family}
    {fresh outer : Bool} {m : Row} (hm : rverify R s t tok R.E.c.api = some m)
    (hR : ∀ a r, R.may a r true = true → R.vis a r = true) {r : Rec} (h : liveRec s i = some r)
    (hv : R.vis m.actor r = false) : rstep R s t (.del tok i fresh outer) = (s, .notFound) := by
  have hl := live_record_live_user hs h
  have hmay : R.may m.actor r true = false := by
    cases hq : R.may m.actor r true
    · rfl
    · exact absurd (hR _ _ hq) (by simp [hv])
  simp [rstep, rstepW, hm, h, judge, hl, hmay, hv]

/-! ## A user's delete ends the user's records -/

theorem udel_spec {R : REnv} {s s' : RSt} {t : Time} {tok : Token} {u : Uuid} {fresh : Bool}
    (h : rstep R s t (.udel tok u fresh) = (s', .ok)) :
    ∃ m, rverify R s t tok R.E.c.api = some m ∧ R.mayU m.actor u = true ∧
      (∀ r ∈ kids s u, judge {} R { s with gone := u :: s.gone } m r fresh true = .ok) ∧
      s' = ⟨revokeO s.o ((kids s u).map (·.fam)) t, s.recs.map (endIn ((kids s u).map (·.fam))), u :: s.gone⟩ := by
  simp only [rstep, rstepW] at h
  split at h
  · simp at h
  · rename_i m hm
    split_ifs at h with h1 h2 h3 h4 <;> first | simp at h; done |
      exact ⟨m, hm, by simpa using h2, fun r hr => by simpa using (List.all_eq_true.1 h4) r hr, (Prod.mk.inj h).1.symm⟩

/-- Rule (a), "no step-up for a record whose user is gone": a user's delete answers, and does, the same whether
the caller's login is fresh or not (a client token, a key, an agent, a flow are never fresh). False under (b):
`stepup_blocks_user_delete`. -/
theorem udel_ignores_fresh (R : REnv) (s : RSt) (t : Time) (tok : Token) (u : Uuid) :
    rstep R s t (.udel tok u false) = rstep R s t (.udel tok u true) := by
  have hj : ∀ m, ∀ r ∈ kids s u, judge {} R { s with gone := u :: s.gone } m r false true =
      judge {} R { s with gone := u :: s.gone } m r true true := by
    intro m r hr
    have hu : r.user = u := by
      have := (List.mem_filter.1 hr).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    simp [judge, stepAsked, userLive, hu]
  have ha : ∀ m, ((kids s u).all fun r => decide (judge {} R { s with gone := u :: s.gone } m r false true = .ok)) =
      (kids s u).all fun r => decide (judge {} R { s with gone := u :: s.gone } m r true true = .ok) := by
    intro m
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact forall_congr' fun r => imp_congr_right fun hr => by rw [hj m r hr]
  simp only [rstep, rstepW]
  split
  · rfl
  · rename_i m _
    rw [ha m]

/-- No event brings a deleted user back (the Hook of `user` refuses a restore). -/
theorem rstep_gone {R : REnv} {s : RSt} {t : Time} {e : REv} {x : Uuid} (hx : x ∈ s.gone) :
    x ∈ (rstep R s t e).1.gone := by
  cases e with
  | o e => simp only [rstep, rstepW]; split <;> exact hx
  | login u amr sc au ba br => simp only [rstep, rstepW]; split_ifs <;> exact hx
  | create tok r => simp only [rstep, rstepW, rw0_anyCreate, Bool.false_eq_true, ite_false]; exact hx
  | del tok i fresh outer =>
    simp only [rstep, rstepW]
    split
    · exact hx
    · split
      · exact hx
      · split_ifs <;> exact hx
  | endOthers tok | change tok =>
    simp only [rstep, rstepW, brake]
    split
    · exact hx
    · split_ifs <;> exact hx
  | udel tok u fresh =>
    simp only [rstep, rstepW]
    split
    · exact hx
    · split_ifs <;> first | exact hx | exact List.mem_cons_of_mem _ hx

theorem gone_run {R : REnv} {x : Uuid} : ∀ (es : List (Time × REv)) {s : RSt}, x ∈ s.gone → x ∈ (rrun R s es).gone
  | [], _, hx => hx
  | (_, _) :: es, _, hx => gone_run es (rstep_gone hx)

/-- Rule (a), "a user's delete ends what is theirs, each delete judged": a delete of user `u`
that commits was allowed by the rows of `user` for the caller, and each live record of `u` was ended by the cascade,
judged by the rows of `session` for the same caller with the user already gone (`$input.user_live` = 0, the row
`ends-with-user`), with no step-up (the record's user is gone: `udel_ignores_fresh`); its token effect is `revokeFams`
of exactly those records' families. After it and ANY later events: no record of `u` is live (no login makes a new one), every family of a
record of `u` is dead (its rows revoked, which a restore could not undo), and no token whose row is `u`'s verifies at
any verifier (a key, a connector's family hung on a grant: the join on `users.deleted_at`, never undone; this last
clause holds by the definition of `rverify` and `gone_run`, it records the join, not an effect of the delete). -/
theorem user_delete_ends_records {R : REnv} {s s' : RSt} (hs : RInv R s) {t : Time} {tok : Token} {u : Uuid}
    {fresh : Bool} (h : rstep R s t (.udel tok u fresh) = (s', .ok)) :
    (∃ m, rverify R s t tok R.E.c.api = some m ∧ R.mayU m.actor u = true ∧
      ∀ r ∈ s.recs, r.user = u → r.ended = false → R.may m.actor r false = true) ∧
    s'.o = revokeO s.o ((kids s u).map (·.fam)) t ∧ s'.recs = s.recs.map (endIn ((kids s u).map (·.fam))) ∧
    ∀ es : List (Time × REv),
      (∀ r ∈ (rrun R s' es).recs, r.user = u → r.ended = true) ∧
      (∀ r ∈ s.recs, r.user = u → Dead [r.fam] (rrun R s' es).o.tok) ∧
      ∀ t' tok' a z, rverify R (rrun R s' es) t' tok' a = some z → z.actor ≠ userActor u := by
  have hs' : RInv R s' := by have := (rstep_ok hs t (.udel tok u fresh)).1; rwa [h] at this
  obtain ⟨m, hm, hmu, hk, rfl⟩ := udel_spec h
  have hg : ∀ es : List (Time × REv), u ∈ (rrun R ⟨revokeO s.o ((kids s u).map (·.fam)) t,
      s.recs.map (endIn ((kids s u).map (·.fam))), u :: s.gone⟩ es).gone := fun es =>
    gone_run es (List.mem_cons_self ..)
  refine ⟨⟨m, hm, hmu, fun r hr hru hre => ?_⟩, rfl, rfl, fun es => ⟨?_, ?_, ?_⟩⟩
  · have := (judge_ok (hk r (mem_kids hr hru hre))).1
    simpa [userLive, hru] using this
  · intro r hr hru
    exact (rinv_run hs' es).goneEnded r hr (hru ▸ hg es)
  · intro r hr hru
    have hd : Dead [r.fam] (revokeO s.o ((kids s u).map (·.fam)) t).tok := by
      cases he : r.ended
      · exact dead_sub (by simpa using List.mem_map.2 ⟨r, mem_kids hr hru he, rfl⟩) (dead_revokeFams t (kids_lt hs u))
      · exact (dead_moves (hs.dead r hr he) (show Moves R.E.c R.E.H _ _ from Moves.touch _ (keeps_revokeIn _ t))).1
    exact (rdead_run hs' hd es).1
  · intro t' tok' a z hv hz
    simp only [rverify, Option.filter_eq_some_iff, actorLive, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq] at hv
    exact hv.2 u (hg es) hz.symm

/-! ## Every record comes from an asked, allowed issue -/

theorem rstep_recs {R : REnv} {s : RSt} {t : Time} {e : REv} {r : Rec} (hr : r ∈ (rstep R s t e).1.recs) :
    (∃ r0 ∈ s.recs, r0.fam = r.fam ∧ r0.user = r.user ∧ r0.amr = r.amr ∧ r0.iat = r.iat) ∨
    ∃ sc au ba br, e = .login r.user r.amr sc au ba br ∧ t = r.iat := by
  have keep : r ∈ s.recs → (∃ r0 ∈ s.recs, r0.fam = r.fam ∧ r0.user = r.user ∧ r0.amr = r.amr ∧ r0.iat = r.iat) ∨
      ∃ sc au ba br, e = .login r.user r.amr sc au ba br ∧ t = r.iat := fun h => .inl ⟨r, h, rfl, rfl, rfl, rfl⟩
  have mapped {fs : List Family} (h : r ∈ s.recs.map (endIn fs)) :
      ∃ r0 ∈ s.recs, r0.fam = r.fam ∧ r0.user = r.user ∧ r0.amr = r.amr ∧ r0.iat = r.iat := by
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 h
    obtain ⟨e1, e2, e3, e4, -⟩ := endIn_spec fs r0
    exact ⟨r0, hr0, e1.symm, e2.symm, e3.symm, e4.symm⟩
  cases e with
  | o e =>
    simp only [rstep, rstepW] at hr
    split at hr <;> exact keep hr
  | login u amr sc au ba br =>
    simp only [rstep, rstepW] at hr
    split_ifs at hr
    · exact keep hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact keep hr
      · simp only [List.mem_singleton] at hr; subst hr; exact .inr ⟨sc, au, ba, br, rfl, rfl⟩
    · exact keep hr
    · exact keep hr
  | create tok r' => simp only [rstep, rstepW, Bool.false_eq_true, ite_false] at hr; exact keep hr
  | del tok i fresh outer =>
    simp only [rstep, rstepW] at hr
    split at hr
    · exact keep hr
    · split at hr
      · exact keep hr
      · split_ifs at hr <;> first | exact keep hr | exact .inl (mapped hr)
  | endOthers tok =>
    simp only [rstep, rstepW, brake, Bool.false_or, Bool.false_eq_true,
      ite_false] at hr
    split at hr
    · exact keep hr
    · split_ifs at hr <;> exact keep hr
  | change tok =>
    simp only [rstep, rstepW, brake, Bool.false_or, Bool.false_eq_true,
      ite_false] at hr
    split at hr
    · exact keep hr
    · split_ifs at hr <;> exact keep hr
  | udel tok u fresh =>
    simp only [rstep, rstepW] at hr
    split at hr
    · exact keep hr
    · split_ifs at hr <;> first | exact keep hr | exact .inl (mapped hr)

theorem record_trace {R : REnv} : ∀ (es : List (Time × REv)) {s : RSt} {r : Rec}, r ∈ (rrun R s es).recs →
    (∃ r0 ∈ s.recs, r0.fam = r.fam ∧ r0.user = r.user ∧ r0.amr = r.amr ∧ r0.iat = r.iat) ∨
    ∃ sc au ba br, (r.iat, REv.login r.user r.amr sc au ba br) ∈ es
  | [], _, _, hr => .inl ⟨_, hr, rfl, rfl, rfl, rfl⟩
  | (t, e) :: es, s, r, hr => by
    rcases record_trace es hr with ⟨r1, hr1, e1, e2, e3, e4⟩ | ⟨sc, au, ba, br, h⟩
    · rcases rstep_recs hr1 with ⟨r0, hr0, f1, f2, f3, f4⟩ | ⟨sc, au, ba, br, rfl, rfl⟩
      · exact .inl ⟨r0, hr0, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4⟩
      · rw [← e2, ← e3, ← e4]; exact .inr ⟨sc, au, ba, br, List.mem_cons_self ..⟩
    · exact .inr ⟨sc, au, ba, br, List.mem_cons_of_mem _ h⟩

/-- "every record comes from an asked and allowed issue": in every state reachable from the empty one, each
session record was made by a `login` event of the run, at the record's instant, for the record's user and amr; the
`session` table allowed that principal at that instant; and the record's family holds an access token of that user
(a record never names a family of another user). -/
theorem record_only_by_issue (R : REnv) (es : List (Time × REv)) {r : Rec} (hr : r ∈ (rrun R rs0 es).recs) :
    R.tbl r.iat (spOf R r.user r.amr) = some true ∧
    (∃ z ∈ (rrun R rs0 es).o.tok.rows, z.family = r.fam ∧ z.actor = userActor r.user ∧ z.kind = .access) ∧
    ∃ sc au ba br, (r.iat, REv.login r.user r.amr sc au ba br) ∈ es := by
  have hi := rinv_run (rinv_rs0 R) es
  refine ⟨hi.asked r hr, hi.owned r hr, ?_⟩
  rcases record_trace es hr with ⟨r0, hr0, -⟩ | h
  · simp [rs0] at hr0
  · exact h

/-! ## The brake: the other login sessions end, the current one, keys and connectors stay -/

theorem brake_eq {R : REnv} {s : RSt} {t : Time} {tok : Token} {m : Row} (hm : rsession R s t tok = some m)
    (hl : loginFam s.o m = true) :
    rstep R s t (.endOthers tok) = (⟨revokeO s.o (oOthersFams s.o m) t, s.recs, s.gone⟩, .ok) := by
  simp [rstep, rstepW, brake, hm, hl]

/-- "`end_other_sessions` revokes every login family but the caller's, never a client family": from an
access token `tok` of a login family (row `m`), it answers ok, changes no record, keeps every row of the caller's
family, every key and every row of a family hung on a grant; and every token of the caller's user in another login
family is refused after it and ANY later events, at any time. -/
theorem revokeOthers_keeps_current {R : REnv} {s : RSt} (hs : RInv R s) {t : Time} {tok : Token} {m : Row}
    (hm : rsession R s t tok = some m) (hl : loginFam s.o m = true) :
    (rstep R s t (.endOthers tok)).2 = .ok ∧ (rstep R s t (.endOthers tok)).1.recs = s.recs ∧
    (∀ z ∈ s.o.tok.rows, (z.family = m.family ∨ z.kind = .key ∨ ∃ x ∈ s.o.issued, x.fam = z.family) →
      z ∈ (rstep R s t (.endOthers tok)).1.o.tok.rows) ∧
    ∀ z ∈ s.o.tok.rows, z.actor = m.actor → z.kind ≠ .key → z.family ≠ m.family →
      (∀ x ∈ s.o.issued, x.fam ≠ z.family) → ∀ (es : List (Time × REv)) (tok' : Token), z.digest = R.E.H tok' →
      ∀ t' a, verify R.E.H (rrun R (rstep R s t (.endOthers tok)).1 es).o.tok t' tok' a = none := by
  have e := brake_eq hm hl
  have hs' : RInv R (rstep R s t (.endOthers tok)).1 := (rstep_ok hs t _).1
  rw [e] at hs' ⊢
  refine ⟨rfl, rfl, fun z hz hk => revokeFams_other hz ?_, fun z hz hza hzk hzf hzi es tok' hzd t' a => ?_⟩
  · simp only [oOthersFams, List.mem_filter, List.mem_map, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, not_and]
    rintro ⟨w, ⟨hw, -, hwk, hwf⟩, hwz⟩ hno
    rcases hk with hk | hk | ⟨x, hx, hxf⟩
    · exact hwf (hwz.trans hk)
    · exact hwk ((hs.o.tok.homo w hw z hz hwz).2 hk)
    · exact hno x hx hxf
  · have hin : z.family ∈ oOthersFams s.o m := by
      simp only [oOthersFams, List.mem_filter, List.mem_map, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false]
      exact ⟨⟨z, ⟨hz, hza, hzk, hzf⟩, rfl⟩, fun x hx h => hzi x hx (by simpa using h)⟩
    exact r_dead_row_refused hs' (dead_revokeFams t (oOthersFams_lt hs.o m)) (List.mem_map.2 ⟨z, hz, rfl⟩)
      (by rw [(keeps_revokeIn _ t).family]; exact hin) es tok' (by rw [(keeps_revokeIn _ t).digest]; exact hzd) t' a

/-- The password change, "a change is a credential cut, the caller's session kept": from
an access token `tok` of a login family (row `m`), it answers ok, changes no record, keeps every row of the caller's
family; and every token of the caller's user in ANOTHER family (another login, a key, a family hung on a grant: an AI
connector or a key minted under one) is refused after it and ANY later events, at any time. -/
theorem change_cuts_all_but_caller {R : REnv} {s : RSt} (hs : RInv R s) {t : Time} {tok : Token} {m : Row}
    (hm : rsession R s t tok = some m) (hl : loginFam s.o m = true) :
    (rstep R s t (.change tok)).2 = .ok ∧ (rstep R s t (.change tok)).1.recs = s.recs ∧
    (∀ z ∈ s.o.tok.rows, z.family = m.family → z ∈ (rstep R s t (.change tok)).1.o.tok.rows) ∧
    ∀ z ∈ s.o.tok.rows, z.actor = m.actor → z.family ≠ m.family →
      ∀ (es : List (Time × REv)) (tok' : Token), z.digest = R.E.H tok' →
      ∀ t' a, verify R.E.H (rrun R (rstep R s t (.change tok)).1 es).o.tok t' tok' a = none := by
  have hv : verify R.E.H s.o.tok t tok R.E.c.api = some m ∧ m.kind = .access := by
    simp only [rsession, OAuth.session, Option.filter_eq_some_iff] at hm
    obtain ⟨h1, -⟩ := hm
    split at h1
    · rename_i r hr
      split at h1
      · cases h1; exact ⟨hr, by assumption⟩
      · cases h1
    · cases h1
  have h2 : (rstep R s t (.change tok)).2 = .ok := by
    simp [rstep, rstepW, hm, hl, ostep, ostepW, baseStep, Tokens.step, hv.1, hv.2]
  have htok : (rstep R s t (.change tok)).1.o.tok = revokeFams s.o.tok (changeFams s.o.tok m) t := by
    simp [rstep, rstepW, hm, hl, ostep, ostepW, baseStep, Tokens.step, hv.1, hv.2]
  have hrec : (rstep R s t (.change tok)).1.recs = s.recs := by simp [rstep, rstepW, hm, hl]
  have hs' : RInv R (rstep R s t (.change tok)).1 := (rstep_ok hs t _).1
  refine ⟨h2, hrec, fun z hz hk => ?_, fun z hz hza hzf es tok' hzd t' a => ?_⟩
  · rw [htok]
    refine revokeFams_other hz ?_
    simp only [changeFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rintro ⟨w, ⟨-, -, hwf⟩, hwz⟩
    exact hwf (hwz.trans hk)
  · have hin : z.family ∈ changeFams s.o.tok m := by
      simp only [changeFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨z, ⟨hz, hza, hzf⟩, rfl⟩
    have hdP : Dead (changeFams s.o.tok m) (rstep R s t (.change tok)).1.o.tok := by
      rw [htok]; exact dead_revokeFams t (fams_lt hs.o.tok _)
    have hzP : revokeIn (changeFams s.o.tok m) t z ∈ (rstep R s t (.change tok)).1.o.tok.rows := by
      rw [htok]; exact List.mem_map.2 ⟨z, hz, rfl⟩
    exact r_dead_row_refused hs' hdP hzP
      (by rw [(keeps_revokeIn _ t).family]; exact hin) es tok' (by rw [(keeps_revokeIn _ t).digest]; exact hzd) t' a

/-- `bearer()`: from a token of a family hung on a grant (a connector's), `end_other_sessions` and the password change
are 403 and change nothing. -/
theorem revokeOthers_needs_login {R : REnv} {s : RSt} {t : Time} {tok : Token} {m : Row}
    (hm : rsession R s t tok = some m) (hl : loginFam s.o m = false) {ev : REv}
    (hev : ev = .endOthers tok ∨ ev = .change tok) : rstep R s t ev = (s, .forbidden) := by
  rcases hev with rfl | rfl <;> simp [rstep, rstepW, brake, hm, hl]

/-- K7, "a deny row on the session delete stops no brake": no event but the judged deletes (of a session, of a user)
reads the rows of `session` or of `user`; every other event, the brakes included, does the same whatever `vis`, `may`,
`visU` and `mayU` are. -/
theorem brakes_ignore_rows (R : REnv) (vis : Actor → Rec → Bool) (may : Actor → Rec → Bool → Bool)
    (visU mayU : Actor → Uuid → Bool) (s : RSt) (t : Time) (e : REv)
    (he : (∀ tok i fresh outer, e ≠ .del tok i fresh outer) ∧ ∀ tok u fresh, e ≠ .udel tok u fresh) :
    rstep { R with vis := vis, may := may, visU := visU, mayU := mayU } s t e = rstep R s t e := by
  cases e with
  | del tok i fresh outer => exact absurd rfl (he.1 tok i fresh outer)
  | udel tok u fresh => exact absurd rfl (he.2 tok u fresh)
  | _ => rfl

/-! ## Witnesses and controls -/

def own (a : Actor) (r : Rec) : Bool := decide (userActor r.user = a)

/-- `OAuth`'s demo environment, a `session` table that allows every login, the seed rows of `session` (`read-own`,
`end-own`, and `ends-with-user`: a delete once the record's user is gone), and a `user` table whose rows let a person
get their own user (`own-record`) and Bob get and delete every user (`admin-deletes-users`, the app's). -/
def R0 : REnv :=
  ⟨OAuth.E0, fun _ _ => some true, fun _ => 0, fun _ => .person, own, fun a r live => own a r || !live,
    fun a u => decide (userActor u = a) || decide (a = userActor bob), fun a _ => decide (a = userActor bob)⟩

/-- The seed meets `unseen_notFound`'s hypothesis: a delete of a live user's record is allowed only on a record the
caller can get (`end-own` and `read-own` are both `own`). -/
example : ∀ a r, R0.may a r true = true → R0.vis a r = true := by
  intro a r h; simpa [R0] using h

/-- Alice logs in (family 0, token `oA`), registers ChatGPT, consents, and ChatGPT redeems its code (family 1, token
`gA`, hung on grant 1); Alice logs in again (family 2, `oA2`), Bob logs in (family 3, `bA`). -/
def evs : List (Time × REv) :=
  [(0, .login alice [] [1, 2] [7] ['a'] ['b']), (1, .o (.register oA gpt)), (2, .o (.consent oA alice 1 7 [1])),
    (3, .o (.authorize (areq 1 7 1 ['c']))), (4, .o (.redeem (rreq 7 ['c'] ['v']))),
    (5, .login alice [] [1, 2] [7] ['e'] ['f']), (6, .login bob [] [1] [7] ['g'] ['h'])]

def oA2 : Token := pre .access ++ ['e']
def bA : Token := pre .access ++ ['g']
def S1 : RSt := rrun R0 rs0 evs

/-- Non-vacuity of the delete laws: three records (families 0, 2, 3; none for ChatGPT's family 1). Alice, on a stale
login, ending her other session gets the step-up, as a direct delete and as an inner one; Bob's session and an absent
id answer 404 alike; fresh, her other session ends: its token is refused, hers verifies; her current session ends on a
stale login; while Alice lives, Bob's fresh delete of her session is 404 (`ends-with-user` opens nothing). -/
theorem record_witness :
    S1.recs.map (fun r => (r.fam, r.ended)) = [(0, false), (2, false), (3, false)] ∧
    (rstep R0 S1 7 (.del oA 2 false false)).2 = .stepUp ∧ (rstep R0 S1 7 (.del oA 2 false true)).2 = .stepUp ∧
    (rstep R0 S1 7 (.del oA 3 false false)).2 = .notFound ∧
    (rstep R0 S1 7 (.del oA 9 false false)).2 = .notFound ∧ (rstep R0 S1 7 (.del oA 2 true false)).2 = .ok ∧
    verify id (rstep R0 S1 7 (.del oA 2 true false)).1.o.tok 8 oA2 7 = none ∧
    (verify id (rstep R0 S1 7 (.del oA 2 true false)).1.o.tok 8 oA 7).isSome = true ∧
    (rstep R0 S1 7 (.del oA 0 false false)).2 = .ok ∧ (rstep R0 S1 7 (.del bA 0 true false)).2 = .notFound := by
  decide

/-- Non-vacuity of `user_delete_ends_records`: Bob, on a login that is not fresh, deletes Alice: allowed; her records
(families 0 and 2) are ended, Bob's (3) stays; her login token and ChatGPT's token of her grant are refused (the
latter by the join only: its row is not revoked here), Bob's verifies. Alice cannot delete Bob, whom she cannot get
(404, as `target` hides it), nor herself (403); a second delete of Alice is 404. -/
theorem user_delete_witness :
    (rstep R0 S1 7 (.udel bA alice false)).2 = .ok ∧
    (rstep R0 S1 7 (.udel bA alice false)).1.recs.map (fun r => (r.fam, r.ended)) = [(0, true), (2, true), (3, false)] ∧
    rverify R0 (rstep R0 S1 7 (.udel bA alice false)).1 8 oA 7 = none ∧
    rverify R0 (rstep R0 S1 7 (.udel bA alice false)).1 8 gA 7 = none ∧
    (verify id (rstep R0 S1 7 (.udel bA alice false)).1.o.tok 8 gA 7).isSome = true ∧
    (rverify R0 (rstep R0 S1 7 (.udel bA alice false)).1 8 bA 7).isSome = true ∧
    (rstep R0 S1 7 (.udel oA bob false)).2 = .notFound ∧ (rstep R0 S1 7 (.udel oA alice false)).2 = .forbidden ∧
    (rstep R0 (rstep R0 S1 7 (.udel bA alice false)).1 8 (.udel bA alice false)).2 = .notFound := by
  decide

/-- Non-vacuity of `revokeOthers_keeps_current`: Alice ends her other sessions from family 0: family 2 is refused;
her own token, ChatGPT's and Bob's verify; ChatGPT's token calling it is 403. -/
theorem revokeOthers_witness :
    (rstep R0 S1 7 (.endOthers oA)).2 = .ok ∧ verify id (rstep R0 S1 7 (.endOthers oA)).1.o.tok 8 oA2 7 = none ∧
    (verify id (rstep R0 S1 7 (.endOthers oA)).1.o.tok 8 oA 7).isSome = true ∧
    (verify id (rstep R0 S1 7 (.endOthers oA)).1.o.tok 8 gA 7).isSome = true ∧
    (verify id (rstep R0 S1 7 (.endOthers oA)).1.o.tok 8 bA 7).isSome = true ∧
    (rstep R0 S1 7 (.endOthers gA)).2 = .forbidden := by
  decide

/-- Non-vacuity of `change_cuts_all_but_caller`: Alice changes her password from family 0: her other session (family
2) and ChatGPT's token (family 1, hung on her grant), which verified before, are refused; her own token and Bob's
verify; ChatGPT's token calling it is 403. -/
theorem change_witness :
    (verify id S1.o.tok 8 oA2 7).isSome = true ∧ (verify id S1.o.tok 8 gA 7).isSome = true ∧
    (rstep R0 S1 7 (.change oA)).2 = .ok ∧ verify id (rstep R0 S1 7 (.change oA)).1.o.tok 8 oA2 7 = none ∧
    verify id (rstep R0 S1 7 (.change oA)).1.o.tok 8 gA 7 = none ∧
    (verify id (rstep R0 S1 7 (.change oA)).1.o.tok 8 oA 7).isSome = true ∧
    (verify id (rstep R0 S1 7 (.change oA)).1.o.tok 8 bA 7).isSome = true ∧
    (rstep R0 S1 7 (.change gA)).2 = .forbidden := by
  decide

/-- Control of `delete_refines_revokeFams`, "the revoke as an outbox handler after the commit": the delete
commits and the record is ended, and the family's token still verifies (until a handler runs, if it ever does); the
real delete refuses it at once. -/
theorem revoke_later_leaves_live :
    (rstepW { revokeLater := true } R0 S1 7 (.del oA 2 true false)).2 = .ok ∧
    (2, true) ∈ (rstepW { revokeLater := true } R0 S1 7 (.del oA 2 true false)).1.recs.map (fun r => (r.fam, r.ended)) ∧
    (verify id (rstepW { revokeLater := true } R0 S1 7 (.del oA 2 true false)).1.o.tok 8 oA2 7).isSome = true ∧
    verify id (rstep R0 S1 7 (.del oA 2 true false)).1.o.tok 8 oA2 7 = none := by
  decide

/-- Control of `record_only_by_issue`, "the seed's `issue` row judges a client's `POST /sessions`": Alice creates
a record for Bob on her own family 0; no token of family 0 is Bob's. The real Hook refuses it. -/
theorem outside_create_breaks :
    (⟨0, bob, [], 7, false⟩ : Rec) ∈ (rstepW { anyCreate := true } R0 S1 7 (.create oA ⟨0, bob, [], 7, false⟩)).1.recs ∧
    (∀ z ∈ S1.o.tok.rows, z.family = 0 → z.actor ≠ userActor bob) ∧
    (rstep R0 S1 7 (.create oA ⟨0, bob, [], 7, false⟩)).1.recs = S1.recs := by
  decide

/-- Control of `delete_stepup_after_scope`, "the step-up asked before the scope": on a stale login, Bob's session
answers 401 and an absent id 404, so Alice learns that Bob's id exists; the real order answers 404 for both. -/
theorem hook_first_oracle :
    (rstepW { hookFirst := true } R0 S1 7 (.del oA 3 false false)).2 = .stepUp ∧
    (rstepW { hookFirst := true } R0 S1 7 (.del oA 9 false false)).2 = .notFound ∧
    (rstep R0 S1 7 (.del oA 3 false false)).2 = .notFound := by
  decide

/-- Control of `delete_stepup_after_scope` under rule (a), `inner_exempt_breaks`: a Hook that skips the step-up for
every inner delete (`Request.Outer` set) instead of reading the record's user also lets Bob's user delete through,
and lets Alice's stale token end her other live session (family 2) through another write's Hook: it commits and the
family's token is refused. The real Hook asks the step-up there (401) and still lets the user delete through. -/
theorem inner_exempt_breaks :
    (rstepW { outerExempt := true } R0 S1 7 (.udel bA alice false)).2 = .ok ∧
    (rstepW { outerExempt := true } R0 S1 7 (.del oA 2 false true)).2 = .ok ∧
    verify id (rstepW { outerExempt := true } R0 S1 7 (.del oA 2 false true)).1.o.tok 8 oA2 7 = none ∧
    (rstep R0 S1 7 (.del oA 2 false true)).2 = .stepUp ∧ (rstep R0 S1 7 (.udel bA alice false)).2 = .ok := by
  decide

/-- Control of `user_delete_ends_records`, option (b), "the step-up asked whatever the user": Bob's delete of Alice
on a login that is not fresh (a client token, a key, an agent, a flow are never fresh) is 409 `referenced` and changes
nothing; the real Hook lets it through. -/
theorem stepup_blocks_user_delete :
    (rstepW { stepUpGone := true } R0 S1 7 (.udel bA alice false)).2 = .referenced ∧
    (rstepW { stepUpGone := true } R0 S1 7 (.udel bA alice false)).1.gone = [] ∧
    (rstep R0 S1 7 (.udel bA alice false)).2 = .ok := by
  decide

/-- The seed without `ends-with-user` (only `end-own`). -/
def Rnoend : REnv := { R0 with may := fun a r _ => own a r }

/-- Control of `ends-with-user`: without the row, Bob's delete of Alice is 409
`referenced` and changes nothing; with it, it commits. -/
theorem no_ends_row_blocks_user_delete :
    (rstep Rnoend S1 7 (.udel bA alice false)).2 = .referenced ∧
    (rstep Rnoend S1 7 (.udel bA alice false)).1.gone = [] ∧ (rstep R0 S1 7 (.udel bA alice false)).2 = .ok := by
  decide

/-- The `ends-with-user` row without its count condition (a delete of any session allowed). -/
def Ropen : REnv := { R0 with may := fun _ _ _ => true }

/-- Control of `ends-with-user` (Go test T6): without its `user_live` condition, Bob's fresh delete of Alice's session
commits while she lives, though he cannot even get it; the seed's answer is 404. -/
theorem ends_without_count_opens :
    (rstep Ropen S1 7 (.del bA 0 true false)).2 = .ok ∧ (rstep R0 S1 7 (.del bA 0 true false)).2 = .notFound := by
  decide

/-- Control of `revokeOthers_needs_login`, "no `bearer()`": ChatGPT's token changes the password and ends Alice's
login sessions; the real brake refuses it and her session verifies. -/
theorem client_caller_ends_logins :
    verify id (rstepW { anyCaller := true } R0 S1 7 (.change gA)).1.o.tok 8 oA 7 = none ∧
    (rstep R0 S1 7 (.change gA)).2 = .forbidden ∧
    (verify id (rstep R0 S1 7 (.change gA)).1.o.tok 8 oA 7).isSome = true := by
  decide

/-- The seed with a deny row on the delete of `session`. -/
def Rdeny : REnv := { R0 with may := fun _ _ _ => false }

/-- Control of `brakes_ignore_rows`, "the brake as judged deletes": with a deny row, `end_other_sessions` leaves
Alice's other session verifying; the real brake revokes it whatever the rows say. -/
theorem brake_through_delete_fails_open :
    (verify id (rstepW { brakeJudged := true } Rdeny S1 7 (.endOthers oA)).1.o.tok 8 oA2 7).isSome = true ∧
    verify id (rstep Rdeny S1 7 (.endOthers oA)).1.o.tok 8 oA2 7 = none := by
  decide

end Z0laws.Session

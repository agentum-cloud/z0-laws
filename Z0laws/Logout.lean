import Mathlib.Tactic
import Z0laws.IdentityPredicates
import Z0laws.Outbox

/-!
# Logout: OpenID Connect Back-Channel Logout 1.0

The rules: every end of a session is a trigger write (H2), and a second outbound request to an address a stranger
chose is guarded (H3). Prior art: go-oidc `VerifyLogout`, Spring `oidcLogout().backChannel()`. Specification: OpenID Connect Back-Channel Logout 1.0 (final), §2.4 (the logout
token: `iss`, `aud`, `iat`, `exp`, `jti`, `events` with the member `http://schemas.openid.net/event/backchannel-logout`,
`sid` and/or `sub`, no `nonce`; `typ` `logout+jwt`; `exp` RECOMMENDED at most two minutes after `iat`), §2.6 (the RP's
validation), §2.8 (the RP answers 200 or 400).

> Every session end writes the delivery row,
> `session_settle` included. The logout POST reuses the CIMD fetcher's guarded dialer. The logout
> token is signed at delivery. Lean first: `logout_once_per_end`.

> Deliver through the same dialer, made a shared function; the outbox row holds `(client, sid, sub)` only; the
> logout token is signed at delivery: `typ logout+jwt`, `events`, `jti`, no `nonce`, 2-minute `exp` (BCL §2.4); a
> bounded number of tries.

Model. On top of `IdentityPredicates`' trace (users, token rows, the records of `session`, every way a session ends:
a revoke of a family, which is a logout, a `DELETE /sessions/{id}`, a refresh reuse, a refused refresh, `revokeOthers`
and a password change's; a mark, which is `end_sessions`, a disable, a factor reset, a password reset and
`end_credentials`; the user's delete; the hourly prune, which ends a session idle or expired with no write; each
followed by `session_settle` in the same transaction):
1. `BSt`: that state, the record's `clients` (`parts`, one `LRow` per (session, client): the client, the session's id
   `sid`, the session's user `sub`), the delivery rows written to `z0_outbox` (`out`, the same triple) and the ID tokens
   issued with a `sid` (`ids`) and without one (`bare`). An event is a committed transaction of the trace (`tx`), an ID
   token's issue from a code (`join`: the code's redeem in the browser session `f`, which issues `(c, f, sub)` and
   appends `c` to `clients` once), or a refresh presenting refresh row `j` of a client's `offline_access` family first
   issued in `f` (`refresh`). A refresh IS the trace's rotation (`Ev.rotate`: the presented row is ended by
   its use in the same statement) plus its ID token, in one transaction. It succeeds iff its row passes its own checks
   (`refTok`, `rotOk`: a refresh row, not revoked or soft-deleted (a reuse revokes its family; a second presentation
   finds the row ended), unexpired, above `cut S`, its user can act). The end of `f` alone refuses
   nothing (matrix OIDC-BCL-2.7: a logout, idle or the prune revokes no refresh token); a mark revokes the user's
   tokens, so after it the refresh is refused. Its ID token carries `sid` = f only while `f` is live and already lists
   the client; otherwise no `sid`. A refresh never appends to `clients`.
2. A session is ENDED when its record has `deleted_at` (`ended`). The design (`BCfg` defaults): a trigger on
   `public.sessions`, `AFTER UPDATE ... WHEN (OLD.deleted_at IS NULL AND NEW.deleted_at IS NOT NULL)`, inserts one row
   per participation of the record whose client has a `backchannel_logout_uri` (`uri`, read at the end) in the ending
   transaction (`edge`); it fires for every writer of `deleted_at`, `session_settle`'s raw UPDATE included (`allEnds`);
   an ID token's issue records its participation only if the browser session is live in its own transaction
   (`joinCheck`) and appends its client to `clients` in that transaction (`append`). The controls switch each off.
3. The delivery (`mint`, `rpAccepts`): the runner signs the token at delivery from the row alone; the RP validates it
   by §2.6. The tries: the runner's transition `Outbox.next` on the row. The request: `guarded`, the dialer.

Laws.
- `logout_once_per_end` (math law 3): over every run, for every client `c` and session `f`, the number of delivery
  rows `(c, f, _)` is 1 if the session is ended, `c` took part in it and has a `backchannel_logout_uri`, and 0
  otherwise; each row is a participation of an ended session (`rows_are_parts`): its `sub` is the one the client's ID
  token named. Exactly once per end, whichever writer ended it: the cut, a reuse, a password reset,
  `end_credentials`, idle and expiry by the prune, the user's delete. Witness `logout_witness` (each kind of end, one
  row; a client with no uri, none; later events add none). Controls: `engine_events_miss_cut` (rows only from an
  engine DELETE of the record, `Handler.Match` on session deletes: the end by a mark writes none), `no_edge_repeats`
  (the trigger without `OLD.deleted_at IS NULL`: a later update of the ended record writes a second row),
  `join_unchecked_strands` (an ID token issued after the end: the client keeps a session no row will ever end).
- `issued_sid_listed`: every ID token issued with `sid` = f to client c has c in f's `clients`;
  `issue_needs_live`: an issue commits only while its session is live; `issued_gets_logout`: so every client holding an
  ID token of an ended session, with a uri, has exactly one delivery row. Control `issue_without_append` (an ID token
  issued with no append: its session ends and the client gets no row).
- `refresh_survives_end` (M-A): with a live refresh row, a refresh issues its ID token whether or not its session
  ended. `refresh_after_end_no_sid`: after the end the token has no `sid`, nothing is appended and no row is written.
  `refresh_appends_nothing`: a refresh never appends to `clients`; `refresh_writes_no_row`: it writes no delivery row
  (`ended_rotate`: its rotation ends no session; controls `dup_id_rotation_ends`, `rotation_reusing_id_refused`).
  `refresh_rotates`: an accepted refresh is the trace's rotation of its row, so the same row presented again is
  refused and the refresh event changes nothing (a reuse's family revoke is a separate `tx`). `mark_revokes_all`, `refresh_refused_after_mark`: a
  mark (`end_sessions`, a disable, a factor reset, a password reset, `end_credentials`) revokes every token of its user,
  so a later refresh is refused. Witness and control `strict_refresh_breaks_offline` (refusing a refresh after the end
  breaks offline access at every logout); control `mark_refuses_refresh` (a refresh that does not
  check its row mints after `end_sessions`; a reuse refuses it; after the idle prune it still works).
- `step_reads_no_outbox` (the READ COMMITTED exception kept): the rows a transaction writes are a function of
  the session tables only, never of `z0_outbox`'s content; exactly-once comes from the transition of the session's own
  row under SERIALIZABLE, not from a read of the outbox (no `ON CONFLICT`, no `SELECT`). True by construction of `bstep`
  (its rows take no outbox argument); the content is that `logout_once_per_end` holds for that writer.
- `minted_accepted`, `aud_binds`, `id_token_not_logout`, `mint_shape` (§2.4, §2.6): a token minted at delivery from
  `(c, f, sub)` is accepted by client `c` for the whole of its two minutes, names exactly `sid = f` and `sub`, is
  refused by any other client, carries `events`, no `nonce`, `typ logout+jwt`; nothing without `events` (an ID token)
  passes the RP's check. `jti_per_try`: each try mints a new `jti`, so a try after a lost 200 is not refused as a
  replay. These unfold `mint` and `rpAccepts`; the content is in the two controls. Controls `signed_at_end_expires` (a token signed at the end and stored: a retry after the back-off carries an
  expired token, the RP refuses it, the logout is lost) and `same_jti_retry_refused`.
- `tries_bounded`: from a new row, any sequence of runner transactions makes at most `N` claims, so at most `N` POSTs
  (`Outbox.next_wf`; `Outbox.retry_bounded` over the whole outbox).
- `dial_only_public`: whatever the DNS answers at each query and whatever the server answers, the guarded try
  connects at most once, over https on 443, to an address checked public at the connect. Controls
  `check_then_dial_rebinds` (the address checked at a first resolution, then dialled from a second: a rebinding name
  reaches `169.254.169.254`) and `redirect_followed` (a 3xx followed to a private address). `dial_only_public` is
  true by construction of `guarded`: it states the dialer's contract, and the controls are the two ways a dialer
  breaks it (BCL-7 tests the Go one).

On the current store (a rotation's use ends the presented row, `Tokens.markUsed`) the refresh
event changed: before, `refresh t f c j` issued its ID token and left the state alone (the rotation, if any, was a
separate `tx`), so the same row could be presented twice; now `refresh t f c j i e` commits the rotation of `j` (new
row `i`, expiring at `e`) and its ID token in one transaction, its `sid` read in that transaction's state. The laws kept
their conclusions. "No delivery row is written" (`refresh_after_end_no_sid`, and `refresh_writes_no_row`, which takes
it over from `refresh_appends_nothing`) now rests on the rotation ending no session, which holds under the invariant
(`Inv`, kept by every run, `binv_run`): its token ids are a key (`Inv.i5`), because a login and a rotation insert a row
only under an id no row has (`idFree`: `token.id` is the primary key, and an insert of a used id aborts its
transaction, a refresh included). `refresh_appends_nothing` keeps `parts` for every design; its old second half
(`out` unchanged for every design) holds only where the trigger fires on the transition (`edge`), since without it any
transaction, a rotation too, rewrites every ended session's rows (`no_edge_repeats`).

What it does NOT say. The trace is IdentityPredicates' serial order: two transactions ending one session both write
its row, so one aborts (40001) and its retry finds it ended (Go-must BCL-3); a logout at READ COMMITTED
does not abort: it waits on the row, re-reads it at its latest version (EvalPlanQual), finds it ended and writes
nothing, which is the serial order "the other end, then a logout that ends nothing" (`SessionAsk.rc_ends_keep_cut` for
the families). A session is the record of a browser
family: a client's refresh family has no record of its own; every refresh token carries `offline_access`, so a
logout revokes none of them (BCL §2.7). Which client a refresh row belongs to is not in the trace: the Go checks the
row's client (BCL-1). `uri` is the client's registration at the end; a uri changed between the end and
the delivery is read again at delivery (BCL-6). The signature and the JWKS are an oracle (`kid` in `keys`); the
token's clock is the database's at delivery. A 200 (or a 204) ends the row, and so does a 400, a 404, a 405 or a 410
(§2.8: a 400 is the RP's final answer; the others say the address takes no logout token; a retry changes none of
them); any other answer, a timeout or a refused dial is a failed try. `Ans` models only §2.8's 200 and 400. The prune's
latency: a session that times out with no write is ended, and logged out at its RPs, at the next prune (at most an
hour); `idle_raise_revives` is why an end needs a write.

The world the Go must make true (each a PostgreSQL test).
1. The record of `session` gains `clients` (Generated, a set: a client is listed once).
   The transaction that answers a token request with an ID token whose `sid` is the record appends the client, and
   only if the record is `session_live` in that transaction; otherwise the answer is `invalid_grant` and nothing is
   written. The code carries its browser session's id; the ID token's `sid` is the record's id; `sub` is the record's
   user (`issued_sid_listed`, `issue_needs_live`, `issued_gets_logout`; controls `issue_without_append`,
   `join_unchecked_strands`). The append and an end write the same row, so under SERIALIZABLE one of them retries.
   Test: a code redeemed after its session ended: `invalid_grant`, `clients` unchanged; two redeems by one client:
   listed once.
   A refresh (every refresh token carries `offline_access`, OIDC-BCL-2.7): the record's end ALONE never refuses
   it; the refresh token's own checks still apply (its client, live: unexpired, not revoked, above `cut S`, not
   reused). A plain logout, the idle end and the prune revoke no refresh token, so after them a refresh with a live
   token succeeds, its ID token carries NO `sid`, and nothing is appended. `end_sessions`, a disable, the cut, a
   password reset, `end_credentials` and a reuse revoke the user's (or the family's) tokens, so after them the refresh
   is `invalid_grant`. While the record is live and lists the client, the ID token carries its `sid`; a refresh never
   appends and writes no outbox row. The refresh's ID token is issued in the transaction of its rotation, and
   the same refresh token presented again is `invalid_grant` (`refresh_survives_end`, `refresh_after_end_no_sid`,
   `refresh_appends_nothing`, `refresh_writes_no_row`, `refresh_rotates`, `refresh_refused_after_mark`; controls
   `strict_refresh_breaks_offline`, `mark_refuses_refresh`). `invalid_grant` for
   the end itself is only for a request that would bind a new `sid` to an ended record (a code's redeem). Tests:
   redeem with `offline_access`, then each of a logout, the idle prune: refresh 200, an ID token without `sid`,
   `clients` unchanged, no new outbox row; then each of `end_sessions`, a disable, a factor reset, a password reset,
   `end_credentials`, a reuse of the refresh token: refresh `invalid_grant`; a refresh token presented a second time
   after its accepted refresh: `invalid_grant`, no ID token, no outbox row.
   `token.id` is the primary key: a login or a rotation inserting a used id aborts, and the refresh commits nothing
   (`refresh_writes_no_row`, `refresh_after_end_no_sid` rest on it through `Inv.i5`; controls `dup_id_rotation_ends`,
   `rotation_reusing_id_refused`). Test: an insert of a used token id fails with 23505.
2. ONE trigger on `public.sessions`, `AFTER UPDATE OF deleted_at ... FOR EACH ROW WHEN (OLD.deleted_at IS NULL AND
   NEW.deleted_at IS NOT NULL)`, in `identity.SQL()`, inserts into `z0_outbox` one row per client of the record's
   `clients` that has a `backchannel_logout_uri`, payload `(client, sid, sub)` only (`logout_once_per_end`,
   `no_edge_repeats`). No row of `public.sessions` is hard-deleted while `deleted_at IS NULL` (a purge takes ended
   records only). Test, one per end of a browser session: a logout, `DELETE /sessions/{id}`, `end_sessions`, a disable,
   a factor reset, a password reset, `end_credentials`, the user's delete, the prune of an idle and of an expired
   session: exactly one row per such client, none for a client with no uri. A refresh reuse revokes a refresh
   family, whose record lists no client, so it writes no row (as BCL-1's second presentation); it writes rows only for
   a browser session it ends that lists clients. An update of an ended record: no new row; the
   user's erase or a purge with a live session: its records are ended first (one row per client) or the statement is
   refused, never a hard delete of a live record.
3. Two transactions ending one session (a logout racing a reuse, a mark racing the prune): one 40001 between two
   SERIALIZABLE ones, and after the retry exactly one row per client. The logout (`signOut`'s
   `endBrowserSQL`) runs at READ COMMITTED, one statement in a transaction begun explicitly so; its token UPDATE and
   `session_settle`'s record UPDATE keep `deleted_at IS NULL` in their WHERE, so racing another end it waits and
   writes nothing, or ends first and the other retries; racing a code's redeem that appends a client (Go-must 1) the
   record row is written by both, so the redeem retries and is refused, or the logout's re-read row lists the client
   and the trigger writes its row. `session_settle` is a deferred trigger, so it runs at the logout's commit and locks
   the record after the token row; a writer that locks the record and then the token (core's delete of the record and
   its cascade, the prune) may meet it in a deadlock, and the logout retries a 40P01. Tests: a logout racing
   `end_sessions`, and a logout racing a redeem, each in both orders: exactly one delivery row per participating
   client, none twice.
4. The trigger is a plain `INSERT`: no `SELECT` of `z0_outbox`, no `ON CONFLICT` on it (`step_reads_no_outbox`); test
   A6 (no SERIALIZABLE transaction reads `z0_outbox`) stays green with the trigger in place.
5. The handler `backchannel_logout` is an outbox handler: its claim, done, fail and purge are the runner's READ
   COMMITTED statements; a 200 or a 204 ends the row, and so does a 400, a 404, a 405 or a 410 (§2.8, matrix
   OIDC-BCL-2.5: a 400 is the RP's final answer; the others say the address takes no logout token); any other status,
   a timeout or a refused dial is `Retry`, and the row is dead after `N` claims; at most one POST per claim, none when
   the client has no uri at the try (`tries_bounded`). Test: an RP answering 500: exactly `N` POSTs, then dead; an RP
   answering 400, and one answering 404: one POST, the row done.
6. At each try the handler reads the client's current `backchannel_logout_uri` (none: done with no request) and signs a
   NEW token with the active signing key: header `typ: logout+jwt`, `kid`; claims `iss`, `aud` = the client id, `iat` =
   now, `exp` = now + 120 s, a new random `jti`, `events: {"http://schemas.openid.net/event/backchannel-logout": {}}`,
   `sid`, `sub`; no `nonce` (`minted_accepted`, `mint_shape`, `jti_per_try`, `signed_at_end_expires`). Test: go-oidc's
   `VerifyLogout` accepts it; a second try's `jti` differs; z0's ID tokens never carry `events`.
7. The POST goes through the CIMD fetcher's dialer made ONE shared function (`cimdfetch.go`, "the one place"): https on
   443 only, every resolved address checked at the dialer's `Control` (the address actually connected), no redirect
   followed, 5 s, a byte cap on the answer, `application/x-www-form-urlencoded` body `logout_token=...`
   (`dial_only_public`). Test: a uri resolving to 127.0.0.1, 10/8, 169.254.169.254, `::1`; a name that answers public
   then private; an RP that answers 302 to a private address: no connection to a private address, the try fails.
8. A `backchannel_logout_uri` is accepted at registration (DCR, CIMD, admin) only as an absolute https URL with no
   fragment (§2.2) on port 443 (none given, or 443): the dialer of BCL-7 never connects elsewhere, so another port is
   refused at registration (`invalid_client_metadata`) rather than accepted and never delivered. Discovery says
   `backchannel_logout_supported` and `backchannel_logout_session_supported` true. Test: `http://`, a fragment, a
   relative URL and `https://rp.example:8443/logout` are each refused at DCR, at CIMD and at the admin write.
-/

namespace Z0laws.Logout

open Z0laws.IdentityPredicates

/-! ## The delivery rows -/

/-- A participation, and a row of `z0_outbox` for the handler `backchannel_logout`: only (client, sid, sub). -/
structure LRow where
  client : ℕ
  sid : ℕ
  sub : ℕ
  deriving DecidableEq, Repr

def key (p : LRow) : ℕ × ℕ := (p.sid, p.client)

structure BSt where
  s : St
  /-- The record's `clients`: one entry per (session, client), with the session's user. -/
  parts : List LRow
  out : List LRow
  /-- The ID tokens issued with a `sid`: (client, `sid`, `sub`). -/
  ids : List LRow
  /-- The ID tokens issued with no `sid` (a refresh after its session ended): (client, `sub`). -/
  bare : List (ℕ × ℕ)

/-- The session `f` is ended: its record has `deleted_at`. -/
def ended (s : St) (f : ℕ) : Bool := s.recs.any (fun r => r.id == f && r.del)

/-- The designs the controls switch off. -/
structure BCfg where
  /-- The trigger fires on the transition only (`OLD.deleted_at IS NULL`). -/
  edge : Bool := true
  /-- Rows for every end (a trigger on `sessions`); false: only for an engine DELETE of the record (`Ev.revoke`). -/
  allEnds : Bool := true
  /-- An ID token's issue checks its browser session live in its transaction. -/
  joinCheck : Bool := true
  /-- An ID token's issue appends its client to the record's `clients` in its transaction. -/
  append : Bool := true
  /-- Control: a refresh after its session ended is refused (`invalid_grant`), the reading S2b rejects. -/
  strictRefresh : Bool := false
  /-- A refresh reads its refresh row and needs it live (`rotOk`); false: the row is only looked up. -/
  tokCheck : Bool := true

def isRevoke : Ev → Bool
  | .revoke _ => true
  | _ => false

/-- The rows a transaction from `s` to `s'` writes. -/
def rowsOf (k : BCfg) (uri : ℕ → Bool) (s s' : St) (e : Ev) (ps : List LRow) : List LRow :=
  if k.allEnds || isRevoke e then ps.filter (fun p => uri p.client && ended s' p.sid && (!k.edge || !ended s p.sid))
  else []

/-- The browser row of session `f` an ID token's issue reads. -/
def joinRow (k : BCfg) (g : Cfg) (s : St) (t f : ℕ) : Option Tk :=
  s.toks.find? (fun x => x.fam == f && x.kind == .browser && (!k.joinCheck || live t g.idle (s.users x.user) x))

inductive BEv
  | tx (t : ℕ) (e : Ev)
  /-- An ID token issued at `t` to client `c` from a code of the browser session `f`. -/
  | join (t f c : ℕ)
  /-- A refresh at `t` presenting refresh row `j` of client `c`'s `offline_access` family, first issued from a code of
  the browser session `f`: the trace's rotation of `j` (new row `i`, expiring at `e`) and its ID token, in one
  transaction. -/
  | refresh (t f c j i e : ℕ)

/-- An ID token with `sid` = `f` to client `c` for user `u`, the client appended to `clients` once. -/
def issue (k : BCfg) (b : BSt) (f c u : ℕ) : BSt :=
  if !k.append || b.parts.any (fun p => key p == (f, c)) then { b with ids := b.ids ++ [⟨c, f, u⟩] }
  else { b with parts := b.parts ++ [⟨c, f, u⟩], ids := b.ids ++ [⟨c, f, u⟩] }

/-- The refresh row `j` a refresh presents, if it passes the refresh's own checks (`rotOk`: a refresh row, live
(not revoked, unexpired, above `cut S`), its user can act) and its rotation's insert of row `i` commits (`idFree`: the
primary key refuses a used id, and the whole transaction aborts). -/
def refTok (k : BCfg) (g : Cfg) (s : St) (t j i : ℕ) : Option Tk :=
  match s.toks.find? (·.id == j) with
  | some x => if (!k.tokCheck || rotOk g s t t x) && idFree s i then some x else none
  | none => none

/-- The user of the record `f`. -/
def recUser (s : St) (f : ℕ) : Option ℕ := (s.recs.find? (·.id == f)).map (·.user)

/-- A committed transaction `e` of the trace at `t`, with the delivery rows its ends write. -/
def btx (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (b : BSt) (t : ℕ) (e : Ev) : BSt :=
  ⟨step g b.s (t, e), b.parts, b.out ++ rowsOf k uri b.s (step g b.s (t, e)) e b.parts, b.ids, b.bare⟩

def bstep (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (b : BSt) : BEv → BSt
  | .tx t e => btx k g uri b t e
  | .join t f c =>
    match joinRow k g b.s t f with
    | some x => issue k b f c x.user
    | none => b
  | .refresh t f c j i e =>
    match refTok k g b.s t j i with
    | none => b
    | some x =>
      match joinRow k g (btx k g uri b t (.rotate j i t e)).s t f with
      | some _ =>
        if b.parts.any (fun p => key p == (f, c)) && recUser (btx k g uri b t (.rotate j i t e)).s f == some x.user then
          { btx k g uri b t (.rotate j i t e) with ids := b.ids ++ [⟨c, f, x.user⟩] }
        else { btx k g uri b t (.rotate j i t e) with bare := b.bare ++ [(c, x.user)] }
      | none =>
        if k.strictRefresh then b else { btx k g uri b t (.rotate j i t e) with bare := b.bare ++ [(c, x.user)] }

def brun (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (b : BSt) (es : List BEv) : BSt := es.foldl (bstep k g uri) b

def b0 (users : ℕ → U) : BSt := ⟨⟨users, [], []⟩, [], [], [], []⟩

/-- The delivery rows for client `c` and session `f`. -/
def count (b : BSt) (c f : ℕ) : ℕ := b.out.countP (fun r => key r == (f, c))

/-! ### Lemmas -/

/-- Records are kept, and an ended one stays ended. -/
def KeepsDel (s s' : St) : Prop := ∀ r ∈ s.recs, r.del = true → ∃ r' ∈ s'.recs, r'.id = r.id ∧ r'.del = true

theorem keepsDel_act (g : Cfg) (s : St) (t : ℕ) : ∀ e, KeepsDel s (act g s t e)
  | .login k a f i τ e => by
    intro r hr hd
    simp only [act]
    split_ifs
    · exact ⟨r, List.mem_append_left _ hr, rfl, hd⟩
    · exact ⟨r, hr, rfl, hd⟩
  | .rotate j i τ e => by
    intro r hr hd
    refine ⟨r, ?_, rfl, hd⟩
    simp only [act]
    split
    · split_ifs
      · exact hr
      · exact hr
    · exact hr
  | .touch j => by
    intro r hr hd
    refine ⟨r, ?_, rfl, hd⟩
    simp only [act]
    split
    · split_ifs
      · exact hr
      · exact hr
    · exact hr
  | .revoke f => fun r hr hd => ⟨r, hr, rfl, hd⟩
  | .mark a d => fun r hr hd => ⟨r, hr, rfl, hd⟩
  | .enable a => fun r hr hd => ⟨r, hr, rfl, hd⟩
  | .udel a => fun r hr hd =>
    ⟨_, List.mem_map_of_mem hr, by split_ifs <;> rfl, by split_ifs <;> simp [hd]⟩
  | .settleLater => fun r hr hd => ⟨settleRec s.toks r, List.mem_map_of_mem hr, settleRec_id _ _, by simp [settleRec, hd]⟩
  | .prune idle => fun r hr hd =>
    ⟨_, List.mem_map_of_mem hr, by split_ifs <;> rfl, by split_ifs <;> simp [hd]⟩
  | .recDel f => fun r hr hd =>
    ⟨_, List.mem_map_of_mem hr, by split_ifs <;> rfl, by split_ifs <;> simp [hd]⟩
  | .cascade p => fun r hr hd => ⟨r, hr, rfl, hd⟩

theorem keepsDel_settle (s : St) : KeepsDel s (settle s) :=
  fun r hr hd => ⟨settleRec s.toks r, List.mem_map_of_mem hr, settleRec_id _ _, by simp [settleRec, hd]⟩

theorem ended_step {g : Cfg} (hg : Sound g) {s : St} {f : ℕ} (h : ended s f = true) (te : ℕ × Ev) :
    ended (step g s te) f = true := by
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨r1, hr1, hi1, hd1⟩ := keepsDel_act g s te.1 te.2 r hr hp.2
  obtain ⟨r2, hr2, hi2, hd2⟩ := keepsDel_settle _ r1 hr1 hd1
  unfold step
  rw [post_sound hg]
  exact List.any_eq_true.2 ⟨r2, hr2, by simp [hi2, hi1, hp.1, hd2]⟩

/-- A live browser row's session is not ended (`Inv.i3`). -/
theorem not_ended_of_live {g : Cfg} {s : St} (h : Inv s) {t f : ℕ} {x : Tk} (hx : joinRow {} g s t f = some x) :
    ended s f = false := by
  have hm := List.mem_of_find?_eq_some hx
  have hp := List.find?_some hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hf, -⟩, hl⟩ := hp
  have hl' : live t g.idle (s.users x.user) x = true := by simpa using hl
  have hrv := (live_iff.1 hl').1
  rw [Bool.eq_false_iff]
  intro he
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.1 he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := h.i3 r hr hp.2 x hm (hf.trans hp.1.symm)
  rw [hrv] at this
  cases this

theorem countP_key {ps : List LRow} (h : (ps.map key).Nodup) (k : ℕ × ℕ) :
    ps.countP (fun p => key p == k) = if ps.any (fun p => key p == k) then 1 else 0 := by
  have e : ps.countP (fun p => key p == k) = (ps.map key).count k := by
    rw [List.count, List.countP_map]
    rfl
  rw [e]
  split_ifs with ha
  · have hm : k ∈ ps.map key := by
      obtain ⟨p, hp, hk⟩ := List.any_eq_true.1 ha
      exact List.mem_map.2 ⟨p, hp, by simpa using hk⟩
    exact le_antisymm (List.nodup_iff_count_le_one.1 h k) (List.count_pos_iff.2 hm)
  · rw [List.count_eq_zero]
    intro hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    exact ha (List.any_eq_true.2 ⟨p, hp, by simp⟩)

theorem countP_filter_key {ps : List LRow} (h : (ps.map key).Nodup) (f c : ℕ) (Q : LRow → Bool) (q0 : Bool)
    (hQ : ∀ p ∈ ps, key p = (f, c) → Q p = q0) :
    (ps.filter Q).countP (fun r => key r == (f, c)) = if q0 && ps.any (fun p => key p == (f, c)) then 1 else 0 := by
  rw [List.countP_filter]
  have e : ps.countP (fun p => key p == (f, c) && Q p) = ps.countP (fun p => key p == (f, c) && q0) := by
    apply List.countP_congr
    intro p hp
    by_cases hk : key p = (f, c)
    · simp [hk, hQ p hp hk]
    · simp [hk]
  rw [e]
  cases q0
  · simp
  · simpa using countP_key h (f, c)

/-- What every state of the design keeps. -/
structure BInv (uri : ℕ → Bool) (b : BSt) : Prop where
  inv : Inv b.s
  nd : (b.parts.map key).Nodup
  cnt : ∀ c f, count b c f = if ended b.s f && uri c && b.parts.any (fun p => key p == (f, c)) then 1 else 0
  rows : ∀ r ∈ b.out, r ∈ b.parts ∧ ended b.s r.sid = true

theorem binv_issue {uri : ℕ → Bool} {b : BSt} (h : BInv uri b) {f c u : ℕ} (hne : ended b.s f = false) :
    BInv uri (issue {} b f c u) := by
  unfold issue
  split_ifs with ha
  · exact ⟨h.inv, h.nd, h.cnt, h.rows⟩
  · have ha : ¬ b.parts.any (fun p => key p == (f, c)) = true := fun h' => ha (by simp [h'])
    refine ⟨h.inv, ?_, fun c' f' => ?_, fun r hr => ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h.nd, List.nodup_singleton _, ?_⟩
      intro y hy z hz
      rw [List.mem_singleton] at hz
      subst hz
      rintro rfl
      obtain ⟨p, hp, hk⟩ := List.mem_map.1 hy
      refine ha (List.any_eq_true.2 ⟨p, hp, ?_⟩)
      show (key p == (f, c)) = true
      rw [hk]
      simp [key]
    · have hc := h.cnt c' f'
      simp only [count] at hc ⊢
      rw [hc, List.any_append]
      by_cases hk : (f', c') = (f, c)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp [hne]
      · have : (List.any [⟨c, f, u⟩] fun p => key p == (f', c')) = false := by
          simp only [List.any_cons, List.any_nil, Bool.or_false, key]
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun he => hk he.symm
        rw [this, Bool.or_false]
    · exact ⟨List.mem_append_left _ (h.rows r hr).1, (h.rows r hr).2⟩

theorem binv_tx {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) {b : BSt} (h : BInv uri b) (t : ℕ) (e : Ev) :
    BInv uri (btx {} g uri b t e) := by
    have hmono : ∀ f, ended b.s f = true → ended (step g b.s (t, e)) f = true := fun f hf => ended_step hg hf _
    have hR : rowsOf {} uri b.s (step g b.s (t, e)) e b.parts =
        b.parts.filter (fun p => uri p.client && ended (step g b.s (t, e)) p.sid && !ended b.s p.sid) := by
      simp [rowsOf]
    refine ⟨inv_step hg h.inv _, h.nd, fun c f => ?_, fun r hr => ?_⟩
    · have hadd : count (btx {} g uri b t e) c f =
          count b c f + (rowsOf {} uri b.s (step g b.s (t, e)) e b.parts).countP (fun r => key r == (f, c)) := by
        simp [btx, count]
      have hQ := countP_filter_key h.nd f c
        (fun p => uri p.client && ended (step g b.s (t, e)) p.sid && !ended b.s p.sid)
        (uri c && ended (step g b.s (t, e)) f && !ended b.s f) (by
          intro p _ hk
          have h1 : p.sid = f := congrArg Prod.fst hk
          have h2 : p.client = c := congrArg Prod.snd hk
          simp [h1, h2])
      rw [hadd, h.cnt c f, hR, hQ]
      show _ = if ended (step g b.s (t, e)) f && uri c && b.parts.any (fun p => key p == (f, c)) then 1 else 0
      have hm := hmono f
      cases h1 : ended b.s f <;> cases h2 : ended (step g b.s (t, e)) f <;> cases uri c <;>
        cases b.parts.any (fun p => key p == (f, c)) <;> simp_all
    · simp only [btx, List.mem_append] at hr
      rcases hr with hr | hr
      · exact ⟨(h.rows r hr).1, hmono _ (h.rows r hr).2⟩
      · rw [hR, List.mem_filter] at hr
        simp only [Bool.and_eq_true] at hr
        exact ⟨hr.1, hr.2.1.2⟩

theorem binv_step {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) {b : BSt} (h : BInv uri b) :
    ∀ e, BInv uri (bstep {} g uri b e)
  | .tx t e => binv_tx hg uri h t e
  | .join t f c => by
    simp only [bstep]
    split
    · rename_i x hx
      exact binv_issue h (not_ended_of_live h.inv hx)
    · exact h
  | .refresh t f c j i e => by
    have h1 := binv_tx hg uri h t (.rotate j i t e)
    simp only [bstep]
    repeat' split
    all_goals first | exact h | exact ⟨h1.inv, h1.nd, h1.cnt, h1.rows⟩

theorem binv_run {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) :
    ∀ (es : List BEv) {b : BSt}, BInv uri b → BInv uri (brun {} g uri b es)
  | [], _, h => h
  | e :: es, _, h => binv_run hg uri es (binv_step hg uri h e)

theorem binv_b0 (uri : ℕ → Bool) (users : ℕ → U) : BInv uri (b0 users) :=
  ⟨inv_empty users, by simp [b0], fun c f => by simp [count, b0, ended], fun r hr => by simp [b0] at hr⟩

/-! ### The laws -/

/-- `logout_once_per_end` (math law 3): in every reachable state, for every client `c` and session
`f`, there is exactly one delivery row `(c, f, _)` if the session is ended, `c` took part in it and has a
`backchannel_logout_uri`, and none otherwise; whichever transaction ended it (a revoke, a mark, the user's delete, the
prune), with `session_settle` in it. -/
theorem logout_once_per_end {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) (users : ℕ → U) (es : List BEv) (c f : ℕ) :
    count (brun {} g uri (b0 users) es) c f =
      if ended (brun {} g uri (b0 users) es).s f && uri c &&
        (brun {} g uri (b0 users) es).parts.any (fun p => key p == (f, c)) then 1 else 0 :=
  (binv_run hg uri es (binv_b0 uri users)).cnt c f

/-- Every delivery row is a participation of an ended session: its `sub` is the one the client's ID token named. -/
theorem rows_are_parts {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) (users : ℕ → U) (es : List BEv) :
    ∀ r ∈ (brun {} g uri (b0 users) es).out, r ∈ (brun {} g uri (b0 users) es).parts ∧
      ended (brun {} g uri (b0 users) es).s r.sid = true :=
  (binv_run hg uri es (binv_b0 uri users)).rows

/-! ### The record's `clients`: every ID token's client is listed -/

/-- Every issued ID token's (sid, client) is in the record's `clients`. -/
def Listed (b : BSt) : Prop := ∀ i ∈ b.ids, b.parts.any (fun p => key p == key i) = true

theorem listed_issue {k : BCfg} (hk : k.append = true) {b : BSt} (h : Listed b) (f c u : ℕ) :
    Listed (issue k b f c u) := by
  unfold Listed issue
  split_ifs with ha
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact h i hi
    · rw [List.mem_singleton] at hi
      subst hi
      simp only [hk, Bool.not_true, Bool.false_or] at ha
      simpa [key] using ha
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · rw [List.any_append, h i hi, Bool.true_or]
    · rw [List.mem_singleton] at hi
      subst hi
      simp [key]

theorem listed_step {k : BCfg} (hk : k.append = true) (g : Cfg) (uri : ℕ → Bool) {b : BSt} (h : Listed b) :
    ∀ e, Listed (bstep k g uri b e)
  | .tx t e => h
  | .join t f c => by
    simp only [bstep]
    split
    · exact listed_issue hk h _ _ _
    · exact h
  | .refresh t f c j i e => by
    unfold Listed
    simp only [bstep]
    split
    · exact h
    · split
      · split_ifs with hc
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact h y hy
          · rw [List.mem_singleton] at hy
            subst hy
            simp only [Bool.and_eq_true] at hc
            simpa [key, btx] using hc.1
        · exact h
      · split_ifs
        · exact h
        · exact h

theorem listed_run {k : BCfg} (hk : k.append = true) (g : Cfg) (uri : ℕ → Bool) :
    ∀ (es : List BEv) {b : BSt}, Listed b → Listed (brun k g uri b es)
  | [], _, h => h
  | e :: es, _, h => listed_run hk g uri es (listed_step hk g uri h e)

/-- `issued_sid_listed`: in every reachable state of the design, every ID token issued with `sid` = f to
client c has c in the record f's `clients` (the append is in the issue's transaction). -/
theorem issued_sid_listed (g : Cfg) (uri : ℕ → Bool) (users : ℕ → U) (es : List BEv) :
    ∀ i ∈ (brun {} g uri (b0 users) es).ids,
      (brun {} g uri (b0 users) es).parts.any (fun p => key p == key i) = true :=
  listed_run rfl g uri es (fun i hi => by simp [b0] at hi)

/-- An ID token is issued only while its session is live: an issue that commits reads a live browser row of `f`, so
the record of `f` has not ended (else the answer is `invalid_grant`). -/
theorem issue_needs_live {g : Cfg} {b : BSt} (h : Inv b.s) (uri : ℕ → Bool) (t f c : ℕ)
    (hi : (bstep {} g uri b (.join t f c)).ids ≠ b.ids) : ended b.s f = false := by
  simp only [bstep] at hi
  split at hi
  · rename_i x hx
    exact not_ended_of_live h hx
  · exact absurd rfl hi

/-- Every client that holds an ID token of an ended session and has a `backchannel_logout_uri` has exactly one
delivery row for it (`issued_sid_listed` and `logout_once_per_end`). -/
theorem issued_gets_logout {g : Cfg} (hg : Sound g) (uri : ℕ → Bool) (users : ℕ → U) (es : List BEv) (i : LRow)
    (hi : i ∈ (brun {} g uri (b0 users) es).ids) (he : ended (brun {} g uri (b0 users) es).s i.sid = true)
    (hu : uri i.client = true) : count (brun {} g uri (b0 users) es) i.client i.sid = 1 := by
  have h2 : (brun {} g uri (b0 users) es).parts.any (fun p => key p == (i.sid, i.client)) = true :=
    issued_sid_listed g uri users es i hi
  rw [logout_once_per_end hg uri users es, he, hu, h2]
  rfl

/-! ### A refresh after the end (OIDC-BCL-2.7) -/

/-- A rotation ends no session. Under the invariant, whose token ids are a key (`Inv.i5`, `token.id` the primary key),
every record not ended keeps an unrevoked row through the rotation: a family other than the presented row's keeps its
rows, and the presented row's family gains the new row, so the settle of the rotation's transaction ends nothing. -/
theorem ended_rotate {g : Cfg} (hg : Sound g) {s : St} (h : Inv s)
    (t j i τ e f : ℕ) : ended (step g s (t, .rotate j i τ e)) f = ended s f := by
  have hu := h.i5
  have hrecs : (act g s t (.rotate j i τ e)).recs = s.recs := by
    simp only [act]; split <;> (try split_ifs) <;> rfl
  have hun : ∀ r ∈ s.recs, r.del = false → hasUnrev (act g s t (.rotate j i τ e)).toks r.id = true := by
    intro r hr hd
    obtain ⟨y, hy, hp⟩ := List.any_eq_true.1 (h.i4 r hr hd).1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
    simp only [act]
    split
    · rename_i x hx
      split_ifs
      · by_cases hj : y.id = j
        · have hxj : x.id = j := by simpa using List.find?_some hx
          have hyx : y = x := List.inj_on_of_nodup_map hu hy (List.mem_of_find?_eq_some hx) (hj.trans hxj.symm)
          subst hyx
          simp [hasUnrev, hp.1]
        · refine List.any_eq_true.2 ⟨y, List.mem_append_left _ (List.mem_map.2 ⟨y, hy, by simp [hj]⟩), ?_⟩
          simp [hp.1, hp.2]
      · exact List.any_eq_true.2 ⟨y, hy, by simp [hp.1, hp.2]⟩
    · exact List.any_eq_true.2 ⟨y, hy, by simp [hp.1, hp.2]⟩
  have hdel : ∀ r ∈ s.recs, (settleRec (act g s t (.rotate j i τ e)).toks r).del = r.del := by
    intro r hr
    unfold settleRec
    cases hd : r.del
    · simp [hun r hr hd]
    · simp [hd]
  simp only [step, post_sound hg, settle, ended, hrecs, List.any_map]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by rwa [settleRec_id] at h1, by rwa [hdel r hr] at h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, by rwa [settleRec_id], by rwa [hdel r hr]⟩

/-- A rotation's transaction writes no delivery row (`ended_rotate`; the trigger fires on the transition only). -/
theorem rotate_rows_none {k : BCfg} (hk : k.edge = true) {g : Cfg} (hg : Sound g) {s : St} (h : Inv s)
    (uri : ℕ → Bool) (t j i τ e : ℕ) (ps : List LRow) :
    rowsOf k uri s (step g s (t, .rotate j i τ e)) (.rotate j i τ e) ps = [] := by
  unfold rowsOf
  split_ifs
  · rw [List.filter_eq_nil_iff]
    intro p _
    rw [ended_rotate hg h, hk]
    cases ended s p.sid <;> simp
  · rfl

/-- M-A: the end of a session alone refuses no refresh. When the presented refresh row is live (`rotOk`) and the new
row's id is free (`idFree`), the refresh
issues one ID token, whether or not its session `f` ended: with `sid` = f while `f` is live and lists the client,
without a `sid` otherwise. -/
theorem refresh_survives_end {g : Cfg} {b : BSt} (uri : ℕ → Bool) (t f c j i e : ℕ) {x : Tk}
    (hx : refTok {} g b.s t j i = some x) :
    (bstep {} g uri b (.refresh t f c j i e)).ids.length + (bstep {} g uri b (.refresh t f c j i e)).bare.length =
      b.ids.length + b.bare.length + 1 := by
  simp only [bstep, hx]
  split
  · split_ifs <;> simp [btx] <;> omega
  · simp [btx]
    omega

/-- A refresh writes no delivery row: its rotation ends no session (`rotate_rows_none`), and its ID token writes none.
Under the invariant (token ids a key, `Inv.i5`). -/
theorem refresh_writes_no_row {k : BCfg} (hk : k.edge = true) {g : Cfg} (hg : Sound g) {b : BSt} (h : Inv b.s)
    (uri : ℕ → Bool) (t f c j i e : ℕ) :
    (bstep k g uri b (.refresh t f c j i e)).out = b.out := by
  have h0 : (btx k g uri b t (.rotate j i t e)).out = b.out := by
    simp [btx, rotate_rows_none hk hg h]
  simp only [bstep]
  repeat' split
  all_goals simp [h0]

/-- M2: a refresh after its session ended binds no `sid`: it appends nothing to `clients`, issues no ID token with a
`sid`, and writes no delivery row. Only a request that would bind a new `sid` to an ended session (a code's redeem,
`issue_needs_live`) gets `invalid_grant` for the end. -/
theorem refresh_after_end_no_sid {g : Cfg} (hg : Sound g) {b : BSt} (h : Inv b.s)
    (uri : ℕ → Bool) (t f c j i e : ℕ) (he : ended b.s f = true) :
    (bstep {} g uri b (.refresh t f c j i e)).ids = b.ids ∧ (bstep {} g uri b (.refresh t f c j i e)).parts = b.parts ∧
      (bstep {} g uri b (.refresh t f c j i e)).out = b.out := by
  have hjr : joinRow {} g (btx {} g uri b t (.rotate j i t e)).s t f = none := by
    cases hx : joinRow {} g (btx {} g uri b t (.rotate j i t e)).s t f with
    | none => rfl
    | some x =>
      have h1 := not_ended_of_live (inv_step hg h (t, .rotate j i t e)) hx
      rw [ended_step hg he] at h1
      cases h1
  refine ⟨?_, ?_, refresh_writes_no_row rfl hg h uri t f c j i e⟩
  all_goals
    simp only [bstep]
    split
    · rfl
    · simp only [hjr, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- A refresh never appends to `clients` (a client that never redeemed a code in `f` gets no `sid`
of `f`). -/
theorem refresh_appends_nothing (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (b : BSt) (t f c j i e : ℕ) :
    (bstep k g uri b (.refresh t f c j i e)).parts = b.parts := by
  simp only [bstep]
  repeat' split
  all_goals rfl

/-- The refresh IS the trace's rotation. An accepted refresh commits the rotation of its presented row `j`,
which ends `j` in the same statement (`used_at` and soft delete, `IdentityPredicates.rotate_ends_presented`); so the
same row presented again, at any instant, by any client, for any session, is refused: the refresh event is refused
and changes nothing. In Go a second presentation outside the grace window is a reuse, and its family revoke is a
separate event of the trace, a `tx (.revoke fam)`; it writes no delivery row, because a refresh family's record lists
no client (`join` reads browser rows only). -/
theorem refresh_rotates {g : Cfg} (uri : ℕ → Bool) (b : BSt) (t f c j i e : ℕ) {x : Tk}
    (hx : refTok {} g b.s t j i = some x) :
    (bstep {} g uri b (.refresh t f c j i e)).s = step g b.s (t, .rotate j i t e) ∧
      ∀ t' f' c' i' e', bstep {} g uri (bstep {} g uri b (.refresh t f c j i e)) (.refresh t' f' c' j i' e') =
        bstep {} g uri b (.refresh t f c j i e) := by
  have hs : (bstep {} g uri b (.refresh t f c j i e)).s = step g b.s (t, .rotate j i t e) := by
    simp only [bstep, hx]
    split
    · split_ifs <;> rfl
    · rfl
  refine ⟨hs, fun t' f' c' i' e' => ?_⟩
  have hf : b.s.toks.find? (·.id == j) = some x ∧ rotOk g b.s t t x = true ∧ idFree b.s i = true := by
    unfold refTok at hx
    split at hx
    · rename_i y hy
      by_cases hr : rotOk g b.s t t y = true <;> by_cases hi : idFree b.s i = true
      · simp [hr, hi] at hx; subst hx; exact ⟨hy, hr, hi⟩
      all_goals simp_all
    · cases hx
  have hfind : (bstep {} g uri b (.refresh t f c j i e)).s.toks.find? (·.id == j) = some { x with revoked := true } := by
    rw [hs]
    simp only [step, post_toks]
    exact (rotate_ends_presented hf.1 hf.2.1 hf.2.2).1
  have hnone : refTok {} g (bstep {} g uri b (.refresh t f c j i e)).s t' j i' = none := by
    unfold refTok
    rw [hfind]
    simp [rotOk, live]
  generalize bstep {} g uri b (.refresh t f c j i e) = b' at hnone ⊢
  simp only [bstep, hnone]

/-- A mark (`end_sessions`, a disable, a factor reset, a password reset, `end_credentials`) revokes every token of its
user in its transaction (`users_cut_tokens` under the floor of `mark_floor`). -/
theorem mark_revokes_all (g : Cfg) (s : St) (t a : ℕ) (d : Bool) :
    ∀ y ∈ (step g s (t, .mark a d)).toks, y.user = a → y.revoked = true := by
  intro y hy hu
  simp only [step, post_toks, act] at hy
  obtain ⟨x, hx, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem hy
  · rw [setUser_toks] at hx
    by_contra hr
    rw [Bool.not_eq_true] at hr
    have hlt := lt_of_le_of_lt (made_le_issued hx hu hr) (issued_lt_floor s a t)
    simp [hu, above_markUser hlt] at hp
  · rfl

/-- M-A: after a revoking end (a mark), a refresh presenting any refresh row of that user is refused
(`invalid_grant`): no ID token, with or without `sid`. -/
theorem refresh_refused_after_mark (g : Cfg) (uri : ℕ → Bool) (b : BSt) (t a : ℕ) (d : Bool) (t' f c j i e : ℕ)
    (hj : ∀ x ∈ (bstep {} g uri b (.tx t (.mark a d))).s.toks, x.id = j → x.user = a) :
    (bstep {} g uri (bstep {} g uri b (.tx t (.mark a d))) (.refresh t' f c j i e)).ids =
        (bstep {} g uri b (.tx t (.mark a d))).ids ∧
      (bstep {} g uri (bstep {} g uri b (.tx t (.mark a d))) (.refresh t' f c j i e)).bare =
        (bstep {} g uri b (.tx t (.mark a d))).bare := by
  have hr : refTok {} g (bstep {} g uri b (.tx t (.mark a d))).s t' j i = none := by
    unfold refTok
    cases hx : (bstep {} g uri b (.tx t (.mark a d))).s.toks.find? (·.id == j) with
    | none => rfl
    | some x =>
      have hm := List.mem_of_find?_eq_some hx
      have hid : x.id = j := by simpa using List.find?_some hx
      have hrv : x.revoked = true := mark_revokes_all g b.s t a d x hm (hj x hm hid)
      have : rotOk g (bstep {} g uri b (.tx t (.mark a d))).s t' t' x = false := by
        simp [rotOk, live, hrv]
      simp [this]
  generalize bstep {} g uri b (.tx t (.mark a d)) = b' at hr ⊢
  simp only [bstep, hr]
  exact ⟨trivial, trivial⟩

/-- A refresh's state, rows and `clients` are those of its rotation's transaction, or unchanged when refused. -/
theorem refresh_frame (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (b : BSt) (t f c j i e : ℕ) :
    let no := (refTok k g b.s t j i).isNone || ((joinRow k g (step g b.s (t, .rotate j i t e)) t f).isNone && k.strictRefresh)
    (bstep k g uri b (.refresh t f c j i e)).out = (if no then b.out else (btx k g uri b t (.rotate j i t e)).out) ∧
      (bstep k g uri b (.refresh t f c j i e)).s = (if no then b.s else (btx k g uri b t (.rotate j i t e)).s) ∧
      (bstep k g uri b (.refresh t f c j i e)).parts = b.parts := by
  intro no
  simp only [no, bstep]
  repeat' split
  all_goals (try split_ifs) <;> simp_all [btx]

/-- Kept: the rows a transaction writes do not depend on what `z0_outbox` holds (the trigger reads no outbox row;
it only inserts). -/
theorem step_reads_no_outbox (k : BCfg) (g : Cfg) (uri : ℕ → Bool) (s : St) (ps o is : List LRow)
    (bs : List (ℕ × ℕ)) (e : BEv) :
    (bstep k g uri ⟨s, ps, o, is, bs⟩ e).out = o ++ (bstep k g uri ⟨s, ps, [], is, bs⟩ e).out ∧
      (bstep k g uri ⟨s, ps, o, is, bs⟩ e).s = (bstep k g uri ⟨s, ps, [], is, bs⟩ e).s ∧
      (bstep k g uri ⟨s, ps, o, is, bs⟩ e).parts = (bstep k g uri ⟨s, ps, [], is, bs⟩ e).parts := by
  cases e with
  | tx t e => simp [bstep, btx]
  | join t f c =>
    simp only [bstep, issue]
    repeat' split
    all_goals simp
  | refresh t f c j i e =>
    obtain ⟨h1, h2, h3⟩ := refresh_frame k g uri ⟨s, ps, o, is, bs⟩ t f c j i e
    obtain ⟨h1', h2', h3'⟩ := refresh_frame k g uri ⟨s, ps, [], is, bs⟩ t f c j i e
    rw [h1, h2, h3, h1', h2', h3']
    split_ifs <;> simp_all [btx]

/-! ### Witnesses and controls -/

def gB : Cfg := { idle := 5, abs := 100 }

/-- The witnesses run the design: `gB` meets the hypothesis of the laws. -/
theorem gB_sound : Sound gB := ⟨rfl, rfl, rfl⟩
def uriB : ℕ → Bool := fun c => c == 3

/-- User 1's browser session 7 at 10; client 3 (with a uri) and client 4 (none) get ID tokens at 11. -/
def startB : List BEv := [.tx 10 (.login .browser 1 7 1 10 0), .join 11 7 3, .join 11 7 4]

def cnt (k : BCfg) (es : List BEv) (c : ℕ) : ℕ := count (brun k gB uriB (b0 fun _ => {}) es) c 7

/-- Non-vacuity: before the end no row; each kind of end (a revoke: a logout or a reuse; a mark: `end_sessions`, a
disable, a reset; the user's delete; the prune of an idle and of an expired session) writes one row for client 3 and
none for client 4; both clients' ID tokens are issued; later events add none. -/
theorem logout_witness :
    cnt {} startB 3 = 0 ∧
    cnt {} (startB ++ [.tx 12 (.revoke 7)]) 3 = 1 ∧
    cnt {} (startB ++ [.tx 12 (.mark 1 false)]) 3 = 1 ∧
    cnt {} (startB ++ [.tx 12 (.mark 1 true)]) 3 = 1 ∧
    cnt {} (startB ++ [.tx 12 (.udel 1)]) 3 = 1 ∧
    cnt {} (startB ++ [.tx 20 (.prune 5)]) 3 = 1 ∧
    cnt {} (startB ++ [.tx 200 (.prune 1000)]) 3 = 1 ∧
    (brun {} gB uriB (b0 fun _ => {}) startB).ids.length = 2 ∧
    cnt {} (startB ++ [.tx 12 (.mark 1 false)]) 4 = 0 ∧
    cnt {} (startB ++ [.tx 12 (.mark 1 false), .tx 13 (.enable 1), .tx 14 (.udel 1), .tx 30 (.prune 5),
      .tx 31 (.revoke 7)]) 3 = 1 := by
  decide

/-- Control (rows only from an engine DELETE of the record): `end_sessions` ends the session through
`session_settle` and the client gets no row; it keeps its session. -/
theorem engine_events_miss_cut :
    ended (brun { allEnds := false } gB uriB (b0 fun _ => {}) (startB ++ [.tx 12 (.mark 1 false)])).s 7 = true ∧
      cnt { allEnds := false } (startB ++ [.tx 12 (.mark 1 false)]) 3 = 0 ∧
      cnt {} (startB ++ [.tx 12 (.mark 1 false)]) 3 = 1 := by
  decide

/-- Control (the trigger without `OLD.deleted_at IS NULL`): the user's delete after `end_sessions` updates the ended
record again, and a second row is written. -/
theorem no_edge_repeats :
    cnt { edge := false } (startB ++ [.tx 12 (.mark 1 false), .tx 13 (.udel 1)]) 3 = 2 := by
  decide

/-- Control (an ID token issued after the end): client 3's code is redeemed at 13, after `end_sessions` at 12; it
takes part in an ended session and no row will ever end it. With the check the redeem records nothing. -/
theorem join_unchecked_strands :
    let es : List BEv := [.tx 10 (.login .browser 1 7 1 10 0), .tx 12 (.mark 1 false), .join 13 7 3, .tx 14 (.enable 1)]
    (brun { joinCheck := false } gB uriB (b0 fun _ => {}) es).parts.any (fun p => key p == (7, 3)) = true ∧
      ended (brun { joinCheck := false } gB uriB (b0 fun _ => {}) es).s 7 = true ∧
      cnt { joinCheck := false } es 3 = 0 ∧
      (brun {} gB uriB (b0 fun _ => {}) es).parts = [] := by
  decide

/-- Control (an ID token issued without the append to `clients`): client 3 gets an ID token of session 7, the session
ends by `end_sessions`, and no row is written: the client keeps a session z0 ended. With the append, one row. -/
theorem issue_without_append :
    let es : List BEv := startB ++ [.tx 12 (.mark 1 false)]
    (brun { append := false } gB uriB (b0 fun _ => {}) es).ids.any (fun i => key i == (7, 3)) = true ∧
      ended (brun { append := false } gB uriB (b0 fun _ => {}) es).s 7 = true ∧
      cnt { append := false } es 3 = 0 ∧ cnt {} es 3 = 1 := by
  decide

/-- User 1's refresh row 21 (family 20, from client 3's `offline_access` grant), made at 11, expiring at 200. -/
def startR : List BEv := startB ++ [.tx 11 (.login .refresh 1 20 21 11 200)]

/-- Witness and control: client 3 refreshes with its live row 21 while session 7 is live (an ID token with
`sid` 7) and again after the logout (an ID token without `sid`, nothing appended, the delivery row still one). The
reading that refuses a refresh after the end (`strictRefresh`) issues nothing: offline access breaks at every logout. -/
theorem strict_refresh_breaks_offline :
    let es : List BEv := startR ++ [.refresh 12 7 3 21 22 200, .tx 13 (.revoke 7), .refresh 14 7 3 22 23 200]
    (brun {} gB uriB (b0 fun _ => {}) es).ids.length = 3 ∧ (brun {} gB uriB (b0 fun _ => {}) es).bare = [(3, 1)] ∧
      (brun {} gB uriB (b0 fun _ => {}) es).parts.length = 2 ∧ cnt {} es 3 = 1 ∧
      (brun { strictRefresh := true } gB uriB (b0 fun _ => {}) es).bare = [] ∧
      (brun { strictRefresh := true } gB uriB (b0 fun _ => {}) es).ids.length = 3 := by
  decide

/-- Control: after `end_sessions` (a mark), a refresh that only looks its row up
(`tokCheck := false`) still mints an ID token; the design refuses it. Witnesses: a reuse (the revoke of family 20)
refuses it too; after the prune of the idle session 7 the live row still refreshes, without `sid`; client 9, which
never redeemed a code in session 7, gets no `sid` and is not appended; row 21 presented a second time,
after its rotation ended it, is refused (one ID token from the two). -/
theorem mark_refuses_refresh :
    let es : List BEv := startR ++ [.tx 12 (.mark 1 false), .refresh 14 7 3 21 22 200]
    (brun { tokCheck := false } gB uriB (b0 fun _ => {}) es).bare = [(3, 1)] ∧
      (brun {} gB uriB (b0 fun _ => {}) es).bare = [] ∧ (brun {} gB uriB (b0 fun _ => {}) es).ids.length = 2 ∧
      (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.tx 12 (.revoke 20), .refresh 14 7 3 21 22 200])).bare = [] ∧
      (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.tx 20 (.prune 5), .refresh 21 7 3 21 22 200])).bare = [(3, 1)] ∧
      (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.refresh 12 7 9 21 22 200])).bare = [(9, 1)] ∧
      (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.refresh 12 7 9 21 22 200])).parts.length = 2 ∧
      (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.refresh 12 7 3 21 22 200, .refresh 13 7 3 21 23 200])).bare.length
        + (brun {} gB uriB (b0 fun _ => {}) (startR ++ [.refresh 12 7 3 21 22 200, .refresh 13 7 3 21 23 200])).ids.length
        = 3 := by
  decide

/-- User 1's refresh row 1 of family 20 at 9, then a browser login of session 7 with row `k` at 10, and client 3's ID
token of session 7 at 11. -/
def esD (k : ℕ) : List BEv :=
  [.tx 9 (.login .refresh 1 20 1 9 200), .tx 10 (.login .browser 1 7 k 10 0), .join 11 7 3]

/-- The store with the browser row 2 renamed 1: two rows share an id, which no run reaches (`Inv.i5`). -/
def dupId (b : BSt) : BSt :=
  { b with s := { b.s with toks := b.s.toks.map fun x => if x.id == 2 then { x with id := 1 } else x } }

/-- Control for the key in the invariant (`Inv.i5`, `token.id` the primary key), which `refresh_writes_no_row` rests
on: in a store where the refresh row 1 of family 20 shares its id with the browser row of session 7, the refresh's
rotation ends both rows, so session 7 ends and client 3 gets a delivery row from a refresh; with distinct ids (browser
row 2) the same refresh writes none, and both ID tokens are issued. The design never reaches the shared id: the login
of the used id 1 is refused (`idFree`, 23505), so it makes no row and no session 7, and the refresh writes no row. -/
theorem dup_id_rotation_ends :
    (bstep {} gB uriB (dupId (brun {} gB uriB (b0 fun _ => {}) (esD 2))) (.refresh 12 7 3 1 22 200)).out.length = 1 ∧
      cnt {} (esD 2 ++ [.refresh 12 7 3 1 22 200]) 3 = 0 ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 2 ++ [.refresh 12 7 3 1 22 200])).ids.length = 2 ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 1)).s.toks.length = 1 ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 1)).s.recs.length = 1 ∧
      cnt {} (esD 1 ++ [.refresh 12 7 3 1 22 200]) 3 = 0 := by
  decide

/-- Control for the key check of a rotation (`idFree` in `refTok` and `act .rotate`): a refresh whose new row would
reuse the id of the browser row 2 is refused and commits nothing (the insert's 23505 aborts it): no ID token, the
presented row 1 not ended, and presented again with a free id it is accepted. -/
theorem rotation_reusing_id_refused :
    (brun {} gB uriB (b0 fun _ => {}) (esD 2 ++ [.refresh 12 7 3 1 2 200])).ids.length = 1 ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 2 ++ [.refresh 12 7 3 1 2 200])).bare = [] ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 2 ++ [.refresh 12 7 3 1 2 200])).s.toks.length = 2 ∧
      (brun {} gB uriB (b0 fun _ => {}) (esD 2 ++ [.refresh 12 7 3 1 2 200, .refresh 13 7 3 1 22 200])).ids.length = 2 := by
  decide

/-! ## The logout token, signed at delivery (§2.4, §2.6) -/

/-- The JWT `typ` header: `logout+jwt`, or an ID token's `JWT`. -/
inductive Typ | logout | jwt
  deriving DecidableEq, Repr

structure LTok where
  typ : Typ
  iss : ℕ
  aud : ℕ
  iat : ℕ
  exp : ℕ
  jti : ℕ
  sid : Option ℕ
  sub : Option ℕ
  events : Bool
  nonce : Option ℕ
  kid : ℕ
  deriving DecidableEq, Repr

/-- The token's life: 120 s (§2.4: at most two minutes RECOMMENDED). -/
def life : ℕ := 120

/-- The runner's token for a row, at delivery `now`, with a new `jti`, signed by the active key `kid`. -/
def mint (iss kid : ℕ) (r : LRow) (now jti : ℕ) : LTok :=
  ⟨.logout, iss, r.client, now, now + life, jti, some r.sid, some r.sub, true, none, kid⟩

/-- §2.6 at client `c` at instant `now`: the OP's keys, the `jti`s it has seen. -/
def rpAccepts (iss c : ℕ) (keys seen : List ℕ) (now : ℕ) (k : LTok) : Bool :=
  k.typ == .logout && k.iss == iss && k.aud == c && decide (k.iat ≤ now) && decide (now < k.exp) && k.events &&
    k.nonce.isNone && (k.sid.isSome || k.sub.isSome) && !seen.contains k.jti && keys.contains k.kid

/-- A token minted at delivery is accepted by the row's client for its whole life, and names the row's session and
user. -/
theorem minted_accepted (iss kid : ℕ) (r : LRow) (d jti : ℕ) (keys seen : List ℕ) (hk : kid ∈ keys)
    (hj : jti ∉ seen) (a : ℕ) (h1 : d ≤ a) (h2 : a < d + life) :
    rpAccepts iss r.client keys seen a (mint iss kid r d jti) = true ∧ (mint iss kid r d jti).sid = some r.sid ∧
      (mint iss kid r d jti).sub = some r.sub := by
  simp [rpAccepts, mint, h1, h2, hk, hj]

/-- `aud` binds: any other client refuses it. -/
theorem aud_binds (iss kid : ℕ) (r : LRow) (d jti : ℕ) (keys seen : List ℕ) (c a : ℕ) (hc : c ≠ r.client) :
    rpAccepts iss c keys seen a (mint iss kid r d jti) = false := by
  simp [rpAccepts, mint, Ne.symm hc]

/-- Nothing without `events` passes §2.6 (an ID token is never taken for a logout token). -/
theorem id_token_not_logout (iss c : ℕ) (keys seen : List ℕ) (a : ℕ) (k : LTok) (he : k.events = false) :
    rpAccepts iss c keys seen a k = false := by
  simp [rpAccepts, he]

theorem mint_shape (iss kid : ℕ) (r : LRow) (d jti : ℕ) :
    (mint iss kid r d jti).typ = .logout ∧ (mint iss kid r d jti).events = true ∧
      (mint iss kid r d jti).nonce = none ∧ (mint iss kid r d jti).exp - (mint iss kid r d jti).iat = 120 := by
  simp [mint, life]

/-- Each try mints a new `jti`: a second try after a lost 200 (the RP recorded the first `jti`) is accepted. -/
theorem jti_per_try (iss kid : ℕ) (r : LRow) (d1 d2 j1 j2 : ℕ) (keys : List ℕ) (hk : kid ∈ keys) (hne : j2 ≠ j1)
    (a : ℕ) (h1 : d2 ≤ a) (h2 : a < d2 + life) :
    rpAccepts iss r.client keys [j1] a (mint iss kid r d2 j2) = true := by
  have hj : j2 ∉ [j1] := by simpa using hne
  exact (minted_accepted iss kid r d2 j2 keys [j1] hk hj a h1 h2).1

/-- Control (a token signed at the end and stored in the row): the try after a back-off past two minutes carries an
expired token and the RP refuses it; the logout is lost. Signed at that try, it is accepted. -/
theorem signed_at_end_expires :
    rpAccepts 1 3 [5] [] 200 (mint 1 5 ⟨3, 7, 1⟩ 12 9) = false ∧
      rpAccepts 1 3 [5] [] 200 (mint 1 5 ⟨3, 7, 1⟩ 200 10) = true := by
  decide

/-- Control (the same `jti` at every try): a try after a lost 200 is refused as a replay. -/
theorem same_jti_retry_refused : rpAccepts 1 3 [5] [9] 30 (mint 1 5 ⟨3, 7, 1⟩ 30 9) = false := by
  decide

/-! ## The tries: the runner's transition on the row -/

open Z0Laws.Outbox in
/-- The successful claims (one POST each) of a sequence of runner transactions on one row. -/
def tries (N : ℕ) : Status → List Act → ℕ
  | _, [] => 0
  | st, a :: as => match next N st a with
    | some st' => st'.c + tries N st' as
    | none => tries N st as

open Z0Laws.Outbox in
theorem tries_le (N : ℕ) : ∀ (as : List Act) (st : Status), WF N st → tries N st as ≤ pot N st
  | [], _, _ => Nat.zero_le _
  | a :: as, st, hw => by
    simp only [tries]
    split
    · rename_i st' h
      obtain ⟨hw', hp⟩ := next_wf hw h
      have := tries_le N as st' hw'
      omega
    · exact tries_le N as st hw

open Z0Laws.Outbox in
/-- From a new row (pending, no claim), any sequence of runner transactions makes at most `N` claims: at most `N`
POSTs of the logout token. -/
theorem tries_bounded {N : ℕ} (hN : 0 < N) (d : ℕ) (as : List Act) : tries N (.pending 0 d) as ≤ N := by
  have := tries_le N as (.pending 0 d) (by simpa [WF] using hN)
  simpa [pot] using this

/-! ## The guarded dialer -/

/-- An address: is it public (not loopback, private, link-local, ...)? -/
structure Addr where
  ip : ℕ
  pub : Bool
  deriving DecidableEq, Repr

structure Url where
  https : Bool
  port : ℕ
  host : ℕ
  deriving DecidableEq, Repr

/-- The server's answer: 200 or 400 (§2.8), or a redirect. -/
inductive Ans | ok | bad | redirect (u : Url)
  deriving DecidableEq, Repr

/-- One try through the guarded dialer: https on 443 only; the name resolved at the dial (query `q`), the dialer's
`Control` checking the address it connects to; no redirect followed. The connections made. -/
def guarded (dns : ℕ → ℕ → List Addr) (q : ℕ) (u : Url) (_ans : Url → Ans) : List Addr :=
  if u.https && u.port == 443 then ((dns u.host q).filter (·.pub)).take 1 else []

/-- H3: whatever the DNS answers at each query and whatever the server answers, a try connects at most once, over https
on 443, to an address checked public at the connect. -/
theorem dial_only_public (dns : ℕ → ℕ → List Addr) (q : ℕ) (u : Url) (ans : Url → Ans) :
    (guarded dns q u ans).length ≤ 1 ∧ ∀ a ∈ guarded dns q u ans, a.pub = true ∧ u.https = true ∧ u.port = 443 := by
  unfold guarded
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨by simp, fun a ha => ⟨?_, h.1, h.2⟩⟩
    exact (List.mem_filter.1 (List.mem_of_mem_take ha)).2
  · simp

/-- Control (the address checked at one resolution, then dialled from another, as `net/http`'s own dialer would): a
rebinding name answers public at the check and `169.254.169.254` at the dial. -/
def checkThenDial (dns : ℕ → ℕ → List Addr) (q : ℕ) (u : Url) : List Addr :=
  if u.https && u.port == 443 && (dns u.host q).all (·.pub) then (dns u.host (q + 1)).take 1 else []

def rebind : ℕ → ℕ → List Addr := fun _ q => if q = 0 then [⟨1, true⟩] else [⟨169254169254, false⟩]

theorem check_then_dial_rebinds :
    checkThenDial rebind 0 ⟨true, 443, 5⟩ = [⟨169254169254, false⟩] ∧ guarded rebind 1 ⟨true, 443, 5⟩ (fun _ => .ok) = [] ∧
      ∀ a ∈ guarded rebind 0 ⟨true, 443, 5⟩ (fun _ => .ok), a.pub = true := by
  decide

/-- Control (a redirect followed, any scheme): the RP answers 302 to `http://10.0.0.1/`, and a client that follows it
connects there. -/
def follow (dns : ℕ → ℕ → List Addr) (q : ℕ) (u : Url) (ans : Url → Ans) : List Addr :=
  guarded dns q u ans ++ match ans u with
    | .redirect v => (dns v.host (q + 1)).take 1
    | _ => []

def dnsR : ℕ → ℕ → List Addr := fun h _ => if h = 5 then [⟨1, true⟩] else [⟨10000001, false⟩]

theorem redirect_followed :
    follow dnsR 0 ⟨true, 443, 5⟩ (fun _ => .redirect ⟨false, 80, 6⟩) = [⟨1, true⟩, ⟨10000001, false⟩] ∧
      guarded dnsR 0 ⟨true, 443, 5⟩ (fun _ => .redirect ⟨false, 80, 6⟩) = [⟨1, true⟩] := by
  decide

end Z0laws.Logout

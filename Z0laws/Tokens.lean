/-!
# Tokens: the lifecycle of the identity module's opaque tokens and keys

The identity module (`contrib/identity`, 0.2.0) issues opaque tokens of three kinds, the kind in the prefix: `z0at_`
access (1 h), `z0rt_` refresh (rotating, 30 d idle) and `z0k_` key (a long-lived token a user mints, for MCP clients
and scripts). The database keeps only `sha256(token)`; the Verifier dispatches on the prefix (a refresh prefix is
refused before any query), then runs ONE indexed SELECT by the digest, with no cache. A login issues an access and a
refresh token in a fresh family. `POST /token` rotates a refresh token: the old one is marked used by
`UPDATE … SET used_at = now() WHERE digest = $1 AND used_at IS NULL` and a new pair is issued into the same family,
with the same actor, scopes and audiences (a login, which no client holds, takes the module's list of today: the same scopes while the list
is the same, see "Not modelled"). A used refresh token presented again revokes its whole family (the theft
detector of RFC 9700 §2.2.2): at once, with no time test, for a public client and a login family; only AFTER a grace
(10 s) when presented by an authenticated confidential client, inside which it is only refused (a client retrying a
lost response). `POST /revoke` revokes the family of the token it is given. `POST /keys` mints a key for the caller: the
caller must hold an ACCESS token, the key's actor is the caller's actor (the body has no owner that is read), its
scopes and audiences are subsets of the caller's. A password RESET (account recovery) revokes every family of the
user, access, refresh AND keys, in the same transaction. A password CHANGE by a logged-in user is a credential cut as a
reset is: it revokes EVERY family of the user but the caller's own, the other login sessions, the keys and the
applications' tokens alike, and keeps the caller's session (an earlier
rule kept the keys and the AI connectors).
An email OTP is judged by one statement that counts and judges a guess.

Model. A row is a token: digest, kind, family, actor, scopes, audiences, `expires_at` (none for a key with no expiry),
`used_at`, `revoked_at`, and a ghost `parent` (the digest of the refresh token whose rotation issued it; the Go has no
such column, it names the successor relation of law 3). `H` is `sha256`, a parameter. The state is the list of rows
and the next fresh family. `verify` is the Verifier; the events are `login`, `refresh`, `revoke`, `mint`, `reset`,
`change`, each at a time; `step` is one event, `run` a sequence from a state, `st0` the empty store. The OTP is a separate row
with its own `guess`. The keys live in their own table in the Go (`identity_keys`); the model keeps one list of rows
with the kind, which changes nothing a law reads (a digest is unique across both: the prefixes differ).

Laws:
* `kind_separation`: an accepted token is an access token or a key, and the row found has the kind of the token's
  prefix; a refresh token never authenticates. It is NOT by construction: the SELECT is by digest only, with no kind
  column, so it holds because `H` is injective and every row's digest is `H (prefix ++ body)` (`Inv.shape`). Controls:
  `fallthrough_authenticates_refresh`, `digest_without_prefix_confuses`.
* `revocation_monotone`: after `revoke` of a token of family F, no row of F verifies at any later time, after any
  events, and no row is ever added to F. Controls: `cache_breaks_revocation` (an N-second positive cache accepts after
  the revoke), `restore_breaks_revocation` (a restore of a revoked key or family).
* `key_delete_kills`: the `DELETE` of a key by its row (whoever deletes it: the statement names no token held and no
  actor) revokes the key's family, and from then on no row of it verifies, after any events. Control:
  `key_cached_breaks` (a verifier that keeps the key past its delete).
* `rotate_once`: in every reachable store, a refresh token has at most one successor;
  `concurrent_refresh_one_wins`: of two rotations of one token that read the same snapshot, the conditional update
  lets at most one write; `refresh_after_revoke_writes_nothing`: a rotation decided before a revoke of its family and
  written after it inserts nothing (the UPDATE also has `kind = 'refresh' AND revoked_at IS NULL AND expires_at >
  now()`, `hits`). Controls: `unconditional_write_rotates_twice`, `used_only_guard_issues_into_revoked`.
* `reuse_revokes`: a used, unexpired refresh token presented again (`refresh`: a public client, a login family) revokes
  its family and issues nothing, with no time test; presented by an authenticated confidential client (`refreshConf`)
  it revokes after the grace, inside the grace the store is unchanged; `reuse_grace_cases` runs grace-1, grace and
  grace+1 (refused, refused, family revoked); `reuse_other_family_lives`: no other family changes; `public_race_revokes`:
  of two serial refreshes of one token the second revokes the family, the first one's new pair included
  (`public_race_cases` at one instant); `reuse_after_family_revoked`, `reuse_after_revoke_changes_nothing`: a used row
  whose family was revoked after the use (after any later events), presented again, changes nothing. Controls: `public_grace_keeps_thief` (ASVS V10.4.5),
  `strict_zero_misses_same_instant`, `long_grace_misses_theft`; `no_grace_revokes_retry` is the accepted cost.
  A rotation's use ENDS the row (`markUsed` stamps `used_at` and `deleted_at`, the model's `revoked`, in
  one statement), so "used" and "revoked" are two marks: the reuse path reads the presented refresh row by its digest
  whatever its end mark when `used_at` is set (`found`), never as the verifiers do. Controls: `use_deleted_blinds_reuse`
  (on every store, a reuse path that reads the row as the verifiers do, `alive`, never reaches its reuse branch) and
  `verifier_read_misses_theft` (the thief's successor stays live). Detection needs the used token UNEXPIRED: one
  presented after its own 30 d expiry revokes nothing (nothing is left to protect in its family but the newer tokens,
  which a later reuse inside 30 d would revoke).
* `erase_window_keeps_reuse` : when the retention pass erases a token row only once
  both `w` after its end and its own `expires_at` have passed, a used refresh row is kept until its `expires_at`, for
  every `w`, so every reuse the law above detects is still detected after any erase. Control
  `early_erase_misses_reuse` (a pass that ignores `expires_at` erases the used row: the theft goes unseen).
  `erase_one_clock`: with the pass's instant read once from the database's clock, the law's `te ≤ t` holds for every
  presentation whose transaction STARTS after the pass's `SELECT now()`; `eraseDue_mono` (an earlier instant erases less). Control
  `skewed_pass_misses_reuse` (a pass instant from Go's clock ahead of the database's).
* `no_escalation`: in every reachable store, every token's scopes are within what a LOGIN of its actor may carry
  (`c.grant`) and its audiences within the server's; it does not say "within the minter's": that is the one-step law
  `mint_bounded` (the minted key: kind key, the minter's actor, scopes and
  audiences subsets of the minter's, the minter an access token), `mint_owner_ignored`, `key_never_mints`,
  `rotate_keeps_grant`. Controls: `owner_from_body_escalates`, `unchecked_scopes_escalate`,
  `key_mints_key_outlives_revoke`.
* `issuer_disjoint`: a module actor (a user UUID) never equals an external issuer's actor (`idp:` + subject);
  `issuer_disjoint_prefix`: the same for any prefix whose first character is not a lowercase hex digit. Controls:
  `name_actor_collides`, `empty_prefix_collides`.
* `reset_revokes_all`: after a reset, no row the user had before it, keys included, verifies, ever
  (`reset_revokes_fams`, the lemma by families). Control: `reset_forgetting_keys`.
* `change_revokes_all_but_caller`: after a change, no row the user had in another family, keys included, verifies,
  ever; `change_keeps_caller`: every row of the caller's family is kept unchanged. Control: `change_keeping_keys`
  (the earlier change, which keeps the keys, leaves Alice's key verifying).
* `otp_single_use`, `otp_success_bound`: a challenge has at most one success and at most 3 judged guesses; a success
  was for the row's (email, purpose), the right code, before expiry. Controls: `otp_unbound_email`,
  `otp_unbound_purpose`, `otp_no_expiry_check`, `otp_stale_read_judges_more`.
* `rc_family_end_misses_successor` (control): the family end at READ COMMITTED racing a rotation
  leaves the successor live; the SERIALIZABLE retry ends it.
Witnesses: `demo_witness`, `reuse_grace_cases`, `public_race_cases`, `change_witness`, `otp_witness`, and the scenario of each control.

What the Go must satisfy (each a hypothesis or a statement of the model, and a test):
- [ ] `H` is injective on tokens (`hinj`): sha256 over the WHOLE token, prefix included (a digest of the body alone
  lets an access-prefixed copy of a refresh token authenticate: `digest_without_prefix_confuses`);
- [ ] every stored digest is `sha256(prefix(kind) ++ body)` with the row's kind (`Inv.shape`): a token is built from
  its kind's prefix, never a prefix chosen by the request;
- [ ] the prefixes `z0at_`, `z0rt_`, `z0k_` are not prefixes of one another (`kindOf_pre`);
- [ ] the Verifier refuses a refresh or unknown prefix before any query and never falls through to a lookup of
  another kind (`verify`); it answers from the row it reads, with NO positive cache;
- [ ] `digest` is the primary key (UNIQUE across tokens and keys): an insert that collides is refused (`fresh2`,
  `Inv.nodup`); a retry with new randomness is the caller's;
- [ ] a revoke sets `revoked_at` on every row of the family, and nothing ever clears it: no restore of a key, no
  update of `revoked_at` (`Keeps.revoked`); Prune only deletes, and a deleted row never verifies (`revoked_at`
  becomes `deleted_at`, the prune a soft delete, and a token row is never restored);
- [ ] core's retention pass erases a Private row only when `deleted_at + erase_after` and
  `expires_at` have both passed (`eraseDue`; `expires_at` is required, NOT NULL: the hypothesis `hex`). A used refresh
  row therefore outlives `erase_after@token` until its `expires_at`, and its replay revokes the family whatever the
  settings are (`erase_window_keeps_reuse`). No check between `erase_after@token` and `identity.token.idle_ttl` or
  `absolute_ttl` is needed. Keep `erase_after@token` ≤ `erase_after@session` (`Reference.Mono`). Test:
  `TestAPrivateRowIsKeptUntilItsExpiresAt`, and identity's `TestAUsedRefreshTokenRevokesItsFamilyAfterItsEraseWindow`.
  The law's `hte` (the pass at `te` before the presentation at `t`) puts both instants on one clock: the pass reads
  `te` ONCE, from the database (`SELECT now()` at its start), and every seed read and `due` check of the pass
  compares `deleted_at` and `expires_at` with it, never with Go's `time.Now()` or `z0.At` (`erase_one_clock`;
  `skewed_pass_misses_reuse` is the clock ahead). `now()` is the instant a transaction STARTS, so the law covers every
  presentation that starts after the pass's `SELECT now()`. Two residuals: a presentation that began before it and
  takes its snapshot after the erase committed (the gap between its BEGIN and its first statement, one round trip in
  z0's helper) can miss a row whose `expires_at` lies between its own `now()` and `te`; and the server's wall clock
  stepped back (NTP). Test: a used refresh row whose `expires_at` is a few seconds ahead,
  the pass run with Go's clock set ahead of it: the row stays, and its replay revokes the family;
- [ ] a new family (login, mint) is fresh: a UUID v4 never used before (`nextFam`);
- [ ] EACH of refresh, mint, revoke, reset and change is ONE SERIALIZABLE transaction that includes the READ of the
  presented token (retried on 40001 and 40P01): `run` is the serial order only then. A mint that read the minter's
  token before a concurrent reset and inserted after it would leave a key that survives the reset (an audit's
  probe); the model has no such interleaving because of this hypothesis. `/revoke` stays SERIALIZABLE:
  at READ COMMITTED its family end misses the successor a concurrent rotation inserts
  (`rc_family_end_misses_successor`). Test: a revoke of a refresh token racing its rotation (the rotation's UPDATE
  holding the presented row): after both, no row of the family verifies;
- [ ] the rotation is ONE statement `UPDATE … SET used_at = now() WHERE digest = $1 AND kind = 'refresh' AND used_at
  IS NULL AND revoked_at IS NULL AND expires_at > now() RETURNING` and the new pair is inserted only when it returned
  the row (`rotate`, `hits`); without `revoked_at IS NULL` a refresh racing a revoke issues into the revoked family
  (`used_only_guard_issues_into_revoked`); the read of the refresh token checks `kind = 'refresh'` too
  (`stepRefresh`); the same statement also sets `deleted_at = now()`, and its WHERE reads `deleted_at IS
  NULL` in place of `revoked_at IS NULL` (`markUsed`);
- [ ] the reuse check has NO time test for a public client and a login family (a used, unexpired token presented
  again revokes, at the same instant too), and is `used_at + grace < now()` (strictly after) only when the request
  authenticated a confidential client (`reuseHit`); the revoke of the family commits even though the answer is
  `invalid_grant`; the read of the presented refresh row is by digest WHATEVER its `deleted_at` when `used_at` is
  set (`found`; `use_deleted_blinds_reuse`);
- [ ] a rotated pair copies the parent's actor, scopes and audiences; the scopes of a login's own family are `c.grant` as it is now (no `resource` narrowing is modelled: a narrower
  audience keeps the law, a wider one breaks it);
- [ ] `POST /keys` reads the principal of an ACCESS token (`Claims["token_kind"]`), the key's actor is
  `Principal.Actor`, and a scope or audience outside the caller's is a 403 (refused, not intersected);
- [ ] a login carries only scopes within the user's grant (`c.grant`) and audiences of the server (`c.auds`);
- [ ] a module actor is the lowercase UUID string of the user; the IdP verifier uses `WithActorPrefix("idp:")`, or any
  prefix whose first character is not in `[0-9a-f]` (an empty prefix or `a:` breaks `issuer_disjoint_prefix`);
- [ ] a password reset revokes every family of the user, keys included, AND deletes every open OTP of the user, in
  the same transaction (the OTP deletion is not modelled);
- [ ] a password change needs an ACCESS token of the person's own login and revokes, in its one transaction, every
  family of the user but the caller's: the other login families (`revokeOthers`), the applications' tokens
  (`revokeClientTokens`) and the keys (`cutRows`) (`changeFams`). Tests:
  `TestPasswordChange` (the key made before the change: 401), `TestAPasswordChangeEndsTheGrantsAndSoTheApplicationsTokens`;
- [ ] a login or a reset by OTP on a user whose email is NOT verified clears the password and revokes every token of
  the user (pre-hijack; not modelled: the model has no verified flag);
- [ ] the OTP guess is one statement (id, email, purpose, unused, unexpired, attempts < 3, in
  the WHERE; the attempt counted and the code judged together).

Not modelled: `c.grant` that grows from one release to the next (a login's pair is then wider than its parent and still
within `c.grant`, which is what `no_escalation` bounds; a client's family is never widened); SHA-256 and the randomness of `crypto/rand` (the digest is an injective key: the hypothesis `hinj`;
the bodies are inputs of the events); the clock (an event carries its time, and nothing orders them: the laws hold for
any times); the database retry on 40001 (SERIALIZABLE makes the committed events a serial order, which `run` is; two
rotations that read one snapshot are `concurrent_refresh_one_wins`); `last_used_at` (a write at most once a minute, a
non-law: no decision reads it); the 90 d absolute lifetime of a family (no law reads it: the
retention pass keeps a row until its own `expires_at`, `erase_window_keeps_reuse`); the `resource` parameter of `/token`; key
names and `prefix` display; Prune; the 503 of a pool error; email delivery; the password check of a login and the
rate limits; the OTP's issue (one row per challenge, `id_digest` its primary key: guesses on other challenges
touch other rows).
-/

namespace Z0laws.Tokens

abbrev Time := Nat
abbrev Family := Nat
abbrev Scope := Nat
abbrev Aud := Nat
abbrev Token := List Char
abbrev Digest := List Char
abbrev Actor := List Char

/-- The three kinds of token. -/
inductive Kind
  | access
  | refresh
  | key
  deriving DecidableEq, Repr

/-- The prefix of each kind. -/
def pre : Kind → List Char
  | .access => ['z', '0', 'a', 't', '_']
  | .refresh => ['z', '0', 'r', 't', '_']
  | .key => ['z', '0', 'k', '_']

/-- The prefix dispatch: the kind whose prefix starts the token, none for any other token. -/
def kindOf (t : Token) : Option Kind :=
  if (pre .access).isPrefixOf t then some .access
  else if (pre .refresh).isPrefixOf t then some .refresh
  else if (pre .key).isPrefixOf t then some .key
  else none

/-- A token built with a kind's prefix is dispatched to that kind: no prefix is a prefix of another. -/
theorem kindOf_pre (k : Kind) (b : List Char) : kindOf (pre k ++ b) = some k := by
  cases k <;> simp [kindOf, pre, List.isPrefixOf]

theorem pre_inj {k k' : Kind} {b b' : List Char} (h : pre k ++ b = pre k' ++ b') : k = k' := by
  have e := kindOf_pre k b
  rw [h, kindOf_pre] at e
  exact (Option.some.inj e).symm

/-! ## Actors -/

/-- A user id: a UUID, 32 hex digits. -/
structure Uuid where
  nib : List (Fin 16)
  len : nib.length = 32
  deriving DecidableEq

def hexDigits : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def hex (n : Fin 16) : Char := hexDigits.getD n.val '0'

/-- The module's actor of a user: the lowercase UUID string, 8-4-4-4-12. -/
def userActor (u : Uuid) : Actor :=
  let h := u.nib.map hex
  h.take 8 ++ ['-'] ++ (h.drop 8).take 4 ++ ['-'] ++ (h.drop 12).take 4 ++ ['-'] ++ (h.drop 16).take 4 ++ ['-'] ++
    h.drop 20

/-- The actor of an external issuer's subject (`WithActorPrefix("idp:")`). -/
def idpActor (sub : List Char) : Actor := ['i', 'd', 'p', ':'] ++ sub

theorem hex_mem (n : Fin 16) : hex n ∈ hexDigits := by revert n; decide

/-- Law 6 for any issuer prefix: a module actor never equals an external actor whose prefix starts with a character
that is not a lowercase hex digit. -/
theorem issuer_disjoint_prefix (u : Uuid) (p sub : List Char) (hp : ∃ ch rest, p = ch :: rest ∧ ch ∉ hexDigits) :
    userActor u ≠ p ++ sub := by
  obtain ⟨ch, rest, rfl, hch⟩ := hp
  obtain ⟨nib, hl⟩ := u
  match nib, hl with
  | a :: tl, _ =>
    simp only [userActor, List.map_cons, List.take_succ_cons, List.cons_append, ne_eq, List.cons.injEq, not_and]
    intro h
    exact absurd (h ▸ hex_mem a) hch

/-- Law 6, "module actors (user ids) and the actors of an external issuer (`idp:`) are disjoint, so one principal
cannot be both": a UUID string starts with a hex digit, never with `i`. -/
theorem issuer_disjoint (u : Uuid) (sub : List Char) : userActor u ≠ idpActor sub :=
  issuer_disjoint_prefix u _ sub ⟨'i', ['d', 'p', ':'], rfl, by decide⟩

/-- Control: "with an empty issuer prefix, an IdP subject spelled as a user's UUID is that user". -/
theorem empty_prefix_collides (u : Uuid) : userActor u = ([] : List Char) ++ userActor u := rfl

/-- A module actor taken from a name the user chooses. -/
def nameActor (name : List Char) : Actor := name

/-- Control: "an actor taken from a chosen name lets a user named `idp:alice` be the IdP's `alice`". -/
theorem name_actor_collides : nameActor "idp:alice".toList = idpActor "alice".toList := by decide

/-! ## Rows, the store, the Verifier -/

/-- A token row. `parent` is a ghost: the refresh token whose rotation issued the row. -/
structure Row where
  digest : Digest
  kind : Kind
  family : Family
  actor : Actor
  scopes : List Scope
  aud : List Aud
  expires : Option Time
  used : Option Time
  revoked : Option Time
  parent : Option Digest
  deriving DecidableEq, Repr

/-- The store: the rows and the next fresh family. -/
structure St where
  rows : List Row
  nextFam : Family
  deriving DecidableEq, Repr

/-- The module's settings: lifetimes, the reuse grace, the scopes a login of an actor may carry, the server's
audiences (`<resource>`, `<resource>/mcp`) and the audience of `POST /keys`. -/
structure Conf where
  accessTTL : Time
  refreshTTL : Time
  grace : Time
  grant : Actor → List Scope
  auds : List Aud
  api : Aud

def unexpired (t : Time) : Option Time → Bool
  | none => true
  | some e => decide (t < e)

/-- A live row at `t`: not revoked, not expired. -/
def alive (t : Time) (r : Row) : Bool := r.revoked.isNone && unexpired t r.expires

/-- The indexed SELECT by digest. -/
def lookup (s : St) (d : Digest) : Option Row := s.rows.find? (fun r => decide (r.digest = d))

/-- The Verifier: dispatch on the prefix (refresh or unknown: refused, no query), then one SELECT by the digest of the
whole token; accepted iff the row is live and its audiences hold the requested one. No kind column is compared. -/
def verify (H : Token → Digest) (s : St) (t : Time) (tok : Token) (a : Aud) : Option Row :=
  match kindOf tok with
  | some .access | some .key =>
    match lookup s (H tok) with
    | some r => if alive t r && decide (a ∈ r.aud) then some r else none
    | none => none
  | _ => none

/-! ## Events -/

/-- The body of `POST /keys`. `owner` is a user id a client may send: never read. -/
structure MintReq where
  scopes : List Scope
  aud : List Aud
  owner : Option Actor
  expires : Option Time
  body : Token

/-- The events; `ba`, `br`, `body` are the random parts of the new tokens. A `login` is a login whose credential check
passed; a `reset` is a committed password reset (account recovery); a `change` is a password change by the
user logged in with `tok`. -/
inductive Event
  | login (u : Uuid) (scopes : List Scope) (aud : List Aud) (ba br : Token)
  /-- A refresh presented by a public client or of a login family (no client authentication). -/
  | refresh (tok : Token) (ba br : Token)
  /-- A refresh presented by an AUTHENTICATED confidential client: the reuse grace applies. -/
  | refreshConf (tok : Token) (ba br : Token)
  | revoke (tok : Token)
  | mint (tok : Token) (req : MintReq)
  | reset (u : Uuid)
  | change (tok : Token)

/-- A new row of kind `k` whose token is `pre k ++ b`. -/
def mk (H : Token → Digest) (k : Kind) (b : Token) (f : Family) (a : Actor) (sc : List Scope) (au : List Aud)
    (e : Option Time) (p : Option Digest) : Row :=
  ⟨H (pre k ++ b), k, f, a, sc, au, e, none, none, p⟩

def has (s : St) (d : Digest) : Bool := s.rows.any (fun r => decide (r.digest = d))

/-- The primary key admits both new rows. -/
def fresh2 (s : St) (x y : Row) : Bool :=
  !decide (x.digest = y.digest) && !has s x.digest && !has s y.digest

/-- A rotation's use: `used_at` stamped, and the row ended in the same statement (`deleted_at`, the model's
`revoked`): the use is the row's soft delete, `used_at` its reason. -/
def markUsed (d : Digest) (t : Time) (r : Row) : Row :=
  if r.digest = d then { r with used := some t, revoked := some t } else r

/-- `UPDATE … SET revoked_at = now() WHERE family = ANY($1) AND revoked_at IS NULL`. -/
def revokeIn (fs : List Family) (t : Time) (r : Row) : Row :=
  if r.family ∈ fs ∧ r.revoked = none then { r with revoked := some t } else r

def revokeFams (s : St) (fs : List Family) (t : Time) : St := { s with rows := s.rows.map (revokeIn fs t) }

/-- The families of a user. -/
def userFams (s : St) (u : Uuid) : List Family :=
  (s.rows.filter (fun r => decide (r.actor = userActor u))).map (·.family)

/-- The families a password change by the caller `m` revokes (a change is a credential cut): every
family of the user other than the caller's own, the login sessions, the keys and the applications' tokens alike. -/
def changeFams (s : St) (m : Row) : List Family :=
  (s.rows.filter (fun r => decide (r.actor = m.actor ∧ r.family ≠ m.family))).map (·.family)

def stepLogin (c : Conf) (H : Token → Digest) (s : St) (t : Time) (u : Uuid) (sc : List Scope) (au : List Aud)
    (ba br : Token) : St × Bool :=
  let a := userActor u
  let x := mk H .access ba s.nextFam a sc au (some (t + c.accessTTL)) none
  let y := mk H .refresh br s.nextFam a sc au (some (t + c.refreshTTL)) none
  if sc.all (· ∈ c.grant a) && au.all (· ∈ c.auds) && fresh2 s x y then
    (⟨s.rows ++ [x, y], s.nextFam + 1⟩, true)
  else (s, false)

/-- Some row of the CURRENT store matches the rotation's WHERE: `digest = $1 AND used_at IS NULL`, and when `live`
also `AND kind = 'refresh' AND revoked_at IS NULL AND expires_at > now()`. -/
def hits (s : St) (d : Digest) (t : Time) (live : Bool) : Bool :=
  s.rows.any fun z => decide (z.digest = d) && z.used.isNone && (!live || (decide (z.kind = .refresh) && alive t z))

/-- The rotation's write, decided from a row `r` read before. `guard`: `none` writes unconditionally (a control),
`some live` is the conditional UPDATE above, which writes nothing when no row of the current store matches, whatever
the snapshot `r` was read from. The real one is `rotate`, `some true`. -/
def rotateW (guard : Option Bool) (c : Conf) (H : Token → Digest) (s : St) (t : Time) (d : Digest) (r : Row)
    (ba br : Token) : Option St :=
  let x := mk H .access ba r.family r.actor r.scopes r.aud (some (t + c.accessTTL)) (some d)
  let y := mk H .refresh br r.family r.actor r.scopes r.aud (some (t + c.refreshTTL)) (some d)
  if (match guard with | none => false | some live => !hits s d t live) then none
  else if fresh2 s x y then some ⟨s.rows.map (markUsed d t) ++ [x, y], s.nextFam⟩
  else none

def rotate (c : Conf) (H : Token → Digest) (s : St) (t : Time) (d : Digest) (r : Row) (ba br : Token) : Option St :=
  rotateW (some true) c H s t d r ba br

/-- The reuse test of a used, live refresh token used at `u` and presented again at `t`. With the grace (`conf`: the
refresh is presented by an AUTHENTICATED confidential client) strictly after `used + grace`; without it (a public
client, a login family) there is NO time test: the reuse revokes, at the same
instant too (`u + 0 < t` would miss it: `strict_zero_misses_same_instant`). -/
def reuseHit (conf : Bool) (c : Conf) (u t : Time) : Bool := !conf || decide (u + c.grace < t)

/-- The read of a presented refresh row by its digest. It is FOUND when unexpired and either used (ended by
its use: its end mark says nothing more, so it is not read) or not ended. A row ended without a use (its family
revoked before any use) is not found. -/
def found (t : Time) (r : Row) : Bool := (r.used.isSome || r.revoked.isNone) && unexpired t r.expires

def stepRefresh (c : Conf) (H : Token → Digest) (s : St) (t : Time) (conf : Bool) (tok ba br : Token) : St × Bool :=
  if kindOf tok = some .refresh then
    match lookup s (H tok) with
    | none => (s, false)
    | some r =>
      if found t r && decide (r.kind = .refresh) then
        match r.used with
        | some u => if reuseHit conf c u t then (revokeFams s [r.family] t, false) else (s, false)
        | none =>
          match rotate c H s t (H tok) r ba br with
          | some s' => (s', true)
          | none => (s, false)
      else (s, false)
  else (s, false)

/-- Control: the refresh step whose read of the presented row is the verifiers' (`alive`:
not ended, unexpired). Once a use ends the row, it never reaches the reuse branch. -/
def stepRefreshVG (c : Conf) (H : Token → Digest) (s : St) (t : Time) (conf : Bool) (tok ba br : Token) : St × Bool :=
  if kindOf tok = some .refresh then
    match lookup s (H tok) with
    | none => (s, false)
    | some r =>
      if alive t r && decide (r.kind = .refresh) then
        match r.used with
        | some u => if reuseHit conf c u t then (revokeFams s [r.family] t, false) else (s, false)
        | none =>
          match rotate c H s t (H tok) r ba br with
          | some s' => (s', true)
          | none => (s, false)
      else (s, false)
  else (s, false)

/-- Weakenings of the mint, for the controls; the real mint is `mintW {}`. -/
structure Weak where
  ownerFromBody : Bool := false
  noSubset : Bool := false
  keyMints : Bool := false

def mintW (w : Weak) (c : Conf) (H : Token → Digest) (s : St) (t : Time) (tok : Token) (q : MintReq) : St × Bool :=
  match verify H s t tok c.api with
  | none => (s, false)
  | some m =>
    let owner := if w.ownerFromBody then q.owner.getD m.actor else m.actor
    let k := mk H .key q.body s.nextFam owner q.scopes q.aud q.expires none
    if (w.keyMints || decide (m.kind = .access)) &&
        (w.noSubset || (q.scopes.all (· ∈ m.scopes) && q.aud.all (· ∈ m.aud))) && !has s k.digest then
      (⟨s.rows ++ [k], s.nextFam + 1⟩, true)
    else (s, false)

/-- One event at time `t`: the new store and whether the request succeeded (a revoke always answers 200). -/
def step (c : Conf) (H : Token → Digest) (s : St) (t : Time) : Event → St × Bool
  | .login u sc au ba br => stepLogin c H s t u sc au ba br
  | .refresh tok ba br => stepRefresh c H s t false tok ba br
  | .refreshConf tok ba br => stepRefresh c H s t true tok ba br
  | .revoke tok =>
    match lookup s (H tok) with
    | none => (s, true)
    | some r => (revokeFams s [r.family] t, true)
  | .mint tok q => mintW {} c H s t tok q
  | .reset u => (revokeFams s (userFams s u) t, true)
  | .change tok =>
    match verify H s t tok c.api with
    | some m => if m.kind = .access then (revokeFams s (changeFams s m) t, true) else (s, false)
    | none => (s, false)

def run (c : Conf) (H : Token → Digest) : St → List (Time × Event) → St
  | s, [] => s
  | s, (t, e) :: es => run c H (step c H s t e).1 es

def st0 : St := ⟨[], 0⟩

/-- The number of refresh successors of the refresh token of digest `d`. -/
def succs (s : St) (d : Digest) : Nat := s.rows.countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d))

/-! ## The invariant of reachable stores -/

def Shaped (H : Token → Digest) (z : Row) : Prop := ∃ b, z.digest = H (pre z.kind ++ b)

def Bounded (c : Conf) (z : Row) : Prop := (∀ x ∈ z.scopes, x ∈ c.grant z.actor) ∧ ∀ x ∈ z.aud, x ∈ c.auds

structure Inv (c : Conf) (H : Token → Digest) (s : St) : Prop where
  shape : ∀ z ∈ s.rows, Shaped H z
  fam : ∀ z ∈ s.rows, z.family < s.nextFam
  nodup : (s.rows.map Row.digest).Nodup
  succ : ∀ d, succs s d ≤ 1
  succUsed : ∀ d, 0 < succs s d → (∃ z ∈ s.rows, z.digest = d) ∧ ∀ z ∈ s.rows, z.digest = d → z.used.isSome
  bound : ∀ z ∈ s.rows, Bounded c z
  homo : ∀ z ∈ s.rows, ∀ w ∈ s.rows, z.family = w.family → (z.kind = .key ↔ w.kind = .key)

/-- What an update of rows in place keeps. -/
structure Keeps (f : Row → Row) : Prop where
  digest : ∀ z, (f z).digest = z.digest
  kind : ∀ z, (f z).kind = z.kind
  family : ∀ z, (f z).family = z.family
  actor : ∀ z, (f z).actor = z.actor
  scopes : ∀ z, (f z).scopes = z.scopes
  aud : ∀ z, (f z).aud = z.aud
  parent : ∀ z, (f z).parent = z.parent
  used : ∀ z, z.used.isSome → (f z).used.isSome
  revoked : ∀ z, z.revoked.isSome → (f z).revoked.isSome

theorem keeps_revokeIn (fs : List Family) (t : Time) : Keeps (revokeIn fs t) := by
  constructor <;> intro z <;> simp only [revokeIn] <;> split <;> simp_all

theorem keeps_markUsed (d : Digest) (t : Time) : Keeps (markUsed d t) := by
  constructor <;> intro z <;> simp only [markUsed] <;> split <;> simp_all

/-- The four shapes of a step: nothing, an update in place, new rows in a fresh family, a rotation. -/
inductive Moves (c : Conf) (H : Token → Digest) (s : St) : St → Prop
  | same : Moves c H s s
  | touch (f : Row → Row) : Keeps f → Moves c H s ⟨s.rows.map f, s.nextFam⟩
  | add (ns : List Row) :
      (∀ z ∈ ns, z.family = s.nextFam ∧ z.parent = none ∧ z.used = none ∧ Shaped H z ∧ Bounded c z) →
      (ns.map Row.digest).Nodup → (∀ z ∈ ns, ∀ w ∈ s.rows, w.digest ≠ z.digest) →
      (∀ z ∈ ns, ∀ w ∈ ns, (z.kind = .key ↔ w.kind = .key)) →
      Moves c H s ⟨s.rows ++ ns, s.nextFam + 1⟩
  | rot (r x y : Row) (t : Time) :
      r ∈ s.rows → r.revoked = none → r.used = none →
      x.kind = .access → y.kind = .refresh → y.parent = some r.digest →
      x.family = r.family → y.family = r.family → x.used = none → y.used = none →
      Shaped H x → Shaped H y → Bounded c x → Bounded c y → x.digest ≠ y.digest →
      (∀ w ∈ s.rows, w.digest ≠ x.digest ∧ w.digest ≠ y.digest) → r.kind = .refresh →
      Moves c H s ⟨s.rows.map (markUsed r.digest t) ++ [x, y], s.nextFam⟩

theorem has_false {s : St} {d : Digest} : has s d = false ↔ ∀ w ∈ s.rows, w.digest ≠ d := by
  simp [has]

theorem lookup_some {s : St} {d : Digest} {r : Row} (h : lookup s d = some r) : r ∈ s.rows ∧ r.digest = d := by
  unfold lookup at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem verify_some {H : Token → Digest} {s : St} {t : Time} {tok : Token} {a : Aud} {r : Row}
    (h : verify H s t tok a = some r) :
    r ∈ s.rows ∧ r.digest = H tok ∧ alive t r = true ∧ a ∈ r.aud ∧
      (kindOf tok = some .access ∨ kindOf tok = some .key) := by
  unfold verify at h
  split at h
  · split at h
    · rename_i r' hl
      split at h
      · rename_i ha
        cases h
        have := lookup_some hl
        simp_all
      · cases h
    · cases h
  · split at h
    · rename_i r' hl
      split at h
      · rename_i ha
        cases h
        have := lookup_some hl
        simp_all
      · cases h
    · cases h
  · cases h

theorem nodup_unique {l : List Row} (h : (l.map Row.digest).Nodup) {a b : Row} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a.digest = b.digest) : a = b := by
  induction l with
  | nil => cases ha
  | cons z l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') h.1
    · exact ih h.2 ha' hb'

theorem map_digest {f : Row → Row} (hf : Keeps f) (l : List Row) : (l.map f).map Row.digest = l.map Row.digest := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [hf.digest, ih]

theorem succs_map {f : Row → Row} (hf : Keeps f) (l : List Row) (d : Digest) :
    (l.map f).countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d)) =
      l.countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d)) := by
  rw [List.countP_map]; congr 1; funext z; simp [hf.kind, hf.parent]

theorem inv_moves {c : Conf} {H : Token → Digest} {s s' : St} (hs : Inv c H s) (m : Moves c H s s') :
    Inv c H s' := by
  cases m with
  | same => exact hs
  | touch f hf =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨b, hb⟩ := hs.shape w hw
      exact ⟨b, by rw [hf.digest, hf.kind, hb]⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      rw [hf.family]; exact hs.fam w hw
    · show (List.map Row.digest (List.map f s.rows)).Nodup
      rw [map_digest hf]; exact hs.nodup
    · intro d; unfold succs; rw [succs_map hf]; exact hs.succ d
    · intro d hd
      unfold succs at hd; rw [succs_map hf] at hd
      obtain ⟨⟨w, hw, hwd⟩, hu⟩ := hs.succUsed d hd
      refine ⟨⟨f w, List.mem_map.2 ⟨w, hw, rfl⟩, by rw [hf.digest]; exact hwd⟩, ?_⟩
      intro z hz hzd
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      exact hf.used v (hu v hv (by rw [← hf.digest]; exact hzd))
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨h1, h2⟩ := hs.bound w hw
      exact ⟨by rw [hf.scopes, hf.actor]; exact h1, by rw [hf.aud]; exact h2⟩
    · intro z hz w hw hzw
      obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
      rw [hf.kind, hf.kind]; rw [hf.family, hf.family] at hzw; exact hs.homo z0 hz0 w0 hw0 hzw
  | add ns hn hnd hfr hh =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hs.shape z hz
      · exact (hn z hz).2.2.2.1
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact Nat.lt_succ_of_lt (hs.fam z hz)
      · rw [(hn z hz).1]; exact Nat.lt_succ_self _
    · show (List.map Row.digest (s.rows ++ ns)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨hs.nodup, hnd, ?_⟩
      intro a ha b hb hab
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact hfr z hz w hw hab
    · intro d
      have : ns.countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d)) = 0 := by
        rw [List.countP_eq_zero]; intro z hz; simp [(hn z hz).2.1]
      unfold succs; rw [List.countP_append, this]; exact hs.succ d
    · intro d hd
      have h0 : ns.countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d)) = 0 := by
        rw [List.countP_eq_zero]; intro z hz; simp [(hn z hz).2.1]
      unfold succs at hd; rw [List.countP_append, h0] at hd
      obtain ⟨⟨w, hw, hwd⟩, hu⟩ := hs.succUsed d hd
      refine ⟨⟨w, List.mem_append_left _ hw, hwd⟩, ?_⟩
      intro z hz hzd
      rcases List.mem_append.1 hz with hz | hz
      · exact hu z hz hzd
      · exact absurd (hwd.trans hzd.symm) (hfr z hz w hw)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hs.bound z hz
      · exact (hn z hz).2.2.2.2
    · intro z hz w hw hzw
      rcases List.mem_append.1 hz with hz | hz <;> rcases List.mem_append.1 hw with hw | hw
      · exact hs.homo z hz w hw hzw
      · exact absurd (hzw.trans (hn w hw).1) (Nat.ne_of_lt (hs.fam z hz))
      · exact absurd (hzw.symm.trans (hn z hz).1) (Nat.ne_of_lt (hs.fam w hw))
      · exact hh z hz w hw
  | rot r x y t hr hrv hru hxk hyk hyp hxf hyf hxu hyu hxs hys hxb hyb hxy hfr hrk =>
    have hf := keeps_markUsed r.digest t
    have hp : ∀ d, (x :: y :: []).countP (fun z => decide (z.kind = .refresh ∧ z.parent = some d)) =
        if d = r.digest then 1 else 0 := by
      intro d
      by_cases hd : d = r.digest
      · subst hd; simp [hxk, hyk, hyp]
      · have : ¬ some r.digest = some d := fun e => hd (Option.some.inj e).symm
        simp [hxk, hyk, hyp, hd, this]
    have h0 : succs s r.digest = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      have := (hs.succUsed r.digest hpos).2 r hr rfl
      simp [hru] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        obtain ⟨b, hb⟩ := hs.shape w hw
        exact ⟨b, by rw [hf.digest, hf.kind, hb]⟩
      · simp at hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        rw [hf.family]; exact hs.fam w hw
      · simp at hz; rcases hz with rfl | rfl
        · rw [hxf]; exact hs.fam r hr
        · rw [hyf]; exact hs.fam r hr
    · show (List.map Row.digest (List.map (markUsed r.digest t) s.rows ++ [x, y])).Nodup
      rw [List.map_append, map_digest hf, List.nodup_append]
      refine ⟨hs.nodup, by simp [hxy], ?_⟩
      intro a ha b hb hab
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      simp at hb; rcases hb with rfl | rfl
      · exact (hfr w hw).1 hab
      · exact (hfr w hw).2 hab
    · intro d
      unfold succs; rw [List.countP_append, succs_map hf, hp]
      by_cases hd : d = r.digest
      · subst hd; have := h0; unfold succs at this; rw [this]; simp
      · simp [hd]; exact hs.succ d
    · intro d hd
      unfold succs at hd; rw [List.countP_append, succs_map hf, hp] at hd
      by_cases hdr : d = r.digest
      · subst hdr
        refine ⟨⟨markUsed r.digest t r, List.mem_append_left _ (List.mem_map.2 ⟨r, hr, rfl⟩), hf.digest r⟩, ?_⟩
        intro z hz hzd
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
          rw [hf.digest] at hzd
          simp [markUsed, hzd]
        · simp at hz; rcases hz with rfl | rfl
          · exact absurd hzd.symm (hfr r hr).1
          · exact absurd hzd.symm (hfr r hr).2
      · simp only [hdr, ite_false, Nat.add_zero] at hd
        obtain ⟨⟨w, hw, hwd⟩, hu⟩ := hs.succUsed d hd
        refine ⟨⟨markUsed r.digest t w, List.mem_append_left _ (List.mem_map.2 ⟨w, hw, rfl⟩),
          by rw [hf.digest]; exact hwd⟩, ?_⟩
        intro z hz hzd
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
          exact hf.used v (hu v hv (by rw [← hf.digest]; exact hzd))
        · simp at hz; rcases hz with rfl | rfl
          · exact absurd (hwd.trans hzd.symm) (hfr w hw).1
          · exact absurd (hwd.trans hzd.symm) (hfr w hw).2
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        obtain ⟨h1, h2⟩ := hs.bound w hw
        exact ⟨by rw [hf.scopes, hf.actor]; exact h1, by rw [hf.aud]; exact h2⟩
      · simp at hz; rcases hz with rfl | rfl <;> assumption
    · have rep : ∀ v ∈ s.rows.map (markUsed r.digest t) ++ [x, y],
          ∃ v0 ∈ s.rows, v0.family = v.family ∧ (v0.kind = .key ↔ v.kind = .key) := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
          exact ⟨w, hw, (hf.family w).symm, by rw [hf.kind]⟩
        · simp at hv; rcases hv with rfl | rfl
          · exact ⟨r, hr, hxf.symm, by simp [hrk, hxk]⟩
          · exact ⟨r, hr, hyf.symm, by simp [hrk, hyk]⟩
      intro z hz w hw hzw
      obtain ⟨z0, hz0, hz0f, hz0k⟩ := rep z hz
      obtain ⟨w0, hw0, hw0f, hw0k⟩ := rep w hw
      rw [← hz0k, ← hw0k]; exact hs.homo z0 hz0 w0 hw0 (by rw [hz0f, hw0f, hzw])

theorem bounded_copy {c : Conf} {r z : Row} (hb : Bounded c r) (ha : z.actor = r.actor) (hs : z.scopes = r.scopes)
    (hd : z.aud = r.aud) : Bounded c z := by
  rw [Bounded, ha, hs, hd]; exact hb

theorem fresh2_iff {s : St} {x y : Row} :
    fresh2 s x y = true ↔ x.digest ≠ y.digest ∧ ∀ w ∈ s.rows, w.digest ≠ x.digest ∧ w.digest ≠ y.digest := by
  simp only [fresh2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, has_false]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun w hw => ⟨h2 w hw, h3 w hw⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun w hw => (h2 w hw).1⟩, fun w hw => (h2 w hw).2⟩

/-- Every step of the real module is one of the four shapes. -/
theorem step_moves {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (t : Time) (e : Event) :
    Moves c H s (step c H s t e).1 := by
  cases e with
  | login u sc au ba br =>
    simp only [step, stepLogin]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hsc, hau⟩, hfr⟩ := h
      obtain ⟨hxy, hw⟩ := fresh2_iff.1 hfr
      apply Moves.add
      · intro z hz
        simp at hz
        rcases hz with rfl | rfl <;> exact ⟨rfl, rfl, rfl, ⟨_, rfl⟩, hsc, hau⟩
      · simpa [mk] using hxy
      · intro z hz w hw'
        simp at hz; rcases hz with rfl | rfl
        · exact (hw w hw').1
        · exact (hw w hw').2
      · intro z hz w hw'; simp at hz hw'
        rcases hz with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp [mk]
    · exact Moves.same
  | refresh tok ba br | refreshConf tok ba br =>
    simp only [step, stepRefresh]
    split
    · split
      · exact Moves.same
      · rename_i r hl
        obtain ⟨hr, hrd⟩ := lookup_some hl
        split
        · rename_i hal
          split
          · split
            · exact Moves.touch _ (keeps_revokeIn _ _)
            · exact Moves.same
          · rename_i hu
            split
            · rename_i s' hrot
              unfold rotate rotateW at hrot
              simp only at hrot
              split at hrot
              · cases hrot
              · split at hrot
                · rename_i _ hfr
                  cases hrot
                  obtain ⟨hxy, hw⟩ := fresh2_iff.1 hfr
                  rw [← hrd]
                  simp only [found, hu, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
                    Option.isNone_iff_eq_none, decide_eq_true_eq] at hal
                  exact Moves.rot r _ _ t hr hal.1.1 hu rfl rfl (by simp [mk, hrd]) rfl rfl rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩
                    (bounded_copy (hs.bound r hr) rfl rfl rfl) (bounded_copy (hs.bound r hr) rfl rfl rfl) hxy hw
                    hal.2
                · cases hrot
            · exact Moves.same
        · exact Moves.same
    · exact Moves.same
  | revoke tok =>
    simp only [step]
    split
    · exact Moves.same
    · exact Moves.touch _ (keeps_revokeIn _ _)
  | mint tok q =>
    simp only [step, mintW, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    split
    · exact Moves.same
    · rename_i m hv
      obtain ⟨hm, -⟩ := verify_some hv
      split
      · rename_i h
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          has_false] at h
        obtain ⟨⟨-, hsc, hau⟩, hfr⟩ := h
        apply Moves.add
        · intro z hz
          simp at hz; subst hz
          obtain ⟨hb1, hb2⟩ := hs.bound m hm
          exact ⟨rfl, rfl, rfl, ⟨_, rfl⟩, fun x hx => hb1 x (hsc x hx), fun x hx => hb2 x (hau x hx)⟩
        · simp
        · intro z hz w hw; simp at hz; subst hz; exact hfr w hw
        · intro z hz w hw; simp at hz hw; subst hz; subst hw; exact Iff.rfl
      · exact Moves.same
  | reset u =>
    exact Moves.touch _ (keeps_revokeIn _ _)
  | change tok =>
    simp only [step]
    split
    · split
      · exact Moves.touch _ (keeps_revokeIn _ _)
      · exact Moves.same
    · exact Moves.same

theorem inv_st0 (c : Conf) (H : Token → Digest) : Inv c H st0 :=
  ⟨by simp [st0], by simp [st0], by simp [st0], by simp [succs, st0], by simp [succs, st0], by simp [st0],
    by simp [st0]⟩

theorem inv_run {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (es : List (Time × Event)) :
    Inv c H (run c H s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons te es ih => exact ih (inv_moves hs (step_moves hs te.1 te.2))

/-- Every store reachable from the empty one satisfies the invariant. -/
theorem inv_reachable (c : Conf) (H : Token → Digest) (es : List (Time × Event)) : Inv c H (run c H st0 es) :=
  inv_run (inv_st0 c H) es

/-! ## Law 1: kind separation -/

/-- Law 1, "Verify accepts ⇒ the kind is access or key; a refresh token never authenticates": in every reachable store,
an accepted token's row is an access token or a key, and it is the kind of the token's own prefix. The SELECT does not
compare the kind: the law rests on `H` being injective and on every digest being `H (prefix ++ body)`. -/
theorem kind_separation {c : Conf} {H : Token → Digest} (hinj : Function.Injective H) {s : St} (hs : Inv c H s)
    {t : Time} {tok : Token} {a : Aud} {r : Row} (h : verify H s t tok a = some r) :
    (r.kind = .access ∨ r.kind = .key) ∧ kindOf tok = some r.kind := by
  obtain ⟨hr, hd, -, -, hk⟩ := verify_some h
  obtain ⟨b, hb⟩ := hs.shape r hr
  have ht : tok = pre r.kind ++ b := hinj (hd.symm.trans hb)
  have hko : kindOf tok = some r.kind := by rw [ht, kindOf_pre]
  refine ⟨?_, hko⟩
  rcases hk with hk | hk
  · exact Or.inl (Option.some.inj (hko.symm.trans hk))
  · exact Or.inr (Option.some.inj (hko.symm.trans hk))

/-- A verifier that dispatches on the prefix but falls through to the lookup for every other token. -/
def verifyFall (H : Token → Digest) (s : St) (t : Time) (tok : Token) (a : Aud) : Option Row :=
  match lookup s (H tok) with
  | some r => if alive t r && decide (a ∈ r.aud) then some r else none
  | none => none

/-! ## The demo run (H = id, which is injective) -/

def c0 : Conf where
  accessTTL := 3600
  refreshTTL := 2592000
  grace := 10
  grant := fun _ => [1, 2]
  auds := [7, 8]
  api := 7

def alice : Uuid := ⟨List.replicate 32 1, rfl⟩
def bob : Uuid := ⟨List.replicate 32 2, rfl⟩

def tA : Token := pre .access ++ ['a']
def tR : Token := pre .refresh ++ ['b']
def tA2 : Token := pre .access ++ ['c']
def tR2 : Token := pre .refresh ++ ['d']
def tK : Token := pre .key ++ ['k']

/-- Alice logs in at 0. -/
def d1 : St := (step c0 id st0 0 (.login alice [1] [7] ['a'] ['b'])).1
/-- Her client rotates at 5. -/
def d2 : St := (step c0 id d1 5 (.refresh tR ['c'] ['d'])).1
/-- She mints a key at 6, the body naming Bob as owner. -/
def d3 : St := (step c0 id d2 6 (.mint tA2 ⟨[1], [7], some (userActor bob), none, ['k']⟩)).1

/-- Control: "a verifier that falls through for an unknown or refresh prefix lets a refresh token authenticate; the
real Verifier refuses it". -/
theorem fallthrough_authenticates_refresh :
    (verifyFall id d1 1 tR 7).map (·.kind) = some .refresh ∧ verify id d1 1 tR 7 = none := by decide

/-- A digest of the body alone, without the prefix: not injective. -/
def bodyDigest (t : Token) : Digest := (t.dropWhile (· ≠ '_')).drop 1

/-- Control: "with a digest of the body alone, the access-prefixed copy of a refresh token authenticates as the
refresh row": the injectivity of `H` over the whole token is needed. -/
theorem digest_without_prefix_confuses :
    let s := (step c0 bodyDigest st0 0 (.login alice [1] [7] ['a'] ['b'])).1
    (verify bodyDigest s 1 (pre .access ++ ['b']) 7).map (·.kind) = some .refresh := by decide

/-! ## Law 2: revocation is monotone -/

/-- The families `fs` are dead: older than the next fresh family, every row of them revoked. -/
def Dead (fs : List Family) (s : St) : Prop :=
  (∀ f ∈ fs, f < s.nextFam) ∧ ∀ z ∈ s.rows, z.family ∈ fs → z.revoked.isSome

def inFs (fs : List Family) (s : St) : Nat := s.rows.countP (fun z => decide (z.family ∈ fs))

theorem dead_moves {c : Conf} {H : Token → Digest} {fs : List Family} {s s' : St} (hd : Dead fs s)
    (m : Moves c H s s') : Dead fs s' ∧ inFs fs s' = inFs fs s := by
  cases m with
  | same => exact ⟨hd, rfl⟩
  | touch f hf =>
    refine ⟨⟨hd.1, ?_⟩, ?_⟩
    · intro z hz hzf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      rw [hf.family] at hzf
      exact hf.revoked w (hd.2 w hw hzf)
    · unfold inFs; rw [List.countP_map]; congr 1; funext z; simp [hf.family]
  | add ns hn _ _ =>
    have hns : ∀ z ∈ ns, z.family ∉ fs := fun z hz hf => Nat.lt_irrefl _ ((hn z hz).1 ▸ hd.1 _ hf)
    refine ⟨⟨fun f hf => Nat.lt_succ_of_lt (hd.1 f hf), ?_⟩, ?_⟩
    · intro z hz hzf
      rcases List.mem_append.1 hz with hz | hz
      · exact hd.2 z hz hzf
      · exact absurd hzf (hns z hz)
    · unfold inFs; simp only
      have h0 : ns.countP (fun z => decide (z.family ∈ fs)) = 0 :=
        List.countP_eq_zero.2 (fun z hz => by simp [hns z hz])
      rw [List.countP_append, h0, Nat.add_zero]
  | rot r x y t hr hrv _ _ _ _ hxf hyf =>
    have hf := keeps_markUsed r.digest t
    have hrf : r.family ∉ fs := fun h => by simpa [hrv] using hd.2 r hr h
    refine ⟨⟨hd.1, ?_⟩, ?_⟩
    · intro z hz hzf
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        rw [hf.family] at hzf
        exact hf.revoked w (hd.2 w hw hzf)
      · simp at hz; rcases hz with rfl | rfl
        · exact absurd (hxf ▸ hzf) hrf
        · exact absurd (hyf ▸ hzf) hrf
    · unfold inFs
      rw [List.countP_append, List.countP_map]
      have : [x, y].countP (fun z => decide (z.family ∈ fs)) = 0 := by simp [hxf, hyf, hrf]
      rw [this, Nat.add_zero]; congr 1; funext z; simp [hf.family]

theorem dead_run {c : Conf} {H : Token → Digest} {fs : List Family} {s : St} (hs : Inv c H s) (hd : Dead fs s)
    (es : List (Time × Event)) : Dead fs (run c H s es) ∧ inFs fs (run c H s es) = inFs fs s := by
  induction es generalizing s with
  | nil => exact ⟨hd, rfl⟩
  | cons te es ih =>
    have m := step_moves hs te.1 te.2
    obtain ⟨hd', hc⟩ := dead_moves hd m
    obtain ⟨h1, h2⟩ := ih (inv_moves hs m) hd'
    exact ⟨h1, h2.trans hc⟩

theorem dead_revokeFams {fs : List Family} {s : St} (t : Time) (hf : ∀ f ∈ fs, f < s.nextFam) :
    Dead fs (revokeFams s fs t) := by
  refine ⟨hf, ?_⟩
  intro z hz hzf
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  rw [(keeps_revokeIn fs t).family] at hzf
  unfold revokeIn
  split
  · rfl
  · rename_i h
    cases hw' : w.revoked with
    | none => exact absurd ⟨hzf, hw'⟩ h
    | some _ => rfl

theorem inFs_revokeFams (fs : List Family) (s : St) (t : Time) : inFs fs (revokeFams s fs t) = inFs fs s := by
  unfold inFs revokeFams; rw [List.countP_map]; congr 1; funext z; simp [(keeps_revokeIn fs t).family]

theorem verify_dead {H : Token → Digest} {fs : List Family} {s : St} (hd : Dead fs s) {t : Time} {tok : Token}
    {a : Aud} {r : Row} (h : verify H s t tok a = some r) : r.family ∉ fs := by
  obtain ⟨hr, -, hal, -⟩ := verify_some h
  intro hf
  have := hd.2 r hr hf
  simp only [alive, Bool.and_eq_true, Option.isNone_iff_eq_none] at hal
  simp [hal.1] at this

/-- Law 2, "after Revoke(F) at t no row of F verifies at any t' ≥ t, and nothing issues into F again": from a
reachable store, after the revoke of a token of family F and ANY later events, no accepted token is of F, at any
time, and F holds exactly the rows it held before the revoke. -/
theorem revocation_monotone {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {t : Time} {tok : Token}
    {r : Row} (hl : lookup s (H tok) = some r) (es : List (Time × Event)) :
    let sN := run c H (step c H s t (.revoke tok)).1 es
    (∀ t' tok' a r', verify H sN t' tok' a = some r' → r'.family ≠ r.family) ∧
      inFs [r.family] sN = inFs [r.family] s := by
  have h1 : (step c H s t (.revoke tok)).1 = revokeFams s [r.family] t := by simp [step, hl]
  have hd0 : Dead [r.family] (revokeFams s [r.family] t) :=
    dead_revokeFams t (by simpa using hs.fam r (lookup_some hl).1)
  have hs1 : Inv c H (revokeFams s [r.family] t) := inv_moves hs (Moves.touch _ (keeps_revokeIn _ _))
  obtain ⟨hd, hc⟩ := dead_run hs1 hd0 es
  simp only [h1]
  refine ⟨fun t' tok' a r' hv => by simpa using verify_dead hd hv, hc.trans (inFs_revokeFams _ _ _)⟩

/-- Rule: "a key deleted by a principal other than its holder verifies nothing". The `DELETE`
of an `api_keys` row is a soft delete judged by the table, never restored; its effect on the store is the revoke of the
key's family selected by the row, with no token presented and no actor read. From a reachable store, after that revoke
of ANY row `r` (a key's: a mint makes a fresh family) and ANY later events, no accepted token is of `r`'s family, and
the family holds exactly the rows it held. -/
theorem key_delete_kills {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {r : Row} (hr : r ∈ s.rows)
    (t : Time) (es : List (Time × Event)) :
    let sN := run c H (revokeFams s [r.family] t) es
    (∀ t' tok' a r', verify H sN t' tok' a = some r' → r'.family ≠ r.family) ∧
      inFs [r.family] sN = inFs [r.family] s := by
  have hd0 : Dead [r.family] (revokeFams s [r.family] t) :=
    dead_revokeFams t (by simpa using hs.fam r hr)
  have hs1 : Inv c H (revokeFams s [r.family] t) := inv_moves hs (Moves.touch _ (keeps_revokeIn _ _))
  obtain ⟨hd, hc⟩ := dead_run hs1 hd0 es
  exact ⟨fun t' tok' a r' hv => by simpa using verify_dead hd hv, hc.trans (inFs_revokeFams _ _ _)⟩

/-- A verifier with an N-second positive cache: an entry `(token, time, row)` answers for N seconds. -/
def verifyCached (H : Token → Digest) (n : Time) (cache : List (Token × Time × Row)) (s : St) (t : Time)
    (tok : Token) (a : Aud) : Option Row :=
  match cache.find? (fun e => decide (e.1 = tok ∧ t < e.2.1 + n)) with
  | some e => some e.2.2
  | none => verify H s t tok a

/-- Control: "a 10-second cache filled at 1 accepts Alice's access token at 3 after its family was revoked at 2; the
real Verifier refuses it". -/
theorem cache_breaks_revocation :
    let cache := match verify id d1 1 tA 7 with | some r => [(tA, 1, r)] | none => []
    let s := (step c0 id d1 2 (.revoke tA)).1
    (verifyCached id 10 cache s 3 tA 7).isSome = true ∧ verify id s 3 tA 7 = none := by decide

/-- Control of `key_delete_kills`: "Alice's key, minted at 6 and deleted by its row at 7 (no token presented), is
accepted at 8 by a verifier that cached it at 6; the real Verifier refuses it". The key verified before the delete. -/
theorem key_cached_breaks :
    let cache := match verify id d3 6 tK 7 with | some r => [(tK, 6, r)] | none => []
    let s := match lookup d3 tK with | some r => revokeFams d3 [r.family] 7 | none => d3
    (verify id d3 7 tK 7).isSome = true ∧ (verifyCached id 10 cache s 8 tK 7).isSome = true ∧
      verify id s 8 tK 7 = none := by decide

/-- A restore: clears `revoked_at` on the rows of a family. -/
def restore (s : St) (f : Family) : St :=
  { s with rows := s.rows.map fun r => if r.family = f then { r with revoked := none } else r }

/-- Control: "a restore after the revoke makes Alice's token verify again". -/
theorem restore_breaks_revocation :
    let s := (step c0 id d1 2 (.revoke tA)).1
    verify id s 3 tA 7 = none ∧ (verify id (restore s 0) 3 tA 7).isSome = true := by decide

/-! ## Law 3: a refresh token rotates once -/

/-- Law 3, "in any serial order of Refresh events, every refresh token has at most one successor": in every store
reachable from the empty one, any digest has at most one refresh row issued by its rotation. -/
theorem rotate_once (c : Conf) (H : Token → Digest) (es : List (Time × Event)) (d : Digest) :
    succs (run c H st0 es) d ≤ 1 :=
  (inv_reachable c H es).succ d

theorem rotateW_some {g : Option Bool} {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {d : Digest}
    {r : Row} {ba br : Token} (h : rotateW g c H s t d r ba br = some s') :
    (match g with | none => true | some live => hits s d t live) = true ∧
    fresh2 s (mk H .access ba r.family r.actor r.scopes r.aud (some (t + c.accessTTL)) (some d))
      (mk H .refresh br r.family r.actor r.scopes r.aud (some (t + c.refreshTTL)) (some d)) = true ∧
    s' = ⟨s.rows.map (markUsed d t) ++ [mk H .access ba r.family r.actor r.scopes r.aud (some (t + c.accessTTL))
      (some d), mk H .refresh br r.family r.actor r.scopes r.aud (some (t + c.refreshTTL)) (some d)], s.nextFam⟩ := by
  unfold rotateW at h
  cases g with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hf; cases h; exact ⟨rfl, hf, rfl⟩
    · cases h
  | some live =>
    simp only at h
    split at h
    · cases h
    · rename_i hg
      split at h
      · rename_i hf; cases h; exact ⟨by simpa using hg, hf, rfl⟩
      · cases h

/-- What the conditional write needs: `rotate` writes only if a row of the CURRENT store with the digest is an unused,
live refresh token. -/
theorem rotate_needs_live {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {d : Digest} {r : Row}
    {ba br : Token} (h : rotate c H s t d r ba br = some s') :
    ∃ z ∈ s.rows, z.digest = d ∧ z.used = none ∧ z.kind = .refresh ∧ alive t z = true := by
  have := (rotateW_some h).1
  simp only [hits, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_true, Bool.false_or] at this
  obtain ⟨z, hz, ⟨hd, hu⟩, hk, ha⟩ := this
  exact ⟨z, hz, hd, hu, hk, ha⟩

/-- Law 3 under concurrency, "two Refresh of the same token: at most one succeeds": two rotations decided from the
same snapshot `s` (both saw the token unused) write one after the other; with the conditional update the second
writes nothing. -/
theorem concurrent_refresh_one_wins {c : Conf} {H : Token → Digest} {s s1 : St} {t t' : Time} {r : Row}
    {ba br ba' br' : Token} (hr : r ∈ s.rows) (h1 : rotate c H s t r.digest r ba br = some s1) :
    rotate c H s1 t' r.digest r ba' br' = none := by
  obtain ⟨-, hf, rfl⟩ := rotateW_some h1
  obtain ⟨-, hw⟩ := fresh2_iff.1 hf
  cases h2 : rotate c H _ t' r.digest r ba' br' with
  | none => rfl
  | some s2 =>
    exfalso
    obtain ⟨z, hz, hzd, hzu, -⟩ := rotate_needs_live h2
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      rw [(keeps_markUsed _ _).digest] at hzd
      simp [markUsed, hzd] at hzu
    · simp at hz
      rcases hz with rfl | rfl
      · exact (hw r hr).1 hzd.symm
      · exact (hw r hr).2 hzd.symm

/-- Law 3 against a revoke, "a refresh decided before a revoke and written after it inserts nothing into the revoked
family": the conditional update also has `revoked_at IS NULL`, so a rotation of a token of family F written into a
store where F was revoked writes nothing. -/
theorem refresh_after_revoke_writes_nothing {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {r : Row}
    (hr : r ∈ s.rows) (t0 t : Time) (ba br : Token) :
    rotate c H (revokeFams s [r.family] t0) t r.digest r ba br = none := by
  cases h : rotate c H (revokeFams s [r.family] t0) t r.digest r ba br with
  | none => rfl
  | some s' =>
    exfalso
    obtain ⟨z, hz, hzd, -, -, ha⟩ := rotate_needs_live h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    rw [(keeps_revokeIn _ _).digest] at hzd
    have e := nodup_unique hs.nodup hw hr hzd
    subst e
    have hrv : (revokeIn [w.family] t0 w).revoked.isSome = true := by
      unfold revokeIn
      split
      · rfl
      · rename_i hn
        cases hw' : w.revoked with
        | none => exact absurd ⟨List.mem_singleton_self _, hw'⟩ hn
        | some _ => simp
    simp [alive, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at ha hrv
    exact hrv ha.1

def rowOf (s : St) (d : Digest) : Row :=
  match lookup s d with | some r => r | none => ⟨[], .refresh, 0, [], [], [], none, none, none, none⟩

/-- Control: "without `AND used_at IS NULL`, two rotations that read the same snapshot both write: the token has two
successors; with it the first writes and the second writes nothing". -/
theorem unconditional_write_rotates_twice :
    (match rotateW none c0 id d1 5 tR (rowOf d1 tR) ['c'] ['d'] with
      | some s1 => (rotateW none c0 id s1 5 tR (rowOf d1 tR) ['e'] ['f']).map (succs · tR)
      | none => none) = some 2 ∧
    (match rotate c0 id d1 5 tR (rowOf d1 tR) ['c'] ['d'] with
      | some s1 => (rotate c0 id s1 5 tR (rowOf d1 tR) ['e'] ['f']).isNone
      | none => false) = true := by decide

/-- Control: "a rotation whose UPDATE checks only `used_at`, decided on the store before Alice's family was revoked at
2 and written after it, inserts a pair into the revoked family, and its access token verifies; the real rotation
writes nothing". -/
theorem used_only_guard_issues_into_revoked :
    let s1 := (step c0 id d1 2 (.revoke tA)).1
    (match rotateW (some false) c0 id s1 5 tR (rowOf d1 tR) ['c'] ['d'] with
      | some s2 => (verify id s2 6 tA2 7).isSome
      | none => false) = true ∧
    rotate c0 id s1 5 tR (rowOf d1 tR) ['c'] ['d'] = none := by decide

/-! ## Law 4: a reuse revokes the family; the grace only for an authenticated confidential client -/

/-- Law 4, "a used, unexpired refresh token presented again by a public client or of a login family revokes its whole
family and issues nothing, with no time test; presented by an authenticated confidential client it revokes strictly
after `used + grace`, and within the grace nothing is issued and nothing revoked". The first conjunct holds for every `t`, `t = u` included. The use ENDED the row (`markUsed`);
the law asks only that it is unexpired, whatever its end mark: the used row is found by its digest (`found`). -/
theorem reuse_revokes {c : Conf} {H : Token → Digest} {s : St} {t u : Time} {tok ba br : Token} {r : Row}
    (hk : kindOf tok = some .refresh) (hl : lookup s (H tok) = some r) (ha : unexpired t r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    step c H s t (.refresh tok ba br) = (revokeFams s [r.family] t, false) ∧
    (u + c.grace < t → step c H s t (.refreshConf tok ba br) = (revokeFams s [r.family] t, false)) ∧
      (t ≤ u + c.grace → step c H s t (.refreshConf tok ba br) = (s, false)) := by
  have hf : found t r = true := by simp [found, hu, ha]
  refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
  · simp [step, stepRefresh, reuseHit, hk, hl, hf, hrk, hu]
  · simp [step, stepRefresh, reuseHit, hk, hl, hf, hrk, hu, ht]
  · simp [step, stepRefresh, reuseHit, hk, hl, hf, hrk, hu, Nat.not_lt.2 ht]

/-- A revoke of the families `fs` keeps every row of another family as it was. -/
theorem revokeFams_other {s : St} {fs : List Family} {t : Time} {z : Row} (hz : z ∈ s.rows) (hf : z.family ∉ fs) :
    z ∈ (revokeFams s fs t).rows :=
  List.mem_map.2 ⟨z, hz, by simp [revokeIn, hf]⟩

/-- Law 4, "a reuse revokes its own family only: another family (of the same client and user included) is
untouched": every row of another family is in the store after the reuse, unchanged, whoever presents it. -/
theorem reuse_other_family_lives {c : Conf} {H : Token → Digest} {s : St} {t u : Time} {tok ba br : Token} {r : Row}
    (hk : kindOf tok = some .refresh) (hl : lookup s (H tok) = some r) (ha : unexpired t r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    ∀ z ∈ s.rows, z.family ≠ r.family →
      z ∈ (step c H s t (.refresh tok ba br)).1.rows ∧ z ∈ (step c H s t (.refreshConf tok ba br)).1.rows := by
  intro z hz hf
  have hf' : z.family ∉ [r.family] := by simpa using hf
  obtain ⟨h0, h1, h2⟩ := reuse_revokes (c := c) (ba := ba) (br := br) hk hl ha hrk hu
  refine ⟨by rw [h0]; exact revokeFams_other hz hf', ?_⟩
  by_cases ht : u + c.grace < t
  · rw [h1 ht]; exact revokeFams_other hz hf'
  · rw [h2 (Nat.not_lt.1 ht)]; exact hz

/-- A revoke of families whose rows are all ended already changes nothing. -/
theorem revokeFams_noop {s : St} {fs : List Family} {t : Time}
    (h : ∀ z ∈ s.rows, z.family ∈ fs → z.revoked.isSome) : revokeFams s fs t = s := by
  unfold revokeFams
  have : s.rows.map (revokeIn fs t) = s.rows.map id := List.map_congr_left fun z hz => by
    unfold revokeIn
    split
    · rename_i hc; have := h z hz hc.1; simp [hc.2] at this
    · rfl
  rw [this, List.map_id]

/-- Law 4 after the family's end: a used row whose family was revoked after its use, presented again by
anyone at any time, changes nothing (no row is left to end, nothing is issued). -/
theorem reuse_after_family_revoked {c : Conf} {H : Token → Digest} {s : St} {t u : Time} {tok ba br : Token}
    {r : Row} (hl : lookup s (H tok) = some r) (hu : r.used = some u)
    (hd : ∀ z ∈ s.rows, z.family = r.family → z.revoked.isSome) :
    step c H s t (.refresh tok ba br) = (s, false) ∧ step c H s t (.refreshConf tok ba br) = (s, false) := by
  have hn : revokeFams s [r.family] t = s :=
    revokeFams_noop (fun z hz hf => hd z hz (List.mem_singleton.1 hf))
  constructor <;> simp [step, stepRefresh, hl, hu, hn]

/-- Control (`use_deleted_blinds_reuse`): once a use ends the row, a reuse path that reads
the presented row as the verifiers do (`alive`) never reaches its reuse branch: on EVERY store, a used, ended row
presented again changes nothing and issues nothing, public or confidential, at any time. `reuse_revokes` is the real
path. -/
theorem use_deleted_blinds_reuse {c : Conf} {H : Token → Digest} {s : St} {t u : Time} {conf : Bool}
    {tok ba br : Token} {r : Row} (hl : lookup s (H tok) = some r) (hu : r.used = some u)
    (hr : r.revoked.isSome = true) : stepRefreshVG c H s t conf tok ba br = (s, false) := by
  have ha : alive t r = false := by
    cases hrv : r.revoked with
    | none => rw [hrv] at hr; cases hr
    | some _ => simp [alive, hrv]
  simp [stepRefreshVG, hl, ha]

/-- The retention pass's erase of token rows: a hard delete of the rows `P` picks. -/
def eraseRows (P : Row → Bool) (s : St) : St := { s with rows := s.rows.filter (fun z => !P z) }

theorem find?_filter_keep {α : Type} (p q : α → Bool) {a : α} :
    ∀ l : List α, l.find? p = some a → q a = true → (l.filter q).find? p = some a
  | [], h, _ => by simp at h
  | x :: l, h, hq => by
    rw [List.find?_cons] at h
    cases hpx : p x
    · rw [hpx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [List.filter_cons]
      split
      · rw [List.find?_cons, hpx]; exact find?_filter_keep p q l h hq
      · exact find?_filter_keep p q l h hq
    · rw [hpx] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rw [List.filter_cons, if_pos hq, List.find?_cons, hpx]

/-- The retention pass of token rows (`erase_after@token` = `w` with core's floor, counted from `deleted_at`, the
model's `revoked`), as core's `retention.go` runs it on a Private resource with a required `expires_at`: at `te` it
erases a row ended at `d` only when `d + w ≤ te` AND its `expires_at` `e` has passed, `e ≤ te`; a row not ended is
never erased. A row with no expiry (`none`) would be erased on `w` alone, as the Go's zero time would; `token`'s
`expires_at` is required, so no stored row has none (the hypothesis `hex` of `erase_window_keeps_reuse`). -/
def eraseDue (w te : Time) (z : Row) : Bool :=
  match z.revoked, z.expires with
  | some d, some e => decide (d + w ≤ te) && decide (e ≤ te)
  | some d, none => decide (d + w ≤ te)
  | none, _ => false

/-- The pass the control `early_erase_misses_reuse` runs: `eraseDue` without its `expires_at` conjunct (an earlier
pass, which then needed `erase_after@token` at least the family's absolute lifetime). -/
def eraseDueIgnoringExpiry (w te : Time) (z : Row) : Bool :=
  match z.revoked with
  | some d => decide (d + w ≤ te)
  | none => false

/-- **erase_window_keeps_reuse**. The retention pass erases a token row only when
its erase window `w` after its end AND its own `expires_at` have both passed (`eraseDue`). Then a used refresh row
that has an expiry (`hex`: `expires_at` is NOT NULL) is kept until that expiry, whatever `w` is and whenever its use
ended it: for every later refresh of it while unexpired at `t`, after ANY pass at `te ≤ t`, the row is found as before
and the reuse revokes its family, public or confidential, as `reuse_revokes` says. No setting of `erase_after@token`
ends reuse detection early, so no check of it against the token lifetimes is needed. Control
`early_erase_misses_reuse` (a pass that ignores `expires_at`). -/
theorem erase_window_keeps_reuse {c : Conf} {H : Token → Digest} {s : St} {te t u w : Time} {tok ba br : Token}
    {r : Row} (hex : r.expires.isSome = true) (hte : te ≤ t)
    (hk : kindOf tok = some .refresh) (hl : lookup s (H tok) = some r) (ha : unexpired t r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    lookup (eraseRows (eraseDue w te) s) (H tok) = some r ∧
    step c H (eraseRows (eraseDue w te) s) t (.refresh tok ba br) =
      (revokeFams (eraseRows (eraseDue w te) s) [r.family] t, false) ∧
    (u + c.grace < t → step c H (eraseRows (eraseDue w te) s) t (.refreshConf tok ba br) =
      (revokeFams (eraseRows (eraseDue w te) s) [r.family] t, false)) := by
  have hkeep : (!eraseDue w te r) = true := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hex
    have hea := ha
    rw [he] at hea
    simp only [unexpired, decide_eq_true_eq] at hea
    unfold eraseDue
    rw [he]
    cases r.revoked with
    | none => rfl
    | some d => simp [Nat.not_le.2 (Nat.lt_of_le_of_lt hte hea)]
  have hl' : lookup (eraseRows (eraseDue w te) s) (H tok) = some r := find?_filter_keep _ _ s.rows hl hkeep
  obtain ⟨h1, h2, -⟩ := reuse_revokes (c := c) (ba := ba) (br := br) hk hl' ha hrk hu
  exact ⟨hl', h1, h2⟩

/-- Law 4 after a revoke: from a reachable store, after the revoke of family `F` and ANY later events, a
used row of `F` presented again, by anyone at any time, changes nothing and issues nothing. -/
theorem reuse_after_revoke_changes_nothing {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {t t' u : Time}
    {r0 r : Row} (hr0 : r0 ∈ s.rows) (es : List (Time × Event)) {tok ba br : Token}
    (hl : lookup (run c H (revokeFams s [r0.family] t) es) (H tok) = some r) (hf : r.family = r0.family)
    (hu : r.used = some u) :
    let sN := run c H (revokeFams s [r0.family] t) es
    step c H sN t' (.refresh tok ba br) = (sN, false) ∧ step c H sN t' (.refreshConf tok ba br) = (sN, false) := by
  have hd0 : Dead [r0.family] (revokeFams s [r0.family] t) :=
    dead_revokeFams t (by simpa using hs.fam r0 hr0)
  have hs1 : Inv c H (revokeFams s [r0.family] t) := inv_moves hs (Moves.touch _ (keeps_revokeIn _ _))
  obtain ⟨hd, -⟩ := dead_run hs1 hd0 es
  exact reuse_after_family_revoked hl hu (fun z hz hzf => hd.2 z hz (by simp [hzf, hf]))

/-- Law 4, the race, "two refreshes of one token by a public client (or of a login family): SERIALIZABLE makes them
serial, the second runs after the first committed; the end state has the whole family revoked, the first one's new
pair included". The first rotation wrote the pair `x`, `y` into the family; the second, at any instant (the first
one's included) while the token is unexpired, revokes the family: every row of it is revoked. -/
theorem public_race_revokes {c : Conf} {H : Token → Digest} {s s1 : St} {t1 t2 : Time}
    {tok ba br ba' br' : Token} {r : Row} (hl : lookup s (H tok) = some r)
    (h1 : step c H s t1 (.refresh tok ba br) = (s1, true)) (he : unexpired t2 r.expires = true) :
    (∃ x y, s1.rows = s.rows.map (markUsed (H tok) t1) ++ [x, y] ∧ x.family = r.family ∧ y.family = r.family) ∧
    lookup s1 (H tok) = some { r with used := some t1, revoked := some t1 } ∧
    (step c H s1 t2 (.refresh tok ba' br')).1 = revokeFams s1 [r.family] t2 ∧
    ∀ z ∈ (step c H s1 t2 (.refresh tok ba' br')).1.rows, z.family = r.family → z.revoked.isSome := by
  obtain ⟨-, hrd⟩ := lookup_some hl
  have hk : kindOf tok = some .refresh := by
    refine Decidable.byContradiction fun hne => ?_; simp [step, stepRefresh, hne] at h1
  have hal : (found t1 r && decide (r.kind = .refresh)) = true := by
    refine Decidable.byContradiction fun hne => ?_; simp [step, stepRefresh, hk, hl, hne] at h1
  have hu : r.used = none := by
    cases hu : r.used with
    | none => rfl
    | some u =>
      simp only [step, stepRefresh, hk, hl, hal, hu, ite_true] at h1
      split at h1 <;> simp at h1
  have hrot : rotate c H s t1 (H tok) r ba br = some s1 := by
    simp only [step, stepRefresh, hk, hl, hal, hu, ite_true] at h1
    split at h1
    · rename_i s' hs'; cases h1; exact hs'
    · simp at h1
  unfold rotate rotateW at hrot
  simp only at hrot
  split at hrot
  · cases hrot
  split at hrot
  case isFalse.isFalse => cases hrot
  cases hrot
  have hl1 : lookup ⟨s.rows.map (markUsed (H tok) t1) ++
      [mk H .access ba r.family r.actor r.scopes r.aud (some (t1 + c.accessTTL)) (some (H tok)),
       mk H .refresh br r.family r.actor r.scopes r.aud (some (t1 + c.refreshTTL)) (some (H tok))], s.nextFam⟩
      (H tok) = some { r with used := some t1, revoked := some t1 } := by
    have hm : ∀ w : Row, (markUsed (H tok) t1 w).digest = w.digest := fun w => by
      unfold markUsed; split <;> rfl
    simp only [lookup, List.find?_append, List.find?_map]
    have : (fun w => decide ((markUsed (H tok) t1 w).digest = H tok)) = fun w => decide (w.digest = H tok) := by
      funext w; rw [hm]
    simp only [Function.comp_def, hm]
    unfold lookup at hl
    rw [hl]
    simp [markUsed, hrd]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hal
  have hrev := (reuse_revokes (c := c) (t := t2) (ba := ba') (br := br') hk hl1 he hal.2 rfl).1
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, hl1, by rw [hrev], ?_⟩
  rw [hrev]
  intro z hz hzf
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
  unfold revokeIn at hzf ⊢
  by_cases h : w.family ∈ [r.family] ∧ w.revoked = none
  · simp [h]
  · rw [if_neg h] at hzf ⊢
    simp only [List.mem_singleton] at h
    cases hw : w.revoked
    · exact absurd ⟨hzf, hw⟩ h
    · rfl

/-- The race at one instant (Alice's refresh token rotated at 5, presented again at 5 for a login family): the first
rotation's access token `tA2` verified, the second refresh revokes the family and `tA2` is refused. -/
theorem public_race_cases :
    (verify id d2 5 tA2 7).isSome = true ∧
    (step c0 id d2 5 (.refresh tR ['x'] ['y'])).2 = false ∧
    verify id (step c0 id d2 5 (.refresh tR ['x'] ['y'])).1 5 tA2 7 = none ∧
    verify id (step c0 id d2 5 (.refresh tR ['x'] ['y'])).1 5 tA 7 = none := by decide

/-- The confidential grace: the cases grace-1, grace and grace+1 (grace 10, the token used at 5, presented by an
authenticated confidential client): refused with nothing changed at 14 and 15; at 16 the family is revoked, and the
access token of the rotation, which verified at 16 before, is refused. -/
theorem reuse_grace_cases :
    step c0 id d2 14 (.refreshConf tR ['x'] ['y']) = (d2, false) ∧
    step c0 id d2 15 (.refreshConf tR ['x'] ['y']) = (d2, false) ∧
    (step c0 id d2 16 (.refreshConf tR ['x'] ['y'])).2 = false ∧
    (verify id d2 16 tA2 7).isSome = true ∧
    verify id (step c0 id d2 16 (.refreshConf tR ['x'] ['y'])).1 16 tA2 7 = none := by decide

/-- In `d2` the rotation at 5 ENDED the used row (`used_at` and its end mark both 5), and the laws above
(`public_race_cases`, `reuse_grace_cases`) run on that store. The verifiers' read of it (`stepRefreshVG`) misses the
theft: the thief's successor `tA2` stays live, where the real path refuses it. -/
theorem verifier_read_misses_theft :
    (lookup d2 tR).map (fun r => (r.used, r.revoked)) = some (some 5, some 5) ∧
    stepRefreshVG c0 id d2 6 false tR ['x'] ['y'] = (d2, false) ∧ (verify id d2 6 tA2 7).isSome = true ∧
    verify id (step c0 id d2 6 (.refresh tR ['x'] ['y'])).1 6 tA2 7 = none := by decide

/-- Control (`early_erase_misses_reuse`): a pass that ignores `expires_at`. With the same
window (`erase_after@token` of 1 s) and the same instant (6), the pass without the `expires_at` conjunct erases the
used row `tR` (ended by its use at 5, its expiry still ahead); presented again at 7 it is not found: nothing is
revoked and the thief's successor `tA2` stays live. The law's pass keeps it (its expiry has not passed), and the same
presentation revokes the family. The only difference between the two is the `expires_at` conjunct. -/
theorem early_erase_misses_reuse :
    step c0 id (eraseRows (eraseDueIgnoringExpiry 1 6) d2) 7 (.refresh tR ['x'] ['y']) =
      (eraseRows (eraseDueIgnoringExpiry 1 6) d2, false) ∧
    (verify id (eraseRows (eraseDueIgnoringExpiry 1 6) d2) 7 tA2 7).isSome = true ∧
    eraseRows (eraseDue 1 6) d2 = d2 ∧
    verify id (step c0 id (eraseRows (eraseDue 1 6) d2) 7 (.refresh tR ['x'] ['y'])).1 7 tA2 7 = none := by
  decide

/-! ### One clock for the retention pass

The pass reads its instant `te` ONCE, from the database (`SELECT now()` at its start), and every seed list and `due`
check of the pass compares with that one value. A token row's `expires_at` and its end (`deleted_at`) are written by
the database's `now()`, and a presentation compares with its own `now()`, the instant its transaction started; the
database's clock is one clock that never steps back over the order in which transactions start (`clk`, monotone). So
every presentation that STARTS after the pass's `SELECT now()` has `te ≤ t`, and `erase_window_keeps_reuse` applies to
it with no assumption on clock skew (`erase_one_clock`). Residuals (Go list): a presentation begun before and
snapshotted after the erase, and the wall clock stepped back.
`eraseDue_mono`: an earlier instant erases a subset of what a later one would, so one instant per pass (rather than one
per chunk) only keeps more, and a seed the pass's read picked is still due in its erase. Control
`skewed_pass_misses_reuse`: a pass instant from Go's clock (`time.Now()`, or `z0.At`, which is Go's clock) ahead of
the database's erases a used row whose `expires_at` the database has not reached; its replay revokes nothing. -/

theorem eraseDue_mono {w te te' : Time} (h : te ≤ te') {z : Row} (hz : eraseDue w te z = true) :
    eraseDue w te' z = true := by
  unfold eraseDue at hz ⊢
  cases hr : z.revoked with
  | none => simp [hr] at hz
  | some d =>
    cases he : z.expires with
    | none =>
      simp [hr, he] at hz ⊢
      exact Nat.le_trans hz h
    | some e =>
      simp [hr, he] at hz ⊢
      exact ⟨Nat.le_trans hz.1 h, Nat.le_trans hz.2 h⟩

/-- **erase_one_clock**. `erase_window_keeps_reuse` with its `hte` discharged by the choice: the pass's instant is the
database's clock read once at the pass's start (position `p` in the order transactions start), and a presentation
that starts at position `q ≥ p` reads `clk q`. It is that law's instance; its content is that the choice leaves no condition on the instants,
and `skewed_pass_misses_reuse` shows the other clock breaking it. -/
theorem erase_one_clock {c : Conf} {H : Token → Digest} {s : St} {clk : Nat → Time} (hclk : ∀ a b, a ≤ b → clk a ≤ clk b) {p q : Nat}
    (hpq : p ≤ q) {u w : Time} {tok ba br : Token} {r : Row} (hex : r.expires.isSome = true)
    (hk : kindOf tok = some .refresh) (hl : lookup s (H tok) = some r) (ha : unexpired (clk q) r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    lookup (eraseRows (eraseDue w (clk p)) s) (H tok) = some r ∧
    step c H (eraseRows (eraseDue w (clk p)) s) (clk q) (.refresh tok ba br) =
      (revokeFams (eraseRows (eraseDue w (clk p)) s) [r.family] (clk q), false) ∧
    (u + c.grace < clk q → step c H (eraseRows (eraseDue w (clk p)) s) (clk q) (.refreshConf tok ba br) =
      (revokeFams (eraseRows (eraseDue w (clk p)) s) [r.family] (clk q), false)) :=
  erase_window_keeps_reuse hex (hclk p q hpq) hk hl ha hrk hu

/-- A family whose refresh rows live 10: Alice logs in at 0 (`tR` expires at 10), her client rotates at 5. -/
def cS : Conf := { c0 with refreshTTL := 10 }
def e1 : St := (step cS id st0 0 (.login alice [1] [7] ['a'] ['b'])).1
def e2 : St := (step cS id e1 5 (.refresh tR ['c'] ['d'])).1

/-- Control (`skewed_pass_misses_reuse`): the window `erase_after@token` is 1. A pass at the database's 8 keeps the
used row `tR` (its `expires_at` 10 not reached), and the thief's replay at 9 revokes the family. A pass whose instant
comes from a clock 3 ahead (11) erases it: the replay at the database's 9 finds nothing, revokes nothing, and the
thief's successor `tA2` stays live. -/
theorem skewed_pass_misses_reuse :
    eraseRows (eraseDue 1 8) e2 = e2 ∧
    verify id (step cS id (eraseRows (eraseDue 1 8) e2) 9 (.refresh tR ['x'] ['y'])).1 9 tA2 7 = none ∧
    step cS id (eraseRows (eraseDue 1 11) e2) 9 (.refresh tR ['x'] ['y']) = (eraseRows (eraseDue 1 11) e2, false) ∧
    (verify id (eraseRows (eraseDue 1 11) e2) 9 tA2 7).isSome = true := by
  decide

/-- The cost of no grace, accepted by the owner for a public client: "a public client that retries a refresh whose
answer was lost (at 6) revokes its own family: the user's access token is refused; an authenticated confidential
client, with the grace of 10 s, keeps it". -/
theorem no_grace_revokes_retry :
    verify id (step c0 id d2 6 (.refresh tR ['c'] ['d'])).1 6 tA 7 = none ∧
    (verify id (step c0 id d2 6 (.refreshConf tR ['c'] ['d'])).1 6 tA 7).isSome = true := by decide

/-- Control (ASVS 5.0 V10.4.5): "with the 10 s grace given to a public client, the thief's successor stays live": the
thief rotated Alice's token at 5 (`tA2`), Alice presents the used token at 6; under the grace `tA2` still verifies,
under the law (no grace) it is refused. -/
theorem public_grace_keeps_thief :
    (verify id (step c0 id d2 6 (.refreshConf tR ['x'] ['y'])).1 6 tA2 7).isSome = true ∧
    verify id (step c0 id d2 6 (.refresh tR ['x'] ['y'])).1 6 tA2 7 = none := by decide

/-- Control: "the strict test with grace 0 is not 'no grace': `used + 0 < now` misses a reuse at the same instant":
with grace 0 a reuse at 5 of the token used at 5 changes nothing and the thief's `tA2` verifies; the law's reuse with
no time test revokes it. -/
theorem strict_zero_misses_same_instant :
    let c := { c0 with grace := 0 }
    step c id d2 5 (.refreshConf tR ['x'] ['y']) = (d2, false) ∧
    (verify id (step c id d2 5 (.refreshConf tR ['x'] ['y'])).1 5 tA2 7).isSome = true ∧
    verify id (step c id d2 5 (.refresh tR ['x'] ['y'])).1 5 tA2 7 = none := by decide

/-- Control: "a grace longer than the gap between a theft and the user's next refresh misses the theft: the thief
rotated at 5, the user presents the used token at 100 (an authenticated confidential client); with a grace of 1000
the thief's access token still verifies, with 10 it is refused". -/
theorem long_grace_misses_theft :
    let c := { c0 with grace := 1000 }
    (verify id (step c id (step c id d1 5 (.refresh tR ['c'] ['d'])).1 100 (.refreshConf tR ['x'] ['y'])).1 100 tA2
      7).isSome = true ∧
    verify id (step c0 id d2 100 (.refreshConf tR ['x'] ['y'])).1 100 tA2 7 = none := by decide

/-! ## Law 5: no escalation -/

/-- Law 5, the run form, "no token carries more than its actor may": in every store reachable from the empty one,
every token's (access, refresh, key) scopes are within what a login of its actor may carry, and its audiences within
the server's. It holds through rotations (copies) and mints (subsets of a token of the same actor). -/
theorem no_escalation (c : Conf) (H : Token → Digest) (es : List (Time × Event)) :
    ∀ z ∈ (run c H st0 es).rows, (∀ x ∈ z.scopes, x ∈ c.grant z.actor) ∧ ∀ x ∈ z.aud, x ∈ c.auds :=
  (inv_reachable c H es).bound

/-- Law 5, the mint, "a minted key's scopes and audiences are subsets of the minter's, the minter is not a key, the
owner is the minter's actor": a successful mint adds exactly one key row whose actor is the actor of the verified
ACCESS token, and whose scopes and audiences are subsets of that token's. -/
theorem mint_bounded {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {tok : Token} {q : MintReq}
    (h : step c H s t (.mint tok q) = (s', true)) :
    ∃ m k, verify H s t tok c.api = some m ∧ m.kind = .access ∧ s'.rows = s.rows ++ [k] ∧ k.kind = .key ∧
      k.actor = m.actor ∧ (∀ x ∈ k.scopes, x ∈ m.scopes) ∧ ∀ x ∈ k.aud, x ∈ m.aud := by
  simp only [step, mintW, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h
  split at h
  · cases h
  · rename_i m hv
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hk, hsc, hau⟩, -⟩ := hc
      cases h
      exact ⟨m, _, hv, hk, rfl, rfl, rfl, hsc, hau⟩
    · cases h

/-- Law 5, "the owner is never from the request body": the mint's whole result does not depend on `owner`. -/
theorem mint_owner_ignored (c : Conf) (H : Token → Digest) (s : St) (t : Time) (tok : Token) (q : MintReq)
    (o : Option Actor) : step c H s t (.mint tok { q with owner := o }) = step c H s t (.mint tok q) := rfl

/-- Law 5, "a key never mints a key": a key presented to the mint is refused and changes nothing. -/
theorem key_never_mints {c : Conf} {H : Token → Digest} {s : St} {t : Time} {tok : Token} {q : MintReq} {m : Row}
    (hv : verify H s t tok c.api = some m) (hk : m.kind = .key) : step c H s t (.mint tok q) = (s, false) := by
  simp [step, mintW, hv, hk]

/-- Law 5, "a rotated pair has its parent's scopes": a rotation's new rows carry the parent's actor, scopes and
audiences, in its family. For a login's own family it says so of the scopes while the module's list is the same. -/
theorem rotate_keeps_grant {g : Option Bool} {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {d : Digest}
    {r : Row} {ba br : Token} (h : rotateW g c H s t d r ba br = some s') :
    ∃ x y, s'.rows = s.rows.map (markUsed d t) ++ [x, y] ∧ x.kind = .access ∧ y.kind = .refresh ∧
      x.family = r.family ∧ y.family = r.family ∧ x.actor = r.actor ∧ y.actor = r.actor ∧
      x.scopes = r.scopes ∧ y.scopes = r.scopes ∧ x.aud = r.aud ∧ y.aud = r.aud := by
  obtain ⟨-, -, rfl⟩ := rotateW_some h
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The demo, witness of the hypotheses: Alice's tokens verify and are found (the premise of law 2), the rotation issued one successor, the key minted with
Bob in the body is Alice's, carries her scope and verifies; a reset of Alice refuses every one of them. -/
theorem demo_witness :
    (verify id d1 1 tA 7).isSome = true ∧ (lookup d1 (id tA)).isSome = true ∧ succs d2 tR = 1 ∧
    (step c0 id d2 6 (.mint tA2 ⟨[1], [7], some (userActor bob), none, ['k']⟩)).2 = true ∧
    (verify id d3 6 tK 7).map (·.actor) = some (userActor alice) ∧
    (verify id d3 6 tK 7).map (·.scopes) = some [1] ∧
    verify id (step c0 id d3 7 (.reset alice)).1 7 tK 7 = none ∧
    verify id (step c0 id d3 7 (.reset alice)).1 7 tA2 7 = none := by decide

/-- Control: "an owner taken from the body mints a key of Bob's with Alice's token". -/
theorem owner_from_body_escalates :
    (verify id (mintW { ownerFromBody := true } c0 id d2 6 tA2 ⟨[1], [7], some (userActor bob), none, ['k']⟩).1 6
      tK 7).map (·.actor) = some (userActor bob) := by decide

/-- Control: "scopes not checked against the minter's mint a key with scope 2, which Alice's token does not hold". -/
theorem unchecked_scopes_escalate :
    (verify id (mintW { noSubset := true } c0 id d2 6 tA2 ⟨[1, 2], [7], none, none, ['k']⟩).1 6 tK 7).map
        (·.scopes) = some [1, 2] ∧
    (mintW {} c0 id d2 6 tA2 ⟨[1, 2], [7], none, none, ['k']⟩).2 = false := by decide

/-- Control: "a leaked key that may mint makes itself a second key; Alice revokes the leaked key, the second one
still verifies; the real mint refuses a key". -/
theorem key_mints_key_outlives_revoke :
    let s := (mintW { keyMints := true } c0 id d3 7 tK ⟨[1], [7], none, none, ['m']⟩).1
    let s' := (step c0 id s 8 (.revoke tK)).1
    verify id s' 9 tK 7 = none ∧ (verify id s' 9 (pre .key ++ ['m']) 7).isSome = true ∧
    step c0 id d3 7 (.mint tK ⟨[1], [7], none, none, ['m']⟩) = (d3, false) := by decide

/-! ## Law 7: a reset revokes every older token; a change revokes the other sessions -/

theorem persist_moves {c : Conf} {H : Token → Digest} {s s' : St} (m : Moves c H s s') {z : Row} (hz : z ∈ s.rows) :
    ∃ z' ∈ s'.rows, z'.digest = z.digest ∧ z'.family = z.family := by
  cases m with
  | same => exact ⟨z, hz, rfl, rfl⟩
  | touch f hf => exact ⟨f z, List.mem_map.2 ⟨z, hz, rfl⟩, hf.digest z, hf.family z⟩
  | add ns _ _ _ => exact ⟨z, List.mem_append_left _ hz, rfl, rfl⟩
  | rot r x y t =>
    have hf := keeps_markUsed r.digest t
    exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩), hf.digest z, hf.family z⟩

theorem persist_run {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (es : List (Time × Event)) {z : Row}
    (hz : z ∈ s.rows) : ∃ z' ∈ (run c H s es).rows, z'.digest = z.digest ∧ z'.family = z.family := by
  induction es generalizing s z with
  | nil => exact ⟨z, hz, rfl, rfl⟩
  | cons te es ih =>
    have m := step_moves hs te.1 te.2
    obtain ⟨w, hw, hwd, hwf⟩ := persist_moves m hz
    obtain ⟨v, hv, hvd, hvf⟩ := ih (inv_moves hs m) hw
    exact ⟨v, hv, hvd.trans hwd, hvf.trans hwf⟩

theorem fams_lt {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (p : Row → Bool) :
    ∀ f ∈ (s.rows.filter p).map (·.family), f < s.nextFam := by
  intro f hf
  simp only [List.mem_map, List.mem_filter] at hf
  obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hf
  exact hs.fam z hz

/-- A token whose row is of a dead family is refused after any events, at any time. -/
theorem dead_row_refused {c : Conf} {H : Token → Digest} {fs : List Family} {s1 : St} (hs1 : Inv c H s1)
    (hd : Dead fs s1) {z : Row} (hz : z ∈ s1.rows) (hzf : z.family ∈ fs) (es : List (Time × Event)) (tok : Token)
    (hzd : z.digest = H tok) (t' : Time) (a : Aud) : verify H (run c H s1 es) t' tok a = none := by
  cases hv : verify H (run c H s1 es) t' tok a with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨z2, hz2, hz2d, hz2f⟩ := persist_run hs1 es hz
    obtain ⟨hr, hrd, -⟩ := verify_some hv
    have e := nodup_unique (inv_run hs1 es).nodup hr hz2 (hrd.trans (hzd.symm.trans hz2d.symm))
    exact verify_dead (dead_run hs1 hd es).1 hv (by rw [e, hz2f]; exact hzf)

/-- A token whose row is of a family revoked by `revokeFams` is refused after any events, at any time. -/
theorem revoked_row_refused {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (fs : List Family) (t : Time)
    (hf : ∀ f ∈ fs, f < s.nextFam) {z : Row} (hz : z ∈ s.rows) (hzf : z.family ∈ fs) (es : List (Time × Event))
    (tok : Token) (hzd : z.digest = H tok) (t' : Time) (a : Aud) :
    verify H (run c H (revokeFams s fs t) es) t' tok a = none :=
  dead_row_refused (inv_moves hs (Moves.touch _ (keeps_revokeIn _ _))) (dead_revokeFams t hf)
    (List.mem_map.2 ⟨z, hz, rfl⟩) (by rw [(keeps_revokeIn fs t).family]; exact hzf) es tok
    (by rw [(keeps_revokeIn fs t).digest]; exact hzd) t' a

/-- Law 7, "after a password reset, no token issued before it verifies": every row the user had at the reset, its
access and refresh tokens AND its keys, is refused after the reset and any later events, at any time. -/
theorem reset_revokes_all {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (t : Time) (u : Uuid)
    {z : Row} (hz : z ∈ s.rows) (hza : z.actor = userActor u) (es : List (Time × Event)) (tok : Token)
    (hzd : z.digest = H tok) (t' : Time) (a : Aud) :
    verify H (run c H (step c H s t (.reset u)).1 es) t' tok a = none :=
  revoked_row_refused hs (userFams s u) t (fams_lt hs _) hz
    (by simp only [userFams, List.mem_map, List.mem_filter, decide_eq_true_eq]; exact ⟨z, ⟨hz, hza⟩, rfl⟩)
    es tok hzd t' a

/-- The reset by families (a lemma): after the reset of `u` and any later events, no accepted token is of a family
the user had at the reset, and those families get no new rows. -/
theorem reset_revokes_fams {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) (t : Time) (u : Uuid)
    (es : List (Time × Event)) :
    let sN := run c H (step c H s t (.reset u)).1 es
    (∀ t' tok' a r', verify H sN t' tok' a = some r' → r'.family ∉ userFams s u) ∧
      inFs (userFams s u) sN = inFs (userFams s u) s := by
  have hs1 : Inv c H (revokeFams s (userFams s u) t) := inv_moves hs (Moves.touch _ (keeps_revokeIn _ _))
  obtain ⟨hd, hc⟩ := dead_run hs1 (dead_revokeFams t (fams_lt hs _)) es
  exact ⟨fun t' tok' a r' hv => verify_dead hd hv, hc.trans (inFs_revokeFams _ _ _)⟩

/-- Law 7, the change, "a password change is a credential cut, the caller's session kept": a
change by the user's ACCESS token `tok` refuses, after it and any later events, every row the user had in a family other
than the caller's: an access or refresh token of another login, a key, a token an application holds. -/
theorem change_revokes_all_but_caller {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {t : Time}
    {tok : Token} {m : Row} (hv : verify H s t tok c.api = some m) (hm : m.kind = .access) {z : Row}
    (hz : z ∈ s.rows) (hza : z.actor = m.actor) (hzf : z.family ≠ m.family)
    (es : List (Time × Event)) (tok' : Token) (hzd : z.digest = H tok') (t' : Time) (a : Aud) :
    verify H (run c H (step c H s t (.change tok)).1 es) t' tok' a = none := by
  have e : (step c H s t (.change tok)).1 = revokeFams s (changeFams s m) t := by simp [step, hv, hm]
  rw [e]
  exact revoked_row_refused hs _ t (fams_lt hs _) hz
    (by simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]; exact ⟨z, ⟨hz, hza, hzf⟩, rfl⟩)
    es tok' hzd t' a

/-- Law 7, the change, "a password change keeps the caller's session": every row of the caller's family is in the
store after the change, unchanged. -/
theorem change_keeps_caller {c : Conf} {H : Token → Digest} {s : St} (t : Time) (tok : Token)
    {m : Row} (hv : verify H s t tok c.api = some m) {z : Row} (hz : z ∈ s.rows)
    (hk : z.family = m.family) : z ∈ (step c H s t (.change tok)).1.rows := by
  simp only [step, hv]
  split
  · have hnf : z.family ∉ changeFams s m := by
      simp only [changeFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro ⟨w, ⟨hw, -, hwf⟩, hwz⟩
      exact hwf (hwz.trans hk)
    have e : revokeIn (changeFams s m) t z = z := by simp [revokeIn, hnf]
    exact List.mem_map.2 ⟨z, hz, e⟩
  · exact hz

def tA3 : Token := pre .access ++ ['e']
/-- Alice logs in a second time at 7 (family 2), besides her session (family 0) and her key (family 1). -/
def d4 : St := (step c0 id d3 7 (.login alice [1] [7] ['e'] ['f'])).1

/-- Witness of the change: Alice changes her password with her session's token at 8; her other session and her key,
which verified before, are refused, and her own session still verifies. -/
theorem change_witness :
    let s := (step c0 id d4 8 (.change tA2)).1
    (verify id d4 9 tA3 7).isSome = true ∧ (verify id d4 9 tK 7).isSome = true ∧
    (step c0 id d4 8 (.change tA2)).2 = true ∧
    verify id s 9 tA3 7 = none ∧ verify id s 9 tK 7 = none ∧ (verify id s 9 tA2 7).isSome = true := by
  decide

/-- The earlier change: the user's other SESSION families only, never a key. -/
def changeFamsKeepKeys (s : St) (m : Row) : List Family :=
  (s.rows.filter (fun r => decide (r.actor = m.actor ∧ r.kind ≠ .key ∧ r.family ≠ m.family))).map (·.family)

/-- Control: "a change that keeps the keys leaves Alice's key, made before the change, verifying after it; the real
change refuses it". -/
theorem change_keeping_keys :
    (verify id (revokeFams d4 (changeFamsKeepKeys d4 (rowOf d4 tA2)) 8) 9 tK 7).isSome = true ∧
    verify id (step c0 id d4 8 (.change tA2)).1 9 tK 7 = none := by decide

/-- A reset that revokes only the session families of the user. -/
def resetFamsNoKeys (s : St) (u : Uuid) : List Family :=
  (s.rows.filter (fun r => decide (r.actor = userActor u ∧ r.kind ≠ .key))).map (·.family)

/-- Control: "a reset that forgets the key families leaves Alice's key verifying after the reset; the real reset
refuses it". -/
theorem reset_forgetting_keys :
    (verify id (revokeFams d3 (resetFamsNoKeys d3 alice) 7) 7 tK 7).isSome = true ∧
    verify id (step c0 id d3 7 (.reset alice)).1 7 tK 7 = none := by decide

/-! ## Law 7: the email OTP -/

inductive Purpose
  | verify
  | reset
  | login
  /-- the swap of a logged-in user's address (Otp.lean); a code of purpose `login` is refused by the module -/
  | change
  deriving DecidableEq, Repr

/-- An OTP row: `SHA-256(challenge)`, `SHA-256(challenge, code)`, the address and purpose it was issued for, the
judged guesses, the expiry, `used_at`. -/
structure Otp where
  id : Digest
  code : Digest
  email : List Char
  purpose : Purpose
  attempts : Nat
  expires : Time
  used : Option Time
  deriving DecidableEq, Repr

/-- A guess: the one statement `UPDATE … SET attempts = attempts+1, used_at = CASE WHEN code_digest = $2 THEN now()
END WHERE id_digest = $1 AND email = $3 AND purpose = $4 AND used_at IS NULL AND expires_at > now() AND attempts < 3
RETURNING`. `none`: no row matched (not judged); `some b`: judged, `b` the success. -/
def guess (o : Otp) (t : Time) (id code email : List Char) (p : Purpose) : Otp × Option Bool :=
  if o.id = id ∧ o.email = email ∧ o.purpose = p ∧ o.used = none ∧ t < o.expires ∧ o.attempts < 3 then
    if o.code = code then ({ o with attempts := o.attempts + 1, used := some t }, some true)
    else ({ o with attempts := o.attempts + 1 }, some false)
  else (o, none)

abbrev Guess := Time × List Char × List Char × List Char × Purpose

def guesses : Otp → List Guess → List (Option Bool)
  | _, [] => []
  | o, (t, i, k, e, p) :: gs => (guess o t i k e p).2 :: guesses (guess o t i k e p).1 gs

/-- The judged guesses of a list of answers. -/
def judged : List (Option Bool) → Nat
  | [] => 0
  | x :: l => (if x.isSome then 1 else 0) + judged l

/-- The successes of a list of answers. -/
def wins : List (Option Bool) → Nat
  | [] => 0
  | x :: l => (if x = some true then 1 else 0) + wins l

theorem otp_bound (o : Otp) (h3 : o.attempts ≤ 3) (gs : List Guess) :
    judged (guesses o gs) + o.attempts ≤ 3 ∧ wins (guesses o gs) ≤ (if o.used = none then 1 else 0) ∧
      (o.used ≠ none → judged (guesses o gs) = 0) := by
  induction gs generalizing o with
  | nil => simp only [guesses, judged, wins]; exact ⟨by omega, by split <;> omega, fun _ => trivial⟩
  | cons g gs ih =>
    obtain ⟨t, i, k, e, p⟩ := g
    simp only [guesses]
    unfold guess
    split
    · rename_i hc
      obtain ⟨-, -, -, hu, -, ha⟩ := hc
      split
      · obtain ⟨i1, i2, i3⟩ := ih { o with attempts := o.attempts + 1, used := some t } (by simp only; omega)
        have j : judged (guesses { o with attempts := o.attempts + 1, used := some t } gs) = 0 := i3 (by simp)
        simp only [reduceCtorEq, ite_false] at i2
        simp only [judged, wins, Option.isSome_some, ite_true, hu, ne_eq, not_true_eq_false, false_implies,
          and_true] at i1 ⊢
        omega
      · obtain ⟨i1, i2, -⟩ := ih { o with attempts := o.attempts + 1 } (by simp only; omega)
        simp only [hu, ite_true] at i2
        simp only [judged, wins, Option.isSome_some, ite_true, hu, ne_eq, not_true_eq_false, false_implies,
          and_true, Option.some.injEq, Bool.false_eq_true, ite_false] at i1 ⊢
        omega
    · obtain ⟨i1, i2, i3⟩ := ih o h3
      simp only [judged, wins, Option.isSome_none, Bool.false_eq_true, ite_false, reduceCtorEq, Nat.zero_add]
      exact ⟨i1, i2, i3⟩

/-- Law 7, "an OTP is single use with at most 3 judged guesses": from a fresh row, any sequence of guesses has at
most one success and at most 3 judged guesses. -/
theorem otp_single_use (o : Otp) (h0 : o.attempts = 0) (hu : o.used = none) (gs : List Guess) :
    wins (guesses o gs) ≤ 1 ∧ judged (guesses o gs) ≤ 3 := by
  have := otp_bound o (by omega) gs
  simp [hu] at this
  omega

/-- Law 7, "a success implies the OTP was issued for that (email, purpose) and is unexpired": a successful guess names
the row's challenge, address and purpose, the right code, before the expiry, and the row was unused. -/
theorem otp_success_bound {o : Otp} {t : Time} {i k e : List Char} {p : Purpose}
    (h : (guess o t i k e p).2 = some true) :
    o.id = i ∧ o.email = e ∧ o.purpose = p ∧ o.code = k ∧ t < o.expires ∧ o.used = none := by
  unfold guess at h
  split at h
  · rename_i hc
    split at h
    · rename_i hk; exact ⟨hc.1, hc.2.1, hc.2.2.1, hk, hc.2.2.2.2.1, hc.2.2.2.1⟩
    · cases h
  · cases h

def o0 : Otp := ⟨['c'], ['k'], ['a', '@'], .reset, 0, 600, none⟩

/-- Witness: two wrong guesses then the right one succeed; a fourth is not judged; the bound is reached. -/
theorem otp_witness :
    guesses o0 [(1, ['c'], ['x'], ['a', '@'], .reset), (2, ['c'], ['y'], ['a', '@'], .reset),
      (3, ['c'], ['k'], ['a', '@'], .reset), (4, ['c'], ['k'], ['a', '@'], .reset)] =
      [some false, some false, some true, none] := by decide

/-- A guess that does not compare the address. -/
def guessNoEmail (o : Otp) (t : Time) (id code _email : List Char) (p : Purpose) : Otp × Option Bool :=
  guess o t id code o.email p

/-- Control: "a guess that does not bind the address succeeds for another address (better-auth GHSA-2f9c-7xj7-gh55);
the real guess is not judged". -/
theorem otp_unbound_email :
    (guessNoEmail o0 1 ['c'] ['k'] ['b', '@'] .reset).2 = some true ∧
    (guess o0 1 ['c'] ['k'] ['b', '@'] .reset).2 = none := by decide

/-- A guess that does not compare the purpose. -/
def guessNoPurpose (o : Otp) (t : Time) (id code email : List Char) (_p : Purpose) : Otp × Option Bool :=
  guess o t id code email o.purpose

/-- Control: "a guess that does not bind the purpose lets a code issued for a reset log in; the real guess is not
judged". -/
theorem otp_unbound_purpose :
    (guessNoPurpose o0 1 ['c'] ['k'] ['a', '@'] .login).2 = some true ∧
    (guess o0 1 ['c'] ['k'] ['a', '@'] .login).2 = none := by decide

/-- A guess that does not compare the expiry. -/
def guessNoExpiry (o : Otp) (t : Time) (id code email : List Char) (p : Purpose) : Otp × Option Bool :=
  if o.id = id ∧ o.email = email ∧ o.purpose = p ∧ o.used = none ∧ o.attempts < 3 then
    if o.code = code then ({ o with attempts := o.attempts + 1, used := some t }, some true)
    else ({ o with attempts := o.attempts + 1 }, some false)
  else (o, none)

/-- Control: "a guess that does not check the expiry accepts the code at 600 (the expiry) and at 700; the real guess
judges it at 599 and refuses it at 600". -/
theorem otp_no_expiry_check :
    (guessNoExpiry o0 600 ['c'] ['k'] ['a', '@'] .reset).2 = some true ∧
    (guessNoExpiry o0 700 ['c'] ['k'] ['a', '@'] .reset).2 = some true ∧
    (guess o0 599 ['c'] ['k'] ['a', '@'] .reset).2 = some true ∧
    (guess o0 600 ['c'] ['k'] ['a', '@'] .reset).2 = none := by decide

/-- A guess decided on a stale snapshot `seen` (a SELECT, then an UPDATE without the WHERE): the count is written on
the current row, the check was read from the snapshot. -/
def guessStale (seen cur : Otp) (t : Time) (id code email : List Char) (p : Purpose) : Otp × Option Bool :=
  match (guess seen t id code email p).2 with
  | some ok => ({ cur with attempts := cur.attempts + 1, used := if ok then some t else cur.used }, some ok)
  | none => (cur, none)

/-- Control: "five guesses that all read the fresh row before any writes are all judged, and two of them succeed;
the one-statement guess judges three and lets one win". -/
theorem otp_stale_read_judges_more :
    let g (cur : Otp) (k : List Char) := guessStale o0 cur 1 ['c'] k ['a', '@'] .reset
    let r1 := g o0 ['x']; let r2 := g r1.1 ['k']; let r3 := g r2.1 ['y']; let r4 := g r3.1 ['k']
    let r5 := g r4.1 ['z']
    judged [r1.2, r2.2, r3.2, r4.2, r5.2] = 5 ∧ wins [r1.2, r2.2, r3.2, r4.2, r5.2] = 2 ∧
    judged (guesses o0 [(1, ['c'], ['x'], ['a', '@'], .reset), (1, ['c'], ['y'], ['a', '@'], .reset),
      (1, ['c'], ['z'], ['a', '@'], .reset), (1, ['c'], ['k'], ['a', '@'], .reset)]) = 3 := by decide


/-! ## `/revoke` stays SERIALIZABLE

`POST /revoke` of a refresh token (or a login's access token) ends its whole family with ONE statement,
`UPDATE token SET deleted_at = now() WHERE family = $1 AND deleted_at IS NULL` (`revokeFamily`). At READ COMMITTED that
statement updates the rows of its snapshot whose LATEST version still has `deleted_at IS NULL` (a row a concurrent
writer holds is waited for and re-checked, EvalPlanQual), and never sees a row inserted by a transaction that had
not committed when it began. A rotation of the same family (SERIALIZABLE, `rotateSQL` then `insertPair`) ends the
presented row and inserts its successor in that family: the revoke waits on the presented row, skips it once the
rotation commits, and misses the successor. Under SERIALIZABLE the revoke's update of the presented row meets the
rotation's committed update: 40001, and its retry (a new snapshot) ends the successor too. A row is `(id, ended)`. -/

/-- The family-end statement at READ COMMITTED: the rows whose ids were in its snapshot `vis` and are not ended at
their latest version are ended; the others are left. -/
def rcEndFam (vis : List Nat) (rows : List (Nat × Bool)) : List (Nat × Bool) :=
  rows.map fun r => if r.1 ∈ vis ∧ r.2 = false then (r.1, true) else r

/-- The rotation of row `j` into the new row `k`: `j` ended, `k` appended live. -/
def rotFam (j k : Nat) (rows : List (Nat × Bool)) : List (Nat × Bool) :=
  rows.map (fun r => if r.1 = j then (r.1, true) else r) ++ [(k, false)]

/-- **rc_family_end_misses_successor** (control). A family of an access row `1` and a refresh row `2`; a
rotation of `2` (successor `3`) commits while the READ COMMITTED revoke waits on row `2`: the revoke ends `1`, skips
`2` (already ended) and never sees `3`, which stays live after a revoke that answered 200; that is
`revocation_monotone`'s conclusion broken ("after the revoke of a token of F, no row of F verifies"). The SERIALIZABLE
revoke's retry reads after the rotation and ends every row. So `/revoke`'s hit keeps SERIALIZABLE (Go-must: "EACH of
refresh, mint, revoke, reset and change is ONE SERIALIZABLE transaction").

What it refutes is the ONE-statement revoke at READ COMMITTED, nothing more. It does not show that READ COMMITTED
would need a lock per family: a second family `UPDATE` in the same READ COMMITTED transaction takes a new snapshot
after the first one waited for the rotation's commit, so it sees and ends the successor; that cheaper alternative is
not modelled here, and SERIALIZABLE is kept because it is the form the laws are proved under, not because the
alternative fails. The control is a list model of the two statements (`rcEndFam`, `rotFam`), not a run of `step`. -/
theorem rc_family_end_misses_successor :
    rcEndFam [1, 2] (rotFam 2 3 [(1, false), (2, false)]) = [(1, true), (2, true), (3, false)] ∧
    rcEndFam [1, 2, 3] (rotFam 2 3 [(1, false), (2, false)]) = [(1, true), (2, true), (3, true)] := by
  decide

end Z0laws.Tokens

import Mathlib.Tactic
import Z0laws.IdentityPredicates

/-!
# Passkey: the WebAuthn Level 3 ceremonies and the credential-write check

Source: W3C WebAuthn Level 3, Recommendation of 25 August 2026: the credential record §4, registration §7.1,
authentication §7.2, signCount §6.1.1, BE/BS §6.1.3, AAGUID §6.5.1.

> Passkeys are in v0.5.0: a routed `passkey` resource, held by the credential-write
> check (its six conditions). Lean first: `Passkey`, and `IdentityPredicates.factor_on_set`.

> A credential write is held by one Go function, whatever the rows say. `ErrAsRule` unless: 1. a person acts with
> their own access token; 2. the record's user is the principal's actor; 3. when `factor_on`: `login_fresh` and
> `amr ∋ mfa`, otherwise `login_fresh`; 4. a delete never removes the last credential; 5. the TOTP goes only through
> `remove_factor`, with its code proof; 6. a notice follows the commit.


> The owner is the row's user, read from the passkey row the operation
> names, never an argument the caller picks. `add_passkey` and the DELETE run the six-condition check inside the
> write's own transaction, at its commit; the registration challenge binds (user, purpose, rpId, origin, session).

Model. Two parts.
1. The credential-write check (`credCheck`, `credWrite`): a principal (`Pr`: kind, actor, the presented session row,
   `amr ∋ mfa`), the operation (`COp`), which names the row it writes (the user row of an action or of a new passkey;
   a factor row by id), a snapshot (`IdentityPredicates.Db` and the factor set `Fct`). There is no owner argument: the
   owner of a delete is the user of every factor row it hits (`COp.hit`), the owner of the rest is the user row named
   (`COp.target`), and `ownOk` asks both to be the actor. The decision is the policy rows (ANY function) and the check;
   the notice is the write's output (`notices`).
2. The ceremonies (`PSt`, `pact`, `prun`): the user rows (`IdentityPredicates.U`), the challenge rows (`Ch`: the
   digest's id, purpose, the principal it is bound to (the user at a registration, the login attempt at an
   authentication, since assertion options name no user), expiry, used, and the session that began a
   registration), the credential records (`Cred`, L3 §4: credential id, user, public key, signCount, BE, BS,
   `created_at`, deleted, `uvInitialized`), and the rest of the database the check reads (`db`: password rows, links,
   session rows; `totp`: the TOTP rows). The factor set the check reads is the TOTP rows and the passkeys (`fsOf`).
   One event is one committed SERIALIZABLE transaction at the database instant `t`: options (a challenge row inserted
   under a new id), `add_passkey` (`reg a p r`: user `a`, presented by `p`), an authentication response, a DELETE
   (`delete p k`, presented by `p`), a mark raising `cut K` (`credentials_changed_at`, `factors_reset_at`), a mark
   raising `cut S` only (`end_sessions`). A response (`Resp`) is what the verifier parses: clientDataJSON's `type`,
   `challenge`, `origin`; authenticatorData's `rpIdHash`, UP, UV, BE, BS, signCount; the credential id; the attested
   key at a registration; `userHandle`; and `key`, the public key of the private key that signed it (the signature as
   an oracle). The ceremony consumes the challenge it names (bound to the same principal and session) whether it is
   accepted or not. Registration (§7.1) at its commit: the challenge unused, unexpired, of purpose `reg`, bound to the
   user AND to the presenting session; type, origin, rpIdHash, UP, UV when required, BE/BS valid; the credential id not
   registered for ANY user, deleted rows included (§7.1 step 26); the user can act and the insert is above `cut K`; and
   `credCheck` of `pkCreate a` in the same snapshot. A DELETE at its commit: `credCheck` of `pkDelete k`.
   Authentication (§7.2): the challenge of purpose `auth` bound to the attempt; the credential found by id, not
   deleted; `userHandle` present and its user (§7.2 step 6, the discoverable path); BE equal to the stored BE, BE/BS
   valid; the signature; signCount by the L3 rule; its user can act and the credential is above `cut K`. Accepted, it
   writes the new signCount and BS and logs in the credential's user. The policy rows are not in `pact`: a law over it
   holds for any rows, which only refuse more.

Laws (the check).
- `cred_write_check`: whatever the rows, an accepted credential write meets the six conditions, the owner read from
  the rows: a person's own access token (no client token, Via, key or handler), a session row of the database; the
  user row it names and every factor row it deletes are the actor's; a fresh login, and `amr ∋ mfa` when a factor of
  the set is on; a delete leaves the actor a sign-in credential; no bare DELETE of the TOTP and `remove_factor` only
  with its code; one notice, to the actor (`notices` is definitional; its content is Go-must PK-13).
- `other_record_refused` (for every caller: a write hitting another user's factor row, or naming another user's row),
  `touches_only_actor` (an accepted write leaves every other user's factor rows as they were),
  `last_signin_kept` (after an accepted write, EVERY user who could sign in still can), `pre_mfa_refused` (attack
  1), `client_refused` (attack 2). Witness `cred_write_witness`. Controls, one per clause, each meeting every other
  clause: `rows_only_admits_client` (rows alone let a consented client through), `tok_of_other_refused` (another user's
  session row), `create_for_other_refused` (another user's record), `cross_user_delete_refused` (with the
  owner taken from the caller, user 1 deletes user 2's only passkey and user 2 can no longer sign in),
  `fresh_only_admits_pre_mfa` (condition 3 without `mfa`), `holds_check_vacuous` and `before_state_strands`
  (condition 4 read as `holds_credential`, or before the delete), `bare_delete_skips_code` (condition 5),
  `remove_factor_scoped`, `tok_not_in_db_refused` (a session row not in the database),
  `delete_names_no_row_refused` (a DELETE of an id that names no row).

Laws (the ceremonies).
- `challenge_once`: over any run from a state with no challenge, the challenges consumed by accepted ceremonies are
  pairwise distinct. Control `replay_without_once` (the check without `used`).
- `challenge_bound`: an accepted registration used a challenge of purpose `reg` bound to the registering user and to
  the session presenting the finish, inside its expiry, with the RP's origin and rpIdHash, and the new credential is
  that user's; an accepted assertion used a challenge of purpose `auth` bound to its attempt. Controls
  `unbound_challenge_crosses` (attempt 2 finishes with attempt 1's challenge) and `finish_from_other_session` (a
  challenge begun by the fresh `mfa` session 7 is finished from the attacker's pre-MFA session 8; a design that checks
  at `begin_passkey` and binds the user alone stores the attacker's passkey; session 8 is refused even with `mfa`).
- the origins that are named (L3 §5.11), a list the application gives at its start. `origin_only`: a list of names changes
  whether the response's own origin is taken and nothing else of a ceremony. `named_only`: over any run, whatever is
  accepted came from a named origin, under the one RP ID. `naming_moves_nothing_else`: another list of names touches no
  ceremony of an origin both lists judge alike, and no passkey. `two_lists`: the application's list and the file of the RP
  ID's domain must both let a page; so who comes to hold that domain takes nothing at an origin not named, and with its
  file gone no page outside it has a passkey. Witness `moved_witness`. The price `named_origin_signs_in_as_anyone`: whoever
  holds a named origin can sign in as anybody who answers with a passkey on a page there; and what they did with that login
  outlives the name, a passkey of their own first (`unnamed_origin_leaves_its_passkeys`). Control
  `request_origin_admits_any`: an origin taken from a request is no check.
- `stored_by_owner`: over any run from no credential, every stored record (live or deleted) was written by an
  accepted `add_passkey` of its id and user whose principal was a person, that user, presenting their own session
  row of the database, fresh at the commit, holding `mfa` when a factor of the user was on in that transaction, the
  challenge bound to that user and that session. `reg_refuses_h1`: a client's token or a pre-MFA session registers
  nothing. `delete_checked`: an accepted DELETE deletes only a record of the actor and leaves every user who could
  sign in able to (`fsOf_delete`: the post-state's factor set is the check's `after`).
- `cid_unique`: credential ids stay pairwise distinct over every run. Control `dup_cid_commits`.
- `asserts_own_user`: an accepted assertion logs in the user of the one record with its credential id, signed by that
  record's key, its `userHandle` present and that user. Controls `handle_trusted_takes_over`,
  `handle_missing_refused`.
- `sign_count_floor`, `clone_detected` (§6.1.1, §7.2). Witness `passkey_witness`. Controls `strict_refuses_synced`,
  `ge_admits_clone`.
- `be_immutable`, `flags_valid` (§6.1.3). `be_immutable` is structural (no event writes BE); its content is PK-8 and
  PK-11. Control `be_unchecked`.
- `deleted_verifies_nothing`: after an accepted DELETE, no later assertion of that credential is accepted.
- `cut_kills_passkey`: after a mark of `cut K` at or above the credential's `created_at` (a factor reset, a proof of
  the address, a password change), no later assertion of it is accepted. `cutS_keeps_passkey`: `end_sessions` changes
  no assertion's outcome.
- `pk_gives_no_authority`: whoever knows a credential's id and public key and not its private key gets no assertion
  accepted, and cannot register that id again. So the public key is not a `Secret()` and is not sealed; it is not
  shown either (no reader).
- `mfa_needs_uv`, `uvi_all`, `passkey_is_mfa` (L3 §4; every passkey ceremony requires UV): every
  accepted registration and assertion had UV, every stored record has `uvInitialized` true, so every passkey login
  holds `hwk` and `mfa`. `uv_less_login_writes_nothing`: a login without it writes no credential when a factor is on.
  Controls `up_only_refused` (a UP-only assertion: refused by the one verifier, accepted by a UP-only one) and
  `uv_flag_without_init` (a record with `uvInitialized` false: the UV bit alone would count it as mfa).

Finding. Condition 4 of the check names `holds_credential`, which counts a live login token.
The person deleting a passkey always holds their own live session, so condition 4 read as `holds_credential` refuses
nothing (`holds_check_vacuous`). The law reads it as `signIn`: a password, a live passkey or a live link, in the
state AFTER the write. The TOTP is not a sign-in credential.

What it does NOT say. Cryptography (the signature, the attestation statement, the COSE key) is an oracle. An origin is
a value (scheme, host and port; no parse of it), the RP ID is one value for every ceremony, and what a browser asks of the
file (its order, its five labels, its redirects, a cache) is `Web.lets`, a membership. Every ceremony requires UV,
so `uvInitialized` is always true for a record z0 stores; it is kept as L3's record field and never raised. `p.mfa` is
the presented login's `amr`, a bit of the principal: that it is read from the same login row as `auth_time` is Go-must
PK-12. A passkey used as the second step after a password is the same verifier (UV required), so it adds nothing to
model. Who may begin a registration is not modelled (`opts` inserts any challenge): the check runs at the commit and
the session binding must match the finisher, so a challenge bound to another session serves nobody (PK-3). The AAGUID, transports and the name are shown, not
checked. The options a browser gets and the signal API (§5.1.10) are not modelled: username enumeration is Go-must PK-9. The login
session an accepted assertion makes is `IdentityPredicates`' login event. 40001 and the retry: the model is the serial
order; two ceremonies racing on one challenge both write its row, so one aborts (PK-3).

The world the Go must make true (the test list; each a PostgreSQL test).
1. ONE SQL function `factor_copy(user)` = the largest `confirmed_at` of the user's live factors (a TOTP above `cut F`,
   a passkey not deleted above `cut K`), NULL when none, written into `users.mfa_confirmed_at`
   (`IdentityPredicates.factor_on_set`). Test: a TOTP and a passkey, remove either: the factor stays on and the column is
   the other's stamp; remove both: NULL.
2. Every transaction that writes a factor row (a TOTP confirm or removal, a passkey registration or DELETE, the proof's
   deletes) or a mark of the user (`mark_floor`: a factor reset, `credentials_changed_at`) recomputes the column in that
   transaction; none clears it by hand (`clear_on_remove_breaks`). Test: each writer, then `factor_on` read by a row of
   `session`, the second step and the owner check.
3. A challenge row is ONE row per challenge (a digest of 32 random bytes, never the value): its purpose, the principal
   it is bound to (the user at a registration; the login attempt at an authentication), the session that began a
   registration (`begin_passkey`'s session record), the RP ID and origin, its expiry. The ceremony DELETEs it
   `WHERE digest = $1 AND bound = $2 AND session = $3 RETURNING` in its own transaction, whatever the outcome, and goes
   on only with the row it got (`challenge_once`, `challenge_bound`). `begin_passkey` binds the CALLER's own session
   (the record of the presented token) and the path's user, never a session or user named in the request body. Test: the same response twice: the second is
   refused; two concurrent submissions: one 40001 or one empty `RETURNING`, never two logins; a challenge of another
   attempt or user, of the other purpose, or expired: refused; a challenge begun in session A and finished from
   session B of the same user: refused, even when B is fresh with `mfa` (`finish_from_other_session`).
4. Registration verifies, in `add_passkey`'s transaction: clientDataJSON `type = webauthn.create`, `challenge` (the
   row above), `origin` one of the origins the application named at its start, compared whole, never one read from the
   request, a setting or a record (`named_only`, `request_origin_admits_any`),
   `rpIdHash` = SHA-256 of the RP ID, UP, UV, BE/BS not (0, 1), the
   credential id at most 1023 bytes (§7.1), the attested public key parsed and its `alg` among the options'
   `pubKeyCredParams` (§7.1); the user can act and the insert's `created_at` is above `cut(K)`; and the check of
   PK-13 in the same transaction, at the commit, not only at `begin_passkey` (`challenge_bound`, `stored_by_owner`).
   Test per check: a response failing it is refused and writes no credential.
5. A UNIQUE index on `identity.passkey(credential_id)` over every row, deleted ones included; registration of a stored
   id is refused with a 4xx, never a 500 (`cid_unique`). Test: user B registers user A's credential id (any key):
   refused; A's passkey, deleted, then A's authenticator re-registers the same id: refused.
6. Authentication verifies, in its transaction: the record found by credential id, not deleted; `userHandle` PRESENT
   (no user is named before the ceremony; §7.2 step 6) and equal to the record's user (the user logged in is
   ALWAYS the record's); type `webauthn.get`, challenge, origin, rpIdHash, UP, and UV REQUIRED (the
   options say `userVerification: required`, and a response without UV is refused whatever the options said); BE equal to the stored BE; BE/BS
   valid; the signature over `authenticatorData || SHA-256(clientDataJSON)` with the stored public key; `can_act` and
   `created_at > cut(K)` of the user (`asserts_own_user`, `cut_kills_passkey`, `cutS_keeps_passkey`). Test: an
   attacker's passkey with the victim's `userHandle`: refused; no `userHandle`: refused; a UP-only assertion (UV flag
   0): refused (`up_only_refused`); a passkey after
   `end_sessions`: still logs in; after a factor reset or a proof: refused.
7. signCount (§6.1.1): accepted iff both the stored and the new count are 0, or the new one is greater; refused
   otherwise (z0 fails the ceremony, as SimpleWebAuthn does); an accepted assertion writes the new count and BS in its
   transaction (`clone_detected`, `sign_count_floor`). Test: counts 0, 0, 0 accepted; 5 then 7 accepted, then 6 and 7
   refused; a stored 5 and a new 0 refused.
8. BE is written once at registration and never updated; BS is updated at each accepted assertion (`be_immutable`,
   `flags_valid`). Test: an assertion with BE flipped is refused; BS 0 → 1 is stored.
9. Authentication options are the same whatever username the request names (no `allowCredentials`, discoverable
   credentials); the same answer and timing for a known and an unknown user. Test: options for an existing and a
   non-existing account are byte-equal but for the challenge.
10. A DELETE of a passkey is a soft delete under core's no-restore mark: no restore operation, route or scope; a
    deleted record verifies nothing (`deleted_verifies_nothing`). Test: DELETE, then the authenticator's assertion is
    refused; no `restore` route exists.
11. The public key and signCount are stored, not `Secret()`, not sealed, and not shown: the resource shows `id`, `name`,
    `aaguid`, `transports`, `backup_state`, `created_at`, `last_used_at`; `PATCH` writes `name` only
    (`pk_gives_no_authority`). Test: a GET has no `public_key` and no `sign_count`; a PATCH of any other field is 422.
12. Every passkey ceremony requires UV, registration and assertion alike, through the one verifier:
    there is no setting that lowers it. `uvInitialized` is stored at registration (true) and never updated. So every
    passkey login holds `hwk` and `mfa` in its `amr` (`mfa_needs_uv`, `uvi_all`, `passkey_is_mfa`;
    `uv_flag_without_init`, `up_only_refused`). A passkey as the second step after a password login is the same
    assertion (UV required) and must be a record of the attempt's user; its `amr` is `pwd`, `hwk` and `mfa`. `amr`
    and `auth_time` of the principal are read from the same login row (the session's), never from the request. Test:
    a registration and an assertion with UV 0: refused; a passkey login: `amr` holds `hwk` and `mfa`; a password then
    another user's passkey as the second step: refused.
13. ONE Go function holds every credential write (passkey create and delete, `enrol_factor`, `confirm_factor`,
    `remove_factor`, `regenerate_recovery`, `change_password`), called inside the write's own transaction at its
    commit, whatever the policy rows answer (`cred_write_check`, `stored_by_owner`, `delete_checked`): (1) the
    principal is a person with their own access token: no `fromClient`, no `Via`, no API key, no `Handler`; its
    session row is read in the transaction; (2) the owner is READ FROM THE ROW the operation names: the passkey row's
    `user_id` for a DELETE (loaded by id, never from the URL's user or the actor), the user row for an action and for
    `add_passkey`, the user's own TOTP row for `remove_factor`; it must be the actor (an admin acts only through
    `factor_reset` or `end_sessions`, judged by rows); (3) `login_fresh` of the presented session, and, when
    `factor_on`, `amr ∋ mfa`; (4) a delete leaves the user a password, a live passkey or a live link, read in the
    write's transaction AFTER its own delete (not `holds_credential`: `holds_check_vacuous`); (5) the TOTP has no
    DELETE route, `remove_factor` checks its code and removes only its user's TOTP (`touches_only_actor`); (6) one
    notice to the user after the commit (`PurposeFactorAdded` and a removed-factor purpose). Each refusal is
    `ErrAsRule`. Tests: an admin row allowing `passkeys:create` to every principal, then a consented client and a DCR
    client: refused (`rows_only_admits_client`); a session from before the factor, re-authenticated by password, adds a
    passkey: refused (`fresh_only_admits_pre_mfa`); user A deletes user B's passkey by its id: refused, and B's passkey
    still logs in (`cross_user_delete_refused`); user A adds a passkey on B's record: refused; a passwordless user
    deletes the only passkey: refused; one of two: accepted; each accepted write: one notice.
14. The proof of an address and the cut of a password change delete every passkey of the user with the TOTP rows, and `issued_max` (the
    floor of `mark_floor`) reads every factor stamp, passkeys included (`IdentityPredicates.proof_clears_set`, which
    holds by construction of the deletes, `reset_ends_factors`, `cut_covers_passkey`). Test: a passkey registered with
    `created_at` ahead of a reset's `now()`: dead after the reset; a pre-hijacker's passkey: dead after the owner's
    proof.
-/

namespace Z0laws.Passkey

open Z0laws.IdentityPredicates

/-! ## The credential-write check -/

/-- The kind of the principal's token: a person's own access token, a client's (consented, DCR, CIMD), a token acting
`Via` another, an API key, a `Handler`. -/
inductive Kind | person | client | via | key | handler
  deriving DecidableEq, Repr

/-- The principal: its kind, actor, the presented session row, `amr ∋ mfa` (of that same login row: Go-must PK-12). -/
structure Pr where
  kind : Kind
  actor : ℕ
  tok : Tk
  mfa : Bool
  deriving DecidableEq, Repr

/-- A credential write, naming the row it writes: the user row of an action or of a new passkey (`u`), or a factor row
by its id (a passkey's DELETE, a bare DELETE of the TOTP's row). There is no owner argument: the owner is read from
the row. -/
inductive COp
  | pkCreate (u : ℕ)
  | pkDelete (i : ℕ)
  | enrol (u : ℕ)
  | confirm (u : ℕ)
  /-- `remove_factor` on user `u`, its code proof checked (`code`). -/
  | removeFactor (u : ℕ) (code : Bool)
  | regen (u : ℕ)
  | changePassword (u : ℕ)
  /-- A bare DELETE of the TOTP's row: no code. -/
  | totpDelete (i : ℕ)
  deriving DecidableEq, Repr

def COp.isDelete : COp → Bool
  | .pkDelete _ | .totpDelete _ | .removeFactor _ _ => true
  | _ => false

/-- The user row a write names; `none`: a factor row's delete by id. -/
def COp.target : COp → Option ℕ
  | .pkCreate u | .enrol u | .confirm u | .removeFactor u _ | .regen u | .changePassword u => some u
  | .pkDelete _ | .totpDelete _ => none

/-- The factor rows a write deletes: the passkey row of its id, the TOTP row of its id, the TOTP rows of its user. -/
def COp.hit : COp → Fct → Bool
  | .pkDelete i, f => f.id == i && f.kind == .passkey
  | .totpDelete i, f => f.id == i && f.kind == .totp
  | .removeFactor u _, f => f.user == u && f.kind == .totp
  | _, _ => false

/-- The factor set after the write. -/
def COp.after (fs : List Fct) (op : COp) : List Fct :=
  fs.map (fun f => if op.hit f then { f with del := true } else f)

/-- Condition 2, read from the rows the write names: the user row it names is the actor's, every factor row it deletes
is the actor's, and a delete by id names a row. -/
def ownOk (fs : List Fct) (a : ℕ) (op : COp) : Bool :=
  op.target.all (· == a) && (fs.filter op.hit).all (·.user == a) && (op.target.isSome || !(fs.filter op.hit).isEmpty)

/-- The sign-in credentials of the user: a password, a live passkey, a live link (the TOTP is a second factor only). -/
def signIn (d : Db) (fs : List Fct) (a : ℕ) : Bool :=
  d.pwd.contains a || fs.any (fun f => f.user == a && f.kind == .passkey && fLive (d.users a) f) ||
    d.links.any (fun l => l.user == a && !l.del && above .K (d.users a) l.made)

/-- Condition 5: the TOTP goes only through `remove_factor`, with its code. -/
def totpOk : COp → Bool
  | .totpDelete _ => false
  | .removeFactor _ c => c
  | _ => true

/-- The check, conditions 1 to 4: a person, with their own session row, a row of the database; every row written is theirs;
a fresh login, with `mfa` when a factor of the set is on; a delete leaves the actor a sign-in credential. -/
def check14 (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp) : Bool :=
  p.kind == .person && p.tok.user == p.actor && d.toks.contains p.tok && ownOk fs p.actor op &&
    fresh now w idle (d.users p.actor) p.tok && (!factorOnSet (d.users p.actor) fs p.actor || p.mfa) &&
    (!op.isDelete || signIn d (op.after fs) p.actor)

/-- The check of a credential write (condition 6 is `notices`). -/
def credCheck (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp) : Bool :=
  check14 now w idle d fs p op && totpOk op

/-- The decision: the policy rows (ANY function, admin-edited data) and the check. -/
def credWrite (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp) : Bool :=
  rows p op && credCheck now w idle d fs p op

/-- Condition 6: an accepted write sends one notice, to the actor, who owns every row written. -/
def notices (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp) : List ℕ :=
  if credWrite rows now w idle d fs p op then [p.actor] else []

theorem hit_isDelete {op : COp} {f : Fct} (h : op.hit f = true) : op.isDelete = true := by
  cases op <;> simp_all [COp.hit, COp.isDelete]

theorem ownOk_parts {fs : List Fct} {a : ℕ} {op : COp} (h : ownOk fs a op = true) :
    (∀ u, op.target = some u → u = a) ∧ (∀ f ∈ fs, op.hit f = true → f.user = a) ∧
      (op.target = none → ∃ f ∈ fs, op.hit f = true) := by
  simp only [ownOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hT, hH⟩, hN⟩ := h
  refine ⟨fun u hu => ?_, fun f hf hh => ?_, fun hn => ?_⟩
  · rw [hu] at hT
    simpa using hT
  · have := List.all_eq_true.1 hH f (List.mem_filter.2 ⟨hf, hh⟩)
    simpa using this
  · rcases hN with hN | hN
    · rw [hn] at hN
      simp at hN
    · cases hl : fs.filter op.hit with
      | nil => rw [hl] at hN; simp at hN
      | cons f l =>
        have hf : f ∈ fs.filter op.hit := by rw [hl]; exact List.mem_cons.2 (Or.inl rfl)
        exact ⟨f, (List.mem_filter.1 hf).1, (List.mem_filter.1 hf).2⟩

theorem credCheck_parts {now w idle : ℕ} {d : Db} {fs : List Fct} {p : Pr} {op : COp}
    (h : credCheck now w idle d fs p op = true) :
    p.kind = .person ∧ p.tok.user = p.actor ∧ d.toks.contains p.tok = true ∧ ownOk fs p.actor op = true ∧
      fresh now w idle (d.users p.actor) p.tok = true ∧
      (factorOnSet (d.users p.actor) fs p.actor = true → p.mfa = true) ∧
      (op.isDelete = true → signIn d (op.after fs) p.actor = true) ∧ totpOk op = true := by
  simp only [credCheck, check14, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hu⟩, ht⟩, ho⟩, hf⟩, hm⟩, hd⟩, htot⟩ := h
  refine ⟨hk, hu, ht, ho, hf, fun hon => ?_, fun hdel => ?_, htot⟩
  · rcases hm with hm | hm
    · rw [hm] at hon; cases hon
    · exact hm
  · rcases hd with hd | hd
    · rw [hd] at hdel; cases hdel
    · exact hd

/-- Whatever the rows say: an accepted credential write meets the six conditions, the owner read from the rows it
writes: a person's own token, a row of the database; the user row it names and every factor row it deletes are the
actor's; a fresh login, with `mfa` when a factor is on; a delete leaves the actor a sign-in credential; no bare DELETE
of the TOTP, `remove_factor` only with its code; one notice, to the actor. -/
theorem cred_write_check (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (h : credWrite rows now w idle d fs p op = true) :
    p.kind = .person ∧ p.tok.user = p.actor ∧ d.toks.contains p.tok = true ∧
      (∀ u, op.target = some u → u = p.actor) ∧ (∀ f ∈ fs, op.hit f = true → f.user = p.actor) ∧
      fresh now w idle (d.users p.actor) p.tok = true ∧
      (factorOnSet (d.users p.actor) fs p.actor = true → p.mfa = true) ∧
      (op.isDelete = true → signIn d (op.after fs) p.actor = true) ∧ (∀ i, op ≠ .totpDelete i) ∧
      (∀ u, op ≠ .removeFactor u false) ∧ notices rows now w idle d fs p op = [p.actor] := by
  have hc : credCheck now w idle d fs p op = true := by
    simp only [credWrite, Bool.and_eq_true] at h; exact h.2
  obtain ⟨hk, hu, ht, ho, hf, hm, hd, htot⟩ := credCheck_parts hc
  obtain ⟨hT, hH, -⟩ := ownOk_parts ho
  refine ⟨hk, hu, ht, hT, hH, hf, hm, hd, fun i he => ?_, fun u he => ?_, ?_⟩
  · simp [he, totpOk] at htot
  · simp [he, totpOk] at htot
  · rw [notices, if_pos h]

/-- Attack 1: when a factor of the set is on, a session whose `amr` lacks `mfa` (one from before the factor, even
re-authenticated by password) writes no credential, whatever the rows. -/
theorem pre_mfa_refused (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (hon : factorOnSet (d.users p.actor) fs p.actor = true) (hm : p.mfa = false) :
    credWrite rows now w idle d fs p op = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := (cred_write_check rows now w idle d fs p op h).2.2.2.2.2.2.1 hon
  rw [hm] at this; cases this

/-- Attack 2: a client's token (consented, DCR, CIMD), a `Via`, a key or a handler writes no credential, whatever the
rows. -/
theorem client_refused (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (hk : p.kind ≠ .person) : credWrite rows now w idle d fs p op = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact hk (cred_write_check rows now w idle d fs p op h).1

/-- Another user's record, for every caller: a write that deletes a factor row of another user, or names another
user's row, is refused (an admin acts through `factor_reset` or `end_sessions`). -/
theorem other_record_refused (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (ho : (∃ f ∈ fs, op.hit f = true ∧ f.user ≠ p.actor) ∨ (∃ u, op.target = some u ∧ u ≠ p.actor)) :
    credWrite rows now w idle d fs p op = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, -, -, hT, hH, -⟩ := cred_write_check rows now w idle d fs p op h
  rcases ho with ⟨f, hf, hh, hne⟩ | ⟨u, hu, hne⟩
  · exact hne (hH f hf hh)
  · exact hne (hT u hu)

/-- An accepted write touches no other user's factor row (`remove_factor` removes its own user's TOTP only). -/
theorem touches_only_actor (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (h : credWrite rows now w idle d fs p op = true) : ∀ f ∈ fs, f.user ≠ p.actor → op.hit f = false ∧ f ∈ op.after fs := by
  obtain ⟨-, -, -, -, hH, -⟩ := cred_write_check rows now w idle d fs p op h
  intro f hf hne
  have hh : op.hit f = false := by
    rw [Bool.eq_false_iff]
    exact fun hh => hne (hH f hf hh)
  exact ⟨hh, List.mem_map.2 ⟨f, hf, by simp [hh]⟩⟩

/-- A delete never removes the last sign-in credential, of anyone: after an accepted write, every user who had a
password, a live passkey or a live link still has one. -/
theorem last_signin_kept (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (op : COp)
    (h : credWrite rows now w idle d fs p op = true) (b : ℕ) (hb : signIn d fs b = true) :
    signIn d (op.after fs) b = true := by
  obtain ⟨-, -, -, -, hH, -, -, hD, -⟩ := cred_write_check rows now w idle d fs p op h
  by_cases hbd : b = p.actor ∧ op.isDelete = true
  · rw [hbd.1]
    exact hD hbd.2
  · have keep : ∀ f ∈ fs, f.user = b → op.hit f = false := by
      intro f hf hu
      rw [Bool.eq_false_iff]
      intro hh
      exact hbd ⟨hu.symm.trans (hH f hf hh), hit_isDelete hh⟩
    simp only [signIn, COp.after, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb ⊢
    rcases hb with (hb | ⟨f, hf, ⟨hu, hk⟩, hl⟩) | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr ⟨f, List.mem_map.2 ⟨f, hf, by simp [keep f hf hu]⟩, ⟨hu, hk⟩, hl⟩)
    · exact Or.inr hb

/-! ## The ceremonies -/

/-- The relying party: the hash of its RP ID, its origins; the step-up window and the idle setting the check reads.
User verification is required by every ceremony: there is no setting for it. -/
structure RP where
  hash : ℕ
  origins : List ℕ
  w : ℕ := 600
  idle : ℕ := 60
  deriving DecidableEq, Repr

inductive Purpose | reg | auth
  deriving DecidableEq, Repr

/-- A challenge row: its digest's id, purpose, the principal it is bound to (the user at a registration; the login
attempt at an authentication), expiry, used, and the session that began it (a registration: the session family of
`begin_passkey`; `none` at an authentication, whose options precede any login). -/
structure Ch where
  id : ℕ
  purpose : Purpose
  bind : ℕ
  exp : ℕ
  used : Bool := false
  sess : Option ℕ
  deriving DecidableEq, Repr

/-- A credential record (L3 §4). -/
structure Cred where
  cid : ℕ
  user : ℕ
  pk : ℕ
  sc : ℕ
  be : Bool
  bs : Bool
  made : ℕ
  del : Bool := false
  /-- `uvInitialized` (L3 §4): the UV bit of the registration; z0 never raises it later. -/
  uvi : Bool
  deriving DecidableEq, Repr

/-- A ceremony response as the verifier parses it; `key` is the public key of the private key that signed it. -/
structure Resp where
  ch : ℕ
  typ : Purpose
  origin : ℕ
  hash : ℕ
  up : Bool := true
  uv : Bool := true
  be : Bool := false
  bs : Bool := false
  sc : ℕ := 0
  cid : ℕ
  key : ℕ
  handle : Option ℕ := none
  deriving DecidableEq, Repr

structure PSt where
  users : ℕ → U
  chs : List Ch
  creds : List Cred
  /-- The rest of the database the check reads: password rows, links, the session token rows (its `users` is not
  read: `users` above is). -/
  db : Db
  /-- The TOTP rows of `identity.mfa` (a row of another kind is not read). -/
  totp : List Fct

/-- The snapshot the check reads. -/
def dbOf (s : PSt) : Db := { s.db with users := s.users }

/-- A credential record as a member of the factor set: confirmed at its registration. -/
def credF (c : Cred) : Fct := ⟨c.cid, c.user, .passkey, some c.made, c.del⟩

/-- The user's factor set the check reads: the TOTP rows and the passkeys. -/
def fsOf (s : PSt) : List Fct := s.totp.filter (·.kind == .totp) ++ s.creds.map credF

/-- §6.1.3: BE = 0 with BS = 1 is not allowed. -/
def flagsOk (be bs : Bool) : Bool := be || !bs

/-- §6.1.1 and §7.2: both counts 0 (a synced passkey), or the new one greater; otherwise a clone signal. -/
def scOk (old new : ℕ) : Bool := (old == 0 && new == 0) || decide (old < new)

def chOk (s : PSt) (p : Purpose) (b : ℕ) (σ : Option ℕ) (r : Resp) (t : ℕ) : Bool :=
  s.chs.any (fun c => c.id == r.ch && c.purpose == p && c.bind == b && c.sess == σ && !c.used && decide (t < c.exp))

def clientOk (rp : RP) (p : Purpose) (r : Resp) : Bool :=
  r.typ == p && rp.origins.contains r.origin && r.hash == rp.hash && r.up && r.uv && flagsOk r.be r.bs

/-- The ceremony consumes the challenge it names, bound to its principal and session, whatever its outcome. -/
def consume (s : PSt) (b : ℕ) (σ : Option ℕ) (r : Resp) : List Ch :=
  s.chs.map (fun c => if c.id == r.ch && c.bind == b && c.sess == σ then { c with used := true } else c)

/-- `add_passkey` (§7.1) at its commit: the challenge of the presenting session, the client data, a new id, the user
can act, and the credential-write check for the new record's user, in the same transaction. -/
def regOk (rp : RP) (s : PSt) (a : ℕ) (p : Pr) (r : Resp) (t : ℕ) : Bool :=
  chOk s .reg a (some p.tok.fam) r t && clientOk rp .reg r && !(s.creds.any (·.cid == r.cid)) &&
    canAct (s.users a) && above .K (s.users a) t && credCheck t rp.w rp.idle (dbOf s) (fsOf s) p (.pkCreate a)

/-- A DELETE of passkey `k` at its commit: the check, the owner read from the row. -/
def delOk (rp : RP) (s : PSt) (p : Pr) (k t : ℕ) : Bool :=
  credCheck t rp.w rp.idle (dbOf s) (fsOf s) p (.pkDelete k)

def newCred (a : ℕ) (r : Resp) (t : ℕ) : Cred := ⟨r.cid, a, r.key, r.sc, r.be, r.bs, t, false, r.uv⟩

def find (s : PSt) (k : ℕ) : Option Cred := s.creds.find? (·.cid == k)

/-- §7.2 on the discoverable path (no user named before the ceremony): `userHandle` is present and is the record's
user. -/
def credOk (s : PSt) (c : Cred) (r : Resp) : Bool :=
  !c.del && r.handle == some c.user && r.be == c.be && r.key == c.pk && scOk c.sc r.sc &&
    canAct (s.users c.user) && above .K (s.users c.user) c.made

/-- An authentication: the credential it logs in with, if accepted. -/
def asOk (rp : RP) (s : PSt) (b : ℕ) (r : Resp) (t : ℕ) : Option Cred :=
  match find s r.cid with
  | some c => if chOk s .auth b none r t && clientOk rp .auth r && credOk s c r then some c else none
  | none => none

def bump (r : Resp) (k : ℕ) (x : Cred) : Cred := if x.cid == k then { x with sc := r.sc, bs := r.bs } else x

def delK (k : ℕ) (x : Cred) : Cred := if x.cid == k then { x with del := true } else x

/-- `credentials_changed_at` (or `factors_reset_at`) raised to at least `m`: both are in `cut K`. -/
def raiseK (u : U) (m : ℕ) : U := { u with cca := some (max (u.cca.getD 0) m) }

/-- `sessions_valid_after` raised to at least `m` (`end_sessions`): `cut S` only. -/
def raiseS (u : U) (m : ℕ) : U := { u with sva := some (max (u.sva.getD 0) m) }

inductive PEv
  | opts (c : Ch)
  /-- `add_passkey` for user `a`, presented by `p`. -/
  | reg (a : ℕ) (p : Pr) (r : Resp)
  | assert (b : ℕ) (r : Resp)
  /-- `DELETE /passkeys/{k}` presented by `p`. -/
  | delete (p : Pr) (k : ℕ)
  | cut (a m : ℕ)
  | cutS (a m : ℕ)

def pact (rp : RP) (s : PSt) (t : ℕ) : PEv → PSt
  | .opts c => if s.chs.any (·.id == c.id) then s else { s with chs := s.chs ++ [{ c with used := false }] }
  | .reg a p r =>
    if regOk rp s a p r t then { s with chs := consume s a (some p.tok.fam) r, creds := s.creds ++ [newCred a r t] }
    else { s with chs := consume s a (some p.tok.fam) r }
  | .assert b r =>
    match asOk rp s b r t with
    | some c => { s with chs := consume s b none r, creds := s.creds.map (bump r c.cid) }
    | none => { s with chs := consume s b none r }
  | .delete p k => if delOk rp s p k t then { s with creds := s.creds.map (delK k) } else s
  | .cut a m => { s with users := Function.update s.users a (raiseK (s.users a) m) }
  | .cutS a m => { s with users := Function.update s.users a (raiseS (s.users a) m) }

def prun (rp : RP) (s : PSt) (es : List (ℕ × PEv)) : PSt := es.foldl (fun s te => pact rp s te.1 te.2) s

/-- The challenge an accepted ceremony consumed. -/
def accepted (rp : RP) (s : PSt) (t : ℕ) : PEv → Option ℕ
  | .reg a p r => if regOk rp s a p r t then some r.ch else none
  | .assert b r => (asOk rp s b r t).map (fun _ => r.ch)
  | _ => none

/-- The challenges consumed by the accepted ceremonies of a run, in order. -/
def accs (rp : RP) : PSt → List (ℕ × PEv) → List ℕ
  | _, [] => []
  | s, te :: es => (accepted rp s te.1 te.2).toList ++ accs rp (pact rp s te.1 te.2) es

/-! ### Lemmas -/

theorem chOk_mem {s : PSt} {p : Purpose} {b : ℕ} {σ : Option ℕ} {r : Resp} {t : ℕ} (h : chOk s p b σ r t = true) :
    ∃ c ∈ s.chs, c.id = r.ch ∧ c.purpose = p ∧ c.bind = b ∧ c.sess = σ ∧ c.used = false ∧ t < c.exp := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨c, hc, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem regOk_parts {rp : RP} {s : PSt} {a : ℕ} {p : Pr} {r : Resp} {t : ℕ} (h : regOk rp s a p r t = true) :
    chOk s .reg a (some p.tok.fam) r t = true ∧ clientOk rp .reg r = true ∧ s.creds.any (·.cid == r.cid) = false ∧
      canAct (s.users a) = true ∧ above .K (s.users a) t = true ∧
      credCheck t rp.w rp.idle (dbOf s) (fsOf s) p (.pkCreate a) = true := by
  simp only [regOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem asOk_some {rp : RP} {s : PSt} {b : ℕ} {r : Resp} {t : ℕ} {c : Cred} (h : asOk rp s b r t = some c) :
    c ∈ s.creds ∧ c.cid = r.cid ∧ chOk s .auth b none r t = true ∧ clientOk rp .auth r = true ∧
      credOk s c r = true := by
  unfold asOk at h
  rcases hf : find s r.cid with _ | c'
  · rw [hf] at h; cases h
  · rw [hf] at h
    try simp only at h
    by_cases hok : (chOk s .auth b none r t && clientOk rp .auth r && credOk s c' r) = true
    · rw [if_pos hok] at h
      have hc' : c' = c := Option.some.inj h
      subst hc'
      simp only [Bool.and_eq_true] at hok
      have hf' : s.creds.find? (fun x => x.cid == r.cid) = some c' := hf
      have hm : c' ∈ s.creds := List.mem_of_find?_eq_some hf'
      have hp := List.find?_some hf'
      simp only [beq_iff_eq] at hp
      exact ⟨hm, hp, hok.1.1, hok.1.2, hok.2⟩
    · simp [hok] at h

theorem credOk_iff {s : PSt} {c : Cred} {r : Resp} : credOk s c r = true ↔
    c.del = false ∧ r.handle = some c.user ∧ r.be = c.be ∧ r.key = c.pk ∧ scOk c.sc r.sc = true ∧
      canAct (s.users c.user) = true ∧ above .K (s.users c.user) c.made = true := by
  simp only [credOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  tauto

theorem consume_ids (s : PSt) (b : ℕ) (σ : Option ℕ) (r : Resp) : (consume s b σ r).map Ch.id = s.chs.map Ch.id := by
  unfold consume
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem pact_chs_ids_nodup (rp : RP) {s : PSt} (h : (s.chs.map Ch.id).Nodup) (t : ℕ) :
    ∀ e, ((pact rp s t e).chs.map Ch.id).Nodup
  | .opts c => by
    simp only [pact]
    split_ifs with hc
    · exact h
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      intro he
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
      exact hc (List.any_eq_true.2 ⟨c', hc', by simp [he]⟩)
  | .reg a p r => by simp only [pact]; split_ifs <;> simpa [consume_ids] using h
  | .assert b r => by simp only [pact]; split <;> simpa [consume_ids] using h
  | .delete p k => by simp only [pact]; split_ifs <;> exact h
  | .cut a m => h
  | .cutS a m => h

/-- Every challenge of an accepted id is in the state and used. -/
abbrev CInv (s : PSt) (L : List ℕ) : Prop :=
  (s.chs.map Ch.id).Nodup ∧ L.Nodup ∧ ∀ i ∈ L, (∃ c ∈ s.chs, c.id = i) ∧ ∀ c ∈ s.chs, c.id = i → c.used = true

theorem consume_keeps {s : PSt} {b : ℕ} {σ : Option ℕ} {r : Resp} {i : ℕ}
    (h : ∀ c ∈ s.chs, c.id = i → c.used = true) : ∀ c ∈ consume s b σ r, c.id = i → c.used = true := by
  intro c hc hi
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  split_ifs at hi ⊢
  · rfl
  · exact h c0 hc0 hi

theorem consume_has {s : PSt} {b : ℕ} {σ : Option ℕ} {r : Resp} {i : ℕ} (h : ∃ c ∈ s.chs, c.id = i) :
    ∃ c ∈ consume s b σ r, c.id = i := by
  obtain ⟨c, hc, hi⟩ := h
  refine ⟨_, List.mem_map_of_mem hc, ?_⟩
  split_ifs <;> exact hi

theorem consume_marks {s : PSt} {b : ℕ} {σ : Option ℕ} {r : Resp} (hn : (s.chs.map Ch.id).Nodup) {c0 : Ch}
    (h0 : c0 ∈ s.chs) (hi : c0.id = r.ch) (hb : c0.bind = b) (hs : c0.sess = σ) :
    ∀ c ∈ consume s b σ r, c.id = r.ch → c.used = true := by
  intro c hc he
  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hc
  have hid : c1.id = r.ch := by split_ifs at he <;> exact he
  have : c1 = c0 := List.inj_on_of_nodup_map hn hc1 h0 (hid.trans hi.symm)
  subst this
  simp [hi, hb, hs]

theorem cinv_step (rp : RP) {s : PSt} {L : List ℕ} (h : CInv s L) (t : ℕ) (e : PEv) :
    CInv (pact rp s t e) (L ++ (accepted rp s t e).toList) := by
  obtain ⟨hn, hL, hi⟩ := h
  have hn' := pact_chs_ids_nodup rp hn t e
  -- the challenge of an accepted ceremony: unused, so not an accepted one
  have fresh_of : ∀ {p : Purpose} {b : ℕ} {σ : Option ℕ} {r : Resp}, chOk s p b σ r t = true → r.ch ∉ L := by
    intro p b σ r hc hm
    obtain ⟨c, hc', hid, -, -, -, hu, -⟩ := chOk_mem hc
    have := (hi _ hm).2 c hc' hid
    simp [hu] at this
  cases e with
  | opts c =>
    refine ⟨hn', by simpa [accepted] using hL, ?_⟩
    simp only [accepted, Option.toList_none, List.append_nil]
    intro i hiL
    simp only [pact]
    split_ifs with hc
    · exact hi i hiL
    · obtain ⟨⟨c0, hc0, he⟩, hall⟩ := hi i hiL
      refine ⟨⟨c0, List.mem_append_left _ hc0, he⟩, fun c' hc' hci => ?_⟩
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact hall c' hc' hci
      · rw [List.mem_singleton] at hc'
        subst hc'
        exact absurd (List.any_eq_true.2 ⟨c0, hc0, by simp [he, ← hci]⟩) hc
  | reg a p r =>
    refine ⟨hn', ?_, ?_⟩
    · simp only [accepted]
      split_ifs with hok
      · have hf := fresh_of (regOk_parts hok).1
        simpa [List.nodup_append, hL] using fun a ha (he : a = r.ch) => hf (he ▸ ha)
      · simpa using hL
    · intro i hiL
      have hchs : (pact rp s t (.reg a p r)).chs = consume s a (some p.tok.fam) r := by
        simp only [pact]; split_ifs <;> rfl
      rw [hchs]
      simp only [accepted] at hiL
      split_ifs at hiL with hok
      · rcases List.mem_append.1 hiL with hiL | hiL
        · exact ⟨consume_has (hi i hiL).1, consume_keeps (hi i hiL).2⟩
        · simp only [Option.toList_some, List.mem_singleton] at hiL
          subst hiL
          obtain ⟨c0, hc0, hid, -, hb, hs, -⟩ := chOk_mem (regOk_parts hok).1
          exact ⟨consume_has ⟨c0, hc0, hid⟩, consume_marks hn hc0 hid hb hs⟩
      · simp only [Option.toList_none, List.append_nil] at hiL
        exact ⟨consume_has (hi i hiL).1, consume_keeps (hi i hiL).2⟩
  | assert b r =>
    have hchs : (pact rp s t (.assert b r)).chs = consume s b none r := by simp only [pact]; split <;> rfl
    cases ha : asOk rp s b r t with
    | none =>
      simp only [accepted, ha, Option.map_none, Option.toList_none, List.append_nil]
      refine ⟨hn', hL, fun i hiL => ?_⟩
      rw [hchs]
      exact ⟨consume_has (hi i hiL).1, consume_keeps (hi i hiL).2⟩
    | some c =>
      obtain ⟨-, -, hch, -, -⟩ := asOk_some ha
      simp only [accepted, ha, Option.map_some, Option.toList_some]
      have hf := fresh_of hch
      refine ⟨hn', by simpa [List.nodup_append, hL] using fun a ha (he : a = r.ch) => hf (he ▸ ha),
        fun i hiL => ?_⟩
      rw [hchs]
      rcases List.mem_append.1 hiL with hiL | hiL
      · exact ⟨consume_has (hi i hiL).1, consume_keeps (hi i hiL).2⟩
      · rw [List.mem_singleton] at hiL
        subst hiL
        obtain ⟨c0, hc0, hid, -, hb, hs, -⟩ := chOk_mem hch
        exact ⟨consume_has ⟨c0, hc0, hid⟩, consume_marks hn hc0 hid hb hs⟩
  | delete p k =>
    have hchs : (pact rp s t (.delete p k)).chs = s.chs := by simp only [pact]; split_ifs <;> rfl
    simp only [accepted, Option.toList_none, List.append_nil]
    unfold CInv
    rw [hchs]
    exact ⟨hn, hL, hi⟩
  | cut a m => simpa [accepted, pact] using (⟨hn, hL, hi⟩ : CInv s L)
  | cutS a m => simpa [accepted, pact] using (⟨hn, hL, hi⟩ : CInv s L)

theorem cinv_run (rp : RP) : ∀ (es : List (ℕ × PEv)) {s : PSt} {L : List ℕ}, CInv s L → (L ++ accs rp s es).Nodup
  | [], _, _, h => by simpa [accs] using h.2.1
  | te :: es, s, L, h => by
    have := cinv_run rp es (cinv_step rp h te.1 te.2)
    simpa [accs, List.append_assoc] using this

/-! ### Credential ids, and what a run keeps of a credential -/

theorem bump_cid (r : Resp) (k : ℕ) (x : Cred) : (bump r k x).cid = x.cid := by unfold bump; split_ifs <;> rfl
theorem delK_cid (k : ℕ) (x : Cred) : (delK k x).cid = x.cid := by unfold delK; split_ifs <;> rfl
theorem bump_user (r : Resp) (k : ℕ) (x : Cred) : (bump r k x).user = x.user := by unfold bump; split_ifs <;> rfl
theorem delK_user (k : ℕ) (x : Cred) : (delK k x).user = x.user := by unfold delK; split_ifs <;> rfl

theorem cid_step (rp : RP) {s : PSt} (h : (s.creds.map Cred.cid).Nodup) (t : ℕ) :
    ∀ e, ((pact rp s t e).creds.map Cred.cid).Nodup
  | .opts c => by simp only [pact]; split_ifs <;> exact h
  | .reg a p r => by
    simp only [pact]
    split_ifs with hok
    · have hnot := (regOk_parts hok).2.2.1
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h, List.nodup_singleton _, ?_⟩
      intro x hx y hy he
      rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
      have : s.creds.any (·.cid == r.cid) = true := List.any_eq_true.2 ⟨c', hc', by simp [he, newCred]⟩
      rw [hnot] at this
      cases this
    · exact h
  | .assert b r => by
    simp only [pact]
    split
    · simpa [List.map_map, Function.comp_def, bump_cid] using h
    · exact h
  | .delete p k => by
    simp only [pact]
    split_ifs
    · simpa [List.map_map, Function.comp_def, delK_cid] using h
    · exact h
  | .cut a m => h
  | .cutS a m => h

/-- Credential ids stay pairwise distinct (§7.1 step 26, a UNIQUE index over every row). -/
theorem cid_unique (rp : RP) : ∀ (es : List (ℕ × PEv)) {s : PSt}, (s.creds.map Cred.cid).Nodup →
    ((prun rp s es).creds.map Cred.cid).Nodup
  | [], _, h => h
  | te :: es, _, h => cid_unique rp es (cid_step rp h te.1 te.2)

/-- The id `k` is registered, and every record of it meets `P`. -/
abbrev AllK (s : PSt) (k : ℕ) (P : (ℕ → U) → Cred → Prop) : Prop :=
  (∃ c ∈ s.creds, c.cid = k) ∧ ∀ c ∈ s.creds, c.cid = k → P s.users c

/-- A property of a record that an accepted assertion, a DELETE and the marks keep is kept by every event. -/
theorem allK_step (rp : RP) {P : (ℕ → U) → Cred → Prop}
    (hb : ∀ (us : ℕ → U) (c : Cred) (r : Resp), P us c → c.del = false → r.be = c.be → scOk c.sc r.sc = true →
      flagsOk r.be r.bs = true → P us { c with sc := r.sc, bs := r.bs })
    (hd : ∀ (us : ℕ → U) (c : Cred), P us c → P us { c with del := true })
    (hu : ∀ (us : ℕ → U) (a m : ℕ) (c : Cred), P us c → P (Function.update us a (raiseK (us a) m)) c)
    (hS : ∀ (us : ℕ → U) (a m : ℕ) (c : Cred), P us c → P (Function.update us a (raiseS (us a) m)) c)
    {s : PSt} {k : ℕ} (hn : (s.creds.map Cred.cid).Nodup) (h : AllK s k P) (t : ℕ) :
    ∀ e, AllK (pact rp s t e) k P
  | .opts c => by simp only [pact]; split_ifs <;> exact h
  | .reg a p r => by
    simp only [pact]
    split_ifs with hok
    · have hnot := (regOk_parts hok).2.2.1
      have hne : r.cid ≠ k := by
        rintro rfl
        obtain ⟨c, hc, he⟩ := h.1
        have : s.creds.any (·.cid == r.cid) = true := List.any_eq_true.2 ⟨c, hc, by simp [he]⟩
        rw [hnot] at this
        cases this
      refine ⟨by obtain ⟨c, hc, he⟩ := h.1; exact ⟨c, List.mem_append_left _ hc, he⟩, fun c hc hk => ?_⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact h.2 c hc hk
      · rw [List.mem_singleton] at hc
        subst hc
        exact absurd hk hne
    · exact h
  | .assert b r => by
    simp only [pact]
    split
    · rename_i c0 ha
      obtain ⟨hm0, -, -, hcl, hco⟩ := asOk_some ha
      obtain ⟨hdel, -, hbe, -, hsc, -⟩ := credOk_iff.1 hco
      have hfl : flagsOk r.be r.bs = true := by
        simp only [clientOk, Bool.and_eq_true] at hcl; exact hcl.2
      refine ⟨by obtain ⟨c, hc, he⟩ := h.1; exact ⟨_, List.mem_map_of_mem hc, by rw [bump_cid]; exact he⟩,
        fun c hc hk => ?_⟩
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hc
      rw [bump_cid] at hk
      unfold bump
      split_ifs with he
      · have : c1 = c0 := List.inj_on_of_nodup_map hn hc1 hm0 (by simpa using he)
        subst this
        exact hb _ _ _ (h.2 c1 hc1 hk) hdel hbe hsc hfl
      · exact h.2 c1 hc1 hk
    · exact h
  | .delete p k' => by
    simp only [pact]
    split_ifs
    · refine ⟨by obtain ⟨c, hc, he⟩ := h.1; exact ⟨_, List.mem_map_of_mem hc, by rw [delK_cid]; exact he⟩,
        fun c hc hk => ?_⟩
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hc
      rw [delK_cid] at hk
      unfold delK
      split_ifs
      · exact hd _ _ (h.2 c1 hc1 hk)
      · exact h.2 c1 hc1 hk
    · exact h
  | .cut a m => ⟨h.1, fun c hc hk => hu _ _ _ _ (h.2 c hc hk)⟩
  | .cutS a m => ⟨h.1, fun c hc hk => hS _ _ _ _ (h.2 c hc hk)⟩

theorem allK_run (rp : RP) {P : (ℕ → U) → Cred → Prop}
    (hb : ∀ (us : ℕ → U) (c : Cred) (r : Resp), P us c → c.del = false → r.be = c.be → scOk c.sc r.sc = true →
      flagsOk r.be r.bs = true → P us { c with sc := r.sc, bs := r.bs })
    (hd : ∀ (us : ℕ → U) (c : Cred), P us c → P us { c with del := true })
    (hu : ∀ (us : ℕ → U) (a m : ℕ) (c : Cred), P us c → P (Function.update us a (raiseK (us a) m)) c)
    (hS : ∀ (us : ℕ → U) (a m : ℕ) (c : Cred), P us c → P (Function.update us a (raiseS (us a) m)) c) {k : ℕ} :
    ∀ (es : List (ℕ × PEv)) {s : PSt}, (s.creds.map Cred.cid).Nodup → AllK s k P → AllK (prun rp s es) k P
  | [], _, _, h => h
  | te :: es, _, hn, h =>
    allK_run rp hb hd hu hS es (cid_step rp hn te.1 te.2) (allK_step rp hb hd hu hS hn h te.1 te.2)

/-- No assertion of `k` is accepted when every record of `k` fails `credOk` for it. -/
theorem refused_of_allK {rp : RP} {s : PSt} {k : ℕ} {P : (ℕ → U) → Cred → Prop} (h : AllK s k P) {r : Resp}
    (hr : r.cid = k) (hP : ∀ c, P s.users c → credOk s c r = false) (b t : ℕ) : asOk rp s b r t = none := by
  cases ha : asOk rp s b r t with
  | none => rfl
  | some c =>
    obtain ⟨hm, hc, -, -, hco⟩ := asOk_some ha
    rw [hP c (h.2 c hm (hc.trans hr))] at hco
    cases hco

/-! ### The laws (ceremonies) -/

/-- A challenge serves at most one accepted ceremony: over any run from a state with no challenge row, the challenges
consumed by accepted registrations and authentications are pairwise distinct. -/
theorem challenge_once (rp : RP) (users : ℕ → U) (creds : List Cred) (db : Db) (totp : List Fct)
    (es : List (ℕ × PEv)) : (accs rp ⟨users, [], creds, db, totp⟩ es).Nodup := by
  have := cinv_run rp es (s := ⟨users, [], creds, db, totp⟩) (L := []) ⟨by simp, by simp, by simp⟩
  simpa using this

/-- An accepted ceremony used a challenge of its purpose, bound to its principal, inside its expiry, from an origin of the
RP that is named, under its RP ID: a registration's is bound to the record's user AND to the session that presents the finish (the one
that began it); an accepted registration's record is its user's. -/
theorem challenge_bound (rp : RP) (s : PSt) (t : ℕ) :
    (∀ a p r, regOk rp s a p r t = true →
      (∃ c ∈ s.chs, c.id = r.ch ∧ c.purpose = .reg ∧ c.bind = a ∧ c.sess = some p.tok.fam ∧ c.used = false ∧
        t < c.exp) ∧
      rp.origins.contains r.origin = true ∧ r.hash = rp.hash ∧ (newCred a r t).user = a) ∧
    (∀ b r c, asOk rp s b r t = some c →
      (∃ ch ∈ s.chs, ch.id = r.ch ∧ ch.purpose = .auth ∧ ch.bind = b ∧ ch.sess = none ∧ ch.used = false ∧
        t < ch.exp) ∧
      rp.origins.contains r.origin = true ∧ r.hash = rp.hash) := by
  refine ⟨fun a p r h => ?_, fun b r c h => ?_⟩
  · have hp := regOk_parts h
    have hc := hp.2.1
    simp only [clientOk, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨chOk_mem hp.1, hc.1.1.1.1.2, hc.1.1.1.2, rfl⟩
  · obtain ⟨-, -, hch, hcl, -⟩ := asOk_some h
    simp only [clientOk, Bool.and_eq_true, beq_iff_eq] at hcl
    exact ⟨chOk_mem hch, hcl.1.1.1.1.2, hcl.1.1.1.2⟩

/-! ### The origins that are named (L3 §5.11, related origins) -/

/-- The relying party with the origins `os` named. The names are a parameter of a run: the application's word at its
start. No event writes them, so no request, setting or user does. -/
def RP.naming (rp : RP) (os : List ℕ) : RP := { rp with origins := os }

/-- The response an event presents. -/
def PEv.resp : PEv → Option Resp
  | .reg _ _ r | .assert _ r => some r
  | _ => none

/-- **origin_only.** Which origins are named changes one thing of a ceremony: whether the response's own origin is among
them. All else of §7.1 and §7.2 (the RP ID hash, the challenge and what it is bound to, the flags, the key, the
credential-write check) is judged as with that one origin named. -/
theorem origin_only (rp : RP) (os : List ℕ) (s : PSt) (t : ℕ) (r : Resp) :
    (∀ a p, regOk (rp.naming os) s a p r t = (os.contains r.origin && regOk (rp.naming [r.origin]) s a p r t)) ∧
      ∀ b, asOk (rp.naming os) s b r t = if os.contains r.origin then asOk (rp.naming [r.origin]) s b r t else none := by
  have hc : ∀ q, clientOk (rp.naming os) q r = (os.contains r.origin && clientOk (rp.naming [r.origin]) q r) := by
    intro q
    simp only [clientOk, RP.naming, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.and_true]
    cases os.contains r.origin <;> simp
  refine ⟨fun a p => ?_, fun b => ?_⟩
  · simp only [regOk, hc]
    simp only [RP.naming, dbOf, fsOf]
    cases os.contains r.origin <;> simp
  · unfold asOk
    cases find s r.cid with
    | none => simp
    | some c =>
      simp only [hc]
      cases os.contains r.origin <;> simp

/-- **named_only.** Over any run, every accepted ceremony presented a response of the run whose origin is named, with the
hash of the one RP ID. -/
theorem named_only (rp : RP) : ∀ (es : List (ℕ × PEv)) (s : PSt), ∀ i ∈ accs rp s es,
    ∃ te ∈ es, ∃ r, te.2.resp = some r ∧ r.ch = i ∧ rp.origins.contains r.origin = true ∧ r.hash = rp.hash
  | [], _, i, h => by cases h
  | te :: es, s, i, h => by
    rcases List.mem_append.1 h with h | h
    · refine ⟨te, by simp, ?_⟩
      obtain ⟨t, e⟩ := te
      cases e with
      | reg a p r =>
        simp only [accepted] at h
        split at h
        · rename_i hr
          have := (challenge_bound rp s t).1 a p r hr
          exact ⟨r, rfl, by simpa using (by simpa using h : i = r.ch).symm, this.2.1, this.2.2.1⟩
        · simp at h
      | assert b r =>
        simp only [accepted] at h
        cases hc : asOk rp s b r t with
        | none => simp [hc] at h
        | some c =>
          have := (challenge_bound rp s t).2 b r c hc
          exact ⟨r, rfl, by simpa [hc] using (by simpa [hc] using h : i = r.ch).symm, this.2.1, this.2.2⟩
      | _ => simp [accepted] at h
    · obtain ⟨te', hm, hr⟩ := named_only rp es _ i h
      exact ⟨te', List.mem_cons_of_mem _ hm, hr⟩

/-- **naming_moves_nothing_else.** Two lists of names that agree on the origins of a run's responses give the same run:
the same passkeys, the same challenges, the same accepted ceremonies. So an origin that is named, or named no more,
touches no ceremony of another origin, and no passkey is made again. -/
theorem naming_moves_nothing_else (rp : RP) (os os' : List ℕ) : ∀ (es : List (ℕ × PEv)) (s : PSt),
    (∀ te ∈ es, ∀ r, te.2.resp = some r → os.contains r.origin = os'.contains r.origin) →
      prun (rp.naming os) s es = prun (rp.naming os') s es ∧ accs (rp.naming os) s es = accs (rp.naming os') s es
  | [], _, _ => ⟨rfl, rfl⟩
  | (t, e) :: es, s, h => by
    have h1 : pact (rp.naming os) s t e = pact (rp.naming os') s t e ∧
        accepted (rp.naming os) s t e = accepted (rp.naming os') s t e := by
      cases e with
      | reg a p r =>
        have := h _ (List.mem_cons_self ..) r rfl
        simp only [pact, accepted, (origin_only rp os s t r).1, (origin_only rp os' s t r).1, this, and_self]
      | assert b r =>
        have := h _ (List.mem_cons_self ..) r rfl
        simp only [pact, accepted, (origin_only rp os s t r).2, (origin_only rp os' s t r).2, this, and_self]
      | _ => exact ⟨rfl, rfl⟩
    have ih := naming_moves_nothing_else rp os os' es (pact (rp.naming os') s t e)
      fun te hm => h te (List.mem_cons_of_mem _ hm)
    refine ⟨?_, ?_⟩
    · simp only [prun, List.foldl_cons, h1.1]; exact ih.1
    · simp only [accs, h1.1, h1.2, ih.2]

/-- What a browser asks before a page may use the RP ID (§5.1.3, §5.1.4 and §5.11.1): the page is on the RP ID's domain
or below it (`below`), or its origin is in the file that domain serves at `/.well-known/webauthn` (`none`: no file). -/
structure Web where
  below : ℕ → Bool
  file : Option (List ℕ)

def Web.lets (w : Web) (o : ℕ) : Bool := w.below o || (w.file.getD []).contains o

/-- The response was made in a browser on a page of the origin `o`: the browser wrote the origin, and let the page. -/
def Made (w : Web) (o : ℕ) (r : Resp) : Prop := r.origin = o ∧ w.lets o = true

/-- **two_lists.** A page takes part in an accepted ceremony only when the application names its origin AND the RP ID's
domain lets it. So whoever comes to hold that domain, and serves there any file and any page they like, takes nothing at
an origin that is not named; and once the domain serves no file, no page outside it has a passkey, named or not. -/
theorem two_lists (rp : RP) (w : Web) (s : PSt) (o t : ℕ) (r : Resp) (hm : Made w o r) :
    (rp.origins.contains o = false → (∀ a p, regOk rp s a p r t = false) ∧ ∀ b, asOk rp s b r t = none) ∧
      (w.file = none → w.below o = true) := by
  obtain ⟨rfl, hl⟩ := hm
  refine ⟨fun ho => ⟨fun a p => ?_, fun b => ?_⟩, fun hf => by simpa [Web.lets, hf] using hl⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [((challenge_bound rp s t).1 a p r h).2.1] at ho; cases ho
  · cases hc : asOk rp s b r t with
    | none => rfl
    | some c => rw [((challenge_bound rp s t).2 b r c hc).2.1] at ho; cases ho

/-- A credential authenticates its own user: an accepted assertion logs in the user of THE record of its id (the ids
are unique), signed by that record's key, and its `userHandle` is present and names that user. -/
theorem asserts_own_user {rp : RP} {s : PSt} (hn : (s.creds.map Cred.cid).Nodup) {b t : ℕ} {r : Resp} {c : Cred}
    (h : asOk rp s b r t = some c) :
    c ∈ s.creds ∧ c.cid = r.cid ∧ (∀ c' ∈ s.creds, c'.cid = r.cid → c' = c) ∧ r.key = c.pk ∧
      r.handle = some c.user ∧ c.del = false := by
  obtain ⟨hm, hc, -, -, hco⟩ := asOk_some h
  obtain ⟨hdel, hh, -, hk, -⟩ := credOk_iff.1 hco
  exact ⟨hm, hc, fun c' hc' he => List.inj_on_of_nodup_map hn hc' hm (he.trans hc.symm), hk, hh, hdel⟩

/-- signCount never decreases: once every record of `k` counts at least `n`, it does after any run. -/
theorem sign_count_floor (rp : RP) {k n : ℕ} (es : List (ℕ × PEv)) {s : PSt} (hn : (s.creds.map Cred.cid).Nodup)
    (h : AllK s k (fun _ c => n ≤ c.sc)) : AllK (prun rp s es) k (fun _ c => n ≤ c.sc) :=
  allK_run rp (fun _ c r hP _ _ hsc _ => by
      simp only [scOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
      change n ≤ r.sc
      omega)
    (fun _ _ hP => hP) (fun _ _ _ _ hP => hP) (fun _ _ _ _ hP => hP) es hn h

/-- A clone is detected (§6.1.1): after an accepted assertion of `k` with count `n > 0`, every later assertion of `k`
with a count at most `n` is refused, over any run. -/
theorem clone_detected (rp : RP) {s : PSt} (hn : (s.creds.map Cred.cid).Nodup) {b t : ℕ} {r : Resp} {c : Cred}
    (ha : asOk rp s b r t = some c) (hpos : 0 < r.sc) (es : List (ℕ × PEv)) (r' : Resp) (hr' : r'.cid = r.cid)
    (hle : r'.sc ≤ r.sc) (b' t' : ℕ) :
    asOk rp (prun rp (pact rp s t (.assert b r)) es) b' r' t' = none := by
  obtain ⟨hm, hc, -, -, -⟩ := asOk_some ha
  have h0 : AllK (pact rp s t (.assert b r)) r.cid (fun _ x => r.sc ≤ x.sc) := by
    simp only [pact, ha]
    refine ⟨⟨_, List.mem_map_of_mem hm, by rw [bump_cid]; exact hc⟩, fun x hx hk => ?_⟩
    obtain ⟨x1, -, rfl⟩ := List.mem_map.1 hx
    rw [bump_cid] at hk
    simp [bump, hk, hc]
  have h1 := sign_count_floor rp es (cid_step rp hn t (.assert b r)) h0
  refine refused_of_allK h1 hr' (fun x hx => ?_) b' t'
  rw [Bool.eq_false_iff]
  intro hco
  obtain ⟨-, -, -, -, hsc, -⟩ := credOk_iff.1 hco
  simp only [scOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  omega

/-- §6.1.3: a credential's BE never changes over any run. Structural: no event writes BE (`bump` writes the count and
BS only); its content is Go-musts PK-8 and PK-11 (BE never updated, a PATCH writes `name` only). -/
theorem be_immutable (rp : RP) {k : ℕ} {v : Bool} (es : List (ℕ × PEv)) {s : PSt}
    (hn : (s.creds.map Cred.cid).Nodup) (h : AllK s k (fun _ c => c.be = v)) :
    AllK (prun rp s es) k (fun _ c => c.be = v) :=
  allK_run rp (fun _ _ _ hP _ _ _ _ => hP) (fun _ _ hP => hP) (fun _ _ _ _ hP => hP) (fun _ _ _ _ hP => hP) es hn h

/-- §6.1.3: no stored record is BE = 0 with BS = 1, over any run from a state with none. -/
theorem flags_valid (rp : RP) : ∀ (es : List (ℕ × PEv)) {s : PSt}, (s.creds.map Cred.cid).Nodup →
    (∀ c ∈ s.creds, flagsOk c.be c.bs = true) → ∀ c ∈ (prun rp s es).creds, flagsOk c.be c.bs = true
  | [], _, _, h => h
  | (t, e) :: es, s, hn, h => by
    refine flags_valid rp es (cid_step rp hn t e) ?_
    cases e with
    | opts c => simp only [pact]; split_ifs <;> exact h
    | reg a p r =>
      simp only [pact]
      split_ifs with hok
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h c hc
        · rw [List.mem_singleton] at hc
          subst hc
          have hcl := (regOk_parts hok).2.1
          simp only [clientOk, Bool.and_eq_true] at hcl
          exact hcl.2
      · exact h
    | assert b r =>
      simp only [pact]
      split
      · rename_i c0 ha
        obtain ⟨hm0, -, -, hcl, hco⟩ := asOk_some ha
        obtain ⟨-, -, hbe, -⟩ := credOk_iff.1 hco
        simp only [clientOk, Bool.and_eq_true] at hcl
        intro x hx
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
        unfold bump
        split_ifs with he
        · have : x1 = c0 := List.inj_on_of_nodup_map hn hx1 hm0 (by simpa using he)
          subst this
          have hf := hcl.2
          rw [hbe] at hf
          exact hf
        · exact h x1 hx1
      · exact h
    | delete p k =>
      simp only [pact]
      split_ifs
      · intro x hx
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
        unfold delK; split_ifs
        · exact h x1 hx1
        · exact h x1 hx1
      · exact h
    | cut a m => exact h
    | cutS a m => exact h

/-- A deleted credential verifies nothing: after an accepted DELETE of a registered id, no assertion of it is accepted,
after any run. -/
theorem deleted_verifies_nothing (rp : RP) {s : PSt} (hn : (s.creds.map Cred.cid).Nodup) {p : Pr} {k : ℕ}
    (hk : ∃ c ∈ s.creds, c.cid = k) (t : ℕ) (hacc : delOk rp s p k t = true) (es : List (ℕ × PEv)) (r : Resp)
    (hr : r.cid = k) (b t' : ℕ) : asOk rp (prun rp (pact rp s t (.delete p k)) es) b r t' = none := by
  have hs : pact rp s t (.delete p k) = { s with creds := s.creds.map (delK k) } := by simp [pact, hacc]
  have h0 : AllK (pact rp s t (.delete p k)) k (fun _ c => c.del = true) := by
    rw [hs]
    obtain ⟨c, hc, he⟩ := hk
    refine ⟨⟨_, List.mem_map_of_mem hc, by rw [delK_cid]; exact he⟩, fun x hx hxk => ?_⟩
    obtain ⟨x1, -, rfl⟩ := List.mem_map.1 hx
    rw [delK_cid] at hxk
    simp [delK, hxk]
  have h1 := allK_run rp (P := fun _ c => c.del = true) (fun _ _ _ hP hd => by simp [hP] at hd)
    (fun _ _ _ => rfl) (fun _ _ _ _ hP => hP) (fun _ _ _ _ hP => hP) es (cid_step rp hn t (.delete p k)) h0
  refine refused_of_allK h1 hr (fun x hx => ?_) b t'
  simp [credOk, hx]

theorem above_raiseK {u : U} {m x : ℕ} (h : above .K (raiseK u m) x = true) : above .K u x = true := by
  rw [above_eq] at h ⊢
  simp only [raw, raiseK] at h ⊢
  cases hc : u.cca <;> cases hf : u.fra <;> simp_all [greatest, sqlAbove, max_lt_iff]

theorem above_raiseS (u : U) (m x : ℕ) : above .K (raiseS u m) x = above .K u x := rfl

theorem canAct_raiseS (u : U) (m : ℕ) : canAct (raiseS u m) = canAct u := rfl

/-- A mark ends a passkey: after a mark of its user at or above its `created_at` (a factor reset, a proof of the
address, a password change), no assertion of it is accepted, after any run. -/
theorem cut_kills_passkey (rp : RP) {s : PSt} (hn : (s.creds.map Cred.cid).Nodup) {k a m : ℕ}
    (hk : ∃ c ∈ s.creds, c.cid = k) (hall : ∀ c ∈ s.creds, c.cid = k → c.user = a ∧ c.made ≤ m) (t : ℕ)
    (es : List (ℕ × PEv)) (r : Resp) (hr : r.cid = k) (b t' : ℕ) :
    asOk rp (prun rp (pact rp s t (.cut a m)) es) b r t' = none := by
  have h0 : AllK (pact rp s t (.cut a m)) k (fun us c => above .K (us c.user) c.made = false) := by
    refine ⟨hk, fun c hc hck => ?_⟩
    obtain ⟨hu, hle⟩ := hall c hc hck
    simp only [pact, hu, Function.update_self]
    rw [above_eq]
    simp only [raw, raiseK]
    cases (s.users a).fra <;> simp [greatest, sqlAbove, max_lt_iff] <;> omega
  have h1 := allK_run rp (P := fun us c => above .K (us c.user) c.made = false) (fun _ _ _ hP _ _ _ _ => hP)
    (fun _ _ hP => hP) (fun us a' m' c hP => by
      by_cases he : c.user = a'
      · subst he
        simp only [Function.update_self]
        rw [Bool.eq_false_iff]
        intro h
        rw [above_raiseK h] at hP
        cases hP
      · simpa [Function.update_of_ne he] using hP)
    (fun us a' m' c hP => by
      by_cases he : c.user = a'
      · subst he
        simp only [Function.update_self]
        rw [above_raiseS]
        exact hP
      · simpa [Function.update_of_ne he] using hP) es (cid_step rp hn t (.cut a m)) h0
  refine refused_of_allK h1 hr (fun x hx => ?_) b t'
  simp [credOk, hx]

/-- The positive half: `end_sessions` (a raise of `cut S`) leaves every passkey as it was: an assertion is accepted
after it exactly when it was before. A passkey is not a session. -/
theorem cutS_keeps_passkey (rp : RP) (s : PSt) (t a m b t' : ℕ) (r : Resp) :
    asOk rp (pact rp s t (.cutS a m)) b r t' = asOk rp s b r t' := by
  have hc : ∀ c, credOk (pact rp s t (.cutS a m)) c r = credOk s c r := by
    intro c
    simp only [pact, credOk]
    by_cases he : c.user = a
    · subst he
      simp only [Function.update_self, canAct_raiseS, above_raiseS]
    · rw [Function.update_of_ne he]
  unfold asOk
  have hf : find (pact rp s t (.cutS a m)) r.cid = find s r.cid := rfl
  have hch : chOk (pact rp s t (.cutS a m)) .auth b none r t' = chOk s .auth b none r t' := rfl
  rw [hf, hch]
  cases find s r.cid with
  | none => rfl
  | some c => simp only [hc]

/-- No passkey secret: whoever knows a credential's id and public key (everything stored) and not its private key gets
no assertion of it accepted, and cannot register its id again. -/
theorem pk_gives_no_authority (rp : RP) (s : PSt) (r : Resp) (hk : ∀ c ∈ s.creds, c.cid = r.cid → r.key ≠ c.pk)
    (b t : ℕ) : asOk rp s b r t = none ∧ ((∃ c ∈ s.creds, c.cid = r.cid) → ∀ a p, regOk rp s a p r t = false) := by
  refine ⟨?_, fun ⟨c, hc, he⟩ a p => ?_⟩
  · cases ha : asOk rp s b r t with
    | none => rfl
    | some c =>
      obtain ⟨hm, hc, -, -, hco⟩ := asOk_some ha
      obtain ⟨-, -, -, hkey, -⟩ := credOk_iff.1 hco
      exact absurd hkey (hk c hm hc)
  · have : s.creds.any (·.cid == r.cid) = true := List.any_eq_true.2 ⟨c, hc, by simp [he]⟩
    simp [regOk, this]

/-- The passkey login's `amr` holds `mfa` (L3 §4): UV verified now, on a credential whose `uvInitialized` is true. -/
def amrMfa (r : Resp) (c : Cred) : Bool := r.uv && c.uvi

/-- UV is required by every ceremony: an accepted assertion and an accepted registration had UV, so a
registration stores `uvInitialized` true. The first conjunct unfolds `amrMfa`; its content is `uv_flag_without_init`. -/
theorem mfa_needs_uv (rp : RP) (s : PSt) (t : ℕ) :
    (∀ b r c, asOk rp s b r t = some c → (amrMfa r c = true → r.uv = true ∧ c.uvi = true) ∧ r.uv = true) ∧
    (∀ a p r, regOk rp s a p r t = true → r.uv = true ∧ (newCred a r t).uvi = true) := by
  have huv : ∀ {p : Purpose} {r : Resp}, clientOk rp p r = true → r.uv = true := by
    intro p r hcl
    simp only [clientOk, Bool.and_eq_true] at hcl
    exact hcl.1.2
  refine ⟨fun b r c h => ⟨fun hm => by simpa [amrMfa] using hm, huv (asOk_some h).2.2.2.1⟩, fun a p r h => ?_⟩
  exact ⟨huv (regOk_parts h).2.1, huv (regOk_parts h).2.1⟩

/-- Every record a run stores has `uvInitialized` true, from a state where every record has it. -/
theorem uvi_all (rp : RP) : ∀ (es : List (ℕ × PEv)) {s : PSt}, (∀ c ∈ s.creds, c.uvi = true) →
    ∀ c ∈ (prun rp s es).creds, c.uvi = true
  | [], _, h => h
  | (t, e) :: es, s, h => by
    refine uvi_all rp es ?_
    cases e with
    | opts c => simp only [pact]; split_ifs <;> exact h
    | reg a p r =>
      simp only [pact]
      split_ifs with hok
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact ((mfa_needs_uv rp s t).2 a p r hok).2
      · exact h
    | assert b r =>
      simp only [pact]
      split
      · intro x hx
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
        unfold bump
        split_ifs
        · exact h x1 hx1
        · exact h x1 hx1
      · exact h
    | delete p k =>
      simp only [pact]
      split_ifs
      · intro x hx
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
        unfold delK
        split_ifs
        · exact h x1 hx1
        · exact h x1 hx1
      · exact h
    | cut a m => exact h
    | cutS a m => exact h

/-- A passkey always counts as `hwk` and `mfa`: over any run from no credential, every accepted
assertion's login holds `mfa`. -/
theorem passkey_is_mfa (rp : RP) (s : PSt) (hs : s.creds = []) (es : List (ℕ × PEv)) (b t : ℕ) (r : Resp) (c : Cred)
    (h : asOk rp (prun rp s es) b r t = some c) : amrMfa r c = true := by
  have hm := (asOk_some h).1
  have hu := uvi_all rp es (fun c hc => by simp [hs] at hc) c hm
  have hr := ((mfa_needs_uv rp _ t).1 b r c h).2
  simp [amrMfa, hu, hr]

/-! ### The check inside the ceremony -/

/-- A registration a run committed: the state it read, its instant, the record's user, the principal, the response. -/
structure RegRec where
  s : PSt
  t : ℕ
  a : ℕ
  p : Pr
  r : Resp

def newRegs (rp : RP) (s : PSt) (t : ℕ) : PEv → List RegRec
  | .reg a p r => if regOk rp s a p r t then [⟨s, t, a, p, r⟩] else []
  | _ => []

/-- The registrations a run commits, in order. -/
def regsOf (rp : RP) : PSt → List (ℕ × PEv) → List RegRec
  | _, [] => []
  | s, (t, e) :: es => newRegs rp s t e ++ regsOf rp (pact rp s t e) es

/-- Every stored record has an accepted registration of its id and user. -/
def SInv (rp : RP) (s : PSt) (L : List RegRec) : Prop :=
  ∀ c ∈ s.creds, ∃ x ∈ L, x.r.cid = c.cid ∧ x.a = c.user ∧ regOk rp x.s x.a x.p x.r x.t = true

theorem sinv_step (rp : RP) {s : PSt} {L : List RegRec} (h : SInv rp s L) (t : ℕ) (e : PEv) :
    SInv rp (pact rp s t e) (L ++ newRegs rp s t e) := by
  have mono : ∀ c ∈ s.creds, ∃ x ∈ L ++ newRegs rp s t e, x.r.cid = c.cid ∧ x.a = c.user ∧
      regOk rp x.s x.a x.p x.r x.t = true := by
    intro c hc
    obtain ⟨x, hx, h1⟩ := h c hc
    exact ⟨x, List.mem_append_left _ hx, h1⟩
  intro x hx
  cases e with
  | opts c =>
    simp only [pact] at hx
    split_ifs at hx
    · exact mono x hx
    · exact mono x hx
  | reg a p r =>
    simp only [pact] at hx
    split_ifs at hx with hok
    · rcases List.mem_append.1 hx with hx | hx
      · exact mono x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨⟨s, t, a, p, r⟩, by simp [newRegs, hok], rfl, rfl, hok⟩
    · exact mono x hx
  | assert b r =>
    simp only [pact] at hx
    split at hx
    · obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, h1, h2, h3⟩ := mono x1 hx1
      exact ⟨y, hy, by rw [bump_cid]; exact h1, by rw [bump_user]; exact h2, h3⟩
    · exact mono x hx
  | delete p k =>
    simp only [pact] at hx
    split_ifs at hx
    · obtain ⟨x1, hx1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, h1, h2, h3⟩ := mono x1 hx1
      exact ⟨y, hy, by rw [delK_cid]; exact h1, by rw [delK_user]; exact h2, h3⟩
    · exact mono x hx
  | cut a m => exact mono x hx
  | cutS a m => exact mono x hx

theorem sinv_run (rp : RP) : ∀ (es : List (ℕ × PEv)) {s : PSt} {L : List RegRec}, SInv rp s L →
    SInv rp (prun rp s es) (L ++ regsOf rp s es)
  | [], _, _, h => by simp only [regsOf, List.append_nil]; exact h
  | (t, e) :: es, s, L, h => by
    have := sinv_run rp es (sinv_step rp h t e)
    rw [show regsOf rp s ((t, e) :: es) = newRegs rp s t e ++ regsOf rp (pact rp s t e) es from rfl,
      ← List.append_assoc]
    exact this

/-- Every stored passkey was written by its owner's own fresh session. Over any run from a state with no
credential, each record of the final state (live or deleted) has an accepted `add_passkey` of its id and user whose
principal was a person (no client token, `Via`, key or handler), the record's user, presenting their own session row,
a row of the database, fresh at the commit, holding `mfa` when a factor of the user was on in that transaction, and the
challenge was bound to that user and to that session. -/
theorem stored_by_owner (rp : RP) (s : PSt) (hs : s.creds = []) (es : List (ℕ × PEv)) :
    ∀ c ∈ (prun rp s es).creds, ∃ x ∈ regsOf rp s es, x.r.cid = c.cid ∧ x.a = c.user ∧
      x.p.kind = .person ∧ x.p.actor = c.user ∧ x.p.tok.user = c.user ∧ (dbOf x.s).toks.contains x.p.tok = true ∧
      fresh x.t rp.w rp.idle (x.s.users c.user) x.p.tok = true ∧
      (factorOnSet (x.s.users c.user) (fsOf x.s) c.user = true → x.p.mfa = true) ∧
      (∃ ch ∈ x.s.chs, ch.id = x.r.ch ∧ ch.purpose = .reg ∧ ch.bind = c.user ∧ ch.sess = some x.p.tok.fam) := by
  intro c hc
  have h0 : SInv rp s [] := fun c hc => by simp [hs] at hc
  obtain ⟨x, hx, hcid, ha, hok⟩ := sinv_run rp es h0 c hc
  rw [List.nil_append] at hx
  have hp := regOk_parts hok
  obtain ⟨hk, hu, ht, ho, hf, hm, -, -⟩ := credCheck_parts hp.2.2.2.2.2
  obtain ⟨hT, -, -⟩ := ownOk_parts ho
  have hact : x.p.actor = c.user := (hT x.a rfl).symm.trans ha
  obtain ⟨ch, hch, hid, hpu, hb, hss, -, -⟩ := chOk_mem hp.1
  refine ⟨x, hx, hcid, ha, hk, hact, hu.trans hact, ht, ?_, ?_, ⟨ch, hch, hid, hpu, hb.trans ha, hss⟩⟩
  · rw [← hact]; exact hf
  · rw [← hact]; exact hm

/-- At the commit of `add_passkey`: a client's token (consented, DCR, CIMD), a `Via`, a key or a handler registers
nothing; neither does a session whose `amr` lacks `mfa` while a factor of its user is on (the attacker's pre-MFA
session), whatever challenge it holds. -/
theorem reg_refuses_h1 (rp : RP) (s : PSt) (a : ℕ) (p : Pr) (r : Resp) (t : ℕ) :
    (p.kind ≠ .person → regOk rp s a p r t = false) ∧
    (factorOnSet (s.users p.actor) (fsOf s) p.actor = true → p.mfa = false → regOk rp s a p r t = false) := by
  have key : regOk rp s a p r t = true →
      p.kind = .person ∧ (factorOnSet (s.users p.actor) (fsOf s) p.actor = true → p.mfa = true) := fun h =>
    have hc := credCheck_parts (regOk_parts h).2.2.2.2.2
    ⟨hc.1, hc.2.2.2.2.2.1⟩
  refine ⟨fun hk => ?_, fun hon hm => ?_⟩
  · rw [Bool.eq_false_iff]
    exact fun h => hk (key h).1
  · rw [Bool.eq_false_iff]
    intro h
    have := (key h).2 hon
    rw [hm] at this
    cases this

theorem map_id_of {l : List Fct} {g : Fct → Fct} (h : ∀ f ∈ l, g f = f) : l.map g = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, h a (List.mem_cons.2 (Or.inl rfl)), ih (fun f hf => h f (List.mem_cons.2 (Or.inr hf)))]

theorem fsOf_delete (s : PSt) (k : ℕ) :
    fsOf { s with creds := s.creds.map (delK k) } = (COp.pkDelete k).after (fsOf s) := by
  simp only [fsOf, COp.after, List.map_append, List.map_map]
  congr 1
  · symm
    apply map_id_of
    intro f hf
    have : f.kind = .totp := by simpa using (List.mem_filter.1 hf).2
    simp [COp.hit, this]
  · apply List.map_congr_left
    intro c _
    by_cases hc : c.cid = k <;> simp [credF, delK, COp.hit, hc]

/-- At the commit of a DELETE: an accepted delete of passkey `k` deletes only a record of the actor, and every user
who could sign in still can (no user deletes another's only passkey). -/
theorem delete_checked (rp : RP) (s : PSt) (p : Pr) (k t : ℕ) (h : delOk rp s p k t = true) :
    (∀ c ∈ s.creds, c.cid = k → c.user = p.actor) ∧
      ∀ b, signIn (dbOf s) (fsOf s) b = true →
        signIn (dbOf (pact rp s t (.delete p k))) (fsOf (pact rp s t (.delete p k))) b = true := by
  have hs : pact rp s t (.delete p k) = { s with creds := s.creds.map (delK k) } := by simp [pact, h]
  have hw : credWrite (fun _ _ => true) t rp.w rp.idle (dbOf s) (fsOf s) p (.pkDelete k) = true := by
    simp only [credWrite, Bool.true_and]
    exact h
  refine ⟨fun c hc hk => ?_, fun b hb => ?_⟩
  · obtain ⟨-, -, -, -, hH, -⟩ := cred_write_check _ _ _ _ _ _ _ _ hw
    exact hH (credF c) (List.mem_append.2 (Or.inr (List.mem_map_of_mem hc))) (by simp [COp.hit, credF, hk])
  · rw [hs, fsOf_delete]
    exact last_signin_kept _ _ _ _ _ _ _ _ hw b hb

/-- A passkey login without UV, or on a credential registered without it, is one factor: when a factor of the set is
on, its session writes no credential, whatever the rows (`mfa_needs_uv` and `pre_mfa_refused`). -/
theorem uv_less_login_writes_nothing (rows : Pr → COp → Bool) (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr)
    (op : COp) (r : Resp) (c : Cred) (hp : p.mfa = amrMfa r c) (hu : r.uv = false ∨ c.uvi = false)
    (hon : factorOnSet (d.users p.actor) fs p.actor = true) : credWrite rows now w idle d fs p op = false := by
  refine pre_mfa_refused rows now w idle d fs p op hon ?_
  rw [hp, amrMfa]
  rcases hu with hu | hu <;> simp [hu]

/-! ### Witnesses and controls -/

/-- A session row of user 1: family 7, made at 5, live to 100, re-authenticated at 30, used at 30. -/
def tk1 : Tk := ⟨1, .browser, 1, 7, 5, false, 100, 30, 30⟩

/-- User 1's second session (family 8): the attacker's, from before the factor, re-authenticated by password. -/
def tkB : Tk := ⟨2, .browser, 1, 8, 5, false, 100, 30, 30⟩

/-- User 2's session (family 9). -/
def tk2 : Tk := ⟨3, .browser, 2, 9, 5, false, 100, 30, 30⟩

def db0 : Db := ⟨fun _ => {}, [], [], [], [], [], [], []⟩

/-- User 1 has a password; the three sessions. -/
def dbC : Db := ⟨fun _ => {}, [1], [tk1, tkB, tk2], [], [], [], [], []⟩

def pA : Pr := ⟨.person, 1, tk1, true⟩

def mk (chs : List Ch) (creds : List Cred) : PSt := ⟨fun _ => {}, chs, creds, db0, []⟩

def rp0 : RP := { hash := 9, origins := [1] }
def p0 : PSt := ⟨fun _ => {}, [], [], dbC, []⟩

/-- A registration challenge 10 for user 1 begun in session 7, its response (credential 5, key 77, counts 0, a synced
passkey) finished from session 7 by `pA` (fresh, `mfa`). -/
def regEvs : List (ℕ × PEv) :=
  [(1, .opts ⟨10, .reg, 1, 50, false, some 7⟩),
   (2, .reg 1 pA { ch := 10, typ := .reg, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true })]

/-- An authentication challenge `i` for attempt 3 and its response with count `n`. -/
def authEvs (i n : ℕ) : List (ℕ × PEv) :=
  [(3, .opts ⟨i, .auth, 3, 50, false, none⟩),
   (4, .assert 3
     { ch := i, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, sc := n,
       handle := some 1 })]

/-- Non-vacuity: the synced passkey registers and logs in with fresh challenges again and again (counts 0); a counting
authenticator logs in with 5 then 7, then 6 is refused (a clone); after its owner's DELETE nothing logs in; after
`end_sessions` it still logs in; after a factor reset (a raise of `cut K`) it does not. -/
theorem passkey_witness :
    (prun rp0 p0 regEvs).creds.length = 1 ∧
    (accs rp0 p0 (regEvs ++ authEvs 11 0 ++ authEvs 12 0)) = [10, 11, 12] ∧
    (accs rp0 p0 (regEvs ++ authEvs 11 5 ++ authEvs 12 7 ++ authEvs 13 6)) = [10, 11, 12] ∧
    (accs rp0 p0 (regEvs ++ [(5, .delete pA 5)] ++ authEvs 11 0)) = [10] ∧
    (accs rp0 p0 (regEvs ++ [(5, .cutS 1 100)] ++ authEvs 11 0)) = [10, 11] ∧
    (accs rp0 p0 (regEvs ++ [(5, .cut 1 3)] ++ authEvs 11 0)) = [10] := by
  decide

/-- User 1's passkey 5, made at origin 1 (the RP ID's own), answers attempt 3 on a page of the origin `o`. -/
def atOrigin (o : ℕ) : List (ℕ × PEv) := regEvs ++
  [(3, .opts ⟨11, .auth, 3, 50, false, none⟩),
   (4, .assert 3 { ch := 11, typ := .auth, origin := o, hash := 9, cid := 5, key := 77, be := true, bs := true,
                   handle := some 1 })]

/-- Witness: the application moved from origin 1 to origin 2 and named both. The passkey made at 1 signs in at 2, a new
one is made at 2 under the same RP ID, and what was done at 1 goes on; before 2 is named, 2 is refused. Named alone, 2 is
the only one: the old address is closed, whoever holds it. -/
theorem moved_witness :
    accs (rp0.naming [1, 2]) p0 (atOrigin 2) = [10, 11] ∧ accs (rp0.naming [1, 2]) p0 (atOrigin 1) = [10, 11] ∧
      accs (rp0.naming [1]) p0 (atOrigin 2) = [10] ∧
      (let s := prun (rp0.naming [1]) p0 regEvs
       asOk (rp0.naming [2]) { s with chs := [⟨12, .auth, 3, 50, false, none⟩] } 3
          { ch := 12, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 } 5 = none) ∧
      accs (rp0.naming [2]) p0 [(1, .opts ⟨10, .reg, 1, 50, false, some 7⟩),
        (2, .reg 1 pA { ch := 10, typ := .reg, origin := 2, hash := 9, cid := 6, key := 78 })] = [10] := by decide

/-- The price of a name. Attempt 3 is a stranger's, who asked for its options and shows them to user 1 on a page of an
origin they hold; the browser lets it (the file lists 2) and user 1 answers. Named, the origin gives the stranger's attempt
a login as user 1. Not named, nothing, whatever the file says. -/
theorem named_origin_signs_in_as_anyone :
    let w : Web := ⟨fun o => o == 1, some [2, 66]⟩
    let r (o : ℕ) : Resp :=
      { ch := 11, typ := .auth, origin := o, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    let s := prun rp0 p0 (regEvs ++ [(3, .opts ⟨11, .auth, 3, 50, false, none⟩)])
    w.lets 2 = true ∧ w.lets 66 = true ∧ (asOk (rp0.naming [1, 2]) s 3 (r 2) 4).map (·.user) = some 1 ∧
      asOk (rp0.naming [1, 2]) s 3 (r 66) 4 = none := by decide

/-- The price goes on after the name: what a login taken at a named origin did stays done. The origins 1 and 2 are named. The
login that somebody took at 2 (its session is the one of `pA`, fresh, with `mfa`: a passkey's always is) adds the passkey 6
of their own key 99, on a page at 2. Then 2 is named no more, and it takes no ceremony; the key 99 signs in as user 1 at
origin 1 for as long as nobody deletes the passkey 6. -/
theorem unnamed_origin_leaves_its_passkeys :
    let s := prun (rp0.naming [1, 2]) p0 (regEvs ++
      [(5, .opts ⟨20, .reg, 1, 50, false, some 7⟩),
       (6, .reg 1 pA { ch := 20, typ := .reg, origin := 2, hash := 9, cid := 6, key := 99 })])
    let s' : PSt := { s with chs := [⟨30, .auth, 4, 50, false, none⟩] }
    let r (o : ℕ) : Resp := { ch := 30, typ := .auth, origin := o, hash := 9, cid := 6, key := 99, handle := some 1 }
    (asOk (rp0.naming [1]) s' 4 (r 1) 10).map (·.user) = some 1 ∧ asOk (rp0.naming [1]) s' 4 (r 2) 10 = none ∧
      asOk (rp0.naming [1]) (pact (rp0.naming [1]) s' 9 (.delete pA 6)) 4 (r 1) 10 = none := by decide

/-- Control, the origin taken from a request (its `Host`, its `Origin`, the client data itself): it is judged against
itself, so ANY origin passes, and the check is gone. A page at 66, below the RP ID's domain or of whoever holds that domain now,
gets the login; the design refuses it. -/
theorem request_origin_admits_any (rp : RP) (s : PSt) (b t o : ℕ) (r : Resp) :
    asOk (rp.naming [o]) s b { r with origin := o } t = asOk (rp.naming [r.origin]) s b r t ∧
      accs (rp0.naming [66]) (prun rp0 p0 regEvs) ((atOrigin 66).drop 2) = [11] ∧ accs rp0 p0 (atOrigin 66) = [10] := by
  refine ⟨?_, by decide⟩
  simp [asOk, chOk, clientOk, credOk, RP.naming, find]

/-- Control (the check without `used`): the same synced response, submitted twice on one challenge, is accepted twice. -/
def chOkNoOnce (s : PSt) (p : Purpose) (b : ℕ) (σ : Option ℕ) (r : Resp) (t : ℕ) : Bool :=
  s.chs.any (fun c => c.id == r.ch && c.purpose == p && c.bind == b && c.sess == σ && decide (t < c.exp))

theorem replay_without_once :
    let s := prun rp0 p0 (regEvs ++ authEvs 11 0)
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    chOkNoOnce s .auth 3 none r 5 = true ∧ (find s 5).any (fun c => credOk s c r) = true ∧
      asOk rp0 s 3 r 5 = none := by
  decide

/-- Control (a check by the challenge's value alone): attempt 2 finishes with the challenge issued to attempt 3. -/
theorem unbound_challenge_crosses :
    let s := prun rp0 p0 (regEvs ++ [(3, .opts ⟨11, .auth, 3, 50, false, none⟩)])
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    s.chs.any (fun c => c.id == r.ch && c.purpose == .auth && !c.used) = true ∧ asOk rp0 s 2 r 4 = none ∧
      asOk rp0 s 3 r 4 ≠ none := by
  decide

/-- The scene of a cross-session finish: user 1 has a TOTP (a factor is on). Session 7 (`pA`: fresh, `mfa`) began registration challenge
20; session 8 of user 1 is the attacker's (fresh by password). -/
def sM1 : PSt := ⟨fun _ => {}, [⟨20, .reg, 1, 50, false, some 7⟩], [], dbC, [⟨1, 1, .totp, some 3, false⟩]⟩

def rM1 : Resp := { ch := 20, typ := .reg, origin := 1, hash := 9, cid := 6, key := 66 }

/-- The finish of a design that checks at `begin_passkey` only and binds the challenge to the user alone. -/
def regBeginOnly (rp : RP) (s : PSt) (a : ℕ) (r : Resp) (t : ℕ) : Bool :=
  s.chs.any (fun c => c.id == r.ch && c.purpose == .reg && c.bind == a && !c.used && decide (t < c.exp)) &&
    clientOk rp .reg r && !(s.creds.any (·.cid == r.cid)) && canAct (s.users a) && above .K (s.users a) t

/-- Control: the attacker's pre-MFA session 8 finishes the challenge session 7 began. The begin-only design stores
its passkey; the design refuses it at the commit. Session 8 with `mfa` meets the whole check and is still refused (the
session binding alone), and session 7 finishes. -/
theorem finish_from_other_session :
    regBeginOnly rp0 sM1 1 rM1 40 = true ∧ regOk rp0 sM1 1 ⟨.person, 1, tkB, false⟩ rM1 40 = false ∧
      credCheck 40 600 60 (dbOf sM1) (fsOf sM1) ⟨.person, 1, tkB, true⟩ (.pkCreate 1) = true ∧
      regOk rp0 sM1 1 ⟨.person, 1, tkB, true⟩ rM1 40 = false ∧ regOk rp0 sM1 1 pA rM1 40 = true := by
  decide

/-- Control (registration without the unique id): user 2, in its own fresh session, registers user 1's credential id 5
with key 66 (attestation `none` proves no possession); every other check passes; the unique id refuses it. -/
theorem dup_cid_commits :
    let s := prun rp0 p0 (regEvs ++ [(3, .opts ⟨20, .reg, 2, 50, false, some 9⟩)])
    let p2 : Pr := ⟨.person, 2, tk2, true⟩
    let r : Resp := { ch := 20, typ := .reg, origin := 1, hash := 9, cid := 5, key := 66 }
    (chOk s .reg 2 (some 9) r 4 && clientOk rp0 .reg r && canAct (s.users 2) && above .K (s.users 2) 4 &&
      credCheck 4 rp0.w rp0.idle (dbOf s) (fsOf s) p2 (.pkCreate 2)) = true ∧ regOk rp0 s 2 p2 r 4 = false := by
  decide

/-- Control (a verifier that takes the user from `userHandle`): user 2's own passkey (id 6, key 88) signs with
`userHandle` = 1; the user would be 1. The record of id 6 is user 2's, so the check refuses it. -/
theorem handle_trusted_takes_over :
    let s := mk [⟨30, .auth, 3, 50, false, none⟩] [⟨6, 2, 88, 0, false, false, 1, false, true⟩]
    let r : Resp := { ch := 30, typ := .auth, origin := 1, hash := 9, cid := 6, key := 88, handle := some 1 }
    ((find s 6).any (fun c => r.key == c.pk) && r.handle == some 1) = true ∧ asOk rp0 s 3 r 4 = none := by
  decide

/-- Control (§7.2 step 6 on the discoverable path): an assertion with no `userHandle` is refused; with its record's
user it is accepted. -/
theorem handle_missing_refused :
    let s := mk [⟨30, .auth, 3, 50, false, none⟩] [⟨6, 2, 88, 0, false, false, 1, false, true⟩]
    let r : Resp := { ch := 30, typ := .auth, origin := 1, hash := 9, cid := 6, key := 88 }
    asOk rp0 s 3 r 4 = none ∧ asOk rp0 s 3 { r with handle := some 2 } 4 ≠ none := by
  decide

/-- Controls on the counter rule: `old < new` alone refuses every synced passkey (0, 0); `old ≤ new` accepts a clone
replaying the last count; the L3 rule does neither. -/
theorem strict_refuses_synced : decide (0 < 0) = false ∧ scOk 0 0 = true := by decide

theorem ge_admits_clone : decide (7 ≤ 7) = true ∧ scOk 7 7 = false ∧ scOk 7 0 = false ∧ scOk 0 3 = true := by decide

/-- Control (no BE equality): an assertion of a backup-eligible record with BE = 0 passes every other check; the
check refuses it. -/
theorem be_unchecked :
    let s := mk [⟨30, .auth, 3, 50, false, none⟩] [⟨6, 2, 88, 0, true, true, 1, false, true⟩]
    let r : Resp :=
      { ch := 30, typ := .auth, origin := 1, hash := 9, cid := 6, key := 88, be := false, bs := false, handle := some 2 }
    (chOk s .auth 3 none r 4 && clientOk rp0 .auth r && r.key == 88 && r.handle == some 2 && scOk 0 r.sc) = true ∧
      asOk rp0 s 3 r 4 = none := by
  decide

/-- Control (the UV flag alone, L3 §4 `uvInitialized`): a record whose `uvInitialized` is false (one a UV-optional
verifier would store) is asserted with the UV bit set and accepted; the flag alone would count it as mfa, `amrMfa`
does not. The design never stores such a record: a registration without UV is refused (`uvi_all`). -/
theorem uv_flag_without_init :
    let s := mk [⟨30, .auth, 3, 50, false, none⟩] [⟨6, 2, 88, 0, false, false, 1, false, false⟩]
    let r : Resp := { ch := 30, typ := .auth, origin := 1, hash := 9, cid := 6, key := 88, handle := some 2 }
    let sR : PSt := ⟨fun _ => {}, [⟨31, .reg, 2, 50, false, some 9⟩], [], dbC, []⟩
    let rR : Resp := { ch := 31, typ := .reg, origin := 1, hash := 9, cid := 7, key := 89, uv := false }
    (asOk rp0 s 3 r 4).any (fun c => r.uv && !amrMfa r c) = true ∧
      regOk rp0 sR 2 ⟨.person, 2, tk2, true⟩ rR 4 = false ∧
      regOk rp0 sR 2 ⟨.person, 2, tk2, true⟩ { rR with uv := true } 4 = true := by
  decide

/-- The verifier that accepts UP alone (UV "discouraged" or "preferred"). -/
def clientOkUP (rp : RP) (p : Purpose) (r : Resp) : Bool :=
  r.typ == p && rp.origins.contains r.origin && r.hash == rp.hash && r.up && flagsOk r.be r.bs

/-- Control: a UP-only assertion passes a UP-only verifier and every other check; the one
verifier refuses it, and accepts the same assertion with UV. So no passkey login is one factor. -/
theorem up_only_refused :
    let s := mk [⟨30, .auth, 3, 50, false, none⟩] [⟨6, 2, 88, 0, false, false, 1, false, true⟩]
    let r : Resp := { ch := 30, typ := .auth, origin := 1, hash := 9, cid := 6, key := 88, uv := false, handle := some 2 }
    (clientOkUP rp0 .auth r && chOk s .auth 3 none r 4 && (find s 6).any (fun c => credOk s c r)) = true ∧
      asOk rp0 s 3 r 4 = none ∧ asOk rp0 s 3 { r with uv := true } 4 ≠ none := by
  decide

/-- The scene of the check: user 1 has a password and a TOTP confirmed at 20; their session `tk1`. -/
def d1 : Db := ⟨fun _ => {}, [1], [tk1], [], [], [], [], []⟩

def fsTotp : List Fct := [⟨1, 1, .totp, some 20, false⟩]

def allow : Pr → COp → Bool := fun _ _ => true

/-- Non-vacuity: the owner, with a fresh login holding `mfa`, adds a passkey and, keeping the password, deletes it; one
notice each. -/
theorem cred_write_witness :
    credWrite allow 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.pkCreate 1) = true ∧
    credWrite allow 31 600 60 d1 (fsTotp ++ [⟨2, 1, .passkey, some 25, false⟩]) ⟨.person, 1, tk1, true⟩
      (.pkDelete 2) = true ∧
    notices allow 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.pkCreate 1) = [1] := by
  decide

/-- Control (rows alone, an admin row allowing `passkeys:create` to every principal): a consented client's token adds a
passkey to user 1; the check refuses it. -/
theorem rows_only_admits_client :
    allow ⟨.client, 1, tk1, true⟩ (.pkCreate 1) = true ∧
      credWrite allow 31 600 60 d1 fsTotp ⟨.client, 1, tk1, true⟩ (.pkCreate 1) = false := by
  decide

/-- Control (condition 3 as `login_fresh` alone, `z0.StepUp`): the attacker's session from before the factor,
re-authenticated by password, is fresh and adds a passkey, by-passing the TOTP for good; with `amr ∋ mfa` it is refused. -/
theorem fresh_only_admits_pre_mfa :
    (fresh 31 600 60 (d1.users 1) tk1 && factorOnSet (d1.users 1) fsTotp 1) = true ∧
      credWrite allow 31 600 60 d1 fsTotp ⟨.person, 1, tk1, false⟩ (.pkCreate 1) = false := by
  decide

/-- Today's reading with the owner as an argument the caller picks (the URL's or the actor's), not the row's. -/
def check14Arg (now w idle : ℕ) (d : Db) (fs : List Fct) (p : Pr) (owner : ℕ) (op : COp) : Bool :=
  p.kind == .person && p.tok.user == p.actor && owner == p.actor && fresh now w idle (d.users p.actor) p.tok &&
    (!factorOnSet (d.users p.actor) fs p.actor || p.mfa) && (!op.isDelete || signIn d (op.after fs) owner)

/-- Control (condition 2's row clause): user 1 deletes user 2's only passkey by its id. With the owner
taken from the caller (1), every condition holds and user 2 can no longer sign in; read from the row, it is refused. -/
theorem cross_user_delete_refused :
    let fs := fsTotp ++ [⟨2, 2, .passkey, some 25, false⟩]
    check14Arg 31 600 60 d1 fs ⟨.person, 1, tk1, true⟩ 1 (.pkDelete 2) = true ∧ signIn d1 fs 2 = true ∧
      signIn d1 ((COp.pkDelete 2).after fs) 2 = false ∧
      credWrite allow 31 600 60 d1 fs ⟨.person, 1, tk1, true⟩ (.pkDelete 2) = false := by
  decide

/-- Control (condition 2's user-row clause): user 1 adds a passkey to user 2's record; every other clause holds. -/
theorem create_for_other_refused :
    let p : Pr := ⟨.person, 1, tk1, true⟩
    (p.kind == .person && p.tok.user == p.actor && d1.toks.contains p.tok && fresh 31 600 60 (d1.users 1) p.tok &&
      (!factorOnSet (d1.users 1) fsTotp 1 || p.mfa)) = true ∧
      credCheck 31 600 60 d1 fsTotp p (.pkCreate 2) = false := by
  decide

/-- Control (condition 1's own-token clause): user 2's session row presented with actor 1 (a token acting for
another) meets every other clause; the check refuses it. -/
theorem tok_of_other_refused :
    let p : Pr := ⟨.person, 1, tk2, true⟩
    (p.kind == .person && dbC.toks.contains p.tok && ownOk fsTotp 1 (.pkCreate 1) &&
      fresh 31 600 60 (dbC.users 1) p.tok && (!factorOnSet (dbC.users 1) fsTotp 1 || p.mfa)) = true ∧
      credCheck 31 600 60 dbC fsTotp p (.pkCreate 1) = false := by
  decide

/-- Control: `remove_factor` of user 1 leaves user 2's TOTP on; removing every TOTP (today's `after`) turns user 2's
factor off. -/
theorem remove_factor_scoped :
    let fs : List Fct := [⟨1, 1, .totp, some 20, false⟩, ⟨3, 2, .totp, some 21, false⟩]
    factorOnSet {} ((COp.removeFactor 1 true).after fs) 2 = true ∧
      factorOnSet {} ((COp.removeFactor 1 true).after fs) 1 = false ∧
      factorOnSet {} (fs.map (fun f => if f.kind == .totp then { f with del := true } else f)) 2 = false := by
  decide

/-- A passwordless user 1: one passkey, no password; their own fresh session with `mfa`. -/
def dNoPwd : Db := { d1 with pwd := [] }
def fsOne : List Fct := [⟨2, 1, .passkey, some 25, false⟩]

/-- Control (condition 4 read as `holds_credential`): after deleting the only passkey, the acting person's own live
session still holds, so the check would pass and strand the account; `signIn` refuses. -/
theorem holds_check_vacuous :
    holdsSet 31 60 dNoPwd ((COp.pkDelete 2).after fsOne) 1 = true ∧
      signIn dNoPwd ((COp.pkDelete 2).after fsOne) 1 = false ∧
      credWrite allow 31 600 60 dNoPwd fsOne ⟨.person, 1, tk1, true⟩ (.pkDelete 2) = false := by
  decide

/-- Control (condition 4 read before the delete): the only passkey counts before its own delete. -/
theorem before_state_strands :
    signIn dNoPwd fsOne 1 = true ∧ signIn dNoPwd ((COp.pkDelete 2).after fsOne) 1 = false := by
  decide

/-- Control: a bare DELETE of the TOTP meets conditions 1 to 4 (a person's own fresh `mfa` login, their row, the
password left); only condition 5 refuses it, so the code proof of `remove_factor` cannot be skipped. -/
theorem bare_delete_skips_code :
    check14 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.totpDelete 1) = true ∧
      credCheck 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.totpDelete 1) = false ∧
      credCheck 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.removeFactor 1 true) = true ∧
      credCheck 31 600 60 d1 fsTotp ⟨.person, 1, tk1, true⟩ (.removeFactor 1 false) = false := by
  decide

/-- Control (condition 1's session-row clause, L-a): a session row that is not in the database (a forged or deleted
one, otherwise fresh and the actor's own) meets every other clause; the check refuses it. -/
theorem tok_not_in_db_refused :
    let p : Pr := ⟨.person, 1, ⟨9, .browser, 1, 7, 5, false, 100, 30, 30⟩, true⟩
    (p.kind == .person && p.tok.user == p.actor && ownOk fsTotp 1 (.pkCreate 1) &&
      fresh 31 600 60 (d1.users 1) p.tok && (!factorOnSet (d1.users 1) fsTotp 1 || p.mfa)) = true ∧
      credCheck 31 600 60 d1 fsTotp p (.pkCreate 1) = false := by
  decide

/-- Control (condition 2's "a delete by id names a row", L-a): a DELETE of passkey id 99, which names no row, meets
every other clause (the actor's own fresh `mfa` session, the password left); the check refuses it. -/
theorem delete_names_no_row_refused :
    let p : Pr := ⟨.person, 1, tk1, true⟩
    let fs := fsTotp ++ [⟨2, 1, .passkey, some 25, false⟩]
    (p.kind == .person && p.tok.user == p.actor && d1.toks.contains p.tok && fresh 31 600 60 (d1.users 1) p.tok &&
      (!factorOnSet (d1.users 1) fs 1 || p.mfa) && signIn d1 ((COp.pkDelete 99).after fs) 1 &&
      (fs.filter (COp.pkDelete 99).hit).all (·.user == 1)) = true ∧
      credCheck 31 600 60 d1 fs p (.pkDelete 99) = false := by
  decide

/-! ## The options insert at READ COMMITTED

The authentication options (`POST {Prefix}/login/passkey/options`, anonymous) insert ONE challenge row by one blind
statement, `INSERT … VALUES`, that reads no table. Its one read is the UNIQUE index on `digest`, which PostgreSQL checks
against the latest committed rows at every isolation (a concurrent insert of the same digest waits for it, then fails
with 23505): the `opts` event's refusal of a present id. At READ COMMITTED the insert takes no part in SSI. The anomaly
that admits: a SERIALIZABLE transaction that read `passkey_challenge` before the insert committed, and commits after
it, has an rw-antidependency to the insert that PostgreSQL does not track, so it may decide as if the row were absent
and still commit after it. The table's readers are the ceremonies (`reg`, `assert`: the spend by digest, purpose,
binding and session), which name one challenge, and the prune (`expires_at <= now()`).
- `opts_commutes`: the insert of a challenge commutes with every event that does not name it (a ceremony naming
  another challenge, the insert of another challenge, a DELETE, a mark), up to the order of the challenge rows
  (`PEq`), and that event accepts and consumes what it does without the row. Every event reads the rows as a set
  (`pact_perm`, `prun_peq`: `chOk` is an `any`, `consume` a `map`), and two inserts of distinct digests commute up to
  that order (`opts_opts`). `opts_commutes_run`: the insert moves past any run of such events. `move_opts` (a flood):
  in any run, moving an insert later past events that do not name its challenge, other inserts included, changes no
  accepted challenge. So every interleaving of options inserts with the ceremonies is a serial run with the same
  answers, and `challenge_once`, `challenge_bound` and every other law over `prun` hold of it. Witness
  `flood_witness`. The registration's insert (SERIALIZABLE) is an `opts` too, so it commutes the same way.
- `prune_skips_fresh`: a prune at an instant before the row's `expires_at` keeps it and prunes the rest as without it.
Controls: `named_before_commit_differs` (a ceremony naming the row before the insert commits: the orders differ, so
the digest must be unknown until then), `slow_insert_pruned` (a prune at or past the row's `expires_at`), and
`dup_digest_serves_twice` (two rows of one digest with no UNIQUE index: one challenge serves two ceremonies; with it,
one). The single use and the binding are the spend's, which stays in the ceremony's SERIALIZABLE transaction, as
one `DELETE … RETURNING` of one row.

What the Go must make true:
- the options insert is ONE statement, `INSERT INTO passkey_challenge … VALUES`, run at READ COMMITTED in a transaction
  begun explicitly so, reading no table; the UNIQUE index `passkey_challenge_digest_key` stays, and a 23505 is a
  fault answered 503, never a second row; the digest is of 32 random bytes made by the request and sent only in its
  answer, after the commit;
- no SERIALIZABLE transaction reads `passkey_challenge` but by its digest (the spends); the prune reads it at READ
  COMMITTED (the next part). Fence test: the statements of the module that name the table are exactly the two
  inserts, the two spends and the prune;
- the row's `expires_at` is `now() + passkeyTTL` with `passkeyTTL > 0`, and the insert's transaction is that one
  statement, so a prune whose snapshot missed the row runs before its `expires_at`;
- the pending login a second step's challenge names is read again live by the second step's transaction
  (`secondStep`), so a challenge bound to a pending login that ended between the options' pool read and the insert
  serves nothing. Test: the options under `ReadCommitted`: two requests make two rows, the same response twice is
  refused the second time, a concurrent pair of assertions on one challenge gives one login.

What it does NOT say: the cost of the prune over a flooded table. The prune runs at READ COMMITTED (the next part),
so its predicate read takes no SIREAD lock and fails no spend beside it with 40001. -/

/-- The events that do not read the challenge `k`: a ceremony naming another challenge, the insert of another
challenge, a DELETE, a mark. -/
def missesCh (k : ℕ) : PEv → Bool
  | .reg _ _ r | .assert _ r => r.ch != k
  | .opts c => c.id != k
  | .delete _ _ | .cut _ _ | .cutS _ _ => true

/-- A challenge row added at the end. -/
def addCh (c : Ch) (s : PSt) : PSt := { s with chs := s.chs ++ [c] }

theorem chOk_addCh {s : PSt} {c : Ch} {p : Purpose} {b : ℕ} {σ : Option ℕ} {r : Resp} {t : ℕ} (h : c.id ≠ r.ch) :
    chOk (addCh c s) p b σ r t = chOk s p b σ r t := by
  simp [chOk, addCh, List.any_append, h]

theorem consume_addCh {s : PSt} {c : Ch} {b : ℕ} {σ : Option ℕ} {r : Resp} (h : c.id ≠ r.ch) :
    consume (addCh c s) b σ r = consume s b σ r ++ [c] := by
  simp [consume, addCh, h]

theorem regOk_addCh {rp : RP} {s : PSt} {c : Ch} {a : ℕ} {p : Pr} {r : Resp} {t : ℕ} (h : c.id ≠ r.ch) :
    regOk rp (addCh c s) a p r t = regOk rp s a p r t := by
  simp only [regOk, chOk_addCh h]
  rfl

theorem asOk_addCh {rp : RP} {s : PSt} {c : Ch} {b : ℕ} {r : Resp} {t : ℕ} (h : c.id ≠ r.ch) :
    asOk rp (addCh c s) b r t = asOk rp s b r t := by
  simp only [asOk, chOk_addCh h]
  rfl

/-- An event that does not name `c` writes the same with `c` added: `c` stays, untouched, at the end. -/
theorem pact_addCh (rp : RP) (s : PSt) (t : ℕ) (c : Ch) (e : PEv) (he : missesCh c.id e = true)
    (hne : ∀ c', e ≠ .opts c') :
    pact rp (addCh c s) t e = addCh c (pact rp s t e) ∧ accepted rp (addCh c s) t e = accepted rp s t e := by
  cases e with
  | opts c' => exact absurd rfl (hne c')
  | reg a p r =>
    have h : c.id ≠ r.ch := fun h' => by simp [missesCh, h'] at he
    simp only [pact, accepted, regOk_addCh h, consume_addCh h]
    split_ifs <;> simp [addCh]
  | assert b r =>
    have h : c.id ≠ r.ch := fun h' => by simp [missesCh, h'] at he
    simp only [pact, accepted, asOk_addCh h, consume_addCh h]
    split <;> simp [addCh]
  | delete p k =>
    simp only [pact, accepted]
    have : delOk rp (addCh c s) p k t = delOk rp s p k t := rfl
    rw [this]
    split_ifs <;> simp [addCh]
  | cut a m => simp [pact, accepted, addCh]
  | cutS a m => simp [pact, accepted, addCh]

theorem pact_ids (rp : RP) (s : PSt) (t : ℕ) (e : PEv) (he : ∀ c, e ≠ .opts c) :
    (pact rp s t e).chs.map Ch.id = s.chs.map Ch.id := by
  cases e with
  | opts c => exact absurd rfl (he c)
  | reg a p r => simp only [pact]; split_ifs <;> simp [consume_ids]
  | assert b r => simp only [pact]; split <;> simp [consume_ids]
  | delete p k => simp only [pact]; split_ifs <;> rfl
  | cut a m => rfl
  | cutS a m => rfl

theorem pact_opts (rp : RP) (s : PSt) (t : ℕ) (c : Ch) :
    pact rp s t (.opts c) = if s.chs.any (·.id == c.id) then s else addCh { c with used := false } s := rfl

/-- The insert and a non-insert `e` that does not name its challenge: equal states either way. -/
theorem opts_commutes_eq (rp : RP) (s : PSt) (t t' : ℕ) (c : Ch) (e : PEv) (he : missesCh c.id e = true)
    (hne : ∀ c', e ≠ .opts c') :
    pact rp (pact rp s t (.opts c)) t' e = pact rp (pact rp s t' e) t (.opts c) ∧
      accepted rp (pact rp s t (.opts c)) t' e = accepted rp s t' e := by
  have hids := pact_ids rp s t' e hne
  have hany : (pact rp s t' e).chs.any (·.id == c.id) = s.chs.any (·.id == c.id) := by
    have h1 : ∀ l : List Ch, l.any (·.id == c.id) = (l.map Ch.id).any (· == c.id) := fun l => by
      rw [List.any_map]; rfl
    rw [h1, h1, hids]
  rw [pact_opts, pact_opts, hany]
  by_cases hc : s.chs.any (·.id == c.id) = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact pact_addCh rp s t' { c with used := false } e he hne

/-! ### The order of the challenge rows: a flood of inserts -/

/-- Two states equal but for the order of their challenge rows. -/
def PEq (s s' : PSt) : Prop :=
  s.users = s'.users ∧ s.chs.Perm s'.chs ∧ s.creds = s'.creds ∧ s.db = s'.db ∧ s.totp = s'.totp

theorem PEq.refl (s : PSt) : PEq s s := ⟨rfl, List.Perm.refl _, rfl, rfl, rfl⟩

theorem PEq.trans {a b c : PSt} (h1 : PEq a b) (h2 : PEq b c) : PEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

theorem PEq.eq_with {s s' : PSt} (h : PEq s s') : s' = { s with chs := s'.chs } := by
  obtain ⟨a, -, c, d, e⟩ := h
  cases s; cases s'; simp_all

theorem any_perm {l l' : List Ch} (h : l.Perm l') (p : Ch → Bool) : l.any p = l'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, h.subset hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, h.symm.subset hx, hp⟩⟩

theorem chOk_perm {s : PSt} {l : List Ch} (h : s.chs.Perm l) {p : Purpose} {b : ℕ} {σ : Option ℕ} {r : Resp}
    {t : ℕ} : chOk { s with chs := l } p b σ r t = chOk s p b σ r t := (any_perm h _).symm

theorem consume_perm {s : PSt} {l : List Ch} (h : s.chs.Perm l) (b : ℕ) (σ : Option ℕ) (r : Resp) :
    (consume s b σ r).Perm (consume { s with chs := l } b σ r) := h.map _

theorem regOk_perm {rp : RP} {s : PSt} {l : List Ch} (h : s.chs.Perm l) {a : ℕ} {p : Pr} {r : Resp} {t : ℕ} :
    regOk rp { s with chs := l } a p r t = regOk rp s a p r t := by
  simp only [regOk, chOk_perm h]
  rfl

theorem asOk_perm {rp : RP} {s : PSt} {l : List Ch} (h : s.chs.Perm l) {b : ℕ} {r : Resp} {t : ℕ} :
    asOk rp { s with chs := l } b r t = asOk rp s b r t := by
  simp only [asOk, chOk_perm h]
  rfl

/-- Every event reads the challenge rows as a set: on two states equal but for their order it writes two such states
and accepts the same challenge. -/
theorem pact_perm (rp : RP) (s : PSt) (l : List Ch) (h : s.chs.Perm l) (t : ℕ) (e : PEv) :
    PEq (pact rp s t e) (pact rp { s with chs := l } t e) ∧
      accepted rp s t e = accepted rp { s with chs := l } t e := by
  cases e with
  | opts c =>
    refine ⟨?_, rfl⟩
    rw [pact_opts, pact_opts]
    dsimp only
    rw [← any_perm h]
    split_ifs
    · exact ⟨rfl, h, rfl, rfl, rfl⟩
    · exact ⟨rfl, h.append_right _, rfl, rfl, rfl⟩
  | reg a p r =>
    refine ⟨?_, by simp only [accepted, regOk_perm h]⟩
    simp only [pact, regOk_perm h]
    split_ifs <;> exact ⟨rfl, consume_perm h _ _ _, rfl, rfl, rfl⟩
  | assert b r =>
    refine ⟨?_, by simp only [accepted, asOk_perm h]⟩
    simp only [pact, asOk_perm h]
    split <;> exact ⟨rfl, consume_perm h _ _ _, rfl, rfl, rfl⟩
  | delete p k =>
    refine ⟨?_, rfl⟩
    simp only [pact]
    rw [show delOk rp { s with chs := l } p k t = delOk rp s p k t from rfl]
    split_ifs <;> exact ⟨rfl, h, rfl, rfl, rfl⟩
  | cut a m => exact ⟨⟨rfl, h, rfl, rfl, rfl⟩, rfl⟩
  | cutS a m => exact ⟨⟨rfl, h, rfl, rfl, rfl⟩, rfl⟩

theorem pact_peq (rp : RP) {s s' : PSt} (h : PEq s s') (t : ℕ) (e : PEv) :
    PEq (pact rp s t e) (pact rp s' t e) ∧ accepted rp s t e = accepted rp s' t e := by
  obtain ⟨l, rfl⟩ : ∃ l, s' = { s with chs := l } := ⟨_, h.eq_with⟩
  exact pact_perm rp s l h.2.1 t e

/-- **prun_peq**. A run reads the challenge rows as a set: from two states equal but for their order, it ends in two
such states and accepts the same challenges. -/
theorem prun_peq (rp : RP) : ∀ (es : List (ℕ × PEv)) {s s' : PSt}, PEq s s' →
    PEq (prun rp s es) (prun rp s' es) ∧ accs rp s es = accs rp s' es
  | [], _, _, h => ⟨h, rfl⟩
  | te :: es, s, s', h => by
    obtain ⟨h1, h2⟩ := pact_peq rp h te.1 te.2
    obtain ⟨ih1, ih2⟩ := prun_peq rp es h1
    exact ⟨ih1, by simp only [accs]; rw [h2, ih2]⟩

/-- **opts_opts**. Two inserts of distinct challenges commute, up to the order of the rows. -/
theorem opts_opts (rp : RP) (s : PSt) (t t' : ℕ) (c c' : Ch) (h : c.id ≠ c'.id) :
    PEq (pact rp (pact rp s t (.opts c)) t' (.opts c')) (pact rp (pact rp s t' (.opts c')) t (.opts c)) := by
  have hk : ∀ (x : Ch) (k : ℕ), x.id ≠ k → ∀ s : PSt, (addCh x s).chs.any (·.id == k) = s.chs.any (·.id == k) := by
    intro x k hx s; simp [addCh, List.any_append, hx]
  have h1 : ({ c with used := false } : Ch).id ≠ c'.id := h
  have h2 : ({ c' with used := false } : Ch).id ≠ c.id := Ne.symm h
  simp only [pact_opts]
  by_cases ha : s.chs.any (·.id == c.id) = true <;> by_cases hb : s.chs.any (·.id == c'.id) = true <;>
    simp only [ha, hb, hk _ _ h1, hk _ _ h2, ↓reduceIte, Bool.false_eq_true]
  · exact PEq.refl _
  · exact PEq.refl _
  · exact PEq.refl _
  · refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    simp only [addCh, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- **opts_commutes**. The insert of challenge `c` and an event `e` that does not name it (a reader of another
challenge, the insert of another challenge, a DELETE, a mark) commute, up to the order of the challenge rows, and `e`
accepts the same challenge with or without the row. The right side is the READ COMMITTED outcome of an `e` that began
before the insert committed and commits after it: `e` decided and wrote on the state without the row, and the row is
there; the left side is the serial order of the two commits. -/
theorem opts_commutes (rp : RP) (s : PSt) (t t' : ℕ) (c : Ch) (e : PEv) (he : missesCh c.id e = true) :
    PEq (pact rp (pact rp s t (.opts c)) t' e) (pact rp (pact rp s t' e) t (.opts c)) ∧
      accepted rp (pact rp s t (.opts c)) t' e = accepted rp s t' e := by
  by_cases ho : ∃ c', e = .opts c'
  · obtain ⟨c', rfl⟩ := ho
    have h : c.id ≠ c'.id := fun h' => by simp [missesCh, h'] at he
    exact ⟨opts_opts rp s t t' c c' h, rfl⟩
  · obtain ⟨h1, h2⟩ := opts_commutes_eq rp s t t' c e he (fun c' h' => ho ⟨c', h'⟩)
    exact ⟨by rw [h1]; exact PEq.refl _, h2⟩

/-- **opts_commutes_run**. The insert moves past any run of events that do not name its challenge, other inserts
included, up to the order of the rows, and the run accepts the same challenges. -/
theorem opts_commutes_run (rp : RP) (t : ℕ) (c : Ch) :
    ∀ (es : List (ℕ × PEv)) (s : PSt), (∀ te ∈ es, missesCh c.id te.2 = true) →
      PEq (prun rp (pact rp s t (.opts c)) es) (pact rp (prun rp s es) t (.opts c)) ∧
        accs rp (pact rp s t (.opts c)) es = accs rp s es
  | [], s, _ => ⟨PEq.refl _, rfl⟩
  | te :: es, s, h => by
    obtain ⟨h1, h2⟩ := opts_commutes rp s t te.1 c te.2 (h te (by simp))
    obtain ⟨ih1, ih2⟩ := opts_commutes_run rp t c es (pact rp s te.1 te.2) (fun x hx => h x (by simp [hx]))
    obtain ⟨p1, p2⟩ := prun_peq rp es h1
    refine ⟨p1.trans ih1, ?_⟩
    simp only [accs]
    rw [h2, p2, ih2]

theorem prun_append (rp : RP) (s : PSt) (a b : List (ℕ × PEv)) : prun rp s (a ++ b) = prun rp (prun rp s a) b := by
  simp [prun, List.foldl_append]

theorem accs_append (rp : RP) : ∀ (a b : List (ℕ × PEv)) (s : PSt),
    accs rp s (a ++ b) = accs rp s a ++ accs rp (prun rp s a) b
  | [], b, s => rfl
  | te :: a, b, s => by
    simp only [List.cons_append, accs, accs_append rp a b, List.append_assoc]
    rfl

/-- **move_opts** (a flood). In any run, an insert moved later past events that do not name its challenge (readers of
other challenges and other inserts, of any number) leaves the run's accepted challenges as they were and its state
equal up to the order of the rows. Moving each insert to its commit, every interleaving of options inserts with the
ceremonies is a serial run with the same answers: `challenge_once` and `challenge_bound` hold of it. -/
theorem move_opts (rp : RP) (s : PSt) (t : ℕ) (c : Ch) (es0 es1 es2 : List (ℕ × PEv))
    (h : ∀ te ∈ es1, missesCh c.id te.2 = true) :
    PEq (prun rp s (es0 ++ ((t, .opts c) :: es1) ++ es2)) (prun rp s (es0 ++ es1 ++ ((t, .opts c) :: es2))) ∧
      accs rp s (es0 ++ ((t, .opts c) :: es1) ++ es2) = accs rp s (es0 ++ es1 ++ ((t, .opts c) :: es2)) := by
  obtain ⟨m1, m2⟩ := opts_commutes_run rp t c es1 (prun rp s es0) h
  obtain ⟨q1, q2⟩ := prun_peq rp es2 m1
  have e1 : prun rp (prun rp s es0) ((t, .opts c) :: es1) = prun rp (pact rp (prun rp s es0) t (.opts c)) es1 := rfl
  refine ⟨?_, ?_⟩
  · rw [prun_append, prun_append, e1, prun_append, prun_append]
    exact q1
  · rw [accs_append, accs_append, accs_append, accs_append, prun_append, e1]
    simp only [accs, accepted, Option.toList_none, List.nil_append, List.append_assoc]
    rw [m2, q2, prun_append]

/-- A flood (non-vacuity of `move_opts`): challenges 11 and 12 inserted by two options requests, the assertion of
attempt 3 on 11. Committed in either order, before or after the assertion, the run accepts the same challenges
(registration 10, then 11); the rows differ only in order, so states are equal up to `PEq`, not as lists. -/
theorem flood_witness :
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    let o11 : ℕ × PEv := (3, .opts ⟨11, .auth, 3, 50, false, none⟩)
    let o12 : ℕ × PEv := (3, .opts ⟨12, .auth, 4, 50, false, none⟩)
    accs rp0 p0 (regEvs ++ [o11, o12, (4, .assert 3 r)]) = [10, 11] ∧
      accs rp0 p0 (regEvs ++ [o12, o11, (4, .assert 3 r)]) = [10, 11] ∧
      accs rp0 p0 (regEvs ++ [o11, (4, .assert 3 r), o12]) = [10, 11] ∧
      (prun rp0 p0 (regEvs ++ [o11, o12])).chs ≠ (prun rp0 p0 (regEvs ++ [o12, o11])).chs := by
  decide

/-- A prune at `t` (its `now()`): it deletes only rows at or past their `expires_at`; `k` names the ids of such rows it
leaves (one chunk of `LIMIT` rows deletes a subset of them; `fun _ => false`: every one). -/
def pruneCh (t : ℕ) (k : ℕ → Bool) (s : PSt) : PSt :=
  { s with chs := s.chs.filter (fun c => decide (t < c.exp) || k c.id) }

/-- **prune_skips_fresh**. A prune at an instant before the row's `expires_at` keeps it and prunes the rest as
without it. -/
theorem prune_skips_fresh (t : ℕ) (k : ℕ → Bool) (c : Ch) (s : PSt) (h : t < c.exp) :
    pruneCh t k (addCh c s) = addCh c (pruneCh t k s) := by
  simp [pruneCh, addCh, List.filter_append, h]

/-- Control (freshness): the ceremony of attempt 3 names challenge 11. Run after its insert it is accepted; run
before it, refused: the orders differ, so the digest must be unknown until the insert commits. -/
theorem named_before_commit_differs :
    let s := prun rp0 p0 regEvs
    let c : Ch := ⟨11, .auth, 3, 50, false, none⟩
    let e : PEv := .assert 3
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    accepted rp0 (pact rp0 s 3 (.opts c)) 4 e = some 11 ∧ accepted rp0 s 4 e = none := by
  decide

/-- Control (a prune at or past the row's `expires_at`, an insert slower than its life): the prune removes the row
when it runs after the insert, and leaves it when it runs before. -/
theorem slow_insert_pruned :
    let c : Ch := ⟨11, .auth, 3, 50, false, none⟩
    (pruneCh 50 (fun _ => false) (addCh c p0)).chs = [] ∧ (addCh c (pruneCh 50 (fun _ => false) p0)).chs = [c] := by
  decide

/-- Control (no UNIQUE index on `digest`): two inserts of challenge 11 with no check (`addCh`), bound to attempts 3
and 4; each attempt's assertion consumes its own row, so the one challenge serves two accepted ceremonies
(`challenge_once` fails). With the index (the `opts` event), the second insert is refused and the second assertion is
too. -/
theorem dup_digest_serves_twice :
    let s := prun rp0 p0 regEvs
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    accs rp0 (addCh ⟨11, .auth, 4, 50, false, none⟩ (addCh ⟨11, .auth, 3, 50, false, none⟩ s))
        [(4, .assert 3 r), (5, .assert 4 r)] = [11, 11] ∧
      accs rp0 s [(3, .opts ⟨11, .auth, 3, 50, false, none⟩), (3, .opts ⟨11, .auth, 4, 50, false, none⟩),
        (4, .assert 3 r), (5, .assert 4 r)] = [11] := by
  decide

/-! ## The prune at READ COMMITTED

The prune is a loop of chunks, each ONE statement, `DELETE FROM passkey_challenge WHERE ctid = ANY (ARRAY (SELECT
ctid FROM passkey_challenge WHERE expires_at <= now() LIMIT $1))`, alone in a transaction begun at READ COMMITTED
(`pruneCh t k`, `t` its `now()`, the transaction's start; `k` the expired rows the chunk leaves). A chunk reads the
rows of its statement's snapshot and their `expires_at`; it deletes some of the rows it selects, and nothing else, so
its read decides no other write. A row inserted after its snapshot is not seen (a later chunk takes it); a row a spend
deleted after the snapshot is skipped when the chunk reaches it (PostgreSQL re-reads a row changed under it and finds
it gone); no statement updates `expires_at`. At READ COMMITTED the chunk takes no part in SSI: a SERIALIZABLE
transaction that read a row the chunk deletes, and decided on it, is not tracked. The only such readers are the two
spends, and a spend deletes the row it reads, so a chunk and a spend of one row are a write-write pair that
PostgreSQL orders at every level: the first to lock the row wins. A SERIALIZABLE spend whose snapshot is older than
the chunk's commit then fails with 40001 and runs again as a new transaction; one whose snapshot is newer (its
DELETE is its first statement) finds no row and is refused.

The hypothesis of the laws below (`PruneSafe`, `AfterPrune`): a ceremony serialized after the prune that names a row
the prune deleted runs at an instant at or past the row's `expires_at`. PostgreSQL does not make it true of `now()`,
which is the transaction's start: see "What it does NOT say". The three questions:
- used twice: no. The prune only removes rows; it never inserts a row or clears `used`. The guard against a second
  insert of a digest is that the digest is new (32 random bytes): the hypothesis of the insert below, and control
  `pruned_digest_serves_twice`.
- used after its expiry: no. Every spend checks its own `expires_at > now()` (`chOk`); the prune never adds a row or
  moves `expires_at`.
- refused late: a spend whose transaction began before its row's expiry, and whose DELETE runs after a chunk at or
  past that expiry committed, is refused (`prune_ahead_loses_valid`).
Laws.
- `prune_commutes`: an event that meets `PruneSafe` (a ceremony naming a pruned row at or past its expiry, or naming
  none; an insert of a new digest that expires after the prune's instant; a DELETE, a mark) accepts the same
  challenge with or without the prune, and the prune after it leaves the state the event leaves after the prune.
  `prune_commutes_later`: every event that meets `AfterPrune` (a ceremony at an instant `t' ≥ t`; an insert of a
  digest no pruned row had, expiring after `t`) meets `PruneSafe`.
- `prune_invisible_run`: after a prune at `t`, a run whose events meet `AfterPrune` accepts the same challenges as
  without the prune, and ends in the state the run without it ends in, pruned. `challenge_once_pruned`: from a state
  with no challenge, a run with a prune between two parts accepts pairwise distinct challenges (`challenge_once`).
Witness `prune_witness`. Controls `prune_ahead_loses_valid` (a ceremony at an instant before the prune's, serialized
after it: inside the row's expiry, it is accepted without the prune and refused with it) and
`pruned_digest_serves_twice` (a digest inserted again after its row is gone serves a second ceremony).

What it does NOT say. The late refusal: a spend whose `now()` is before its row's expiry, and whose read comes after
a chunk at or past that expiry committed, is refused with no 40001. By the wall clock its read comes after the expiry,
so it is the refusal of a ceremony slower than its TTL: liveness only, and no safety law depends on it. A margin
(`expires_at <= now() - interval …`) would remove it; there is none. The model's spend marks its row `used`; the SQL
spend deletes it, so a spent digest leaves the UNIQUE index as a pruned one does, and `challenge_once` too rests in
SQL on a new digest per insert.

What the Go must make true:
- each chunk of the prune is ONE statement, the `ctid` form above, run at READ COMMITTED in a transaction begun
  explicitly so and holding no other statement; `now()` is the database's, never a time the application passes; the
  fence test matches that form among the statements that name the table;
- no statement updates `passkey_challenge.expires_at` (or any column the prune reads); the fence keeps the list of
  statements that name the table to the two inserts, the two spends and the prune;
- each spend is one `DELETE … WHERE digest = $1 … RETURNING` of the row it judges, in the ceremony's SERIALIZABLE
  transaction; a 40001 runs the whole transaction again, and an empty `RETURNING` is a refusal; no spend answers from
  a read of the table made in an earlier statement;
- every insert is of a new digest, 32 random bytes made by the request: no digest, spent or pruned, is inserted
  again; the UNIQUE index guards only rows alive at the same time;
- tests: the prune under `ReadCommitted` beside a spend of a live row and of an expired one (the live one is spent
  once, the expired one refused, the prune deletes only the expired rows); a prune and a spend of one expiring row
  forced to overlap both ways: one of them deletes it, the spend never logs in twice; a spend begun before a prune at
  or past its row's expiry, whose DELETE runs after the prune commits, is refused (no 5xx) and gives no login. -/

/-- A ceremony naming a row the prune at `t` deleted runs at or past that row's expiry; an insert is of a digest no
pruned row had, expiring after `t`. -/
def PruneSafe (t t' : ℕ) (s : PSt) : PEv → Prop
  | .opts c => t < c.exp ∧ ∀ x ∈ s.chs, x.exp ≤ t → x.id ≠ c.id
  | .reg _ _ r | .assert _ r => ∀ x ∈ s.chs, x.exp ≤ t → x.id = r.ch → x.exp ≤ t'
  | .delete _ _ | .cut _ _ | .cutS _ _ => True

theorem consume_prune (t : ℕ) (k : ℕ → Bool) (s : PSt) (b : ℕ) (σ : Option ℕ) (r : Resp) :
    consume (pruneCh t k s) b σ r = (consume s b σ r).filter (fun c => decide (t < c.exp) || k c.id) := by
  simp only [consume, pruneCh]
  generalize hf : (fun c : Ch => if c.id == r.ch && c.bind == b && c.sess == σ then { c with used := true } else c) = f
  have he : ∀ c, (f c).exp = c.exp ∧ (f c).id = c.id := fun c => by subst hf; dsimp only; split <;> exact ⟨rfl, rfl⟩
  induction s.chs with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : (decide (t < x.exp) || k x.id) = true
    · simp [List.filter_cons, hx, (he x).1, (he x).2, ih]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hx
      simp [List.filter_cons, hx, (he x).1, (he x).2, ih]

/-- A row the prune at `t` does not keep is at or past its expiry. -/
theorem kept_of_fresh {t : ℕ} {k : ℕ → Bool} {s : PSt} {x : Ch} (hx : x ∈ s.chs) (h : t < x.exp) :
    x ∈ (pruneCh t k s).chs :=
  List.mem_filter.2 ⟨hx, by simp [h]⟩

theorem chOk_prune {t t' : ℕ} {k : ℕ → Bool} {s : PSt} {p : Purpose} {b : ℕ} {σ : Option ℕ} {r : Resp}
    (h : ∀ x ∈ s.chs, x.exp ≤ t → x.id = r.ch → x.exp ≤ t') :
    chOk (pruneCh t k s) p b σ r t' = chOk s p b σ r t' := by
  simp only [chOk]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine ⟨fun ⟨x, hx, hg⟩ => ⟨x, (List.mem_filter.1 hx).1, hg⟩, fun ⟨x, hx, hg⟩ => ⟨x, ?_, hg⟩⟩
  refine kept_of_fresh hx (lt_of_not_ge fun hle => ?_)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  exact absurd (h x hx hle hg.1.1.1.1.1) (not_le.2 hg.2)

theorem regOk_prune {rp : RP} {t t' : ℕ} {k : ℕ → Bool} {s : PSt} {a : ℕ} {p : Pr} {r : Resp}
    (h : ∀ x ∈ s.chs, x.exp ≤ t → x.id = r.ch → x.exp ≤ t') :
    regOk rp (pruneCh t k s) a p r t' = regOk rp s a p r t' := by
  simp only [regOk, chOk_prune h]
  rfl

theorem asOk_prune {rp : RP} {t t' : ℕ} {k : ℕ → Bool} {s : PSt} {b : ℕ} {r : Resp}
    (h : ∀ x ∈ s.chs, x.exp ≤ t → x.id = r.ch → x.exp ≤ t') : asOk rp (pruneCh t k s) b r t' = asOk rp s b r t' := by
  simp only [asOk, chOk_prune h]
  rfl

/-- **prune_commutes**. The prune at `t` (any chunk `k`) and an event at `t'` that meets `PruneSafe`: the event
accepts the same challenge with or without the prune, and pruning after it gives the state it gives after the
prune. -/
theorem prune_commutes (rp : RP) (s : PSt) (t t' : ℕ) (k : ℕ → Bool) (e : PEv) (h : PruneSafe t t' s e) :
    pact rp (pruneCh t k s) t' e = pruneCh t k (pact rp s t' e) ∧
      accepted rp (pruneCh t k s) t' e = accepted rp s t' e := by
  cases e with
  | opts c =>
    obtain ⟨hc, hid⟩ := h
    have hany : (pruneCh t k s).chs.any (·.id == c.id) = s.chs.any (·.id == c.id) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine ⟨fun ⟨x, hx, hg⟩ => ⟨x, (List.mem_filter.1 hx).1, hg⟩, fun ⟨x, hx, hg⟩ => ⟨x, ?_, hg⟩⟩
      exact kept_of_fresh hx (lt_of_not_ge fun hle => hid x hx hle (by simpa using hg))
    refine ⟨?_, rfl⟩
    rw [pact_opts, pact_opts, hany]
    split_ifs
    · rfl
    · simp [addCh, pruneCh, List.filter_append, hc]
  | reg a p r =>
    refine ⟨?_, by simp only [accepted, regOk_prune h]⟩
    simp only [pact, regOk_prune h, consume_prune]
    split_ifs <;> simp [pruneCh, List.filter_append, newCred]
  | assert b r =>
    refine ⟨?_, by simp only [accepted, asOk_prune h]⟩
    simp only [pact, asOk_prune h, consume_prune]
    split <;> rfl
  | delete p j =>
    refine ⟨?_, rfl⟩
    simp only [pact]
    rw [show delOk rp (pruneCh t k s) p j t' = delOk rp s p j t' from rfl]
    split_ifs <;> rfl
  | cut a m => exact ⟨rfl, rfl⟩
  | cutS a m => exact ⟨rfl, rfl⟩

/-- The hypothesis, named: an event at `t'` after a prune at `t` whose expired rows have their ids in `D`. A ceremony
runs at an instant at or past the prune's (PostgreSQL does not guarantee it of `now()`: the late refusal); an
insert is of a digest no such row had, expiring after `t`; a DELETE or a mark, any instant. -/
def AfterPrune (t : ℕ) (D : List ℕ) (t' : ℕ) : PEv → Prop
  | .opts c => t < c.exp ∧ c.id ∉ D
  | .reg _ _ _ | .assert _ _ => t ≤ t'
  | .delete _ _ | .cut _ _ | .cutS _ _ => True

/-- **prune_commutes_later**. An event that meets `AfterPrune` meets `PruneSafe`, so it commutes with the prune. -/
theorem prune_commutes_later (rp : RP) (s : PSt) (t t' : ℕ) (k : ℕ → Bool) (D : List ℕ) (e : PEv)
    (hs : ∀ x ∈ s.chs, x.exp ≤ t → x.id ∈ D) (h : AfterPrune t D t' e) :
    pact rp (pruneCh t k s) t' e = pruneCh t k (pact rp s t' e) ∧
      accepted rp (pruneCh t k s) t' e = accepted rp s t' e := by
  refine prune_commutes rp s t t' k e ?_
  cases e with
  | opts c => exact ⟨h.1, fun x hx hle he => h.2 (he ▸ hs x hx hle)⟩
  | reg a p r => exact fun x _ hx _ => hx.trans h
  | assert b r => exact fun x _ hx _ => hx.trans h
  | delete p j => trivial
  | cut a m => trivial
  | cutS a m => trivial

/-- A step keeps every row at or below `t` among the ids `D`, when its insert is not at or below `t`. -/
theorem pact_old_ids (rp : RP) (s : PSt) (t t' : ℕ) (e : PEv) (D : List ℕ)
    (hs : ∀ x ∈ s.chs, x.exp ≤ t → x.id ∈ D) (hi : ∀ c, e = .opts c → t < c.exp) :
    ∀ x ∈ (pact rp s t' e).chs, x.exp ≤ t → x.id ∈ D := by
  have hcons : ∀ (b : ℕ) (σ : Option ℕ) (r : Resp), ∀ x ∈ consume s b σ r, x.exp ≤ t → x.id ∈ D := by
    intro b σ r x hx hle
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    split_ifs at hle ⊢ <;> exact hs y hy hle
  cases e with
  | opts c =>
    rw [pact_opts]
    split_ifs
    · exact hs
    · intro x hx hle
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx hle
      · rw [List.mem_singleton.1 hx] at hle; exact absurd hle (not_le.2 (hi c rfl))
  | reg a p r => simp only [pact]; split_ifs <;> exact hcons _ _ _
  | assert b r => simp only [pact]; split <;> exact hcons _ _ _
  | delete p k => simp only [pact]; split_ifs <;> exact hs
  | cut a m => exact hs
  | cutS a m => exact hs

/-- **prune_invisible_run**. After a prune at `t` (any chunk `k`; `D` holds every id of a row at or past its expiry
at `t`), a run whose events meet `AfterPrune` accepts the same challenges as without the prune and ends in the state
the run without it ends in, pruned. -/
theorem prune_invisible_run (rp : RP) (t : ℕ) (k : ℕ → Bool) (D : List ℕ) :
    ∀ (es : List (ℕ × PEv)) (s : PSt), (∀ x ∈ s.chs, x.exp ≤ t → x.id ∈ D) →
      (∀ te ∈ es, AfterPrune t D te.1 te.2) →
      prun rp (pruneCh t k s) es = pruneCh t k (prun rp s es) ∧ accs rp (pruneCh t k s) es = accs rp s es
  | [], _, _, _ => ⟨rfl, rfl⟩
  | te :: es, s, hs, h => by
    have ha := h te (by simp)
    obtain ⟨h1, h2⟩ := prune_commutes_later rp s t te.1 k D te.2 hs ha
    have hs' := pact_old_ids rp s t te.1 te.2 D hs (fun c hc => by rw [hc] at ha; exact ha.1)
    obtain ⟨ih1, ih2⟩ := prune_invisible_run rp t k D es (pact rp s te.1 te.2) hs' (fun x hx => h x (by simp [hx]))
    have e1 : prun rp (pruneCh t k s) (te :: es) = prun rp (pact rp (pruneCh t k s) te.1 te.2) es := rfl
    have e2 : prun rp s (te :: es) = prun rp (pact rp s te.1 te.2) es := rfl
    refine ⟨by rw [e1, e2, h1, ih1], ?_⟩
    simp only [accs]
    rw [h2, h1, ih2]

/-- **challenge_once_pruned**. From a state with no challenge row, a run `es1`, a prune at `t` (any chunk), then a
run `es2` whose events meet `AfterPrune` with `D` the ids of every row after `es1`: the challenges consumed by
accepted ceremonies are pairwise distinct. -/
theorem challenge_once_pruned (rp : RP) (users : ℕ → U) (creds : List Cred) (db : Db) (totp : List Fct) (t : ℕ)
    (k : ℕ → Bool) (es1 es2 : List (ℕ × PEv))
    (h : ∀ te ∈ es2, AfterPrune t ((prun rp ⟨users, [], creds, db, totp⟩ es1).chs.map Ch.id) te.1 te.2) :
    (accs rp ⟨users, [], creds, db, totp⟩ es1 ++
      accs rp (pruneCh t k (prun rp ⟨users, [], creds, db, totp⟩ es1)) es2).Nodup := by
  have hD : ∀ x ∈ (prun rp ⟨users, [], creds, db, totp⟩ es1).chs, x.exp ≤ t →
      x.id ∈ (prun rp ⟨users, [], creds, db, totp⟩ es1).chs.map Ch.id := fun x hx _ => List.mem_map_of_mem hx
  rw [(prune_invisible_run rp t k _ es2 _ hD h).2, ← accs_append]
  exact challenge_once rp users creds db totp (es1 ++ es2)

/-- Witness (non-vacuity of `prune_commutes`): rows 11 (expires 50) and 12 (expires 90) of attempt 3, and the spent
registration challenge 10 (expired at 50). A chunk at 60 that leaves 10 deletes 11 and keeps 10 and 12. An assertion
at 70 on 12 is accepted with or without the chunk; one on 11 is refused either way (expired); an insert of a new
digest 13 at 60 commutes with it. -/
theorem prune_witness :
    let s := addCh ⟨12, .auth, 3, 90, false, none⟩ (addCh ⟨11, .auth, 3, 50, false, none⟩ (prun rp0 p0 regEvs))
    let r12 : Resp :=
      { ch := 12, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    let r11 : Resp := { r12 with ch := 11 }
    let k : ℕ → Bool := fun i => i == 10
    (pruneCh 60 k s).chs.map Ch.id = [10, 12] ∧
      accepted rp0 (pruneCh 60 k s) 70 (.assert 3 r12) = some 12 ∧ accepted rp0 s 70 (.assert 3 r12) = some 12 ∧
      accepted rp0 (pruneCh 60 k s) 70 (.assert 3 r11) = none ∧ accepted rp0 s 70 (.assert 3 r11) = none ∧
      (pact rp0 (pruneCh 60 k s) 60 (.opts ⟨13, .auth, 4, 100, false, none⟩)).chs =
        (pruneCh 60 k (pact rp0 s 60 (.opts ⟨13, .auth, 4, 100, false, none⟩))).chs := by
  decide

/-- Control (a ceremony at an instant before the prune's, serialized after it; the late refusal): row 11 expires at
50; the assertion at 40 is inside its expiry and accepted without the prune; after a prune at 60 it is refused. In
SQL: a spend begun at 40 whose DELETE runs after the prune committed finds no row. -/
theorem prune_ahead_loses_valid :
    let s := addCh ⟨11, .auth, 3, 50, false, none⟩ (prun rp0 p0 regEvs)
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    accepted rp0 s 40 (.assert 3 r) = some 11 ∧ accepted rp0 (pruneCh 60 (fun _ => false) s) 40 (.assert 3 r) = none := by
  decide

/-- Control (a digest inserted again after its row is gone): challenge 11 is spent at 4, pruned at 60, inserted again
at 61 and spent again: it serves two ceremonies. In the model the spent row stays (marked `used`) until a prune, so
without the prune the second insert is refused and so is the second spend. The SQL spend deletes the row, so in SQL a
spent digest inserted again serves twice with no prune at all. The guard is a new digest per insert; the UNIQUE index
guards only rows alive at the same time. -/
theorem pruned_digest_serves_twice :
    let r : Resp :=
      { ch := 11, typ := .auth, origin := 1, hash := 9, cid := 5, key := 77, be := true, bs := true, handle := some 1 }
    let s := prun rp0 p0 (regEvs ++ [(3, .opts ⟨11, .auth, 3, 50, false, none⟩), (4, .assert 3 r)])
    accs rp0 p0 (regEvs ++ [(3, .opts ⟨11, .auth, 3, 50, false, none⟩), (4, .assert 3 r)]) = [10, 11] ∧
      accs rp0 (pruneCh 60 (fun _ => false) s) [(61, .opts ⟨11, .auth, 3, 100, false, none⟩), (62, .assert 3 r)] = [11] ∧
      accs rp0 s [(61, .opts ⟨11, .auth, 3, 100, false, none⟩), (62, .assert 3 r)] = [] := by
  decide

end Z0laws.Passkey

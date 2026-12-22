import Z0laws.OAuth

/-!
# OAuthSpec: the provider's laws from the official requirement rows

`OAuth` was written from z0's design and a reference library's failures. This module checks the
provider against the official requirement rows of OAuth, OpenID Connect, MCP and ASVS
(486 rows: every MUST, MUST NOT, REQUIRED or SHALL row, and the ASVS rows of V7.4, V10.3, V10.4, V10.6, V10.7) and
states, as laws, the rows that are properties of the state machine and that `OAuth` did not state.

Model. `OAuth`'s state `OSt` plus the provider's rows (`XSt`): per client its source, set by the ROUTE that made it
(the operator's route `static`, the clients API `api`, DCR or a metadata document `dyn`), whether it has a secret,
whether it is trusted, the resource it serves (a resource server); per grant the consented resources and the kind
it was consented at (`consent_kind`: the client's ceiling met with the session's kind); per family its birth and authentication times; per code the
authentication time read at `/authorize`; the signed ID tokens; the throttle. A BROWSER SESSION (`sess`) is a verified
access token of a login family: a connector's code-issued token never stands in for the person. The operators are a
parameter (`XEnv.ops`, row data). Events (`XEv`) are the provider's ROUTES, each a check around ONE `OAuth` event:
`/authorize` (`answer`: login page, consent page, error page, or a redirect with a code or an error; a code answer
runs `OAuth.stepAuthorize`), `/token` (client authentication, then `OAuth.stepRedeem`, then the ID token), the refresh
(client authentication before the token is read, the binding to the client, `offline_access`, the absolute lifetime
of every family, then `Tokens`' refresh), the three registration routes and the ceiling change (a `dyn` client is never
person; secret and trust only through the operator's route), the consent (with its resources), the person's
disconnect (owner only), the operator's revoke, the consent page's deny (it consumes the request) and the refetch of a
metadata document found changed (it withdraws the client's grants and tokens). `OAuth`'s own events that the routes replace (authorize, redeem,
refresh, register, ceiling, consent, unconsent) are refused raw (`only_routes_write`); the others pass. Four routes are
not `OAuth` events: `client_credentials` (one access row in a fresh family, its client and kind in `ccf`;
it moves the token store alone, by a `Tokens` move), the operator's client delete and the changed document (`delO`:
the client's families revoked by a `Tokens` move, its grants revoked; the delete also drops its provider row), and the
deny (the request id joins `OAuth`'s consumed requests); each keeps `OAuth`'s invariant (`delO_ok`, `deny_ok`,
`xstep_o`). So `OAuth`'s invariant holds of every reachable state here (`xoinv`;
`x_code_once` shows the use), and dead families stay dead (`xrun_dead`). `OAuth`'s laws "after any later events" are
restated over the routes with `xrun_keeps`: `x_grant_revoke_kills` (and `revokeOp_kills`), `x_revoke_kills`,
`x_code_reuse_revokes`, `x_revoked_refused`, `x_grant_frozen`.

Laws (S1 to S10). Every `XWeak` flag (a dropped check) has a control in the last section under which a law fails.
Laws pinned by no flag of their own: `prompt_none_alone` (no flag: its own proof and `spec_witness` pin it), S4's `sub`, `aud`, `nonce`
(pinned by `id_token_bound`'s proof and `spec_witness`), `only_routes_write` (it restates `gated`: a guard that fails
if an event leaves `gated`), `static_only_by_operator` and `created_trusted_static` (pinned by their proofs; the
operator check has the controls `non_operator_uses_operator_route` and `non_operator_trusts`).
* S1 `redirect_registered`: a redirect (code or error) goes to the request's address, registered for the client
  (equality), and only with a browser session or for a client the operator made (`static`) or trusted
  (`trusted_is_operator`: created trusted by the operator's route, or marked later by an operator; the Go's
  `promptError`). Controls `error_redirected_before_login`,
  `connector_as_session`; witnesses `trusted_witness`, `static_witness`. `request_error_redirect`:
  a request error (`prompt=none` with another value, a resource not accepted, any error of `requestError`: `reqErr`)
  is redirected only with a session AND for a static or trusted client; control `request_error_or_breaks` (the "or" of
  `promptError`). `request_error_after_login` (a static or trusted client's request error, not
  `prompt=none`, is the login page with nobody signed in and the error at the address after the login),
  `request_error_page_unless_operator` (any other client: the page, signed in or not), `request_error_no_code`; witness
  `request_error_login_witness` (controls `reqErrOr`, the redirect before login, and `reqErrPage`, today's page that
  never ends), control `request_error_login_under_none_breaks` (the login page under `prompt=none`).
* S2 `prompt_none_no_ui`, `prompt_none_alone`. Control `prompt_none_shows_login`.
* S3 `code_fresh_auth` (`max_age`, `prompt=login`; a login family), `hint_same_user` (`id_token_hint`),
  `consent_per_resource` (the row FOR each requested resource holds every requested scope; and `prompt=consent`),
  `xconsent_spec` (one row per consented resource, its record the scopes stored for that resource and the asked
  ones, committed only if the table allowed it), `every_grant_asked` (every grant row was allowed by the table in force
  at its own write instant; controls `ask_before_begin_breaks`, `ask_new_part_only_breaks`), control
  `consent_scope_from_other_resource` (the old two sets answered a code the old law could not see),
  `xauthorize_spec` (the authentication time recorded with the code), `code_within_consent_kind` (S3b: a grant
  consented at a lower kind than the client's ceiling met with the session's does not cover the request: a raised
  ceiling asks again; control `raised_ceiling_covered`). Controls `max_age_ignored`,
  `forged_hint_accepted`, `other_users_hint_accepted`, `consent_covers_other_resource`, `connector_as_session`.
* S4 `id_token_bound`: `sub`, `aud`, `nonce`, `auth_time`, `at_hash` of the access token issued with it. Control
  `at_hash_of_refresh_token` (`at_hash` and `auth_time`).
* S5 `redeem_auth_fail_throttles_only`, `refresh_auth_fail_throttles_only` (before the token is read),
  `redeem_authenticated`. Control `client_auth_unchecked`.
* S6b `refresh_grace_authenticated`: the reuse grace (`Tokens.refreshConf`) only for a refresh presented by
  an authenticated confidential client bound to the family (its secret presented); a public client and a login family
  get no grace; `grace_by_presenter_cases` (with the converse: client 12 presenting another family's token is
  refused). S3b `pkce_off_conf_only`: a code with no challenge only for a static confidential client;
  `pkce_off_conf_cases`; control `pkce_off_public_client`.
* S6 `refresh_bound`: client binding, `offline_access`, absolute lifetime of every family. Controls
  `refresh_by_other_client`, `refresh_without_offline`, `refresh_past_absolute` (a connector's and a login family).
* S7 (trust and the ceiling are the rows', on any source) `dyn_register_untrusted` (a
  registration writes ONE `dyn` row, untrusted, public, no resource, no actor, no trust mark, and no person ceiling),
  `person_ceiling_by_rows` (the person ceiling of any client, `dyn` included, was admitted by the policy row for its
  writer; the token endpoint then follows `OAuth.person_code_origin`). Control `dyn_client_person` (its last two
  conjuncts witness the rows' raise of a `dyn` client and Bob's refused one).
* S8 `disconnect_owner_only`, `revokeOp_operator_only`, `only_owner_or_operator_revokes`,
  `disconnect_ends_introspection`. Controls `stranger_disconnects`, `non_operator_uses_operator_route`. S8b
  `deleteClient_operator_only`, `client_delete_revokes_grants`, `client_delete_no_code` (the delete withdraws the client's grants for good: a
  restored client finds no consent); S8c `doc_change_revokes_grants`, `doc_change_no_code` (CIMD 27, 6.1; the state
  after `ClientMark`'s pass, which covers every state during it). Controls
  `delete_keeps_grant`, `doc_change_keeps_grant` (`deleteKeepsGrants`).
* S11 `deny_consumes` (S1b's deny): the request is consumed and never answered with a code. Control
  `deny_not_consumed` (`denyKeeps`).
* S9 `only_routes_write`, `registerOp_operator_only`, `static_only_by_operator`, `created_trusted_static`,
  `setTrust_operator_only` and `trusted_is_operator` (a trust mark on a client of any source, `dyn` included,
  is written only by an operator's session, `XEnv.ops`, the rows' parameter), `resource_static`. Controls
  `non_operator_uses_operator_route`, `non_operator_trusts` (with the witness that an operator's mark on ChatGPT, a
  `dyn` client, gives it S1's early redirect); witness `trusted_witness`.
* S1L (OpenID RP-Initiated Logout 2 to 4, RFC 9700 4.11.2) `logout_redirect_registered`: a logout follows
  `post_logout_redirect_uri` only with a hint the provider signed, to an address its client registered, and only for a
  client the operator made or trusts or for the browser session of the hint's own user; `logout_redirect_registered_run`
  reads it on every reachable state (`static`, or `trusted_is_operator`'s operator mark). Control
  `logout_any_hint_holder` (the rule "any hint holder" is an open redirector for a `dyn` client).
* S10 `introspect_needs_resource`, `introspect_active` (introspection: the caller is a confidential client
  authenticated with its secret, the token verifies at its row's resource), `code_resources` (`/authorize` accepts a
  resource of the server's own or of a resource server's row). Controls `introspect_unauthenticated`,
  `code_for_unregistered_resource`; witness `introspect_witness`. The audience set grows from `own` to `own` plus the
  registered resources; `OAuth.consent_bounded` (a code-issued row's audiences are the code's resources, so `own` or
  registered by `code_resources`) and `refresh_bound` (a refresh copies the audiences, `Tokens.rotate`) are generic in
  the set and hold unchanged; `XE0` instantiates them with a resource server's audience.
* CC (RFC 6749 4.4, OAuth 2.1 4.2): `cc_authenticated`, `cc_not_person`, `cc_bounded`, `cc_no_refresh`,
  `cc_actor_static`, `client_delete_revokes`, `secret_rotate_window`, and `cc_not_session` (a CC token is never a
  browser session). A client row's `actor` is set only by the operator's route, only on a confidential row whose
  ceiling is not person; the ceiling change refuses person for it (`pinned`, the Go's `checkMachine`). Controls
  `cc_actor_person_or_public` (`actorLoose`), `old_secret_without_end` (`noEnd`); witnesses `cc_witness`,
  `cc_key_witness` (`ccMint`, law `cc_key_hung`). `client_delete_final`: a deleted client never authenticates again
  (false for an id that had no row: then a later registration of it authenticates).
  Model records: the delete drops the provider row but keeps `OAuth`'s client row (the Go deletes it), so `/authorize`
  still answers for a deleted client (no token follows: every issuing route needs `authOk`) and `pinned` turns false
  for it; `OAuth.rowKind` reads a CC row as person (no `issued` entry; the kind is `ccf.kind`; no route reads
  `rowKind` for a CC token, `sess` refuses it); a raw `.o (.base (.change tok))` with a CC token passes (the Go's
  password change takes a browser session: world list).
Witnesses: `spec_witness`, `trusted_witness`, `introspect_witness`, `cc_witness`, the real halves of the controls.

Coverage (row id: the law that states it). `NSP` = not a property of this state machine (a format, a wire encoding,
TLS, a header, metadata, cryptography, a page's content): left to the Go tests named in the matrix. `N/A` = the
matrix marks the row `no` or `later`. `MISSING` = a state property with no law here, with its reason below. Counts:
99 rows cite a law of this module, 60 an `OAuth` or `Tokens` law only, 242 NSP, 69 N/A, 4 umbrella, 12 MISSING.
* OAuthSpec.redeem_authenticated: RFC6749-2.2-1, RFC6749-2.3.2-1, RFC6749-3.2.1-1, RFC6749-4.1.3-1, RFC8252-8.4-1,
  v2.1-2-1, OIDC-Core-3.1.3.1-1
* OAuthSpec.redeem_authenticated; OAuthSpec.dyn_register_untrusted, person_ceiling_by_rows;
  OAuthSpec.created_trusted_static, trusted_is_operator, registerOp_operator_only: RFC6749-2.3-1
* OAuthSpec.redeem_auth_fail_throttles_only, refresh_auth_fail_throttles_only (the limit: a Go setting) PARTIAL: the
  counter row is written, the limit is not stated: RFC6749-2.3.1-4
* OAuth.authorize_bounded (the session user); OAuthSpec.code_fresh_auth: RFC6749-3.1-1
* OAuthSpec.redirect_registered: RFC6749-3.1.2.2-1, RFC6749-3.1.2.3-1, RFC6749-3.1.2.4-1, RFC6749-4.1.2.1-1,
  RFC8252-8.4-2, RFC9700-2.1-1, RFC9700-2.1-2, RFC9700-4.11.2-1, v2.1-2.3.1-1, v2.1-4.1.1-2, v2.1-4.1.2.1-1,
  v2.1-7.13.2-1, OIDC-Core-3.1.2.1-3, OIDC-Core-3.1.2.6-1, OIDC-Reg-2-1, MCP-auth-reg-8, MCP-auth-sec-13,
  MCP-auth-sec-15, CIMD-13, CIMD-28, ASVS-V10.4.1
* OAuthSpec.refresh_bound: RFC6749-6-2, RFC6749-10.4-1, v2.1-4.3-1, v2.1-4.3.1-1, OIDC-Core-12.1-1
* OAuthSpec.created_trusted_static, registerOp_operator_only: RFC6749-10.1-1, RFC7591-3.2.1-2, RFC8252-8.5-1, v2.1-2.4-1,
  v2.1-8.1-1, v2.1-8.1.1-1, CIMD-10
* OAuthSpec.redeem_authenticated; OAuthSpec.redirect_registered: RFC6749-10.2-1
* OAuthSpec.refresh_bound; OAuth.o_reuse_revokes, o_rotate_once: RFC6749-10.4-2
* OAuth.code_bound, wrong_client_changes_nothing; OAuthSpec.redeem_authenticated: RFC6749-10.5-2
* OAuth.code_bound; OAuthSpec.redirect_registered: RFC6749-10.6-1
* OAuthSpec.consent_per_resource (CSRF: Go): RFC6749-10.12-1
* OAuthSpec.redirect_registered (the URI forms: Go): RFC7591-5-2
* OAuthSpec.dyn_register_untrusted, person_ceiling_by_rows; OAuthSpec.created_trusted_static, trusted_is_operator,
  registerOp_operator_only: RFC7591-5-3, RFC7591-5-5, ASVS-V10.4.7
* OAuthSpec.disconnect_ends_introspection, introspect_active; Tokens.verify (expired, unknown, audience): RFC7662-2.2-2,
  RFC7662-4-1
* OAuthSpec.refresh_bound (offline_access; the rule: Go): RFC9700-4.14.2-1
* OAuthSpec.dyn_register_untrusted, person_ceiling_by_rows: v2.1-2.4-3
* OAuth.authorize_bounded; OAuthSpec.redirect_registered: v2.1-3.1-1
* OAuthSpec.refresh_bound (absolute end): v2.1-9.3.2-1, v2.1-9.3.2-2, ASVS-V10.4.8
* OAuthSpec.id_token_bound: OIDC-Core-2-3, OIDC-Core-3.1.3.3-2, OIDC-Core-3.1.3.6-1
* OAuthSpec.id_token_bound; OAuthSpec.xauthorize_spec: OIDC-Core-2-5
* OAuthSpec.id_token_bound; OAuth.code_bound: OIDC-Core-2-6
* OAuthSpec.prompt_none_no_ui (error forms: Go): OIDC-Core-3.1.2.1-6
* OAuthSpec.prompt_none_alone: OIDC-Core-3.1.2.1-7
* OAuthSpec.code_fresh_auth: OIDC-Core-3.1.2.1-8, OIDC-Core-3.1.2.1-10, OIDC-Reg-2-9
* OAuthSpec.consent_per_resource (reconsent): OIDC-Core-3.1.2.1-9
* OAuthSpec.code_fresh_auth; OAuthSpec.id_token_bound: OIDC-Core-3.1.2.1-11, OIDC-Core-15.1-4
* OAuthSpec.hint_same_user: OIDC-Core-3.1.2.1-13
* OAuthSpec.hint_same_user; OAuth.authorize_bounded: OIDC-Core-3.1.2.2-2
* OAuthSpec.code_fresh_auth; OAuth.authorize_bounded: OIDC-Core-3.1.2.3-1
* OAuthSpec.consent_per_resource: OIDC-Core-3.1.2.4-1, CIMD-40, ASVS-V10.7.1
* OAuthSpec.redeem_authenticated; OAuth.code_bound: OIDC-Core-3.1.3.2-1
* OAuthSpec.id_token_bound (the access row actor = userActor sub); Tokens.rotate_keeps_grant: OIDC-Core-5.3.2-1
* OAuthSpec.refresh_bound (offline in the family scopes) with OAuth.consent_bounded (scopes within the grant):
  OIDC-Core-11-1, OIDC-Core-11-2, OIDC-Core-11-4
* OAuthSpec.prompt_none_no_ui, code_fresh_auth: OIDC-Core-15.1-2
* OAuthSpec.id_token_bound (auth_time always): OIDC-Reg-2-10
* OAuthSpec.redeem_authenticated; OAuthSpec.created_trusted_static, registerOp_operator_only: CIMD-15
* OAuthSpec.disconnect_owner_only, only_owner_or_operator_revokes; OAuth.grant_revoke_kills, revoke_beats_refresh;
  OAuthSpec.x_grant_revoke_kills, revokeOp_kills: ASVS-V10.4.9
* OAuthSpec.redeem_authenticated; OAuthSpec.refresh_bound: ASVS-V10.4.10
* OAuthSpec.disconnect_owner_only, only_owner_or_operator_revokes: ASVS-V10.7.3
* OAuth.redeem_spec (t < expires; the bound: setting code_ttl): RFC6749-4.1.2-1, ASVS-V10.4.3
* OAuth.code_once, code_reuse_revokes, double_redeem; OAuthSpec.x_code_reuse_revokes: RFC6749-4.1.2-2, RFC9700-4.2.4-2, v2.1-4.1.3-1, ASVS-V10.4.2
* OAuth.code_bound, wrong_client_changes_nothing: RFC6749-4.1.3-2, RFC6749-4.1.3-4
* OAuth.redeem_spec, code_bound: RFC6749-4.1.3-3
* Tokens.rotate_keeps_grant: RFC6749-6-1, RFC6749-6-4, RFC9700-4.14.2-2, v2.1-3.2.3-1, v2.1-4.3.3-1
* Tokens.rotate_needs_live: RFC6749-6-3
* OAuth.code_once, code_reuse_revokes, double_redeem; OAuth.redeem_spec (t < expires; the bound: setting code_ttl):
  RFC6749-10.5-1
* Tokens.revocation_monotone; OAuth.o_revocation_monotone; OAuthSpec.x_revoke_kills: RFC7009-2-1, ASVS-V7.4.1
* OAuth.code_s256 (control plain_downgrade): RFC7636-4.2-1, RFC7636-4.4.1-1, RFC7636-4.4.1-2, RFC8252-6-1,
  RFC9700-2.1.1-1, RFC9700-2.1.1-3, v2.1-4.1.2.1-2, v2.1-7.5.1.1-1, ASVS-V10.4.6
* OAuth.code_bound: RFC7636-4.4-1, RFC7636-4.6-1, RFC9700-2.1.1-2, v2.1-10.2-1, OIDC-Core-3.1.3.2-3
* OAuth.o_reuse_revokes, o_rotate_once: RFC9700-2.2.2-1, RFC9700-4.14.2-3, v2.1-4.3.1-4, MCP-auth-sec-6, ASVS-V10.4.5
* OAuth.code_s256 (control plain_downgrade); OAuth.code_bound: v2.1-4.1.1-1
* OAuth.redeem_spec (t < expires; the bound: setting code_ttl); OAuth.code_bound, wrong_client_changes_nothing:
  v2.1-4.1.2-1
* OAuth.code_bound (exposure: Go): v2.1-4.1.2-3
* OAuth.code_bound, code_s256: v2.1-4.1.3-2
* OAuth.grant_revoke_kills, revoke_beats_refresh; OAuthSpec.x_grant_revoke_kills, revokeOp_kills: v2.1-4.3.1-2
* Tokens.verify_some, dead_row_refused; OAuth.consent_bounded (aud = the code resources) (scope, policy: Go core):
  v2.1-5-1
* Tokens.verify_some, dead_row_refused; OAuth.consent_bounded (aud = the code resources): v2.1-7.1.4-1,
  MCP-auth-index-27, MCP-auth-index-28, MCP-auth-index-31, MCP-auth-index-32, MCP-auth-sec-3, MCP-auth-sec-22,
  MCP-auth-sec-23, MCP-auth-sec-24, ASVS-V10.3.1, ASVS-V10.3.3
* OAuth.consent_bounded (via and kind set by the issuer): v2.1-7.4-1
* OAuth.code_once: OIDC-Core-3.1.3.2-2
* Tokens.otp_single_use: RFC6238-5.2-1
* Tokens.change_revokes_all_but_caller; OAuth.change_ends_client_families; Offboard.cut_ends_all (the keys, grants
  and links; `CredTx.change_ends_all_but_caller` for the change): ASVS-V7.4.3
* OAuth.consent_bounded (scopes; enforcement: Go core): ASVS-V10.3.2
* OAuth.consent_bounded (scopes within allowed): ASVS-V10.4.11
* OAuthSpec.introspect_needs_resource, introspect_active: RFC7662-2.1-2, RFC7662-4-2, RFC7662-5-1
* OAuthSpec.cc_authenticated, cc_not_person, cc_bounded, cc_no_refresh, cc_actor_static: RFC6749-4.4-1, v2.1-4.2-1
* MISSING: sub never reassigned (no user rows here); written reason: OIDC-Core-2-2, OIDC-Core-5.7-1
* MISSING S2a: an ID token only for an openid request; written reason (the model signs one per redemption):
  OIDC-Core-3.1.3.2-4
* OAuthSpec.logout_redirect_registered (the page of an invalid request and that it ends nothing: Go tests):
  OIDC-RPI-2-2 (the hint was issued here), OIDC-RPI-3-1, OIDC-RPI-3-2, OIDC-RPI-4-1
* MISSING: the logout's `client_id` check and its question to the user are not modelled; written reason:
  OIDC-RPI-2-3, OIDC-RPI-2-4
* MISSING here: the OTP throttle across sessions (Otp module states single use only); written reason: RFC4226-7.3-1
* MISSING: per-client grant types (a CC client writes no refresh row, `cc_no_refresh`; that it has no
  redirect, so no code, is a Go test); written reason: CIMD-21, ASVS-V10.4.4
* MISSING: account disable not in the model (no user rows); written reason: ASVS-V7.4.2
* MISSING: admin session termination; written reason: ASVS-V7.4.5
* MISSING: the RS reading auth_time (core RS, not modelled); written reason: ASVS-V10.3.4
* MISSING: forced-logout confirmation; written reason: ASVS-V10.6.2
* umbrella: the rows of the cited text: MCP-auth-index-4, MCP-auth-reg-3, MCP-auth-sec-1, MCP-auth-sec-17
* NSP: RFC6749-2.3.1-1, RFC6749-2.3.1-2, RFC6749-2.3.1-3, RFC6749-3.1-2, RFC6749-3.1-3, RFC6749-3.1-4, RFC6749-3.1-5,
  RFC6749-3.1.1-1, RFC6749-3.1.2-1, RFC6749-3.2-1, RFC6749-3.2-2, RFC6749-3.3-1, RFC6749-3.3-2, RFC6749-4.1.2-3,
  RFC6749-4.1.2.1-2, RFC6749-5.1-1, RFC6749-5.1-2, RFC6749-5.2-1, RFC6749-5.2-2, RFC6749-7-1, RFC6749-10.3-1,
  RFC6749-10.3-2, RFC6749-10.4-3, RFC6749-10.8-1, RFC6749-10.9-1, RFC6749-10.10-1, RFC6749-10.10-2, RFC6749-10.11-1,
  RFC6749-10.14-1, RFC6750-2.1-1, RFC6750-3-1, RFC6750-3-2, RFC6750-3-3, RFC6750-3-5, RFC6750-5.2-1, RFC6750-5.2-2,
  RFC6750-5.2-3, RFC6750-5.2-4, RFC7009-2-2, RFC7009-2-3, RFC7009-2.1-1, RFC7009-5-1, RFC7591-2-1, RFC7591-2-2,
  RFC7591-2-5, RFC7591-3-1, RFC7591-3.2.1-3, RFC7591-3.2.2-1, RFC7591-5-1, RFC7636-4.4-2, RFC7662-2-1, RFC7662-2.1-1,
  RFC7662-2.2-1, RFC7662-4-3, RFC8252-7-1, RFC8252-7.3-1, RFC8414-2-1, RFC8414-2-2, RFC8414-2-3,
  RFC8414-2-4, RFC8414-2-6, RFC8414-2-8, RFC8414-2-9, RFC8414-2.1-1, RFC8414-3-1, RFC8414-3.1-1, RFC8414-3.2-1,
  RFC8414-3.3-1, RFC8414-6.1-1, RFC8707-2-1, RFC9207-2-1, RFC9207-2-2, RFC9207-2.3-1, RFC9207-2.3-2, RFC9700-2.1-3,
  RFC9700-2.1.1-4, RFC9700-2.4-1, RFC9700-2.6-3, RFC9700-2.6-4, RFC9700-4.9.3-1, RFC9700-4.13-1, RFC9700-4.16-1,
  v2.1-1.5-1, v2.1-1.7.1-1, v2.1-2.3-1, v2.1-2.4-2, v2.1-2.4.1-1, v2.1-3.1-2, v2.1-3.2-1, v2.1-3.2-2, v2.1-3.2.4-1,
  v2.1-4.1.2-2, v2.1-4.1.2.1-3, v2.1-4.3.1-3, v2.1-5.1-1, v2.1-5.1.1-1, v2.1-5.3.1-1, v2.1-7.5.3-2, v2.1-7.7-1,
  v2.1-7.10-1, v2.1-7.11-1, v2.1-7.12-1, v2.1-7.14-1, v2.1-8.4.2-1, OIDC-Core-2-1, OIDC-Core-2-4, OIDC-Core-2-8,
  OIDC-Core-2-9, OIDC-Core-3.1.2-1, OIDC-Core-3.1.2.1-1, OIDC-Core-3.1.2.1-2, OIDC-Core-3.1.2.1-5,
  OIDC-Core-3.1.2.1-12, OIDC-Core-3.1.2.1-15, OIDC-Core-3.1.2.2-1, OIDC-Core-3.1.2.2-4, OIDC-Core-3.1.2.3-2,
  OIDC-Core-3.1.2.5-1, OIDC-Core-3.1.2.6-2, OIDC-Core-3.1.3-1, OIDC-Core-3.1.3.3-1, OIDC-Core-3.1.3.3-3,
  OIDC-Core-5.3-1, OIDC-Core-5.3-2, OIDC-Core-5.3-3, OIDC-Core-5.6-1, OIDC-Core-6.1-1, OIDC-Core-6.2-1, OIDC-Core-8-1,
  OIDC-Core-8.1-1, OIDC-Core-10.1-1, OIDC-Core-10.1-2, OIDC-Core-11-3, OIDC-Core-14-1, OIDC-Core-14-2,
  OIDC-Core-15.1-1, OIDC-Core-15.1-3, OIDC-Core-16.15-1, OIDC-Core-16.17-1, OIDC-Core-16.19-1, OIDC-Core-16.22-1,
  OIDC-Disc-3-1, OIDC-Disc-3-2, OIDC-Disc-3-3, OIDC-Disc-3-5, OIDC-Disc-3-7, OIDC-Disc-3-8, OIDC-Disc-3-11,
  OIDC-Disc-3-12, OIDC-Disc-4-1, OIDC-Disc-4.1-1, OIDC-Disc-4.2-1, OIDC-Disc-4.3-1, OIDC-Disc-5-1, OIDC-Disc-7-1,
  OIDC-Reg-2-2, OIDC-Reg-2-3, OIDC-Reg-2-4, OIDC-Reg-2-6, OIDC-Reg-2.1-1, OIDC-Reg-3.2-3, OIDC-Reg-3.2-4,
  OIDC-Reg-3.2-5, OIDC-Reg-9-1, OIDC-RPI-2-1, OIDC-RPI-2.1-1, RFC7515-4-1, RFC7515-4.1.1-1, RFC7515-4.1.4-1,
  RFC7515-5.2-1, RFC7515-10.12-1, RFC7517-5-1, RFC7517-4.3-1, RFC7517-7-1, RFC7518-3.3-1, RFC7518-3.4-1,
  RFC7518-3.6-1, RFC7518-6.3.1-1, RFC7519-4-1, RFC7519-4.1.4-1, RFC7519-7.2-1, RFC7519-8-1, RFC7519-12-1, RFC7523-2-3,
  RFC7523-3.1, RFC9068-2, RFC9068-3, RFC8725-3.1-1, RFC8725-3.2-1, RFC8725-3.3-1, RFC8725-3.5-1, RFC8725-3.7-1,
  RFC8725-3.8-1, RFC8725-3.9-1, RFC8725-3.11-1, RFC4226-4-R6, RFC4226-5.3-1, RFC4226-7.5-1, RFC6238-3-R4R5,
  RFC6238-4.2-1, RFC6238-5.1-1, MCP-auth-index-6, MCP-auth-index-8, MCP-auth-index-18, MCP-auth-index-25,
  MCP-auth-index-26, MCP-auth-index-29, MCP-auth-index-35, MCP-auth-index-41, MCP-auth-disc-1, MCP-auth-disc-3,
  MCP-auth-disc-6, MCP-auth-reg-6, MCP-auth-reg-9, MCP-auth-sec-4, MCP-auth-sec-7, MCP-auth-sec-8, MCP-auth-sec-9,
  MCP-auth-sec-11, MCP-auth-sec-20, MCP-auth-sec-25, CIMD-1, CIMD-2, CIMD-3, CIMD-4, CIMD-6, CIMD-7, CIMD-8, CIMD-9,
  CIMD-11, CIMD-12, CIMD-16, CIMD-17, CIMD-24, CIMD-30, CIMD-31, CIMD-32, CIMD-36, ASVS-V7.4.4, ASVS-V10.6.1,
  ASVS-V10.7.2
* NSP (client id: the primary key; OAuth register refuses an existing id; secrets: Go): OIDC-Reg-3.2-2
* N/A: RFC6749-4.2-1, RFC6749-4.3.2-1, RFC6750-2.2-1, RFC7591-2-4, RFC7591-2-6, RFC7592-all,
  RFC8628-all, RFC8693-all, RFC8705-all, RFC9068-all, RFC9101-all, RFC9126-all, RFC9449-all, RFC9700-4.17-1,
  OIDC-Core-5.3.2-3, OIDC-Core-5.5.1.1, OIDC-Core-6.x, OIDC-Core-9-2, OIDC-Core-10.2, OIDC-Core-12.2-1,
  OIDC-Core-15.2-1, OIDC-Disc-2, OIDC-Reg-2-5, OIDC-Reg-2-8, OIDC-Reg-2-11, OIDC-Reg-4, OIDC-Sess-3, OIDC-BCL-2.4,
  OAuth-MRT-3, OAuth-MRT-5, OAuth-FP-2, RFC7515-4.1.2-1, RFC7515-7.2, RFC7518-3.2-1, RFC7519-4.1.7-1,
  MCP-auth-index-3, MCP-auth-index-7, MCP-auth-index-9, MCP-auth-index-10, MCP-auth-index-11, MCP-auth-index-13,
  MCP-auth-index-16, MCP-auth-index-19, MCP-auth-index-20, MCP-auth-index-21, MCP-auth-index-22, MCP-auth-index-30,
  MCP-auth-index-33, MCP-auth-index-42, MCP-auth-disc-2, MCP-auth-disc-4, MCP-auth-disc-5, MCP-auth-reg-4,
  MCP-auth-reg-13, MCP-auth-reg-14, MCP-auth-sec-2, MCP-auth-sec-10, MCP-auth-sec-12, MCP-auth-sec-21,
  MCP-auth-sec-26, CIMD-14, CIMD-18, CIMD-38, ASVS-V10.3.5, ASVS-V10.4.12, ASVS-V10.4.13, ASVS-V10.4.14,
  ASVS-V10.4.15, ASVS-V10.4.16

Reasons for the MISSING rows. OIDC Core 2 and 5.7 (`sub` never reassigned) and ASVS V7.4.2 (a
disabled account): there are no user rows here; the Go's user table and its tests hold them. OIDC Core 3.1.3.2 (an ID
token only for an `openid` request): the model signs one per redemption; the scope gate is S2a's Go test. CIMD 21 and
ASVS V10.4.4 (grant types per client): the model has no grant types; every redemption writes a refresh row (conflict
3). ASVS V10.3.4 (the resource server checks `auth_time`): the core's resource server is not in this model. RFC 4226
7.3 (the OTP throttle across sessions): `Tokens`' OTP laws state single use only. OIDC RP-Initiated Logout 2.3 and 2.4
and ASVS V10.6.2: only the logout's redirect is in the model (S1L); `client_id` against the hint's `aud`
and the question to the user are Go tests. ASVS V7.4.5 (an administrator ends a user's sessions): `revokeOp` ends a connection, not the login sessions; the nearest law is `Tokens.reset_revokes_all`.
`RFC6749-2.3.1-4` is PARTIAL: the failure is written, the limit it feeds is a Go setting.

Conflicts and gaps found (the report lists them with their rows):
* OIDC Core 3.1.2.6 returns `login_required` to the redirect address with `prompt=none`. RFC 9700 4.11.2 says the AS
  MUST authenticate the user before redirecting, "with the exception of the silent authentication use case", and
  SHOULD redirect automatically only to a trusted URI. So the two meet at SHOULD level: z0 answers an error
  PAGE with `prompt=none` and no session unless the client is trusted (by the operator: `trusted_is_operator`), which
  satisfies both texts; an RP that expects the Core redirect gets a page.
* `Tokens.rotate` sets a refresh row's expiry to `t + refreshTTL` (sliding); OAuth 2.1 9.3.2 wants no rotated token
  to outlive the first one's absolute end. `refresh_bound` refuses every refresh after the family's end (login and
  connector families), so no token is derived from it, but the row's own expiry column may name a later instant (the
  Go caps it: `absolute_ttl`).
* `OAuth.issue` writes a refresh row for every redemption; the Go issues none without `offline_access` or without the
  client's refresh grant type. Here such a row can never be used without `offline_access` (`refresh_bound`); per-client
  grant types are MISSING.
* Laws were added for: the grant's `consent_kind` at `/authorize`, the grants a client delete revokes,
  a changed metadata document, the deny (S11), the early `login_required` for `static` clients (S1). Left to
  the Go tests, with reasons: the `consent_kind` cap at `/token` and at a refresh (`OAuth.issue` reads no grant kind:
  `TestAKindConsentedAtLaterBoundsTheCodeAndTheRefresh`); a refresh that narrows the access token only (`Tokens`'
  refresh takes no scope parameter, both rows copy the family's scopes: `Tokens.rotate_keeps_grant`); the connected
  apps list (a read filtered by the session's actor; its write is `disconnect_owner_only`); `/revoke`'s client
  authentication and "issued to another party" (availability only: a holder of a token can use it, revoking it
  takes nothing; the model's raw `Tokens` revoke ends the whole family for any token, the Go ends only a client's
  access token itself, RFC 7009 2.1 MAY, so `x_revoke_kills` is stronger than the Go for that one case).
* The address equality of S1 is up to the loopback port (RFC 8252 7.3: the Go's matcher sets the port aside); a DCR
  registration is anonymous in the Go and needs a browser session here (`dyn_register_untrusted` bounds both: it
  reads nothing of the session).

The world the Go must make true (each a test):
- [ ] every `/authorize`, `/token`, refresh, registration, ceiling, consent and grant-revoke write goes through its
  route's checks; the only other writer of a grant revoke is the client-delete trigger (its test:
  `TestDeletingAClientRevokesItsGrantsAndTokens`) (`only_routes_write`, `only_owner_or_operator_revokes`);
- [ ] the consent page's deny consumes the request in the transaction that answers `access_denied`, and a consumed
  request never gets a code (`deny_consumes`); the code's issue refuses a grant whose `consent_kind` is below the
  client's ceiling met with the session's kind (`code_within_consent_kind`);
- [ ] the client delete (soft and hard) revokes every grant and token of the client in one transaction
  (`client_delete_revokes_grants`); a changed or mismatched metadata document follows `ClientMark` (`Chunks.lean`):
  the client's mark raised and every token of the client ended in one transaction, then the grants at or below the
  mark ended by chunks, every reader and the list reading the mark (`ClientMark.marked_needs_new_consent`,
  `marked_unlisted`); `doc_change_revokes_grants` is the state after that pass once it completes (a chunk a row keeps refusing leaves
  its grants unusable and unlisted, not revoked); a restore of a
  client row brings none back: `oauth_client` declares `NoRestore` (`clients.go`), so no route, scope or row restores a
  deleted client and `client_delete_final` (no provider row after a delete) is the Go's (closed);
- [ ] the browser session of `/authorize`, the consent, the registrations, the ceiling change and the disconnect is the
  cookie's login row; a connector's (code-issued) token is never one (`sess`, `connector_as_session`);
- [ ] a client's source is written by the route (the deploy's seed `static`, API `api`, DCR and CIMD `dyn`), never
  read from the body, and never changes (`Immutable`); a registration writes `trusted` false, `kind_ceiling` agent,
  `pkce_required` true, no secret, resource or actor (`dyn_register_untrusted`; `register.go`); `trusted`, a person
  ceiling, `pkce_required` false, a secret, a resource and an actor, on a client of any source, only by a write the
  rows allow (`trusted_is_operator`, `setTrust_operator_only`, `person_ceiling_by_rows`,
  `created_trusted_static`); a client with an actor is never person whatever the rows say (`checkMachine`). Tests:
  a registration whose body asks `trusted`, `kind_ceiling` person or `pkce_required` false stores none of them; a
  PATCH of `trusted` on a `dynamic` client by a principal no row admits is refused, and by one the rows allow commits;
- [ ] `/authorize` redirects only to the request's `redirect_uri` after it equals a registered one, and before a login
  only for a client the operator trusts; any other error is a page (`redirect_registered`);
- [ ] `prompt=none` never renders the login or consent page; with another value it is a request error;
- [ ] a request error after the client and the exact address are known (`prompt=none` with another value,
  `invalid_target`, `request` or `request_uri`, and every other error `requestError` answers) is redirected (`error`,
  `state`, `iss`) only when the user is signed in AND the client is `static` or `trusted`; for such a client with
  nobody signed in and no `prompt=none` in the request, the request is stored with its error and the visitor sent to
  the login page, and after the login the error is answered at the address and the request consumed; every other case
  the page; `promptError` keeps its "or" (`request_error_redirect`, `request_error_after_login`,
  `request_error_page_unless_operator`, `request_error_no_code`);
- [ ] `notBefore` is the receipt time for `prompt=login` and `select_account`, receipt − `max_age` for `max_age`
  (and `default_max_age`), and the code's row stores the session's authentication time read in the same transaction;
- [ ] `prompt=consent` shows the consent page; the code is issued by the consent's POST, a request that carries no
  `prompt` (`consent_per_resource`);
- [ ] `id_token_hint`: signature by our keys (Go); `aud` holds the client; `sub` equals the session's user, else the
  login page (`login_required` with `prompt=none`);
- [ ] a grant row per (actor, client_id, audience) (the live unique index) holds the scopes consented FOR that
  resource; a request is covered only if the row of each requested resource holds every requested scope, so a scope
  consented for another resource asks again (CIMD 40, `consent_per_resource`);
- [ ] the consent write reads the row of (actor, client, audience) in its transaction and asks the `consent` table
  with the record it will write (the union of the stored scopes and the asked ones, and the kind), with `Request.At`
  the transaction's `now()`, inside the callback; a refusal rolls back; a 40001 retry asks again
  (`every_grant_asked`, `xconsent_spec`);
- [ ] the ID token's `sub`, `aud`, `nonce`, `auth_time` come from the code row, `at_hash` from the access token
  inserted in the same transaction (`id_token_bound`);
- [ ] a failed client authentication at `/token` writes the throttle only, before the code or the refresh token is
  read (`*_auth_fail_throttles_only`); a public client presenting a secret fails;
- [ ] a refresh: of a login family with no client, of a family hung on a grant by its own `client_id` authenticated
  and with `offline_access` in its scopes; never at or after the family's absolute end (`refresh_bound`);
- [ ] a `dyn` client gets the ceiling person only by a write the rows allow, never at its registration
  (`dyn_register_untrusted`, `person_ceiling_by_rows`); the shipped `register` row admits no such field;
- [ ] RP-Initiated Logout: `dest` follows `post_logout_redirect_uri` only after `readLogout` accepted a hint
  this provider signed and an exact registered address, and only for a `static` or trusted client or a live browser
  session whose user is the hint's `sub` (`logout_redirect_registered`); tests:
  `TestAClientAnybodyMayRegisterIsFollowedOnlyForItsOwnUser_Spec_RFC9700_4_11_2`,
  `TestALogoutRequestThatFailsACheckEndsNothing_Spec_OIDC_RPI_3_2_4`;
- [ ] the person's disconnect is accepted only from her browser session, the operator's revoke only from an
  operator's (`disconnect_owner_only`, `revokeOp_operator_only`);
- [ ] S2d: `oauth_clients.resource` is written only by the operator's command and only on a confidential row
  (`resource_static`); `/introspect` answers `active:true` only to a confidential client authenticated with its
  secret, and only when `Verify` accepts the token at that client's resource, with the same `Verify` call (no second
  read); every other answer is `{"active":false}` (`introspect_needs_resource`, `introspect_active`);
- [ ] S2d: `/authorize` accepts a `resource` only if it is one of the server's own audiences or the resource of a live
  confidential client, else `invalid_target` (`code_resources`); a login's audiences stay the server's own (the model
  lets a login carry any audience of `E.c.auds`: a Go test, not a law); the refresh filter keeps a resource server's
  audience (the model copies the audiences).
- [ ] CC: `oauth_clients.actor` is written only by the operator's command, only with a secret and a ceiling not person
  (the Go: agent or service), never changed; the ceiling change refuses person for a client with an actor
  (`cc_actor_static`); `client_credentials` authenticates the client with its secret before anything is read and
  answers `unauthorized_client` without an actor (`cc_authenticated`); it writes ONE access row (no refresh, grant,
  code) whose actor is the client's actor, `principal_kind` the ceiling read in the same transaction, `client_id` set,
  scopes the asked ones within the allowed ones (none left: `invalid_scope`), one audience accepted as `/authorize`
  accepts one (`cc_bounded`, `cc_no_refresh`, `cc_not_person`);
- [ ] CC: a token with `client_id` set is never a browser session (`cc_not_session`); a key minted with a CC token
  carries the same `client_id` and kind (`ccMint`), so the client delete revokes it (`client_delete_revokes`), else
  minting with a CC token is refused;
- [ ] CC: the client delete revokes every token row with its `client_id` (CC rows, keys minted from them, code-issued
  families) and drops its row (`client_delete_revokes`); a client id is never reused;
- [ ] CC: `clientSQL` reads `secret_previous` only while `secret_previous_until > now()` (the database clock) and
  `secretOK` compares both; a rotation moves the current secret to previous with `until = now() + overlap`
  (`secret_rotate_window`).
-/

namespace Z0laws.OAuthSpec

open Z0laws.Tokens hiding Kind Event step run st0 Weak
open Z0laws.OAuth

/-! ## Model: the provider's routes over `OAuth`'s state -/

/-- How a client row came to be, set by the ROUTE that made it (never by the caller): the operator's route
(`static`), the clients API (`api`), or a registration a stranger may make (`dyn`: RFC 7591 DCR or a Client ID
Metadata Document). -/
inductive Src
  | static
  | api
  | dyn
  deriving DecidableEq

/-- The provider's columns of a client row: its source, whether it authenticates with a secret (`conf`), whether the
operator marked it trusted (the Go's operator-only `trusted` column), the resource it serves as a resource server
(S2d: the Go's operator-only `resource` column, written for a confidential row only), the user the client acts as
with `client_credentials` (the Go's operator-only `actor` column, its presence the grant switch). -/
structure CMeta where
  id : Nat
  src : Src
  conf : Bool
  trusted : Bool
  res : Option Aud
  actor : Option Uuid
  deriving DecidableEq

/-- A family `client_credentials` wrote: the token row's `client_id` and `principal_kind` columns. -/
structure CCF where
  fam : Family
  client : Nat
  kind : PKind
  deriving DecidableEq

/-- What a client presented at `/token`: no credential, the right secret, a wrong one. -/
inductive Cred
  | none
  | ok
  | bad
  deriving DecidableEq

/-- A family's times: made at `born`; its person authenticated at `auth` (a login: the same instant; a code-issued
family: the session's authentication time read at `/authorize`). -/
structure FInfo where
  fam : Family
  born : Time
  auth : Time
  deriving DecidableEq

/-- An ID token the provider signed: its family, `sub`, `aud`, `nonce`, `auth_time`, `at_hash`. -/
structure IdTok where
  fam : Family
  sub : Uuid
  aud : Nat
  nonce : List Char
  authTime : Time
  atHash : Digest
  deriving DecidableEq

/-- The record a grant write produces, the one the `consent` table is asked about: the user, the client, ONE
resource, the scopes stored FOR that resource once the write commits (the stored ones and the asked ones), and the kind
(`consent_kind`). -/
structure CRec where
  user : Uuid
  client : Nat
  aud : Aud
  scopes : List Scope
  kind : PKind
  deriving DecidableEq

/-- A grant row for one resource (the Go's `oauth_grants` row of `(actor, client_id, audience)`): grant `gid`,
written at `wt` (the writing transaction's `now()`) with the record `cr` the table allowed. -/
structure GRow where
  gid : Nat
  wt : Time
  cr : CRec
  deriving DecidableEq

structure XSt where
  o : OSt
  cm : List CMeta
  gres : List GRow
  info : List FInfo
  codeAt : List (Digest × Time)
  idt : List IdTok
  throttle : List Nat
  ccf : List CCF
  /-- Per grant, the kind it was consented at (the Go's `oauth_grants.consent_kind`: the lower of the client's
  ceiling and the consenting session's kind). -/
  gkind : List (Nat × PKind)
  /-- The trust marks a later write put on a client row (who may is the rows'; the Go's
  PATCH of `trusted`, on a client of any source): the client and the actor whose session wrote it. -/
  tby : List (Nat × Actor)
  deriving DecidableEq

/-- The free parameters: `OAuth`'s, `AH` (the `at_hash` function: left half of the hash of the access token), the
absolute lifetime of a family, the scope `offline_access`, the operators (row data: the actors whose browser
session may use the operator's routes), and the server's own audiences (`own`). `E.c.auds` bounds every audience a
token may carry: the server's own and every resource an operator may register; `/authorize` narrows it at each
request to `own` and the resources registered then (`resOk`). -/
structure XEnv where
  E : Env
  AH : Token → Digest
  abs : Time
  offline : Scope
  ops : List Actor
  own : List Aud
  /-- The `consent` table in force at an instant, as `Session.Tbl`: ANY function of the instant and the record; a
  version activated at `t` is a function that changes at `t`. Allow is `some true`. -/
  ask : Time → CRec → Option Bool

/-- The OIDC parameters of an authorization request, as the Go reads them: `prompt` holds `none` (`pNone`) and/or
another value (`pOther`), `prompt=consent` (`reconsent`); `notBefore` the earliest authentication time the request
accepts (the receipt time for `prompt=login` or `select_account`, receipt − `max_age`, 0 otherwise); `hint` the ID
token named by `id_token_hint` as decoded (its signature is the Go's check; that WE issued it is checked here);
`reqErr` a request error `/authorize` found once the client and the exact registered address were known (the Go's
`requestError`: `request` or `request_uri`, `response_type`, a repeated parameter, the sizes, PKCE, `invalid_scope`, an
OpenID parameter), which the Go stores with the request (its error column) and answers again after a login. -/
structure AX where
  pNone : Bool
  pOther : Bool
  reconsent : Bool
  notBefore : Time
  hint : Option IdTok
  reqErr : Bool

/-- The answer of `/authorize`: a page (login, consent, error) or a redirect to an address (a code or an error). -/
inductive Ans
  | login
  | consent
  | errPage
  | code (u : List Char)
  | err (u : List Char)
  deriving DecidableEq

/-- The provider's routes. Each registration route sets the client's source itself: `registerOp` (the operator's
route: secret, trust and a resource allowed), `registerApi` (the clients API), `registerDyn` (DCR or a metadata
document). `revokeOp` is the operator's grant revoke; `disconnect` the person's. -/
inductive XEv
  | o (e : Ev)
  | registerOp (tok : Token) (cl : Client) (conf trusted : Bool) (res : Option Aud) (act : Option Uuid)
  | registerApi (tok : Token) (cl : Client)
  | registerDyn (tok : Token) (cl : Client)
  | setCeil (tok : Token) (cid : Nat) (k : PKind)
  | consent (tok : Token) (u : Uuid) (gid cid : Nat) (sc : List Scope) (res : List Aud)
  | authorize (q : AuthReq) (x : AX)
  | redeem (q : RedeemReq) (cr : Cred)
  | refresh (cid : Option Nat) (cr : Cred) (tok ba br : Token)
  | disconnect (tok : Token) (gid : Nat)
  | revokeOp (tok : Token) (gid : Nat)
  /-- `/token` with `grant_type=client_credentials` (RFC 6749 4.4.2): the client, its credential, the scopes asked
  (absent: the Go fills the allowed ones), the one resource (absent: the Go fills its own), the new token's random
  part. -/
  | cc (cid : Nat) (cr : Cred) (sc : List Scope) (a : Aud) (ba : Token)
  /-- The operator deletes a client row (`z0identity client delete`). -/
  | deleteClient (tok : Token) (cid : Nat)
  /-- The consent page's deny (`consentSubmit` with `decision=deny`): a browser session refuses the authorization
  request `rid`; the Go consumes it (`identity.auth_request.consumed_at`) and redirects `access_denied`. -/
  | deny (tok : Token) (rid : Nat)
  /-- The provider re-fetched the metadata document of a `dyn` client (CIMD) and its redirect addresses or scopes
  changed (`cimd.go`: "the consents were given to another document"), or a terminal `client_id` mismatch (CIMD 6.1):
  every grant and token of the client is withdrawn, as by the delete. The new document's fields are not modelled (`OAuth` has no client update). -/
  | docChanged (cid : Nat)
  /-- A write that marks client `cid` trusted after its creation (the Go: a PATCH of `trusted` that the rows allow, on
  a client of ANY source, `dynamic` included): a browser session of an operator (`ops`, row data). -/
  | setTrust (tok : Token) (cid : Nat)

/-- Weakenings, each dropped check a control. -/
structure XWeak where
  errBeforeAuth : Bool := false
  noneShows : Bool := false
  stale : Bool := false
  hintIgnored : Bool := false
  anyRes : Bool := false
  atFromRefresh : Bool := false
  authTimeNow : Bool := false
  noClientAuth : Bool := false
  noClientBind : Bool := false
  dynPerson : Bool := false
  anyOwner : Bool := false
  noAbs : Bool := false
  noOffline : Bool := false
  connectorSession : Bool := false
  anyOperator : Bool := false
  anyTarget : Bool := false
  noIntrospectAuth : Bool := false
  actorLoose : Bool := false
  kindIgnored : Bool := false
  denyKeeps : Bool := false
  deleteKeepsGrants : Bool := false
  /-- The old grant: one set of resources and one set of scopes per (user, client). -/
  twoSets : Bool := false
  /-- The ask in a snapshot `askLag` older than the write's own `now()` (the Go's ask before BEGIN). -/
  askLag : Nat := 0
  /-- The ask names only the asked scopes, not the union the row will hold. -/
  askNewOnly : Bool := false
  /-- A request error redirected on `promptError`'s "or" (signed in OR static OR trusted). -/
  reqErrOr : Bool := false
  /-- Today's request error with nobody signed in (to 1e4435d4): the page for every client, never the login page. -/
  reqErrPage : Bool := false
  /-- The login page for a request error with nobody signed in, `prompt=none` included. -/
  reqErrLoginNone : Bool := false
  pkceAny : Bool := false

@[simp] theorem x0_errBeforeAuth : ({} : XWeak).errBeforeAuth = false := rfl
@[simp] theorem x0_noneShows : ({} : XWeak).noneShows = false := rfl
@[simp] theorem x0_stale : ({} : XWeak).stale = false := rfl
@[simp] theorem x0_hintIgnored : ({} : XWeak).hintIgnored = false := rfl
@[simp] theorem x0_anyRes : ({} : XWeak).anyRes = false := rfl
@[simp] theorem x0_atFromRefresh : ({} : XWeak).atFromRefresh = false := rfl
@[simp] theorem x0_authTimeNow : ({} : XWeak).authTimeNow = false := rfl
@[simp] theorem x0_noClientAuth : ({} : XWeak).noClientAuth = false := rfl
@[simp] theorem x0_noClientBind : ({} : XWeak).noClientBind = false := rfl
@[simp] theorem x0_dynPerson : ({} : XWeak).dynPerson = false := rfl
@[simp] theorem x0_anyOwner : ({} : XWeak).anyOwner = false := rfl
@[simp] theorem x0_noAbs : ({} : XWeak).noAbs = false := rfl
@[simp] theorem x0_noOffline : ({} : XWeak).noOffline = false := rfl
@[simp] theorem x0_connectorSession : ({} : XWeak).connectorSession = false := rfl
@[simp] theorem x0_anyOperator : ({} : XWeak).anyOperator = false := rfl
@[simp] theorem x0_anyTarget : ({} : XWeak).anyTarget = false := rfl
@[simp] theorem x0_noIntrospectAuth : ({} : XWeak).noIntrospectAuth = false := rfl
@[simp] theorem x0_actorLoose : ({} : XWeak).actorLoose = false := rfl
@[simp] theorem x0_kindIgnored : ({} : XWeak).kindIgnored = false := rfl
@[simp] theorem x0_denyKeeps : ({} : XWeak).denyKeeps = false := rfl
@[simp] theorem x0_deleteKeepsGrants : ({} : XWeak).deleteKeepsGrants = false := rfl
@[simp] theorem x0_twoSets : ({} : XWeak).twoSets = false := rfl
@[simp] theorem x0_askLag : ({} : XWeak).askLag = 0 := rfl
@[simp] theorem x0_askNewOnly : ({} : XWeak).askNewOnly = false := rfl
@[simp] theorem x0_reqErrOr : ({} : XWeak).reqErrOr = false := rfl
@[simp] theorem x0_reqErrPage : ({} : XWeak).reqErrPage = false := rfl
@[simp] theorem x0_reqErrLoginNone : ({} : XWeak).reqErrLoginNone = false := rfl
@[simp] theorem x0_pkceAny : ({} : XWeak).pkceAny = false := rfl

def infoOf (X : XSt) (f : Family) : Option FInfo := X.info.find? fun i => decide (i.fam = f)
def famOf (X : XSt) (f : Family) : Option Fam := X.o.issued.find? fun m => decide (m.fam = f)
def codeAtOf (X : XSt) (d : Digest) : Option Time := (X.codeAt.find? fun p => decide (p.1 = d)).map (·.2)
/-- The row of grant `gid` for resource `a`. -/
def rowOf (X : XSt) (gid : Nat) (a : Aud) : Option GRow := X.gres.find? fun r => decide (r.gid = gid) && decide (r.cr.aud = a)
/-- The rows of a live grant of user `u` for client `cid`. -/
def liveRows (X : XSt) (u : Uuid) (cid : Nat) : List GRow :=
  X.gres.filter fun r => decide (r.cr.user = u) && decide (r.cr.client = cid) && (grantOf X.o r.gid).any (!·.revoked)
/-- The scopes stored for (user, client, resource): the Go reads the one live row of the unique index. -/
def storedFor (X : XSt) (u : Uuid) (cid : Nat) (a : Aud) : List Scope :=
  ((liveRows X u cid).filter fun r => decide (r.cr.aud = a)).flatMap (·.cr.scopes)
/-- The kind grant `gid` was consented at (none recorded: `unknown`, the lowest). -/
def gkindOf (X : XSt) (gid : Nat) : PKind := ((X.gkind.find? fun p => decide (p.1 = gid)).map (·.2)).getD .unknown
/-- A client's ceiling now (none: `unknown`). -/
def ceilOf (X : XSt) (cid : Nat) : PKind := ((clientOf X.o cid).map (·.ceil)).getD .unknown
def isDyn (X : XSt) (cid : Nat) : Bool := X.cm.any fun m => decide (m.id = cid) && decide (m.src = .dyn)
/-- A client that skips the consent page and gets S1's early redirect: its row was created trusted (the operator's
route) or a later write marked it (`setTrust`); a deleted client (no row) is not trusted. -/
def isTrusted (X : XSt) (cid : Nat) : Bool :=
  X.cm.any fun m => decide (m.id = cid) && (m.trusted || X.tby.any fun p => decide (p.1 = cid))
/-- A client the operator made (`static`: the Go's `source = 'static'`). -/
def isStatic (X : XSt) (cid : Nat) : Bool := X.cm.any fun m => decide (m.id = cid) && decide (m.src = .static)
/-- A client whose ceiling is never person: a client with an actor (CC; the Go's Hook, `checkMachine`, whatever the
rows say). A `dyn` client is not pinned: its ceiling is the rows'; its registration writes
no person ceiling (`dyn_register_untrusted`). -/
def pinned (X : XSt) (cid : Nat) : Bool := X.cm.any fun m => decide (m.id = cid) && m.actor.isSome
/-- A family written by `client_credentials` (or a key minted with one of its tokens). -/
def isCC (X : XSt) (f : Family) : Bool := X.ccf.any fun c => decide (c.fam = f)
/-- The families that name client `cid`: its `client_credentials` families, and the families issued through it
(`via`: code-issued, and the keys minted under them). -/
def ccFams (X : XSt) (cid : Nat) : List Family := (X.ccf.filter fun c => decide (c.client = cid)).map (·.fam)
def viaFams (X : XSt) (cid : Nat) : List Family := (X.o.issued.filter fun m => decide (m.via = cid)).map (·.fam)
/-- The resource of a client row if the row is confidential (S2d: a resource server), else none. -/
def resOf (X : XSt) (cid : Nat) : Option Aud :=
  (X.cm.find? fun m => decide (m.id = cid)).bind fun m => if m.conf then m.res else none
/-- A resource `/authorize` accepts (RFC 8707 2): one of the server's own audiences, or the resource of a
confidential client row (one indexed SELECT in the Go). -/
def resOk (XE : XEnv) (X : XSt) (a : Aud) : Bool :=
  decide (a ∈ XE.own) || X.cm.any fun m => m.conf && decide (m.res = some a)

/-- The browser session of the provider's pages and routes: a verified access token of a LOGIN family (no client:
`famOf = none`), never a connector's token (`connectorSession`, a control, accepts one). -/
def sess (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (tok : Token) : Option Row :=
  match session XE.E X.o t tok with
  | some r => if w.connectorSession || ((famOf X r.family).isNone && !isCC X r.family) then some r else none
  | none => none

/-- Client authentication at `/token`: a client with a secret presents it, a client without one presents none (a
secret from a public client is refused); an unknown client fails. -/
def authOk (X : XSt) (cid : Nat) (cr : Cred) : Bool :=
  match X.cm.find? (fun m => decide (m.id = cid)) with
  | some m => if m.conf then decide (cr = .ok) else decide (cr = .none)
  | none => false

/-- The client's row authenticates with a secret. -/
def cmConf (X : XSt) (c : Nat) : Bool := (X.cm.find? fun m => decide (m.id = c)).any (·.conf)

/-- PKCE may be off for client `c` only when its row is STATIC and CONFIDENTIAL (the operator's `--no-pkce`). -/
def pkceOffOk (X : XSt) (c : Nat) : Bool :=
  (X.cm.find? fun m => decide (m.id = c)).any fun m => m.conf && decide (m.src = .static)

/-- The refresh event the route emits: `refreshConf` (the reuse grace) only for a confidential client. -/
def refEv (conf : Bool) (tok ba br : Token) : Tokens.Event :=
  if conf then .refreshConf tok ba br else .refresh tok ba br

/-- A confidential client that authenticated presented its secret. -/
theorem authOk_conf {X : XSt} {c : Nat} {cr : Cred} (ha : authOk X c cr = true) (hc : cmConf X c = true) :
    cr = .ok := by
  unfold authOk at ha; unfold cmConf at hc
  cases hf : X.cm.find? (fun m => decide (m.id = c)) with
  | none => simp [hf] at hc
  | some m => simp_all

/-- A live consent of the request's user for its client whose row FOR each requested resource holds every requested
scope (`twoSets`, a control, reads the old grant: the resources and the scopes as two sets of the pair). -/
def consented (w : XWeak) (X : XSt) (q : AuthReq) : Bool :=
  (grantOf X.o q.grant).any (fun g => decide (g.user = q.user) && decide (g.client = q.cid) && !g.revoked) &&
    (w.anyRes ||
      if w.twoSets then
        q.res.all (fun a => (liveRows X q.user q.cid).any (decide <| ·.cr.aud = a)) &&
          q.scopes.all (fun s => (liveRows X q.user q.cid).any (decide <| s ∈ ·.cr.scopes))
      else q.res.all fun a => (rowOf X q.grant a).any fun r => q.scopes.all (decide <| · ∈ r.cr.scopes))

/-- A request error once the client and the exact registered address are known (`requestError`): redirected only for a signed-in user AND a client the operator made or trusted (RFC 9700 4.11.2: authenticate
first, redirect only to a trusted address); for such a client with nobody signed in, the login page (the request is
stored with its error, and after the login it is answered at the address, OIDC Core 3.1.2.6), but never for
`prompt=none` (Core 3.1.2.1: no authentication page), which gets the page; every other case the page. `reqErrOr`, a
control, uses the "or" of `promptError`; `reqErrPage` (today's) gives the page with nobody signed in;
`reqErrLoginNone` shows the login page to `prompt=none` too. -/
def reqErrW (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (q : AuthReq) (x : AX) : Ans :=
  let live := (sess w XE X t q.tok).isSome
  let op := isStatic X q.cid || isTrusted X q.cid
  if (if w.reqErrOr then live || op else live && op) then .err q.redirect
  else if op && !w.reqErrPage && (!x.pNone || w.reqErrLoginNone) then .login
  else .errPage

/-- The decision of `/authorize`: an unknown client or an address not registered for it (exact equality)
is an error PAGE; `prompt=none` with another value too is an error page; no browser session: the login page, or with
`prompt=none` an error redirected only for a client the operator made or trusted (the Go's `promptError`: `static`
or `trusted`; else a page); a session older than `notBefore`, or an
`id_token_hint` naming another user: the login page (with `prompt=none`, `login_required` redirected: the user is
signed in); a hint that is not an ID token we issued for this client: an error page; no consent covering the request,
or one consented at a lower kind than the client's ceiling met with the session's now (`consent_kind`: a raised ceiling asks
again), or `prompt=consent`: the consent page (with `prompt=none`, `consent_required` redirected); else the code, if every
requested resource is accepted (`resOk`; else `invalid_target`, here an error page) and `OAuth.stepAuthorize` accepts
it, else an error page. -/
def answerW (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (q : AuthReq) (x : AX) : Ans :=
  match clientOf X.o q.cid with
  | none => .errPage
  | some cl =>
    if q.redirect ∉ cl.redirects then .errPage
    else if x.reqErr || (x.pNone && x.pOther) then reqErrW w XE X t q x
    else
      match sess w XE X t q.tok with
      | none =>
        if x.pNone && !w.noneShows then
          (if w.errBeforeAuth || isStatic X q.cid || isTrusted X q.cid then .err q.redirect else .errPage)
        else .login
      | some r =>
        let known : Bool := match x.hint with
          | none => true
          | some h => decide (h ∈ X.idt) && decide (h.aud = q.cid)
        let same : Bool := match x.hint with
          | none => true
          | some h => decide (userActor h.sub = r.actor)
        let fresh : Bool := (infoOf X r.family).any fun i => decide (x.notBefore ≤ i.auth)
        if !(w.hintIgnored || known) then .errPage
        else if !((w.stale || fresh) && (w.hintIgnored || same)) then
          (if x.pNone && !w.noneShows then .err q.redirect else .login)
        else if !consented w X q ||
            !(w.kindIgnored || decide ((Kinds.meet cl.ceil (rowKind X.o r)).rank ≤ (gkindOf X q.grant).rank)) ||
            x.reconsent then
          (if x.pNone && !w.noneShows then .err q.redirect else .consent)
        else if !(w.anyTarget || q.res.all (resOk XE X)) then reqErrW w XE X t q x
        else if (stepAuthorize {} XE.E X.o t q).2 then .code q.redirect
        else .errPage

/-- The events the provider's routes replace: they never reach the state unchecked. -/
def gated : Ev → Bool
  | .base (.refresh _ _ _) => true
  | .base (.refreshConf _ _ _) => true
  | .register _ _ => true
  | .setCeil _ _ _ => true
  | .consent _ _ _ _ _ => true
  | .authorize _ => true
  | .redeem _ => true
  | .unconsent _ => true
  | _ => false

/-- A login records its family's times. -/
def loginInfo (X : XSt) (t : Time) (ok : Bool) : Ev → List FInfo
  | .base (.login _ _ _ _ _) => if ok then [⟨X.o.tok.nextFam, t, t⟩] else []
  | _ => []

/-- The registration common to the three routes: `OAuth`'s judged registration, then the route's row. -/
def regRow (XE : XEnv) (X : XSt) (t : Time) (tok : Token) (cl : Client) (m : CMeta) : XSt × Bool :=
  let b := ostep XE.E X.o t (.register tok cl)
  if b.2 then ({ X with o := b.1, cm := X.cm ++ [m] }, true) else (X, false)

/-- A key minted (`ok`) with a token of a `client_credentials` family names the same client, with the same kind (as
`OAuth.baseIssued` hangs a key on its grant). -/
def ccMint (XE : XEnv) (X : XSt) (t : Time) (ok : Bool) : Ev → List CCF
  | .base (.mint tok _) =>
    if ok then
      match verify XE.E.H X.o.tok t tok XE.E.c.api with
      | some m =>
        match X.ccf.find? (fun c => decide (c.fam = m.family)) with
        | some c => [{ c with fam := X.o.tok.nextFam }]
        | none => []
      | none => []
    else []
  | _ => []

/-- The access row of `client_credentials`: a fresh family, the actor's user, the scopes, the one audience, the
access lifetime; no parent. -/
def ccRow (XE : XEnv) (X : XSt) (t : Time) (u : Uuid) (sc : List Scope) (a : Aud) (ba : Token) : Row :=
  mk XE.E.H .access ba X.o.tok.nextFam (userActor u) sc [a] (some (t + XE.E.c.accessTTL)) none

/-- `client_credentials` once the client authenticated and has an actor (RFC 6749 4.4.2, 4.4.3; the plan's grant):
a confidential row; the scopes asked, narrowed to the client's allowed ones, not empty (`invalid_scope`); a resource
`/authorize` would accept (`resOk`, else `invalid_target`); the token store's bounds (as `Tokens.stepLogin`). It writes
ONE access row and the family's client and kind (the client's ceiling): no refresh row, no grant, no code. -/
def ccIssue (XE : XEnv) (X : XSt) (t : Time) (m : CMeta) (cl : Client) (u : Uuid) (sc : List Scope) (a : Aud)
    (ba : Token) : XSt × Bool :=
  let sc' := sc.filter (· ∈ cl.allowed)
  let z := ccRow XE X t u sc' a ba
  if m.conf && !sc'.isEmpty && resOk XE X a && decide (a ∈ XE.E.c.auds) &&
      sc'.all (· ∈ XE.E.c.grant (userActor u)) && !has X.o.tok z.digest then
    ({ X with o := { X.o with tok := ⟨X.o.tok.rows ++ [z], X.o.tok.nextFam + 1⟩ },
              ccf := X.ccf ++ [⟨X.o.tok.nextFam, m.id, cl.ceil⟩] }, true)
  else (X, false)

/-- A refresh once its client checks passed: the absolute end of the family, then `Tokens`' refresh. -/
def refreshGo (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (r : Row) (conf : Bool) (tok ba br : Token) : XSt × Bool :=
  if !(w.noAbs || (infoOf X r.family).any fun i => decide (t < i.born + XE.abs)) then (X, false)
  else
    let b := ostep XE.E X.o t (.base (refEv conf tok ba br))
    ({ X with o := b.1 }, b.2)

/-- The families the client delete revokes (the Go's trigger `client_deleted`: every token row with the client's
`client_id`): its `client_credentials` families, the families issued through it, the families of its grants. -/
def delFams (X : XSt) (cid : Nat) : List Family :=
  ccFams X cid ++ viaFams X cid ++ (X.o.grants.filter fun g => decide (g.client = cid)).flatMap fun g => famsOf X.o g.id

/-- The grants after the client delete: every grant of the client revoked (the trigger's `UPDATE oauth_grants`). -/
def delGrants (cid : Nat) (gs : List Consent) : List Consent :=
  gs.map fun g => if g.client = cid then { g with revoked := true } else g

/-- `OAuth`'s state after the client delete. `deleteKeepsGrants` (a control) revokes the tokens only. -/
def delO (X : XSt) (cid : Nat) (t : Time) : OSt :=
  { X.o with tok := revokeFams X.o.tok (delFams X cid) t, grants := delGrants cid X.o.grants }

def delOW (w : XWeak) (X : XSt) (cid : Nat) (t : Time) : OSt :=
  if w.deleteKeepsGrants then { X.o with tok := revokeFams X.o.tok (ccFams X cid ++ viaFams X cid) t } else delO X cid t

/-- `OAuth`'s state after a deny: the request consumed. `denyKeeps` (a control) leaves it. -/
def denyOW (w : XWeak) (X : XSt) (rid : Nat) : OSt :=
  if w.denyKeeps then X.o else { X.o with reqs := X.o.reqs ++ [rid] }

/-- The record a consent of `u` for `cid` and scopes `sc` writes for resource `a` at kind `k`: the scopes stored FOR
that resource and the asked ones. -/
def recOf (X : XSt) (u : Uuid) (cid : Nat) (sc : List Scope) (k : PKind) (a : Aud) : CRec :=
  ⟨u, cid, a, storedFor X u cid a ∪ sc, k⟩

/-- The question inside the consent's transaction: the table at its `now()` allows the record of every resource
(`askLag`, `askNewOnly`: the controls). -/
def askOk (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (u : Uuid) (cid : Nat) (sc : List Scope) (k : PKind)
    (res : List Aud) : Bool :=
  res.all fun a => decide (XE.ask (t - w.askLag)
    (if w.askNewOnly then { recOf X u cid sc k a with scopes := sc } else recOf X u cid sc k a) = some true)

def xstepW (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) : XEv → XSt × Bool
  | .o e =>
    if gated e then (X, false)
    else
      let b := ostep XE.E X.o t e
      ({ X with o := b.1, info := X.info ++ loginInfo X t b.2 e, ccf := X.ccf ++ ccMint XE X t b.2 e }, b.2)
  | .registerOp tok cl conf tr res act =>
    match sess w XE X t tok with
    | some r =>
      if (w.anyOperator || decide (r.actor ∈ XE.ops)) &&
          (w.actorLoose || act.isNone || (conf && !decide (cl.ceil = .person))) then
        regRow XE X t tok cl ⟨cl.id, .static, conf, tr, if conf then res else none, act⟩
      else (X, false)
    | none => (X, false)
  | .registerApi tok cl =>
    match sess w XE X t tok with
    | some _ => regRow XE X t tok cl ⟨cl.id, .api, false, false, none, none⟩
    | none => (X, false)
  | .registerDyn tok cl =>
    match sess w XE X t tok with
    | some _ =>
      if w.dynPerson || !decide (cl.ceil = .person) then regRow XE X t tok cl ⟨cl.id, .dyn, false, false, none, none⟩
      else (X, false)
    | none => (X, false)
  | .setCeil tok cid k =>
    match sess w XE X t tok with
    | some _ =>
      if !w.dynPerson && decide (k = .person) && pinned X cid then (X, false)
      else
        let b := ostep XE.E X.o t (.setCeil tok cid k)
        ({ X with o := b.1 }, b.2)
    | none => (X, false)
  | .consent tok u gid cid sc res =>
    match sess w XE X t tok with
    | some r =>
      let b := ostep XE.E X.o t (.consent tok u gid cid sc)
      let k := Kinds.meet (ceilOf X cid) (rowKind X.o r)
      if b.2 && askOk w XE X t u cid sc k res then
        ({ X with o := b.1, gres := X.gres ++ res.map (fun a => ⟨gid, t, recOf X u cid sc k a⟩),
                  gkind := X.gkind ++ [(gid, k)] }, true)
      else (X, false)
    | none => (X, false)
  | .authorize q x =>
    match answerW w XE X t q x, sess w XE X t q.tok with
    | .code _, some r =>
      if !(w.pkceAny || !decide (q.meth = .none) || pkceOffOk X q.cid) then (X, false) else
      match infoOf X r.family with
      | some i =>
        ({ X with o := (stepAuthorize {} XE.E X.o t q).1, codeAt := X.codeAt ++ [(XE.E.H q.body, i.auth)] }, true)
      | none => (X, false)
    | _, _ => (X, false)
  | .redeem q cr =>
    if !(w.noClientAuth || authOk X q.cid cr) then ({ X with throttle := X.throttle ++ [q.cid] }, false)
    else
      let b := stepRedeem {} XE.E X.o t q
      if b.2 then
        match codeOf X.o (XE.E.H q.code) with
        | some k =>
          match codeAtOf X k.digest with
          | some a0 =>
            let f := X.o.tok.nextFam
            let a1 := if w.authTimeNow then t else a0
            let ah := XE.AH (if w.atFromRefresh then pre .refresh ++ q.br else pre .access ++ q.ba)
            ({ X with
                o := b.1
                info := X.info ++ [⟨f, t, a1⟩]
                idt := X.idt ++ [⟨f, k.user, k.client, k.nonce, a1, ah⟩] }, true)
          | none => (X, false)
        | none => (X, false)
      else ({ X with o := b.1 }, false)
  | .refresh cid cr tok ba br =>
    match cid with
    | some c =>
      if !(w.noClientAuth || authOk X c cr) then ({ X with throttle := X.throttle ++ [c] }, false)
      else
        match lookup X.o.tok (XE.E.H tok) with
        | none => (X, false)
        | some r =>
          match famOf X r.family with
          | some m =>
            if !(w.noClientBind || decide (c = m.via)) then (X, false)
            else if !(w.noOffline || decide (XE.offline ∈ r.scopes)) then (X, false)
            else refreshGo w XE X t r (cmConf X c) tok ba br
          | none => (X, false)
    | none =>
      match lookup X.o.tok (XE.E.H tok) with
      | none => (X, false)
      | some r =>
        match famOf X r.family with
        | none => refreshGo w XE X t r false tok ba br
        | some _ => (X, false)
  | .disconnect tok gid =>
    match sess w XE X t tok, grantOf X.o gid with
    | some r, some g =>
      if w.anyOwner || decide (r.actor = userActor g.user) then
        ({ X with o := (ostep XE.E X.o t (.unconsent gid)).1 }, true)
      else (X, false)
    | _, _ => (X, false)
  | .revokeOp tok gid =>
    match sess w XE X t tok, grantOf X.o gid with
    | some r, some _ =>
      if w.anyOperator || decide (r.actor ∈ XE.ops) then
        ({ X with o := (ostep XE.E X.o t (.unconsent gid)).1 }, true)
      else (X, false)
    | _, _ => (X, false)
  | .cc cid cr sc a ba =>
    if !authOk X cid cr then ({ X with throttle := X.throttle ++ [cid] }, false)
    else
      match X.cm.find? (fun m => decide (m.id = cid)), clientOf X.o cid with
      | some m, some cl =>
        match m.actor with
        | some u => ccIssue XE X t m cl u sc a ba
        | none => (X, false)
      | _, _ => (X, false)
  | .deleteClient tok cid =>
    match sess w XE X t tok with
    | some r =>
      if w.anyOperator || decide (r.actor ∈ XE.ops) then
        ({ X with o := delOW w X cid t, cm := X.cm.filter fun m => !decide (m.id = cid) }, true)
      else (X, false)
    | none => (X, false)
  | .deny tok rid =>
    match sess w XE X t tok with
    | some _ => ({ X with o := denyOW w X rid }, true)
    | none => (X, false)
  | .docChanged cid => if isDyn X cid then ({ X with o := delOW w X cid t }, true) else (X, false)
  | .setTrust tok cid =>
    match sess w XE X t tok with
    | some r =>
      if (w.anyOperator || decide (r.actor ∈ XE.ops)) && X.cm.any (fun m => decide (m.id = cid)) then
        ({ X with tby := (cid, r.actor) :: X.tby }, true)
      else (X, false)
    | none => (X, false)

def answer := answerW {}
def xstep (XE : XEnv) := xstepW {} XE

def xrunW (w : XWeak) (XE : XEnv) : XSt → List (Time × XEv) → XSt
  | s, [] => s
  | s, (t, e) :: es => xrunW w XE (xstepW w XE s t e).1 es

def xrun (XE : XEnv) := xrunW {} XE

def x0 : XSt := ⟨ost0, [], [], [], [], [], [], [], [], []⟩

/-- RFC 7662: the caller is a client authenticated with its secret whose row names a resource; the token is
active iff it verifies at that resource (one `Tokens.verify`, the Verifier's answer). Any other caller learns `false`.
`noIntrospectAuth` (a control) drops the client authentication. -/
def introspectW (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (cid : Nat) (cr : Cred) (tok : Token) : Bool :=
  match resOf X cid with
  | some a => (w.noIntrospectAuth || authOk X cid cr) && (verify XE.E.H X.o.tok t tok a).isSome
  | none => false

def introspect := introspectW {}

/-! ## The routes are `OAuth` steps: every `OAuth` law holds of every reachable state -/

theorem regRow_cases (XE : XEnv) (X : XSt) (t : Time) (tok : Token) (cl : Client) (m : CMeta) :
    regRow XE X t tok cl m = (X, false) ∨
      ∃ s', ostep XE.E X.o t (.register tok cl) = (s', true) ∧ regRow XE X t tok cl m = ({ X with o := s', cm := X.cm ++ [m] }, true) := by
  unfold regRow
  rcases hb : ostep XE.E X.o t (.register tok cl) with ⟨s', b⟩
  cases b
  · exact .inl rfl
  · exact .inr ⟨s', rfl, rfl⟩

theorem refreshGo_o (w : XWeak) (XE : XEnv) (X : XSt) (t : Time) (r : Row) (conf : Bool) (tok ba br : Token) :
    (refreshGo w XE X t r conf tok ba br).1.o = X.o ∨
      (refreshGo w XE X t r conf tok ba br).1.o = (ostep XE.E X.o t (.base (refEv conf tok ba br))).1 := by
  unfold refreshGo
  split
  · exact .inl rfl
  · exact .inr rfl

/-- What a route other than `client_credentials` and the client delete does to `OAuth`'s state: nothing, or one
`OAuth` event; never `unconsent` except the two revoke routes. -/
theorem xstep_o_oauth (XE : XEnv) (X : XSt) (t : Time) (e : XEv) (hc : ∀ cid cr sc a ba, e ≠ .cc cid cr sc a ba)
    (hd : ∀ tok cid, e ≠ .deleteClient tok cid) (hn : ∀ tok rid, e ≠ .deny tok rid) (hdc : ∀ cid, e ≠ .docChanged cid) :
    (xstep XE X t e).1.o = X.o ∨ ∃ e', (xstep XE X t e).1.o = (ostep XE.E X.o t e').1 ∧
      ((∀ g, e' ≠ .unconsent g) ∨ ∃ tok gid, e' = .unconsent gid ∧ (e = .disconnect tok gid ∨ e = .revokeOp tok gid)) := by
  have reg : ∀ tok cl m, (regRow XE X t tok cl m).1.o = X.o ∨ ∃ e', (regRow XE X t tok cl m).1.o =
      (ostep XE.E X.o t e').1 ∧ ((∀ g, e' ≠ .unconsent g) ∨ ∃ tok gid, e' = .unconsent gid ∧
        (e = .disconnect tok gid ∨ e = .revokeOp tok gid)) := by
    intro tok cl m
    rcases regRow_cases XE X t tok cl m with h | ⟨s', hs, h⟩
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr ⟨.register tok cl, by rw [hs], .inl (by intro g; simp)⟩
  have go : ∀ r conf tok ba br, (refreshGo {} XE X t r conf tok ba br).1.o = X.o ∨ ∃ e', (refreshGo {} XE X t r conf tok ba br).1.o =
      (ostep XE.E X.o t e').1 ∧ ((∀ g, e' ≠ .unconsent g) ∨ ∃ tok gid, e' = .unconsent gid ∧
        (e = .disconnect tok gid ∨ e = .revokeOp tok gid)) := by
    intro r conf tok ba br
    rcases refreshGo_o {} XE X t r conf tok ba br with h | h
    · exact .inl h
    · exact .inr ⟨_, h, .inl (by intro g; simp)⟩
  cases e with
  | setTrust tok cid =>
    simp only [xstep, xstepW]
    repeat' split
    all_goals exact .inl rfl
  | cc cid cr sc a ba => exact absurd rfl (hc cid cr sc a ba)
  | deleteClient tok cid => exact absurd rfl (hd tok cid)
  | deny tok rid => exact absurd rfl (hn tok rid)
  | docChanged cid => exact absurd rfl (hdc cid)
  | o e =>
    simp only [xstep, xstepW]
    split
    · exact .inl rfl
    · rename_i hg
      refine .inr ⟨e, rfl, .inl ?_⟩
      rintro g rfl; simp [gated] at hg
  | registerOp tok cl conf tr res act =>
    simp only [xstep, xstepW]
    split
    · split
      · exact reg _ _ _
      · exact .inl rfl
    · exact .inl rfl
  | registerApi tok cl =>
    simp only [xstep, xstepW]
    split
    · exact reg _ _ _
    · exact .inl rfl
  | registerDyn tok cl =>
    simp only [xstep, xstepW]
    split
    · split
      · exact reg _ _ _
      · exact .inl rfl
    · exact .inl rfl
  | setCeil tok cid k =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inl rfl
      · exact .inr ⟨.setCeil tok cid k, rfl, .inl (by intro g; simp)⟩
    · exact .inl rfl
  | consent tok u gid cid sc res =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inr ⟨.consent tok u gid cid sc, rfl, .inl (by intro g; simp)⟩
      · exact .inl rfl
    · exact .inl rfl
  | authorize q x =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inl rfl
      · split
        · exact .inr ⟨.authorize q, rfl, .inl (by intro g; simp)⟩
        · exact .inl rfl
    · exact .inl rfl
  | redeem q cr =>
    simp only [xstep, xstepW]
    split
    · exact .inl rfl
    · split
      · split
        · split
          · exact .inr ⟨.redeem q, rfl, .inl (by intro g; simp)⟩
          · exact .inl rfl
        · exact .inl rfl
      · exact .inr ⟨.redeem q, rfl, .inl (by intro g; simp)⟩
  | refresh cid cr tok ba br =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · split
          · split
            · exact .inl rfl
            · split
              · exact .inl rfl
              · exact go _ _ _ _ _
          · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact go _ _ _ _ _
        · exact .inl rfl
  | disconnect tok gid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inr ⟨.unconsent gid, rfl, .inr ⟨tok, gid, rfl, .inl rfl⟩⟩
      · exact .inl rfl
    · exact .inl rfl
  | revokeOp tok gid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact .inr ⟨.unconsent gid, rfl, .inr ⟨tok, gid, rfl, .inr rfl⟩⟩
      · exact .inl rfl
    · exact .inl rfl

/-- What `client_credentials` does to `OAuth`'s state: nothing, or one new row in the token store (a `Tokens` move:
a fresh family, bounded, shaped). -/
theorem ccIssue_o (XE : XEnv) (X : XSt) (t : Time) (m : CMeta) (cl : Client) (u : Uuid) (sc : List Scope) (a : Aud)
    (ba : Token) : (ccIssue XE X t m cl u sc a ba).1.o = X.o ∨
      ∃ s', (ccIssue XE X t m cl u sc a ba).1.o = { X.o with tok := s' } ∧ Moves XE.E.c XE.E.H X.o.tok s' := by
  unfold ccIssue
  dsimp only
  split
  · rename_i h
    refine .inr ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, ha⟩, hg⟩, hn⟩ := h
    refine Moves.add _ ?_ (by simp) ?_ (by simp)
    · intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      refine ⟨rfl, rfl, rfl, ⟨ba, rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
      · simp only [ccRow, mk] at hx ⊢; exact hg x hx
      · simp only [ccRow, mk, List.mem_singleton] at hx; subst hx; exact ha
    · intro z hz w hw
      simp only [List.mem_singleton] at hz
      subst hz
      exact has_false.1 hn w hw
  · exact .inl rfl

/-- A subset of the families a revoke names is dead after it. -/
theorem dead_revokeFams_sub {fs gs : List Family} {s : St} (t : Time) (hf : ∀ f ∈ fs, f < s.nextFam)
    (hsub : ∀ f ∈ fs, f ∈ gs) : Dead fs (revokeFams s gs t) := by
  refine ⟨hf, fun z hz hzf => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  rw [(keeps_revokeIn gs t).family] at hzf
  unfold revokeIn
  split
  · rfl
  · rename_i h
    cases hw' : w.revoked with
    | none => exact absurd ⟨hsub _ hzf, hw'⟩ h
    | some _ => rfl

theorem delGrants_ids (cid : Nat) (gs : List Consent) : (delGrants cid gs).map (·.id) = gs.map (·.id) := by
  unfold delGrants; rw [List.map_map]; congr 1; funext g; by_cases h : g.client = cid <;> simp [h]

/-- The client delete keeps `OAuth`'s invariant and moves the token store by a `Tokens` move. -/
theorem delO_ok (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) (cid : Nat) (t : Time) :
    OInv XE.E (delO X cid t) ∧ Moves XE.E.c XE.E.H X.o.tok (delO X cid t).tok := by
  have m : Moves XE.E.c XE.E.H X.o.tok (revokeFams X.o.tok (delFams X cid) t) := .touch _ (keeps_revokeIn _ t)
  have h0 := oinv_tok (s' := { X.o with tok := revokeFams X.o.tok (delFams X cid) t }) hs m rfl rfl rfl rfl rfl
  refine ⟨⟨h0.tok, h0.s256, h0.cnd, h0.rids, h0.ridReq, h0.metaCode, h0.usedFam, h0.voidUnused, h0.mnd, h0.metaFam,
    h0.ceil, ?_, ?_⟩, m⟩
  · change ((delGrants cid X.o.grants).map (·.id)).Nodup
    rw [delGrants_ids]; exact hs.gnd
  · intro g hg hr
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    change Dead (famsOf X.o (if g0.client = cid then { g0 with revoked := true } else g0).id) _
    by_cases hc : g0.client = cid
    · simp only [hc, ite_true]
      refine dead_revokeFams_sub t (famsOf_lt hs g0.id) fun f hf => ?_
      simp only [delFams, List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      exact .inr ⟨g0, ⟨hg0, hc⟩, hf⟩
    · simp only [hc, ite_false] at hr ⊢
      exact (dead_moves (hs.grantDead g0 hg0 hr) m).1

/-- A deny keeps `OAuth`'s invariant: only the consumed requests grow. -/
theorem deny_ok {E : Env} {s : OSt} (hs : OInv E s) (rid : Nat) : OInv E { s with reqs := s.reqs ++ [rid] } :=
  ⟨hs.tok, hs.s256, hs.cnd, hs.rids, fun k hk => List.mem_append_left _ (hs.ridReq k hk), hs.metaCode, hs.usedFam,
    hs.voidUnused, hs.mnd, hs.metaFam, hs.ceil, hs.gnd, hs.grantDead⟩

/-- What a route does to `OAuth`'s state: nothing, one `OAuth` event (never `unconsent` except the two revoke
routes), a `Tokens` move of the token store alone (`client_credentials` adds one row), the client delete (`delO`:
its families revoked, its grants revoked), or a deny (the request consumed). -/
theorem xstep_o (XE : XEnv) (X : XSt) (t : Time) (e : XEv) :
    (xstep XE X t e).1.o = X.o ∨ (∃ e', (xstep XE X t e).1.o = (ostep XE.E X.o t e').1 ∧
      ((∀ g, e' ≠ .unconsent g) ∨ ∃ tok gid, e' = .unconsent gid ∧ (e = .disconnect tok gid ∨ e = .revokeOp tok gid))) ∨
      (∃ s', (xstep XE X t e).1.o = { X.o with tok := s' } ∧ Moves XE.E.c XE.E.H X.o.tok s') ∨
      (∃ cid, ((∃ tok, e = .deleteClient tok cid) ∨ e = .docChanged cid) ∧ (xstep XE X t e).1.o = delO X cid t) ∨
      (∃ tok rid, e = .deny tok rid ∧ (xstep XE X t e).1.o = { X.o with reqs := X.o.reqs ++ [rid] }) := by
  by_cases hc : ∃ cid cr sc a ba, e = .cc cid cr sc a ba
  · obtain ⟨cid, cr, sc, a, ba, rfl⟩ := hc
    simp only [xstep, xstepW]
    split
    · exact .inl rfl
    · split
      · split
        · rcases ccIssue_o XE X t _ _ _ sc a ba with h | h
          · exact .inl h
          · exact .inr (.inr (.inl h))
        · exact .inl rfl
      · exact .inl rfl
  by_cases hd : ∃ tok cid, e = .deleteClient tok cid
  · obtain ⟨tok, cid, rfl⟩ := hd
    simp only [xstep, xstepW]
    split
    · split
      · exact .inr (.inr (.inr (.inl ⟨cid, .inl ⟨tok, rfl⟩, rfl⟩)))
      · exact .inl rfl
    · exact .inl rfl
  by_cases hdc : ∃ cid, e = .docChanged cid
  · obtain ⟨cid, rfl⟩ := hdc
    simp only [xstep, xstepW]
    split
    · exact .inr (.inr (.inr (.inl ⟨cid, .inr rfl, rfl⟩)))
    · exact .inl rfl
  by_cases hn : ∃ tok rid, e = .deny tok rid
  · obtain ⟨tok, rid, rfl⟩ := hn
    simp only [xstep, xstepW]
    split
    · exact .inr (.inr (.inr (.inr ⟨tok, rid, rfl, rfl⟩)))
    · exact .inl rfl
  simp only [not_exists] at hc hd hn hdc
  rcases xstep_o_oauth XE X t e hc hd hn hdc with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- Every route keeps `OAuth`'s invariant and moves the token store by one of `Tokens`' moves. -/
theorem xstep_ok (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) (t : Time) (e : XEv) :
    OInv XE.E (xstep XE X t e).1.o ∧ Moves XE.E.c XE.E.H X.o.tok (xstep XE X t e).1.o.tok := by
  rcases xstep_o XE X t e with h | ⟨e', h, -⟩ | ⟨s', h, m⟩ | ⟨cid, -, h⟩ | ⟨tok, rid, -, h⟩
  · rw [h]; exact ⟨hs, .same⟩
  · rw [h]; exact ⟨(ostep_ok hs t e').1, (ostep_ok hs t e').2.1⟩
  · rw [h]; exact ⟨oinv_tok hs m rfl rfl rfl rfl rfl, m⟩
  · rw [h]; exact delO_ok XE hs cid t
  · rw [h]; exact ⟨deny_ok hs rid, .same⟩

theorem xoinv_run (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) (xs : List (Time × XEv)) :
    OInv XE.E (xrun XE X xs).o := by
  induction xs generalizing X with
  | nil => exact hs
  | cons te xs ih => exact ih (xstep_ok XE hs te.1 te.2).1

/-- `OAuth`'s invariant over the routes, the bridge for every law of `OAuth` (`code_once`, `code_bound`,
`consent_bounded`, ...): `client_credentials` and the client delete are not `OAuth` events, but they move the token
store alone, by `Tokens`' moves. -/
theorem xoinv (XE : XEnv) (xs : List (Time × XEv)) : OInv XE.E (xrun XE x0 xs).o :=
  xoinv_run XE (oinv_st0 XE.E) xs

/-- Dead families stay dead over any later routes. -/
theorem xrun_dead (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) {fs : List Family} (hd : Dead fs X.o.tok)
    (xs : List (Time × XEv)) : Dead fs (xrun XE X xs).o.tok := by
  induction xs generalizing X with
  | nil => exact hd
  | cons te xs ih =>
    have k := xstep_ok XE hs te.1 te.2
    exact ih k.1 (dead_moves hd k.2).1

theorem dead_verify {H : Token → Digest} {fs : List Family} {s : St} (hd : Dead fs s) {t : Time} {tok : Token}
    {a : Aud} {r : Row} (h : verify H s t tok a = some r) : r.family ∉ fs := by
  intro hf
  obtain ⟨hr, -, hal, -⟩ := verify_some h
  have := hd.2 r hr hf
  simp [alive, Option.isSome_iff_ne_none] at hal this
  exact this hal.1

/-- A property of `OAuth`'s state kept by every `OAuth` step and by every `Tokens` move of the token store alone is
kept by every run of the routes (the bridge for `OAuth`'s laws "after any later events"). -/
theorem xrun_keeps (XE : XEnv) (P : OSt → Prop)
    (ho : ∀ s t e, OInv XE.E s → P s → P (ostep XE.E s t e).1)
    (ht : ∀ (s : OSt) s', OInv XE.E s → Moves XE.E.c XE.E.H s.tok s' → P s → P { s with tok := s' })
    (hdl : ∀ (Y : XSt) cid t, OInv XE.E Y.o → P Y.o → P (delO Y cid t))
    (hdn : ∀ (s : OSt) rid, OInv XE.E s → P s → P { s with reqs := s.reqs ++ [rid] })
    {X : XSt} (hs : OInv XE.E X.o) (hp : P X.o) (xs : List (Time × XEv)) : P (xrun XE X xs).o := by
  induction xs generalizing X with
  | nil => exact hp
  | cons te xs ih =>
    refine ih (xstep_ok XE hs te.1 te.2).1 ?_
    show P (xstep XE X te.1 te.2).1.o
    rcases xstep_o XE X te.1 te.2 with h | ⟨e', h, -⟩ | ⟨s', h, m⟩ | ⟨cid, -, h⟩ | ⟨tok, rid, -, h⟩
    · rw [h]; exact hp
    · rw [h]; exact ho _ _ _ hs hp
    · rw [h]; exact ht _ _ hs m hp
    · rw [h]; exact hdl _ _ _ hs hp
    · rw [h]; exact hdn _ _ hs hp

/-- A token store revoked by a route (the families `fs`, older than the next one) is refused for them after any later
routes (`OAuth.o_dead_row_refused` over the routes). -/
theorem x_revoked_refused (XE : XEnv) {X X' : XSt} (hs' : OInv XE.E X'.o) {fs : List Family} {t : Time}
    (hf : ∀ f ∈ fs, f < X.o.tok.nextFam) (ht : X'.o.tok = revokeFams X.o.tok fs t) (xs : List (Time × XEv)) :
    ∀ t' tok a r, verify XE.E.H (xrun XE X' xs).o.tok t' tok a = some r → r.family ∉ fs := by
  have hd : Dead fs X'.o.tok := by rw [ht]; exact dead_revokeFams t hf
  exact fun t' tok a r hv => dead_verify (xrun_dead XE hs' hd xs) hv

/-- A revoked grant stays revoked and no family is hung on it, over any routes. -/
theorem x_grant_frozen (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) {gid : Nat} {g : Consent} (hg : g ∈ X.o.grants)
    (hgi : g.id = gid) (hr : g.revoked = true) (xs : List (Time × XEv)) :
    (∃ g' ∈ (xrun XE X xs).o.grants, g'.id = gid ∧ g'.revoked = true) ∧
      famsOf (xrun XE X xs).o gid = famsOf X.o gid := by
  refine xrun_keeps XE (fun s => (∃ g' ∈ s.grants, g'.id = gid ∧ g'.revoked = true) ∧ famsOf s gid = famsOf X.o gid)
    ?_ ?_ ?_ ?_ hs ⟨⟨g, hg, hgi, hr⟩, rfl⟩ xs
  · rintro s t e hs1 ⟨⟨g1, hg1, hi1, hr1⟩, hf⟩
    obtain ⟨-, -, hA, hB, -⟩ := ostep_ok hs1 t e
    obtain ⟨g2, hg2, hi2, hr2⟩ := hA g1 hg1
    refine ⟨⟨g2, hg2, hi2.trans hi1, hr2 hr1⟩, ?_⟩
    rcases hB with hi | ⟨m, hi, hm⟩
    · rw [← hf]; simp only [famsOf, hi]
    · have hmg : m.grant ≠ gid := fun h => by
        have := hm g1 hg1 (hi1.trans h.symm); simp [hr1] at this
      rw [← hf]; simp [famsOf, hi, List.filter_append, hmg]
  · intro s s' _ _ h; exact h
  · rintro Y cid t _ ⟨⟨g1, hg1, hi1, hr1⟩, hf⟩
    refine ⟨⟨_, List.mem_map_of_mem hg1, ?_, ?_⟩, hf⟩
    · by_cases hc : g1.client = cid <;> simp [hc, hi1]
    · by_cases hc : g1.client = cid <;> simp [hc, hr1]
  · intro s rid _ h; exact h

/-- `OAuth.grant_revoke_kills` over the routes (RFC 7009 2, ASVS V10.4.9, OAuth 2.1 4.3.1): after a route revoked
grant `gid` (the person's disconnect, the operator's revoke), no token of a family hung on it verifies, and no family
is hung on it again, after any later routes. -/
theorem x_grant_revoke_kills {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {gid : Nat} {g : Consent}
    (hg : grantOf X.o gid = some g) (hX : X'.o = (ostep XE.E X.o t (.unconsent gid)).1) (xs : List (Time × XEv)) :
    (∀ t' tok a r, verify XE.E.H (xrun XE X' xs).o.tok t' tok a = some r → r.family ∉ famsOf (xrun XE X' xs).o gid) ∧
      famsOf (xrun XE X' xs).o gid = famsOf X.o gid := by
  have hu : (ostep XE.E X.o t (.unconsent gid)).1 = { revokeO X.o (famsOf X.o gid) t with
      grants := X.o.grants.map (revokeG gid) } := by simp only [ostep, ostepW, hg]
  have hs' : OInv XE.E X'.o := hX ▸ (ostep_ok hs t (.unconsent gid)).1
  obtain ⟨hgm, hgi⟩ := grantOf_some hg
  have hr : revokeG gid g ∈ X'.o.grants := by rw [hX, hu]; exact List.mem_map_of_mem hgm
  have hf0 : famsOf X'.o gid = famsOf X.o gid := by rw [hX, hu]; rfl
  obtain ⟨-, hf⟩ := x_grant_frozen XE hs' hr (by rw [revokeG_id, hgi]) (by simp [revokeG, hgi]) xs
  rw [hf, hf0]
  exact ⟨x_revoked_refused XE hs' (famsOf_lt hs gid) (by rw [hX, hu]; rfl) xs, rfl⟩

/-- `OAuth.o_revocation_monotone` over the routes (RFC 7009 2, ASVS V7.4.1): after a token's revocation its family
never verifies again, after any later routes. -/
theorem x_revoke_kills {XE : XEnv} {X : XSt} (hs : OInv XE.E X.o) {t : Time} {tok : Token} {r : Row}
    (hl : lookup X.o.tok (XE.E.H tok) = some r) (xs : List (Time × XEv)) :
    ∀ t' tok' a r', verify XE.E.H (xrun XE (xstep XE X t (.o (.base (.revoke tok)))).1 xs).o.tok t' tok' a = some r' →
      r'.family ≠ r.family := by
  have ht : (xstep XE X t (.o (.base (.revoke tok)))).1.o.tok = revokeFams X.o.tok [r.family] t := by
    simp [xstep, xstepW, gated, ostep, ostepW, baseStep, Tokens.step, hl]
  have hrf : r.family < X.o.tok.nextFam := hs.tok.fam r (List.mem_of_find?_eq_some hl)
  intro t' tok' a r' hv he
  exact x_revoked_refused XE (X := X) (xstep_ok XE hs t _).1 (by simpa using hrf) ht xs t' tok' a r' hv (by simp [he])

/-- `OAuth.code_reuse_revokes` over the routes (RFC 6749 4.1.2, RFC 9700 4.2.4): a second redemption of a used code
by its authenticated client revokes the family the code issued, for good. -/
theorem x_code_reuse_revokes {XE : XEnv} {X : XSt} (hs : OInv XE.E X.o) {t u : Time} {q : RedeemReq} {cr : Cred}
    {k : Code} (ha : authOk X q.cid cr = true) (hk : codeOf X.o (XE.E.H q.code) = some k) (hc : k.client = q.cid)
    (hr : k.redirect = q.redirect) (hv : verOk XE.E.S k q.verifier = true) (hu : k.used = some u)
    (xs : List (Time × XEv)) :
    ∃ m ∈ X.o.issued, m.code = some k.digest ∧ (xstep XE X t (.redeem q cr)).1.o = revokeO X.o [m.fam] t ∧
      ∀ t' tok a r, verify XE.E.H (xrun XE (xstep XE X t (.redeem q cr)).1 xs).o.tok t' tok a = some r →
        r.family ≠ m.fam := by
  obtain ⟨m, hm, hmc, hst, -⟩ := code_reuse_revokes (t := t) hs hk hc hr hv hu
  have hX : (xstep XE X t (.redeem q cr)).1.o = revokeO X.o [m.fam] t := by
    simp [xstep, xstepW, ha, hst]
  refine ⟨m, hm, hmc, hX, fun t' tok a r hvr he => ?_⟩
  exact x_revoked_refused XE (X := X) (fs := [m.fam]) (xstep_ok XE hs t _).1 (by simpa using hs.metaFam m hm)
    (by rw [hX]; rfl) xs
    t' tok a r hvr (by simp [he])

/-- `code_once` carried: in every reachable state of the routes, a code is the origin of at most one family. -/
theorem x_code_once (XE : XEnv) (xs : List (Time × XEv)) (cd : Digest) :
    ((xrun XE x0 xs).o.issued.filterMap (·.code)).count cd ≤ 1 :=
  List.nodup_iff_count_le_one.1 (xoinv XE xs).mnd cd

/-! ## Lemmas -/

theorem sess_spec {w : XWeak} {XE : XEnv} {X : XSt} {t : Time} {tok : Token} {r : Row}
    (h : sess w XE X t tok = some r) :
    session XE.E X.o t tok = some r ∧ (w.connectorSession = true ∨ famOf X r.family = none) := by
  unfold sess at h
  split at h
  · rename_i r' hr
    split_ifs at h with hc
    · cases h
      refine ⟨hr, ?_⟩
      exact (by simpa [Bool.or_eq_true, Option.isNone_iff_eq_none] using hc :
        w.connectorSession = true ∨ (famOf X r.family = none ∧ isCC X r.family = false)).imp id And.left
  · cases h

theorem login_access_row {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {u : Uuid} {sc : List Scope}
    {au : List Aud} {ba br : Token} (h : stepLogin c H s t u sc au ba br = (s', true)) :
    ∃ z ∈ s'.rows, z.digest = H (pre .access ++ ba) ∧ z.family = s.nextFam ∧ z.kind = .access ∧
      z.actor = userActor u := by
  unfold stepLogin at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨mk H .access ba s.nextFam (userActor u) sc au (some (t + c.accessTTL)) none, by simp, rfl, rfl, rfl, rfl⟩
  · simp at h

theorem ostep_clients {E : Env} {s : OSt} {t : Time} {e : Ev} (h1 : ∀ tok cl, e ≠ .register tok cl)
    (h2 : ∀ tok cid k, e ≠ .setCeil tok cid k) : (ostep E s t e).1.clients = s.clients := by
  cases e with
  | base e => rfl
  | register tok cl => exact absurd rfl (h1 tok cl)
  | setCeil tok cid k => exact absurd rfl (h2 tok cid k)
  | consent tok u gid cid sc =>
    simp only [ostep, ostepW]
    split
    · split <;> rfl
    · rfl
  | authorize q =>
    simp only [ostep, ostepW, stepAuthorize]
    split
    · split <;> rfl
    · rfl
  | redeem q =>
    change (stepRedeem {} E s t q).1.clients = s.clients
    rcases hr : stepRedeem {} E s t q with ⟨s', b⟩
    rcases redeem_cases hr with ⟨rfl, -⟩ | ⟨fs, rfl, -⟩ | ⟨-, k, -, -, -, -, -, -, -, hi⟩
    · rfl
    · rfl
    · exact (issue_spec hi).choose_spec.choose_spec.2.2.2.2.2.1
  | unconsent gid =>
    simp only [ostep, ostepW]
    split <;> rfl

/-- `OAuth`'s events other than `unconsent` never revoke a grant: every revoked grant after was there before. -/
theorem ostep_grants {E : Env} {s : OSt} {t : Time} {e : Ev} (he : ∀ g, e ≠ .unconsent g) :
    ∀ g ∈ (ostep E s t e).1.grants, g.revoked = true → g ∈ s.grants := by
  cases e with
  | base e => exact fun g hg _ => hg
  | register tok cl =>
    simp only [ostep, ostepW]
    split
    · split_ifs
      · exact fun g hg _ => hg
      · exact fun g hg _ => hg
    · exact fun g hg _ => hg
  | setCeil tok cid k =>
    simp only [ostep, ostepW]
    split
    · split_ifs
      · exact fun g hg _ => hg
      · exact fun g hg _ => hg
    · exact fun g hg _ => hg
  | consent tok u gid cid sc =>
    simp only [ostep, ostepW]
    split
    · split_ifs
      · intro g hg hr
        rcases List.mem_append.1 hg with hg | hg
        · exact hg
        · simp only [List.mem_singleton] at hg; subst hg; simp at hr
      · exact fun g hg _ => hg
    · exact fun g hg _ => hg
  | authorize q =>
    simp only [ostep, ostepW, stepAuthorize]
    split
    · split_ifs
      · exact fun g hg _ => hg
      · exact fun g hg _ => hg
    · exact fun g hg _ => hg
  | redeem q =>
    change ∀ g ∈ (stepRedeem {} E s t q).1.grants, g.revoked = true → g ∈ s.grants
    rcases hr : stepRedeem {} E s t q with ⟨s', b⟩
    rcases redeem_cases hr with ⟨rfl, -⟩ | ⟨fs, rfl, -⟩ | ⟨-, k, -, -, -, -, -, -, -, hi⟩
    · exact fun g hg _ => hg
    · exact fun g hg _ => hg
    · rw [(issue_spec hi).choose_spec.choose_spec.2.2.2.2.2.2.1]
      exact fun g hg _ => hg
  | unconsent gid => exact absurd rfl (he gid)

theorem register_spec {E : Env} {s s' : OSt} {t : Time} {tok : Token} {cl : Client}
    (h : ostep E s t (.register tok cl) = (s', true)) :
    ∃ c', s'.clients = s.clients ++ [c'] ∧ c'.id = cl.id ∧ c'.ceil = cl.ceil ∧
      ∀ y ∈ s.clients, y.id ≠ cl.id := by
  simp only [ostep, ostepW] at h
  split at h
  · split_ifs at h with hc
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hc
      exact ⟨_, rfl, rfl, rfl, hc.2⟩
    · simp at h
  · simp at h

theorem setCeil_clients {E : Env} {s : OSt} {t : Time} {tok : Token} {cid : Nat} {k : PKind} :
    ∀ y ∈ (ostep E s t (.setCeil tok cid k)).1.clients, y ∈ s.clients ∨ (y.id = cid ∧ y.ceil = k) := by
  simp only [ostep, ostepW]
  split
  · rename_i r x _ hx
    split_ifs
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      split_ifs with e
      · exact .inr ⟨(clientOf_some hx).2, rfl⟩
      · exact .inl hz
    · exact fun y hy => .inl hy
  · exact fun y hy => .inl hy

/-! ## Law S1: a redirect goes to a registered address, and only after authentication -/

/-- Law S1, RFC 6749 3.1.2.3, 3.1.2.4, 4.1.2.1; RFC 9700 2.1 (exact matching, no open redirector) and 4.11.2;
OAuth 2.1 4.1.2.1, 7.13.2; OIDC Core 3.1.2.1 (`redirect_uri`), 3.1.2.6; MCP auth sec-13, sec-15; ASVS V10.4.1:
"`/authorize` redirects only to an address registered for the client, compared by equality, and only once the user is
authenticated in a browser session (a login family, never a connector's token), or for a client the operator made
(`static`, `static_only_by_operator`) or marked trusted (`trusted_is_operator`)". -/
theorem redirect_registered {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u ∨ answer XE X t q x = .err u) :
    ∃ cl, clientOf X.o q.cid = some cl ∧ u = q.redirect ∧ q.redirect ∈ cl.redirects ∧
      ((sess {} XE X t q.tok).isSome = true ∨ isStatic X q.cid = true ∨ isTrusted X q.cid = true) := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl] at h
  · refine ⟨cl, rfl, ?_⟩
    rcases hs : sess {} XE X t q.tok with _ | r
    · simp only [answer, answerW, reqErrW, hcl, hs] at h
      split_ifs at h <;> simp_all
    · simp only [answer, answerW, reqErrW, hcl, hs] at h
      split_ifs at h <;> simp_all

/-- Law S1 (RFC 6749 4.1.2.1, OIDC Core 3.1.2.6): an error answered to a request that is not a
`prompt=none` alone (so a request error: `prompt=none` with another value, a resource not accepted) is redirected only
to the request's address, registered for the client (exact equality), only with a browser session, and only for a
client the operator made or trusted. -/
theorem request_error_redirect {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .err u) (hr : x.pNone = false ∨ x.pOther = true ∨ x.reqErr = true) :
    ∃ cl, clientOf X.o q.cid = some cl ∧ u = q.redirect ∧ q.redirect ∈ cl.redirects ∧
      (sess {} XE X t q.tok).isSome = true ∧ (isStatic X q.cid = true ∨ isTrusted X q.cid = true) := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl] at h
  · refine ⟨cl, rfl, ?_⟩
    rcases hs : sess {} XE X t q.tok with _ | r
    · simp only [answer, answerW, reqErrW, hcl, hs] at h
      split_ifs at h <;> simp_all
    · simp only [answer, answerW, reqErrW, hcl, hs] at h
      split_ifs at h <;> simp_all

/-- Law S1 (OIDC Core 3.1.2.6 "Unless the Redirection URI is invalid, the Authorization Server returns
the Client to the Redirection URI ... with the appropriate error", RFC 9700 4.11.2 "MUST always authenticate the user
first"): a request error of a client the operator made or trusted, at its registered address, not `prompt=none`, is
the login page while nobody is signed in, and the error at the address once a browser session is there (after the
login, the same stored request). -/
theorem request_error_after_login {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {cl : Client}
    (hc : clientOf X.o q.cid = some cl) (hr : q.redirect ∈ cl.redirects)
    (hop : isStatic X q.cid = true ∨ isTrusted X q.cid = true) (he : x.reqErr = true) (hn : x.pNone = false) :
    answer XE X t q x = if (sess {} XE X t q.tok).isSome then .err q.redirect else .login := by
  rcases hs : sess {} XE X t q.tok with _ | r <;>
    rcases hop with hop | hop <;> simp [answer, answerW, reqErrW, hc, hr, hs, he, hn, hop]

/-- Law S1 (RFC 9700 4.11.2: "SHOULD only automatically redirect the user agent if it trusts the
redirection URI"): a request error of a client the operator neither made nor trusted (api, dynamic, a document) is
the error page, signed in or not: no `Location`, no login page. -/
theorem request_error_page_unless_operator {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX}
    (hs : isStatic X q.cid = false) (ht : isTrusted X q.cid = false) (he : x.reqErr = true) :
    answer XE X t q x = .errPage := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, hcl]
  · simp only [answer, answerW, reqErrW, hcl, he, hs, ht]
    split_ifs <;> simp_all

/-- Law S1: a request with a request error is never answered with a code, before or after a login (the Go: the
stored error column is read first, and `issueCode` refuses a request that has one). -/
theorem request_error_no_code {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (he : x.reqErr = true) : answer XE X t q x ≠ .code u := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, hcl]
  · simp only [answer, answerW, reqErrW, hcl, he]
    split_ifs <;> simp_all

/-! ## Law S2: `prompt` -/

/-- Law S2, OIDC Core 3.1.2.1 (`prompt=none`: "the Authorization Server MUST NOT display any authentication or
consent user interface pages") and 15.1: with `prompt=none` the answer is never the login page nor the consent page. -/
theorem prompt_none_no_ui {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} (hn : x.pNone = true) :
    answer XE X t q x ≠ .login ∧ answer XE X t q x ≠ .consent := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl]
  · rcases hs : sess {} XE X t q.tok with _ | r <;>
      simp only [answer, answerW, reqErrW, hcl, hs, hn] <;> split_ifs <;> simp_all

/-- Law S2, OIDC Core 3.1.2.1: "if `prompt` contains `none` with any other value, an error is returned": the answer
is a request error: a page, or an error redirected to the request's address (`request_error_redirect` says when). -/
theorem prompt_none_alone {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} (hn : x.pNone = true)
    (ho : x.pOther = true) : answer XE X t q x = .errPage ∨ answer XE X t q x = .err q.redirect := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl]
  · simp only [answer, answerW, reqErrW, hcl, hn, ho]
    split_ifs <;> simp_all

/-! ## Law S3: a code needs a fresh enough authentication, the hint's user and a consent for the resources -/

/-- What a code answer of `/authorize` read. -/
theorem answer_code {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u) :
    ∃ r i, sess {} XE X t q.tok = some r ∧ infoOf X r.family = some i ∧ x.notBefore ≤ i.auth ∧
      (∀ hd, x.hint = some hd → hd ∈ X.idt ∧ hd.aud = q.cid ∧ userActor hd.sub = r.actor) ∧
      consented {} X q = true ∧ x.reconsent = false ∧ q.res.all (resOk XE X) = true ∧
      (stepAuthorize {} XE.E X.o t q).2 = true := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl] at h
  rcases hs : sess {} XE X t q.tok with _ | r
  · simp only [answer, answerW, reqErrW, hcl, hs] at h
    split_ifs at h
  rcases hi : infoOf X r.family with _ | i
  · simp only [answer, answerW, reqErrW, hcl, hs, hi] at h
    split_ifs at h; simp_all
  refine ⟨r, i, rfl, by simp [hi], ?_⟩
  rcases hh : x.hint with _ | hd
  · simp only [answer, answerW, reqErrW, hcl, hs, hi, hh] at h
    split_ifs at h; simp_all
  · simp only [answer, answerW, reqErrW, hcl, hs, hi, hh] at h
    split_ifs at h; simp_all

/-- Law S3b (the grant's `consent_kind`: `TestAGrantRemembersItsKindAndARaisedCeilingAsksAgain`): a code is
answered only when the grant was consented at a kind at least the client's ceiling now met with the session's kind:
a ceiling raised since the consent shows the consent page again (`covers`). -/
theorem code_within_consent_kind {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u) :
    ∃ cl r, clientOf X.o q.cid = some cl ∧ sess {} XE X t q.tok = some r ∧
      (Kinds.meet cl.ceil (rowKind X.o r)).rank ≤ (gkindOf X q.grant).rank := by
  rcases hcl : clientOf X.o q.cid with _ | cl
  · simp [answer, answerW, reqErrW, hcl] at h
  rcases hs : sess {} XE X t q.tok with _ | r
  · simp only [answer, answerW, reqErrW, hcl, hs] at h
    split_ifs at h
  refine ⟨cl, r, rfl, rfl, ?_⟩
  rcases hi : infoOf X r.family with _ | i
  · simp only [answer, answerW, reqErrW, hcl, hs, hi] at h
    split_ifs at h; simp_all
  rcases hh : x.hint with _ | hd
  · simp only [answer, answerW, reqErrW, hcl, hs, hi, hh] at h
    split_ifs at h; simp_all
  · simp only [answer, answerW, reqErrW, hcl, hs, hi, hh] at h
    split_ifs at h; simp_all

/-- Law S3, OIDC Core 3.1.2.1 (`max_age`: "the OP MUST attempt to actively re-authenticate"; `prompt=login`) and
3.1.2.3, 15.1; Registration 2 (`default_max_age`): a code is issued only to a browser session (a login family: a
connector's token never stands in for the person) whose authentication time is at least the request's `notBefore`
(the Go sets it to the receipt time for `prompt=login`, receipt − `max_age`). -/
theorem code_fresh_auth {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u) :
    ∃ r i, session XE.E X.o t q.tok = some r ∧ famOf X r.family = none ∧ infoOf X r.family = some i ∧
      x.notBefore ≤ i.auth := by
  obtain ⟨r, i, hs, hi, hn, -⟩ := answer_code h
  obtain ⟨hs', hl⟩ := sess_spec hs
  exact ⟨r, i, hs', by simpa using hl, hi, hn⟩

/-- Law S3, OIDC Core 3.1.2.2 item 5 and 3.1.2.1 (`id_token_hint`: the OP validates that it issued it; "the End-User
identified by the ID Token" is the one logged in, else an error) and 3.1.2.2 (no token for another user): a code
answered to a request with a hint: the hint is an ID token this provider issued for this client, and its `sub` is the
browser session's user. -/
theorem hint_same_user {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char} {hd : IdTok}
    (h : answer XE X t q x = .code u) (hh : x.hint = some hd) :
    ∃ r, sess {} XE X t q.tok = some r ∧ hd ∈ X.idt ∧ hd.aud = q.cid ∧ userActor hd.sub = r.actor := by
  obtain ⟨r, -, hs, -, -, hk, -⟩ := answer_code h
  exact ⟨r, hs, hk hd hh⟩

/-- Law S3, RFC 6749 10.12 and OIDC Core 3.1.2.4 (no authorization without the owner's consent), MCP CIMD §10.12
(CIMD-40: a decision is scoped to the client and the resource), RFC 8707, ASVS V10.7.1, OIDC Core 3.1.2.1
(`prompt=consent`), a grant per user, client and resource: a code is answered only under a live consent of the
request's user for its client that has, FOR each requested resource, a row (`xconsent_spec`: the record the person
consented and the table allowed) holding every requested scope; never to a request with `prompt=consent` (that
answer is the consent page; the code comes from the consent's own request). A scope consented for another resource
covers nothing here (`consent_scope_from_other_resource`). -/
theorem consent_per_resource {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u) :
    x.reconsent = false ∧ ∃ g, grantOf X.o q.grant = some g ∧ g.user = q.user ∧ g.client = q.cid ∧
      g.revoked = false ∧ ∀ a ∈ q.res, ∃ r, rowOf X q.grant a = some r ∧ r.gid = q.grant ∧ r.cr.aud = a ∧
        ∀ s ∈ q.scopes, s ∈ r.cr.scopes := by
  obtain ⟨-, -, -, -, -, -, hc, hr, -, -⟩ := answer_code h
  refine ⟨hr, ?_⟩
  simp only [consented, Bool.and_eq_true, Option.any_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', x0_twoSets, Bool.false_eq_true, ite_false] at hc
  obtain ⟨⟨g, hg, ⟨hu, hcl⟩, hrv⟩, hres⟩ := hc
  refine ⟨g, hg, hu, hcl, hrv, fun a ha => ?_⟩
  obtain ⟨r, hr, hs⟩ := hres a ha
  have hp := List.find?_some hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨r, hr, hp.1, hp.2, hs⟩

/-- Law S10 at `/authorize` (RFC 8707 2, `invalid_target`): a code names only resources that are the server's own
audiences or the resource of a confidential client row of the state it was answered in (`resource_static`: such a row
is the operator's). -/
theorem code_resources {XE : XEnv} {X : XSt} {t : Time} {q : AuthReq} {x : AX} {u : List Char}
    (h : answer XE X t q x = .code u) : ∀ a ∈ q.res, a ∈ XE.own ∨ ∃ m ∈ X.cm, m.conf = true ∧ m.res = some a := by
  obtain ⟨-, -, -, -, -, -, -, -, hr, -⟩ := answer_code h
  intro a ha
  have := List.all_eq_true.1 hr a ha
  simpa [resOk] using this

/-- Law S3, the consent route, and the question inside each run: a consent is written by a browser session
through `OAuth`'s consent; it writes one row per consented resource, whose record holds the scopes stored for THAT
resource and the asked ones, at the kind `consent_kind`; and it commits only if the table in force at the write's own
instant allowed every one of these records (the union, not the asked part alone). -/
theorem xconsent_spec {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {u : Uuid} {gid cid : Nat} {sc : List Scope}
    {res : List Aud} (h : xstep XE X t (.consent tok u gid cid sc res) = (X', true)) :
    ∃ r, sess {} XE X t tok = some r ∧ ostep XE.E X.o t (.consent tok u gid cid sc) = (X'.o, true) ∧
      X'.gres = X.gres ++ res.map (fun a => ⟨gid, t, recOf X u cid sc (Kinds.meet (ceilOf X cid) (rowKind X.o r)) a⟩) ∧
      ∀ a ∈ res, XE.ask t (recOf X u cid sc (Kinds.meet (ceilOf X cid) (rowKind X.o r)) a) = some true := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  rcases hb : ostep XE.E X.o t (.consent tok u gid cid sc) with ⟨s', b⟩
  cases b
  · simp [xstep, xstepW, hs, hb] at h
  · simp only [xstep, xstepW, hs, hb] at h
    split_ifs at h with hc
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      simp only [askOk, Bool.true_and, List.all_eq_true, decide_eq_true_eq, x0_askNewOnly, x0_askLag,
        Bool.false_eq_true, ite_false, Nat.sub_zero] at hc
      exact ⟨r, rfl, rfl, rfl, hc⟩
    · simp at h

/-- The steps keep the grant rows but a consent's. -/
theorem xstep_gres (XE : XEnv) (X : XSt) (t : Time) (e : XEv) :
    (xstep XE X t e).1.gres = X.gres ∨ ∃ tok u gid cid sc res, e = .consent tok u gid cid sc res := by
  cases e with
  | consent tok u gid cid sc res => exact .inr ⟨_, _, _, _, _, _, rfl⟩
  | _ =>
    left
    simp only [xstep, xstepW]
    repeat' split
    all_goals first | rfl | simp [regRow, ccIssue, refreshGo]
    all_goals (repeat' split) <;> rfl

/-- Law: the question inside each run (as `Session.every_issue_asked`): every grant row of every run was allowed
by the table in force at its own write instant, with the record it holds. A retry is the route again at its own
instant, so it asks again (`ask_before_begin_breaks`, `ask_new_part_only_breaks`). -/
theorem every_grant_asked (XE : XEnv) (xs : List (Time × XEv)) :
    ∀ r ∈ (xrun XE x0 xs).gres, XE.ask r.wt r.cr = some true := by
  suffices H : ∀ X, (∀ r ∈ X.gres, XE.ask r.wt r.cr = some true) → ∀ r ∈ (xrun XE X xs).gres,
      XE.ask r.wt r.cr = some true from H x0 (by simp [x0])
  induction xs with
  | nil => intro X h; simpa [xrun, xrunW] using h
  | cons p xs ih =>
    intro X h
    show ∀ r ∈ (xrun XE (xstep XE X p.1 p.2).1 xs).gres, _
    apply ih
    rcases xstep_gres XE X p.1 p.2 with he | ⟨tok, u, gid, cid, sc, res, he⟩
    · exact he ▸ h
    · rcases hx : xstep XE X p.1 p.2 with ⟨X', b⟩
      cases b
      · have : X' = X := by
          rw [he] at hx
          simp only [xstep, xstepW] at hx
          split at hx
          · split_ifs at hx <;> simp_all
          · simp_all
        subst this; exact h
      · rw [he] at hx
        obtain ⟨r0, -, -, hg, ha⟩ := xconsent_spec hx
        intro r hr
        rw [hg, List.mem_append, List.mem_map] at hr
        rcases hr with hr | ⟨a, hma, rfl⟩
        · exact h r hr
        · exact ha a hma

/-- Law S3 at the route: a code is written only by a code answer; the state is `OAuth.stepAuthorize`'s (so
`authorize_bounded`, `authorize_once` and `code_s256` hold of it) and the code's authentication time recorded is the
session's, at least `notBefore`. -/
theorem xauthorize_spec {XE : XEnv} {X X' : XSt} {t : Time} {q : AuthReq} {x : AX}
    (h : xstep XE X t (.authorize q x) = (X', true)) :
    answer XE X t q x = .code q.redirect ∧ ∃ r i, sess {} XE X t q.tok = some r ∧
      infoOf X r.family = some i ∧ x.notBefore ≤ i.auth ∧ stepAuthorize {} XE.E X.o t q = (X'.o, true) ∧
      X'.codeAt = X.codeAt ++ [(XE.E.H q.body, i.auth)] := by
  have key : ∀ a, answer XE X t q x = a → ∃ u, a = .code u := by
    intro a ha
    simp only [xstep, xstepW] at h
    rw [show answerW {} XE X t q x = a from ha] at h
    cases a <;> first | exact ⟨_, rfl⟩ | simp at h
  obtain ⟨u, hu⟩ := key _ rfl
  obtain ⟨cl, -, rfl, -⟩ := redirect_registered (.inl hu)
  obtain ⟨r, i, hs, hi, hn, -, -, -, -, ha⟩ := answer_code hu
  refine ⟨hu, r, i, hs, hi, hn, ?_⟩
  simp only [xstep, xstepW, show answerW {} XE X t q x = .code q.redirect from hu, hs, hi] at h
  split at h
  · simp at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h
  exact ⟨by rw [← ha], rfl⟩

/-! ## Law S4: the ID token -/

/-- What a successful redemption at the route read and wrote. -/
theorem xredeem_spec {XE : XEnv} {X X' : XSt} {t : Time} {q : RedeemReq} {cr : Cred}
    (h : xstep XE X t (.redeem q cr) = (X', true)) :
    authOk X q.cid cr = true ∧ stepRedeem {} XE.E X.o t q = (X'.o, true) ∧ ∃ k a0,
      codeOf X.o (XE.E.H q.code) = some k ∧ codeAtOf X k.digest = some a0 ∧
      X'.info = X.info ++ [⟨X.o.tok.nextFam, t, a0⟩] ∧
      X'.idt = X.idt ++ [⟨X.o.tok.nextFam, k.user, k.client, k.nonce, a0, XE.AH (pre .access ++ q.ba)⟩] := by
  by_cases ha : authOk X q.cid cr = true
  · refine ⟨ha, ?_⟩
    rcases hb : stepRedeem {} XE.E X.o t q with ⟨s', b⟩
    cases b
    · simp [xstep, xstepW, ha, hb] at h
    · rcases hk : codeOf X.o (XE.E.H q.code) with _ | k
      · simp [xstep, xstepW, ha, hb, hk] at h
      · rcases hc : codeAtOf X k.digest with _ | a0
        · simp [xstep, xstepW, ha, hb, hk, hc] at h
        · simp only [xstep, xstepW, ha, hb, hk, hc,
            Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact ⟨rfl, k, a0, by simp, hc, rfl, rfl⟩
  · simp [xstep, xstepW, ha] at h

/-- Law S4, OIDC Core 2 (`sub`, `aud` holds the client, `nonce` "MUST be ... unchanged", `auth_time`), 3.1.3.6
(`at_hash` of the access token issued with it), RFC 8725 3.9: the ID token of a redemption names the family issued,
its `sub` is the code's user (who is the token rows' actor), its `aud` the authenticated client of the code, its
`nonce` the code's, its `auth_time` the one recorded with the code at `/authorize` (`xauthorize_spec`: the session's,
at least `notBefore`), and its `at_hash` is `AH` of the access token whose row is the family's access row. -/
theorem id_token_bound {XE : XEnv} {X X' : XSt} {t : Time} {q : RedeemReq} {cr : Cred}
    (h : xstep XE X t (.redeem q cr) = (X', true)) :
    ∃ k i, codeOf X.o (XE.E.H q.code) = some k ∧ k.client = q.cid ∧ X'.idt = X.idt ++ [i] ∧
      i.fam = X.o.tok.nextFam ∧ i.sub = k.user ∧ i.aud = q.cid ∧ i.nonce = k.nonce ∧
      codeAtOf X k.digest = some i.authTime ∧ i.atHash = XE.AH (pre .access ++ q.ba) ∧
      ∃ z ∈ X'.o.tok.rows, z.digest = XE.E.H (pre .access ++ q.ba) ∧ z.family = i.fam ∧ z.kind = .access ∧
        z.actor = userActor i.sub := by
  obtain ⟨-, hr, k, a0, hk, hc, -, hi⟩ := xredeem_spec h
  obtain ⟨k', cl, g, hk', hcl, -, -, -, -, -, -, -, hl, -, -⟩ := redeem_spec hr
  rw [hk] at hk'
  obtain rfl : k = k' := Option.some.inj hk'
  obtain ⟨z, hz, hzd, hzf, hzk, hza⟩ := login_access_row hl
  exact ⟨k, _, hk, hcl, hi, rfl, rfl, hcl, rfl, hc, rfl, z, hz, hzd, hzf, hzk, hza⟩

/-! ## Law S5: client authentication at `/token` -/

/-- Law S5, RFC 6749 2.3.1 (brute force: the failure is counted; the limit itself is a Go setting), 3.2.1, 4.1.3, 6;
OAuth 2.1 2.4.1, 3.2.4; ASVS V10.4.10: "a failed client authentication writes nothing but the throttle": the code,
the grant, the tokens and every other row are untouched. -/
theorem redeem_auth_fail_throttles_only {XE : XEnv} {X : XSt} {t : Time} {q : RedeemReq} {cr : Cred}
    (h : authOk X q.cid cr = false) :
    xstep XE X t (.redeem q cr) = ({ X with throttle := X.throttle ++ [q.cid] }, false) := by
  simp [xstep, xstepW, h]

/-- Law S5 at the refresh: the client is authenticated BEFORE the refresh token is read; a failure writes only the
throttle, whatever the token (unknown, a login family's, a connector's): nothing is rotated, no reuse is detected,
nothing is revoked. -/
theorem refresh_auth_fail_throttles_only {XE : XEnv} {X : XSt} {t : Time} {c : Nat} {cr : Cred} {tok ba br : Token}
    (h : authOk X c cr = false) :
    xstep XE X t (.refresh (some c) cr tok ba br) = ({ X with throttle := X.throttle ++ [c] }, false) := by
  simp [xstep, xstepW, h]

/-- Law S5, RFC 6749 2.2 (the client id alone never authenticates), 2.3, 3.2.1, 4.1.3; RFC 8252 8.5; OIDC Core
3.1.3.1, 12.1: a redemption succeeds only for a client with a provider row, with its registered authentication: a
client with a secret presented it; a client without one presented none (a secret from a public client is refused). -/
theorem redeem_authenticated {XE : XEnv} {X X' : XSt} {t : Time} {q : RedeemReq} {cr : Cred}
    (h : xstep XE X t (.redeem q cr) = (X', true)) :
    ∃ m, X.cm.find? (fun m => decide (m.id = q.cid)) = some m ∧ cr = if m.conf then .ok else .none := by
  have ha := (xredeem_spec h).1
  unfold authOk at ha
  split at ha
  · rename_i m hm
    refine ⟨m, hm, ?_⟩
    split_ifs at ha ⊢ <;> simpa using ha
  · simp at ha

/-! ## Law S6: a refresh is bound to its client, its consent to go offline, its absolute lifetime -/

/-- Law S6, RFC 6749 6 and 10.4, OAuth 2.1 4.3 and 4.3.1 (the refresh token was issued to the authenticated
client), OIDC Core 11 and RFC 9700 4.14.2 (a refresh only under the consented `offline_access`), OAuth 2.1 9.3.2 and
ASVS V10.4.8 (an absolute lifetime): a successful refresh is `Tokens`' refresh on `OAuth`'s state, before the
family's absolute end (a login family's and a connector's alike); a login family is refreshed with no client; a family
hung on a grant only by its own client (`via`) authenticated, when its scopes hold `offline_access`. -/
theorem refresh_bound {XE : XEnv} {X X' : XSt} {t : Time} {cid : Option Nat} {cr : Cred} {tok ba br : Token}
    (h : xstep XE X t (.refresh cid cr tok ba br) = (X', true)) :
    ∃ r i, lookup X.o.tok (XE.E.H tok) = some r ∧
      X'.o = (ostep XE.E X.o t (.base (refEv (cid.any (cmConf X)) tok ba br))).1 ∧
      infoOf X r.family = some i ∧ t < i.born + XE.abs ∧
      ((famOf X r.family = none ∧ cid = none) ∨
        ∃ m, famOf X r.family = some m ∧ cid = some m.via ∧ authOk X m.via cr = true ∧ XE.offline ∈ r.scopes) := by
  have go : ∀ r conf, refreshGo {} XE X t r conf tok ba br = (X', true) → ∃ i, infoOf X r.family = some i ∧
      t < i.born + XE.abs ∧ X'.o = (ostep XE.E X.o t (.base (refEv conf tok ba br))).1 := by
    intro r conf hg
    unfold refreshGo at hg
    split_ifs at hg with h1
    · simp at hg
    · obtain ⟨rfl, -⟩ := Prod.mk.inj hg
      simp only [Bool.false_or, Bool.not_eq_true', Bool.not_eq_false, Option.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨i, hi, hti⟩ := h1
      exact ⟨i, hi, hti, rfl⟩
  rcases cid with _ | c
  · rcases hl : lookup X.o.tok (XE.E.H tok) with _ | r
    · simp [xstep, xstepW, hl] at h
    rcases hf : famOf X r.family with _ | m
    · simp only [xstep, xstepW, hl, hf] at h
      obtain ⟨i, hi, hti, ho⟩ := go r _ h
      exact ⟨r, i, rfl, ho, hi, hti, .inl ⟨hf, rfl⟩⟩
    · simp [xstep, xstepW, hl, hf] at h
  · by_cases ha : authOk X c cr = true
    · rcases hl : lookup X.o.tok (XE.E.H tok) with _ | r
      · simp [xstep, xstepW, ha, hl] at h
      rcases hf : famOf X r.family with _ | m
      · simp [xstep, xstepW, ha, hl, hf] at h
      · simp only [xstep, xstepW, ha, hl, hf, Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false] at h
        split_ifs at h with h2 h3
        · simp at h
        · simp at h
        · obtain ⟨i, hi, hti, ho⟩ := go r _ h
          simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at h2 h3
          exact ⟨r, i, rfl, ho, hi, hti, .inr ⟨m, hf, by rw [h2], by rw [← h2]; exact ha, h3⟩⟩
    · simp [xstep, xstepW, ha] at h

/-! ## Law S7: a stranger's registration never writes a person ceiling or a trust mark; a raise is the rows' -/

/-- The invariant: a pinned client (one with an actor) has a ceiling that is not person; every provider row names an
existing client. -/
def PinOk (X : XSt) : Prop :=
  (∀ cl ∈ X.o.clients, pinned X cl.id = true → cl.ceil ≠ .person) ∧ ∀ m ∈ X.cm, ∃ cl ∈ X.o.clients, cl.id = m.id

theorem pinOk_x0 : PinOk x0 := ⟨by simp [x0, ost0], by simp [x0]⟩

/-- The routes other than the registrations and a ceiling change keep the clients and the provider rows. -/
theorem xstep_keeps_clients (XE : XEnv) (X : XSt) (t : Time) (e : XEv)
    (h1 : ∀ tok cl c tr rs act, e ≠ .registerOp tok cl c tr rs act) (h2 : ∀ tok cl, e ≠ .registerApi tok cl)
    (h3 : ∀ tok cl, e ≠ .registerDyn tok cl) (h4 : ∀ tok cid k, e ≠ .setCeil tok cid k)
    (h5 : ∀ tok cid, e ≠ .deleteClient tok cid) :
    (xstep XE X t e).1.cm = X.cm ∧ (xstep XE X t e).1.o.clients = X.o.clients := by
  cases e with
  | setTrust tok cid =>
    simp only [xstep, xstepW]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  | docChanged cid =>
    simp only [xstep, xstepW]
    split <;> exact ⟨rfl, rfl⟩
  | deny tok rid =>
    simp only [xstep, xstepW]
    split <;> exact ⟨rfl, rfl⟩
  | cc cid cr sc a ba =>
    simp only [xstep, xstepW]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · split
        · unfold ccIssue; dsimp only; split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | deleteClient tok cid => exact absurd rfl (h5 tok cid)
  | o e =>
    simp only [xstep, xstepW]
    split
    · exact ⟨rfl, rfl⟩
    · rename_i hg
      refine ⟨rfl, ostep_clients ?_ ?_⟩
      · rintro tok cl rfl; simp [gated] at hg
      · rintro tok cid k rfl; simp [gated] at hg
  | registerOp tok cl c tr rs act => exact absurd rfl (h1 tok cl c tr rs act)
  | registerApi tok cl => exact absurd rfl (h2 tok cl)
  | registerDyn tok cl => exact absurd rfl (h3 tok cl)
  | setCeil tok cid k => exact absurd rfl (h4 tok cid k)
  | consent tok u gid cid sc res =>
    simp only [xstep, xstepW]
    split
    · split
      · exact ⟨rfl, ostep_clients (by intros; simp) (by intros; simp)⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | authorize q x =>
    simp only [xstep, xstepW]
    split
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, ostep_clients (e := .authorize q) (by intros; simp) (by intros; simp)⟩
        · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | redeem q cr =>
    simp only [xstep, xstepW]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · split
        · split
          · exact ⟨rfl, ostep_clients (e := .redeem q) (by intros; simp) (by intros; simp)⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ostep_clients (e := .redeem q) (by intros; simp) (by intros; simp)⟩
  | refresh cid cr tok ba br =>
    have go : ∀ r conf, (refreshGo {} XE X t r conf tok ba br).1.cm = X.cm ∧
        (refreshGo {} XE X t r conf tok ba br).1.o.clients = X.o.clients := by
      intro r conf
      unfold refreshGo
      split
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ostep_clients (e := .base (refEv conf tok ba br)) (by intros; simp) (by intros; simp)⟩
    simp only [xstep, xstepW]
    split
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · split
          · split
            · exact ⟨rfl, rfl⟩
            · split
              · exact ⟨rfl, rfl⟩
              · exact go _ _
          · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · exact go _ _
        · exact ⟨rfl, rfl⟩
  | disconnect tok gid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact ⟨rfl, ostep_clients (e := .unconsent gid) (by intros; simp) (by intros; simp)⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | revokeOp tok gid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact ⟨rfl, ostep_clients (e := .unconsent gid) (by intros; simp) (by intros; simp)⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem pinned_append (X : XSt) (m : CMeta) (cid : Nat) :
    pinned { X with cm := X.cm ++ [m] } cid = (pinned X cid || (decide (m.id = cid) && m.actor.isSome)) := by
  simp [pinned, List.any_append]

/-- A registration route keeps the invariant when its row has the client's id and, with an actor, a ceiling not
person. -/
theorem pinOk_reg {XE : XEnv} {X : XSt} (hd : PinOk X) (t : Time) (tok : Token) (cl : Client) (m : CMeta)
    (hid : m.id = cl.id) (hdp : m.actor.isSome = true → cl.ceil ≠ .person) : PinOk (regRow XE X t tok cl m).1 := by
  rcases regRow_cases XE X t tok cl m with h | ⟨s', hb, h⟩
  · rw [h]; exact hd
  rw [h]
  obtain ⟨c', hcs, hci, hcc, hfresh⟩ := register_spec hb
  refine ⟨fun y hy hyd => ?_, fun m' hm' => ?_⟩
  · simp only at hy
    rw [hcs] at hy
    have hyd' := (pinned_append X m y.id) ▸ hyd
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyd'
    rcases List.mem_append.1 hy with hy | hy
    · rcases hyd' with hyd' | ⟨hmi, -⟩
      · exact hd.1 y hy hyd'
      · exact absurd (hmi ▸ hid) (hfresh y hy)
    · simp only [List.mem_singleton] at hy
      subst hy
      rcases hyd' with hyd' | ⟨-, hms⟩
      · simp only [pinned, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyd'
        obtain ⟨m0, hm0, hm0i, -⟩ := hyd'
        obtain ⟨cl0, hcl0, hcl0i⟩ := hd.2 m0 hm0
        exact absurd (hcl0i.trans (hm0i.trans hci)) (hfresh cl0 hcl0)
      · rw [hcc]; exact hdp hms
  · simp only at hm' ⊢
    rw [hcs]
    rcases List.mem_append.1 hm' with hm' | hm'
    · obtain ⟨cl0, h0, h0i⟩ := hd.2 m' hm'
      exact ⟨cl0, List.mem_append_left _ h0, h0i⟩
    · simp only [List.mem_singleton] at hm'
      subst hm'
      exact ⟨c', by simp, hci.trans hid.symm⟩

theorem pinOk_step {XE : XEnv} {X : XSt} (hd : PinOk X) (t : Time) (e : XEv) : PinOk (xstep XE X t e).1 := by
  have keep : ∀ e : XEv, (∀ tok cl c tr rs act, e ≠ .registerOp tok cl c tr rs act) → (∀ tok cl, e ≠ .registerApi tok cl) →
      (∀ tok cl, e ≠ .registerDyn tok cl) → (∀ tok cid k, e ≠ .setCeil tok cid k) →
      (∀ tok cid, e ≠ .deleteClient tok cid) → PinOk (xstep XE X t e).1 := by
    intro e h1 h2 h3 h4 h5
    obtain ⟨hc, hcl⟩ := xstep_keeps_clients XE X t e h1 h2 h3 h4 h5
    exact ⟨fun y hy hyd => hd.1 y (hcl ▸ hy) (by simpa [pinned, hc] using hyd),
      fun m hm => by obtain ⟨c, h0, h1⟩ := hd.2 m (hc ▸ hm); exact ⟨c, hcl ▸ h0, h1⟩⟩
  cases e with
  | setTrust tok cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | docChanged cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | deny tok rid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | registerOp tok cl c tr rs act =>
    simp only [xstep, xstepW]
    split
    · split
      · rename_i hc
        exact pinOk_reg hd t tok cl _ rfl (fun h => by cases act <;> cases c <;> simp_all)
      · exact hd
    · exact hd
  | deleteClient tok cid =>
    simp only [xstep, xstepW]
    split
    · split
      · refine ⟨fun y hy hyd => hd.1 y hy ?_, fun m hm => hd.2 m (List.mem_filter.1 hm).1⟩
        simp only [pinned, List.any_eq_true] at hyd ⊢
        obtain ⟨m, hm, hm2⟩ := hyd
        exact ⟨m, (List.mem_filter.1 hm).1, hm2⟩
      · exact hd
    · exact hd
  | cc cid cr sc a ba => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | registerApi tok cl =>
    simp only [xstep, xstepW]
    split
    · exact pinOk_reg hd t tok cl _ rfl (by simp)
    · exact hd
  | registerDyn tok cl =>
    simp only [xstep, xstepW]
    split
    · split
      · rename_i hc
        exact pinOk_reg hd t tok cl _ rfl (fun h => by simp at h)
      · exact hd
    · exact hd
  | setCeil tok cid k =>
    simp only [xstep, xstepW]
    split
    · split_ifs with hc
      · exact hd
      · refine ⟨fun y hy hyd => ?_, fun m' hm' => ?_⟩
        · rcases setCeil_clients y hy with hy | ⟨hyi, hyk⟩
          · exact hd.1 y hy hyd
          · rw [hyk]
            rintro rfl
            simp only [Bool.not_false, decide_true, Bool.true_and] at hc
            rw [hyi] at hyd
            exact hc hyd
        · obtain ⟨cl0, h0, h0i⟩ := hd.2 m' hm'
          have hn : ∀ y ∈ X.o.clients, ∃ y' ∈ (ostep XE.E X.o t (.setCeil tok cid k)).1.clients, y'.id = y.id := by
            intro y hy
            simp only [ostep, ostepW]
            split
            · split_ifs
              · exact ⟨_, List.mem_map.2 ⟨y, hy, rfl⟩, by split_ifs with e <;> simp [e]⟩
              · exact ⟨y, hy, rfl⟩
            · exact ⟨y, hy, rfl⟩
          obtain ⟨y', hy', hy'i⟩ := hn cl0 h0
          exact ⟨y', hy', hy'i.trans h0i⟩
    · exact hd
  | o e => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | consent tok u gid cid sc res => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | authorize q x => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | redeem q cr => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | refresh cid cr tok ba br => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | disconnect tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | revokeOp tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem pinOk_run {XE : XEnv} {X : XSt} (hd : PinOk X) (xs : List (Time × XEv)) : PinOk (xrun XE X xs) := by
  induction xs generalizing X with
  | nil => exact hd
  | cons te xs ih => exact ih (pinOk_step hd te.1 te.2)

/-- Law S7, RFC 7591 5 (metadata is self-asserted) ("a registration never writes its own trust
mark: only a principal the rows allow sets it, by a separate move"): a stranger's registration that succeeds adds ONE
provider row, `dyn`, untrusted, with no secret, no resource and no actor, writes no trust mark, and its client's
ceiling is not person. The model REFUSES a registration whose body asks a person ceiling, which the Go accepts and
OVERWRITES with agent (`register.go:115`: `kind_ceiling` agent, `trusted` false, `pkce_required` true, `source`
dynamic): a Go registration with a person ceiling is matched here by the same registration with `agent`. The ceiling
conjunct holds by that refusal (the route's own row); its control is `dyn_client_person`. -/
theorem dyn_register_untrusted {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {cl : Client}
    (h : xstep XE X t (.registerDyn tok cl) = (X', true)) :
    X'.cm = X.cm ++ [⟨cl.id, .dyn, false, false, none, none⟩] ∧ X'.tby = X.tby ∧ cl.ceil ≠ .person := by
  simp only [xstep, xstepW] at h
  split at h
  · split at h
    · rename_i hc
      rcases regRow_cases XE X t tok cl ⟨cl.id, .dyn, false, false, none, none⟩ with h' | ⟨s', -, h'⟩
      · rw [h'] at h; exact absurd (Prod.mk.inj h).2 (by simp)
      · rw [h'] at h
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact ⟨rfl, rfl, by simpa using hc⟩
    · exact absurd (Prod.mk.inj h).2 (by simp)
  · exact absurd (Prod.mk.inj h).2 (by simp)

/-- Law S7, the raise (which clients may carry the person ceiling is the rows'): in every
reachable state a client whose ceiling is person, whatever its source, `dyn` included, was last written by an event
the policy row admitted for that client and the person ceiling (`OAuth.ceiling_set_by_judged_event`, over the routes);
a client with an actor is never person (`cc_actor_static`). -/
theorem person_ceiling_by_rows (XE : XEnv) (xs : List (Time × XEv)) :
    ∀ cl ∈ (xrun XE x0 xs).o.clients, cl.ceil = .person →
      XE.E.pol cl.setKind cl.setActor cl.erase .person = true := by
  intro cl hcl hp
  have := (xoinv XE xs).ceil cl hcl
  rwa [hp] at this

/-! ## Law S9: only the routes write; secrets and trust only through the operator's route -/

/-- Law S9, the guard of every law above (by construction: it restates `gated`, and fails if an event leaves it):
`OAuth`'s authorize, redeem, refresh, registration, ceiling, consent and grant revoke events never reach the state
except through their routes (a raw one changes nothing). -/
theorem only_routes_write (XE : XEnv) (X : XSt) (t : Time) :
    (∀ q, xstep XE X t (.o (.authorize q)) = (X, false)) ∧ (∀ q, xstep XE X t (.o (.redeem q)) = (X, false)) ∧
    (∀ tok ba br, xstep XE X t (.o (.base (.refresh tok ba br))) = (X, false)) ∧
    (∀ tok cl, xstep XE X t (.o (.register tok cl)) = (X, false)) ∧
    (∀ tok cid k, xstep XE X t (.o (.setCeil tok cid k)) = (X, false)) ∧
    (∀ tok u gid cid sc, xstep XE X t (.o (.consent tok u gid cid sc)) = (X, false)) ∧
    ∀ gid, xstep XE X t (.o (.unconsent gid)) = (X, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- Law S9, the operator's route: it succeeds only for a browser session of an operator (`ops`, row data). -/
theorem registerOp_operator_only {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {cl : Client} {c tr : Bool}
    {rs : Option Aud} {act : Option Uuid} (h : xstep XE X t (.registerOp tok cl c tr rs act) = (X', true)) :
    ∃ r, sess {} XE X t tok = some r ∧ r.actor ∈ XE.ops := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  · refine ⟨r, rfl, ?_⟩
    by_contra hn
    simp [xstep, xstepW, hs, hn] at h

/-- Law S9: a provider row with the source `static` is written only by the operator's route; the other routes keep
every static row and add none. -/
theorem static_only_by_operator {XE : XEnv} {X : XSt} {t : Time} {e : XEv} (he : ∀ tok cl c tr rs act, e ≠ .registerOp tok cl c tr rs act) :
    ∀ m ∈ (xstep XE X t e).1.cm, m.src = .static → m ∈ X.cm := by
  have reg : ∀ tok cl (m : CMeta), m.src ≠ .static → ∀ m' ∈ (regRow XE X t tok cl m).1.cm, m'.src = .static → m' ∈ X.cm := by
    intro tok cl m hm m' hm' hs
    rcases regRow_cases XE X t tok cl m with h | ⟨s', -, h⟩
    · rw [h] at hm'; exact hm'
    · rw [h] at hm'
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hm'
      · simp only [List.mem_singleton] at hm'; subst hm'; exact absurd hs hm
  cases e with
  | setTrust tok cid => exact fun m hm _ => (xstep_keeps_clients XE X t (.setTrust tok cid) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | docChanged cid => exact fun m hm _ => (xstep_keeps_clients XE X t (.docChanged cid) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | deny tok rid => exact fun m hm _ => (xstep_keeps_clients XE X t (.deny tok rid) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | registerOp tok cl c tr rs act => exact absurd rfl (he tok cl c tr rs act)
  | cc cid cr sc a ba => exact fun m hm _ => (xstep_keeps_clients XE X t (.cc cid cr sc a ba) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | deleteClient tok cid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact fun m hm _ => (List.mem_filter.1 hm).1
      · exact fun m hm _ => hm
    · exact fun m hm _ => hm
  | registerApi tok cl =>
    simp only [xstep, xstepW]
    split
    · exact reg _ _ _ (by simp)
    · exact fun m hm _ => hm
  | registerDyn tok cl =>
    simp only [xstep, xstepW]
    split
    · split
      · exact reg _ _ _ (by simp)
      · exact fun m hm _ => hm
    · exact fun m hm _ => hm
  | setCeil tok cid k =>
    simp only [xstep, xstepW]
    split
    · split
      · exact fun m hm _ => hm
      · exact fun m hm _ => hm
    · exact fun m hm _ => hm
  | o e => exact fun m hm _ => (xstep_keeps_clients XE X t (.o e) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | consent tok u gid cid sc res => exact fun m hm _ => (xstep_keeps_clients XE X t (.consent tok u gid cid sc res) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | authorize q x => exact fun m hm _ => (xstep_keeps_clients XE X t (.authorize q x) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | redeem q cr => exact fun m hm _ => (xstep_keeps_clients XE X t (.redeem q cr) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | refresh cid cr tok ba br => exact fun m hm _ => (xstep_keeps_clients XE X t (.refresh cid cr tok ba br) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | disconnect tok gid => exact fun m hm _ => (xstep_keeps_clients XE X t (.disconnect tok gid) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm
  | revokeOp tok gid => exact fun m hm _ => (xstep_keeps_clients XE X t (.revokeOp tok gid) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).1 ▸ hm

/-- The invariant: a client created with a secret, a resource or an actor, or created trusted, has the source
`static` (the operator's route; a later trust mark is `tby`, `TrustOk`). -/
def StaticOk (X : XSt) : Prop :=
  ∀ m ∈ X.cm, (m.conf = true ∨ m.trusted = true ∨ m.res.isSome ∨ m.actor.isSome) →
    m.src = .static ∧ (m.res.isSome → m.conf = true) ∧ (m.actor.isSome → m.conf = true)

theorem staticOk_step {XE : XEnv} {X : XSt} (hd : StaticOk X) (t : Time) (e : XEv) : StaticOk (xstep XE X t e).1 := by
  have reg : ∀ tok cl (m0 : CMeta),
      (m0.conf = true ∨ m0.trusted = true ∨ m0.res.isSome ∨ m0.actor.isSome →
        m0.src = .static ∧ (m0.res.isSome → m0.conf = true) ∧ (m0.actor.isSome → m0.conf = true)) →
      StaticOk (regRow XE X t tok cl m0).1 := by
    intro tok cl m0 h0 m' hm' hc
    rcases regRow_cases XE X t tok cl m0 with h | ⟨s', -, h⟩
    · rw [h] at hm'; exact hd m' hm' hc
    · rw [h] at hm'
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hd m' hm' hc
      · simp only [List.mem_singleton] at hm'; subst hm'; exact h0 hc
  have keep : ∀ e : XEv, (∀ tok cl c tr rs act, e ≠ .registerOp tok cl c tr rs act) → (∀ tok cl, e ≠ .registerApi tok cl) →
      (∀ tok cl, e ≠ .registerDyn tok cl) → (∀ tok cid k, e ≠ .setCeil tok cid k) →
      (∀ tok cid, e ≠ .deleteClient tok cid) → StaticOk (xstep XE X t e).1 :=
    fun e h1 h2 h3 h4 h5 m hm => hd m ((xstep_keeps_clients XE X t e h1 h2 h3 h4 h5).1 ▸ hm)
  cases e with
  | setTrust tok cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | docChanged cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | deny tok rid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | registerOp tok cl c tr rs act =>
    simp only [xstep, xstepW]
    split
    · split
      · rename_i hc
        exact reg _ _ _ (fun _ => ⟨rfl, by cases c <;> simp, by cases act <;> cases c <;> simp_all⟩)
      · exact hd
    · exact hd
  | cc cid cr sc a ba => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | deleteClient tok cid =>
    simp only [xstep, xstepW]
    split
    · split
      · exact fun m hm hc => hd m (List.mem_filter.1 hm).1 hc
      · exact hd
    · exact hd
  | registerApi tok cl =>
    simp only [xstep, xstepW]
    split
    · exact reg _ _ _ (fun h => by simp at h)
    · exact hd
  | registerDyn tok cl =>
    simp only [xstep, xstepW]
    split
    · split
      · exact reg _ _ _ (fun h => by simp at h)
      · exact hd
    · exact hd
  | setCeil tok cid k =>
    simp only [xstep, xstepW]
    split
    · split
      · exact hd
      · exact hd
    · exact hd
  | o e => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | consent tok u gid cid sc res => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | authorize q x => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | redeem q cr => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | refresh cid cr tok ba br => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | disconnect tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | revokeOp tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem staticOk_run {XE : XEnv} {X : XSt} (hd : StaticOk X) (xs : List (Time × XEv)) : StaticOk (xrun XE X xs) := by
  induction xs generalizing X with
  | nil => exact hd
  | cons te xs ih => exact ih (staticOk_step hd te.1 te.2)

/-- Law S9, RFC 6749 2.3, 10.1 (no secret to a native or browser client), RFC 8252 8.5, OAuth 2.1 2.4 and 8.1, RFC
7591 3.2.1, CIMD §4.1 (a document client has no secret) ("a registrant never chooses a secret"): in every
reachable state, a client row that authenticates with a secret, or that was CREATED trusted, has the source `static`,
which only the operator's route writes (`static_only_by_operator`, `registerOp_operator_only`). The model's operator
route stands for every create the rows allow with these values: the deploy's seed record (the Go's `source =
static`) and an admin's create through the API (`source = api`), so `isStatic` here holds of more rows than the Go's
and S1's redirect bound is the looser one. A trust mark written later, on any source, is `trusted_is_operator`. -/
theorem created_trusted_static (XE : XEnv) (xs : List (Time × XEv)) :
    ∀ m ∈ (xrun XE x0 xs).cm, (m.conf = true ∨ m.trusted = true) → m.src = .static :=
  fun m hm h => (staticOk_run (XE := XE) (by simp [StaticOk, x0]) xs m hm (h.elim .inl (.inr ∘ .inl))).1

/-- Law S9 for the `resource` column (the `resource` column is the operator's, like the secret): in every reachable state a client row
that names a resource was written by the operator's route and is confidential (it authenticates with a secret). -/
theorem resource_static (XE : XEnv) (xs : List (Time × XEv)) :
    ∀ m ∈ (xrun XE x0 xs).cm, m.res.isSome → m.src = .static ∧ m.conf = true :=
  fun m hm h =>
    have k := staticOk_run (XE := XE) (by simp [StaticOk, x0]) xs m hm (.inr (.inr (.inl h)))
    ⟨k.1, k.2.1 h⟩

/-- The invariant of the later trust marks: each was written by a browser session of an operator. -/
def TrustOk (XE : XEnv) (X : XSt) : Prop := ∀ p ∈ X.tby, p.2 ∈ XE.ops

/-- Only `setTrust` writes a trust mark. -/
theorem xstep_tby (XE : XEnv) (X : XSt) (t : Time) (e : XEv) (he : ∀ tok cid, e ≠ .setTrust tok cid) :
    (xstep XE X t e).1.tby = X.tby := by
  cases e with
  | setTrust tok cid => exact absurd rfl (he tok cid)
  | registerOp tok cl c tr rs act =>
    simp only [xstep, xstepW]; split
    · split
      · rcases regRow_cases XE X t tok cl ⟨cl.id, .static, c, tr, if c then rs else none, act⟩ with h | ⟨s', -, h⟩ <;>
          rw [h]
      · rfl
    · rfl
  | registerApi tok cl =>
    simp only [xstep, xstepW]; split
    · rcases regRow_cases XE X t tok cl ⟨cl.id, .api, false, false, none, none⟩ with h | ⟨s', -, h⟩ <;> rw [h]
    · rfl
  | registerDyn tok cl =>
    simp only [xstep, xstepW]; split
    · split
      · rcases regRow_cases XE X t tok cl ⟨cl.id, .dyn, false, false, none, none⟩ with h | ⟨s', -, h⟩ <;> rw [h]
      · rfl
    · rfl
  | cc cid cr sc a ba =>
    simp only [xstep, xstepW]; split
    · rfl
    · split
      · split
        · unfold ccIssue; dsimp only; split <;> rfl
        · rfl
      · rfl
  | refresh cid cr tok ba br =>
    simp only [xstep, xstepW]
    repeat' split
    all_goals first | rfl | (unfold refreshGo; split <;> rfl)
  | _ =>
    simp only [xstep, xstepW]
    repeat' split
    all_goals rfl

theorem trustOk_step {XE : XEnv} {X : XSt} (hd : TrustOk XE X) (t : Time) (e : XEv) :
    TrustOk XE (xstep XE X t e).1 := by
  by_cases he : ∃ tok cid, e = .setTrust tok cid
  · obtain ⟨tok, cid, rfl⟩ := he
    simp only [xstep, xstepW, x0_anyOperator, Bool.false_or]
    split
    · split
      · rename_i r _ hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hc.1
        · exact hd p hp
      · exact hd
    · exact hd
  · simp only [not_exists] at he
    rw [TrustOk, xstep_tby XE X t e he]; exact hd

theorem trustOk_run {XE : XEnv} {X : XSt} (hd : TrustOk XE X) (xs : List (Time × XEv)) :
    TrustOk XE (xrun XE X xs) := by
  induction xs generalizing X with
  | nil => exact hd
  | cons te xs ih => exact ih (trustOk_step hd te.1 te.2)

/-- Law S9, the later trust mark: it succeeds only for a browser session of an operator
(`ops`, row data), on a client of any source. -/
theorem setTrust_operator_only {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {cid : Nat}
    (h : xstep XE X t (.setTrust tok cid) = (X', true)) :
    ∃ r, sess {} XE X t tok = some r ∧ r.actor ∈ XE.ops ∧ X'.tby = (cid, r.actor) :: X.tby := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  · by_cases ho : r.actor ∈ XE.ops
    · by_cases hc : X.cm.any (fun m => decide (m.id = cid)) = true
      · simp only [xstep, xstepW, hs, x0_anyOperator, Bool.false_or, ho, decide_true, hc, Bool.and_self,
          ite_true, Prod.mk.injEq] at h
        exact ⟨r, rfl, ho, h.1 ▸ rfl⟩
      · simp [xstep, xstepW, hs, ho, hc] at h
    · simp [xstep, xstepW, hs, ho] at h

/-- Law S9 pins what "trusted" means in S1 (trust is the rows'): in every reachable state a
trusted client has a provider row that was created trusted by the operator's route (`static`), or was marked trusted
later by an operator's session, whatever its source. A registration never writes the mark
(`dyn_register_untrusted`). -/
theorem trusted_is_operator (XE : XEnv) (xs : List (Time × XEv)) (cid : Nat)
    (h : isTrusted (xrun XE x0 xs) cid = true) :
    ∃ m ∈ (xrun XE x0 xs).cm, m.id = cid ∧
      ((m.trusted = true ∧ m.src = .static) ∨ ∃ a, (cid, a) ∈ (xrun XE x0 xs).tby ∧ a ∈ XE.ops) := by
  simp only [isTrusted, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, hm, hi, ht | ⟨p, hp, hpi⟩⟩ := h
  · exact ⟨m, hm, hi, .inl ⟨ht, created_trusted_static XE xs m hm (.inr ht)⟩⟩
  · refine ⟨m, hm, hi, .inr ⟨p.2, by rw [← hpi]; exact hp, trustOk_run (XE := XE) (by simp [TrustOk, x0]) xs p hp⟩⟩

/-! ## Law S8: the grant is ended by its person or an operator; introspection follows -/

/-- Law S8, ASVS V10.7.3 and V10.4.9 (the user revokes her consents) ("a grant is ended by its owner
only"): the disconnect route succeeds only for a browser session of the grant's user, and is `OAuth`'s `unconsent`
(so `grant_revoke_kills` holds of it). -/
theorem disconnect_owner_only {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {gid : Nat}
    (h : xstep XE X t (.disconnect tok gid) = (X', true)) :
    ∃ r g, sess {} XE X t tok = some r ∧ grantOf X.o gid = some g ∧ r.actor = userActor g.user ∧
      X'.o = (ostep XE.E X.o t (.unconsent gid)).1 := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  rcases hg : grantOf X.o gid with _ | g
  · simp [xstep, xstepW, hs, hg] at h
  by_cases ho : r.actor = userActor g.user
  · simp only [xstep, xstepW, hs, hg, ho, decide_true, Bool.or_true, ite_true] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨r, g, rfl, rfl, ho, rfl⟩
  · simp [xstep, xstepW, hs, hg, ho] at h

/-- Law S8, ASVS V7.4.5 (an administrator ends a connection): the operator's revoke route succeeds only for a
browser session of an operator, and is `OAuth`'s `unconsent`. -/
theorem revokeOp_operator_only {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {gid : Nat}
    (h : xstep XE X t (.revokeOp tok gid) = (X', true)) :
    ∃ r, sess {} XE X t tok = some r ∧ r.actor ∈ XE.ops ∧ X'.o = (ostep XE.E X.o t (.unconsent gid)).1 := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  rcases hg : grantOf X.o gid with _ | g
  · simp [xstep, xstepW, hs, hg] at h
  by_cases ho : r.actor ∈ XE.ops
  · simp only [xstep, xstepW, hs, hg, ho, decide_true, Bool.or_true, ite_true] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨r, rfl, ho, rfl⟩
  · simp [xstep, xstepW, hs, hg, ho] at h

/-- Law S8b: the client delete is accepted only from an operator's browser session (as `revokeOp_operator_only`). -/
theorem deleteClient_operator_only {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {cid : Nat}
    (h : xstep XE X t (.deleteClient tok cid) = (X', true)) :
    ∃ r, sess {} XE X t tok = some r ∧ r.actor ∈ XE.ops ∧ X'.o = delO X cid t := by
  rcases hs : sess {} XE X t tok with _ | r
  · simp [xstep, xstepW, hs] at h
  by_cases ho : r.actor ∈ XE.ops
  · refine ⟨r, rfl, ho, ?_⟩
    simp only [xstep, xstepW] at h
    split at h
    · split at h
      · exact congrArg XSt.o (Prod.mk.inj h).1.symm
      · exact absurd (Prod.mk.inj h).2 (by simp)
    · exact absurd (Prod.mk.inj h).2 (by simp)
  · simp [xstep, xstepW, hs, ho] at h

/-- Law S8 over every route: a grant revoked after a step was revoked before, unless the step is the person's
disconnect (`disconnect_owner_only`) or the operator's revoke (`revokeOp_operator_only`) of that grant, or the
delete of the grant's client from an operator's browser session (the third writer, the Go's trigger:
`client_delete_revokes_grants`, `deleteClient_operator_only`), or the client's own metadata document found changed
(`doc_change_revokes_grants`): that writer has no actor, it is the fetch of the document its host serves. -/
theorem only_owner_or_operator_revokes {XE : XEnv} {X : XSt} {t : Time} {e : XEv}
    (h1 : ∀ tok gid, e ≠ .disconnect tok gid) (h2 : ∀ tok gid, e ≠ .revokeOp tok gid) :
    ∀ g ∈ (xstep XE X t e).1.o.grants, g.revoked = true →
      g ∈ X.o.grants ∨
        (∃ tok r, e = .deleteClient tok g.client ∧ sess {} XE X t tok = some r ∧ r.actor ∈ XE.ops) ∨
        e = .docChanged g.client := by
  rcases xstep_o XE X t e with h | ⟨e', h, hu | ⟨tok, gid, -, he | he⟩⟩ | ⟨s', h, -⟩ | ⟨cid, hcid, h⟩ |
      ⟨tok, rid, -, h⟩
  · rw [h]; exact fun g hg _ => .inl hg
  · rw [h]; exact fun g hg hr => .inl (ostep_grants hu g hg hr)
  · exact absurd he (h1 tok gid)
  · exact absurd he (h2 tok gid)
  · rw [h]; exact fun g hg _ => .inl hg
  · intro g hg _
    rcases hcid with ⟨tok, rfl⟩ | rfl
    · rcases hs : sess {} XE X t tok with _ | r
      · exact .inl (by simpa [xstep, xstepW, hs] using hg)
      by_cases ho : r.actor ∈ XE.ops
      · rw [h] at hg
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
        by_cases hc : g0.client = cid
        · exact .inr (.inl ⟨tok, r, by simp [hc], hs, ho⟩)
        · exact .inl (by simpa [hc] using hg0)
      · exact .inl (by simpa [xstep, xstepW, hs, ho] using hg)
    · rw [h] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      by_cases hc : g0.client = cid
      · exact .inr (.inr (by simp [hc]))
      · exact .inl (by simpa [hc] using hg0)
  · rw [h]; exact fun g hg _ => .inl hg

/-- Law S8, RFC 7662 2.2 and 4 ("inactive" for a revoked token; every check, revocation included) and RFC 7009 2:
after the person's disconnect, and any later events of the routes, no token of a family hung on the grant verifies
for any audience at any time: introspection (`introspect`: `Tokens.verify` at the calling client's resource,
`introspect_active`) answers inactive for each of them, whoever calls. -/
theorem disconnect_ends_introspection {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {tok : Token}
    {gid : Nat} (h : xstep XE X t (.disconnect tok gid) = (X', true)) (xs : List (Time × XEv)) :
    ∀ t' caller tok' r, verify XE.E.H (xrun XE X' xs).o.tok t' tok' caller = some r → r.family ∉ famsOf X.o gid := by
  obtain ⟨-, g, -, hg, -, ho⟩ := disconnect_owner_only h
  have hs' : OInv XE.E X'.o := ho ▸ (ostep_ok hs t (.unconsent gid)).1
  have hd : Dead (famsOf X.o gid) X'.o.tok := by
    rw [ho]; simp only [ostep, ostepW, hg, revokeO]
    exact dead_revokeFams t (famsOf_lt hs gid)
  intro t' caller tok' r hv
  exact dead_verify (xrun_dead XE hs' hd xs) hv

/-- The operator's revoke ends the connection for good (the `revokeOp` half of `disconnect_ends_introspection`). -/
theorem revokeOp_kills {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {tok : Token} {gid : Nat}
    (h : xstep XE X t (.revokeOp tok gid) = (X', true)) (xs : List (Time × XEv)) :
    ∀ t' tok' a r, verify XE.E.H (xrun XE X' xs).o.tok t' tok' a = some r → r.family ∉ famsOf X.o gid := by
  obtain ⟨-, -, -, hX⟩ := revokeOp_operator_only h
  rcases hg : grantOf X.o gid with _ | g
  · simp only [xstep, xstepW] at h; split at h <;> simp_all
  · obtain ⟨hk, hf⟩ := x_grant_revoke_kills hs hg hX xs
    exact fun t' tok' a r hv => hf ▸ hk t' tok' a r hv

/-! ## Law S10: introspection (RFC 7662) -/

/-- Law S10, RFC 7662 2.1 ("the protected resource MUST authenticate", "the endpoint MUST require some form of
authorization") and 4 (the server authenticates the caller): a caller that does not authenticate as its client
(no secret, a wrong one, an unknown client), or whose client is public or names no resource, learns `active:false`
for every token. -/
theorem introspect_needs_resource {XE : XEnv} {X : XSt} {t : Time} {cid : Nat} {cr : Cred}
    (h : authOk X cid cr = false ∨ resOf X cid = none) (tok : Token) : introspect XE X t cid cr tok = false := by
  unfold introspect introspectW
  rcases h with h | h
  · split <;> simp [h]
  · simp [h]

/-- Law S10, RFC 7662 2.2 and 4 ("whether the token may be used at the calling protected resource": every check of
the Verifier) and 5 (no `sub` to an unintended party): an active answer means the caller authenticated with its
secret as a confidential client whose row names resource `a`, and the token verifies at `a` (a live row whose
audiences hold `a`). So a resource server never learns of a token not meant for it. -/
theorem introspect_active {XE : XEnv} {X : XSt} {t : Time} {cid : Nat} {cr : Cred} {tok : Token}
    (h : introspect XE X t cid cr tok = true) :
    ∃ m a r, X.cm.find? (fun m => decide (m.id = cid)) = some m ∧ m.conf = true ∧ m.res = some a ∧ cr = .ok ∧
      verify XE.E.H X.o.tok t tok a = some r ∧ alive t r = true ∧ a ∈ r.aud := by
  unfold introspect introspectW resOf at h
  rcases hf : X.cm.find? (fun m => decide (m.id = cid)) with _ | m
  · simp [hf] at h
  cases hc : m.conf
  · simp [hf, hc] at h
  rcases ha : m.res with _ | a
  · simp [hf, hc, ha] at h
  simp only [hf, hc, ha, Option.bind_some, ite_true, x0_noIntrospectAuth, Bool.false_or, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  obtain ⟨hau, r, hv⟩ := h
  simp only [authOk, hf, hc, ite_true, decide_eq_true_eq] at hau
  obtain ⟨-, -, hal, hra, -⟩ := verify_some hv
  exact ⟨m, a, r, hf, hc, ha, hau, hv, hal, hra⟩

/-! ## `client_credentials` (RFC 6749 4.4, OAuth 2.1 4.2) and secret rotation -/

/-- A failed `client_credentials` request writes at most the throttle: no row, no family. -/
theorem cc_fail {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat} {cr : Cred} {sc : List Scope} {a : Aud} {ba : Token}
    (h : xstep XE X t (.cc cid cr sc a ba) = (X', false)) : X'.o = X.o ∧ X'.ccf = X.ccf ∧ X'.cm = X.cm := by
  simp only [xstep, xstepW] at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · split at h
      · unfold ccIssue at h; dsimp only at h
        split at h
        · simp at h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact ⟨rfl, rfl, rfl⟩

/-- What a successful `client_credentials` request read and wrote. -/
theorem cc_spec {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat} {cr : Cred} {sc : List Scope} {a : Aud} {ba : Token}
    (h : xstep XE X t (.cc cid cr sc a ba) = (X', true)) :
    ∃ m cl u, X.cm.find? (fun m => decide (m.id = cid)) = some m ∧ clientOf X.o cid = some cl ∧ m.actor = some u ∧
      m.conf = true ∧ authOk X cid cr = true ∧ sc.filter (· ∈ cl.allowed) ≠ [] ∧ resOk XE X a = true ∧
      X'.o = { X.o with tok := ⟨X.o.tok.rows ++ [ccRow XE X t u (sc.filter (· ∈ cl.allowed)) a ba],
        X.o.tok.nextFam + 1⟩ } ∧
      X'.ccf = X.ccf ++ [⟨X.o.tok.nextFam, cid, cl.ceil⟩] ∧ X'.cm = X.cm := by
  simp only [xstep, xstepW] at h
  split at h
  · simp at h
  · rename_i ha
    split at h
    · rename_i m cl hm hcl
      split at h
      · rename_i u hu
        unfold ccIssue at h; dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          have hmi : m.id = cid := by simpa using (find_mem hm).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.isEmpty_eq_false_iff] at hc
          obtain ⟨⟨⟨⟨⟨hconf, hne⟩, hres⟩, -⟩, -⟩, -⟩ := hc
          exact ⟨m, cl, u, hm, hcl, hu, hconf, by simpa using ha, hne, hres, rfl, by rw [hmi], rfl⟩
        · simp at h
      · simp at h
    · simp at h

/-- Law CC 1, RFC 6749 4.4 and 3.2.1 ("the client MUST authenticate"; "MUST only be used by confidential clients"),
OAuth 2.1 4.2: a `client_credentials` token is issued only to a client that authenticated with its secret, whose row
is confidential and names an actor. A public client, a client without an actor, or a wrong or absent secret gets none. -/
theorem cc_authenticated {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat} {cr : Cred} {sc : List Scope} {a : Aud}
    {ba : Token} (h : xstep XE X t (.cc cid cr sc a ba) = (X', true)) :
    cr = .ok ∧ ∃ m, X.cm.find? (fun m => decide (m.id = cid)) = some m ∧ m.conf = true ∧ m.actor.isSome := by
  obtain ⟨m, -, u, hm, -, hu, hc, ha, -⟩ := cc_spec h
  simp only [authOk, hm, hc, ite_true, decide_eq_true_eq] at ha
  exact ⟨ha, m, hm, hc, by simp [hu]⟩

/-- Law CC 3, RFC 6749 4.4.2 and 3.3 (the scope is the client's), RFC 8707 2 (`invalid_target`), the plan's
`code_resources` set: the one row written acts as the client's actor, holds only scopes the client is allowed and
asked (at least one), and the one audience asked, which is the server's own or a resource server's row. -/
theorem cc_bounded {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat} {cr : Cred} {sc : List Scope} {a : Aud}
    {ba : Token} (h : xstep XE X t (.cc cid cr sc a ba) = (X', true)) :
    ∃ cl u z, clientOf X.o cid = some cl ∧ (X.cm.find? fun m => decide (m.id = cid)).bind (·.actor) = some u ∧
      X'.o.tok.rows = X.o.tok.rows ++ [z] ∧ z.actor = userActor u ∧ z.scopes ≠ [] ∧
      (∀ x ∈ z.scopes, x ∈ cl.allowed ∧ x ∈ sc) ∧ z.aud = [a] ∧ (a ∈ XE.own ∨ ∃ m ∈ X.cm, m.conf = true ∧ m.res = some a) := by
  obtain ⟨m, cl, u, hm, hcl, hu, -, -, hne, hres, ho, -⟩ := cc_spec h
  refine ⟨cl, u, _, hcl, by simp [hm, hu], by rw [ho], rfl, hne, fun x hx => ?_, rfl, ?_⟩
  · simp only [ccRow, mk, List.mem_filter, decide_eq_true_eq] at hx; exact ⟨hx.2, hx.1⟩
  · simpa [resOk, List.any_eq_true] using hres

/-- Law CC 4, RFC 6749 4.4.3 ("a refresh token SHOULD NOT be included"), OAuth 2.1 4.2: the request writes ONE access
row in a fresh family, no refresh row, no grant, no code, no issued family; the client rows are unchanged. -/
theorem cc_no_refresh {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat} {cr : Cred} {sc : List Scope} {a : Aud}
    {ba : Token} (h : xstep XE X t (.cc cid cr sc a ba) = (X', true)) :
    ∃ z, X'.o.tok.rows = X.o.tok.rows ++ [z] ∧ z.kind = .access ∧ z.family = X.o.tok.nextFam ∧ z.parent = none ∧
      X'.o.grants = X.o.grants ∧ X'.o.codes = X.o.codes ∧ X'.o.issued = X.o.issued ∧ X'.o.clients = X.o.clients ∧
      X'.cm = X.cm := by
  obtain ⟨m, cl, u, -, -, -, -, -, -, -, ho, -, hcm⟩ := cc_spec h
  exact ⟨ccRow XE X t u (sc.filter (· ∈ cl.allowed)) a ba, by rw [ho], rfl, rfl, rfl, by rw [ho], by rw [ho],
    by rw [ho], by rw [ho], hcm⟩

/-- A `client_credentials` token is never a browser session (its family names a client), so it never stands for a
person at `/authorize`, the consent, the registrations, the ceiling change, the disconnect or the delete. -/
theorem cc_not_session {XE : XEnv} {X : XSt} {t : Time} {tok : Token} {r : Row} (h : sess {} XE X t tok = some r) :
    isCC X r.family = false := by
  unfold sess at h
  split at h
  · split_ifs at h with hc
    · cases h; exact (by simpa using hc : famOf X r.family = none ∧ isCC X r.family = false).2
  · cases h

theorem xstep_ccf (XE : XEnv) (X : XSt) (t : Time) (e : XEv) (h1 : ∀ e', e ≠ .o e')
    (h2 : ∀ cid cr sc a ba, e ≠ .cc cid cr sc a ba) : (xstep XE X t e).1.ccf = X.ccf := by
  cases e with
  | o e => exact absurd rfl (h1 e)
  | cc cid cr sc a ba => exact absurd rfl (h2 cid cr sc a ba)
  | _ => all_goals (simp only [xstep, xstepW, regRow, refreshGo]; repeat' split) <;> rfl

/-- The invariant of the `client_credentials` families: older than the next family, and never of kind person. -/
def CcOk (X : XSt) : Prop := ∀ c ∈ X.ccf, c.fam < X.o.tok.nextFam ∧ c.kind ≠ .person

theorem ccOk_step (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) (hd : PinOk X) (hc : CcOk X) (t : Time) (e : XEv) :
    CcOk (xstep XE X t e).1 := by
  have hn := moves_nextFam (xstep_ok XE hs t e).2
  by_cases ho : ∃ e', e = .o e'
  · obtain ⟨e', rfl⟩ := ho
    simp only [xstep, xstepW]
    split
    · exact hc
    · have hn' := moves_nextFam (ostep_ok hs t e').2.1
      intro c hcm
      rcases List.mem_append.1 hcm with hcm | hcm
      · exact ⟨Nat.lt_of_lt_of_le (hc c hcm).1 hn', (hc c hcm).2⟩
      · unfold ccMint at hcm
        split at hcm
        · rename_i tok q _ _
          split at hcm
          · rename_i hok
            split at hcm
            · split at hcm
              · rename_i c0 hc0
                simp only [List.mem_singleton] at hcm
                subst hcm
                have hm : (ostep XE.E X.o t (.base (.mint tok q))).1.tok.nextFam = X.o.tok.nextFam + 1 :=
                  mint_nextFam (q := q) (Prod.ext rfl hok)
                exact ⟨by simp only [hm]; exact Nat.lt_succ_self _, (hc c0 (find_mem hc0).1).2⟩
              · simp at hcm
            · simp at hcm
          · simp at hcm
        · simp at hcm
  by_cases hcc : ∃ cid cr sc a ba, e = .cc cid cr sc a ba
  · obtain ⟨cid, cr, sc, a, ba, rfl⟩ := hcc
    rcases hx : xstep XE X t (.cc cid cr sc a ba) with ⟨X', b⟩
    rw [hx] at hn
    cases b
    · obtain ⟨ho', hf, -⟩ := cc_fail hx
      intro c hcm
      rw [hf] at hcm
      exact ⟨Nat.lt_of_lt_of_le (hc c hcm).1 hn, (hc c hcm).2⟩
    · obtain ⟨m, cl, u, hm, hcl, hu, -, -, -, -, ho', hf, -⟩ := cc_spec hx
      intro c hcm
      rw [hf] at hcm
      rcases List.mem_append.1 hcm with hcm | hcm
      · exact ⟨Nat.lt_of_lt_of_le (hc c hcm).1 hn, (hc c hcm).2⟩
      · simp only [List.mem_singleton] at hcm
        subst hcm
        refine ⟨by rw [ho']; exact Nat.lt_succ_self _, ?_⟩
        obtain ⟨hclm, hcli⟩ := clientOf_some hcl
        obtain ⟨hmm, hmi⟩ := find_mem hm
        refine hd.1 cl hclm ?_
        simp only [pinned, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨m, hmm, by simpa [hcli] using hmi, by simp [hu]⟩
  simp only [not_exists] at ho hcc
  intro c hcm
  rw [xstep_ccf XE X t e ho hcc] at hcm
  exact ⟨Nat.lt_of_lt_of_le (hc c hcm).1 hn, (hc c hcm).2⟩

theorem ccOk_run (XE : XEnv) {X : XSt} (hs : OInv XE.E X.o) (hd : PinOk X) (hc : CcOk X) (xs : List (Time × XEv)) :
    CcOk (xrun XE X xs) := by
  induction xs generalizing X with
  | nil => exact hc
  | cons te xs ih =>
    exact ih (xstep_ok XE hs te.1 te.2).1 (pinOk_step hd te.1 te.2) (ccOk_step XE hs hd hc te.1 te.2)

/-- Law CC 2, extends `issued_not_person` (RFC 6749 4.4: the client acts on its own behalf):
in every reachable state a `client_credentials` family, and a key minted with one of its tokens, has a kind that is
not person; at the request it is the client's ceiling (`cc_spec`). -/
theorem cc_not_person (XE : XEnv) (xs : List (Time × XEv)) : ∀ c ∈ (xrun XE x0 xs).ccf, c.kind ≠ .person :=
  fun c hc => (ccOk_run XE (oinv_st0 XE.E) pinOk_x0 (by simp [CcOk, x0]) xs c hc).2

/-- Law CC 5, extends S9 (`created_trusted_static`, `resource_static`): in every reachable state a client row with an actor
was written by the operator's route, is confidential, and its client's ceiling is not person (at its registration
and after any ceiling change). -/
theorem cc_actor_static (XE : XEnv) (xs : List (Time × XEv)) :
    ∀ m ∈ (xrun XE x0 xs).cm, m.actor.isSome → m.src = .static ∧ m.conf = true ∧
      ∀ cl ∈ (xrun XE x0 xs).o.clients, cl.id = m.id → cl.ceil ≠ .person := by
  intro m hm ha
  have k := staticOk_run (XE := XE) (by simp [StaticOk, x0]) xs m hm (.inr (.inr (.inr ha)))
  refine ⟨k.1, k.2.2 ha, fun cl hcl hid => (pinOk_run pinOk_x0 xs).1 cl hcl ?_⟩
  simp only [pinned, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨m, hm, hid.symm, ha⟩

/-- Law CC 6 (the Go's `client_deleted` trigger; RFC 7009 2 and RFC 7662 2.2: a revoked token is inactive): after
the operator deletes a client, the client no longer authenticates, and no token of a family that named it (its
`client_credentials` families, the keys minted with them, the families issued through it, the families of its
grants) verifies for any audience at any time, after any later routes. -/
theorem client_delete_revokes {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) (hc : CcOk X) {t : Time} {tok : Token}
    {cid : Nat} (h : xstep XE X t (.deleteClient tok cid) = (X', true)) (xs : List (Time × XEv)) :
    (∀ cr, authOk X' cid cr = false) ∧
      ∀ t' a tok' r, verify XE.E.H (xrun XE X' xs).o.tok t' tok' a = some r → r.family ∉ delFams X cid := by
  have hX : X' = { X with cm := X.cm.filter (fun m => !decide (m.id = cid)), o := delO X cid t } := by
    simp only [xstep, xstepW] at h
    split at h
    · split at h
      · exact (Prod.mk.inj h).1.symm
      · exact absurd (Prod.mk.inj h).2 (by simp)
    · exact absurd (Prod.mk.inj h).2 (by simp)
  have hf : ∀ f ∈ delFams X cid, f < X.o.tok.nextFam := by
    intro f hf
    simp only [delFams, ccFams, viaFams, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hf
    rcases hf with (⟨c, ⟨hcm, -⟩, rfl⟩ | ⟨m, ⟨hm, -⟩, rfl⟩) | ⟨g, -, hg⟩
    · exact (hc c hcm).1
    · exact hs.metaFam m hm
    · exact famsOf_lt hs g.id f hg
  have hs' : OInv XE.E X'.o := by
    rw [hX]; exact (delO_ok XE hs cid t).1
  have hd : Dead (delFams X cid) X'.o.tok := by
    rw [hX]; exact dead_revokeFams t hf
  refine ⟨fun cr => ?_, fun t' a tok' r hv => dead_verify (xrun_dead XE hs' hd xs) hv⟩
  have : (X.cm.filter fun m => !decide (m.id = cid)).find? (fun m => decide (m.id = cid)) = none :=
    List.find?_eq_none.2 fun m hm => by simp only [List.mem_filter] at hm; simpa using hm.2
  rw [hX]; simp [authOk, this]

/-- Law CC 6 in every reachable state: its hypotheses hold there (`xoinv`, `ccOk_run`). -/
theorem client_delete_revokes_reach {XE : XEnv} (xs : List (Time × XEv)) {X' : XSt} {t : Time} {tok : Token}
    {cid : Nat} (h : xstep XE (xrun XE x0 xs) t (.deleteClient tok cid) = (X', true)) (ys : List (Time × XEv)) :
    (∀ cr, authOk X' cid cr = false) ∧ ∀ t' a tok' r, verify XE.E.H (xrun XE X' ys).o.tok t' tok' a = some r →
      r.family ∉ delFams (xrun XE x0 xs) cid :=
  client_delete_revokes (xoinv XE xs) (ccOk_run XE (oinv_st0 XE.E) pinOk_x0 (by simp [CcOk, x0]) xs) h ys

/-- `client_credentials` hangs a key minted with one of its tokens on the same client (`ccMint`): the key's family
names the client, so the client delete revokes it (`client_delete_revokes`). -/
theorem cc_key_hung {XE : XEnv} {X : XSt} {t : Time} {tok : Token} {q : MintReq} {mr : Row} {c : CCF}
    (hv : verify XE.E.H X.o.tok t tok XE.E.c.api = some mr)
    (hc : X.ccf.find? (fun c => decide (c.fam = mr.family)) = some c)
    (hok : (xstep XE X t (.o (.base (.mint tok q)))).2 = true) :
    X.o.tok.nextFam ∈ ccFams (xstep XE X t (.o (.base (.mint tok q)))).1 c.client := by
  have hok' : (ostep XE.E X.o t (.base (.mint tok q))).2 = true := hok
  simp only [xstep, xstepW, gated, Bool.false_eq_true, ite_false, ccFams, ccMint, hok', ite_true, hv, hc]
  simp

theorem ostep_ids {E : Env} {s : OSt} {t : Time} {e : Ev} :
    ∀ cl ∈ s.clients, ∃ cl' ∈ (ostep E s t e).1.clients, cl'.id = cl.id := by
  intro cl hcl
  cases e with
  | register tok cl0 =>
    simp only [ostep, ostepW]
    split
    · split_ifs
      · exact ⟨cl, List.mem_append_left _ hcl, rfl⟩
      · exact ⟨cl, hcl, rfl⟩
    · exact ⟨cl, hcl, rfl⟩
  | setCeil tok cid k =>
    simp only [ostep, ostepW]
    split
    · split_ifs
      · exact ⟨_, List.mem_map.2 ⟨cl, hcl, rfl⟩, by split_ifs with e <;> simp [e]⟩
      · exact ⟨cl, hcl, rfl⟩
    · exact ⟨cl, hcl, rfl⟩
  | base e => exact ⟨cl, by rw [ostep_clients (by intros; simp) (by intros; simp)]; exact hcl, rfl⟩
  | consent tok u gid cid sc => exact ⟨cl, by rw [ostep_clients (by intros; simp) (by intros; simp)]; exact hcl, rfl⟩
  | authorize q => exact ⟨cl, by rw [ostep_clients (by intros; simp) (by intros; simp)]; exact hcl, rfl⟩
  | redeem q => exact ⟨cl, by rw [ostep_clients (by intros; simp) (by intros; simp)]; exact hcl, rfl⟩
  | unconsent gid => exact ⟨cl, by rw [ostep_clients (by intros; simp) (by intros; simp)]; exact hcl, rfl⟩

theorem regRow_cm {XE : XEnv} {X : XSt} {t : Time} {tok : Token} {cl : Client} {m : CMeta} :
    ∀ m' ∈ (regRow XE X t tok cl m).1.cm, m' ∈ X.cm ∨ (m' = m ∧ ∀ y ∈ X.o.clients, y.id ≠ cl.id) := by
  intro m' hm'
  rcases regRow_cases XE X t tok cl m with h | ⟨s', hs, h⟩
  · rw [h] at hm'; exact .inl hm'
  · rw [h] at hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact .inl hm'
    · obtain ⟨-, -, -, -, hf⟩ := register_spec hs
      exact .inr ⟨by simpa using hm', hf⟩

/-- A provider row after a route was there before, or is a registration's row for an id no client had. -/
theorem xstep_cm (XE : XEnv) (X : XSt) (t : Time) (e : XEv) :
    ∀ m ∈ (xstep XE X t e).1.cm, m ∈ X.cm ∨ ∃ cl : Client, m.id = cl.id ∧ ∀ y ∈ X.o.clients, y.id ≠ cl.id := by
  have reg : ∀ tok cl (m0 : CMeta), m0.id = cl.id → ∀ m ∈ (regRow XE X t tok cl m0).1.cm,
      m ∈ X.cm ∨ ∃ cl : Client, m.id = cl.id ∧ ∀ y ∈ X.o.clients, y.id ≠ cl.id := by
    intro tok cl m0 hid m hm
    rcases regRow_cm m hm with h | ⟨rfl, hf⟩
    · exact .inl h
    · exact .inr ⟨cl, hid, hf⟩
  have keep : ∀ e : XEv, (∀ tok cl c tr rs act, e ≠ .registerOp tok cl c tr rs act) → (∀ tok cl, e ≠ .registerApi tok cl) →
      (∀ tok cl, e ≠ .registerDyn tok cl) → (∀ tok cid k, e ≠ .setCeil tok cid k) →
      (∀ tok cid, e ≠ .deleteClient tok cid) → ∀ m ∈ (xstep XE X t e).1.cm,
        m ∈ X.cm ∨ ∃ cl : Client, m.id = cl.id ∧ ∀ y ∈ X.o.clients, y.id ≠ cl.id :=
    fun e h1 h2 h3 h4 h5 m hm => .inl ((xstep_keeps_clients XE X t e h1 h2 h3 h4 h5).1 ▸ hm)
  cases e with
  | setTrust tok cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | docChanged cid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | deny tok rid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | registerOp tok cl c tr rs act | registerApi tok cl | registerDyn tok cl | setCeil tok cid k
  | deleteClient tok cid =>
    simp only [xstep, xstepW]
    repeat' split
    all_goals first
      | exact reg _ _ _ rfl
      | exact fun m hm => .inl hm
      | exact fun m hm => .inl (List.mem_filter.1 hm).1
  | o e => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | consent tok u gid cid sc res => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | authorize q x => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | redeem q cr => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | refresh cid cr tok ba br => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | disconnect tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | revokeOp tok gid => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | cc cid cr sc a ba => exact keep _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- A deleted client: no provider row names it, and the `OAuth` client row keeps its id (so no route registers it
again). -/
def Gone (X : XSt) (cid : Nat) : Prop := (∀ m ∈ X.cm, m.id ≠ cid) ∧ ∃ cl ∈ X.o.clients, cl.id = cid

theorem gone_step {XE : XEnv} {X : XSt} {cid : Nat} (hg : Gone X cid) (t : Time) (e : XEv) :
    Gone (xstep XE X t e).1 cid := by
  obtain ⟨hm, cl, hcl, hci⟩ := hg
  refine ⟨fun m hm' => ?_, ?_⟩
  · rcases xstep_cm XE X t e m hm' with h | ⟨c, hid, hf⟩
    · exact hm m h
    · rw [hid]; exact fun h => hf cl hcl (hci.trans h.symm)
  · rcases xstep_o XE X t e with h | ⟨e', h, -⟩ | ⟨s', h, -⟩ | ⟨cid, -, h⟩ | ⟨tok, rid, -, h⟩
    · rw [h]; exact ⟨cl, hcl, hci⟩
    · rw [h]; obtain ⟨c', h1, h2⟩ := ostep_ids cl hcl; exact ⟨c', h1, h2.trans hci⟩
    · rw [h]; exact ⟨cl, hcl, hci⟩
    · rw [h]; exact ⟨cl, hcl, hci⟩
    · rw [h]; exact ⟨cl, hcl, hci⟩

theorem gone_run {XE : XEnv} {X : XSt} {cid : Nat} (hg : Gone X cid) (ys : List (Time × XEv)) :
    Gone (xrun XE X ys) cid := by
  induction ys generalizing X with
  | nil => exact hg
  | cons te ys ih => exact ih (gone_step hg te.1 te.2)

theorem gone_authOk {X : XSt} {cid : Nat} (hg : Gone X cid) (cr : Cred) : authOk X cid cr = false := by
  have : X.cm.find? (fun m => decide (m.id = cid)) = none :=
    List.find?_eq_none.2 fun m hm => by simpa using hg.1 m hm
  simp [authOk, this]

/-- Law CC 6, for good: after the operator deletes a client that had a provider row, no later routes make it
authenticate again, so it gets no new token (`redeem`, `refresh`, `cc` and introspection need `authOk`). Without the
row before the delete it is false: deleting an id no client has, then registering that id, authenticates. -/
theorem client_delete_final {XE : XEnv} {X X' : XSt} (hd : PinOk X) {t : Time} {tok : Token} {cid : Nat}
    (hex : ∃ m ∈ X.cm, m.id = cid) (h : xstep XE X t (.deleteClient tok cid) = (X', true)) (ys : List (Time × XEv))
    (cr : Cred) : authOk (xrun XE X' ys) cid cr = false := by
  have hX : X' = { X with cm := X.cm.filter (fun m => !decide (m.id = cid)), o := delO X cid t } := by
    simp only [xstep, xstepW] at h
    split at h
    · split at h
      · exact (Prod.mk.inj h).1.symm
      · exact absurd (Prod.mk.inj h).2 (by simp)
    · exact absurd (Prod.mk.inj h).2 (by simp)
  obtain ⟨m, hm, hmi⟩ := hex
  obtain ⟨cl, hcl, hci⟩ := hd.2 m hm
  have hg : Gone X' cid := by
    rw [hX]
    exact ⟨fun m hm => by simp only [List.mem_filter] at hm; simpa using hm.2, cl, hcl, hci.trans hmi⟩
  exact gone_authOk (gone_run hg ys) cr

/-! ## The client delete withdraws the grants; the deny consumes the request -/

/-- Law S8b (the Go's trigger `client_deleted`, `TestDeletingAClientRevokesItsGrantsAndTokens`,
`TestAHardDeleteOfAClientRevokesItsGrantsAndTokens`; ASVS V10.4.9): after the operator deletes a client, every grant
of it is revoked and stays revoked over any later routes, and no family is hung on it again. -/
theorem delO_grants {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {cid : Nat} (hX : X'.o = delO X cid t)
    {g : Consent} (hg : g ∈ X.o.grants) (hgc : g.client = cid) (ys : List (Time × XEv)) :
    (∃ g' ∈ (xrun XE X' ys).o.grants, g'.id = g.id ∧ g'.revoked = true) ∧
      famsOf (xrun XE X' ys).o g.id = famsOf X.o g.id := by
  have hs' : OInv XE.E X'.o := hX ▸ (delO_ok XE hs cid t).1
  have hm : { g with revoked := true } ∈ X'.o.grants := by
    rw [hX]; exact List.mem_map.2 ⟨g, hg, by simp [hgc]⟩
  obtain ⟨h1, h2⟩ := x_grant_frozen XE hs' hm rfl rfl ys
  exact ⟨h1, h2.trans (by rw [hX]; rfl)⟩

theorem delete_o {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {cid : Nat}
    (h : xstep XE X t (.deleteClient tok cid) = (X', true)) : X'.o = delO X cid t := by
  simp only [xstep, xstepW] at h
  split at h
  · split at h
    · exact congrArg XSt.o (Prod.mk.inj h).1.symm
    · exact absurd (Prod.mk.inj h).2 (by simp)
  · exact absurd (Prod.mk.inj h).2 (by simp)

theorem docChanged_o {XE : XEnv} {X X' : XSt} {t : Time} {cid : Nat}
    (h : xstep XE X t (.docChanged cid) = (X', true)) : X'.o = delO X cid t := by
  simp only [xstep, xstepW] at h
  split at h
  · exact congrArg XSt.o (Prod.mk.inj h).1.symm
  · exact absurd (Prod.mk.inj h).2 (by simp)

/-- Law S8b (the Go's trigger `client_deleted`, `TestDeletingAClientRevokesItsGrantsAndTokens`,
`TestAHardDeleteOfAClientRevokesItsGrantsAndTokens`; ASVS V10.4.9): after the operator deletes a client, every grant
of it is revoked and stays revoked over any later routes, and no family is hung on it again. -/
theorem client_delete_revokes_grants {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {tok : Token}
    {cid : Nat} (h : xstep XE X t (.deleteClient tok cid) = (X', true)) {g : Consent} (hg : g ∈ X.o.grants)
    (hgc : g.client = cid) (ys : List (Time × XEv)) :
    (∃ g' ∈ (xrun XE X' ys).o.grants, g'.id = g.id ∧ g'.revoked = true) ∧
      famsOf (xrun XE X' ys).o g.id = famsOf X.o g.id :=
  delO_grants hs (delete_o h) hg hgc ys

/-- Law S8c (CIMD 27 and 6.1, `cimd.go`'s refetch: "the consents were given to another document"): after the
provider finds a client's metadata document changed, every grant of the client is revoked and stays revoked, no
family is hung on it again, and its tokens are revoked as by the delete (`delO`); `/authorize` never answers a code on
such a grant (`doc_change_no_code`): the person consents to the new document. The Go withdraws them by `ClientMark`'s
design, the mark and the tokens in one transaction, then the grants by chunks: this law is the state after the whole
pass, and `ClientMark.marked_needs_new_consent` covers every state during it. -/
theorem doc_change_revokes_grants {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {cid : Nat}
    (h : xstep XE X t (.docChanged cid) = (X', true)) {g : Consent} (hg : g ∈ X.o.grants)
    (hgc : g.client = cid) (ys : List (Time × XEv)) :
    (∃ g' ∈ (xrun XE X' ys).o.grants, g'.id = g.id ∧ g'.revoked = true) ∧
      famsOf (xrun XE X' ys).o g.id = famsOf X.o g.id :=
  delO_grants hs (docChanged_o h) hg hgc ys

/-- Law S8b, what it is for: after the delete and any later routes, `/authorize` never answers a code on a grant of
the deleted client (`consented` reads it revoked). A restore of the client row (the core restores a soft-deleted row;
not modelled) therefore finds no live consent: the person is asked again. -/
theorem delO_no_code {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {cid : Nat} (hX : X'.o = delO X cid t)
    {g : Consent} (hg : g ∈ X.o.grants)
    (hgc : g.client = cid) (ys : List (Time × XEv)) {t' : Time} {q : AuthReq} {x : AX} {u : List Char}
    (hq : q.grant = g.id) : answer XE (xrun XE X' ys) t' q x ≠ .code u := by
  intro hc
  obtain ⟨-, -, -, -, -, -, hcons, -, -, -⟩ := answer_code hc
  obtain ⟨⟨g', hg', hi', hr'⟩, -⟩ := delO_grants hs hX hg hgc ys
  have hs1 : OInv XE.E X'.o := hX ▸ (delO_ok XE hs cid t).1
  have hs2 := xoinv_run XE hs1 ys
  simp only [consented, Bool.and_eq_true] at hcons
  obtain ⟨hany, -⟩ := hcons
  rcases hgo : grantOf (xrun XE X' ys).o q.grant with _ | g0
  · simp [hgo] at hany
  · obtain ⟨hg0, hi0⟩ := grantOf_some hgo
    have he : g0 = g' := nd_unique hs2.gnd hg0 hg' (hi0.trans (hq.trans hi'.symm))
    subst he
    simp [hgo, hr'] at hany

theorem client_delete_no_code {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {tok : Token} {cid : Nat}
    (h : xstep XE X t (.deleteClient tok cid) = (X', true)) {g : Consent} (hg : g ∈ X.o.grants)
    (hgc : g.client = cid) (ys : List (Time × XEv)) {t' : Time} {q : AuthReq} {x : AX} {u : List Char}
    (hq : q.grant = g.id) : answer XE (xrun XE X' ys) t' q x ≠ .code u :=
  delO_no_code hs (delete_o h) hg hgc ys hq

theorem doc_change_no_code {XE : XEnv} {X X' : XSt} (hs : OInv XE.E X.o) {t : Time} {cid : Nat}
    (h : xstep XE X t (.docChanged cid) = (X', true)) {g : Consent} (hg : g ∈ X.o.grants)
    (hgc : g.client = cid) (ys : List (Time × XEv)) {t' : Time} {q : AuthReq} {x : AX} {u : List Char}
    (hq : q.grant = g.id) : answer XE (xrun XE X' ys) t' q x ≠ .code u :=
  delO_no_code hs (docChanged_o h) hg hgc ys hq

theorem ostep_reqs {E : Env} {s : OSt} {t : Time} {e : Ev} : ∀ r ∈ s.reqs, r ∈ (ostep E s t e).1.reqs := by
  intro r hr
  cases e <;> simp only [ostep, ostepW, stepAuthorize, stepRedeem, revokeO] <;> (repeat' split) <;>
    first
    | (simp_all; done)
    | (rename_i hi; obtain ⟨-, -, -, -, -, -, -, -, -, hrq, -⟩ := issue_spec hi; rw [hrq]; exact hr)

theorem xstep_reqs (XE : XEnv) (X : XSt) (t : Time) (e : XEv) : ∀ r ∈ X.o.reqs, r ∈ (xstep XE X t e).1.o.reqs := by
  intro r hr
  rcases xstep_o XE X t e with h | ⟨e', h, -⟩ | ⟨s', h, -⟩ | ⟨cid, -, h⟩ | ⟨tok, rid, -, h⟩
  · rw [h]; exact hr
  · rw [h]; exact ostep_reqs r hr
  · rw [h]; exact hr
  · rw [h]; exact hr
  · rw [h]; exact List.mem_append_left _ hr

theorem xrun_reqs (XE : XEnv) {X : XSt} (ys : List (Time × XEv)) : ∀ r ∈ X.o.reqs, r ∈ (xrun XE X ys).o.reqs := by
  induction ys generalizing X with
  | nil => exact fun r hr => hr
  | cons te ys ih => exact fun r hr => ih r (xstep_reqs XE X te.1 te.2 r hr)

theorem stepAuthorize_rid {E : Env} {s : OSt} {t : Time} {q : AuthReq} (h : (stepAuthorize {} E s t q).2 = true) :
    q.rid ∉ s.reqs := by
  intro hm
  revert h
  unfold stepAuthorize
  split <;> simp_all

/-- Law S11 (`consentSubmit` with `decision=deny`: `UPDATE identity.auth_request SET consumed_at`; RFC 6749
4.1.2.1 `access_denied`): an accepted deny consumes the authorization request: after it and any later routes the
request is consumed, and `/authorize` never answers a code for it (`OAuth.stepAuthorize` refuses a consumed request). -/
theorem deny_consumes {XE : XEnv} {X X' : XSt} {t : Time} {tok : Token} {rid : Nat}
    (h : xstep XE X t (.deny tok rid) = (X', true)) (ys : List (Time × XEv)) :
    rid ∈ (xrun XE X' ys).o.reqs ∧
      ∀ t' (q : AuthReq) x u, q.rid = rid → answer XE (xrun XE X' ys) t' q x ≠ .code u := by
  have hX : rid ∈ X'.o.reqs := by
    simp only [xstep, xstepW] at h
    split at h
    · rw [← (Prod.mk.inj h).1]
      change rid ∈ X.o.reqs ++ [rid]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact absurd (Prod.mk.inj h).2 (by simp)
  have hr := xrun_reqs XE ys rid hX
  refine ⟨hr, fun t' q x u hq hc => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hst⟩ := answer_code hc
  exact stepAuthorize_rid hst (hq ▸ hr)

/-- The secrets of a confidential client row: the current one, and the previous one with the instant it
ends (`secret_previous`, `secret_previous_until`). -/
structure Sec where
  cur : Nat
  prev : Option (Nat × Time)

/-- The Go's `secretOK` over the row `clientSQL` reads: the current secret, or the previous one while `until > now()`
(the database clock). `noEnd` (a control) reads the previous one without its end. The routes' `Cred.ok` stands for a
presented value this check accepts at the request's instant. -/
def secOkW (noEnd : Bool) (s : Sec) (t : Time) (v : Nat) : Bool :=
  decide (v = s.cur) || match s.prev with
    | some (p, u) => decide (v = p) && (noEnd || decide (t < u))
    | none => false

def secOk := secOkW false

/-- `z0identity client secret --overlap w` at `t`: the current secret becomes the previous one, ending at `t + w`;
the new one is current. -/
def rotateSec (s : Sec) (t w : Time) (v : Nat) : Sec := ⟨v, some (s.cur, t + w)⟩

/-- Law CC 7, RFC 6749 2.3.1 and 10.3 (credentials kept confidential), ASVS V10.4.8 rotation, the plan's window:
after a rotation at `t` with overlap `w`, the new secret verifies at every instant, the old one at `t'` iff
`t' < t + w` (`--overlap 0`: never from `t`); after a second rotation only the two newest verify, the oldest never
(at most two live). -/
theorem secret_rotate_window (s : Sec) (t w : Time) (v : Nat) (hv : v ≠ s.cur) (t' : Time) :
    secOk (rotateSec s t w v) t' v = true ∧ (secOk (rotateSec s t w v) t' s.cur = true ↔ t' < t + w) ∧
      ∀ t2 w2 v2 x, secOk (rotateSec (rotateSec s t w v) t2 w2 v2) t' x = true → x = v2 ∨ x = v := by
  refine ⟨by simp [secOk, secOkW, rotateSec], ?_, ?_⟩
  · simp [secOk, secOkW, rotateSec, Ne.symm hv]
  · intro t2 w2 v2 x hx
    by_contra hn
    simp only [not_or] at hn
    simp [secOk, secOkW, rotateSec, hn.1, hn.2] at hx

/-! ## Law S1L: the redirect of an RP-Initiated Logout (OpenID RP-Initiated Logout 1.0 §2, §3, §4)

`logout.go` (`readLogout`, `dest`): a logout request may name `post_logout_redirect_uri`. It is followed only with an
`id_token_hint` that the provider signed (an ID token of `X.idt`: one audience, the client; `client_id`, when sent,
equal to it), and only to an address that client registered (`plo`, its `post_logout_redirect_uris`, row data; exact
match); then only when the client is the operator's (`static`) or trusted, or the browser session of the request is
live and its user is the hint's `sub`. Anything else is the module's own page (an invalid request also ends nothing:
a Go test). Anybody may register a `dyn` client and hold an ID token of it, so without the last condition the issuer
would send a stranger's link anywhere that client registered: an open redirector (RFC 9700 §4.11.2). -/

/-- The browser session of the request (its cookie's login) is live and its user is `sub`. -/
def ownSess (XE : XEnv) (X : XSt) (t : Time) (cookie : Option Token) (sub : Uuid) : Bool :=
  match cookie.bind (sess {} XE X t) with
  | some r => decide (r.actor = userActor sub)
  | none => false

theorem ownSess_spec {XE : XEnv} {X : XSt} {t : Time} {cookie : Option Token} {sub : Uuid}
    (h : ownSess XE X t cookie sub = true) :
    ∃ c r, cookie = some c ∧ sess {} XE X t c = some r ∧ r.actor = userActor sub := by
  unfold ownSess at h
  rcases cookie with _ | c
  · simp at h
  · simp only [Option.bind_some] at h
    split at h
    · rename_i r hr; exact ⟨c, r, rfl, hr, by simpa using h⟩
    · simp at h

/-- The destination of a logout: `none` is the module's page. `anyHolder` (a control) follows for any hint holder. -/
def logoutDestW (anyHolder : Bool) (XE : XEnv) (X : XSt) (t : Time) (plo : Nat → List (List Char))
    (cookie : Option Token) (hint : Option IdTok) (dst : Option (List Char)) : Option (List Char) :=
  match hint, dst with
  | some h, some u =>
    if decide (h ∈ X.idt) && decide (u ∈ plo h.aud) &&
        (anyHolder || isStatic X h.aud || isTrusted X h.aud || ownSess XE X t cookie h.sub) then some u
    else none
  | _, _ => none

def logoutDest := logoutDestW false

/-- **Law S1L, the S1 of a logout.** A logout redirects only to an address the hint's client registered,
only with a hint the provider signed, and only for a client the operator made or trusts, or for the browser session
of the hint's own user. -/
theorem logout_redirect_registered {XE : XEnv} {X : XSt} {t : Time} {plo : Nat → List (List Char)}
    {cookie : Option Token} {hint : Option IdTok} {dst : Option (List Char)} {u : List Char}
    (h : logoutDest XE X t plo cookie hint dst = some u) :
    ∃ hd, hint = some hd ∧ dst = some u ∧ hd ∈ X.idt ∧ u ∈ plo hd.aud ∧
      (isStatic X hd.aud = true ∨ isTrusted X hd.aud = true ∨
        ∃ c r, cookie = some c ∧ sess {} XE X t c = some r ∧ r.actor = userActor hd.sub) := by
  unfold logoutDest logoutDestW at h
  rcases hint with _ | hd
  · simp at h
  rcases dst with _ | u'
  · simp at h
  dsimp only at h
  by_cases hc : (decide (hd ∈ X.idt) && decide (u' ∈ plo hd.aud) &&
      (false || isStatic X hd.aud || isTrusted X hd.aud || ownSess XE X t cookie hd.sub)) = true
  · simp only [hc, ite_true, Option.some.injEq] at h
    subst h
    simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, hp⟩, hk⟩ := hc
    refine ⟨hd, rfl, rfl, hi, hp, ?_⟩
    rcases hk with (hs | ht) | hm
    · exact .inl hs
    · exact .inr (.inl ht)
    · exact .inr (.inr (ownSess_spec hm))
  · rw [if_neg hc] at h; cases h

/-- Law S1L over every reachable state ("a client the operator made or trusts" means something
only on a state z0 reaches). In every state a run reaches from the start, a logout redirects only with a hint the
provider signed, to an address the hint's client registered, and only for a client row of source `static` (written by
the operator's route alone: `static_only_by_operator`), for a trusted client whose row was created trusted by that
route or which an operator's session marked (`trusted_is_operator`), or for the browser session of the hint's own
user. -/
theorem logout_redirect_registered_run (XE : XEnv) (xs : List (Time × XEv)) {t : Time}
    {plo : Nat → List (List Char)} {cookie : Option Token} {hint : Option IdTok} {dst : Option (List Char)}
    {u : List Char} (h : logoutDest XE (xrun XE x0 xs) t plo cookie hint dst = some u) :
    ∃ hd, hint = some hd ∧ dst = some u ∧ hd ∈ (xrun XE x0 xs).idt ∧ u ∈ plo hd.aud ∧
      ((∃ m ∈ (xrun XE x0 xs).cm, m.id = hd.aud ∧ m.src = .static) ∨
        (∃ m ∈ (xrun XE x0 xs).cm, m.id = hd.aud ∧
          ((m.trusted = true ∧ m.src = .static) ∨ ∃ a, (hd.aud, a) ∈ (xrun XE x0 xs).tby ∧ a ∈ XE.ops)) ∨
        ∃ c r, cookie = some c ∧ sess {} XE (xrun XE x0 xs) t c = some r ∧ r.actor = userActor hd.sub) := by
  obtain ⟨hd, h1, h2, h3, h4, h5⟩ := logout_redirect_registered h
  refine ⟨hd, h1, h2, h3, h4, ?_⟩
  rcases h5 with hs | ht | ho
  · left
    simpa [isStatic, List.any_eq_true] using hs
  · exact .inr (.inl (trusted_is_operator XE xs hd.aud ht))
  · exact .inr (.inr ho)

/-! ## Witness and controls (OAuth's `E0`: H = id, S256 = prefix `h`; at_hash = id; absolute 50; offline = scope 1;
Alice is the operator) -/

/-- `E0` with audience 9 added: the server's own audiences are 7 and 8, the resource servers' 7 and 9. -/
def XE0 : XEnv := ⟨{ E0 with c := { cz with auds := [7, 8, 9] } }, id, 50, 1, [userActor alice], [7, 8], fun _ _ => some true⟩
def ax0 : AX := ⟨false, false, false, 0, none, false⟩
def axNone : AX := { ax0 with pNone := true }
/-- A resource server's client row: client 12, confidential, resource 7 (registered by the operator). -/
def rs12 : Client := ⟨12, [['r']], [1], .agent, [], .unknown, []⟩
/-- Alice logs in (family 0), registers ChatGPT through the stranger's route (client 7, dyn, public, ceiling agent),
as the operator registers resource server 12 (resource 7), consents (grant 1, scope 1, resource 7), and finishes
`/authorize`: code `c`. -/
def X0 : XSt := xrun XE0 x0 [(0, .o (.base (.login alice [1, 2] [7] ['a'] ['b']))), (1, .registerDyn oA gpt),
  (1, .registerOp oA rs12 true false (some 7) none),
  (2, .consent oA alice 1 7 [1, 2] [7]), (3, .authorize (areq 1 7 1 ['c']) ax0)]
/-- ChatGPT redeems with no credential (a public client). -/
def X1 : XSt := (xstep XE0 X0 4 (.redeem (rreq 7 ['c'] ['v']) .none)).1
def aIdt : IdTok := ⟨1, alice, 7, ['n'], 0, pre .access ++ ['x']⟩
def anon : AuthReq := { areq 2 7 1 ['e'] with tok := pre .access ++ ['z'] }

/-- Non-vacuity: the code answer, also under `prompt=none`; the redemption and its ID token (sub Alice, aud 7, the
code's nonce, auth_time 0 = her login, at_hash of the access token `gA`); her own hint is accepted; ChatGPT refreshes
its own token, Alice her login; Alice disconnects ChatGPT and its token is inactive; the operator's revoke works. -/
theorem spec_witness :
    (X0.codeAt.map (·.2)) = [0] ∧ X0.gres.map (fun r => (r.gid, r.cr.aud, r.cr.scopes)) = [(1, 7, [1, 2])] ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) axNone = .code ['r'] ∧
    (xstep XE0 X0 4 (.redeem (rreq 7 ['c'] ['v']) .none)).2 = true ∧ X1.idt = [aIdt] ∧
    answer XE0 X1 5 (areq 2 7 1 ['e']) { ax0 with hint := some aIdt } = .code ['r'] ∧
    (xstep XE0 X1 5 (.refresh (some 7) .none gR ['p'] ['q'])).2 = true ∧
    (xstep XE0 X1 5 (.refresh none .none (pre .refresh ++ ['b']) ['p'] ['q'])).2 = true ∧
    (xstep XE0 X1 5 (.disconnect oA 1)).2 = true ∧
    introspect XE0 (xstep XE0 X1 5 (.disconnect oA 1)).1 6 12 .ok gA = false ∧ introspect XE0 X1 6 12 .ok gA = true ∧
    introspect XE0 (xstep XE0 X1 5 (.revokeOp oA 1)).1 6 12 .ok gA = false ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) { ax0 with pOther := true } = .code ['r'] ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) { ax0 with reconsent := true } = .consent ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) { axNone with reconsent := true } = .err ['r'] ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) { axNone with pOther := true } = .errPage := by
  decide

/-- Control (`errBeforeAuth`): "an error redirected with no session sends a stranger's browser to the address";
z0 answers a page. -/
theorem error_redirected_before_login :
    answerW { errBeforeAuth := true } XE0 X0 5 anon axNone = .err ['r'] ∧ answer XE0 X0 5 anon axNone = .errPage := by
  decide

def c11 : Client := ⟨11, [['r']], [1], .agent, [], .unknown, []⟩
def X0t : XSt := xrun XE0 X0 [(4, .registerOp oA c11 false true none none)]

/-- Non-vacuity of the trusted branch: the operator's trusted client gets `login_required` redirected before a login. -/
theorem trusted_witness :
    answer XE0 X0t 5 { anon with cid := 11 } axNone = .err ['r'] ∧ X0t.cm.map (·.src) = [.dyn, .static, .static] := by
  decide

/-- Non-vacuity of the static branch (the Go's `promptError` redirects for `static` or `trusted`): the
operator's resource server 12, static and not trusted, gets `login_required` redirected before a login; ChatGPT
(client 7, `dyn`) gets a page (`error_redirected_before_login`). -/
theorem static_witness :
    answer XE0 X0 5 { anon with cid := 12 } axNone = .err ['r'] ∧ isTrusted X0 12 = false ∧ isStatic X0 12 = true := by
  decide

/-- A client of ceiling `service` Alice registers through the API (client 20), consents to at `service` (grant 9),
then raises to `agent`. -/
def c20 : Client := ⟨20, [['r']], [1], .service, [], .unknown, []⟩
def X0k : XSt := xrun XE0 X0 [(4, .registerApi oA c20), (5, .consent oA alice 9 20 [1, 2] [7]), (6, .setCeil oA 20 .agent)]

/-- Control (`kindIgnored`): "a grant consented at `service` covers the client after its ceiling rose to `agent`";
z0 shows the consent page. Before the raise the grant covers it (the code). -/
theorem raised_ceiling_covered :
    answerW { kindIgnored := true } XE0 X0k 7 (areq 5 20 9 ['g']) ax0 = .code ['r'] ∧
    answer XE0 X0k 7 (areq 5 20 9 ['g']) ax0 = .consent ∧
    answer XE0 (xrun XE0 X0 [(4, .registerApi oA c20), (5, .consent oA alice 9 20 [1, 2] [7])]) 7 (areq 5 20 9 ['g']) ax0 =
      .code ['r'] := by
  decide

/-- Control (`denyKeeps`): "the deny answers `access_denied` and leaves the request": Alice denies request 2, and the
same request then gets a code; z0 consumes it and answers an error page. -/
theorem deny_not_consumed :
    (xstep XE0 X0 5 (.deny oA 2)).2 = true ∧
    answer XE0 (xstepW { denyKeeps := true } XE0 X0 5 (.deny oA 2)).1 6 (areq 2 7 1 ['e']) ax0 = .code ['r'] ∧
    answer XE0 (xstep XE0 X0 5 (.deny oA 2)).1 6 (areq 2 7 1 ['e']) ax0 = .errPage := by
  decide

/-- Control (`deleteKeepsGrants` on the refetch, CIMD 27): "a changed document revokes the tokens and keeps the
consents": ChatGPT's document changes and Alice's old consent still gets it a code; z0 shows the consent page. The
route applies to a `dyn` client only (12 is the operator's). -/
theorem doc_change_keeps_grant :
    (xstep XE0 X1 5 (.docChanged 7)).2 = true ∧
    answer XE0 (xstepW { deleteKeepsGrants := true } XE0 X1 5 (.docChanged 7)).1 6 (areq 2 7 1 ['e']) ax0 = .code ['r'] ∧
    answer XE0 (xstep XE0 X1 5 (.docChanged 7)).1 6 (areq 2 7 1 ['e']) ax0 = .consent ∧
    (xstep XE0 X1 5 (.docChanged 12)).2 = false := by
  decide

/-- Control (`deleteKeepsGrants`): "the client delete revokes the client's tokens and leaves its grants": Alice's
grant 1 for ChatGPT stays live, and a restored ChatGPT would get a code with no new consent; z0 revokes it. -/
theorem delete_keeps_grant :
    ((xstepW { deleteKeepsGrants := true } XE0 X1 5 (.deleteClient oA 7)).1.o.grants.map (·.revoked)) = [false] ∧
    ((xstep XE0 X1 5 (.deleteClient oA 7)).1.o.grants.map (·.revoked)) = [true] ∧
    answer XE0 (xstepW { deleteKeepsGrants := true } XE0 X1 5 (.deleteClient oA 7)).1 6 (areq 2 7 1 ['e']) ax0 =
      .code ['r'] ∧
    answer XE0 (xstep XE0 X1 5 (.deleteClient oA 7)).1 6 (areq 2 7 1 ['e']) ax0 = .consent := by
  decide

/-- Control (`connectorSession`): "ChatGPT's own token is a browser session: it gets a code as Alice, consents for
her, registers a trusted client"; z0 answers the login page and refuses the writes. -/
theorem connector_as_session :
    answerW { connectorSession := true } XE0 X1 5 { areq 2 7 1 ['e'] with tok := gA } ax0 = .code ['r'] ∧
    answer XE0 X1 5 { areq 2 7 1 ['e'] with tok := gA } ax0 = .login ∧
    (xstepW { connectorSession := true } XE0 X1 5 (.consent gA alice 5 7 [1, 2] [7])).2 = true ∧
    (xstep XE0 X1 5 (.consent gA alice 5 7 [1, 2] [7])).2 = false ∧
    (xstep XE0 X1 5 (.registerOp gA c11 true true none none)).2 = false := by
  decide

/-- Control (`noneShows`): "`prompt=none` ignored shows the login page". -/
theorem prompt_none_shows_login :
    answerW { noneShows := true } XE0 X0 5 anon axNone = .login ∧ answer XE0 X0 5 anon axNone = .errPage := by
  decide

/-- Control (`stale`): "`max_age` not compared: a login at 0 answers a request that demands one from 3". -/
theorem max_age_ignored :
    answerW { stale := true } XE0 X0 5 (areq 2 7 1 ['e']) { ax0 with notBefore := 3 } = .code ['r'] ∧
    answer XE0 X0 5 (areq 2 7 1 ['e']) { ax0 with notBefore := 3 } = .login := by
  decide

/-- Control (`hintIgnored`), a hint we never issued: "accepted"; z0 answers an error page. -/
theorem forged_hint_accepted :
    answerW { hintIgnored := true } XE0 X1 5 (areq 2 7 1 ['e']) { ax0 with hint := some { aIdt with fam := 9 } } =
      .code ['r'] ∧
    answer XE0 X1 5 (areq 2 7 1 ['e']) { ax0 with hint := some { aIdt with fam := 9 } } = .errPage := by
  decide

/-- Bob logs in (family 2) and consents to ChatGPT (grant 2). -/
def X2 : XSt := xrun XE0 X1 [(5, .o (.base (.login bob [1, 2] [7] ['c'] ['d']))), (6, .consent oB bob 2 7 [1, 2] [7])]
def bobReq : AuthReq := { areq 3 7 2 ['g'] with tok := oB, user := bob }

/-- Control (`hintIgnored`), Alice's hint in Bob's browser: "a code for Bob"; z0 asks for a login. -/
theorem other_users_hint_accepted :
    answerW { hintIgnored := true } XE0 X2 7 bobReq { ax0 with hint := some aIdt } = .code ['r'] ∧
    answer XE0 X2 7 bobReq { ax0 with hint := some aIdt } = .login ∧
    answer XE0 X2 7 bobReq ax0 = .code ['r'] := by
  decide

/-- Control (`anyRes`): "a consent for resource 7 covers resource 8"; z0 asks again. -/
theorem consent_covers_other_resource :
    answerW { anyRes := true } XE0 X0 5 { areq 2 7 1 ['e'] with res := [8] } ax0 = .code ['r'] ∧
    answer XE0 X0 5 { areq 2 7 1 ['e'] with res := [8] } ax0 = .consent := by
  decide

def X1h : XSt := (xstepW { atFromRefresh := true, authTimeNow := true } XE0 X0 4
  (.redeem (rreq 7 ['c'] ['v']) .none)).1

/-- Controls (`atFromRefresh`, `authTimeNow`): "`at_hash` of the refresh token, `auth_time` the redemption's
instant"; z0's `at_hash` names the family's access row and its `auth_time` Alice's login. -/
theorem at_hash_of_refresh_token :
    X1h.idt.map (fun i => ((lookup X1h.o.tok i.atHash).map (·.kind), i.authTime)) = [(some .refresh, 4)] ∧
    X1.idt.map (fun i => ((lookup X1.o.tok i.atHash).map (·.kind), i.authTime)) = [(some .access, 0)] := by
  decide

/-- Control (`noClientAuth`): "a public client presenting a secret redeems, and refreshes"; z0 counts a failure and
writes only it, also for an unknown refresh token. -/
theorem client_auth_unchecked :
    (xstepW { noClientAuth := true } XE0 X0 4 (.redeem (rreq 7 ['c'] ['v']) .bad)).2 = true ∧
    xstep XE0 X0 4 (.redeem (rreq 7 ['c'] ['v']) .bad) = ({ X0 with throttle := [7] }, false) ∧
    (xstepW { noClientAuth := true } XE0 X1 5 (.refresh (some 7) .ok gR ['p'] ['q'])).2 = true ∧
    xstep XE0 X1 5 (.refresh (some 7) .bad (pre .refresh ++ ['?']) ['p'] ['q']) =
      ({ X1 with throttle := [7] }, false) := by
  decide

def c9 : Client := ⟨9, [['r']], [1], .agent, [], .unknown, []⟩
def X1c : XSt := (xstep XE0 X1 5 (.registerApi oA c9)).1

/-- Control (`noClientBind`): "client 9 refreshes ChatGPT's refresh token"; z0 refuses. -/
theorem refresh_by_other_client :
    (xstepW { noClientBind := true } XE0 X1c 6 (.refresh (some 9) .none gR ['p'] ['q'])).2 = true ∧
    (xstep XE0 X1c 6 (.refresh (some 9) .none gR ['p'] ['q'])).2 = false := by
  decide

def c10 : Client := ⟨10, [['r']], [1], .person, [], .unknown, []⟩

/-- Control (`dynPerson`): "a stranger's registration with ceiling person, admitted by the policy row (Alice is an
operator)"; z0 refuses it (`dyn_register_untrusted`); the API route may (the policy row decides). Witness of
`person_ceiling_by_rows`: the rows' raise of ChatGPT, a `dyn` client, to person by Alice, an operator, is
admitted; Bob's raise, which the policy row does not allow, is refused. -/
theorem dyn_client_person :
    (xstepW { dynPerson := true } XE0 X0 4 (.registerDyn oA c10)).2 = true ∧
    (xstep XE0 X0 4 (.registerDyn oA c10)).2 = false ∧
    (xstep XE0 X0 4 (.registerApi oA c10)).2 = true ∧
    isDyn X0 7 = true ∧ (xstep XE0 X0 4 (.setCeil oA 7 .person)).2 = true ∧
    (xstep XE0 X2 7 (.setCeil oB 7 .person)).2 = false := by
  decide

/-- Control (`anyOperator`): "Bob, not an operator, makes a trusted client with a secret, and ends Alice's
connection"; z0 refuses both. -/
theorem non_operator_uses_operator_route :
    (xstepW { anyOperator := true } XE0 X2 7 (.registerOp oB c11 true true none none)).2 = true ∧
    (xstep XE0 X2 7 (.registerOp oB c11 true true none none)).2 = false ∧
    (xstepW { anyOperator := true } XE0 X2 7 (.revokeOp oB 1)).2 = true ∧
    (xstep XE0 X2 7 (.revokeOp oB 1)).2 = false := by
  decide

/-- Control (`anyOperator`): "Bob, not an operator, marks ChatGPT (`dyn`) trusted"; z0 refuses. Witness of
`trusted_is_operator`'s later mark: Alice, an operator, marks ChatGPT trusted, and its `login_required` under
`prompt=none` is then redirected before a login (S1's trusted branch), where before it was a page. -/
theorem non_operator_trusts :
    (xstepW { anyOperator := true } XE0 X2 7 (.setTrust oB 7)).2 = true ∧
    (xstep XE0 X2 7 (.setTrust oB 7)).2 = false ∧
    isDyn X2 7 = true ∧ answer XE0 X2 8 anon axNone = .errPage ∧
    (xstep XE0 X2 7 (.setTrust oA 7)).2 = true ∧
    isTrusted (xstep XE0 X2 7 (.setTrust oA 7)).1 7 = true ∧
    answer XE0 (xstep XE0 X2 7 (.setTrust oA 7)).1 8 anon axNone = .err ['r'] := by
  decide

/-- ChatGPT's registered logout address `['l']`, resource server 12's `['m']`. -/
def plo0 (cid : Nat) : List (List Char) := if cid = 7 then [['l']] else if cid = 12 then [['m']] else []
/-- An ID token of resource server 12 (the operator's client), sub Alice. -/
def hIdt12 : IdTok := ⟨1, alice, 12, ['n'], 0, pre .access ++ ['x']⟩

/-- Control (`anyHolder`): "a logout follows any holder of a hint": Bob, signed in, opens a link that carries
Alice's ID token of ChatGPT (a `dyn` client, whose registrant chose its addresses), and so does a visitor with no
session; the weakened rule redirects both, z0 answers its page. Witnesses: Alice, signed in, with her own hint is
redirected; for the operator's client 12 a visitor is redirected; an address ChatGPT did not register, and a hint the
provider did not sign, are never followed. -/
theorem logout_any_hint_holder :
    logoutDestW true XE0 X2 8 plo0 (some oB) (some aIdt) (some ['l']) = some ['l'] ∧
    logoutDest XE0 X2 8 plo0 (some oB) (some aIdt) (some ['l']) = none ∧
    logoutDestW true XE0 X2 8 plo0 none (some aIdt) (some ['l']) = some ['l'] ∧
    logoutDest XE0 X2 8 plo0 none (some aIdt) (some ['l']) = none ∧
    logoutDest XE0 X2 8 plo0 (some oA) (some aIdt) (some ['l']) = some ['l'] ∧
    logoutDest XE0 { X2 with idt := X2.idt ++ [hIdt12] } 8 plo0 none (some hIdt12) (some ['m']) = some ['m'] ∧
    logoutDestW true XE0 X2 8 plo0 (some oA) (some aIdt) (some ['z']) = none ∧
    logoutDestW true XE0 X2 8 plo0 (some oA) (some hIdt12) (some ['m']) = none := by
  decide

/-- Control (`anyOwner`): "Bob disconnects Alice's ChatGPT"; z0 refuses and her connector lives. -/
theorem stranger_disconnects :
    introspect XE0 (xstepW { anyOwner := true } XE0 X2 7 (.disconnect oB 1)).1 8 12 .ok gA = false ∧
    xstep XE0 X2 7 (.disconnect oB 1) = (X2, false) ∧ introspect XE0 X2 8 12 .ok gA = true := by
  decide

/-- Control (`noAbs`): "a refresh at 60 of a family born at 4, and at 900 of Alice's login born at 0, with an
absolute lifetime of 50"; z0 refuses both. -/
theorem refresh_past_absolute :
    (xstepW { noAbs := true } XE0 X1 60 (.refresh (some 7) .none gR ['p'] ['q'])).2 = true ∧
    (xstep XE0 X1 60 (.refresh (some 7) .none gR ['p'] ['q'])).2 = false ∧
    (xstepW { noAbs := true } XE0 X1 900 (.refresh none .none (pre .refresh ++ ['b']) ['p'] ['q'])).2 = true ∧
    (xstep XE0 X1 900 (.refresh none .none (pre .refresh ++ ['b']) ['p'] ['q'])).2 = false := by
  decide

/-- Alice consents ChatGPT a second time for scope 2 only (grant 3): the family issued has no scope (ChatGPT may
have 1 only), so no `offline_access`. -/
def X3 : XSt := xrun XE0 X1 [(5, .consent oA alice 3 7 [2] [7]), (6, .authorize (areq 2 7 3 ['f']) ax0),
  (7, .redeem { rreq 7 ['f'] ['v'] with ba := ['p'], br := ['q'] } .none)]

/-- Control (`noOffline`): "a family without `offline_access` refreshes"; z0 refuses. -/
theorem refresh_without_offline :
    X3.o.issued.length = 2 ∧
    (xstepW { noOffline := true } XE0 X3 8 (.refresh (some 7) .none (pre .refresh ++ ['q']) ['s'] ['u'])).2 = true ∧
    (xstep XE0 X3 8 (.refresh (some 7) .none (pre .refresh ++ ['q']) ['s'] ['u'])).2 = false := by
  decide

/-! ### S10: introspection and the resource servers' tokens -/

def rs13 : Client := ⟨13, [['r']], [1], .agent, [], .unknown, []⟩
/-- The operator registers resource server 13 (resource 9). -/
def X1n : XSt := (xstep XE0 X1 5 (.registerOp oA rs13 true false (some 9) none)).1
/-- Alice consents for ChatGPT to resource 9 (grant 3). -/
def q9 : AuthReq := { areq 2 7 3 ['f'] with res := [9] }
def tok9 : Token := pre .access ++ ['p']
/-- With resource server 13 registered: `/authorize` for resource 9, then ChatGPT redeems: token `tok9`, audience 9. -/
def X1d : XSt := xrun XE0 X1n [(6, .consent oA alice 3 7 [1, 2] [9]), (7, .authorize q9 ax0),
  (8, .redeem { rreq 7 ['f'] ['v'] with ba := ['p'], br := ['q'] } .none)]

/-- Non-vacuity of S10: resource server 12 (resource 7) with its secret sees ChatGPT's token `gA` (audience 7) active;
with a wrong secret or none, it learns `false`; ChatGPT (public) learns `false`; resource server 13 (resource 9) learns
`false` for `gA`. A code for resource 9 is answered once 13 is registered; its token is active for 13, inactive for
12, and does not verify at z0's own audiences. Client 13's row is the operator's and confidential. -/
theorem introspect_witness :
    introspect XE0 X1 6 12 .ok gA = true ∧ introspect XE0 X1 6 12 .bad gA = false ∧
    introspect XE0 X1 6 12 .none gA = false ∧ introspect XE0 X1 6 7 .none gA = false ∧
    introspect XE0 X1n 6 13 .ok gA = false ∧
    answer XE0 (xstep XE0 X1n 6 (.consent oA alice 3 7 [1, 2] [9])).1 7 q9 ax0 = .code ['r'] ∧
    introspect XE0 X1d 9 13 .ok tok9 = true ∧ introspect XE0 X1d 9 12 .ok tok9 = false ∧
    (verify XE0.E.H X1d.o.tok 9 tok9 7).isNone ∧ (verify XE0.E.H X1d.o.tok 9 tok9 8).isNone ∧
    X1n.cm.map (fun m => (m.src, m.conf, m.res)) = [(.dyn, false, none), (.static, true, some 7), (.static, true, some 9)] := by
  decide

/-- Control (`anyTarget`): "a resource no resource server serves is accepted at `/authorize`" (the consent covers
it): with 13 not registered, the weakened route answers a code for resource 9; z0 answers an error page. -/
theorem code_for_unregistered_resource :
    answerW { anyTarget := true } XE0 (xstep XE0 X1 6 (.consent oA alice 3 7 [1, 2] [9])).1 7 q9 ax0 = .code ['r'] ∧
    answer XE0 (xstep XE0 X1 6 (.consent oA alice 3 7 [1, 2] [9])).1 7 q9 ax0 = .errPage := by
  decide

/-- Control (`noIntrospectAuth`): "the caller's client id is enough": a caller naming resource server 12 with a wrong
secret learns that `gA` is active; z0 answers `false`. -/
theorem introspect_unauthenticated :
    introspectW { noIntrospectAuth := true } XE0 X1 6 12 .bad gA = true ∧ introspect XE0 X1 6 12 .bad gA = false := by
  decide

/-! ### `client_credentials` -/

/-- The machine user the operator made for the bot (`z0identity user add`). -/
def botU : Uuid := ⟨List.replicate 32 3, rfl⟩
/-- The bot's client: 14, no redirect, scope 1 allowed, ceiling service. Client 15: the same with ceiling person. -/
def bot14 : Client := ⟨14, [], [1], .service, [], .unknown, []⟩
def bot15 : Client := ⟨15, [], [1], .person, [], .unknown, []⟩
def ccTok : Token := pre .access ++ ['k']
/-- The operator registers bot 14 (confidential, actor `botU`) on `X1`. -/
def Xb : XSt := (xstep XE0 X1 5 (.registerOp oA bot14 true false none (some botU))).1
/-- Bot 14 asks for scopes 1 and 2 at resource 7: token `ccTok`. -/
def Xc : XSt := (xstep XE0 Xb 6 (.cc 14 .ok [1, 2] 7 ['k'])).1

/-- Non-vacuity of CC: the bot gets one access row (scope 1 only, audience 7, actor `botU`, kind service); resource
server 12 sees it active; it is no browser session; an absent or wrong secret, a client without an actor (12), no
allowed scope left, or a resource no one serves is refused; a person ceiling on the bot is refused; after the
operator's delete the token is inactive and the bot gets no new one. -/
theorem cc_witness :
    (xstep XE0 X1 5 (.registerOp oA bot14 true false none (some botU))).2 = true ∧
    (xstep XE0 Xb 6 (.cc 14 .ok [1, 2] 7 ['k'])).2 = true ∧
    Xc.o.tok.rows.length = Xb.o.tok.rows.length + 1 ∧
    (lookup Xc.o.tok ccTok).map (fun r => (r.kind, r.scopes, r.aud, r.actor)) = some (.access, [1], [7], userActor botU) ∧
    Xc.ccf = [⟨Xb.o.tok.nextFam, 14, .service⟩] ∧
    introspect XE0 Xc 7 12 .ok ccTok = true ∧
    sess {} XE0 Xc 7 ccTok = none ∧ (sess { connectorSession := true } XE0 Xc 7 ccTok).isSome ∧
    xstep XE0 Xb 6 (.cc 14 .bad [1] 7 ['k']) = ({ Xb with throttle := [14] }, false) ∧
    (xstep XE0 Xb 6 (.cc 14 .none [1] 7 ['k'])).2 = false ∧
    (xstep XE0 Xb 6 (.cc 12 .ok [1] 7 ['k'])).2 = false ∧
    (xstep XE0 Xb 6 (.cc 14 .ok [2] 7 ['k'])).2 = false ∧
    (xstep XE0 Xb 6 (.cc 14 .ok [1] 9 ['k'])).2 = false ∧
    (xstep XE0 Xb 6 (.setCeil oA 14 .person)).2 = false ∧
    (xstepW { dynPerson := true } XE0 Xb 6 (.setCeil oA 14 .person)).2 = true ∧
    (xstep XE0 Xc 7 (.deleteClient oA 14)).2 = true ∧
    introspect XE0 (xstep XE0 Xc 7 (.deleteClient oA 14)).1 8 12 .ok ccTok = false ∧
    (xstep XE0 (xstep XE0 Xc 7 (.deleteClient oA 14)).1 8 (.cc 14 .ok [1] 7 ['m'])).2 = false := by
  decide

def kq : MintReq := ⟨[1], [7], none, none, ['q']⟩
/-- The bot mints key `q` with its CC token `ccTok`. -/
def Xk : XSt := (xstep XE0 Xc 7 (.o (.base (.mint ccTok kq)))).1

/-- Non-vacuity of `ccMint` (fails if the key is not hung on client 14): the key names the bot's client, is active
at resource server 12, and is inactive after the operator deletes the bot. -/
theorem cc_key_witness :
    (xstep XE0 Xc 7 (.o (.base (.mint ccTok kq)))).2 = true ∧ Xk.ccf.map (·.client) = [14, 14] ∧
    introspect XE0 Xk 7 12 .ok (pre .key ++ ['q']) = true ∧
    introspect XE0 (xstep XE0 Xk 8 (.deleteClient oA 14)).1 9 12 .ok (pre .key ++ ['q']) = false := by
  decide

/-- Controls (`actorLoose`): "the operator's route gives an actor to a public client, or to a client with ceiling
person": z0 refuses both; the weakened route admits them, and then a public client has an actor (`cc_actor_static`
fails) and a `client_credentials` token has kind person (`cc_not_person` fails). -/
theorem cc_actor_person_or_public :
    (xstep XE0 X1 5 (.registerOp oA bot15 true false none (some botU))).2 = false ∧
    (xstep XE0 X1 5 (.registerOp oA bot14 false false none (some botU))).2 = false ∧
    (xrunW { actorLoose := true } XE0 X1 [(5, .registerOp oA bot15 true false none (some botU)),
      (6, .cc 15 .ok [1] 7 ['k'])]).ccf.map (·.kind) = [.person] ∧
    (xrunW { actorLoose := true } XE0 X1 [(5, .registerOp oA bot14 false false none (some botU))]).cm.any
      (fun m => m.actor.isSome && !m.conf) = true := by
  decide

/-- Control (`noEnd`): "the previous secret is read without its end": it verifies after the window; z0 refuses. -/
theorem old_secret_without_end :
    secOkW true (rotateSec ⟨1, none⟩ 10 5 2) 20 1 = true ∧ secOk (rotateSec ⟨1, none⟩ 10 5 2) 20 1 = false ∧
    secOk (rotateSec ⟨1, none⟩ 10 5 2) 14 1 = true := by
  decide

/-! ### A grant per resource, the question inside each run, the request errors -/

/-- Alice logs in and registers ChatGPT; she consents scope 1 for resource 7 (grant 1), then scope 2 for resource 8
(grant 2). -/
def Xs : XSt := xrun XE0 x0 [(0, .o (.base (.login alice [1, 2] [7] ['a'] ['b']))), (1, .registerDyn oA gpt),
  (2, .consent oA alice 1 7 [1] [7]), (3, .consent oA alice 2 7 [2] [8])]
/-- Scope 2 for resource 7, under grant 2. -/
def qs : AuthReq := { areq 2 7 2 ['e'] with res := [7], scopes := [2] }

/-- Control (`twoSets`, the old grant): "scope 2 consented for resource 8 covers resource 7", asked under grant 1,
whose row for resource 7 EXISTS and holds scope 1 only: the old shape answers a code; the grant per resource asks
again, for the missing scope alone (the row is there). The old law's conclusion holds of the old answer (grant 1 is
live, of Alice and ChatGPT, and resource 7 is consented), so it was true only because it never looked at the scopes.
Each grant alone covers its own pair. -/
theorem consent_scope_from_other_resource :
    answerW { twoSets := true } XE0 Xs 5 { qs with grant := 1 } ax0 = .code ['r'] ∧
    answer XE0 Xs 5 { qs with grant := 1 } ax0 = .consent ∧
    qs.res.all (fun a => (liveRows Xs alice 7).any (decide <| ·.cr.aud = a)) = true ∧
    (rowOf Xs 1 7).map (·.cr.scopes) = some [1] ∧ qs.scopes = [2] ∧
    answer XE0 Xs 5 { qs with grant := 1, scopes := [1] } ax0 = .code ['r'] ∧
    answer XE0 Xs 5 { qs with res := [8] } ax0 = .code ['r'] := by
  decide

/-- A version of the `consent` table activated at 6 refuses every record. -/
def XE6 : XEnv := { XE0 with ask := fun t _ => if t < 6 then some true else some false }
def Xl : XSt := xrun XE6 x0 [(0, .o (.base (.login alice [1, 2] [7] ['a'] ['b']))), (1, .registerDyn oA gpt)]

/-- Control (`askLag`): "ask in a snapshot older than BEGIN": the consent at 6 asked at 5 commits a row the version in
force at 6 refuses; z0 asks at 6 and writes nothing. A retry at 7 asks again and is refused. -/
theorem ask_before_begin_breaks :
    (xstepW { askLag := 1 } XE6 Xl 6 (.consent oA alice 1 7 [1, 2] [7])).2 = true ∧
    ((xstepW { askLag := 1 } XE6 Xl 6 (.consent oA alice 1 7 [1, 2] [7])).1.gres.map
      (fun r => XE6.ask r.wt r.cr)) = [some false] ∧
    (xstep XE6 Xl 6 (.consent oA alice 1 7 [1, 2] [7])).2 = false ∧
    (xstep XE6 Xl 7 (.consent oA alice 1 7 [1, 2] [7])).2 = false ∧
    (xstep XE6 Xl 5 (.consent oA alice 1 7 [1, 2] [7])).2 = true := by
  decide

/-- A row refusing a record that holds both scope 1 and scope 2 (one client may not hold both). -/
def XEd : XEnv := { XE0 with ask := fun _ r => if 1 ∈ r.scopes ∧ 2 ∈ r.scopes then some false else some true }
def Xd : XSt := xrun XEd x0 [(0, .o (.base (.login alice [1, 2] [7] ['a'] ['b']))), (1, .registerDyn oA gpt),
  (2, .consent oA alice 1 7 [1] [7])]

/-- Control (`askNewOnly`): "ask about the added scopes only": adding scope 2 to resource 7 asks about `[2]`, which
the row allows, and writes `[1, 2]`, which it refuses; z0 asks about the union and refuses. Scope 2 for another
resource is allowed (the union is per resource). -/
theorem ask_new_part_only_breaks :
    (xstepW { askNewOnly := true } XEd Xd 3 (.consent oA alice 2 7 [2] [7])).2 = true ∧
    ((xstepW { askNewOnly := true } XEd Xd 3 (.consent oA alice 2 7 [2] [7])).1.gres.map
      (fun r => (r.cr.scopes, XEd.ask r.wt r.cr))) = [([1], some true), ([1, 2], some false)] ∧
    (xstep XEd Xd 3 (.consent oA alice 2 7 [2] [7])).2 = false ∧
    (xstep XEd Xd 3 (.consent oA alice 2 7 [2] [8])).2 = true := by
  decide

/-- A request error to resource server 12's row (static, the operator's): `prompt=none` with another value. -/
def ax2 : AX := { axNone with pOther := true }

/-- Non-vacuity of `request_error_redirect` and its control (`reqErrOr`, the "or" of `promptError`): signed in, the
error for client 12 (static) is redirected, for ChatGPT (dyn) a page; a visitor with no session gets the page from z0
(`prompt=none`: no login page), and the redirect from the "or". -/
theorem request_error_or_breaks :
    answer XE0 X0 5 (areq 2 12 1 ['e']) ax2 = .err ['r'] ∧ answer XE0 X0 5 (areq 2 7 1 ['e']) ax2 = .errPage ∧
    answerW { reqErrOr := true } XE0 X0 5 { anon with cid := 12 } ax2 = .err ['r'] ∧
    answer XE0 X0 5 { anon with cid := 12 } ax2 = .errPage := by
  decide

/-- A request error with no `prompt=none`: `/authorize?request=...` (`request_not_supported`), the OIDF module
`oidcc-unsigned-request-object-supported-correctly-or-rejected-as-unsupported`. -/
def axR : AX := { ax0 with reqErr := true }

/-- Non-vacuity of `request_error_after_login` and `request_error_page_unless_operator`: `request=`
for the operator's static client 12 with nobody signed in is the login page, and with Alice's session (after her login)
the error at its address; for ChatGPT (client 7, dyn) the page both times. Control (`reqErrOr`): the redirect before the
login, the open redirect. Control (`reqErrPage`, today's): the page with nobody signed in, so the error never reaches
the client (the OIDF module never ends). -/
theorem request_error_login_witness :
    answer XE0 X0 5 { anon with cid := 12 } axR = .login ∧ answer XE0 X0 5 (areq 2 12 1 ['e']) axR = .err ['r'] ∧
    answer XE0 X0 5 anon axR = .errPage ∧ answer XE0 X0 5 (areq 2 7 1 ['e']) axR = .errPage ∧
    answerW { reqErrOr := true } XE0 X0 5 { anon with cid := 12 } axR = .err ['r'] ∧
    answerW { reqErrPage := true } XE0 X0 5 { anon with cid := 12 } axR = .errPage := by
  decide

/-- Control (`reqErrLoginNone`): the login page for a request error under `prompt=none` with nobody signed in breaks
`prompt_none_no_ui` (OIDC Core 3.1.2.1: no authentication page for `prompt=none`); z0 answers the page. -/
theorem request_error_login_under_none_breaks :
    answerW { reqErrLoginNone := true } XE0 X0 5 { anon with cid := 12 } { axR with pNone := true } = .login ∧
    answer XE0 X0 5 { anon with cid := 12 } { axR with pNone := true } = .errPage := by
  decide

/-- Alice consents to resource 5, which no server serves, for client 12 (static; grant 4) and for ChatGPT (dyn; grant
5). -/
def X5 : XSt := xrun XE0 X0 [(4, .consent oA alice 4 12 [1, 2] [5]), (4, .consent oA alice 5 7 [1, 2] [5])]

/-- Non-vacuity of `request_error_redirect` on `invalid_target`: signed in, the error for static client 12 is
redirected, for ChatGPT (dyn) a page; both grants cover resource 5, which `resOk` refuses (the branch is the resource's). -/
theorem invalid_target_redirect_witness :
    answer XE0 X5 5 { areq 2 12 4 ['e'] with res := [5] } ax0 = .err ['r'] ∧
    answer XE0 X5 5 { areq 3 7 5 ['f'] with res := [5] } ax0 = .errPage ∧
    resOk XE0 X5 5 = false := by
  decide

/-! ## The reuse grace by the authenticated presenter; PKCE off only for a static confidential client -/

/-- Law S6b, "the reuse grace applies only when the refresh is presented by an AUTHENTICATED confidential client bound
to the family": a successful refresh is `Tokens`' refresh with the grace exactly when its client is confidential, and
then the client presented its secret and is the family's `via`; a login family (no client) and a public client get
the refresh with no grace. -/
theorem refresh_grace_authenticated {XE : XEnv} {X X' : XSt} {t : Time} {cid : Option Nat} {cr : Cred}
    {tok ba br : Token} (h : xstep XE X t (.refresh cid cr tok ba br) = (X', true)) :
    X'.o = (ostep XE.E X.o t (.base (refEv (cid.any (cmConf X)) tok ba br))).1 ∧
    (cid.any (cmConf X) = true → ∃ r m, lookup X.o.tok (XE.E.H tok) = some r ∧ famOf X r.family = some m ∧
      cid = some m.via ∧ cr = .ok) := by
  obtain ⟨r, i, hl, ho, -, -, hc⟩ := refresh_bound h
  refine ⟨ho, fun hg => ?_⟩
  rcases hc with ⟨-, rfl⟩ | ⟨m, hf, rfl, ha, -⟩
  · simp at hg
  · exact ⟨r, m, hl, hf, rfl, authOk_conf ha (by simpa using hg)⟩

/-- Law S3b, "a code with no challenge is made only for a STATIC CONFIDENTIAL client": whatever `Env.noPkce`
says, the route answers a `none` code only for a client whose row is static and confidential; its redemption then
needs the secret (`authOk_conf`, `xredeem_spec`). -/
theorem pkce_off_conf_only {XE : XEnv} {X X' : XSt} {t : Time} {q : AuthReq} {x : AX}
    (h : xstep XE X t (.authorize q x) = (X', true)) (hm : q.meth = .none) :
    pkceOffOk X q.cid = true ∧ cmConf X q.cid = true := by
  have hp : pkceOffOk X q.cid = true := by
    refine Decidable.byContradiction fun hp => ?_
    simp only [xstep, xstepW] at h
    split at h
    · split at h
      · simp at h
      · rename_i hc; simp [hm, hp] at hc
    · simp at h
  refine ⟨hp, ?_⟩
  unfold pkceOffOk at hp; unfold cmConf
  cases hf : X.cm.find? (fun m => decide (m.id = q.cid)) with
  | none => simp [hf] at hp
  | some m => simp_all

/-- `XE0` with `pkce_required` false (`noPkce`) for ChatGPT (client 7, dyn, public) and resource server 12 (static,
confidential). -/
def XEp : XEnv := { XE0 with E := { XE0.E with noPkce := fun c => c == 7 || c == 12 } }
/-- Alice consents to client 12 (grant 3, scope 1, resource 7) and finishes `/authorize` with no challenge (code `g`);
client 12 redeems it with its secret and no verifier (family 2, refresh token `n`), and rotates it at 8 (access `o`). -/
def Xc0 : XSt := xrun XEp X1 [(5, .consent oA alice 3 12 [1, 2] [7]), (6, .authorize (anone 3 12 3 ['g']) ax0)]
def rq12 : RedeemReq := { rreq 12 ['g'] [] with ba := ['m'], br := ['n'] }
def Xc1 : XSt := (xstep XEp Xc0 7 (.redeem rq12 .ok)).1
def Xc2 : XSt := (xstep XEp Xc1 8 (.refresh (some 12) .ok (pre .refresh ++ ['n']) ['o'] ['p'])).1
def Xp2 : XSt := (xstep XEp X1 5 (.refresh (some 7) .none gR ['p'] ['q'])).1

/-- The grace by the presenter: client 12 (authenticated, confidential) reuses its used token inside the grace: refused,
nothing changes, its rotated access token `o` verifies; ChatGPT (public) reuses its used token one second later: its
family is revoked, the rotated access token `p` is refused. The converse: client 12, authenticated, presenting
ChatGPT's refresh token or Alice's login refresh token is refused and nothing changes. -/
theorem grace_by_presenter_cases :
    (xstep XEp Xc1 8 (.refresh (some 12) .ok (pre .refresh ++ ['n']) ['o'] ['p'])).2 = true ∧
    xstep XEp Xc2 9 (.refresh (some 12) .ok (pre .refresh ++ ['n']) ['s'] ['u']) = (Xc2, false) ∧
    (verify id Xc2.o.tok 9 (pre .access ++ ['o']) 7).isSome = true ∧
    (xstep XEp X1 5 (.refresh (some 7) .none gR ['p'] ['q'])).2 = true ∧
    (verify id Xp2.o.tok 6 (pre .access ++ ['p']) 7).isSome = true ∧
    verify id (xstep XEp Xp2 6 (.refresh (some 7) .none gR ['s'] ['u'])).1.o.tok 6 (pre .access ++ ['p']) 7 = none ∧
    xstep XEp Xc2 9 (.refresh (some 12) .ok gR ['s'] ['u']) = (Xc2, false) ∧
    xstep XEp Xc2 9 (.refresh (some 12) .ok (pre .refresh ++ ['b']) ['s'] ['u']) = (Xc2, false) := by
  decide

/-- PKCE off, the static confidential client: code `g` has no challenge; client 12 redeems it only with its secret
(no credential: refused) and with no verifier (a verifier: refused). -/
theorem pkce_off_conf_cases :
    (xstep XEp X1 5 (.consent oA alice 3 12 [1, 2] [7])).2 = true ∧
    (Xc0.o.codes.find? (fun k => k.digest == ['g'])).map (·.meth) = some .none ∧
    (xstep XEp Xc0 7 (.redeem rq12 .ok)).2 = true ∧
    (xstep XEp Xc0 7 (.redeem rq12 .none)).2 = false ∧
    (xstep XEp Xc0 7 (.redeem { rq12 with verifier := ['v'] } .ok)).2 = false := by
  decide

/-- Control (`pkceAny`): "with `noPkce` honoured for a PUBLIC client, ChatGPT (dyn, no secret) gets a code with no
challenge, and whoever intercepts it redeems it with no secret and no verifier: the code interception PKCE stops";
z0 refuses the code. -/
theorem pkce_off_public_client :
    (xstepW { pkceAny := true } XEp X0 5 (.authorize (anone 2 7 1 ['e']) ax0)).2 = true ∧
    (xstep XEp (xstepW { pkceAny := true } XEp X0 5 (.authorize (anone 2 7 1 ['e']) ax0)).1 6
      (.redeem { rreq 7 ['e'] [] with ba := ['m'], br := ['n'] } .none)).2 = true ∧
    (xstep XEp X0 5 (.authorize (anone 2 7 1 ['e']) ax0)).2 = false := by
  decide

end Z0laws.OAuthSpec

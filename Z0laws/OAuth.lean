import Z0laws.Tokens
import Z0laws.Kinds
import Z0laws.Grants

/-!
# OAuth: the provider's authorization code and consent

z0 gets its own OpenID provider on the identity module. A person
approves "ChatGPT may read my invoices" once (a CONSENT, a grant row); the client gets an authorization CODE at the end
of the login and consent, and redeems it at `POST /token` for its own token pair: the same opaque `identity.token` rows
as a login, with three new columns set by the issuer: the principal kind, the person (`of`) and the client (`via`),
and the grant they hang on. These laws say what such a token can never become: more than the person gave, a person's
own token through a client whose ceiling is not person, or a token that outlives the person's "disconnect".

Model. The state `OSt` is the token store of `Tokens` (`tok`) plus the clients (id, registered redirect URIs, allowed
scopes, ceiling: a principal kind, DATA; the owner, set by the issuer; ghosts: the kind and actor of the session whose
judged event last wrote the ceiling), the code rows, the consent rows (grants), the per-family columns of a family
hung on a grant (`Fam`: kind, `of`, `via`, grant, the code it came from or none for a key minted under it, the nonce
of its ID token) and the authorization requests already turned into a code (`reqs`). A session is a verified ACCESS
token; its kind is the row's kind column (`rowKind`: the family's `Fam.kind`, person for a login row, `unknown` for a
key, whose declared kind `Tokens` does not carry). Events: every `Tokens` event (`base`: `Tokens.step` on `tok`; a
password change is Tokens' credential cut, every family of the user but the caller's, a family hung on a grant
included; a mint by a token of a family hung on a grant hangs the key on the same grant (`baseIssued`); a reset and a
change void the user's unused codes (`baseCodes`)); `register` and
`setCeil` (a client created, a ceiling changed: each judged by the policy row `pol`, a PARAMETER over the requester's
kind and actor, the target row and the ceiling; a change on an absent client is refused); `consent` (a session of ANY
kind the consent row `mayConsent`, a PARAMETER, admits creates a grant for a client and scopes; the token later issued
is still at most the session's kind); `authorize` (the end of a login + consent: one code for one request id, bound to
the client, redirect URI, an S256 challenge, nonce, resources, the requested scopes ∩ the session's, the session's
user and kind); `redeem` (`stepRedeem`: binding checks, then a used code revokes the family it issued, then a void or
expired code is refused, then `issue`: ONE conditional `UPDATE … WHERE used_at IS NULL` that reads the client row and
the grant row in the same transaction and issues through the login's path, `Tokens.stepLogin`); `unconsent` (the
person removes the connection: the grant revoked and every family hung on it revoked). `Weak` holds the controls'
weakenings; the real model is `ostep E = ostepW {} E`. Concurrency: SERIALIZABLE makes the committed transactions a
serial order (`orun`) and a loser of a race aborts (40001) and is retried on the winner's state, which is a later
serial event; `issue`'s guard alone (READ COMMITTED re-evaluation) is `concurrent_redeem_one_wins`.

Laws:
* `code_once`: in every reachable state, a code is the origin of at most one token family (one pair, then its
  rotations); `double_redeem`: racing redemptions under SERIALIZABLE with retry (the retried loser is a serial second
  redemption): the second is refused, nothing more is issued, and the one family the code issued is revoked for good:
  at most one live family, possibly none (accepted: reuse revokes); `concurrent_redeem_one_wins`: the conditional
  UPDATE alone; `authorize_once`: one finished login (request id) yields at most one code. Controls:
  `load_then_save_redeems_twice` (no validation: two families), `replayed_login_mints_second_code`.
* `code_bound` (with `code_s256`): a redemption issues only for the client, redirect URI and S256 verifier the code
  was issued for (or, for a code with no challenge, with NO verifier sent), its ID token carries the code's nonce, its
  rows the code's resources; every code of a client requiring PKCE has an S256 challenge, a code with none
  (`Method.none`) is of a client whose `pkce_required` is false (`Env.noPkce`), never `plain` (a public client always
  requiring PKCE is `OAuthSpec.pkce_off_conf_only`, not this file);
  `pkce_off_cases`. Controls: `plain_downgrade`, `none_takes_verifier_downgrades` (RFC 9700 §4.8.2),
  `other_client_redeems`, `nonce_from_body`, `aud_from_body`.
* `wrong_client_changes_nothing`: a redemption by another client is refused and the state is unchanged. Control:
  `failed_redeem_revokes_grant`.
* `consent_bounded` (with `authorize_bounded`): the issued kind is at most the session's and the client ceiling READ
  IN THE ISSUING TRANSACTION; the scopes within the code's (requested ∩ session's) ∩ the client's allowed ∩ the
  grant's (not revoked in this transaction); the audiences the code's resources (within the server's); `of`, `via` and
  the actor set by the issuer, never from the request (`redeem_ignores_body`). Carried: `o_no_escalation` (Tokens'
  `no_escalation` over the new events), `redeem_is_kinds_code` (the issue computes the same kind as `Kinds.tstep
  .code`; pointwise, no simulation), `redeem_agent_bounded` (a token issued to a client whose ceiling is not person is
  of a non-person kind: `Kinds.agent_bounded` applies to it; that law is over the dropped grants design, and z0's
  statement over the decision tables is `Delegation.via_le_direct`). Controls: `ceiling_cached_at_registration`,
  `scope_from_request_unbounded`, `via_from_body`, `of_from_body`, `grant_not_rechecked`.
* `ceiling_set_by_judged_event`: every client's ceiling was written by an event whose requester (kind and actor, set
  by the issuer) the policy row admitted for this client and this ceiling; `person_code_origin` (the amendment of
  `Kinds.person_token_origin`): a person-kind token from a code needs a person session and a client whose ceiling is
  person, admitted for that client to its last writer. Controls: `ceiling_unjudged`, `bob_raises_gpt` (a person who
  does not own the client), `agent_raises_own_client` (an agent session; an absent client),
  `bob_registers_person_client` (an owner check alone admits a registrant's own person client; the witness row asks
  an operator, its own parameter).
* Tokens' laws over the new events: `o_rotate_once`, `o_reuse_revokes` (no grace for a public client, the grace for
  an authenticated confidential one: `.base (.refreshConf …)`), `o_revocation_monotone`, `o_reset_revokes_all`;
  `code_reuse_revokes` (RFC 6749 4.1.2: a used code presented again by its client revokes the family it issued, for
  good); `grant_revoke_kills` (after a grant revoke, no token hung on it, keys minted under it included, verifies, at
  once and after any events, and none is ever hung on it again); `revoke_beats_refresh` (a rotation decided before a
  grant revoke and written after it writes nothing; under SERIALIZABLE its abort and retry give the same);
  `mint_hangs_on_grant` (a key minted under a connector joins `famsOf` of its grant) and `minted_key_dies_with_grant`
  (from it and `grant_revoke_kills`: the key dies at the disconnect). Controls: `refresh_saves_stale_object`,
  `key_outlives_unconsent`.
* `reset_voids_codes`: a code unused at its user's password reset never issues, after any events. Control:
  `code_survives_reset`.
* `change_ends_client_families` (a password CHANGE is a credential cut as a reset is;
  an earlier rule kept the AI connectors): after a change, no row the user had
  outside the caller's family verifies, a family hung on a grant and a key minted under one included, after any
  events, as after a reset (`o_reset_revokes_all`); `change_voids_codes`: a code unused at its user's change never
  issues. Controls: `change_keeping_connectors` (the earlier change leaves ChatGPT's token verifying),
  `code_survives_change` (and its code redeems after the change).
Witnesses: `oauth_witness` (Ana connects ChatGPT, it redeems once, a second redemption revokes, a disconnect kills),
`front_end_person_witness`, `agent_consents_witness` (an agent session consents; the token issued is an agent's
though the client's ceiling is person).

What it does NOT say. The HTTP protocol, redirect URI matching beyond equality with a registered one, CSRF, `state`,
`iss`, clickjacking, `prompt`/`max_age` (`Otp.fresh_or_current`), constant-time compares: Go tests and the OIDF suite. What the consent page showed: consent is an event with its scopes. Who may remove a consent.
The consent is NOT yet a `Grants` child row: `agent_bounded` is carried only as "the issued kind is
not person". `redeem_is_kinds_code` is pointwise: the Kinds laws are not proved of these states. `consent_bounded`
bounds the scopes by the code's, and `authorize_bounded` the code's by the session's: "within the session's" is the
two together. Which kinds the shipped templates accept in `mayConsent` and `pol`. Whether a key may be minted at all
under a connector's token: `Kinds`' `minter` row (data); here a mint that happens is hung on the grant. A reset and a
change void the codes and revoke the tokens here; their deletion of the user's grants (`cutRows`) is not this
model's: a grant row stays unrevoked here, which only adds behaviours, and the grants' end at a cut is
`Offboard.cut_ends_all` (with `CredTx.change_ends_all_but_caller` for the change). Token exchange,
introspection, the signing keys (their moves are `SigningKeys`), JWT access tokens (`Tokens.cache_breaks_revocation` is why there are none), passkeys. The
code's lifetime beyond `t < expires`. That a change is refused to a token an application holds (`bearer`) is
`SessionRecord.revokeOthers_needs_login`; here a `base` change by any access token runs.

Free parameters: `H` (sha256, injective where `Tokens` needs it), `S` (S256: `BASE64URL(SHA256(verifier))`), the clock
(each event carries its time), the randomness of tokens and codes (event inputs), the policy rows `pol` (who may write
which ceiling on which client) and `mayConsent`, the client and grant rows as read, the consent's scopes.

The world the Go must make true (each a test):
- [ ] a code is redeemed by ONE statement `UPDATE identity.code SET used_at = now(), family = $f WHERE digest = $1 AND
  used_at IS NULL RETURNING …`, in the SERIALIZABLE transaction that inserts the token pair, retried on 40001; the pair
  is inserted only when it returned the row. S1b race test: two parallel redemptions of one code: no second family;
  zero or one live (the retried loser revokes the winner: `double_redeem`);
- [ ] the code row stores the family it issued, and a used code presented again with a valid binding revokes that
  family in a transaction that commits although the answer is `invalid_grant` (`code_reuse_revokes`);
- [ ] the binding (client authenticated at `/token` = the code's client, redirect URI equal, `S256(verifier)` = the
  challenge) is checked BEFORE anything is written; a failed binding writes nothing (`wrong_client_changes_nothing`);
  a verifier sent for a code with no challenge is refused (`verOk`, `tokenendpoint.go:232`);
- [ ] `Env.noPkce` holds only for a client whose `pkce_required` is false, which only an operator sets on a static
  CONFIDENTIAL client (a public client always requires PKCE); this file does not tie `noPkce` to
  confidentiality, `OAuthSpec.pkce_off_conf_only` does at the route, and the redemption then needs the secret
  (`OAuthSpec.authOk_conf`); a client row's `conf` never flips while its PKCE is off;
- [ ] `/authorize` refuses a request without `code_challenge_method=S256` (no `plain`; no challenge only for a
  `noPkce` client), a redirect URI not registered
  for the client, a resource not of the server, a grant that is not the session user's for that client, or revoked;
- [ ] `/authorize` inserts the code and consumes the authorization request id in ONE transaction, one code per
  request (`authorize_once`; S1b test: replaying the finished login's callback yields no second code); the request
  row is written by `storeRequest` before, a blind INSERT of a fresh digest that reads nothing, at READ COMMITTED
  it decides nothing, so no anomaly involves it; its readers in SERIALIZABLE transactions read it
  by its digest (the consume), and the one predicate over the table, the prune's `expires_at <= now()`, never matches a
  row younger than its life. Fence test: no SERIALIZABLE transaction reads `auth_request` but by `digest` or by that
  prune predicate;
- [ ] `/authorize`, the consent and the client writes accept only a login or code-issued ACCESS token, never a key;
  the session's kind is read from the token row's kind column, never defaulted (`rowKind`);
- [ ] the client row (ceiling, allowed scopes) and the grant row are READ IN THE TRANSACTION of the redemption, never
  from a cache or from what was read at `/authorize` or registration; a revoked grant refuses the issue;
- [ ] the issued row's kind is `meet(claim(client ceiling), session kind)`, its person and actor the code's user, its
  `via` the code's client, its grant the code's grant, its nonce and audiences the code's: set by the issuer, no
  request field read for them;
- [ ] the issued scopes are the code's ∩ the client's allowed ∩ the grant's, intersected (never taken from the token
  request); the issue goes through identity's login path (scopes within `c.grant`, audiences of the server);
- [ ] a key minted by a token of a family hung on a grant gets that family's grant, client and person columns (and its
  kind at most theirs): a consent revoke kills it (`key_outlives_unconsent`); whether such a mint is allowed is the
  `z0/keys` `minter` row, data;
- [ ] a password reset revokes every family of the user, code-issued and keys included, and voids the user's unused
  codes, in the same transaction (`reset_voids_codes`); its delete of the grants is `Offboard`'s cut;
- [ ] a password change needs the current password or a fresh login, and a login session of person kind (a
  connector's token cannot change it, `bearer`); in its one transaction it revokes every family of the user but the
  caller's: the other login families (`revokeOthers`), every token an application holds, a code too
  (`revokeClientTokens`), and the keys (`cutRows`) (`change_ends_client_families`,
  `change_voids_codes`). Tests: `TestAPasswordChangeEndsTheGrantsAndSoTheApplicationsTokens` (the connector's token:
  401 after the change); a code issued before the change is refused at `/token` after it;
- [ ] a consent is accepted for a session whose kind the consent rows accept (`mayConsent`), never by a hardcoded kind;
- [ ] who may write a PERSON ceiling (register or raise) is a policy row (for example a list of operators, row
  data), never code; an owner check alone does not suffice, since a registrant owns what it registers
  (`bob_registers_person_client`);
- [ ] a client's ceiling is written only by a registration or update that the engine's rows on the clients resource
  judge with the requester's kind and actor and the target row (an owner check is a row, not code); the row records
  who wrote it; a change of an absent client is refused (`ceiling_set_by_judged_event`);
- [ ] a consent revoke marks the grant revoked and revokes every family hung on it (rotated rows keep the family's
  grant; the revoke selects by family or `grant_id`, by predicate, so a racing redemption or rotation conflicts and
  retries) in ONE transaction, and nothing clears it; S1b tests: a rotated row dies at the disconnect, a redemption
  racing the disconnect leaves nothing live; a rotation's UPDATE keeps `revoked_at IS NULL` (`revoke_beats_refresh`),
  and a rotation never writes back a whole object read before (go-oidc's `SaveGrant`: `refresh_saves_stale_object`).
-/

namespace Z0laws.OAuth

open Z0laws.Tokens hiding Kind Event step run st0 Weak

abbrev PKind := Kinds.Kind

/-! ## Model -/

inductive Method
  | s256
  | plain
  /-- No challenge: only for a client whose `pkce_required` is false (`Env.noPkce`), a code Go makes when such a client
  sends no `code_challenge` (`authorize.go:143`); its redemption takes no verifier (`tokenendpoint.go:232`). -/
  | none
  deriving DecidableEq

structure Client where
  id : Nat
  redirects : List (List Char)
  allowed : List Scope
  ceil : PKind
  /-- The owner: the registering session's actor, set by the issuer, never read from the body. -/
  owner : Actor
  /-- Ghosts: the kind and actor of the session whose judged event last wrote `ceil`. -/
  setKind : PKind
  setActor : Actor
  deriving DecidableEq

/-- What a policy row sees of its target client: the row without its ceiling and the ghosts. -/
def Client.erase (cl : Client) : Client := { cl with ceil := .unknown, setKind := .unknown, setActor := [] }

/-- A code row. `ceilSeen` is a ghost (the ceiling at `/authorize`), read only by a control; `void` is set by a
password reset. -/
structure Code where
  digest : Digest
  rid : Nat
  client : Nat
  redirect : List Char
  meth : Method
  chal : List Char
  nonce : List Char
  res : List Aud
  scopes : List Scope
  user : Uuid
  skind : PKind
  grant : Nat
  ceilSeen : PKind
  expires : Time
  used : Option Time
  fam : Option Family
  void : Bool
  deriving DecidableEq

/-- A consent: a grant row of a person for a client. -/
structure Consent where
  id : Nat
  user : Uuid
  client : Nat
  scopes : List Scope
  revoked : Bool
  deriving DecidableEq

/-- The issuer's columns of a family hung on a grant: a code-issued family (`code` its code) or a key minted under
one (`code = none`, the other columns inherited). -/
structure Fam where
  fam : Family
  kind : PKind
  of : Uuid
  via : Nat
  grant : Nat
  code : Option Digest
  nonce : List Char
  deriving DecidableEq

structure OSt where
  tok : St
  clients : List Client
  codes : List Code
  grants : List Consent
  issued : List Fam
  reqs : List Nat
  deriving DecidableEq

/-- The free parameters. -/
structure Env where
  c : Conf
  H : Token → Digest
  S : List Char → List Char
  /-- Who may write which ceiling on which client: a policy row on the requester's kind and actor, the target row
  (`Client.erase`: id, redirects, scopes, owner) and the new ceiling. An owner check is such a row, not code. -/
  pol : PKind → Actor → Client → PKind → Bool
  /-- Who may consent: a policy row on the session's kind (a parameter, no hardcoded "person"). -/
  mayConsent : PKind → Bool
  /-- The clients whose `pkce_required` is false (the operator's `--no-pkce`, a static confidential client only). -/
  noPkce : Nat → Bool

structure AuthReq where
  rid : Nat
  tok : Token
  user : Uuid
  cid : Nat
  redirect : List Char
  meth : Method
  chal : List Char
  nonce : List Char
  res : List Aud
  scopes : List Scope
  grant : Nat
  body : Token
  ttl : Time

/-- The token request. `scopes`, `of`, `via`, `nonce`, `res` are fields a client may send: never read by the real
issue. -/
structure RedeemReq where
  cid : Nat
  code : Token
  redirect : List Char
  verifier : List Char
  scopes : List Scope
  of : Option Uuid
  via : Option Nat
  nonce : Option (List Char)
  res : Option (List Aud)
  ba : Token
  br : Token

inductive Ev
  | base (e : Tokens.Event)
  | register (tok : Token) (cl : Client)
  | setCeil (tok : Token) (cid : Nat) (k : PKind)
  | consent (tok : Token) (u : Uuid) (gid cid : Nat) (sc : List Scope)
  | authorize (q : AuthReq)
  | redeem (q : RedeemReq)
  | unconsent (gid : Nat)

/-- Weakenings, each dropped check a control. -/
structure Weak where
  unguarded : Bool := false
  noReq : Bool := false
  plain : Bool := false
  noBind : Bool := false
  failRevokes : Bool := false
  cachedCeil : Bool := false
  scopeFromReq : Bool := false
  viaFromBody : Bool := false
  noJudge : Bool := false
  changeKeeps : Bool := false
  keyLoose : Bool := false
  keepCodes : Bool := false
  grantNotRechecked : Bool := false
  ofFromBody : Bool := false
  nonceFromBody : Bool := false
  audFromBody : Bool := false
  noneTakesVerifier : Bool := false

@[simp] theorem w0_unguarded : ({} : Weak).unguarded = false := rfl
@[simp] theorem w0_noReq : ({} : Weak).noReq = false := rfl
@[simp] theorem w0_plain : ({} : Weak).plain = false := rfl
@[simp] theorem w0_noBind : ({} : Weak).noBind = false := rfl
@[simp] theorem w0_failRevokes : ({} : Weak).failRevokes = false := rfl
@[simp] theorem w0_cachedCeil : ({} : Weak).cachedCeil = false := rfl
@[simp] theorem w0_scopeFromReq : ({} : Weak).scopeFromReq = false := rfl
@[simp] theorem w0_viaFromBody : ({} : Weak).viaFromBody = false := rfl
@[simp] theorem w0_noJudge : ({} : Weak).noJudge = false := rfl
@[simp] theorem w0_changeKeeps : ({} : Weak).changeKeeps = false := rfl
@[simp] theorem w0_keyLoose : ({} : Weak).keyLoose = false := rfl
@[simp] theorem w0_keepCodes : ({} : Weak).keepCodes = false := rfl
@[simp] theorem w0_grantNotRechecked : ({} : Weak).grantNotRechecked = false := rfl
@[simp] theorem w0_ofFromBody : ({} : Weak).ofFromBody = false := rfl
@[simp] theorem w0_nonceFromBody : ({} : Weak).nonceFromBody = false := rfl
@[simp] theorem w0_audFromBody : ({} : Weak).audFromBody = false := rfl
@[simp] theorem w0_noneTakesVerifier : ({} : Weak).noneTakesVerifier = false := rfl

def clientOf (s : OSt) (i : Nat) : Option Client := s.clients.find? fun x => decide (x.id = i)
def grantOf (s : OSt) (i : Nat) : Option Consent := s.grants.find? fun x => decide (x.id = i)
def codeOf (s : OSt) (d : Digest) : Option Code := s.codes.find? fun x => decide (x.digest = d)

/-- A session: a verified ACCESS token. -/
def session (E : Env) (s : OSt) (t : Time) (tok : Token) : Option Row :=
  match verify E.H s.tok t tok E.c.api with
  | some r => if r.kind = .access then some r else none
  | none => none

/-- The principal kind of a token row (the kind column): the issuer's column of a family hung on a
grant; a login row is a person's; a key's declared kind is not in `Tokens`, so a key reads as `unknown` (lowest). -/
def rowKind (s : OSt) (r : Row) : PKind :=
  match s.issued.find? (fun m => decide (m.fam = r.family)) with
  | some m => m.kind
  | none => if r.kind = .key then .unknown else .person

def famsOf (s : OSt) (gid : Nat) : List Family := (s.issued.filter fun m => decide (m.grant = gid)).map (·.fam)

def revokeO (s : OSt) (fs : List Family) (t : Time) : OSt := { s with tok := revokeFams s.tok fs t }

def revokeG (gid : Nat) (g : Consent) : Consent := if g.id = gid then { g with revoked := true } else g

def useCode (d : Digest) (t : Time) (f : Family) (k : Code) : Code :=
  if k.digest = d then { k with used := some t, fam := some f } else k

/-- A password reset or change of the user whose actor is `a` voids the user's unused codes. -/
def voidFor (a : Actor) (k : Code) : Code :=
  if userActor k.user = a ∧ k.used = none then { k with void := true } else k

def verOk (S : List Char → List Char) (k : Code) (v : List Char) : Bool :=
  match k.meth with
  | .s256 => decide (S v = k.chal)
  | .plain => decide (v = k.chal)
  | .none => v.isEmpty

def scopesOf (k : Code) (cl : Client) (g : Consent) : List Scope :=
  k.scopes.filter fun x => decide (x ∈ cl.allowed) && decide (x ∈ g.scopes)

def issuedKind (k : Code) (ceil : PKind) : PKind := Kinds.meet (Kinds.claim Kinds.tz0 ceil) k.skind

/-- The issue from a code `k` read before, written into the state `s`: the conditional `UPDATE … WHERE used_at IS
NULL` on the row of `s`, the client and grant rows read in `s`, the pair through the login's path. -/
def issue (w : Weak) (E : Env) (s : OSt) (t : Time) (q : RedeemReq) (k : Code) : Option OSt :=
  if !w.unguarded && !s.codes.any (fun z => decide (z.digest = k.digest) && z.used.isNone) then none
  else
    match clientOf s k.client, grantOf s k.grant with
    | some cl, some g =>
      if !w.grantNotRechecked && g.revoked then none
      else
        let ceil := if w.cachedCeil then k.ceilSeen else cl.ceil
        let sc := if w.scopeFromReq then q.scopes else scopesOf k cl g
        let via := if w.viaFromBody then q.via.getD k.client else k.client
        let pof := if w.ofFromBody then q.of.getD k.user else k.user
        let nonce := if w.nonceFromBody then q.nonce.getD k.nonce else k.nonce
        let res := if w.audFromBody then q.res.getD k.res else k.res
        match stepLogin E.c E.H s.tok t k.user sc res q.ba q.br with
        | (tok', true) =>
          some { s with
            tok := tok'
            codes := s.codes.map (useCode k.digest t s.tok.nextFam)
            issued := s.issued ++ [⟨s.tok.nextFam, issuedKind k ceil, pof, via, k.grant, some k.digest, nonce⟩] }
        | (_, false) => none
    | _, _ => none

def stepRedeem (w : Weak) (E : Env) (s : OSt) (t : Time) (q : RedeemReq) : OSt × Bool :=
  match codeOf s (E.H q.code) with
  | none => (s, false)
  | some k =>
    if !(w.noBind || (decide (k.client = q.cid) && decide (k.redirect = q.redirect))) || !(verOk E.S k q.verifier || (w.noneTakesVerifier && decide (k.meth = .none))) then
      (if w.failRevokes then { revokeO s k.fam.toList t with grants := s.grants.map (revokeG k.grant) } else s, false)
    else
      match k.used with
      | some _ => (revokeO s k.fam.toList t, false)
      | none =>
        if t < k.expires ∧ k.void = false then
          match issue w E s t q k with
          | some s' => (s', true)
          | none => (s, false)
        else (s, false)

def stepAuthorize (w : Weak) (E : Env) (s : OSt) (t : Time) (q : AuthReq) : OSt × Bool :=
  match session E s t q.tok, clientOf s q.cid, grantOf s q.grant with
  | some r, some cl, some g =>
    let k : Code := ⟨E.H q.body, q.rid, q.cid, q.redirect, q.meth, q.chal, q.nonce, q.res,
      q.scopes.filter (· ∈ r.scopes), q.user, rowKind s r, q.grant, cl.ceil, t + q.ttl, none, none, false⟩
    if decide (r.actor = userActor q.user) && decide (q.redirect ∈ cl.redirects) &&
        (w.plain || decide (q.meth = .s256) || (decide (q.meth = .none) && E.noPkce q.cid)) && q.res.all (· ∈ E.c.auds) && decide (g.user = q.user) &&
        decide (g.client = q.cid) && !g.revoked && (w.noReq || !decide (q.rid ∈ s.reqs)) &&
        !s.codes.any (fun z => decide (z.digest = k.digest)) then
      ({ s with codes := s.codes ++ [k], reqs := s.reqs ++ [q.rid] }, true)
    else (s, false)
  | _, _, _ => (s, false)

/-- The user's other LOGIN families: no key, no family hung on a grant, not the caller's (`revokeOthers` alone, which
`end_other_sessions` runs; `SessionRecord`'s brake). It was the password change's set earlier
(`changeKeeps`, a control). -/
def oOthersFams (s : OSt) (m : Row) : List Family :=
  ((s.tok.rows.filter (fun r => decide (r.actor = m.actor ∧ r.kind ≠ .key ∧ r.family ≠ m.family))).map
    (·.family)).filter fun f => !s.issued.any fun x => decide (x.fam = f)

/-- A `Tokens` event on the token store: `Tokens.step`; a change is its credential cut (`changeKeeps`, a control, is
the earlier change, which keeps the keys and the families hung on a grant). -/
def baseStep (w : Weak) (E : Env) (s : OSt) (t : Time) : Tokens.Event → St × Bool
  | .change tok =>
    if w.changeKeeps then
      match verify E.H s.tok t tok E.c.api with
      | some m => if m.kind = .access then (revokeFams s.tok (oOthersFams s m) t, true) else (s.tok, false)
      | none => (s.tok, false)
    else Tokens.step E.c E.H s.tok t (.change tok)
  | e => Tokens.step E.c E.H s.tok t e

/-- The codes after a `Tokens` event: a reset and a change void the user's unused codes (`keepCodes`, a control, does
not on a reset; `changeKeeps` does not on a change). -/
def baseCodes (w : Weak) (E : Env) (s : OSt) (t : Time) : Tokens.Event → List Code
  | .reset u => if w.keepCodes then s.codes else s.codes.map (voidFor (userActor u))
  | .change tok =>
    if w.changeKeeps then s.codes
    else
      match verify E.H s.tok t tok E.c.api with
      | some m => if m.kind = .access then s.codes.map (voidFor m.actor) else s.codes
      | none => s.codes
  | _ => s.codes

/-- The issuer's columns after a `Tokens` event: a key minted (`ok`) by a token of a family hung on a grant is hung on
the same grant, with the same kind, person and client (`keyLoose`, a control, does not hang it). -/
def baseIssued (w : Weak) (E : Env) (s : OSt) (t : Time) (ok : Bool) : Tokens.Event → List Fam
  | .mint tok _ =>
    if ok && !w.keyLoose then
      match verify E.H s.tok t tok E.c.api with
      | some m =>
        match s.issued.find? (fun f => decide (f.fam = m.family)) with
        | some f => s.issued ++ [{ f with fam := s.tok.nextFam, code := none }]
        | none => s.issued
      | none => s.issued
    else s.issued
  | _ => s.issued

def ostepW (w : Weak) (E : Env) (s : OSt) (t : Time) : Ev → OSt × Bool
  | .base e =>
    let r := baseStep w E s t e
    ({ s with tok := r.1, codes := baseCodes w E s t e, issued := baseIssued w E s t r.2 e }, r.2)
  | .register tok cl =>
    match session E s t tok with
    | some r =>
      let c' : Client := { cl with owner := r.actor, setKind := rowKind s r, setActor := r.actor }
      if (w.noJudge || E.pol c'.setKind c'.setActor c'.erase c'.ceil) &&
          !s.clients.any (fun x => decide (x.id = cl.id)) then
        ({ s with clients := s.clients ++ [c'] }, true)
      else (s, false)
    | none => (s, false)
  | .setCeil tok cid k =>
    match session E s t tok, clientOf s cid with
    | some r, some x =>
      if w.noJudge || E.pol (rowKind s r) r.actor x.erase k then
        ({ s with clients := s.clients.map fun y =>
            if y = x then { x with ceil := k, setKind := rowKind s r, setActor := r.actor } else y }, true)
      else (s, false)
    | _, _ => (s, false)
  | .consent tok u gid cid sc =>
    match session E s t tok with
    | some r =>
      if decide (r.actor = userActor u) && E.mayConsent (rowKind s r) &&
          s.clients.any (fun x => decide (x.id = cid)) && !s.grants.any (fun x => decide (x.id = gid)) then
        ({ s with grants := s.grants ++ [⟨gid, u, cid, sc, false⟩] }, true)
      else (s, false)
    | none => (s, false)
  | .authorize q => stepAuthorize w E s t q
  | .redeem q => stepRedeem w E s t q
  | .unconsent gid =>
    match grantOf s gid with
    | some _ => ({ revokeO s (famsOf s gid) t with grants := s.grants.map (revokeG gid) }, true)
    | none => (s, true)

def ostep (E : Env) := ostepW {} E

def orunW (w : Weak) (E : Env) : OSt → List (Time × Ev) → OSt
  | s, [] => s
  | s, (t, e) :: es => orunW w E (ostepW w E s t e).1 es

def orun (E : Env) := orunW {} E

def ost0 : OSt := ⟨Tokens.st0, [], [], [], [], []⟩

/-! ## The invariant -/

structure OInv (E : Env) (s : OSt) : Prop where
  tok : Inv E.c E.H s.tok
  s256 : ∀ k ∈ s.codes, k.meth = .s256 ∨ (k.meth = .none ∧ E.noPkce k.client = true)
  cnd : (s.codes.map (·.digest)).Nodup
  rids : (s.codes.map (·.rid)).Nodup
  ridReq : ∀ k ∈ s.codes, k.rid ∈ s.reqs
  metaCode : ∀ m ∈ s.issued, ∀ d, m.code = some d → ∃ k ∈ s.codes, k.digest = d ∧ k.used.isSome
  usedFam : ∀ k ∈ s.codes, k.used.isSome → ∃ m ∈ s.issued, m.code = some k.digest ∧ k.fam = some m.fam
  voidUnused : ∀ k ∈ s.codes, k.void = true → k.used = none
  mnd : (s.issued.filterMap (·.code)).Nodup
  metaFam : ∀ m ∈ s.issued, m.fam < s.tok.nextFam
  ceil : ∀ cl ∈ s.clients, E.pol cl.setKind cl.setActor cl.erase cl.ceil = true
  gnd : (s.grants.map (·.id)).Nodup
  grantDead : ∀ g ∈ s.grants, g.revoked = true → Dead (famsOf s g.id) s.tok

/-! ## Lemmas -/

theorem nd_unique {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (e : f a = f b) : a = b := List.inj_on_of_nodup_map h ha hb e

theorem find_mem {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) : a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem codeOf_some {s : OSt} {d : Digest} {k : Code} (h : codeOf s d = some k) : k ∈ s.codes ∧ k.digest = d := by
  obtain ⟨h1, h2⟩ := find_mem h; exact ⟨h1, by simpa using h2⟩

theorem grantOf_some {s : OSt} {i : Nat} {g : Consent} (h : grantOf s i = some g) : g ∈ s.grants ∧ g.id = i := by
  obtain ⟨h1, h2⟩ := find_mem h; exact ⟨h1, by simpa using h2⟩

theorem clientOf_some {s : OSt} {i : Nat} {g : Client} (h : clientOf s i = some g) : g ∈ s.clients ∧ g.id = i := by
  obtain ⟨h1, h2⟩ := find_mem h; exact ⟨h1, by simpa using h2⟩

theorem moves_nextFam {c : Conf} {H : Token → Digest} {s s' : St} (m : Moves c H s s') : s.nextFam ≤ s'.nextFam := by
  cases m <;> simp

theorem login_spec {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {u : Uuid} {sc : List Scope}
    {au : List Aud} {ba br : Token} (h : stepLogin c H s t u sc au ba br = (s', true)) :
    s'.nextFam = s.nextFam + 1 ∧
      ∀ z ∈ s'.rows, z ∈ s.rows ∨ (z.family = s.nextFam ∧ z.actor = userActor u ∧ z.scopes = sc ∧ z.aud = au) := by
  unfold stepLogin at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    refine ⟨rfl, fun z hz => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact .inl hz
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd (Prod.mk.inj h).2 (by simp)

theorem login_moves {c : Conf} {H : Token → Digest} {s s' : St} (hs : Inv c H s) {t : Time} {u : Uuid}
    {sc : List Scope} {au : List Aud} {ba br : Token} (h : stepLogin c H s t u sc au ba br = (s', true)) :
    Moves c H s s' := by
  have m := step_moves hs t (.login u sc au ba br)
  simp only [Tokens.step, h] at m
  exact m

theorem mint_nextFam {c : Conf} {H : Token → Digest} {s s' : St} {t : Time} {tok : Token} {q : MintReq}
    (h : Tokens.step c H s t (.mint tok q) = (s', true)) : s'.nextFam = s.nextFam + 1 := by
  simp only [Tokens.step, mintW] at h
  split at h
  · simp at h
  · split_ifs at h <;> first | (obtain ⟨rfl, -⟩ := Prod.mk.inj h; rfl) | simp at h

theorem famsOf_lt {E : Env} {s : OSt} (hs : OInv E s) (gid : Nat) : ∀ f ∈ famsOf s gid, f < s.tok.nextFam := by
  intro f hf
  simp only [famsOf, List.mem_map, List.mem_filter] at hf
  obtain ⟨m, ⟨hm, -⟩, rfl⟩ := hf
  exact hs.metaFam m hm

theorem revokeG_id (gid : Nat) (g : Consent) : (revokeG gid g).id = g.id := by
  unfold revokeG; split_ifs <;> rfl

theorem useCode_digest (d : Digest) (t : Time) (f : Family) (k : Code) : (useCode d t f k).digest = k.digest := by
  unfold useCode; split_ifs <;> rfl

theorem useCode_rid (d : Digest) (t : Time) (f : Family) (k : Code) : (useCode d t f k).rid = k.rid := by
  unfold useCode; split_ifs <;> rfl

theorem useCode_meth (d : Digest) (t : Time) (f : Family) (k : Code) : (useCode d t f k).meth = k.meth := by
  unfold useCode; split_ifs <;> rfl

theorem useCode_void (d : Digest) (t : Time) (f : Family) (k : Code) : (useCode d t f k).void = k.void := by
  unfold useCode; split_ifs <;> rfl

theorem useCode_used (d : Digest) (t : Time) (f : Family) (k : Code) (h : k.used.isSome) :
    (useCode d t f k).used.isSome := by
  unfold useCode; split_ifs <;> simp_all

theorem meet_le_left (a b : PKind) : (Kinds.meet a b).rank ≤ a.rank := by
  unfold Kinds.meet; split_ifs <;> omega

theorem claim_rank (k : PKind) : (Kinds.claim Kinds.tz0 k).rank ≤ k.rank := by
  cases k <;> decide

/-- What the guard of `issue` and the client and grant rows read in it give. -/
theorem issue_spec {E : Env} {s s' : OSt} {t : Time} {q : RedeemReq} {k : Code} (h : issue {} E s t q k = some s') :
    ∃ cl g, clientOf s k.client = some cl ∧ grantOf s k.grant = some g ∧ g.revoked = false ∧
      (∃ z ∈ s.codes, z.digest = k.digest ∧ z.used = none) ∧
      stepLogin E.c E.H s.tok t k.user (scopesOf k cl g) k.res q.ba q.br = (s'.tok, true) ∧
      s'.clients = s.clients ∧ s'.grants = s.grants ∧ s'.reqs = s.reqs ∧
      s'.codes = s.codes.map (useCode k.digest t s.tok.nextFam) ∧
      s'.issued = s.issued ++
        [⟨s.tok.nextFam, issuedKind k cl.ceil, k.user, k.client, k.grant, some k.digest, k.nonce⟩] := by
  unfold issue at h
  simp only [w0_unguarded, w0_cachedCeil, w0_scopeFromReq, w0_viaFromBody, w0_grantNotRechecked, w0_ofFromBody,
    w0_nonceFromBody, w0_audFromBody, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at h
  split_ifs at h with h1
  split at h
  · rename_i cl g hcl hg
    split_ifs at h with h2
    split at h
    · rename_i tok' hl
      cases h
      exact ⟨cl, g, hcl, hg, by simpa using h2, by simpa using h1, hl, rfl, rfl, rfl, rfl, rfl⟩
    · simp at h
  · simp at h

/-- The three outcomes of a real redemption. -/
theorem redeem_cases {E : Env} {s s' : OSt} {t : Time} {q : RedeemReq} {b : Bool}
    (h : stepRedeem {} E s t q = (s', b)) :
    (s' = s ∧ b = false) ∨ (∃ fs, s' = revokeO s fs t ∧ b = false) ∨
    (b = true ∧ ∃ k, codeOf s (E.H q.code) = some k ∧ k.client = q.cid ∧ k.redirect = q.redirect ∧
      verOk E.S k q.verifier = true ∧ k.used = none ∧ t < k.expires ∧ k.void = false ∧
      issue {} E s t q k = some s') := by
  unfold stepRedeem at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, rfl⟩
  · rename_i k hk
    simp only [w0_noBind, w0_failRevokes, Bool.false_or, Bool.false_eq_true, ite_false] at h
    split_ifs at h with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inl ⟨_, rfl, rfl⟩)
      · rename_i hu
        split at h
        · rename_i s2 hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          refine .inr (.inr ⟨rfl, k, hk, ?_, ?_, ?_, hu, h2.1, h2.2, hi⟩)
          · by_contra hc; exact h1 (by simp [hc])
          · by_contra hc; exact h1 (by simp [hc])
          · by_contra hc; exact h1 (by simp [hc])
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inl ⟨_, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, rfl⟩

/-! ## The invariant is kept -/

/-- What a step does to the grants, the issuer's columns and the void codes: no grant disappears or is un-revoked; a
new family is hung only on a grant that is not revoked; a void code stays void. -/
def Shape (s s' : OSt) : Prop :=
  (∀ g ∈ s.grants, ∃ g' ∈ s'.grants, g'.id = g.id ∧ (g.revoked = true → g'.revoked = true)) ∧
  (s'.issued = s.issued ∨
    ∃ m, s'.issued = s.issued ++ [m] ∧ ∀ g0 ∈ s.grants, g0.id = m.grant → g0.revoked = false) ∧
  (∀ z ∈ s.codes, z.void = true → ∃ z' ∈ s'.codes, z'.digest = z.digest ∧ z'.void = true)

/-- A step from `s` to `s'` keeps the invariant, is one of `Tokens`' moves on the token store, and has the shape. -/
abbrev Ok (E : Env) (s s' : OSt) : Prop := OInv E s' ∧ Moves E.c E.H s.tok s'.tok ∧ Shape s s'

theorem shape_same {s s' : OSt} (hg : s'.grants = s.grants) (hi : s'.issued = s.issued)
    (hc : ∀ z ∈ s.codes, z ∈ s'.codes) : Shape s s' :=
  ⟨fun g hg' => ⟨g, hg ▸ hg', rfl, id⟩, .inl hi, fun z hz hv => ⟨z, hc z hz, rfl, hv⟩⟩

theorem oinv_tok {E : Env} {s s' : OSt} (hs : OInv E s) (m : Moves E.c E.H s.tok s'.tok)
    (hc : s'.clients = s.clients) (hk : s'.codes = s.codes) (hg : s'.grants = s.grants) (hm : s'.issued = s.issued)
    (hr : s'.reqs = s.reqs) : OInv E s' := by
  have hf : ∀ gid, famsOf s' gid = famsOf s gid := fun gid => by simp [famsOf, hm]
  refine ⟨inv_moves hs.tok m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hc, hk, hg, hm, hr, hf]
  · exact hs.s256
  · exact hs.cnd
  · exact hs.rids
  · exact hs.ridReq
  · exact hs.metaCode
  · exact hs.usedFam
  · exact hs.voidUnused
  · exact hs.mnd
  · exact fun x hx => lt_of_lt_of_le (hs.metaFam x hx) (moves_nextFam m)
  · exact hs.ceil
  · exact hs.gnd
  · exact fun g hg hr => (dead_moves (hs.grantDead g hg hr) m).1

theorem ok_tok {E : Env} {s s' : OSt} (hs : OInv E s) (m : Moves E.c E.H s.tok s'.tok)
    (hc : s'.clients = s.clients) (hk : s'.codes = s.codes) (hg : s'.grants = s.grants) (hm : s'.issued = s.issued)
    (hr : s'.reqs = s.reqs) : Ok E s s' :=
  ⟨oinv_tok hs m hc hk hg hm hr, m, shape_same hg hm (fun z hz => hk ▸ hz)⟩

theorem ok_clients {E : Env} {s : OSt} (hs : OInv E s) (cs : List Client)
    (hc : ∀ cl ∈ cs, E.pol cl.setKind cl.setActor cl.erase cl.ceil = true) : Ok E s { s with clients := cs } :=
  ⟨⟨hs.tok, hs.s256, hs.cnd, hs.rids, hs.ridReq, hs.metaCode, hs.usedFam, hs.voidUnused, hs.mnd, hs.metaFam, hc,
    hs.gnd, hs.grantDead⟩, .same, shape_same rfl rfl (fun z hz => hz)⟩

theorem ok_same {E : Env} {s : OSt} (hs : OInv E s) : Ok E s s := ⟨hs, .same, shape_same rfl rfl (fun z hz => hz)⟩

theorem ok_issue {E : Env} {s s' : OSt} (hs : OInv E s) {t : Time} {q : RedeemReq} {k : Code}
    (hkv : ∀ z ∈ s.codes, z.digest = k.digest → z.void = false) (h : issue {} E s t q k = some s') :
    Ok E s s' := by
  obtain ⟨cl, g, -, hg, hgr, ⟨z, hz, hzd, hzu⟩, hl, hc, hgs, hr, hk, hm⟩ := issue_spec h
  have mv := login_moves hs.tok hl
  obtain ⟨hnf, -⟩ := login_spec hl
  obtain ⟨hgm, hgid⟩ := grantOf_some hg
  have hnot : ∀ m ∈ s.issued, m.code ≠ some k.digest := by
    intro m hm' e
    obtain ⟨w, hw, hwd, hwu⟩ := hs.metaCode m hm' _ e
    have := nd_unique hs.cnd hw hz (hwd.trans hzd.symm)
    subst this; simp [hzu] at hwu
  have hrev : ∀ g' ∈ s.grants, g'.id = k.grant → g'.revoked = false := by
    intro g' hg' e
    have := nd_unique hs.gnd hg' hgm (e.trans hgid.symm)
    subst this; exact hgr
  have hfam : ∀ g' ∈ s.grants, g'.revoked = true → famsOf s' g'.id = famsOf s g'.id := by
    intro g' hg' hr'
    have hne : k.grant ≠ g'.id := fun e => by simp [hrev g' hg' e.symm] at hr'
    simp [famsOf, hm, List.filter_append, hne]
  refine ⟨⟨inv_moves hs.tok mv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, mv, ?_, ?_, ?_⟩
  · intro x hx; rw [hk] at hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [useCode_meth, show (useCode k.digest t s.tok.nextFam w).client = w.client by unfold useCode; split <;> rfl]
    exact hs.s256 w hw
  · rw [hk, List.map_map]
    have : (Code.digest ∘ useCode k.digest t s.tok.nextFam) = Code.digest := funext (useCode_digest _ _ _)
    rw [this]; exact hs.cnd
  · rw [hk, List.map_map]
    have : (Code.rid ∘ useCode k.digest t s.tok.nextFam) = Code.rid := funext (useCode_rid _ _ _)
    rw [this]; exact hs.rids
  · intro x hx; rw [hk] at hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [useCode_rid, hr]; exact hs.ridReq w hw
  · intro m hm' d hd; rw [hm] at hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · obtain ⟨w, hw, hwd, hwu⟩ := hs.metaCode m hm' d hd
      exact ⟨_, hk ▸ List.mem_map.2 ⟨w, hw, rfl⟩, (useCode_digest _ _ _ _).trans hwd, useCode_used _ _ _ _ hwu⟩
    · simp only [List.mem_singleton] at hm'; subst hm'
      simp only [Option.some.injEq] at hd; subst hd
      refine ⟨_, hk ▸ List.mem_map.2 ⟨z, hz, rfl⟩, (useCode_digest _ _ _ _).trans hzd, ?_⟩
      simp [useCode, hzd]
  · intro x hx hxu; rw [hk] at hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    by_cases hwd : w.digest = k.digest
    · refine ⟨_, hm ▸ List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
      · simp [useCode, hwd]
      · simp [useCode, hwd]
    · have hwu : w.used.isSome := by simpa [useCode, hwd] using hxu
      obtain ⟨m, hm', hmc, hmf⟩ := hs.usedFam w hw hwu
      exact ⟨m, hm ▸ List.mem_append_left _ hm', by rw [useCode_digest]; exact hmc, by simp [useCode, hwd, hmf]⟩
  · intro x hx hxv; rw [hk] at hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [useCode_void] at hxv
    by_cases hwd : w.digest = k.digest
    · simp [hkv w hw hwd] at hxv
    · simp only [useCode, hwd, ite_false]; exact hs.voidUnused w hw hxv
  · rw [hm, List.filterMap_append]
    refine List.nodup_append.2 ⟨hs.mnd, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hb
    obtain ⟨m, hm', hmc⟩ := List.mem_filterMap.1 ha
    exact hnot m hm' (by rw [hmc, e, hb])
  · intro m hm'; rw [hm] at hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact lt_of_lt_of_le (hs.metaFam m hm') (moves_nextFam mv)
    · simp only [List.mem_singleton] at hm'; subst hm'; simp [hnf]
  · rw [hc]; exact hs.ceil
  · rw [hgs]; exact hs.gnd
  · intro g' hg' hr'; rw [hgs] at hg'
    rw [hfam g' hg' hr']; exact (dead_moves (hs.grantDead g' hg' hr') mv).1
  · intro g' hg'; exact ⟨g', hgs ▸ hg', rfl, id⟩
  · exact .inr ⟨_, hm, hrev⟩
  · intro x hx hxv
    exact ⟨_, hk ▸ List.mem_map.2 ⟨x, hx, rfl⟩, useCode_digest _ _ _ _, by rw [useCode_void]; exact hxv⟩

theorem ok_redeem {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (q : RedeemReq) :
    Ok E s (stepRedeem {} E s t q).1 := by
  rcases redeem_cases (s' := (stepRedeem {} E s t q).1) (b := (stepRedeem {} E s t q).2) rfl with
    ⟨e, -⟩ | ⟨fs, e, -⟩ | ⟨-, k, hk, -, -, -, -, -, hv, hi⟩
  · rw [e]; exact ok_same hs
  · rw [e]
    exact ok_tok hs (Moves.touch _ (keeps_revokeIn _ _)) rfl rfl rfl rfl rfl
  · refine ok_issue hs (fun z hz hzd => ?_) hi
    obtain ⟨hkm, -⟩ := codeOf_some hk
    rw [nd_unique hs.cnd hz hkm hzd]; exact hv

theorem ok_authorize {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (q : AuthReq) :
    Ok E s (stepAuthorize {} E s t q).1 := by
  unfold stepAuthorize
  split
  · rename_i r cl g _ _ _
    dsimp only
    split_ifs with hc
    · simp only [w0_plain, w0_noReq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hm⟩, -⟩, -⟩, -⟩, -⟩, hr⟩, hd⟩ := hc
      simp only [decide_eq_false_iff_not] at hr
      refine ⟨⟨hs.tok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.mnd, hs.metaFam, hs.ceil, hs.gnd, hs.grantDead⟩, .same,
        shape_same rfl rfl (fun z hz => List.mem_append_left _ hz)⟩
      · intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact hs.s256 x hx
        · simp only [List.mem_singleton] at hx; subst hx; simpa using hm
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨hs.cnd, List.nodup_singleton _, ?_⟩
        intro a ha b hb e
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
        exact hd w hw (by simp [e, hb])
      · rw [List.map_append]
        refine List.nodup_append.2 ⟨hs.rids, List.nodup_singleton _, ?_⟩
        intro a ha b hb e
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
        exact hr (by rw [← hb, ← e]; exact hs.ridReq w hw)
      · intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (hs.ridReq x hx)
        · simp only [List.mem_singleton] at hx; subst hx; simp
      · intro m hm' d hd
        obtain ⟨w, hw, h1, h2⟩ := hs.metaCode m hm' d hd
        exact ⟨w, List.mem_append_left _ hw, h1, h2⟩
      · intro x hx hxu; rcases List.mem_append.1 hx with hx | hx
        · exact hs.usedFam x hx hxu
        · simp only [List.mem_singleton] at hx; subst hx; simp at hxu
      · intro x hx hxv; rcases List.mem_append.1 hx with hx | hx
        · exact hs.voidUnused x hx hxv
        · simp only [List.mem_singleton] at hx; subst hx; simp at hxv
    · exact ok_same hs
  · exact ok_same hs

theorem ok_unconsent {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (gid : Nat) :
    Ok E s (ostep E s t (.unconsent gid)).1 := by
  show Ok E s (ostepW {} E s t (.unconsent gid)).1
  simp only [ostepW]
  split
  · have m : Moves E.c E.H s.tok (revokeFams s.tok (famsOf s gid) t) := Moves.touch _ (keeps_revokeIn _ _)
    refine ⟨⟨inv_moves hs.tok m, hs.s256, hs.cnd, hs.rids, hs.ridReq, hs.metaCode, hs.usedFam, hs.voidUnused, hs.mnd,
      fun x hx => lt_of_lt_of_le (hs.metaFam x hx) (moves_nextFam m), hs.ceil, ?_, ?_⟩, m, ?_, .inl rfl,
      fun z hz hv => ⟨z, hz, rfl, hv⟩⟩
    · rw [List.map_map]
      have : (Consent.id ∘ revokeG gid) = Consent.id := funext (revokeG_id gid)
      rw [this]; exact hs.gnd
    · intro g' hg' hr'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      show Dead (famsOf s (revokeG gid g).id) (revokeFams s.tok (famsOf s gid) t)
      rw [revokeG_id]
      by_cases e : g.id = gid
      · rw [e]; exact dead_revokeFams t (famsOf_lt hs gid)
      · have hr : g.revoked = true := by simpa [revokeG, e] using hr'
        exact (dead_moves (hs.grantDead g hg hr) m).1
    · intro g hg
      refine ⟨revokeG gid g, List.mem_map.2 ⟨g, hg, rfl⟩, revokeG_id gid g, fun hr => ?_⟩
      unfold revokeG; split_ifs <;> simp [hr]
  · exact ok_same hs

theorem voidFor_spec (a : Actor) (k : Code) :
    (voidFor a k).digest = k.digest ∧ (voidFor a k).rid = k.rid ∧ (voidFor a k).meth = k.meth ∧
      (voidFor a k).used = k.used ∧ (voidFor a k).fam = k.fam ∧
      ((voidFor a k).void = true → k.void = true ∨ k.used = none) ∧ (k.void = true → (voidFor a k).void = true) := by
  unfold voidFor; split_ifs with h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => .inr h.2, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun hv => .inl hv, id⟩

/-- A move of the token store that voids the unused codes of the user `a` (a reset, a change) keeps the invariant. -/
theorem ok_void {E : Env} {s : OSt} (hs : OInv E s) {tok' : St} (m : Moves E.c E.H s.tok tok') (a : Actor) :
    Ok E s ⟨tok', s.clients, s.codes.map (voidFor a), s.grants, s.issued, s.reqs⟩ := by
  refine ⟨⟨inv_moves hs.tok m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.mnd,
    fun x hx => lt_of_lt_of_le (hs.metaFam x hx) (moves_nextFam m), hs.ceil, hs.gnd,
    fun g hg hr => (dead_moves (hs.grantDead g hg hr) m).1⟩, m, ⟨fun g hg => ⟨g, hg, rfl, id⟩,
    .inl rfl, fun z hz hv => ⟨voidFor a z, List.mem_map.2 ⟨z, hz, rfl⟩, (voidFor_spec a z).1,
      (voidFor_spec a z).2.2.2.2.2.2 hv⟩⟩⟩
  · intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [(voidFor_spec a w).2.2.1, show (voidFor a w).client = w.client by unfold voidFor; split <;> rfl]
    exact hs.s256 w hw
  · rw [List.map_map]
    have : (Code.digest ∘ voidFor a) = Code.digest := funext fun z => (voidFor_spec a z).1
    rw [this]; exact hs.cnd
  · rw [List.map_map]
    have : (Code.rid ∘ voidFor a) = Code.rid := funext fun z => (voidFor_spec a z).2.1
    rw [this]; exact hs.rids
  · intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [(voidFor_spec a w).2.1]; exact hs.ridReq w hw
  · intro mm hm d hd
    obtain ⟨w, hw, h1, h2⟩ := hs.metaCode mm hm d hd
    exact ⟨voidFor a w, List.mem_map.2 ⟨w, hw, rfl⟩, (voidFor_spec a w).1.trans h1,
      by rw [(voidFor_spec a w).2.2.2.1]; exact h2⟩
  · intro x hx hxu; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [(voidFor_spec a w).2.2.2.1] at hxu
    obtain ⟨mm, hm, h1, h2⟩ := hs.usedFam w hw hxu
    exact ⟨mm, hm, by rw [(voidFor_spec a w).1]; exact h1, by rw [(voidFor_spec a w).2.2.2.2.1]; exact h2⟩
  · intro x hx hxv; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [(voidFor_spec a w).2.2.2.1]
    rcases (voidFor_spec a w).2.2.2.2.2.1 hxv with h | h
    · exact hs.voidUnused w hw h
    · exact h

theorem ok_base {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (e : Tokens.Event) :
    Ok E s (ostep E s t (.base e)).1 := by
  have m : Moves E.c E.H s.tok (baseStep {} E s t e).1 := by
    cases e with
    | change tok =>
      simp only [baseStep, w0_changeKeeps, Bool.false_eq_true, ite_false]
      exact step_moves hs.tok t _
    | _ => exact step_moves hs.tok t _
  cases e with
  | login u sc au ba br => exact ok_tok hs m rfl rfl rfl rfl rfl
  | refresh tok ba br => exact ok_tok hs m rfl rfl rfl rfl rfl
  | refreshConf tok ba br => exact ok_tok hs m rfl rfl rfl rfl rfl
  | revoke tok => exact ok_tok hs m rfl rfl rfl rfl rfl
  | change tok =>
    show Ok E s ⟨(baseStep {} E s t (.change tok)).1, s.clients, baseCodes {} E s t (.change tok), s.grants, s.issued,
      s.reqs⟩
    simp only [baseCodes, w0_changeKeeps, Bool.false_eq_true, ite_false]
    split
    · split
      · exact ok_void hs m _
      · exact ok_tok hs m rfl rfl rfl rfl rfl
    · exact ok_tok hs m rfl rfl rfl rfl rfl
  | reset u => exact ok_void hs m (userActor u)
  | mint tok q =>
    have m' : Moves E.c E.H s.tok (Tokens.step E.c E.H s.tok t (.mint tok q)).1 := m
    clear m
    show Ok E s ⟨(Tokens.step E.c E.H s.tok t (.mint tok q)).1, s.clients, s.codes, s.grants, baseIssued {} E s t (Tokens.step E.c E.H s.tok t (.mint tok q)).2 (.mint tok q), s.reqs⟩
    cases hst : Tokens.step E.c E.H s.tok t (.mint tok q) with
    | mk tok' ok =>
      rw [hst] at m'
      simp only [baseIssued, w0_keyLoose, Bool.not_false, Bool.and_true]
      by_cases hok : ok = true
      · subst hok
        simp only [ite_true]
        split
        · rename_i mr hv
          split
          · rename_i f hf
            obtain ⟨hfm, hff⟩ := find_mem hf
            simp only [decide_eq_true_eq] at hff
            have hnf := mint_nextFam hst
            have hrev : ∀ g0 ∈ s.grants, g0.id = f.grant → g0.revoked = false := by
              intro g0 hg0 e
              by_contra hr
              have hr' : g0.revoked = true := by simpa using hr
              have hd := hs.grantDead g0 hg0 hr'
              apply verify_dead hd hv
              simp only [famsOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
              exact ⟨f, ⟨hfm, e.symm⟩, hff⟩
            have hfam : ∀ g ∈ s.grants, g.revoked = true →
                famsOf ⟨tok', s.clients, s.codes, s.grants, s.issued ++ [{ f with fam := s.tok.nextFam, code := none }], s.reqs⟩ g.id = famsOf s g.id := by
              intro g hg hr
              have hne : f.grant ≠ g.id := fun e => by simp [hrev g hg e.symm] at hr
              simp [famsOf, List.filter_append, hne]
            refine ⟨⟨inv_moves hs.tok m', hs.s256, hs.cnd, hs.rids, hs.ridReq, ?_, ?_, hs.voidUnused, ?_, ?_,
              hs.ceil, hs.gnd, ?_⟩, m', ⟨fun g hg => ⟨g, hg, rfl, id⟩, .inr ⟨_, rfl, hrev⟩,
              fun z hz hv => ⟨z, hz, rfl, hv⟩⟩⟩
            · intro mm hm d hd
              rcases List.mem_append.1 hm with hm | hm
              · exact hs.metaCode mm hm d hd
              · simp only [List.mem_singleton] at hm; subst hm; simp at hd
            · intro x hx hxu
              obtain ⟨mm, hm, h1, h2⟩ := hs.usedFam x hx hxu
              exact ⟨mm, List.mem_append_left _ hm, h1, h2⟩
            · rw [List.filterMap_append]; simpa using hs.mnd
            · intro mm hm
              rcases List.mem_append.1 hm with hm | hm
              · exact lt_of_lt_of_le (hs.metaFam mm hm) (moves_nextFam m')
              · simp only [List.mem_singleton] at hm; subst hm; simp [hnf]
            · intro g hg hr; rw [hfam g hg hr]; exact (dead_moves (hs.grantDead g hg hr) m').1
          · exact ok_tok hs m' rfl rfl rfl rfl rfl
        · exact ok_tok hs m' rfl rfl rfl rfl rfl
      · simp only [hok, Bool.false_eq_true, ite_false]
        exact ok_tok hs m' rfl rfl rfl rfl rfl

theorem ostep_ok {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (e : Ev) : Ok E s (ostep E s t e).1 := by
  cases e with
  | base e => exact ok_base hs t e
  | register tok cl =>
    show Ok E s (ostepW {} E s t (.register tok cl)).1
    simp only [ostepW]
    split
    · split_ifs with hc
      · simp only [w0_noJudge, Bool.false_or, Bool.and_eq_true] at hc
        refine ok_clients hs _ (fun x hx => ?_)
        rcases List.mem_append.1 hx with hx | hx
        · exact hs.ceil x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hc.1
      · exact ok_same hs
    · exact ok_same hs
  | setCeil tok cid k =>
    show Ok E s (ostepW {} E s t (.setCeil tok cid k)).1
    simp only [ostepW]
    split
    · rename_i r x _ _
      split_ifs with hc
      · simp only [w0_noJudge, Bool.false_or] at hc
        refine ok_clients hs _ (fun y hy => ?_)
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
        split_ifs with e
        · exact hc
        · exact hs.ceil y' hy'
      · exact ok_same hs
    · exact ok_same hs
  | consent tok u gid cid sc =>
    show Ok E s (ostepW {} E s t (.consent tok u gid cid sc)).1
    simp only [ostepW]
    split
    · split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hc
        have hf : ∀ i, famsOf { s with grants := s.grants ++ [⟨gid, u, cid, sc, false⟩] } i = famsOf s i :=
          fun _ => rfl
        refine ⟨⟨hs.tok, hs.s256, hs.cnd, hs.rids, hs.ridReq, hs.metaCode, hs.usedFam, hs.voidUnused, hs.mnd,
          hs.metaFam, hs.ceil, ?_, ?_⟩, .same, ⟨fun g hg => ⟨g, List.mem_append_left _ hg, rfl, id⟩, .inl rfl,
          fun z hz hv => ⟨z, hz, rfl, hv⟩⟩⟩
        · rw [List.map_append]
          refine List.nodup_append.2 ⟨hs.gnd, List.nodup_singleton _, ?_⟩
          intro a ha b hb e
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
          exact hc.2 w hw (by simp [e, hb])
        · intro g hg hr
          rw [hf]
          rcases List.mem_append.1 hg with hg | hg
          · exact hs.grantDead g hg hr
          · simp only [List.mem_singleton] at hg; subst hg; simp at hr
      · exact ok_same hs
    · exact ok_same hs
  | authorize q => exact ok_authorize hs t q
  | redeem q => exact ok_redeem hs t q
  | unconsent gid => exact ok_unconsent hs t gid

theorem oinv_st0 (E : Env) : OInv E ost0 :=
  ⟨inv_st0 E.c E.H, by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0],
    by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0], by simp [ost0]⟩

theorem oinv_run {E : Env} {s : OSt} (hs : OInv E s) (es : List (Time × Ev)) : OInv E (orun E s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons te es ih => exact ih (ostep_ok hs te.1 te.2).1

theorem oinv_reach (E : Env) (es : List (Time × Ev)) : OInv E (orun E ost0 es) := oinv_run (oinv_st0 E) es

theorem odead_run {E : Env} {fs : List Family} {s : OSt} (hs : OInv E s) (hd : Dead fs s.tok)
    (es : List (Time × Ev)) : Dead fs (orun E s es).tok ∧ inFs fs (orun E s es).tok = inFs fs s.tok := by
  induction es generalizing s with
  | nil => exact ⟨hd, rfl⟩
  | cons te es ih =>
    obtain ⟨hs', m, -⟩ := ostep_ok hs te.1 te.2
    obtain ⟨hd', hc⟩ := dead_moves hd m
    obtain ⟨h1, h2⟩ := ih hs' hd'
    exact ⟨h1, h2.trans hc⟩

theorem opersist_run {E : Env} {s : OSt} (hs : OInv E s) (es : List (Time × Ev)) {z : Row} (hz : z ∈ s.tok.rows) :
    ∃ z' ∈ (orun E s es).tok.rows, z'.digest = z.digest ∧ z'.family = z.family := by
  induction es generalizing s z with
  | nil => exact ⟨z, hz, rfl, rfl⟩
  | cons te es ih =>
    obtain ⟨hs', m, -⟩ := ostep_ok hs te.1 te.2
    obtain ⟨w, hw, hwd, hwf⟩ := persist_moves m hz
    obtain ⟨v, hv, hvd, hvf⟩ := ih hs' hw
    exact ⟨v, hv, hvd.trans hwd, hvf.trans hwf⟩

theorem o_dead_row_refused {E : Env} {fs : List Family} {s : OSt} (hs : OInv E s) (hd : Dead fs s.tok) {z : Row}
    (hz : z ∈ s.tok.rows) (hzf : z.family ∈ fs) (es : List (Time × Ev)) (tok : Token) (hzd : z.digest = E.H tok)
    (t' : Time) (a : Aud) : verify E.H (orun E s es).tok t' tok a = none := by
  cases hv : verify E.H (orun E s es).tok t' tok a with
  | none => rfl
  | some r =>
    exfalso
    obtain ⟨z2, hz2, hz2d, hz2f⟩ := opersist_run hs es hz
    obtain ⟨hr, hrd, -⟩ := verify_some hv
    have e := nodup_unique (oinv_run hs es).tok.nodup hr hz2 (hrd.trans (hzd.symm.trans hz2d.symm))
    exact verify_dead (odead_run hs hd es).1 hv (by rw [e, hz2f]; exact hzf)

/-! ## Law 1: a code yields tokens once -/

/-- The pair of a real redemption: what it read and what it wrote. -/
theorem redeem_spec {E : Env} {s s' : OSt} {t : Time} {q : RedeemReq} (h : stepRedeem {} E s t q = (s', true)) :
    ∃ k cl g, codeOf s (E.H q.code) = some k ∧ k.client = q.cid ∧ k.redirect = q.redirect ∧
      verOk E.S k q.verifier = true ∧ k.used = none ∧ t < k.expires ∧
      clientOf s k.client = some cl ∧ grantOf s k.grant = some g ∧ g.revoked = false ∧
      stepLogin E.c E.H s.tok t k.user (scopesOf k cl g) k.res q.ba q.br = (s'.tok, true) ∧
      s'.issued = s.issued ++
        [⟨s.tok.nextFam, issuedKind k cl.ceil, k.user, k.client, k.grant, some k.digest, k.nonce⟩] ∧
      s'.codes = s.codes.map (useCode k.digest t s.tok.nextFam) := by
  rcases redeem_cases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, k, hk, hc, hr, hv, hu, he, -, hi⟩
  · simp at h
  · simp at h
  · obtain ⟨cl, g, hcl, hg, hgr, -, hl, -, -, -, hcd, hm⟩ := issue_spec hi
    exact ⟨k, cl, g, hk, hc, hr, hv, hu, he, hcl, hg, hgr, hl, hm, hcd⟩

/-- The rows of the new family of an issue are the login path's two rows. -/
theorem new_rows {E : Env} {s : OSt} (hs : OInv E s) {tok' : St} {t : Time} {u : Uuid} {sc : List Scope}
    {au : List Aud} {ba br : Token} (hl : stepLogin E.c E.H s.tok t u sc au ba br = (tok', true)) :
    ∀ z ∈ tok'.rows, z.family = s.tok.nextFam → z.actor = userActor u ∧ z.scopes = sc ∧ z.aud = au := by
  intro z hz hzf
  rcases (login_spec hl).2 z hz with hz | ⟨-, h⟩
  · exact absurd hzf (Nat.ne_of_lt (hs.tok.fam z hz))
  · exact h

/-- Law 1, "a code yields at most one token pair, over any interleaving of redemptions": in every reachable state, a
code is the origin of at most one token family. A serial second redemption (a retry, a crash after the commit) finds
the code used (`code_reuse_revokes`); a parallel one is `concurrent_redeem_one_wins`. -/
theorem code_once (E : Env) (es : List (Time × Ev)) (cd : Digest) :
    ((orun E ost0 es).issued.filterMap (·.code)).count cd ≤ 1 :=
  List.nodup_iff_count_le_one.1 (oinv_reach E es).mnd cd

/-- Law 1, the conditional UPDATE alone: two issues of one code decided from the same snapshot (both read it unused)
write one after the other; re-evaluated on the row the first wrote (READ COMMITTED semantics), the second writes
nothing. z0 runs SERIALIZABLE: the loser aborts (40001) and its retry is a serial second redemption, which takes the
reuse branch and revokes the winner's family (`double_redeem`). -/
theorem concurrent_redeem_one_wins {E : Env} {s s1 : OSt} {t t' : Time} {q q' : RedeemReq} {k : Code}
    (h1 : issue {} E s t q k = some s1) : issue {} E s1 t' q' k = none := by
  obtain ⟨cl, g, -, -, -, -, -, -, -, -, hc, -⟩ := issue_spec h1
  have hz : (s1.codes.any fun z => decide (z.digest = k.digest) && z.used.isNone) = false := by
    rw [hc, List.any_map]
    apply List.any_eq_false.2
    intro z _
    simp only [Function.comp, useCode]
    split_ifs with e <;> simp [e]
  unfold issue
  simp [hz]

/-- Law 1, "one finished login yields one code": in every reachable state, no two codes have the same authorization
request. -/
theorem authorize_once (E : Env) (es : List (Time × Ev)) : ((orun E ost0 es).codes.map (·.rid)).Nodup :=
  (oinv_reach E es).rids

/-! ## Law 2: a code is bound -/

/-- Law 2, "every code of a client requiring PKCE is S256; a code with no challenge is of a `pkce_required = false`
client, never `plain`": every code row of every reachable state whose client is not `noPkce` has an S256 challenge; a
code that is not S256 is `none` and its client `noPkce`. That a public client always requires PKCE is not proved here
(`noPkce` is free): `OAuthSpec.pkce_off_conf_only` proves the route makes a `none` code only for a static confidential
client. -/
theorem code_s256 (E : Env) (es : List (Time × Ev)) :
    ∀ k ∈ (orun E ost0 es).codes, (E.noPkce k.client = false → k.meth = .s256) ∧
      (k.meth ≠ .s256 → k.meth = .none ∧ E.noPkce k.client = true) := by
  intro k hk
  rcases (oinv_reach E es).s256 k hk with h | h
  · exact ⟨fun _ => h, fun hn => absurd h hn⟩
  · exact ⟨fun hp => by simp [h.2] at hp, fun _ => h⟩

/-- Law 2, "tokens are issued only to the client, redirect URI, S256 verifier, nonce and resources the code was
issued for": a successful redemption found the code of the presented value, its client is the requesting client, its
redirect URI the presented one, and either its method S256 and `S(verifier)` its challenge, or (a client whose
`pkce_required` is false) its method `none` and NO verifier was sent; the new family's ID token carries the code's
nonce and its rows the code's resources. -/
theorem code_bound {E : Env} {s s' : OSt} (hs : OInv E s) {t : Time} {q : RedeemReq}
    (h : stepRedeem {} E s t q = (s', true)) :
    ∃ k m, codeOf s (E.H q.code) = some k ∧ k.client = q.cid ∧ k.redirect = q.redirect ∧
      ((k.meth = .s256 ∧ E.S q.verifier = k.chal) ∨ (k.meth = .none ∧ E.noPkce k.client = true ∧ q.verifier = [])) ∧
      s'.issued = s.issued ++ [m] ∧ m.code = some k.digest ∧ m.nonce = k.nonce ∧
      ∀ z ∈ s'.tok.rows, z.family = m.fam → z.aud = k.res := by
  obtain ⟨k, cl, g, hk, hc, hr, hv, -, -, -, -, -, hl, hm, -⟩ := redeem_spec h
  refine ⟨k, _, hk, hc, hr, ?_, hm, rfl, rfl, fun z hz hzf => (new_rows hs hl z hz hzf).2.2⟩
  rcases hs.s256 k (codeOf_some hk).1 with h | h
  · exact .inl ⟨h, by simpa [verOk, h] using hv⟩
  · exact .inr ⟨h.1, h.2, by simpa [verOk, h.1] using hv⟩

/-! ## Law 3: another client changes nothing -/

/-- Law 3, "a redemption by another client is refused and changes no state": the victim's code, grant and tokens are
untouched. -/
theorem wrong_client_changes_nothing {E : Env} {s : OSt} {t : Time} {q : RedeemReq} {k : Code}
    (hk : codeOf s (E.H q.code) = some k) (hc : k.client ≠ q.cid) : stepRedeem {} E s t q = (s, false) := by
  simp [stepRedeem, hk, hc]

/-! ## Law 4: consent bounded -/

/-- Law 4, at `/authorize`: a code's user is the session's (its actor), its kind the session's, its scopes within the
requested ∩ the session's, its method S256 (or `none` for a client whose `pkce_required` is false), its resources the
server's. -/
theorem authorize_bounded {E : Env} {s s' : OSt} {t : Time} {q : AuthReq} (h : stepAuthorize {} E s t q = (s', true)) :
    ∃ r k, session E s t q.tok = some r ∧ s'.codes = s.codes ++ [k] ∧ r.actor = userActor k.user ∧
      k.skind = rowKind s r ∧ (∀ x ∈ k.scopes, x ∈ q.scopes ∧ x ∈ r.scopes) ∧
      (k.meth = .s256 ∨ (k.meth = .none ∧ E.noPkce q.cid = true)) ∧ k.client = q.cid ∧ k.redirect = q.redirect ∧ k.nonce = q.nonce ∧ k.res = q.res ∧
      (∀ x ∈ k.res, x ∈ E.c.auds) ∧ k.used = none := by
  unfold stepAuthorize at h
  split at h
  · rename_i r cl g hr _ _
    dsimp only at h
    split_ifs at h with hc
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      simp only [w0_plain, w0_noReq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, -⟩, hm⟩, hres⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
      refine ⟨r, _, hr, rfl, ha, rfl, fun x hx => ?_, by simpa using hm, rfl, rfl, rfl, rfl, hres, rfl⟩
      simpa using hx
    · simp at h
  · simp at h

/-- Law 4, "the issued token's kind is at most the session's and the client's ceiling; its scopes within the
session's ∩ the client's allowed ∩ the consent's; its audiences the requested resources; `of` and `via` set by the
issuer": for a successful redemption, the new family's kind ranks at most the code's session kind and the ceiling of
the client row READ IN THIS TRANSACTION; its person is the code's user, its `via` the authenticated client, its grant
the code's (not revoked at this transaction); every row of it has the code's user as actor, scopes in the code's
(⊆ requested ∩ session's, `authorize_bounded`) ∩ the client's allowed ∩ the grant's, and the code's resources. -/
theorem consent_bounded {E : Env} {s s' : OSt} (hs : OInv E s) {t : Time} {q : RedeemReq}
    (h : stepRedeem {} E s t q = (s', true)) :
    ∃ k cl g m, codeOf s (E.H q.code) = some k ∧ clientOf s k.client = some cl ∧ grantOf s k.grant = some g ∧
      g.revoked = false ∧ s'.issued = s.issued ++ [m] ∧
      m.kind.rank ≤ k.skind.rank ∧ m.kind.rank ≤ cl.ceil.rank ∧ m.of = k.user ∧ m.via = q.cid ∧
      m.grant = k.grant ∧
      ∀ z ∈ s'.tok.rows, z.family = m.fam →
        z.actor = userActor k.user ∧ (∀ x ∈ z.scopes, x ∈ k.scopes ∧ x ∈ cl.allowed ∧ x ∈ g.scopes) ∧
          z.aud = k.res := by
  obtain ⟨k, cl, g, hk, hc, -, -, -, -, hcl, hg, hgr, hl, hm, -⟩ := redeem_spec h
  refine ⟨k, cl, g, _, hk, hcl, hg, hgr, hm, Kinds.meet_le _ _, (meet_le_left _ _).trans (claim_rank _), rfl, hc,
    rfl, fun z hz hzf => ?_⟩
  obtain ⟨ha, hsc, hau⟩ := new_rows hs hl z hz hzf
  refine ⟨ha, fun x hx => ?_, hau⟩
  rw [hsc] at hx
  simp only [scopesOf, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨hx.1, hx.2.1, hx.2.2⟩

/-- Law 4, "`of`, `via`, the scopes, the nonce and the audiences are never read from the request": the real
redemption's whole result does not depend on the token request's `scopes`, `of`, `via`, `nonce` or `res`. -/
theorem redeem_ignores_body (E : Env) (s : OSt) (t : Time) (q : RedeemReq) (sc : List Scope) (o : Option Uuid)
    (v : Option Nat) (n : Option (List Char)) (rs : Option (List Aud)) :
    stepRedeem {} E s t { q with scopes := sc, of := o, via := v, nonce := n, res := rs } = stepRedeem {} E s t q := by
  simp [stepRedeem, issue]

/-- Law 4 carried into Tokens' `no_escalation`: in every reachable state, every token row, code-issued included, has
scopes within what a login of its actor may carry and audiences within the server's. -/
theorem o_no_escalation (E : Env) (es : List (Time × Ev)) :
    ∀ z ∈ (orun E ost0 es).tok.rows, (∀ x ∈ z.scopes, x ∈ E.c.grant z.actor) ∧ ∀ x ∈ z.aud, x ∈ E.c.auds :=
  (oinv_reach E es).tok.bound

/-- Law 4 and `Kinds`: the issue computes the same kind as `Kinds.tstep .code` under any token of the session's kind,
with the ceiling read in this transaction (in `Kinds` the ceiling is event data). This is pointwise: no simulation maps
the reachable states here into `Kinds.trun` stores, so `Kinds.kind_narrowing_only` and `Kinds.person_token_origin`
are not proved of these states; `person_code_origin` is the provider's own statement. -/
theorem redeem_is_kinds_code {E : Env} {s s' : OSt} {t : Time} {q : RedeemReq}
    (h : stepRedeem {} E s t q = (s', true)) :
    ∃ (k : Code) (cl : Client) (m : Fam), clientOf s k.client = some cl ∧ s'.issued = s.issued ++ [m] ∧ m.via = k.client ∧
      ∀ (S : Kinds.TS) (i : Nat) (u : Kinds.Tok), S[i]? = some u → u.kind = k.skind →
        Kinds.tstep Kinds.tz0 S (.code i k.client cl.ceil) =
          some (S ++ [⟨m.kind, some i, .code cl.ceil, k.client, if u.kind = .person then some u.actor else u.of⟩]) := by
  obtain ⟨k, cl, g, -, -, -, -, -, -, hcl, -, -, -, hm, -⟩ := redeem_spec h
  refine ⟨k, cl, _, hcl, hm, rfl, fun S i u hi hu => ?_⟩
  simp [Kinds.tstep, hi, Kinds.tz0, issuedKind, hu]

theorem issued_not_person {k : Code} {c : PKind} (hc : c ≠ .person) : issuedKind k c ≠ .person := by
  intro h
  have := Kinds.meet_person_left h
  cases c <;> simp_all [Kinds.claim, Kinds.tz0]

/-- Law 4 carried into `Kinds.agent_bounded`: a token issued to a client whose ceiling (read in the transaction) is
not person is of a non-person kind, so through grants each a child of a grant of its person, it allows only what that
person's own decision through the parent allows, with no exception. Its first conjunct (the kind) holds of the Go; its
second is `Kinds.agent_bounded`, over the DROPPED grants design: `Grants.Store` models `contrib/grants`, which z0 dropped (grants are not Go
concepts, `OAuth.lean`: a consent is not a `Grants` child), and no Go `Law:` line cites it.
z0's statement of "an agent never exceeds its person", over the decision tables, is `Delegation.via_le_direct`
(under a table antitone in the delegation facts: the owner's data) and `Delegation.via_eq_meet`
(a blind table: P's rows ∧ A's scopes). -/
theorem redeem_agent_bounded {Op R : Type} [DecidableEq Op] (rd : Op) {E : Env} {s s' : OSt} {t : Time}
    {q : RedeemReq} (h : stepRedeem {} E s t q = (s', true)) :
    ∃ (k : Code) (cl : Client) (m : Fam), clientOf s k.client = some cl ∧ s'.issued = s.issued ++ [m] ∧
      (cl.ceil ≠ .person → m.kind ≠ .person ∧
        ∀ (n : Nat) (gs : Grants.Store Op R) (gt : Grants.Time) (tk : Op → Bool) (cs : List (Op × (R → Bool)))
          (ex : List (Grants.Actor × Op)) (a b : Grants.Actor) (ids : List Nat),
          (∀ g ∈ ids, ∀ row, gs[g]? = some row → row.subject = a →
            ∃ pid prow, row.parent = some pid ∧ gs[pid]? = some prow ∧ prow.subject = b) →
          ∀ op r, Kinds.allowK rd (n + 1) gs gt tk cs ex m.kind a ids op r = true →
            ∃ pid, Kinds.allowK rd (n + 1) gs gt tk cs [] .person b [pid] op r = true) := by
  obtain ⟨k, cl, g, -, -, -, -, -, -, hcl, -, -, -, hm, -⟩ := redeem_spec h
  refine ⟨k, cl, _, hcl, hm, fun hc => ⟨issued_not_person hc, ?_⟩⟩
  intro n gs gt tk cs ex a b ids hch op r hal
  exact Kinds.agent_bounded rd n gs gt tk cs ex _ (issued_not_person hc) a b ids hch op r hal

/-! ## Law 5: a person token from a code -/

/-- Law 5, "raising a client's ceiling is an authority-creating act judged by a policy row": in every reachable
state, every client's ceiling was written by an event (registration or ceiling change) whose requester, of kind
`setKind` and actor `setActor` (set by the issuer from the session), the policy row `pol` admitted for THIS client
(its id, redirects, scopes and owner) and this ceiling. The row is a parameter: an owner check is a row. -/
theorem ceiling_set_by_judged_event (E : Env) (es : List (Time × Ev)) :
    ∀ cl ∈ (orun E ost0 es).clients, E.pol cl.setKind cl.setActor cl.erase cl.ceil = true :=
  (oinv_reach E es).ceil

/-- Law 5, the amendment of `Kinds.person_token_origin` at the provider: a code-issued family of kind person comes from
a person-kind session and a client whose ceiling, read in the issuing transaction, is person: a value the policy row
admitted, judged for this client, to the requester who last wrote it. -/
theorem person_code_origin {E : Env} {s s' : OSt} (hs : OInv E s) {t : Time} {q : RedeemReq}
    (h : stepRedeem {} E s t q = (s', true)) :
    ∃ k cl m, codeOf s (E.H q.code) = some k ∧ clientOf s k.client = some cl ∧ s'.issued = s.issued ++ [m] ∧
      (m.kind = .person → k.skind = .person ∧ cl.ceil = .person ∧
        E.pol cl.setKind cl.setActor cl.erase .person = true) := by
  obtain ⟨k, cl, g, hk, -, -, -, -, -, hcl, -, -, -, hm, -⟩ := redeem_spec h
  refine ⟨k, cl, _, hk, hcl, hm, fun hp => ?_⟩
  have h1 := Kinds.meet_person hp
  have hc : cl.ceil = .person := by
    by_contra hc; exact issued_not_person hc hp
  exact ⟨h1, hc, hc ▸ hs.ceil cl (clientOf_some hcl).1⟩

/-! ## Law 6: Tokens' laws over the new events -/

/-- `rotate_once` over the provider's events: in every reachable state a refresh token, code-issued included, has at
most one successor. -/
theorem o_rotate_once (E : Env) (es : List (Time × Ev)) (d : Digest) : succs (orun E ost0 es).tok d ≤ 1 :=
  (oinv_reach E es).tok.succ d

/-- A `Tokens` login, refresh or revoke acts on the token store exactly as `Tokens.step` and changes nothing else. -/
theorem ostep_base (E : Env) (s : OSt) (t : Time) (e : Tokens.Event) (he : ∀ tok, e ≠ .change tok)
    (hm : ∀ tok q, e ≠ .mint tok q) (hr : ∀ u, e ≠ .reset u) :
    (ostep E s t (.base e)).1 = { s with tok := (Tokens.step E.c E.H s.tok t e).1 } := by
  cases e with
  | change tok => exact absurd rfl (he tok)
  | mint tok q => exact absurd rfl (hm tok q)
  | reset u => exact absurd rfl (hr u)
  | _ => rfl

/-- The password change, "a change ends the AI connectors as a reset does": a change by
the user's ACCESS token `tok` refuses, after it and ANY later events, every row the user had outside the caller's
family: a code-issued family of any client, a key minted under a connector, a key, another login. -/
theorem change_ends_client_families {E : Env} {s : OSt} (hs : OInv E s) {t : Time} {tok : Token} {m : Row}
    (hv : verify E.H s.tok t tok E.c.api = some m) (hm : m.kind = .access) {z : Row} (hz : z ∈ s.tok.rows)
    (hza : z.actor = m.actor) (hzf : z.family ≠ m.family) (es : List (Time × Ev)) (tok' : Token)
    (hzd : z.digest = E.H tok') (t' : Time) (a : Aud) :
    verify E.H (orun E (ostep E s t (.base (.change tok))).1 es).tok t' tok' a = none := by
  have htok : (ostep E s t (.base (.change tok))).1.tok = revokeFams s.tok (changeFams s.tok m) t := by
    simp [ostep, ostepW, baseStep, Tokens.step, hv, hm]
  have hs1 := (ostep_ok hs t (.base (.change tok))).1
  refine o_dead_row_refused hs1 (by rw [htok]; exact dead_revokeFams t (fams_lt hs.tok _))
    (by rw [htok]; exact List.mem_map.2 ⟨z, hz, rfl⟩) ?_ es tok' ?_ t' a
  · rw [(keeps_revokeIn _ t).family]
    simp only [changeFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨z, ⟨hz, hza, hzf⟩, rfl⟩
  · rw [(keeps_revokeIn _ t).digest]; exact hzd

/-- `reuse_revokes` over the provider's state: a used, unexpired refresh token (a code-issued one included;
ended by its use) presented again by a public client revokes its family with no time test; presented by an
authenticated confidential client it revokes after the grace, and within the grace nothing changes. -/
theorem o_reuse_revokes {E : Env} {s : OSt} {t u : Time} {tok ba br : Token} {r : Row}
    (hk : Tokens.kindOf tok = some .refresh) (hl : lookup s.tok (E.H tok) = some r)
    (ha : Tokens.unexpired t r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    (ostep E s t (.base (.refresh tok ba br))).1 = revokeO s [r.family] t ∧
    (u + E.c.grace < t → (ostep E s t (.base (.refreshConf tok ba br))).1 = revokeO s [r.family] t) ∧
      (t ≤ u + E.c.grace → (ostep E s t (.base (.refreshConf tok ba br))).1 = s) := by
  obtain ⟨h0, h1, h2⟩ := reuse_revokes (ba := ba) (br := br) hk hl ha hrk hu
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [ostep_base _ _ _ _ (by simp) (by simp) (by simp), h0]; rfl
  · rw [ostep_base _ _ _ _ (by simp) (by simp) (by simp), h1 h]; rfl
  · rw [ostep_base _ _ _ _ (by simp) (by simp) (by simp), h2 h]

/-- `revocation_monotone` over the provider's events: after the revoke of a token of family F (a code-issued family
included) and ANY later events (codes, consents, redemptions), no accepted token is of F and F gets no new row. -/
theorem o_revocation_monotone {E : Env} {s : OSt} (hs : OInv E s) {t : Time} {tok : Token} {r : Row}
    (hl : lookup s.tok (E.H tok) = some r) (es : List (Time × Ev)) :
    (∀ t' tok' a r', verify E.H (orun E (ostep E s t (.base (.revoke tok))).1 es).tok t' tok' a = some r' →
      r'.family ≠ r.family) ∧
      inFs [r.family] (orun E (ostep E s t (.base (.revoke tok))).1 es).tok = inFs [r.family] s.tok := by
  have h1 : (ostep E s t (.base (.revoke tok))).1 = revokeO s [r.family] t := by
    rw [ostep_base _ _ _ _ (by simp) (by simp) (by simp)]; simp [Tokens.step, hl, revokeO]
  have hs1 := (ostep_ok hs t (.base (.revoke tok))).1
  rw [h1] at hs1 ⊢
  have hd0 : Dead [r.family] (revokeO s [r.family] t).tok :=
    dead_revokeFams t (by simpa using hs.tok.fam r (lookup_some hl).1)
  obtain ⟨hd, hc⟩ := odead_run hs1 hd0 es
  exact ⟨fun t' tok' a r' hv => by simpa using verify_dead hd hv, hc.trans (inFs_revokeFams _ _ _)⟩

/-- `reset_revokes_all` over the provider's events: after a password reset, no row the user had, code-issued tokens
of every AI client included, verifies after any later events. -/
theorem o_reset_revokes_all {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (u : Uuid) {z : Row}
    (hz : z ∈ s.tok.rows) (hza : z.actor = userActor u) (es : List (Time × Ev)) (tok : Token)
    (hzd : z.digest = E.H tok) (t' : Time) (a : Aud) :
    verify E.H (orun E (ostep E s t (.base (.reset u))).1 es).tok t' tok a = none := by
  have htok : (ostep E s t (.base (.reset u))).1.tok = revokeFams s.tok (userFams s.tok u) t := rfl
  have hs1 := (ostep_ok hs t (.base (.reset u))).1
  refine o_dead_row_refused hs1 (by rw [htok]; exact dead_revokeFams t (fams_lt hs.tok _))
    (by rw [htok]; exact List.mem_map.2 ⟨z, hz, rfl⟩) ?_ es tok ?_ t' a
  · rw [(keeps_revokeIn _ t).family]
    simp only [userFams, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨z, ⟨hz, hza⟩, rfl⟩
  · rw [(keeps_revokeIn _ t).digest]; exact hzd

/-- Law 6, RFC 6749 4.1.2, "a code used again revokes the tokens it issued": a used code presented again by its own
client with a valid binding is refused, revokes the family it issued, and after any later events no token of that
family verifies. -/
theorem code_reuse_revokes {E : Env} {s : OSt} (hs : OInv E s) {t u : Time} {q : RedeemReq} {k : Code}
    (hk : codeOf s (E.H q.code) = some k) (hc : k.client = q.cid) (hr : k.redirect = q.redirect)
    (hv : verOk E.S k q.verifier = true) (hu : k.used = some u) :
    ∃ m ∈ s.issued, m.code = some k.digest ∧ stepRedeem {} E s t q = (revokeO s [m.fam] t, false) ∧
      ∀ es t' tok a r, verify E.H (orun E (revokeO s [m.fam] t) es).tok t' tok a = some r → r.family ≠ m.fam := by
  obtain ⟨m, hm, hmc, hkf⟩ := hs.usedFam k (codeOf_some hk).1 (by simp [hu])
  have e : stepRedeem {} E s t q = (revokeO s [m.fam] t, false) := by
    simp [stepRedeem, hk, hc, hr, hv, hu, hkf]
  have h2 : (ostep E s t (.redeem q)).1 = revokeO s [m.fam] t := by
    show (stepRedeem {} E s t q).1 = _; rw [e]
  have hs1 : OInv E (revokeO s [m.fam] t) := h2 ▸ (ostep_ok hs t (.redeem q)).1
  refine ⟨m, hm, hmc, e, fun es t' tok a r hv' => ?_⟩
  have hd := (odead_run hs1 (dead_revokeFams t (by simpa using hs.metaFam m hm)) es).1
  simpa using verify_dead hd hv'

theorem shape_revoked {E : Env} {s : OSt} (hs : OInv E s) {gid : Nat}
    (hg : ∃ g ∈ s.grants, g.id = gid ∧ g.revoked = true) (t : Time) (e : Ev) :
    (∃ g ∈ (ostep E s t e).1.grants, g.id = gid ∧ g.revoked = true) ∧ famsOf (ostep E s t e).1 gid = famsOf s gid := by
  obtain ⟨-, -, h1, h2, -⟩ := ostep_ok hs t e
  obtain ⟨g, hg, hid, hr⟩ := hg
  obtain ⟨g', hg', hid', hr'⟩ := h1 g hg
  refine ⟨⟨g', hg', hid'.trans hid, hr' hr⟩, ?_⟩
  rcases h2 with h2 | ⟨m, h2, hg0⟩
  · simp [famsOf, h2]
  · have hne : m.grant ≠ gid := by
      intro e
      have := hg0 g hg (hid.trans e.symm)
      simp [this] at hr
    simp [famsOf, h2, List.filter_append, hne]

theorem revoked_run {E : Env} {s : OSt} (hs : OInv E s) {gid : Nat}
    (hg : ∃ g ∈ s.grants, g.id = gid ∧ g.revoked = true) (es : List (Time × Ev)) :
    (∃ g ∈ (orun E s es).grants, g.id = gid ∧ g.revoked = true) ∧ famsOf (orun E s es) gid = famsOf s gid := by
  induction es generalizing s with
  | nil => exact ⟨hg, rfl⟩
  | cons te es ih =>
    obtain ⟨h1, h2⟩ := shape_revoked hs hg te.1 te.2
    obtain ⟨h3, h4⟩ := ih (ostep_ok hs te.1 te.2).1 h1
    exact ⟨h3, h4.trans h2⟩

/-- Law 6, "removing a consent kills its tokens at once and for good": after the revoke of grant `gid` and ANY later
events, no accepted token is of a family hung on `gid`, and no family is ever hung on it again (its families are the
ones it had). The list `es` may be empty: "at once". -/
theorem grant_revoke_kills {E : Env} {s : OSt} (hs : OInv E s) {t : Time} {gid : Nat} {g : Consent}
    (hg : grantOf s gid = some g) (es : List (Time × Ev)) :
    (∀ t' tok a r, verify E.H (orun E (ostep E s t (.unconsent gid)).1 es).tok t' tok a = some r →
      r.family ∉ famsOf (orun E (ostep E s t (.unconsent gid)).1 es) gid) ∧
      famsOf (orun E (ostep E s t (.unconsent gid)).1 es) gid = famsOf s gid := by
  have hs1 := (ostep_ok hs t (.unconsent gid)).1
  obtain ⟨hgm, hgid⟩ := grantOf_some hg
  have hg1 : ∃ g ∈ (ostep E s t (.unconsent gid)).1.grants, g.id = gid ∧ g.revoked = true := by
    refine ⟨revokeG gid g, ?_, by rw [revokeG_id, hgid], by simp [revokeG, hgid]⟩
    show revokeG gid g ∈ (ostepW {} E s t (.unconsent gid)).1.grants
    simp only [ostepW, hg]
    exact List.mem_map.2 ⟨g, hgm, rfl⟩
  obtain ⟨⟨g', hg', hid, hr⟩, hf⟩ := revoked_run hs1 hg1 es
  have hd := (oinv_run hs1 es).grantDead g' hg' hr
  rw [hid] at hd
  refine ⟨fun t' tok a r hv => verify_dead hd hv, hf.trans ?_⟩
  show famsOf (ostepW {} E s t (.unconsent gid)).1 gid = famsOf s gid
  simp only [ostepW, hg]
  rfl

/-- Law 6, "a key minted under a connector hangs on its grant": a successful mint by a token whose family is hung on a
grant puts the key's new family into `famsOf` of that grant. -/
theorem mint_hangs_on_grant {E : Env} {s : OSt} {t : Time} {tok : Token} {q : MintReq} {mr : Row}
    (hv : verify E.H s.tok t tok E.c.api = some mr) (hex : ∃ f ∈ s.issued, f.fam = mr.family)
    (hok : (ostep E s t (.base (.mint tok q))).2 = true) :
    ∃ f ∈ s.issued, f.fam = mr.family ∧ s.tok.nextFam ∈ famsOf (ostep E s t (.base (.mint tok q))).1 f.grant := by
  obtain ⟨f, hf, hff⟩ := hex
  obtain ⟨f', hf'⟩ : ∃ f', s.issued.find? (fun x => decide (x.fam = mr.family)) = some f' := by
    cases h : s.issued.find? (fun x => decide (x.fam = mr.family)) with
    | none => exact absurd (List.find?_eq_none.1 h f hf) (by simp [hff])
    | some f' => exact ⟨f', rfl⟩
  obtain ⟨hfm, hff'⟩ := find_mem hf'
  have hok' : (Tokens.step E.c E.H s.tok t (.mint tok q)).2 = true := hok
  have hi : (ostep E s t (.base (.mint tok q))).1.issued =
      s.issued ++ [{ f' with fam := s.tok.nextFam, code := none }] := by
    show baseIssued {} E s t (Tokens.step E.c E.H s.tok t (.mint tok q)).2 (.mint tok q) = _
    rw [hok']; simp [baseIssued, hv, hf']
  refine ⟨f', hfm, by simpa using hff', List.mem_map.2 ⟨{ f' with fam := s.tok.nextFam, code := none }, ?_, rfl⟩⟩
  rw [hi, List.mem_filter]
  exact ⟨by simp, by simp⟩

/-- Law 6, "a key minted under a connector dies with the consent", from `mint_hangs_on_grant` and
`grant_revoke_kills`: after such a mint, a revoke of the connector's grant and any later events, no token of the key's
family verifies. -/
theorem minted_key_dies_with_grant {E : Env} {s : OSt} (hs : OInv E s) {t : Time} {tok : Token} {q : MintReq}
    {mr : Row} (hv : verify E.H s.tok t tok E.c.api = some mr) (hex : ∃ f ∈ s.issued, f.fam = mr.family)
    (hok : (ostep E s t (.base (.mint tok q))).2 = true) :
    ∃ f ∈ s.issued, f.fam = mr.family ∧ ∀ (g : Consent) (t2 : Time) (es : List (Time × Ev)),
      grantOf (ostep E s t (.base (.mint tok q))).1 f.grant = some g →
      ∀ t' tk a r, verify E.H (orun E (ostep E (ostep E s t (.base (.mint tok q))).1 t2 (.unconsent f.grant)).1
        es).tok t' tk a = some r → r.family ≠ s.tok.nextFam := by
  obtain ⟨f, hf, hff, hmem⟩ := mint_hangs_on_grant hv hex hok
  refine ⟨f, hf, hff, fun g t2 es hg t' tk a r hvr e => ?_⟩
  have hs1 := (ostep_ok hs t (.base (.mint tok q))).1
  obtain ⟨h1, h2⟩ := grant_revoke_kills (t := t2) hs1 hg es
  exact h1 t' tk a r hvr (by rw [h2, e]; exact hmem)

theorem rotate_after_revokeFams {c : Conf} {H : Token → Digest} {s : St} (hs : Inv c H s) {r : Row}
    (hr : r ∈ s.rows) {fs : List Family} (hf : r.family ∈ fs) (t0 t : Time) (ba br : Token) :
    rotate c H (revokeFams s fs t0) t r.digest r ba br = none := by
  cases h : rotate c H (revokeFams s fs t0) t r.digest r ba br with
  | none => rfl
  | some s' =>
    exfalso
    obtain ⟨z, hz, hzd, -, -, ha⟩ := rotate_needs_live h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    rw [(keeps_revokeIn _ _).digest] at hzd
    have e := nodup_unique hs.nodup hw hr hzd
    subst e
    have hrv : (revokeIn fs t0 w).revoked.isSome = true := by
      unfold revokeIn
      split
      · rfl
      · rename_i hn
        cases hw' : w.revoked with
        | none => exact absurd ⟨hf, hw'⟩ hn
        | some _ => simp
    simp [alive, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at ha hrv
    exact hrv ha.1

/-- Law 6, "a refresh that raced a consent revoke never leaves a live token": a rotation of a token of a family hung on
a grant, decided before the grant's revoke and written after it, writes nothing (the UPDATE's `revoked_at IS NULL`).
Stated by re-evaluation on the revoked rows; under SERIALIZABLE the rotation aborts and its retry, a serial refresh
after the revoke, finds the token revoked: the same outcome, nothing issued. -/
theorem revoke_beats_refresh {E : Env} {s : OSt} (hs : OInv E s) {r : Row} {m : Fam} (hr : r ∈ s.tok.rows)
    (hm : m ∈ s.issued) (hrf : r.family = m.fam) {g : Consent} (hg : grantOf s m.grant = some g) (t0 t : Time)
    (ba br : Token) : rotate E.c E.H (ostep E s t0 (.unconsent m.grant)).1.tok t r.digest r ba br = none := by
  have e : (ostep E s t0 (.unconsent m.grant)).1.tok = revokeFams s.tok (famsOf s m.grant) t0 := by
    show (ostepW {} E s t0 (.unconsent m.grant)).1.tok = _
    simp only [ostepW, hg]; rfl
  rw [e]
  refine rotate_after_revokeFams hs.tok hr ?_ t0 t ba br
  simp only [famsOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨m, ⟨hm, rfl⟩, hrf.symm⟩

/-! ## Racing redemptions under SERIALIZABLE, and the reset -/

theorem codeOf_use {s s1 : OSt} {d : Digest} {k : Code} {t : Time} {f : Family} (hk : codeOf s d = some k)
    (hc : s1.codes = s.codes.map (useCode k.digest t f)) : codeOf s1 d = some (useCode k.digest t f k) := by
  unfold codeOf at *
  rw [hc, List.find?_map]
  have : ((fun x => decide (x.digest = d)) ∘ useCode k.digest t f) = fun x => decide (x.digest = d) :=
    funext fun x => by simp [Function.comp, useCode_digest]
  rw [this, hk]; rfl

theorem useCode_self (d : Digest) (t : Time) (f : Family) (k : Code) (h : k.digest = d) :
    useCode d t f k = { k with used := some t, fam := some f } := by
  simp [useCode, h]

/-- Law 1 under SERIALIZABLE with retry, "two parallel redemptions of one code: no second family; zero or one live":
the transactions commit in a serial order and the loser of a race aborts (40001) and is retried on the state the
winner committed, which is the serial second redemption here. After a successful redemption, a second presentation
of the same code with a valid binding (a double submit by the client, a retried loser, a replay) is refused, issues
nothing, and revokes the one family the code issued, for good; the code is the origin of at most one family. So after
racing redemptions at most one family is live, possibly none: safe, accepted (reuse revokes). -/
theorem double_redeem {E : Env} {s : OSt} (hs : OInv E s) {t1 t2 : Time} {q1 q2 : RedeemReq}
    (hc : E.H q2.code = E.H q1.code) (h1 : (stepRedeem {} E s t1 q1).2 = true) {k : Code}
    (hk : codeOf s (E.H q1.code) = some k) (hb : k.client = q2.cid) (hr : k.redirect = q2.redirect)
    (hv : verOk E.S k q2.verifier = true) :
    (stepRedeem {} E (stepRedeem {} E s t1 q1).1 t2 q2).2 = false ∧
    ((stepRedeem {} E (stepRedeem {} E s t1 q1).1 t2 q2).1.issued.filterMap (·.code)).count k.digest ≤ 1 ∧
    ∃ m ∈ (stepRedeem {} E (stepRedeem {} E s t1 q1).1 t2 q2).1.issued, m.code = some k.digest ∧
      ∀ es t' tok a r, verify E.H (orun E (stepRedeem {} E (stepRedeem {} E s t1 q1).1 t2 q2).1 es).tok t' tok a =
        some r → r.family ≠ m.fam := by
  have h1' : stepRedeem {} E s t1 q1 = ((stepRedeem {} E s t1 q1).1, true) := Prod.ext rfl h1
  obtain ⟨k', -, -, hk', -, -, -, -, -, -, -, -, -, -, hcd⟩ := redeem_spec h1'
  rw [hk] at hk'; cases hk'
  have hs1 : OInv E (stepRedeem {} E s t1 q1).1 := (ostep_ok hs t1 (.redeem q1)).1
  have hk1 := codeOf_use hk hcd
  rw [← hc] at hk1
  have hself := useCode_self k.digest t1 s.tok.nextFam k rfl
  rw [hself] at hk1
  obtain ⟨m, hm, hmc, e, hdead⟩ := code_reuse_revokes (u := t1) hs1 hk1 hb hr (by simpa [verOk] using hv) rfl
  have hs2 : OInv E (revokeO (stepRedeem {} E s t1 q1).1 [m.fam] t2) := by
    have h2 : (ostep E (stepRedeem {} E s t1 q1).1 t2 (.redeem q2)).1 = revokeO (stepRedeem {} E s t1 q1).1 [m.fam] t2 := by
      show (stepRedeem {} E _ t2 q2).1 = _; rw [e]
    exact h2 ▸ (ostep_ok hs1 t2 (.redeem q2)).1
  rw [e]
  exact ⟨rfl, List.nodup_iff_count_le_one.1 hs2.mnd _, m, hm, hmc, hdead⟩

theorem void_run {E : Env} {s : OSt} (hs : OInv E s) {d : Digest} (h : ∃ z ∈ s.codes, z.digest = d ∧ z.void = true)
    (es : List (Time × Ev)) : ∃ z ∈ (orun E s es).codes, z.digest = d ∧ z.void = true := by
  induction es generalizing s with
  | nil => exact h
  | cons te es ih =>
    obtain ⟨hs', -, -, -, h3⟩ := ostep_ok hs te.1 te.2
    obtain ⟨z, hz, hzd, hzv⟩ := h
    obtain ⟨z', hz', hz'd, hz'v⟩ := h3 z hz hzv
    exact ih hs' ⟨z', hz', hz'd.trans hzd, hz'v⟩

/-- Law 6, "a reset voids the codes not yet redeemed": a code of user `u` unused at `u`'s password reset is never the
origin of a family, after any later events (an attacker who held the session cannot keep a code across the account
recovery). The grants' delete at the reset is `Offboard`'s cut (`cut_ends_all`), not this model's. -/
theorem reset_voids_codes {E : Env} {s : OSt} (hs : OInv E s) (t : Time) (u : Uuid) {k : Code} (hk : k ∈ s.codes)
    (hku : k.user = u) (hun : k.used = none) (es : List (Time × Ev)) :
    ∀ m ∈ (orun E (ostep E s t (.base (.reset u))).1 es).issued, m.code ≠ some k.digest := by
  have hs1 := (ostep_ok hs t (.base (.reset u))).1
  have hc1 : (ostep E s t (.base (.reset u))).1.codes = s.codes.map (voidFor (userActor u)) := rfl
  have h0 : ∃ z ∈ (ostep E s t (.base (.reset u))).1.codes, z.digest = k.digest ∧ z.void = true := by
    refine ⟨voidFor (userActor u) k, by rw [hc1]; exact List.mem_map.2 ⟨k, hk, rfl⟩, (voidFor_spec _ k).1, ?_⟩
    simp [voidFor, hku, hun]
  obtain ⟨z, hz, hzd, hzv⟩ := void_run hs1 h0 es
  have hN := oinv_run hs1 es
  intro m hm e
  obtain ⟨w, hw, hwd, hwu⟩ := hN.metaCode m hm _ e
  have := nd_unique hN.cnd hw hz (hwd.trans hzd.symm)
  subst this
  simp [hN.voidUnused w hz hzv] at hwu

/-- Law 6, the change, "a change voids the codes not yet redeemed": a code of the user unused at a
password change by the user's ACCESS token is never the origin of a family, after any later events (`revokeClientTokens`
ends a code too). -/
theorem change_voids_codes {E : Env} {s : OSt} (hs : OInv E s) {t : Time} {tok : Token} {mr : Row}
    (hv : verify E.H s.tok t tok E.c.api = some mr) (hm : mr.kind = .access) {k : Code} (hk : k ∈ s.codes)
    (hku : userActor k.user = mr.actor) (hun : k.used = none) (es : List (Time × Ev)) :
    ∀ m ∈ (orun E (ostep E s t (.base (.change tok))).1 es).issued, m.code ≠ some k.digest := by
  have hs1 := (ostep_ok hs t (.base (.change tok))).1
  have hc1 : (ostep E s t (.base (.change tok))).1.codes = s.codes.map (voidFor mr.actor) := by
    simp [ostep, ostepW, baseCodes, hv, hm]
  have h0 : ∃ z ∈ (ostep E s t (.base (.change tok))).1.codes, z.digest = k.digest ∧ z.void = true := by
    refine ⟨voidFor mr.actor k, by rw [hc1]; exact List.mem_map.2 ⟨k, hk, rfl⟩, (voidFor_spec _ k).1, ?_⟩
    simp [voidFor, hku, hun]
  obtain ⟨z, hz, hzd, hzv⟩ := void_run hs1 h0 es
  have hN := oinv_run hs1 es
  intro m hm e
  obtain ⟨w, hw, hwd, hwu⟩ := hN.metaCode m hm _ e
  have := nd_unique hN.cnd hw hz (hwd.trans hzd.symm)
  subst this
  simp [hN.voidUnused w hz hzv] at hwu

/-! ## The witness and the controls (H = id, S256 = prefix `h`) -/

def cz : Conf := ⟨100, 1000, 10, fun _ => [1, 2], [7, 8], 7⟩
def sh (v : List Char) : List Char := 'h' :: v
/-- The witness's policy row, with its own parameter `ops` (the operators, row data): only the client's owner writes
its ceiling (the registrant is the owner); a person ceiling only by a person session of an operator. -/
def polz (ops : List Actor) (who : PKind) (a : Actor) (cl : Client) (k : PKind) : Bool :=
  decide (a = cl.owner) && (decide (k ≠ .person) || (decide (who = .person) && decide (a ∈ ops)))
def E0 : Env := ⟨cz, id, sh, polz [userActor alice], fun _ => true, fun _ => false⟩
def oA : Token := pre .access ++ ['a']
def gpt : Client := ⟨7, [['r']], [1], .agent, [], .unknown, []⟩
def app : Client := ⟨8, [['r']], [1, 2], .person, [], .unknown, []⟩
def areq (rid cid gid : Nat) (body : Token) : AuthReq :=
  ⟨rid, oA, alice, cid, ['r'], .s256, sh ['v'], ['n'], [7], [1, 2], gid, body, 60⟩
def rreq (cid : Nat) (code : Token) (v : List Char) : RedeemReq :=
  ⟨cid, code, ['r'], v, [], none, none, none, none, ['x'], ['y']⟩
def rreq2 (cid : Nat) : RedeemReq := { rreq cid ['c'] ['v'] with ba := ['p'], br := ['q'] }
def gA : Token := pre .access ++ ['x']
def gR : Token := pre .refresh ++ ['y']
/-- Alice logs in (family 0), registers ChatGPT (client 7, ceiling agent, scope 1), consents (grant 1, scope 1), and
finishes a login + consent: code `c`. -/
def s0 : OSt := orun E0 ost0 [(0, .base (.login alice [1, 2] [7] ['a'] ['b'])), (1, .register oA gpt),
  (2, .consent oA alice 1 7 [1]), (3, .authorize (areq 1 7 1 ['c']))]
def s1 : OSt := (ostep E0 s0 4 (.redeem (rreq 7 ['c'] ['v']))).1

/-- Non-vacuity: ChatGPT redeems the code once: its access token verifies with scope 1 only (Alice's session had 1
and 2), the family is an agent's, via client 7, on grant 1, with the nonce; a second redemption is refused and
revokes it; Alice's disconnect (grant 1 revoked) refuses it and keeps her own session. -/
theorem oauth_witness :
    (ostep E0 s0 4 (.redeem (rreq 7 ['c'] ['v']))).2 = true ∧
    (verify id s1.tok 5 gA 7).map (·.scopes) = some [1] ∧
    s1.issued.map (fun m => (m.kind, m.via, m.grant, m.nonce)) = [(.agent, 7, 1, ['n'])] ∧
    (ostep E0 s1 6 (.redeem (rreq2 7))).2 = false ∧
    verify id (ostep E0 s1 6 (.redeem (rreq2 7))).1.tok 7 gA 7 = none ∧
    verify id (ostep E0 s1 6 (.unconsent 1)).1.tok 7 gA 7 = none ∧
    (verify id (ostep E0 s1 6 (.unconsent 1)).1.tok 7 oA 7).isSome = true := by
  decide

/-- The app's own front end (client 8, ceiling person, set by Alice's person session) logs Alice in by the code flow. -/
def sP : OSt := orun E0 s0 [(4, .register oA app), (5, .consent oA alice 2 8 [1, 2]), (6, .authorize (areq 2 8 2 ['f']))]

/-- Non-vacuity of law 5: the front end's token is a person's. -/
theorem front_end_person_witness :
    (ostep E0 sP 7 (.redeem (rreq 8 ['f'] ['v']))).1.issued.getLast?.map (·.kind) = some .person := by
  decide

/-- Control (`unguarded`), a NON-SERIALIZABLE world (go-oidc's `auth_code.go`: load, check, save of the whole code,
with no validation of the read and no conditional UPDATE): "two redemptions that read the same snapshot both issue:
code `c` is the origin of two families; the conditional UPDATE writes once". Under z0's SERIALIZABLE the second
aborts and its retry revokes instead (`double_redeem`). -/
theorem load_then_save_redeems_twice :
    (match codeOf s0 ['c'] with
      | some k => (issue { unguarded := true } E0 s0 4 (rreq 7 ['c'] ['v']) k).bind fun s1 =>
          (issue { unguarded := true } E0 s1 5 (rreq2 7) k).map fun s2 => (s2.issued.filterMap (·.code)).count ['c']
      | none => none) = some 2 ∧
    (match codeOf s0 ['c'] with
      | some k => (issue {} E0 s0 4 (rreq 7 ['c'] ['v']) k).map fun s1 => (issue {} E0 s1 5 (rreq2 7) k).isNone
      | none => none) = some true := by
  decide

/-- Control (`noReq`): "a finished login replayed (its callback twice) mints a second code for one request; z0
refuses the second". -/
theorem replayed_login_mints_second_code :
    ((ostepW { noReq := true } E0 s0 4 (.authorize (areq 1 7 1 ['d']))).1.codes.map (·.rid)).count 1 = 2 ∧
    (ostep E0 s0 4 (.authorize (areq 1 7 1 ['d']))).2 = false := by
  decide

def aplain : AuthReq := { areq 2 7 1 ['e'] with meth := .plain, chal := ['p'] }

/-- Control (`plain`): "with the `plain` method accepted, whoever saw the challenge in the authorization URL redeems
the code with it; z0 refuses `plain`, and under S256 the challenge presented as verifier is refused". -/
theorem plain_downgrade :
    (ostepW { plain := true } E0 (ostepW { plain := true } E0 s0 4 (.authorize aplain)).1 5
      (.redeem (rreq 7 ['e'] ['p']))).2 = true ∧
    (ostep E0 s0 4 (.authorize aplain)).2 = false ∧
    (ostep E0 s0 4 (.redeem (rreq 7 ['c'] (sh ['v'])))).2 = false := by
  decide

/-- The front end (client 8) set to `pkce_required` false; ChatGPT (client 7) still requires PKCE. -/
def E2 : Env := { E0 with noPkce := fun c => c == 8 }
def anone (rid cid gid : Nat) (body : Token) : AuthReq := { areq rid cid gid body with meth := .none, chal := [] }
/-- Alice consents to the front end and finishes a login with no challenge: code `f`, method `none`. -/
def sN : OSt := orun E2 s0 [(4, .register oA app), (5, .consent oA alice 2 8 [1, 2]), (6, .authorize (anone 2 8 2 ['f']))]

/-- PKCE off (Go `authorize.go:143`, `tokenendpoint.go:232`): "a client whose `pkce_required` is false gets a code with
no challenge and redeems it with no verifier; a verifier sent for it is refused; a client requiring PKCE gets no such
code, nor does the front end when it requires PKCE". -/
theorem pkce_off_cases :
    (sN.codes.find? (fun k => k.digest == ['f'])).map (·.meth) = some .none ∧
    (ostep E2 sN 7 (.redeem (rreq 8 ['f'] []))).2 = true ∧
    (ostep E2 sN 7 (.redeem (rreq 8 ['f'] ['v']))).2 = false ∧
    (ostep E2 s0 4 (.authorize (anone 2 7 1 ['e']))).2 = false ∧
    (ostep E0 (orun E0 s0 [(4, .register oA app), (5, .consent oA alice 2 8 [1, 2])]) 6
      (.authorize (anone 2 8 2 ['f']))).2 = false := by
  decide

/-- Control (`noneTakesVerifier`, the PKCE downgrade of RFC 9700 §4.8.2): "an attacker strips the challenge from the
front end's authorization request; the client, expecting PKCE, sends its verifier; accepted, the stripped code
redeems; z0 refuses a verifier for a code that has no challenge". -/
theorem none_takes_verifier_downgrades :
    (ostepW { noneTakesVerifier := true } E2 sN 7 (.redeem (rreq 8 ['f'] ['v']))).2 = true ∧
    (ostep E2 sN 7 (.redeem (rreq 8 ['f'] ['v']))).2 = false := by
  decide

/-- Control (`noBind`): "without the client check, client 9 redeems the code issued to ChatGPT". -/
theorem other_client_redeems :
    (ostepW { noBind := true } E0 s0 4 (.redeem (rreq 9 ['c'] ['v']))).2 = true ∧
    (ostep E0 s0 4 (.redeem (rreq 9 ['c'] ['v']))).2 = false := by
  decide

/-- Control (`failRevokes`, go-oidc D4): "a failed redemption that revokes the code's tokens and grant lets client 9
disconnect ChatGPT from Alice by presenting its code; z0 changes nothing". -/
theorem failed_redeem_revokes_grant :
    verify id (ostepW { failRevokes := true } E0 s1 6 (.redeem (rreq2 9))).1.tok 7 gA 7 = none ∧
    (ostep E0 s1 6 (.redeem (rreq2 9))).1 = s1 ∧ (verify id s1.tok 7 gA 7).isSome = true := by
  decide

def sL : OSt := (ostep E0 sP 7 (.setCeil oA 8 .agent)).1

/-- Control (`cachedCeil`): "a ceiling read before (at `/authorize` or registration) issues a person token after the
front end's ceiling was lowered to agent; read in the transaction, it is an agent's". -/
theorem ceiling_cached_at_registration :
    (ostepW { cachedCeil := true } E0 sL 8 (.redeem (rreq 8 ['f'] ['v']))).1.issued.getLast?.map (·.kind) =
      some .person ∧
    (ostep E0 sL 8 (.redeem (rreq 8 ['f'] ['v']))).1.issued.getLast?.map (·.kind) = some .agent := by
  decide

/-- Control (`scopeFromReq`): "scopes taken from the token request give ChatGPT scope 2, which Alice never
consented to; z0 gives the intersection, 1". -/
theorem scope_from_request_unbounded :
    (verify id (ostepW { scopeFromReq := true } E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with scopes := [2] })).1.tok
      5 gA 7).map (·.scopes) = some [2] ∧
    (verify id (ostep E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with scopes := [2] })).1.tok 5 gA 7).map (·.scopes) =
      some [1] := by
  decide

/-- Control (`viaFromBody`): "a `via` read from the body names client 9 on ChatGPT's token; z0 names the code's
client". -/
theorem via_from_body :
    (ostepW { viaFromBody := true } E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with via := some 9 })).1.issued.map
      (·.via) = [9] ∧
    (ostep E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with via := some 9 })).1.issued.map (·.via) = [7] := by
  decide

def E1 : Env := { E0 with pol := fun _ _ _ _ => false }

/-- Control (`noJudge`): "under a policy that admits no ceiling, a registration not judged by it creates a client of
ceiling person; z0 refuses it". -/
theorem ceiling_unjudged :
    let sz := orun E1 ost0 [(0, .base (.login alice [1, 2] [7] ['a'] ['b']))]
    (ostepW { noJudge := true } E1 sz 1 (.register oA app)).1.clients.map (·.ceil) = [.person] ∧
    (ostep E1 sz 1 (.register oA app)).2 = false := by
  decide

/-- Control (go-oidc's `SaveGrant`): "a rotation computed on the state before Alice's disconnect and saved whole
after it brings the revoked family back: its new access token verifies; the conditional UPDATE writes nothing". -/
theorem refresh_saves_stale_object :
    let sU := (ostep E0 s1 6 (.unconsent 1)).1
    let stale : OSt := { sU with tok := (Tokens.step cz id s1.tok 7 (.refresh gR ['p'] ['q'])).1 }
    (verify id stale.tok 8 (pre .access ++ ['p']) 7).isSome = true ∧
    rotate cz id sU.tok 7 gR (rowOf s1.tok gR) ['p'] ['q'] = none := by
  decide

/-- Control (`changeKeeps`, the change of 2026-12-03): "a password change that keeps the families hung on a grant
leaves ChatGPT's token, which verified before, verifying after Alice's change; z0's change refuses
it, as a reset does". -/
theorem change_keeping_connectors :
    (verify id s1.tok 7 gA 7).isSome = true ∧
    (verify id (ostepW { changeKeeps := true } E0 s1 6 (.base (.change oA))).1.tok 7 gA 7).isSome = true ∧
    verify id (ostep E0 s1 6 (.base (.change oA))).1.tok 7 gA 7 = none ∧
    verify id (ostep E0 s1 6 (.base (.reset alice))).1.tok 7 gA 7 = none := by
  decide

/-- Non-vacuity of an AI consenting (the consent row admits every kind in `E0`): ChatGPT's own agent token (family 1)
consents for the front end (ceiling person) and finishes the code flow under its session: the token issued is an
agent's, never above the session that consented, though the client's ceiling is person. -/
theorem agent_consents_witness :
    let sA := orun E0 s1 [(5, .register oA app), (6, .consent gA alice 3 8 [1]),
      (7, .authorize { areq 3 8 3 ['g'] with tok := gA })]
    (ostep E0 sA 8 (.redeem { rreq 8 ['g'] ['v'] with ba := ['p'], br := ['q'] })).2 = true ∧
    (ostep E0 sA 8 (.redeem { rreq 8 ['g'] ['v'] with ba := ['p'], br := ['q'] })).1.issued.getLast?.map (fun m => (m.kind, m.via)) =
      some (.agent, 8) ∧
    (verify id (ostep E0 sA 8 (.redeem { rreq 8 ['g'] ['v'] with ba := ['p'], br := ['q'] })).1.tok 9 gA 7).isSome = true := by
  decide

def oB : Token := pre .access ++ ['c']
/-- Alice and Bob log in; Alice registers ChatGPT (owner Alice, ceiling agent) and consents. -/
def sB : OSt := orun E0 ost0 [(0, .base (.login alice [1, 2] [7] ['a'] ['b'])),
  (1, .base (.login bob [1, 2] [7] ['c'] ['d'])), (2, .register oA gpt), (3, .consent oA alice 1 7 [1])]

/-- Control (`noJudge`): "Bob, a person who does not own ChatGPT, raises its ceiling to person and
Ana's next ChatGPT token is a person's; under the witness row (owner check) z0 refuses Bob". -/
theorem bob_raises_gpt :
    (ostep E0 sB 4 (.setCeil oB 7 .person)).2 = false ∧
    (ostep E0 (ostep E0 (ostepW { noJudge := true } E0 sB 4 (.setCeil oB 7 .person)).1 5
      (.authorize (areq 1 7 1 ['c']))).1 6 (.redeem (rreq 7 ['c'] ['v']))).1.issued.getLast?.map (·.kind) =
      some .person := by
  decide

/-- Control: "ChatGPT's own agent session raises its client to person": refused under the witness row; a ceiling
change on an absent client is refused. -/
theorem agent_raises_own_client :
    (ostep E0 s1 6 (.setCeil gA 7 .person)).2 = false ∧ (ostep E0 s0 4 (.setCeil oA 99 .agent)).2 = false := by
  decide

def bobApp : Client := ⟨9, [['r']], [1, 2], .person, [], .unknown, []⟩

/-- Control: "Bob registers his own client with ceiling person and is its owner, so an owner check
alone passes"; under the witness row a person ceiling needs an operator (`ops`, row data): refused; Ana, an operator,
registers the front end (`front_end_person_witness`), and Bob may register an agent client. -/
theorem bob_registers_person_client :
    (ostep E0 sB 4 (.register oB bobApp)).2 = false ∧
    (ostep E0 sB 4 (.register oB { bobApp with ceil := .agent })).2 = true := by
  decide

def mq : MintReq := ⟨[1], [7], none, none, ['k']⟩

/-- Control (`keyLoose`): "a key ChatGPT mints with its access token, not hung on the grant, outlives
Ana's disconnect; hung on the grant (z0), it dies with it". -/
theorem key_outlives_unconsent :
    (verify id (ostepW { keyLoose := true } E0 (ostepW { keyLoose := true } E0 s1 6 (.base (.mint gA mq))).1 7
      (.unconsent 1)).1.tok 8 (pre .key ++ ['k']) 7).isSome = true ∧
    (ostep E0 s1 6 (.base (.mint gA mq))).2 = true ∧
    verify id (ostep E0 (ostep E0 s1 6 (.base (.mint gA mq))).1 7 (.unconsent 1)).1.tok 8 (pre .key ++ ['k']) 7 =
      none := by
  decide

/-- Control (`keepCodes`): "a code issued before Alice's password reset is redeemed after it; z0 voids
it". -/
theorem code_survives_reset :
    (ostepW { keepCodes := true } E0 (ostepW { keepCodes := true } E0 s0 4 (.base (.reset alice))).1 5
      (.redeem (rreq 7 ['c'] ['v']))).2 = true ∧
    (ostep E0 (ostep E0 s0 4 (.base (.reset alice))).1 5 (.redeem (rreq 7 ['c'] ['v']))).2 = false := by
  decide

/-- Control (`changeKeeps`): "a code issued before Alice's password change is redeemed after it, as the earlier change
kept the connectors"; z0's change voids it (`change_voids_codes`), and the change itself commits. -/
theorem code_survives_change :
    (ostep E0 s0 4 (.base (.change oA))).2 = true ∧
    (ostepW { changeKeeps := true } E0 (ostepW { changeKeeps := true } E0 s0 4 (.base (.change oA))).1 5
      (.redeem (rreq 7 ['c'] ['v']))).2 = true ∧
    (ostep E0 (ostep E0 s0 4 (.base (.change oA))).1 5 (.redeem (rreq 7 ['c'] ['v']))).2 = false := by
  decide

/-- Control (`grantNotRechecked`): "a code authorized before Alice's disconnect, redeemed after it without reading the
grant again, gives a live token; z0 refuses". -/
theorem grant_not_rechecked :
    (ostepW { grantNotRechecked := true } E0 (ostep E0 s0 4 (.unconsent 1)).1 5 (.redeem (rreq 7 ['c'] ['v']))).2 =
      true ∧
    (ostep E0 (ostep E0 s0 4 (.unconsent 1)).1 5 (.redeem (rreq 7 ['c'] ['v']))).2 = false := by
  decide

/-- Control (`ofFromBody`): "the person read from the body names Bob on Ana's connector; z0 names the code's user". -/
theorem of_from_body :
    (ostepW { ofFromBody := true } E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with of := some bob })).1.issued.map
      (·.of) = [bob] ∧
    (ostep E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with of := some bob })).1.issued.map (·.of) = [alice] := by
  decide

/-- Control (`nonceFromBody`): "a nonce read from the token request replaces the one bound at `/authorize`". -/
theorem nonce_from_body :
    (ostepW { nonceFromBody := true } E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with nonce := some ['z'] })).1.issued.map
      (·.nonce) = [['z']] ∧
    (ostep E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with nonce := some ['z'] })).1.issued.map (·.nonce) = [['n']] := by
  decide

/-- Control (`audFromBody`): "audiences read from the token request give ChatGPT's token resource 8, never
requested at `/authorize`; z0 gives the code's, 7". -/
theorem aud_from_body :
    (verify id (ostepW { audFromBody := true } E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with res := some [8] })).1.tok
      5 gA 8).isSome = true ∧
    verify id (ostep E0 s0 4 (.redeem { rreq 7 ['c'] ['v'] with res := some [8] })).1.tok 5 gA 8 = none := by
  decide

end Z0laws.OAuth

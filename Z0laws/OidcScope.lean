import Z0laws.ScopeCheck

/-!
# OidcScope: an outside IdP's token is checked, except one issued to the app's login client

The rule: an outside IdP's tokens are checked by default; the app may declare the claim that names its login client.

> The oidc verifier checks a token's scopes by default; the app may name its one login client with
> `oidc.WithLoginClient(id)`, and a token issued to that client (recognised by `azp`, else `client_id`, else for an ID
> token only a single-valued `aud`; never by `aud` membership or a kind claim) is judged as the person's own login, by
> the table alone. Core, the policy engine and identity's own tokens do not change.
>
> `oidc.WithLoginClient` also takes the claim that names the client, when the IdP uses its own (Okta `cid`, Entra v1
> `appid`). The default stays `azp`, else `client_id`.

Model. One layer above `ScopeCheck`, whose trigger `checked`, `judgeBy` and `answer` are used unchanged (core keeps its
catalogue OR: a token holding a name z0 derives is checked whoever exempts it). A token is what reaches the Principal
after the signature, issuer, expiry and audience checks (a token refused there has no Principal, outside this model):
its scope names (`scope`, else `scp`), its `azp` and `client_id` claims as read (`Cl`: absent, a string, or anything
else), its `aud` as a list, whether its kind claim says a person (the client may set it), `idToken`: whether the
verifier recognised it as an ID token (an input, decided in Go by the test below; NOT "has no scope"), and `vendor`:
each vendor client claim `V` as read (`cid`, `appid`, and the declared one if it is another; `V` finite). The
verifier's configuration (one per issuer) is `lc` (`WithLoginClient`: the client and its declared claim, `none` without
it) and `idTokens` (`WithIDTokens`). `login` is the key in H1's order, with the declared claim read first; `princ` sets
`CheckScopes` to its negation. The controls swap the key only (`princBy`).

Laws.
* `login_some`: the key in one line: every client claim it reads (`azp`, `client_id`, the declared claim) is absent or
  names the login client and one names it; or none is present, the verifier takes ID tokens, the token is a recognised
  ID token with no vendor claim, and its `aud` is exactly the login client.
* `login_key`: the key's cases, one Go test each. Who is NOT a login: no login client; a read claim that is not a
  string; a read claim naming another client (two that disagree included); with no read claim, anything but that ID
  token. Who IS: the read claims agree on the login client, or that ID token. The kind claim and the scope names are
  never read.
* `vendor_claim_no_id_step`: a token carrying any vendor claim (`cid`, `appid`, declared or not) never takes the
  ID-token step; if it is a login, a claim the key reads names the login client.
* `undeclared_claim_never_exempts`: a vendor claim that is not the declared one is never read as the client: whatever
  it holds, the token is a login only if it is one without that claim.
* `third_party_bounded`: a token that is not a login is allowed an op iff the table allows it and the token holds
  every name it needs: `T ⊓ ↑S` (an instance of `ScopeCheck.issued_token_always_checked`), under any trigger set.
* `third_party_monotone`: for a token that is not a login, more scope names never allow less: the
  key reads no scope name, so the token stays not a login, and its allowed set grows.
* `login_client_is_login`: a login token whose names are all protocol scopes gets the table's answer
  (`tableAlone`, the person's own login); one holding a name z0 derives is checked exactly like a third party.
* `stronger_trigger_narrows`: a trigger that fires on more principals allows a subset of the ops, for every principal;
  so the verifier of option 2 allows a token at most what the verifier before it did (the migration narrows only).
Witnesses: `h_c1_closed`, `declared_claim_cases`. Controls (each a wrong key allows a delete z0 refuses):
`fewer_scopes_wider` (the earlier verifier), `aud_key_breaks` (`aud` membership, Keycloak's audience
resolve), `scopeless_key_breaks` (the ID-token step keyed on "no scope": an Entra v1 daemon's token),
`kind_key_breaks`, `unknown_client_exempt_breaks` (an absent, malformed or disagreeing client claim
exempts), `undeclared_claim_breaks` (a vendor claim read though not declared), `vendor_id_step_breaks` (the ID-token
step taken by a token carrying a vendor claim). `ScopeCheck.flag_only_breaks` is the control on core's OR.

What the Go must make true (the test list, `contrib/identity/oidc`):
- [ ] `principal` sets `CheckScopes = !login(...)` on every token, BEFORE the `WithClaims` mapper runs; core's
  `authConfig.checks` keeps `CheckScopes || any catalogue name` (no change).
- [ ] `login` reads the declared claim (if `WithLoginClient` named one), `azp` and `client_id`: every one present must
  be a string naming the login client, and one must be present; with none present, only under `WithIDTokens`, only a
  token recognised as an ID token, with no vendor claim, whose `aud` is exactly one value, the login client. Never
  `aud` membership, the kind claim, the scope names, or a vendor claim that was not declared. A claim present with
  JSON `null` is "not a string" (`Cl.other`): checked.
- [ ] `idToken` is decided once, in claims.go, by the test that already lets an ID token through under `WithIDTokens`:
  `typ` `id_token+jwt`, or no `scope`/`scp` and a `nonce`, `at_hash` or `c_hash` claim. It is false when `typ` is
  `at+jwt` or `application/at+jwt` (RFC 9068 §2.1: an access token never takes the step). The step is refused when a
  vendor claim is present: `appid`, `cid`, or the declared claim (`noVendor`). Residual assumption, stated in the Go
  doc of `WithIDTokens` and `WithLoginClient`: the provider signs no access token that passes this test with no client
  claim and the login client as its only `aud`; turn `WithIDTokens` on only for such a provider.
- [ ] `New` refuses `WithLoginClient("")`, an empty declared claim name, and `WithIDTokens` without `WithLoginClient`.
- [ ] tests of `login` (one row each): azp = login client: exempt; azp = another: checked; no azp, client_id = login
  client: exempt; azp ≠ client_id (either way round): checked; neither claim: checked; azp or client_id not a string
  (a number, an array, `null`): checked; an ID token under `WithIDTokens` with `aud` = [login client]: exempt; with two
  auds holding it: checked; the same token without `WithIDTokens`: refused or checked, never exempt; the same ID token
  carrying `appid` or `cid`: checked; an access token under `WithIDTokens` whose `aud` holds the login client and
  whose `azp` is a third party: checked; an Entra v1 daemon token (no `scp`, `roles`, `appid` = a third party, no
  azp/client_id, `aud` = [login client]), with and without `WithIDTokens`: checked; an `at+jwt` with no client claim
  and `aud` = [login client] under `WithIDTokens`: checked; a person kind claim on a third-party token: checked; no
  `WithLoginClient`: every token checked.
- [ ] tests of the declared claim: `cid` declared, `cid` = login client: exempt; `cid` = another: checked; `cid` =
  login client and `azp` or `client_id` = another: checked; `cid` not a string: checked; `cid` absent, `azp` = login
  client: exempt; `cid` = login client with nothing declared, or with `appid` declared: checked; `appid` declared,
  `appid` = login client: exempt.
- [ ] a login-client token holding `notes:read` is refused a delete (403 `insufficient_scope`, `notes:delete`) and
  reads; a third-party `openid` token is refused every operation (403 `insufficient_scope`); an agent's token
  holding `notes:create` creates (an AI acts within its names).

Not modelled: the signature, issuer, expiry and audience checks before the key (`claims.go`); the `WithClaims` mapper,
which may set any `CheckScopes` (it runs after: a Go-must above); how the IdP issued a token naming the login client.
The law assumes every such token came from the person's own interactive flow, so the login client is hardened at the
IdP (a doc rule of `WithLoginClient` and the README): no `client_credentials` grant (service account), no device
grant, no ROPC, no token exchange into it, no `webOrigins` wildcard, never a CLI or MCP client, one per surface. It
also assumes the declared claim names the client that obtained the token at that issuer (the app declares it from the
IdP's documentation). Several login clients: later, as records judged by rows.
-/

namespace Z0laws.OidcScope

open ScopeCheck

/-- A claim as the verifier reads it: absent, a string, or anything else (a number, an array, an object). -/
inductive Cl (C : Type)
  | absent
  | str (c : C)
  | other
  deriving DecidableEq, Repr

/-- A token that passed the signature, issuer, expiry and audience checks. -/
structure Tok (N C V : Type) where
  scopes : List N
  azp : Cl C
  clientId : Cl C
  aud : List C
  /-- The kind claim (`WithKindClaim`) says a person; the client may set it. -/
  person : Bool
  /-- The verifier recognised it as an ID token (`typ` `id_token+jwt`, or a nonce, `at_hash` or `c_hash` and no
  scope; never an `at+jwt`). -/
  idToken : Bool
  /-- Each vendor client claim (`cid`, `appid`, the declared one) as read. -/
  vendor : V → Cl C

/-- `WithLoginClient`: the login client, and the claim that names the client at this issuer (`none`: `azp`, else
`client_id`; Okta `cid`, Entra v1 `appid`). -/
structure LC (C V : Type) where
  id : C
  claim : Option V

variable {N C V Op : Type} [DecidableEq N] [DecidableEq C] [Fintype V]

/-- The declared claim as read (absent when none is declared). -/
def declared (cl : Option V) (t : Tok N C V) : Cl C :=
  match cl with
  | none => .absent
  | some v => t.vendor v

/-- No vendor client claim is present. -/
def noVendor (t : Tok N C V) : Bool := decide (∀ v, t.vendor v = .absent)

/-- A claim fits `c`: absent, or a string naming `c`. -/
def fits (c : C) : Cl C → Bool
  | .absent => true
  | .str a => decide (a = c)
  | .other => false

/-- **The login key** (H1's order, `claims.go` `login`): the token was issued to the login client `c`. The declared
claim, else `azp`, else `client_id`; every one present must name `c`; with none, only a token recognised as an ID token,
with no vendor claim, under `WithIDTokens`, whose `aud` is exactly `[c]`. Anything unknown (a claim that is not a
string, no login client) is not a login. -/
def login (lc : Option (LC C V)) (idTokens : Bool) (t : Tok N C V) : Bool :=
  match lc with
  | none => false
  | some ⟨c, cl⟩ =>
    match declared cl t, t.azp, t.clientId with
    | .str d, _, _ => decide (d = c) && fits c t.azp && fits c t.clientId
    | .absent, .str a, .str b => decide (a = c) && decide (b = c)
    | .absent, .str a, .absent => decide (a = c)
    | .absent, .absent, .str b => decide (b = c)
    | .absent, .absent, .absent => idTokens && t.idToken && noVendor t && decide (t.aud = [c])
    | _, _, _ => false

/-- The Principal a key makes of a token: its names, checked unless the key says login. -/
def princBy (key : Tok N C V → Bool) (t : Tok N C V) : Principal N := ⟨t.scopes, !key t⟩

/-- The Principal `oidc.New` makes (option 2). -/
def princ (lc : Option (LC C V)) (idTokens : Bool) (t : Tok N C V) : Principal N := princBy (login lc idTokens) t

/-- The earlier verifier: never `CheckScopes`. -/
def princOld (t : Tok N C V) : Principal N := ⟨t.scopes, false⟩

omit [DecidableEq N] in
/-- **login_some** (the key in one line): every read claim fits the login client and one names it, or none is present
and the token takes the ID-token step. -/
theorem login_some (c : C) (cl : Option V) (idT : Bool) (t : Tok N C V) :
    login (some ⟨c, cl⟩) idT t = true ↔
      (fits c (declared cl t) = true ∧ fits c t.azp = true ∧ fits c t.clientId = true ∧
          (declared cl t = .str c ∨ t.azp = .str c ∨ t.clientId = .str c)) ∨
        (declared cl t = .absent ∧ t.azp = .absent ∧ t.clientId = .absent ∧
          idT = true ∧ t.idToken = true ∧ noVendor t = true ∧ t.aud = [c]) := by
  simp only [login]
  cases hd : declared cl t <;> cases ha : t.azp <;> cases hc : t.clientId <;>
    simp [fits, and_assoc] <;> aesop

omit [DecidableEq N] in
/-- **login_key** (the Go test list of `login`): who is not a login, who is, what is never read, and the converse. -/
theorem login_key (lc : Option (LC C V)) (idT : Bool) (t : Tok N C V) :
    login (none : Option (LC C V)) idT t = false ∧
    (∀ c cl, lc = some ⟨c, cl⟩ →
      (t.azp = .other ∨ t.clientId = .other ∨ declared cl t = .other → login lc idT t = false) ∧
      (∀ a, a ≠ c → t.azp = .str a ∨ t.clientId = .str a ∨ declared cl t = .str a → login lc idT t = false) ∧
      (t.azp = .absent → t.clientId = .absent → declared cl t = .absent →
        (login lc idT t = true ↔ idT = true ∧ t.idToken = true ∧ noVendor t = true ∧ t.aud = [c])) ∧
      (fits c t.azp = true → fits c t.clientId = true → fits c (declared cl t) = true →
        t.azp = .str c ∨ t.clientId = .str c ∨ declared cl t = .str c → login lc idT t = true) ∧
      (login lc idT t = true →
        t.azp = .str c ∨ t.clientId = .str c ∨ declared cl t = .str c ∨
          (idT = true ∧ t.idToken = true ∧ noVendor t = true ∧ t.aud = [c]))) ∧
    (∀ k (S' : List N), login lc idT { t with person := k, scopes := S' } = login lc idT t) := by
  refine ⟨rfl, fun c cl hlc => ?_, fun _ _ => rfl⟩
  subst hlc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [← Bool.not_eq_true, login_some]
    rcases h with h | h | h <;> simp [h, fits]
  · intro a hac h
    rw [← Bool.not_eq_true, login_some]
    rcases h with h | h | h <;> simp [h, fits, hac]
  · intro h1 h2 h3
    simp [login_some, h1, h2, h3]
  · intro h1 h2 h3 h4
    rw [login_some]
    exact Or.inl ⟨h3, h1, h2, by tauto⟩
  · intro h
    rcases (login_some c cl idT t).1 h with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> tauto

omit [DecidableEq N] in
/-- **vendor_claim_no_id_step**: a token carrying any vendor client claim (`cid`, `appid`, declared or not) never takes
the ID-token step: if it is a login, a claim the key reads names the login client. -/
theorem vendor_claim_no_id_step (c : C) (cl : Option V) (idT : Bool) (t : Tok N C V) (w : V)
    (hw : t.vendor w ≠ .absent) (h : login (some ⟨c, cl⟩) idT t = true) :
    declared cl t = .str c ∨ t.azp = .str c ∨ t.clientId = .str c := by
  rcases (login_some c cl idT t).1 h with ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, hv, -⟩
  · exact h
  · simp only [noVendor, decide_eq_true_eq] at hv
    exact absurd (hv w) hw

omit [DecidableEq N] in
/-- **undeclared_claim_never_exempts**: a vendor claim `w` that is not the declared one is never read as the client:
whatever it holds, the token is a login only if it is one with `w` absent. -/
theorem undeclared_claim_never_exempts [DecidableEq V] (c : C) (cl : Option V) (idT : Bool) (t : Tok N C V) (w : V)
    (hw : cl ≠ some w) (x : Cl C) :
    login (some ⟨c, cl⟩) idT { t with vendor := Function.update t.vendor w x } = true →
      login (some ⟨c, cl⟩) idT { t with vendor := Function.update t.vendor w .absent } = true := by
  have hd : ∀ y : Cl C, declared cl { t with vendor := Function.update t.vendor w y } = declared cl t := by
    intro y
    cases cl with
    | none => rfl
    | some v =>
      have : v ≠ w := fun h => hw (h ▸ rfl)
      simp [declared, Function.update_of_ne this]
  rw [login_some, login_some, hd, hd]
  rintro (h | ⟨h1, h2, h3, h4, h5, hv, h6⟩)
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, h3, h4, h5, ?_, h6⟩
    simp only [noVendor, decide_eq_true_eq] at hv ⊢
    intro v
    by_cases hvw : v = w
    · subst hvw; simp
    · simpa [Function.update_of_ne hvw] using hv v

omit [DecidableEq N] in
/-- A token that is not a login is checked. -/
lemma princ_checks {lc : Option (LC C V)} {idT : Bool} {t : Tok N C V} (h : login lc idT t = false) :
    (princ lc idT t).checkScopes = true := by
  simp [princ, princBy, h]

/-- **third_party_bounded.** A token that is not a login is allowed an op iff the table allows it and the token holds
every name the op needs (`T ⊓ ↑S`), under any trigger set `derived`. -/
theorem third_party_bounded (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option (LC C V))
    (idT : Bool) (t : Tok N C V) (h : login lc idT t = false) (op : Op) :
    answer derived tbl need (some (princ lc idT t)) op = .allow ↔
      tbl op = true ∧ ∀ n ∈ need op, n ∈ t.scopes := by
  by_cases ht : tbl op = true
  · simpa [ht, princ, princBy] using
      issued_token_always_checked derived tbl need (princ lc idT t) op (princ_checks h) ht
  · simp [answer, judgeBy, ht]

/-- **third_party_monotone**. For a token that is not a login, adding scope names never allows
fewer ops. -/
theorem third_party_monotone (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option (LC C V))
    (idT : Bool) (t : Tok N C V) (S' : List N) (h : login lc idT t = false) (hs : t.scopes ⊆ S') :
    {op | answer derived tbl need (some (princ lc idT t)) op = .allow} ⊆
      {op | answer derived tbl need (some (princ lc idT { t with scopes := S' })) op = .allow} := by
  intro op hop
  simp only [Set.mem_ofPred_eq] at hop ⊢
  rw [third_party_bounded derived tbl need lc idT t h] at hop
  have h' : login lc idT { t with scopes := S' } = false :=
    ((login_key lc idT t).2.2 t.person S').trans h
  rw [third_party_bounded derived tbl need lc idT _ h']
  exact ⟨hop.1, fun n hn => hs (hop.2 n hn)⟩

/-- **login_client_is_login.** A token issued to the login client whose names are all protocol scopes is judged by
the table alone, as the person's own login; one holding a name z0 derives is checked exactly (M3: core's OR). -/
theorem login_client_is_login (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option (LC C V))
    (idT : Bool) (t : Tok N C V) (h : login lc idT t = true) (op : Op) :
    ((∀ n ∈ t.scopes, derived n = false) →
      answer derived tbl need (some (princ lc idT t)) op = tableAlone tbl op) ∧
    ((∃ n ∈ t.scopes, derived n = true) →
      (answer derived tbl need (some (princ lc idT t)) op = .allow ↔
        tbl op = true ∧ ∀ n ∈ need op, n ∈ t.scopes)) := by
  refine ⟨fun hf => uncatalogued_token_table_alone derived tbl need _ hf (by simp [princ, princBy, h]) op,
    fun hd => ?_⟩
  by_cases ht : tbl op = true
  · simpa [ht, princ, princBy] using
      checked_exact derived tbl need (princ lc idT t) op (checked_of_derived hd) ht
  · simp [answer, judgeBy, ht]

/-- **stronger_trigger_narrows.** A trigger that fires on more principals allows a subset of the ops, for every
principal (or none); so option 2's verifier allows any token at most what the verifier before it allowed. -/
theorem stronger_trigger_narrows (trig trig' : Principal N → Bool) (hle : ∀ p, trig p = true → trig' p = true)
    (tbl : Op → Bool) (need : Op → List N) (pr : Option (Principal N)) :
    {op | judgeBy trig' tbl need pr op = .allow} ⊆ {op | judgeBy trig tbl need pr op = .allow} ∧
    ∀ (derived : N → Bool) (lc : Option (LC C V)) (idT : Bool) (t : Tok N C V),
      {op | answer derived tbl need (some (princ lc idT t)) op = .allow} ⊆
        {op | answer derived tbl need (some (princOld t)) op = .allow} := by
  have key : ∀ (q q' : Principal N → Bool) (p p' : Principal N), p.scopes = p'.scopes →
      (q p = true → q' p' = true) → ∀ op, judgeBy q' tbl need (some p') op = .allow →
        judgeBy q tbl need (some p) op = .allow := by
    intro q q' p p' hs hq op h
    by_cases ht : tbl op = true
    · have hm : missing p (need op) = missing p' (need op) := by simp [missing, hs]
      cases hp' : passes q' p' (need op)
      · simp [judgeBy, ht, hp'] at h
      · have hp : passes q p (need op) = true := by
          cases hqp : q p
          · simp [passes, hqp]
          · have := hq hqp
            simp only [passes, this, Bool.not_true, Bool.false_or] at hp'
            simp [passes, hm, hp']
        simp [judgeBy, ht, hp]
    · simp [judgeBy, ht] at h
  refine ⟨fun op h => ?_, fun derived lc idT t op h =>
    key (checked derived) (checked derived) (princOld t) (princ lc idT t) rfl ?_ op h⟩
  · cases pr with
    | none => by_cases ht : tbl op = true <;> simp_all [judgeBy]
    | some p => exact key trig trig' p p rfl (hle p) op h
  · intro hc
    simp only [checked, princOld, Bool.false_or] at hc
    simp [checked, princ, princBy, hc]

/-! ## Witness and controls (ScopeCheck's `notes`, the login client `web`) -/

/-- The clients: the app's login client, a third-party notes app, an AI agent's own client, the API. -/
inductive Cli
  | web | notesApp | agent | api
  deriving DecidableEq, Repr

/-- The vendor client claims: Okta's `cid`, Entra v1's `appid`. -/
inductive Vc
  | cid | appid
  deriving DecidableEq, Repr

instance : Fintype Vc := ⟨⟨↑[Vc.cid, .appid], by decide⟩, fun v => by cases v <;> decide⟩

/-- A token's vendor claims: none. -/
def nv : Vc → Cl Cli := fun _ => .absent

/-- A token's vendor claims: `v` holds `x`, the other is absent. -/
def vc (v : Vc) (x : Cl Cli) : Vc → Cl Cli := fun w => if w = v then x else .absent

/-- An access token issued to `c` (by `azp`), with the names `l`. -/
def at_ (c : Cli) (l : List Nm) : Tok Nm Cli Vc := ⟨l, .str c, .absent, [.api], false, false, nv⟩

/-- An access token whose only client claim is the vendor claim `v` = `c`, with the names `l`. -/
def vt (v : Vc) (c : Cl Cli) (l : List Nm) : Tok Nm Cli Vc := ⟨l, .absent, .absent, [.api], false, false, vc v c⟩

/-- An ID token the verifier recognised (a nonce or `at_hash`, no scope), with no `azp`, no `client_id` and no vendor
claim, the `aud` given. -/
def idt (aud : List Cli) : Tok Nm Cli Vc := ⟨[], .absent, .absent, aud, false, true, nv⟩

/-- `WithLoginClient("web")`, with the declared claim given. -/
def web (cl : Option Vc) : Option (LC Cli Vc) := some ⟨.web, cl⟩

/-- z0's decision under option 2 with the login client and its declared claim given, and `WithIDTokens` as given. -/
def z0ansBy (lc : Option (LC Cli Vc)) (idT : Bool) (t : Tok Nm Cli Vc) (op : NOp) : Ans Nm :=
  answer derivedN allowAll needN (some (princ lc idT t)) op

/-- z0's decision under option 2, with `web` the login client (no declared claim) and `WithIDTokens` as given. -/
def z0ans (idT : Bool) (t : Tok Nm Cli Vc) (op : NOp) : Ans Nm := z0ansBy (web none) idT t op

/-- **h_c1_closed** (witness, non-vacuity of every law above), under a table that allows the person every op:
1. a third party's `openid` token is refused every op; the login client's is allowed every op;
2. a third party's `openid notes:read` reads and is refused a delete; so is the login client's;
3. an agent's own `notes:create` token creates (an AI acts within its names) and is refused a delete;
4. `client_id` alone (RFC 9068): the login client's is a login, another's is checked; `azp` = `web` with `client_id` =
   `notesApp` is checked;
5. an ID token with `aud` = [web] under `WithIDTokens` is a login; with two auds, or without `WithIDTokens`, checked;
6. with no login client, the login client's token is checked. -/
theorem h_c1_closed :
    (∀ op, z0ans false (at_ .notesApp [.openid]) op ≠ .allow ∧ z0ans false (at_ .web [.openid]) op = .allow) ∧
    z0ans false (at_ .notesApp [.openid, .notesRead]) .read = .allow ∧
      z0ans false (at_ .notesApp [.openid, .notesRead]) .delete = .insufficient [.notesDelete] ∧
      z0ans false (at_ .web [.openid, .notesRead]) .read = .allow ∧
      z0ans false (at_ .web [.openid, .notesRead]) .delete = .insufficient [.notesDelete] ∧
    z0ans false (at_ .agent [.notesCreate]) .create = .allow ∧
      z0ans false (at_ .agent [.notesCreate]) .delete = .insufficient [.notesDelete] ∧
    z0ans false ⟨[.openid], .absent, .str .web, [.api], false, false, nv⟩ .delete = .allow ∧
      z0ans false ⟨[.openid], .absent, .str .notesApp, [.api], false, false, nv⟩ .delete =
        .insufficient [.notesDelete] ∧
      z0ans false ⟨[.openid], .str .web, .str .notesApp, [.api], false, false, nv⟩ .delete =
        .insufficient [.notesDelete] ∧
    z0ans true (idt [.web]) .delete = .allow ∧
      z0ans true (idt [.web, .api]) .delete = .insufficient [.notesDelete] ∧
      z0ans false (idt [.web]) .delete = .insufficient [.notesDelete] ∧
    z0ansBy none false (at_ .web [.openid]) .delete = .insufficient [.notesDelete] := by
  refine ⟨fun op => ?_, by decide⟩
  cases op <;> decide

/-- **declared_claim_cases** (witness of the declared claim), `openid` tokens and a delete:
1. `cid` declared (Okta): `cid` = web deletes; `cid` = notesApp, `cid` not a string, or `cid` = web with `azp` or
   `client_id` = notesApp, is checked; `cid` absent and `azp` = web deletes (the default still read);
2. `cid` = web with nothing declared, or with `appid` declared, is checked;
3. `appid` declared (Entra v1): `appid` = web deletes; an Entra v2 token (`azp` = web, no `appid`) deletes;
4. an ID token with `aud` = [web] under `WithIDTokens` and `cid` declared deletes; the same carrying `appid` = web, with
   `cid` declared, is checked. -/
theorem declared_claim_cases :
    z0ansBy (web (some .cid)) false (vt .cid (.str .web) [.openid]) .delete = .allow ∧
      z0ansBy (web (some .cid)) false (vt .cid (.str .notesApp) [.openid]) .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .cid)) false (vt .cid .other [.openid]) .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .cid)) false ⟨[.openid], .str .notesApp, .absent, [.api], false, false, vc .cid (.str .web)⟩
        .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .cid)) false ⟨[.openid], .absent, .str .notesApp, [.api], false, false, vc .cid (.str .web)⟩
        .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .cid)) false (at_ .web [.openid]) .delete = .allow ∧
    z0ans false (vt .cid (.str .web) [.openid]) .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .appid)) false (vt .cid (.str .web) [.openid]) .delete = .insufficient [.notesDelete] ∧
    z0ansBy (web (some .appid)) false (vt .appid (.str .web) [.openid]) .delete = .allow ∧
      z0ansBy (web (some .appid)) false (at_ .web [.openid]) .delete = .allow ∧
    z0ansBy (web (some .cid)) true (idt [.web]) .delete = .allow ∧
      z0ansBy (web (some .cid)) true ⟨[], .absent, .absent, [.web], false, true, vc .appid (.str .web)⟩ .delete =
        .insufficient [.notesDelete] := by
  decide

/-- Control (`fewer_scopes_wider`, the earlier verifier): a third party's `openid` deletes where its
`openid notes:read` is refused a delete, so fewer names gave more; under option 2 neither deletes. -/
theorem fewer_scopes_wider :
    answer derivedN allowAll needN (some (princOld (at_ .notesApp [.openid]))) .delete = .allow ∧
    answer derivedN allowAll needN (some (princOld (at_ .notesApp [.openid, .notesRead]))) .delete =
      .insufficient [.notesDelete] ∧
    z0ans false (at_ .notesApp [.openid]) .delete ≠ .allow := by
  decide

/-- A key on `aud` membership. -/
def audKey (t : Tok Nm Cli Vc) : Bool := decide (Cli.web ∈ t.aud)

/-- Control (`aud_key_breaks`). Keycloak's audience resolve puts the login client `web` into a third party's
`aud`: an `aud`-membership key lets that `openid` token delete; so does "a scope-less token under `WithIDTokens` is a
login" for a third party's scope-less access token, and `aud` membership for an ID token with two auds. z0 refuses
all three. -/
theorem aud_key_breaks :
    let ar : Tok Nm Cli Vc := ⟨[.openid], .str .notesApp, .absent, [.api, .web], false, false, nv⟩
    let ar0 : Tok Nm Cli Vc := ⟨[], .str .notesApp, .absent, [.api, .web], false, false, nv⟩
    answer derivedN allowAll needN (some (princBy audKey ar)) .delete = .allow ∧
      z0ans false ar .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy (fun t : Tok Nm Cli Vc => t.scopes.isEmpty) ar0)) .delete =
        .allow ∧
      z0ans true ar0 .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy audKey (idt [.web, .api]))) .delete = .allow ∧
      z0ans true (idt [.web, .api]) .delete = .insufficient [.notesDelete] := by
  decide

/-- The ID-token step of commit d4159fc109: keyed on "no scope" instead of "recognised as an ID token". -/
def scopelessKey (t : Tok Nm Cli Vc) : Bool :=
  match t.azp, t.clientId with
  | .absent, .absent => t.scopes.isEmpty && decide (t.aud = [Cli.web])
  | _, _ => login (web none) true t

/-- Control (`scopeless_key_breaks`). An Entra v1 daemon's client_credentials token for an app whose login
client is also its API registration: no `scp` (only `roles`), `appid` = the daemon (so not recognised as an ID token),
no `azp`, no `client_id`, `aud` = the login client. A step keyed on "no scope" exempts it under `WithIDTokens` and it
deletes; z0 checks it, with or without `WithIDTokens`, and still exempts the recognised ID token of the same shape. -/
theorem scopeless_key_breaks :
    let dm : Tok Nm Cli Vc := ⟨[], .absent, .absent, [.web], false, false, vc .appid (.str .notesApp)⟩
    answer derivedN allowAll needN (some (princBy scopelessKey dm)) .delete = .allow ∧
      z0ans true dm .delete = .insufficient [.notesDelete] ∧
      z0ans false dm .delete = .insufficient [.notesDelete] ∧
      z0ans true (idt [.web]) .delete = .allow := by
  decide

/-- Control (`kind_key_breaks`): a key that also exempts a person kind claim lets a third party that sets
it delete; z0 refuses. -/
theorem kind_key_breaks :
    let tk : Tok Nm Cli Vc := ⟨[.openid], .str .notesApp, .absent, [.api], true, false, nv⟩
    answer derivedN allowAll needN
        (some (princBy (fun t => login (web none) false t || t.person) tk)) .delete = .allow ∧
      z0ans false tk .delete = .insufficient [.notesDelete] := by
  decide

/-- A key that exempts unless `azp` names another client (M1's negative compare). -/
def negKey (t : Tok Nm Cli Vc) : Bool :=
  match t.azp with
  | .str a => decide (a = .web)
  | _ => true

/-- Control (`unknown_client_exempt_breaks`): a key on which an unknown client exempts lets a delete through for a
token with no client claim, with an `azp` that is not a string, and (reading `azp` alone) with `azp` = `web` but
`client_id` = `notesApp`; z0 refuses each. -/
theorem unknown_client_exempt_breaks :
    let tn : Tok Nm Cli Vc := ⟨[.openid], .absent, .absent, [.api], false, false, nv⟩
    let tx : Tok Nm Cli Vc := ⟨[.openid], .other, .str .web, [.api], false, false, nv⟩
    let td : Tok Nm Cli Vc := ⟨[.openid], .str .web, .str .notesApp, [.api], false, false, nv⟩
    answer derivedN allowAll needN (some (princBy negKey tn)) .delete = .allow ∧
      z0ans false tn .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy negKey tx)) .delete = .allow ∧
      z0ans false tx .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy negKey td)) .delete = .allow ∧
      z0ans false td .delete = .insufficient [.notesDelete] := by
  decide

/-- A key that reads every vendor claim as the client, declared or not. -/
def anyVendorKey (t : Tok Nm Cli Vc) : Bool := login (web (some .cid)) false t || login (web (some .appid)) false t

/-- Control (`undeclared_claim_breaks`): at an issuer where `cid` is not the client claim (nothing declared,
or `appid` declared), a third party's token carrying `cid` = web and no other client claim deletes under a key that
reads every vendor claim; z0 checks it under both configurations. -/
theorem undeclared_claim_breaks :
    let tc : Tok Nm Cli Vc := vt .cid (.str .web) [.openid]
    answer derivedN allowAll needN (some (princBy anyVendorKey tc)) .delete = .allow ∧
      z0ans false tc .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .appid)) false tc .delete = .insufficient [.notesDelete] := by
  decide

/-- The ID-token step of commit c2ba9927c9 in the model: no `noVendor` (the vendor claims left to the `idToken`
input). -/
def noVendorFreeKey (t : Tok Nm Cli Vc) : Bool :=
  match t.azp, t.clientId with
  | .absent, .absent => t.idToken && decide (t.aud = [Cli.web])
  | _, _ => login (web none) true t

/-- Control (`vendor_id_step_breaks`): a token recognised as an ID token (a stray `nonce`) that carries `appid` = a
third party, `aud` = [web], and no `azp` or `client_id`: the step without `noVendor` exempts it and it deletes; z0
checks it under `WithIDTokens`, with nothing or `cid` declared. -/
theorem vendor_id_step_breaks :
    let tv : Tok Nm Cli Vc := ⟨[], .absent, .absent, [.web], false, true, vc .appid (.str .notesApp)⟩
    answer derivedN allowAll needN (some (princBy noVendorFreeKey tv)) .delete = .allow ∧
      z0ans true tv .delete = .insufficient [.notesDelete] ∧
      z0ansBy (web (some .cid)) true tv .delete = .insufficient [.notesDelete] := by
  decide

end Z0laws.OidcScope

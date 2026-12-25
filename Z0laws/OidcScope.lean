import Z0laws.ScopeCheck

/-!
# OidcScope: an outside IdP's token is checked, except one issued to the app's login client (round table 100)

Source: hub `docs/epics/18-design/18.2d-2.md`, "Owner decision (Calvin, 2026-12-15): an outside IdP's tokens are
checked by default (round table 100)"; design `docs/round-table-100/synthesis.md` (adversary H1 and M3).

> The oidc verifier checks a token's scopes by default; the app may name its one login client with
> `oidc.WithLoginClient(id)`, and a token issued to that client (recognised by `azp`, else `client_id`, else for an ID
> token only a single-valued `aud`; never by `aud` membership or a kind claim) is judged as the person's own login, by
> the table alone. Core, the policy engine and identity's own tokens do not change.

Model. One layer above `ScopeCheck`, whose trigger `checked`, `judgeBy` and `answer` are used unchanged (core keeps its
catalogue OR: a token holding a name z0 derives is checked whoever exempts it). A token is what reaches the Principal
after the signature, issuer, expiry and audience checks (a token refused there has no Principal, outside this model):
its scope names (`scope`, else `scp`), its `azp` and `client_id` claims as read (`Cl`: absent, a string, or anything
else), its `aud` as a list, whether its kind claim says a person (the client may set it), and `idToken`: whether the
verifier recognised it as an ID token (an input, decided in Go by the test below; NOT "has no scope"). The verifier's
configuration is `lc` (`WithLoginClient`, `none` without it) and `idTokens` (`WithIDTokens`). `login` is the key in
H1's order; `princ` sets `CheckScopes` to its negation. The controls swap the key only (`princBy`).

Laws.
* `login_key`: the key's cases, one Go test each. Who is NOT a login: no login client; a claim that is not a string;
  an `azp` or a `client_id` naming another client (two that disagree included); with neither claim, anything but a
  recognised ID token under `WithIDTokens` whose `aud` is exactly the login client. Who IS: `azp` = the login client
  with `client_id` absent or the same; `client_id` = the login client with no `azp`; that ID token. The kind claim and
  the scope names are never read; an exempt token names the login client in `azp` or `client_id`, or is that ID token.
* `third_party_bounded`: a token that is not a login is allowed an op iff the table allows it and the token holds
  every name it needs: `T ⊓ ↑S` (an instance of `ScopeCheck.issued_token_always_checked`), under any trigger set.
* `third_party_monotone`: for a token that is not a login, more scope names never allow less (RT99 H-c1 closed): the
  key reads no scope name, so the token stays not a login, and its allowed set grows.
* `login_client_is_login`: a login token whose names are all protocol scopes gets the table's answer
  (`tableAlone`, the person's own login); one holding a name z0 derives is checked exactly like a third party (M3).
* `stronger_trigger_narrows`: a trigger that fires on more principals allows a subset of the ops, for every principal;
  so the verifier of option 2 allows a token at most what the verifier before it did (the migration narrows only).
Witness: `h_c1_closed`. Controls (each a wrong key allows a delete z0 refuses): `fewer_scopes_wider` (the verifier
before RT100), `aud_key_breaks` (H1: `aud` membership, Keycloak's audience resolve), `scopeless_key_breaks` (the
ID-token step keyed on "no scope": an Entra v1 daemon's token), `kind_key_breaks` (RT99 M-c3),
`unknown_client_exempt_breaks` (an absent, malformed or disagreeing client claim exempts).
`ScopeCheck.flag_only_breaks` is the control on core's OR.

What the Go must make true (the test list of W6-IL, `contrib/identity/oidc`):
- [ ] `principal` sets `CheckScopes = !login(...)` on every token, BEFORE the `WithClaims` mapper runs; core's
  `authConfig.checks` keeps `CheckScopes || any catalogue name` (no change).
- [ ] `login` reads `azp`, then `client_id`, then (only under `WithIDTokens`, only for a token recognised as an ID
  token) an `aud` of exactly one value; never `aud` membership, the kind claim or the scope names. A claim present
  with JSON `null` is "not a string" (`Cl.other`): checked.
- [ ] `idToken` is decided once, in claims.go, by the test that already lets an ID token through under `WithIDTokens`:
  `typ` `id_token+jwt`, or no `scope`/`scp` and a `nonce`, `at_hash` or `c_hash` claim. It is false when `typ` is
  `at+jwt` or `application/at+jwt` (RFC 9068 §2.1: an access token never takes the step) and when a vendor client claim
  (`appid`, `cid`) is present. Residual assumption, stated in the Go doc of `WithIDTokens` and `WithLoginClient`: the
  provider signs no access token that passes this test with neither `azp` nor `client_id` and the login client as its
  only `aud`; turn `WithIDTokens` on only for such a provider (Google; z0's identity as IdP).
- [ ] tests of `login` (one row each): azp = login client: exempt; azp = another: checked; no azp, client_id = login
  client: exempt; azp ≠ client_id (either way round): checked; neither claim: checked; azp or client_id not a string
  (a number, an array, `null`): checked; an ID token under `WithIDTokens` with `aud` = [login client]: exempt; with two
  auds holding it: checked; the same token without `WithIDTokens`: refused or checked, never exempt; an access token
  under `WithIDTokens` whose `aud` holds the login client and whose `azp` is a third party: checked (H1); an Entra v1
  daemon token (no `scp`, `roles`, `appid` = a third party, no azp/client_id, `aud` = [login client]), with and
  without `WithIDTokens`: checked; an `at+jwt` with neither claim and `aud` = [login client] under `WithIDTokens`:
  checked; a person kind claim on a third-party token: checked; no `WithLoginClient`: every token checked.
- [ ] a login-client token holding `notes:read` is refused a delete (403 `insufficient_scope`, `notes:delete`) and
  reads (M3); a third-party `openid` token is refused every operation (403 `insufficient_scope`); an agent's token
  holding `notes:create` creates (an AI acts within its names).
- [ ] `New` refuses `WithLoginClient("")` and `WithIDTokens` without `WithLoginClient`.

Not modelled: the signature, issuer, expiry and audience checks before the key (`claims.go`); the `WithClaims` mapper,
which may set any `CheckScopes` (it runs after: a Go-must above); how the IdP issued a token naming the login client.
The law assumes every such token came from the person's own interactive flow, so the login client is hardened at the
IdP (a doc rule of `WithLoginClient` and the README): no `client_credentials` grant (service account), no device
grant, no ROPC, no token exchange into it, no `webOrigins` wildcard, never a CLI or MCP client, one per surface.
Several login clients: deferred, as records judged by rows.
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
structure Tok (N C : Type) where
  scopes : List N
  azp : Cl C
  clientId : Cl C
  aud : List C
  /-- The kind claim (`WithKindClaim`) says a person; the client may set it. -/
  person : Bool
  /-- The verifier recognised it as an ID token (`typ` `id_token+jwt`, or a nonce, `at_hash` or `c_hash` and no
  scope; never an `at+jwt`, never with `appid` or `cid`). -/
  idToken : Bool

variable {N C Op : Type} [DecidableEq N] [DecidableEq C]

/-- **The login key** (H1's order, `claims.go` `login`): the token was issued to the login client `c`. `azp`, else
`client_id`; both present must both name `c`; with neither, only a token recognised as an ID token, under
`WithIDTokens`, whose `aud` is exactly `[c]`. Anything unknown (a claim that is not a string, no login client) is not
a login. -/
def login (lc : Option C) (idTokens : Bool) (t : Tok N C) : Bool :=
  match lc with
  | none => false
  | some c =>
    match t.azp, t.clientId with
    | .str a, .str b => decide (a = c) && decide (b = c)
    | .str a, .absent => decide (a = c)
    | .absent, .str b => decide (b = c)
    | .absent, .absent => idTokens && t.idToken && decide (t.aud = [c])
    | _, _ => false

/-- The Principal a key makes of a token: its names, checked unless the key says login. -/
def princBy (key : Tok N C → Bool) (t : Tok N C) : Principal N := ⟨t.scopes, !key t⟩

/-- The Principal `oidc.New` makes (option 2). -/
def princ (lc : Option C) (idTokens : Bool) (t : Tok N C) : Principal N := princBy (login lc idTokens) t

/-- The verifier before RT100: never `CheckScopes`. -/
def princOld (t : Tok N C) : Principal N := ⟨t.scopes, false⟩

omit [DecidableEq N] in
/-- **login_key** (the Go test list of `login`): who is not a login, who is, what is never read, and the converse. -/
theorem login_key (lc : Option C) (idT : Bool) (t : Tok N C) :
    login (none : Option C) idT t = false ∧
    (t.azp = .other ∨ t.clientId = .other → login lc idT t = false) ∧
    (∀ c a, lc = some c → a ≠ c → t.azp = .str a ∨ t.clientId = .str a → login lc idT t = false) ∧
    (∀ c, lc = some c → t.azp = .absent → t.clientId = .absent →
      (login lc idT t = true ↔ idT = true ∧ t.idToken = true ∧ t.aud = [c])) ∧
    (∀ c, lc = some c →
      (t.azp = .str c ∧ (t.clientId = .absent ∨ t.clientId = .str c) ∨
        t.azp = .absent ∧ t.clientId = .str c) →
      login lc idT t = true) ∧
    (∀ k (S' : List N), login lc idT { t with person := k, scopes := S' } = login lc idT t) ∧
    (∀ c, lc = some c → login lc idT t = true →
      t.azp = .str c ∨ t.clientId = .str c ∨ (idT = true ∧ t.idToken = true ∧ t.aud = [c])) := by
  obtain ⟨S, az, ci, au, pe, it⟩ := t
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (h | h) <;> cases lc <;> simp only at h <;> subst h <;> simp [login]
  · rintro c a rfl hac (h | h) <;> simp only at h <;> subst h <;> simp only [login] <;>
      [cases ci; cases az] <;> simp [hac]
  · rintro c rfl h1 h2
    simp only at h1 h2
    subst h1 h2
    simp [login, and_assoc]
  · rintro c rfl (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩) <;> simp only at h1 h2 <;> subst h1 h2 <;> simp [login]
  · rintro c rfl h
    cases az <;> cases ci <;> simp [login] at h ⊢ <;> tauto

omit [DecidableEq N] in
/-- A token that is not a login is checked. -/
lemma princ_checks {lc : Option C} {idT : Bool} {t : Tok N C} (h : login lc idT t = false) :
    (princ lc idT t).checkScopes = true := by
  simp [princ, princBy, h]

/-- **third_party_bounded.** A token that is not a login is allowed an op iff the table allows it and the token holds
every name the op needs (`T ⊓ ↑S`), under any trigger set `derived`. -/
theorem third_party_bounded (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option C)
    (idT : Bool) (t : Tok N C) (h : login lc idT t = false) (op : Op) :
    answer derived tbl need (some (princ lc idT t)) op = .allow ↔
      tbl op = true ∧ ∀ n ∈ need op, n ∈ t.scopes := by
  by_cases ht : tbl op = true
  · simpa [ht, princ, princBy] using
      issued_token_always_checked derived tbl need (princ lc idT t) op (princ_checks h) ht
  · simp [answer, judgeBy, ht]

/-- **third_party_monotone** (RT99 H-c1 closed). For a token that is not a login, adding scope names never allows
fewer ops. -/
theorem third_party_monotone (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option C)
    (idT : Bool) (t : Tok N C) (S' : List N) (h : login lc idT t = false) (hs : t.scopes ⊆ S') :
    {op | answer derived tbl need (some (princ lc idT t)) op = .allow} ⊆
      {op | answer derived tbl need (some (princ lc idT { t with scopes := S' })) op = .allow} := by
  intro op hop
  simp only [Set.mem_ofPred_eq] at hop ⊢
  rw [third_party_bounded derived tbl need lc idT t h] at hop
  have h' : login lc idT { t with scopes := S' } = false :=
    ((login_key lc idT t).2.2.2.2.2.1 t.person S').trans h
  rw [third_party_bounded derived tbl need lc idT _ h']
  exact ⟨hop.1, fun n hn => hs (hop.2 n hn)⟩

/-- **login_client_is_login.** A token issued to the login client whose names are all protocol scopes is judged by
the table alone, as the person's own login; one holding a name z0 derives is checked exactly (M3: core's OR). -/
theorem login_client_is_login (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (lc : Option C)
    (idT : Bool) (t : Tok N C) (h : login lc idT t = true) (op : Op) :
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
    ∀ (derived : N → Bool) (lc : Option C) (idT : Bool) (t : Tok N C),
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

/-- An access token issued to `c` (by `azp`), with the names `l`. -/
def at_ (c : Cli) (l : List Nm) : Tok Nm Cli := ⟨l, .str c, .absent, [.api], false, false⟩

/-- An ID token the verifier recognised (a nonce or `at_hash`, no scope), with no `azp` and no `client_id`, the `aud`
given. -/
def idt (aud : List Cli) : Tok Nm Cli := ⟨[], .absent, .absent, aud, false, true⟩

/-- z0's decision under option 2, with `web` the login client and `WithIDTokens` as given. -/
def z0ans (idT : Bool) (t : Tok Nm Cli) (op : NOp) : Ans Nm :=
  answer derivedN allowAll needN (some (princ (some Cli.web) idT t)) op

/-- **h_c1_closed** (witness, non-vacuity of every law above), under a table that allows the person every op:
1. a third party's `openid` token is refused every op; the login client's is allowed every op;
2. a third party's `openid notes:read` reads and is refused a delete; so is the login client's (M3);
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
    z0ans false ⟨[.openid], .absent, .str .web, [.api], false, false⟩ .delete = .allow ∧
      z0ans false ⟨[.openid], .absent, .str .notesApp, [.api], false, false⟩ .delete =
        .insufficient [.notesDelete] ∧
      z0ans false ⟨[.openid], .str .web, .str .notesApp, [.api], false, false⟩ .delete =
        .insufficient [.notesDelete] ∧
    z0ans true (idt [.web]) .delete = .allow ∧
      z0ans true (idt [.web, .api]) .delete = .insufficient [.notesDelete] ∧
      z0ans false (idt [.web]) .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princ (none : Option Cli) false (at_ .web [.openid]))) .delete =
      .insufficient [.notesDelete] := by
  refine ⟨fun op => ?_, by decide⟩
  cases op <;> decide

/-- Control (`fewer_scopes_wider`, the verifier before RT100): a third party's `openid` deletes where its
`openid notes:read` is refused a delete, so fewer names gave more; under option 2 neither deletes. -/
theorem fewer_scopes_wider :
    answer derivedN allowAll needN (some (princOld (at_ .notesApp [.openid]))) .delete = .allow ∧
    answer derivedN allowAll needN (some (princOld (at_ .notesApp [.openid, .notesRead]))) .delete =
      .insufficient [.notesDelete] ∧
    z0ans false (at_ .notesApp [.openid]) .delete ≠ .allow := by
  decide

/-- A key on `aud` membership (H1). -/
def audKey (t : Tok Nm Cli) : Bool := decide (Cli.web ∈ t.aud)

/-- Control (`aud_key_breaks`, H1). Keycloak's audience resolve puts the login client `web` into a third party's
`aud`: an `aud`-membership key lets that `openid` token delete; so does "a scope-less token under `WithIDTokens` is a
login" for a third party's scope-less access token, and `aud` membership for an ID token with two auds. z0 refuses
all three. -/
theorem aud_key_breaks :
    let ar : Tok Nm Cli := ⟨[.openid], .str .notesApp, .absent, [.api, .web], false, false⟩
    let ar0 : Tok Nm Cli := ⟨[], .str .notesApp, .absent, [.api, .web], false, false⟩
    answer derivedN allowAll needN (some (princBy audKey ar)) .delete = .allow ∧
      z0ans false ar .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy (fun t : Tok Nm Cli => t.scopes.isEmpty) ar0)) .delete = .allow ∧
      z0ans true ar0 .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy audKey (idt [.web, .api]))) .delete = .allow ∧
      z0ans true (idt [.web, .api]) .delete = .insufficient [.notesDelete] := by
  decide

/-- The ID-token step of commit d4159fc109: keyed on "no scope" instead of "recognised as an ID token". -/
def scopelessKey (t : Tok Nm Cli) : Bool :=
  match t.azp, t.clientId with
  | .absent, .absent => t.scopes.isEmpty && decide (t.aud = [Cli.web])
  | _, _ => login (some Cli.web) true t

/-- Control (`scopeless_key_breaks`, review M-1). An Entra v1 daemon's client_credentials token for an app whose login
client is also its API registration: no `scp` (only `roles`), `appid` = the daemon (so not recognised as an ID token),
no `azp`, no `client_id`, `aud` = the login client. A step keyed on "no scope" exempts it under `WithIDTokens` and it
deletes; z0 checks it, with or without `WithIDTokens`, and still exempts the recognised ID token of the same shape. -/
theorem scopeless_key_breaks :
    let dm : Tok Nm Cli := ⟨[], .absent, .absent, [.web], false, false⟩
    answer derivedN allowAll needN (some (princBy scopelessKey dm)) .delete = .allow ∧
      z0ans true dm .delete = .insufficient [.notesDelete] ∧
      z0ans false dm .delete = .insufficient [.notesDelete] ∧
      z0ans true (idt [.web]) .delete = .allow := by
  decide

/-- Control (`kind_key_breaks`, RT99 M-c3): a key that also exempts a person kind claim lets a third party that sets
it delete; z0 refuses. -/
theorem kind_key_breaks :
    let tk : Tok Nm Cli := ⟨[.openid], .str .notesApp, .absent, [.api], true, false⟩
    answer derivedN allowAll needN
        (some (princBy (fun t => login (some Cli.web) false t || t.person) tk)) .delete = .allow ∧
      z0ans false tk .delete = .insufficient [.notesDelete] := by
  decide

/-- A key that exempts unless `azp` names another client (M1's negative compare). -/
def negKey (t : Tok Nm Cli) : Bool :=
  match t.azp with
  | .str a => decide (a = .web)
  | _ => true

/-- Control (`unknown_client_exempt_breaks`): a key on which an unknown client exempts lets a delete through for a
token with no client claim, with an `azp` that is not a string, and (reading `azp` alone) with `azp` = `web` but
`client_id` = `notesApp`; z0 refuses each. -/
theorem unknown_client_exempt_breaks :
    let tn : Tok Nm Cli := ⟨[.openid], .absent, .absent, [.api], false, false⟩
    let tx : Tok Nm Cli := ⟨[.openid], .other, .str .web, [.api], false, false⟩
    let td : Tok Nm Cli := ⟨[.openid], .str .web, .str .notesApp, [.api], false, false⟩
    answer derivedN allowAll needN (some (princBy negKey tn)) .delete = .allow ∧
      z0ans false tn .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy negKey tx)) .delete = .allow ∧
      z0ans false tx .delete = .insufficient [.notesDelete] ∧
    answer derivedN allowAll needN (some (princBy negKey td)) .delete = .allow ∧
      z0ans false td .delete = .insufficient [.notesDelete] := by
  decide

end Z0laws.OidcScope

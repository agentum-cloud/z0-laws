import Mathlib.Tactic
import Z0laws.Pipeline
import Z0laws.Public

/-!
# Pages: the session cookie of a browser, read only under the UI's prefix (lane B story C5; RT69 seat auth R1 to R8)

Source: hub `tools/briefs/plan-ui.md` §C5; `docs/round-table-69/review-pack/69-auth.md` §2 (R1 to R8), §6 (K1 to K11);
`69-contradictions.md` A1 to A4, B2, B6; owner question 2 approved ("core reads the session cookie, only under the UI's
path, Lean first"); the review `tools/briefs/VERDICT-ui-c5-L.md` (F1 to F11) and the lead's rulings on it.

`z0.WithPages(prefix, func(api http.Handler) http.Handler, Session{Cookie, Verify, Login})` adds ONE way of carrying an
identity to the pipeline of `Pipeline` (`WithAuth`): under the prefix, a request with no `Authorization` header is read
by one cookie, which goes through the same admission as a bearer token. For one request (`handleS`):

1. a public path (the fixed list, `WithPublic` paths, identity's login, MFA, enrol and logout pages): the anonymous
   actor, as in `Pipeline`; the request is passed on with its cookies (identity's logout needs its own);
2. a path OUTSIDE the prefix (R6): `Pipeline`'s bearer pipeline, or with `WithAnonymous` (`sc.anon`) a request with no
   `Authorization` header and not to `/mcp` is the visitor; no cookie, no `Sec-Fetch-*` header and no session verifier
   is read; the handler sees neither `Authorization` nor the session cookie (`__Host-` makes it `Path=/`: a browser
   sends it everywhere, so it is stripped everywhere but on the public paths);
3. a path UNDER the prefix (`under`: the prefix itself, or the prefix then `/`, on the raw path as in `Pipeline`):
   * with ANY `Authorization` header (R1, K10), whatever its scheme or value: exactly the bearer pipeline; `Basic x` or
     an empty value is the API's 401 and the cookie is never read, never a fallback (ruling 4);
   * without one: the cookie named `Session.Cookie` is the credential when there is exactly one with a token's shape,
     AND the request is same-origin (R3): `Sec-Fetch-Site` is `same-origin` or `none`, or it is a TOP-LEVEL document
     navigation: GET or HEAD with `Sec-Fetch-Mode: navigate` and exactly one `Sec-Fetch-Dest: document` (an `iframe`,
     `frame`, `embed` or `object` navigation, two `Dest` lines or none is not: clickjacking); `Z0_TRUSTED_ORIGINS`
     (`sc.trusted`) is never read here. Otherwise no credential;
   * the cookie's value goes to `Session.Verify` and through `admission` with the audience of the path, as a token (R2);
     the principal is placed in the context by the same `into`: the kind narrowed under person, as for a bearer;
     `ErrInvalidToken` and a wrong audience mean "not signed in"; a failure 503, a panic or an empty actor 500;
   * no credential (R4): a navigating GET or HEAD answers 303 to `Login?return=<path>`; anything else 401. There is no
     visitor under the prefix, `WithAnonymous` or not (ruling 1);
   * the page is reached as the credential's principal, marked READ-ONLY when the method is GET or HEAD; the request it
     sees carries neither `Authorization` nor the session cookie;
4. every answer under the prefix is `Cache-Control: no-store` with `Vary: Cookie, Authorization` (R5), and carries
   `Content-Security-Policy: frame-ancestors 'none'` (or `'self'` when the app asks): the Dest check stops only the
   FIRST framed request, a page framed later (a same-origin navigation inside the attacker's frame carries the cookie)
   is refused by the browser (`framed_page_refused`).

The page's `api` (D6, `pageCall`) serves a fresh in-process request with the page's context as it is: the principal,
its actor and its narrowed kind; never `Internal`, never a `Handler` name, never a lower kind (as `WithHandler`'s api
does). It refuses `/mcp` (MCP narrows to agent; a page is no MCP client) and refuses every write for a read-only page:
GET never writes under the prefix, so a cross-site navigation (which R3 lets through, as `SameSite=Lax` does) cannot
write; a write needs a same-origin request.

Identity (B6, F2): one store of tokens (`Store`), each row with its principal and claim. `id.Verify` (`idVerify`)
refuses a row of token kind `browser`; `id.Session()` (`idSession`) accepts ONLY a row of token kind `browser` (a client
token, a key, a run token or a login token placed in the cookie is `ErrInvalidToken`: no credential). Its account
routes (`/sessions`, `/keys`, `/password`, `/mfa`) take a login's token, and now the browser session as one: a context
of token kind `browser` reaches them only through a page's api, under the prefix, by the session cookie.

Declaration (R7, `confOk`): the prefix starts with `/`, is not `/`, does not end with `/`; neither it nor any reserved
path (resource roots, z0's names, `/mcp`, the public paths) is under the other; the cookie is `__Host-`; `Login` is a
public path. The laws use only the reserved clause and `Login`; the shape clauses and `__Host-` are Go-only checks
(witnessed by the examples).

Laws: `cookie_only_under_prefix` (R6), `outside_is_bearer` (outside the prefix the outcome and the request the handler
sees are `Pipeline.handle`'s, the session cookie dropped), `session_cookie_stripped`, `api_mcp_bearer_only`,
`api_never_by_cookie`, `authorization_no_cookie_fallback` (ruling 4), `no_visitor_under_prefix` (ruling 1),
`cookie_same_origin` (R3), `cookie_same_admit` (R2), `refused_cookie_no_credential`, `cookie_takes_only_sessions`
(F2), `no_credential_login` (R4), `login_return_under_prefix`, `login_is_public`, `cookie_not_forwarded`,
`prefix_no_store` (R5, over `Public`'s cache model), `reached_never_internal`, `page_api_keeps_principal` (D6),
`cross_site_needs_document` (R3 narrowed to top-level documents), `framed_page_refused`, `page_api_no_mcp`,
`get_never_writes`, `write_needs_same_origin` (F4), `browser_only_by_cookie`,
`identity_browser_only_by_cookie`, `account_takes_browser_session`, `account_ok_origin` (F8).
Controls, each a weakened design that lets through what the real one stops: `cookie_everywhere_reaches_api`,
`basic_falls_back_to_cookie`, `visitor_first_under_prefix`, `no_fetch_check_lets_cross_site`, `trusted_origins_widen`,
`no_narrow_cookie_differs`, `no_audience_cookie_differs`, `stamping_session_lets_client_in`, `old_cache_leaks`,
`no_store_only_leaks`, `handler_api_lowers`, `cross_site_get_writes`, `bearer_browser_reaches_account`,
`account_accepting_client`, `prefix_on_mcp_reads_cookie`, `iframe_gets_session_without_dest`,
`no_frame_ancestors_renders_framed`.

Honest limits. (A4, K6) An AI that drives a person's browser (computer use) sends the person's cookie from the
person's browser: z0 sees a person, and nothing here can tell them apart; the guard is a table row (`activate` asks
`amr` with `mfa` and a login age near 0: `StepUp`), and the public docs say it is a limit. (F11f) A browser that sends
no Fetch Metadata gets 401 on every non-navigating request under the prefix. (F2) Fetch Metadata stops browsers, not
scripts: a script sends `Sec-Fetch-Site: same-origin` itself; what stops a script is that the cookie takes only a
browser session row.

Not modelled: the store's rows themselves (revocation, expiry); several cookies in one `Cookie` header (one cookie per
`Cookie` entry here); a repeated `Sec-Fetch-*` header (the model reads none; the Go must require exactly one); the
browser's own rules (`__Host-`, `SameSite=Lax`); `CrossOriginProtection` (an extra layer before this one); the page
handler's own routes; the Go admission's Via-separator and invalid-UTF-8 500s (as in `Pipeline`); SSE streams (cut at the 30 s
deadline, re-authenticated); the `return` parameter's encoding; a write by a page's own code outside its api (an
architecture test).

What the Go must test (C5 Go 1, core, `auth.go`/`options.go`):
* R6: `GET /orders`, `POST /batch`, `POST /mcp` with only a valid session cookie and `Sec-Fetch-Site: same-origin`:
  401 with no `error`, the session verifier never called (a counting verifier); `/orders` with a Bearer and a cookie:
  the Bearer's principal; outside the prefix and off the public paths the handler sees no session cookie; identity's
  public logout still receives it;
* R6, raw path: `/app/../orders`, `/app/%2e%2e/orders`, `/app//orders` with the cookie: served by the pages handler or
  refused, never by the API's handler (`next`); a path `/apple` is not under `/app`;
* ruling 4: under the prefix, `Authorization: Basic x`, an empty `Authorization:` and `Bearer` with a bad token, each
  with a valid same-origin cookie: 401 (or 400), the session verifier never called; the `absent` of `readHeader` is not
  "no header" under the prefix;
* ruling 1: with `WithAnonymous`, under the prefix: no credential gives 303 or 401; a cross-site POST with the cookie
  401; never the anonymous actor (the prefix branch comes BEFORE the visitor branch of `authenticate`);
* R3: with a valid cookie, `Sec-Fetch-Site` `cross-site` or `same-site` and POST: 401 (no 303), the verifier not
  called; the same with GET or HEAD, `Sec-Fetch-Mode: navigate` and one `Sec-Fetch-Dest: document`: the page; with
  `Sec-Fetch-Dest` `iframe`, `frame`, `embed`, `object`, absent, or two `Dest` lines: 401 (no 303), the verifier not
  called; without credential a navigating GET with `Dest: iframe` is 401, not 303; `same-origin` POST and `none` POST: the
  page; no `Sec-Fetch-Site` and no `Sec-Fetch-Mode` (curl): 401; `Origin` in `Z0_TRUSTED_ORIGINS` with `cross-site`
  POST: 401; two `Sec-Fetch-Site` lines: no credential; a method-override middleware in the chain does not turn a
  navigating GET into a write (R8: the read-only mark is taken from the method `authenticate` saw);
* R2: a cookie whose verifier answers `ErrInvalidToken` or a wrong audience: 303 on a navigating GET, 401 otherwise;
  a failure 503 (`Retry-After`), a panic 500, an empty actor 500; a principal of kind `"robot"` placed as unknown, as
  for a bearer; `PrincipalFrom` equal to the one a bearer with the same verifier answer gets;
* R4: navigating GET without credential: 303 `Location: <Login>?return=<path>` (the path under the prefix, query
  escaped), HEAD alike; a Datastar fetch (no `navigate`): 401 problem; `Login` itself reachable without credential;
* two cookies of the session's name, or a value with a space: no credential; a value in double quotes (net/http strips
  them): the same answer as unquoted;
* the page sees no `Authorization` and no session cookie; other cookies and headers kept;
* R5: every answer under the prefix, 200, 303, 401, 500, a handler that set `public, max-age=60` or `Vary: Accept`,
  carries `Cache-Control: no-store` (with `Set`) and `Vary` naming `Cookie` and `Authorization` (with `Add`, after the
  app's middleware);
* framing: every answer under the prefix (200, 303, 401, 500, a handler that set its own CSP) carries
  `Content-Security-Policy` with `frame-ancestors 'none'` (or `'self'` when the app asks; never wider), and
  `X-Frame-Options: DENY` (or `SAMEORIGIN`) for older browsers; a same-origin `Dest: iframe` request reaches the page
  but the header is there;
* R7: exit 2 for a prefix `/`, `/app/`, `app`, equal to or under or over a resource, `/mcp`, `/batch`, `/openapi.json`,
  `/_explorer`, `/healthz`, `/.well-known`, a `WithPublic` path; `WithCrossOrigin` under the prefix; a cookie name
  without `__Host-`; a `Login` that is not a `WithPublic` path;
* R8: the pages run inside the `WithMiddleware` chain;
* D6: from a page, the in-process call carries the page's principal: `PrincipalFrom` equal, kind equal, `Internal`
  false, no `Handler`; a call to `/mcp` refused; from a page reached by GET or HEAD, a POST, PATCH, DELETE or a move
  through the api refused (403 or 405), reads allowed; from a same-origin POST, the write allowed; an architecture
  test: `contrib/ui` never names `handlerAPI` or `WithActor`, and a GET handler of `contrib/ui` calls no write.
What the Go must test (C5 Go 2, identity):
* `id.Session()` accepts only a browser session row and gives token kind `browser`, kind person, the audience
  `<resource>`, `auth_time` and `amr` of the row; a login token, an OAuth client token, an API key, a run token placed
  in the cookie: `ErrInvalidToken` (no credential); `id.Verify` never returns token kind `browser` (a bearer whose row
  is a browser row is refused);
* the account routes take a page's in-process call with a browser session as a login's token; an OAuth client's
  token, a key or a run token on them is refused as before;
* `/login?return=` takes only a path under the prefix (`//evil.example`, `https://evil.example`, `/\evil`, `/orders`
  refused to the prefix's root); logout by a same-origin POST revokes the row and clears the cookie; `/account` under
  the prefix, its own cookie check removed (`docs/deferred.md` "Identity's /account reads its own cookie outside
  WithAuth").
-/

namespace Z0laws.Pages

open Z0laws.Pipeline

/-! ## Kinds, claims, contexts -/

/-- A kind as `model.Kind`: `other` is a word that is not a kind (`ParseKind` of anything else). -/
inductive Kind where
  | unknown | service | agent | person | other
deriving DecidableEq

def Kind.rank : Kind → Nat
  | .unknown | .other => 0
  | .service => 1
  | .agent => 2
  | .person => 3

/-- `model.NarrowKind k ceiling`: a word that is not a kind, on either side, gives unknown; else the lower. -/
def narrow (k c : Kind) : Kind :=
  if k = .other ∨ c = .other then .unknown else if c.rank < k.rank then c else k

/-- The `token_kind` claim: `browser` is identity's session row, `login` a login's token. -/
inductive TK where
  | login | browser | client | key | run | other
deriving DecidableEq

/-- What a verifier says beside `Pipeline`'s principal: the kind and the token kind. -/
structure Claim where
  kind : Kind
  tk : TK
deriving DecidableEq

/-- A verifier: `Pipeline`'s answer and the claim of the principal it accepts. -/
abbrev V := Token → Answer × Claim

/-- The context a handler runs with: actor, principal, its claim (kind narrowed), and `WithHandler`'s marks. -/
structure Ctx where
  actor : Actor
  principal : Option Principal
  claim : Option Claim
  internal : Bool
  handler : Option String
deriving DecidableEq

def anonCtx : Ctx := ⟨anonymous, none, none, false, none⟩

/-- `authConfig.into`, with the MCP narrowing of `authenticate`: kind under person, under agent on `/mcp`. -/
def into (mcp : Bool) (p : Principal) (cl : Claim) : Ctx :=
  ⟨p.actor, some p, some { cl with kind := if mcp then narrow (narrow cl.kind .person) .agent else narrow cl.kind .person },
    false, none⟩

/-! ## Identity's store and its two verifiers (F2) -/

/-- Identity's tokens: a row's principal and claim. -/
abbrev Store := Token → Option (Principal × Claim)

def noClaim : Claim := ⟨.unknown, .other⟩

/-- `id.Verify`: a row that is not a browser session. -/
def idVerify (st : Store) : V := fun t =>
  match st t with
  | some (p, cl) => if cl.tk = .browser then (.refuse, cl) else (.accept p, cl)
  | none => (.refuse, noClaim)

/-- `id.Session()`: ONLY a browser session row. -/
def idSession (st : Store) : V := fun k =>
  match st k with
  | some (p, cl) => if cl.tk = .browser then (.accept p, cl) else (.refuse, cl)
  | none => (.refuse, noClaim)

theorem idVerify_not_browser (st : Store) (t : Token) (p : Principal) (h : (idVerify st t).1 = .accept p) :
    (idVerify st t).2.tk ≠ .browser := by
  unfold idVerify at h ⊢
  cases hst : st t with
  | none => simp [hst] at h
  | some pc => obtain ⟨p', cl⟩ := pc; by_cases hb : cl.tk = .browser <;> simp_all

theorem idSession_browser (st : Store) (k : Token) (p : Principal) (h : (idSession st k).1 = .accept p) :
    (idSession st k).2.tk = .browser ∧ ∃ cl, st k = some (p, cl) ∧ cl.tk = .browser := by
  unfold idSession at h ⊢
  cases hst : st k with
  | none => simp [hst] at h
  | some pc => obtain ⟨p', cl⟩ := pc; by_cases hb : cl.tk = .browser <;> simp_all

/-! ## Requests and the configuration -/

structure Req where
  method : String
  path : Path
  headers : List (String × String)
deriving DecidableEq

def Req.p (r : Req) : Request := ⟨r.path, r.headers⟩

structure SConf where
  c : Conf
  pre : Path
  cookie : String
  login : Path
  reserved : List Path
  trusted : List String
  anon : Bool

/-- `p` is under the prefix `pre`: equal, or `pre` then `/` begins it (raw path, no cleaning). -/
def under (pre p : Path) : Bool := p == pre || (pre.toList ++ ['/']).isPrefixOf p.toList

/-- The one value of a header, `none` when absent or repeated. -/
def hdr (n : String) (r : Req) : Option String :=
  match (r.headers.filter (·.1 = n)).map (·.2) with
  | [v] => some v
  | _ => none

/-- Is a `Cookie` entry one of the session's name. -/
def isSess (sc : SConf) (h : String × String) : Bool :=
  h.1 = "Cookie" && (sc.cookie.toList ++ ['=']).isPrefixOf h.2.toList

/-- The values of the session's cookies. -/
def cookieVals (sc : SConf) (r : Req) : List Token :=
  (r.headers.filter (isSess sc)).map fun h => h.2.toList.drop (sc.cookie.length + 1)

/-- The session cookie: exactly one, with a token's shape. -/
def sessionCookie (sc : SConf) (r : Req) : Option Token :=
  match cookieVals sc r with
  | [k] => if tokenOk k then some k else none
  | _ => none

/-- A safe method: the page it reaches is read-only. -/
def roOf (r : Req) : Bool := r.method == "GET" || r.method == "HEAD"

/-- A top-level document navigation by GET or HEAD: `Sec-Fetch-Mode: navigate` AND exactly one
`Sec-Fetch-Dest: document`; a nested navigation (`iframe`, `frame`, `embed`, `object`), two `Dest` lines or none is not
one (clickjacking: a cross-site frame never carries the session). -/
def navigating (r : Req) : Bool :=
  roOf r && hdr "Sec-Fetch-Mode" r == some "navigate" && hdr "Sec-Fetch-Dest" r == some "document"

/-- R3: same-origin or user-initiated, or a navigating GET or HEAD. `trusted` is not an argument. -/
def fetchOk (r : Req) : Bool :=
  hdr "Sec-Fetch-Site" r == some "same-origin" || hdr "Sec-Fetch-Site" r == some "none" || navigating r

/-- The request with every session cookie removed. -/
def dropSess (sc : SConf) (r : Req) : Req := { r with headers := r.headers.filter fun h => !isSess sc h }

/-- `Pipeline`'s request with every session cookie removed. -/
def dropSessP (sc : SConf) (q : Request) : Request := { q with headers := q.headers.filter fun h => !isSess sc h }

/-- What a handler off the public paths sees: no `Authorization`, no session cookie. -/
def stripS (sc : SConf) (r : Req) : Req :=
  { r with headers := (r.headers.filter fun h => h.1 ≠ "Authorization").filter fun h => !isSess sc h }

/-- What a public path sees: no `Authorization` (`Pipeline.strip`). -/
def stripA (r : Req) : Req := { r with headers := r.headers.filter fun h => h.1 ≠ "Authorization" }

/-! ## The pipeline -/

/-- A page, read-only or not, or the API's handler (`next`). -/
inductive Target where
  | page (ro : Bool)
  | api
deriving DecidableEq

/-- The judged outcome: reached with a context and a target, 303 to the login page with `return`, or a stop. -/
inductive J where
  | reached (ctx : Ctx) (t : Target)
  | login (ret : Path)
  | stopped (status : Nat) (err : Option Err)
deriving DecidableEq

structure Out where
  j : J
  seen : Req
deriving DecidableEq

/-- A bearer token through `admission` and `into`. -/
def viaBearer (c : Conf) (v : V) (path : Path) (t : Token) (tgt : Target) : J :=
  match admission (audienceFor c path) (v t).1 with
  | .ok p => .reached (into (path = "/mcp") p (v t).2) tgt
  | .stop s e => .stopped s e

/-- The bearer part: absent 401, malformed 400, a token through `viaBearer`. -/
def bearerJ (c : Conf) (v : V) (r : Req) (tgt : Target) : J :=
  match parseHeader (authValues r.p) with
  | .absent => .stopped 401 none
  | .malformed => .stopped 400 (some .invalidRequest)
  | .token t => viaBearer c v r.path t tgt

/-- R4: no credential under the prefix. -/
def noCred (r : Req) : J := if navigating r then .login r.path else .stopped 401 none

/-- R2: the cookie through the same `admission` and `into`; a 401 is "not signed in". -/
def viaCookie (c : Conf) (sv : V) (r : Req) (k : Token) : J :=
  match admission (audienceFor c r.path) (sv k).1 with
  | .ok p => .reached (into (r.path = "/mcp") p (sv k).2) (.page (roOf r))
  | .stop 401 _ => noCred r
  | .stop s e => .stopped s e

/-- Under the prefix, without `Authorization`, with the fetch check `fo`. -/
def cookieJ (fo : Req → Bool) (sc : SConf) (sv : V) (r : Req) : J :=
  match sessionCookie sc r with
  | some k => if fo r then viaCookie sc.c sv r k else noCred r
  | none => noCred r

/-- The pages' part, under the prefix: any `Authorization` header is the bearer pipeline (R1, ruling 4). -/
def pageJ (fo : Req → Bool) (sc : SConf) (v sv : V) (r : Req) : J :=
  if authValues r.p ≠ [] then bearerJ sc.c v r (.page (roOf r)) else cookieJ fo sc sv r

/-- Outside the prefix: the visitor of `WithAnonymous`, or the bearer pipeline. -/
def apiJ (sc : SConf) (v : V) (r : Req) : J :=
  if authValues r.p = [] ∧ sc.anon = true ∧ r.path ≠ "/mcp" then .reached anonCtx .api else bearerJ sc.c v r .api

/-- z0's pipeline with `WithPages`, with the fetch check `fo` (the controls weaken it). -/
def handleSWith (fo : Req → Bool) (sc : SConf) (v sv : V) (r : Req) : Out :=
  if r.path ∈ sc.c.publicPaths then ⟨.reached anonCtx .api, stripA r⟩
  else if under sc.pre r.path then ⟨pageJ fo sc v sv r, stripS sc r⟩
  else ⟨apiJ sc v r, stripS sc r⟩

/-- z0's pipeline with `WithPages`. -/
def handleS (sc : SConf) (v sv : V) (r : Req) : Out := handleSWith fetchOk sc v sv r

/-- R7. -/
def confOk (sc : SConf) : Bool :=
  sc.pre.toList.head? == some '/' && sc.pre != "/" && sc.pre.toList.getLast? != some '/' &&
  (sc.reserved ++ sc.c.publicPaths ++ ["/mcp"]).all (fun q => !under sc.pre q && !under q sc.pre) &&
  "__Host-".toList.isPrefixOf sc.cookie.toList && decide (sc.login ∈ sc.c.publicPaths)

/-- The page's api (D6): a fresh in-process request with the page's context as it is; `/mcp` refused; a write refused
for a read-only page. `none` is a refusal. -/
def pageCall (ctx : Ctx) (ro : Bool) (q : Path) (write : Bool) : Option Ctx :=
  if q = "/mcp" ∨ (write = true ∧ ro = true) then none else some ctx

/-! ## Helpers -/

theorem under_iff (pre p : Path) :
    under pre p = true ↔ p = pre ∨ pre.toList ++ ['/'] <+: p.toList := by
  simp [under, List.isPrefixOf_iff_prefix]

/-- Two prefixes of one path: one is under the other. -/
theorem under_total {a b x : Path} (ha : under a x = true) (hb : under b x = true) :
    under a b = true ∨ under b a = true := by
  rw [under_iff] at ha hb
  simp only [under_iff]
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact .inl (.inl rfl)
  · exact .inr (.inr hb)
  · exact .inl (.inr ha)
  · rcases List.prefix_or_prefix_of_prefix ha hb with h | h
    · rcases List.prefix_concat_iff.mp h with h | h
      · exact .inl (.inl (String.toList_inj.mp (List.append_cancel_right h)).symm)
      · exact .inl (.inr h)
    · rcases List.prefix_concat_iff.mp h with h | h
      · exact .inr (.inl (String.toList_inj.mp (List.append_cancel_right h)).symm)
      · exact .inr (.inr h)

theorem confOk_far {sc : SConf} (h : confOk sc = true) {q : Path}
    (hq : q ∈ sc.reserved ∨ q ∈ sc.c.publicPaths ∨ q = "/mcp") :
    under sc.pre q = false ∧ under q sc.pre = false := by
  simp only [confOk, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_singleton] at h
  have := h.1.1.2 q (by tauto)
  simpa using this

theorem confOk_not_mcp {sc : SConf} (hc : confOk sc = true) {p : Path} (hu : under sc.pre p = true) :
    p ≠ "/mcp" := by
  intro h; have := (confOk_far hc (.inr (.inr rfl))).1; rw [← h] at this; simp_all

theorem admission_ok {aud : List Char} {a : Answer} {p : Principal} (h : admission aud a = .ok p) : a = .accept p := by
  cases a with
  | accept q =>
    simp only [admission] at h
    split at h
    · simp at h
    · split at h
      · simp only [Admit.ok.injEq] at h; rw [h]
      · simp at h
  | refuse | fail | panic => simp [admission] at h

theorem noCred_not_reached (r : Req) (ctx : Ctx) (t : Target) : noCred r ≠ .reached ctx t := by
  unfold noCred; split <;> simp

theorem noCred_login {r : Req} {ret : Path} (h : noCred r = .login ret) : ret = r.path := by
  unfold noCred at h; split at h <;> simp_all

theorem viaBearer_reached {c : Conf} {v : V} {path : Path} {t : Token} {tg tg' : Target} {ctx : Ctx}
    (h : viaBearer c v path t tg = .reached ctx tg') :
    ∃ p, admission (audienceFor c path) (v t).1 = .ok p ∧ ctx = into (path = "/mcp") p (v t).2 ∧ tg' = tg := by
  unfold viaBearer at h
  split at h
  · rename_i p hp; simp only [J.reached.injEq] at h; exact ⟨p, hp, h.1.symm, h.2.symm⟩
  · simp at h

theorem viaBearer_ne_login (c : Conf) (v : V) (path : Path) (t : Token) (tg : Target) (ret : Path) :
    viaBearer c v path t tg ≠ .login ret := by
  unfold viaBearer; split <;> simp

theorem bearerJ_reached {c : Conf} {v : V} {r : Req} {tg tg' : Target} {ctx : Ctx}
    (h : bearerJ c v r tg = .reached ctx tg') :
    ∃ t p, parseHeader (authValues r.p) = .token t ∧ admission (audienceFor c r.path) (v t).1 = .ok p ∧
      ctx = into (r.path = "/mcp") p (v t).2 ∧ tg' = tg := by
  unfold bearerJ at h
  split at h
  · simp at h
  · simp at h
  · rename_i t ht
    obtain ⟨p, h1, h2, h3⟩ := viaBearer_reached h
    exact ⟨t, p, ht, h1, h2, h3⟩

theorem bearerJ_ne_login (c : Conf) (v : V) (r : Req) (tg : Target) (ret : Path) : bearerJ c v r tg ≠ .login ret := by
  unfold bearerJ; split <;> simp [viaBearer_ne_login]

theorem viaCookie_reached {c : Conf} {sv : V} {r : Req} {k : Token} {tg : Target} {ctx : Ctx}
    (h : viaCookie c sv r k = .reached ctx tg) :
    ∃ p, admission (audienceFor c r.path) (sv k).1 = .ok p ∧ ctx = into (r.path = "/mcp") p (sv k).2 ∧
      tg = .page (roOf r) := by
  unfold viaCookie at h
  split at h
  · rename_i p hp; simp only [J.reached.injEq] at h; exact ⟨p, hp, h.1.symm, h.2.symm⟩
  · exact absurd h (noCred_not_reached _ _ _)
  · simp at h

theorem viaCookie_login {c : Conf} {sv : V} {r : Req} {k : Token} {ret : Path}
    (h : viaCookie c sv r k = .login ret) : ret = r.path := by
  unfold viaCookie at h
  split at h
  · simp at h
  · exact noCred_login h
  · simp at h

theorem cookieJ_reached {fo : Req → Bool} {sc : SConf} {sv : V} {r : Req} {tg : Target} {ctx : Ctx}
    (h : cookieJ fo sc sv r = .reached ctx tg) :
    ∃ k p, sessionCookie sc r = some k ∧ fo r = true ∧ admission (audienceFor sc.c r.path) (sv k).1 = .ok p ∧
      ctx = into (r.path = "/mcp") p (sv k).2 ∧ tg = .page (roOf r) := by
  unfold cookieJ at h
  split at h
  · rename_i k hk
    split at h
    · rename_i hf
      obtain ⟨p, h1, h2, h3⟩ := viaCookie_reached h
      exact ⟨k, p, hk, hf, h1, h2, h3⟩
    · exact absurd h (noCred_not_reached _ _ _)
  · exact absurd h (noCred_not_reached _ _ _)

theorem cookieJ_login {fo : Req → Bool} {sc : SConf} {sv : V} {r : Req} {ret : Path}
    (h : cookieJ fo sc sv r = .login ret) : ret = r.path := by
  unfold cookieJ at h
  split at h
  · split at h
    · exact viaCookie_login h
    · exact noCred_login h
  · exact noCred_login h

/-- Every way `handleS` reaches a handler: public; the visitor (outside the prefix only); a bearer token (page or
API); the session cookie (page only). -/
theorem handleS_reached {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx} {tg : Target}
    (h : (handleS sc v sv r).j = .reached ctx tg) :
    (r.path ∈ sc.c.publicPaths ∧ ctx = anonCtx ∧ tg = .api) ∨
    (r.path ∉ sc.c.publicPaths ∧ under sc.pre r.path = false ∧ authValues r.p = [] ∧ sc.anon = true ∧
      r.path ≠ "/mcp" ∧ ctx = anonCtx ∧ tg = .api) ∨
    (r.path ∉ sc.c.publicPaths ∧ (∃ t p, parseHeader (authValues r.p) = .token t ∧
      admission (audienceFor sc.c r.path) (v t).1 = .ok p ∧ ctx = into (r.path = "/mcp") p (v t).2) ∧
      tg = (if under sc.pre r.path then .page (roOf r) else .api)) ∨
    (r.path ∉ sc.c.publicPaths ∧ under sc.pre r.path = true ∧ authValues r.p = [] ∧
      ∃ k p, sessionCookie sc r = some k ∧ fetchOk r = true ∧ admission (audienceFor sc.c r.path) (sv k).1 = .ok p ∧
      ctx = into (r.path = "/mcp") p (sv k).2 ∧ tg = .page (roOf r)) := by
  unfold handleS handleSWith at h
  split at h
  · simp only [J.reached.injEq] at h; exact .inl ⟨‹_›, h.1.symm, h.2.symm⟩
  · rename_i hp
    split at h
    · rename_i hu
      simp only [pageJ] at h
      split at h
      · obtain ⟨t, p, h1, h2, h3, h4⟩ := bearerJ_reached h
        exact .inr (.inr (.inl ⟨hp, ⟨t, p, h1, h2, h3⟩, by simp [hu, h4]⟩))
      · rename_i ha
        exact .inr (.inr (.inr ⟨hp, hu, by simpa using ha, cookieJ_reached h⟩))
    · rename_i hu
      simp only [apiJ] at h
      split at h
      · rename_i hv
        simp only [J.reached.injEq] at h
        exact .inr (.inl ⟨hp, by simpa using hu, hv.1, hv.2.1, hv.2.2, h.1.symm, h.2.symm⟩)
      · obtain ⟨t, p, h1, h2, h3, h4⟩ := bearerJ_reached h
        exact .inr (.inr (.inl ⟨hp, ⟨t, p, h1, h2, h3⟩, by simp [hu, h4]⟩))

/-! ## R6: outside the prefix the cookie is never read -/

/-- Rule (R6): "outside the prefix, the outcome depends on the path and the `Authorization` headers only (and the
`WithAnonymous` switch): never on a cookie, a `Sec-Fetch-*` header, the method or the session verifier". -/
theorem cookie_only_under_prefix {sc : SConf} {r : Req} (hu : under sc.pre r.path = false) (v sv sv' : V) (r' : Req)
    (hp : r'.path = r.path) (ha : authValues r'.p = authValues r.p) :
    (handleS sc v sv r).j = (handleS sc v sv' r').j := by
  obtain ⟨m', path', hs'⟩ := r'
  simp only at hp; subst hp
  unfold handleS handleSWith
  split
  · rfl
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    unfold apiJ bearerJ
    simp only [Req.p] at ha ⊢
    simp only [ha]
    exact if_congr Iff.rfl rfl rfl

/-- Rule: "outside the prefix, without `WithAnonymous`, the outcome is `Pipeline.handle`'s: same reach, actor,
principal and stop, and the handler sees the request `Pipeline` forwards, with the session cookie dropped off the
public paths". -/
theorem outside_is_bearer {sc : SConf} {r : Req} (hu : under sc.pre r.path = false) (hn : sc.anon = false)
    (v sv : V) :
    (match (handleS sc v sv r).j with
     | .reached ctx _ => Outcome.reached ctx.actor ctx.principal (handleS sc v sv r).seen.p
     | .login _ => Outcome.stopped 303 none
     | .stopped s e => Outcome.stopped s e) =
    (match handle sc.c (fun t => (v t).1) r.p with
     | .reached a p s => Outcome.reached a p (if r.path ∈ sc.c.publicPaths then s else dropSessP sc s)
     | o => o) := by
  unfold handleS handleSWith handle pipeline
  by_cases hp : r.path ∈ sc.c.publicPaths
  · simp [hp, Req.p, anonCtx, stripA, strip]
  · simp only [hp, ↓reduceIte, hu, Bool.false_eq_true, decide_false, Req.p, apiJ, hn, false_and, and_false]
    unfold bearerJ
    simp only [Req.p]
    cases parseHeader (authValues ⟨r.path, r.headers⟩) with
    | absent | malformed => rfl
    | token t =>
      simp only [viaBearer]
      cases admission (audienceFor sc.c r.path) (v t).1 <;> simp [into, stripS, strip, dropSessP, Req.p]

/-- Rule (F11d): "off the public paths, outside the prefix too, the handler sees no session cookie". -/
theorem session_cookie_stripped {sc : SConf} {v sv : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths) :
    cookieVals sc (handleS sc v sv r).seen = [] ∧ authValues (handleS sc v sv r).seen.p = [] := by
  have hs : (handleS sc v sv r).seen = stripS sc r := by
    unfold handleS handleSWith; simp only [hp, ↓reduceIte]; split <;> rfl
  rw [hs]
  constructor
  · simp only [cookieVals, stripS, List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x _; by_cases h : isSess sc x <;> simp [h]
  · simp only [authValues, Req.p, stripS, List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x _; by_cases h : x.1 = "Authorization" <;> simp [h]

/-- Rule: "with a declaration `New` accepts, every path under a reserved root (a resource, `/batch`, `/openapi.json`,
the public paths) and every path under `/mcp` is outside the prefix", so `cookie_only_under_prefix` applies to it. -/
theorem api_mcp_bearer_only {sc : SConf} (hc : confOk sc = true) {q : Path}
    (hq : q ∈ sc.reserved ∨ q ∈ sc.c.publicPaths ∨ q = "/mcp") {x : Path} (hx : under q x = true) :
    under sc.pre x = false := by
  obtain ⟨h1, h2⟩ := confOk_far hc hq
  by_contra h
  rcases under_total (Bool.not_eq_false _ ▸ h) hx with h' | h' <;> simp_all

/-- Rule: "the API's handler is reached only on a public path or outside the prefix": a cookie never reaches it. -/
theorem api_never_by_cookie {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx}
    (h : (handleS sc v sv r).j = .reached ctx .api) :
    r.path ∈ sc.c.publicPaths ∨ under sc.pre r.path = false := by
  rcases handleS_reached h with ⟨hp, -, -⟩ | ⟨-, hu, -⟩ | ⟨-, -, htg⟩ | ⟨-, -, -, -, -, -, -, -, -, htg⟩
  · exact .inl hp
  · exact .inr hu
  · right; cases hu : under sc.pre r.path
    · rfl
    · simp [hu] at htg
  · cases htg

/-! ## Ruling 4 and ruling 1 -/

/-- Rule (ruling 4): "under the prefix, a request with ANY `Authorization` header, `Basic x` and an empty value
included, is judged by the bearer pipeline alone: its cookie and the session verifier are never read; another scheme
answers 401 with no `error`". -/
theorem authorization_no_cookie_fallback {sc : SConf} {v sv sv' : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths)
    (hu : under sc.pre r.path = true) (ha : authValues r.p ≠ []) :
    (handleS sc v sv r).j = (handleS sc v sv' (dropSess sc r)).j ∧
    (parseHeader (authValues r.p) = .absent → (handleS sc v sv r).j = .stopped 401 none) := by
  have ha' : authValues (dropSess sc r).p = authValues r.p := by
    simp only [authValues, Req.p, dropSess, List.filter_filter]
    congr 1
    exact List.filter_congr fun x _ => by by_cases h : x.1 = "Authorization" <;> simp [h, isSess]
  have e : ∀ sv'' r', r'.path = r.path → r'.method = r.method → authValues r'.p = authValues r.p →
      (handleS sc v sv'' r').j = bearerJ sc.c v r (.page (roOf r)) := by
    intro sv'' r' h1 h2 h3
    have hne : authValues r'.p ≠ [] := h3 ▸ ha
    simp only [handleS, handleSWith, h1, hp, hu, ↓reduceIte, pageJ, hne, ne_eq, not_false_eq_true]
    unfold bearerJ roOf; rw [h3, h1, h2]
  refine ⟨by rw [e sv r rfl rfl rfl, e sv' (dropSess sc r) rfl rfl ha'], fun hb => ?_⟩
  rw [e sv r rfl rfl rfl]; unfold bearerJ; rw [hb]

/-- Rule (ruling 1): "under the prefix there is no visitor, `WithAnonymous` or not: a request reached there has a
principal and an actor that is not the anonymous one". -/
theorem no_visitor_under_prefix {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx} {tg : Target}
    (hp : r.path ∉ sc.c.publicPaths) (hu : under sc.pre r.path = true) (h : (handleS sc v sv r).j = .reached ctx tg) :
    ctx.actor ≠ anonymous ∧ ctx.principal.isSome := by
  have ne : ∀ aud a p, admission aud a = .ok p → p.actor ≠ anonymous := by
    intro aud a p h
    cases a with
    | accept q =>
      simp only [admission] at h
      split at h
      · simp at h
      · split at h
        · simp only [Admit.ok.injEq] at h; subst h; assumption
        · simp at h
    | refuse | fail | panic => simp [admission] at h
  rcases handleS_reached h with ⟨hp', -⟩ | ⟨-, hu', -⟩ | ⟨-, ⟨t, p, -, ha, rfl⟩, -⟩ |
      ⟨-, -, -, k, p, -, -, ha, rfl, -⟩
  · exact absurd hp' hp
  · simp_all
  · exact ⟨ne _ _ _ ha, rfl⟩
  · exact ⟨ne _ _ _ ha, rfl⟩

/-! ## R3: same origin -/

/-- Rule (R3): "under the prefix, a request with no `Authorization` that is not same-origin (nor a navigating GET or
HEAD) is judged as the same request without its session cookie: 401, whatever the cookie, the session verifier, the
trusted origins and `WithAnonymous`". -/
theorem cookie_same_origin {sc : SConf} {v sv : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths)
    (hu : under sc.pre r.path = true) (ha : authValues r.p = []) (hf : fetchOk r = false) :
    (handleS sc v sv r).j = (handleS sc v sv (dropSess sc r)).j ∧ (handleS sc v sv r).j = .stopped 401 none := by
  have hnav : navigating r = false := by
    simp only [fetchOk, Bool.or_eq_false_iff] at hf; exact hf.2
  have hc : sessionCookie sc (dropSess sc r) = none := by
    simp [sessionCookie, cookieVals, dropSess, List.filter_filter]
  have ha' : authValues (dropSess sc r).p = [] := by
    simp only [authValues, Req.p, dropSess, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_filter] at ha ⊢
    intro x hx; exact ha x hx.1
  have hnav' : navigating (dropSess sc r) = false := by
    have hh : ∀ n, n ≠ "Cookie" → hdr n (dropSess sc r) = hdr n r := by
      intro n hn
      simp only [hdr, dropSess, List.filter_filter]
      rw [List.filter_congr (q := fun x => decide (x.1 = n))
        (fun x _ => by by_cases h1 : x.1 = n <;> simp [h1, isSess, hn])]
    simp only [navigating, roOf] at hnav ⊢
    rw [hh _ (by decide), hh _ (by decide)]; exact hnav
  have e1 : (handleS sc v sv r).j = .stopped 401 none := by
    simp only [handleS, handleSWith, hp, hu, ↓reduceIte, pageJ, ha, ne_eq, not_true_eq_false, cookieJ, hf,
      Bool.false_eq_true]
    split <;> simp [noCred, hnav]
  refine ⟨?_, e1⟩
  rw [e1]
  simp only [handleS, handleSWith, show (dropSess sc r).path = r.path from rfl, hp, hu, ↓reduceIte, pageJ, ha',
    ne_eq, not_true_eq_false, cookieJ, hc, noCred, hnav', Bool.false_eq_true]

/-- Rule (R3, narrowed): "under the prefix, a cross-site or same-site request with no `Authorization` that is not a
top-level document navigation (no `Sec-Fetch-Dest: document`, or an `iframe`, `frame`, `embed`, `object` one, or two
`Dest` lines) is judged as without its cookie: 401, never the page, never a 303". -/
theorem cross_site_needs_document {sc : SConf} {v sv : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths)
    (hu : under sc.pre r.path = true) (ha : authValues r.p = [])
    (hs : hdr "Sec-Fetch-Site" r = some "cross-site" ∨ hdr "Sec-Fetch-Site" r = some "same-site")
    (hd : hdr "Sec-Fetch-Dest" r ≠ some "document") :
    (handleS sc v sv r).j = (handleS sc v sv (dropSess sc r)).j ∧ (handleS sc v sv r).j = .stopped 401 none := by
  refine cookie_same_origin hp hu ha ?_
  have hn : navigating r = false := by simp [navigating, hd]
  rcases hs with h | h <;> simp [fetchOk, h, hn]

/-! ## Framing: `frame-ancestors` under the prefix -/

/-- The `frame-ancestors` directive of an answer: `'none'`, `'self'`, or not set. -/
inductive FA where
  | none_ | self_ | unset
deriving DecidableEq

/-- The answer's directive: under the prefix `'none'`, or `'self'` when the app asks for it (any other wish of a
handler or middleware, `unset` included, is overwritten); elsewhere the app's. -/
def answerFA (sc : SConf) (r : Req) (app : FA) : FA :=
  if under sc.pre r.path then (if app = .self_ then .self_ else .none_) else app

/-- A browser renders an answer inside a frame whose ancestors are cross-origin (`cross`) or not (CSP 3
`frame-ancestors`). -/
def rendersFramed (fa : FA) (cross : Bool) : Bool :=
  match fa with
  | .none_ => false
  | .self_ => !cross
  | .unset => true

/-- Rule: "no answer under the prefix is rendered inside a cross-origin frame, whatever the request and whatever the
app or a handler set": the session that a framed same-origin navigation carries is never shown to the framing site. -/
theorem framed_page_refused {sc : SConf} {r : Req} (hu : under sc.pre r.path = true) (app : FA) :
    rendersFramed (answerFA sc r app) true = false := by
  unfold answerFA; simp only [hu, ↓reduceIte]; split <;> rfl

/-! ## R2: the same admission -/

/-- `r` with one `Authorization: Bearer t`. -/
def withBearer (r : Req) (t : Token) : Req :=
  { r with headers := r.headers ++ [("Authorization", String.ofList ("Bearer ".toList ++ t))] }

theorem withBearer_parse {r : Req} {t : Token} (ha : authValues r.p = []) (ht : tokenOk t = true)
    (hs : t.head? ≠ some ' ') : parseHeader (authValues (withBearer r t).p) = .token t ∧
      authValues (withBearer r t).p ≠ [] := by
  have hb : authValues (withBearer r t).p = [String.ofList ("Bearer ".toList ++ t)] := by
    simp only [authValues, Req.p] at ha ⊢
    simp [withBearer, ha]
  rw [hb, bearer_header t hs, ht]; simp

/-- Rule (R2): "under the prefix, a same-origin request whose session cookie the session verifier answers as the
bearer verifier answers a token reaches the page with exactly the context and the target that token reaches it with:
the same actor, principal, audience check, kind narrowing and read-only mark; and with no other". -/
theorem cookie_same_admit {sc : SConf} (hc : confOk sc = true) {v sv : V} {r : Req} {k t : Token}
    (hp : r.path ∉ sc.c.publicPaths) (hu : under sc.pre r.path = true) (ha : authValues r.p = [])
    (hf : fetchOk r = true) (hk : sessionCookie sc r = some k)
    (ht : tokenOk t = true) (hs : t.head? ≠ some ' ') (hv : v t = sv k) (ctx : Ctx) (tg : Target) :
    (handleS sc v sv r).j = .reached ctx tg ↔ (handleS sc v sv (withBearer r t)).j = .reached ctx tg := by
  have hm := confOk_not_mcp hc hu
  obtain ⟨hpb, hne⟩ := withBearer_parse ha ht hs
  have e1 : (handleS sc v sv (withBearer r t)).j = viaBearer sc.c v r.path t (.page (roOf r)) := by
    simp only [handleS, handleSWith, show (withBearer r t).path = r.path from rfl, hp, hu, ↓reduceIte]
    unfold pageJ; split
    · rw [bearerJ, hpb]; rfl
    · contradiction
  have e2 : (handleS sc v sv r).j = viaCookie sc.c sv r k := by
    simp only [handleS, handleSWith, hp, hu, ↓reduceIte, pageJ, ha, ne_eq, not_true_eq_false, cookieJ, hk, hf]
  rw [e1, e2]
  unfold viaBearer viaCookie
  rw [hv]
  rcases admission (audienceFor sc.c r.path) (sv k).1 with p | ⟨s, e⟩
  · simp [hm]
  · constructor
    · intro h; split at h <;> simp_all [noCred_not_reached]
    · intro h; simp at h

/-- Rule: "a session cookie the session verifier refuses, or whose audience is not the path's, is no credential: 303
to the login page on a navigating GET, 401 otherwise; never 401 `invalid_token`". -/
theorem refused_cookie_no_credential {sc : SConf} {v sv : V} {r : Req} {k : Token}
    (hp : r.path ∉ sc.c.publicPaths) (hu : under sc.pre r.path = true) (ha : authValues r.p = [])
    (hf : fetchOk r = true) (hk : sessionCookie sc r = some k)
    (hr : (sv k).1 = .refuse ∨ ∃ p, (sv k).1 = .accept p ∧ p.actor ≠ anonymous ∧
      audMatches p.audience (audienceFor sc.c r.path) = false) :
    (handleS sc v sv r).j = noCred r := by
  simp only [handleS, handleSWith, hp, hu, ↓reduceIte, pageJ, ha, ne_eq, not_true_eq_false, cookieJ, hk, hf,
    viaCookie, Bool.false_eq_true]
  rcases hr with h | ⟨p, h, h1, h2⟩
  · simp [h, admission]
  · simp [h, admission, h1, h2]

/-- Rule (F2): "with identity's session verifier, a cookie that holds any token of the store that is not a browser
session (a login token, an OAuth client token, a key, a run token), or no token of it, is no credential". -/
theorem cookie_takes_only_sessions {sc : SConf} {v : V} {st : Store} {r : Req} {k : Token}
    (hp : r.path ∉ sc.c.publicPaths) (hu : under sc.pre r.path = true) (ha : authValues r.p = [])
    (hf : fetchOk r = true) (hk : sessionCookie sc r = some k)
    (hrow : st k = none ∨ ∃ p cl, st k = some (p, cl) ∧ cl.tk ≠ .browser) :
    (handleS sc v (idSession st) r).j = noCred r := by
  refine refused_cookie_no_credential hp hu ha hf hk (.inl ?_)
  rcases hrow with h | ⟨p, cl, h, hb⟩
  · simp [idSession, h]
  · simp [idSession, h, hb]

/-! ## R4: no credential, the login page -/

/-- Rule (R4): "under the prefix, without `Authorization` and without a session cookie, a navigating GET or HEAD
answers 303 to the login page with `return` the path, anything else 401 with no `error`; `WithAnonymous` or not". -/
theorem no_credential_login {sc : SConf} {v sv : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths)
    (hu : under sc.pre r.path = true) (ha : authValues r.p = []) (hk : sessionCookie sc r = none) :
    (handleS sc v sv r).j = if navigating r then .login r.path else .stopped 401 none := by
  simp [handleS, handleSWith, hp, hu, pageJ, ha, cookieJ, hk, noCred]

/-- Rule: "the `return` of a 303 is a path under the prefix" (the login page takes no other: no open redirect). -/
theorem login_return_under_prefix {sc : SConf} {v sv : V} {r : Req} {ret : Path}
    (h : (handleS sc v sv r).j = .login ret) : under sc.pre ret = true := by
  unfold handleS handleSWith at h
  split at h
  · simp at h
  · split at h
    · simp only [pageJ] at h
      split at h
      · exact absurd h (bearerJ_ne_login _ _ _ _ _)
      · rwa [cookieJ_login h]
    · simp only [apiJ] at h
      split at h
      · simp at h
      · exact absurd h (bearerJ_ne_login _ _ _ _ _)

/-- Rule: "with a declaration `New` accepts, the login page is reached without credential" (no 303 loop). -/
theorem login_is_public {sc : SConf} (hc : confOk sc = true) (v sv : V) (r : Req) (hl : r.path = sc.login) :
    (handleS sc v sv r).j = .reached anonCtx .api := by
  have : sc.login ∈ sc.c.publicPaths := by simp_all [confOk]
  simp [handleS, handleSWith, hl, this]

/-- Rule: "the page sees neither `Authorization` nor the session cookie; every other header is kept, in order". -/
theorem cookie_not_forwarded {sc : SConf} {v sv : V} {r : Req} (hp : r.path ∉ sc.c.publicPaths)
    (hu : under sc.pre r.path = true) :
    (handleS sc v sv r).seen.headers = r.headers.filter (fun h => h.1 ≠ "Authorization" && !isSess sc h) ∧
    authValues (handleS sc v sv r).seen.p = [] ∧ cookieVals sc (handleS sc v sv r).seen = [] := by
  refine ⟨?_, (session_cookie_stripped hp).2, (session_cookie_stripped hp).1⟩
  simp only [handleS, handleSWith, hp, hu, ↓reduceIte, stripS, List.filter_filter]
  exact List.filter_congr fun x _ => Bool.and_comm _ _

/-! ## R5: no-store and `Vary: Cookie` under the prefix, over `Public`'s cache model -/

abbrev Ck : String := "Cookie"

/-- An origin with `WithPages`: under the prefix the page of the request's credential (cookie or Authorization),
`no-store`, `Vary: Cookie, Authorization` before the middleware's; elsewhere `Public.z0Origin`. -/
def pagesOrigin (pre : Path) (mw : Public.Mw) (body : Option String → Option String → String → Nat)
    (q : Public.Req) : Public.Resp :=
  if under pre q.url then ⟨body (q.hdr Ck) (q.hdr Public.Auth) q.url, .noStore, Ck :: Public.Auth :: mw.vary q⟩
  else Public.z0Origin mw (body none) q

/-- Every entry of the prefix is stored only by a cache that ignores `Cache-Control`, and names `Cookie` and
`Authorization` in its `Vary`. -/
def PInv (pre : Path) (c : Public.Cache) (C : List Public.Entry) : Prop :=
  ∀ e ∈ C, under pre e.req.url = true → Ck ∈ e.resp.vary ∧ Public.Auth ∈ e.resp.vary ∧ c.cc = false

theorem pinv_run (pre : Path) (c : Public.Cache) (mw : Public.Mw) (body : Option String → Option String → String → Nat)
    (qs : List Public.Req) : PInv pre c (Public.run c (pagesOrigin pre mw body) qs) := by
  unfold Public.run
  suffices ∀ C, PInv pre c C → PInv pre c (qs.foldl (Public.step c (pagesOrigin pre mw body)) C) from
    this [] (by simp [PInv])
  induction qs with
  | nil => exact fun C h => h
  | cons q qs ih =>
    refine fun C h => ih _ fun e he hu => ?_
    unfold Public.step at he
    split at he
    · exact h e he hu
    · split at he
      · rename_i hs
        rcases List.mem_cons.1 he with rfl | he
        · simp only at hu
          simp only [pagesOrigin, hu, ↓reduceIte] at hs ⊢
          refine ⟨by simp, by simp, ?_⟩
          cases hc : c.cc <;> simp_all [Public.storable]
        · exact h e he hu
      · exact h e he hu

/-- Rule (R5): "for a shared cache that honours `Cache-Control` or `Vary`, after any run, a hit under the prefix was
filled by a request with the same cookie and the same `Authorization`, and is the page of the asker's own
credential": Lan's page is never served to Bob or to a visitor. -/
theorem prefix_no_store (c : Public.Cache) (hc : c.cc = true ∨ c.vary = true) (pre : Path) (mw : Public.Mw)
    (body : Option String → Option String → String → Nat) (qs : List Public.Req) (q : Public.Req) (e : Public.Entry)
    (hq : under pre q.url = true) (he : Public.lookup c (Public.run c (pagesOrigin pre mw body) qs) q = some e) :
    e.req.hdr Ck = q.hdr Ck ∧ e.req.hdr Public.Auth = q.hdr Public.Auth ∧
      e.resp.body = body (q.hdr Ck) (q.hdr Public.Auth) q.url := by
  have hm := List.find?_some he
  have hmem := List.mem_of_find?_eq_some he
  have hu : e.req.url = q.url := by
    simp only [Public.matches_, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1
  obtain ⟨hck, hau, hcc⟩ := pinv_run pre c mw body qs e hmem (hu ▸ hq)
  have hvary : c.vary = true := by simpa [hcc] using hc
  simp only [Public.matches_, hvary, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hm
  have h1 : e.req.hdr Ck = q.hdr Ck := by simpa using hm.2 Ck hck
  have h2 : e.req.hdr Public.Auth = q.hdr Public.Auth := by simpa using hm.2 Public.Auth hau
  refine ⟨h1, h2, ?_⟩
  rw [Public.run_from_origin c _ qs e hmem]
  simp [pagesOrigin, hu, hq, h1, h2]

/-! ## D6: the page's api; F4: GET never writes -/

/-- `WithHandler`'s api: a service, `Internal`, the handler's name. -/
def handlerApi (name : String) (ctx : Ctx) : Ctx :=
  { ctx with internal := true, handler := some name,
             claim := ctx.claim.map fun cl => { cl with kind := narrow cl.kind .service } }

/-- Rule: "no request reaches a handler, page or API, marked `Internal` or with a `Handler` name". -/
theorem reached_never_internal {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx} {tg : Target}
    (h : (handleS sc v sv r).j = .reached ctx tg) : ctx.internal = false ∧ ctx.handler = none := by
  rcases handleS_reached h with ⟨-, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ | ⟨-, ⟨t, p, -, -, rfl⟩, -⟩ |
      ⟨-, -, -, k, p, -, -, -, rfl, -⟩ <;>
    simp [anonCtx, into]

/-- Rule (D6): "a page reached by its session cookie calls the API with exactly the context a direct bearer request
to the API gets for a token the verifier answers as the session verifier answered the cookie: same actor, principal,
kind; not `Internal`, no `Handler`". `q` is an API path (not public, not `/mcp`, outside the prefix). -/
theorem page_api_keeps_principal {sc : SConf} (hc : confOk sc = true) {v sv : V} {r : Req} {k t : Token} {ctx : Ctx}
    {ro : Bool} (hp : r.path ∉ sc.c.publicPaths) (ha : authValues r.p = [])
    (hk : sessionCookie sc r = some k) (hr : (handleS sc v sv r).j = .reached ctx (.page ro))
    (ht : tokenOk t = true) (hs : t.head? ≠ some ' ') (hv : v t = sv k)
    {q : Path} (hq : q ∉ sc.c.publicPaths) (hqm : q ≠ "/mcp") (hqu : under sc.pre q = false)
    (hres : audienceFor sc.c q = audienceFor sc.c r.path) :
    pageCall ctx ro q false = some ctx ∧
    (handleS sc v sv (withBearer ⟨"GET", q, []⟩ t)).j = .reached ctx .api ∧
    ctx.internal = false ∧ ctx.handler = none := by
  refine ⟨by simp [pageCall, hqm], ?_, reached_never_internal hr⟩
  rcases handleS_reached hr with ⟨hp', -⟩ | ⟨-, -, -, -, -, -, htg⟩ | ⟨-, ⟨t', p, hb', -⟩, -⟩ |
      ⟨-, hu, -, k', p, hk', -, hadm, rfl, -⟩
  · exact absurd hp' hp
  · cases htg
  · rw [ha] at hb'; simp [parseHeader] at hb'
  · rw [hk] at hk'; obtain rfl := Option.some.inj hk'
    have hm := confOk_not_mcp hc hu
    obtain ⟨hpb, hne⟩ := withBearer_parse (r := ⟨"GET", q, []⟩) (by simp [authValues, Req.p]) ht hs
    simp only [handleS, handleSWith, show (withBearer ⟨"GET", q, []⟩ t).path = q from rfl, hq, ↓reduceIte, hqu,
      Bool.false_eq_true, apiJ]
    split
    · rename_i h; exact absurd h.1 hne
    · rw [bearerJ, hpb]
      simp only [viaBearer, withBearer, hv, hres, hadm, hm, hqm]

/-- Rule (F7): "a page's api never serves `/mcp`". -/
theorem page_api_no_mcp (ctx : Ctx) (ro w : Bool) : pageCall ctx ro "/mcp" w = none := by simp [pageCall]

/-- Rule (F4): "GET never writes under the prefix": a page reached by GET or HEAD, by any credential, is read-only and
its api refuses every write. -/
theorem get_never_writes {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx} {ro : Bool}
    (h : (handleS sc v sv r).j = .reached ctx (.page ro)) (hg : roOf r = true) :
    ro = true ∧ ∀ q, pageCall ctx ro q true = none := by
  have : ro = roOf r := by
    rcases handleS_reached h with ⟨-, -, htg⟩ | ⟨-, -, -, -, -, -, htg⟩ | ⟨-, -, htg⟩ | ⟨-, -, -, -, -, -, -, -, -, htg⟩
    · cases htg
    · cases htg
    · split at htg <;> simp_all
    · simpa using htg
  subst this
  exact ⟨hg, fun q => by simp [pageCall, hg]⟩

/-- Rule (F4): "a write through a page reached by the session cookie needs a same-origin request": `Sec-Fetch-Site`
is `same-origin` or `none` (a cross-site navigation never writes). -/
theorem write_needs_same_origin {sc : SConf} {v sv : V} {r : Req} {ctx ctx' : Ctx} {ro : Bool} {q : Path}
    (ha : authValues r.p = []) (h : (handleS sc v sv r).j = .reached ctx (.page ro))
    (hw : pageCall ctx ro q true = some ctx') :
    hdr "Sec-Fetch-Site" r = some "same-origin" ∨ hdr "Sec-Fetch-Site" r = some "none" := by
  have hro : ro = false := by
    unfold pageCall at hw; split at hw
    · simp at hw
    · rename_i hn; cases ro <;> simp_all
  rcases handleS_reached h with ⟨-, -, htg⟩ | ⟨-, -, -, -, -, -, htg⟩ | ⟨-, ⟨t, -, hb, -⟩, -⟩ |
      ⟨-, -, -, k, p, -, hf, -, -, htg⟩
  · cases htg
  · cases htg
  · rw [ha] at hb; simp [parseHeader] at hb
  · simp only [Target.page.injEq] at htg
    have hn : navigating r = false := by simp [navigating, ← htg, hro]
    simp only [fetchOk, hn, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hf
    exact hf

/-! ## B6: identity's account routes take the browser session -/

/-- The account routes' check: a login's token, or (new) the browser session. -/
def accountOk (ctx : Ctx) : Bool :=
  match ctx.claim with
  | some cl => cl.tk == .login || cl.tk == .browser
  | none => false

/-- Rule (B6), the security half: "with a bearer verifier that never accepts a token of kind `browser`, a context of
token kind `browser` is reached only by a same-origin request under the prefix with no `Authorization`, by its session
cookie": a bearer token never passes as a browser session. -/
theorem browser_only_by_cookie {sc : SConf} {v sv : V}
    (hv : ∀ t p, (v t).1 = .accept p → (v t).2.tk ≠ .browser) {r : Req} {ctx : Ctx}
    {tg : Target} {cl : Claim} (h : (handleS sc v sv r).j = .reached ctx tg) (hcl : ctx.claim = some cl)
    (hb : cl.tk = .browser) :
    r.path ∉ sc.c.publicPaths ∧ under sc.pre r.path = true ∧ authValues r.p = [] ∧ fetchOk r = true ∧
      ∃ k, sessionCookie sc r = some k ∧ (sv k).2.tk = .browser := by
  rcases handleS_reached h with ⟨-, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ | ⟨-, ⟨t, p, -, hadm, rfl⟩, -⟩ |
      ⟨hp, hu, ha, k, p, hk, hf, -, rfl, -⟩
  · simp [anonCtx] at hcl
  · simp [anonCtx] at hcl
  · simp only [into, Option.some.injEq] at hcl
    exact absurd (by rw [← hcl] at hb; simpa using hb) (hv t p (admission_ok hadm))
  · simp only [into, Option.some.injEq] at hcl
    exact ⟨hp, hu, ha, hf, k, hk, by rw [← hcl] at hb; simpa using hb⟩

/-- Rule (B6, F2) with identity's verifiers, no hypothesis left: "a context of token kind `browser` came from a
same-origin request under the prefix whose one session cookie is a browser session row of the store". -/
theorem identity_browser_only_by_cookie {sc : SConf} {st : Store} {r : Req} {ctx : Ctx} {tg : Target} {cl : Claim}
    (h : (handleS sc (idVerify st) (idSession st) r).j = .reached ctx tg) (hcl : ctx.claim = some cl)
    (hb : cl.tk = .browser) :
    r.path ∉ sc.c.publicPaths ∧ under sc.pre r.path = true ∧ authValues r.p = [] ∧ fetchOk r = true ∧
      ∃ k p cl', sessionCookie sc r = some k ∧ st k = some (p, cl') ∧ cl'.tk = .browser := by
  obtain ⟨hp, hu, ha, hf, k, hk, -⟩ := browser_only_by_cookie (idVerify_not_browser st) h hcl hb
  refine ⟨hp, hu, ha, hf, ?_⟩
  rcases handleS_reached h with ⟨hp', -⟩ | ⟨-, hu', -⟩ | ⟨-, ⟨t, -, hb', -⟩, -⟩ | ⟨-, -, -, k', p, hk', -, hadm, -⟩
  · exact absurd hp' hp
  · simp_all
  · rw [ha] at hb'; simp [parseHeader] at hb'
  · rw [hk] at hk'; obtain rfl := Option.some.inj hk'
    obtain ⟨-, cl', hst, hcb⟩ := idSession_browser st k p (admission_ok hadm)
    exact ⟨k, p, cl', hk, hst, hcb⟩

/-- Rule (B6), the usable half: "a page reached by a browser session passes the account routes' check through its
api, as a login's token would". -/
theorem account_takes_browser_session {sc : SConf} {v sv : V} {r : Req} {ctx : Ctx} {k : Token} {ro : Bool}
    (hp : r.path ∉ sc.c.publicPaths) (ha : authValues r.p = [])
    (hk : sessionCookie sc r = some k) (hsk : (sv k).2.tk = .browser)
    (hr : (handleS sc v sv r).j = .reached ctx (.page ro)) : accountOk ctx = true := by
  rcases handleS_reached hr with ⟨hp', -⟩ | ⟨-, -, -, -, -, -, htg⟩ | ⟨-, ⟨t', p, hb', -⟩, -⟩ |
      ⟨-, -, -, k', p, hk', -, -, rfl, -⟩
  · exact absurd hp' hp
  · cases htg
  · rw [ha] at hb'; simp [parseHeader] at hb'
  · rw [hk] at hk'; obtain rfl := Option.some.inj hk'
    simp [accountOk, into, hsk]

/-- Rule (F8): "with identity's verifiers, a context that passes the account routes' check came from a login token of
the store in the `Authorization` header, or from a browser session row in the cookie of a same-origin request under
the prefix": an OAuth client's token, a key, a run token never pass. -/
theorem account_ok_origin {sc : SConf} {st : Store} {r : Req} {ctx : Ctx} {tg : Target}
    (h : (handleS sc (idVerify st) (idSession st) r).j = .reached ctx tg) (hok : accountOk ctx = true) :
    (∃ t p cl, parseHeader (authValues r.p) = .token t ∧ st t = some (p, cl) ∧ cl.tk = .login) ∨
    (under sc.pre r.path = true ∧ authValues r.p = [] ∧ fetchOk r = true ∧
      ∃ k p cl, sessionCookie sc r = some k ∧ st k = some (p, cl) ∧ cl.tk = .browser) := by
  rcases handleS_reached h with ⟨-, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ | ⟨-, ⟨t, p, hb, hadm, rfl⟩, -⟩ |
      ⟨-, hu, ha, k, p, hk, hf, hadm, rfl, -⟩
  · simp [accountOk, anonCtx] at hok
  · simp [accountOk, anonCtx] at hok
  · left
    have hacc := admission_ok hadm
    rcases hst : st t with _ | ⟨p', cl⟩
    · simp [idVerify, hst] at hacc
    · by_cases hbr : cl.tk = .browser
      · simp [idVerify, hst, hbr] at hacc
      · refine ⟨t, p', cl, hb, hst, ?_⟩
        simp only [accountOk, into, idVerify, hst, hbr, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hok
        tauto
  · right
    obtain ⟨-, cl, hst, hcb⟩ := idSession_browser st k p (admission_ok hadm)
    exact ⟨hu, ha, hf, k, p, cl, hk, hst, hcb⟩

/-! ## The configuration of the witnesses -/

def zc : SConf where
  c := { z0Conf with publicPaths := z0Conf.publicPaths ++ ["/login"] }
  pre := "/app"
  cookie := "__Host-z0_session"
  login := "/login"
  reserved := ["/orders", "/batch", "/openapi.json", "/_explorer", "/healthz", "/.well-known"]
  trusted := ["https://partner.example"]
  anon := false

theorem zc_ok : confOk zc = true := by decide

def lan : Principal := ⟨"lan", [], ["https://api.example.com"]⟩
def lanC : Claim := ⟨.person, .browser⟩
/-- The session verifier: accepts `s1` as Lan's browser session. -/
def sv0 : V := fun k => if k = "s1".toList then (.accept lan, lanC) else (.refuse, lanC)
/-- The bearer verifier: accepts `t1` as Lan's login token. -/
def v0 : V := fun t => if t = "t1".toList then (.accept lan, ⟨.person, .login⟩) else (.refuse, ⟨.unknown, .other⟩)

/-- Identity's store: `s1` Lan's browser session, `t1` her login token, `c1` an OAuth client's token (an agent). -/
def st0 : Store := fun t =>
  if t = "s1".toList then some (lan, lanC)
  else if t = "t1".toList then some (lan, ⟨.person, .login⟩)
  else if t = "c1".toList then some (lan, ⟨.agent, .client⟩)
  else none

def ck : String × String := ("Cookie", "__Host-z0_session=s1")
def req (m p : String) (hs : List (String × String)) : Req := ⟨m, p, hs⟩
def sameOrigin : String × String := ("Sec-Fetch-Site", "same-origin")
def crossSite : String × String := ("Sec-Fetch-Site", "cross-site")
def userInit : String × String := ("Sec-Fetch-Site", "none")
def nav : String × String := ("Sec-Fetch-Mode", "navigate")
def doc : String × String := ("Sec-Fetch-Dest", "document")
def dest (d : String) : String × String := ("Sec-Fetch-Dest", d)

def lanCtx : Ctx := into false lan lanC
def lanMcp : Principal := ⟨"lan", [], ["https://api.example.com/mcp"]⟩

/-- Witnesses: a same-origin POST, a user-initiated POST (`none`), a cross-site navigating GET and HEAD with the
cookie reach the page as Lan (GET and HEAD read-only); the page sees no session cookie; a cross-site POST with the
cookie, a fetch with no `Sec-Fetch-*`, two cookies are 401; a navigating GET without cookie is 303 with `return` its
path; a Bearer on a page is the token's principal. -/
example : handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, sameOrigin, ("X", "1")]) =
    ⟨.reached lanCtx (.page false), req "POST" "/app/invoices" [sameOrigin, ("X", "1")]⟩ := by decide
example : (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, userInit])).j = .reached lanCtx (.page false) := by
  decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav, doc])).j = .reached lanCtx (.page true) := by
  decide
example : (handleS zc v0 sv0 (req "HEAD" "/app/keys/7" [ck, crossSite, nav, doc])).j = .reached lanCtx (.page true) := by
  decide
example : (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, crossSite, nav, doc])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, crossSite])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, ck, sameOrigin])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "GET" "/app/invoices" [nav, doc])).j = .login "/app/invoices" := by decide
example : (handleS zc v0 sv0 (req "GET" "/app/invoices" [("Cookie", "__Host-z0_session=bad"), nav, doc])).j =
    .login "/app/invoices" := by decide
example : (handleS zc v0 sv0 (req "GET" "/app" [("Authorization", "Bearer t1")])).j =
    .reached (into false lan ⟨.person, .login⟩) (.page true) := by decide
/-- Ruling 4: `Basic x` and an empty `Authorization` with Lan's same-origin cookie: 401, never the cookie. -/
example : (handleS zc v0 sv0 (req "POST" "/app/x" [("Authorization", "Basic x"), ck, sameOrigin])).j =
    .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "POST" "/app/x" [("Authorization", ""), ck, sameOrigin])).j =
    .stopped 401 none := by decide
/-- Ruling 1: with `WithAnonymous`, `/orders` without a token is the visitor, but under the prefix a cross-site POST
with the cookie is 401 and a navigating GET without credential is 303. -/
example : (handleS { zc with anon := true } v0 sv0 (req "GET" "/orders" [])).j = .reached anonCtx .api := by decide
example : (handleS { zc with anon := true } v0 sv0 (req "POST" "/app/x" [ck, crossSite])).j =
    .stopped 401 none := by decide
example : (handleS { zc with anon := true } v0 sv0 (req "GET" "/app/x" [nav, doc])).j = .login "/app/x" := by decide
/-- Witnesses of R6: the cookie on `/orders`, `/mcp`, `/apple` is 401; the login page is reached; `/orders` with a
Bearer sees no session cookie, the login page keeps it. -/
example : (handleS zc v0 sv0 (req "GET" "/orders" [ck, sameOrigin])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "POST" "/mcp" [ck, sameOrigin])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "GET" "/apple" [ck, sameOrigin, nav, doc])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "GET" "/login" [nav, doc])).j = .reached anonCtx .api := by decide
example : (handleS zc v0 sv0 (req "GET" "/orders" [("Authorization", "Bearer t1"), ck])).seen =
    req "GET" "/orders" [] := by decide
example : (handleS zc v0 sv0 (req "POST" "/login" [ck])).seen = req "POST" "/login" [ck] := by decide
/-- F2: with identity's verifiers, Lan's client token `c1` or login token `t1` in the cookie is no credential; her
browser session `s1` reaches. -/
example : (handleS zc (idVerify st0) (idSession st0)
    (req "POST" "/app/x" [("Cookie", "__Host-z0_session=c1"), sameOrigin])).j = .stopped 401 none := by decide
example : (handleS zc (idVerify st0) (idSession st0)
    (req "POST" "/app/x" [("Cookie", "__Host-z0_session=t1"), sameOrigin])).j = .stopped 401 none := by decide
example : (handleS zc (idVerify st0) (idSession st0) (req "POST" "/app/x" [ck, sameOrigin])).j =
    .reached lanCtx (.page false) := by decide
/-- Witnesses of R7: `New` refuses a prefix `/`, `/app/`, `app`, `/orders/x`, `/mcp`, a cookie without `__Host-`,
a login under the prefix. -/
example : confOk { zc with pre := "/" } = false := by decide
example : confOk { zc with pre := "/app/" } = false := by decide
example : confOk { zc with pre := "app" } = false := by decide
example : confOk { zc with pre := "/orders/x" } = false := by decide
example : confOk { zc with pre := "/mcp" } = false := by decide
example : confOk { zc with cookie := "z0_session" } = false := by decide
example : confOk { zc with login := "/app/login" } = false := by decide

/-- Non-vacuity of `cookie_same_admit`, `page_api_keeps_principal`, `account_takes_browser_session`,
`write_needs_same_origin`: a same-origin POST with Lan's cookie meets every hypothesis and reaches the page; the
bearer `s1` (the verifier answering as the session verifier) reaches it with the same context; `/orders` with that
bearer gets it too; the account check passes; the write is allowed. -/
example :
    let r := req "POST" "/app/x" [ck, sameOrigin]
    r.path ∉ zc.c.publicPaths ∧ under zc.pre r.path = true ∧ authValues r.p = [] ∧ fetchOk r = true ∧
    sessionCookie zc r = some "s1".toList ∧ tokenOk "s1".toList = true ∧
    (handleS zc sv0 sv0 r).j = .reached lanCtx (.page false) ∧
    (handleS zc sv0 sv0 (withBearer r "s1".toList)).j = .reached lanCtx (.page false) ∧
    (handleS zc sv0 sv0 (withBearer ⟨"GET", "/orders", []⟩ "s1".toList)).j = .reached lanCtx .api ∧
    audienceFor zc.c "/orders" = audienceFor zc.c r.path ∧ accountOk lanCtx = true ∧
    pageCall lanCtx false "/keys" true = some lanCtx := by decide
/-- Non-vacuity of `cookie_same_origin`, `refused_cookie_no_credential`, `get_never_writes`. -/
example :
    let r := req "POST" "/app/x" [ck, crossSite]
    r.path ∉ zc.c.publicPaths ∧ under zc.pre r.path = true ∧ authValues r.p = [] ∧ fetchOk r = false ∧
    (sv0 "s1".toList).1 = .accept lan := by decide
example :
    let r := req "GET" "/app/x" [("Cookie", "__Host-z0_session=s2"), crossSite, nav, doc]
    fetchOk r = true ∧ sessionCookie zc r = some "s2".toList ∧ (sv0 "s2".toList).1 = .refuse ∧
    (handleS zc v0 sv0 r).j = .login "/app/x" := by decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys" [ck, sameOrigin])).j = .reached lanCtx (.page true) ∧
    roOf (req "GET" "/app/keys" [ck, sameOrigin]) = true := by decide
/-- Non-vacuity of `browser_only_by_cookie`, `account_ok_origin`: `v0` never accepts a `browser` token, Lan's cookie
reaches with `browser`; with identity's verifiers her login token passes the account check by the header. -/
example : (∀ t p, (v0 t).1 = .accept p → (v0 t).2.tk ≠ .browser) ∧
    (handleS zc v0 sv0 (req "GET" "/app" [ck, sameOrigin])).j = .reached lanCtx (.page true) ∧
    lanCtx.claim = some lanC := by
  refine ⟨fun t p _ => ?_, by decide, rfl⟩
  unfold v0; split <;> decide
example : (handleS zc (idVerify st0) (idSession st0) (req "POST" "/sessions" [("Authorization", "Bearer t1")])).j =
    .reached (into false lan ⟨.person, .login⟩) .api ∧ accountOk (into false lan ⟨.person, .login⟩) = true := by
  decide

/-- Non-vacuity of `prefix_no_store`: a cache that honours `Vary` serves Lan's page back to Lan. -/
def lanQ (u : String) : Public.Req := ⟨u, fun n => if n = Ck then some "s1" else none⟩
def bobQ (u : String) : Public.Req := ⟨u, fun n => if n = Ck then some "s2" else none⟩
def pbody : Option String → Option String → String → Nat := fun ck _ _ =>
  if ck = some "s1" then 2 else if ck = some "s2" then 3 else 1
example : (Public.lookup ⟨false, true⟩ (Public.run ⟨false, true⟩ (pagesOrigin "/app" Public.cms pbody)
    [lanQ "/app/x"]) (lanQ "/app/x")).map (·.resp.body) = some 2 := by decide

/-! ## The controls -/

/-- Control (R6): "a cookie read on every path lets the session reach the API's handler for `/orders` as Lan; z0
answers 401". -/
def handleEverywhere (sc : SConf) (v sv : V) (r : Req) : J :=
  if r.path ∈ sc.c.publicPaths then .reached anonCtx .api
  else if under sc.pre r.path then pageJ fetchOk sc v sv r
  else if authValues r.p ≠ [] then bearerJ sc.c v r .api
  else match cookieJ fetchOk sc sv r with
    | .reached ctx _ => .reached ctx .api
    | j => j

theorem cookie_everywhere_reaches_api :
    handleEverywhere zc v0 sv0 (req "POST" "/orders" [ck, sameOrigin]) = .reached lanCtx .api ∧
    (handleS zc v0 sv0 (req "POST" "/orders" [ck, sameOrigin])).j = .stopped 401 none := by decide

/-- Control (ruling 4): "reading the cookie when the header is `absent` in `readHeader`'s sense (`Basic x`) lets a
request with `Basic x` and Lan's cookie reach the page as Lan". -/
def pageBasicFallback (sc : SConf) (v sv : V) (r : Req) : J :=
  if parseHeader (authValues r.p) ≠ .absent then bearerJ sc.c v r (.page (roOf r)) else cookieJ fetchOk sc sv r

theorem basic_falls_back_to_cookie :
    let r := req "POST" "/app/x" [("Authorization", "Basic x"), ck, sameOrigin]
    pageBasicFallback zc v0 sv0 r = .reached lanCtx (.page false) ∧ (handleS zc v0 sv0 r).j = .stopped 401 none := by
  decide

/-- Control (ruling 1): "the visitor branch before the prefix branch (as `authenticate` orders it today) makes a
cross-site POST with Lan's cookie under the prefix the anonymous visitor; z0 answers 401". -/
def visitorFirst (sc : SConf) (v sv : V) (r : Req) : J :=
  if r.path ∈ sc.c.publicPaths then .reached anonCtx .api
  else if authValues r.p = [] ∧ sc.anon = true ∧ r.path ≠ "/mcp" then .reached anonCtx .api
  else (handleS sc v sv r).j

theorem visitor_first_under_prefix :
    let r := req "POST" "/app/x" [ck, crossSite]
    visitorFirst { zc with anon := true } v0 sv0 r = .reached anonCtx .api ∧
    (handleS { zc with anon := true } v0 sv0 r).j = .stopped 401 none := by decide

/-- Control (R3): "without the fetch check, a cross-site POST carrying the cookie (a CSRF) reaches the page as Lan". -/
theorem no_fetch_check_lets_cross_site :
    (handleSWith (fun _ => true) zc v0 sv0 (req "POST" "/app/invoices" [ck, crossSite])).j =
      .reached lanCtx (.page false) ∧
    (handleS zc v0 sv0 (req "POST" "/app/invoices" [ck, crossSite])).j = .stopped 401 none := by decide

/-- Control (R3): "letting `Z0_TRUSTED_ORIGINS` widen the check admits a cross-site POST from a trusted origin (a
partner's page that is compromised, or a sibling subdomain) to the page as Lan". -/
def fetchOkTrusted (sc : SConf) (r : Req) : Bool :=
  fetchOk r || (hdr "Origin" r).any (· ∈ sc.trusted)

theorem trusted_origins_widen :
    let r := req "POST" "/app/invoices" [ck, crossSite, ("Origin", "https://partner.example")]
    (handleSWith (fetchOkTrusted zc) zc v0 sv0 r).j = .reached lanCtx (.page false) ∧
    (handleS zc v0 sv0 r).j = .stopped 401 none := by decide

/-- Witnesses of the narrowed R3: a cross-site GET navigation into an `iframe`, an `embed`, with no `Dest`, with two
`Dest` lines: 401 (no 303); the top-level document navigation reaches; a same-origin `iframe` navigation reaches (the
case `frame-ancestors` covers). -/
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav, dest "iframe"])).j = .stopped 401 none := by
  decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav, dest "embed"])).j = .stopped 401 none := by
  decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav])).j = .stopped 401 none := by decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav, doc, doc])).j = .stopped 401 none := by
  decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, crossSite, nav, doc])).j = .reached lanCtx (.page true) := by
  decide
example : (handleS zc v0 sv0 (req "GET" "/app/keys/7" [ck, sameOrigin, nav, dest "iframe"])).j =
    .reached lanCtx (.page true) := by decide

/-- Control (R3, Dest): "the old navigation check (`Sec-Fetch-Mode: navigate` alone) lets a cross-site `iframe` load
Lan's page with her session: clickjacking; z0 answers 401". -/
def navigatingNoDest (r : Req) : Bool := roOf r && hdr "Sec-Fetch-Mode" r == some "navigate"
def fetchOkNoDest (r : Req) : Bool :=
  hdr "Sec-Fetch-Site" r == some "same-origin" || hdr "Sec-Fetch-Site" r == some "none" || navigatingNoDest r

theorem iframe_gets_session_without_dest :
    let r := req "GET" "/app/keys/7" [ck, crossSite, nav, dest "iframe"]
    (handleSWith fetchOkNoDest zc v0 sv0 r).j = .reached lanCtx (.page true) ∧
    (handleS zc v0 sv0 r).j = .stopped 401 none := by decide

/-- Control (framing): "without `frame-ancestors` under the prefix (the app's `unset` kept), a same-origin `iframe`
navigation inside the attacker's frame reaches Lan's page with her session and the browser renders it framed". -/
def answerFANoPrefix (_sc : SConf) (_r : Req) (app : FA) : FA := app

theorem no_frame_ancestors_renders_framed :
    let r := req "GET" "/app/keys/7" [ck, sameOrigin, nav, dest "iframe"]
    (handleS zc v0 sv0 r).j = .reached lanCtx (.page true) ∧
    rendersFramed (answerFANoPrefix zc r .unset) true = true ∧ rendersFramed (answerFA zc r .unset) true = false := by
  decide

/-- Control (R2): "a cookie path that skips `into`'s narrowing places a kind that is not a word of z0 as it is, where
the same answer to a bearer is placed as unknown". -/
def viaCookieRaw (c : Conf) (sv : V) (r : Req) (k : Token) : J :=
  match admission (audienceFor c r.path) (sv k).1 with
  | .ok p => .reached ⟨p.actor, some p, some (sv k).2, false, none⟩ (.page (roOf r))
  | .stop 401 _ => noCred r
  | .stop s e => .stopped s e

theorem no_narrow_cookie_differs :
    let sv1 : V := fun _ => (.accept lan, ⟨.other, .browser⟩)
    let r := req "GET" "/app" [ck, sameOrigin]
    viaCookieRaw zc.c sv1 r "s1".toList =
      .reached ⟨"lan", some lan, some ⟨.other, .browser⟩, false, none⟩ (.page true) ∧
    (handleS zc sv1 sv1 (withBearer (req "GET" "/app" [sameOrigin]) "t1".toList)).j =
      .reached ⟨"lan", some lan, some ⟨.unknown, .browser⟩, false, none⟩ (.page true) ∧
    (handleS zc sv1 sv1 r).j = .reached ⟨"lan", some lan, some ⟨.unknown, .browser⟩, false, none⟩ (.page true) := by
  decide

/-- Control (R2): "a cookie path without the audience check admits a session issued for another server; z0 does not". -/
def viaCookieNoAud (sv : V) (r : Req) (k : Token) : J :=
  match (sv k).1 with
  | .accept p => if p.actor = anonymous then .stopped 500 none else .reached (into false p (sv k).2) (.page (roOf r))
  | _ => noCred r

theorem no_audience_cookie_differs :
    let other : Principal := ⟨"lan", [], ["https://other.example"]⟩
    let sv1 : V := fun _ => (.accept other, lanC)
    let r := req "POST" "/app" [ck, sameOrigin]
    viaCookieNoAud sv1 r "s1".toList = .reached (into false other lanC) (.page false) ∧
    (handleS zc v0 sv1 r).j = .stopped 401 none := by decide

/-- Control (F2): "a session verifier that stamps `browser` on any row it finds lets a script put Lan's OAuth
client token (an agent's) into the cookie and pass the account routes as her browser session; identity's refuses it". -/
def stampSession (st : Store) : V := fun k =>
  match st k with
  | some (p, cl) => (.accept p, { cl with tk := .browser })
  | none => (.refuse, noClaim)

theorem stamping_session_lets_client_in :
    let r := req "POST" "/app/keys" [("Cookie", "__Host-z0_session=c1"), sameOrigin]
    (handleS zc (idVerify st0) (stampSession st0) r).j = .reached (into false lan ⟨.agent, .browser⟩) (.page false) ∧
    accountOk (into false lan ⟨.agent, .browser⟩) = true ∧
    (handleS zc (idVerify st0) (idSession st0) r).j = .stopped 401 none := by decide

/-- Control (R5): "`cacheWriter` alone keys `private` on the `Authorization` header: a cookie's 200 keeps the
handler's `public` and a shared cache serves Lan's page to Bob". -/
def oldPagesOrigin (mw : Public.Mw) (body : Option String → Option String → String → Nat) (q : Public.Req) :
    Public.Resp :=
  ⟨body (q.hdr Ck) (q.hdr Public.Auth) q.url, (Public.z0Hdr mw q).1, (Public.z0Hdr mw q).2⟩

theorem old_cache_leaks :
    (Public.lookup Public.rfc (Public.run Public.rfc (oldPagesOrigin Public.cms pbody) [lanQ "/app/x"])
      (bobQ "/app/x")).map (·.resp.body) = some 2 ∧
    Public.lookup Public.rfc (Public.run Public.rfc (pagesOrigin "/app" Public.cms pbody) [lanQ "/app/x"])
      (bobQ "/app/x") = none := by decide

/-- Control (R5, as `Public.private_only_leaks`): "`no-store` without `Vary: Cookie`: a shared cache that honours
`Vary` and ignores `Cache-Control` serves Lan's page to Bob". -/
def noStoreOnly (mw : Public.Mw) (body : Option String → Option String → String → Nat) (q : Public.Req) :
    Public.Resp :=
  ⟨body (q.hdr Ck) (q.hdr Public.Auth) q.url, .noStore, Public.Auth :: mw.vary q⟩

theorem no_store_only_leaks :
    (Public.lookup ⟨false, true⟩ (Public.run ⟨false, true⟩ (noStoreOnly Public.cms pbody) [lanQ "/app/x"])
      (bobQ "/app/x")).map (·.resp.body) = some 2 ∧
    Public.lookup ⟨false, true⟩ (Public.run ⟨false, true⟩ (pagesOrigin "/app" Public.cms pbody) [lanQ "/app/x"])
      (bobQ "/app/x") = none := by decide

/-- Control (D6): "`WithHandler`'s api lowers Lan to a service and marks the call `Internal`: never the context a
bearer request of Lan reaches the API with". -/
theorem handler_api_lowers :
    handlerApi "ui" lanCtx ≠ lanCtx ∧ (handlerApi "ui" lanCtx).internal = true ∧
    (handleS zc sv0 sv0 (withBearer (req "GET" "/orders" []) "s1".toList)).j = .reached lanCtx .api := by decide

/-- Control (F4): "a page api without the read-only mark lets a link on evil.example (a cross-site navigating GET)
write `/keys` as Lan's browser session". -/
def pageCallNoRo (ctx : Ctx) (q : Path) (_write : Bool) : Option Ctx := if q = "/mcp" then none else some ctx

theorem cross_site_get_writes :
    let r := req "GET" "/app/keys/7/revoke" [ck, crossSite, nav, doc]
    (handleS zc v0 sv0 r).j = .reached lanCtx (.page true) ∧ accountOk lanCtx = true ∧
    pageCallNoRo lanCtx "/keys/7" true = some lanCtx ∧ pageCall lanCtx true "/keys/7" true = none := by decide

/-- Control (B6): "a bearer verifier that accepts token kind `browser` lets a bearer token pass the account routes as a
browser session, from outside the prefix". -/
theorem bearer_browser_reaches_account :
    let vb : V := fun _ => (.accept lan, lanC)
    (handleS zc vb sv0 (withBearer (req "POST" "/sessions" []) "t1".toList)).j = .reached lanCtx .api ∧
    accountOk lanCtx = true := by decide

/-- Control (F8): "an account check that accepts token kind `client` lets Lan's OAuth client (an agent) reach
`/sessions` by its bearer token; z0's check refuses it". -/
def accountOkLoose (ctx : Ctx) : Bool :=
  match ctx.claim with
  | some cl => cl.tk == .login || cl.tk == .browser || cl.tk == .client
  | none => false

theorem account_accepting_client :
    let r := req "POST" "/sessions" [("Authorization", "Bearer c1")]
    (handleS zc (idVerify st0) (idSession st0) r).j = .reached (into false lan ⟨.agent, .client⟩) .api ∧
    accountOkLoose (into false lan ⟨.agent, .client⟩) = true ∧
    accountOk (into false lan ⟨.agent, .client⟩) = false := by decide

/-- Control (R7): "a prefix on `/mcp`, which `New` refuses, reads the cookie on `/mcp`: an MCP request with Lan's
cookie reaches as Lan". -/
theorem prefix_on_mcp_reads_cookie :
    let sc := { zc with pre := "/mcp" }
    confOk sc = false ∧
    (handleS sc v0 (fun _ => (.accept lanMcp, lanC)) (req "POST" "/mcp" [ck, sameOrigin])).j =
      .reached (into true lanMcp lanC) (.page false) := by decide

end Z0laws.Pages

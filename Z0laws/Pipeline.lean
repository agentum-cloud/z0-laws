/-!
# Pipeline: how a request is authenticated before it reaches a handler

`z0.WithAuth(resource, verify, issuers...)` puts one pipeline in front of every handler, inside the Host/Origin guard.
`resource` is the public URL of the API root, with no trailing `/`: `New` refuses a `resource` that ends in `/` or is
not an absolute https URL (or an http URL on a loopback host, for local development) (with one, the MCP audience would be `https://api.example.com//mcp`). The server has two audiences (RFC 8707 audience
binding; RFC 9728 §3.3: the metadata's `resource` is identical to the URL it describes): a request to the exact path
`/mcp` must carry a token for `<resource>/mcp`, every other non-public path a token for `<resource>`. The metadata
documents come from the `resource` argument, never from the Host header (there is no `Z0_PUBLIC_URL`). For one
request:

1. a request to a PUBLIC path goes through with no principal and the anonymous actor `""`, and the verifier is not
   called. The public paths are a fixed list (in z0: `/healthz`, the explorer page `/_explorer`, not `/openapi.json`;
   and the two RFC 9728 metadata paths, which FOLLOW THE PATH OF `resource` (RFC 9728 §3.1): the Go builds them as
   `/.well-known/oauth-protected-resource` + the path of `resource`, and that + `/mcp`, so for `https://h.example` they
   are `/.well-known/oauth-protected-resource` and `.../mcp`, for `https://h.example/api` they are
   `/.well-known/oauth-protected-resource/api` and `.../api/mcp`, at the host root; the 401 advertises the first),
   compared to the request's path EXACTLY: no prefix, no case folding;
2. any other request has its `Authorization` headers read, with three results:
   * absent: no header, or one whose scheme is not `bearer` (compared case-insensitively, RFC 9110 §11.1): 401 with no
     `error` parameter (RFC 6750 §3.1);
   * malformed: two or more headers, or the scheme `bearer` followed by one or more spaces (RFC 6750 §2.1: `1*SP`) and
     then an empty token, a character outside the
     b64token of RFC 6750 (`A-Z a-z 0-9 - . _ ~ + /`, then only trailing `=`; so a space, TAB, comma, NUL, newline are
     refused) or a token over 8192 bytes: 400 `invalid_request`. The 8 KiB is z0's limit against header abuse, below
     Go's 1 MiB `MaxHeaderBytes`; a b64token is ASCII, so its characters are its bytes;
   * a token: the verifier is called with it, and only with it.

   A token on a public path is ignored: not read, not verified, and stripped like any other;
3. the verifier refuses (`ErrInvalidToken`, matched by `errors.Is`): 401 `invalid_token`. It fails with any other error,
   a context error or the deadline included: 503 (an outage, the client retries; a `Retry-After` is optional; never
   anonymous, never a 401, which would make the client log in again). It panics: 500, the panic value never in the body.
   It accepts a principal with an empty actor: 500 (a bug of the verifier, never the anonymous actor). It accepts a
   principal whose audience does not contain the audience of the path (compared as the SDK's `oauthex.MatchesResource`:
   equal, or equal once one trailing `/` is cut from each side; never a prefix): 401 `invalid_token`;
4. otherwise the handler runs with the principal's actor and the principal in the context;
5. the request the handler sees has no `Authorization` header; every other header is kept.

The pipeline wraps the mux (it is a `WithMiddleware` layer), so it sees the RAW path, before the mux cleans it; the
path of the model is Go's `r.URL.Path` (percent-decoded: `/%68ealthz` arrives as `/healthz`). The exact comparison is
therefore fail-closed: an unclean spelling of a public path (`//healthz`, `/./healthz`, `/x/../healthz`) is not public
and answers 401 without a token, where the mux alone would have answered 307. Header names are Go's canonical form
(`Authorization`): a key in another case is neither read nor stripped by the model. The audience test is on the same
decoded path: `/%6Dcp` arrives as `/mcp` and takes the MCP audience. The scheme is compared in ASCII
(`ascii.EqualFold`, as net/http; `Char.toLower` of the model is ASCII too).

stdio has no HTTP pipeline: `Z0_TOKEN` is checked once at start with the same token shape (nothing is trimmed: a
space or a newline in it is refused) and the same admission, against the audience `<resource>/mcp` (stdio serves the
MCP tools: the lead's ruling); a missing, ill-shaped or refused token, or any stop of step 3, exits 2; otherwise every
request of the process runs as the verifier's actor (`stdio_actor_is_the_verifiers`). `Z0_ACTOR` and WithAuth
conflict: with WithAuth on, a set `Z0_ACTOR` exits 2 (loud, rather than ignored), modelled by `stdioStartEnv`; without
WithAuth, `Z0_TOKEN` is not read and `Z0_ACTOR` keeps its meaning (not modelled).

Laws: `reached_iff_public_or_accepted`, `actor_is_the_verifiers`, `public_never_asks`, `bad_header_never_asks`,
`no_verifier_no_reach`, `ill_formed_headers`, `long_token_refused`, `bearer_header`, `authorization_not_forwarded`,
`public_is_exact`, `near_misses_stopped`, `stdio_actor_is_the_verifiers`. Controls, each a weakened pipeline that lets
through a request which the real one stops: `public_by_prefix`, `no_audience_check`, `failure_as_anonymous`,
`audiences_confused`.

Not modelled: the verifier itself (it is the user's: signature, issuer, expiry and clock skew are its job); scope
enforcement (a rule reads the principal's scopes from the context; the pipeline carries them and checks nothing); the
URL query and cookies (this pipeline reads no cookie; under the prefix of `WithPages` one session cookie is a second
credential, modelled in `Pages`: outside that prefix the outcome is this pipeline's, `Pages.outside_is_bearer`, no
cookie is read, `Pages.cookie_only_under_prefix`, and off the public paths the handler sees no session cookie); HTTP/2 header folding; the redaction of the token in logs;
CORS (an OPTIONS preflight to `/mcp` carries no token, so it answers 401, pinned by a test until CORS is decided); the Host/Origin guard; the metadata JSON and the
`WWW-Authenticate` text; the in-process hop of MCP `run`/`open`; the HTTP method; concurrency.

What the Go must test:
* without a token: 200 and no verifier call for `/healthz` (GET and HEAD), `/%68ealthz`, both metadata paths,
  `/_explorer`, `/%5Fexplorer`; 401 for `//healthz`, `/./healthz`, `/healthz/`, `/healthz.`, `/HEALTHZ`, `/healthz;x`,
  `/healthz%2F`, `/_explorer/`, `/_explorer/openapi.json`, `/openapi.json`, `/healthz-admin`, `/mcp`; POST `/healthz`
  405 with no verifier call. The explorer's fetches of `/openapi.json` and the API answer 401 unless it sends the token;
* the metadata follows from the `resource` argument, never from Host; with a base path the RFC 9728 URL
  `/.well-known/oauth-protected-resource/<base>/mcp` sits at the host root, outside the proxied prefix: documented;
* a token for `<resource>` refused on `/mcp` and a token for `<resource>/mcp` refused on `/orders` (401 `invalid_token`);
* `bearer` and `BEARER` accepted; two `Authorization` lines (HTTP/1 and HTTP/2) 400; `Bearer a, Bearer b` 400;
  `?access_token=` ignored, a cookie ignored outside the prefix of `WithPages` (401 with no `error`; under it:
  `Pages`); the `error` parameter of each answer as above; header
  names arrive canonical;
* the MCP in-process hop carries no `Authorization`, does not re-run the pipeline, runs as the HTTP caller's actor;
  `Stateless` pinned;
* the verifier receives only `(ctx, token)`, never the request or the body; a panic: 500, no handler, no panic text in
  the body; a verifier slower than the 30 s deadline or returning `ctx.Err()`: 503, no handler; a wrapped
  `ErrInvalidToken`: 401;
* the token redacted in logs; `-race` with a concurrent verifier; `Z0_TOKEN` with a trailing newline exits 2;
* `/healthz` with `Authorization: Bearer garbage`: 200, no verifier call, the header stripped;
* `Bearer  abc` (two spaces) accepted; `Bearer\tabc` 401 with no `error`; whitespace around the header value: HTTP/1
  trims it, HTTP/2 may not (the model answers `Bearer abc ` 400 and ` Bearer abc` 401): the Go trims OWS
  (`textproto.TrimString`) so both protocols agree, and a test pins the HTTP/2 answer;
* OPTIONS `/mcp` with no token: 401 (fail-closed until CORS is decided);
* `/%6Dcp` takes the MCP audience; `/mcp/` with a REST token reaches the API (its 404);
* `New` refuses a `resource` with a trailing `/` and one that is not an absolute https URL (an http URL on a loopback host, for local development, is allowed);
* with WithAuth, a set `Z0_ACTOR` exits 2; without WithAuth, `Z0_TOKEN` is not read.
-/

namespace Z0laws.Pipeline

abbrev Path := String
abbrev Actor := String
abbrev Token := List Char

/-- The actor of a request that carries no principal. -/
def anonymous : Actor := ""

/-- What an accepted token stands for. Claims are not modelled; the scopes are carried, never checked here. -/
structure Principal where
  actor : Actor
  scopes : List String
  audience : List String
deriving DecidableEq

/-- What the verifier answered: accept, refuse (`ErrInvalidToken`), fail (any other error, a context error or the
deadline), panic. -/
inductive Answer where
  | accept (p : Principal)
  | refuse
  | fail
  | panic
deriving DecidableEq

/-- A request: its raw path (`r.URL.Path`, before the mux) and its headers (canonical name, value), in order. -/
structure Request where
  path : Path
  headers : List (String × String)
deriving DecidableEq

/-- `resource` is the public URL of the API root (no trailing `/`); `publicPaths` the fixed list of public paths. -/
structure Conf where
  resource : String
  publicPaths : List Path

/-- The audience a token must carry on a path: `<resource>/mcp` on the exact path `/mcp`, `<resource>` elsewhere. -/
def audienceFor (c : Conf) (p : Path) : List Char :=
  if p = "/mcp" then c.resource.toList ++ "/mcp".toList else c.resource.toList

/-- The values of every `Authorization` header, in order. -/
def authValues (r : Request) : List String :=
  (r.headers.filter (fun h => h.1 = "Authorization")).map (·.2)

/-- The request a handler sees: every `Authorization` header removed, the rest kept. -/
def strip (r : Request) : Request :=
  { r with headers := r.headers.filter (fun h => h.1 ≠ "Authorization") }

/-- z0's limit of a token, in bytes (a b64token is ASCII: characters are bytes). -/
def maxToken : Nat := 8192

/-- A character of a b64token before the trailing `=` (RFC 6750 §2.1). -/
def b64char (ch : Char) : Bool :=
  ch.isAlphanum || ch == '-' || ch == '.' || ch == '_' || ch == '~' || ch == '+' || ch == '/'

/-- The shape of a token: `1*b64char *"="`, at most `maxToken` long. -/
def tokenOk (t : Token) : Bool :=
  let body := (t.reverse.dropWhile (· == '=')).reverse
  decide (t.length ≤ maxToken) && body ≠ [] && body.all b64char

/-- What the `Authorization` headers of a request hold. -/
inductive Header where
  | absent
  | malformed
  | token (t : Token)
deriving DecidableEq

/-- One header value: the scheme is what precedes the first space; it is `bearer` in any case, or the header counts as
absent; the token is what follows the run of spaces after it, and must have the shape of `tokenOk`. -/
def ofValue (v : String) : Header :=
  let scheme := v.toList.takeWhile (· ≠ ' ')
  if scheme.map Char.toLower = "bearer".toList then
    let t := (v.toList.drop scheme.length).dropWhile (· == ' ')
    if tokenOk t then .token t else .malformed
  else .absent

/-- The headers of a request: none is absent, one is read by `ofValue`, two or more are malformed. -/
def parseHeader : List String → Header
  | [] => .absent
  | [v] => ofValue v
  | _ :: _ :: _ => .malformed

/-- The `error` parameter of a refusal. -/
inductive Err where
  | invalidRequest
  | invalidToken
deriving DecidableEq

/-- What the admission of a verifier's answer decides: the principal, or a stop (an exit for stdio). -/
inductive Admit where
  | ok (p : Principal)
  | stop (status : Nat) (err : Option Err)
deriving DecidableEq

/-- One trailing `/` cut, as `strings.TrimSuffix(s, "/")`. -/
def trimSlash (s : List Char) : List Char :=
  if s.getLast? = some '/' then s.dropLast else s

/-- `oauthex.MatchesResource`: some claim equals the audience, or equals it once one trailing `/` is cut from each. -/
def audMatches (claims : List String) (aud : List Char) : Bool :=
  claims.any fun c => c.toList == aud || trimSlash c.toList == trimSlash aud

/-- Step 3, given the audience required: 401 `invalid_token` for a refusal and a wrong audience, 503 for a failure,
500 for a panic and an empty actor. -/
def admission (aud : List Char) : Answer → Admit
  | .refuse => .stop 401 (some .invalidToken)
  | .fail => .stop 503 none
  | .panic => .stop 500 none
  | .accept p =>
    if p.actor = anonymous then .stop 500 none
    else if audMatches p.audience aud then .ok p
    else .stop 401 (some .invalidToken)

/-- What became of a request: the handler reached with an actor, a principal and the request it sees, or a status
with its `error` parameter. -/
inductive Outcome where
  | reached (actor : Actor) (principal : Option Principal) (seen : Request)
  | stopped (status : Nat) (err : Option Err)
deriving DecidableEq

def Outcome.isReached : Outcome → Bool
  | .reached .. => true
  | .stopped .. => false

/-- The pipeline, given how a path is judged public and how an answer is admitted on a path (the real ones are in
`handle`; the controls weaken one of them). -/
def pipeline (isPublic : Path → Bool) (adm : Path → Answer → Admit) (verify : Token → Answer) (r : Request) :
    Outcome :=
  if isPublic r.path then .reached anonymous none (strip r)
  else match parseHeader (authValues r) with
    | .absent => .stopped 401 none
    | .malformed => .stopped 400 (some .invalidRequest)
    | .token t => match adm r.path (verify t) with
      | .ok p => .reached p.actor (some p) (strip r)
      | .stop s e => .stopped s e

/-- z0's pipeline: a path is public when it is an entry of the list; the audience is the path's. -/
def handle (c : Conf) (verify : Token → Answer) (r : Request) : Outcome :=
  pipeline (fun p => decide (p ∈ c.publicPaths)) (fun p => admission (audienceFor c p)) verify r

/-! ## The laws -/

/-- Rule: "the handler is reached exactly when the path is public, or the request carries one well-formed bearer
header, the verifier accepted its token, the actor is not empty and the audience matches the audience of the path". -/
theorem reached_iff_public_or_accepted (c : Conf) (v : Token → Answer) (r : Request) :
    (handle c v r).isReached = true ↔
      r.path ∈ c.publicPaths ∨
      ∃ t p, parseHeader (authValues r) = .token t ∧ v t = .accept p ∧ p.actor ≠ anonymous ∧
        audMatches p.audience (audienceFor c r.path) = true := by
  unfold handle pipeline
  by_cases hp : r.path ∈ c.publicPaths
  · simp [hp, Outcome.isReached]
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
    cases hb : parseHeader (authValues r) with
    | absent | malformed => simp [Outcome.isReached]
    | token t =>
      cases hv : v t with
      | accept p =>
        by_cases ha : p.actor = anonymous
        · simp [hv, admission, ha, Outcome.isReached]
        · cases hm : audMatches p.audience (audienceFor c r.path) <;>
            simp [hv, admission, ha, hm, Outcome.isReached]
      | refuse | fail | panic => simp [hv, admission, Outcome.isReached]

/-- Rule: "when a non-public request reaches the handler, the actor in the context is the verifier's and never the
anonymous actor, and the principal is the verifier's; a public request has the anonymous actor and no principal". -/
theorem actor_is_the_verifiers {c : Conf} {v : Token → Answer} {r s : Request} {a : Actor}
    {pr : Option Principal} (h : handle c v r = .reached a pr s) :
    (r.path ∈ c.publicPaths ∧ a = anonymous ∧ pr = none) ∨
    (r.path ∉ c.publicPaths ∧ ∃ t p, parseHeader (authValues r) = .token t ∧ v t = .accept p ∧ pr = some p ∧
      a = p.actor ∧ a ≠ anonymous) := by
  unfold handle pipeline at h
  by_cases hp : r.path ∈ c.publicPaths
  · simp only [hp, decide_true, ↓reduceIte, Outcome.reached.injEq] at h
    exact .inl ⟨hp, h.1.symm, h.2.1.symm⟩
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    refine .inr ⟨hp, ?_⟩
    cases hb : parseHeader (authValues r) with
    | absent | malformed => simp [hb] at h
    | token t =>
      simp only [hb] at h
      cases hv : v t with
      | accept p =>
        simp only [hv, admission] at h
        by_cases ha : p.actor = anonymous
        · simp [ha] at h
        · cases hm : audMatches p.audience (audienceFor c r.path)
          · simp [ha, hm] at h
          · simp only [ha, hm, ↓reduceIte, Outcome.reached.injEq] at h
            exact ⟨t, p, rfl, hv, h.2.1.symm, h.1.symm, h.1 ▸ ha⟩
      | refuse | fail | panic => simp [hv, admission] at h

/-- Rule: "a request to a public path does not call the verifier": its outcome is the same whatever the verifier. -/
theorem public_never_asks {c : Conf} {r : Request} (hp : r.path ∈ c.publicPaths) (v v' : Token → Answer) :
    handle c v r = handle c v' r := by
  simp [handle, pipeline, hp]

/-- Rule: "a non-public request without a bearer header answers 401 with no `error`, one with a malformed header 400
`invalid_request`, and neither calls the verifier". -/
theorem bad_header_never_asks {c : Conf} {r : Request} (hp : r.path ∉ c.publicPaths) (v : Token → Answer) :
    (parseHeader (authValues r) = .absent → handle c v r = .stopped 401 none) ∧
    (parseHeader (authValues r) = .malformed → handle c v r = .stopped 400 (some .invalidRequest)) := by
  constructor <;> intro hb <;> simp [handle, pipeline, hp, hb]

/-- Rule: "a refusal, a failure, a panic, an absent or malformed header, an empty actor, a wrong audience: the handler
is not reached". The status: 401 with no `error` for an absent header; 400 `invalid_request` for a malformed one;
401 `invalid_token` for a refusal and a wrong audience; 503 for a failure; 500 for a panic and an empty actor. -/
theorem no_verifier_no_reach {c : Conf} {v : Token → Answer} {r : Request} (hp : r.path ∉ c.publicPaths) :
    (parseHeader (authValues r) = .absent → handle c v r = .stopped 401 none) ∧
    (parseHeader (authValues r) = .malformed → handle c v r = .stopped 400 (some .invalidRequest)) ∧
    ∀ t, parseHeader (authValues r) = .token t →
      (v t = .refuse → handle c v r = .stopped 401 (some .invalidToken)) ∧
      (v t = .fail → handle c v r = .stopped 503 none) ∧
      (v t = .panic → handle c v r = .stopped 500 none) ∧
      (∀ p, v t = .accept p → p.actor = anonymous → handle c v r = .stopped 500 none) ∧
      (∀ p, v t = .accept p → p.actor ≠ anonymous → audMatches p.audience (audienceFor c r.path) = false →
        handle c v r = .stopped 401 (some .invalidToken)) := by
  refine ⟨(bad_header_never_asks hp v).1, (bad_header_never_asks hp v).2, fun t hb => ?_⟩
  simp only [handle, pipeline, hp, decide_false, Bool.false_eq_true, ↓reduceIte, hb]
  refine ⟨fun hv => by simp [hv, admission], fun hv => by simp [hv, admission],
    fun hv => by simp [hv, admission], fun p hv ha => by simp [hv, admission, ha],
    fun p hv ha hm => by simp [hv, admission, ha, hm]⟩

/-- Rule: "no header and another scheme are absent; one or more spaces may follow the scheme; two headers, an empty
token, a space inside the token, a TAB, a comma, a NUL, a newline, an `=` before the end or a token of `=` only are
malformed; the scheme is read in any case; trailing `=` are allowed". -/
theorem ill_formed_headers :
    parseHeader [] = .absent ∧ parseHeader ["Basic abc"] = .absent ∧ parseHeader ["Bearerabc"] = .absent ∧
    parseHeader ["Bearer\tabc"] = .absent ∧
    parseHeader ["Bearer abc", "Bearer abc"] = .malformed ∧ parseHeader ["Basic a", "Bearer abc"] = .malformed ∧
    parseHeader ["Bearer"] = .malformed ∧ parseHeader ["Bearer "] = .malformed ∧
    parseHeader ["Bearer a b"] = .malformed ∧ parseHeader ["Bearer  abc"] = .token "abc".toList ∧
    parseHeader ["Bearer a\tb"] = .malformed ∧ parseHeader ["Bearer a, Bearer b"] = .malformed ∧
    parseHeader ["Bearer a\x00b"] = .malformed ∧ parseHeader ["Bearer abc\n"] = .malformed ∧
    parseHeader ["Bearer a=b"] = .malformed ∧ parseHeader ["Bearer =="] = .malformed ∧
    parseHeader ["Bearer abc"] = .token "abc".toList ∧ parseHeader ["bearer abc"] = .token "abc".toList ∧
    parseHeader ["BEARER abc"] = .token "abc".toList ∧
    parseHeader ["Bearer aZ09-._~+/=="] = .token "aZ09-._~+/==".toList := by
  decide

/-- Rule: "one header `Bearer ` then a token is that token if it has the shape, malformed otherwise" (`t` does not
start with a space: the spaces after the scheme are one run, `ill_formed_headers` shows two). -/
theorem bearer_header (t : Token) (hs : t.head? ≠ some ' ') :
    parseHeader [String.ofList ("Bearer ".toList ++ t)] = if tokenOk t then .token t else .malformed := by
  have hd : t.dropWhile (· == ' ') = t := by
    cases t with
    | nil => rfl
    | cons x xs =>
      have : (x == ' ') = false := by simpa using hs
      simp [List.dropWhile, this]
  simp [parseHeader, ofValue, String.toList_ofList, List.takeWhile, hd]

/-- Rule: "a token over 8192 bytes is malformed (400 `invalid_request`)". -/
theorem long_token_refused {t : Token} (hs : t.head? ≠ some ' ') (hl : maxToken < t.length) :
    parseHeader [String.ofList ("Bearer ".toList ++ t)] = .malformed := by
  rw [bearer_header t hs]
  simp [tokenOk, Nat.not_le.mpr hl]

/-- Rule: "the request the handler sees has no `Authorization` header", and it is the same request otherwise: the
same path and every other header, in order. -/
theorem authorization_not_forwarded {c : Conf} {v : Token → Answer} {r s : Request} {a : Actor}
    {pr : Option Principal} (h : handle c v r = .reached a pr s) :
    authValues s = [] ∧ s.path = r.path ∧ s.headers = r.headers.filter (fun h => h.1 ≠ "Authorization") := by
  have hs : s = strip r := by
    unfold handle pipeline at h
    split at h
    · exact (Outcome.reached.inj h).2.2.symm
    · split at h
      · simp at h
      · simp at h
      · split at h
        · exact (Outcome.reached.inj h).2.2.symm
        · simp at h
  subst hs
  refine ⟨?_, rfl, rfl⟩
  simp only [authValues, strip, List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x _
  simp

/-- Rule: "a path is public only if it equals an entry of the list": a request reached by the anonymous actor has a
path of the list. -/
theorem public_is_exact {c : Conf} {v : Token → Answer} {r s : Request} {pr : Option Principal}
    (h : handle c v r = .reached anonymous pr s) : r.path ∈ c.publicPaths := by
  rcases actor_is_the_verifiers h with ⟨hp, _⟩ | ⟨_, _, _, _, _, _, _, hne⟩
  · exact hp
  · exact absurd rfl hne

/-! ## z0's list, and the witnesses -/

/-- z0's public paths (the metadata paths for a resource with no base path). -/
def z0Conf : Conf where
  resource := "https://api.example.com"
  publicPaths := ["/healthz", "/.well-known/oauth-protected-resource", "/.well-known/oauth-protected-resource/mcp",
    "/_explorer"]

/-- Rule: "near spellings of a public path are not public, unclean raw ones included, and neither are `/openapi.json`
and `/mcp`": without a token each answers 401 with no `error`, whatever the verifier. -/
theorem near_misses_stopped (v : Token → Answer) :
    ∀ p ∈ ["//healthz", "/./healthz", "/x/../healthz", "/healthz/", "/healthz.", "/HEALTHZ", "/healthz;x",
      "/healthz/x", "/healthzx", "/healthz-admin", "/openapi.json", "/mcp", "/_explorer/", "/_explorer/openapi.json",
      "/.well-known/oauth-protected-resource/mcp/..", "/.well-known/oauth-protected-resource/"],
      handle z0Conf v ⟨p, []⟩ = .stopped 401 none := by
  intro p hp
  refine (bad_header_never_asks ?_ v).1 rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

def alice : Principal := ⟨"alice", ["orders:read"], ["https://api.example.com/"]⟩
def aliceMcp : Principal := ⟨"alice", [], ["https://api.example.com/mcp"]⟩
def withToken (p : Path) : Request := ⟨p, [("Authorization", "Bearer abc"), ("X-Request-Id", "7")]⟩

/-- Witness of both sides of `reached_iff_public_or_accepted` and of `actor_is_the_verifiers`: a token for the API
(audience with a trailing `/`) reaches `/orders` as alice and the handler sees no `Authorization`; a token for
`<resource>/mcp` reaches `/mcp`; `/healthz` reaches anonymously with a verifier that refuses everything. -/
example : handle z0Conf (fun _ => .accept alice) (withToken "/orders") =
    .reached "alice" (some alice) ⟨"/orders", [("X-Request-Id", "7")]⟩ := by decide
example : handle z0Conf (fun _ => .accept aliceMcp) (withToken "/mcp") =
    .reached "alice" (some aliceMcp) ⟨"/mcp", [("X-Request-Id", "7")]⟩ := by decide
example : handle z0Conf (fun _ => .refuse) ⟨"/healthz", []⟩ = .reached anonymous none ⟨"/healthz", []⟩ := by decide
/-- Witnesses of every stop of `no_verifier_no_reach`. -/
example : handle z0Conf (fun _ => .accept alice) ⟨"/orders", [("Authorization", "Basic abc")]⟩ =
    .stopped 401 none := by decide
example : handle z0Conf (fun _ => .accept alice) ⟨"/orders", [("Authorization", "Bearer a b")]⟩ =
    .stopped 400 (some .invalidRequest) := by decide
example : handle z0Conf (fun _ => .refuse) (withToken "/orders") = .stopped 401 (some .invalidToken) := by decide
example : handle z0Conf (fun _ => .fail) (withToken "/orders") = .stopped 503 none := by decide
example : handle z0Conf (fun _ => .panic) (withToken "/orders") = .stopped 500 none := by decide
example : handle z0Conf (fun _ => .accept ⟨"", [], ["https://api.example.com"]⟩) (withToken "/orders") =
    .stopped 500 none := by decide
example : handle z0Conf (fun _ => .accept ⟨"alice", [], ["https://other.example"]⟩) (withToken "/orders") =
    .stopped 401 (some .invalidToken) := by decide
/-- `MatchesResource` is not a prefix test: a token for `<resource>/mcp/x` or for `<resource>/m` is refused on `/mcp`. -/
example : handle z0Conf (fun _ => .accept ⟨"alice", [], ["https://api.example.com/mcp/x"]⟩) (withToken "/mcp") =
    .stopped 401 (some .invalidToken) := by decide
example : handle z0Conf (fun _ => .accept ⟨"alice", [], ["https://api.example.com/m"]⟩) (withToken "/mcp") =
    .stopped 401 (some .invalidToken) := by decide

/-! ## The controls: each weakening lets through a request the real pipeline stops -/

/-- Public by prefix: a path is public when an entry of the list is a prefix of it. -/
def handlePrefix (c : Conf) (verify : Token → Answer) (r : Request) : Outcome :=
  pipeline (fun p => c.publicPaths.any fun q => q.toList.isPrefixOf p.toList) (fun p => admission (audienceFor c p))
    verify r

/-- Control: "a prefix match lets `/healthz-admin` and `/_explorer/openapi.json` through without a token, as the
anonymous actor; the real pipeline answers 401". -/
theorem public_by_prefix (v : Token → Answer) :
    handlePrefix z0Conf v ⟨"/healthz-admin", []⟩ = .reached anonymous none ⟨"/healthz-admin", []⟩ ∧
    handle z0Conf v ⟨"/healthz-admin", []⟩ = .stopped 401 none ∧
    handlePrefix z0Conf v ⟨"/_explorer/openapi.json", []⟩ =
      .reached anonymous none ⟨"/_explorer/openapi.json", []⟩ ∧
    handle z0Conf v ⟨"/_explorer/openapi.json", []⟩ = .stopped 401 none := by
  refine ⟨?_, near_misses_stopped v _ (by simp), ?_, near_misses_stopped v _ (by simp)⟩ <;>
    simp [handlePrefix, pipeline, z0Conf, strip] <;> decide

/-- No audience check: an accepted principal with a non-empty actor is admitted whatever its audience. -/
def admissionNoAud (aud : List Char) : Answer → Admit
  | .accept p => if p.actor = anonymous then .stop 500 none else .ok p
  | a => admission aud a

/-- Control: "without the audience check a token issued for another server reaches the handler as its actor; the real
pipeline answers 401 `invalid_token`". -/
theorem no_audience_check :
    let bob : Principal := ⟨"bob", [], ["https://other.example"]⟩
    pipeline (fun p => decide (p ∈ z0Conf.publicPaths)) (fun p => admissionNoAud (audienceFor z0Conf p))
        (fun _ => .accept bob) (withToken "/orders") =
      .reached "bob" (some bob) ⟨"/orders", [("X-Request-Id", "7")]⟩ ∧
    handle z0Conf (fun _ => .accept bob) (withToken "/orders") = .stopped 401 (some .invalidToken) := by
  decide

/-- A failure taken as anonymous: an outage of the verifier admits the request with the anonymous actor. -/
def admissionFailAnon (aud : List Char) : Answer → Admit
  | .fail => .ok ⟨anonymous, [], []⟩
  | a => admission aud a

/-- Control: "a verifier outage treated as anonymous reaches the handler with the anonymous actor; the real pipeline
answers 503". -/
theorem failure_as_anonymous :
    pipeline (fun p => decide (p ∈ z0Conf.publicPaths)) (fun p => admissionFailAnon (audienceFor z0Conf p))
        (fun _ => .fail) (withToken "/orders") =
      .reached anonymous (some ⟨anonymous, [], []⟩) ⟨"/orders", [("X-Request-Id", "7")]⟩ ∧
    handle z0Conf (fun _ => .fail) (withToken "/orders") = .stopped 503 none := by
  decide

/-- Either audience: a token for `<resource>` or for `<resource>/mcp` is admitted on every path (one audience set for
the whole server, as a check of `<resource>` alone with an IdP that issues both). -/
def admissionEither (c : Conf) (_p : Path) : Answer → Admit
  | .accept p =>
    if p.actor = anonymous then .stop 500 none
    else if audMatches p.audience c.resource.toList || audMatches p.audience (audienceFor c "/mcp") then .ok p
    else .stop 401 (some .invalidToken)
  | a => admission c.resource.toList a

/-- Control: "with one audience set for both, a token for the REST API reaches `/mcp` and a token for `/mcp` reaches
`/orders`; the real pipeline answers 401 `invalid_token` to both". -/
theorem audiences_confused :
    pipeline (fun p => decide (p ∈ z0Conf.publicPaths)) (admissionEither z0Conf) (fun _ => .accept alice)
        (withToken "/mcp") = .reached "alice" (some alice) ⟨"/mcp", [("X-Request-Id", "7")]⟩ ∧
    handle z0Conf (fun _ => .accept alice) (withToken "/mcp") = .stopped 401 (some .invalidToken) ∧
    pipeline (fun p => decide (p ∈ z0Conf.publicPaths)) (admissionEither z0Conf) (fun _ => .accept aliceMcp)
        (withToken "/orders") = .reached "alice" (some aliceMcp) ⟨"/orders", [("X-Request-Id", "7")]⟩ ∧
    handle z0Conf (fun _ => .accept aliceMcp) (withToken "/orders") = .stopped 401 (some .invalidToken) := by
  decide

/-! ## stdio: `Z0_TOKEN` checked once at start -/

/-- The start of the stdio transport: run as a principal, or exit with a code. -/
inductive Start where
  | run (p : Principal)
  | exit (code : Nat)
deriving DecidableEq

/-- `Z0_TOKEN` (`none` when unset), untrimmed, must have the shape of a token; it goes through the same admission as
an HTTP token, against `<resource>/mcp`; any stop exits 2. -/
def stdioStart (c : Conf) (verify : Token → Answer) : Option String → Start
  | none => .exit 2
  | some v =>
    if tokenOk v.toList then
      match admission (audienceFor c "/mcp") (verify v.toList) with
      | .ok p => .run p
      | .stop .. => .exit 2
    else .exit 2

/-- Rule: "stdio: `Z0_TOKEN` is checked once at start by the same shape and the same verifier; the process runs only
as the verifier's non-anonymous actor, for a token of `<resource>/mcp`, and exits 2 otherwise". -/
theorem stdio_actor_is_the_verifiers {c : Conf} {v : Token → Answer} {tok : Option String} {p : Principal}
    (h : stdioStart c v tok = .run p) :
    ∃ t, tok = some t ∧ tokenOk t.toList = true ∧ v t.toList = .accept p ∧ p.actor ≠ anonymous ∧
      audMatches p.audience (audienceFor c "/mcp") = true := by
  cases tok with
  | none => simp [stdioStart] at h
  | some t =>
    simp only [stdioStart] at h
    cases hk : tokenOk t.toList
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      refine ⟨t, rfl, hk, ?_⟩
      cases hv : v t.toList with
      | accept q =>
        simp only [hv, admission] at h
        by_cases ha : q.actor = anonymous
        · simp [ha] at h
        · cases hm : audMatches q.audience (audienceFor c "/mcp")
          · simp [ha, hm] at h
          · simp only [ha, hm, ↓reduceIte, Start.run.injEq] at h
            subst h; exact ⟨rfl, ha, hm⟩
      | refuse | fail | panic => simp [hv, admission] at h

/-- Witness: an MCP token starts as alice; no token, an empty one, one with a trailing newline or a space, a REST
token, a refused one exit 2. -/
example : stdioStart z0Conf (fun _ => .accept aliceMcp) (some "abc") = .run aliceMcp := by decide
example : stdioStart z0Conf (fun _ => .accept aliceMcp) none = .exit 2 := by decide
example : stdioStart z0Conf (fun _ => .accept aliceMcp) (some "") = .exit 2 := by decide
example : stdioStart z0Conf (fun _ => .accept aliceMcp) (some "abc\n") = .exit 2 := by decide
example : stdioStart z0Conf (fun _ => .accept aliceMcp) (some "a b") = .exit 2 := by decide
example : stdioStart z0Conf (fun _ => .accept alice) (some "abc") = .exit 2 := by decide
example : stdioStart z0Conf (fun _ => .refuse) (some "abc") = .exit 2 := by decide

/-- The start with the environment: with WithAuth on, a set `Z0_ACTOR` conflicts and exits 2, before `Z0_TOKEN`. -/
def stdioStartEnv (c : Conf) (verify : Token → Answer) (z0Actor tok : Option String) : Start :=
  if z0Actor.isSome then .exit 2 else stdioStart c verify tok

/-- Witness: an MCP token with `Z0_ACTOR` set exits 2; without it, starts as alice. -/
example : stdioStartEnv z0Conf (fun _ => .accept aliceMcp) (some "alice") (some "abc") = .exit 2 := by decide
example : stdioStartEnv z0Conf (fun _ => .accept aliceMcp) none (some "abc") = .run aliceMcp := by decide

end Z0laws.Pipeline

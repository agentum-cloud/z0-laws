import Z0laws.Anonymous
import Z0laws.Expand

/-!
# Public: the gate of anonymous reads, read non-interference, cache separation (round table 20, L1, L2, L3)

With `WithAnonymous()` a request with no Authorization header reaches z0 as the visitor (`Anonymous.gate`, L4). Since
story 15.7 (owner, 2026-12-05, Q2) the declaration `Public() []Op` is gone: the app's switch lets the visitor reach the
READS (get and list) of every resource, and which records it reads is the resource's table, an allow row marked
`"anonymous": true` (story 18.49: the typed Bool member replaced the scan for `$request.anonymous`; its laws, L1 and
L2 restated on the member, are `Audience`); a write, `/batch` and `/mcp` without a token stay 401 with the challenge (a row can only say
403). threats.md, L1 (as amended): "a request without a principal, to a write, answers 401 and touches no store";
L2: "two stores that agree on the live records the anonymous rule admits give an anonymous get or list the same
answer"; L3: "an answer to a principal has `Cache-Control` private or no-store, and its `Vary` includes `Authorization`".

Model, L1. `App`: the switch `anon` and the Verifier. A request names a resource, an operation and the resources its
`?expand=` edges reach (`xs`); each target is read as a `get` of ITS resource. The Rule is the resource's table: it
sees who (the visitor is the fact `$request.anonymous`), the resource, the operation and the store (`σ`, the Reader);
`exec` is the store running the operation.
`handle` answers a status, the embedded targets and the trace of what it touched (`Touch`: a Rule asked, a store run,
each with its resource and operation). Authentication is `Anonymous.gate`, unchanged; the switch is read there only
(a request with no header and the switch off answers 401 in `gate`).

Model, L2. `Expand.getX` and `Expand.listX` (with `Policy`'s scope: a `Scope` is computed from the actor and the
operation, it cannot read the store) with `include_deleted` false.

Model, L3. A request is a URL and its headers (`hdr`, the canonical view: one value per name, names matched as the Go's
`http.Header` canonicalises them); an answer carries a body, a `Cache-Control` (`CC`: `public`, `private`, `no-store`,
or `unset`, no public/private directive, e.g. `max-age` alone) and a `Vary` list. The body is a function of the
Authorization value and the URL (`body`): who asks reaches the answer only through the Authorization header. The app's
middleware chooses `Cache-Control` and `Vary` (`Mw`, e.g. the CMS's `public, max-age=300` and `Vary: Accept`); z0's
`z0Hdr` adds `Authorization` to `Vary` on every answer and makes the answer to a request WITH an Authorization header
`private`. A shared cache (RFC 9111) is a list of entries (the request that filled it, the answer); `Cache` says which
parts of RFC 9111 it honours: `cc` (it stores nothing `private` or `no-store`, and an answer to a request with
Authorization only when `public`, §3, §3.5) and `vary` (a stored answer serves a request only when every header its
`Vary` names has the same value, §4.1; else the URL alone). `run` sends a list of requests through the cache.

Laws.
* `gate_before_rule` (L1): a request with no Authorization header answers 401, embeds nothing and touches nothing
  when the app's switch is off or the operation is a write, whatever the tables and the stores are (an allow-everyone
  table included). It restates `handle`'s first branches.
* `visitor_touches_only_public` (L1, restated in 15.7; per event of the trace): every Rule a visitor's request asks and
  every store it runs is a read (get or list), the root and every expand target alike; and every store run on a
  resource follows the allow of THAT resource's table for that operation and the visitor. Controls, the gates a Go
  handler is tempted to write: `rule_first_asks_rule` (the gate after the table: still 401, but the table was asked
  on a write), `public_write_opens` (a gate that lets a visitor's write reach the table: an allow-everyone table
  creates a record for nobody; z0 answers 401), `root_only_embeds` (the table asked on the root only: `?expand=`
  embeds a resource whose table refuses the visitor). Non-vacuity: `visitor_reads_public` (root and an allowed target
  read, a refused target left out after its table said no).
  Dropped with `Public()` (15.7): `global_switch_opens` (it controlled the per-resource list, which no longer exists:
  the switch opens the reads and the table judges each one).
* `get_noninterference`, `list_noninterference` (L2): a get (list) with `include_deleted` false answers the same,
  status, record and embedded targets, on two stores that agree on the live records the get (list) scope admits.
  Control: `deleted_breaks_noninterference` (H2: with `include_deleted` true, a store that holds an admitted DELETED
  record and one that holds nothing at that id agree on the live admitted records and answer found against notFound).
* `signed_in_stays_with_token` (L3): for a cache that honours `Cache-Control` or `Vary` (either one), after any run, an
  answer stored from a request with an Authorization header is found only by a request with the same value.
  `visitor_gets_visitor_content`: a visitor's hit carries exactly `body none` of its URL, the content the origin answers
  a visitor. `signed_in_never_served_to_visitor` is the entry form. `z0_hdr_private` restates `z0Hdr`. Non-vacuity:
  `visitors_share_cache`, `same_token_hits`. Controls: `today_leaks` (today's headers, `public, max-age=300` with
  `Vary: Accept`, through a cache that honours all of RFC 9111: threats test 5), `vary_only_leaks` (no `private`, a
  cache keyed by the URL alone), `private_only_leaks` (no `Vary: Authorization`, a cache that ignores
  `Cache-Control`), `url_cache_ignoring_cc_leaks` (z0's headers, a cache keyed by the URL alone that ignores
  `Cache-Control`, a CDN's "cache everything" with an edge TTL: the hypothesis is needed, and it is the commonest
  misconfiguration: the public docs must say so), `unset_not_stored` (§3.5 live: an `unset` answer to a signed-in
  request is not stored by a cache that honours `Cache-Control`).

What these laws do NOT say: anything of a request WITH a token (L4, `Anonymous`); which records the table gives the
visitor (`Decisions`, `Mask`); `/batch` inner operations and HEAD (not modelled: see the world); a Rule that reads records (in `Policy` a scope cannot read the store; in the Go a Rule
has a Reader: a membership read breaks L2); a list's count, limit and next link (no model); a cache that honours neither
`Cache-Control` nor `Vary`; the other direction, a signed-in request served a visitor's copy (no leak); a
representation that varies by another header (`Accept`): the body here varies by the Authorization value and the URL
only; expiry, eviction, private caches; ETag and 304 (a cache that honours `Vary` only may send a subscriber variant's
validator for a visitor and serve it on a 304, RFC 9111 §4.3.1, §4.3.4: adding 304 support reopens the leak unless
the ETag differs per Authorization value); z0's error answers (`refuse`: `no-store` without `Vary: Authorization`,
enough for a cache that honours `Cache-Control`; under one that ignores it a bad token's 401 may be served to visitors:
lost availability, no leak; the Go adds `Vary: Authorization` there too); `/mcp`, `/openapi.json`, `Idempotency-Key`.

The world the Go must make true:
* the gate runs before the table and before any store read: a visitor's write answers 401 whatever the table says;
  the table of each resource is asked on the root AND on every expand target (a target it refuses is left out like a
  hidden one, its store not run); `$request.anonymous` is stamped by core from the header's absence, never read from
  a body;
* HEAD is gated as get (net/http routes HEAD to the GET pattern); `/batch` and `/mcp` without a token answer 401.
* The visitor is exactly the request with NO Authorization header: any Authorization header, whatever its scheme
  (`Basic ...` included), is a token and goes to the Verifier (today `readHeader` maps another scheme to absent: a
  defect); two Authorization headers answer 400 `no-store` (so one request, one value).
* `private` and `Vary: Authorization` are set where the header is SEEN (the authentication layer, or a flag "an
  Authorization header was present" kept in the context), never keyed on `PrincipalFrom` (the header is stripped
  before the handler); after the app's middleware wrote its headers, with `Set` (never `Add`: `public` and `private`
  never together), on errors and 304s too. "z0's word is the last" only inside z0's chain: a wrapping ResponseWriter
  or a CDN that rewrites headers is the app's.
* Identity reaches an answer of the API only through the Authorization header (no cookie session, no other credential
  header); one Authorization value belongs to one principal. The one exception is the prefix of `WithPages` (lane B
  C5): there a same-origin request without Authorization is identified by one session cookie, through the same
  admission (`Pages.cookie_same_admit`); never outside that prefix (`Pages.cookie_only_under_prefix`,
  `Pages.api_mcp_bearer_only`, `Pages.outside_is_bearer`); every answer under it is `no-store` with `Vary: Cookie,
  Authorization`, and over this section's cache model a hit under the prefix is the asker's own page
  (`Pages.prefix_no_store`, with the controls `Pages.no_store_only_leaks` and `Pages.old_cache_leaks`); a page is never
  a visitor, `WithAnonymous` or not (`Pages.no_visitor_under_prefix`; no credential: 303 to the login page or 401,
  `Pages.no_credential_login`), so the laws above, of a request with no Authorization reaching the API, are
  untouched.
* No `If-None-Match` until the ETag differs per Authorization value.
* L2's H1: an anonymous Rule reads no record outside the ones it admits; the list's count and next link are computed
  after the scope; `include_deleted` answers 400 to a visitor.
-/

namespace Z0laws.Public

open Z0laws.Anonymous

/-! ## L1: the gate, per resource -/

abbrev Res := Nat

inductive Op
  | get | list | create | update | delete | restore
  | move (m : String)
deriving DecidableEq

def Op.isRead : Op → Bool
  | .get | .list => true
  | _ => false

structure App where
  anon : Bool
  verify : String → Verdict

inductive Touch
  | rule (r : Res) (op : Op)
  | store (r : Res) (op : Op)
deriving DecidableEq

def Touch.res : Touch → Res | .rule r _ | .store r _ => r
def Touch.op : Touch → Op | .rule _ o | .store _ o => o

/-- The gate of the visitor: a read of any resource reaches its table; a write never does (the switch is read by
`gate`). -/
def open_ (_app : App) (_r : Res) (op : Op) : Bool := op.isRead

structure Ans where
  status : Nat
  emb : List (Res × Nat)
  trace : List Touch
deriving DecidableEq

section
variable {σ : Type} (app : App) (rule : Who → Res → Op → σ → Bool) (exec : Res → Op → σ → Nat) (s : σ)

/-- One expand target `t`, read as a get of `t`: gated, then its own Rule, then its store. -/
def embed (w : Who) (t : Res) : Option (Res × Nat) × List Touch :=
  if w = .visitor ∧ open_ app t .get = false then (none, [])
  else if rule w t .get s then (some (t, exec t .get s), [.rule t .get, .store t .get])
  else (none, [.rule t .get])

/-- z0's handler: authentication (L4), the gate, the Rule, the store, then each expand target. -/
def handle (h : Option String) (r : Res) (op : Op) (xs : List Res) : Ans :=
  match gate app.anon app.verify h with
  | .status c => ⟨c, [], []⟩
  | .rule w =>
    if w = .visitor ∧ open_ app r op = false then ⟨401, [], []⟩
    else if rule w r op s then
      ⟨exec r op s, (xs.map (embed app rule exec s w)).filterMap (·.1),
        [.rule r op, .store r op] ++ (xs.map fun t => (embed app rule exec s w t).2).flatten⟩
    else ⟨if w = .visitor then 401 else 403, [], [.rule r op]⟩

/-- Rule: "a visitor's write, or any visitor's request when the app did not switch anonymous reads on, answers 401,
touches no store and asks no table, even when the table would allow everyone". -/
theorem gate_before_rule (r : Res) (op : Op) (xs : List Res)
    (hc : app.anon = false ∨ op.isRead = false) :
    handle app rule exec s none r op xs = ⟨401, [], []⟩ := by
  cases ha : app.anon
  · simp [handle, gate, ha]
  · have : open_ app r op = false := by rcases hc with h | h <;> simp_all [open_]
    simp [handle, gate, ha, this]

theorem embed_ok (t : Res) : ∀ τ ∈ (embed app rule exec s .visitor t).2,
    τ.op.isRead = true ∧ ∀ r' o, τ = .store r' o → rule .visitor r' o s = true := by
  intro τ hτ
  unfold embed at hτ
  by_cases hr : rule .visitor t .get s = true
  · simp [open_, Op.isRead, hr] at hτ
    rcases hτ with rfl | rfl <;> simp [Touch.op, Op.isRead, hr]
  · simp [open_, Op.isRead, hr] at hτ
    subst hτ; simp [Touch.op, Op.isRead]

/-- Rule (per event of the trace): "a visitor reaches only reads, and each store run follows its table's allow":
every Rule a visitor's request asks and every store it runs is a get or a list, the root and every expand target
alike, and every store run on resource `r'` for operation `o` follows the allow of `r'`'s table to the visitor for
`o`. -/
theorem visitor_touches_only_public (r : Res) (op : Op) (xs : List Res) :
    ∀ τ ∈ (handle app rule exec s none r op xs).trace,
      τ.op.isRead = true ∧ ∀ r' o, τ = .store r' o → rule .visitor r' o s = true := by
  intro τ hτ
  cases ha : app.anon
  · simp [handle, gate, ha] at hτ
  · by_cases ho : op.isRead = true
    · by_cases hr : rule .visitor r op s = true
      · simp [handle, gate, ha, open_, ho, hr] at hτ
        rcases hτ with rfl | rfl | ⟨t, -, hl⟩
        · simp [Touch.op, ho]
        · refine ⟨by simpa [Touch.op] using ho, ?_⟩
          rintro r' o ⟨⟩; exact hr
        · exact embed_ok app rule exec s t τ hl
      · simp [handle, gate, ha, open_, ho, hr] at hτ
        subst hτ; simp [Touch.op, ho]
    · simp_all [handle, gate, open_]
end

/-! ### Witnesses and controls -/

/-- The tables of the blog, to the visitor: posts (1) get and list, tags (3) get; authors (2) nothing. -/
def blog : App := ⟨true, fun _ => .refused⟩

def blogRule : Who → Res → Op → Unit → Bool := fun w r o _ =>
  w != .visitor || (r = 1 ∧ (o = .get ∨ o = .list)) || (r = 3 ∧ o = .get)

def allowAll : Who → Res → Op → Unit → Bool := fun _ _ _ _ => true
def ex : Res → Op → Unit → Nat := fun r _ _ => 200 + r

/-- Non-vacuity: a visitor's get of a post with `?expand=author,tag`: the post and the tag are read; the author's
table is asked, refuses, and its store is not run. -/
theorem visitor_reads_public :
    handle blog blogRule ex () none 1 .get [2, 3] =
      ⟨201, [(3, 203)], [.rule 1 .get, .store 1 .get, .rule 2 .get, .rule 3 .get, .store 3 .get]⟩ := by decide

/-- Control: "the gate after the table": the visitor's write still gets 401, but the table was asked. -/
def ruleFirst {σ : Type} (app : App) (rule : Who → Res → Op → σ → Bool) (exec : Res → Op → σ → Nat) (s : σ)
    (h : Option String) (r : Res) (op : Op) (xs : List Res) : Ans :=
  match gate app.anon app.verify h with
  | .status c => ⟨c, [], []⟩
  | .rule w =>
    if rule w r op s then
      (if w = .visitor ∧ open_ app r op = false then ⟨401, [], [.rule r op]⟩
       else handle app rule exec s h r op xs)
    else ⟨if w = .visitor then 401 else 403, [], [.rule r op]⟩

theorem rule_first_asks_rule :
    ruleFirst blog allowAll ex () none 2 .create [] = ⟨401, [], [.rule 2 .create]⟩ ∧
    handle blog allowAll ex () none 2 .create [] = ⟨401, [], []⟩ := by decide

/-- Control (Q2, owner 2026-12-05): "a gate that lets a visitor's write reach the table": under an allow-everyone
table a visitor's create runs (threats test 2: 409 or 201, an oracle); z0 answers 401 before the table. -/
def trustWrites {σ : Type} (app : App) (rule : Who → Res → Op → σ → Bool) (exec : Res → Op → σ → Nat) (s : σ)
    (h : Option String) (r : Res) (op : Op) (_xs : List Res) : Ans :=
  match gate app.anon app.verify h with
  | .status c => ⟨c, [], []⟩
  | .rule w =>
    if rule w r op s then ⟨exec r op s, [], [.rule r op, .store r op]⟩
    else ⟨if w = .visitor then 401 else 403, [], [.rule r op]⟩

theorem public_write_opens :
    trustWrites blog allowAll ex () none 1 .create [] = ⟨201, [], [.rule 1 .create, .store 1 .create]⟩ ∧
    handle blog allowAll ex () none 1 .create [] = ⟨401, [], []⟩ := by decide

/-- Control: "the table asked on the root only": `?expand=author` embeds a resource whose table refuses the visitor. -/
def rootOnly {σ : Type} (app : App) (rule : Who → Res → Op → σ → Bool) (exec : Res → Op → σ → Nat) (s : σ)
    (h : Option String) (r : Res) (op : Op) (xs : List Res) : Ans :=
  handle app rule exec s h r op [] |> fun a =>
    if a.status = 401 then a
    else
      let es := xs.map (embed app (fun _ _ _ _ => true) exec s .visitor)
      { a with emb := es.filterMap (·.1), trace := a.trace ++ (es.map (·.2)).flatten }

theorem root_only_embeds :
    rootOnly blog blogRule ex () none 1 .get [2] =
      ⟨201, [(2, 202)], [.rule 1 .get, .store 1 .get, .rule 2 .get, .store 2 .get]⟩ ∧
    handle blog blogRule ex () none 1 .get [2] = ⟨201, [], [.rule 1 .get, .store 1 .get, .rule 2 .get]⟩ := by decide

/-! ## L2: read non-interference (on `Expand`, `include_deleted` false) -/

section L2
open Z0Laws.Expand Z0Laws.Policy Z0Laws.Reference

/-- Two stores agree at `i` on the live records the scope `p` admits. -/
def AgreeLive (p : Scope) (s s' : St) (i : Id) : Prop :=
  ∀ x, (s i = some x ∧ p i x ∧ x.live = true) ↔ (s' i = some x ∧ p i x ∧ x.live = true)

lemma live_view_eq {β : Type} (f : Rec → β) (p : Scope) (s s' : St) (i : Id) (h : AgreeLive p s s' i) :
    ((view p s i).bind fun r => if r.live = true ∨ false = true then some (f r) else none) =
    ((view p s' i).bind fun r => if r.live = true ∨ false = true then some (f r) else none) := by
  simp only [view]
  rcases h1 : s i with _ | x <;> rcases h2 : s' i with _ | y
  · rfl
  · by_cases hp : p i y <;> by_cases hl : y.live = true <;> simp_all [AgreeLive]
  · by_cases hp : p i x <;> by_cases hl : x.live = true <;> simp_all [AgreeLive]
  · by_cases hx : p i x ∧ x.live = true
    · obtain ⟨hy', -⟩ := (h x).1 ⟨h1, hx⟩; rw [h2] at hy'; cases hy'; rfl
    · by_cases hy : p i y ∧ y.live = true
      · obtain ⟨hx', -⟩ := (h y).2 ⟨h2, hy⟩; rw [h1] at hx'; cases hx'; rfl
      · by_cases hpx : p i x <;> by_cases hpy : p i y <;> simp_all

/-- Rule: "a visitor's get depends only on the live records its get scope admits": with `include_deleted` false, two
stores that agree on them give the same answer (status, record, embedded targets). Any actor; the visitor is one. -/
theorem get_noninterference (c : Conf) (a : Actor) (s s' : St) (i : Id) (es : List Edge)
    (h : ∀ p, scopeOf Guards.all c a (.get false) none none = some p → AgreeLive p s s' i) :
    getX c a s false i es = getX c a s' false i es := by
  unfold getX
  rcases hp : scopeOf Guards.all c a (.get false) none none with _ | p
  · rfl
  · have := live_view_eq (docOf es a) p s s' i (h p hp)
    simp only
    revert this
    cases view p s i <;> cases view p s' i <;> simp <;> split_ifs <;> simp_all

/-- Rule: the same for a list, at every id. -/
theorem list_noninterference (c : Conf) (a : Actor) (s s' : St) (es : List Edge)
    (h : ∀ p, scopeOf Guards.all c a (.list false) none none = some p → ∀ i, AgreeLive p s s' i) :
    listX c a s false es = listX c a s' false es := by
  unfold listX
  rcases hp : scopeOf Guards.all c a (.list false) none none with _ | p
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    funext i
    exact live_view_eq (docOf es a) p s s' i (h p hp i)

/-- Control (H2): with `include_deleted` true, a store holding an admitted deleted record and an empty store agree on
the live admitted records, yet a get answers found against notFound. -/
theorem deleted_breaks_noninterference :
    let c : Conf := ⟨some fun _ _ _ _ => .scope fun _ _ => True, noHook, fun _ => true⟩
    let s : St := fun i => if i = 7 then some ⟨false, []⟩ else none
    (∀ p, scopeOf Guards.all c 0 (.get true) none none = some p → AgreeLive p s (fun _ => none) 7) ∧
    (getX c 0 s true 7 [] matches .found _) ∧ (getX c 0 (fun _ => none) true 7 [] matches .notFound) := by
  refine ⟨fun p _ x => by simp; rintro rfl _; rfl, ?_, ?_⟩ <;> simp [getX, scopeOf, view]

end L2

/-! ## L3: cache separation -/

abbrev Auth : String := "Authorization"

structure Req where
  url : String
  hdr : String → Option String

inductive CC
  | cPublic | cPrivate | noStore | unset
deriving DecidableEq

structure Resp where
  body : Nat
  cc : CC
  vary : List String

/-- The app's middleware: its `Cache-Control` and `Vary` for a request. -/
structure Mw where
  cc : Req → CC
  vary : Req → List String

/-- z0's headers over the middleware's: `Vary: Authorization` always, `private` with an Authorization header. -/
def z0Hdr (mw : Mw) (q : Req) : CC × List String :=
  (if (q.hdr Auth).isSome then .cPrivate else mw.cc q, Auth :: mw.vary q)

/-- Which parts of RFC 9111 a shared cache honours. -/
structure Cache where
  cc : Bool
  vary : Bool

structure Entry where
  req : Req
  resp : Resp

/-- RFC 9111 §3, §3.5: what a shared cache that honours `Cache-Control` may store: `public`, or an answer with no
public/private directive to a request without Authorization. -/
def storable (c : Cache) (q : Req) (r : Resp) : Bool :=
  !c.cc || (r.cc = .cPublic || (r.cc = .unset && (q.hdr Auth).isNone))

/-- RFC 9111 §4.1. -/
def matches_ (c : Cache) (q : Req) (e : Entry) : Bool :=
  e.req.url == q.url && (!c.vary || e.resp.vary.all fun n => e.req.hdr n == q.hdr n)

def lookup (c : Cache) (C : List Entry) (q : Req) : Option Entry := C.find? (matches_ c q)

def step (c : Cache) (origin : Req → Resp) (C : List Entry) (q : Req) : List Entry :=
  match lookup c C q with
  | some _ => C
  | none => if storable c q (origin q) then ⟨q, origin q⟩ :: C else C

def run (c : Cache) (origin : Req → Resp) (qs : List Req) : List Entry := qs.foldl (step c origin) []

/-- An origin with z0's headers over any middleware; the body is a function of the Authorization value and the URL. -/
def z0Origin (mw : Mw) (body : Option String → String → Nat) (q : Req) : Resp :=
  ⟨body (q.hdr Auth) q.url, (z0Hdr mw q).1, (z0Hdr mw q).2⟩

/-- Every entry is the origin's answer to the request that filled it. -/
theorem run_from_origin (c : Cache) (origin : Req → Resp) (qs : List Req) :
    ∀ e ∈ run c origin qs, e.resp = origin e.req := by
  unfold run
  suffices ∀ C, (∀ e ∈ C, e.resp = origin e.req) → ∀ e ∈ qs.foldl (step c origin) C, e.resp = origin e.req from
    this [] (by simp)
  induction qs with
  | nil => exact fun C h => h
  | cons q qs ih =>
    refine fun C h => ih _ fun e he => ?_
    unfold step at he
    split at he
    · exact h e he
    · split at he
      · rcases List.mem_cons.1 he with rfl | he
        · rfl
        · exact h e he
      · exact h e he

def Inv (c : Cache) (C : List Entry) : Prop :=
  ∀ e ∈ C, (e.req.hdr Auth).isSome → Auth ∈ e.resp.vary ∧ c.cc = false

theorem inv_run (c : Cache) (mw : Mw) (body : Option String → String → Nat) (qs : List Req) :
    Inv c (run c (z0Origin mw body) qs) := by
  intro e he ha
  rw [run_from_origin c _ qs e he]
  refine ⟨by simp [z0Origin, z0Hdr], ?_⟩
  -- an entry is stored only when storable
  unfold run at he
  suffices ∀ C, Inv c C → Inv c (qs.foldl (step c (z0Origin mw body)) C) from
    (this [] (by simp [Inv]) e he ha).2
  clear he
  induction qs with
  | nil => exact fun C h => h
  | cons q qs ih =>
    refine fun C h => ih _ fun e he ha => ?_
    unfold step at he
    split at he
    · exact h e he ha
    · split at he
      · rename_i hs
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨by simp [z0Origin, z0Hdr], ?_⟩
          cases hc : c.cc <;> simp_all [storable, z0Origin, z0Hdr]
        · exact h e he ha
      · exact h e he ha

/-- Part 1, the header rule. -/
theorem z0_hdr_private (mw : Mw) (q : Req) (h : (q.hdr Auth).isSome) :
    (z0Hdr mw q).1 = .cPrivate ∧ Auth ∈ (z0Hdr mw q).2 := by
  simp [z0Hdr, h]

/-- Rule: "a signed-in answer stays with its token": for a cache that honours `Cache-Control` or `Vary`, after any
run, an answer stored from a request with an Authorization header is found only by a request with the same value. -/
theorem signed_in_stays_with_token (c : Cache) (hc : c.cc = true ∨ c.vary = true) (mw : Mw)
    (body : Option String → String → Nat) (qs : List Req) (q : Req) (e : Entry)
    (he : lookup c (run c (z0Origin mw body) qs) q = some e) (hA : (e.req.hdr Auth).isSome) :
    e.req.hdr Auth = q.hdr Auth := by
  have hm := List.find?_some he
  obtain ⟨hv, hcc⟩ := inv_run c mw body qs e (List.mem_of_find?_eq_some he) hA
  have hvary : c.vary = true := by simpa [hcc] using hc
  simp only [matches_, hvary, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hm
  simpa using hm.2 Auth hv

/-- Rule: "a visitor's lookup never finds a signed-in answer". -/
theorem signed_in_never_served_to_visitor (c : Cache) (hc : c.cc = true ∨ c.vary = true) (mw : Mw)
    (body : Option String → String → Nat) (qs : List Req) (q : Req) (hq : q.hdr Auth = none) (e : Entry)
    (he : lookup c (run c (z0Origin mw body) qs) q = some e) : e.req.hdr Auth = none := by
  cases hA : e.req.hdr Auth with
  | none => rfl
  | some t => simpa [hA, hq] using signed_in_stays_with_token c hc mw body qs q e he (by simp [hA])

/-- Rule: "a visitor receives only visitor content": a visitor's hit carries `body none` of its URL. -/
theorem visitor_gets_visitor_content (c : Cache) (hc : c.cc = true ∨ c.vary = true) (mw : Mw)
    (body : Option String → String → Nat) (qs : List Req) (q : Req) (hq : q.hdr Auth = none) (e : Entry)
    (he : lookup c (run c (z0Origin mw body) qs) q = some e) : e.resp.body = body none q.url := by
  have hA := signed_in_never_served_to_visitor c hc mw body qs q hq e he
  have hu : e.req.url = q.url := by
    have := List.find?_some he
    simp only [matches_, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  rw [run_from_origin c _ qs e (List.mem_of_find?_eq_some he)]
  simp [z0Origin, hA, hu]

/-! ### Witnesses and controls -/

def visitor (u : String) : Req := ⟨u, fun _ => none⟩
def subscriber (u : String) : Req := ⟨u, fun n => if n = Auth then some "z0at_sub" else none⟩

def cms : Mw := ⟨fun _ => .cPublic, fun _ => ["Accept"]⟩

/-- The private content (2) and the public one (1). -/
def body : Option String → String → Nat := fun a _ => if a.isSome then 2 else 1

def rfc : Cache := ⟨true, true⟩

theorem visitors_share_cache :
    (lookup rfc (run rfc (z0Origin cms body) [visitor "/posts", subscriber "/posts"]) (visitor "/posts")).map
      (·.resp.body) = some 1 ∧
    (run rfc (z0Origin cms body) [visitor "/posts", subscriber "/posts"]).length = 1 := by decide

theorem same_token_hits :
    (lookup ⟨false, true⟩ (run ⟨false, true⟩ (z0Origin cms body) [subscriber "/posts/9"])
      (subscriber "/posts/9")).map (·.resp.body) = some 2 ∧
    lookup ⟨false, true⟩ (run ⟨false, true⟩ (z0Origin cms body) [subscriber "/posts/9"])
      ⟨"/posts/9", fun n => if n = Auth then some "z0at_other" else none⟩ = none := by decide

/-- Today's origin: the middleware's headers kept (`run.go:88`). -/
def todayOrigin (mw : Mw) (body : Option String → String → Nat) (q : Req) : Resp :=
  ⟨body (q.hdr Auth) q.url, mw.cc q, mw.vary q⟩

theorem today_leaks :
    (lookup rfc (run rfc (todayOrigin cms body) [subscriber "/posts/9"]) (visitor "/posts/9")).map
      (·.resp.body) = some 2 := by decide

def varyOnly (mw : Mw) (body : Option String → String → Nat) (q : Req) : Resp :=
  ⟨body (q.hdr Auth) q.url, mw.cc q, Auth :: mw.vary q⟩

def privateOnly (mw : Mw) (body : Option String → String → Nat) (q : Req) : Resp :=
  ⟨body (q.hdr Auth) q.url, (z0Hdr mw q).1, mw.vary q⟩

theorem vary_only_leaks :
    (lookup ⟨true, false⟩ (run ⟨true, false⟩ (varyOnly cms body) [subscriber "/posts/9"])
      (visitor "/posts/9")).map (·.resp.body) = some 2 ∧
    lookup ⟨true, false⟩ (run ⟨true, false⟩ (z0Origin cms body) [subscriber "/posts/9"]) (visitor "/posts/9")
      = none := by decide

theorem private_only_leaks :
    (lookup ⟨false, true⟩ (run ⟨false, true⟩ (privateOnly cms body) [subscriber "/posts/9"])
      (visitor "/posts/9")).map (·.resp.body) = some 2 ∧
    lookup ⟨false, true⟩ (run ⟨false, true⟩ (z0Origin cms body) [subscriber "/posts/9"]) (visitor "/posts/9")
      = none := by decide

theorem url_cache_ignoring_cc_leaks :
    (lookup ⟨false, false⟩ (run ⟨false, false⟩ (z0Origin cms body) [subscriber "/posts/9"])
      (visitor "/posts/9")).map (·.resp.body) = some 2 := by decide

/-- §3.5 is live: a middleware with no public/private directive; a visitor's answer is stored, a subscriber's is not,
even under today's headers. -/
theorem unset_not_stored :
    (run rfc (todayOrigin ⟨fun _ => .unset, fun _ => []⟩ body) [visitor "/a", subscriber "/b"]).length = 1 := by
  decide

end Z0laws.Public

import Z0laws.Tables
import Z0laws.Kinds

/-!
# Sources: the request sources `$actor.via`, `$request.scopes`, `$request.token`, `$actor.present`; `$request.kind` never NULL

An app's policy rows (Tables) gain REQUEST sources so that rules move from Go into data:
`$actor.via` (the chain), `$request.scopes` (the token's scopes), `$request.token` (the token kind), `$actor.present`
(an actor or none). The kind is the existing `$request.kind`, the ONE kind source (no separate `$actor.kind`). All are
judged once in Go, never sent to SQL.

Model. `Prin` is what the Principal gives: an id, the raw kind (Go's `""` is `kEmpty`), a chain, a scope set, a token
kind; id, chain, scopes and token are `none` when ABSENT. `lower keys base p` is the `Tables.Req` Go judges: `$actor.id`
on field 2, `$request.kind` on `kindF` read by `readKind` (`""` IS `unknown`: the kind is NEVER NULL), `$request.token`
on `tokF`, `$actor.present` on `presF` (`1`/`0`, never NULL), `$actor.direct` on `directF` (its laws are in
`Records`), `ids` the actor followed by the chain, and for each
constant `X` a set cell names (`keys`: for `scopes` the running catalogue's scopes, for `via` the document's ids) a
SLOT field holding `mem3`: NULL when the set is absent, `1` when the known set holds `X`, `0` when not. `has X` is the
cell `eq 1` on the slot, `lacks X` the cell `eq 0`: the set sources take no other cell (no order, no `in` over the set,
no SQL), with one exception: a record field `in`/`not_in` `$actor.via`, judged by Cond3 as a bound list
(`Cond3.viaIn`, `Cond3.via_in_spec`, `Cond3.via_sql_agrees`), the list `p.via.getD []`: never NULL, `[]` when the
request came through no agent or has no actor (unlike `has`/`lacks`, NULL on an absent chain). So every new cell is an ordinary `Tables` request cell, and `Tables`' laws (`table_denotes`, `null_fires_deny`,
`cells_exact`, `sugar_exact`) apply unchanged. Kinds are four values (`kindV`, `kindDom`: person, agent, service,
unknown; the tables never read `system`: a handler's write-back is `service` with no actor,
`Kinds.Kind` keeps its `system` constructor for `FlowAuthority` and `kindV .system`
is a value outside the domain: such a value escapes a deny row, `empty_kind_escapes` part 4, so no reader may
produce it), token
kinds session, access, key, oauth, delegation (`tokDom`); both closed domains of the running catalogue (`catS`). A
login's grant rows (`GRow`) are request cells with a scope list as output, combined by union (`granted`). The mint
(`rstep`) is Kinds' issuer (`tstep tz0`) with its `minter` row replaced by the rows' answer (ANY function) and two code
checks (kind rank, scopes), scopes carried per token (`RT`).

Laws.
* `sources_exact`: `has X` is TRUE exactly when the set is known and holds `X`, `lacks X` when known without it, both
  UNKNOWN when absent; an EMPTY known set is not NULL; `has X` and `lacks X` never overlap (`cells_exact`); the kind is
  `readKind` of the raw kind (never NULL), token and id the Principal's.
* `null_source_fires_deny`: an absent token or set FIRES every deny cell on it and matches no allow cell.
* `absent_source_folded`: for the anonymous Principal an allow row with a cell on the token or a set is not kept, a
  deny row fires on it, and the cell gives no atom (`atomsOf = []` holds for every request cell).
* `set_cells_request_only`: every atom of a compiled `unless A D` comes from a record or `exists` cell of a live row.
* `kind_closed_domain`: `sugar_exact` on the lowered field (any closed column); its content is `empty_kind_escapes`.
* `actor_present_exact`: `$actor.present` is `1` with an actor, `0` without, never NULL, so a row can say "only when
  there is NO actor" (an absent `$actor.id` is only UNKNOWN). Witness `ex_trial`, control `trial_needs_absent`.
* `via_is_the_writer`: a request whose chain holds a writer meets the writers set; the four-eyes row `rOwnW` refuses it.
  `direct_via_empty`: a direct actor's chain is KNOWN and empty.
* `apart_eq_not_meets` (the BRIDGE for the lock-out check): Kinds' `apart` is exactly "the writers row's `meets` does not hold".
  `lockout_counts_via`: under `sep` an AI whose chain holds the writer is never in `Kinds.elig`.
* `keys_mint_rows` (`z0/keys`): a create on `api_keys` passes the rows only for a person's ACCESS token, or an agent
  when the template allows agents, and never for a key declared `person` (`ex_keys`).
* `mint_never_above_minter`: for EVERY rows answer (any document), in every store the rows' issuer reaches, along
  every chain a token's kind rank and scopes are within its ancestor's, so a token with a non-person ancestor is not a
  person: `Kinds.kind_narrowing_only` re-proved over the rows' world, scopes added (an agent's key minting again
  narrows too).
* `reveal_rows`: in EVERY document with the deny row "`redacted = true` and `$request.scopes lacks settings:reveal`"
  in an enforced table of `settings`, a Redacted setting is hidden from a token without the scope and from a request
  with no token, for every action. `drop_reveal_widens`: dropping it is a widening (`deny_antitone`), classed
  `widens` by the engine (`Kinds.Change.cls`), and opens the value.
* `login_grant_rows`: a login's scopes are the union of the matching grant rows' outputs, order-free;
  `default_grants_today`: the default rows give a person every scope of the app, another kind none (a golden of the
  rows, not an equality with today's code).
* `check_domains_cover`: if two versions differ on some request, they differ on one whose scopes are the catalogue's
  plus one `other`, whose chain is the document's ids and the writers plus `other`, with the same id, kind and token
  (kind and token are left as they are: their closed domains are the World's, not proved here).
* `$actor.owner` (`owner`, on field `ownerF`; `asked` is the request with it). `owner_exact`: TRUE exactly when the
  actor's id is in the owner set in force, FALSE for a caller with no actor, UNKNOWN only when there is an actor and the
  set cannot be read; the actor is asked, never its chain, as for `$actor.id`. `owner_unread_changes_nothing`: a table
  that does not read it answers as before. `owner_row_follows_the_set`: an allow row on it is the row that names the ids
  of the set in force, for any set that is not empty, so a hand-over edits no table. `owner_unreadable_closed`.
  `handover_moves_the_owner`: after a new declaration the set is the new one, through any requests and any older
  declaration made again. `racing_write_comes_first`: a write that read the set before a hand-over and commits after it
  is as if it came first. An open approval request does not outlive a declaration that acts
  (`ApprovalRequest.declare_voids_requests`); a version is a record that nothing judges until it is put in force, by the
  rows of that day. Witnesses `handover_story`, `owner_in_person`, `owner_hypotheses_met`. Controls:
  `copied_owner_outlives_handover`, `named_owner_outlives_handover`, `chain_makes_every_flow_an_owner`,
  `two_sets_in_one_request`,
  `visitor_is_no_owner`.

Templates (a record column is a bare name, a request source carries `$`):
```json
{"template":"z0/keys","params":[{"key":"agents","type":"bool","default":false}],
 "tables":[{"key":"mint","resource":"api_keys","rows":[
  {"key":"person","when":{"action":{"eq":"create"},"$request.kind":{"eq":"person"},"$request.token":{"eq":"access"}},"effect":"allow"},
  {"key":"agent","only_if":"agents","when":{"action":{"eq":"create"},"$request.kind":{"eq":"agent"}},"effect":"allow"}]},
  {"key":"never-person","resource":"api_keys","rows":[
  {"key":"person-key","when":{"action":{"eq":"create"},"kind":{"eq":"person"}},"effect":"deny"}]}]}
{"template":"z0/settings-approval","tables":[{"key":"reveal","resource":"settings","rows":[
  {"key":"hide","when":{"redacted":{"eq":true},"$request.scopes":{"lacks":"settings:reveal"}},"effect":"deny"}]}]}
{"template":"z0/login-grants","tables":[{"key":"grants","kind":"scopes","combine":"union","rows":[
  {"key":"person","when":{"$request.kind":{"eq":"person"}},"output":{"param":"app_scopes"}}]}]}
```
(`z0/login-grants` is this module's name for the grant table)

Non-vacuity: `ex_trial`, `ex_keys`, `ex_agent_mints` (an agent mints a narrower agent key naming its person),
`ex_reveal`, `drop_reveal_widens` (part 3), `direct_via_empty` (parts 1-2), `empty_kind_escapes` (parts 1-3),
`ex_lockout`, `ex_default_grants`, `ex_grant_two_cells`, `grants_first_hit` (parts 3-4), `ex_cover`,
`empty_scopes_as_null` (parts 2-4).

Controls: `trial_needs_absent` (a present actor never takes the trial row; `$actor.id = ""` cannot write it),
`ex_trial` part 4 (today's reader, `""` as NULL: the trial row fails), `empty_kind_escapes` part 4 (a value outside
the domain escapes `kind not_in [person]`), `absent_scopes_as_empty`, `empty_scopes_as_null`,
`set_cell_as_record_column`, `direct_via_empty` part 3 (a direct chain read as NULL: Mona's direct pay refused),
`via_dropped_pays`, `via_as_other_principal` (a count by actor number passes Mona and her AI; the Rule refuses the
AI), `mint_without_token_cell`, `rows_widen_attenuation` (the code checks dropped: a service mints a person key with
wider scopes), `reveal_on_allow_only`, `grants_first_hit`, `cover_without_writers`.

What it does NOT say: that the issuer sets the token kind and scopes right (Kinds World); the scopes a template grants
beyond the default, or to an agent's consent (grant rows apply at login only); tenancy; that the Go's slot assignment,
its `has`/`lacks` judgement and its JSON codec are these functions (Go tests against the cases here). The lock-out check's own
`lockout_table` is NOT fixed here: it must define its count through `Kinds.elig` or prove it equal using
`apart_eq_not_meets` (still open); confirmers are distinct ACTORS, so Clara and Clara's AI still
count as two toward `need`. `eligA` is a control, not `Kinds.elig` (whose `apart` takes no `ids` flag).
Over the rows' world only the rank and scope halves of Kinds' token invariant are re-proved: `person_token_origin`
(no person key from a mint) holds only while the rows keep the never-person row (data; the code allows a person to
mint a person key), and `agent_names_its_person` is not re-proved (`rstep` sets `of` to the minter's person).
Dropping the reveal row is a `widens` change; nothing here says it needs the settings high-impact (person) class: that
is Settings'. The trial row is exactly the "no sign-in" door: an allow row on an ABSENT actor; the start
probe must see it and flag it (an open table on an absent actor); nothing here proves the probe does.

The world the Go must make true:
* the kind is NEVER NULL: `model.KindUnknown` (`""`) is READ as the domain value `unknown`, for
  the no-sign-in request, the anonymous visitor and a verifier that sets nothing alike (`$request.anonymous` tells the
  anonymous apart); contrib/policy eval.go:348, which reads `""` as NULL, changes; `$request.kind` is the one kind
  source (no `$actor.kind`); `ex_trial` is the golden;
* `resolve` knows `$request.token` with its closed domain, `$actor.via` and `$request.scopes` with `has` and
  `lacks` of a constant only (an order, an `in` over the set, a scope the catalogue lacks: refused at save, closed at
  run time), and `$actor.present` (true/false, never NULL); (S16) a record field `in`/`not_in` `{"ref":"$actor.via"}`,
  bound per request as the list `Via` (never NULL, `[]` with no agent or no actor), in Go and in SQL as one array
  parameter (`a = ANY($n)`, `a <> ALL($n)`): the laws and goldens are Cond3's `via_*`;
* absent is NULL only for: the token kind and scopes when there is NO token (never because a verifier returned nil),
  the chain when there is no actor; a present actor's chain is KNOWN (Go's `Via` `""` is `[]`); an EMPTY known set is
  empty (`has` false, `lacks` true);
* anonymous requests fold the cells at compile time; none of these sources reaches SQL but the `$actor.via` list (S16);
* (E2) `check` enumerates kind and token over their domains, the sets over the catalogue's scopes (the document's ids
  and the writers for the chain) plus one other value plus NULL; `null_denies` reports every deny row on the token or a
  set; the lock-out count compares principals by ids, actor and chain (`apart`, `apart_eq_not_meets`);
* `Req.ids` is the actor followed by its whole chain, in the request, the writers row and the lock-out count alike;
* identity's mint is judged by the `z0/keys` rows AND by two code checks on every path, never skipped by a row:
  the key's kind (as claimed, `system` read as `unknown`) at most the minter's, its scopes within the minter's; the key
  records the minter (its chain) and names the minter's person; a login's scopes are the union of the matching grant
  rows at sign-in, with `default_grants_today` as the golden;
* the reveal filter is the deny row above, one Rule for get, list, history and expansion: a token without
  `settings:reveal`, and a request with no token, get 404 on a Redacted setting through every surface; `check` reports
  dropping it as a widening;
* no request carries the kind `system`: a handler's write-back is `service` with an empty actor;
* the trial row is `{"$actor.present":{"eq":false},"$request.anonymous":{"eq":false},"$request.kind":{"ne":"service"}}`,
  written by `z0 init`'s dev mode (`dev_no_login`); golden: today's `Owned` with `devNoLogin`;
* one owner: the token kind and scopes are set only by the issuer (Kinds World); a request cannot set them;
* `$actor.owner` (each a test): a bool that every table may read, in a row and in an input, and no body or token sets; its
  value is whether the actor's id is, as the same text `$actor.id` compares, in the ids of the newest declaration, the row
  the last-owner rule reads; no declaration is the empty set, FALSE; no actor is FALSE with no read;
* it is read when the request is judged, in the transaction or snapshot of the judge, and only for a table that reads it:
  never a value kept in the process, in the plan kept by the content of its table, in a memo that outlives its snapshot,
  in a token or in a run's record (`copied_owner_outlives_handover`);
* a hand-over that commits between a write's snapshot and its commit: BOTH may commit, in the order write, hand-over. The
  write reads the owner row that the hand-over makes old, and the hand-over reads nothing of the write: one read-write
  dependency, which SERIALIZABLE lets through. Ruled out: a request judged by two sets (`two_sets_in_one_request`: every
  ask of a request reads one snapshot), a request that begins after the hand-over's commit and is judged by the old set,
  and a write skew where the hand-over does read what the write writes (an approval request opened by the old owner, which
  the hand-over cancels; a version put in force on a table it replaces): there one of the two aborts and runs again. NOT
  ruled out: a write of the old owner that commits after the hand-over did, by at most the life of its transaction. It is
  the same for any row that a hand-over replaces. Tests: the old owner's write held between its judgement and its commit
  while the hand-over commits: both commit, and it is judged by the old set; the same write begun after that commit is
  refused; an approval request held the same way: one of the two runs again, and none stays open;
* a failed read is the transaction's error, and a set that cannot be parsed is NULL: neither is FALSE, which would pass a
  row that denies owners (`owner_unreadable_closed`, `visitor_is_no_owner`);
* an agent that acts for an owner is TRUE, as `$actor.id` is the owner's; a flow's run, a service and a handler are FALSE
  unless their own id is declared; a row that wants the owner in person adds the direct row (`owner_in_person`);
* after a hand-over, with no table written: the old owner's next request, its agent's, and the ones of a session opened
  before are judged without it, the new owner's with it; an old release that starts again changes nothing.
-/

namespace Z0laws.Sources

open Z0laws.Compile (Fld)
open Z0laws.Conditions (V Rec Res)
open Z0laws.Tables

/-! ## The sources and their lowering to request cells -/

/-- The two set sources. -/
inductive SetSrc
  | scopes
  | via
  deriving DecidableEq

/-- What the Principal gives a request: `none` is ABSENT (anonymous, no token, a verifier that sets nothing). -/
structure Prin where
  id : Option V
  /-- The raw kind the Principal carries; Go's `model.KindUnknown` is `""` (`kEmpty`). -/
  kind : V
  via : Option (List V)
  scopes : Option (List V)
  token : Option V
  deriving DecidableEq

def Prin.set (p : Prin) : SetSrc → Option (List V)
  | .scopes => p.scopes
  | .via => p.via

/-- `$actor.kind` and `$request.token`: request fields. -/
def kindF : Fld := 11
def tokF : Fld := 12
/-- `$request.kind` (the one kind source; no separate `$actor.kind`). -/
def kindCol : Col := ⟨.req, kindF⟩
def tokCol : Col := ⟨.req, tokF⟩
/-- `$actor.present`: whether the request has an actor; never NULL (judged per request, in Go). -/
def presF : Fld := 15
def presCol : Col := ⟨.req, presF⟩
/-- `$actor.direct` (laws in `Records`): TRUE when the actor's chain is the KNOWN empty chain AND its
token a login kind, FALSE otherwise for a present actor, NULL only with no actor; judged once in Go, never sent to SQL. -/
def directF : Fld := 16
def directCol : Col := ⟨.req, directF⟩

def bv (b : Bool) : V := if b then .int 1 else .int 0

/-- The token kinds of the catalogue before flow runs: session, access, key, oauth, delegation. Go's `TokenKinds`
(`internal/decision/judge.go:28`) also has `run`: the domain Go reads is `FlowAuthority.tokDomR` (this list and `tRun`),
and a `check` or `null_denies` over the token column enumerates that one. -/
def tSession : V := .str 50
def tAccess : V := .str 51
def tKey : V := .str 52
def tOauth : V := .str 53
def tDeleg : V := .str 54
def tokDom : List V := [tSession, tAccess, tKey, tOauth, tDeleg]

/-- The token kinds a person's login makes (Go's allow list): session, access, key, oauth. Not delegation, not a
run's token, not none. -/
def loginKinds : List V := [tSession, tAccess, tKey, tOauth]

/-- The value of `$actor.direct` for a Principal: NULL with no actor; else `1` exactly when the chain is known and
empty AND the token is a login kind (an unknown chain, no token, or any other token reads `0`: not direct, closed both
ways). -/
def login (p : Prin) : Bool := p.token.any fun t => decide (t ∈ loginKinds)

def direct (p : Prin) : Option V := p.id.map fun _ => bv (decide (p.via = some []) && login p)

/-- `has X` and `lacks X`: an `eq` cell on the request field the compiler gives `(source, X)`. -/
def hasC : Cell := .eq (.lit (.int 1))
def lacksC : Cell := .eq (.lit (.int 0))

/-- The constants the document's set cells name (for `scopes`: the running catalogue's scopes), each a slot. -/
def slot (keys : List (SetSrc × V)) (k : SetSrc × V) : Fld := 100 + keys.idxOf k
def has (keys : List (SetSrc × V)) (s : SetSrc) (x : V) : Col × Cell := (⟨.req, slot keys (s, x)⟩, hasC)
def lacks (keys : List (SetSrc × V)) (s : SetSrc) (x : V) : Col × Cell := (⟨.req, slot keys (s, x)⟩, lacksC)

/-- z0's three-valued membership: ABSENT is NULL; a KNOWN set, empty included, answers. -/
def mem3 (S : Option (List V)) (x : V) : Option V := S.map fun l => bv (decide (x ∈ l))

def kindV : Kinds.Kind → V
  | .person => .str 40
  | .agent => .str 41
  | .service => .str 42
  | .unknown => .str 43
  | .system => .str 44

/-- The kind domain the tables read (no `system`). -/
def kindDom : List V := [.person, .agent, .service, .unknown].map kindV

/-- Go's `""` kind (`model.KindUnknown`). -/
def kEmpty : V := .str 0

/-- z0's reader of the kind: `""` IS `unknown` (the no-sign-in request, the anonymous visitor, a verifier that sets
nothing); the kind is never NULL (`$request.anonymous` tells the anonymous apart). -/
def readKind (v : V) : V := if v = kEmpty then kindV .unknown else v

/-- The request Go judges: the Principal's sources on their fields, each slot the membership `m3` gives (z0: `mem3`);
`ids` is the actor and its `via` chain. -/
def lowerG (rk : V → Option V) (m3 : Option (List V) → V → Option V) (keys : List (SetSrc × V)) (base : Req) (p : Prin) : Req :=
  { base with
    f := fun i => if i = actorF then p.id else if i = kindF then rk p.kind else if i = tokF then p.token
      else if i = presF then some (bv p.id.isSome) else if i = directF then direct p
      else if 100 ≤ i then (keys[i - 100]?).bind fun k => m3 (p.set k.1) k.2 else base.f i,
    ids := p.id.toList ++ p.via.getD [] }

def lower : List (SetSrc × V) → Req → Prin → Req := lowerG (fun v => some (readKind v)) mem3

/-- Today's evaluator (contrib/policy eval.go:348): `""` read as NULL. -/
def todayKind (v : V) : Option V := if v = kEmpty then none else some v

theorem lower_slot (keys : List (SetSrc × V)) (base : Req) (p : Prin) (k : SetSrc × V) (hk : k ∈ keys) :
    (lower keys base p).f (slot keys k) = mem3 (p.set k.1) k.2 := by
  have hl : keys.idxOf k < keys.length := List.idxOf_lt_length_of_mem hk
  have hg : keys[keys.idxOf k]? = some k := by rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
  have a2 : ¬ (100 + keys.idxOf k = 2) := by omega
  have a11 : ¬ (100 + keys.idxOf k = 11) := by omega
  have a12 : ¬ (100 + keys.idxOf k = 12) := by omega
  have a15 : ¬ (100 + keys.idxOf k = 15) := by omega
  have a16 : ¬ (100 + keys.idxOf k = 16) := by omega
  simp [lower, lowerG, slot, actorF, kindF, tokF, presF, directF, hg, a2, a11, a12, a15, a16]

theorem lower_kind (keys : List (SetSrc × V)) (base : Req) (p : Prin) : (lower keys base p).f kindF = some (readKind p.kind) := by
  simp [lower, lowerG, kindF, actorF]

theorem lower_tok (keys : List (SetSrc × V)) (base : Req) (p : Prin) : (lower keys base p).f tokF = p.token := by
  simp [lower, lowerG, kindF, actorF, tokF]

theorem lower_me (keys : List (SetSrc × V)) (base : Req) (p : Prin) : (lower keys base p).me = p.id := by
  simp [lower, lowerG, Req.me]

theorem lower_low (keys : List (SetSrc × V)) (base : Req) (p : Prin) (i : Fld) (h2 : i ≠ actorF) (h11 : i ≠ kindF)
    (h12 : i ≠ tokF) (h15 : i ≠ presF) (h16 : i ≠ directF) (h : i < 100) : (lower keys base p).f i = base.f i := by
  simp only [lower, lowerG, if_neg h2, if_neg h11, if_neg h12, if_neg h15, if_neg h16, if_neg (Nat.not_le.2 h)]

/-! ## sources_exact, null_source_fires_deny, absent_source_folded, set_cells_request_only -/

/-- Rule: "a cell over each source means what it says": `has X` is TRUE exactly when the set is known and holds `X`,
`lacks X` exactly when it is known and does not, both UNKNOWN when it is absent; an EMPTY known set answers (`has`
false, `lacks` true); `has X` and `lacks X` never overlap (by `cells_exact`); `$actor.kind`, `$request.token` and
`$actor.id` are the Principal's values on their fields, so a cell on them is a `Tables` cell, exact by `cells_exact`. -/
theorem sources_exact (keys : List (SetSrc × V)) (base : Req) (p : Prin) (k : SetSrc × V) (hk : k ∈ keys)
    (me : Option V) :
    h3 me hasC ((lower keys base p).f (slot keys k)) = (p.set k.1).map (fun l => decide (k.2 ∈ l)) ∧
    h3 me lacksC ((lower keys base p).f (slot keys k)) = (p.set k.1).map (fun l => decide (k.2 ∉ l)) ∧
    (p.set k.1 = some [] → h3 me hasC ((lower keys base p).f (slot keys k)) = some false ∧
      h3 me lacksC ((lower keys base p).f (slot keys k)) = some true) ∧
    overlap (nf me hasC) (nf me lacksC) = false ∧
    (lower keys base p).f kindF = some (readKind p.kind) ∧ (lower keys base p).f tokF = p.token ∧ (lower keys base p).me = p.id := by
  rw [lower_slot keys base p k hk]
  refine ⟨?_, ?_, fun he => ?_, ?_, lower_kind .., lower_tok .., lower_me ..⟩
  · cases p.set k.1 <;> simp [h3, hasC, mem3, tval, bv]
  · cases p.set k.1 <;> simp [h3, lacksC, mem3, tval, bv]
  · simp [he, h3, hasC, lacksC, mem3, tval, bv]
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨x, h1, h2⟩ := ((cells_exact me hasC lacksC).1).1 h
    cases x <;> simp_all [holds, hasC, lacksC, tval]

/-- Rule: "a source that is ABSENT is NULL: a deny cell on it FIRES, an allow cell on it does not match" (`Tables`' NULL
rule, `null_fires_deny`, on the new fields). -/
theorem null_source_fires_deny (cat : Cat) (ex : Ex) (r : Rec) (keys : List (SetSrc × V)) (base : Req) (p : Prin) :
    (∀ col : Col, col = tokCol → (lower keys base p).f col.f = none → ∀ c, c ≠ .any →
      c ≠ .includesActor → cellNonempty (cat.dom col) c = true →
      colFires cat ex (lower keys base p) r (col, c) = true ∧ colHolds cat ex (lower keys base p) r (col, c) = false) ∧
    (∀ k ∈ keys, p.set k.1 = none → ∀ c, c = hasC ∨ c = lacksC →
      colFires cat ex (lower keys base p) r (⟨.req, slot keys k⟩, c) = true ∧
      colHolds cat ex (lower keys base p) r (⟨.req, slot keys k⟩, c) = false) := by
  refine ⟨fun col hcol hn c ha hw hc => ⟨?_, ?_⟩, fun k hk hn c hc => ?_⟩
  · have hs : col.src = .req := by subst hcol; rfl
    exact (null_fires_deny cat ex _ r (col, c) hc).2.1 hs hw hn
  · have hs : col.src = .req := by subst hcol; rfl
    obtain ⟨s, f⟩ := col; simp only at hs; subst hs
    simp only [colHolds, reqCell, hw, ↓reduceIte, hn]
    exact holds_null _ _ (expand_ne_any _ _ ha)
  · have := lower_slot keys base p k hk
    rw [hn] at this
    rcases hc with rfl | rfl <;>
      simp [colFires, colHolds, reqFires, reqCell, hasC, lacksC, this, mem3, fires3, h3, holds, expand, tval]

/-- The anonymous Principal: no actor, no kind, no chain, no token. -/
def anon : Prin := ⟨none, kEmpty, none, none, none⟩

/-- A cell on one of the new sources. -/
def OnSource (keys : List (SetSrc × V)) (col : Col) : Prop :=
  col = tokCol ∨ col = directCol ∨ ∃ k ∈ keys, col = ⟨.req, slot keys k⟩

theorem anon_none (keys : List (SetSrc × V)) (base : Req) (col : Col) (h : OnSource keys col) :
    (lower keys base anon).f col.f = none := by
  rcases h with rfl | rfl | ⟨k, hk, rfl⟩
  · exact lower_tok ..
  · simp [lower, lowerG, directCol, directF, actorF, kindF, tokF, presF, anon, direct]
  · simp only; rw [lower_slot keys base anon k hk]; cases k.1 <;> rfl

/-- Rule: "with no such source for the whole request (anonymous), the cell is FOLDED at compile time": an allow row
with a cell on it is not kept, a deny row with it fires on it, and it gives the compiled answer no atom (as
`actor_unknown_folded` does for `$actor.id`). -/
theorem absent_source_folded (cat : Cat) (keys : List (SetSrc × V)) (base : Req) (x : Row) (p : Col × Cell)
    (hp : p ∈ x.cells) (hs : OnSource keys p.1) (ha : p.2 ≠ .any) (hw : p.2 ≠ .includesActor)
    (hc : cellNonempty (cat.dom p.1) p.2 = true) :
    reqOK cat (lower keys base anon) x = false ∧ reqPartF cat (lower keys base anon) p = true ∧
      atomsOf cat (lower keys base anon) p = [] := by
  have hn := anon_none keys base p.1 hs
  have hr : p.1.src = .req := by rcases hs with h | h | ⟨k, -, h⟩ <;> rw [h] <;> rfl
  obtain ⟨⟨s, f⟩, c⟩ := p
  simp only at hr hn ha hw hc; subst hr
  refine ⟨?_, ?_, rfl⟩
  · rw [Bool.eq_false_iff]; intro h
    have := List.all_eq_true.1 h _ hp
    simp only [reqPart, ↓reduceIte, reqCell, hw, hn] at this
    rw [holds_null _ _ (expand_ne_any _ _ ha)] at this; exact absurd this (by decide)
  · simp only [reqPartF, ↓reduceIte, reqFires, hw, hn]
    exact null_cell_fires _ _ _ hc hw

/-- Rule: "no compiled SQL atom reads a request source": every atom of a compiled `unless A D` comes from a record or
`exists` cell of a live row; the set cells (`has`, `lacks`), `$actor.kind` and `$request.token` are request cells,
judged once in Go. -/
theorem set_cells_request_only (cat : Cat) (T : List Table) (res : Res) (q : Req) (A D : List (List At))
    (h : compile {} cat T res q = some (.unless A D)) :
    ∀ k ∈ A ++ D, ∀ a ∈ k, ∃ m ∈ live {} cat res T, ∃ p ∈ m.2.cells, p.1.src ≠ .req ∧ a ∈ atomsOf cat q p := by
  have key : ∀ L : List (Mode × Row), (∀ m ∈ L, m ∈ live {} cat res T) →
      ∀ k ∈ L.map (fun m => recAtoms cat q m.2), ∀ a ∈ k,
        ∃ m ∈ live {} cat res T, ∃ p ∈ m.2.cells, p.1.src ≠ .req ∧ a ∈ atomsOf cat q p := by
    intro L hL k hk a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
    obtain ⟨p, hp, hpa⟩ := List.mem_flatMap.1 ha
    refine ⟨m, hL m hm, p, hp, fun hr => ?_, hpa⟩
    simp [atomsOf, hr] at hpa
  unfold compile outOf at h
  split_ifs at h <;> cases h
  all_goals first
    | (simp_all; done)
    | (intro k hk
       rcases List.mem_append.1 hk with hk | hk <;> exact key _ (fun m hm => (List.mem_filter.1 hm).1) k hk)

/-! ## kind_closed_domain -/


/-- Rule: "`$request.kind` and `$request.token` are closed domains: `ne` and `not_in` expand over them (`sugar_exact`),
the kind is never NULL (`readKind`), an absent token is (`null_source_fires_deny`); distinct kinds are distinct values". `hk` is the
issuer's guarantee that a present value is in the domain (Kinds World). -/
theorem kind_closed_domain (cat : Cat) (keys : List (SetSrc × V)) (base : Req) (p : Prin) (col : Col) (d : List V)
    (hd : cat.dom col = some d)
    (hk : ∀ y, (lower keys base p).f col.f = some y → y ∈ d) :
    (∀ v, holds (lower keys base p).me (expand (cat.dom col) (.ne v)) ((lower keys base p).f col.f) = true ↔
      (lower keys base p).f col.f ≠ none ∧ (lower keys base p).f col.f ≠ some v) ∧
    (∀ vs, holds (lower keys base p).me (expand (cat.dom col) (.notIn vs)) ((lower keys base p).f col.f) = true ↔
      ∃ y, (lower keys base p).f col.f = some y ∧ y ∉ vs) ∧
    Function.Injective kindV := by
  obtain ⟨-, h1, h2⟩ := sugar_exact (lower keys base p).me d _ hk {} cat .deny col
  refine ⟨fun v => by rw [hd]; exact h1 v, fun vs => by rw [hd]; exact h2 vs, ?_⟩
  intro a b h; cases a <;> cases b <;> simp_all [kindV]

/-- The kinds and tokens as the running catalogue gives them. -/
def catS : Cat := ⟨fun _ => true, fun _ _ => true,
  fun col => if col.f = kindF then some kindDom else if col.f = tokF then some tokDom else none, [sGet, sList, sCreate]⟩

def rqC : Req := { f := fun i => if i = 0 then some sCreate else none }
def prin (id kind : V) (tok : Option V) : Prin := ⟨some id, kind, some [], some [], tok⟩
def newKey (k : Kinds.Kind) : Rec := fun i => if i = 13 then some (kindV k) else none

def rqP : Req := { f := fun i => if i = 0 then some sPay else none }
def rqK : Req := { f := fun i => if i = 0 then some sPay else none }
def kindT : List Table := [{ res := 1, rows := [rPayAny] },
  { res := 1, rows := [{ cells := [(kindCol, .notIn [kindV .person])], eff := .deny }] }]

/-- Non-vacuity and control (the zero kind): "pay is denied to every kind but a person: Mona (person) pays, the bot
(agent) does not, a request whose kind is Go's `""` is `unknown` and does not; a value OUTSIDE the domain (`.str 99`)
escapes the deny row" (so no reader may produce one). -/
theorem empty_kind_escapes :
    ans {} catS kindT 1 noEx (lower [] rqK (prin mona (kindV .person) none)) (ord none) = true ∧
    ans {} catS kindT 1 noEx (lower [] rqK (prin bot (kindV .agent) none)) (ord none) = false ∧
    ans {} catS kindT 1 noEx (lower [] rqK ⟨some bot, kEmpty, some [], some [], none⟩) (ord none) = false ∧
    ans {} catS kindT 1 noEx (lower [] rqK (prin bot (.str 99) none)) (ord none) = true := by
  decide

/-! ## `$actor.present`: the absent actor as a known value -/

/-- Rule: "`$actor.present` tells an ABSENT actor from a present one, and is never NULL": its value is known on every
request (`1` with an actor, `0` without), so `eq 0` holds exactly when the actor is absent and `eq 1` exactly when
present, on allow and deny rows alike (no UNKNOWN); a request cell, so it never reaches SQL
(`set_cells_request_only`). An actor with an id is present whatever its kind. -/
theorem actor_present_exact (keys : List (SetSrc × V)) (base : Req) (p : Prin) (me : Option V) :
    (lower keys base p).f presF = some (bv p.id.isSome) ∧
    (h3 me lacksC ((lower keys base p).f presF) = some true ↔ p.id = none) ∧
    (h3 me hasC ((lower keys base p).f presF) = some true ↔ p.id ≠ none) ∧
    h3 me lacksC ((lower keys base p).f presF) ≠ none ∧ h3 me hasC ((lower keys base p).f presF) ≠ none := by
  have hp : (lower keys base p).f presF = some (bv p.id.isSome) := by
    simp [lower, lowerG, presF, actorF, kindF, tokF]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩ <;> rw [hp] <;> cases p.id <;> simp [h3, hasC, lacksC, tval, bv]

/-- The owner row of `z0/owner-only`: the creator reads its records. -/
def rOwner : Row := { cells := [(cBy, .eq .me)], eff := .allow }
/-- The trial row of `z0/owner-only` (`dev_no_login`): no actor, not anonymous, not a handler's write-back
(`service` with no actor). -/
def rTrial : Row :=
  { cells := [(presCol, lacksC), (cAnon, .eq (.lit (.int 0))), (kindCol, .ne (kindV .service))], eff := .allow }
def ownedT : List Table := [{ res := 1, rows := [rOwner, rTrial] }]
def rqG (anon : Int) : Req := { f := fun i => if i = 0 then some sGet else if i = 1 then some (.int anon) else none }
def noLogin (k : V) : Prin := ⟨none, k, none, none, none⟩

/-- Non-vacuity and control (the trial row): "with no sign-in (`""` read as `unknown`), a request that is not
anonymous and not a write-back reads every record (Clara's, one with no creator); so does an explicit `unknown`; today's
reader (`""` as NULL, eval.go:348) makes `ne service` UNKNOWN and the allow row fails". -/
theorem ex_trial :
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (noLogin kEmpty)) (ord (some clara)) = true ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (noLogin kEmpty)) (ord none) = true ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (noLogin (kindV .unknown))) (ord (some clara)) = true ∧
    ans {} catS ownedT 1 noEx (lowerG todayKind mem3 [] (rqG 0) (noLogin kEmpty)) (ord (some clara)) = false := by
  decide

/-- The "no actor" door written with the earlier cells: `$actor.id = ""` on an allow row. -/
def rTrialId : Row := { cells := [(cWho, .eq (.lit (.str 0))), (cAnon, .eq (.lit (.int 0)))], eff := .allow }

/-- Control: "the trial row is not reached by a present actor: Mona (a person with an id) reads her own order, not
Clara's; the bot with an UNKNOWN kind but an id is present and reads only its own; the anonymous, a handler's
write-back (`service`, no actor) are refused; and with the earlier cells alone the door cannot be written: `$actor.id = ""` is UNKNOWN on an absent
actor, so the allow row never matches". -/
theorem trial_needs_absent :
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (prin mona (kindV .person) none)) (ord (some mona)) = true ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (prin mona (kindV .person) none)) (ord (some clara)) = false ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (prin bot (kindV .unknown) none)) (ord (some clara)) = false ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 1) (noLogin kEmpty)) (ord (some clara)) = false ∧
    ans {} catS ownedT 1 noEx (lower [] (rqG 0) (noLogin (kindV .service))) (ord (some clara)) = false ∧
    ans {} catS [{ res := 1, rows := [rOwner, rTrialId] }] 1 noEx (lower [] (rqG 0) (noLogin kEmpty))
      (ord (some clara)) = false := by
  decide

/-! ## `$actor.via` and the writers -/

/-- Rule: "a request whose `via` chain contains a writer meets the writers set, so the four-eyes deny row fires on an
AI acting through the writer" (`writers_cell_closes_delegate_door`). -/
theorem via_is_the_writer (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (r : Rec) (keys : List (SetSrc × V))
    (base : Req) (p : Prin) (t : Table) (ht : t ∈ T) (hr : t.res = res) (hd : t.disabled = false)
    (hm : t.mode = .enforce) (hx : rOwnW ∈ t.rows) (hp : base.f 0 = some sPay)
    (vs : List V) (hv : p.via = some vs) (w : V) (hw : w ∈ vs) (hW : w ∈ base.writers) :
    ans {} cat T res ex (lower keys base p) r = false := by
  refine (writers_cell_closes_delegate_door cat T res ex _ r t ht hr hd hm hx ?_).1 ?_
  · rw [lower_low keys base p 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp]
  · simp only [meets, List.any_eq_true, decide_eq_true_eq]
    exact ⟨w, by simp [lower, lowerG, hv, hw], by simpa [lower, lowerG] using hW⟩

/-- The BRIDGE (for the lock-out check's `lockout_table`): Kinds' `apart` (by ids, actor and chain) is exactly "the writers row's
`meets` does not hold" on the same ids. -/
theorem apart_eq_not_meets (x w : Approval.Principal) :
    Kinds.apart x w = !meets (x.ids.map V.str) (w.ids.map V.str) := by
  rw [Bool.eq_iff_iff]; simp [Kinds.apart, meets, List.any_eq_true]

/-- Rule: "the lock-out count reads a principal through its chain, as the compiled Rule does": under the four-eyes
meta row (`sep`), a principal is apart from the writer exactly when the writers deny row would not refuse it (its ids
do not meet the writer's), so an AI acting for the writer is never counted as another confirmer
(`Kinds.no_lockout_at_activate` counts `elig`). -/
theorem lockout_counts_via (M : Kinds.MetaRules) (c : Kinds.Cls) (w x : Approval.Principal) (k : Kinds.Kind)
    (pop : Kinds.Pop) (hs : M.sep c = true) :
    Kinds.apart x w = !meets (x.ids.map V.str) (w.ids.map V.str) ∧
    (w.actor ∈ x.chain → (x, k) ∉ Kinds.elig Kinds.fz0 M c w pop) := by
  have hap := apart_eq_not_meets x w
  refine ⟨hap, fun hv hm => ?_⟩
  have := (List.mem_filter.1 hm).2
  simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  have h2 := this.2
  rw [hap] at h2
  simp only [Bool.not_eq_true', meets, List.any_eq_false, decide_eq_false_iff_not] at h2
  exact h2 (.str w.actor) (by simp [Approval.Principal.ids, hv]) (by simp [Approval.Principal.ids])

/-- The lock-out check of a variant that counts principals by actor number only (the AI is "another principal"). -/
def eligA (M : Kinds.MetaRules) (c : Kinds.Cls) (w : Approval.Principal) (pop : Kinds.Pop) : Kinds.Pop :=
  pop.filter fun x => M.allows x.1.actor && x.2.mayDecide && M.canConfirm c x.2 && (!M.sep c || x.1.actor != w.actor)

def satA (M : Kinds.MetaRules) (pop : Kinds.Pop) : Bool :=
  Kinds.allCls.all fun c => pop.any fun w =>
    w.2.mayDecide && decide (max 1 (M.need c) ≤ ((eligA M c w.1 pop).map (·.1.actor)).dedup.length)

/-- One approval by anyone, four-eyes on every class. -/
def mr1 : Kinds.MetaRules := ⟨none, fun _ => 1, fun _ => true, fun _ mv => mv == .approve, fun _ => false⟩
/-- Mona (1) and her AI (7, acting for 1). -/
def popAI : Kinds.Pop := [(⟨1, []⟩, .person), (⟨7, [1]⟩, .agent)]

/-- Control (the lock-out finding): "a check that counts the AI acting for the writer as another principal passes a
version that the compiled Rule locks out": `satA` passes Mona and her AI under four-eyes; the AI's approval of Mona's
change is refused by the writers row (it pays with `rPayAny` alone, not under `fourEyesW`); z0's count fails the
version. -/
theorem via_as_other_principal :
    satA mr1 popAI = true ∧ mr1.sat Kinds.fz0 popAI = false ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }] 1 noEx (rqW sPay (.str 7) [.str 7, .str 1] [.str 1])
      (ord (some clara)) = true ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx (rqW sPay (.str 7) [.str 7, .str 1] [.str 1])
      (ord (some clara)) = false := by
  decide

/-- Control (`via_is_the_writer`): "with the chain dropped from the ids the AI acting for Mona pays her order";
with `ids` the actor and its chain it does not. -/
theorem via_dropped_pays :
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx
      { lower [] { rqP with writers := [mona] } ⟨some bot, kindV .agent, some [mona], none, none⟩ with
        ids := [bot] } (ord (some mona)) = true ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx
      (lower [] { rqP with writers := [mona] } ⟨some bot, kindV .agent, some [mona], none, none⟩)
      (ord (some mona)) = false := by
  decide

def viaKeys : List (SetSrc × V) := [(.via, bot)]
def viaDenyT : List Table := [{ res := 1, rows := [rPayAny] },
  { res := 1, rows := [{ cells := [has viaKeys .via bot], eff := .deny }] }]

/-- Witness and control (a direct actor's chain is KNOWN and empty: Go's `Via` `""` is `[]`): "the deny row
`$actor.via has bot` lets Mona's direct pay through and refuses Mona acting through the bot; read as NULL, her
direct pay is refused". -/
theorem direct_via_empty :
    ans {} catAll viaDenyT 1 noEx (lower viaKeys rqP (prin mona (kindV .person) none)) (ord (some clara)) = true ∧
    ans {} catAll viaDenyT 1 noEx (lower viaKeys rqP ⟨some mona, kindV .person, some [bot], some [], none⟩)
      (ord (some clara)) = false ∧
    ans {} catAll viaDenyT 1 noEx (lower viaKeys rqP ⟨some mona, kindV .person, none, some [], none⟩)
      (ord (some clara)) = false := by
  decide

/-- Non-vacuity of the lock-out count: with Clara (2) present, Mona's change has a confirmer apart from her and her
AI: z0's check passes. -/
theorem ex_lockout : mr1.sat Kinds.fz0 ((⟨2, []⟩, .person) :: popAI) = true := by decide

/-! ## The instances: `z0/keys` -/

def keysRes : Res := 5
/-- The new key's declared kind (a record field of the create). -/
def cKeyKind : Col := ⟨.own, 13⟩

def rPersonMint : Row :=
  { cells := [(cAct, .eq (.lit sCreate)), (kindCol, .eq (.lit (kindV .person))), (tokCol, .eq (.lit tAccess))],
    eff := .allow }
def rAgentMint : Row := { cells := [(cAct, .eq (.lit sCreate)), (kindCol, .eq (.lit (kindV .agent)))], eff := .allow }
def rNoPersonKey : Row := { cells := [(cAct, .eq (.lit sCreate)), (cKeyKind, .eq (.lit (kindV .person)))], eff := .deny }

/-- The `z0/keys` rows; `agents` is the template's parameter. -/
def keysT (agents : Bool) : List Table :=
  [{ res := keysRes, rows := rPersonMint :: (if agents then [rAgentMint] else []) },
   { res := keysRes, rows := [rNoPersonKey] }]

/-- Rule: "under the `z0/keys` rows a create on `api_keys` is allowed only to a person's access token, or to an agent
when the template allows agents; and never for a key declared `person`" (the rows' side of
`person_mints_person_key` and `service_mints_agent_key`: a service, a person's key or session are refused; with
`agents` an agent mints under any token, and `mint_never_above_minter` bounds what it mints). -/
theorem keys_mint_rows (agents : Bool) (cat : Cat) (ex : Ex) (keys : List (SetSrc × V)) (base : Req) (p : Prin)
    (r : Rec) (hc : base.f 0 = some sCreate)
    (h : ans {} cat (keysT agents) keysRes ex (lower keys base p) r = true) :
    ((readKind p.kind = kindV .person ∧ p.token = some tAccess) ∨ (agents = true ∧ readKind p.kind = kindV .agent)) ∧
      ∃ y, r 13 = some y ∧ y ≠ kindV .person := by
  obtain ⟨-, ⟨t, ht, hres, -, x, hx, hxe, -, -, hcells⟩, hn⟩ := (ans_iff _ _ _ _ _ _).1 h
  have hk := lower_kind keys base p
  have hto := lower_tok keys base p
  have h0 : (lower keys base p).f 0 = some sCreate := by
    rw [lower_low keys base p 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc]
  refine ⟨?_, ?_⟩
  · simp only [keysT, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have a1 := hcells (kindCol, .eq (.lit (kindV .person))) (by simp [rPersonMint])
        have a2 := hcells (tokCol, .eq (.lit tAccess)) (by simp [rPersonMint])
        simp [colHolds, reqCell, expand, holds, tval, kindCol, tokCol, hk, hto] at a1 a2
        exact .inl ⟨a1, a2⟩
      · cases agents <;> simp at hx
        subst hx
        have a1 := hcells (kindCol, .eq (.lit (kindV .agent))) (by simp [rAgentMint])
        simp [colHolds, reqCell, expand, holds, tval, kindCol, hk] at a1
        exact .inr ⟨rfl, a1⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; subst hx; simp [rNoPersonKey] at hxe
  · by_contra hne
    apply hn
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rNoPersonKey, List.mem_cons_self, rfl, rfl,
      rfl, ?_⟩
    intro q hq
    simp only [rNoPersonKey, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · simp [colFires, reqFires, cAct, expand, fires3, h3, tval, h0]
    · cases hr : r 13 with
      | none => simp [colFires, cKeyKind, expand, fires3, h3, tval, hr]
      | some y =>
        have : y = kindV .person := by by_contra hy; exact hne ⟨y, hr, hy⟩
        simp [colFires, cKeyKind, expand, fires3, h3, tval, hr, this]

/-- Non-vacuity: Ana's access token mints an agent key; with agents allowed, her agent mints one; refused: her session
token, her key, a service, an agent when the template keeps agents out, a key declared person. -/
theorem ex_keys :
    ans {} catS (keysT false) keysRes noEx (lower [] rqC (prin mona (kindV .person) (some tAccess))) (newKey .agent) = true ∧
    ans {} catS (keysT true) keysRes noEx (lower [] rqC (prin bot (kindV .agent) (some tOauth))) (newKey .agent) = true ∧
    ans {} catS (keysT true) keysRes noEx (lower [] rqC (prin mona (kindV .person) (some tSession))) (newKey .agent) = false ∧
    ans {} catS (keysT true) keysRes noEx (lower [] rqC (prin mona (kindV .person) (some tKey))) (newKey .agent) = false ∧
    ans {} catS (keysT true) keysRes noEx (lower [] rqC (prin bot (kindV .service) (some tKey))) (newKey .service) = false ∧
    ans {} catS (keysT false) keysRes noEx (lower [] rqC (prin bot (kindV .agent) (some tOauth))) (newKey .agent) = false ∧
    ans {} catS (keysT true) keysRes noEx (lower [] rqC (prin mona (kindV .person) (some tAccess))) (newKey .person) = false := by
  decide

/-- The person row without its token cell. -/
def rPersonMintAny : Row := { cells := [(cAct, .eq (.lit sCreate)), (kindCol, .eq (.lit (kindV .person)))], eff := .allow }

/-- Control: "without the token cell a person's KEY mints keys": the person row on `$actor.kind` alone allows a create
under Ana's key token; z0's rows refuse it. -/
theorem mint_without_token_cell :
    ans {} catS [{ res := keysRes, rows := [rPersonMintAny] }, { res := keysRes, rows := [rNoPersonKey] }] keysRes noEx
      (lower [] rqC (prin mona (kindV .person) (some tKey))) (newKey .agent) = true ∧
    ans {} catS (keysT false) keysRes noEx (lower [] rqC (prin mona (kindV .person) (some tKey))) (newKey .agent) = false := by
  decide

/-! ## The mint over the rows: Kinds' issuer with the rows' answer in place of its `minter` row -/

/-- A token of the issuer: Kinds' token row and its scopes. -/
structure RT where
  t : Kinds.Tok
  sc : List V
  deriving DecidableEq

abbrev RS := List RT

/-- Kinds' issuer events, with the scopes a new token asks for. -/
inductive REv
  | login (a : Nat) (sc : List V)
  | consent (i c : Nat) (sc : List V)
  | mint (i : Nat) (k : Kinds.Kind) (c : Nat) (sc : List V)
  | refresh (i : Nat)
  | delegate (i : Nat) (k : Kinds.Kind) (c : Nat) (sc : List V)
  | run (i c : Nat)

def sub (a b : List V) : Bool := a.all fun v => decide (v ∈ b)

/-- Kinds' `tstep` (`tz0`) where a mint is allowed by the ROWS (`rows`: ANY function of the store, the minting token,
the kind and scopes asked; the answer of any policy document, `z0/keys` or none) AND, when `chk` (z0: on), the two
CODE checks: the key's kind (as claimed) never above the minter's, its scopes within the minter's. A key names the
minter's person (`of`: the minter itself when a person, else the minter's person). Consent and delegation take
scopes within their parent's; refresh and a flow run keep them. -/
def rstep (rows : RS → Nat → Kinds.Kind → List V → Bool) (chk : Bool) (s : RS) : REv → Option RS
  | .login a sc => some (s ++ [⟨⟨.person, none, .login, a, none⟩, sc⟩])
  | .consent i c sc => (s[i]?).bind fun x =>
      if x.t.kind = .person ∧ sub sc x.sc = true then
        some (s ++ [⟨⟨.agent, some i, .consent, c, some x.t.actor⟩, sc⟩]) else none
  | .mint i k c sc => (s[i]?).bind fun x =>
      if rows s i k sc = true ∧ (chk = false ∨ ((Kinds.claim Kinds.tz0 k).rank ≤ x.t.kind.rank ∧ sub sc x.sc = true))
      then some (s ++ [⟨⟨Kinds.claim Kinds.tz0 k, some i, .mint, c,
        if x.t.kind = .person then some x.t.actor else x.t.of⟩, sc⟩]) else none
  | .refresh i => (s[i]?).map fun x => s ++ [⟨{ x.t with parent := some i, how := .refresh }, x.sc⟩]
  | .delegate i k c sc => (s[i]?).bind fun x =>
      if sub sc x.sc = true then
        some (s ++ [⟨⟨Kinds.meet (Kinds.claim Kinds.tz0 k) x.t.kind, some i, .delegate, c, x.t.of⟩, sc⟩]) else none
  | .run i c => (s[i]?).map fun x => s ++ [⟨⟨Kinds.meet .service x.t.kind, some i, .run, c, none⟩, x.sc⟩]

def rrun (rows : RS → Nat → Kinds.Kind → List V → Bool) (chk : Bool) : RS → List REv → Option RS
  | s, [] => some s
  | s, e :: es => (rstep rows chk s e).bind fun s' => rrun rows chk s' es

/-- `j` is `i` or an ancestor of `i`. -/
inductive RAnc (s : RS) : Nat → Nat → Prop
  | refl (i : Nat) : RAnc s i i
  | up {i j k : Nat} {x : RT} : s[i]? = some x → x.t.parent = some j → RAnc s j k → RAnc s i k

/-- Every token is at most its parent: kind rank and scopes. -/
def RInv (s : RS) : Prop := ∀ (i : Nat) (x : RT), s[i]? = some x → ∀ j, x.t.parent = some j →
  ∃ u : RT, s[j]? = some u ∧ x.t.kind.rank ≤ u.t.kind.rank ∧ ∀ v ∈ x.sc, v ∈ u.sc

theorem rget_append {s : RS} {i : Nat} {x : RT} (y : RT) (h : s[i]? = some x) : (s ++ [y])[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem rinv_append {s : RS} (h : RInv s) (y : RT)
    (hy : ∀ j, y.t.parent = some j → ∃ u : RT, s[j]? = some u ∧ y.t.kind.rank ≤ u.t.kind.rank ∧ ∀ v ∈ y.sc, v ∈ u.sc) :
    RInv (s ++ [y]) := by
  intro i x hi j hj
  rcases Nat.lt_or_ge i s.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi
    obtain ⟨u, hu, h1, h2⟩ := h i x hi j hj; exact ⟨u, rget_append y hu, h1, h2⟩
  · rw [List.getElem?_append_right hl] at hi
    cases hh : i - s.length with
    | zero =>
      rw [hh] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      obtain ⟨u, hu, h1, h2⟩ := hy j hj; exact ⟨u, rget_append _ hu, h1, h2⟩
    | succ n => rw [hh] at hi; simp at hi

theorem sub_mem {a b : List V} (h : sub a b = true) : ∀ v ∈ a, v ∈ b := by
  simpa [sub] using h

theorem rinv_step (rows : RS → Nat → Kinds.Kind → List V → Bool) {s s' : RS} (h : RInv s) (e : REv)
    (hs : rstep rows true s e = some s') : RInv s' := by
  cases e with
  | login a sc => cases hs; exact rinv_append h _ (by simp)
  | consent i c sc =>
    simp only [rstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some x =>
      simp only [hi, Option.bind_some] at hs; split_ifs at hs with hk; cases hs
      refine rinv_append h _ fun j hj => ?_
      simp only [Option.some.injEq] at hj; subst hj
      exact ⟨x, hi, by simp [hk.1, Kinds.Kind.rank], sub_mem hk.2⟩
  | mint i k c sc =>
    simp only [rstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some x =>
      simp only [hi, Option.bind_some] at hs
      split at hs
      · rename_i hk; cases hs
        obtain ⟨-, hc | ⟨hr, hsc⟩⟩ := hk
        · exact absurd hc (by decide)
        refine rinv_append h _ fun j hj => ?_
        simp only [Option.some.injEq] at hj; subst hj
        exact ⟨x, hi, hr, sub_mem hsc⟩
      · cases hs
  | refresh i =>
    simp only [rstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some x =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      refine rinv_append h _ fun j hj => ?_
      simp only [Option.some.injEq] at hj; subst hj
      exact ⟨x, hi, le_rfl, fun v hv => hv⟩
  | delegate i k c sc =>
    simp only [rstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some x =>
      simp only [hi, Option.bind_some] at hs; split_ifs at hs with hk; cases hs
      refine rinv_append h _ fun j hj => ?_
      simp only [Option.some.injEq] at hj; subst hj
      exact ⟨x, hi, Kinds.meet_le _ _, sub_mem hk⟩
  | run i c =>
    simp only [rstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some x =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      refine rinv_append h _ fun j hj => ?_
      simp only [Option.some.injEq] at hj; subst hj
      exact ⟨x, hi, Kinds.meet_le _ _, fun v hv => hv⟩

theorem rinv_run (rows : RS → Nat → Kinds.Kind → List V → Bool) :
    ∀ (es : List REv) (s s' : RS), RInv s → rrun rows true s es = some s' → RInv s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [rrun] at hr
    cases hs : rstep rows true s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (rinv_step rows h e hs) hr

theorem ranc_le {s : RS} (h : RInv s) {i j : Nat} (ha : RAnc s i j) :
    ∀ x y, s[i]? = some x → s[j]? = some y → x.t.kind.rank ≤ y.t.kind.rank ∧ ∀ v ∈ x.sc, v ∈ y.sc := by
  induction ha with
  | refl i => intro x y h1 h2; rw [h1] at h2; cases h2; exact ⟨le_rfl, fun v hv => hv⟩
  | up hi hp _ ih =>
    intro x y h1 h2
    rw [hi] at h1; cases h1
    obtain ⟨u, hu, hr, hs⟩ := h _ _ hi _ hp
    obtain ⟨hr', hs'⟩ := ih u y hu h2
    exact ⟨hr.trans hr', fun v hv => hs' v (hs v hv)⟩

/-- Rule (an AI MAY mint a narrower key within its own scopes, with its chain recorded, and NEVER a key of a
higher kind than itself): "for EVERY policy document, a key never rises above its minter": whatever the rows answer
(`rows` any function; `z0/keys`, a document that lets an agent mint ANY key, or none), in every store the issuer
reaches from the empty one, along every chain of derivations (a mint, a key's own mint, a refresh, a delegation, a
flow) a token's kind rank and scopes are within its ancestor's, so a token with a non-person ancestor is not a person.
This is `Kinds.kind_narrowing_only` re-proved over the rows' world, scopes added; the rows only gate, the two code
checks carry it. -/
theorem mint_never_above_minter (rows : RS → Nat → Kinds.Kind → List V → Bool) (es : List REv) (s : RS)
    (h : rrun rows true [] es = some s) (i j : Nat) (x y : RT) (ha : RAnc s i j) (hi : s[i]? = some x)
    (hj : s[j]? = some y) :
    x.t.kind.rank ≤ y.t.kind.rank ∧ (∀ v ∈ x.sc, v ∈ y.sc) ∧ (y.t.kind ≠ .person → x.t.kind ≠ .person) := by
  obtain ⟨hr, hs⟩ := ranc_le (rinv_run rows es [] s (fun _ _ h => by simp at h) h) ha x y hi hj
  exact ⟨hr, hs, fun hn => Kinds.rank_lt_person.1 (lt_of_le_of_lt hr (Kinds.rank_lt_person.2 hn))⟩

def allRows : RS → Nat → Kinds.Kind → List V → Bool := fun _ _ _ _ => true
def sA : V := .str 60
def sB : V := .str 61

/-- Witness (rows that allow every mint): Ana (1) logs in with scopes `a, b`; her MCP client (7) consents with `a, b`;
the agent mints an agent key (8) with `a` alone, naming Ana; it asks a person key or scope `c`: refused. -/
theorem ex_agent_mints :
    (rrun allRows true [] [.login 1 [sA, sB], .consent 0 7 [sA, sB], .mint 1 .agent 8 [sA]]).map
      (List.map fun x => (x.t.kind, x.t.of, x.sc)) =
      some [(.person, none, [sA, sB]), (.agent, some 1, [sA, sB]), (.agent, some 1, [sA])] ∧
    rrun allRows true [] [.login 1 [sA, sB], .consent 0 7 [sA, sB], .mint 1 .person 8 [sA]] = none ∧
    rrun allRows true [] [.login 1 [sA, sB], .consent 0 7 [sA], .mint 1 .agent 8 [sA, sB]] = none := by
  decide

/-- Control (the code checks dropped, rows that allow every mint): "a service (a flow run of Ana's session) mints a
person key with scopes beyond its own": the key is a person under a service, above its parent
(`mint_never_above_minter` fails). -/
theorem rows_widen_attenuation :
    (rrun allRows false [] [.login 1 [sA], .run 0 9, .mint 1 .person 8 [sA, sB]]).map
      (List.map fun x => (x.t.kind, x.t.parent, x.sc)) =
      some [(.person, none, [sA]), (.service, some 0, [sA]), (.person, some 1, [sA, sB])] ∧
    rrun allRows true [] [.login 1 [sA], .run 0 9, .mint 1 .person 8 [sA, sB]] = none := by
  decide

/-! ## The instances: the reveal of a Redacted setting (`z0/settings-approval`) -/

def setRes : Res := 6
def cRedacted : Col := ⟨.own, 14⟩
def sHistory : V := .str 9
def sExpand : V := .str 10
def sReveal : V := .str 60
def reads : List V := [sGet, sList, sHistory, sExpand]
def revealKeys : List (SetSrc × V) := [(.scopes, sReveal)]
def rRead : Row := { cells := [(cAct, .isIn reads)], eff := .allow }
def rHide : Row := { cells := [(cRedacted, .eq (.lit (.int 1))), lacks revealKeys .scopes sReveal], eff := .deny }
def settingsT : List Table := [{ res := setRes, rows := [rRead] }, { res := setRes, rows := [rHide] }]

/-- Rule: "a Redacted setting is hidden from a reader whose token lacks `settings:reveal`, or who has no token, on
get, list, history and expansion alike": one deny row, no action cell, so every action of the one Rule. -/
theorem reveal_rows (cat : Cat) (T : List Table) (t : Table) (ht : t ∈ T) (hres : t.res = setRes)
    (hd : t.disabled = false) (hm : t.mode = .enforce) (hx : rHide ∈ t.rows) (ex : Ex) (base : Req) (p : Prin)
    (r : Rec) (hr : r 14 = some (.int 1)) (hs : ∀ l, p.scopes = some l → sReveal ∉ l) :
    ans {} cat T setRes ex (lower revealKeys base p) r = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨-, -, hn⟩ := (ans_iff _ _ _ _ _ _).1 h
  apply hn
  refine ⟨t, ht, hres, hd, hm, rHide, hx, rfl, rfl, rfl, ?_⟩
  have hsl := lower_slot revealKeys base p (.scopes, sReveal) List.mem_cons_self
  intro q hq
  simp only [rHide, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · simp [colFires, cRedacted, expand, fires3, h3, tval, hr]
  · simp only [lacks, colFires, reqFires, lacksC, reduceCtorEq, ↓reduceIte, hsl]
    cases hp : p.scopes with
    | none => simp [Prin.set, hp, mem3, expand, fires3, h3, tval]
    | some l => simp [Prin.set, hp, mem3, expand, fires3, h3, tval, bv, hs l hp]

def rqR (act : V) : Req := { f := fun i => if i = 0 then some act else none }
def setting (red : Bool) : Rec := fun i => if i = 14 then some (bv red) else none
def scp (l : Option (List V)) : Prin := ⟨some mona, kindV .person, some [], l, some tAccess⟩

/-- Non-vacuity: with `settings:reveal` Mona gets and lists a Redacted setting; without it she reads an ordinary one,
not the Redacted one, on get, list, history and expansion; with no token she does not read it. -/
theorem ex_reveal :
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sGet) (scp (some [sReveal]))) (setting true) = true ∧
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sList) (scp (some [sReveal]))) (setting true) = true ∧
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sGet) (scp (some []))) (setting false) = true ∧
    reads.all (fun a => !ans {} catS settingsT setRes noEx (lower revealKeys (rqR a) (scp (some [])))
      (setting true)) = true ∧
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sGet) (scp none)) (setting true) = false := by
  decide

/-- Rule: "DROPPING the reveal row is a WIDENING": every answer of a document with the row is an answer without it
(`deny_antitone`), and a later version whose rows differ from the head's other than by turning rows on is classed
`widens` by the engine (`Kinds.Change.cls`), never `ordinary` or `narrows`: the meta rows judge it as a widening.
Witness: without the row a token with no scopes reads a Redacted setting. -/
theorem drop_reveal_widens (cat : Cat) (T₁ T₂ : List Table) (t : Table) (q : Req) (ex : Ex) (r : Rec)
    (D : Kinds.Doc) (c : Kinds.Change) (hmr : c.mr = none) (hl : c.rows.length ≠ D.rows.length) :
    (ans {} cat (T₁ ++ { t with rows := rHide :: t.rows } :: T₂) setRes ex q r = true →
      ans {} cat (T₁ ++ t :: T₂) setRes ex q r = true) ∧ c.cls D = .widens ∧
    ans {} catS [{ res := setRes, rows := [rRead] }] setRes noEx
      (lower revealKeys (rqR sGet) (scp (some []))) (setting true) = true := by
  refine ⟨deny_antitone cat setRes T₁ T₂ t rHide rfl q ex r, ?_, by decide⟩
  have hne : c.rows ≠ D.rows := fun h => hl (by rw [h])
  simp [Kinds.Change.cls, hmr, hne, Kinds.narrowsTo, hl]
  intro h; exact absurd h.symm hl

/-- The reveal written as an allow row. -/
def rRevealAllow : Row :=
  { cells := [(cAct, .isIn reads), (cRedacted, .eq (.lit (.int 1))), has revealKeys .scopes sReveal], eff := .allow }

/-- Control: "the reveal written as an allow row lets a token with no scopes read a Redacted setting": the readers'
allow row admits it whatever the reveal row says (allow rows are an OR); z0's deny row refuses it. -/
theorem reveal_on_allow_only :
    ans {} catS [{ res := setRes, rows := [rRead, rRevealAllow] }] setRes noEx
      (lower revealKeys (rqR sGet) (scp none)) (setting true) = true ∧
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sGet) (scp none)) (setting true) = false := by
  decide

/-! ## The absent set against the empty set: two controls -/

def sReadonly : V := .str 61
def roKeys : List (SetSrc × V) := [(.scopes, sReadonly)]
/-- A write refused to a read-only token. -/
def rRO : Row := { cells := [has roKeys .scopes sReadonly], eff := .deny }
def roT : List Table := [{ res := 1, rows := [rPayAny] }, { res := 1, rows := [rRO] }]

/-- Absent read as empty. -/
def memEmpty (S : Option (List V)) (x : V) : Option V := some (bv (decide (x ∈ S.getD [])))
/-- An empty set read as absent. -/
def memNull (S : Option (List V)) (x : V) : Option V :=
  match S with
  | some [] => none
  | _ => mem3 S x

/-- Control: "an absent scope set read as empty lets a request with no token past the deny row `has readonly`"; z0
reads it as NULL and the row fires. -/
theorem absent_scopes_as_empty :
    ans {} catAll roT 1 noEx (lowerG (fun v => some (readKind v)) memEmpty roKeys rqP (scp none)) (ord (some clara)) = true ∧
    ans {} catAll roT 1 noEx (lower roKeys rqP (scp none)) (ord (some clara)) = false := by
  decide

/-- Control: "an empty scope set read as NULL refuses every request with an empty grant": the token with no scopes is
refused by `has readonly`; z0 lets it pay; both let a token with another scope pay and refuse a read-only one. -/
theorem empty_scopes_as_null :
    ans {} catAll roT 1 noEx (lowerG (fun v => some (readKind v)) memNull roKeys rqP (scp (some []))) (ord (some clara)) = false ∧
    ans {} catAll roT 1 noEx (lower roKeys rqP (scp (some []))) (ord (some clara)) = true ∧
    ans {} catAll roT 1 noEx (lower roKeys rqP (scp (some [sReveal]))) (ord (some clara)) = true ∧
    ans {} catAll roT 1 noEx (lower roKeys rqP (scp (some [sReadonly]))) (ord (some clara)) = false := by
  decide

/-- Control (`set_cells_request_only`): "the `has readonly` cell put on a RECORD column reads a field no record has
(NULL) and fires on every record: a token with no scopes is refused"; on the request it pays. -/
theorem set_cell_as_record_column :
    ans {} catAll [{ res := 1, rows := [rPayAny] }, { res := 1, rows :=
      [{ cells := [(⟨.own, slot roKeys (.scopes, sReadonly)⟩, hasC)], eff := .deny }] }] 1 noEx
      (lower roKeys rqP (scp (some []))) (ord (some clara)) = false ∧
    ans {} catAll roT 1 noEx (lower roKeys rqP (scp (some []))) (ord (some clara)) = true := by
  decide

/-! ## The instances: a login's scopes as grant rows -/

/-- A row of a `scopes` table: request cells, and the scopes it outputs. -/
structure GRow where
  cells : List (Col × Cell)
  out : List V

def gHolds (cat : Cat) (q : Req) (x : GRow) : Bool := x.cells.all (reqCell cat q)

/-- The combine `union`: the scopes of every row that matches. -/
def granted (cat : Cat) (q : Req) (G : List GRow) : List V := (G.filter (gHolds cat q)).flatMap GRow.out

/-- Rule: "the scopes a login carries are the union of the outputs of the grant rows matching the principal; the
order of the rows means nothing". -/
theorem login_grant_rows (cat : Cat) (q : Req) (G G' : List GRow) (hp : G.Perm G') :
    (∀ s, s ∈ granted cat q G ↔ ∃ x ∈ G, gHolds cat q x = true ∧ s ∈ x.out) ∧
    ∀ s, s ∈ granted cat q G ↔ s ∈ granted cat q G' := by
  refine ⟨fun s => ?_, fun s => ((hp.filter _).flatMap_right _).mem_iff⟩
  simp [granted, List.mem_flatMap, List.mem_filter, and_assoc]

/-- The default rows: a person gets every scope of the app. -/
def defaultGrants (app : List V) : List GRow := [{ cells := [(kindCol, .eq (.lit (kindV .person)))], out := app }]

/-- Rule: "the default rows give a person every scope of the app (today's behaviour), and another kind none". -/
theorem default_grants_today (cat : Cat) (keys : List (SetSrc × V)) (base : Req) (p : Prin) (app : List V) :
    (readKind p.kind = kindV .person → granted cat (lower keys base p) (defaultGrants app) = app) ∧
    (readKind p.kind ≠ kindV .person → granted cat (lower keys base p) (defaultGrants app) = []) := by
  have hk := lower_kind keys base p
  constructor <;> intro h <;>
    simp [granted, defaultGrants, gHolds, reqCell, expand, holds, tval, kindCol, hk, h]

/-- Non-vacuity: Mona (person) gets both scopes of the app; the bot (agent) none. -/
theorem ex_default_grants :
    granted catS (lower [] rqC (scp none)) (defaultGrants [.str 60, .str 61]) = [.str 60, .str 61] ∧
    granted catS (lower [] rqC (prin bot (kindV .agent) none)) (defaultGrants [.str 60, .str 61]) = [] := by
  decide

def gMonaPerson : GRow := { cells := [(kindCol, .eq (.lit (kindV .person))), (cWho, .eq (.lit mona))], out := [sA] }

/-- Non-vacuity (a grant row's cells are an AND): Mona, a person, gets `a`; Clara, a person, does not. -/
theorem ex_grant_two_cells :
    granted catS (lower [] rqC (prin mona (kindV .person) none)) [gMonaPerson] = [sA] ∧
    granted catS (lower [] rqC (prin clara (kindV .person) none)) [gMonaPerson] = [] := by
  decide

/-- The combine `first`: the outputs of the first row that matches. -/
def firstGrant (cat : Cat) (q : Req) (G : List GRow) : List V := ((G.find? (gHolds cat q)).map GRow.out).getD []

def gPerson : GRow := { cells := [(kindCol, .eq (.lit (kindV .person)))], out := [.str 60] }
def gMona : GRow := { cells := [(cWho, .eq (.lit mona))], out := [.str 61] }

/-- Control: "a first-hit combine reads the order": Mona gets `reveal` or `readonly` as the two rows swap; the union
gives her both either way. -/
theorem grants_first_hit :
    firstGrant catS (lower [] rqC (scp none)) [gPerson, gMona] = [.str 60] ∧
    firstGrant catS (lower [] rqC (scp none)) [gMona, gPerson] = [.str 61] ∧
    granted catS (lower [] rqC (scp none)) [gPerson, gMona] = [.str 60, .str 61] ∧
    granted catS (lower [] rqC (scp none)) [gMona, gPerson] = [.str 61, .str 60] := by
  decide

/-! ## check_domains_cover -/

/-- A set cut to the kept values, plus `other` when something was dropped (a co-finite domain). -/
def projL (keep : V → Bool) (other : V) (l : List V) : List V :=
  l.filter keep ++ (if l.all keep then [] else [other])

theorem projL_mem (keep : V → Bool) (other : V) (l : List V) (ho : keep other = false) (x : V) (hx : keep x = true) :
    x ∈ projL keep other l ↔ x ∈ l := by
  have : x ≠ other := fun h => by subst h; simp_all
  unfold projL; split <;> simp [List.mem_filter, hx, this]

theorem projL_nil (keep : V → Bool) (other : V) (l : List V) : projL keep other l = [] ↔ l = [] := by
  unfold projL
  split
  · rename_i h
    rw [List.filter_eq_self.2 (by simpa using h)]; simp
  · rename_i h; constructor
    · simp
    · rintro rfl; simp at h

/-- The search's domain of the new sources: scopes cut to the catalogue's (the document's) plus `other`; the chain cut
to the document's ids and the writers plus `other`. -/
def keepS (keys : List (SetSrc × V)) (v : V) : Bool := decide ((SetSrc.scopes, v) ∈ keys)
def keepV (keys : List (SetSrc × V)) (W : List V) (v : V) : Bool := decide ((SetSrc.via, v) ∈ keys) || decide (v ∈ W)

def proj (keys : List (SetSrc × V)) (W : List V) (other : V) (p : Prin) : Prin :=
  { p with scopes := p.scopes.map (projL (keepS keys) other), via := p.via.map (projL (keepV keys W) other) }

theorem meets_projL (keep : V → Bool) (other : V) (a l W : List V) (ho : keep other = false)
    (hk : ∀ w ∈ W, keep w = true) : meets (a ++ projL keep other l) W = meets (a ++ l) W := by
  rw [Bool.eq_iff_iff]
  simp only [meets, List.any_append, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x, hx, hw⟩; exact ⟨x, (projL_mem keep other l ho x (hk x hw)).1 hx, hw⟩
  · rintro ⟨x, hx, hw⟩; exact ⟨x, (projL_mem keep other l ho x (hk x hw)).2 hx, hw⟩

def InDom (keys : List (SetSrc × V)) (W : List V) (other : V) (p : Prin) : Prop :=
  (∀ l, p.scopes = some l → ∀ v ∈ l, (SetSrc.scopes, v) ∈ keys ∨ v = other) ∧
  (∀ l, p.via = some l → ∀ v ∈ l, (SetSrc.via, v) ∈ keys ∨ v ∈ W ∨ v = other)

theorem admits_congr (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (r : Rec) (q q' : Req) (hf : q.f = q'.f)
    (hc : q.chg = q'.chg) (hw : q.writers = q'.writers) (hm : meets q.ids q.writers = meets q'.ids q'.writers)
    (he : q.ids.isEmpty = q'.ids.isEmpty) : admits cat T res ex q r ↔ admits cat T res ex q' r := by
  have h1 : ∀ p, colHolds cat ex q r p = colHolds cat ex q' r p := by
    rintro ⟨⟨s, f⟩, c⟩; cases s <;> simp [colHolds, reqCell, Req.me, hf, hm]
  have h2 : ∀ p, colFires cat ex q r p = colFires cat ex q' r p := by
    have hm' := hm; rw [hw] at hm'
    rintro ⟨⟨s, f⟩, c⟩; cases s <;> simp [colFires, reqFires, Req.me, hf, hm', he, hw]
  have h3' : ∀ x, fieldsOK q x = fieldsOK q' x := by intro x; simp [fieldsOK, hc]
  simp only [admits, allowP, denyP, h1, h2, h3']

/-- Rule: "E2's search enumerates the new sources over finite domains": whenever two versions differ on some request,
they differ on one whose scopes are the catalogue's plus one `other`, whose chain is the document's ids and the
writers plus `other`, with the same actor, kind and token (closed domains, NULL included). -/
theorem check_domains_cover (cat : Cat) (T T' : List Table) (res : Res) (ex : Ex) (keys : List (SetSrc × V))
    (base : Req) (other : V) (p : Prin) (r : Rec) (ho : ∀ s, (s, other) ∉ keys) (hW : other ∉ base.writers)
    (h : ans {} cat T res ex (lower keys base p) r ≠ ans {} cat T' res ex (lower keys base p) r) :
    ∃ p', InDom keys base.writers other p' ∧ p'.id = p.id ∧ p'.kind = p.kind ∧ p'.token = p.token ∧
      ans {} cat T res ex (lower keys base p') r ≠ ans {} cat T' res ex (lower keys base p') r := by
  have hks : keepS keys other = false := by simp [keepS, ho]
  have hkv : keepV keys base.writers other = false := by simp [keepV, ho, hW]
  have hf : (lower keys base (proj keys base.writers other p)).f = (lower keys base p).f := by
    funext i
    simp only [lower, lowerG]
    split_ifs with h1 h2 h3 h5 h6 h4
    · rfl
    · rfl
    · rfl
    · rfl
    · have hv : (p.via.map (projL (keepV keys base.writers) other) = some []) ↔ p.via = some [] := by
        cases p.via <;> simp [projL_nil]
      simp only [direct, proj, hv, login]
    · cases hk : keys[i - 100]? with
      | none => rfl
      | some k =>
        have hm : k ∈ keys := List.mem_of_getElem? hk
        obtain ⟨s, x⟩ := k
        cases s
        · simp only [Option.bind_some, Prin.set, proj, mem3]
          cases p.scopes with
          | none => rfl
          | some l => simp [projL_mem (keepS keys) other l hks x (by simp [keepS, hm])]
        · simp only [Option.bind_some, Prin.set, proj, mem3]
          cases p.via with
          | none => rfl
          | some l => simp [projL_mem (keepV keys base.writers) other l hkv x (by simp [keepV, hm])]
    · rfl
  have key : ∀ U, ans {} cat U res ex (lower keys base (proj keys base.writers other p)) r =
      ans {} cat U res ex (lower keys base p) r := by
    intro U
    rw [Bool.eq_iff_iff, ans_iff, ans_iff]
    refine and_congr_right fun _ => admits_congr cat U res ex r _ _ hf rfl rfl ?_ ?_
    · change meets (p.id.toList ++ (p.via.map (projL (keepV keys base.writers) other)).getD []) base.writers =
        meets (p.id.toList ++ p.via.getD []) base.writers
      cases p.via with
      | none => rfl
      | some l =>
        exact meets_projL _ other _ l _ hkv (fun w hw => by simp [keepV, hw])
    · change (p.id.toList ++ (p.via.map (projL (keepV keys base.writers) other)).getD []).isEmpty =
        (p.id.toList ++ p.via.getD []).isEmpty
      cases p.via with
      | none => rfl
      | some l =>
        rw [Bool.eq_iff_iff]; simp [List.isEmpty_iff, projL_nil]
  refine ⟨proj keys base.writers other p, ⟨fun l hl v hv => ?_, fun l hl v hv => ?_⟩, rfl, rfl, rfl, by
    rw [key, key]; exact h⟩
  · simp only [proj, Option.map_eq_some_iff] at hl
    obtain ⟨l0, -, rfl⟩ := hl
    unfold projL at hv; split at hv <;> simp_all [List.mem_filter, keepS]
    all_goals tauto
  · simp only [proj, Option.map_eq_some_iff] at hl
    obtain ⟨l0, -, rfl⟩ := hl
    unfold projL at hv; split at hv <;> simp_all [List.mem_filter, keepV]
    all_goals tauto

/-- Control (`check_domains_cover`): "a cut of the chain that keeps the document's ids but drops the writers changes
the answer": the bot acting for Mona is refused her order; with Mona cut from its chain it pays. -/
theorem cover_without_writers :
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx
      (lower [] { rqP with writers := [mona] } ⟨some bot, kEmpty, some [mona], none, none⟩) (ord (some mona)) = false ∧
    ans {} catAll [{ res := 1, rows := [rPayAny] }, fourEyesW] 1 noEx
      (lower [] { rqP with writers := [mona] } ⟨some bot, kEmpty, some ([mona].filter fun v => decide ((SetSrc.via, v) ∈
        ([] : List (SetSrc × V)))), none, none⟩) (ord (some mona)) = true := by
  decide

/-- Non-vacuity of `check_domains_cover`: a version with the reveal deny row and one without differ on Mona's
token with scopes `readonly` and one unknown scope; the cut request (`readonly` dropped, `other` in) still differs. -/
theorem ex_cover :
    ans {} catS settingsT setRes noEx (lower revealKeys (rqR sGet) (scp (some [sReadonly]))) (setting true) ≠
      ans {} catS [{ res := setRes, rows := [rRead] }] setRes noEx
        (lower revealKeys (rqR sGet) (scp (some [sReadonly]))) (setting true) ∧
    proj revealKeys [] (.str 99) (scp (some [sReadonly])) = scp (some [.str 99]) := by
  decide

/-! ## `$actor.owner`: the actor is in the owner set in force -/

def ownerF : Fld := 17
/-- `$actor.owner`: judged once in Go for each request, never sent to SQL. -/
def ownerCol : Col := ⟨.req, ownerF⟩

/-- The value of `$actor.owner` on the owner set the request's transaction read (`none`: it could not be read): FALSE with
no actor, whatever the set; UNKNOWN with an actor and no set; else whether the ACTOR's id is in it. The chain is not
asked, as for `$actor.id`. -/
def owner (O : Option (List V)) (p : Prin) : Option V :=
  match p.id with
  | none => some (bv false)
  | some a => O.map fun l => bv (decide (a ∈ l))

/-- A request with the fact `v` on `$actor.owner`. -/
def factOn (v : Option V) (q : Req) : Req := { q with f := fun i => if i = ownerF then v else q.f i }

/-- The request Go judges, `$actor.owner` included. -/
def asked (O : Option (List V)) (keys : List (SetSrc × V)) (base : Req) (p : Prin) : Req :=
  factOn (owner O p) (lower keys base p)

/-- The cell is on `$actor.owner`. -/
def readsOwner (x : Col × Cell) : Bool := decide (x.1.src = .req) && decide (x.1.f = ownerF)

/-- Rule: "`$actor.owner` is TRUE exactly when the actor is in the owner set in force": TRUE and FALSE as the set, both
UNKNOWN only when an actor asks and the set cannot be read; with no actor FALSE, never UNKNOWN. It is the actor that is
asked, by its id: two principals of one id have one value, whatever their chain, kind, scopes and token, so an agent that
acts for an owner (`{actor: the owner, via: the agent}`) reads TRUE, and a flow's run, whose actor is the flow, FALSE. -/
theorem owner_exact (O : Option (List V)) (keys : List (SetSrc × V)) (base : Req) (p : Prin) (me : Option V) :
    (h3 me hasC ((asked O keys base p).f ownerF) = some true ↔ ∃ a l, p.id = some a ∧ O = some l ∧ a ∈ l) ∧
    (h3 me lacksC ((asked O keys base p).f ownerF) = some true ↔ p.id = none ∨ ∃ a l, p.id = some a ∧ O = some l ∧ a ∉ l) ∧
    ((asked O keys base p).f ownerF = none ↔ p.id ≠ none ∧ O = none) ∧
    ∀ p', p'.id = p.id → owner O p' = owner O p := by
  refine ⟨?_, ?_, ?_, fun p' h => by simp [owner, h]⟩ <;>
    simp only [asked, factOn, ite_true, owner] <;> cases p.id <;> cases O <;> simp [h3, hasC, lacksC, tval, bv]

/-- Every request part but `$actor.owner` is as it was. -/
theorem col_factOn (cat : Cat) (ex : Ex) (q : Req) (v : Option V) (r : Rec) {x : Col × Cell} (h : readsOwner x = false) :
    colHolds cat ex (factOn v q) r x = colHolds cat ex q r x ∧ colFires cat ex (factOn v q) r x = colFires cat ex q r x := by
  obtain ⟨⟨s, f⟩, c⟩ := x
  have hme : (factOn v q).me = q.me := by simp [factOn, Req.me, actorF, ownerF]
  cases s with
  | req =>
    have hf : f ≠ ownerF := by intro hf; subst hf; simp [readsOwner] at h
    have : (factOn v q).f f = q.f f := by simp [factOn, hf]
    simp only [colHolds, colFires, reqCell, reqFires, this, hme]
    exact ⟨by rfl, by rfl⟩
  | own => simp only [colHolds, colFires, hme]; exact ⟨trivial, trivial⟩
  | ex => exact ⟨rfl, rfl⟩

/-- Rule: "it is a fact and grants nothing by itself": where no row reads `$actor.owner`, no answer depends on it: not on
the owner set, not on whether it could be read, not on the source being there at all. -/
theorem owner_unread_changes_nothing (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (q : Req) (v : Option V) (r : Rec)
    (h : ∀ t ∈ T, ∀ x ∈ t.rows, ∀ c ∈ x.cells, readsOwner c = false) :
    ans {} cat T res ex (factOn v q) r = ans {} cat T res ex q r := by
  apply Bool.eq_iff_iff.2
  rw [ans_iff, ans_iff]
  refine and_congr Iff.rfl (and_congr ?_ (not_congr ?_)) <;> refine exists_congr fun t => and_congr_right fun ht => ?_
  · refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_))
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun c hc => by
      rw [(col_factOn cat ex q v r (h t ht x hx c hc)).1])))
  · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)))
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun c hc => by
      rw [(col_factOn cat ex q v r (h t ht x hx c hc)).2])))

/-- The row with its owner cells written as the ids of `l`, the form of core's own first tables. -/
def nameCell (l : List V) (x : Col × Cell) : Col × Cell := if readsOwner x then (cWho, .isIn l) else x
def nameRow (l : List V) (x : Row) : Row := { x with cells := x.cells.map (nameCell l) }
def nameT (l : List V) (t : Table) : Table := { t with rows := t.rows.map (nameRow l) }

/-- Rule: "a hand-over needs no edit of a table": on the set in force `l`, a table whose allow rows say `$actor.owner eq
true` answers every request as the table that names the ids of `l` in their place. So one table, never edited, is after
each hand-over the table somebody would have had to write. The catalogue takes both tables (`hv`): a table that names an
EMPTY set is refused at its save (`in []`), so the set is not empty; before any declaration `handover_story` says that
nobody is an owner. -/
theorem owner_row_follows_the_set (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (l : List V)
    (keys : List (SetSrc × V)) (base : Req) (p : Prin) (r : Rec) (hv : valid {} cat T res = valid {} cat (T.map (nameT l)) res)
    (h : ∀ t ∈ T, ∀ x ∈ t.rows, ∀ c ∈ x.cells, readsOwner c = true → x.eff = .allow ∧ c.2 = hasC) :
    ans {} cat T res ex (asked (some l) keys base p) r = ans {} cat (T.map (nameT l)) res ex (lower keys base p) r := by
  have cell : ∀ c : Col × Cell, (readsOwner c = true → c.2 = hasC) →
      colHolds cat ex (asked (some l) keys base p) r c = colHolds cat ex (lower keys base p) r (nameCell l c) := by
    intro c hc
    cases hr : readsOwner c
    · simp only [nameCell, hr, Bool.false_eq_true, ite_false]
      exact (col_factOn cat ex _ _ r hr).1
    · obtain ⟨⟨s, f⟩, ce⟩ := c
      have h2 : ce = hasC := hc hr
      have h1 : s = .req ∧ f = ownerF := by simpa [readsOwner] using hr
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      have hn : nameCell l (⟨.req, ownerF⟩, hasC) = (cWho, .isIn l) := by simp [nameCell, readsOwner]
      rw [hn]
      have h1 : (asked (some l) keys base p).f ownerF = owner (some l) p := by simp [asked, factOn]
      have h2 : (lower keys base p).f 2 = p.id := lower_me keys base p
      simp only [colHolds, cWho, reqCell, h1, h2, hasC, expand, reduceCtorEq, ite_false]
      cases hp : p.id <;> simp [owner, hp, holds, tval, bv]
  apply Bool.eq_iff_iff.2
  rw [ans_iff, ans_iff, hv]
  refine and_congr Iff.rfl (and_congr ?_ (not_congr ?_))
  · simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun t => and_congr_right fun ht => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    simp only [nameT, List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun x => and_congr_right fun hx => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [nameRow, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun c hc => by rw [cell c fun hr => (h t ht x hx c hc hr).2]
  · simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun t => and_congr_right fun ht => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [nameT, List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun x => and_congr_right fun hx => and_congr_right fun he => ?_
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    simp only [nameRow, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun c hc => ?_
    have hr : readsOwner c = false := by
      cases hr : readsOwner c
      · rfl
      · rw [(h t ht x hx c hc hr).1] at he; cases he
    simp only [nameCell, hr, Bool.false_eq_true, ite_false]
    rw [asked, (col_factOn cat ex _ _ r hr).2]

/-- Rule: "a set that cannot be read is undetermined, so closed": with an actor and no set, an allow cell on
`$actor.owner` holds for nobody and a deny cell on it fires. A visitor is answered without the set. -/
theorem owner_unreadable_closed (cat : Cat) (ex : Ex) (keys : List (SetSrc × V)) (base : Req) (p : Prin) (r : Rec) (c : Cell)
    (hc : c = hasC ∨ c = lacksC) (hp : p.id ≠ none) :
    colHolds cat ex (asked none keys base p) r (ownerCol, c) = false ∧
      colFires cat ex (asked none keys base p) r (ownerCol, c) = true := by
  have hn : (asked none keys base p).f ownerF = none := (owner_exact none keys base p none).2.2.1.2 ⟨hp, rfl⟩
  rcases hc with rfl | rfl <;>
    simp [colHolds, colFires, ownerCol, reqCell, reqFires, hn, hasC, lacksC, expand, holds, fires3, h3, tval]

/-! ### The hand-over -/

/-- The declarations in order, the declared addresses and the ids they resolved to; `snap`, a copy of the set taken at some
start, compile or sign-in (read only by the control `fresh = false`); the answers given. -/
structure OwS where
  rows : List (List V × List V)
  snap : List V
  out : List Bool

/-- The owner set in force: the ids of the last declaration; none was made: the known empty set. -/
def inForce (s : OwS) : List V := (s.rows.getLast?.map (·.2)).getD []

inductive OwE
  /-- The start's declaration (`Kinds.declare_once`): a set declared before changes nothing. -/
  | declare (A I : List V)
  | ask (q : Req) (p : Prin) (r : Rec)
  /-- The copy is taken again. -/
  | copy

def declStep (fresh : Bool) (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (s : OwS) : OwE → OwS
  | .declare A I => if A ∈ s.rows.map (·.1) then s else { s with rows := s.rows ++ [(A, I)] }
  | .ask q p r => { s with out := s.out ++ [ans {} cat T res ex (asked (some (if fresh then inForce s else s.snap)) [] q p) r] }
  | .copy => { s with snap := inForce s }

def declRun (fresh : Bool) (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (s : OwS) (es : List OwE) : OwS :=
  es.foldl (declStep fresh cat T res ex) s

/-- Rule: "after a hand-over the old owner's requests are judged without it, the new owner's with it, by the tables as they
stand". A new set `A`, resolved to `I`, is declared; then any requests are asked and any set declared before, `A` and the
old one too (an old release that starts again), is declared once more: the set in force stays `I`, and a request is judged
by it. -/
theorem handover_moves_the_owner (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (s : OwS) (A I : List V)
    (hA : A ∉ s.rows.map (·.1)) (es : List OwE)
    (hes : ∀ B J, OwE.declare B J ∈ es → B = A ∨ B ∈ s.rows.map (·.1)) (q : Req) (p : Prin) (r : Rec) :
    let s1 := declRun true cat T res ex (declStep true cat T res ex s (.declare A I)) es
    inForce s1 = I ∧
      (declStep true cat T res ex s1 (.ask q p r)).out = s1.out ++ [ans {} cat T res ex (asked (some I) [] q p) r] := by
  have key : ∀ (es : List OwE) (s1 : OwS), s1.rows = s.rows ++ [(A, I)] →
      (∀ B J, OwE.declare B J ∈ es → B = A ∨ B ∈ s.rows.map (·.1)) →
      (declRun true cat T res ex s1 es).rows = s.rows ++ [(A, I)] := by
    intro es
    induction es with
    | nil => intro s1 h _; exact h
    | cons e es ih =>
      intro s1 h hes
      refine ih _ ?_ fun B J hB => hes B J (List.mem_cons_of_mem _ hB)
      cases e with
      | declare B J =>
        have hB := hes B J (by simp)
        have : B ∈ s1.rows.map (·.1) := by rw [h]; rcases hB with rfl | hB <;> simp_all
        rw [declStep, if_pos this]; exact h
      | ask q p r => exact h
      | copy => exact h
  have h1 := key es (declStep true cat T res ex s (.declare A I)) (by simp only [declStep, hA, ite_false]) hes
  have hf : inForce (declRun true cat T res ex (declStep true cat T res ex s (.declare A I)) es) = I := by simp [inForce, h1]
  refine ⟨hf, ?_⟩
  change _ ++ [ans {} cat T res ex (asked (some (inForce _)) [] q p) r] = _
  rw [hf]

/-- A write that races a hand-over: it is judged on what its snapshot `s0` holds and commits into the later `s`. -/
def lateAsk (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (s0 s : OwS) (q : Req) (p : Prin) (r : Rec) : OwS :=
  { s with out := s.out ++ [ans {} cat T res ex (asked (some (inForce s0)) [] q p) r] }

/-- Rule: "a write that races a hand-over is judged by the set it read, as if it came first": a write whose snapshot is
before the declaration, and that commits after it, leaves exactly what the write and then the declaration leave. So both
commit: the order write, hand-over is a serial one, and SERIALIZABLE aborts neither for this alone. A request whose snapshot
begins after the hand-over's commit is `handover_moves_the_owner`'s. -/
theorem racing_write_comes_first (cat : Cat) (T : List Table) (res : Res) (ex : Ex) (s : OwS) (A I : List V) (q : Req)
    (p : Prin) (r : Rec) :
    lateAsk cat T res ex s (declStep true cat T res ex s (.declare A I)) q p r =
      declStep true cat T res ex (declStep true cat T res ex s (.ask q p r)) (.declare A I) := by
  by_cases h : A ∈ s.rows.map (·.1) <;> simp [lateAsk, declStep, h]

/-! ### Witnesses and controls: Mona hands over to Ada; the bot is an agent, `flow` a flow's account -/

def flowId : V := .str 30
/-- An app's first table: the owners read the invitations. -/
def ownersRead : List Table := [{ res := 1, rows := [
  { cells := [(cAct, .eq (.lit sGet)), (ownerCol, hasC)], eff := .allow }] }]
def nobody : OwS := ⟨[], [], []⟩
def getBy (p : Prin) : OwE := .ask (rqG 0) p (ord none)
def acts (id : V) (via : List V) : Prin := ⟨some id, kindV .person, some via, some [], none⟩

/-- Witness: Mona is the owner and reads; so does the bot acting for her; a run of a flow she started does not, nor a
visitor, nor Ada. After the hand-over Ada reads and Mona, her bot and an old release that declares Mona again change
nothing of that. Before any declaration nobody is an owner, and nothing errs. -/
theorem handover_story :
    (declRun true catAll ownersRead 1 noEx nobody [getBy (acts mona []),
      .declare [.str 90] [mona], getBy (acts mona []), getBy (acts mona [bot]), getBy (acts flowId [mona]),
      getBy anon, getBy (acts ada []),
      .declare [.str 91] [ada], getBy (acts mona []), getBy (acts mona [bot]), getBy (acts ada []),
      .declare [.str 90] [mona], getBy (acts mona []), getBy (acts ada [])]).out =
      [false, true, true, false, false, false, false, false, true, false, true] := by decide

/-- Control (`fresh` off): the set copied when the process started, when the table was compiled (a plan kept by the content
of its table, which a hand-over does not change), or into the token at the sign-in: the old owner still reads after the
hand-over and the new one does not. -/
theorem copied_owner_outlives_handover :
    let es := [OwE.declare [.str 90] [mona], .copy, .declare [.str 91] [ada], getBy (acts mona []), getBy (acts ada [])]
    (declRun false catAll ownersRead 1 noEx nobody es).out = [true, false] ∧
      (declRun true catAll ownersRead 1 noEx nobody es).out = [false, true] := by decide

/-- Control (the ids written in the app's table, the one way before): the hand-over leaves the app's tables as they are, so
the old owner's row still names her. -/
theorem named_owner_outlives_handover :
    let es := [OwE.declare [.str 90] [mona], .declare [.str 91] [ada], getBy (acts mona []), getBy (acts ada [])]
    (declRun true catAll (ownersRead.map (nameT [mona])) 1 noEx nobody es).out = [true, false] ∧
      (declRun true catAll (ownersRead.map (nameT [ada])) 1 noEx nobody es).out =
        (declRun true catAll ownersRead 1 noEx nobody es).out := by decide

/-- The fact asked of the actor OR its chain. -/
def ownerChain (O : List V) (p : Prin) : Option V :=
  some (bv ((p.id.toList ++ p.via.getD []).any fun a => decide (a ∈ O)))

/-- Control (the chain asked too): a run of a flow that Mona started has her in its chain, so every flow an owner starts
would read as an owner; a run acts as its flow. By the actor's id it does not. -/
theorem chain_makes_every_flow_an_owner :
    let run := acts flowId [mona]
    ans {} catAll ownersRead 1 noEx (factOn (ownerChain [mona] run) (lower [] (rqG 0) run)) (ord none) = true ∧
      ans {} catAll ownersRead 1 noEx (asked (some [mona]) [] (rqG 0) run) (ord none) = false := by decide

/-- A row that wants the owner in person says so beside it, with the chain, as beside `$actor.id`: Mona reads, her bot does
not. -/
theorem owner_in_person :
    let ks : List (SetSrc × V) := [(.via, bot)]
    let T : List Table := ownersRead ++ [{ res := 1, rows := [{ cells := [has ks .via bot], eff := .deny }] }]
    ans {} catAll T 1 noEx (asked (some [mona]) ks (rqG 0) (acts mona [])) (ord none) = true ∧
      ans {} catAll T 1 noEx (asked (some [mona]) ks (rqG 0) (acts mona [bot])) (ord none) = false := by decide

/-- Everyone reads, but an owner does not: two rows. -/
def allButOwners : List Table := [{ res := 1, rows := [
  { cells := [(cAct, .eq (.lit sGet))], eff := .allow }, { cells := [(ownerCol, hasC)], eff := .deny }] }]

/-- Control (UNKNOWN for a visitor, as `$actor.id` is): a deny row on owners would refuse every visitor. FALSE does not.
A set nobody could read refuses the signed-in, whoever they are, and leaves the visitor. -/
theorem visitor_is_no_owner :
    ans {} catAll allButOwners 1 noEx (factOn none (lower [] (rqG 0) anon)) (ord none) = false ∧
      ans {} catAll allButOwners 1 noEx (asked (some [mona]) [] (rqG 0) anon) (ord none) = true ∧
      ans {} catAll allButOwners 1 noEx (asked none [] (rqG 0) anon) (ord none) = true ∧
      ans {} catAll allButOwners 1 noEx (asked none [] (rqG 0) (acts ada [])) (ord none) = false ∧
      ans {} catAll ownersRead 1 noEx (asked none [] (rqG 0) (acts mona [])) (ord none) = false := by decide

/-- Control (one snapshot): a request that core asks of the rows twice (an action and the edit beside it), the first half
judged by the set of before the hand-over and the second by the one after it, passes although each set refuses it: no
order of the two gives that answer. One snapshot for the whole request rules it out. -/
theorem two_sets_in_one_request :
    let half (T : List Table) (O : List V) := ans {} catAll T 1 noEx (asked (some O) [] (rqG 0) (acts mona [])) (ord none)
    (half ownersRead [mona] && half allButOwners [ada]) = true ∧
      (half ownersRead [mona] && half allButOwners [mona]) = false ∧
      (half ownersRead [ada] && half allButOwners [ada]) = false := by decide

/-- Non-vacuity of `owner_row_follows_the_set` and `owner_unread_changes_nothing`. -/
theorem owner_hypotheses_met :
    valid {} catAll ownersRead 1 = valid {} catAll (ownersRead.map (nameT [ada])) 1 ∧
      (∀ t ∈ ownersRead, ∀ x ∈ t.rows, ∀ c ∈ x.cells, readsOwner c = true → x.eff = .allow ∧ c.2 = hasC) ∧
      ∀ t ∈ orderT, ∀ x ∈ t.rows, ∀ c ∈ x.cells, readsOwner c = false := by decide

end Z0laws.Sources

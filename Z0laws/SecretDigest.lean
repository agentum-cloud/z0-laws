import Z0laws.Secret

/-!
# SecretDigest: a Digest field, shown once, to a person with no Via only

`z0.String(name).Digest(prefix)` makes a field whose value z0 generates (32 bytes of crypto/rand) and stores only as
its digest (lowercase hex SHA-256 of prefix and body), cut at every exit as a Secret is: no answer holds the digest. A
Digest is not `Secret()` (lead ruling 2026-12-16, on Calvin's storage rule): a value to read back is `Secret()`, sealed at
rest (`Sealed`); a value only to compare is a Digest, stored as its digest so SQL can look it up and index it, never
sealed. The model's `Res.secret` is the cut, which both marks get; no law here rests on a sealed field being looked
up. The value leaves z0 once,
in the answer of the operation that generates it, and only when the rule is positive: the acting principal is known,
of kind `person`, and has no `Via` (`persons`, `model.Actor.Persons()`, story 18.5; Calvin, 2026-12-07: an AI never sees
a secret; lead ruling 2026-12-08: never "not an agent"). Every other chain (an agent, a service, an unknown kind, a
handler's principal, any principal acting through a delegate, a person included) gets a `pending` row: no value, no
digest. The first version of the law used the wider set `personsVia` (every principal of the `Via` chain a person);
`persons` is inside it (`persons_sub_via`), so that guarantee holds as `plaintext_persons_via`. A create with no principal is refused. A person's core move
`activate`, through a holder, generates the value of a pending row and is shown it once. A person's own create does
both in one operation. Nothing stores the value, not even for a while. A pending key expires 24 h after its create
(owner, 2026-12-08): it is never activated after that, so an approval gone stale never mints a key.

Model. Secret's model (`Z0laws.Secret`: rows, the cut `hide`, the checks `check`, `build`, the reads `get`, `list`,
`aggregate` with every cut on) with a Digest field per resource (`DSch.dig`; it is cut, `Res.secret`) and the stored form `H`
(any function). A request carries the value the engine draws for it (`create`, `activate`), who acts (`Chain`: no
principal, or the acting principal's kind and the kinds of its `Via`; four kinds, as `z0/docs/auth.md`), and whether
the REST row put a holder in the context (`holder`: false for a batch, a hook's Writer, `z0.Writer`, a flow). The
answer goes to the holder: with no holder, nobody receives a value. An output is Secret's answer and the list of values
shown once. Pending = the Digest member is absent (the column is NULL). Live = in the rows (a delete removes the row).
`authn` is the lookup by a presented value (identity's `WHERE digest = $1`). A Digest's uniqueness is `clash` (the
engine's own check, over the current digest and, for a resource that rotates, the previous one), not `Res.unique`: `WF.unique` refuses a cut Unique field, so `DWF` holds of no schema that
marks the Digest Unique (see the Go list). Time: the state holds the instant of core's one clock (`now`, the
`Request.At` of the next request), advanced by `tick`; a create of a Digest resource stamps the row's instant member
(`DSch.born`, core's `created_at`; a body never moves it: create overwrites it, PUT and PATCH keep it), and `ttl` is
the window (24 h). The engine `zd` has five switches, each turned off by a control.

Laws (each is a Go test of phase C1a, C2 or the pending story):
* `digest_once`: two runs from one state whose requests differ only in the drawn values, each draw fresh (`clean`),
  give equal answers at every step (gets, lists, aggregates, writes, refusals, replays), rows equal but for the digest
  values (`Twin`), equal kept answers; only the shown values differ. Witness `digest_once_witness` (the values reach
  the person: `[[5], [], [], [6], [], []]` against `[[9], [], [], [4], [], []]`); `clash_is_needed` shows `clean` is
  needed, `digest_not_secret_leaks` that the cut of the Digest field is. The state depends on the drawn values only
  through the digests stored at the Digest members: no state stores a value.
* `digest_replay_hides`: a create or an activate sent again under a kept Idempotency-Key answers the kept answer,
  which shows no value (`KeptBare`, kept by every step: `kept_bare_step`). Control `keep_shown_leaks`.
* `digest_not_written`: a create, replace or patch whose body names the Digest field is refused, whatever the value.
* `digest_unique`: every step keeps ids distinct and no two rows storing one digest (`RowsOk`, `rowsOk_run`,
  `one_row_per_digest`).
* `digest_lookup_eq`: the lookup by `p` finds row `i` iff row `i` is live and stores `H p`; `authn_proj`: it reads
  the rows only through each row's id and stored digest. Witness `lookup_witness`.
* `pending_never_authenticates`: after any run, a row that held no digest at its start (pending, or not there) is
  found by a presented value only if some step of the run at that row's id (an activate, or a create after a delete)
  answered a value to a `persons` chain (a known person with no `Via`) with a holder (`digest_needs_shown_step`). At
  the create itself: `pending_not_found_at_create` (a chain that is not `persons` is shown no value, and no presented
  value finds the row).
  Witnesses `pending_witness`, `other_kinds_pending`, `pending_run_witness`; `no_principal_refused`.
* `plaintext_persons`: an answer that shows a value is the answer of a create or an activate by `persons` (a known
  person with no `Via`) with a holder. Corollaries `plaintext_persons_via` (the first law's wider set, kept),
  `plaintext_no_via` (the chain is exactly `(person, [])`); `persons_iff`, `delegated_not_persons`,
  `persons_sub_via`, `persons_strictly_narrower`. Controls `agent_sees_without_kind_check`,
  `delegated_person_sees_without_no_via` (the switch `noVia`); witnesses `other_kinds_pending`,
  `delegated_activate_refused`.
* `sealed_shown_once` (round table 96 C3; the material of identity's overrides, the layer at the end of the file): a
  non-empty answer is a `gen` by `persons`, its own draws; distinct draws are answered at most once in a run; any other
  chain stores and answers nothing. Witness `sealed_witness`; controls `unsealed_read_shows_twice`, `ungated_agent_sees`.
* `digest_nested_none`: from a store with no digest, every digest stored after any run is the digest of a value some
  answer of that run showed (`stored_was_shown`, `digest_shown`); `person_without_holder_refused`. Controls
  `no_holder_stores_an_unseen_key` (create) and `activate_without_holder_stores_an_unseen_key` (activate). Witness
  `refusal_witness`.
* `activated_at_most_once`: once a key holds a digest, every activate of it in a run that does not delete it is
  answered without a value (`activate_makes_active`, `activate_refused_when_active`, `active_stays`: the digest never
  changes). Control `activate_twice_without_once`.
* `pending_expires`: a pending key whose window has passed (stamp + `ttl` ≤ the clock), in any run that does not
  delete it, stays pending, is found by no presented value, and every activate of it is refused
  (`expired_not_activated`, `stale_run`). Witness `expiry_witness` (one second before the window closes the activate
  shows the value; at 24 h it is refused). Control `activate_after_window_without_expiry`.

What the Go and PostgreSQL must do (the Go test list):
- [ ] a value is 32 bytes of crypto/rand drawn per attempt, inside the retry loop; a 23505 on the Digest index is
  retried with a new draw, never answered 409 (`clean` is this assumption: a fresh draw never equals a stored digest's
  preimage; the model answers 409 only outside `clean`). Test: force a 23505 on the digest index, the create succeeds.
- [ ] no Hook reads a plaintext: the Hook of a create or an activate sees the Digest member absent or as the digest,
  never the value (test: a Hook that records `rec[field]` never records a value that hashes to the stored digest). The
  hint is computed by core at generation (a person's create, an activate) into the declared server field, a bounded
  prefix of the value; a pending row's hint is NULL until `activate`; a body that names the hint field is 400
  `generated`. Tests: the hint equals the answered value's prefix; a pending key's hint is NULL; an agent reading the
  key sees the hint only after a person's activate.
- [ ] the stored form is lowercase hex SHA-256(prefix + body) in the field's own column, under a unique index
  (`digest_unique`); the id taken check stays. `secretFault` lets Unique pass for a Digest field only; a `Secret()`
  with Unique or any index stays refused (a sealed column has a fresh nonce per write: no index or `WHERE col = $1`
  can match it) (the 409 oracle that `WF.unique` closes is closed for a Digest by `names`: a body never
  presents a digest). The Digest field is not `required` (a pending row lacks it; `DWF` does not say it).
- [ ] the Digest field is not `Secret()` (it is never sealed: the lookup `WHERE digest = $1` and the unique index read
  the stored hex) and is cut as a Secret is: every exit the model has cuts it (Secret's list: `commit`, `OpRestore`, `GetExpand`,
  `ListExpand`, batch items): no get, list, expand or aggregate holds the value or the digest (`digest_once`: only the
  shown values differ). Go test only, not modelled: hypermedia, the ETag, the outbox row, a handler's `Match` and the
  logs hold neither.
- [ ] the value is added to the 201 (or the activate's answer) by `send`, never to the kept answer: a replay is 201,
  `Idempotent-Replayed: true`, no value; the `z0_idempotency` row holds neither value nor digest (`keepBare`).
- [ ] a create, PUT or PATCH body that names the field is 400 `generated`, whatever the value, the stored hex
  included; a PUT that leaves it out keeps the digest, a PATCH too (`build` keeps an absent Secret: `active_stays`).
  The activate move's body may not name the field either (`checkGenerated`, 400 `generated`; the model's activate
  takes no body).
- [ ] the value is answered only when the acting principal is known, of kind `person`, and has no `Via`
  (`model.Actor.Persons()`, a positive check, never "has no agent"; one predicate for the REST row, a person's `Do`
  and the activate). Every other chain creates a pending row: no value drawn, no digest stored, 201 without the value
  (`plaintext_persons`, `plaintext_no_via`, `pending_never_authenticates`). Tests per kind: an agent token on REST, MCP,
  a flow run, a service key, an unknown kind, a handler's principal, a person whose `Via` holds a service, an unknown
  kind, an agent, **or a person** (`TestOnlyAPrincipalWithNoViaIsShownTheValue`, replacing
  `TestOnlyAChainOfPersonsIsShownTheValue`; its table has the row `person via person`, which the first version showed
  the value and the narrow set does not: `persons_strictly_narrower`, `delegated_person_sees_without_no_via`): each
  gets pending and no value. A create with no principal is refused and makes no row (`no_principal_refused`).
- [ ] a person's `Do` (`Tx.Create`, and the move that generates a Digest): the value is returned to the `Do` exactly where
  REST would show it, and nowhere else. The `Do` puts a holder in the context of its own top-level `Tx.Create` or
  Digest move only, with the same `Persons()` the engine tests; a `Tx` handed to a Hook, a handler, a flow step, a batch
  item or `z0.Writer` has no holder (`person_without_holder_refused`), and no Hook or handler reads the value (a
  Hook that records `rec[field]`). An AI, an agent, a handler's principal and any delegate `Do` gets a pending row and
  no value, and holds no "AI admin" flag that changes that (`delegated_not_persons`, `other_kinds_pending`,
  `delegated_activate_refused`). Tests: a person's `Do` create is returned the value, whose digest equals the stored
  one; the same `Do` under an agent, a delegated person, a handler's `Tx` and a batch returns none; a replay of the
  `Do` with the same Idempotency-Key returns none (`digest_replay_hides`); the value is in no log, no outbox row, no
  error text.
- [ ] a pending row stores no digest and the lookup never matches it: the Digest column is nullable and NULL while
  pending (`WHERE digest = $1` never matches NULL, and NULLs do not collide under the unique index;
  `pending_never_authenticates` is of this form). `api_keys` also has its own `status` (`pending` → `active` by the
  `activate` move, a Strict field), and identity's lookup adds `status = 'active' AND deleted_at IS NULL` as a belt.
- [ ] only the REST create row and the activate row put a holder in the context; `OpCreate` strips it from the
  context it passes on (the Hook, its Writer, the queue). Test: a nested create inside a holder's create neither
  fills the outer answer nor is accepted. A create by `persons` with no holder (`/batch`, a hook's Writer,
  `z0.Writer`, a flow) is refused 400 `generated`; any other chain with no holder gets a pending row
  (`person_without_holder_refused`).
- [ ] `activate` is a core move on a row of a resource with a Digest field: 403 for a chain that is not `persons` (no
  principal included), refused without a holder (its REST row puts one), refused when the row already holds a digest
  (a second activate, `activate_refused_when_active`), 404 on a row not live; it runs the write rule on the new
  record.
- [ ] a pending key expires 24 h after its create, measured on `Request.At` (core's one clock), never the wall clock
  of a step: `activate` of an expired pending key is refused before any value is drawn (`pending_expires`; the model
  answers 404, as a row no longer live). Tests: an activate at create + 24 h − 1 s answers the value, at + 24 h it is
  refused and no digest is stored. `created_at` is engine-set: a body that names it is 400 `generated`.
- [ ] a purge soft-deletes expired pending rows (`deleted_at`); the lookup keeps excluding them (`status = 'active'
  AND deleted_at IS NULL`), so an expired pending key never authenticates, before or after the purge.
- [ ] the lookup finds only live rows: a deleted (revoked) key never authenticates (`digest_lookup_eq`: live = in
  the rows); a soft-deleted row must be excluded by the lookup's SQL.
- [ ] the model is sequential; what a SERIALIZABLE race could break gets its test: two concurrent activates of one
  pending row: exactly one answers a value, the other is refused after its retry; the holder is reset on each attempt,
  so after a forced 40001 retry the answered value hashes to the committed digest (`stored_was_shown`,
  `activate_makes_active`).

Not modelled: the prefix and the shape of the value (the Go test checks `^p_[A-Za-z0-9_-]{43}$`); MFA on `activate`
(the app's policy); the time of an answer; several Digest fields on one resource (each is a copy of this one);
rotation by the first law's engine (the regenerate move is the layer at the end of the file, `regen`); the page of the app that names a pending key; hypermedia, the ETag, the outbox row, a
handler's `Match`, the logs (Go tests above). The kind is what the token declares: an AI that calls with a person's
own token is a person (`auth.md`), so the law guarantees "a principal that is not a person with no `Via` never sees a value", not "an
AI never sees a secret". The model has no Hook input (lead ruling 2026-12-08: no Hook ever reads a plaintext; the
Hook's own effects are the app's). The public hint of a key (its display prefix: `HintOf(digest, n)`, the first `n` characters of the
value, 1 to 16, the fixed prefix counted; a key's ten characters are `z0k_` and 6 random ones) is not modelled: core
computes it at generation into a server field the resource declares, so `digest_once` holds of every member but the
hint, and the hint discloses its own random characters of the value (6 characters are 36 of the 256 bits; the rest
stay unknown). A pending key has no hint until `activate`.
-/

namespace Z0laws.SecretDigest

open Z0laws.Secret

/-- The kind of a principal of the chain that acts (the acting principal and its `Via`): z0's four kinds
(`z0/docs/auth.md`), `unknown` the kind of a principal whose kind is not one of the other three. -/
inductive Kind where
  | person
  | agent
  | service
  | unknown
deriving DecidableEq

/-- Who acts: `none` is a request with no principal; `some (k, via)` the acting principal's kind and the kinds of its
`Via` chain. A chain is never empty: the acting principal is its head. -/
abbrev Chain := Option (Kind × List Kind)

/-- The wide check of the first law (before 18.5): a principal is known, of kind `person`, and every principal of its
`Via` is of kind `person`. No principal, and any other kind anywhere in the chain, is false. Kept as the bound the
narrow set `persons` is proved inside (`persons_sub_via`); the engine uses it only with the switch `noVia` off. -/
def personsVia : Chain → Bool
  | none => false
  | some (k, via) => k == .person && via.all (· == .person)

/-- The positive check of the engine, `model.Actor.Persons()` (Epic 18, story 18.5): a principal is known, of kind
`person`, and has **no** `Via`: nobody acts for it. A person acting through a delegate (a person with a `Via`), an agent,
a service, a handler principal, an unknown kind, and no principal at all, are false. -/
def persons : Chain → Bool
  | some (.person, []) => true
  | _ => false

/-- The schema with its Digest fields: `dig n` is the Digest field of resource `n` (`z0.String(name).Digest(prefix)`),
and `H` the stored form of a value (SHA-256 to hex; any function here). -/
structure DSch where
  sch : Schema
  dig : RName → Option Field
  H : Val → Val
  /-- The member that holds a row's create instant (core's `created_at`), set by the engine, never by a body. -/
  born : RName → Option Field
  /-- How long a pending row may be activated after its create (24 h, the owner's decision of 2026-12-08). -/
  ttl : Val
  /-- The previous-digest member of a resource that rotates (story 18.6, the regenerate layer at the end of the file),
  `none` for one that does not. A draw is checked against it as against the Digest (`clash`), and a body never names
  it (`names`). -/
  prev : RName → Option Field
  /-- The window-end member of a resource that rotates; a body never names it (`names`). -/
  upto : RName → Option Field

/-- The declarations the Go checks: Secret's (`WF`), and a Digest field is cut at every exit as a Secret is (`Res.secret`
is the cut; a Digest is not `Secret()`, so not sealed). -/
structure DWF (D : DSch) : Prop where
  wf : WF D.sch
  sec : ∀ n f, D.dig n = some f → (D.sch n).secret f = true
  /-- The instant member is not the Digest member. -/
  bornNe : ∀ n f, D.dig n = some f → D.born n ≠ some f

/-- The switches of the engine, so a control can turn one off: the value is answered to the principals `gate` lets
through only
(`personsOnly`); the kept answer of an Idempotency-Key holds no value (`keepBare`); a create or activate with no holder
(batch, a hook's Writer, `z0.Writer`, a flow) that would generate a value is refused (`needHolder`); an active key
is not activated again (`once`); a pending key is not activated once its window has passed (`expire`). -/
structure DEngine where
  personsOnly : Bool
  keepBare : Bool
  needHolder : Bool
  once : Bool
  expire : Bool
  /-- The value is answered only to a principal with no `Via` (`persons`); off, to the wide set `personsVia`. -/
  noVia : Bool

/-- z0's engine: every switch on. -/
def zd : DEngine := ⟨true, true, true, true, true, true⟩

/-- Who is answered a value under the engine `E`: `persons` (no `Via`) with `noVia` on, else the wide `personsVia`. -/
def gate (E : DEngine) (c : Chain) : Bool := if E.noVia then persons c else personsVia c

attribute [simp] gate

/-- An output: the answer (Secret's `Out`, every record cut) and the values shown once in it. -/
abbrev DOut := Out × List Val

/-- The state: the rows, the answer kept for each Idempotency-Key, and the instant of core's one clock (the
`Request.At` of the next request). -/
structure DSt where
  rows : Rows
  kept : Key → Option DOut
  now : Val

/-- A request. `create` and `activate` carry the value the engine generates for them (`v`, 32 bytes of crypto/rand
in the Go), who acts, and whether the REST create or activate row put a holder in the context (`holder`; the answer's
value is put there, so with no holder nobody receives it). A key that is not in the rows is not live (a delete
removes it). -/
inductive DReq where
  | get (n : RName) (i : Id) (es : List Field)
  | list (n : RName) (q : Query)
  | aggregate (n : RName) (g : Field)
  | create (k : Option Key) (c : Chain) (holder : Bool) (n : RName) (i : Id) (b : Body) (v : Val)
  | activate (k : Option Key) (c : Chain) (holder : Bool) (n : RName) (i : Id) (v : Val)
  | update (k : Option Key) (patch : Bool) (n : RName) (i : Id) (b : Body)
  | delete (n : RName) (i : Id)
  /-- Not a request: the clock advances by `d`. -/
  | tick (d : Val)

/-- The value generated for a request, if it carries one. -/
def bare : DReq → DReq
  | .create k c h n i b _ => .create k c h n i b 0
  | .activate k c h n i _ => .activate k c h n i 0
  | q => q

/-- `x` with its instant member set to `t` (a create's stamp; the body's value, if any, is overwritten). -/
def stamp (D : DSch) (n : RName) (t : Val) (x : Rec) : Rec := fun g => if D.born n = some g then some t else x g

/-- `x` with its instant member taken from the old record `o` (a PUT or PATCH never moves it). -/
def keepBorn (D : DSch) (n : RName) (o x : Rec) : Rec := fun g => if D.born n = some g then o g else x g

/-- The window of a row `x` has passed at instant `t`: its create instant plus `ttl` is not after `t`. A row with no
instant counts as expired (fail closed). -/
def expired (D : DSch) (n : RName) (x : Rec) (t : Val) : Bool :=
  match D.born n with
  | some tb => match x tb with
    | some t₀ => decide (t₀ + D.ttl ≤ t)
    | none => true
  | none => true

/-- `x` with member `f` set to `d`. -/
def setF (f : Field) (d : Val) (x : Rec) : Rec := fun g => if g = f then some d else x g

/-- Some row of `n` already holds the digest of `v`, as its current digest (the unique index of the Digest field) or as
its previous one (a resource that rotates, `DSch.prev`; 18.6 M1: one check for create, activate and regenerate). -/
def clash (D : DSch) (g : Rows) (n : RName) (v : Val) : Bool :=
  match D.dig n with
  | some f => (g n).any fun p => p.2 f == some (D.H v) || (D.prev n).any fun e => p.2 e == some (D.H v)
  | none => false

/-- The server member a body names, if any (whatever the value): the Digest field, then the previous digest and the
window's end of a resource that rotates (18.6 M2). -/
def names (D : DSch) (n : RName) (b : Body) : Option Field :=
  match D.dig n with
  | some f => (f :: ((D.prev n).toList ++ (D.upto n).toList)).find? fun e => (b e).isSome
  | none => none

/-- A body that names no server member leaves each of them absent. -/
theorem names_none {D : DSch} {n : RName} {f : Field} {b : Body} (hd : D.dig n = some f) (hn : names D n b = none)
    (e : Field) (he : e = f ∨ D.prev n = some e ∨ D.upto n = some e) : b e = none := by
  simp only [names, hd, List.find?_eq_none] at hn
  have := hn e (by
    rcases he with rfl | h | h
    · simp
    · simp [h]
    · simp [h])
  simpa using this

/-- The end of a write: Secret's checks (required, Unique, the rule) on the record `x`, then the row is added
(`old` none) or put in place of row `i`; the answer is the cut record and the values `sh` shown once. -/
def put (D : DSch) (g : Rows) (n : RName) (i : Id) (old : Option Rec) (x : Rec) (sh : List Val) :
    Except Err (DOut × Rows) :=
  match check (D.sch n) (g n) i old x with
  | some e => .error e
  | none => .ok ((.one (hide (D.sch n) x), sh), setAt g n
      (if old.isNone then g n ++ [(i, x)] else (g n).map fun q => if q.1 == i then (i, x) else q))

/-- Create at instant `t`. A body that names the Digest field is refused. For a resource with a Digest field the row
is stamped with `t`, and: no principal is
refused (whatever the switches; the plaintext laws do not lean on it, `persons none = false`); a `persons` chain (a
known person with no `Via`) gets a value generated, its digest stored, the value shown to the holder (refused with no
holder); every other chain (an agent, a service or an unknown kind, or any `Via`) gets a `pending` row: no value, no
digest. -/
def create (E : DEngine) (D : DSch) (g : Rows) (t : Val) (c : Chain) (h : Bool) (n : RName) (i : Id) (b : Body) (v : Val) :
    Except Err (DOut × Rows) :=
  match names D n b with
  | some f => .error (.invalid f)
  | none =>
    if (g n).any (fun p => p.1 == i) then .error .taken
    else match D.dig n with
      | none => put D g n i none (build (D.sch n) none false b) []
      | some f =>
        if c.isNone then .error .forbidden
        else if gate E c || !E.personsOnly then
          if E.needHolder && !h then .error (.invalid f)
          else if clash D g n v then .error (.conflict f)
          else put D g n i none (setF f (D.H v) (stamp D n t (build (D.sch n) none false b))) (if h then [v] else [])
        else put D g n i none (stamp D n t (build (D.sch n) none false b)) []

/-- The `activate` move at instant `t` on a pending row whose window has not passed: by a `persons` chain (a known
person with no `Via`) with a holder, the value is generated, its digest stored, the value shown to the holder (with
no holder, nobody receives it: the harm `needHolder` prevents). -/
def activate (E : DEngine) (D : DSch) (g : Rows) (t : Val) (c : Chain) (h : Bool) (n : RName) (i : Id) (v : Val) :
    Except Err (DOut × Rows) :=
  match D.dig n with
  | none => .error .badQuery
  | some f =>
    match (g n).find? (fun p => p.1 == i) with
    | none => .error .notFound
    | some p =>
      if E.personsOnly && !gate E c then .error .forbidden
      else if E.needHolder && !h then .error (.invalid f)
      else if E.once && (p.2 f).isSome then .error .taken
      else if E.expire && expired D n p.2 t then .error .notFound
      else if clash D g n v then .error (.conflict f)
      else put D g n i (some p.2) (setF f (D.H v) p.2) (if h then [v] else [])

/-- Replace (`patch` false) or patch: Secret's `build` (an absent Secret, so the digest, is kept), the instant member
kept from the old record; a body that names the Digest field is refused. -/
def update (D : DSch) (g : Rows) (pa : Bool) (n : RName) (i : Id) (b : Body) : Except Err (DOut × Rows) :=
  match names D n b with
  | some f => .error (.invalid f)
  | none =>
    match (g n).find? (fun p => p.1 == i) with
    | none => .error .notFound
    | some p => put D g n i (some p.2) (keepBorn D n p.2 (build (D.sch n) (some p.2) pa b)) []

/-- Delete: the row leaves the rows (it is no longer live). -/
def delete (D : DSch) (g : Rows) (n : RName) (i : Id) : Except Err (DOut × Rows) :=
  match (g n).find? (fun p => p.1 == i) with
  | none => .error .notFound
  | some p => .ok ((.one (hide (D.sch n) p.2), []), setAt g n ((g n).filter fun q => q.1 != i))

/-- The kept answers with `o` kept under `k`. -/
def keep (kept : Key → Option DOut) (k : Option Key) (o : DOut) : Key → Option DOut :=
  match k with
  | some k₀ => fun j => if j = k₀ then some o else kept j
  | none => kept

/-- The end of a write: the answer; under a key it is kept (without the shown values, `keepBare`). A request with a
key already kept is a replay: the kept answer, nothing runs. -/
def dreplay (E : DEngine) (s : DSt) (k : Option Key) (r : Except Err (DOut × Rows)) : DOut × DSt :=
  match k.bind s.kept with
  | some o => (o, s)
  | none => match r with
    | .error e => ((.refused e, []), { s with kept := keep s.kept k (.refused e, []) })
    | .ok (o, g) => (o, { s with rows := g, kept := keep s.kept k (o.1, if E.keepBare then [] else o.2) })

/-- Secret's state for its reads. -/
def toSt (s : DSt) : St := ⟨s.rows, fun _ => none⟩

/-- One request. -/
def dstep (E : DEngine) (D : DSch) (s : DSt) : DReq → DOut × DSt
  | .get n i es => ((get z0 D.sch (toSt s) n i es, []), s)
  | .list n q => ((list z0 D.sch (toSt s) n q, []), s)
  | .aggregate n g => ((aggregate z0 D.sch (toSt s) n g, []), s)
  | .create k c h n i b v => dreplay E s k (create E D s.rows s.now c h n i b v)
  | .activate k c h n i v => dreplay E s k (activate E D s.rows s.now c h n i v)
  | .update k pa n i b => dreplay E s k (update D s.rows pa n i b)
  | .delete n i => dreplay E s none (delete D s.rows n i)
  | .tick d => ((.one fun _ => none, []), { s with now := s.now + d })

/-- The outputs of a sequence of requests. -/
def drun (E : DEngine) (D : DSch) : DSt → List DReq → List DOut
  | _, [] => []
  | s, q :: qs => (dstep E D s q).1 :: drun E D (dstep E D s q).2 qs

/-- The state after a sequence of requests. -/
def dlast (E : DEngine) (D : DSch) : DSt → List DReq → DSt
  | s, [] => s
  | s, q :: qs => dlast E D (dstep E D s q).2 qs

/-- The generated value of a request does not clash with a stored digest (256 bits of crypto/rand). -/
def fresh (D : DSch) (g : Rows) : DReq → Bool
  | .create _ _ _ n _ _ v => !clash D g n v
  | .activate _ _ _ n _ v => !clash D g n v
  | _ => true

/-- No generated value of the run clashes. -/
def clean (E : DEngine) (D : DSch) : DSt → List DReq → Bool
  | _, [] => true
  | s, q :: qs => fresh D s.rows q && clean E D (dstep E D s q).2 qs

/-- The lookup by a presented value `p` (identity's `WHERE digest = $1`): the id of the row that stores `H p`. -/
def authn (D : DSch) (g : Rows) (n : RName) (p : Val) : Option Id :=
  match D.dig n with
  | none => none
  | some f => ((g n).find? fun q => q.2 f == some (D.H p)).map (·.1)

/-! ## Two runs that differ only in the generated values -/

/-- A record with its Digest member blurred to whether it is set. -/
def blur (D : DSch) (n : RName) (x : Rec) : Rec := fun g => if D.dig n = some g then (x g).map fun _ => 0 else x g

/-- A row blurred. -/
def blurRow (D : DSch) (n : RName) (p : Row) : Row := (p.1, blur D n p.2)

/-- Two row sets that differ only in the values of their Digest members. -/
def Twin (D : DSch) (g₁ g₂ : Rows) : Prop := ∀ n, (g₁ n).map (blurRow D n) = (g₂ n).map (blurRow D n)

variable {D : DSch}

theorem blur_isNone (D : DSch) (n : RName) (x : Rec) (g : Field) : (blur D n x g).isNone = (x g).isNone := by
  unfold blur; split <;> simp

theorem hide_blur (hw : DWF D) (n : RName) (x : Rec) : hide (D.sch n) (blur D n x) = hide (D.sch n) x := by
  funext g; unfold hide blur
  by_cases h : D.dig n = some g
  · simp [hw.sec n g h]
  · simp [h]

theorem twin_agree (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) : AgreeRows D.sch g₁ g₂ := by
  intro n
  have e : ∀ l : List Row, l.map (hideRow (D.sch n)) = (l.map (blurRow D n)).map (hideRow (D.sch n)) := by
    intro l; simp [List.map_map, Function.comp_def, hideRow, blurRow, hide_blur hw]
  rw [e (g₁ n), e (g₂ n), ht n]

theorem twin_setAt {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) {n : RName} {l₁ l₂ : List Row}
    (hl : l₁.map (blurRow D n) = l₂.map (blurRow D n)) : Twin D (setAt g₁ n l₁) (setAt g₂ n l₂) := by
  intro m
  by_cases hm : m = n
  · subst hm; simp [setAt, hl]
  · simp [setAt, hm, ht m]

/-- What two runs of one write give: the same refusal, or equal answers (the shown values aside) and twin rows. -/
def RelR (D : DSch) : Except Err (DOut × Rows) → Except Err (DOut × Rows) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (o₁, g₁), .ok (o₂, g₂) => o₁.1 = o₂.1 ∧ Twin D g₁ g₂
  | _, _ => False

theorem map_put (D : DSch) (n : RName) (i : Id) (x : Rec) (l : List Row) :
    (l.map fun q => if q.1 == i then (i, x) else q).map (blurRow D n) =
      (l.map (blurRow D n)).map fun r => if r.1 == i then (i, blur D n x) else r := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp]
  split <;> simp_all [blurRow]

theorem put_rel (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) {n : RName} {i : Id} {o₁ o₂ : Option Rec}
    (ho : o₁.map (blur D n) = o₂.map (blur D n)) {x₁ x₂ : Rec} (hx : blur D n x₁ = blur D n x₂)
    (sh₁ sh₂ : List Val) : RelR D (put D g₁ n i o₁ x₁ sh₁) (put D g₂ n i o₂ x₂ sh₂) := by
  have hl : (g₁ n).map (hideRow (D.sch n)) = (g₂ n).map (hideRow (D.sch n)) := twin_agree hw ht n
  have hh : hide (D.sch n) x₁ = hide (D.sch n) x₂ := by rw [← hide_blur hw n x₁, hx, hide_blur hw]
  have hoh : o₁.map (hide (D.sch n)) = o₂.map (hide (D.sch n)) := by
    cases o₁ <;> cases o₂ <;> simp at ho ⊢
    rw [← hide_blur hw n, ho, hide_blur hw]
  have hreq : ∀ f ∈ (D.sch n).fields, (D.sch n).required f = true → ((x₁ f).isNone ↔ (x₂ f).isNone) := by
    intro f _ _; rw [← blur_isNone D n x₁ f, hx, blur_isNone]
  have hc := check_agree hw.wf hl (i := i) hoh hh hreq
  have hn : o₁.isNone = o₂.isNone := by cases o₁ <;> cases o₂ <;> simp_all
  unfold put
  rw [hc, hn]
  cases check (D.sch n) (g₂ n) i o₂ x₂ with
  | some e => simp [RelR]
  | none =>
    refine ⟨by rw [hh], twin_setAt ht ?_⟩
    split
    · simp [ht n, blurRow, hx]
    · rw [map_put, map_put, ht n, hx]

theorem find_twin {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (n : RName) (i : Id) :
    ((g₁ n).find? fun p => p.1 == i).map (blurRow D n) = ((g₂ n).find? fun p => p.1 == i).map (blurRow D n) := by
  rw [find_inv (H := blurRow D n) (fun _ => rfl), find_inv (H := blurRow D n) (fun _ => rfl), ht n]

theorem any_twin {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (n : RName) (i : Id) :
    (g₁ n).any (fun p => p.1 == i) = (g₂ n).any (fun p => p.1 == i) := by
  rw [← any_inv (H := blurRow D n) (p := fun p : Row => p.1 == i) (fun _ => rfl) (g₁ n), ht n,
    any_inv (H := blurRow D n) (p := fun p : Row => p.1 == i) (fun _ => rfl)]

theorem blur_setF {n : RName} {f : Field} (hd : D.dig n = some f) (d₁ d₂ : Val) {x₁ x₂ : Rec}
    (hx : blur D n x₁ = blur D n x₂) : blur D n (setF f d₁ x₁) = blur D n (setF f d₂ x₂) := by
  funext g
  have := congrFun hx g
  unfold blur setF at *
  by_cases hg : g = f
  · subst hg; simp [hd]
  · have : D.dig n ≠ some g := by rw [hd]; simpa [eq_comm] using hg
    simp_all

theorem blur_build (hw : DWF D) {n : RName} (pa : Bool) {b : Body} (hb : names D n b = none) {o₁ o₂ : Rec}
    (ho : blur D n o₁ = blur D n o₂) :
    blur D n (build (D.sch n) (some o₁) pa b) = blur D n (build (D.sch n) (some o₂) pa b) := by
  funext g
  have := congrFun ho g
  unfold blur build at *
  by_cases hg : D.dig n = some g
  · have hbg : b g = none := names_none hg hb g (Or.inl rfl)
    simp [hg, hbg, hw.sec n g hg] at this ⊢; exact this
  · simp only [hg] at this ⊢
    simp only [↓reduceIte] at this
    rw [this]

theorem blur_keepBorn {n : RName} {o₁ o₂ x₁ x₂ : Rec} (ho : blur D n o₁ = blur D n o₂)
    (hx : blur D n x₁ = blur D n x₂) : blur D n (keepBorn D n o₁ x₁) = blur D n (keepBorn D n o₂ x₂) := by
  funext g
  have e1 := congrFun ho g
  have e2 := congrFun hx g
  unfold blur keepBorn at *
  by_cases hb : D.born n = some g <;> simp only [hb, ↓reduceIte] <;> assumption

theorem expired_blur (hw : DWF D) {n : RName} {x₁ x₂ : Rec} (hb : blur D n x₁ = blur D n x₂) (t : Val) :
    expired D n x₁ t = expired D n x₂ t := by
  unfold expired
  cases hbn : D.born n with
  | none => rfl
  | some tb =>
    have hne : D.dig n ≠ some tb := fun h => hw.bornNe n tb h hbn
    have := congrFun hb tb
    simp only [blur, hne, ↓reduceIte] at this
    dsimp only
    rw [this]

theorem create_rel (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (t : Val) (c : Chain) (h : Bool) (n : RName) (i : Id)
    (b : Body) {v₁ v₂ : Val} (f₁ : clash D g₁ n v₁ = false) (f₂ : clash D g₂ n v₂ = false) :
    RelR D (create zd D g₁ t c h n i b v₁) (create zd D g₂ t c h n i b v₂) := by
  unfold create
  rw [any_twin ht n i]
  cases names D n b with
  | some f => simp [RelR]
  | none =>
    simp only
    split
    · simp [RelR]
    · cases hd : D.dig n with
      | none => exact put_rel hw ht rfl rfl _ _
      | some f =>
        simp only [f₁, f₂]
        split
        · simp [RelR]
        · split
          · split
            · simp [RelR]
            · exact put_rel hw ht rfl (blur_setF hd _ _ rfl) _ _
          · exact put_rel hw ht rfl rfl _ _

theorem activate_rel (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (t : Val) (c : Chain) (h : Bool) (n : RName)
    (i : Id) {v₁ v₂ : Val} (f₁ : clash D g₁ n v₁ = false) (f₂ : clash D g₂ n v₂ = false) :
    RelR D (activate zd D g₁ t c h n i v₁) (activate zd D g₂ t c h n i v₂) := by
  unfold activate
  cases hd : D.dig n with
  | none => simp [RelR]
  | some f =>
    have hf := find_twin ht n i
    simp only [f₁, f₂]
    cases h1 : (g₁ n).find? (fun p => p.1 == i) <;> cases h2 : (g₂ n).find? (fun p => p.1 == i) <;>
      rw [h1, h2] at hf <;> simp at hf
    · simp [RelR]
    · rename_i p₁ p₂
      have hb : blur D n p₁.2 = blur D n p₂.2 := by simp [blurRow] at hf; exact hf.2
      have hs : (p₁.2 f).isSome = (p₂.2 f).isSome := by
        have := congrFun hb f; simp [blur, hd] at this
        cases e1 : p₁.2 f <;> cases e2 : p₂.2 f <;> simp_all
      simp only [hs, expired_blur hw hb t]
      split
      · simp [RelR]
      · split
        · simp [RelR]
        · split
          · simp [RelR]
          · split
            · simp [RelR]
            · exact put_rel hw ht (by simp [hb]) (blur_setF hd _ _ hb) _ _

theorem update_rel (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (pa : Bool) (n : RName) (i : Id) (b : Body) :
    RelR D (update D g₁ pa n i b) (update D g₂ pa n i b) := by
  unfold update
  cases hn : names D n b with
  | some f => simp [RelR]
  | none =>
    have hf := find_twin ht n i
    simp only
    cases h1 : (g₁ n).find? (fun p => p.1 == i) <;> cases h2 : (g₂ n).find? (fun p => p.1 == i) <;>
      rw [h1, h2] at hf <;> simp at hf
    · simp [RelR]
    · rename_i p₁ p₂
      have hb : blur D n p₁.2 = blur D n p₂.2 := by simp [blurRow] at hf; exact hf.2
      exact put_rel hw ht (by simp [hb]) (blur_keepBorn hb (blur_build hw pa hn hb)) _ _

theorem delete_rel (hw : DWF D) {g₁ g₂ : Rows} (ht : Twin D g₁ g₂) (n : RName) (i : Id) :
    RelR D (delete D g₁ n i) (delete D g₂ n i) := by
  unfold delete
  have hf := find_twin ht n i
  cases h1 : (g₁ n).find? (fun p => p.1 == i) <;> cases h2 : (g₂ n).find? (fun p => p.1 == i) <;>
    rw [h1, h2] at hf <;> simp at hf
  · simp [RelR]
  · rename_i p₁ p₂
    have hb : blur D n p₁.2 = blur D n p₂.2 := by simp [blurRow] at hf; exact hf.2
    refine ⟨by simp only; rw [← hide_blur hw n p₁.2, hb, hide_blur hw], twin_setAt ht ?_⟩
    rw [filter_inv (H := blurRow D n) (fun _ => rfl), filter_inv (H := blurRow D n) (fun _ => rfl), ht n]

theorem dreplay_now (E : DEngine) (s : DSt) (k : Option Key) (r : Except Err (DOut × Rows)) :
    (dreplay E s k r).2.now = s.now := by
  unfold dreplay
  cases k.bind s.kept with
  | some o => rfl
  | none => cases r with
    | error e => rfl
    | ok og => rfl

theorem replay_rel {s₁ s₂ : DSt} (ht : Twin D s₁.rows s₂.rows) (hk : s₁.kept = s₂.kept) (k : Option Key)
    {r₁ r₂ : Except Err (DOut × Rows)} (hr : RelR D r₁ r₂) :
    (dreplay zd s₁ k r₁).1.1 = (dreplay zd s₂ k r₂).1.1 ∧ Twin D (dreplay zd s₁ k r₁).2.rows (dreplay zd s₂ k r₂).2.rows ∧
      (dreplay zd s₁ k r₁).2.kept = (dreplay zd s₂ k r₂).2.kept := by
  unfold dreplay
  rw [hk]
  cases k.bind s₂.kept with
  | some o => exact ⟨rfl, ht, hk⟩
  | none =>
    cases r₁ <;> cases r₂ <;> simp [RelR] at hr
    · subst hr; exact ⟨rfl, ht, rfl⟩
    · exact ⟨hr.1, hr.2, by simp [zd, hr.1]⟩

/-- One step from twin states, of two requests that differ only in their generated value, each fresh. -/
theorem step_twin (hw : DWF D) {s₁ s₂ : DSt} (ht : Twin D s₁.rows s₂.rows) (hk : s₁.kept = s₂.kept)
    (hn : s₁.now = s₂.now) {q₁ q₂ : DReq}
    (hq : bare q₁ = bare q₂) (f₁ : fresh D s₁.rows q₁ = true) (f₂ : fresh D s₂.rows q₂ = true) :
    (dstep zd D s₁ q₁).1.1 = (dstep zd D s₂ q₂).1.1 ∧ Twin D (dstep zd D s₁ q₁).2.rows (dstep zd D s₂ q₂).2.rows ∧
      (dstep zd D s₁ q₁).2.kept = (dstep zd D s₂ q₂).2.kept ∧ (dstep zd D s₁ q₁).2.now = (dstep zd D s₂ q₂).2.now := by
  have ha : AgreeRows D.sch (toSt s₁).rows (toSt s₂).rows := twin_agree hw ht
  cases q₁ <;> cases q₂ <;> simp [bare] at hq
  all_goals (try obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq)
  all_goals (try obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hq)
  all_goals (try obtain ⟨rfl, rfl, rfl⟩ := hq)
  all_goals (try obtain ⟨rfl, rfl⟩ := hq)
  all_goals (try obtain rfl := hq)
  all_goals simp only [fresh, Bool.not_eq_true'] at f₁ f₂
  · exact ⟨by simp [dstep, get_agree hw.wf ha], ht, hk, hn⟩
  · exact ⟨by simp [dstep, list_agree hw.wf ha], ht, hk, hn⟩
  · exact ⟨by simp [dstep, aggregate_agree hw.wf ha], ht, hk, hn⟩
  · simp only [dstep, dreplay_now]; rw [hn]
    obtain ⟨e1, e2, e3⟩ := replay_rel ht hk _ (create_rel hw ht _ _ _ _ _ _ f₁ f₂)
    exact ⟨e1, e2, e3, rfl⟩
  · simp only [dstep, dreplay_now]; rw [hn]
    obtain ⟨e1, e2, e3⟩ := replay_rel ht hk _ (activate_rel hw ht _ _ _ _ _ f₁ f₂)
    exact ⟨e1, e2, e3, rfl⟩
  · simp only [dstep, dreplay_now]
    obtain ⟨e1, e2, e3⟩ := replay_rel ht hk _ (update_rel hw ht _ _ _ _)
    exact ⟨e1, e2, e3, hn⟩
  · simp only [dstep, dreplay_now]
    obtain ⟨e1, e2, e3⟩ := replay_rel ht hk _ (delete_rel hw ht _ _)
    exact ⟨e1, e2, e3, hn⟩
  · exact ⟨rfl, ht, hk, by simp [dstep, hn]⟩

theorem run_twin (hw : DWF D) : ∀ (qs₁ qs₂ : List DReq) {s₁ s₂ : DSt}, qs₁.map bare = qs₂.map bare →
    Twin D s₁.rows s₂.rows → s₁.kept = s₂.kept → s₁.now = s₂.now → clean zd D s₁ qs₁ = true →
    clean zd D s₂ qs₂ = true →
    (drun zd D s₁ qs₁).map (·.1) = (drun zd D s₂ qs₂).map (·.1) ∧
      Twin D (dlast zd D s₁ qs₁).rows (dlast zd D s₂ qs₂).rows ∧ (dlast zd D s₁ qs₁).kept = (dlast zd D s₂ qs₂).kept
  | [], [], _, _, _, ht, hk, _, _, _ => ⟨rfl, ht, hk⟩
  | [], _ :: _, _, _, hq, _, _, _, _, _ => by simp at hq
  | _ :: _, [], _, _, hq, _, _, _, _, _ => by simp at hq
  | q₁ :: qs₁, q₂ :: qs₂, s₁, s₂, hq, ht, hk, hn, c₁, c₂ => by
    simp only [List.map_cons, List.cons.injEq] at hq
    simp only [clean, Bool.and_eq_true] at c₁ c₂
    obtain ⟨ho, ht', hk', hn'⟩ := step_twin hw ht hk hn hq.1 c₁.1 c₂.1
    obtain ⟨r, ht'', hk''⟩ := run_twin hw qs₁ qs₂ hq.2 ht' hk' hn' c₁.2 c₂.2
    exact ⟨by simp only [drun, List.map_cons, ho]; simpa using r, ht'', hk''⟩

/-- **digest_once.** Two runs from one state, of requests that differ only in the values the engine generates (each
fresh: no clash with a stored digest), give equal answers at every step (gets, lists, aggregates, every write's
record, every refusal, every replay), rows equal but for the digest values, and equal kept answers: only the values
shown once differ. -/
theorem digest_once (hw : DWF D) (s : DSt) (qs₁ qs₂ : List DReq) (hq : qs₁.map bare = qs₂.map bare)
    (c₁ : clean zd D s qs₁ = true) (c₂ : clean zd D s qs₂ = true) :
    (drun zd D s qs₁).map (·.1) = (drun zd D s qs₂).map (·.1) ∧
      Twin D (dlast zd D s qs₁).rows (dlast zd D s qs₂).rows ∧ (dlast zd D s qs₁).kept = (dlast zd D s qs₂).kept :=
  run_twin hw qs₁ qs₂ hq (fun _ => rfl) rfl rfl c₁ c₂

/-! ## The kept answers hold no value -/

/-- Every kept answer shows no value. -/
def KeptBare (s : DSt) : Prop := ∀ k o, s.kept k = some o → o.2 = []

theorem keep_bare {s : DSt} (hs : KeptBare s) (k : Option Key) {o : DOut} (ho : o.2 = []) :
    ∀ j o', keep s.kept k o j = some o' → o'.2 = [] := by
  intro j o' h
  cases k with
  | none => exact hs j o' h
  | some k₀ =>
    simp only [keep] at h
    split at h
    · cases h; exact ho
    · exact hs j o' h

theorem kept_bare_step (D : DSch) {s : DSt} (hs : KeptBare s) (q : DReq) : KeptBare (dstep zd D s q).2 := by
  have rp : ∀ k r, KeptBare (dreplay zd s k r).2 := by
    intro k r
    unfold dreplay
    cases k.bind s.kept with
    | some o => exact hs
    | none =>
      cases r with
      | error e => exact keep_bare hs k rfl
      | ok og => rcases og with ⟨o, g⟩; exact keep_bare hs k (by simp [zd])
  cases q <;> first | exact hs | exact rp _ _

/-- **digest_replay_hides.** A create or an activate sent again under a kept Idempotency-Key answers the kept answer,
which shows no value. -/
theorem digest_replay_hides {s : DSt} (hs : KeptBare s) {k : Key} {o : DOut} (hk : s.kept k = some o)
    (c : Chain) (h : Bool) (n : RName) (i : Id) (b : Body) (v : Val) :
    (dstep zd D s (.create (some k) c h n i b v)).1 = o ∧ (dstep zd D s (.create (some k) c h n i b v)).1.2 = [] ∧
      (dstep zd D s (.activate (some k) c h n i v)).1 = o ∧ (dstep zd D s (.activate (some k) c h n i v)).1.2 = [] := by
  have := hs k o hk
  simp [dstep, dreplay, Option.bind, hk, this]

/-- **digest_not_written.** A create, replace or patch whose body names the Digest field is refused, whatever value
it sends. -/
theorem digest_not_written (E : DEngine) (g : Rows) (t : Val) {n : RName} {f : Field} (hd : D.dig n = some f) {b : Body}
    (hb : (b f).isSome = true) (c : Chain) (h : Bool) (i : Id) (v : Val) (pa : Bool) :
    create E D g t c h n i b v = .error (.invalid f) ∧ update D g pa n i b = .error (.invalid f) := by
  have : names D n b = some f := by simp [names, hd, hb]
  simp [create, update, this]

/-! ## The rows: distinct ids, distinct digests -/

/-- Two rows do not store one digest at `f`. -/
def Apart (f : Field) (a b : Row) : Prop := ∀ d, a.2 f = some d → b.2 f ≠ some d

/-- In each resource the ids are distinct and no two rows store one digest. -/
def RowsOk (D : DSch) (g : Rows) : Prop :=
  ∀ n, (g n).Pairwise (fun a b => a.1 ≠ b.1) ∧ ∀ f, D.dig n = some f → (g n).Pairwise (Apart f)

theorem pw_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: t, hp, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact Or.inl (hp.1 b hb')
    · exact Or.inr (hp.1 a ha')
    · exact pw_mem hp.2 ha' hb' hab

theorem ids_inj {l : List Row} (hl : l.Pairwise fun a b => a.1 ≠ b.1) {a b : Row} (ha : a ∈ l) (hb : b ∈ l)
    (e : a.1 = b.1) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases pw_mem hl ha hb hne with h | h
  · exact h e
  · exact h e.symm

theorem apart_inj {f : Field} {l : List Row} (hl : l.Pairwise (Apart f)) {a b : Row} (ha : a ∈ l) (hb : b ∈ l)
    {d : Val} (hda : a.2 f = some d) (hdb : b.2 f = some d) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases pw_mem hl ha hb hne with h | h
  · exact h d hda hdb
  · exact h d hdb hda

@[simp] theorem setAt_self (g : Rows) (n : RName) (l : List Row) : setAt g n l n = l := by simp [setAt]

theorem setAt_other (g : Rows) {n m : RName} (l : List Row) (h : m ≠ n) : setAt g n l m = g m := by simp [setAt, h]

theorem clash_false {g : Rows} {n : RName} {f : Field} {v : Val} (hd : D.dig n = some f) (h : clash D g n v = false) :
    ∀ p ∈ g n, p.2 f ≠ some (D.H v) := by
  intro p hp e
  simp only [clash, hd, List.any_eq_false] at h
  exact h p hp (by simp [e])

/-- With `clash` false, no row holds the digest of `v` as its previous digest either. -/
theorem clash_false_prev {g : Rows} {n : RName} {f e : Field} {v : Val} (hd : D.dig n = some f)
    (he : D.prev n = some e) (h : clash D g n v = false) : ∀ p ∈ g n, p.2 e ≠ some (D.H v) := by
  intro p hp h'
  simp only [clash, hd, List.any_eq_false] at h
  exact h p hp (by simp [he, h'])

/-- A value shown in `sh` whose digest `x` stores at `f`, and that no row of `g n` stored. -/
def Gen (D : DSch) (g : Rows) (n : RName) (sh : List Val) (f : Field) (x : Rec) : Prop :=
  ∃ v ∈ sh, x f = some (D.H v) ∧ ∀ p ∈ g n, p.2 f ≠ some (D.H v)

/-- What a step did to the rows, with `sh` the values its answer shows and `q` the request: nothing, a row added, a
row put in place of row `p` (its digest kept, or a pending row given a generated one), the rows of an id deleted by a
delete of that id. -/
inductive Did (D : DSch) (g : Rows) (sh : List Val) (q : DReq) : Rows → Prop
  | same : Did D g sh q g
  | add (n : RName) (i : Id) (x : Rec) (hi : ∀ p ∈ g n, p.1 ≠ i)
      (hx : ∀ f, D.dig n = some f → x f = none ∨ Gen D g n sh f x) : Did D g sh q (setAt g n (g n ++ [(i, x)]))
  | put (n : RName) (p : Row) (hp : p ∈ g n) (x : Rec)
      (hx : ∀ f, D.dig n = some f → x f = p.2 f ∨ (p.2 f = none ∧ Gen D g n sh f x)) :
      Did D g sh q (setAt g n ((g n).map fun r => if r.1 == p.1 then (p.1, x) else r))
  | del (n : RName) (i : Id) (hq : q = .delete n i) : Did D g sh q (setAt g n ((g n).filter fun r => r.1 != i))

theorem put_ok {g : Rows} {n : RName} {i : Id} {o : Option Rec} {x : Rec} {sh : List Val} {out : DOut} {g' : Rows}
    (h : put D g n i o x sh = .ok (out, g')) :
    out = (.one (hide (D.sch n) x), sh) ∧
      g' = setAt g n (if o.isNone then g n ++ [(i, x)] else (g n).map fun q => if q.1 == i then (i, x) else q) := by
  unfold put at h
  cases hc : check (D.sch n) (g n) i o x <;> rw [hc] at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp at h

/-- What an accepted create did: the body named no Digest field, the id was free, one row added; either it stores
no digest and shows nothing (a resource without a Digest field, or a chain that is not `persons`: pending), or a
`persons` chain with a holder got a fresh value, its digest stored and the value shown. -/
theorem create_cases (hw : DWF D) {g : Rows} {t : Val} {c : Chain} {h : Bool} {n : RName} {i : Id} {b : Body}
    {v : Val} {out : DOut} {g' : Rows} (hr : create zd D g t c h n i b v = .ok (out, g')) :
    names D n b = none ∧ (∀ p ∈ g n, p.1 ≠ i) ∧ ∃ x, g' = setAt g n (g n ++ [(i, x)]) ∧
      (out.1 = .one (hide (D.sch n) x) ∧
        ∀ f e, D.dig n = some f → D.prev n = some e → D.born n ≠ some e → e ≠ f → x e = none) ∧
      (((∀ f, D.dig n = some f → x f = none) ∧ out.2 = [] ∧ (D.dig n = none ∨ persons c = false)) ∨
        ∃ f, D.dig n = some f ∧ persons c = true ∧ h = true ∧ clash D g n v = false ∧ x f = some (D.H v) ∧
          out.2 = [v]) := by
  cases hn : names D n b with
  | some f => simp [create, hn] at hr
  | none =>
  cases ha : (g n).any (fun p => p.1 == i) with
  | true => simp [create, hn, ha] at hr
  | false =>
  have hi : ∀ p ∈ g n, p.1 ≠ i := by
    intro p hp e; have := List.any_eq_false.1 ha p hp; simp [e] at this
  have hb0 : ∀ f, D.dig n = some f → stamp D n t (build (D.sch n) none false b) f = none := by
    intro f hf
    have hne := hw.bornNe n f hf
    have hbf := names_none hf hn f (Or.inl rfl)
    simp [build, stamp, hne, hbf]
  have hpe : ∀ f e, D.dig n = some f → D.prev n = some e → D.born n ≠ some e →
      stamp D n t (build (D.sch n) none false b) e = none := by
    intro f e hf he hbe
    have hbe' := names_none hf hn e (Or.inr (Or.inl he))
    simp [build, stamp, hbe, hbe']
  cases hd : D.dig n with
  | none =>
    have e : create zd D g t c h n i b v = put D g n i none (build (D.sch n) none false b) [] := by
      simp [create, hn, ha, hd]
    rw [e] at hr
    obtain ⟨rfl, rfl⟩ := put_ok hr
    exact ⟨rfl, hi, _, rfl, ⟨rfl, fun f _ hf => by simp at hf⟩, Or.inl ⟨fun f hf => by simp at hf, rfl, Or.inl rfl⟩⟩
  | some f =>
    cases c with
    | none => simp [create, hn, ha, hd] at hr
    | some kc =>
    cases hc : persons (some kc) with
    | false =>
      have e : create zd D g t (some kc) h n i b v =
          put D g n i none (stamp D n t (build (D.sch n) none false b)) [] := by
        simp [create, hn, ha, hd, hc, zd]
      rw [e] at hr
      obtain ⟨rfl, rfl⟩ := put_ok hr
      exact ⟨rfl, hi, _, rfl, ⟨rfl, fun f' e hf' he hbe _ => hpe f' e (hd ▸ hf') he hbe⟩,
        Or.inl ⟨fun f' hf' => hb0 f' (hd ▸ hf'), rfl, Or.inr rfl⟩⟩
    | true =>
      cases h with
      | false => simp [create, hn, ha, hd, hc, zd] at hr
      | true =>
        cases hcl : clash D g n v with
        | true => simp [create, hn, ha, hd, hc, hcl, zd] at hr
        | false =>
          have e : create zd D g t (some kc) true n i b v =
              put D g n i none (setF f (D.H v) (stamp D n t (build (D.sch n) none false b))) [v] := by
            simp [create, hn, ha, hd, hc, hcl, zd]
          rw [e] at hr
          obtain ⟨rfl, rfl⟩ := put_ok hr
          refine ⟨rfl, hi, _, rfl, ⟨rfl, fun f' e hf' he hbe hef => ?_⟩, Or.inr ⟨f, rfl, rfl, rfl, rfl, by simp [setF], rfl⟩⟩
          obtain rfl := Option.some.inj hf'
          simp only [setF, hef, ↓reduceIte]
          exact hpe f e hd he hbe

/-- What an accepted activate did: a `persons` chain with a holder, on a pending row `p`, got a fresh value,
its digest stored in place of the row, the value shown. -/
theorem activate_cases {g : Rows} {t : Val} {c : Chain} {h : Bool} {n : RName} {i : Id} {v : Val} {out : DOut}
    {g' : Rows} (hr : activate zd D g t c h n i v = .ok (out, g')) :
    ∃ f, D.dig n = some f ∧ persons c = true ∧ h = true ∧ clash D g n v = false ∧ out.2 = [v] ∧
      ∃ p ∈ g n, p.1 = i ∧ p.2 f = none ∧ expired D n p.2 t = false ∧ out.1 = .one (hide (D.sch n) (setF f (D.H v) p.2)) ∧
        g' = setAt g n ((g n).map fun r => if r.1 == i then (i, setF f (D.H v) p.2) else r) := by
  cases hd : D.dig n with
  | none => simp [activate, hd] at hr
  | some f =>
  cases hp : (g n).find? (fun p => p.1 == i) with
  | none => simp [activate, hd, hp] at hr
  | some p =>
  cases hc : persons c
  · simp [activate, hd, hp, hc, zd] at hr
  cases h
  · simp [activate, hd, hp, hc, zd] at hr
  cases hs : (p.2 f).isSome with
  | true => simp [activate, hd, hp, hc, hs, zd] at hr
  | false =>
  cases hex : expired D n p.2 t with
  | true => simp [activate, hd, hp, hc, hs, hex, zd] at hr
  | false =>
  cases hcl : clash D g n v with
  | true => simp [activate, hd, hp, hc, hs, hex, hcl, zd] at hr
  | false =>
  have e : activate zd D g t c true n i v = put D g n i (some p.2) (setF f (D.H v) p.2) [v] := by
    simp [activate, hd, hp, hc, hs, hex, hcl, zd]
  rw [e] at hr
  obtain ⟨rfl, rfl⟩ := put_ok hr
  have hpi : p.1 = i := by simpa using List.find?_some hp
  exact ⟨f, rfl, rfl, rfl, rfl, rfl, p, List.mem_of_find?_eq_some hp, hpi, by simpa using hs, hex, rfl, by simp⟩

theorem update_cases {g : Rows} {pa : Bool} {n : RName} {i : Id} {b : Body} {out : DOut} {g' : Rows}
    (hr : update D g pa n i b = .ok (out, g')) :
    names D n b = none ∧ out.2 = [] ∧ ∃ p ∈ g n, p.1 = i ∧
      g' = setAt g n ((g n).map fun r => if r.1 == i then (i, keepBorn D n p.2 (build (D.sch n) (some p.2) pa b)) else r) := by
  cases hn : names D n b with
  | some f => simp [update, hn] at hr
  | none =>
  cases hp : (g n).find? (fun p => p.1 == i) with
  | none => simp [update, hn, hp] at hr
  | some p =>
  have e : update D g pa n i b = put D g n i (some p.2) (keepBorn D n p.2 (build (D.sch n) (some p.2) pa b)) [] := by
    simp [update, hn, hp]
  rw [e] at hr
  obtain ⟨rfl, rfl⟩ := put_ok hr
  exact ⟨rfl, rfl, p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, by simp⟩

theorem delete_cases {g : Rows} {n : RName} {i : Id} {out : DOut} {g' : Rows} (hr : delete D g n i = .ok (out, g')) :
    out.2 = [] ∧ g' = setAt g n ((g n).filter fun r => r.1 != i) := by
  cases hp : (g n).find? (fun p => p.1 == i) with
  | none => simp [delete, hp] at hr
  | some p =>
    simp only [delete, hp, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, rfl⟩

theorem build_dig (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {b : Body} (hn : names D n b = none)
    (o : Rec) (pa : Bool) : build (D.sch n) (some o) pa b f = o f := by
  have hbf : b f = none := names_none hd hn f (Or.inl rfl)
  simp [build, hbf, hw.sec n f hd]

theorem keepBorn_dig (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {b : Body}
    (hn : names D n b = none) (o : Rec) (pa : Bool) : keepBorn D n o (build (D.sch n) (some o) pa b) f = o f := by
  unfold keepBorn
  split
  · rfl
  · exact build_dig hw hd hn o pa

theorem step_did (hw : DWF D) (s : DSt) (q : DReq) : Did D s.rows (dstep zd D s q).1.2 q (dstep zd D s q).2.rows := by
  have rp : ∀ k r, (∀ o g', r = .ok (o, g') → Did D s.rows o.2 q g') →
      Did D s.rows (dreplay zd s k r).1.2 q (dreplay zd s k r).2.rows := by
    intro k r hr
    unfold dreplay
    cases k.bind s.kept with
    | some o => exact .same
    | none =>
      cases r with
      | error e => exact .same
      | ok og => rcases og with ⟨o, g'⟩; exact hr o g' rfl
  cases q with
  | get => exact .same
  | list => exact .same
  | aggregate => exact .same
  | create k c h n i b v =>
    refine rp k _ fun o g' hr => ?_
    obtain ⟨_, hi, x, rfl, _, hx⟩ := create_cases hw hr
    refine .add n i x hi fun f hf => ?_
    rcases hx with ⟨h0, _, _⟩ | ⟨f', hf', _, _, hcl, hxf, ho⟩
    · exact Or.inl (h0 f hf)
    · rw [hf] at hf'; cases hf'
      exact Or.inr ⟨v, by simp [ho], hxf, clash_false hf hcl⟩
  | activate k c h n i v =>
    refine rp k _ fun o g' hr => ?_
    obtain ⟨f, hd, _, _, hcl, ho, p, hp, hpi, hpn, _, _, rfl⟩ := activate_cases hr
    subst hpi
    refine .put n p hp _ fun f' hf' => ?_
    rw [hd] at hf'; cases hf'
    exact Or.inr ⟨hpn, v, by simp [ho], by simp [setF], clash_false hd hcl⟩
  | update k pa n i b =>
    refine rp k _ fun o g' hr => ?_
    obtain ⟨hn, _, p, hp, hpi, rfl⟩ := update_cases hr
    subst hpi
    exact .put n p hp _ fun f hf => Or.inl (keepBorn_dig hw hf hn p.2 pa)
  | delete n i =>
    refine rp none _ fun o g' hr => ?_
    obtain ⟨_, rfl⟩ := delete_cases hr
    exact .del n i rfl
  | tick => exact .same

theorem rowsOk_did {g g' : Rows} {sh : List Val} {q : DReq} (ho : RowsOk D g) (hd : Did D g sh q g') :
    RowsOk D g' := by
  cases hd with
  | same => exact ho
  | add n i x hi hx =>
    intro m
    by_cases hm : m = n
    · subst hm
      rw [setAt_self]
      refine ⟨List.pairwise_append.2 ⟨(ho m).1, by simp, fun a ha b hb => ?_⟩,
        fun f hf => List.pairwise_append.2 ⟨(ho m).2 f hf, by simp, fun a ha b hb => ?_⟩⟩
      · simp only [List.mem_singleton] at hb; subst hb; exact hi a ha
      · simp only [List.mem_singleton] at hb; subst hb
        intro d had hxd
        rcases hx f hf with h0 | ⟨v, _, hxv, hfr⟩
        · simp [h0] at hxd
        · simp only [hxv, Option.some.injEq] at hxd; subst hxd
          exact hfr a ha had
    · rw [setAt_other _ _ hm]; exact ho m
  | put n p hp x hx =>
    intro m
    by_cases hm : m = n
    · subst hm
      rw [setAt_self]
      have hid := (ho m).1
      refine ⟨?_, fun f hf => ?_⟩
      · rw [List.pairwise_map]
        refine hid.imp ?_
        intro a b hab
        split <;> split <;> simp_all
      · rw [List.pairwise_map]
        refine (hid.and ((ho m).2 f hf)).imp_of_mem ?_
        intro a b ha hb hab
        obtain ⟨hne, hap⟩ := hab
        by_cases ea : a.1 = p.1 <;> by_cases eb : b.1 = p.1
        · exact absurd (ea.trans eb.symm) hne
        · have : a = p := ids_inj hid ha hp ea
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, eb, beq_iff_eq]
          intro d hxd
          rcases hx f hf with e | ⟨_, v, _, hxv, hfr⟩
          · simp only [e] at hxd; exact hap d hxd
          · simp only [hxv, Option.some.injEq] at hxd; subst hxd; exact hfr b hb
        · have : b = p := ids_inj hid hb hp eb
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, ea, beq_iff_eq]
          intro d had hxd
          rcases hx f hf with e | ⟨_, v, _, hxv, hfr⟩
          · simp only [e] at hxd; exact hap d had hxd
          · simp only [hxv, Option.some.injEq] at hxd; subst hxd; exact hfr a ha had
        · simp only [ea, eb, beq_iff_eq, ↓reduceIte]; exact hap
    · rw [setAt_other _ _ hm]; exact ho m
  | del n i _ =>
    intro m
    by_cases hm : m = n
    · subst hm
      rw [setAt_self]
      exact ⟨(ho m).1.filter _, fun f hf => ((ho m).2 f hf).filter _⟩
    · rw [setAt_other _ _ hm]; exact ho m

/-- **digest_unique.** Every step keeps the ids of each resource distinct and no two of its rows storing one digest
(the Digest field's unique index, and the id taken check). -/
theorem digest_unique (hw : DWF D) {s : DSt} (ho : RowsOk D s.rows) (q : DReq) : RowsOk D (dstep zd D s q).2.rows :=
  rowsOk_did ho (step_did hw s q)

theorem rowsOk_run (hw : DWF D) : ∀ (qs : List DReq) {s : DSt}, RowsOk D s.rows → RowsOk D (dlast zd D s qs).rows
  | [], _, ho => ho
  | q :: qs, _, ho => rowsOk_run hw qs (digest_unique hw ho q)

/-- Two rows of a resource that store one digest are one row. -/
theorem one_row_per_digest {g : Rows} (ho : RowsOk D g) {n : RName} {f : Field} (hd : D.dig n = some f) {a b : Row}
    (ha : a ∈ g n) (hb : b ∈ g n) {d : Val} (hda : a.2 f = some d) (hdb : b.2 f = some d) : a = b :=
  apart_inj ((ho n).2 f hd) ha hb hda hdb

/-! ## The lookup -/

/-- **digest_lookup_eq.** The lookup by a presented value `p` finds row `i` iff row `i` is live (in the rows) and
stores the digest of `p`. -/
theorem digest_lookup_eq {g : Rows} (ho : RowsOk D g) {n : RName} {f : Field} (hd : D.dig n = some f) (p : Val)
    (i : Id) : authn D g n p = some i ↔ ∃ x, (i, x) ∈ g n ∧ x f = some (D.H p) := by
  unfold authn
  rw [hd]
  dsimp only
  cases hr : (g n).find? (fun q => q.2 f == some (D.H p)) with
  | none =>
    constructor
    · intro h; simp at h
    · rintro ⟨x, hx, hxp⟩
      rw [List.find?_eq_none] at hr
      exact (hr _ hx (by simp [hxp])).elim
  | some r =>
    have hr1 := List.mem_of_find?_eq_some hr
    have hr2 : r.2 f = some (D.H p) := by simpa using List.find?_some hr
    try rw [hr]
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨r.2, hr1, hr2⟩
    · rintro ⟨x, hx, hxp⟩; rw [apart_inj ((ho n).2 f hd) hr1 hx hr2 hxp]

/-- The lookup reads the rows only through each row's id and stored digest. -/
theorem authn_proj (g : Rows) {n : RName} {f : Field} (hd : D.dig n = some f) (p : Val) :
    authn D g n p = (((g n).map fun q => (q.1, q.2 f)).find? fun r => r.2 == some (D.H p)).map (·.1) := by
  simp [authn, hd, List.find?_map, Option.map_map, Function.comp_def]

/-- A pending row (no stored digest) is found by no presented value. -/
theorem pending_not_found {g : Rows} (ho : RowsOk D g) {n : RName} {f : Field} (hd : D.dig n = some f) {i : Id}
    {x : Rec} (hx : (i, x) ∈ g n) (hn : x f = none) (p : Val) : authn D g n p ≠ some i := by
  intro h
  obtain ⟨y, hy, hyp⟩ := (digest_lookup_eq ho hd p i).1 h
  have := ids_inj (ho n).1 hy hx rfl
  simp only [Prod.mk.injEq, true_and] at this
  subst this; simp [hn] at hyp

/-- A key created by a chain that is not `persons` (an agent, a service or an unknown kind, or any `Via`) is pending:
its answer shows no value, and right after the create no presented value finds it. Every later state:
`pending_never_authenticates`. -/
theorem pending_not_found_at_create (hw : DWF D) {g : Rows} (ho : RowsOk D g) {t : Val} {c : Chain} {h : Bool} {n : RName}
    {i : Id} {b : Body} {v : Val} {f : Field} (hd : D.dig n = some f) (hc : persons c = false) {out : DOut} {g' : Rows}
    (hr : create zd D g t c h n i b v = .ok (out, g')) : out.2 = [] ∧ ∀ p, authn D g' n p ≠ some i := by
  have ho' : RowsOk D g' := by
    obtain ⟨_, hi, x, rfl, _, hx⟩ := create_cases hw hr
    refine rowsOk_did (q := .get 0 0 []) (sh := out.2) ho (.add n i x hi fun f' hf' => ?_)
    rcases hx with ⟨h0, _, _⟩ | ⟨_, _, hc', _⟩
    · exact Or.inl (h0 f' hf')
    · rw [hc] at hc'; cases hc'
  obtain ⟨_, _, x, rfl, _, hx⟩ := create_cases hw hr
  rcases hx with ⟨h0, ho2, _⟩ | ⟨_, _, hc', _⟩
  · exact ⟨ho2, pending_not_found ho' hd (by simp) (h0 f hd)⟩
  · rw [hc] at hc'; cases hc'

/-! ## A value is answered only to a person with no `Via`, once -/

/-- **plaintext_persons.** A step whose answer shows a value is a create or an activate by `persons` (a known person
with no `Via`, story 18.5; the first law's wider set is `plaintext_persons_via`) with a holder (a replay shows none). -/
theorem plaintext_persons (hw : DWF D) {s : DSt} (hs : KeptBare s) (q : DReq) (h : (dstep zd D s q).1.2 ≠ []) :
    ∃ k c n i v, persons c = true ∧ ((∃ b, q = .create k c true n i b v) ∨ q = .activate k c true n i v) := by
  have rp : ∀ k r, (dreplay zd s k r).1.2 ≠ [] → ∃ o g', r = .ok (o, g') ∧ (dreplay zd s k r).1.2 = o.2 := by
    intro k r h
    unfold dreplay at h ⊢
    cases k with
    | none =>
      cases r with
      | error e => exact absurd rfl h
      | ok og => exact ⟨og.1, og.2, rfl, rfl⟩
    | some k₀ =>
      cases hk : s.kept k₀ with
      | some o => simp only [Option.bind, hk] at h; exact absurd (hs k₀ o hk) h
      | none =>
        simp only [Option.bind, hk] at h ⊢
        cases r with
        | error e => exact absurd rfl h
        | ok og => exact ⟨og.1, og.2, rfl, rfl⟩
  cases q with
  | get => exact absurd rfl h
  | list => exact absurd rfl h
  | aggregate => exact absurd rfl h
  | create k c hh n i b v =>
    obtain ⟨o, g', hr, e⟩ := rp _ _ h
    obtain ⟨_, _, x, _, _, hx⟩ := create_cases hw hr
    rcases hx with ⟨_, h0, _⟩ | ⟨_, _, hc, rfl, _⟩
    · exact absurd (e.trans h0) h
    · exact ⟨k, c, n, i, v, hc, Or.inl ⟨b, rfl⟩⟩
  | activate k c hh n i v =>
    obtain ⟨o, g', hr, _⟩ := rp _ _ h
    obtain ⟨_, _, hc, rfl, _⟩ := activate_cases hr
    exact ⟨k, c, n, i, v, hc, Or.inr rfl⟩
  | update k pa n i b =>
    obtain ⟨o, g', hr, e⟩ := rp _ _ h
    exact absurd (e.trans (update_cases hr).2.1) h
  | delete n i =>
    obtain ⟨o, g', hr, e⟩ := rp _ _ h
    exact absurd (e.trans (delete_cases hr).1) h
  | tick => exact absurd rfl h

/-! ### The narrow set of story 18.5: a known person with no `Via`

`persons` (the engine's gate, `model.Actor.Persons()`) is inside the wide set of the first law (`personsVia`), so the
guarantee of `plaintext_persons` is kept as `plaintext_persons_via`, and strictly stronger: a delegated principal (a
`Via`, whatever its kinds) is never shown a value. -/

/-- The narrow set is a subset of the wide one (the first law's set). -/
theorem persons_sub_via {c : Chain} (h : persons c = true) : personsVia c = true := by
  rcases c with _ | ⟨k, via⟩
  · simp [persons] at h
  · cases k <;> cases via <;> simp_all [persons, personsVia]

/-- The narrow set is exactly a known person with no `Via`. -/
theorem persons_iff {c : Chain} : persons c = true ↔ c = some (.person, []) := by
  rcases c with _ | ⟨k, via⟩
  · simp [persons]
  · cases k <;> cases via <;> simp [persons]

/-- A principal with a `Via` (a delegate acts for it: an agent, a handler's principal, another person) is never in it. -/
theorem delegated_not_persons (k : Kind) (v : Kind) (vs : List Kind) : persons (some (k, v :: vs)) = false := by
  cases k <;> rfl

/-- The inclusion is strict (`personsVia` alone would show a value to a person acting through a person), so the law is
a real narrowing. -/
theorem persons_strictly_narrower :
    personsVia (some (.person, [.person])) = true ∧ persons (some (.person, [.person])) = false := by decide

/-- The engine's gate is `persons`. -/
theorem gate_zd (c : Chain) : gate zd c = persons c := rfl

/-- **plaintext_persons, wide form.** The first law's guarantee, kept: a step whose answer shows a value is a create or an
activate with a holder by a known chain of persons (the acting principal and every principal of its `Via` of kind
`person`). -/
theorem plaintext_persons_via (hw : DWF D) {s : DSt} (hs : KeptBare s) (q : DReq) (h : (dstep zd D s q).1.2 ≠ []) :
    ∃ k c n i v, personsVia c = true ∧ ((∃ b, q = .create k c true n i b v) ∨ q = .activate k c true n i v) := by
  obtain ⟨k, c, n, i, v, hc, hq⟩ := plaintext_persons hw hs q h
  exact ⟨k, c, n, i, v, persons_sub_via hc, hq⟩

/-- **plaintext_no_via.** A step whose answer shows a value is a create or an activate with a holder by the principal
`(person, no Via)` itself: never an agent, a service, an unknown kind, a handler's principal, nor any delegate. A
person's `Do` is such a request, and gets nothing more than REST would. -/
theorem plaintext_no_via (hw : DWF D) {s : DSt} (hs : KeptBare s) (q : DReq) (h : (dstep zd D s q).1.2 ≠ []) :
    ∃ k n i v, (∃ b, q = .create k (some (.person, [])) true n i b v) ∨ q = .activate k (some (.person, [])) true n i v := by
  obtain ⟨k, c, n, i, v, hc, hq⟩ := plaintext_persons hw hs q h
  obtain rfl := persons_iff.1 hc
  exact ⟨k, n, i, v, hq⟩

/-- A create with no principal, of a resource with a Digest field, is refused. -/
theorem no_principal_refused (E : DEngine) (g : Rows) (t : Val) {n : RName} {f : Field} (hd : D.dig n = some f) (h : Bool)
    (i : Id) (b : Body) (v : Val) (out : DOut) (g' : Rows) : create E D g t none h n i b v ≠ .ok (out, g') := by
  unfold create
  cases names D n b with
  | some _ => simp
  | none =>
  simp only
  split
  · simp
  · simp [hd]

/-- A create by a `persons` chain (a known person with no `Via`) with no holder (a batch, a hook's Writer, `z0.Writer`,
a flow) of a resource with a Digest field is refused. It claims nothing of a person acting via another principal: such
a chain is not `persons`, and gets a pending row (`pending_not_found_at_create`), not a refusal. -/
theorem person_without_holder_refused (hw : DWF D) {g : Rows} {t : Val} {c : Chain} {n : RName} {i : Id} {b : Body} {v : Val} {f : Field}
    (hd : D.dig n = some f) (hc : persons c = true) (out : DOut) (g' : Rows) :
    create zd D g t c false n i b v ≠ .ok (out, g') := by
  intro hr
  obtain ⟨_, _, _, _, _, hx⟩ := create_cases hw hr
  rcases hx with ⟨_, _, h0 | h0⟩ | ⟨_, _, _, h0, _⟩
  · rw [hd] at h0; cases h0
  · rw [hc] at h0; cases h0
  · cases h0

/-- Every digest stored after a step was stored before it, or is the digest of a value its answer shows. -/
theorem digest_shown (hw : DWF D) (s : DSt) (q : DReq) {n : RName} {f : Field} (hd : D.dig n = some f) {r : Row}
    (hr : r ∈ (dstep zd D s q).2.rows n) {d : Val} (hrd : r.2 f = some d) :
    (∃ r₀ ∈ s.rows n, r₀.2 f = some d) ∨ ∃ v ∈ (dstep zd D s q).1.2, D.H v = d := by
  have hdid := step_did hw s q
  generalize (dstep zd D s q).1.2 = sh at *
  generalize (dstep zd D s q).2.rows = g' at *
  cases hdid with
  | same => exact Or.inl ⟨r, hr, hrd⟩
  | add m i x hi hx =>
    by_cases hm : n = m
    · subst hm
      rw [setAt_self, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact Or.inl ⟨r, hr, hrd⟩
      · rcases hx f hd with h0 | ⟨v, hv, hxv, _⟩
        · simp [h0] at hrd
        · simp only [hxv, Option.some.injEq] at hrd; exact Or.inr ⟨v, hv, hrd⟩
    · rw [setAt_other _ _ hm] at hr; exact Or.inl ⟨r, hr, hrd⟩
  | put m p hp x hx =>
    by_cases hm : n = m
    · subst hm
      rw [setAt_self, List.mem_map] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      by_cases ea : a.1 = p.1
      · simp only [ea, beq_self_eq_true, ↓reduceIte] at hrd
        rcases hx f hd with e | ⟨_, v, hv, hxv, _⟩
        · rw [e] at hrd; exact Or.inl ⟨p, hp, hrd⟩
        · simp only [hxv, Option.some.injEq] at hrd; exact Or.inr ⟨v, hv, hrd⟩
      · simp only [ea, beq_iff_eq, ↓reduceIte] at hrd; exact Or.inl ⟨a, ha, hrd⟩
    · rw [setAt_other _ _ hm] at hr; exact Or.inl ⟨r, hr, hrd⟩
  | del m i _ =>
    by_cases hm : n = m
    · subst hm
      rw [setAt_self] at hr
      exact Or.inl ⟨r, (List.mem_filter.1 hr).1, hrd⟩
    · rw [setAt_other _ _ hm] at hr; exact Or.inl ⟨r, hr, hrd⟩

/-- Every digest stored after a run was stored at its start, or is the digest of a value some answer of the run
showed. -/
theorem stored_was_shown (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) :
    ∀ (qs : List DReq) (s : DSt), ∀ r ∈ (dlast zd D s qs).rows n, ∀ d, r.2 f = some d →
      (∃ r₀ ∈ s.rows n, r₀.2 f = some d) ∨ ∃ o ∈ drun zd D s qs, ∃ v ∈ o.2, D.H v = d
  | [], s, r, hr, d, hrd => Or.inl ⟨r, hr, hrd⟩
  | q :: qs, s, r, hr, d, hrd => by
    rcases stored_was_shown hw hd qs (dstep zd D s q).2 r hr d hrd with ⟨r₀, hr₀, hd₀⟩ | ⟨o, ho, v, hv, e⟩
    · rcases digest_shown hw s q hd hr₀ hd₀ with h | ⟨v, hv, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self .., v, hv, e⟩
    · exact Or.inr ⟨o, List.mem_cons_of_mem _ ho, v, hv, e⟩

/-- **digest_nested_none.** From a state that stores no digest, every digest stored after any run is the digest of a
value that an answer of the run showed: no record holds a key no answer gave (a create with no holder by a `persons`
chain is refused, `person_without_holder_refused`; a chain that is not `persons` stores none). -/
theorem digest_nested_none (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) (s : DSt)
    (h0 : ∀ r ∈ s.rows n, r.2 f = none) (qs : List DReq) :
    ∀ r ∈ (dlast zd D s qs).rows n, ∀ d, r.2 f = some d → ∃ o ∈ drun zd D s qs, ∃ v ∈ o.2, D.H v = d := by
  intro r hr d hrd
  rcases stored_was_shown hw hd qs s r hr d hrd with ⟨r₀, hr₀, e⟩ | h
  · rw [h0 r₀ hr₀] at e; cases e
  · exact h

/-! ## A row with no digest is found only after a value was answered at it -/

/-- Row `i` of a resource stores no digest at `f`: it is pending, or not in the rows. -/
def NoDig (f : Field) (l : List Row) (i : Id) : Prop := ∀ p ∈ l, p.1 = i → p.2 f = none

instance (f : Field) (l : List Row) (i : Id) : Decidable (NoDig f l i) := by unfold NoDig; infer_instance

theorem not_nodig {f : Field} {l : List Row} {i : Id} (h : ¬ NoDig f l i) : ∃ p ∈ l, p.1 = i ∧ p.2 f ≠ none :=
  Classical.byContradiction fun hne => h fun p hp hpi => Classical.byContradiction fun hpf => hne ⟨p, hp, hpi, hpf⟩

/-- The resource and id a create or an activate acts on. -/
def target : DReq → Option (RName × Id)
  | .create _ _ _ n i _ _ => some (n, i)
  | .activate _ _ _ n i _ => some (n, i)
  | _ => none

theorem replay_cases (s : DSt) (k : Option Key) (r : Except Err (DOut × Rows)) :
    (dreplay zd s k r).2.rows = s.rows ∨
      ∃ o g', r = .ok (o, g') ∧ (dreplay zd s k r).1 = o ∧ (dreplay zd s k r).2.rows = g' := by
  unfold dreplay
  cases k.bind s.kept with
  | some o => exact Or.inl rfl
  | none =>
    cases r with
    | error e => exact Or.inl rfl
    | ok og => exact Or.inr ⟨og.1, og.2, rfl, rfl, rfl⟩

/-- A step that gives a digest to a row with none is a create or an activate of that row whose answer shows a
value. -/
theorem nodig_step (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {i : Id} (s : DSt) (q : DReq)
    (h0 : NoDig f (s.rows n) i) (h1 : ¬ NoDig f ((dstep zd D s q).2.rows n) i) :
    target q = some (n, i) ∧ (dstep zd D s q).1.2 ≠ [] := by
  have rp : ∀ k r, (∀ o g', r = .ok (o, g') → ¬ NoDig f (g' n) i → target q = some (n, i) ∧ o.2 ≠ []) →
      dstep zd D s q = dreplay zd s k r → target q = some (n, i) ∧ (dstep zd D s q).1.2 ≠ [] := by
    intro k r hr e
    rw [e] at h1 ⊢
    rcases replay_cases s k r with e' | ⟨o, g', rfl, e1, e2⟩
    · rw [e'] at h1; exact absurd h0 h1
    · rw [e1]; rw [e2] at h1; exact hr o g' rfl h1
  cases q with
  | get => exact absurd h0 h1
  | list => exact absurd h0 h1
  | aggregate => exact absurd h0 h1
  | create k c h m j b v =>
    refine rp k _ (fun o g' hr hn => ?_) rfl
    obtain ⟨_, _, x, rfl, _, hx⟩ := create_cases hw hr
    by_cases hm : n = m
    · subst hm
      obtain ⟨p, hp, hpi, hpf⟩ := not_nodig hn
      rw [setAt_self, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact absurd (h0 p hp hpi) hpf
      · rcases hx with ⟨hx0, _, _⟩ | ⟨_, _, _, _, _, _, ho⟩
        · exact absurd (hx0 f hd) hpf
        · exact ⟨by simp only at hpi; simp [target, hpi], by simp [ho]⟩
    · rw [setAt_other _ _ hm] at hn; exact absurd h0 hn
  | activate k c h m j v =>
    refine rp k _ (fun o g' hr hn => ?_) rfl
    obtain ⟨_, _, _, _, _, ho, p, _, _, _, _, _, rfl⟩ := activate_cases hr
    by_cases hm : n = m
    · subst hm
      obtain ⟨_, hp, hai, haf⟩ := not_nodig hn
      rw [setAt_self, List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      by_cases ea : a.1 = j
      · simp only [ea, beq_self_eq_true, ↓reduceIte] at hai
        exact ⟨by simp [target, hai], by simp [ho]⟩
      · simp only [ea, beq_iff_eq, ↓reduceIte] at hai haf
        exact absurd (h0 a ha hai) haf
    · rw [setAt_other _ _ hm] at hn; exact absurd h0 hn
  | update k pa m j b =>
    refine rp k _ (fun o g' hr hn => absurd ?_ hn) rfl
    obtain ⟨hnm, _, p, hp, hpi, rfl⟩ := update_cases hr
    by_cases hm : n = m
    · subst hm
      intro r hr' hri
      rw [setAt_self, List.mem_map] at hr'
      obtain ⟨a, ha, rfl⟩ := hr'
      by_cases ea : a.1 = j
      · simp only [ea, beq_self_eq_true, ↓reduceIte] at hri ⊢
        rw [keepBorn_dig hw hd hnm]; exact h0 p hp (hpi.trans hri)
      · simp only [ea, beq_iff_eq, ↓reduceIte] at hri ⊢; exact h0 a ha hri
    · rw [setAt_other _ _ hm]; exact h0
  | delete m j =>
    refine rp none _ (fun o g' hr hn => absurd ?_ hn) rfl
    obtain ⟨_, rfl⟩ := delete_cases hr
    by_cases hm : n = m
    · subst hm; rw [setAt_self]; intro r hr' hri; exact h0 r (List.mem_filter.1 hr').1 hri
    · rw [setAt_other _ _ hm]; exact h0
  | tick => exact absurd h0 h1

/-- A row with no digest at a run's start that holds one at its end got it at a step of the run at its id (a create
or an activate of that row) whose answer showed a value. -/
theorem digest_needs_shown_step (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {i : Id} :
    ∀ (qs : List DReq) (s : DSt), NoDig f (s.rows n) i → ¬ NoDig f ((dlast zd D s qs).rows n) i →
      ∃ pre q post, qs = pre ++ q :: post ∧ target q = some (n, i) ∧ (dstep zd D (dlast zd D s pre) q).1.2 ≠ []
  | [], _, h0, h1 => absurd h0 h1
  | q :: qs, s, h0, h1 => by
    by_cases hm : NoDig f ((dstep zd D s q).2.rows n) i
    · obtain ⟨pre, q', post, e, ht, hs⟩ := digest_needs_shown_step hw hd qs _ hm h1
      exact ⟨q :: pre, q', post, by simp [e], ht, hs⟩
    · obtain ⟨ht, hs⟩ := nodig_step hw hd s q h0 hm
      exact ⟨[], q, qs, rfl, ht, hs⟩

theorem keptBare_run (D : DSch) : ∀ (qs : List DReq) {s : DSt}, KeptBare s → KeptBare (dlast zd D s qs)
  | [], _, hs => hs
  | q :: qs, _, hs => keptBare_run D qs (kept_bare_step D hs q)

/-- **pending_never_authenticates.** After any run, a row that held no digest at the run's start (pending, or not in
the rows) and that some presented value finds was given its digest at a step of the run at that row's id (an
`activate`, or a create after a delete) whose answer showed the value to a `persons` chain (a known person with no
`Via`) with a holder. A pending row that no such step touches is never found. -/
theorem pending_never_authenticates (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {s : DSt}
    (hs : KeptBare s) {i : Id} (h0 : NoDig f (s.rows n) i) (qs : List DReq) {p : Val}
    (ha : authn D (dlast zd D s qs).rows n p = some i) :
    ∃ pre q post, qs = pre ++ q :: post ∧ (dstep zd D (dlast zd D s pre) q).1.2 ≠ [] ∧
      ∃ k c v, persons c = true ∧ ((∃ b, q = .create k c true n i b v) ∨ q = .activate k c true n i v) := by
  have h1 : ¬ NoDig f ((dlast zd D s qs).rows n) i := by
    intro hn
    simp only [authn, hd] at ha
    cases hr : ((dlast zd D s qs).rows n).find? (fun q => q.2 f == some (D.H p)) with
    | none => rw [hr] at ha; cases ha
    | some r =>
      rw [hr] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      have := List.find?_some hr
      simp [hn r (List.mem_of_find?_eq_some hr) ha] at this
  obtain ⟨pre, q, post, e, ht, hsh⟩ := digest_needs_shown_step hw hd qs s h0 h1
  obtain ⟨k, c, m, j, v, hc, hq⟩ := plaintext_persons hw (keptBare_run D pre hs) q hsh
  refine ⟨pre, q, post, e, hsh, k, c, v, hc, ?_⟩
  rcases hq with ⟨b, rfl⟩ | rfl
  · simp only [target, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact Or.inl ⟨b, rfl⟩
  · simp only [target, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact Or.inr rfl

/-! ## A key is activated at most once -/

/-- An activate of a key that holds a digest is refused. -/
theorem activate_refused_when_active {g : Rows} (ho : RowsOk D g) {n : RName} {f : Field} (hd : D.dig n = some f)
    {i : Id} {x : Rec} {d : Val} (hx : (i, x) ∈ g n) (hxd : x f = some d) (c : Chain) (h : Bool) (v : Val)
    (out : DOut) (g' : Rows) {t : Val} : activate zd D g t c h n i v ≠ .ok (out, g') := by
  intro hr
  obtain ⟨f', hd', _, _, _, _, p, hp, hpi, hpn, _⟩ := activate_cases hr
  rw [hd] at hd'; cases hd'
  have := ids_inj (ho n).1 hp hx hpi
  subst this; simp [hxd] at hpn

/-- An accepted activate leaves the row holding the digest of the value it showed. -/
theorem activate_makes_active {g : Rows} {c : Chain} {h : Bool} {n : RName} {i : Id} {v : Val} {out : DOut}
    {g' : Rows} {t : Val} (hr : activate zd D g t c h n i v = .ok (out, g')) :
    ∃ f y, D.dig n = some f ∧ (i, y) ∈ g' n ∧ y f = some (D.H v) ∧ out.2 = [v] := by
  obtain ⟨f, hd, _, _, _, ho, p, hp, hpi, _, _, _, rfl⟩ := activate_cases hr
  refine ⟨f, setF f (D.H v) p.2, hd, ?_, by simp [setF], ho⟩
  rw [setAt_self, List.mem_map]
  exact ⟨p, hp, by simp [hpi]⟩

/-- A key that holds a digest keeps it, at every step that does not delete it. -/
theorem active_stays (hw : DWF D) {s : DSt} (ho : RowsOk D s.rows) {n : RName} {f : Field} (hd : D.dig n = some f)
    {i : Id} {x : Rec} {d : Val} (hx : (i, x) ∈ s.rows n) (hxd : x f = some d) (q : DReq)
    (hq : ∀ n' i', q = .delete n' i' → n' = n → i' ≠ i) :
    ∃ y, (i, y) ∈ (dstep zd D s q).2.rows n ∧ y f = some d := by
  have hdid := step_did hw s q
  generalize (dstep zd D s q).1.2 = sh at *
  generalize (dstep zd D s q).2.rows = g' at *
  cases hdid with
  | same => exact ⟨x, hx, hxd⟩
  | add m j y _ _ =>
    by_cases hm : n = m
    · subst hm; exact ⟨x, by simp [hx], hxd⟩
    · exact ⟨x, by rw [setAt_other _ _ hm]; exact hx, hxd⟩
  | put m p hp y hy =>
    by_cases hm : n = m
    · subst hm
      by_cases ei : i = p.1
      · have : (i, x) = p := ids_inj (ho n).1 hx hp ei
        subst this
        refine ⟨y, ?_, ?_⟩
        · rw [setAt_self, List.mem_map]; exact ⟨(i, x), hx, by simp⟩
        · rcases hy f hd with e | ⟨e, _⟩
          · rw [e]; exact hxd
          · simp [hxd] at e
      · refine ⟨x, ?_, hxd⟩
        rw [setAt_self, List.mem_map]; exact ⟨(i, x), hx, by simp [ei]⟩
    · exact ⟨x, by rw [setAt_other _ _ hm]; exact hx, hxd⟩
  | del m j e =>
    by_cases hm : n = m
    · subst hm
      have := hq n j e rfl
      refine ⟨x, ?_, hxd⟩
      rw [setAt_self, List.mem_filter]; exact ⟨hx, by simp [Ne.symm this]⟩
    · exact ⟨x, by rw [setAt_other _ _ hm]; exact hx, hxd⟩

/-- **activated_at_most_once.** Once a key holds a digest, every activate of it in a run that does not delete it is
answered without a value (refused, or a replay of a kept answer). -/
theorem activated_at_most_once (hw : DWF D) {n : RName} {f : Field} (hd : D.dig n = some f) {i : Id} :
    ∀ (qs : List DReq) (s : DSt) {x : Rec} {d : Val}, RowsOk D s.rows → KeptBare s → (i, x) ∈ s.rows n →
      x f = some d → (∀ q ∈ qs, ∀ n' i', q = .delete n' i' → n' = n → i' ≠ i) →
      ∀ p ∈ qs.zip (drun zd D s qs), ∀ k c h v, p.1 = .activate k c h n i v → p.2.2 = []
  | [], _, _, _, _, _, _, _, _, p, hp => by simp at hp
  | q :: qs, s, x, d, ho, hs, hx, hxd, hq, p, hp => by
    simp only [drun, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro k c h v e
      simp only at e
      subst e
      simp only [dstep, dreplay]
      cases hk : k.bind s.kept with
      | some o =>
        cases k with
        | none => simp at hk
        | some k₀ => exact hs k₀ o (by simpa using hk)
      | none =>
        cases hr : activate zd D s.rows s.now c h n i v with
        | error e => rfl
        | ok og => exact absurd hr (activate_refused_when_active ho hd hx hxd c h v og.1 og.2)
    · obtain ⟨y, hy, hyd⟩ := active_stays hw ho hd hx hxd q (hq q (List.mem_cons_self ..))
      exact activated_at_most_once hw hd qs _ (digest_unique hw ho q) (kept_bare_step D hs q) hy hyd
        (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) p hp

/-! ## A pending key expires -/

theorem expired_of {n : RName} {tb : Field} (hb : D.born n = some tb) {y : Rec} {t₀ t : Val} (hy : y tb = some t₀)
    (hle : t₀ + D.ttl ≤ t) : expired D n y t = true := by
  simp [expired, hb, hy, hle]

/-- An activate of a row whose window has passed is refused. -/
theorem expired_not_activated {g : Rows} (ho : RowsOk D g) {n : RName} {i : Id} {x : Rec} {t : Val}
    (hx : (i, x) ∈ g n) (he : expired D n x t = true) (c : Chain) (h : Bool) (v : Val) (out : DOut) (g' : Rows) :
    activate zd D g t c h n i v ≠ .ok (out, g') := by
  intro hr
  obtain ⟨_, _, _, _, _, _, p, hp, hpi, _, hex, _⟩ := activate_cases hr
  have := ids_inj (ho n).1 hp hx hpi
  subst this; rw [he] at hex; cases hex

/-- Row `i` of `n` is pending, stamped `t₀`, and its window has passed at the state's instant. -/
def StaleAt (D : DSch) (n : RName) (f tb : Field) (i : Id) (t₀ : Val) (s : DSt) : Prop :=
  ∃ y, (i, y) ∈ s.rows n ∧ y f = none ∧ y tb = some t₀ ∧ t₀ + D.ttl ≤ s.now

theorem stale_step (hw : DWF D) {n : RName} {f tb : Field} {i : Id} {t₀ : Val} (hd : D.dig n = some f)
    (hb : D.born n = some tb) {s : DSt} (ho : RowsOk D s.rows) (hs : StaleAt D n f tb i t₀ s) (q : DReq)
    (hq : ∀ n' i', q = .delete n' i' → n' = n → i' ≠ i) : StaleAt D n f tb i t₀ (dstep zd D s q).2 := by
  obtain ⟨y, hy, hyf, hyb, hle⟩ := hs
  have rp : ∀ k r, (∀ o g', r = .ok (o, g') → ∃ y', (i, y') ∈ g' n ∧ y' f = none ∧ y' tb = some t₀) →
      dstep zd D s q = dreplay zd s k r → StaleAt D n f tb i t₀ (dstep zd D s q).2 := by
    intro k r hr e
    rw [e]
    rcases replay_cases s k r with e' | ⟨o, g', rfl, _, e2⟩
    · exact ⟨y, by rw [e']; exact hy, hyf, hyb, by rw [dreplay_now]; exact hle⟩
    · obtain ⟨y', h1, h2, h3⟩ := hr o g' rfl
      exact ⟨y', by rw [e2]; exact h1, h2, h3, by rw [dreplay_now]; exact hle⟩
  cases q with
  | get => exact ⟨y, hy, hyf, hyb, hle⟩
  | list => exact ⟨y, hy, hyf, hyb, hle⟩
  | aggregate => exact ⟨y, hy, hyf, hyb, hle⟩
  | tick d => exact ⟨y, hy, hyf, hyb, Nat.le_trans hle (Nat.le_add_right _ _)⟩
  | create k c h m j b v =>
    refine rp k _ (fun o g' hr => ?_) rfl
    obtain ⟨_, _, x, rfl, _, _⟩ := create_cases hw hr
    refine ⟨y, ?_, hyf, hyb⟩
    by_cases hm : n = m
    · subst hm; rw [setAt_self]; exact List.mem_append_left _ hy
    · rw [setAt_other _ _ hm]; exact hy
  | activate k c h m j v =>
    refine rp k _ (fun o g' hr => ?_) rfl
    obtain ⟨_, _, _, _, _, _, p, hp, hpi, _, hex, _, rfl⟩ := activate_cases hr
    refine ⟨y, ?_, hyf, hyb⟩
    by_cases hm : n = m
    · subst hm
      have hji : j ≠ i := by
        intro e
        have := ids_inj (ho n).1 hp hy (hpi.trans e)
        subst this
        rw [expired_of hb hyb hle] at hex; cases hex
      rw [setAt_self, List.mem_map]
      exact ⟨(i, y), hy, by simp [Ne.symm hji]⟩
    · rw [setAt_other _ _ hm]; exact hy
  | update k pa m j b =>
    refine rp k _ (fun o g' hr => ?_) rfl
    obtain ⟨hnm, _, p, hp, hpi, rfl⟩ := update_cases hr
    by_cases hm : n = m
    · subst hm
      by_cases eji : j = i
      · have := ids_inj (ho n).1 hp hy (hpi.trans eji)
        subst this
        refine ⟨keepBorn D n y (build (D.sch n) (some y) pa b), ?_, by rw [keepBorn_dig hw hd hnm]; exact hyf,
          by simp [keepBorn, hb, hyb]⟩
        rw [setAt_self, List.mem_map]; exact ⟨(i, y), hy, by simp [eji]⟩
      · refine ⟨y, ?_, hyf, hyb⟩
        rw [setAt_self, List.mem_map]; exact ⟨(i, y), hy, by simp [Ne.symm eji]⟩
    · exact ⟨y, by rw [setAt_other _ _ hm]; exact hy, hyf, hyb⟩
  | delete m j =>
    refine rp none _ (fun o g' hr => ?_) rfl
    obtain ⟨_, rfl⟩ := delete_cases hr
    refine ⟨y, ?_, hyf, hyb⟩
    by_cases hm : n = m
    · subst hm
      have := hq n j rfl rfl
      rw [setAt_self, List.mem_filter]; exact ⟨hy, by simp [Ne.symm this]⟩
    · rw [setAt_other _ _ hm]; exact hy

theorem stale_run (hw : DWF D) {n : RName} {f tb : Field} {i : Id} {t₀ : Val} (hd : D.dig n = some f)
    (hb : D.born n = some tb) : ∀ (qs : List DReq) (s : DSt), RowsOk D s.rows → StaleAt D n f tb i t₀ s →
      (∀ q ∈ qs, ∀ n' i', q = .delete n' i' → n' = n → i' ≠ i) → StaleAt D n f tb i t₀ (dlast zd D s qs)
  | [], _, _, hs, _ => hs
  | q :: qs, _, ho, hs, hq =>
    stale_run hw hd hb qs _ (digest_unique hw ho q) (stale_step hw hd hb ho hs q (hq q (List.mem_cons_self ..)))
      (fun q' h' => hq q' (List.mem_cons_of_mem _ h'))

/-- **pending_expires.** A pending key whose window has passed (its create instant plus `ttl` is not after the
clock) never generates a secret and never authenticates, in any run that does not delete it: after the run it is
still pending and expired, no presented value finds it, and an activate of it is refused (so is every activate of it
during the run: each prefix is a run). -/
theorem pending_expires (hw : DWF D) {n : RName} {f tb : Field} (hd : D.dig n = some f) (hb : D.born n = some tb)
    {s : DSt} (ho : RowsOk D s.rows) {i : Id} {y : Rec} {t₀ : Val} (hy : (i, y) ∈ s.rows n) (hyf : y f = none)
    (hyb : y tb = some t₀) (hle : t₀ + D.ttl ≤ s.now) (qs : List DReq)
    (hq : ∀ q ∈ qs, ∀ n' i', q = .delete n' i' → n' = n → i' ≠ i) :
    (∀ p, authn D (dlast zd D s qs).rows n p ≠ some i) ∧
      ∀ c h v out g', activate zd D (dlast zd D s qs).rows (dlast zd D s qs).now c h n i v ≠ .ok (out, g') := by
  obtain ⟨y', hy', hf', hb', hle'⟩ := stale_run hw hd hb qs s ho ⟨y, hy, hyf, hyb, hle⟩ hq
  have ho' := rowsOk_run hw qs ho
  exact ⟨pending_not_found ho' hd hy' hf', expired_not_activated ho' hy' (expired_of hb hb' hle')⟩

/-! ## Witnesses: every hypothesis holds of a real schema and real runs -/

/-- A resource of keys: member 0 its name (public, required, Filter), member 1 its Digest (Secret; absent while the
key is pending), member 2 its create instant. -/
def keyRes : Res where
  fields := [0, 1, 2]
  secret := fun f => f == 1
  required := fun f => f == 0
  filter := fun f => f == 0
  sort := fun _ => false
  unique := fun _ => false
  edge := fun _ => none
  scope := []
  allow := fun _ _ => true

/-- Resource 0 has the Digest field 1 and the instant member 2; `H` is a stand-in for SHA-256; the window is 24 h
in seconds. -/
def D0 : DSch where
  sch := fun _ => keyRes
  dig := fun n => if n = 0 then some 1 else none
  H := fun v => v + 1000
  born := fun n => if n = 0 then some 2 else none
  ttl := 86400
  prev := fun _ => none
  upto := fun _ => none

theorem dwf_D0 : DWF D0 where
  wf :=
    { filter := by intro n f h; simp only [D0, keyRes, beq_iff_eq] at h ⊢; subst h; decide
      sort := fun _ _ _ => rfl
      unique := fun _ _ _ => rfl
      edge := fun _ _ _ => rfl
      blind := fun _ _ _ => rfl }
  sec := by
    intro n f h
    simp only [D0] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  bornNe := by
    intro n f h; unfold D0 at h ⊢
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; decide
    · simp_all

/-- The empty store. -/
def s0 : DSt := ⟨fun _ => [], fun _ => none, 0⟩

/-- A body that sets the name. -/
def nm (a : Val) : Body := fun f => if f = 0 then some (some a) else none

/-- A run: a person creates key 1 (value `v`), sends it again under its key (a replay; each request gets its own
draw), a chain with an agent creates key 2 (pending), a person activates key 2 (value `w`), activates it again, and
lists the keys. -/
def qs0 (v w : Val) : List DReq :=
  [.create (some 3) (some (.person, [])) true 0 1 (nm 7) v, .create (some 3) (some (.person, [])) true 0 1 (nm 7) (v + 1),
    .create none (some (.person, [.agent])) true 0 2 (nm 8) w, .activate none (some (.person, [])) true 0 2 w,
    .activate none (some (.person, [])) true 0 2 (w + 1), .list 0 ⟨[], none, none, 10, 1000⟩]

/-- An answer is a refusal. -/
def isRef : Out → Bool
  | .refused _ => true
  | _ => false

/-- The hypotheses of `digest_once` hold of two runs with different values, and the values do reach the person: the
person's create shows `v`, the replay shows nothing, the agent's create shows nothing, the activate shows `w`, the
second activate is refused. -/
theorem digest_once_witness :
    (qs0 5 6).map bare = (qs0 9 4).map bare ∧ clean zd D0 s0 (qs0 5 6) = true ∧ clean zd D0 s0 (qs0 9 4) = true ∧
      (drun zd D0 s0 (qs0 5 6)).map (·.2) = [[5], [], [], [6], [], []] ∧
      (drun zd D0 s0 (qs0 9 4)).map (·.2) = [[9], [], [], [4], [], []] ∧
      (drun zd D0 s0 (qs0 5 6)).map (fun o => isRef o.1) = [false, false, false, false, true, false] := by
  refine ⟨rfl, ?_⟩
  decide

/-- The lookup after the run finds each key by its own value only. -/
theorem lookup_witness :
    authn D0 (dlast zd D0 s0 (qs0 5 6)).rows 0 5 = some 1 ∧ authn D0 (dlast zd D0 s0 (qs0 5 6)).rows 0 6 = some 2 ∧
      authn D0 (dlast zd D0 s0 (qs0 5 6)).rows 0 7 = none ∧ RowsOk D0 (dlast zd D0 s0 (qs0 5 6)).rows := by
  refine ⟨by decide, by decide, by decide, rowsOk_run dwf_D0 _ fun _ => by simp [s0]⟩

/-- An agent creates a pending key: accepted, no value shown, and the value it would have had does not
find it. -/
theorem pending_witness :
    create zd D0 s0.rows 0 (some (.agent, [])) true 0 2 (nm 8) 6 =
      .ok ((.one (hide keyRes (stamp D0 0 0 (build keyRes none false (nm 8)))), []),
        setAt s0.rows 0 [(2, stamp D0 0 0 (build keyRes none false (nm 8)))]) ∧
    authn D0 (setAt s0.rows 0 [(2, stamp D0 0 0 (build keyRes none false (nm 8)))]) 0 6 = none := by
  refine ⟨?_, by decide⟩
  simp [create, names, D0, nm, s0, persons, zd, put, check, missing, takenBy, keyRes, build, stamp]

/-- A body that names the Digest exists (the refusal is not vacuous); a person's create with no holder is refused; a
create with no principal is refused and adds no row; a person's activate with no holder is refused. -/
theorem refusal_witness :
    create zd D0 s0.rows 0 (some (.person, [])) true 0 1 (fun f => if f = 1 then some (some 1005) else none) 5 =
      .error (.invalid 1) ∧
    (dstep zd D0 s0 (.create none (some (.person, [])) false 0 1 (nm 7) 5)).1.2 = [] ∧
    isRef (dstep zd D0 s0 (.create none (some (.person, [])) false 0 1 (nm 7) 5)).1.1 = true ∧
    isRef (dstep zd D0 s0 (.create none none true 0 1 (nm 7) 5)).1.1 = true ∧
    (dstep zd D0 s0 (.create none none true 0 1 (nm 7) 5)).2.rows 0 = [] ∧
    (drun zd D0 s0 [.create none (some (.agent, [])) true 0 1 (nm 7) 0,
      .activate none (some (.person, [])) false 0 1 5]).map (fun o => isRef o.1) = [false, true] := by
  refine ⟨(digest_not_written zd s0.rows 0 (D := D0) rfl rfl _ _ _ _ false).1, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Every chain that is not a person with no `Via` gets a pending row: an agent, a service, an unknown kind, an agent
or a handler's principal (a service) acting for a person, a person acting through another person (the case the narrow
set adds to the first law's), and a person whose `Via` holds a service, an unknown kind or an agent. Each create is
accepted, shows no value, and its drawn value does not find the row. -/
theorem other_kinds_pending :
    ∀ c ∈ ([some (.agent, []), some (.service, []), some (.unknown, []), some (.agent, [.person]),
        some (.service, [.person]), some (.person, [.person]), some (.person, [.service]),
        some (.person, [.unknown]), some (.person, [.person, .agent])] : List Chain),
      isRef (dstep zd D0 s0 (.create none c true 0 1 (nm 7) 5)).1.1 = false ∧
      (dstep zd D0 s0 (.create none c true 0 1 (nm 7) 5)).1.2 = [] ∧
      authn D0 (dstep zd D0 s0 (.create none c true 0 1 (nm 7) 5)).2.rows 0 5 = none := by
  decide

/-- The same chains are refused the `activate` (403), and the person with no `Via` is shown the value: the narrow set
is not empty (the law is not vacuous), and the delegated person is the case where the answer differs from the first
law's. -/
theorem delegated_activate_refused :
    let sp := (dstep zd D0 s0 (.create none (some (.agent, [])) true 0 1 (nm 7) 0)).2
    (∀ c ∈ ([some (.agent, []), some (.service, [.person]), some (.person, [.person]), some (.person, [.agent])] :
        List Chain), (dstep zd D0 sp (.activate none c true 0 1 5)).1.2 = [] ∧
        isRef (dstep zd D0 sp (.activate none c true 0 1 5)).1.1 = true ∧
        authn D0 (dstep zd D0 sp (.activate none c true 0 1 5)).2.rows 0 5 = none) ∧
      (dstep zd D0 sp (.activate none (some (.person, [])) true 0 1 5)).1.2 = [5] := by
  decide

/-- The hypotheses of `pending_never_authenticates` hold: key 2, created pending by an agent, holds no digest; an
agent's activate leaves it unfound, a person's activate makes the value it showed find it. -/
theorem pending_run_witness :
    let sp := (dstep zd D0 s0 (.create none (some (.agent, [])) true 0 2 (nm 8) 0)).2
    (sp.rows 0).length = 1 ∧ NoDig 1 (sp.rows 0) 2 ∧ KeptBare sp ∧
      authn D0 (dlast zd D0 sp [.activate none (some (.agent, [])) true 0 2 6]).rows 0 6 = none ∧
      authn D0 (dlast zd D0 sp [.activate none (some (.person, [])) true 0 2 6]).rows 0 6 = some 2 := by
  refine ⟨by decide, by decide, kept_bare_step D0 (fun _ _ h => by simp [s0] at h) _, by decide, by decide⟩

/-- An agent creates key 1 at instant 0 (pending), the clock advances by `d`, a person activates key 1 (value 5). -/
def qsE (d : Val) : List DReq :=
  [.create none (some (.agent, [])) true 0 1 (nm 7) 0, .tick d, .activate none (some (.person, [])) true 0 1 5]

/-- The hypotheses of `pending_expires` hold (after 24 h key 1 is pending, stamped 0, and its window has passed), and
the window is not empty: one second before it closes the person's activate shows the value; at 24 h it is refused and
the value finds nothing. -/
theorem expiry_witness :
    ((dlast zd D0 s0 ((qsE 86400).take 2)).rows 0).map (fun r => (r.1, r.2 1, r.2 2)) = [(1, none, some 0)] ∧
      0 + D0.ttl ≤ (dlast zd D0 s0 ((qsE 86400).take 2)).now ∧
      (drun zd D0 s0 (qsE 86399)).map (·.2) = [[], [], [5]] ∧
      (drun zd D0 s0 (qsE 86400)).map (fun o => isRef o.1) = [false, false, true] ∧
      authn D0 (dlast zd D0 s0 (qsE 86400)).rows 0 5 = none := by
  decide

/-! ## Controls: each switch turned off breaks its law -/

/-- Control (`keepBare`): an engine that keeps the shown value with the answer shows it again at the replay. -/
theorem keep_shown_leaks :
    (drun { zd with keepBare := false } D0 s0
      [.create (some 3) (some (.person, [])) true 0 1 (nm 7) 5, .create (some 3) (some (.person, [])) true 0 1 (nm 7) 5]).map (·.2) =
      [[5], [5]] := by decide

/-- Control (`personsOnly`): without the check by kind, a chain with an agent is shown the value. -/
theorem agent_sees_without_kind_check :
    (dstep { zd with personsOnly := false } D0 s0 (.create none (some (.person, [.agent])) true 0 1 (nm 7) 5)).1.2 = [5] := by
  decide

/-- Control (`noVia`, story 18.5): with the narrowing off (the first law's set), a person acting through a person is
shown the value, `plaintext_no_via` breaks; with it on, that chain is shown nothing and the person with no `Via` is
shown it (the control differs from the correct case only by the chain). An agent for a person is shown nothing under
either set, so the control isolates the narrowing. -/
theorem delegated_person_sees_without_no_via :
    (dstep { zd with noVia := false } D0 s0 (.create none (some (.person, [.person])) true 0 1 (nm 7) 5)).1.2 = [5] ∧
    (dstep zd D0 s0 (.create none (some (.person, [.person])) true 0 1 (nm 7) 5)).1.2 = [] ∧
    (dstep zd D0 s0 (.create none (some (.person, [])) true 0 1 (nm 7) 5)).1.2 = [5] ∧
    (dstep { zd with noVia := false } D0 s0 (.create none (some (.agent, [.person])) true 0 1 (nm 7) 5)).1.2 = [] := by
  decide

/-- Control (`needHolder`): without the holder check, a person's create in a batch stores a key no answer showed,
and that key authenticates. -/
theorem no_holder_stores_an_unseen_key :
    (dstep { zd with needHolder := false } D0 s0 (.create none (some (.person, [])) false 0 1 (nm 7) 5)).1.2 = [] ∧
      authn D0 (dstep { zd with needHolder := false } D0 s0 (.create none (some (.person, [])) false 0 1 (nm 7) 5)).2.rows 0 5 =
        some 1 := by
  decide

/-- Control (`needHolder`, activate): without the holder check, an activate with no holder stores a key no answer
showed (nobody received the value), and that key authenticates: `digest_nested_none` breaks. -/
theorem activate_without_holder_stores_an_unseen_key :
    (drun { zd with needHolder := false } D0 s0 [.create none (some (.agent, [])) true 0 1 (nm 7) 0,
        .activate none (some (.person, [])) false 0 1 5]).map (·.2) = [[], []] ∧
      authn D0 (dlast { zd with needHolder := false } D0 s0 [.create none (some (.agent, [])) true 0 1 (nm 7) 0,
        .activate none (some (.person, [])) false 0 1 5]).rows 0 5 = some 1 := by
  decide

/-- Control (`expire`): without the window, a person's activate 24 h after an agent's create (an approval gone stale)
mints a key that authenticates: `pending_expires` breaks. -/
theorem activate_after_window_without_expiry :
    (drun { zd with expire := false } D0 s0 (qsE 86400)).map (·.2) = [[], [], [5]] ∧
      authn D0 (dlast { zd with expire := false } D0 s0 (qsE 86400)).rows 0 5 = some 1 := by
  decide

/-- Control (`once`): without the once check, a second activate shows a second value for one key. -/
theorem activate_twice_without_once :
    (drun { zd with once := false } D0 s0
      [.create none (some (.agent, [])) true 0 1 (nm 7) 0, .activate none (some (.person, [])) true 0 1 5,
        .activate none (some (.person, [])) true 0 1 6]).map (·.2) = [[], [5], [6]] := by decide

/-- Control (`DWF.sec`): a Digest field that is not cut puts the digest in the answer of a get, so two runs that
differ only in the drawn value answer differently. -/
theorem digest_not_secret_leaks :
    let D1 : DSch := { D0 with sch := fun _ => { keyRes with secret := fun _ => false } }
    let at1 : DOut → Option Val := fun o => match o.1 with
      | .doc x _ => x 1
      | _ => none
    (drun zd D1 s0 [.create none (some (.person, [])) true 0 1 (nm 7) 5, .get 0 1 []]).map at1 = [none, some 1005] ∧
      (drun zd D1 s0 [.create none (some (.person, [])) true 0 1 (nm 7) 6, .get 0 1 []]).map at1 = [none, some 1006] := by
  decide

/-- Control (`clean`): two runs whose second value clashes with the first's digest in one run only answer
differently (409 in one, 201 in the other); the Go relies on 256 random bits, and retries a clash with a new value. -/
theorem clash_is_needed :
    (drun zd D0 s0 [.create none (some (.person, [])) true 0 1 (nm 7) 5, .create none (some (.person, [])) true 0 2 (nm 8) 5]).map
        (fun o => isRef o.1) = [false, true] ∧
    (drun zd D0 s0 [.create none (some (.person, [])) true 0 1 (nm 7) 5, .create none (some (.person, [])) true 0 2 (nm 8) 6]).map
        (fun o => isRef o.1) = [false, false] := by
  decide

/-! ## Regenerate with an overlap window (story 18.6, round table 89 row B2)

The move `regenerate` on a row that holds a digest (an active key): a person with no `Via`, through a holder, draws a new
value, stores its digest as the current one, keeps the old current digest as the previous one for a window of `win` from
the regenerate's instant, and is shown the new value once. A lookup by value accepts the current digest at any time and
the previous digest only before the window's end. The model is a layer on the rows of the first law, in this file (it
reuses `DSch`, `put`, `dreplay`, `gate`/`persons`, `KeptBare`, the engine switches): `Rot` names the two members the
move adds (the previous digest, cut like the Digest and, like it, not sealed; the window's end), `regen` the move, `RReq` a run of
regenerates and clock ticks, `accepts` and `lookupAt` the lookup at an instant. The same move is the base of the
OAuth client's `secret` (a Digest, so `sha256:` and the hex digest go) and of every rotating key.

Laws (each is a Go test):
* `regenerate_overlap`: for the record a regenerate writes (a later PUT or PATCH only narrows it,
  `update_never_widens`; no body writes the previous digest or the window's end, `rot_not_written`), at `t` of a row whose digest is `d`, with the new value `v`: the new value is
  accepted at every instant; any value whose digest is `d` (the old value) is accepted while `t' < t + win`; from
  `t + win` on only the new value is accepted; nothing else is accepted in that record (a digest that is neither `H v`
  nor `d`: the digest the row held before `d` is dropped). `rot_accepts` is the same as an iff, `regenerate_overlap_vals` for
  values (`H` injective: SHA-256), `regenerate_twice` and `regenerate_twice_drops_oldest` for two in a row; a later PUT
  or PATCH never widens it (`update_never_widens`). Control `window_bound_needed` (and
  `unbounded_finds_old_value`): with no bound on the previous digest the old value is accepted a day later. Witness
  `overlap_witness`.
* The value is never stored: the record after a regenerate depends on the value only through its digest (`rot_via_H`),
  and the answer's record is the same whatever value was drawn (`rot_hide_indep`, `regen_answer_indep`: the digest and
  the previous digest are cut, `RotWF.sec` and `DWF.sec`); the value is only in the shown list.
* Lookup by value: `lookupAt_eq` finds row `i` iff row `i` is live and accepts the value at that instant; it reads the
  rows only through each row's id, current digest, previous digest and window end (`lookupAt_proj`: it reveals nothing
  about any other member of any record, and a row that accepts nothing is never found). `lookupAt_eq` assumes `RowsOkR`;
  `lookupAt_eq_run` proves it: `rowsOkR_mstep` keeps it across every step of the one engine (`mstep`, a base request
  or a regenerate or tick), from the empty store (`rowsOkR_mrun`). `rowsOkR_regen`: a regenerate keeps the ids distinct
  and no digest, current or previous, held by two rows (the fresh digest clashes with none, `clash`; the previous one was
  the row's own). A create's and an activate's draw use the same `clash` (18.6 M1); a value that hashes to a stored
  digest, current or previous, is refused (`regen_old_value_refused`, `create_prev_clash_refused`; its control
  a run of the real engine on `D2c`, no previous column declared, lets two rows accept one value). Witness
  `mixed_run_witness`. A regenerate never moves the create instant (`rot_keeps_born`, control `born_upto_moves`).
* The two members are server-set: a create, PUT or PATCH body that names either is refused (`rot_not_written`), and a
  PUT or PATCH never widens what a row accepts (`update_never_widens`: both digests kept, the window's end kept by a
  PATCH, dropped by a PUT). Witness and controls `rot_members_refused` (the review's C1, C1b).
* A regenerate shows the new value once and only to `persons` (18.5's gate, the same `gate`): `regenerate_shown_persons`
  (an answer that shows a value is a regenerate by a known person with no `Via`, with a holder), a replay under a kept
  key shows none (`regen_replay_hides`, `kept_bare_rstep`). Controls `regen_agent_sees_without_kind_check`,
  `regen_keep_shown_leaks`.

What the Go and PostgreSQL must do (the Go test list of 18.6):
- [ ] `regenerate` is a core move on a row of a resource with a Digest field: 403 for a chain that is not `persons`
  (`Persons()`, one predicate with create and activate), refused without a holder, 404 on a row not live, refused on a
  row with no digest (a pending key: `activate` is the move; the model answers `badQuery`), refused on a resource that
  declares no rotation (no previous digest and window's end: `regen` reads its members from that declaration only, the
  one `clash` and `names` read; a Go test), never moves `created_at` (`rot_keeps_born`), runs the write rule on the
  new record. The value is shown to the holder only, never kept with an Idempotency-Key answer.
- [ ] the value is drawn per attempt inside the retry loop; a draw whose digest is held by any row, as current or as
  previous (`clash`), is redrawn, never answered 409; a unique index on each of the two digest columns is not enough
  (a previous digest equal to another row's current one): the check covers both columns (`rowsOkR_regen`). The create
  and the activate draws use the same two-column check, one Go test per move (regenerate, create, activate): the
  seeded previous digest of one row equals the digest of the draw, and the draw is redone (`create_prev_clash_refused`:
  with the current digest only, a create of a value held as another row's previous digest is accepted, and two rows
  accept one value inside the window).
- [ ] the two members the move adds are server-set fields: a create, PUT or PATCH body that names the previous digest or
  the window's end is refused 400 `generated`. Three Go tests: a create, a PATCH and a PUT that name the previous digest
  (a chosen digest would make its value accepted), and the same three that name the window's end (a chosen end would
  keep the old value in a day later); each leaves the row unchanged. A PUT or PATCH that names neither keeps both: the
  previous digest is cut, so `build` keeps it; the window's end is not cut, so the model's base PUT drops it (the
  overlap then ends at once, failing closed), and the Go keeps it (a test: a PUT that omits it leaves the overlap as it
  was). The previous digest is cut from every exit like the Digest (a get, a list, an expand, an aggregate, the ETag, the
  outbox row, a handler's `Match`, the logs hold neither). The model's `names` refuses both members (`rot_not_written`),
  so the overlap law holds across later PUTs and PATCHes (`update_never_widens`).
- [ ] the window's end is stored as the regenerate's `Request.At` plus the window (core's one clock, never a step's wall
  clock); the lookup tests `now < window_end` and a NULL end or NULL previous digest accepts nothing
  (`WHERE digest = $1 OR (prev_digest = $1 AND prev_until > $2)`); an expired previous digest is never matched, with or
  without a purge. A window of 0 accepts the old value never (`t' < t`).
- [ ] a second regenerate replaces the previous digest: the digest before the old one stops being accepted at once,
  whatever its window had left (`regenerate_twice`). The window is a setting of the resource (data, a default is not
  core's to choose); a negative or absent window is refused at save.
- [ ] a delete removes the row and both digests; the lookup finds only live rows (`lookupAt_eq`); a soft-deleted row is
  excluded by the lookup's SQL.
- [ ] the lookup is by value (`WHERE digest = H($1)`) in one indexed query; the presented value is never logged and
  never stored. An unknown value and an expired previous value give the same answer (401, the same body).
- [ ] the clock of the window is core's one clock (`Request.At`), the same for the regenerate and the lookup, so a skew
  between two clocks cannot lengthen the window.
- [ ] the model is sequential; two concurrent regenerates of one row: exactly one wins per serialisation order, the other
  retries and rotates the winner's digest into its own previous slot (so the first new value is accepted for a window,
  the first old one is dropped), and the holder is reset on each attempt (`stored_was_shown`'s test pattern).
- [ ] the OAuth client's `secret` is a Digest (`sha256:` and the hex digest of tokens.go go; the verifier calls the
  lookup of core, not a copy of its encoding); `Persons()` decides who is shown a regenerated secret. The token
  endpoint refuses when the row the value lookup finds is not the presented client: client A's secret with client B's
  id gets 401 (a Go test).
-/

/-- The members a regenerate adds to a resource with a Digest field: `prev` the previous digest (Secret, absent until the
first regenerate), `upto` the end of its window (the regenerate's instant plus `win`), `win` the window (a setting). -/
structure Rot where
  prev : Field
  upto : Field
  win : Val

variable {R : Rot} {n : RName} {f : Field}

/-- The declarations the Go checks of the three members: the Digest field of `n` is `f`, the previous digest is cut,
the three members are distinct. -/
structure RotWF (D : DSch) (R : Rot) (n : RName) (f : Field) : Prop where
  dig : D.dig n = some f
  sec : (D.sch n).secret R.prev = true
  ne_pf : R.prev ≠ f
  ne_uf : R.upto ≠ f
  ne_pu : R.prev ≠ R.upto
  /-- The schema declares the two members as the resource's (so `clash` and `names` cover them, 18.6 M1, M2). -/
  prv : D.prev n = some R.prev
  upt : D.upto n = some R.upto
  /-- The create instant is neither the previous digest nor the window's end (a regenerate never moves it,
  `rot_keeps_born`). -/
  bornNe : D.born n ≠ some R.prev
  bornNeU : D.born n ≠ some R.upto

/-- The record `x` accepts the presented value `p` at instant `t`: it stores the digest of `p` as the current one, or as
the previous one with the window still open (`t` before its end; no end, no acceptance). -/
def accepts (D : DSch) (R : Rot) (f : Field) (t : Val) (x : Rec) (p : Val) : Bool :=
  x f == some (D.H p) ||
    (x R.prev == some (D.H p) && match x R.upto with | some u => decide (t < u) | none => false)

/-- Control: `accepts` with the bound on the previous digest dropped. -/
def acceptsNB (D : DSch) (R : Rot) (f : Field) (x : Rec) (p : Val) : Bool :=
  x f == some (D.H p) || x R.prev == some (D.H p)

/-- The lookup by a presented value at instant `t`: the id of the first row that accepts it. -/
def lookupAt (D : DSch) (R : Rot) (g : Rows) (n : RName) (t : Val) (p : Val) : Option Id :=
  match D.dig n with
  | none => none
  | some f => ((g n).find? fun q => accepts D R f t q.2 p).map (·.1)

/-- The record after a regenerate at `t` of a row whose current digest is `d`, with the new value `v`: the new digest
current, `d` previous, the window ending at `t + win`. -/
def rot (D : DSch) (R : Rot) (f : Field) (d v t : Val) (x : Rec) : Rec :=
  setF R.upto (t + R.win) (setF R.prev d (setF f (D.H v) x))

/-- The regenerate move at instant `t`: the resource must declare `R`'s members as its previous digest and window's end
(`D.prev`, `D.upto`: the one source `clash` and `names` read, so the move writes only members they cover; a resource
that does not rotate is refused); the gate and the holder of `activate`, the row must hold a digest; a value whose
digest any row holds is refused; the new value is shown to the holder. -/
def regen (E : DEngine) (D : DSch) (R : Rot) (g : Rows) (t : Val) (c : Chain) (h : Bool) (n : RName) (i : Id)
    (v : Val) : Except Err (DOut × Rows) :=
  match D.dig n with
  | none => .error .badQuery
  | some f =>
    if ¬(D.prev n = some R.prev ∧ D.upto n = some R.upto) then .error .badQuery else
    match (g n).find? (fun p => p.1 == i) with
    | none => .error .notFound
    | some p =>
      if E.personsOnly && !gate E c then .error .forbidden
      else if E.needHolder && !h then .error (.invalid f)
      else match p.2 f with
        | none => .error .badQuery
        | some d =>
          if clash D g n v then .error (.conflict f)
          else put D g n i (some p.2) (rot D R f d v t p.2) (if h then [v] else [])

/-- A run: a regenerate (under an Idempotency-Key, by a chain, with or without a holder, of row `i` of `n`, drawing `v`), or the
clock advancing by `d`. -/
inductive RReq where
  | regen (k : Option Key) (c : Chain) (h : Bool) (n : RName) (i : Id) (v : Val)
  | tick (d : Val)

/-- One step of a run, over the first law's state (`dreplay`: the kept answers hold no value). -/
def rstep (E : DEngine) (D : DSch) (R : Rot) (s : DSt) : RReq → DOut × DSt
  | .regen k c h n i v => dreplay E s k (regen E D R s.rows s.now c h n i v)
  | .tick d => ((.one fun _ => none, []), { s with now := s.now + d })

/-! ### the record -/

theorem rot_f (hw : RotWF D R n f) (d v t : Val) (x : Rec) : rot D R f d v t x f = some (D.H v) := by
  simp [rot, setF, hw.ne_uf.symm, hw.ne_pf.symm]

theorem rot_prev (hw : RotWF D R n f) (d v t : Val) (x : Rec) : rot D R f d v t x R.prev = some d := by
  simp [rot, setF, hw.ne_pu]

theorem rot_upto (d v t : Val) (x : Rec) : rot D R f d v t x R.upto = some (t + R.win) := by
  simp [rot, setF]

/-- A regenerate never moves the create instant (core's `created_at`, read by `expired`). Control
`born_upto_moves`. -/
theorem rot_keeps_born (hd : DWF D) (hw : RotWF D R n f) {tb : Field} (hb : D.born n = some tb) (d v t : Val)
    (x : Rec) : rot D R f d v t x tb = x tb := by
  have h1 : tb ≠ R.upto := fun e => hw.bornNeU (e ▸ hb)
  have h2 : tb ≠ R.prev := fun e => hw.bornNe (e ▸ hb)
  have h3 : tb ≠ f := fun e => hd.bornNe n f hw.dig (e ▸ hb)
  simp [rot, setF, h1, h2, h3]

/-- **regenerate_overlap**, the record. -/
theorem rot_accepts (hw : RotWF D R n f) (d v t t' p : Val) (x : Rec) :
    accepts D R f t' (rot D R f d v t x) p = true ↔ D.H p = D.H v ∨ (D.H p = d ∧ t' < t + R.win) := by
  simp only [accepts, rot_f hw, rot_prev hw, rot_upto, Bool.or_eq_true, beq_iff_eq, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, h2⟩
  · rintro (h | ⟨h, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, h2⟩

theorem regen_cases {g : Rows} {t : Val} {c : Chain} {h : Bool} {i : Id} {v : Val} {out : DOut} {g' : Rows}
    (hr : regen zd D R g t c h n i v = .ok (out, g')) :
    ∃ f p d, D.dig n = some f ∧ p ∈ g n ∧ p.1 = i ∧ p.2 f = some d ∧ persons c = true ∧ h = true ∧
      clash D g n v = false ∧ out = (.one (hide (D.sch n) (rot D R f d v t p.2)), [v]) ∧
      g' = setAt g n ((g n).map fun q => if q.1 == i then (i, rot D R f d v t p.2) else q) ∧
      (g n).find? (fun q => q.1 == i) = some p ∧ D.prev n = some R.prev ∧ D.upto n = some R.upto := by
  cases hd : D.dig n with
  | none => simp [regen, hd] at hr
  | some f =>
  have hm : D.prev n = some R.prev ∧ D.upto n = some R.upto := by
    refine Classical.byContradiction fun hm => ?_
    simp only [regen, hd, hm, not_false_eq_true, ↓reduceIte, reduceCtorEq] at hr
  obtain ⟨hm1, hm2⟩ := hm
  cases hp : (g n).find? (fun p => p.1 == i) with
  | none => simp [regen, hd, hm1, hm2, hp] at hr
  | some p =>
  cases hc : persons c
  · simp [regen, hd, hm1, hm2, hp, hc, zd] at hr
  cases h
  · simp [regen, hd, hm1, hm2, hp, hc, zd] at hr
  cases hpf : p.2 f with
  | none => simp [regen, hd, hm1, hm2, hp, hc, hpf, zd] at hr
  | some d =>
  cases hcl : clash D g n v with
  | true => simp [regen, hd, hm1, hm2, hp, hc, hpf, hcl, zd] at hr
  | false =>
  have e : regen zd D R g t c true n i v = put D g n i (some p.2) (rot D R f d v t p.2) [v] := by
    simp [regen, hd, hm1, hm2, hp, hc, hpf, hcl, zd]
  rw [e] at hr
  obtain ⟨ho, hg⟩ := put_ok hr
  have hpi : p.1 = i := by simpa using List.find?_some hp
  exact ⟨f, p, d, rfl, List.mem_of_find?_eq_some hp, hpi, hpf, rfl, rfl, rfl, ho, (by rw [hg]; simp), rfl, hm1, hm2⟩

/-- the three parts of the law, for the row after one regenerate -/
theorem regenerate_overlap (hw : RotWF D R n f) {g : Rows} {t : Val} {c : Chain} {h : Bool} {i : Id} {v : Val}
    {out : DOut} {g' : Rows} (hr : regen zd D R g t c h n i v = .ok (out, g')) :
    ∃ d x', (i, x') ∈ g' n ∧ (∀ t', accepts D R f t' x' v = true) ∧
      (∀ t' p, t' < t + R.win → D.H p = d → accepts D R f t' x' p = true) ∧
      (∀ t' p, t + R.win ≤ t' → (accepts D R f t' x' p = true ↔ D.H p = D.H v)) ∧
      (∀ t' p, accepts D R f t' x' p = true → D.H p = D.H v ∨ D.H p = d) := by
  obtain ⟨f', p, d, hd, hpm, hpi, hpf, _, _, _, _, hg, _⟩ := regen_cases hr
  have hf : f' = f := by rw [hw.dig] at hd; exact (Option.some.inj hd).symm
  subst hf
  refine ⟨d, rot D R f' d v t p.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg]; simp only [setAt_self]
    refine List.mem_map.2 ⟨p, hpm, ?_⟩
    simp [hpi]
  · intro t'; exact (rot_accepts hw d v t t' v _).2 (Or.inl rfl)
  · intro t' p' h1 h2; exact (rot_accepts hw d v t t' p' _).2 (Or.inr ⟨h2, h1⟩)
  · intro t' p' h1
    rw [rot_accepts hw]
    constructor
    · rintro (h | ⟨h, h2⟩)
      · exact h
      · exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
    · exact Or.inl
  · intro t' p' h1
    rcases (rot_accepts hw d v t t' p' _).1 h1 with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

/-- the same law for values -/
theorem regenerate_overlap_vals (hw : RotWF D R n f) (hinj : Function.Injective D.H) (x : Rec) (d v w t t' p : Val)
    (hw' : D.H w = d) :
    accepts D R f t' (rot D R f d v t x) p = true ↔ p = v ∨ (p = w ∧ t' < t + R.win) := by
  rw [rot_accepts hw]
  constructor
  · rintro (h | ⟨h, h2⟩)
    · exact Or.inl (hinj h)
    · exact Or.inr ⟨hinj (h.trans hw'.symm), h2⟩
  · rintro (h | ⟨h, h2⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨by rw [h, hw'], h2⟩

/-- two regenerates in a row: the first old digest is gone -/
theorem regenerate_twice (hw : RotWF D R n f) (x : Rec) (d v₁ v₂ t₁ t₂ t' p : Val) :
    accepts D R f t' (rot D R f (D.H v₁) v₂ t₂ (rot D R f d v₁ t₁ x)) p = true →
      D.H p = D.H v₂ ∨ (D.H p = D.H v₁ ∧ t' < t₂ + R.win) := by
  rw [rot_accepts hw]; exact id

/-- Two regenerates in a row, named by the oldest digest (review of 18.6, L2): a value whose digest is the oldest `d`,
and neither new value's, is accepted at no instant after the second regenerate. -/
theorem regenerate_twice_drops_oldest (hw : RotWF D R n f) (x : Rec) (d v₁ v₂ t₁ t₂ t' p : Val)
    (hd : D.H p = d) (h1 : d ≠ D.H v₁) (h2 : d ≠ D.H v₂) :
    accepts D R f t' (rot D R f (D.H v₁) v₂ t₂ (rot D R f d v₁ t₁ x)) p = false := by
  cases hc : accepts D R f t' (rot D R f (D.H v₁) v₂ t₂ (rot D R f d v₁ t₁ x)) p with
  | false => rfl
  | true =>
    rcases regenerate_twice hw x d v₁ v₂ t₁ t₂ t' p hc with h' | ⟨h', -⟩
    · exact absurd (hd.symm.trans h') h2
    · exact absurd (hd.symm.trans h') h1

/-! ### the value is never stored -/

/-- the stored record depends on the value only through its digest -/
theorem rot_via_H {v₁ v₂ : Val} (hH : D.H v₁ = D.H v₂) (d t : Val) (x : Rec) :
    rot D R f d v₁ t x = rot D R f d v₂ t x := by
  simp [rot, hH]

/-- the answer's record is the same whatever value was drawn: the digest and the previous digest are Secret -/
theorem rot_hide_indep (hw : RotWF D R n f) (hsf : (D.sch n).secret f = true) (d t : Val) (x : Rec) (v₁ v₂ : Val) :
    hide (D.sch n) (rot D R f d v₁ t x) = hide (D.sch n) (rot D R f d v₂ t x) := by
  funext g
  unfold hide
  by_cases h : (D.sch n).secret g = true
  · simp [h]
  · have h' : (D.sch n).secret g = false := by simpa using h
    have h1 : g ≠ f := fun e => by rw [e] at h'; rw [hsf] at h'; cases h'
    have h2 : g ≠ R.prev := fun e => by rw [e, hw.sec] at h'; cases h'
    simp [h', rot, setF, h1, h2]

theorem regen_answer_indep (hw : RotWF D R n f) (hsf : (D.sch n).secret f = true) {g : Rows} {t : Val} {c : Chain}
    {h : Bool} {i : Id} {v₁ v₂ : Val} {o₁ o₂ : DOut} {g₁ g₂ : Rows}
    (h₁ : regen zd D R g t c h n i v₁ = .ok (o₁, g₁)) (h₂ : regen zd D R g t c h n i v₂ = .ok (o₂, g₂)) :
    o₁.1 = o₂.1 := by
  obtain ⟨f₁, p₁, d₁, hd₁, hp₁, hi₁, hpf₁, _, _, _, ho₁, _, hq₁, _⟩ := regen_cases h₁
  obtain ⟨f₂, p₂, d₂, hd₂, hp₂, hi₂, hpf₂, _, _, _, ho₂, _, hq₂, _⟩ := regen_cases h₂
  have e1 : f₁ = f := by rw [hw.dig] at hd₁; exact (Option.some.inj hd₁).symm
  have e2 : f₂ = f := by rw [hw.dig] at hd₂; exact (Option.some.inj hd₂).symm
  subst e1; subst e2
  rw [hq₁] at hq₂
  cases hq₂
  have := Option.some.inj (hpf₁.symm.trans hpf₂)
  subst this
  rw [ho₁, ho₂]
  exact congrArg Out.one (rot_hide_indep hw hsf d₁ t p₁.2 v₁ v₂)

/-! ### shown once, to `persons` only -/

theorem rstep_replay {s : DSt} (hs : KeptBare s) (k : Option Key) (r : Except Err (DOut × Rows))
    (h : (dreplay zd s k r).1.2 ≠ []) : ∃ o g', r = .ok (o, g') ∧ (dreplay zd s k r).1.2 = o.2 := by
  unfold dreplay at h ⊢
  cases k with
  | none =>
    cases r with
    | error e => exact absurd rfl h
    | ok og => exact ⟨og.1, og.2, rfl, rfl⟩
  | some k₀ =>
    cases hk : s.kept k₀ with
    | some o => simp only [Option.bind, hk] at h; exact absurd (hs k₀ o hk) h
    | none =>
      simp only [Option.bind, hk] at h ⊢
      cases r with
      | error e => exact absurd rfl h
      | ok og => exact ⟨og.1, og.2, rfl, rfl⟩

theorem kept_bare_rstep {s : DSt} (hs : KeptBare s) (q : RReq) : KeptBare (rstep zd D R s q).2 := by
  cases q with
  | tick d => exact hs
  | regen k c h n i v =>
    show KeptBare (dreplay zd s k (regen zd D R s.rows s.now c h n i v)).2
    unfold dreplay
    cases k.bind s.kept with
    | some o => exact hs
    | none =>
      cases regen zd D R s.rows s.now c h n i v with
      | error e => exact keep_bare hs k rfl
      | ok og => rcases og with ⟨o, g⟩; exact keep_bare hs k (by simp [zd])

/-- **regenerate_shown_persons.** A step whose answer shows a value is a regenerate by `persons` (a known person with
no `Via`, 18.5) with a holder; a replay shows none. -/
theorem regenerate_shown_persons {s : DSt} (hs : KeptBare s) (q : RReq) (h : (rstep zd D R s q).1.2 ≠ []) :
    ∃ k c n i v, persons c = true ∧ q = .regen k c true n i v := by
  cases q with
  | tick d => exact absurd rfl h
  | regen k c hh n i v =>
    obtain ⟨o, g', hr, _⟩ := rstep_replay hs k _ h
    obtain ⟨_, _, _, _, _, _, _, hc, rfl, _⟩ := regen_cases hr
    exact ⟨k, c, n, i, v, hc, rfl⟩

theorem regen_replay_hides {s : DSt} (hs : KeptBare s) {k : Key} {o : DOut} (hk : s.kept k = some o)
    (c : Chain) (h : Bool) (n : RName) (i : Id) (v : Val) :
    (rstep zd D R s (.regen (some k) c h n i v)).1 = o ∧ (rstep zd D R s (.regen (some k) c h n i v)).1.2 = [] := by
  have := hs k o hk
  simp [rstep, dreplay, Option.bind, hk, this]

/-! ### the lookup -/

def Dg (R : Rot) (f : Field) (x : Rec) (d : Val) : Prop := x f = some d ∨ x R.prev = some d

def ApartR (R : Rot) (f : Field) (a b : Row) : Prop := ∀ d, Dg R f a.2 d → ¬ Dg R f b.2 d

/-- In each resource the ids are distinct; in each resource that declares `R.prev` as its previous digest, no digest,
current or previous, is held by two rows. -/
def RowsOkR (D : DSch) (R : Rot) (g : Rows) : Prop :=
  ∀ n, (g n).Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ f, D.dig n = some f → D.prev n = some R.prev → (g n).Pairwise (ApartR R f)

theorem accepts_dg {t : Val} {x : Rec} {p : Val} (h : accepts D R f t x p = true) : Dg R f x (D.H p) := by
  unfold accepts at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem acc_inj {l : List Row} (hl : l.Pairwise (ApartR R f)) {a b : Row} (ha : a ∈ l) (hb : b ∈ l) {t p : Val}
    (h1 : accepts D R f t a.2 p = true) (h2 : accepts D R f t b.2 p = true) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases pw_mem hl ha hb hne with h | h
  · exact h _ (accepts_dg h1) (accepts_dg h2)
  · exact h _ (accepts_dg h2) (accepts_dg h1)

/-- **lookup_by_value.** The lookup by a presented value `p` at instant `t` finds row `i` iff row `i` is live and
accepts `p` at `t` (stores its digest as the current one, or as the previous one with the window open). -/
theorem lookupAt_eq {g : Rows} (ho : RowsOkR D R g) (hd : D.dig n = some f) (hp : D.prev n = some R.prev)
    (t p : Val) (i : Id) :
    lookupAt D R g n t p = some i ↔ ∃ x, (i, x) ∈ g n ∧ accepts D R f t x p = true := by
  unfold lookupAt
  rw [hd]
  dsimp only
  cases hr : (g n).find? (fun q => accepts D R f t q.2 p) with
  | none =>
    constructor
    · intro h; simp at h
    · rintro ⟨x, hx, hxp⟩
      rw [List.find?_eq_none] at hr
      exact (hr _ hx (by simpa using hxp)).elim
  | some r =>
    have hr1 := List.mem_of_find?_eq_some hr
    have hr2 : accepts D R f t r.2 p = true := by simpa using List.find?_some hr
    try rw [hr]
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨r.2, hr1, hr2⟩
    · rintro ⟨x, hx, hxp⟩; rw [acc_inj ((ho n).2 f hd hp) hr1 hx hr2 hxp]

/-- The lookup reads the rows only through each row's id, current digest, previous digest and window end. -/
theorem lookupAt_proj (hd : D.dig n = some f) {g g' : Rows} (t p : Val)
    (h : (g n).map (fun q => (q.1, q.2 f, q.2 R.prev, q.2 R.upto)) = (g' n).map (fun q => (q.1, q.2 f, q.2 R.prev, q.2 R.upto))) :
    lookupAt D R g n t p = lookupAt D R g' n t p := by
  have key : ∀ g : Rows, lookupAt D R g n t p =
      (((g n).map fun q => (q.1, q.2 f, q.2 R.prev, q.2 R.upto)).find? fun r =>
        r.2.1 == some (D.H p) || (r.2.2.1 == some (D.H p) && match r.2.2.2 with | some u => decide (t < u) | none => false)).map (·.1) := by
    intro g
    simp [lookupAt, hd, accepts, List.find?_map, Option.map_map, Function.comp_def]
  rw [key g, key g', h]

theorem dg_rot (hw : RotWF D R n f) (d v t : Val) (x : Rec) (e : Val) :
    Dg R f (rot D R f d v t x) e ↔ e = D.H v ∨ e = d := by
  simp only [Dg, rot_f hw, rot_prev hw, Option.some.injEq]
  constructor <;> rintro (h | h) <;> simp [h]

theorem clashR_false (hw : RotWF D R n f) {g : Rows} {v : Val} (h : clash D g n v = false) :
    ∀ q ∈ g n, ¬ Dg R f q.2 (D.H v) := by
  intro q hq hdg
  rcases hdg with e | e
  · exact clash_false hw.dig h q hq e
  · exact clash_false_prev hw.dig hw.prv h q hq e

/-- **one_row_per_digest, rotated.** A regenerate keeps the ids distinct and no two rows holding one digest (current or
previous): the fresh digest clashes with none, the previous one was the row's own. -/
theorem rowsOkR_regen (hw : RotWF D R n f) {g : Rows} {t : Val} {c : Chain} {h : Bool} {i : Id} {v : Val}
    {out : DOut} {g' : Rows} (ho : RowsOkR D R g) (hr : regen zd D R g t c h n i v = .ok (out, g')) :
    RowsOkR D R g' := by
  obtain ⟨f', p, d, hd, hpm, hpi, hpf, _, _, hcl, _, hg, _⟩ := regen_cases hr
  have hf : f' = f := by rw [hw.dig] at hd; exact (Option.some.inj hd).symm
  subst hf
  have hcl' := clashR_false hw hcl
  intro m
  by_cases hm : m = n
  · subst hm
    rw [hg, setAt_self]
    obtain ⟨hids, hap⟩ := ho m
    have hap := hap f' hw.dig hw.prv
    have hpd : Dg R f' p.2 d := Or.inl hpf
    have hx : ∀ e, Dg R f' (rot D R f' d v t p.2) e ↔ e = D.H v ∨ e = d := dg_rot hw d v t p.2
    refine ⟨?_, fun f2 hf2 _ => ?_⟩
    · rw [List.pairwise_map]
      refine hids.imp fun {a b} hab => ?_
      by_cases ha : a.1 == i <;> by_cases hb : b.1 == i <;> simp_all
    · have e2 : f2 = f' := by rw [hw.dig] at hf2; exact (Option.some.inj hf2).symm
      subst e2
      rw [List.pairwise_map]
      refine (hids.and hap).imp_of_mem fun {a b} ha hb ⟨hab, hA⟩ => ?_
      by_cases hai : a.1 == i <;> by_cases hbi : b.1 == i
      · exact absurd ((beq_iff_eq.1 hai).trans (beq_iff_eq.1 hbi).symm) hab
      · have ha' : a = p := ids_inj hids ha hpm ((beq_iff_eq.1 hai).trans hpi.symm)
        subst ha'
        simp only [hai, hbi, ite_true, Bool.false_eq_true, ite_false]
        intro e he
        rcases (hx e).1 he with rfl | rfl
        · exact hcl' b hb
        · exact hA _ hpd
      · have hb' : b = p := ids_inj hids hb hpm ((beq_iff_eq.1 hbi).trans hpi.symm)
        subst hb'
        simp only [hai, hbi, ite_true, Bool.false_eq_true, ite_false]
        intro e he he'
        rcases (hx e).1 he' with rfl | rfl
        · exact hcl' a ha he
        · exact hA _ he hpd
      · simp only [hai, hbi, Bool.false_eq_true, ite_false]; exact hA
  · rw [hg, setAt_other _ _ hm]; exact ho m

/-! ### one engine: the base moves and the regenerate together (18.6 M1, M2) -/

theorem rowsOkR_setAt {g : Rows} (ho : RowsOkR D R g) {m : RName} {l : List Row}
    (hid : l.Pairwise fun a b => a.1 ≠ b.1)
    (hap : ∀ f, D.dig m = some f → D.prev m = some R.prev → l.Pairwise (ApartR R f)) :
    RowsOkR D R (setAt g m l) := by
  intro k
  by_cases hk : k = m
  · subst hk; rw [setAt_self]; exact ⟨hid, hap⟩
  · rw [setAt_other _ _ hk]; exact ho k

theorem ids_add {l : List Row} (hl : l.Pairwise fun a b => a.1 ≠ b.1) {i : Id} (hi : ∀ q ∈ l, q.1 ≠ i) (x : Rec) :
    (l ++ [(i, x)]).Pairwise fun a b => a.1 ≠ b.1 :=
  List.pairwise_append.2 ⟨hl, by simp, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hi a ha⟩

theorem ids_put {l : List Row} (hl : l.Pairwise fun a b => a.1 ≠ b.1) (j : Id) (x : Rec) :
    (l.map fun r => if r.1 == j then (j, x) else r).Pairwise fun a b => a.1 ≠ b.1 := by
  rw [List.pairwise_map]
  refine hl.imp fun {a b} hab => ?_
  by_cases ha : a.1 == j <;> by_cases hb : b.1 == j <;> simp_all

/-- A row added whose digests no row holds keeps the rows apart. -/
theorem apartR_add {l : List Row} (hl : l.Pairwise (ApartR R f)) (i : Id) {x : Rec}
    (hx : ∀ d, Dg R f x d → ∀ q ∈ l, ¬ Dg R f q.2 d) : (l ++ [(i, x)]).Pairwise (ApartR R f) :=
  List.pairwise_append.2 ⟨hl, by simp, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb
    intro d had hxd; exact hx d hxd a ha had⟩

/-- A row put in place of row `p`, each of whose digests is `p`'s own or held by no row, keeps the rows apart. -/
theorem apartR_put {l : List Row} (hid : l.Pairwise fun a b => a.1 ≠ b.1) (hl : l.Pairwise (ApartR R f)) {p : Row}
    (hp : p ∈ l) {x : Rec} (hx : ∀ d, Dg R f x d → Dg R f p.2 d ∨ ∀ q ∈ l, ¬ Dg R f q.2 d) :
    (l.map fun r => if r.1 == p.1 then (p.1, x) else r).Pairwise (ApartR R f) := by
  rw [List.pairwise_map]
  refine (hid.and hl).imp_of_mem fun {a b} ha hb ⟨hab, hA⟩ => ?_
  by_cases hai : a.1 == p.1 <;> by_cases hbi : b.1 == p.1
  · exact absurd ((beq_iff_eq.1 hai).trans (beq_iff_eq.1 hbi).symm) hab
  · have ha' : a = p := ids_inj hid ha hp (beq_iff_eq.1 hai)
    subst ha'
    simp only [hai, hbi, ite_true, Bool.false_eq_true, ite_false]
    intro d hd
    rcases hx d hd with h | h
    · exact hA d h
    · exact h b hb
  · have hb' : b = p := ids_inj hid hb hp (beq_iff_eq.1 hbi)
    subst hb'
    simp only [hai, hbi, ite_true, Bool.false_eq_true, ite_false]
    intro d hd hd'
    rcases hx d hd' with h | h
    · exact hA d hd h
    · exact h a ha hd
  · simp only [hai, hbi, Bool.false_eq_true, ite_false]; exact hA

/-- A PUT or PATCH keeps the previous digest: a body never names it, and it is cut, so `build` keeps it. -/
theorem keepBorn_prev (hw : RotWF D R n f) {b : Body} (hn : names D n b = none) (o : Rec) (pa : Bool) :
    keepBorn D n o (build (D.sch n) (some o) pa b) R.prev = o R.prev := by
  have hb := names_none hw.dig hn R.prev (Or.inr (Or.inl hw.prv))
  simp [keepBorn, build, hb, hw.sec]

/-- A PUT or PATCH keeps the window's end (a PATCH) or drops it (a PUT: it is not Secret; the overlap ends at once). -/
theorem keepBorn_upto (hw : RotWF D R n f) {b : Body} (hn : names D n b = none) (o : Rec) (pa : Bool) :
    keepBorn D n o (build (D.sch n) (some o) pa b) R.upto = o R.upto ∨
      keepBorn D n o (build (D.sch n) (some o) pa b) R.upto = none := by
  have hb := names_none hw.dig hn R.upto (Or.inr (Or.inr hw.upt))
  simp only [keepBorn, build, hb]
  by_cases h1 : D.born n = some R.upto
  · rw [if_pos h1]; exact Or.inl rfl
  · rw [if_neg h1]
    by_cases h2 : (pa || (D.sch n).secret R.upto) = true
    · rw [if_pos h2]; exact Or.inl rfl
    · rw [if_neg h2]; exact Or.inr rfl

/-- A request of the one engine: a base request (`DReq`) or a regenerate or tick (`RReq`). -/
inductive MReq where
  | base (q : DReq)
  | rot (q : RReq)

def mstep (E : DEngine) (D : DSch) (R : Rot) (s : DSt) : MReq → DOut × DSt
  | .base q => dstep E D s q
  | .rot q => rstep E D R s q

def mlast (E : DEngine) (D : DSch) (R : Rot) : DSt → List MReq → DSt
  | s, [] => s
  | s, q :: qs => mlast E D R (mstep E D R s q).2 qs

/-- **one_row_per_digest over the one engine** (18.6 M1). Every step of a run that mixes the base moves (create,
activate, PUT, PATCH, delete, reads, ticks) and regenerates keeps `RowsOkR`: the ids distinct, and in each resource
that rotates no digest, current or previous, held by two rows. A create's or an activate's draw is refused when any
row holds its digest as current or previous (`clash`); a PUT or PATCH keeps both digests (`names` refuses a body that
names them). `hR`: each resource that declares `R.prev` declares the members as `RotWF` says. -/
theorem rowsOkR_mstep (hw : DWF D) (hR : ∀ m f, D.dig m = some f → D.prev m = some R.prev → RotWF D R m f)
    {s : DSt} (ho : RowsOkR D R s.rows) (q : MReq) : RowsOkR D R (mstep zd D R s q).2.rows := by
  have rp : ∀ k r, (∀ o g', r = .ok (o, g') → RowsOkR D R g') → RowsOkR D R (dreplay zd s k r).2.rows := by
    intro k r hr
    unfold dreplay
    cases k.bind s.kept with
    | some o => exact ho
    | none =>
      cases r with
      | error e => exact ho
      | ok og => rcases og with ⟨o, g'⟩; exact hr o g' rfl
  cases q with
  | rot q =>
    cases q with
    | tick d => exact ho
    | regen k c h n i v =>
      refine rp k _ fun o g' hr => ?_
      obtain ⟨f, -, -, hd, -, -, -, -, -, -, -, -, -, hp, -⟩ := regen_cases hr
      exact rowsOkR_regen (hR n f hd hp) ho hr
  | base q =>
    cases q with
    | get => exact ho
    | list => exact ho
    | aggregate => exact ho
    | tick => exact ho
    | create k c h n i b v =>
      refine rp k _ fun o g' hr => ?_
      obtain ⟨_, hi, x, rfl, ⟨_, hxe⟩, hx⟩ := create_cases hw hr
      refine rowsOkR_setAt ho (ids_add (ho n).1 hi x) fun f hd hp => ?_
      have hw' := hR n f hd hp
      refine apartR_add ((ho n).2 f hd hp) i fun d hdx => ?_
      have hxe' : x R.prev = none := hxe f R.prev hd hp hw'.bornNe hw'.ne_pf
      rcases hdx with hdx | hdx
      · rcases hx with ⟨h0, _⟩ | ⟨f', hf', _, _, hcl, hxf, _⟩
        · rw [h0 f hd] at hdx; cases hdx
        · rw [hd] at hf'; obtain rfl := Option.some.inj hf'
          rw [hxf] at hdx; obtain rfl := Option.some.inj hdx
          exact clashR_false hw' hcl
      · rw [hxe'] at hdx; cases hdx
    | activate k c h n i v =>
      refine rp k _ fun o g' hr => ?_
      obtain ⟨f, hd, _, _, hcl, _, p, hp, hpi, _, _, _, rfl⟩ := activate_cases hr
      subst hpi
      refine rowsOkR_setAt ho (ids_put (ho n).1 _ _) fun f' hd' hpv => ?_
      rw [hd] at hd'; obtain rfl := Option.some.inj hd'
      have hw' := hR n f hd hpv
      refine apartR_put (ho n).1 ((ho n).2 f hd hpv) hp fun d hdx => ?_
      rcases hdx with h | h
      · simp only [setF, ↓reduceIte, Option.some.injEq] at h
        subst h; exact Or.inr (clashR_false hw' hcl)
      · left; right; simpa [setF, hw'.ne_pf] using h
    | update k pa n i b =>
      refine rp k _ fun o g' hr => ?_
      obtain ⟨hn, _, p, hp, hpi, rfl⟩ := update_cases hr
      subst hpi
      refine rowsOkR_setAt ho (ids_put (ho n).1 _ _) fun f hd hpv => ?_
      have hw' := hR n f hd hpv
      refine apartR_put (ho n).1 ((ho n).2 f hd hpv) hp fun d hdx => Or.inl ?_
      rcases hdx with h | h
      · exact Or.inl (by rw [← keepBorn_dig hw hd hn p.2 pa]; exact h)
      · exact Or.inr (by rw [← keepBorn_prev hw' hn p.2 pa]; exact h)
    | delete n i =>
      refine rp none _ fun o g' hr => ?_
      obtain ⟨_, rfl⟩ := delete_cases hr
      exact rowsOkR_setAt ho ((ho n).1.filter _) fun f hd hp => ((ho n).2 f hd hp).filter _

theorem rowsOkR_mrun (hw : DWF D) (hR : ∀ m f, D.dig m = some f → D.prev m = some R.prev → RotWF D R m f) :
    ∀ (qs : List MReq) {s : DSt}, RowsOkR D R s.rows → RowsOkR D R (mlast zd D R s qs).rows
  | [], _, ho => ho
  | q :: qs, _, ho => rowsOkR_mrun hw hR qs (rowsOkR_mstep hw hR ho q)

/-- **lookup_by_value over any run** (18.6 M1): `lookupAt_eq` with its hypothesis proved, not assumed. After any run of
the one engine from the empty store, the lookup by `p` at `t` finds row `i` iff row `i` is live and accepts `p` at `t`. -/
theorem lookupAt_eq_run (hw : DWF D) (hR : ∀ m f, D.dig m = some f → D.prev m = some R.prev → RotWF D R m f)
    (hn : RotWF D R n f) (qs : List MReq) (t p : Val) (i : Id) :
    lookupAt D R (mlast zd D R s0 qs).rows n t p = some i ↔
      ∃ x, (i, x) ∈ (mlast zd D R s0 qs).rows n ∧ accepts D R f t x p = true :=
  lookupAt_eq (rowsOkR_mrun hw hR qs fun _ => ⟨List.Pairwise.nil, fun _ _ _ => List.Pairwise.nil⟩) hn.dig hn.prv t p i

/-- **rot_not_written** (18.6 M2). A create, replace or patch whose body names the previous digest or the window's
end is refused, whatever the value. -/
theorem rot_not_written (hw : RotWF D R n f) (E : DEngine) (g : Rows) (t : Val) {b : Body}
    (hb : (b R.prev).isSome = true ∨ (b R.upto).isSome = true) (c : Chain) (h : Bool) (i : Id) (v : Val) (pa : Bool) :
    (∃ e, create E D g t c h n i b v = .error (.invalid e)) ∧ ∃ e, update D g pa n i b = .error (.invalid e) := by
  obtain ⟨e, he⟩ : ∃ e, names D n b = some e := by
    cases hn : names D n b with
    | some e => exact ⟨e, rfl⟩
    | none =>
      rcases hb with hb | hb
      · simp [names_none hw.dig hn R.prev (Or.inr (Or.inl hw.prv))] at hb
      · simp [names_none hw.dig hn R.upto (Or.inr (Or.inr hw.upt))] at hb
  exact ⟨⟨e, by simp [create, he]⟩, ⟨e, by simp [update, he]⟩⟩

/-- **update_never_widens** (18.6 M2). A PUT or PATCH of a row of a resource that rotates never widens what the row
accepts: the new record accepts a value at an instant only if the old one did (the digest and the previous digest are
kept; the window's end is kept by a PATCH, dropped by a PUT). So `regenerate_overlap`'s "nothing else is accepted"
holds across every later PUT and PATCH, not only until the next write. Every row `i` after the write is the new
record, and the row `i` the write read accepts all it accepts. -/
theorem update_never_widens (hd : DWF D) (hw : RotWF D R n f) {g : Rows} {pa : Bool} {i : Id} {b : Body}
    {out : DOut} {g' : Rows} (hr : update D g pa n i b = .ok (out, g')) :
    ∀ x', (i, x') ∈ g' n → ∃ x, (g n).find? (fun q => q.1 == i) = some (i, x) ∧
      ∀ t p, accepts D R f t x' p = true → accepts D R f t x p = true := by
  intro x' hx'
  cases hn : names D n b with
  | some e => simp [update, hn] at hr
  | none =>
  cases hq : (g n).find? (fun q => q.1 == i) with
  | none => simp [update, hn, hq] at hr
  | some p =>
  have e : update D g pa n i b = put D g n i (some p.2) (keepBorn D n p.2 (build (D.sch n) (some p.2) pa b)) [] := by
    simp [update, hn, hq]
  rw [e] at hr
  obtain ⟨-, rfl⟩ := put_ok hr
  have hpi : p.1 = i := by simpa using List.find?_some hq
  have hx : x' = keepBorn D n p.2 (build (D.sch n) (some p.2) pa b) := by
    simp only [setAt_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hx'
    obtain ⟨r, -, hr'⟩ := hx'
    cases hri : (r.1 == i)
    · simp only [hri, Bool.false_eq_true, ↓reduceIte] at hr'; subst hr'; simp at hri
    · simp only [hri, ↓reduceIte] at hr'; exact (Prod.mk.inj hr').2.symm
  subst hx
  refine ⟨p.2, by rw [← hpi], fun t q h => ?_⟩
  · have e1 := keepBorn_dig hd hw.dig hn p.2 pa
    have e2 := keepBorn_prev hw hn p.2 pa
    unfold accepts at h ⊢
    rw [e1, e2] at h
    rcases keepBorn_upto hw hn p.2 pa with e3 | e3
    · rwa [e3] at h
    · rw [e3] at h; simp only [Bool.and_false, Bool.or_false] at h; simp [h]

/-! ### controls and witnesses -/

/-- Control (the window's bound): drop the bound (`acceptsNB`: the previous digest is accepted whatever the clock) and
the old value is accepted after the window has closed, which `regenerate_overlap` forbids. -/
theorem window_bound_needed (hw : RotWF D R n f) (x : Rec) (d v t t' p : Val) (hc : t + R.win ≤ t') (hp : D.H p = d)
    (hv : D.H p ≠ D.H v) :
    acceptsNB D R f (rot D R f d v t x) p = true ∧ accepts D R f t' (rot D R f d v t x) p = false := by
  refine ⟨by simp [acceptsNB, rot_prev hw, hp], ?_⟩
  cases h : accepts D R f t' (rot D R f d v t x) p
  · rfl
  · rcases (rot_accepts hw d v t t' p x).1 h with h | ⟨_, h2⟩
    · exact absurd h hv
    · exact absurd (Nat.lt_of_lt_of_le h2 hc) (Nat.lt_irrefl _)

theorem rowsOkR_empty (D : DSch) (R : Rot) : RowsOkR D R s0.rows := fun _ => ⟨List.Pairwise.nil, fun _ _ _ => List.Pairwise.nil⟩

/-- Resource 0 of `D0` with the rotation members: 3 the previous digest (Secret), 4 the window end. -/
def keyRes2 : Res := { keyRes with fields := [0, 1, 2, 3, 4], secret := fun f => f == 1 || f == 3 }

def D2 : DSch :=
  { D0 with
    sch := fun _ => keyRes2
    prev := fun n => if n = 0 then some 3 else none
    upto := fun n => if n = 0 then some 4 else none }

/-- One hour of overlap. -/
def R0 : Rot := ⟨3, 4, 3600⟩

theorem rotwf_D2 : RotWF D2 R0 0 1 where
  dig := by decide
  sec := by decide
  ne_pf := by decide
  ne_uf := by decide
  ne_pu := by decide
  prv := by decide
  upt := by decide
  bornNe := by decide
  bornNeU := by decide

/-- A person creates key 1 (value 5, digest 1005) at instant 0, 100 s later regenerates it (value 6), 100 s after that
again (value 7). -/
def sR1 : DSt := dlast zd D2 s0 [.create none (some (.person, [])) true 0 1 (nm 7) 5]
def reg (k : Option Key) (c : Chain) (v : Val) : RReq := .regen k c true 0 1 v
def person : Chain := some (.person, [])
def sR2 : DSt := (rstep zd D2 R0 (rstep zd D2 R0 sR1 (.tick 100)).2 (reg none person 6)).2
def sR3 : DSt := (rstep zd D2 R0 (rstep zd D2 R0 sR2 (.tick 100)).2 (reg none person 7)).2

/-- Every hypothesis holds of a real run: right after the regenerate the old and the new value find the key, one
second before the window closes the old one still does, at its close only the new one does; a third value finds
nothing; the person is shown the new value once. The second regenerate drops the first value for good. -/
theorem overlap_witness :
    (rstep zd D2 R0 (rstep zd D2 R0 sR1 (.tick 100)).2 (reg none person 6)).1.2 = [6] ∧
    lookupAt D2 R0 sR2.rows 0 100 5 = some 1 ∧ lookupAt D2 R0 sR2.rows 0 100 6 = some 1 ∧
    lookupAt D2 R0 sR2.rows 0 3699 5 = some 1 ∧ lookupAt D2 R0 sR2.rows 0 3700 5 = none ∧
    lookupAt D2 R0 sR2.rows 0 3700 6 = some 1 ∧ lookupAt D2 R0 sR2.rows 0 100 9 = none ∧
    lookupAt D2 R0 sR3.rows 0 200 5 = none ∧ lookupAt D2 R0 sR3.rows 0 200 6 = some 1 ∧
    lookupAt D2 R0 sR3.rows 0 200 7 = some 1 ∧ lookupAt D2 R0 sR3.rows 0 3800 6 = none := by
  decide

/-- Control (the bound), concrete: with no bound the first value finds the key a day later. -/
theorem unbounded_finds_old_value :
    ((sR2.rows 0).find? fun q => acceptsNB D2 R0 1 q.2 5).map (·.1) = some 1 ∧
      lookupAt D2 R0 sR2.rows 0 86400 5 = none := by
  decide

/-- Control (`personsOnly`): without the check by kind an agent's regenerate shows it the new value; with it, nothing. -/
theorem regen_agent_sees_without_kind_check :
    (rstep { zd with personsOnly := false } D2 R0 sR1 (reg none (some (.agent, [])) 6)).1.2 = [6] ∧
    (rstep zd D2 R0 sR1 (reg none (some (.agent, [])) 6)).1.2 = [] ∧
    (rstep zd D2 R0 sR1 (reg none (some (.person, [.person])) 6)).1.2 = [] ∧
    (rstep zd D2 R0 sR1 (reg none person 6)).1.2 = [6] := by
  decide

/-- Control (`keepBare`): a kept answer that holds the value shows it again at the replay. -/
theorem regen_keep_shown_leaks :
    (rstep { zd with keepBare := false } D2 R0 (rstep { zd with keepBare := false } D2 R0 sR1 (reg (some 3) person 6)).2
      (reg (some 3) person 6)).1.2 = [6] ∧
    (rstep zd D2 R0 (rstep zd D2 R0 sR1 (reg (some 3) person 6)).2 (reg (some 3) person 6)).1.2 = [] := by
  decide

/-- A regenerate whose value hashes to a stored digest, the key's own old one included, is refused (the fresh draw is
retried in the Go). -/
theorem regen_old_value_refused :
    isRef (rstep zd D2 R0 sR1 (reg none person 5)).1.1 = true := by
  decide

/-! ### the one engine: witnesses and controls (18.6 M1, M2) -/

theorem dwf_D2 : DWF D2 where
  wf :=
    { filter := by
        intro n f h
        simp only [D2, keyRes2, keyRes, Bool.or_eq_true, beq_iff_eq] at h ⊢
        rcases h with rfl | rfl <;> decide
      sort := fun _ _ _ => rfl
      unique := fun _ _ _ => rfl
      edge := fun _ _ _ => rfl
      blind := fun _ _ _ => rfl }
  sec := by
    intro n f h
    simp only [D2, D0] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  bornNe := dwf_D0.bornNe

theorem rotwf_all_D2 : ∀ m f, D2.dig m = some f → D2.prev m = some R0.prev → RotWF D2 R0 m f := by
  intro m f hd hp
  by_cases hm : m = 0
  · subst hm
    have h1 : D2.dig 0 = some 1 := by decide
    rw [h1] at hd; obtain rfl := Option.some.inj hd
    exact rotwf_D2
  · simp [D2, hm] at hp

/-- The engine before 18.6 M1, as a mutant of the schema: `D2` with no previous column declared, so `clash` checks the
current digest only (and `names` the Digest only). Every move is the real engine's; only the declaration is dropped. -/
def D2c : DSch := { D2 with prev := fun _ => none }

/-- Witness and control of 18.6 M1 (the review's C2). At `sR2` row 1 holds the digest of 5 as its previous digest. A
person's create of row 2 drawing 5 is refused, and so is a person's activate of a pending row 2 drawing 5; a fresh draw
(9) is accepted by both. Control, a run of the real engine on `D2c` (the current-digest check alone): the create
drawing 5 is accepted, and in the rows it leaves rows 1 and 2 both accept 5 at 200, the double answer
`lookupAt_eq_run` rules out. -/
theorem create_prev_clash_refused :
    clash D2 sR2.rows 0 5 = true ∧ clash D2c sR2.rows 0 5 = false ∧
    isRef (dstep zd D2 sR2 (.create none person true 0 2 (nm 8) 5)).1.1 = true ∧
    isRef (dstep zd D2 sR2 (.create none person true 0 2 (nm 8) 9)).1.1 = false ∧
    isRef (dstep zd D2 (dstep zd D2 sR2 (.create none (some (.agent, [])) true 0 2 (nm 8) 0)).2
      (.activate none person true 0 2 5)).1.1 = true ∧
    isRef (dstep zd D2 (dstep zd D2 sR2 (.create none (some (.agent, [])) true 0 2 (nm 8) 0)).2
      (.activate none person true 0 2 9)).1.1 = false ∧
    isRef (dstep zd D2c sR2 (.create none person true 0 2 (nm 8) 5)).1.1 = false ∧
    (((dstep zd D2c sR2 (.create none person true 0 2 (nm 8) 5)).2.rows 0).filter
      (fun (q : Row) => accepts D2 R0 1 200 q.2 5)).map (fun r : Row => r.1) = [1, 2] := by
  decide

/-- Control of `RotWF.bornNeU`: on `D2` with the create instant declared as the window's end, a regenerate at 100 moves
`created_at` from 0 to 3700 (and so the instant `expired` reads); `rot_keeps_born` forbids it. -/
theorem born_upto_moves :
    ({ D2 with born := fun _ => some 4 } : DSch).born 0 = some R0.upto ∧
    rot { D2 with born := fun _ => some 4 } R0 1 1005 6 100 (setF 4 0 fun _ => none) 4 = some 3700 := by
  decide

/-- A run of the one engine: a person creates key 1 (5), 100 s later regenerates it (6), then creates key 2 drawing
5 (refused: row 1 holds it as previous) and again drawing 9. -/
def qsM : List MReq :=
  [.base (.create none person true 0 1 (nm 7) 5), .rot (.tick 100), .rot (reg none person 6),
    .base (.create none person true 0 2 (nm 8) 5), .base (.create none person true 0 2 (nm 8) 9)]

/-- Every hypothesis of `lookupAt_eq_run` holds of `D2`, `R0` and a real run, and each value finds its own row. -/
theorem mixed_run_witness :
    ((mlast zd D2 R0 s0 qsM).rows 0).map (·.1) = [1, 2] ∧
    lookupAt D2 R0 (mlast zd D2 R0 s0 qsM).rows 0 100 5 = some 1 ∧
    lookupAt D2 R0 (mlast zd D2 R0 s0 qsM).rows 0 100 6 = some 1 ∧
    lookupAt D2 R0 (mlast zd D2 R0 s0 qsM).rows 0 100 9 = some 2 ∧
    RowsOkR D2 R0 (mlast zd D2 R0 s0 qsM).rows :=
  ⟨by decide, by decide, by decide, by decide, rowsOkR_mrun dwf_D2 rotwf_all_D2 qsM (rowsOkR_empty D2 R0)⟩

/-- A body that sets member `f` to `v`. -/
def bodyAt (f : Field) (v : Val) : Body := fun g => if g = f then some (some v) else none

/-- Witness and controls of 18.6 M2 (the review's C1, C1b at `sR2`). A PATCH that names the window's end, or the
previous digest, is refused. Without the refusal (the record `build` would store), a window's end moved a day on lets
the old value 5 in at 86400, and a chosen previous digest lets 42 in at 200. A PATCH naming neither keeps the overlap
(5 at 200); a PUT naming neither drops the window's end (5 at 200 finds nothing, 6 still does: it fails closed). -/
theorem rot_members_refused :
    isRef (dstep zd D2 sR2 (.update none true 0 1 (bodyAt 4 1000000))).1.1 = true ∧
    isRef (dstep zd D2 sR2 (.update none true 0 1 (bodyAt 3 (D2.H 42)))).1.1 = true ∧
    ((sR2.rows 0).find? (·.1 == 1)).map
      (fun p => accepts D2 R0 1 86400 (build keyRes2 (some p.2) true (bodyAt 4 1000000)) 5) = some true ∧
    ((sR2.rows 0).find? (·.1 == 1)).map
      (fun p => accepts D2 R0 1 200 (build keyRes2 (some p.2) true (bodyAt 3 (D2.H 42))) 42) = some true ∧
    lookupAt D2 R0 (dstep zd D2 sR2 (.update none true 0 1 (nm 9))).2.rows 0 200 5 = some 1 ∧
    lookupAt D2 R0 (dstep zd D2 sR2 (.update none false 0 1 (nm 9))).2.rows 0 200 5 = none ∧
    lookupAt D2 R0 (dstep zd D2 sR2 (.update none false 0 1 (nm 9))).2.rows 0 200 6 = some 1 := by
  decide

/-! ## Material an identity override draws: answered once, to `persons` only (round table 96 C3, story G3 step 6)

`enrol_factor_user` draws a TOTP secret, `regenerate_recovery_user` ten recovery codes. Each is an action of `user` in
identity's `Only`, served by identity's override in one `z0.Do` with no Idempotency-Key replay (RT96 M4); the material is
identity's private row (`identity.mfa`: the secret sealed under the KEK; `identity.recovery`: the codes digested), never
a field of a core resource (RT96 H5), so the core layer above does not cover it. `GSt` is that private store: a slot (a
user's secret, or a user's codes) and the stored form `st v` of each value (`st` any function: the seal or the digest).
`gen slot c vs` is the override: `vs` the values drawn for this request (crypto/rand), `c` the chain of the HTTP
request's principal (not the handler's `AsHandlerFor` authority); it replaces the slot (a new enrol replaces a pending
secret; a regenerate voids the old codes). `read` is every other exit of those facts (a get of `user` with
`mfa_confirmed_at` and the Generated `recovery_left`, a list, an event, an audit row). Two switches, each a control: the
gate (`persons` is the real one) and a read that unseals (`un`, the inverse of `st`).

The law is close to the step's definition: its weight is in the Go list and the two controls.

What the Go must do (the MFA tests of G3):
- [ ] the overrides of `enrol_factor_user` and `regenerate_recovery_user` answer the secret or the codes only when the
  REQUEST's principal is `Persons()` (a known person, no `Via`), whatever the authority the handler's `Do` runs under;
  any other chain is 403 and nothing is written (no pending factor, the old codes kept). Tests: an agent's token, a
  person via an agent, a key, MCP: 403, no row; a person: the value, whose seal or digest is the stored one.
- [ ] both actions are `Idempotent: false` (no kept answer); the value is in no event, outbox row, audit row, log,
  error text, `Match` or hypermedia control; no read (`GET /users/{id}`, `GET {P}/mfa`, a list) ever answers the
  secret or a code again, only `mfa_confirmed_at` and `recovery_left`.
- [ ] the value is drawn per attempt inside the retry loop; the slot is replaced in the same transaction (a new enrol
  replaces a pending secret; a regenerate voids every old code: `Mfa.regen_voids_old`); the secret stays sealed with its
  row bound in the AAD (`Sealed.sealed_moved_refused`). -/

structure GSt where
  stored : List (Nat × Val)

inductive GReq where
  | gen (slot : Nat) (c : Chain) (vs : List Val)
  | read (slot : Nat) (c : Chain)

def gstepW (gate : Chain → Bool) (opens : Bool) (st un : Val → Val) (s : GSt) : GReq → List Val × GSt
  | .gen slot c vs =>
    if gate c then (vs, ⟨vs.map (fun v => (slot, st v)) ++ s.stored.filter (fun p => p.1 ≠ slot)⟩) else ([], s)
  | .read slot c =>
    if opens && gate c then ((s.stored.filter (fun p => p.1 = slot)).map (fun p => un p.2), s) else ([], s)

/-- The answers of a run. -/
def gruns (gate : Chain → Bool) (opens : Bool) (st un : Val → Val) : GSt → List GReq → List (List Val)
  | _, [] => []
  | s, q :: qs => (gstepW gate opens st un s q).1 :: gruns gate opens st un (gstepW gate opens st un s q).2 qs

/-- The values a request draws. -/
def draws : GReq → List Val
  | .gen _ _ vs => vs
  | .read _ _ => []

theorem gruns_sub (st un : Val → Val) : ∀ (qs : List GReq) (s : GSt),
    (gruns persons false st un s qs).flatten.Sublist (qs.flatMap draws)
  | [], _ => by simp [gruns]
  | q :: qs, s => by
    simp only [gruns, List.flatten_cons, List.flatMap_cons]
    refine List.Sublist.append ?_ (gruns_sub st un qs _)
    cases q with
    | gen slot c vs => simp only [gstepW, draws]; cases persons c <;> simp
    | read slot c => simp [gstepW, draws]

/-- RT96 §4, "the TOTP secret and the recovery codes are answered once, to a person acting for no one": in any run of
the override and the reads, from any store, (1) a non-empty answer is the answer of a `gen` whose request principal is
`persons` (a known person with no `Via`), and it is exactly that request's own drawn values; (2) when the run's draws
are distinct (crypto/rand), no value is answered twice in the whole run; (3) a `gen` by any other chain (an agent, a
delegate, a service, a handler, no principal) answers nothing and stores nothing: no factor is enrolled and no code
regenerated for it. -/
theorem sealed_shown_once (st un : Val → Val) (s : GSt) (qs : List GReq) :
    (∀ (k : Nat) (o : List Val), (gruns persons false st un s qs)[k]? = some o → o ≠ [] →
      ∃ slot c, qs[k]? = some (GReq.gen slot c o) ∧ persons c = true) ∧
    ((qs.flatMap draws).Nodup → (gruns persons false st un s qs).flatten.Nodup) ∧
    ∀ slot c vs, persons c = false → gstepW persons false st un s (.gen slot c vs) = ([], s) := by
  refine ⟨?_, fun h => (gruns_sub st un qs s).nodup h, fun slot c vs hc => by simp [gstepW, hc]⟩
  induction qs generalizing s with
  | nil => intro k o h; simp [gruns] at h
  | cons q qs ih =>
    intro k o h hne
    cases k with
    | zero =>
      simp only [gruns, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      cases q with
      | gen slot c vs =>
        cases hc : persons c with
        | true => exact ⟨slot, c, by simp [gstepW, hc], hc⟩
        | false => simp [gstepW, hc] at hne
      | read slot c => simp [gstepW] at hne
    | succ k =>
      simp only [gruns, List.getElem?_cons_succ] at h
      obtain ⟨slot, c, h1, h2⟩ := ih _ k o h hne
      exact ⟨slot, c, by simpa using h1, h2⟩

/-- Non-vacuity: a person with no `Via` enrols (secret 5) and regenerates codes (6, 7); an agent's enrol answers
nothing; the reads answer nothing; the draws are distinct. -/
theorem sealed_witness :
    gruns persons false id id ⟨[]⟩ [.gen 1 (some (.person, [])) [5], .gen 2 (some (.person, [])) [6, 7],
      .gen 1 (some (.agent, [])) [8], .read 1 (some (.person, []))] = [[5], [6, 7], [], []] := by
  decide

/-- Control, "a read that unseals" (a `GET /mfa` that shows the QR again): the secret is answered twice. -/
theorem unsealed_read_shows_twice :
    gruns persons true id id ⟨[]⟩ [.gen 1 (some (.person, [])) [5], .read 1 (some (.person, []))] = [[5], [5]] := by
  decide

/-- Control, "no gate" (the override trusts its `AsHandlerFor` authority, or checks "not an agent"): an agent's enrol
is answered the secret, and so is a person acting through a delegate. -/
theorem ungated_agent_sees :
    gruns (fun _ => true) false id id ⟨[]⟩ [.gen 1 (some (.agent, [])) [5], .gen 2 (some (.person, [.agent])) [6]] =
      [[5], [6]] := by
  decide

end Z0laws.SecretDigest

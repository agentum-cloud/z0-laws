/-!
# Secret: a Secret member never reaches an output

`Secret()` on a field makes it write-only: a create, a replace, a patch or a batch may set it, the store keeps it, the
Hooks and Rules see it (`rec`, `Old`, `New`), and no answer of the API holds it: not the answer of a write, a get, a
list, a batch, an expand, an MCP result (MCP goes over the same HTTP handler), the OpenAPI document, nor the KEPT
answer of an Idempotency-Key. The Go cuts the record with `model.Hide(r, rec)` at the exits of the engine (`commit`,
the early return of `OpRestore`, `GetExpand` after `embed`, `ListExpand` after `embed`, and each embedded target with
its OWN resource). A PUT that leaves the Secret out KEEPS the stored value (the client cannot read it back, so
GET-then-PUT would erase it otherwise); a null removes it, refused when the field is required.

Storage (Calvin, 2026-12-16): every `Secret()` field is sealed at rest under the app's KEK, bound to its resource, field
and id (`Sealed`). This model's store holds the OPENED value: the outputs are equal whatever the plain text, as long as
every seal opens; a seal that does not open fails the read with an error that names the address, never the value
(`Sealed`, Go-must 4). `Res.secret` is the cut, which a Digest field gets too (`SecretDigest`): a Digest is stored as
its digest, not sealed.

Model. A store holds, for each resource, a list of rows `(id, record)`, and the kept answers of the Idempotency-Keys.
A record gives each member an optional value. A resource declares its fields, which are Secret, required, Filter,
Sort, Unique, which is the field of a to-one edge (and to which resource), the scope of its rule for the actor (an
equality filter, as `Scope`), and the rule's decision on a write (`allow old new`). `hide` is `model.Hide`. The
requests are get (with expand of edges), list (filter, sort, scope, cursor, limit), an aggregate (count by a field),
create, replace (PUT), patch, batch (all or nothing), each write and batch with an optional Idempotency-Key, and the
OpenAPI document of a resource. A refusal (404, 409 with the field, 400 with the field, 403) is an output like any
other. The engine is `step`; `run` runs a sequence of requests from one store and lists their outputs.

The main law, `outputs_independent_of_secrets`: two stores that differ only in the Secret members of their rows (the
rows are equal once each is cut with its own resource) give EQUAL outputs for every sequence of requests. It is not
true by construction: the engine filters, sorts, checks uniqueness and decides on the RAW rows and cuts only at the
exit, and an output carries every non-secret member, so `outputs_depend_on_public_members` shows two stores that
differ in one public member answering differently. The controls are counterexamples of the law for a weakened engine
or schema; each says whether the Go REFUSES it (when the schema is read, or at the request) or CUTS it:
* `filter_on_secret_leaks`: a list that filters on a Secret answers whether a guess is equal (refused at declaration);
* `sort_on_secret_leaks`: an order by a Secret tells which of two values is smaller (refused at declaration; the
  pin is Sort and not Filter, so `WF.sort` is needed on its own);
* `aggregate_on_secret_leaks`: counts grouped by a Secret give the values (z0 has no aggregate yet: a group-by may only
  read a Filter field, so the declaration refusal covers it; any future aggregate must keep that rule);
* `unique_on_secret_leaks`: a 409 on a Unique Secret says the value is taken (refused at declaration; the model has
  single-field Unique only, a `Unique(...)` tuple that names a Secret is the same leak and is refused too);
* `edge_on_secret_leaks`: an expand on a Secret edge field tells the id it holds (refused at declaration);
* `scope_on_secret_leaks`: a Rule scope that names a Secret makes the list an oracle of it, and the cursor would bind a
  digest of its values (refused at the request: 403, `model.Resource.Scope`);
* `kept_before_cut_leaks`: an Idempotency-Key answer kept BEFORE the cut gives the Secret back at the replay (cut:
  the answer is cut in `commit`, before it is kept);
* `embed_with_source_cut_leaks`: an embedded target cut with the SOURCE's Secret set shows the target's Secret (cut:
  `embed` cuts each target with its own resource);
* `page_cut_by_raw_size_leaks`: a byte cap that weighs the RAW record ends the page earlier when a Secret is longer:
  the page length and the cursor tell the Secret's length (to cut: weigh the record after `Hide`);
* `rule_decides_on_secret_leaks`: a write rule whose decision reads a Secret makes its 403 tell one bit of it (the
  app's: z0 hands the rule the whole record, as a log line is the app's);
* `good_is_needed`: a row that lacks a required Secret (no NOT NULL) makes a PUT without it answer 400 in one store
  and 200 in the other.
`replace_keeps_secret`: a PUT that leaves a Secret out stores the row with its stored value (the rule and the Hooks
are given that record, `replace_stores`) and answers without it; `replace_null_removes_secret`: a null removes it;
`replace_null_required_refused`: refused when the field is required. Witnesses: `secret_stores_agree` (two different
stores satisfy every hypothesis of the main law), `outputs_depend_on_public_members`, `replace_keeps_secret_run`.

What the Go must satisfy (each a hypothesis of the main law or a statement of the model, and a test of story 7.1):
- [ ] every exit of the engine cuts: `commit` (create, update, patch, delete, restore), the early return of
  `OpRestore`, `GetExpand`, `ListExpand`, every batch item;
  REST is the only caller of the engine and MCP calls REST, so no other path answers a record;
- [ ] the cut uses the resource of the RECORD, not of the request: an embedded target is cut with its own resource
  (`embedOwn`);
- [ ] the answer is kept for an Idempotency-Key AFTER the cut (`keepCut`; the raw `z0_idempotency` value holds no
  Secret);
- [ ] filters, sort, uniqueness and the rule decide on the RAW row, and the cut never changes an id (the model);
- [ ] Secret with Filter, Sort or Unique, or in a `Unique(...)` tuple, is refused when the schema is read
  (`WF.filter`, `WF.sort`, `WF.unique`); with Default or Values too (below);
- [ ] a Rule scope that names a Secret is a 403 for get, list and the target of an expand (`scopeCheck`);
- [ ] the field of an edge is never Secret (`WF.edge`: an expand would tell the id it holds): refused when the schema
  is read. Test: a schema whose edge field is Secret is refused, with an error that names Secret;
- [ ] Secret with Immutable is refused when the schema is read. An Immutable field refuses a write that changes it,
  so a PATCH or PUT that sends a guess answers 200 when the guess equals the stored Secret and 400 when it differs:
  an oracle of the value (not modelled: the model has no Immutable). Test: a schema with `Secret().Immutable()` is
  refused;
- [ ] the byte cap of a page weighs the record AFTER `Hide` (`weighCut`): both the store's stop on the size of a row
  (`internal/postgres/query.go`, `RecordSize`) and `embed`'s end of a list with expand on the size of its targets
  (`internal/engine/expand.go`, `listSize`). Rows of ~25 KB public and ~25 KB Secret weighed raw end a 200-row page
  near 168 rows. Weigh `Hide(r, rec)` in both places, or SELECT no Secret column for an API list (the memory bound
  becomes PageBytes plus the Secret bytes). Test: two stores whose Secrets differ only in length give the same page
  length and the same `next`, with and without expand. A rule's read over PageBytes (`internal/engine/policy.go`)
  fails the request on the raw size: a length channel of the app's rule reads, documented;
- [ ] the value checks of a kept Secret (MinLength, MaxLength, Min, Max, Enum: the model's `check` has only required,
  Unique and the rule). A PATCH checks the merged record with the stored Secret (`internal/engine/ops.go`): a stored
  Secret that breaks the current limits (after a schema change) would make a PATCH that leaves it out a 400 in one
  store and a 200 in the other. Either every stored row meets the current limits (`Good` extended), or the check of a
  PATCH (and of a batch patch or update) skips the Secret members the body does not send, and the hook re-check
  (`internal/engine/hook.go`) does not undo it. A PUT checks before the merge (`PrepareReplace`). Test: a stored
  Secret over the current MaxLength, a PATCH that leaves it out answers as for a Secret within it;
- [ ] a rule's decision on a write does not read a Secret (`WF.blind`): the app's obligation, documented;
- [ ] a rule's computed scope does not take its values from a Secret: the model's scope is a constant of the
  resource, the Go's is computed per request and the Reader hands the rule RAW records (`policy.go`); the read twin of
  `WF.blind`, the app's obligation, documented;
- [ ] a Hook that writes a public member derived from a Secret, or returns an error whose text holds one, is the
  app's (the model has no Hooks beyond the record the rule is given), documented;
- [ ] a required field is NOT NULL in the table (`Good`: every row holds every required member), so a PUT without
  the Secret never fails on a row that lacks it;
- [ ] a PUT without a Secret keeps the stored value, a null removes it, refused when required (`PrepareReplace`,
  `keepSecrets`); a batch `update` follows the same rule; a PATCH keeps every member it leaves out.

Not modelled: the explorer (a static page that reads OpenAPI and the API); ETag, Location and Link (they carry a
version or an id); the outbox event (ids and metadata only, `outbox.go`); logs (a rule or hook that logs a Secret is
the app's); a Secret inside the value of a JSON member (the cut is per member); database error details (the `Detail`
of a 23514 holds the whole row: a separate law and story map a refusal from the message or the constraint name only);
Default and Values (refused because the OpenAPI document PUBLISHES them, which is a fact of the schema, not of the
store, so a store noninterference cannot see it; the model's OpenAPI output marks each field Secret or not and holds
no value); the read scope of a write's target (Policy); delete and restore (they answer a stored record: the same cut as
`commit`); the request hash of an Idempotency-Key; the index of the failing op of a batch; a list WITH expand (`ListExpand`'s
`embed`: the model's list has no expand; its targets go through the same `target` as get's, and the byte cut over
them is the checklist item above); `Unique(...)` tuples (single-field Unique only); the value checks of a field
(checklist); timing (an answer's time may depend on a Secret's length: not a channel this law speaks of).
-/

namespace Z0laws.Secret

abbrev Field := Nat
abbrev Val := Nat
abbrev Id := Nat
abbrev RName := Nat
abbrev Key := Nat

/-- A record: the value of each member, `none` when absent or null. -/
abbrev Rec := Field → Option Val
/-- A stored row: its id and its record. -/
abbrev Row := Id × Rec
/-- The rows of every resource. -/
abbrev Rows := RName → List Row

/-- A member of a write's body: absent (`none`), JSON null (`some none`), or a value. -/
abbrev Body := Field → Option (Option Val)

/-- A resource: its declared fields (in order), which are Secret, required, Filter, Sort, Unique, the target resource
of an edge's field, the scope of its rule for the actor (an equality filter) and the rule's decision on a write
(`allow old new`, `old` none for a create). -/
structure Res where
  fields : List Field
  secret : Field → Bool
  required : Field → Bool
  filter : Field → Bool
  sort : Field → Bool
  unique : Field → Bool
  edge : Field → Option RName
  scope : List (Field × Val)
  allow : Option Rec → Rec → Bool

/-- The schema: the resource of each name. -/
abbrev Schema := RName → Res

/-- `model.Hide`: the record without its Secret members. -/
def hide (r : Res) (x : Rec) : Rec := fun f => if r.secret f then none else x f

/-- A row cut with its resource: the id is kept. -/
def hideRow (r : Res) (p : Row) : Row := (p.1, hide r p.2)

/-- A list query: equality filters, an optional sort field, the cursor (the id after which the page starts), a limit,
and the byte cap of the page (`PageBytes`). -/
structure Query where
  filter : List (Field × Val)
  sort : Option Field
  after : Option Id
  limit : Nat
  cap : Nat

/-- A write: create (with the id), replace (PUT), patch. -/
inductive Write where
  | create (n : RName) (i : Id) (b : Body)
  | replace (n : RName) (i : Id) (b : Body)
  | patch (n : RName) (i : Id) (b : Body)

/-- A request: get with the edges to expand, list, aggregate (count by a field), a write and a batch each with an
optional Idempotency-Key, the OpenAPI document of a resource. -/
inductive Req where
  | get (n : RName) (i : Id) (expand : List Field)
  | list (n : RName) (q : Query)
  | aggregate (n : RName) (g : Field)
  | write (k : Option Key) (w : Write)
  | batch (k : Option Key) (ws : List Write)
  | openapi (n : RName)

/-- A refusal: 404, 409 on an id, 400 on a field, 409 on a Unique field, 403, 400 on the query. -/
inductive Err where
  | notFound
  | taken
  | invalid (f : Field)
  | conflict (f : Field)
  | forbidden
  | badQuery
deriving DecidableEq

/-- An output: a record, a document with its embedded targets, a page with its next cursor (the digest of the filter
values and the last id), counts, the records of a batch, the fields of OpenAPI (each marked Secret or not), a
refusal. -/
inductive Out where
  | one (x : Rec)
  | doc (x : Rec) (embedded : List (Option Rec))
  | page (rows : List Row) (next : Option (Nat × Id))
  | counts (c : List (Option Val × Nat))
  | many (xs : List Rec)
  | fields (fs : List (Field × Bool))
  | refused (e : Err)

/-- The state: the rows, and the answer kept for each Idempotency-Key. -/
structure St where
  rows : Rows
  kept : Key → Option Out

/-- The four cuts the Go makes, as switches, so the controls can turn one off: the scope check (a scope that names a
Secret is a 403), the kept answer is the cut one, an embedded target is cut with its own resource, the byte cap of a
page weighs the cut record. -/
structure Engine where
  scopeCheck : Bool
  keepCut : Bool
  embedOwn : Bool
  weighCut : Bool

/-- z0's engine: every cut on. -/
def z0 : Engine := ⟨true, true, true, true⟩

/-- The cursor's digest of the filter values (any function: the cursor binds it). -/
def digest (c : List (Field × Val)) : Nat := c.foldl (fun h p => h * 31 + p.1 * 7 + p.2) 17

/-- A record matches an equality filter. -/
def fits (c : List (Field × Val)) (x : Rec) : Bool := c.all fun p => x p.1 == some p.2

/-- The scope may be used: with the check on, it names no Secret. -/
def scopeOk (E : Engine) (r : Res) : Bool := !E.scopeCheck || r.scope.all fun p => !r.secret p.1

/-- The record of id `i` in the scope. -/
def lookup (r : Res) (l : List Row) (i : Id) : Option Rec :=
  (l.find? fun p => p.1 == i && fits r.scope p.2).map (·.2)

/-- The target of an edge: one read of the target resource with its own scope, cut with its own resource (with
`embedOwn` off, with the source's). A refused scope leaves the target out. -/
def target (E : Engine) (sch : Schema) (s : St) (src : Res) (m : RName) (v : Val) : Option Rec :=
  if scopeOk E (sch m) then (lookup (sch m) (s.rows m) v).map (hide (if E.embedOwn then sch m else src)) else none

/-- Get, with the edges to expand. -/
def get (E : Engine) (sch : Schema) (s : St) (n : RName) (i : Id) (es : List Field) : Out :=
  if !scopeOk E (sch n) then .refused .forbidden
  else if !(es.all fun e => ((sch n).edge e).isSome) then .refused .badQuery
  else match lookup (sch n) (s.rows n) i with
    | none => .refused .notFound
    | some x => .doc (hide (sch n) x) (es.map fun e => match (sch n).edge e with
        | some m => (x e).bind (target E sch s (sch n) m)
        | none => none)

/-- The order of a list: by the sort field (a missing value as 0), else as stored. -/
def sortRows (g : Option Field) (l : List Row) : List Row :=
  match g with
  | none => l
  | some f => l.mergeSort fun a b => decide ((a.2 f).getD 0 ≤ (b.2 f).getD 0)

/-- The rows after the cursor's id. -/
def afterRows (a : Option Id) (l : List Row) : List Row :=
  match a with
  | none => l
  | some i => (l.dropWhile fun p => p.1 != i).drop 1

/-- The rows of a list, raw: filtered by the query and the scope, sorted, after the cursor. -/
def pipe (r : Res) (q : Query) (l : List Row) : List Row :=
  afterRows q.after (sortRows q.sort (l.filter fun p => fits (q.filter ++ r.scope) p.2))

/-- The size of a record: the sum of its declared members, a value standing for its byte length (`RecordSize`). -/
def size (r : Res) (x : Rec) : Nat := (r.fields.map fun f => (x f).getD 0).sum

/-- The byte cut of a page: rows while their sizes fit in the cap; the first row that does not fit ends the page. -/
def capRows (w : Row → Nat) (cap : Nat) : List Row → List Row
  | [] => []
  | p :: l => if w p ≤ cap then p :: capRows w (cap - w p) l else []

/-- The weight of a row for the byte cut: its cut record's size (with `weighCut` off, the raw record's). -/
def weight (E : Engine) (r : Res) (p : Row) : Nat := if E.weighCut then size r (hide r p.2) else size r p.2

/-- List: the page of at most `limit` rows within the byte cap, each cut, and the next cursor when more rows follow. -/
def list (E : Engine) (sch : Schema) (s : St) (n : RName) (q : Query) : Out :=
  if !scopeOk E (sch n) then .refused .forbidden
  else if !((q.filter.all fun p => (sch n).filter p.1) && q.sort.all (sch n).sort) then .refused .badQuery
  else
    let rows := pipe (sch n) q (s.rows n)
    let pg := capRows (weight E (sch n)) q.cap (rows.take q.limit)
    .page (pg.map (hideRow (sch n)))
      (if pg.length < rows.length then pg.getLast?.map fun p => (digest (q.filter ++ (sch n).scope), p.1) else none)

/-- Aggregate: the count of the rows in scope for each value of a Filter field. -/
def aggregate (E : Engine) (sch : Schema) (s : St) (n : RName) (g : Field) : Out :=
  if !scopeOk E (sch n) then .refused .forbidden
  else if !(sch n).filter g then .refused .badQuery
  else
    let vs := ((s.rows n).filter fun p => fits (sch n).scope p.2).map fun p => p.2 g
    .counts (vs.eraseDups.map fun v => (v, vs.count v))

/-- The record a write stores: the body's members; a member the body leaves out is the old one for a patch, the old
one for a Secret of a replace (`keepSecrets`), absent otherwise. -/
def build (r : Res) (old : Option Rec) (patch : Bool) (b : Body) : Rec := fun f =>
  match b f with
  | some v => v
  | none => match old with
    | none => none
    | some o => if patch || r.secret f then o f else none

/-- The first required field the record lacks. -/
def missing (r : Res) (x : Rec) : Option Field := r.fields.find? fun f => r.required f && (x f).isNone

/-- The first Unique field whose value another row holds. -/
def takenBy (r : Res) (l : List Row) (i : Id) (x : Rec) : Option Field :=
  r.fields.find? fun f => r.unique f && (x f).isSome && l.any fun p => p.1 != i && p.2 f == x f

/-- The checks of a write, in order: required, Unique, the rule. -/
def check (r : Res) (l : List Row) (i : Id) (old : Option Rec) (x : Rec) : Option Err :=
  match missing r x with
  | some f => some (.invalid f)
  | none => match takenBy r l i x with
    | some f => some (.conflict f)
    | none => if r.allow old x then none else some .forbidden

/-- `g` with the rows of `n` set to `l`. -/
def setAt (g : Rows) (n : RName) (l : List Row) : Rows := fun m => if m = n then l else g m

/-- A replace (`patch` false) or a patch of the row `i`. -/
def upd (sch : Schema) (g : Rows) (n : RName) (i : Id) (patch : Bool) (b : Body) :
    Except Err (RName × Rec × Rows) :=
  match (g n).find? fun p => p.1 == i with
  | none => .error .notFound
  | some p =>
    let x := build (sch n) (some p.2) patch b
    match check (sch n) (g n) i (some p.2) x with
    | some e => .error e
    | none => .ok (n, x, setAt g n ((g n).map fun q => if q.1 == i then (i, x) else q))

/-- One write on the rows: the resource, the stored (raw) record and the new rows, or a refusal. -/
def write1 (sch : Schema) (g : Rows) : Write → Except Err (RName × Rec × Rows)
  | .create n i b =>
    if (g n).any (fun p => p.1 == i) then .error .taken
    else
      let x := build (sch n) none false b
      match check (sch n) (g n) i none x with
      | some e => .error e
      | none => .ok (n, x, setAt g n (g n ++ [(i, x)]))
  | .replace n i b => upd sch g n i false b
  | .patch n i b => upd sch g n i true b

/-- A batch: every write in order, all or nothing. -/
def writeAll (sch : Schema) : Rows → List Write → Except Err (List (RName × Rec) × Rows)
  | g, [] => .ok ([], g)
  | g, w :: ws => match write1 sch g w with
    | .error e => .error e
    | .ok (n, x, g') => match writeAll sch g' ws with
      | .error e => .error e
      | .ok (xs, g'') => .ok ((n, x) :: xs, g'')

/-- The end of a write or a batch: the answer is the cut one; with a key the answer is kept (the cut one, or with
`keepCut` off the raw one). `r` is the refusal or the cut answer, the raw answer and the new rows. -/
def finish (E : Engine) (s : St) (k : Option Key) (r : Except Err (Out × Out × Rows)) : Out × St :=
  match r with
  | .error e => (.refused e, { s with kept := match k with
      | some k₀ => fun j => if j = k₀ then some (.refused e) else s.kept j
      | none => s.kept })
  | .ok (cut, raw, g) => (cut, { rows := g, kept := match k with
      | some k₀ => fun j => if j = k₀ then some (if E.keepCut then cut else raw) else s.kept j
      | none => s.kept })

/-- A request with a key already kept is a replay: the kept answer, nothing runs. -/
def replay (E : Engine) (s : St) (k : Option Key) (r : Except Err (Out × Out × Rows)) : Out × St :=
  match k.bind s.kept with
  | some o => (o, s)
  | none => finish E s k r

/-- One request: its output and the new state. -/
def step (E : Engine) (sch : Schema) (s : St) : Req → Out × St
  | .get n i es => (get E sch s n i es, s)
  | .list n q => (list E sch s n q, s)
  | .aggregate n g => (aggregate E sch s n g, s)
  | .openapi n => (.fields ((sch n).fields.map fun f => (f, (sch n).secret f)), s)
  | .write k w => replay E s k (match write1 sch s.rows w with
      | .error e => .error e
      | .ok (n, x, g) => .ok (.one (hide (sch n) x), .one x, g))
  | .batch k ws => replay E s k (match writeAll sch s.rows ws with
      | .error e => .error e
      | .ok (xs, g) => .ok (.many (xs.map fun p => hide (sch p.1) p.2), .many (xs.map (·.2)), g))

/-- The outputs of a sequence of requests from one state. -/
def run (E : Engine) (sch : Schema) : St → List Req → List Out
  | _, [] => []
  | s, q :: qs => (step E sch s q).1 :: run E sch (step E sch s q).2 qs

/-- The schema's declarations the Go checks when the schema is read, and the rule obligation of the app: a Secret is
not Filter (an aggregate groups only by a Filter field), not Sort, not Unique, not the field of an edge; a rule's
decision on a write does not read a Secret. -/
structure WF (sch : Schema) : Prop where
  filter : ∀ n f, (sch n).secret f = true → (sch n).filter f = false
  sort : ∀ n f, (sch n).secret f = true → (sch n).sort f = false
  unique : ∀ n f, (sch n).secret f = true → (sch n).unique f = false
  edge : ∀ n f, (sch n).secret f = true → (sch n).edge f = none
  blind : ∀ n o x, (sch n).allow o x = (sch n).allow (o.map (hide (sch n))) (hide (sch n) x)

/-- NOT NULL: every stored row holds every required member of its resource. -/
def Good (sch : Schema) (g : Rows) : Prop :=
  ∀ n, ∀ p ∈ g n, ∀ f ∈ (sch n).fields, (sch n).required f = true → (p.2 f).isSome = true

/-- Two row sets differ only in Secret members: equal once each row is cut with its own resource. -/
def AgreeRows (sch : Schema) (g₁ g₂ : Rows) : Prop := ∀ n, (g₁ n).map (hideRow (sch n)) = (g₂ n).map (hideRow (sch n))

/-- Two states differ only in the Secret members of their rows (the kept answers are outputs: equal). -/
def Agree (sch : Schema) (s₁ s₂ : St) : Prop := AgreeRows sch s₁.rows s₂.rows ∧ s₁.kept = s₂.kept

/-! ## Lemmas: what the cut does not change -/

theorem hide_pub {r : Res} {f : Field} (h : r.secret f = false) (x : Rec) : hide r x f = x f := by
  simp [hide, h]

theorem fits_hide {r : Res} {c : List (Field × Val)} (h : ∀ p ∈ c, r.secret p.1 = false) (x : Rec) :
    fits c (hide r x) = fits c x := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    simp only [fits, List.all_cons] at ih ⊢
    rw [hide_pub (h p (by simp)), ih (fun q hq => h q (by simp [hq]))]

section inv
variable {α : Type} {H : α → α} {p : α → Bool}

theorem filter_inv (hp : ∀ a, p (H a) = p a) (l : List α) : (l.filter p).map H = (l.map H).filter p := by
  have : p ∘ H = p := funext hp
  rw [List.filter_map, this]

theorem find_inv (hp : ∀ a, p (H a) = p a) (l : List α) : (l.find? p).map H = (l.map H).find? p := by
  have : p ∘ H = p := funext hp
  rw [List.find?_map, this]

theorem any_inv (hp : ∀ a, p (H a) = p a) (l : List α) : (l.map H).any p = l.any p := by
  have : p ∘ H = p := funext hp
  rw [List.any_map, this]

theorem dropWhile_inv (hp : ∀ a, p (H a) = p a) (l : List α) :
    (l.dropWhile p).map H = (l.map H).dropWhile p := by
  have : p ∘ H = p := funext hp
  rw [List.dropWhile_map, this]

end inv

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons]
    rw [h a (by simp), find?_congr (fun b hb => h b (by simp [hb]))]

/-- The raw rows of a list, cut, are the rows of the list of the cut rows: the query reads no Secret. -/
theorem pipe_map {r : Res} {q : Query} (hf : ∀ p ∈ q.filter ++ r.scope, r.secret p.1 = false)
    (hs : ∀ g, q.sort = some g → r.secret g = false) (l : List Row) :
    (pipe r q l).map (hideRow r) = pipe r q (l.map (hideRow r)) := by
  unfold pipe
  have h1 := filter_inv (H := hideRow r) (p := fun p : Row => fits (q.filter ++ r.scope) p.2)
    (fun a => fits_hide hf a.2) l
  have h2 : ∀ m : List Row, (sortRows q.sort m).map (hideRow r) = sortRows q.sort (m.map (hideRow r)) := by
    intro m
    cases hq : q.sort with
    | none => rfl
    | some f =>
      simp only [sortRows]
      apply List.map_mergeSort
      intro a _ b _
      simp [hideRow, hide_pub (hs f hq)]
  have h3 : ∀ m : List Row, (afterRows q.after m).map (hideRow r) = afterRows q.after (m.map (hideRow r)) := by
    intro m
    cases q.after with
    | none => rfl
    | some i =>
      simp only [afterRows]
      rw [List.map_drop, dropWhile_inv (H := hideRow r) (fun a => rfl)]
  rw [h3, h2, h1]

theorem lookup_agree {r : Res} (hs : ∀ p ∈ r.scope, r.secret p.1 = false) {l₁ l₂ : List Row}
    (h : l₁.map (hideRow r) = l₂.map (hideRow r)) (i : Id) :
    (lookup r l₁ i).map (hide r) = (lookup r l₂ i).map (hide r) := by
  have key : ∀ l : List Row, (lookup r l i).map (hide r) =
      ((l.map (hideRow r)).find? fun p => p.1 == i && fits r.scope p.2).map (·.2) := by
    intro l
    rw [← find_inv (fun a => by simp [hideRow, fits_hide hs]) l]
    simp [lookup, Option.map_map]
    rfl
  rw [key, key, h]

theorem scope_pub {r : Res} (h : scopeOk z0 r = true) : ∀ p ∈ r.scope, r.secret p.1 = false := by
  intro p hp
  simp [scopeOk, z0, List.all_eq_true] at h
  simpa using h p.1 p.2 hp

/-! ## Writes keep the agreement -/

/-- What two runs of one write from agreeing rows give: the same refusal, or the same resource, records equal once
cut, and new rows that agree and hold every required member. -/
def RelW (sch : Schema) : Except Err (RName × Rec × Rows) → Except Err (RName × Rec × Rows) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (n₁, x₁, g₁), .ok (n₂, x₂, g₂) =>
    n₁ = n₂ ∧ hide (sch n₁) x₁ = hide (sch n₁) x₂ ∧ AgreeRows sch g₁ g₂ ∧ Good sch g₁ ∧ Good sch g₂
  | _, _ => False

theorem agree_setAt {sch : Schema} {g₁ g₂ : Rows} (h : AgreeRows sch g₁ g₂) {n : RName} {l₁ l₂ : List Row}
    (hl : l₁.map (hideRow (sch n)) = l₂.map (hideRow (sch n))) : AgreeRows sch (setAt g₁ n l₁) (setAt g₂ n l₂) := by
  intro m
  by_cases hm : m = n
  · subst hm; simp [setAt, hl]
  · simp [setAt, hm, h m]

theorem good_setAt {sch : Schema} {g : Rows} (h : Good sch g) {n : RName} {l : List Row}
    (hl : ∀ p ∈ l, ∀ f ∈ (sch n).fields, (sch n).required f = true → (p.2 f).isSome = true) :
    Good sch (setAt g n l) := by
  intro m p hp
  by_cases hm : m = n
  · subst hm; simp [setAt] at hp; exact hl p hp
  · simp [setAt, hm] at hp; exact h m p hp

theorem check_none {r : Res} {l : List Row} {i : Id} {o : Option Rec} {x : Rec} (h : check r l i o x = none) :
    ∀ f ∈ r.fields, r.required f = true → (x f).isSome = true := by
  intro f hf hr
  unfold check at h
  cases hm : missing r x with
  | some _ => simp [hm] at h
  | none =>
    simp only [missing, List.find?_eq_none] at hm
    have := hm f hf
    simp [hr] at this
    simpa [Option.isSome_iff_ne_none] using this

/-- The checks of a write agree on agreeing rows, when the records agree on every field the checks read. -/
theorem check_agree {sch : Schema} (hw : WF sch) {n : RName} {l₁ l₂ : List Row}
    (hl : l₁.map (hideRow (sch n)) = l₂.map (hideRow (sch n))) {i : Id} {o₁ o₂ : Option Rec} {x₁ x₂ : Rec}
    (ho : o₁.map (hide (sch n)) = o₂.map (hide (sch n))) (hx : hide (sch n) x₁ = hide (sch n) x₂)
    (hreq : ∀ f ∈ (sch n).fields, (sch n).required f = true → ((x₁ f).isNone ↔ (x₂ f).isNone)) :
    check (sch n) l₁ i o₁ x₁ = check (sch n) l₂ i o₂ x₂ := by
  have pub : ∀ f, (sch n).secret f = false → x₁ f = x₂ f := fun f hf => by
    have := congrFun hx f; rwa [hide_pub hf, hide_pub hf] at this
  have hm : missing (sch n) x₁ = missing (sch n) x₂ := by
    unfold missing
    apply find?_congr
    intro f hf
    cases hr : (sch n).required f
    · rfl
    · simp only [Bool.true_and]
      exact Bool.eq_iff_iff.mpr (hreq f hf hr)
  have ht : takenBy (sch n) l₁ i x₁ = takenBy (sch n) l₂ i x₂ := by
    unfold takenBy
    congr 1
    funext f
    cases hu : (sch n).unique f
    · rfl
    · have hs : (sch n).secret f = false := by
        cases h : (sch n).secret f
        · rfl
        · rw [hw.unique n f h] at hu; cases hu
      rw [pub f hs]
      congr 1
      rw [← any_inv (H := hideRow (sch n)) (fun a => by simp [hideRow, hide_pub hs]) l₁, hl,
        any_inv (H := hideRow (sch n)) (fun a => by simp [hideRow, hide_pub hs]) l₂]
  have ha : (sch n).allow o₁ x₁ = (sch n).allow o₂ x₂ := by
    rw [hw.blind n o₁ x₁, hw.blind n o₂ x₂, ho, hx]
  unfold check
  rw [hm, ht, ha]

theorem upd_rel {sch : Schema} (hw : WF sch) {g₁ g₂ : Rows} (gd₁ : Good sch g₁) (gd₂ : Good sch g₂)
    (ha : AgreeRows sch g₁ g₂) (n : RName) (i : Id) (pa : Bool) (b : Body) :
    RelW sch (upd sch g₁ n i pa b) (upd sch g₂ n i pa b) := by
  have hf := find_inv (H := hideRow (sch n)) (p := fun p : Row => p.1 == i) (fun a => rfl) (g₁ n)
  rw [ha n, ← find_inv (H := hideRow (sch n)) (p := fun p : Row => p.1 == i) (fun a => rfl) (g₂ n)] at hf
  unfold upd
  cases h1 : (g₁ n).find? (fun p => p.1 == i) with
  | none =>
    cases h2 : (g₂ n).find? (fun p => p.1 == i) with
    | none => simp [RelW]
    | some _ => simp [h1, h2] at hf
  | some p₁ =>
    cases h2 : (g₂ n).find? (fun p => p.1 == i) with
    | none => simp [h1, h2] at hf
    | some p₂ =>
      simp only [h1, h2, Option.map_some, Option.some.injEq, hideRow, Prod.mk.injEq] at hf
      have m₁ := List.mem_of_find?_eq_some h1
      have m₂ := List.mem_of_find?_eq_some h2
      simp only
      have pubo : ∀ f, (sch n).secret f = false → p₁.2 f = p₂.2 f := fun f hs => by
        have := congrFun hf.2 f; rwa [hide_pub hs, hide_pub hs] at this
      have hx : hide (sch n) (build (sch n) (some p₁.2) pa b) = hide (sch n) (build (sch n) (some p₂.2) pa b) := by
        funext f
        cases hs : (sch n).secret f
        · rw [hide_pub hs, hide_pub hs]
          simp only [build]
          cases b f with
          | some v => rfl
          | none => simp [pubo f hs]
        · simp [hide, hs]
      have hreq : ∀ f ∈ (sch n).fields, (sch n).required f = true →
          ((build (sch n) (some p₁.2) pa b f).isNone ↔ (build (sch n) (some p₂.2) pa b f).isNone) := by
        intro f hf' hr
        cases hs : (sch n).secret f
        · have := congrFun hx f; rw [hide_pub hs, hide_pub hs] at this; rw [this]
        · simp only [build]
          cases b f with
          | some v => exact Iff.rfl
          | none =>
            simp only [hs, Bool.or_true, ↓reduceIte]
            have e₁ := gd₁ n p₁ m₁ f hf' hr
            have e₂ := gd₂ n p₂ m₂ f hf' hr
            rw [Option.isSome_iff_ne_none] at e₁ e₂
            exact ⟨fun h => absurd (Option.isNone_iff_eq_none.mp h) e₁, fun h => absurd (Option.isNone_iff_eq_none.mp h) e₂⟩
      have hc := check_agree hw (ha n) (i := i) (o₁ := some p₁.2) (o₂ := some p₂.2)
        (by simp [hf.2]) hx hreq
      rw [← hc]
      cases hk : check (sch n) (g₁ n) i (some p₁.2) (build (sch n) (some p₁.2) pa b) with
      | some e => simp [RelW]
      | none =>
        have hk₂ := hc ▸ hk
        refine ⟨rfl, hx, ?_, ?_, ?_⟩
        · apply agree_setAt ha
          rw [List.map_map, List.map_map]
          have e : ∀ (g : Rows) (x : Rec), (hideRow (sch n) ∘ fun q : Row => if q.1 == i then (i, x) else q) =
              ((fun q : Row => if q.1 == i then (i, hide (sch n) x) else q) ∘ hideRow (sch n)) := by
            intro g x; funext q; by_cases hq : q.1 = i <;> simp [hideRow, hq]
          rw [e g₁, e g₂, ← List.map_map, ← List.map_map, ha n, hx]
        · apply good_setAt gd₁
          intro q hq f hf' hr
          simp only [List.mem_map] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          by_cases e : q'.1 = i
          · simp [e]; exact check_none hk f hf' hr
          · simp [e]; exact gd₁ n q' hq' f hf' hr
        · apply good_setAt gd₂
          intro q hq f hf' hr
          simp only [List.mem_map] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          by_cases e : q'.1 = i
          · simp [e]; exact check_none hk₂ f hf' hr
          · simp [e]; exact gd₂ n q' hq' f hf' hr

theorem write1_rel {sch : Schema} (hw : WF sch) {g₁ g₂ : Rows} (gd₁ : Good sch g₁) (gd₂ : Good sch g₂)
    (ha : AgreeRows sch g₁ g₂) (w : Write) : RelW sch (write1 sch g₁ w) (write1 sch g₂ w) := by
  cases w with
  | replace n i b => exact upd_rel hw gd₁ gd₂ ha n i false b
  | patch n i b => exact upd_rel hw gd₁ gd₂ ha n i true b
  | create n i b =>
    simp only [write1]
    have hany : (g₁ n).any (fun p => p.1 == i) = (g₂ n).any (fun p => p.1 == i) := by
      rw [← any_inv (H := hideRow (sch n)) (fun a => rfl) (g₁ n), ha n, any_inv (H := hideRow (sch n)) (fun a => rfl)]
    rw [hany]
    cases (g₂ n).any (fun p => p.1 == i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc := check_agree hw (ha n) (i := i) (o₁ := none) (o₂ := none) (x₁ := build (sch n) none false b)
        (x₂ := build (sch n) none false b) rfl rfl (fun _ _ _ => Iff.rfl)
      rw [hc]
      cases hk : check (sch n) (g₂ n) i none (build (sch n) none false b) with
      | some e => simp [RelW]
      | none =>
        have hk₁ := hc.symm ▸ hk
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩
        · exact agree_setAt ha (by simp [ha n])
        · apply good_setAt gd₁
          intro q hq f hf' hr
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact gd₁ n q hq f hf' hr
          · exact check_none hk₁ f hf' hr
        · apply good_setAt gd₂
          intro q hq f hf' hr
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact gd₂ n q hq f hf' hr
          · exact check_none hk f hf' hr
    · simp [RelW]

/-- What two runs of one batch from agreeing rows give: the same refusal, or the same records once cut and rows that
agree and hold every required member. -/
def RelB (sch : Schema) : Except Err (List (RName × Rec) × Rows) → Except Err (List (RName × Rec) × Rows) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (xs₁, g₁), .ok (xs₂, g₂) =>
    xs₁.map (fun p => (p.1, hide (sch p.1) p.2)) = xs₂.map (fun p => (p.1, hide (sch p.1) p.2)) ∧
      AgreeRows sch g₁ g₂ ∧ Good sch g₁ ∧ Good sch g₂
  | _, _ => False

theorem writeAll_rel {sch : Schema} (hw : WF sch) (ws : List Write) :
    ∀ {g₁ g₂ : Rows}, Good sch g₁ → Good sch g₂ → AgreeRows sch g₁ g₂ →
      RelB sch (writeAll sch g₁ ws) (writeAll sch g₂ ws) := by
  induction ws with
  | nil => intro g₁ g₂ gd₁ gd₂ ha; exact ⟨rfl, ha, gd₁, gd₂⟩
  | cons w ws ih =>
    intro g₁ g₂ gd₁ gd₂ ha
    have h := write1_rel hw gd₁ gd₂ ha w
    simp only [writeAll]
    generalize write1 sch g₁ w = a₁ at h ⊢
    generalize write1 sch g₂ w = a₂ at h ⊢
    rcases a₁ with e₁ | ⟨n₁, x₁, g₁'⟩ <;> rcases a₂ with e₂ | ⟨n₂, x₂, g₂'⟩ <;> simp only [RelW] at h
    · simp only [RelB, h]
    · obtain ⟨rfl, hx, ha', gd₁', gd₂'⟩ := h
      have h' := ih gd₁' gd₂' ha'
      simp only
      generalize writeAll sch g₁' ws = b₁ at h' ⊢
      generalize writeAll sch g₂' ws = b₂ at h' ⊢
      rcases b₁ with e₁ | ⟨xs₁, k₁⟩ <;> rcases b₂ with e₂ | ⟨xs₂, k₂⟩ <;> simp only [RelB] at h'
      · simp only [RelB, h']
      · obtain ⟨hxs, h''⟩ := h'
        exact ⟨by simp [hx, hxs], h''⟩

/-! ## Reads give equal outputs -/

theorem get_agree {sch : Schema} (hw : WF sch) {s₁ s₂ : St} (ha : AgreeRows sch s₁.rows s₂.rows) (n : RName) (i : Id)
    (es : List Field) : get z0 sch s₁ n i es = get z0 sch s₂ n i es := by
  unfold get
  cases hs : scopeOk z0 (sch n)
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · have hl := lookup_agree (scope_pub hs) (ha n) i
      have ht : ∀ m v, target z0 sch s₁ (sch n) m v = target z0 sch s₂ (sch n) m v := by
        intro m v
        unfold target
        cases hm : scopeOk z0 (sch m)
        · rfl
        · simp only [↓reduceIte, z0]
          exact lookup_agree (scope_pub hm) (ha m) v
      cases h1 : lookup (sch n) (s₁.rows n) i with
      | none =>
        cases h2 : lookup (sch n) (s₂.rows n) i with
        | none => rfl
        | some _ => simp [h1, h2] at hl
      | some x₁ =>
        cases h2 : lookup (sch n) (s₂.rows n) i with
        | none => simp [h1, h2] at hl
        | some x₂ =>
          simp only [h1, h2, Option.map_some, Option.some.injEq] at hl
          simp only [hl, Out.doc.injEq, true_and]
          apply List.map_congr_left
          intro e _
          cases he : (sch n).edge e with
          | none => rfl
          | some m =>
            have hse : (sch n).secret e = false := by
              cases h : (sch n).secret e
              · rfl
              · rw [hw.edge n e h] at he; cases he
            have := congrFun hl e
            rw [hide_pub hse, hide_pub hse] at this
            simp only [this]
            cases x₂ e with
            | none => rfl
            | some v => exact ht m v

theorem hide_hide (r : Res) (x : Rec) : hide r (hide r x) = hide r x := by
  funext f; by_cases h : r.secret f <;> simp [hide, h]

/-- The byte cut of the cut rows is the cut of the byte cut, when the weight does not see a Secret. -/
theorem capRows_map {r : Res} {w : Row → Nat} (hw : ∀ p, w (hideRow r p) = w p) :
    ∀ (l : List Row) (c : Nat), (capRows w c l).map (hideRow r) = capRows w c (l.map (hideRow r))
  | [], _ => rfl
  | p :: l, c => by
    simp only [capRows, List.map_cons, hw]
    split
    · simp [capRows_map hw l]
    · rfl

theorem list_agree {sch : Schema} (hw : WF sch) {s₁ s₂ : St} (ha : AgreeRows sch s₁.rows s₂.rows) (n : RName)
    (q : Query) : list z0 sch s₁ n q = list z0 sch s₂ n q := by
  unfold list
  cases hs : scopeOk z0 (sch n)
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i hq
      simp at hq
      have hf : ∀ p ∈ q.filter ++ (sch n).scope, (sch n).secret p.1 = false := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · cases h : (sch n).secret p.1
          · rfl
          · have := hq.1 p.1 p.2 hp; rw [hw.filter n p.1 h] at this; cases this
        · exact scope_pub hs p hp
      have hso : ∀ g, q.sort = some g → (sch n).secret g = false := by
        intro g hg
        cases h : (sch n).secret g
        · rfl
        · have := hq.2; rw [hg] at this; simp [hw.sort n g h] at this
      have e : (pipe (sch n) q (s₁.rows n)).map (hideRow (sch n)) = (pipe (sch n) q (s₂.rows n)).map (hideRow (sch n)) := by
        rw [pipe_map hf hso, pipe_map hf hso, ha n]
      have hlen : (pipe (sch n) q (s₁.rows n)).length = (pipe (sch n) q (s₂.rows n)).length := by
        rw [← List.length_map (f := hideRow (sch n)), e, List.length_map]
      have hlast : ∀ l : List Row, l.getLast?.map (fun p => (digest (q.filter ++ (sch n).scope), p.1)) =
          (l.map (hideRow (sch n))).getLast?.map (fun p => (digest (q.filter ++ (sch n).scope), p.1)) := by
        intro l; rw [List.getLast?_map, Option.map_map]; rfl
      have hw' : ∀ p, weight z0 (sch n) (hideRow (sch n) p) = weight z0 (sch n) p := by
        intro p; simp [weight, z0, hideRow, hide_hide]
      have ep : (capRows (weight z0 (sch n)) q.cap ((pipe (sch n) q (s₁.rows n)).take q.limit)).map (hideRow (sch n)) =
          (capRows (weight z0 (sch n)) q.cap ((pipe (sch n) q (s₂.rows n)).take q.limit)).map (hideRow (sch n)) := by
        rw [capRows_map hw', capRows_map hw', List.map_take, List.map_take, e]
      have hpl := congrArg List.length ep
      simp only [List.length_map] at hpl
      rw [hlast (capRows _ _ _), hlast (capRows _ _ _), ep, hpl, hlen]

theorem aggregate_agree {sch : Schema} (hw : WF sch) {s₁ s₂ : St} (ha : AgreeRows sch s₁.rows s₂.rows) (n : RName)
    (g : Field) : aggregate z0 sch s₁ n g = aggregate z0 sch s₂ n g := by
  unfold aggregate
  cases hs : scopeOk z0 (sch n)
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hg : (sch n).filter g
    · rfl
    · have hsg : (sch n).secret g = false := by
        cases h : (sch n).secret g
        · rfl
        · rw [hw.filter n g h] at hg; cases hg
      have e : ∀ l : List Row, (l.filter fun p => fits (sch n).scope p.2).map (fun p => p.2 g) =
          ((l.map (hideRow (sch n))).filter fun p => fits (sch n).scope p.2).map (fun p => p.2 g) := by
        intro l
        rw [← filter_inv (fun a => fits_hide (scope_pub hs) a.2), List.map_map]
        congr 1; funext p; simp [hideRow, hide_pub hsg]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [e, e (s₂.rows n), ha n]

/-! ## The main law -/

theorem step_agree {sch : Schema} (hw : WF sch) {s₁ s₂ : St} (gd₁ : Good sch s₁.rows) (gd₂ : Good sch s₂.rows)
    (ha : Agree sch s₁ s₂) (q : Req) :
    (step z0 sch s₁ q).1 = (step z0 sch s₂ q).1 ∧ Agree sch (step z0 sch s₁ q).2 (step z0 sch s₂ q).2 ∧
      Good sch (step z0 sch s₁ q).2.rows ∧ Good sch (step z0 sch s₂ q).2.rows := by
  obtain ⟨har, hk⟩ := ha
  -- a replay or the end of a write: equal answers and kept answers, when the results relate
  have fin : ∀ (k : Option Key) (r₁ r₂ : Except Err (Out × Out × Rows)),
      (match r₁, r₂ with
        | .error e₁, .error e₂ => e₁ = e₂
        | .ok (c₁, _, g₁), .ok (c₂, _, g₂) => c₁ = c₂ ∧ AgreeRows sch g₁ g₂ ∧ Good sch g₁ ∧ Good sch g₂
        | _, _ => False) →
      (replay z0 s₁ k r₁).1 = (replay z0 s₂ k r₂).1 ∧ Agree sch (replay z0 s₁ k r₁).2 (replay z0 s₂ k r₂).2 ∧
        Good sch (replay z0 s₁ k r₁).2.rows ∧ Good sch (replay z0 s₂ k r₂).2.rows := by
    intro k r₁ r₂ hr
    unfold replay
    rw [hk]
    cases k.bind s₂.kept with
    | some o => exact ⟨rfl, ⟨har, hk⟩, gd₁, gd₂⟩
    | none =>
      simp only
      unfold finish
      cases r₁ with
      | error e₁ =>
        cases r₂ with
        | error e₂ => simp only at hr; subst hr; exact ⟨rfl, ⟨har, by rw [hk]⟩, gd₁, gd₂⟩
        | ok _ => simp at hr
      | ok t₁ =>
        cases r₂ with
        | error _ => simp at hr
        | ok t₂ =>
          obtain ⟨c₁, w₁, g₁⟩ := t₁
          obtain ⟨c₂, w₂, g₂⟩ := t₂
          obtain ⟨rfl, ha', gd₁', gd₂'⟩ := hr
          exact ⟨rfl, ⟨ha', by simp [z0, hk]⟩, gd₁', gd₂'⟩
  cases q with
  | get n i es => exact ⟨get_agree hw har n i es, ⟨har, hk⟩, gd₁, gd₂⟩
  | list n q => exact ⟨list_agree hw har n q, ⟨har, hk⟩, gd₁, gd₂⟩
  | aggregate n g => exact ⟨aggregate_agree hw har n g, ⟨har, hk⟩, gd₁, gd₂⟩
  | openapi n => exact ⟨rfl, ⟨har, hk⟩, gd₁, gd₂⟩
  | write k w =>
    apply fin
    have h := write1_rel hw gd₁ gd₂ har w
    generalize write1 sch s₁.rows w = a₁ at h ⊢
    generalize write1 sch s₂.rows w = a₂ at h ⊢
    rcases a₁ with e₁ | ⟨n₁, x₁, g₁⟩ <;> rcases a₂ with e₂ | ⟨n₂, x₂, g₂⟩ <;> simp only [RelW] at h
    · exact h
    · obtain ⟨rfl, hx, h'⟩ := h
      exact ⟨by rw [hx], h'⟩
  | batch k ws =>
    apply fin
    have h := writeAll_rel hw ws gd₁ gd₂ har
    generalize writeAll sch s₁.rows ws = a₁ at h ⊢
    generalize writeAll sch s₂.rows ws = a₂ at h ⊢
    rcases a₁ with e₁ | ⟨xs₁, g₁⟩ <;> rcases a₂ with e₂ | ⟨xs₂, g₂⟩ <;> simp only [RelB] at h
    · exact h
    · obtain ⟨hxs, h'⟩ := h
      refine ⟨?_, h'⟩
      have := congrArg (List.map (fun p : RName × Rec => p.2)) hxs
      simp only [List.map_map] at this
      simp only [Out.many.injEq]
      exact this

/-- **The main law.** Two stores whose rows differ only in their Secret members (equal once each row is cut with its
own resource), with the same kept answers and every required member stored, give EQUAL outputs for every sequence of
requests: get with expand, list with filter, sort, scope, cursor, limit and byte cap, aggregate, create, replace, patch, batch,
the replay of a kept answer, the OpenAPI document, and every refusal. The schema declares no Secret that a query, an
order, a uniqueness check or an edge reads, and no write rule decides on a Secret (`WF`). -/
theorem outputs_independent_of_secrets {sch : Schema} (hw : WF sch) :
    ∀ (qs : List Req) {s₁ s₂ : St}, Good sch s₁.rows → Good sch s₂.rows → Agree sch s₁ s₂ →
      run z0 sch s₁ qs = run z0 sch s₂ qs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _; rfl
  | cons q qs ih =>
    intro s₁ s₂ gd₁ gd₂ ha
    obtain ⟨ho, ha', gd₁', gd₂'⟩ := step_agree hw gd₁ gd₂ ha q
    simp only [run, ho, ih gd₁' gd₂' ha']

/-! ## Witnesses: the hypotheses hold of real stores, and outputs carry public members -/

/-- A record with `name` (field 0) and `pin` (field 1). -/
def rec2 (a b : Val) : Rec := fun f => if f = 0 then some a else if f = 1 then some b else none

/-- A locker: a public `name` (Filter, Sort), a required Secret `pin`. -/
def locker : Res where
  fields := [0, 1]
  secret := fun f => f == 1
  required := fun f => f == 1
  filter := fun f => f == 0
  sort := fun f => f == 0
  unique := fun _ => false
  edge := fun _ => none
  scope := []
  allow := fun _ _ => true

/-- A visit: one field, 2, the edge to its locker (resource 0); no Secret. -/
def visit : Res where
  fields := [2]
  secret := fun _ => false
  required := fun _ => false
  filter := fun _ => false
  sort := fun _ => false
  unique := fun _ => false
  edge := fun f => if f = 2 then some 0 else none
  scope := []
  allow := fun _ _ => true

/-- Resource 0 is the locker, every other the visit. -/
def sch0 : Schema := fun n => if n = 0 then locker else visit

/-- A store: the locker 1 named 5 with the pin `pin`, the visit 9 of locker 1, nothing kept. -/
def st (pin : Val) : St where
  rows := fun n => if n = 0 then [(1, rec2 5 pin)] else [(9, fun f => if f = 2 then some 1 else none)]
  kept := fun _ => none

theorem wf_sch0 : WF sch0 where
  filter := by intro n f h; by_cases hn : n = 0 <;> simp_all [sch0, locker, visit]
  sort := by intro n f h; by_cases hn : n = 0 <;> simp_all [sch0, locker, visit]
  unique := by intro n f h; by_cases hn : n = 0 <;> simp_all [sch0, locker, visit]
  edge := by intro n f h; by_cases hn : n = 0 <;> simp_all [sch0, locker, visit]
  blind := by intro n o x; by_cases hn : n = 0 <;> simp_all [sch0, locker, visit]

theorem good_st (pin : Val) : Good sch0 (st pin).rows := by
  intro n p hp f hf hr
  by_cases hn : n = 0
  · subst hn; simp [st] at hp; subst hp; simp [sch0, locker] at hf hr; subst hr; simp [rec2]
  · simp [sch0, hn, visit] at hr

theorem agree_st (a b : Val) : Agree sch0 (st a) (st b) := by
  refine ⟨?_, rfl⟩
  intro n
  by_cases hn : n = 0
  · subst hn
    simp only [st, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    funext f; by_cases h : f = 1 <;> simp [hide, sch0, locker, rec2, h]
  · simp [st, hn]

/-- Witness that the main law is not empty: two stores that differ (pin 7 and pin 8) satisfy every hypothesis, and a
get answers the public name 5. -/
theorem secret_stores_agree :
    st 7 ≠ st 8 ∧ WF sch0 ∧ Good sch0 (st 7).rows ∧ Good sch0 (st 8).rows ∧ Agree sch0 (st 7) (st 8) ∧
      (∃ x, run z0 sch0 (st 7) [.get 0 1 []] = [.doc x []] ∧ x 0 = some 5) := by
  refine ⟨?_, wf_sch0, good_st 7, good_st 8, agree_st 7 8, ?_⟩
  · intro h
    have := congrArg (fun s : St => ((s.rows 0).head?.map fun p => p.2 1)) h
    simp [st, rec2] at this
  · refine ⟨hide locker (rec2 5 7), ?_, by simp [hide, locker, rec2]⟩
    simp [run, step, get, scopeOk, z0, sch0, lookup, st, fits, locker]

/-- Witness that outputs carry public members: two stores that differ only in the public `name` (5 and 6) answer a
get differently. So the law is not true because outputs are blind. -/
theorem outputs_depend_on_public_members :
    run z0 sch0 (st 7) [.get 0 1 []] ≠
      run z0 sch0 { (st 7) with rows := fun n => if n = 0 then [(1, rec2 6 7)] else (st 7).rows n } [.get 0 1 []] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.doc x _] => x 0 | _ => none) h
  simp [run, step, get, scopeOk, z0, sch0, lookup, st, fits, locker, hide, rec2] at this

/-- Witness of every path in one run: a create (answer cut), a patch kept under key 0, its replay, a PUT that leaves
the pin out, a batch, a list, an expand of the visit's locker, an aggregate: the outputs are equal for pins 7 and 8. -/
example : run z0 sch0 (st 7)
    [.write none (.create 0 2 fun f => if f = 1 then some (some 3) else none),
     .write (some 0) (.patch 0 1 fun _ => none), .write (some 0) (.patch 0 1 fun _ => none),
     .write none (.replace 0 1 fun f => if f = 0 then some (some 4) else none),
     .batch none [.patch 0 1 fun _ => none], .list 0 ⟨[], some 0, none, 1, 100⟩, .get 1 9 [2], .aggregate 0 0, .openapi 0] =
    run z0 sch0 (st 8)
    [.write none (.create 0 2 fun f => if f = 1 then some (some 3) else none),
     .write (some 0) (.patch 0 1 fun _ => none), .write (some 0) (.patch 0 1 fun _ => none),
     .write none (.replace 0 1 fun f => if f = 0 then some (some 4) else none),
     .batch none [.patch 0 1 fun _ => none], .list 0 ⟨[], some 0, none, 1, 100⟩, .get 1 9 [2], .aggregate 0 0, .openapi 0] :=
  outputs_independent_of_secrets wf_sch0 _ (good_st 7) (good_st 8) (agree_st 7 8)

/-! ## Replace keeps an absent Secret -/

/-- The record a PUT builds holds, for a Secret the body leaves out, the stored value. -/
theorem build_keeps_secret (r : Res) (old : Rec) (b : Body) (f : Field) (hs : r.secret f = true)
    (hb : b f = none) : build r (some old) false b f = old f := by
  simp [build, hb, hs]

/-- The record a PUT builds lacks a member the body sends as null. -/
theorem build_null_removes (r : Res) (old : Rec) (b : Body) (f : Field) (hb : b f = some none) :
    build r (some old) false b f = none := by
  simp [build, hb]

/-- A PUT of row `i` whose checks pass stores `build` of the stored row in place of row `i`, and answers it cut. The
same record is what the write rule is asked with (`check` calls `allow (some old) x` on it), the `New` of the Hooks. -/
theorem replace_stores {sch : Schema} {s : St} {n : RName} {i : Id} {b : Body} {p : Row}
    (hfind : (s.rows n).find? (fun q => q.1 == i) = some p)
    (hok : check (sch n) (s.rows n) i (some p.2) (build (sch n) (some p.2) false b) = none) :
    (∀ q ∈ (step z0 sch s (.write none (.replace n i b))).2.rows n, q.1 = i → q.2 = build (sch n) (some p.2) false b) ∧
      (step z0 sch s (.write none (.replace n i b))).1 = .one (hide (sch n) (build (sch n) (some p.2) false b)) := by
  simp only [step, write1, upd, hfind, hok, replay, finish, Option.bind]
  refine ⟨?_, trivial⟩
  intro q hq hqi
  simp only [setAt, ↓reduceIte, List.mem_map] at hq
  obtain ⟨q', _, rfl⟩ := hq
  by_cases e : q'.1 = i
  · simp [e]
  · simp [e] at hqi

/-- **A PUT keeps an absent Secret.** A PUT that leaves the Secret `f` out and passes its checks stores the row with
the value `f` had (the rule and the Hooks see it), and answers without it. -/
theorem replace_keeps_secret {sch : Schema} {s : St} {n : RName} {i : Id} {b : Body} {p : Row} {f : Field}
    (hs : (sch n).secret f = true) (hb : b f = none)
    (hfind : (s.rows n).find? (fun q => q.1 == i) = some p)
    (hok : check (sch n) (s.rows n) i (some p.2) (build (sch n) (some p.2) false b) = none) :
    (∀ q ∈ (step z0 sch s (.write none (.replace n i b))).2.rows n, q.1 = i → q.2 f = p.2 f) ∧
      ∃ x, (step z0 sch s (.write none (.replace n i b))).1 = .one x ∧ x f = none := by
  obtain ⟨h1, h2⟩ := replace_stores hfind hok
  refine ⟨fun q hq hqi => by rw [h1 q hq hqi, build_keeps_secret _ _ _ _ hs hb], _, h2, by simp [hide, hs]⟩

/-- **A null removes a Secret.** A PUT that sends the Secret `f` as null and passes its checks stores the row
without it. -/
theorem replace_null_removes_secret {sch : Schema} {s : St} {n : RName} {i : Id} {b : Body} {p : Row} {f : Field}
    (hb : b f = some none) (hfind : (s.rows n).find? (fun q => q.1 == i) = some p)
    (hok : check (sch n) (s.rows n) i (some p.2) (build (sch n) (some p.2) false b) = none) :
    ∀ q ∈ (step z0 sch s (.write none (.replace n i b))).2.rows n, q.1 = i → q.2 f = none := by
  intro q hq hqi
  rw [(replace_stores hfind hok).1 q hq hqi, build_null_removes _ _ _ _ hb]

/-- A PUT that leaves a public member out removes it (a PUT replaces): only a Secret is kept. -/
theorem replace_drops_public (r : Res) (old : Rec) (b : Body) (f : Field) (hs : r.secret f = false)
    (hb : b f = none) : build r (some old) false b f = none := by
  simp [build, hb, hs]

/-- Witness on the engine: a PUT of the locker without its pin keeps pin 7 in the store and answers without it; a
PUT with the pin null is refused (400 on `pin`: it is required). -/
theorem replace_keeps_secret_run :
    (step z0 sch0 (st 7) (.write none (.replace 0 1 fun f => if f = 0 then some (some 4) else none))).2.rows 0 =
      [(1, fun f => if f = 0 then some 4 else if f = 1 then some 7 else none)] := by
  simp only [step, write1, upd, replay, finish, Option.bind]
  simp [st, sch0, check, missing, takenBy, locker, build, setAt, rec2]
  funext f; by_cases h0 : f = 0 <;> by_cases h1 : f = 1 <;> simp_all [rec2, build]

theorem replace_null_required_refused :
    (step z0 sch0 (st 7) (.write none (.replace 0 1 fun f => if f = 1 then some none else none))).1 =
      .refused (.invalid 1) := by
  simp [step, write1, upd, replay, finish, st, sch0, check, missing, locker, build]

/-! ## Controls: each weakening breaks the law on two stores that differ only in a Secret -/

/-- `locker` with its pin declared Filter (the Go refuses it when the schema is read). -/
def lockerQ : Res := { locker with filter := fun _ => true }
def schQ : Schema := fun n => if n = 0 then lockerQ else visit

theorem agree_stQ (a b : Val) : Agree schQ (st a) (st b) := by
  refine ⟨?_, rfl⟩
  intro n
  by_cases hn : n = 0
  · subst hn
    simp only [st, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    funext f; by_cases h : f = 1 <;> simp [hide, schQ, lockerQ, locker, rec2, h]
  · simp [st, hn]

/-- Control (refused at declaration): a list that filters on the Secret `pin = 7` returns the locker when its pin is
7 and an empty page when it is 8: the list tells whether a guess is equal. -/
theorem filter_on_secret_leaks :
    Agree schQ (st 7) (st 8) ∧
      run z0 schQ (st 7) [.list 0 ⟨[(1, 7)], none, none, 10, 100⟩] ≠ run z0 schQ (st 8) [.list 0 ⟨[(1, 7)], none, none, 10, 100⟩] := by
  refine ⟨agree_stQ 7 8, ?_⟩
  intro h
  have := congrArg (fun os : List Out => match os with | [.page rows _] => rows.length | _ => 0) h
  simp [run, step, list, scopeOk, z0, schQ, lockerQ, locker, pipe, sortRows, afterRows, capRows, weight, size, hide, fits, st, rec2] at this

/-- Two lockers, 1 and 2, whose pins are `a` and `b`. -/
def st2 (a b : Val) : St where
  rows := fun n => if n = 0 then [(1, rec2 5 a), (2, rec2 5 b)] else []
  kept := fun _ => none

/-- `locker` with its pin declared Sort, and not Filter (the Go refuses it when the schema is read). -/
def schSo : Schema := fun n => if n = 0 then { locker with sort := fun _ => true } else visit

/-- Control (refused at declaration): an order by the Secret `pin` puts locker 1 first when its pin is the smaller
(7 and 8) and second when it is the greater (8 and 7). The pin is Sort only: `WF.filter` holds, so `WF.sort` is needed
on its own. -/
theorem sort_on_secret_leaks :
    (∀ n f, (schSo n).secret f = true → (schSo n).filter f = false) ∧
    Good schSo (st2 7 8).rows ∧ Good schSo (st2 8 7).rows ∧ Agree schSo (st2 7 8) (st2 8 7) ∧
      run z0 schSo (st2 7 8) [.list 0 ⟨[], some 1, none, 10, 100⟩] ≠
        run z0 schSo (st2 8 7) [.list 0 ⟨[], some 1, none, 10, 100⟩] := by
  have g : ∀ a b, Good schSo (st2 a b).rows := by
    intro a b n p hp f hf hr; by_cases hn : n = 0
    · subst hn; simp [st2] at hp; simp [schSo, locker] at hf hr; subst hr; rcases hp with rfl | rfl <;> simp [rec2]
    · simp [st2, hn] at hp
  refine ⟨?_, g 7 8, g 8 7, ?_, ?_⟩
  · intro n f h; by_cases hn : n = 0 <;> simp_all [schSo, locker, visit]
  · refine ⟨?_, rfl⟩
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [st2, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq, true_and,
        and_true]
      constructor <;> (funext f; by_cases h : f = 1 <;> simp [hide, schSo, locker, rec2, h])
    · simp [st2, hn]
  · intro h
    have := congrArg (fun os : List Out => match os with | [.page rows _] => rows.map (fun p : Row => p.1) | _ => []) h
    simp [run, step, list, scopeOk, z0, schSo, locker, pipe, sortRows, afterRows, capRows, weight, size, hide, fits,
      st2, rec2, hideRow] at this

/-- A visit whose edge field 2 is Secret (the Go refuses it when the schema is read). -/
def visitE : Res := { visit with secret := fun f => f == 2 }
def schE : Schema := fun n => if n = 0 then locker else visitE

/-- The store with the visit 9 naming the locker `t` (only locker 1 exists). -/
def stE (t : Val) : St where
  rows := fun n => if n = 0 then [(1, rec2 5 7)] else [(9, fun f => if f = 2 then some t else none)]
  kept := fun _ => none

/-- Control (refused at declaration): with a Secret edge field, every other part of `WF` holds, the stores agree,
and the expand of the visit embeds the locker when the hidden id is 1 and nothing when it is 2: the expand tells the
id the Secret holds. -/
theorem edge_on_secret_leaks :
    (∀ n f, (schE n).secret f = true → (schE n).filter f = false) ∧
    (∀ n f, (schE n).secret f = true → (schE n).sort f = false) ∧
    (∀ n f, (schE n).secret f = true → (schE n).unique f = false) ∧
    (∀ n o x, (schE n).allow o x = (schE n).allow (o.map (hide (schE n))) (hide (schE n) x)) ∧
    Good schE (stE 1).rows ∧ Good schE (stE 2).rows ∧ Agree schE (stE 1) (stE 2) ∧
      run z0 schE (stE 1) [.get 1 9 [2]] ≠ run z0 schE (stE 2) [.get 1 9 [2]] := by
  have g : ∀ t, Good schE (stE t).rows := by
    intro t n p hp f hf hr; by_cases hn : n = 0
    · subst hn; simp [stE] at hp; subst hp; simp [schE, locker] at hf hr; subst hr; simp [rec2]
    · simp [schE, hn, visitE, visit] at hr
  refine ⟨?_, ?_, ?_, ?_, g 1, g 2, ?_, ?_⟩
  · intro n f h; by_cases hn : n = 0 <;> simp_all [schE, locker, visitE, visit]
  · intro n f h; by_cases hn : n = 0 <;> simp_all [schE, locker, visitE, visit]
  · intro n f h; by_cases hn : n = 0 <;> simp_all [schE, locker, visitE, visit]
  · intro n o x; by_cases hn : n = 0 <;> simp_all [schE, locker, visitE, visit]
  · refine ⟨?_, rfl⟩; intro n; by_cases hn : n = 0
    · subst hn; simp [stE]
    · simp only [stE, hn, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq,
        true_and, and_true]; funext f; by_cases h2 : f = 2 <;> simp [hide, schE, visitE, hn, h2]
  · intro h
    have := congrArg (fun os : List Out => match os with | [.doc _ [some _]] => true | _ => false) h
    simp [run, step, get, target, scopeOk, z0, schE, visitE, visit, locker, lookup, fits, stE] at this

/-- Control (to weigh after the cut): an engine whose byte cap weighs the RAW record puts the locker (name 5, pin 7:
size 12) in a page capped at 12 bytes, and leaves it out when its pin is 8 (size 13): the page tells the length of
the Secret. z0 weighs the cut record (size 5): the main law covers the cap. -/
theorem page_cut_by_raw_size_leaks :
    run { z0 with weighCut := false } sch0 (st 7) [.list 0 ⟨[], none, none, 10, 12⟩] ≠
      run { z0 with weighCut := false } sch0 (st 8) [.list 0 ⟨[], none, none, 10, 12⟩] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.page rows _] => rows.length | _ => 0) h
  simp [run, step, list, scopeOk, sch0, locker, pipe, sortRows, afterRows, capRows, weight, size, fits, st,
    rec2] at this

/-- Control (refused at declaration: a group-by reads only a Filter field): counts grouped by the Secret `pin` give
its value. -/
theorem aggregate_on_secret_leaks :
    run z0 schQ (st 7) [.aggregate 0 1] ≠ run z0 schQ (st 8) [.aggregate 0 1] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.counts c] => c.map (fun p : Option Val × Nat => p.1) | _ => []) h
  simp [run, step, aggregate, scopeOk, z0, schQ, lockerQ, locker, fits, st, rec2, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop] at this

/-- `locker` with its pin Unique (refused at declaration). -/
def schU : Schema := fun n => if n = 0 then { locker with unique := fun f => f == 1 } else visit

/-- Control (refused at declaration): creating a locker with pin 7 answers 409 on `pin` when the other locker's pin is
7, and succeeds when it is 8: the conflict says the value is taken. -/
theorem unique_on_secret_leaks :
    run z0 schU (st 7) [.write none (.create 0 2 fun f => if f = 1 then some (some 7) else none)] ≠
      run z0 schU (st 8) [.write none (.create 0 2 fun f => if f = 1 then some (some 7) else none)] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.refused _] => true | _ => false) h
  simp [run, step, write1, replay, finish, schU, locker, st, check, missing, takenBy, build, rec2] at this

/-- `locker` whose rule scope names the Secret: `pin = 7`. -/
def schS : Schema := fun n => if n = 0 then { locker with scope := [(1, 7)] } else visit

/-- Control (refused at the request, 403): without the scope check, a list scoped on `pin = 7` returns the locker for
pin 7 and nothing for pin 8, an oracle of the pin (and the cursor would bind a digest of the scope's values); z0's
engine answers 403 to both. -/
theorem scope_on_secret_leaks :
    WF schS ∧ Agree schS (st 7) (st 8) ∧
      run { z0 with scopeCheck := false } schS (st 7) [.list 0 ⟨[], none, none, 10, 100⟩] ≠
        run { z0 with scopeCheck := false } schS (st 8) [.list 0 ⟨[], none, none, 10, 100⟩] ∧
      run z0 schS (st 7) [.list 0 ⟨[], none, none, 10, 100⟩] = [.refused .forbidden] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> (intro n; by_cases hn : n = 0 <;> simp_all [schS, locker, visit])
  · refine ⟨?_, rfl⟩
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [st, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      funext f; by_cases h : f = 1 <;> simp [hide, schS, locker, rec2, h]
    · simp [st, hn]
  · intro h
    have := congrArg (fun os : List Out => match os with | [.page rows _] => rows.length | _ => 0) h
    simp [run, step, list, scopeOk, z0, schS, locker, pipe, sortRows, afterRows, capRows, weight, size, hide, fits, st, rec2] at this
  · simp [run, step, list, scopeOk, z0, schS, locker]

/-- Control (cut): an engine that keeps the RAW answer of a keyed patch answers the cut record the first time, and
gives the pin back at the replay (7 in one store, 8 in the other). -/
theorem kept_before_cut_leaks :
    run { z0 with keepCut := false } sch0 (st 7)
        [.write (some 0) (.patch 0 1 fun _ => none), .write (some 0) (.patch 0 1 fun _ => none)] ≠
      run { z0 with keepCut := false } sch0 (st 8)
        [.write (some 0) (.patch 0 1 fun _ => none), .write (some 0) (.patch 0 1 fun _ => none)] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [_, .one x] => x 1 | _ => none) h
  simp [run, step, write1, upd, replay, finish, sch0, locker, st, check, missing, takenBy, build, rec2,
    Option.bind] at this

/-- Control (cut): an engine that cuts an embedded locker with the SOURCE's Secret set (the visit has none) shows
the locker's pin in the expand of a visit. -/
theorem embed_with_source_cut_leaks :
    run { z0 with embedOwn := false } sch0 (st 7) [.get 1 9 [2]] ≠
      run { z0 with embedOwn := false } sch0 (st 8) [.get 1 9 [2]] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.doc _ [some y]] => y 1 | _ => none) h
  simp [run, step, get, target, scopeOk, sch0, visit, locker, lookup, fits, st, hide, rec2] at this

/-- `locker` whose write rule allows a patch only when the stored pin is 7 (the app's rule reads a Secret). -/
def schR : Schema := fun n => if n = 0 then { locker with allow := fun o _ => o.all fun x => x 1 == some 7 }
  else visit

/-- Control (the app's): a write rule that decides on the Secret answers the same patch 200 for pin 7 and 403 for
pin 8. `WF.blind` is the obligation this shows is needed. -/
theorem rule_decides_on_secret_leaks :
    run z0 schR (st 7) [.write none (.patch 0 1 fun _ => none)] ≠
      run z0 schR (st 8) [.write none (.patch 0 1 fun _ => none)] := by
  intro h
  have := congrArg (fun os : List Out => match os with | [.refused _] => true | _ => false) h
  simp [run, step, write1, upd, replay, finish, schR, locker, st, check, missing, takenBy, build, rec2,
    Option.bind] at this

/-- The store `st 7` whose locker lacks its required pin. -/
def stNoPin : St where
  rows := fun n => if n = 0 then [(1, fun f => if f = 0 then some 5 else none)]
    else [(9, fun f => if f = 2 then some 1 else none)]
  kept := fun _ => none

/-- Control (NOT NULL): one store holds the locker's required pin, the other lacks it (they agree once cut). A PUT
without the pin answers 200 in the first and 400 in the second. `Good` is the hypothesis this shows is needed. -/
theorem good_is_needed :
    Agree sch0 (st 7) stNoPin ∧
    run z0 sch0 (st 7) [.write none (.replace 0 1 fun f => if f = 0 then some (some 5) else none)] ≠
      run z0 sch0 stNoPin [.write none (.replace 0 1 fun f => if f = 0 then some (some 5) else none)] := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, rfl⟩
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [st, stNoPin, ↓reduceIte, List.map_cons, List.map_nil, hideRow, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      funext f; by_cases h : f = 1 <;> simp [hide, sch0, locker, rec2, h]
    · simp [st, stNoPin, hn]
  · intro h
    have := congrArg (fun os : List Out => match os with | [.refused _] => true | _ => false) h
    simp [run, step, write1, upd, replay, finish, sch0, locker, st, stNoPin, check, missing, takenBy, build, rec2,
      Option.bind] at this

end Z0laws.Secret

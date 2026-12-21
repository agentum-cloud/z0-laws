import Mathlib.Tactic

/-!
# Sealed: every Secret field is sealed at rest, bound to its resource, field and record

There is no `Sealed()` mark; every `Secret()` field is sealed.
The store seals the value on a write and opens it on a read, AES-256-GCM under the key encryption key (KEK) of the app,
a fresh nonce per seal, and as additional data (AAD) the address of the value: the resource, the field and the record
id. The KEK is an app option, `current` plus `previous` keys: `current` seals, `open` tries `current` then each previous
key. One core rewrap re-seals every Secret value of every resource under `current`: for each row it reads the seal,
opens it with the row's own AAD, seals the plain text again with the same AAD, and writes it with a CONDITIONAL update
(`... WHERE id = $id AND <col> = $old`); a value that opens under no given key is reported, not rewritten. Runbook:
deploy current+previous everywhere, rewrap, check that 0 values are reported, compact the tables, drop the previous keys.
A Digest is not `Secret()`: a value to read back is Secret, sealed; a
value only to compare is a Digest (SHA-256 of 256 random bits), stored as its digest so SQL can look it up and index
it, and cut at every exit as a Secret is (`SecretDigest`). Secret's main law (`Secret.outputs_independent_of_secrets`)
covers the opened store: the outputs are equal whatever the plain text, as long as every seal opens; a seal that does
not open fails the read with an error that names the address, never the value. This module replaces `Kek`
(identity's two hand-listed columns, `Id := Nat`): its laws now hold for any address type, so for every Secret field at
once, and the AAD's injectivity, a hypothesis of the world in `Kek`, is a theorem of z0's encoding (`enc_inj`).

Model. `A` is the address of a value (any type with equality), `aad : A → B` its AAD. A deploy `Cfg` names the current
key and the previous keys (keys are numbers; a key opens a seal iff it is the sealing key: GCM authentication, a forgery
chance of 2^-128 ignored). A seal is `Blob`: the sealing key, the AAD, the plain text and a nonce. A row holds its
other columns as `cols` and its `blob`. The events: `put id m p k` (a write: cols and a fresh seal of `p` under key `k`
with the AAD of `id`), `setCols id m` (a write that leaves the sealed column untouched), `del id`; `move a b` (someone
with write access to the database copies the value at `a` onto `b`); the rewrap, split into its read `rd id` and its
conditional write `wr id` (any writer may run in between). `view k st id` is what the app reads: the row's cols and the
plain text `open` gives under the deploy with the row's own AAD (`none`: refused). `openK aad K id b` is that open with
the keys `K`. A reader of the database who holds a key chooses any AAD (the AAD is public), so the at-rest laws are
stated on the key alone (`r.blob.key ∉ K`); the AAD's job is the app's reads (`moved_row_refused`). The state is the
LIVE rows: what a logical dump (`pg_dump`) reads. `Addr I` is z0's address (resource, field, id; names as their
characters, `I` the id type) and `enc` its AAD: `resource NUL field NUL id`.

Laws.
* `rewrap_same_plain`: rewrap events alone leave every view as it was.
* `rewrap_vs_rotate`: for ANY interleaving of writers, moves and rewrap events, the final view equals the view of the
  same schedule with the rewrap events removed: a conditional update that loses to a concurrent write leaves the
  writer's row, and no row ends with the cols of one write and the plain text of another.
* `moved_row_refused`: a value copied to an address whose AAD differs does not open there, under the current key or a
  previous one, and stays refused whatever the rewrap does. At z0's addresses: `sealed_moved_refused` (another record,
  another field, another resource: any other address whose names hold no NUL), from `enc_inj`.
* `rewrap_complete`: a rewrap that read every address present at its start, closed each read with its write, and
  reports 0, run while every writer seals under the current key and nobody moves rows: afterwards every value opens
  under the current key ALONE, and dropping the previous keys changes no view. `old_kek_opens_nothing`: after it, every
  live seal is under the current key, so a holder of keys without it (a leaked previous KEK) opens no live value,
  whatever AAD it tries. Old row versions, the WAL and backups are not live rows (runbook, Go-must 10).
* `dump_opens_nothing`: in any run whose writers seal under keys of the deploy (moves allowed), every live seal is under
  a key of the deploy: a holder of keys none of which is one opens no value, whatever AAD it tries.
* `no_kek_fails_closed`: with no KEK a write of a Secret is refused and stores nothing; whatever a write stores is read
  at rest only by a holder of the KEK that sealed it.
* Owners (whose code opens a sealed value). `decl r` is the plugins that list `r` in their `Schemas` (none: the app's
  own resource; core is a plugin of its own), `opensBy` is `OpenedBy`, a raw read (`rawRead`) cuts what its code does
  not open. A Do's code (`codeOf`) is, under `As(p)`, the code that holds the context the Do starts from, and under a
  handler's authority that handler's. `one_owner`: with the start's check `OneOwner` (no two different plugins list one
  resource), the code of one owner opens `r` iff it is `r`'s owner: ownership is a function. `hook_opens_own`: a Hook
  of `s` opens `r` iff `s` and `r` have one owner. `as_code_decides`: a Do of `As(p)` opens `r` iff the code
  it runs in owns `r`, whatever `p`. `foreign_code_blind`: what code that does not own `r` reads of a record of `r` does
  not depend on its sealed values. `plugin_as_app_principal_refused`: a plugin's code acting through `As(p)`, for any
  `p`, the app's owner included, opens no sealed value of the app's own resource.
Witnesses: `same_plain_witness`, `complete_witness`, `moved_witness`, `enc_moved_witness` (a value moved between two
fields of z0 addresses is refused), `dump_witness`, `owners_read_witness` (the owners' Dos of `As(p)` read their sealed
values, a plugin's on the app's resource reads the record without it).
Controls (each a counterexample for a weakened design):
* `rewrap_no_aad_launders`: a rewrap that opens without the row's AAD re-seals a moved value under its new place, which
  then opens with the other row's secret;
* `rewrap_unconditional_mixes`: a rewrap whose update is not conditional on the old seal overwrites a concurrent write
  with the old secret;
* `old_writer_breaks_complete`: an instance still sealing under the old key during the rewrap (the only hypothesis of
  `rewrap_complete` that fails) leaves a value that the current key alone cannot open, though the rewrap reports 0;
* `rewrap_skips_cell_leaks`: a rewrap that does not visit every address (a second path, a field it does not list; only
  `hread` fails) reports 0 and leaves a value that the old key still opens and that dropping the old key makes
  unreadable;
* `concat_aad_collides`: an AAD that joins resource, field and id with no separator gives two addresses one AAD, and a
  value moved between them opens;
* `nul_name_collides`: a NUL inside a name (`Named` fails) gives two addresses one `enc`, and a moved value opens;
  `id_text_collides`: an id text that is not injective does the same;
* `kek_in_db_opens`: a reader at rest that holds the current key (a KEK kept as a setting or a row is in every dump)
  opens the values;
* `no_kek_stores_plain`: a write that, with no KEK, stores the plain text instead of refusing gives it to a reader at
  rest who holds no key at all (`no_kek_fails_closed` is the design: close to its definition, its weight is this
  control and Go-must 2).
* `cleared_as_leaks`: `As` that clears the code mark of its context (`codeOfCleared`) makes a plugin's Do of `As(p)`
  the app's code, which reads the app's sealed value; the check holds there, so the clearing alone leaks
  (`as_code_decides` is close to the definition of `codeOf`: its weight is this control and Go-must 13);
* `sealed_only_check_hook_mixes`: a check on the resources with a sealed field alone passes one with none that two
  plugins list; then both plugins' code opens it, and its Hook opens the sealed values of each plugin's own resources:
  one piece of code opens the Secrets of two owners.

What the Go must satisfy (the test list):
1. Every `Secret()` field is sealed; there is no other mark. A start with a Secret field and no KEK is refused, naming
   the field. Test: the column of a Secret is not the plain text, and it opens with the KEK and the row's AAD. Every
   refusal and cut of a Secret is unchanged (Secret's list: Filter, Sort, Unique, Immutable, Default, Values, Title, an
   edge, a policy row `secret_field`; the answers, kept answers, `?expand=`, `/batch`, hypermedia, MCP, outbox
   `Old`/`New`, audit `changes`).
2. An app needs a KEK iff it runs a schema (its own or a plugin's) that declares a Secret field, OR it serves the
   settings resource: core's `approval_requests.secrets` holds sealed copies of members of Secret fields and of the
   values of a Redacted setting or an undeclared settings key (`approvals.go`, docs/policy.md, docs/settings.md), so
   either may reach an approval. The start derives this from what it runs and, without the KEK, refuses to start,
   naming the reason (the Secret field, or the settings resource). Tests: an app with neither starts without a KEK; an
   app with a Secret field, and an app that serves settings, each refuse to start without one, naming the reason.
   Independently, a seal with no KEK fails closed (`no_kek_fails_closed`, control `no_kek_stores_plain`): the write is
   refused and nothing is stored, in plain text or otherwise. Test: with the start check bypassed (a test hook), a
   write of a Secret and an approval of a Redacted setting are refused and leave no row.
3. A Digest is not `Secret()`: it is stored as its digest, never sealed, and cut at every exit as a Secret is. The
   schema refuses `Secret()` on a field with Unique or any index (alone or in a tuple); a module's SQL never compares a
   Secret column (`WHERE col = $1`: a sealed column has a fresh nonce per write). identity's `invitation.token_hash`
   becomes a Digest.
4. The column holds only the seal: AES-256-GCM, a fresh random 96-bit nonce per seal, a version byte; the store seals
   in the write and opens in the read, inside core; the plain text reaches only the code that owns the resource. The
   owners of a resource are the plugins that declare it in their `Schemas` (kept when the app replaces the plugin's
   type), the app for a resource of its own, and core for core's. That code is a Hook of a resource the same owner
   declares, the Match of the owner's handler, a Do as the owner's handler (`AsHandler`, `AsHandlerFor`), a Do of `As`
   from a context of the owner's code (Go-must 13), and, for the app's own resources, the app's Hooks and a Do of `As`
   from a context that carries no plugin's code mark. Every other raw read (another owner's Hook, Match
   or Do, and the `Request.Outer` of a write the Hook's owner does not own) gets the record without the field, as a get
   does. Core's own checks (the approval check, the rewrap) read through the store. A rule reads every value, but no
   row can test or reference a Secret (`secret_field`), so no rule's outcome depends on one
   (`Secret.outputs_independent_of_secrets`). A get or a list, which cut the field, neither selects nor opens it: only
   the owner's code and core's checks open it, so one broken seal does not fail every list. A Private resource's
   table has no write of the store: the plugin that declares it writes it with its own SQL (`Tx.SQL`), and that code
   seals and opens through core's `Tx.Seal` and `Tx.Open` (`do.go`): the store's own seal, the same format,
   the app's keys and the same AAD (resource, field, canonical id), so `moved_row_refused`, `dump_opens_nothing` and the
   rewrap hold for those values as for any Secret. Only a Do as the handler of a plugin that declares the resource
   (`AsHandler`, `AsHandlerFor`) seals or opens; another plugin's handler, a Do as a principal, a field that is not a
   sealed Secret String, a resource that is not Private and an app with no key are refused, and an app's own Private
   resource with a Secret is refused at start (no code may seal it). Test: `TestSealAndOpenAreThePrivateOwnersAlone`
   (round trip, the refused callers, a seal moved to another row, the column, the rewrap), and
   `TestAnAppsPrivateSecretIsRefusedAndAPluginsStarts`. A write that does not set the Secret leaves its column out of the UPDATE
   (or seals the value again under the current key): it never writes back seal bytes it read (the model's `setCols`;
   such bytes read before a rewrap would put an old-key seal back after it).
5. The AAD is the UTF-8 of `resource NUL field NUL id` (`enc`; the model is over characters, and UTF-8 is injective,
   with the byte 0x00 only as U+0000). The schema's name rule (identifiers) refuses a NUL in a resource or field name
   (name where, and test it); the id text is canonical, one text per id (UUID lower-case, hyphenated); never a join
   without separators (`enc_inj`; controls `concat_aad_collides`, `nul_name_collides`, `id_text_collides`). The AAD is
   computed from the address being read or written, never from the stored value. A create draws the record id in Go
   before it seals (every resource with a Secret). The resource name is unique per app (core's duplicate-name refusal).
   A rename of a resource or of a Secret field changes the AAD of every value, which then fails every read and which the
   rewrap cannot repair: the schema refuses such a rename, or docs/schema.md documents renaming back as the recovery.
6. `open` tries the current key, then each previous key, each with the row's own AAD; a value that opens under none
   fails the operation with an error that names the resource, the field and the id and never the value: it is never
   read as null, absent or empty (`moved_row_refused`: the view's `none`). Test: a ciphertext copied by SQL to another
   record of the same field, to another Secret field of the same record, and to another resource's record with the
   same id: each read refuses; the original still opens.
7. The KEK is an app option (current and previous, 32 bytes each, checked at start): no setting, no row, no catalogue
   entry, no log line and no error text holds it (`dump_opens_nothing`, control `kek_in_db_opens`). Test: the settings
   registry has no key setting; after seals, no column of any table holds the KEK's bytes.
8. One core rewrap for every Secret field: its addresses come from the schema (every resource, the Private resources
   of P1a included, P1b's `mfa` among them, and core's `approval_request`), not from a list in a module; it visits every
   row present at its start, soft-deleted and retired rows included (a restore reads them); it opens with the row's
   AAD and seals with the same AAD; its update sets the sealed column only, conditional on the old seal, and reads the
   rows changed (0 = lost to a writer, not an error); a value that opens under no given key is counted, not rewritten,
   and the rewrap fails (`rewrap_vs_rotate`, `rewrap_complete`, controls `rewrap_no_aad_launders`,
   `rewrap_unconditional_mixes`, `rewrap_skips_cell_leaks`). Tests: a write between the rewrap's read and its write
   wins; a moved value is reported, not re-sealed; after a rewrap that reports 0 the app runs with the current key
   alone and reads every value, soft-deleted rows included.
9. The rewrap changes nothing readable (`rewrap_same_plain`): it bumps no version, writes no outbox row and no audit
   row (the audit trigger leaves a Secret out, and a write that moves neither the version nor a user field leaves no
   row: test it); a column freeze (`signing_key_life`) lets the sealed column change.
10. Runbook: every instance runs current+previous before the rewrap starts (control `old_writer_breaks_complete`); the
   previous keys leave the config only after a rewrap that reports 0. Then `VACUUM FULL` (or pg_repack) each table that
   holds a Secret field: a dead row version keeps the old-key seal in its page until the space is reused. Backups, file
   snapshots and WAL archives taken before the rewrap hold old-key seals: rotate them out, and destroy the old KEK
   only after the last such backup expires (`old_kek_opens_nothing` is about the live rows).
11. `approval_requests.secrets` is Secret, so it is sealed (at the address approval_request, secrets, id): test that
   the column is not the plain JSON, that a wrong value is still a 409, and that the rewrap re-seals the column.
12. Identity: `signing_keys.private_enc` is a Secret field, so sealed by core; `signing.go`'s seal, open and gcm and
   kek.go's signing branch go; `identity.mfa` keeps kek.go's branch until P1b, which declares it a Secret field and
   deletes kek.go.
13. One owner per resource, and the code decides (`one_owner`, `hook_opens_own`, `as_code_decides`,
   `foreign_code_blind`, `plugin_as_app_principal_refused`; controls `cleared_as_leaks`, `sealed_only_check_hook_mixes`).
   (a) The start refuses (exit 2) a resource that two different plugins list in their `Schemas`, naming the resource and
   both plugins, whether or not it has a Secret field; plugins are compared by name, so one plugin that lists a type
   twice is one owner. The doc of `Plugin.Schemas` says that a plugin lists its own types only (one that depends on
   another plugin's type does not list it). (b) A Do's code is the code mark of the context it starts from under
   `As(p)`, and the handler's under `AsHandler(h)` and `AsHandlerFor(h, p)`: `As` keeps the code mark and clears the
   rest. The code mark is not the request's `Handler`: under `As(p)` the rows still see `p` and no `$request.handler`.
   No public function removes the mark. (c) Every point where z0 hands a context (or a `Tx`) to code marks it with the
   owner of that code, set again at the point even when the context derives from another owner's:
   - a Hook of a resource: the resource's owner (the app's resource: no mark; a plugin's: the plugin's; core's: core's,
     which only core's own approval code carries, the one code that opens core's sealed `approval_request.secrets`);
   - a plugin's handler's Match and Func, its `Start`, `Prune`, `Routes`, `Pages`, `Session.Verify`, `Storage`
     (`Put`, `Open`, `Delete`) and `OwnerResolve` (whose `Tx` is its handler's): that plugin's;
   - core's own handlers (the flow driver, which acts through `As` from the Func of `z0_flow`; the retention pass; the
     outbox runner's own work) and the verifier given to `WithAuth`: a mark that owns no resource (`codeOf` is
     `some v` with `v` in no `decl`), so their raw reads open no sealed value, the app's, a plugin's or core's
     (`foreign_code_blind`). A Secret never steers a flow: a flow step's read of a record answers it without its sealed
     fields. A verifier that needs its owner's sealed values acts as that owner's handler (`AsHandler`). Core's own
     checks (the approval check, the rewrap) read through the store (Go-must 4) and need no mark;
   - a context the app's own code holds (its `main`, its Hooks, a request's context in its own handlers): none.
   Tests, each with `Tx.Get` of a record with a Secret, answered with it when the code owns the resource and without it
   otherwise: a plugin's route, `Start`, `Prune`, Match, Func, `Session.Verify`, `Storage.Open` and `OwnerResolve`
   each run `Do(ctx, As(p))` with `p` the app's owner on an app resource (without), and on the plugin's own resource
   (with); a Hook nested in another owner's Do, both ways: the app's `Do(As(p))` writes a plugin's resource whose Hook
   runs `Do(ctx, As(p))` on an app resource (without), and a plugin's `Do(As(p))` writes an app resource whose Hook
   does the same (with); a flow step reading an app resource with a Secret (without), and a run whose condition names
   it never sees its value; a flow step's read of an approval request and the `WithAuth` verifier's `Do(ctx, As(p))`
   of one answer without `secrets`; the `WithAuth` verifier's `Do(ctx, As(p))` on an app resource (without); the app's own
   `Do(ctx, As(p))` (with); `$request.handler` of the plugin's `As(p)` write is empty; a start with two plugins that
   list one resource (with and without a Secret) is refused naming both.

Not modelled: the batches and their retries (each batch's reads and writes are events of the schedule; a retried batch
re-reads); two rewraps at once (one `mem`: the later conditional write is a no-op, and `step_rw_sEq` holds for any
`mem`; no lock is needed, and none is allowed); a cache of opened values (plain text, unchanged by a re-seal); the
counts; dead row versions, the WAL and backups (the state is the live rows: runbook, Go-must 10); freshness: an older
seal written back at its own address by a database writer opens as current (the AAD carries no version; a seal binds a
value to its address and keeps it confidential, it does not promise freshness; once the previous keys are dropped an
old-key seal no longer opens); the length of a ciphertext (it tells the plain text's length: the cut keeps it from
every answer, a dump reader sees it); the bound on seals per key with random nonces (2^32, NIST SP 800-38D); nullable
Secret fields (a NULL column holds no seal and is not opened); in the owners' part, where the code mark comes from
(`src` is an input: z0 puts it on every context it hands out, Go-must 13) and a handler's handle given to another
plugin's code (`ModuleWrite.module_mark_unforgeable`: only the code that holds the handle acts as it). The residual:
plugin code that builds a fresh context of its own (`context.Background()` and an app's context it keeps from
elsewhere) carries no mark, and z0 takes it for the app's code. The mark keeps a plugin from opening the app's Secrets
by mistake; it is no boundary against hostile code linked into the binary, which holds the pool and the KEK anyway.
-/

namespace Z0laws.Sealed

abbrev Key := Nat

/-- A seal: the key that sealed it, its AAD, its plain text, its nonce. -/
structure Blob (B : Type) where
  key : Key
  aad : B
  plain : Nat
  nonce : Nat
deriving DecidableEq

structure Row (B : Type) where
  cols : Nat
  blob : Blob B
deriving DecidableEq

/-- The deploy: the current key and the previous keys; `aadCheck` and `cond` are the design (controls turn them off). -/
structure Cfg where
  cur : Key
  prev : List Key
  /-- The rewrap opens with the row's own AAD. -/
  aadCheck : Bool := true
  /-- The rewrap's update is conditional on the old seal. -/
  cond : Bool := true

def Cfg.keys (k : Cfg) : List Key := k.cur :: k.prev

structure St (A B : Type) where
  row : A → Option (Row B)
  /-- The rewrap's read seal of a row, until its write. -/
  mem : A → Option (Blob B) := fun _ => none
  /-- The rows the rewrap has read. -/
  seen : A → Bool := fun _ => false
  /-- The report: rows read that open under no given key. -/
  unopened : Nat := 0
  nonce : Nat := 0

inductive Ev (A : Type) where
  | put (id : A) (m p k : Nat)
  | setCols (id : A) (m : Nat)
  | del (id : A)
  | move (a b : A)
  | rd (id : A)
  | wr (id : A)
deriving DecidableEq

section Model

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def upd {α : Type} (f : A → α) (i : A) (v : α) : A → α := fun j => if j = i then v else f j

/-- GCM open with the keys `keys` of a seal found at `id`, with the AAD of `id`: the app's read. A reader who holds a
key may try any AAD, so the at-rest laws are stated on the key alone. -/
def openK (aad : A → B) (keys : List Key) (id : A) (b : Blob B) : Option Nat :=
  if b.aad = aad id ∧ b.key ∈ keys then some b.plain else none

/-- The rewrap's open (the design checks the AAD). -/
def rwOpen (aad : A → B) (k : Cfg) (id : A) (b : Blob B) : Option Nat :=
  if ((!k.aadCheck) || decide (b.aad = aad id)) && decide (b.key ∈ k.keys) then some b.plain else none

def step (aad : A → B) (k : Cfg) (st : St A B) : Ev A → St A B
  | .put id m p kk => { st with row := upd st.row id (some ⟨m, ⟨kk, aad id, p, st.nonce⟩⟩), nonce := st.nonce + 1 }
  | .setCols id m => { st with row := upd st.row id ((st.row id).map fun r => { r with cols := m }) }
  | .del id => { st with row := upd st.row id none }
  | .move a b => { st with row := upd st.row b (st.row a) }
  | .rd id =>
    { st with mem := upd st.mem id ((st.row id).map Row.blob), seen := upd st.seen id true,
              unopened := st.unopened + (match st.row id with
                | some r => if rwOpen aad k id r.blob = none then 1 else 0
                | none => 0) }
  | .wr id =>
    match st.mem id, st.row id with
    | some old, some r =>
      if (!k.cond) || decide (r.blob = old) then
        match rwOpen aad k id old with
        | some p => { st with row := upd st.row id (some { r with blob := ⟨k.cur, aad id, p, st.nonce⟩ }),
                              mem := upd st.mem id none, nonce := st.nonce + 1 }
        | none => { st with mem := upd st.mem id none }
      else { st with mem := upd st.mem id none }
    | _, _ => { st with mem := upd st.mem id none }

def run (aad : A → B) (k : Cfg) (st : St A B) : List (Ev A) → St A B
  | [] => st
  | e :: es => run aad k (step aad k st e) es

/-- What the app reads under a deploy. -/
def view (aad : A → B) (k : Cfg) (st : St A B) (id : A) : Option (Nat × Option Nat) :=
  (st.row id).map fun r => (r.cols, openK aad k.keys id r.blob)

def isRw : Ev A → Bool
  | .rd _ | .wr _ => true
  | _ => false

def dropRw (s : List (Ev A)) : List (Ev A) := s.filter fun e => !isRw e

/-! ## Equivalence of states: same cols, same AAD, same plain text, same "opens under the deploy". -/

def bEq (k : Cfg) (b c : Blob B) : Prop := b.aad = c.aad ∧ b.plain = c.plain ∧ (b.key ∈ k.keys ↔ c.key ∈ k.keys)

def rEq (k : Cfg) : Option (Row B) → Option (Row B) → Prop
  | none, none => True
  | some r, some s => r.cols = s.cols ∧ bEq k r.blob s.blob
  | _, _ => False

def sEq (k : Cfg) (s t : St A B) : Prop := ∀ id, rEq k (s.row id) (t.row id)

theorem rEq_refl (k : Cfg) (r : Option (Row B)) : rEq k r r := by
  cases r <;> simp [rEq, bEq]

theorem rEq_symm {k : Cfg} {r s : Option (Row B)} (h : rEq k r s) : rEq k s r := by
  cases r <;> cases s <;> simp_all [rEq, bEq]

theorem rEq_trans {k : Cfg} {r s t : Option (Row B)} (h1 : rEq k r s) (h2 : rEq k s t) : rEq k r t := by
  cases r <;> cases s <;> cases t <;> simp_all [rEq, bEq]

theorem sEq_view (aad : A → B) {k : Cfg} {s t : St A B} (h : sEq k s t) : view aad k s = view aad k t := by
  funext id
  have := h id
  unfold view
  cases hs : s.row id <;> cases ht : t.row id <;> simp_all [rEq, bEq, openK]

theorem upd_rEq {k : Cfg} {f g : A → Option (Row B)} (h : ∀ j, rEq k (f j) (g j)) (i : A) {v w : Option (Row B)}
    (hv : rEq k v w) : ∀ j, rEq k (upd f i v j) (upd g i w j) := by
  intro j; unfold upd; split_ifs <;> simp_all

/-- A writer or a move keeps two equivalent states equivalent (its effect does not read a nonce or a key). -/
theorem step_writer_sEq (aad : A → B) (k : Cfg) {s t : St A B} (h : sEq k s t) (e : Ev A) (he : isRw e = false) :
    sEq k (step aad k s e) (step aad k t e) := by
  cases e with
  | put id m p kk => exact upd_rEq h id (by simp [rEq, bEq])
  | setCols id m =>
    refine upd_rEq h id ?_
    have := h id
    cases hs : s.row id <;> cases ht : t.row id <;> simp_all [rEq]
  | del id => exact upd_rEq h id (by simp [rEq])
  | move a b => exact upd_rEq h b (h a)
  | rd => simp [isRw] at he
  | wr => simp [isRw] at he

/-- In the design, a rewrap event leaves the rows equivalent: a re-seal keeps the AAD and the plain text and moves the
seal from a deploy key to the current key. -/
theorem step_rw_sEq (aad : A → B) (k : Cfg) (ha : k.aadCheck = true) (hc : k.cond = true) (s : St A B) (e : Ev A)
    (he : isRw e = true) : sEq k s (step aad k s e) := by
  cases e with
  | rd id => intro j; exact rEq_refl k _
  | wr id =>
    intro j
    simp only [step]
    rcases hm : s.mem id with _ | old <;> rcases hr : s.row id with _ | r <;> simp only [] <;> try exact rEq_refl k _
    simp only [hc, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    split_ifs with hb
    · rcases ho : rwOpen aad k id old with _ | p
      · exact rEq_refl k _
      · simp only []
        unfold upd
        split_ifs with hj
        · subst hj
          simp only [rwOpen, ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ho
          split_ifs at ho with hh
          obtain ⟨hid, hk⟩ := hh
          cases ho
          rw [hr]
          subst hb
          exact ⟨rfl, hid, rfl, ⟨fun _ => List.mem_cons_self .., fun _ => hk⟩⟩
        · exact rEq_refl k _
    · exact rEq_refl k _
  | put => simp [isRw] at he
  | setCols => simp [isRw] at he
  | del => simp [isRw] at he
  | move => simp [isRw] at he

theorem run_sEq (aad : A → B) (k : Cfg) (ha : k.aadCheck = true) (hc : k.cond = true) :
    ∀ (sched : List (Ev A)) (s t : St A B), sEq k s t → sEq k (run aad k s sched) (run aad k t (dropRw sched))
  | [], s, t, h => h
  | e :: es, s, t, h => by
    by_cases he : isRw e = true
    · have h1 := step_rw_sEq aad k ha hc s e he
      have : dropRw (e :: es) = dropRw es := by simp [dropRw, he]
      rw [this]
      exact run_sEq aad k ha hc es (step aad k s e) t (fun j => rEq_trans (rEq_symm (h1 j)) (h j))
    · have he' : isRw e = false := by simpa using he
      have : dropRw (e :: es) = e :: dropRw es := by simp [dropRw, he']
      rw [this]
      exact run_sEq aad k ha hc es _ _ (step_writer_sEq aad k h e he')

theorem run_append (aad : A → B) (k : Cfg) :
    ∀ (l m : List (Ev A)) (s : St A B), run aad k s (l ++ m) = run aad k (run aad k s l) m
  | [], _, _ => rfl
  | _ :: es, m, _ => run_append aad k es m _

/-! ## The laws -/

/-- **rewrap_same_plain.** Rewrap events alone (any reads and writes, in any order) leave what the app reads
unchanged: every row keeps its cols and opens to the same plain text, or stays refused. -/
theorem rewrap_same_plain (aad : A → B) (k : Cfg) (ha : k.aadCheck = true) (hc : k.cond = true) (st : St A B)
    (rws : List (Ev A)) (hrw : ∀ e ∈ rws, isRw e = true) : view aad k (run aad k st rws) = view aad k st := by
  have : dropRw rws = [] := by
    simp only [dropRw, List.filter_eq_nil_iff]; intro e he; simp [hrw e he]
  have h := run_sEq aad k ha hc rws st st (fun _ => rEq_refl k _)
  rw [this] at h
  exact sEq_view aad h

/-- **rewrap_vs_rotate.** For any interleaving of writers, moves and rewrap events, the app reads exactly what the same
schedule without the rewrap gives: a conditional update that loses to a concurrent write leaves the writer's row, and
no row ends with the cols of one write and the secret of another. -/
theorem rewrap_vs_rotate (aad : A → B) (k : Cfg) (ha : k.aadCheck = true) (hc : k.cond = true) (st : St A B)
    (sched : List (Ev A)) : view aad k (run aad k st sched) = view aad k (run aad k st (dropRw sched)) :=
  sEq_view aad (run_sEq aad k ha hc sched st st (fun _ => rEq_refl k _))

/-- **moved_row_refused.** A value copied from `a` onto `b` (its own seal, AAD of `a`), when the AADs of `a` and `b`
differ, does not open at `b` under any key of the deploy, the previous ones included, and no rewrap that follows makes
it open. -/
theorem moved_row_refused (aad : A → B) (k : Cfg) (ha : k.aadCheck = true) (hc : k.cond = true) (st : St A B)
    (pre rws : List (Ev A)) {a b : A} (hne : aad a ≠ aad b) {r : Row B} (hr : (run aad k st pre).row a = some r)
    (haad : r.blob.aad = aad a) (hrw : ∀ e ∈ rws, isRw e = true) :
    view aad k (run aad k st (pre ++ Ev.move a b :: rws)) b = some (r.cols, none) := by
  rw [run_append, show Ev.move a b :: rws = [Ev.move a b] ++ rws from rfl, run_append,
    rewrap_same_plain aad k ha hc _ rws hrw]
  simp [run, step, view, upd, hr, openK, haad, hne]

/-! ### rewrap_complete -/

/-- An honest event during the rewrap: a writer seals under the current key; nobody moves rows. -/
def honest (k : Cfg) : Ev A → Bool
  | .put _ _ _ kk => decide (kk = k.cur)
  | .move _ _ => false
  | _ => true

def good (aad : A → B) (k : Cfg) (id : A) (b : Blob B) : Prop := b.aad = aad id ∧ b.key = k.cur

/-- The invariant of a rewrap run from `st0`. -/
def Inv (aad : A → B) (k : Cfg) (st0 st : St A B) : Prop :=
  (∀ id, st.mem id ≠ none → st.seen id = true) ∧
  ∀ id r, st.row id = some r →
    good aad k id r.blob ∨ (st.seen id = false ∧ ∃ r0, st0.row id = some r0 ∧ r.blob = r0.blob) ∨
    (st.mem id = some r.blob ∧ rwOpen aad k id r.blob ≠ none) ∨ 0 < st.unopened

theorem inv_step (aad : A → B) (k : Cfg) (hc : k.cond = true) {st0 st : St A B} (hi : Inv aad k st0 st)
    (e : Ev A) (he : honest k e = true) : Inv aad k st0 (step aad k st e) := by
  obtain ⟨hm, hrow⟩ := hi
  cases e with
  | put id m p kk =>
    simp only [honest, decide_eq_true_eq] at he
    refine ⟨hm, fun j r hj => ?_⟩
    simp only [step, upd] at hj ⊢
    split_ifs at hj with h
    · cases hj; subst h; exact Or.inl ⟨rfl, he⟩
    · exact hrow j r hj
  | setCols id m =>
    refine ⟨hm, fun j r hj => ?_⟩
    simp only [step, upd] at hj ⊢
    split_ifs at hj with h
    · subst h
      rcases hs : st.row j with _ | r'
      · simp [hs] at hj
      · simp only [hs, Option.map_some] at hj; cases hj; exact hrow j r' hs
    · exact hrow j r hj
  | del id =>
    refine ⟨hm, fun j r hj => ?_⟩
    simp only [step, upd] at hj
    split_ifs at hj
    exact hrow j r hj
  | move => simp [honest] at he
  | rd id =>
    refine ⟨fun j hj => ?_, fun j r hj => ?_⟩
    · simp only [step, upd] at hj ⊢; split_ifs at hj ⊢ with h; · rfl
      exact hm j hj
    · simp only [step] at hj ⊢
      by_cases h : j = id
      · subst h
        simp only [upd, ite_true, hj, Option.map_some]
        by_cases ho : rwOpen aad k j r.blob = none
        · right; right; right; simp [ho]
        · right; right; left; exact ⟨by simp, ho⟩
      · simp only [upd, h, ite_false]
        rcases hrow j r hj with g | ⟨hs, hr0⟩ | m3 | hu
        · exact Or.inl g
        · exact Or.inr (Or.inl ⟨hs, hr0⟩)
        · exact Or.inr (Or.inr (Or.inl m3))
        · right; right; right; omega
  | wr id =>
    -- the cases of the write, each closing the read of `id`
    have close : ∀ (st' : St A B), st'.row = st.row → st'.mem = upd st.mem id none → st'.seen = st.seen →
        st.unopened ≤ st'.unopened →
        (∀ r, st.row id = some r → st.mem id = some r.blob → rwOpen aad k id r.blob ≠ none → good aad k id r.blob) →
        Inv aad k st0 st' := by
      intro st' hr' hm' hs' hu' hg
      refine ⟨fun j hj => ?_, fun j r hj => ?_⟩
      · rw [hm'] at hj; rw [hs']; simp only [upd] at hj; split_ifs at hj
        · exact absurd rfl hj
        · exact hm j hj
      · rw [hr'] at hj; rw [hm', hs']
        rcases hrow j r hj with g | h2 | ⟨m3, o3⟩ | hu
        · exact Or.inl g
        · exact Or.inr (Or.inl h2)
        · by_cases h : j = id
          · subst h; exact Or.inl (hg r hj m3 o3)
          · right; right; left; simp only [upd, h, ite_false]; exact ⟨m3, o3⟩
        · right; right; right; omega
    simp only [step]
    rcases hmm : st.mem id with _ | old <;> rcases hr : st.row id with _ | r
    · exact close _ rfl rfl rfl le_rfl (by intro r h; simp [hr] at h)
    · exact close _ rfl rfl rfl le_rfl (by intro r' _ h; simp [hmm] at h)
    · exact close _ rfl rfl rfl le_rfl (by intro r' h; simp [hr] at h)
    · simp only [hc, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      split_ifs with hb
      · rcases ho : rwOpen aad k id old with _ | p
        · exact close _ rfl rfl rfl le_rfl (by
            intro r' h1 h2 h3; rw [hr] at h1; cases h1; rw [hmm] at h2; cases h2; exact absurd ho h3)
        · simp only []
          refine ⟨fun j hj => ?_, fun j r' hj => ?_⟩
          · simp only [upd] at hj ⊢; split_ifs at hj
            · exact absurd rfl hj
            · exact hm j hj
          · simp only [upd] at hj ⊢
            split_ifs at hj with h
            · cases hj; subst h; exact Or.inl ⟨rfl, rfl⟩
            · rcases hrow j r' hj with g | h2 | m3 | hu
              · exact Or.inl g
              · exact Or.inr (Or.inl h2)
              · right; right; left; simpa [h] using m3
              · exact Or.inr (Or.inr (Or.inr hu))
      · exact close _ rfl rfl rfl le_rfl (by
          intro r' h1 h2 _; rw [hr] at h1; cases h1; rw [hmm] at h2; cases h2; exact absurd rfl hb)

theorem inv_run (aad : A → B) (k : Cfg) (hc : k.cond = true) (st0 : St A B) :
    ∀ (sched : List (Ev A)) (st : St A B), Inv aad k st0 st → (∀ e ∈ sched, honest k e = true) →
      Inv aad k st0 (run aad k st sched)
  | [], _, h, _ => h
  | e :: es, st, h, hh =>
    inv_run aad k hc st0 es _ (inv_step aad k hc h e (hh e (by simp))) (fun x hx => hh x (by simp [hx]))

theorem seen_run (aad : A → B) (k : Cfg) (id : A) :
    ∀ (sched : List (Ev A)) (st : St A B), (st.seen id = true ∨ Ev.rd id ∈ sched) →
      (run aad k st sched).seen id = true
  | [], _, h => by simpa [run] using h
  | e :: es, st, h => by
    apply seen_run aad k id es
    by_cases he : e = Ev.rd id
    · subst he; left; simp [step, upd]
    · rcases h with h | h
      · left
        cases e <;> simp only [step] <;> (try exact h)
        · simp only [upd]; split_ifs <;> simp_all
        · rename_i j; rcases st.mem j <;> rcases st.row j <;> simp only [] <;> (try split_ifs) <;>
            (try split) <;> exact h
      · right; rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm he
        · exact h

theorem mem_run (aad : A → B) (k : Cfg) (id : A) :
    ∀ (sched : List (Ev A)) (st : St A B), (st.mem id = none ∨ Ev.wr id ∈ sched) →
      (∀ pre post, sched = pre ++ Ev.rd id :: post → Ev.wr id ∈ post) → (run aad k st sched).mem id = none
  | [], _, h, _ => by simpa [run] using h
  | e :: es, st, h, hc => by
    apply mem_run aad k id es
    · by_cases he : e = Ev.rd id
      · subst he; right; exact hc [] es rfl
      by_cases hw : e = Ev.wr id
      · subst hw; left; simp only [step]
        rcases st.mem id <;> rcases st.row id <;> simp only [] <;> (try split_ifs) <;> (try split) <;> simp [upd]
      rcases h with h | h
      · left
        cases e <;> simp only [step] <;> (try exact h)
        · rename_i j; have : j ≠ id := fun hh => he (by rw [hh]); simp [upd, Ne.symm this, h]
        · rename_i j; have : j ≠ id := fun hh => hw (by rw [hh])
          rcases st.mem j <;> rcases st.row j <;> simp only [] <;> (try split_ifs) <;> (try split) <;>
            simp [upd, Ne.symm this, h]
      · right; rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hw
        · exact h
    · intro pre post hs; exact hc (e :: pre) post (by simp [hs])

/-- **rewrap_complete.** A rewrap started fresh (`st0`: nothing read, nothing reported) whose schedule reads every
address present at its start, closes every read with a later write, and reports 0 values that open under no key, run
while every writer seals under the current key and nobody moves rows: afterwards every value opens under the current
key ALONE, and dropping the previous keys changes nothing the app reads. -/
theorem rewrap_complete (aad : A → B) (k : Cfg) (hc : k.cond = true) (st0 : St A B) (sched : List (Ev A))
    (hfresh : ∀ id, st0.mem id = none ∧ st0.seen id = false)
    (hread : ∀ id, (st0.row id).isSome → Ev.rd id ∈ sched)
    (hclose : ∀ id pre post, sched = pre ++ Ev.rd id :: post → Ev.wr id ∈ post)
    (hhon : ∀ e ∈ sched, honest k e = true)
    (hzero : (run aad k st0 sched).unopened = 0) :
    (∀ id r, (run aad k st0 sched).row id = some r → openK aad [k.cur] id r.blob = some r.blob.plain) ∧
    view aad { k with prev := [] } (run aad k st0 sched) = view aad k (run aad k st0 sched) := by
  have hi0 : Inv aad k st0 st0 := by
    refine ⟨fun id h => absurd (hfresh id).1 h, fun id r h => Or.inr (Or.inl ⟨(hfresh id).2, r, h, rfl⟩)⟩
  obtain ⟨_, hrow⟩ := inv_run aad k hc st0 sched st0 hi0 hhon
  have hgood : ∀ id r, (run aad k st0 sched).row id = some r → good aad k id r.blob := by
    intro id r h
    rcases hrow id r h with g | ⟨hs, r0, h0, _⟩ | ⟨m3, _⟩ | hu
    · exact g
    · have := seen_run aad k id sched st0 (Or.inr (hread id (by simp [h0])))
      simp [hs] at this
    · have := mem_run aad k id sched st0 (Or.inl (hfresh id).1) (hclose id)
      simp [this] at m3
    · omega
  refine ⟨fun id r h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hgood id r h; simp [openK, h1, h2]
  · funext id
    unfold view
    rcases h : (run aad k st0 sched).row id with _ | r
    · rfl
    · obtain ⟨h1, h2⟩ := hgood id r h
      simp [openK, h1, h2, Cfg.keys]

/-- **old_kek_opens_nothing.** After a rewrap that meets `rewrap_complete`'s hypotheses, every live seal is under the
current key, so a holder of keys `K` without it (a leaked previous KEK, the reason to rotate) opens no live value,
whatever AAD it tries (`openK` with any `aad'`). -/
theorem old_kek_opens_nothing (aad : A → B) (k : Cfg) (hc : k.cond = true) (st0 : St A B) (sched : List (Ev A))
    (hfresh : ∀ id, st0.mem id = none ∧ st0.seen id = false)
    (hread : ∀ id, (st0.row id).isSome → Ev.rd id ∈ sched)
    (hclose : ∀ id pre post, sched = pre ++ Ev.rd id :: post → Ev.wr id ∈ post)
    (hhon : ∀ e ∈ sched, honest k e = true)
    (hzero : (run aad k st0 sched).unopened = 0) (K : List Key) (hK : k.cur ∉ K) :
    ∀ id r, (run aad k st0 sched).row id = some r → r.blob.key ∉ K ∧ ∀ aad' : A → B, openK aad' K id r.blob = none := by
  intro id r h
  have h1 := (rewrap_complete aad k hc st0 sched hfresh hread hclose hhon hzero).1 id r h
  simp only [openK, List.mem_singleton] at h1
  split_ifs at h1 with hh
  refine ⟨hh.2 ▸ hK, fun aad' => ?_⟩
  simp [openK, hh.2, hK]

/-! ### At rest -/

/-- Every seal in the state is under a key of the deploy. -/
def Under (k : Cfg) (st : St A B) : Prop := ∀ id r, st.row id = some r → r.blob.key ∈ k.keys

/-- An event that seals only under a key of the deploy (any move of a database writer is allowed). -/
def deployOnly (k : Cfg) : Ev A → Bool
  | .put _ _ _ kk => decide (kk ∈ k.keys)
  | _ => true

theorem under_step (aad : A → B) (k : Cfg) {st : St A B} (hu : Under k st) (e : Ev A) (he : deployOnly k e = true) :
    Under k (step aad k st e) := by
  intro j r hj
  cases e with
  | put id m p kk =>
    simp only [deployOnly, decide_eq_true_eq] at he
    simp only [step, upd] at hj
    split_ifs at hj
    · cases hj; exact he
    · exact hu j r hj
  | setCols id m =>
    simp only [step, upd] at hj
    split_ifs at hj with h
    · rcases hs : st.row id with _ | r'
      · simp [hs] at hj
      · simp only [hs, Option.map_some] at hj; cases hj; exact hu id r' hs
    · exact hu j r hj
  | del id =>
    simp only [step, upd] at hj
    split_ifs at hj
    exact hu j r hj
  | move a b =>
    simp only [step, upd] at hj
    split_ifs at hj
    · exact hu a r hj
    · exact hu j r hj
  | rd id => exact hu j r hj
  | wr id =>
    simp only [step] at hj
    rcases hmm : st.mem id with _ | old <;> rcases hr : st.row id with _ | r0 <;> simp only [hmm, hr] at hj
    · exact hu j r hj
    · exact hu j r hj
    · exact hu j r hj
    · split_ifs at hj
      · rcases ho : rwOpen aad k id old with _ | p <;> simp only [ho] at hj
        · exact hu j r hj
        · simp only [upd] at hj
          split_ifs at hj
          · cases hj; simp [Cfg.keys]
          · exact hu j r hj
      · exact hu j r hj

theorem under_run (aad : A → B) (k : Cfg) :
    ∀ (sched : List (Ev A)) (st : St A B), Under k st → (∀ e ∈ sched, deployOnly k e = true) →
      Under k (run aad k st sched)
  | [], _, h, _ => h
  | e :: es, st, h, hh =>
    under_run aad k es _ (under_step aad k h e (hh e (by simp))) (fun x hx => hh x (by simp [hx]))

/-- **dump_opens_nothing.** From a state whose seals are under keys of the deploy, in any run whose writers seal under
keys of the deploy (moves and rewraps included), every live seal is under a key of the deploy: a holder of keys none of
which is a key of the deploy opens no value, whatever AAD it tries. The database at rest, read without the KEK, gives
no plain text. -/
theorem dump_opens_nothing (aad : A → B) (k : Cfg) (st : St A B) (sched : List (Ev A)) (hu : Under k st)
    (hs : ∀ e ∈ sched, deployOnly k e = true) (K : List Key) (hK : ∀ x ∈ K, x ∉ k.keys) :
    ∀ id r, (run aad k st sched).row id = some r → r.blob.key ∉ K ∧ ∀ aad' : A → B, openK aad' K id r.blob = none := by
  intro id r h
  have := under_run aad k sched st hu hs id r h
  have hn : r.blob.key ∉ K := fun hk => hK _ hk this
  refine ⟨hn, fun aad' => ?_⟩
  simp only [openK]
  split_ifs with hh
  · exact absurd hh.2 hn
  · rfl

/-- Every read of a schedule is followed by a write of the same address: `rewrap_complete`'s `hclose`, decidable. -/
def closesB : List (Ev A) → Bool
  | [] => true
  | .rd id :: es => decide (Ev.wr id ∈ es) && closesB es
  | _ :: es => closesB es

theorem closesB_tail {e : Ev A} {es : List (Ev A)} (h : closesB (e :: es) = true) : closesB es = true := by
  cases e <;> simp_all [closesB]

theorem closesB_sound : ∀ (pre : List (Ev A)) (id : A) (post : List (Ev A)),
    closesB (pre ++ Ev.rd id :: post) = true → Ev.wr id ∈ post
  | [], id, post, h => by simp [closesB] at h; exact h.1
  | _ :: pre, id, post, h => closesB_sound pre id post (closesB_tail h)

end Model

/-! ## z0's address and its AAD -/

/-- The address of a sealed value: the resource, the field (names as their characters), the record id. -/
structure Addr (I : Type) where
  res : List Char
  field : List Char
  id : I
deriving DecidableEq

def nul : Char := Char.ofNat 0

/-- The AAD z0 writes: resource, NUL, field, NUL, the id's text (`eid`). -/
def enc {I : Type} (eid : I → List Char) (a : Addr I) : List Char := a.res ++ nul :: (a.field ++ nul :: eid a.id)

/-- A schema name holds no NUL (z0's names are identifiers). -/
abbrev Named {I : Type} (a : Addr I) : Prop := nul ∉ a.res ∧ nul ∉ a.field

theorem split_nul : ∀ {a c b d : List Char}, nul ∉ a → nul ∉ c → a ++ nul :: b = c ++ nul :: d → a = c ∧ b = d
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: c, _, _, _, hc, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp at hc
  | x :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp at ha
  | x :: a, y :: c, _, _, ha, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := split_nul (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hc (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [h1], h2⟩

/-- **enc_inj.** z0's AAD is injective on addresses whose names hold no NUL, for an injective text of the id: two
different resources, fields or records never share an AAD. -/
theorem enc_inj {I : Type} {eid : I → List Char} (he : Function.Injective eid) {a b : Addr I}
    (ha : Named a) (hb : Named b) (h : enc eid a = enc eid b) : a = b := by
  have h' : a.res ++ nul :: (a.field ++ nul :: eid a.id) = b.res ++ nul :: (b.field ++ nul :: eid b.id) := h
  obtain ⟨h1, h2⟩ := split_nul ha.1 hb.1 h'
  obtain ⟨h3, h4⟩ := split_nul ha.2 hb.2 h2
  cases a; cases b
  simp only [Addr.mk.injEq]
  exact ⟨h1, h3, he h4⟩

/-- **sealed_moved_refused.** At z0's addresses: a value copied to any other address (another record, another field,
another resource) does not open there under any key of the deploy, and no rewrap makes it open. -/
theorem sealed_moved_refused {I : Type} [DecidableEq I] {eid : I → List Char} (he : Function.Injective eid) (k : Cfg)
    (ha : k.aadCheck = true) (hc : k.cond = true) (st : St (Addr I) (List Char)) (pre rws : List (Ev (Addr I)))
    {a b : Addr I} (hab : a ≠ b) (hna : Named a) (hnb : Named b) {r : Row (List Char)}
    (hr : (run (enc eid) k st pre).row a = some r) (haad : r.blob.aad = enc eid a) (hrw : ∀ e ∈ rws, isRw e = true) :
    view (enc eid) k (run (enc eid) k st (pre ++ Ev.move a b :: rws)) b = some (r.cols, none) :=
  moved_row_refused (enc eid) k ha hc st pre rws (fun h => hab (enc_inj he hna hnb h)) hr haad hrw

/-! ## Witnesses -/

/-- Addresses that are their own AAD (the shape of the old `Kek`). -/
def idA (n : Nat) : Nat := n

/-- The deploy of the runbook: new key 2, previous key 1. -/
def kd : Cfg := { cur := 2, prev := [1] }

/-- Two rows sealed under the previous key: row 1 (cols 0), row 2. -/
def row0 (j : Nat) : Option (Row Nat) :=
  if j = 1 then some ⟨0, ⟨1, 1, 10, 0⟩⟩ else if j = 2 then some ⟨0, ⟨1, 2, 20, 1⟩⟩ else none

def st0 : St Nat Nat where
  row := row0
  nonce := 2

/-- `same_plain_witness`: the rewrap re-seals a previous-key row under the current key (the law is not about a
rewrap that does nothing). -/
theorem same_plain_witness : (run idA kd st0 [.rd 1, .wr 1]).row 1 = some ⟨0, ⟨2, 1, 10, 2⟩⟩ := by
  simp [run, step, st0, row0, kd, upd, rwOpen, Cfg.keys, idA]

/-- The schedule of `complete_witness`: row 1 is rewritten (cols 1) between its read and its write and re-sealed;
row 2 is written again (plain 21, current key) between its read and its write, so the write loses; a new row 3 is put
under the current key. -/
def schedW : List (Ev Nat) := [.rd 1, .rd 2, .setCols 1 1, .put 2 0 21 2, .wr 1, .wr 2, .put 3 0 30 2]

theorem complete_witness :
    (∀ id, st0.mem id = none ∧ st0.seen id = false) ∧
    (∀ id, (st0.row id).isSome → Ev.rd id ∈ schedW) ∧
    (∀ id pre post, schedW = pre ++ Ev.rd id :: post → Ev.wr id ∈ post) ∧
    (∀ e ∈ schedW, honest kd e = true) ∧ (run idA kd st0 schedW).unopened = 0 ∧
    (run idA kd st0 schedW).row 1 = some ⟨1, ⟨2, 1, 10, 3⟩⟩ ∧ (run idA kd st0 schedW).row 2 = some ⟨0, ⟨2, 2, 21, 2⟩⟩ ∧
    (run idA kd st0 schedW).row 3 = some ⟨0, ⟨2, 3, 30, 4⟩⟩ := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun id h => ?_, fun id pre post h => ?_, by decide, ?_, ?_, ?_, ?_⟩
  · simp only [st0, row0] at h; split_ifs at h with h1 h2 <;> simp_all [schedW]
  · -- the reads are at positions 0 and 1; each is followed by its write
    rcases pre with _ | ⟨x, pre⟩
    · simp [schedW] at h; obtain ⟨rfl, rfl⟩ := h; simp
    rcases pre with _ | ⟨y, pre⟩
    · simp [schedW] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · exfalso
      have hl := congrArg List.length h
      simp [schedW] at h hl
      obtain ⟨-, -, h⟩ := h
      have : Ev.rd id ∈ [Ev.setCols 1 1, Ev.put 2 0 21 2, Ev.wr 1, Ev.wr 2, Ev.put 3 0 30 2] := by
        rw [h]; simp
      simp at this
  all_goals simp [run, step, st0, row0, kd, schedW, upd, rwOpen, Cfg.keys, idA]

/-- `moved_witness`: the seal of row 1 (previous key) opens at row 1 and not at row 2 after a move. -/
theorem moved_witness :
    view idA kd st0 1 = some (0, some 10) ∧ view idA kd (run idA kd st0 [.move 1 2]) 2 = some (0, none) := by
  simp [view, run, step, st0, row0, kd, upd, openK, Cfg.keys, idA]

/-- `dump_witness`: `dump_opens_nothing`'s hypotheses hold of the runbook's state and schedule: every seal of `st0` is
under a key of the deploy and every write of `schedW` seals under one. -/
theorem dump_witness : Under kd st0 ∧ (∀ e ∈ schedW, deployOnly kd e = true) := by
  refine ⟨fun id r h => ?_, by decide⟩
  simp only [st0, row0] at h
  split_ifs at h
  · cases h; simp [kd, Cfg.keys]
  · cases h; simp [kd, Cfg.keys]

/-- The text of an id (unary: injective). -/
def eidU (n : Nat) : List Char := List.replicate n 'u'

/-- Two fields of one record: resource `t`, fields `s` and `d`, record 1. -/
def aSecret : Addr Nat := ⟨['t'], ['s'], 1⟩
def aSeed : Addr Nat := ⟨['t'], ['d'], 1⟩

def stE : St (Addr Nat) (List Char) where
  row := fun _ => none

/-- `enc_moved_witness`: under z0's AAD, a value written at one field of a record and copied to another field of the
same record opens at its own address and is refused at the other. -/
theorem enc_moved_witness :
    view (enc eidU) kd (run (enc eidU) kd stE [.put aSecret 0 10 2]) aSecret = some (0, some 10) ∧
    view (enc eidU) kd (run (enc eidU) kd stE [.put aSecret 0 10 2, .move aSecret aSeed]) aSeed = some (0, none) := by
  decide

/-! ## Controls -/

/-- **Control `rewrap_no_aad_launders`.** A rewrap that opens without the row's AAD re-seals a row moved from 1 to 2
under row 2's AAD: the app then reads row 1's secret at row 2 (the design reports it instead, `moved_row_refused`). -/
theorem rewrap_no_aad_launders :
    let k : Cfg := { kd with aadCheck := false }
    view idA k (run idA k st0 [.move 1 2, .rd 2, .wr 2]) 2 = some (0, some 10) ∧
    (run idA k st0 [.move 1 2, .rd 2, .wr 2]).unopened = 0 := by
  simp [view, run, step, st0, row0, kd, upd, openK, rwOpen, Cfg.keys, idA]

/-- **Control `rewrap_unconditional_mixes`.** A rewrap whose update is not conditional writes the old secret back over
a write that ran between its read and its write: the row holds the new cols and the OLD secret, unlike the same
schedule without the rewrap. -/
theorem rewrap_unconditional_mixes :
    let k : Cfg := { kd with cond := false }
    view idA k (run idA k st0 [.rd 2, .put 2 5 21 2, .wr 2]) 2 = some (5, some 20) ∧
    view idA k (run idA k st0 (dropRw [.rd 2, .put 2 5 21 2, .wr 2])) 2 = some (5, some 21) := by
  simp [view, run, step, st0, row0, kd, upd, openK, rwOpen, Cfg.keys, dropRw, isRw, idA]

/-- The schedule of `old_writer_breaks_complete`. -/
def schedOld : List (Ev Nat) := [.rd 1, .wr 1, .rd 2, .put 2 0 21 1, .wr 2]

theorem st0_some {id : Nat} (h : (st0.row id).isSome) : id = 1 ∨ id = 2 := by
  simp only [st0, row0] at h; split_ifs at h with h1 h2 <;> simp_all

/-- **Control `old_writer_breaks_complete`.** An instance still sealing under the old key (1) writes row 2 between the
rewrap's read and write: every row was read (`hread`), every read closed (`hclose`), the rewrap reports 0, and only
`honest` fails; row 2 does not open under the current key alone. -/
theorem old_writer_breaks_complete :
    (∀ id, (st0.row id).isSome → Ev.rd id ∈ schedOld) ∧
    (∀ id pre post, schedOld = pre ++ Ev.rd id :: post → Ev.wr id ∈ post) ∧
    ¬ (∀ e ∈ schedOld, honest kd e = true) ∧
    (run idA kd st0 schedOld).unopened = 0 ∧ (run idA kd st0 schedOld).row 2 = some ⟨0, ⟨1, 2, 21, 3⟩⟩ ∧
    openK idA [kd.cur] 2 ⟨1, 2, 21, 3⟩ = none := by
  refine ⟨fun id h => ?_, fun id pre post h => closesB_sound pre id post (by rw [← h]; decide), by decide, ?_⟩
  · rcases st0_some h with rfl | rfl <;> decide
  · simp [run, step, st0, row0, kd, upd, rwOpen, openK, Cfg.keys, idA, schedOld]

/-- The schedule of `rewrap_skips_cell_leaks`: row 1 only. -/
def schedSkip : List (Ev Nat) := [.rd 1, .wr 1]

/-- **Control `rewrap_skips_cell_leaks`.** A rewrap that visits row 1 only (a second path, or a field it does not list):
every writer is honest, every read is closed, it reports 0, and only `hread` fails (row 2 is present and not read); yet
row 2 is still under the old key: a leaked old key (1) opens it, and dropping the old key makes the app read row 2 as
refused where it read 20. -/
theorem rewrap_skips_cell_leaks :
    (∀ e ∈ schedSkip, honest kd e = true) ∧
    (∀ id pre post, schedSkip = pre ++ Ev.rd id :: post → Ev.wr id ∈ post) ∧
    (st0.row 2).isSome ∧ Ev.rd 2 ∉ schedSkip ∧
    (run idA kd st0 schedSkip).unopened = 0 ∧
    ((run idA kd st0 schedSkip).row 2).bind (fun r => openK idA [1] 2 r.blob) = some 20 ∧
    view idA kd (run idA kd st0 schedSkip) 2 = some (0, some 20) ∧
    view idA { kd with prev := [] } (run idA kd st0 schedSkip) 2 = some (0, none) := by
  refine ⟨by decide, fun id pre post h => closesB_sound pre id post (by rw [← h]; decide), by decide, by decide, ?_⟩
  simp [view, run, step, st0, row0, kd, upd, rwOpen, openK, Cfg.keys, idA, schedSkip]

/-- The join with no separator. -/
def encCat {I : Type} (eid : I → List Char) (a : Addr I) : List Char := a.res ++ a.field ++ eid a.id

/-- Resource `ab` field `c`, and resource `a` field `bc`, record 1. -/
def aCat1 : Addr Nat := ⟨['a', 'b'], ['c'], 1⟩
def aCat2 : Addr Nat := ⟨['a'], ['b', 'c'], 1⟩

/-- **Control `concat_aad_collides`.** An AAD that joins resource, field and id with no separator: two different
addresses whose names hold no NUL share one AAD, and a value copied from one to the other opens there (z0's `enc`
refuses it, `enc_inj`). -/
theorem concat_aad_collides :
    aCat1 ≠ aCat2 ∧ Named aCat1 ∧ Named aCat2 ∧ encCat eidU aCat1 = encCat eidU aCat2 ∧
    view (encCat eidU) kd (run (encCat eidU) kd stE [.put aCat1 0 10 2, .move aCat1 aCat2]) aCat2 =
      some (0, some 10) ∧
    view (enc eidU) kd (run (enc eidU) kd stE [.put aCat1 0 10 2, .move aCat1 aCat2]) aCat2 = some (0, none) := by
  decide

/-- Resource `a NUL b` field `c`, and resource `a` field `b NUL c`, record 1. -/
def aNul1 : Addr Nat := ⟨['a', nul, 'b'], ['c'], 1⟩
def aNul2 : Addr Nat := ⟨['a'], ['b', nul, 'c'], 1⟩

/-- **Control `nul_name_collides`.** A NUL inside a name (`Named` fails): two different addresses share one `enc`, and a
value copied from one to the other opens there. -/
theorem nul_name_collides :
    aNul1 ≠ aNul2 ∧ ¬ Named aNul1 ∧ enc eidU aNul1 = enc eidU aNul2 ∧
    view (enc eidU) kd (run (enc eidU) kd stE [.put aNul1 0 10 2, .move aNul1 aNul2]) aNul2 = some (0, some 10) := by
  decide

/-- An id text that is not injective: every id has the empty text. -/
def eidNone (_ : Nat) : List Char := []

/-- **Control `id_text_collides`.** With an id text that is not injective, records 1 and 2 of one field share one
`enc`, and a value copied from record 1 to record 2 opens there. -/
theorem id_text_collides :
    aSecret ≠ { aSecret with id := 2 } ∧ enc eidNone aSecret = enc eidNone { aSecret with id := 2 } ∧
    view (enc eidNone) kd (run (enc eidNone) kd stE [.put aSecret 0 10 2, .move aSecret { aSecret with id := 2 }])
      { aSecret with id := 2 } = some (0, some 10) := by
  decide

/-- **Control `kek_in_db_opens`.** A reader at rest that holds the current key (a KEK kept as a setting or a row is in
every dump of the database) opens the values the rewrap sealed: `dump_opens_nothing`'s hypothesis that the reader holds
no key of the deploy is what keeping the KEK out of the database buys. -/
theorem kek_in_db_opens :
    ((run idA kd st0 [.rd 1, .wr 1]).row 1).bind (fun r => openK idA [kd.cur] 1 r.blob) = some 10 := by
  simp [run, step, st0, row0, kd, upd, rwOpen, openK, Cfg.keys, idA]

/-! ## No KEK: fail closed -/

/-- A stored Secret column: a seal, or (the weak design only) the plain text. -/
inductive Cell (B : Type) where
  | sealed (b : Blob B)
  | plain (p : Nat)

/-- What a reader at rest who holds the keys `K` reads of a cell, whatever AAD it tries. -/
def atRest {B : Type} (K : List Key) : Cell B → Option Nat
  | .sealed b => if b.key ∈ K then some b.plain else none
  | .plain p => some p

/-- A write of the plain text `p` at the AAD `a` with the nonce `n` under the deploy's KEK (`none`: the app holds no
KEK). With `failClosed` (the design) a write with no KEK is refused (`none`: nothing stored); without it, the plain text
is stored. -/
def writeCell {B : Type} (failClosed : Bool) (kek : Option Key) (a : B) (n p : Nat) : Option (Cell B) :=
  match kek with
  | some k => some (.sealed ⟨k, a, p, n⟩)
  | none => if failClosed then none else some (.plain p)

/-- **no_kek_fails_closed.** In the design, a write with no KEK stores nothing, and whatever a write stores is read at
rest only by a holder of the KEK it was sealed under. -/
theorem no_kek_fails_closed {B : Type} (a : B) (n p : Nat) :
    writeCell true none a n p = none ∧
    ∀ kek (c : Cell B) (K : List Key), writeCell true kek a n p = some c → atRest K c ≠ none →
      ∃ k, kek = some k ∧ k ∈ K := by
  refine ⟨rfl, fun kek c K hw ho => ?_⟩
  cases kek with
  | none => simp [writeCell] at hw
  | some k =>
    simp only [writeCell, Option.some.injEq] at hw
    subst hw
    refine ⟨k, rfl, ?_⟩
    by_contra hk
    simp [atRest, hk] at ho

/-- **Control `no_kek_stores_plain`.** A write that, with no KEK, stores the plain text instead of refusing: a reader
at rest who holds no key reads it. -/
theorem no_kek_stores_plain : writeCell (B := Nat) false none 1 0 10 = some (.plain 10) ∧
    atRest (B := Nat) [] (.plain 10) = some 10 :=
  ⟨rfl, rfl⟩

/-! ## Owners: whose code opens a sealed value -/

section Owners

variable {R P F Prin : Type} [DecidableEq P]

/-- The start's check on the resources `sel` selects: no two different plugins list one of them in their `Schemas`.
`decl r` is the plugins that list `r` (`[]`: the app's own resource; core is one plugin of its own). -/
def OneOwnerOn (sel : R → Bool) (decl : R → List P) : Prop :=
  ∀ r, sel r = true → ∀ p ∈ decl r, ∀ q ∈ decl r, p = q

/-- The design's check: one owner for every resource, whatever its fields. -/
def OneOwner (decl : R → List P) : Prop := OneOwnerOn (fun _ => true) decl

/-- The owner of a resource: the plugin that lists it, `none` for the app's own. -/
def owner (decl : R → List P) (r : R) : Option P := (decl r).head?

/-- The code of the plugins `cs` opens the sealed values of `r` (`model.Resource.OpenedBy`): an app resource by the
app's code alone (no plugin), a plugin's resource by code of a plugin that lists it. -/
def opensBy (decl : R → List P) (cs : List P) (r : R) : Bool :=
  if decl r = [] then cs.isEmpty else cs.any fun o => decide (o ∈ decl r)

/-- **one_owner.** With the start's check, ownership is a function: the code of one owner `c` (a plugin, or `none`
for the app) opens the sealed values of `r` iff `c` is the owner of `r`. -/
theorem one_owner {decl : R → List P} (h : OneOwner decl) (r : R) (c : Option P) :
    opensBy decl c.toList r = true ↔ c = owner decl r := by
  unfold opensBy owner
  cases hd : decl r with
  | nil => cases c <;> simp
  | cons p ds =>
    have hp : ∀ q ∈ p :: ds, q = p := fun q hq => h r rfl q (hd ▸ hq) p (by simp [hd])
    cases c with
    | none => simp
    | some o =>
      simp only [Option.toList_some, reduceCtorEq, if_false, List.any_cons, List.any_nil, Bool.or_false,
        decide_eq_true_eq, List.head?_cons, Option.some.injEq]
      exact ⟨hp o, fun ho => ho ▸ List.mem_cons_self⟩

/-- Under the check, the code of all the plugins that list `s` (a Hook of `s` runs as them) opens what the code of
the owner of `s` alone opens. -/
theorem opensBy_decl {decl : R → List P} (h : OneOwner decl) (s r : R) :
    opensBy decl (decl s) r = opensBy decl (owner decl s).toList r := by
  unfold owner
  cases hd : decl s with
  | nil => rfl
  | cons p ds =>
    have hp : ∀ q ∈ p :: ds, q = p := fun q hq => h s rfl q (hd ▸ hq) p (by simp [hd])
    have hany : ((p :: ds).any fun o => decide (o ∈ decl r)) = decide (p ∈ decl r) := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      exact ⟨fun ⟨o, ho, hr⟩ => hp o ho ▸ hr, fun hr => ⟨p, List.mem_cons_self, hr⟩⟩
    simp [opensBy, hany]

/-- **hook_opens_own.** With the check, a Hook of `s` (its code is the plugins that list `s`) opens the sealed values
of `r` iff `s` and `r` have one owner. -/
theorem hook_opens_own {decl : R → List P} (h : OneOwner decl) (s r : R) :
    opensBy decl (decl s) r = true ↔ owner decl s = owner decl r := by
  rw [opensBy_decl h]; exact one_owner h r _

/-- Who a `Do` acts as: `As(p)`, `AsHandler(h)`, `AsHandlerFor(h, p)`. A handler's authority needs its handle, which
only the code of its plugin holds (`ModuleWrite.module_mark_unforgeable`). -/
inductive Auth (P Prin : Type) where
  | as (p : Prin)
  | asHandler (h : P)
  | asHandlerFor (h : P) (p : Prin)

/-- The code a Do is, the design: under `As`, the code that holds the context the Do starts from (`src`, the
plugin's code mark on that context, `none` for the app's code); under a handler's authority, that handler's. The
principal never enters it. -/
def codeOf (src : Option P) : Auth P Prin → Option P
  | .as _ => src
  | .asHandler h => some h
  | .asHandlerFor h _ => some h

/-- The weak design: `As` clears every mark of the context it is given, so its Do is the app's
code wherever it runs. -/
def codeOfCleared (src : Option P) : Auth P Prin → Option P
  | .as _ => none
  | a => codeOf src a

/-- `model.Unopened`: the record without the sealed fields of its resource. -/
def unopened (sealed : R → F → Bool) (r : R) (rec : F → Option Nat) : F → Option Nat :=
  fun f => if sealed r f then none else rec f

/-- A raw read of a record of `r` by the code `c` (a Do's `Tx.Get` and `Tx.List`, a Hook's or a Match's Reader): the
record, with its sealed fields opened only when `c` opens `r`. -/
def rawRead (decl : R → List P) (sealed : R → F → Bool) (c : Option P) (r : R) (rec : F → Option Nat) :
    F → Option Nat :=
  if opensBy decl c.toList r then rec else unopened sealed r rec

/-- **as_code_decides.** With the check, a Do of `As(p)` opens the sealed values of `r` iff the code it runs
in owns `r`, whatever the principal `p`: the owner of the code decides, never the principal it acts as. "Whatever `p`"
holds by the definition of `codeOf`; the weight is `cleared_as_leaks`. -/
theorem as_code_decides {decl : R → List P} (h : OneOwner decl) (src : Option P) (p : Prin) (r : R) :
    opensBy decl (codeOf src (.as p)).toList r = true ↔ src = owner decl r :=
  one_owner h r src

/-- **foreign_code_blind.** With the check, what code that does not own `r` reads of a record of `r` does not depend
on its sealed values: two records equal on every field that is not sealed read the same. -/
theorem foreign_code_blind {decl : R → List P} (h : OneOwner decl) (sealed : R → F → Bool) (c : Option P) (r : R)
    (hc : c ≠ owner decl r) (rec₁ rec₂ : F → Option Nat) (he : ∀ f, sealed r f = false → rec₁ f = rec₂ f) :
    rawRead decl sealed c r rec₁ = rawRead decl sealed c r rec₂ := by
  have ho : opensBy decl c.toList r = false := by
    rw [← Bool.not_eq_true, one_owner h]; exact hc
  funext f
  cases hs : sealed r f
  · simp [rawRead, ho, unopened, hs, he f hs]
  · simp [rawRead, ho, unopened, hs]

/-- **plugin_as_app_principal_refused.** With the check, a plugin's code that acts as any principal `p` (the app's
owner included) through `As(p)` opens no sealed value of the app's own resource, and what it reads of one does not
depend on its sealed values. -/
theorem plugin_as_app_principal_refused {decl : R → List P} (h : OneOwner decl) (sealed : R → F → Bool) (a : P)
    (p : Prin) (r : R) (happ : decl r = []) (rec₁ rec₂ : F → Option Nat)
    (he : ∀ f, sealed r f = false → rec₁ f = rec₂ f) :
    opensBy decl (codeOf (some a) (.as p)).toList r = false ∧
      rawRead decl sealed (codeOf (some a) (.as p)) r rec₁ = rawRead decl sealed (codeOf (some a) (.as p)) r rec₂ := by
  have hc : codeOf (some a) (Auth.as p) ≠ owner decl r := by simp [codeOf, owner, happ]
  exact ⟨by rw [← Bool.not_eq_true, one_owner h]; exact hc, foreign_code_blind h sealed _ r hc rec₁ rec₂ he⟩

/-! ### Witnesses and controls of the owners -/

/-- Resources: 0 is listed by the plugins 10 and 11, 1 by 10, 2 by 11, every other is the app's. -/
def declX : Nat → List Nat
  | 0 => [10, 11]
  | 1 => [10]
  | 2 => [11]
  | _ => []

/-- 0 has no sealed field, every other resource has one. -/
def sealedX : Nat → Bool
  | 0 => false
  | _ => true

/-- One owner each: the app's 3, the plugin 10's 1 and the plugin 11's 2. -/
def declW : Nat → List Nat
  | 1 => [10]
  | 2 => [11]
  | _ => []

/-- Field 0 is sealed, field 1 is not, on every resource. -/
def sealedW (_ : Nat) (f : Nat) : Bool := f == 0

/-- Two records that differ only in the sealed field. -/
def recS (v : Nat) (f : Nat) : Option Nat := if f = 0 then some v else some 1

theorem declW_one : OneOwner declW := by
  intro r _ p hp q hq
  match r with
  | 1 | 2 => simp_all [declW]
  | 0 | n + 3 => simp [declW] at hp

/-- **Witness `owners_read_witness`.** Every hypothesis holds and the laws do not close everything: the app's Do of
`As(p)` reads the sealed value of its own resource 3, the plugin 10's Do of `As(p)` reads that of its resource 1, and
the plugin 10's Do of `As(p)` on the app's 3 reads the record without it (field 1 kept). -/
theorem owners_read_witness (p : Nat) :
    OneOwner declW ∧
    rawRead declW sealedW (codeOf none (.as p)) 3 (recS 7) 0 = some 7 ∧
    rawRead declW sealedW (codeOf (some 10) (.as p)) 1 (recS 7) 0 = some 7 ∧
    rawRead declW sealedW (codeOf (some 10) (.as p)) 3 (recS 7) 0 = none ∧
    rawRead declW sealedW (codeOf (some 10) (.as p)) 3 (recS 7) 1 = some 1 := by
  refine ⟨declW_one, ?_, ?_, ?_, ?_⟩ <;> simp [rawRead, codeOf, opensBy, declW, sealedW, recS, unopened]

/-- **Control `cleared_as_leaks`.** With `As` clearing the code mark, the plugin 10's code acting
as any principal reads the sealed value of the app's resource 3: two records that differ only there read differently,
the leak `plugin_as_app_principal_refused` rules out. The check holds, so the leak is the clearing alone. -/
theorem cleared_as_leaks (p : Nat) :
    OneOwner declW ∧
    rawRead declW sealedW (codeOfCleared (some 10) (.as p)) 3 (recS 7) ≠
      rawRead declW sealedW (codeOfCleared (some 10) (.as p)) 3 (recS 8) := by
  refine ⟨declW_one, fun he => ?_⟩
  have := congrFun he 0
  simp [rawRead, codeOfCleared, opensBy, declW, sealedW, recS] at this

/-- **Control `sealed_only_check_hook_mixes`.** A check on the resources with a sealed field alone passes resource 0
(no sealed field, listed by the plugins 10 and 11), and then: the code of 10 and the code of 11 both open 0 (two
owners), and a Hook of 0 opens the sealed values of 1 (10's alone) and of 2 (11's alone): one piece of code opens the
Secrets of two owners. The check must hold for every resource. -/
theorem sealed_only_check_hook_mixes :
    OneOwnerOn sealedX declX ∧ ¬ OneOwner declX ∧
    opensBy declX [10] 0 = true ∧ opensBy declX [11] 0 = true ∧
    opensBy declX (declX 0) 1 = true ∧ opensBy declX (declX 0) 2 = true := by
  refine ⟨?_, fun h => ?_, by decide, by decide, by decide, by decide⟩
  · intro r hr p hp q hq
    match r with
    | 0 => simp [sealedX] at hr
    | 1 | 2 => simp_all [declX]
    | n + 3 => simp [declX] at hp
  · exact absurd (h 0 rfl 10 (by simp [declX]) 11 (by simp [declX])) (by decide)

end Owners

end Z0laws.Sealed

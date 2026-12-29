import Z0laws.Origin

/-!
# Duties at the database

Origin.St projects authority. Rule keys include schedule tasks, owner history,
installation and platform bindings. Approval keys are generated from the stored
resource. Votes name requests. Keys include table and target. Moving a row
removes OLD and inserts NEW. Soft deletion is a value. The database and trusted
decoder supply both keys. Books hold the rest, including request input.
Neither an event nor a saved answer authorises anything.

Check these premises as the real logins.
* The installer owns public and the closed set, its view and functions. Release
  DDL alone defines them. Sql.ddl models a migration by a version number.
  It cannot introduce triggers, functions or cascades. Inspect dependencies,
  defaults, casts, indexes, statistics, views, triggers, sequences and policies.
  Try COPY, TRUNCATE, ALTER, DROP, grants, REFERENCES and a foreign key with
  CASCADE. Reject every crossing in either direction, even without cascade.
  Check PUBLIC, defaults, inherited rights, SET ROLE, superuser, BYPASSRLS,
  database ownership and column grants. Neither runtime owns objects or roles.
  The migrator owns the rest. Check CREATE on the schema and database,
  EXECUTE on z0_audit() and no rights on closed tables except audits below.
* Set search_path to pg_catalog alone on control and installer connections.
  Qualify each public table. Name closed tables alone, even for SELECT and
  planning. Try temp shadows and overloaded functions and operators on reuse.
  Probe Host.Pool, Tx.SQL, hooks, handlers and plugin starts on business only.
  Reject custom OwnerResolve. At save and preflight, a rule about rules may list
  only what business cannot write. Apply the same limit to the Match reader in
  a control write. Allow decisions, flows, their versions, tasks and the requests
  and votes about them. Try runs, steps, waits, scans and votes on business requests.
* Check decisions, decision_versions, flows, flow_versions and flow_tasks for
  control writes alone. Test INSERT on z0_owner, z0_known and z0_platform_flows,
  UPDATE only of z0_owner.ids, and read-only z0_installation. On closed flow_runs,
  flow_steps, flow_waits and flow_scans business writes all rows. Control reads
  and updates only flow_runs.input and flow_scans. Compare actual columns.
* On approval_requests and approvals check USING and WITH CHECK against locked
  OLD and NEW, including tombstones, upsert, cancel, restore and reparent.
  Verify both ends of the vote foreign key, approvals.approval_request_id
  and approval_requests.id. Generate control from resource
  (decision, decision_version, flow, flow_version, flow_task, approval_request,
  approval, empty or NULL). Test missing requests, unique immutable ids, no reuse.
  Try setting input as business on requests of both kinds. Only its own may change.
  Control may write every request and vote. Check the target and cited request
  again inside the chosen transaction. Refuse disagreement and mixed batches
  before effects, dry runs too. Test actor, origin and judgment as in Origin.
* On audits test z0_audit() as SECURITY INVOKER on a catalogue path. As the
  migrator, change a business row with its trigger enabled. Verify the entry,
  then mask its changes. For both business and migrator check INSERT and
  UPDATE (changes) only for resources outside the closed set. Test row security
  with USING on OLD and WITH CHECK on NEW. Try forged trigger arguments,
  inserting or masking a closed entry, changing resource and DELETE. Verify
  closed entries stay intact. Control can also delete for retention.
  The only SECURITY DEFINER is z0_mask(ids). Try arbitrary ids of either kind
  and repeated calls. Verify only input is masked and no masked input matches.
* Check z0_idempotency USING and WITH CHECK as both writers. Plant the same key
  on the other side and require reuse refusal. Test own retention and rewrap.
  On z0_outbox and its view test insert by both, delivery columns and deletion
  by business. No event mark. Retention leaves rules, requests about rules and
  their votes. Check a serial order, nested rollback, retries and no early effects.
* Enroll last as installer. Verify marker, rights and one database with both
  logins. Stop on read error or a mismatch between marker and control address.
  With neither, warn and run single. Read owner history on control first. For a fresh set commit people on
  business under shipped tables. Hold in id order FOR UPDATE on business at
  READ COMMITTED while control declares at SERIALIZABLE, z0_owner first.
  At lock and just before commit ask on the held connection. Refuse disabled
  accounts, non-people and unverified accounts with credentials.
  Retry from history on connection loss. Refusal writes no new z0_owner row
  and can leave an unverified person without credentials. See Kinds.Hold.
* Outside these laws, whoever writes sign-in data can act as an owner. Both
  business and the migrator can make such a session. A request in it counts
  as a request from outside. Identity is trusted. Also outside are code with
  both credentials, the verifier, the owner's page and whoever deploys.
  Business can lock shared tables, void requests, forge or drop events, delay
  delivery, skip or repeat scheduled work and write business entries of the trail.
-/

namespace Z0laws.Duties

open Origin

inductive Duty | installer | migrator | control | business
deriving DecidableEq

def ordinary (d : Duty) : Bool := d == .business || d == .migrator

inductive Ledger | run | step | wait | scan
deriving DecidableEq

structure Event where
  body : Nat
  delivery : Nat
deriving DecidableEq

structure Answer where
  control : Bool
  value : Nat
deriving DecidableEq

structure Books where
  payload : Nat → Option Nat := fun _ => none
  flow : Ledger → Nat → Option Nat := fun _ _ => none
  runInput : Nat → Option Nat := fun _ => none
  events : Nat → Option Event := fun _ => none
  answers : Nat → Option Answer := fun _ => none
  trail : Bool → Nat → Option Nat := fun _ _ => none
  schema : Nat := 0

structure Store where
  db : St
  books : Books := {}

/-- A control switches on just one extra route. -/
structure Gap where
  writer : Bool := false
  membership : Bool := false
  owner : Option Obj := none
  trigger : Bool := false
  path : Bool := false
  builderRead : Bool := false
  crossing : Bool := false
  definer : Bool := false
  readAll : Bool := false
  openList : Bool := false
  openReader : Bool := false
  callback : Bool := false
  trustLabel : Bool := false
  skipOld : Bool := false
  skipNew : Bool := false
  skipInput : Bool := false
  mixed : Bool := false
  ignoreError : Bool := false

/-- A stored key comes from OLD, a new one from the decoded NEW target.
An absent OLD means insert. Missing NEW means decoding failed, even on delete
(a delete has a known key and a null value). -/
structure Edit where
  old : Option Obj
  next : Option Wr
  label : Bool := false

def readRow (s : St) (o : Obj) : Option Nat :=
  (if isCtl s.ctl o then s.ctl else s.data) o

def removed (old : Option Obj) (w : Wr) : List Wr :=
  match old with
  | some o => if o = w.obj then [] else [⟨o, none⟩]
  | none => []

def builder : Obj → Bool
  | .record _ => true
  | _ => false

/-- Compare the two sides before applying either write. A vote's parent
must exist. A physical request delete is excluded by Origin.there. -/
def permit (g : Gap) (d : Duty) (s : St) (e : Edit) (w : Wr) : Bool :=
  let side := fun o => if g.trustLabel then e.label else isCtl s.ctl o
  let oldOK := e.old.all fun o => (readRow s o).isSome && (g.skipOld || !side o)
  let newOK := g.skipNew || !side w.obj
  let owns := d == .migrator && g.owner == some w.obj && e.old.all (· == w.obj)
  let privileged := (d == .control || d == .installer) && !builder w.obj && e.old.all (fun o => !builder o)
  let localWrite := d == .business || (d == .migrator && builder w.obj && e.old.all builder)
  there s w && (removed e.old w).all (there s) &&
    (privileged || (g.writer && d == .business) || owns || (oldOK && newOK && localWrite))

def edit (g : Gap) (d : Duty) (s : St) (e : Edit) : Option St := do
  let w ← e.next
  guard (permit g d s e w)
  return put ((removed e.old w).foldl put s) w

def fits (s : Store) (q input : Nat) : Bool :=
  (s.db.ctl (.ask true q)).isSome && s.books.payload q == some input

def replayAnswer (g : Gap) (d : Duty) (b : Books) (i : Nat) : Option Nat := do
  let a ← b.answers i
  guard (d == .business || d == .control)
  guard (g.readAll || a.control == (d == .control))
  return a.value

inductive Book
  | mask (id : Nat)
  | requestInput (id value : Nat)
  | flow (table : Ledger) (id : Nat) (value : Option Nat)
  | input (id : Nat) (v : Option Nat)
  | insert (id : Nat) (e : Event)
  | delivery (id value : Nat)
  | delete (id : Nat)
  | answer (id value : Nat)
  | expire (id : Nat)
  | audit (closed : Bool) (id changes : Nat)
  | prune (closed : Bool) (id : Nat)
deriving DecidableEq

/-- A key collision on a result is refused even when the row is invisible. -/
private def post (g : Gap) (d : Duty) (db : St) (b : Books) : Book → Option Books
  | .requestInput i v =>
    let control := (db.ctl (.ask true i)).isSome
    if (control || (db.data (.ask false i)).isSome) && (!control || d == .control || g.skipInput) then
      some { b with payload := Function.update b.payload i (some v) }
    else none
  | .mask i => some { b with payload := Function.update b.payload i none }
  | .input i v => if (b.flow .run i).isSome then
      some { b with runInput := Function.update b.runInput i v } else none
  | .flow k i v => if d == .business || (k == .scan && (b.flow .scan i).isSome && v.isSome) then
      some { b with flow := Function.update b.flow k (Function.update (b.flow k) i v) } else none
  | .insert i e => if b.events i = none then
      some { b with events := Function.update b.events i (some e) } else none
  | .delivery i v => if d == .business then
      some { b with events := Function.update b.events i ((b.events i).map fun e => { e with delivery := v }) }
    else none
  | .delete i => if d == .business then some { b with events := Function.update b.events i none } else none
  | .answer i v => if b.answers i = none then
      some { b with answers := Function.update b.answers i (some ⟨d == .control, v⟩) } else none
  | .expire i => if (replayAnswer g d b i).isSome then
      some { b with answers := Function.update b.answers i none } else none
  | .audit closed i v => if !closed || d == .control || g.definer then
      some { b with trail := Function.update b.trail closed (Function.update (b.trail closed) i (some v)) }
    else none
  | .prune closed i => if d == .control then
      some { b with trail := Function.update b.trail closed (Function.update (b.trail closed) i none) }
    else none

/-- The audit key includes the resource. An audit writes the changes column,
either on insert or in place. Even a forged trigger argument asking for a
closed entry runs with the writer's rights. -/
def book (g : Gap) (d : Duty) (db : St) (b : Books) (op : Book) : Option Books :=
  match d, op with
  | .business, _ | .control, _ | .migrator, .audit .. => post g d db b op
  | _, _ => none

inductive Sql
  | write (e : Edit)
  | keep (b : Book)
  | ddl (version : Nat)
  | fail
  | seq (first rest : Sql)
  | nested (body : Sql)
  | setRole (body : Sql)

def sql (g : Gap) (d : Duty) (s : Store) : Sql → Option Store
  | .write e => (edit g d s.db e).map fun db => { s with db }
  | .keep b => (book g d s.db s.books b).map fun books => { s with books }
  | .ddl n => if d = .migrator then some { s with books.schema := n } else none
  | .fail => none
  | .seq x y => (sql g d s x).bind fun t => sql g d t y
  | .nested x => sql g d s x
  | .setRole x => if g.membership then sql g .control s x else none

/-- The site where an application might get the control connection. -/
inductive Site | trigger | search | callback | builderRead | crossing
deriving DecidableEq

structure Program where
  site : Site
  body : Sql

def exposed (g : Gap) : Site → Bool
  | .trigger => g.trigger
  | .search => g.path
  | .callback => g.callback
  | .builderRead => g.builderRead
  | .crossing => g.crossing

structure Action where
  write : Wr
  cited : Option (Nat × Nat) := none
deriving DecidableEq

def Action.known (s : Store) (a : Action) : Bool :=
  there s.db a.write && a.cited.all fun (q, input) =>
    if (s.db.ctl (.ask true q)).isSome then fits s q input
    else (s.db.data (.ask false q)).isSome && s.books.payload q == some input

def Action.control (s : St) (a : Action) : Bool :=
  isCtl s.ctl a.write.obj || a.cited.any fun (q, _) => (s.ctl (.ask true q)).isSome

def plain (w : Wr) : Action := { write := w }

inductive Work
  | install (key : Nat) (value : Option Nat)
  | start (owners : Nat)
  | request (actor : Nat) (writes : List Action) (dry : Bool)
  | program (body : Sql)

structure Tx where
  login : Duty
  work : Work

/-- The selected login is fixed before entry. Reject a mismatch in the
transaction, before entering the evaluator. -/
def ready (g : Gap) (s : Store) (d : Duty) : Work → Bool
  | .install .. => d == .installer
  | .start .. => d == .control
  | .program .. => ordinary d
  | .request _ ws _ =>
      ws.all (Action.known s) &&
        ((d == .control && (g.mixed || ws.all (Action.control s.db))) ||
         (d == .business && ws.all fun w => !w.control s.db))

structure Engine where
  platform : Plat
  mods : List Nat := []
  depth : Nat
  program : Program
  lists : Wr → List Obj := fun _ => []

/-- A refusal may have executed a callback. Keep that observation on abort. -/
structure Result where
  state : Store
  ok : Bool := false
  entered : Bool := false
  ran : Option Duty := none

def finish (s : Store) (r : Option Store) (ran : Option Duty) (dry := false) : Result :=
  ⟨if dry then s else r.getD s, r.isSome, true, ran⟩

/-- Dependencies of rules about rules are checked at save and preflight.
Lists and the reader see only control objects. Business can write some
closed tables, including votes on business requests. They cannot supply a list. -/
def policy (g : Gap) (E : Engine) : Plat :=
  { E.platform with
    may := fun s a w =>
      (g.openList || (E.lists w).all (isCtl s.ctl)) &&
        E.platform.may (if g.openReader then s else { s with data := fun _ => none }) a w
    side := fun _ _ => [] }

/-- TRUE BY CONSTRUCTION in policy. Judgment sees only the control projection. -/
theorem closed_judgment (E : Engine) (s t : Store) (same : s.db.ctl = t.db.ctl)
    (a : Nat) (w : Wr) :
    (policy {} E).may s.db a w = (policy {} E).may t.db a w := by
  simp [policy, same]

/-- TRUE BY CONSTRUCTION in policy. Every listed object passes isCtl. -/
theorem closed_lists (E : Engine) (s : St) (a : Nat) (w : Wr)
    (h : (policy {} E).may s a w = true) : ∀ o ∈ E.lists w, isCtl s.ctl o = true := by
  simp only [policy, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1

/-- Control never names a builder's record, including below an outer write. -/
def trusted (E : Engine) : Build :=
  { mods := E.mods, adm := fun _ w => !builder w.obj }

def invoke (g : Gap) (E : Engine) (d : Duty) (s t : Store) (dry : Bool) : Result :=
  if exposed g E.program.site then
    let role := if E.program.site == .crossing then Duty.migrator else d
    finish s (sql g role t E.program.body) (some role) dry
  else finish s (some t) none dry

def core (g : Gap) (E : Engine) (s : Store) (ev : Ev) (dry : Bool) : Result :=
  let r := Origin.commit {} (policy g E) (trusted E) E.depth s.db ev
  let t := { s with db := r.2 }
  if !r.1 then finish s none none
  else invoke g E .control s t dry

def businessBatch (g : Gap) (P : Plat) (a : Nat) : Store → List Wr → Option Store
  | s, [] => some s
  | s, w :: ws => if P.may s.db a w then
      (sql g .business s (.write ⟨none, some w, false⟩)).bind fun t => businessBatch g P a t ws
    else none

def commit (g : Gap) (E : Engine) (s : Store) (x : Tx) : Result :=
  if ready g s x.login x.work then
    match x.work with
    | .install k v => invoke g E .installer s { s with db := put s.db ⟨.rule k, v⟩ } false
    | .start a => core g E s (.start a) false
    | .request a ws dry =>
      if x.login = .control then core g E s (.req a (ws.map Action.write)) dry
      else finish s (businessBatch g E.platform a s (ws.map Action.write)) none dry
    | .program q => finish s (sql g x.login s q) (some x.login)
  else { state := s }

inductive Source
  | install (k : Nat) (v : Option Nat)
  | engine (c : Cause)
deriving DecidableEq

/-- Only successful, committed inputs contribute to the explanation. -/
def log (E : Engine) (x : Tx) (ok : Bool) : List Source :=
  if ok then match x.work with
    | .install k v => [.install k v]
    | .start a => [.engine (.start a E.mods)]
    | .request a ws dry => if x.login = .control ∧ dry = false then [.engine (.req a (ws.map Action.write))] else []
    | _ => []
  else []

def act (E : Engine) (c : Tab) : Source → Tab
  | .install k v => Function.update c (.rule k) v
  | .engine e => e.act (policy {} E) E.depth c

def run (g : Gap) (E : Engine) : Store → List Tx → Store × List Source
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := commit g E s x
    let tail := run g E r.state xs
    (tail.1, log E x r.ok ++ tail.2)

inductive Marker | absent | enrolled | unreadable
deriving DecidableEq
inductive Mode | single | dual | stop
deriving DecidableEq

def mode (g : Gap) (m : Marker) (business control : Bool) : Mode :=
  if !business then .stop
  else if m == .unreadable && !g.ignoreError then .stop
  else if m == .enrolled then if control then .dual else .stop
  else if control then .stop else .single

/-! ## Laws -/

/-- "A shared row belongs by its stored target and its proposed one, never by a label the caller sends."
Here for raw writes by either business login. -/
theorem targets (d : Duty) (hd : ordinary d = true) (s t : St) (e : Edit)
    (h : edit {} d s e = some t) :
    (∀ o, e.old = some o → readRow s o ≠ none ∧ isCtl s.ctl o = false) ∧
    ∃ w, e.next = some w ∧ there s w = true ∧ isCtl s.ctl w.obj = false ∧
      (removed e.old w).all (there s) = true ∧ t = put ((removed e.old w).foldl put s) w := by
  have hn : d ≠ .control := by intro he; subst d; cases hd
  have ni : d ≠ .installer := by intro he; subst d; cases hd
  rcases e with ⟨old, _ | w, label⟩
  · simp [edit] at h
  · cases old <;> simp [edit, guard, permit, hn, ni] at h ⊢ <;> grind

theorem label_ignored (d : Duty) (s : St) (e : Edit) (b : Bool) :
    edit {} d s { e with label := b } = edit {} d s e := by
  rfl

private theorem delete_keeps_targets (s : St) (o : Obj) (w : Wr)
    (h : there s ⟨o, none⟩ = true) : there (put s ⟨o, none⟩) w = there s w := by
  obtain ⟨obj, v⟩ := w
  unfold put
  split <;> cases o <;> cases obj <;> simp [there, Function.update] at h ⊢ <;> split <;> rfl

theorem edit_safe (d : Duty) (hd : ordinary d = true) (s t : St) (e : Edit)
    (h : edit {} d s e = some t) :
    t.ctl = s.ctl ∧ (Named s → Named t) := by
  obtain ⟨ho, w, _, hw, hc, hr, rfl⟩ := targets d hd s t e h
  let u := (removed e.old w).foldl put s
  have pre : u.ctl = s.ctl ∧ there u w = true ∧ (Named s → Named u) := by
    unfold u
    cases he : e.old with
    | none => exact ⟨rfl, hw, id⟩
    | some o =>
      rw [he] at hr
      by_cases eq : o = w.obj
      · simp [removed, eq, hw]
      · simp only [removed, eq, ite_false, List.foldl_cons, List.foldl_nil, List.all_cons,
          List.all_nil, Bool.and_true] at hr ⊢
        exact ⟨by simp [put, (ho o he).2], (delete_keeps_targets s o w hr).trans hw,
          put_named s _ hr⟩
  change (put u w).ctl = _ ∧ _
  exact ⟨by simp [put, pre.1, hc], fun hs => put_named u w pre.2.1 (pre.2.2 hs)⟩

structure Keeps (s t : Store) : Prop where
  rules : t.db.ctl = s.db.ctl
  named : Named s.db → Named t.db
  payload : ∀ i v, (s.db.ctl (.ask true i)).isSome = true →
    t.books.payload i = some v → s.books.payload i = some v
  trail : t.books.trail true = s.books.trail true
  answers : ∀ i, replayAnswer {} .control t.books i = replayAnswer {} .control s.books i

theorem Keeps.refl (s : Store) : Keeps s s := ⟨rfl, id, fun _ _ _ => id, rfl, fun _ => rfl⟩

theorem Keeps.trans {s u t : Store} (h : Keeps s u) (k : Keeps u t) : Keeps s t :=
  ⟨k.rules.trans h.rules, k.named ∘ h.named, fun i v hc =>
    h.payload i v hc ∘ k.payload i v (by rw [h.rules]; exact hc),
    k.trail.trans h.trail, fun i => (k.answers i).trans (h.answers i)⟩

/-- "Let the migrator insert into the trail for a resource that is not closed,
and mask its `changes`, by the rule that business has, and nothing else of the books." -/
theorem migrator_books (db : St) (b t : Books) (op : Book) :
    book {} .migrator db b op = some t ↔
      (∃ i v, op = .audit false i v) ∧ book {} .business db b op = some t := by
  cases op with
  | audit c i v => cases c <;> simp [book, post]
  | _ => simp [book]

private theorem book_safe (s : Store) (b : Book) (t : Books)
    (h : book {} .business s.db s.books b = some t) : Keeps s { s with books := t } := by
  cases b with
  | requestInput j v =>
    simp only [book, post] at h
    split at h
    · rename_i allowed
      cases h
      refine ⟨rfl, id, ?_, rfl, fun _ => rfl⟩
      intro i w hc
      have ne : i ≠ j := by
        rintro rfl
        simp [hc] at allowed
      simp [Function.update, ne]
    · contradiction
  | mask j =>
    cases h
    refine ⟨rfl, id, ?_, rfl, fun _ => rfl⟩
    intro i v _
    by_cases e : i = j <;> simp [Function.update, e]
  | answer j v =>
    simp only [book, post, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨empty, rfl⟩ := h
    refine ⟨rfl, id, fun _ _ _ => id, rfl, ?_⟩
    intro i
    by_cases e : i = j <;> simp [replayAnswer, Function.update, e, empty, guard]
  | expire j =>
    simp only [book, post, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨visible, rfl⟩ := h
    refine ⟨rfl, id, fun _ _ _ => id, rfl, ?_⟩
    intro i
    by_cases e : i = j
    · subst i
      cases row : s.books.answers j with
      | none => simp [replayAnswer, row]
      | some a =>
        cases side : a.control <;> simp [replayAnswer, row, side, guard] at visible ⊢
    · simp [replayAnswer, Function.update, e]
  | audit c i v =>
    cases c <;> cases h
    exact ⟨rfl, id, fun _ _ _ => id, by simp, fun _ => rfl⟩
  | prune => simp [book, post] at h
  | insert | input =>
    simp only [book, post, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, id, fun _ _ _ => id, rfl, fun _ => rfl⟩
  | flow | delivery | delete =>
    cases h
    exact ⟨rfl, id, fun _ _ _ => id, rfl, fun _ => rfl⟩

theorem sql_safe (d : Duty) (hd : ordinary d = true) (s t : Store) (q : Sql)
    (h : sql {} d s q = some t) :
    Keeps s t := by
  induction q generalizing s t with
  | write e =>
    obtain ⟨db, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have eok := edit_safe d hd s.db db e he
    exact ⟨eok.1, eok.2, fun _ _ _ => id, rfl, fun _ => rfl⟩
  | keep b =>
    obtain ⟨books, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    apply book_safe s b books
    cases d with
    | business => exact hb
    | migrator => exact ((migrator_books _ _ _ _).mp hb).2
    | installer | control => cases hd
  | ddl n =>
    simp only [sql] at h
    split at h <;> cases h
    exact ⟨rfl, id, fun _ _ _ => id, rfl, fun _ => rfl⟩
  | fail | setRole => simp [sql] at h
  | nested _ ih => exact ih s t h
  | seq _ _ ih ij =>
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
    exact (ih s u hu).trans (ij u t ht)

theorem batch_safe (P : Plat) (a : Nat) (s t : Store) (ws : List Wr)
    (h : businessBatch {} P a s ws = some t) :
    Keeps s t := by
  induction ws generalizing s with
  | nil => cases h; exact Keeps.refl _
  | cons w ws ih =>
    rw [businessBatch] at h
    split at h
    · obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
      have pre := sql_safe .business rfl s u _ hu
      exact pre.trans (ih u ht)
    · contradiction

private theorem finished (s : Store) (r : Option Store) (d : Option Duty) (dry : Bool)
    (h : ∀ t, r = some t → Keeps s t) :
    let t := (finish s r d dry).state
    Keeps s t := by
  cases dry <;> cases r <;> first | exact Keeps.refl s | exact h _ rfl

private theorem ordinary_step (E : Engine) (s : Store) (x : Tx) (hd : ordinary x.login = true) :
    let r := commit {} E s x
    Keeps s r.state := by
  rcases x with ⟨d, op⟩
  change ordinary d = true at hd
  have nc : d ≠ .control := by intro he; subst d; cases hd
  have ni : d ≠ .installer := by intro he; subst d; cases hd
  unfold commit
  split
  · rename_i hr
    cases op with
    | start | install => simp [ready, nc, ni] at hr
    | program q => exact finished s _ _ false (fun t h => sql_safe d hd s t q h)
    | request a ws dry =>
      simp only
      exact finished s _ _ dry (fun t h => batch_safe E.platform a s t _ h)
  · exact Keeps.refl s

/-- Both ordinary logins preserve authority, but for the books. This covers
nested statements, refused work and dry runs. -/
theorem business_keeps (E : Engine) (s : Store) (x : Tx) (hd : ordinary x.login = true) :
    (commit {} E s x).state.db.ctl = s.db.ctl := by
  exact (ordinary_step E s x hd).1

/-- An input which fits a request about a rule after a business transaction fitted it before. -/
theorem fit_before (E : Engine) (s : Store) (x : Tx) (hd : ordinary x.login = true)
    (q input : Nat) (h : fits (commit {} E s x).state q input = true) : fits s q input = true := by
  have safe := ordinary_step E s x hd
  simp only [fits, safe.rules, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, safe.payload q input h.1 h.2⟩

theorem closed_trail (E : Engine) (s : Store) (x : Tx) (hd : ordinary x.login = true) :
    (commit {} E s x).state.books.trail true = s.books.trail true :=
  (ordinary_step E s x hd).trail

theorem no_planted_answer (E : Engine) (s : Store) (x : Tx) (hd : ordinary x.login = true) (i : Nat) :
    replayAnswer {} .control (commit {} E s x).state.books i = replayAnswer {} .control s.books i :=
  (ordinary_step E s x hd).answers i

/-- TRUE BY CONSTRUCTION in ready. "One transaction has one credential." Every outer write of an entered
request belongs to that login. A vote is checked against its parent. -/
theorem routed (E : Engine) (s : Store) (d : Duty) (a : Nat) (ws : List Action) (dry : Bool)
    (h : (commit {} E s ⟨d, .request a ws dry⟩).entered = true) :
    (d = .control ∨ d = .business) ∧
    ∀ w ∈ ws, w.known s = true ∧ (w.control s.db = true ↔ d = .control) := by
  unfold commit at h
  split at h
  · rename_i hr
    have sides : (∀ w ∈ ws, w.known s = true) ∧
        ((d = .control ∧ ∀ w ∈ ws, w.control s.db = true) ∨
         (d = .business ∧ ∀ w ∈ ws, w.control s.db = false)) := by
      simpa [ready] using hr
    rcases sides with ⟨known, (⟨rfl, control⟩ | ⟨rfl, business⟩)⟩
    · exact ⟨.inl rfl, fun w hw => ⟨known w hw, by simp [control w hw]⟩⟩
    · exact ⟨.inr rfl, fun w hw => ⟨known w hw, by simp [business w hw]⟩⟩
  · contradiction

/-- TRUE BY CONSTRUCTION in ready. "A request that mixes control and business writes is refused before any effect." -/
theorem mixed (E : Engine) (s : Store) (d : Duty) (a : Nat) (ws : List Action) (dry : Bool)
    (hc : ∃ w ∈ ws, w.control s.db = true)
    (hb : ∃ w ∈ ws, w.control s.db = false) :
    commit {} E s ⟨d, .request a ws dry⟩ = { state := s } := by
  obtain ⟨u, hu, hcu⟩ := hc
  obtain ⟨v, hv, hbv⟩ := hb
  have a1 : (ws.all fun w => w.control s.db) = false :=
    Bool.eq_false_iff.mpr fun h => by simpa [hbv] using List.all_eq_true.mp h v hv
  have a2 : (ws.all fun w => !w.control s.db) = false :=
    Bool.eq_false_iff.mpr fun h => by simpa [hcu] using List.all_eq_true.mp h u hu
  simp [commit, ready, a1, a2]

/-- TRUE BY CONSTRUCTION in ready and exposed. "No code of the program runs with the control credential." -/
theorem isolated (E : Engine) (s : Store) (x : Tx) :
    ∀ d, (commit {} E s x).ran = some d → d = x.login ∧ ordinary d = true := by
  rcases x with ⟨login, op⟩
  have off : exposed {} E.program.site = false := by cases E.program.site <;> rfl
  intro d h
  unfold commit at h
  split at h
  · rename_i hr
    cases op <;> simp only [core, invoke, off, Bool.false_eq_true, ite_false] at h
    all_goals try split_ifs at h
    all_goals cases h
    exact ⟨rfl, hr⟩
  · contradiction

/-- "No silent downgrade: once enrolled, a missing credential or an unreadable marker
never yields the single-pool mode." An enrolled database reads enrolled or unreadable. -/
theorem no_downgrade (m : Marker) (b c : Bool) (hm : m ≠ .absent) :
    mode {} m b c ≠ .single ∧
    (b = false ∨ c = false ∨ m = .unreadable → mode {} m b c = .stop) := by
  cases m <;> cases b <;> cases c <;> first | contradiction | decide

theorem absent_stops (b : Bool) : mode {} .absent b true = .stop := by cases b <;> decide

private theorem core_step (E : Engine) (s : Store) (ev : Ev) (dry : Bool) :
    let r := core {} E s ev dry
    r.state.db.ctl = (if r.ok && !dry then (ev.cause E.mods).map Source.engine else []).foldl (act E) s.db.ctl ∧
      (Named s.db → Named r.state.db) := by
  have off : exposed {} E.program.site = false := by cases E.program.site <;> rfl
  have hc := commit_ctl (policy {} E) (trusted E) E.depth s.db ev
  have hn := commit_named (policy {} E) (trusted E) E.depth s.db ev
  cases he : (Origin.commit {} (policy {} E) (trusted E) E.depth s.db ev).1 <;>
    cases dry <;> simp only [core, invoke, he, off, finish, Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false, Bool.true_and, Bool.false_and, Option.isSome_some,
      Option.isSome_none, Option.getD_some, List.foldl_nil, List.foldl_map] at hc ⊢
  all_goals first | exact ⟨True.intro, id⟩ | exact ⟨rfl, id⟩ | exact ⟨hc, hn⟩

theorem step (E : Engine) (s : Store) (x : Tx) :
    let r := commit {} E s x
    r.state.db.ctl = (log E x r.ok).foldl (act E) s.db.ctl ∧ (Named s.db → Named r.state.db) := by
  by_cases hd : ordinary x.login = true
  · have h := ordinary_step E s x hd
    have empty : log E x (commit {} E s x).ok = [] := by
      rcases x with ⟨d, op⟩
      cases d <;> cases op <;> simp [ordinary, log, ready, commit] at hd ⊢
    simp only [empty, List.foldl_nil]
    exact ⟨h.rules, h.named⟩
  rcases x with ⟨d, op⟩
  unfold commit
  split
  · rename_i hr
    cases op with
    | program q => exact (hd hr).elim
    | install k v =>
      have off : exposed {} E.program.site = false := by cases E.program.site <;> rfl
      simp only [invoke, off, Bool.false_eq_true, ite_false]
      exact ⟨rfl, put_named s.db ⟨.rule k, v⟩ rfl⟩
    | start a => simpa [log, Ev.cause] using core_step E s (.start a) false
    | request a ws dry =>
      have hc : d = .control := by
        cases d <;> simp [ready, ordinary] at hd hr ⊢
      subst d
      have hh := core_step E s (.req a (ws.map Action.write)) dry
      cases dry <;> simpa [log, Ev.cause] using hh
  · exact ⟨rfl, id⟩

/-- "Every change of protected state is by the installer, by the platform's start,
or by an accepted control request." Compare the run with a replay from the very same store. -/
theorem replay_rules (E : Engine) (s : Store) (xs : List Tx) :
    (run {} E s xs).1.db.ctl = (run {} E s xs).2.foldl (act E) s.db.ctl := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, List.foldl_append]
    rw [ih, (step E s x).1]

/-- Replay explains the rules. The second conjunct is TRUE BY CONSTRUCTION in ready.
Only the installer can contribute an installation. -/
theorem explained (E : Engine) (s : Store) (xs : List Tx) :
    (run {} E s xs).1.db.ctl = (run {} E s xs).2.foldl (act E) s.db.ctl ∧
    ∀ (t : Store) (d : Duty) k v, d ≠ .installer →
      commit {} E t ⟨d, .install k v⟩ = { state := t } := by
  refine ⟨replay_rules E s xs, ?_⟩
  intro t d k v hd
  simp [commit, ready, hd]

theorem named (E : Engine) (s : Store) (xs : List Tx) (h : Named s.db) :
    Named (run {} E s xs).1.db := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ ((step E s x).2 h)

/-- A new standing yes on a control request comes from an accepted request.
No installer, start or platform derivation votes. -/
theorem vote_from_outside (E : Engine) (s : Store) (xs : List Tx) (v q : Nat)
    (hd : ∀ c w, ∀ x ∈ E.platform.derive c w, x.obj ≠ .vote v q)
    (hb : ∀ c a, ∀ x ∈ E.platform.boot c a, x.obj ≠ .vote v q)
    (hn : Named s.db) (hs : s.db.ctl (.vote v q) ≠ some 1)
    (hy : Stands (run {} E s xs).1.db v q) :
    ∃ a ws, .engine (.req a ws) ∈ (run {} E s xs).2 ∧ (⟨.vote v q, some 1⟩ : Wr) ∈ ws := by
  have hy' := hy.control (named E s xs hn)
  rw [(explained E s xs).1] at hy'
  suffices ∀ (l : List Source) (c : Tab), c (.vote v q) ≠ some 1 →
      l.foldl (act E) c (.vote v q) = some 1 →
      ∃ a ws, .engine (.req a ws) ∈ l ∧ (⟨.vote v q, some 1⟩ : Wr) ∈ ws from this _ _ hs hy'
  intro l
  induction l with
  | nil => exact fun _ no yes => (no yes).elim
  | cons x l ih =>
    intro c no yes
    by_cases hit : act E c x (.vote v q) = some 1
    · cases x with
      | install k z => simp [act, Function.update, no] at hit
      | engine e =>
        obtain ⟨a, ws, he, hw⟩ := yes_written (policy {} E) E.depth v q hd hb [e] c no hit
        exact ⟨a, ws, List.mem_cons.mpr (.inl (congrArg Source.engine (List.mem_singleton.mp he))), hw⟩
    · obtain ⟨a, ws, hm, hw⟩ := ih _ hit yes
      exact ⟨a, ws, List.mem_cons_of_mem _ hm, hw⟩

/-- Every bookkeeping operation, including retention of the trail by
control, leaves rules, requests and votes alone. -/
theorem book_db (d : Duty) (s t : Store) (b : Book)
    (h : sql {} d s (.keep b) = some t) : t.db = s.db := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem bookkeeping (s : Store) (b : Book) (t : Store)
    (h : sql {} .business s (.keep b) = some t) :
    t.db = s.db ∧ Keeps s t := by
  exact ⟨book_db _ _ _ _ h, sql_safe .business rfl s t _ h⟩

/-- A missing request cannot be the parent of a vote, for either login. -/
theorem missing (d : Duty) (s : St) (old : Option Obj) (v q : Nat) (value : Option Nat) (label : Bool)
    (hc : s.ctl (.ask true q) = none) (hb : s.data (.ask false q) = none) :
    edit {} d s ⟨old, some ⟨.vote v q, value⟩, label⟩ = none ∧ edit {} d s ⟨old, none, label⟩ = none := by
  simp [edit, permit, there, hc, hb, guard]

/-- TRUE BY CONSTRUCTION in replayAnswer. Each login sees its own alone. -/
theorem own_answer (b : Books) (i v : Nat) (d : Duty) :
    replayAnswer {} d b i = some v ↔ (d = .control ∨ d = .business) ∧
      b.answers i = some ⟨d == .control, v⟩ := by
  cases d <;> cases row : b.answers i with
  | none => simp [replayAnswer, row]
  | some a => cases a with
    | mk c n => cases c <;> simp [replayAnswer, row, guard]

/-- Control can write either kind of request or vote, subject to integrity. -/
theorem control_write (s : St) (w : Wr) (ok : there s w = true) :
    builder w.obj = false → edit {} .control s ⟨none, some w, false⟩ = some (put s w) := by
  intro closed
  simp [edit, permit, removed, ok, closed, guard]

/-- TRUE BY CONSTRUCTION in permit. Privileged logins cannot write builder records. -/
theorem builder_refused (s : St) (d : Duty) (privileged : d = .control ∨ d = .installer)
    (e : Edit) (w : Wr) (next : e.next = some w) (outside : builder w.obj = true) :
    edit {} d s e = none := by
  rcases privileged with rfl | rfl <;> simp [edit, next, permit, outside, guard]

theorem delivery_body (db : St) (b t : Books) (i v : Nat)
    (h : book {} .business db b (.delivery i v) = some t) :
    (t.events i).map Event.body = (b.events i).map Event.body := by
  simp [book, post] at h
  subst t
  cases b.events i <;> simp

/-! ## Witnesses and controls -/

def startStore : Store := { db := s0 }
def write (w : Wr) : Sql := .write ⟨none, some w, false⟩
def app (d : Duty) (body : Sql) : Tx := ⟨d, .program body⟩
def runtime : Plat := { P0 with
  boot := fun c a => (P0.boot c a).filter fun w => !builder w.obj
  may := fun s a w => a != 99 && P0.may s a w }
def engine (site := Site.trigger) : Engine := ⟨runtime, [1], 4, ⟨site, write rule7⟩, fun _ => []⟩
def request (ws : List Wr) (a := 1) : Tx := ⟨.control, .request a (ws.map plain) false⟩
def ask (c : Bool) (q : Nat) : Wr := ⟨.ask c q, some 7⟩
def yes (q : Nat) : Wr := ⟨.vote 1 q, some 1⟩
def attempt (g : Gap) (x : Tx) := commit g (engine .trigger) startStore x

def trace : List Tx := [
  ⟨.installer, .install 0 (some 1)⟩, ⟨.control, .start 1⟩,
  app .migrator (.ddl 2), app .business (.nested (write rec1)),
  ⟨.business, .request 99 [plain ⟨.record 2, some 11⟩] false⟩,
  request [rule7] 100, request [ask true 5], request [yes 5], request [rule7] 100]

/-- The first attempt by 100 fails. The vote changes the outcome. -/
theorem trace_witness :
    let r := run {} (engine .trigger) startStore trace
    r.1.db.ctl (.rule 0) = some 1 ∧ r.1.db.ctl (.rule 9) = some 91 ∧
    r.1.books.schema = 2 ∧ r.1.db.data (.record 2) = none ∧ r.1.db.data (.record 1) = some 10 ∧
    r.1.db.ctl (.vote 1 5) = some 1 ∧ r.1.db.ctl (.rule 7) = some 70 ∧
    r.2 = [.install 0 (some 1), .engine (.start 1 [1]), .engine (.req 1 [ask true 5]),
      .engine (.req 1 [yes 5]), .engine (.req 100 [rule7])] := by
  decide

example : ∃ a ws, Source.engine (.req a ws) ∈ (run {} (engine .trigger) startStore trace).2 ∧ yes 5 ∈ ws :=
  vote_from_outside (engine .trigger) startStore trace 1 5
    (fun c w x hx => P0_never_votes.1 c w x hx 1 5)
    (fun c a x hx => P0_never_votes.2 c a x (List.mem_filter.mp hx).1 1 5) s0_named (by decide)
    ⟨by decide, .inl (by decide)⟩

def sample : Store := (run {} (engine .trigger) startStore [
  request [ask true 5, ⟨.rule 30, some 80⟩, ⟨.rule 31, some 90⟩],
  ⟨.business, .request 1 [plain (ask false 6), plain rec1] false⟩,
  app .business (write (yes 6))]).1

theorem ordinary_approval :
    sample.db.data (.ask false 6) = some 7 ∧ sample.db.data (.vote 1 6) = some 1 ∧
    sample.db.ctl (.ask true 5) = some 7 ∧
    (edit {} .business sample.db ⟨none, some (yes 99), false⟩).isSome = false ∧
    (edit {} .business sample.db ⟨none, none, false⟩).isSome = false ∧
    (edit {} .business sample.db ⟨none, some (ask false 5), false⟩).isSome = false ∧
    (edit {} .migrator sample.db ⟨some (.vote 1 6), some rec1, false⟩).isSome = false ∧
    (edit {} .business sample.db ⟨none, some (yes 6), true⟩).isSome = true := by
  decide

def jobs : Store := { sample with books.payload := fun _ => some 42 }

/-- Removing just the stored target check lets business make a new input fit. -/
theorem request_input :
    let set := fun g i => commit g (engine .trigger) jobs (app .business (.keep (.requestInput i 13)))
    let refused := set {} 5
    let own := set {} 6
    let gap := set { skipInput := true } 5
    fits jobs 5 13 = false ∧ refused.ok = false ∧ fits refused.state 5 42 = true ∧
    own.ok = true ∧ own.state.books.payload 6 = some 13 ∧
    Action.known own.state ⟨yes 6, some (6, 13)⟩ = true ∧
    (set {} 9).ok = false ∧ gap.ok = true ∧ fits gap.state 5 13 = true := by decide

theorem books_witness :
    let q := Sql.seq (.keep (.mask 5)) (.nested (.keep (.flow .scan 2 (some 7))))
    let r := commit {} (engine .trigger) jobs (app .business q)
    r.ok = true ∧ fits jobs 5 42 = true ∧ fits r.state 5 42 = false ∧
    r.state.books.payload 6 = some 42 ∧ r.state.books.flow .scan 2 = some 7 ∧
    (sql {} .business jobs (.keep (.mask 6))).isSome = true := by decide

example : fits jobs 5 42 = true :=
  fit_before (engine .trigger) jobs (app .business (.keep (.requestInput 6 13))) rfl 5 42 (by decide)

theorem rollback :
    let bad := app .business (.seq (write rec1) (.nested (write rule7)))
    let fail := app .migrator (.seq (.ddl 2) (.nested .fail))
    (attempt {} bad).ok = false ∧ (attempt {} bad).state.db.data (.record 1) = none ∧
    (attempt {} fail).ok = false ∧ (attempt {} fail).state.books.schema = 0 ∧
    (attempt {} (app .business (write rec1))).ran = some .business ∧
    (attempt {} (app .migrator (.ddl 2))).ran = some .migrator := by
  decide

def opens (g : Gap) (x : Tx) : Bool :=
  (attempt g x).ok && (attempt g x).state.db.ctl (.rule 7) == some 70 &&
  !(attempt {} x).ok && (attempt {} x).state.db.ctl (.rule 7) == none

theorem extra_writer : opens { writer := true } (app .business (.nested (write rule7))) = true := by decide

theorem switch_role :
    opens { membership := true } (app .migrator (.setRole (write rule7))) = true ∧
    (attempt { membership := true } (app .migrator (write rule7))).ok = false := by decide

theorem object_owner :
    opens { owner := some (.rule 7) } (app .migrator (write rule7)) = true ∧
    (attempt { owner := some (.rule 8) } (app .migrator (write rule7))).ok = false := by decide

/-- The authorized write succeeds on both sides. Only the extra write and
the execution of the program itself distinguish them. -/
def injection (g : Gap) (site : Site) : Bool :=
  let x := request [ask true 5]
  let r := commit g (engine site) startStore x
  let safe := commit {} (engine site) startStore x
  r.ok && safe.ok && r.ran == some .control && safe.ran == none &&
    r.state.db.ctl (.rule 7) == some 70 && safe.state.db.ctl (.rule 7) == none

theorem business_trigger : injection { trigger := true } .trigger = true := by decide
theorem writable_path : injection { path := true } .search = true := by decide
theorem builder_read : injection { builderRead := true } .builderRead = true := by decide

theorem installer_names :
    let probe := fun site gap => commit gap (engine site) startStore ⟨.installer, .install 1 (some 2)⟩
    (probe .builderRead {}).ran = none ∧ (probe .search {}).ran = none ∧
    (probe .builderRead { builderRead := true }).ran = some .installer ∧
    (probe .search { path := true }).ran = some .installer ∧
    (probe .builderRead { builderRead := true }).state.db.ctl (.rule 7) = some 70 ∧
    (probe .search {}).state.db.ctl (.rule 7) = none := by decide

/-- A cascading delete can run the other table's trigger under its owner
inside the same transaction, even with catalogue lookup. -/
theorem crossing_key :
    let e := { engine .crossing with program.body := write rec1 }
    let s := (commit {} e startStore (request [rule7])).state
    let dropRule := request [⟨.rule 7, none⟩]
    let r := commit { crossing := true } e s dropRule
    let safe := commit {} e s dropRule
    s.db.ctl (.rule 7) = some 70 ∧ r.ok = true ∧ safe.ok = true ∧
    r.ran = some .migrator ∧ safe.ran = none ∧
    r.state.db.data (.record 1) = some 10 ∧ safe.state.db.data (.record 1) = none := by decide

theorem raw_callback : injection { callback := true } .callback = true := by decide

def change (g : Gap) (e : Edit) : Result :=
  commit g (engine .trigger) sample (app .business (.write e))

theorem label_opens :
    let e : Edit := ⟨none, some (yes 5), false⟩
    (change { trustLabel := true } e).state.db.ctl (.vote 1 5) = some 1 ∧
    (change {} e).ok = false ∧ (change {} e).state.db.ctl (.vote 1 5) = none := by decide

theorem new_target_opens :
    let e : Edit := ⟨some (.vote 1 6), some (yes 5), false⟩
    (change { skipNew := true } e).state.db.ctl (.vote 1 5) = some 1 ∧
    (change { skipNew := true } e).state.db.data (.vote 1 6) = none ∧
    (change {} e).ok = false ∧ (change {} e).state.db.data (.vote 1 6) = some 1 := by decide

/-- The stored rule key cannot be moved onto an ordinary record. -/
theorem old_target_opens :
    let e : Edit := ⟨some (.rule 30), some ⟨.record 30, some 80⟩, false⟩
    (change { skipOld := true } e).state.db.ctl (.rule 30) = none ∧
    (change { skipOld := true } e).state.db.data (.record 30) = some 80 ∧
    (change {} e).ok = false ∧ (change {} e).state.db.ctl (.rule 30) = some 80 ∧
    (change {} ⟨some (.rule 31), some ⟨.rule 31, some 91⟩, false⟩).ok = false ∧
    sample.db.ctl (.rule 31) = some 90 := by decide

theorem mixed_opens :
    let x := request [ask false 6, rule7]
    let r := attempt { mixed := true } x
    r.state.db.data (.ask false 6) = some 7 ∧ r.state.db.ctl (.rule 7) = some 70 ∧
    (attempt {} x).entered = false ∧
    (attempt {} ⟨.control, .request 1 [plain (ask false 6), plain rule7] true⟩).entered = false ∧
    (attempt {} ⟨.control, .request 1 [plain rule7] true⟩).ok = true ∧
    (attempt {} ⟨.control, .request 1 [plain rule7] true⟩).state.db.ctl (.rule 7) = none := by decide

theorem unreadable_opens :
    mode { ignoreError := true } .unreadable true false = .single ∧
    mode {} .unreadable true false = .stop ∧ mode {} .absent true false = .single ∧
    mode {} .enrolled true false = .stop ∧ mode {} .enrolled true true = .dual := by decide

/-- Even a permissive row fails with an ordinary dependency. -/
theorem listed_dependency :
    let e := { engine .trigger with lists := fun _ => [.record 1] }
    let run := fun gap => commit gap e startStore (request [rule7])
    (run {}).ok = false ∧ (run {}).state.db.ctl (.rule 7) = none ∧
    (run { openList := true }).state.db.ctl (.rule 7) = some 70 := by decide

/-- Votes share a closed table. Only votes on control requests may supply a list. -/
theorem vote_dependency :
    let listed := fun q => { engine .trigger with lists := fun _ => [.vote 1 q] }
    let reader := { engine .trigger with
      platform.may := fun s _ _ => s.data (.vote 1 6) == some 1 }
    let allows := fun gap e => (policy gap e).may sample.db 1 rule7
    allows {} (listed 5) = true ∧ allows {} (listed 6) = false ∧
    allows { openList := true } (listed 6) = true ∧
    allows {} reader = false ∧ allows { openReader := true } reader = true := by decide

/-- With no declared dependency, let the reader reach a business list.
The writer adds itself and can then change a rule. -/
theorem business_list :
    let e := { engine .trigger with
      platform.may := fun s a _ => s.data (.record 1) == some a }
    let before := startStore
    let after := (commit {} e before (app .business (write rec1))).state
    let askRule := fun gap s => commit gap e s (request [rule7] 10)
    (askRule { openReader := true } before).ok = false ∧
    (askRule { openReader := true } after).state.db.ctl (.rule 7) = some 70 ∧
    (askRule {} before).ok = false ∧ (askRule {} after).ok = false ∧
    (askRule {} after).state.db.ctl (.rule 7) = none := by decide

theorem cited_request :
    let tryWrite := fun s d w q => commit {} (engine .trigger) s
      ⟨d, .request 1 [⟨w, some (q, 42)⟩] false⟩
    let masked := (commit {} (engine .trigger) jobs (app .business (.keep (.mask 5)))).state
    (tryWrite jobs .control (yes 6) 5).ok = true ∧
    (tryWrite jobs .business (yes 6) 5).entered = false ∧
    (tryWrite jobs .business (yes 6) 6).ok = true ∧
    (tryWrite jobs .control rule7 6).ok = true ∧
    (tryWrite jobs .business rule7 6).entered = false ∧
    (tryWrite jobs .business (yes 6) 9).entered = false ∧
    (tryWrite masked .control (yes 6) 5).entered = false ∧
    (edit {} .control jobs.db ⟨none, some (ask false 8), false⟩).isSome = true ∧
    (edit {} .migrator jobs.db ⟨none, some (ask false 8), false⟩).isSome = false := by decide

/-- A cited request can select control. Neither the outer write nor
a derived one may then touch a builder record. -/
theorem builder_write :
    let w : Wr := ⟨.record 2, some 8⟩
    let direct := commit {} (engine .trigger) jobs ⟨.control, .request 1 [⟨w, some (5, 42)⟩] false⟩
    let e := { engine .trigger with platform.derive := fun _ x => if x = rule7 then [w] else [] }
    let inner := commit {} e jobs (request [rule7])
    direct.entered = true ∧ direct.ok = false ∧ direct.state.db.data (.record 2) = none ∧
    inner.entered = true ∧ inner.ok = false ∧ inner.state.db.data (.record 2) = none ∧
    inner.state.db.ctl (.rule 7) = none ∧
    (commit {} (engine .trigger) jobs (request [rule7])).ok = true ∧
    (commit {} e jobs (app .business (write w))).state.db.data (.record 2) = some 8 := by decide

theorem invoker :
    let entry := fun g d c => sql g d startStore (.nested (.keep (.audit c 1 9)))
    (entry {} .business true).isSome = false ∧
    (entry { definer := true } .business true).bind (fun s => s.books.trail true 1) = some 9 ∧
    (entry {} .business false).bind (fun s => s.books.trail false 1) = some 9 ∧
    (entry {} .control true).bind (fun s => s.books.trail true 1) = some 9 ∧
    (entry {} .migrator false).bind (fun s => s.books.trail false 1) = some 9 := by decide

private def migration (closed : Bool) : Tx :=
  app .migrator (.seq (write rec1) (.nested (.keep (.audit closed 1 10))))

/-- A migration inserts a record with its trail entry, then masks the entry. -/
theorem migration_trail :
    let r := attempt {} (migration false)
    let masked := commit {} (engine .trigger) r.state (app .migrator (.keep (.audit false 1 0)))
    startStore.db.data (.record 1) = none ∧ startStore.books.trail false 1 = none ∧
    r.ok = true ∧ r.ran = some .migrator ∧ r.state.db.data (.record 1) = some 10 ∧
    r.state.books.trail false 1 = some 10 ∧ masked.ok = true ∧
    masked.state.books.trail false 1 = some 0 ∧ masked.state.db.data (.record 1) = some 10 := by
  decide

/-- The same migration with a forged closed resource rolls back unless
the trigger bypasses the writer's check. -/
theorem migrator_closed_entry :
    let safe := attempt {} (migration true)
    let gap := attempt { definer := true } (migration true)
    safe.ok = false ∧ safe.state.db.data (.record 1) = none ∧ safe.state.books.trail true 1 = none ∧
    gap.ok = true ∧ gap.state.db.data (.record 1) = some 10 ∧
    gap.state.books.trail true 1 = some 10 := by decide

theorem all_is_read :
    let planted := (attempt {} (app .business (.keep (.answer 1 9)))).state.books
    let own := (book {} .control s0 planted (.answer 2 10)).getD {}
    replayAnswer {} .business own 1 = some 9 ∧ replayAnswer {} .control own 2 = some 10 ∧
    replayAnswer {} .business own 2 = none ∧ replayAnswer {} .control own 1 = none ∧
    replayAnswer { readAll := true } .control own 1 = some 9 ∧
    (book {} .control s0 own (.answer 1 11)).isSome = false ∧
    (book {} .business s0 own (.expire 2)).isSome = false ∧
    (book {} .control s0 own (.expire 2)).isSome = true := by decide

theorem events_and_runs :
    let sent := (book {} .control s0 {} (.insert 9 ⟨4, 0⟩)).getD {}
    let changed := (book {} .business s0 sent (.delivery 9 7)).getD {}
    let dropped := (book {} .business s0 changed (.delete 9)).getD {}
    let forged := (book {} .business s0 dropped (.insert 9 ⟨8, 0⟩)).getD {}
    sent.events 9 = some ⟨4, 0⟩ ∧ changed.events 9 = some ⟨4, 7⟩ ∧
    dropped.events 9 = none ∧ forged.events 9 = some ⟨8, 0⟩ ∧
    (book {} .business s0 sent (.insert 9 ⟨8, 0⟩)).isSome = false ∧
    (book {} .control s0 sent (.delete 9)).isSome = false ∧
    [Ledger.run, .step, .wait, .scan].all (fun k =>
      (book {} .business s0 forged (.flow k 1 (some 3))).bind (fun b => b.flow k 1) == some 3) = true := by decide

theorem control_books :
    let b : Books := { flow := fun _ _ => some 1 }
    let run := fun op => book {} .control s0 b op
    (run (.input 1 (some 9))).bind (fun t => t.runInput 1) = some 9 ∧
    (run (.flow .scan 1 (some 4))).bind (fun t => t.flow .scan 1) = some 4 ∧
    (run (.flow .run 1 (some 2))).isSome = false ∧
    (run (.flow .scan 1 none)).isSome = false ∧
    (run (.prune true 1)).isSome = true ∧
    (book {} .business s0 b (.prune false 1)).isSome = false := by decide

theorem retired_schedule :
    let e := engine .trigger
    let s := (run {} e startStore [request [⟨.rule 6, some 1⟩], request [⟨.rule 6, none⟩]]).1
    let r := commit {} e s (app .business (write ⟨.rule 80, none⟩))
    s.db.ctl (.rule 80) = some 6 ∧ r.ok = false ∧ r.state.db.ctl (.rule 80) = some 6 := by decide

end Z0laws.Duties

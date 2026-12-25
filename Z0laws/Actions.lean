import Mathlib.Tactic

/-!
# Actions: declared moves of an Enum field, derived from every write; Strict on any field

A schema declares, for some Enum fields `f` over values `V`, a table of moves: `MoveTo(name, f).From(a, ...)` with a
target `To`, and `MoveAny(name, f)` (any From, the To is the body's value, the Rule decides who). The field has its
`Values`, a `Default` and may be `Strict`. A write is an arbitrary body applied to the old values (a PATCH merge, a PUT
with its defaults filled, a batch item); the Hook may rewrite it. The engine DERIVES the move from the final (old, new)
of every write, on every route, after the Hook and before the Rule (round table 19, synthesis 1): a changed field of a
declared pair is that move; else a field with a `MoveAny` is that move; an unchanged field is no move. The derived name
is `Request.Action` and the outbox `action`. An action route `POST /{id}/{name}` is the PATCH that sets `f := To` (and
the Input fields), with If-Match required (428) and From checked.

The engine order (one write, one record; `pipe`): visibility (404), If-Match required on an action route (428), If-Match
(412), the Hook (400 `invalid`), the Enum check of the moved fields (400 `not_in_enum`), the Rule with the derived Action
(403), then the move check (400 `move_refused`): the From of an action route, at most one move per write, and under
Strict a legal step for every Strict field (a declared move from the old value, a `MoveAny`, or the return of a value
outside `Values` to the Default). Then the commit: the new values, version + 1, the stamp `updated_at := now`, and the
event (Action, Old, New).

Laws.
* `strict_walk`: under Strict every committed change of `f` is a legal step, so the values of a record form a walk from
  the value it had when Strict began, over any serial order of committed writes of the record interleaved with any
  change of the rest of the database (an aborted or refused attempt writes nothing). Non-vacuity: `walk_examples`.
* `strict_reachable_born`: a record created under Strict (`createOk`: the Strict field holds the Default) whose field
  has no `MoveAny` takes only values reachable from the Default (`Reach`). For any row, `strict_reachable` is false
  (`strict_reachable_false`: rows from before Strict, removed values). Non-vacuity: `born_examples`.
* `derive_unique`: with the declaration refusals (`DeclOk`) every declared move that matches (old, new) is the derived
  one, a `MoveAny` is derived exactly when no declared pair matches, and a derived name names a matching declared move
  or the field's `MoveAny`; `name_determines_move`: the name alone determines the move; `two_moves_refused`: a
  committed write makes at most one move.
* `action_is_a_patch`: for an old value in From, the action route answers exactly what the PATCH of the same body
  answers (the stored record, the Request the Rule sees, Action included, the event).
* `absent_action_refused`: an old value outside the action's From never changes the state, and answers `move_refused`
  whenever the PATCH of the same body would commit.
* `offered_implies_accepted`: a control offered by the probe at a snapshot is accepted by the engine (before commit)
  at a later snapshot, if the probe runs the Hook, the record is the probed one, the reads of the Rule and of the
  visibility are unchanged, the Rule does not depend on the clock (`Request.At`, the stamp `updated_at`) and the Hook
  ignores the stamp. It does NOT say a clock-reading Rule's offer is honoured (`probe_reads_clock`: a grant that ends
  in between). Non-vacuity: `offered_witness`.
* `order_of_checks`: a hidden record answers 404 whatever its state (no existence oracle, `hidden_no_oracle`); a stale
  client 412, never `move_refused`; `move_refused` is said only after visibility, If-Match, the Hook and the Rule passed.
* `outbox_action`: a committed write's event carries the derived move, on every route, and it is the Rule's Action;
  `outbox_action_declared`: the event of a write that makes the declared move `m` (and no other change of a moved field)
  carries `m`'s name; `outbox_names_the_move`: an event naming `m` moved `m`'s field from From to To.
* (18.2L L1) `immutable_only_by_named_input`: with `checkImmutable` on the Hook's answer skipping the Input of the move
  the command names (`engineI`), a committed change of an Immutable field came by a route (`POST /{id}/{name}`,
  `Tx.Move`) naming a move whose Input holds it; `unnamed_keeps_immutable`: a PATCH, PUT, batch item or Hook's Writer
  write keeps every Immutable field, whatever move its values derive and whatever its Hook answers;
  `named_body_sets_input`: `OpMove`'s body changes only the action's Input and its field, and for an action of no
  Enum (`Act.plain`, 18.2a's `z0.Act(name)` with no `Sets`) its Input alone. Witnesses `immutable_witness`,
  `plain_action_witness` (`verify`, of no Enum, opens the note through its Input; the PATCH of the same values is
  refused); controls `immutable_controls` (`engineD` skips the derived move's Input: a PATCH opens the field;
  `engineB` checks the body before the Hook: the Hook opens it) and `loose_body_control` (`OpMove` with no Input
  check: `verify` sets the status). Not modelled: the create (an Immutable field is set there); the Action the Rule
  and the event see for a plain action (Go's `Derive` returns the route's name; the model's `actOf` gives none, so
  `outbox_action` says nothing of it); the codes (`immutable` and `hook_refused` are both the model's `invalid`).
* (18.62, RT85 S2) Strict on any field: "it starts empty or at its Default and changes only by an action whose Input
  names it". A Strict field that an action `Sets` keeps the edge rule above; any other Strict field (`strictIn`: a
  String, a Ref, an Int, an Enum no action sets) is walked by 18.2a's Immutable check (`engineS`), and a create starts
  it at its Default (`createS`). `strict_any_by_action`: a committed write changes a Strict field only by a legal step
  (a field an action sets) or by a command naming an action whose Input holds it (any other), whatever its body and
  Hook; `strict_any_walk`: the edge walk holds under `engineS` (`strict_walk` is the same `walkE` for `engine`);
  `strict_in_step`: any step that changes a `strictIn` field names such an action; `strict_in_keeps`,
  `strict_any_born`: with no such step the field keeps its value, from the start value for a record born under
  `createS`. Witnesses `strict_any_witness`, `strict_any_sides`, `shopS_declOk`; controls `strict_any_controls` (the old engine: a PATCH sets the note;
  the naive widening, `StrictFault` over every Strict field: a PATCH returns it to the Default and its own action is
  refused; the Input of the derived move skipped: the PATCH deriving `ship` sets it; the old create check: a create
  at another value).

Controls (each drops one hypothesis or one guard and shows the law fails): `strict_reachable_false` (the create check),
`born_any_breaks` (no `MoveAny`), `flexible_not_a_walk`, `duplicate_pair_ambiguous`, `self_loop_not_derived`,
`two_any_ambiguous`, `name_dup_ambiguous`, `two_moves_hide_one`, `action_named_by_route_bypassed`,
`action_is_a_patch_needs_derive`, `from_check_needed`, `probe_without_hook`, `probe_row_changed`, `probe_reads_changed`,
`probe_vis_changed`, `probe_reads_clock`, `probe_reads_stamp`, `probe_hook_reads_stamp`, `moves_before_if_match`,
`moves_before_visibility`, `strict_any_controls`.

Rulings (the lead, 2026-11-30): the order above, with ONE move check after the Rule holding From, the two-move refusal
and Strict; at most one `MoveAny` per field (`oneAny`); a declared pair beats the field's `MoveAny` (so
`POST /{id}/force` from paid to shipped carries Action `ship`); the names of moves and `MoveAny`s are distinct and none
is reserved (`create get update patch delete restore search batch`); a From that repeats a value is refused (`pairs`).

The world the Go must make true (each is a hypothesis or a premise of the model, and a test of the conformance):
* one serial order of committed transactions (SERIALIZABLE); a 40001 rerun is a new step on the new state;
* the version identifies the row over the history (`σ'.row = σ.row` is what a matching If-Match stands for);
* the Rule and the visibility read the database only at a fixed read set; the visibility never reads the clock (the
  model's `Vis` takes no time, so a get scope on a publish date `<= now()` would void `offered_implies_accepted`
  unseen); the engine sets `Request.At` once per call,
  equal to the stamp; a Rule that reads `Request.At` (allowed: a grant with an end date, working hours) or a Hook that
  reads the clock voids `offered_implies_accepted` (`probe_reads_clock`); policy.md says so; `AtBlind` is
  all-or-nothing: the law says nothing of a grant with an end date even while it is still valid at the write;
* Values is a constant of one schema: a removed value is a record outside today's Values, and the walk is per release;
* a /batch is atomic: its items are consecutive steps of the record, an aborted batch contributes none;
* a SQL write outside the engine is outside every law here;
* the codes are labels: the model's Hook refusal "invalid" is z0's 422 `hook_refused`;
* (L1) the named-move mark is set only by `OpMove` (route and `Tx.Move`), is one write's (a Hook's Writer write and a
  question do not inherit it), and `checkImmutable` runs after the Hook on every write, a Hook-inner one included;
  `checkMoves` no longer refuses an Immutable Input;
* (L1, `flds`) `checkImmutable` walks EVERY declared field of the resource, and `OpMove` refuses every body key outside
  the Input (an `unknown_field` for a key of no field too): the laws quantify over `flds`, and a field left out of it
  is opened by a PATCH;
* (L1, the named move) `checkMoves` refuses a write that is not the move the route names (`Derive`'s `want`: the From
  of a MoveTo, a MoveAny that changes its field; 18.2a keeps it for a named action). The model's `routeOk` checks only
  From, so a named route whose Hook makes another move commits here; the Immutable skip relies on that Go check to
  keep the opened field the named action's.
* (18.62) one Strict check on the Hook's answer of every write, a Hook-inner one included: a Strict field that some
  action `Sets` takes a legal step (`StrictFault`), every other Strict field keeps its value (`model.SameValue` over
  the field's type, nil is nil; never `StrictFault`'s string cast, which reads every Int, Bool or other non-string value
  as "" and so passes any) unless the route names an action whose Input holds it (`checkImmutable`'s skip, never a derived move's);
  `StrictFault`'s stale step (a value outside Values back to the Default) applies only to a field an action sets: on
  a field of no Values every value is outside them, so it would let a PATCH reset the field (`engineN`);
* (18.62) a create (its body, its Default fill and its Hook's answer) holds every Strict field at its start: the
  Default, or null for an Optional field with none, compared by `model.SameValue` over the field's type, never
  `StrictFault`'s string cast (the model's `V` has one equality and cannot see it; the Go tests take an Int, a Bool and
  a Ref Strict field that no action sets); a PUT that leaves the field out is judged on the value it ends
  with, as any write;
* (18.62, declaration) a Strict field that no action sets is refused at start unless some action's Input holds it, and
  when it is Immutable, Generated, HookSet, a Digest or a hint, or has neither a Default nor `Optional()` (no start
  value); a Strict field that an action sets keeps the Enum refusals (`strictOk`);
Not modelled: the Hook, Rule and visibility of a create (`createOk` checks Enum and Default only); delete and restore
(they keep the value); a unique index that refuses at commit (hence "accepted by the engine", before commit); a Rule's
error, panic or `InsufficientScope` (the Rule here allows or denies; the controls seat models them); Casbin; the Input
of a `MoveAny` beyond its To. The declaration refusals `inVals` (Values parts), `anyIn`, `strictOk` and `notReserved`
are in `DeclOk` and consumed by no law here (hygiene: a To outside Values is a dead move, a reserved name a route clash).
-/

namespace Z0laws.Actions

abbrev Actor := Nat
abbrev Name := String

/-- `MoveTo(name, field).From(frm...)` with target `to`. -/
structure Move (F V : Type) where
  name : Name
  field : F
  frm : List V
  dst : V

/-- The declared moves of a resource: `fields` are the Enum fields that have moves. -/
structure Schema (F V : Type) where
  fields : List F
  vals : F → List V
  dflt : F → V
  strict : F → Bool
  moves : List (Move F V)
  anys : List (Name × F)

variable {F V : Type} [DecidableEq F] [DecidableEq V]

/-- A legal step of field `f` under Strict: no change, a declared move from `a` to `b`, the field's `MoveAny`, or the
return of a value outside `Values` (a removed one) to the Default. -/
def legal (s : Schema F V) (f : F) (a b : V) : Bool :=
  decide (a = b) || s.moves.any (fun m => decide (m.field = f) && decide (a ∈ m.frm) && decide (m.dst = b)) ||
    s.anys.any (fun p => decide (p.2 = f)) || (decide (a ∉ s.vals f) && decide (b = s.dflt f))

/-- The predicate of a declared move matching the change `a → b` of `f`. -/
def Move.hits (f : F) (a b : V) (m : Move F V) : Bool := decide (m.field = f) && decide (a ∈ m.frm) && decide (m.dst = b)

/-- The move derived from the change `a → b` of `f`: none if unchanged; the declared pair; else the field's
`MoveAny`. -/
def derive (s : Schema F V) (f : F) (a b : V) : Option Name :=
  if a = b then none else
  match s.moves.find? (Move.hits f a b) with
  | some m => some m.name
  | none => (s.anys.find? (fun p => decide (p.2 = f))).map (·.1)

/-- The moves of a write from `o` to `n`, one per moved field that changed. -/
def movesOf (s : Schema F V) (o n : F → V) : List Name := s.fields.filterMap fun f => derive s f (o f) (n f)

/-- The Action of a write: its move if it makes exactly one. -/
def single : List Name → Option Name
  | [x] => some x
  | _ => none

/-- The names a move may not take (the operations' names). -/
def reserved : List Name := ["create", "get", "update", "patch", "delete", "restore", "search", "batch"]

/-- The declaration refusals of `New`. -/
structure DeclOk (s : Schema F V) : Prop where
  /-- no two moves with one (field, from, to); a From repeats no value. -/
  pairs : (s.moves.flatMap fun m => m.frm.map fun a => (m.field, a, m.dst)).Nodup
  /-- no self-loop. -/
  noLoop : ∀ m ∈ s.moves, m.dst ∉ m.frm
  /-- From and To within Values, the field is a moved field. -/
  inVals : ∀ m ∈ s.moves, m.field ∈ s.fields ∧ m.dst ∈ s.vals m.field ∧ ∀ a ∈ m.frm, a ∈ s.vals m.field
  /-- at most one `MoveAny` per field. -/
  oneAny : (s.anys.map (·.2)).Nodup
  anyIn : ∀ p ∈ s.anys, p.2 ∈ s.fields
  fieldsNodup : s.fields.Nodup
  /-- the names of the moves and of the `MoveAny`s are distinct. -/
  names : (s.moves.map (·.name) ++ s.anys.map (·.1)).Nodup
  /-- no name is reserved (consumed by no law here: it keeps routes and operationIds apart). -/
  notReserved : ∀ x ∈ s.moves.map (·.name) ++ s.anys.map (·.1), x ∉ reserved
  /-- A Strict field that an action `Sets` (a moved field) needs a Default in Values and a move. 18.62: a Strict field
  that no action sets is any field (`strictIn`); its refusals are in the header's world list. -/
  strictOk : ∀ f, s.strict f = true → f ∈ s.fields →
    s.dflt f ∈ s.vals f ∧ ((∃ m ∈ s.moves, m.field = f) ∨ ∃ p ∈ s.anys, p.2 = f)

/-- A stored record: its values, its version (If-Match) and its stamp (`updated_at`). -/
structure Rec (F V : Type) where
  val : F → V
  ver : Nat
  stamp : Nat

/-- The Request the Rule sees (the operation is always `patch` here); `time` is `Request.At`, the instant of the
request, set once by the engine (the same `now` as the stamp of New). -/
structure Req (F V : Type) where
  actor : Actor
  action : Option Name
  old : Rec F V
  new : Rec F V
  time : Nat

/-- The outbox event of a committed write. -/
structure Event (F V : Type) where
  action : Option Name
  old : F → V
  new : F → V

/-- The snapshot: the record and the rest of the database (what a Reader reads). -/
structure St (F V : Type) where
  row : Rec F V
  db : Nat → Nat

/-- The move an action route names. -/
inductive Act (F V : Type)
  | move (m : Move F V)
  | any (name : Name) (field : F) (dst : V)
  /-- 18.2a's `z0.Act(name)` with no `Sets`: an action of no Enum, offered from any state, never derived. -/
  | plain (name : Name)

def Act.name : Act F V → Name
  | .move m => m.name
  | .any n _ _ => n
  | .plain n => n

/-- The field the route sets and its value: none for an action of no Enum. -/
def Act.sets : Act F V → Option (F × V)
  | .move m => some (m.field, m.dst)
  | .any _ f t => some (f, t)
  | .plain _ => none

def Act.field (a : Act F V) : Option F := a.sets.map Prod.fst

/-- The From check of an action route. -/
def Act.fromOk (o : F → V) : Act F V → Bool
  | .move m => decide (o m.field ∈ m.frm)
  | .any .. => true
  | .plain _ => true

/-- A write command: the actor, the body (any function of the old values), If-Match, the action route (none: a
PATCH, PUT or batch item). -/
structure Cmd (F V : Type) where
  actor : Actor
  body : (F → V) → (F → V)
  ifMatch : Option Nat
  route : Option (Act F V)

inductive Code
  | notFound | preconditionRequired | preconditionFailed | invalid | notInEnum | forbidden | moveRefused
deriving DecidableEq

inductive Out (F V : Type)
  | ok (r : Rec F V) (q : Req F V) (ev : Event F V)
  | stop (c : Code)

def Out.code : Out F V → Option Code
  | .ok .. => none
  | .stop c => some c

/-- The action of the event, if committed. -/
def Out.action : Out F V → Option (Option Name)
  | .ok _ _ ev => some ev.action
  | .stop _ => none

/-- The Hook: actor, Old values, the new record built (its system fields included: version and `updated_at`, stamped
before the Hook runs, as z0's `rec`); it answers the values to write, or `none`, its refusal. -/
abbrev Hook (F V : Type) := Actor → (F → V) → Rec F V → Option (F → V)
/-- The Rule: allow (`true`) or deny, from the Request and the database it reads. -/
abbrev Rule (F V : Type) := Req F V → (Nat → Nat) → Bool
/-- Visibility of the record to the actor (the get scope), from the database it reads. -/
abbrev Vis (F V : Type) := Actor → Rec F V → (Nat → Nat) → Bool

structure Conf (F V : Type) where
  s : Schema F V
  hook : Hook F V
  rule : Rule F V
  vis : Vis F V

/-- The guards of the engine; each control turns one off. -/
structure Guards where
  hook : Bool := true
  derive : Bool := true
  oneMove : Bool := true

/-- The move check: the From of an action route, at most one move, a legal step of every Strict field. -/
def routeOk (cmd : Cmd F V) (o : F → V) : Bool := match cmd.route with | some a => a.fromOk o | none => true

def coreOk (g : Guards) (c : Conf F V) (o n : F → V) : Bool :=
  (!g.oneMove || decide ((movesOf c.s o n).length ≤ 1)) &&
  c.s.fields.all fun f => !c.s.strict f || legal c.s f (o f) (n f)

def moveOk (g : Guards) (c : Conf F V) (cmd : Cmd F V) (o n : F → V) : Bool := routeOk cmd o && coreOk g c o n

/-- The Action the Rule and the event carry: the derived move, or (control) the route's name. -/
def actOf (g : Guards) (cmd : Cmd F V) (mv : List Name) : Option Name :=
  if g.derive then single mv else cmd.route.map Act.name

/-- The write pipeline, in z0's order. -/
def pipe (g : Guards) (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) : Out F V :=
  if !c.vis cmd.actor σ.row σ.db then .stop .notFound
  else if cmd.route.isSome && cmd.ifMatch.isNone then .stop .preconditionRequired
  else if cmd.ifMatch.any (fun v => decide (v ≠ σ.row.ver)) then .stop .preconditionFailed
  else match (if g.hook then c.hook cmd.actor σ.row.val ⟨cmd.body σ.row.val, σ.row.ver + 1, now⟩ else some (cmd.body σ.row.val)) with
  | none => .stop .invalid
  | some n =>
    if !(c.s.fields.all fun f => decide (n f ∈ c.s.vals f)) then .stop .notInEnum
    else if !c.rule ⟨cmd.actor, actOf g cmd (movesOf c.s σ.row.val n), σ.row, ⟨n, σ.row.ver + 1, now⟩, now⟩ σ.db then
      .stop .forbidden
    else if !coreOk g c σ.row.val n then .stop .moveRefused
    else if !routeOk cmd σ.row.val then .stop .moveRefused
    else .ok ⟨n, σ.row.ver + 1, now⟩ ⟨cmd.actor, actOf g cmd (movesOf c.s σ.row.val n), σ.row, ⟨n, σ.row.ver + 1, now⟩, now⟩
      ⟨actOf g cmd (movesOf c.s σ.row.val n), σ.row.val, n⟩

/-- z0's engine: every guard on. -/
def engine (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) : Out F V := pipe {} c cmd now σ

/-- The body of an action route: `f := To` (none for an action of no Enum), the Input fields set, the rest kept. -/
def actBody (a : Act F V) (inp : F → Option V) : (F → V) → (F → V) :=
  fun o g => match a.sets with
    | some (f, t) => if g = f then t else (inp g).getD (o g)
    | none => (inp g).getD (o g)

/-- `POST /{id}/{name}` with If-Match `v` and an Input. -/
def actionCmd (actor : Actor) (a : Act F V) (inp : F → Option V) (v : Nat) : Cmd F V :=
  ⟨actor, actBody a inp, some v, some a⟩

/-- The same command sent as a PATCH. -/
def asPatch (cmd : Cmd F V) : Cmd F V := { cmd with route := none }

/-! ## The structure of a committed write -/

theorem pipe_ok {g : Guards} {c : Conf F V} {cmd : Cmd F V} {now : Nat} {σ : St F V} {r : Rec F V} {q : Req F V}
    {ev : Event F V} (h : pipe g c cmd now σ = .ok r q ev) :
    c.vis cmd.actor σ.row σ.db = true ∧ moveOk g c cmd σ.row.val r.val = true ∧ c.rule q σ.db = true ∧
    q = ⟨cmd.actor, actOf g cmd (movesOf c.s σ.row.val r.val), σ.row, r, now⟩ ∧
    ev = ⟨actOf g cmd (movesOf c.s σ.row.val r.val), σ.row.val, r.val⟩ ∧ r.ver = σ.row.ver + 1 ∧ r.stamp = now := by
  unfold pipe at h
  split_ifs at h with h1 h2 h3 <;>
  · split at h
    · cases h
    · split_ifs at h
      all_goals first | (cases h; done) | (cases h; simp_all [moveOk])

/-! ## `strict_walk` -/

/-- A step of the serial order: a write command of the record at a time, or a change of the rest of the database. -/
inductive Step (F V : Type)
  | write (cmd : Cmd F V) (now : Nat)
  | other (d : Nat → Nat)

/-- A step applied: a committed write stores its record, a refused one writes nothing. -/
def apply (c : Conf F V) (σ : St F V) : Step F V → St F V
  | .write cmd t => match engine c cmd t σ with
    | .ok r _ _ => { σ with row := r }
    | .stop _ => σ
  | .other d => { σ with db := d }

/-- The values of the record along a serial order. -/
def trace (c : Conf F V) : St F V → List (Step F V) → List (F → V)
  | σ, [] => [σ.row.val]
  | σ, w :: ws => σ.row.val :: trace c (apply c σ w) ws

/-- Every consecutive pair satisfies `R`. -/
def isWalk {α : Type} (R : α → α → Bool) : List α → Bool
  | a :: b :: l => R a b && isWalk R (b :: l)
  | _ => true

theorem legal_refl (s : Schema F V) (f : F) (a : V) : legal s f a a = true := by simp [legal]

/-- One committed write under Strict changes `f` by a legal step. -/
theorem engine_legal {c : Conf F V} {cmd : Cmd F V} {t : Nat} {σ : St F V} {r : Rec F V} {q : Req F V}
    {ev : Event F V} {f : F} (hs : c.s.strict f = true) (hf : f ∈ c.s.fields) (h : engine c cmd t σ = .ok r q ev) :
    legal c.s f (σ.row.val f) (r.val f) = true := by
  have hm := (pipe_ok h).2.1
  simp only [moveOk, coreOk, Bool.and_eq_true, List.all_eq_true] at hm
  simpa [hs] using hm.2.2 f hf

/-- `apply` and `trace` with the engine a parameter: 18.62's engine (`engineS`) depends on the command's route. -/
def applyE (E : Cmd F V → Nat → St F V → Out F V) (σ : St F V) : Step F V → St F V
  | .write cmd t => match E cmd t σ with
    | .ok r _ _ => { σ with row := r }
    | .stop _ => σ
  | .other d => { σ with db := d }

def traceE (E : Cmd F V → Nat → St F V → Out F V) : St F V → List (Step F V) → List (F → V)
  | σ, [] => [σ.row.val]
  | σ, w :: ws => σ.row.val :: traceE E (applyE E σ w) ws

theorem apply_eq (c : Conf F V) (σ : St F V) (w : Step F V) : apply c σ w = applyE (engine c) σ w := by
  cases w <;> rfl

theorem trace_eq (c : Conf F V) : ∀ (σ : St F V) (ws : List (Step F V)), trace c σ ws = traceE (engine c) σ ws
  | _, [] => rfl
  | σ, w :: ws => by simp only [trace, traceE, apply_eq, trace_eq c _ ws]

omit [DecidableEq F] [DecidableEq V] in
/-- Any engine whose every step keeps `R` between the old and the new values makes a walk of `R`. -/
theorem walkE {E : Cmd F V → Nat → St F V → Out F V} {R : (F → V) → (F → V) → Bool}
    (hstep : ∀ σ w, R σ.row.val (applyE E σ w).row.val = true) :
    ∀ (σ : St F V) (ws : List (Step F V)), isWalk R (traceE E σ ws) = true := by
  intro σ ws
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih =>
    have := ih (applyE E σ w)
    cases ws <;> simp_all [traceE, isWalk]

/-- A step of an engine whose committed writes take legal steps of `f` is a legal step of `f`. -/
theorem applyE_legal {E : Cmd F V → Nat → St F V → Out F V} {s : Schema F V} {f : F}
    (hE : ∀ cmd t σ r q ev, E cmd t σ = .ok r q ev → legal s f (σ.row.val f) (r.val f) = true) (σ : St F V)
    (w : Step F V) : legal s f (σ.row.val f) ((applyE E σ w).row.val f) = true := by
  cases w with
  | write cmd t =>
    simp only [applyE]
    split
    · next r q ev he => exact hE _ _ _ _ _ _ he
    · exact legal_refl _ _ _
  | other d => exact legal_refl _ _ _

/-- Rule: "under Strict every committed change of a Strict field is a legal step (a declared move from the old value, a
`MoveAny`, or the return of a value outside `Values` to the Default), so the values of a record form a walk from the
value it had when Strict began, over any serial order of its writes (any body: PATCH, PUT with defaults, batch item,
the Hook's output) interleaved with any change of the rest of the database". The case of `walkE` for z0's engine; 18.62
gives the same walk under `engineS` (`strict_any_walk`). -/
theorem strict_walk (c : Conf F V) (f : F) (hs : c.s.strict f = true) (hf : f ∈ c.s.fields) :
    ∀ (σ : St F V) (ws : List (Step F V)), isWalk (fun a b => legal c.s f (a f) (b f)) (trace c σ ws) = true := by
  intro σ ws
  rw [trace_eq]
  exact walkE (applyE_legal fun _ _ _ _ _ _ h => engine_legal hs hf h) σ ws

/-! ## The witnesses: an order with a Strict status -/

inductive S | new | paid | shipped | cancelled | onHold | archived
deriving DecidableEq

inductive Fld | status | note
deriving DecidableEq

def pay : Move Fld S := ⟨"pay", .status, [.new], .paid⟩
def ship : Move Fld S := ⟨"ship", .status, [.paid], .shipped⟩
def cancel : Move Fld S := ⟨"cancel", .status, [.new, .paid], .cancelled⟩
def release : Move Fld S := ⟨"release", .status, [.onHold], .paid⟩

/-- The order's schema: `archived` was removed from Values; `onHold` is declared but no move leads to it (rows from
before Strict); `strict` says whether status is Strict. -/
def shop (strict : Bool) : Schema Fld S where
  fields := [.status]
  vals := fun _ => [.new, .paid, .shipped, .cancelled, .onHold]
  dflt := fun _ => .new
  strict := fun f => strict && decide (f = .status)
  moves := [pay, ship, cancel, release]
  anys := []

def open_ (s : Schema Fld S) : Conf Fld S := ⟨s, fun _ _ n => some n.val, fun _ _ => true, fun _ _ _ => true⟩

def vals (st : S) : Fld → S
  | .status => st
  | .note => .new

def at_ (st : S) : St Fld S := ⟨⟨vals st, 1, 0⟩, fun _ => 0⟩

/-- A PATCH (no If-Match) that sets status. -/
def setStatus (v : S) : Cmd Fld S := ⟨2, fun o g => if g = .status then v else o g, none, none⟩
/-- A PATCH that sets the note only. -/
def setNote (v : S) : Cmd Fld S := ⟨2, fun o g => if g = .note then v else o g, none, none⟩

theorem shop_declOk (b : Bool) : DeclOk (shop b) where
  pairs := by cases b <;> decide
  noLoop := by cases b <;> decide
  inVals := by cases b <;> decide
  oneAny := by cases b <;> decide
  anyIn := by cases b <;> decide
  fieldsNodup := by cases b <;> decide
  names := by cases b <;> decide
  notReserved := by cases b <;> decide
  strictOk := by intro f h _; cases b <;> cases f <;> simp_all [shop, pay]

/-- Witnesses of `strict_walk` (every hypothesis holds, both outcomes happen): pay then ship is accepted; new to shipped
is refused (`move_refused`); a removed value `archived` goes back to the Default `new` but not to `paid`; a row in
`onHold` takes `release` and not `ship`, and its note can be edited; with a `MoveAny` new to shipped is accepted. -/
theorem walk_examples :
    ((trace (open_ (shop true)) (at_ .new) [.write (setStatus .paid) 0, .write (setStatus .shipped) 0]).map
      (· .status) = [.new, .paid, .shipped]) ∧
    (engine (open_ (shop true)) (setStatus .shipped) 0 (at_ .new)).code = some .moveRefused ∧
    (engine (open_ (shop true)) (setStatus .new) 0 (at_ .archived)).code = none ∧
    (engine (open_ (shop true)) (setStatus .paid) 0 (at_ .archived)).code = some .moveRefused ∧
    (engine (open_ (shop true)) (setStatus .paid) 0 (at_ .onHold)).code = none ∧
    (engine (open_ (shop true)) (setStatus .shipped) 0 (at_ .onHold)).code = some .moveRefused ∧
    (engine (open_ (shop true)) (setNote .paid) 0 (at_ .onHold)).code = none ∧
    (engine (open_ { shop true with anys := [("force", .status)] }) (setStatus .shipped) 0 (at_ .new)).code = none := by
  decide

/-- What a value reachable from the Default by declared moves is (the false `strict_reachable` asked for this). -/
inductive Reach (s : Schema F V) (f : F) : V → Prop
  | start : Reach s f (s.dflt f)
  | step {a : V} (m : Move F V) : m ∈ s.moves → m.field = f → a ∈ m.frm → Reach s f a → Reach s f m.dst

omit [DecidableEq F] [DecidableEq V] in
theorem reach_cases {s : Schema F V} {f : F} {v : V} (h : Reach s f v) :
    v = s.dflt f ∨ ∃ m ∈ s.moves, m.dst = v := by
  cases h with
  | start => exact .inl rfl
  | step m hm _ _ _ => exact .inr ⟨m, hm, rfl⟩

/-- Control: "`strict_reachable` is false": under Strict a row from before Strict (`onHold`, declared, no move leads to
it) and a row in a removed value (`archived`) are live, accepted records whose value is not reachable from the
Default. -/
theorem strict_reachable_false :
    (engine (open_ (shop true)) (setNote .paid) 0 (at_ .onHold)).code = none ∧ ¬ Reach (shop true) .status S.onHold ∧
    ¬ Reach (shop true) .status S.archived := by
  refine ⟨by decide, ?_, ?_⟩ <;>
  · intro h
    rcases reach_cases h with h | ⟨m, hm, ht⟩
    · cases h
    · simp only [shop, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> cases ht

/-! ## A record born under Strict -/

/-- A create (no Old) with the values `n` after its Hook: accepted iff the Enum check passes and every Strict field holds
its Default (else `move_refused`). The Hook, the Rule and the visibility of a create are not modelled. -/
def createOk (s : Schema F V) (n : F → V) : Bool :=
  (s.fields.all fun f => decide (n f ∈ s.vals f)) && s.fields.all fun f => !s.strict f || decide (n f = s.dflt f)

/-- The values of a record born by a create at `now`, then along any serial order of steps; nothing if the create is
refused. -/
def born (c : Conf F V) (n : F → V) (now : Nat) (d : Nat → Nat) (ws : List (Step F V)) : List (F → V) :=
  if createOk c.s n then trace c ⟨⟨n, 0, now⟩, d⟩ ws else []

theorem apply_legal {c : Conf F V} {f : F} (hs : c.s.strict f = true) (hf : f ∈ c.s.fields) (σ : St F V)
    (w : Step F V) : legal c.s f (σ.row.val f) ((apply c σ w).row.val f) = true := by
  rw [apply_eq]; exact applyE_legal (fun _ _ _ _ _ _ h => engine_legal hs hf h) σ w

theorem legal_reach {s : Schema F V} {f : F} {a b : V} (hl : legal s f a b = true) (hany : ∀ p ∈ s.anys, p.2 ≠ f)
    (ha : Reach s f a) : Reach s f b := by
  simp only [legal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hl
  rcases hl with ((rfl | ⟨m, hm, ⟨h1, h2⟩, h3⟩) | ⟨p, hp, hpf⟩) | ⟨_, rfl⟩
  · exact ha
  · exact h3 ▸ Reach.step m hm h1 h2 ha
  · exact absurd hpf (hany p hp)
  · exact Reach.start

theorem trace_reach {c : Conf F V} {f : F} (hs : c.s.strict f = true) (hf : f ∈ c.s.fields)
    (hany : ∀ p ∈ c.s.anys, p.2 ≠ f) :
    ∀ (σ : St F V) (ws : List (Step F V)), Reach c.s f (σ.row.val f) → ∀ v ∈ trace c σ ws, Reach c.s f (v f) := by
  intro σ ws
  induction ws generalizing σ with
  | nil => intro h v hv; simp only [trace, List.mem_singleton] at hv; exact hv ▸ h
  | cons w ws ih =>
    intro h v hv
    simp only [trace, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h
    · exact ih _ (legal_reach (apply_legal hs hf σ w) hany h) v hv

/-- Rule: "a record created under Strict starts at the Default, so, for a field without `MoveAny`, every value it takes
is reachable from the Default by declared moves (or is the Default again, after a removed value)" (`strict_reachable`,
true for records born under Strict). -/
theorem strict_reachable_born (c : Conf F V) (f : F) (hs : c.s.strict f = true) (hf : f ∈ c.s.fields)
    (hany : ∀ p ∈ c.s.anys, p.2 ≠ f) (n : F → V) (now : Nat) (d : Nat → Nat) (ws : List (Step F V)) :
    ∀ v ∈ born c n now d ws, Reach c.s f (v f) := by
  unfold born
  split
  · rename_i hc
    refine trace_reach hs hf hany _ ws ?_
    simp only [createOk, Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.2 f hf
    simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    simp only [this]; exact Reach.start
  · simp

/-- Witnesses of `strict_reachable_born`: a create at `new` is accepted, at `onHold` refused; born at new, pay then ship
gives new, paid, shipped. -/
theorem born_examples :
    createOk (shop true) (vals .new) = true ∧ createOk (shop true) (vals .onHold) = false ∧
    (born (open_ (shop true)) (vals .new) 0 (fun _ => 0) [.write (setStatus .paid) 0, .write (setStatus .shipped) 0]).map
      (· .status) = [.new, .paid, .shipped] := by
  decide

/-- Control (`hany`): "with a `MoveAny`, a record born at new reaches `onHold`, which no declared move leads to". The
control for the create check is `strict_reachable_false` (a row from before Strict). -/
theorem born_any_breaks :
    (born (open_ { shop true with anys := [("force", .status)] }) (vals .new) 0 (fun _ => 0)
      [.write (setStatus .onHold) 0]).map (· .status) = [.new, .onHold] ∧
    ¬ Reach ({ shop true with anys := [("force", .status)] } : Schema Fld S) .status S.onHold := by
  refine ⟨by decide, fun h => ?_⟩
  rcases reach_cases h with h | ⟨m, hm, ht⟩
  · cases h
  · simp only [shop, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> cases ht

/-- Control: "without Strict the values are not a walk": the flexible field accepts new to shipped. -/
theorem flexible_not_a_walk :
    isWalk (fun a b => legal (shop true) .status (a .status) (b .status))
      (trace (open_ (shop false)) (at_ .new) [.write (setStatus .shipped) 0]) = false := by
  decide

/-! ## `derive_unique` -/

/-- An element of the images of two entries of a list whose concatenated images have no duplicate names one entry. -/
theorem flatMap_nodup_unique {α β : Type} {g : α → List β} :
    ∀ {l : List α} {x y : α} {p : β}, (l.flatMap g).Nodup → x ∈ l → y ∈ l → p ∈ g x → p ∈ g y → x = y
  | [], _, _, _, _, hx, _, _, _ => by simp at hx
  | z :: l, x, y, p, hn, hx, hy, hpx, hpy => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨_, hl, hd⟩ := hn
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd rfl (hd p hpx p (List.mem_flatMap.2 ⟨y, hy', hpy⟩))
    · exact absurd rfl (hd p hpy p (List.mem_flatMap.2 ⟨x, hx', hpx⟩))
    · exact flatMap_nodup_unique hl hx' hy' hpx hpy

omit [DecidableEq V] in
theorem derive_self (s : Schema F V) (f : F) (a : V) [DecidableEq V] : derive s f a a = none := by simp [derive]

/-- Rule: "with the declaration refusals the derived move of any (old, new) is unique when it exists": every declared
move that matches the change is THE derived one (whatever the order of the declarations); the field's `MoveAny` is
derived exactly when no declared pair matches; and a derived name is a matching declared move or the field's
`MoveAny`, never an unchanged field. Uses `pairs`, `noLoop` and `oneAny` of `DeclOk`. -/
theorem derive_unique {s : Schema F V} (hd : DeclOk s) :
    (∀ m ∈ s.moves, ∀ a ∈ m.frm, derive s m.field a m.dst = some m.name) ∧
    (∀ x f a b, (x, f) ∈ s.anys → a ≠ b → (∀ m ∈ s.moves, m.hits f a b = false) → derive s f a b = some x) ∧
    (∀ f a b x, derive s f a b = some x →
      a ≠ b ∧ ((∃ m ∈ s.moves, m.hits f a b = true ∧ m.name = x) ∨ (x, f) ∈ s.anys)) := by
  refine ⟨fun m hm a ha => ?_, fun x f a b hx hab hno => ?_, fun f a b x h => ?_⟩
  · have hab : a ≠ m.dst := fun h => hd.noLoop m hm (h ▸ ha)
    simp only [derive, hab, ↓reduceIte]
    cases hf : s.moves.find? (Move.hits m.field a m.dst) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [Move.hits, ha]) (hf m hm)
    | some m' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Move.hits, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have : m' = m := flatMap_nodup_unique (p := (m.field, a, m.dst)) hd.pairs hm' hm
        (List.mem_map.2 ⟨a, h2, by simp [h1, h3]⟩) (List.mem_map.2 ⟨a, ha, rfl⟩)
      simp [this]
  · simp only [derive, hab, ↓reduceIte]
    have : s.moves.find? (Move.hits f a b) = none := List.find?_eq_none.2 (fun m hm => by simp [hno m hm])
    rw [this]
    cases hf : s.anys.find? (fun p => decide (p.2 = f)) with
    | none => rw [List.find?_eq_none] at hf; exact absurd (by simp) (hf _ hx)
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [decide_eq_true_eq] at he
      have : p = (x, f) := List.inj_on_of_nodup_map hd.oneAny hp hx (by simpa using he)
      simp [this]
  · unfold derive at h
    split_ifs at h with hab
    refine ⟨hab, ?_⟩
    split at h
    · rename_i m hf
      obtain rfl := Option.some.inj h
      exact .inl ⟨m, List.mem_of_find?_eq_some hf, List.find?_some hf, rfl⟩
    · obtain ⟨p, hp, hpx⟩ := Option.map_eq_some_iff.1 h
      have he := List.find?_some hp
      simp only [decide_eq_true_eq] at he
      right
      rw [← hpx, ← he]
      exact List.mem_of_find?_eq_some hp

/-- Rule: "a derived name determines the move": the declared move of that name is the one the change makes, and a
`MoveAny` of that name is the changed field's and no declared move has its name. Uses `names` (with `pairs`, `noLoop`
and `oneAny` through `derive_unique`). -/
theorem name_determines_move {s : Schema F V} (hd : DeclOk s) {f : F} {a b : V} {x : Name}
    (h : derive s f a b = some x) :
    (∀ m ∈ s.moves, m.name = x → m.hits f a b = true) ∧
    (∀ g, (x, g) ∈ s.anys → g = f ∧ ∀ m ∈ s.moves, m.name ≠ x) := by
  obtain ⟨_, hc⟩ := (derive_unique hd).2.2 f a b x h
  have hn := hd.names
  rw [List.nodup_append] at hn
  obtain ⟨hm, ha, hdis⟩ := hn
  have hno : ∀ m ∈ s.moves, ∀ g, (x, g) ∈ s.anys → m.name ≠ x := fun m hm' g hg hmx =>
    hdis _ (List.mem_map.2 ⟨m, hm', rfl⟩) _ (List.mem_map.2 ⟨(x, g), hg, rfl⟩) hmx
  refine ⟨fun m hm' hmx => ?_, fun g hg => ⟨?_, fun m hm' => hno m hm' g hg⟩⟩
  · rcases hc with ⟨m', hm'', hhit, hname⟩ | hany
    · have : m' = m := List.inj_on_of_nodup_map hm hm'' hm' (by simp [hname, hmx])
      exact this ▸ hhit
    · exact absurd hmx (hno m hm' f hany)
  · rcases hc with ⟨m', hm'', _, hname⟩ | hany
    · exact absurd hname (hno m' hm'' g hg)
    · have : (x, g) = (x, f) := List.inj_on_of_nodup_map ha hg hany rfl
      simpa using this

def shipNew : Move Fld S := ⟨"ship", .status, [.new], .cancelled⟩

/-- Control (`names`): "two moves named `ship`, or a `MoveAny` named `ship`: the derived name `ship` is a change the
move `ship` does not make, so a Rule gating `ship` gates it and an outbox consumer cannot tell them apart". -/
theorem name_dup_ambiguous :
    derive { shop true with moves := [ship, shipNew] } .status .new .cancelled = some "ship" ∧
    ship.hits .status .new .cancelled = false ∧
    derive { shop true with anys := [("ship", .status)] } .status .new .shipped = some "ship" ∧
    ship.hits .status .new .shipped = false := by
  decide

/-- Rule: "a write that makes two moves (of two fields) is refused": a committed write makes at most one. -/
theorem two_moves_refused {c : Conf F V} {cmd : Cmd F V} {now : Nat} {σ : St F V} {r : Rec F V} {q : Req F V}
    {ev : Event F V} (h : engine c cmd now σ = .ok r q ev) : (movesOf c.s σ.row.val r.val).length ≤ 1 := by
  have hm := (pipe_ok h).2.1
  simp only [moveOk, coreOk, Bool.and_eq_true] at hm
  simpa using hm.2.1

def send : Move Fld S := ⟨"send", .status, [.paid], .shipped⟩
def touch : Move Fld S := ⟨"touch", .status, [.paid], .paid⟩

/-- Control (`pairs`): "two moves with one (field, from, to): the derived name is the declaration order's, so `send`
matches paid to shipped and is never the Action". -/
theorem duplicate_pair_ambiguous :
    ¬ ∀ m ∈ ({ shop true with moves := [ship, send] } : Schema Fld S).moves, ∀ a ∈ m.frm,
      derive { shop true with moves := [ship, send] } m.field a m.dst = some m.name := by
  intro h
  have := h send (by simp) .paid (by simp [send])
  revert this; decide

/-- Control (`noLoop`): "a self-loop matches an unchanged field, which is no move: `touch` is never derived". -/
theorem self_loop_not_derived :
    ¬ ∀ m ∈ ({ shop true with moves := [touch] } : Schema Fld S).moves, ∀ a ∈ m.frm,
      derive { shop true with moves := [touch] } m.field a m.dst = some m.name := by
  intro h
  have := h touch (by simp) .paid (by simp [touch])
  revert this; decide

/-- Control (`oneAny`): "two `MoveAny` on one field: the second is never derived". -/
theorem two_any_ambiguous :
    derive { shop true with moves := [], anys := [("force", .status), ("skip", .status)] } .status .new .shipped ≠
      some "skip" := by
  decide

def flag : Move Fld S := ⟨"flag", .note, [.new], .paid⟩
/-- Two moved fields, and a Rule that gates `flag` by name. -/
def twoC : Conf Fld S :=
  ⟨{ shop false with fields := [.status, .note], moves := [pay, flag] }, fun _ _ n => some n.val,
    fun q _ => q.action != some "flag", fun _ _ _ => true⟩
def setBoth : Cmd Fld S := ⟨2, fun _ g => match g with | .status => .paid | .note => .paid, none, none⟩

/-- Control (the two-moves refusal): "without it, a write that makes `pay` and `flag` commits with no Action, so the
Rule that gates `flag` is bypassed and the outbox names neither; the real engine refuses it, and refuses `flag`
alone". -/
theorem two_moves_hide_one :
    (pipe { oneMove := false } twoC setBoth 0 (at_ .new)).action = some none ∧
    (engine twoC setBoth 0 (at_ .new)).code = some .moveRefused ∧
    (engine twoC (setNote .paid) 0 (at_ .new)).code = some .forbidden := by
  decide

/-! ## The action route is a PATCH -/

/-- The action route is the PATCH of its body, then its From check (a route with If-Match). -/
theorem route_then_from (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) (hm : cmd.ifMatch.isSome = true) :
    engine c cmd now σ = match engine c (asPatch cmd) now σ with
      | .ok r q ev =>
        if (match cmd.route with | some a => a.fromOk σ.row.val | none => true) then .ok r q ev else .stop .moveRefused
      | .stop k => .stop k := by
  obtain ⟨actor, body, ifm, route⟩ := cmd
  simp only [Option.isSome_iff_exists] at hm
  obtain ⟨v, rfl⟩ := hm
  cases route with
  | none => simp only [asPatch]; split <;> simp_all
  | some a =>
    simp only [engine, pipe, asPatch, routeOk, actOf, Option.isSome_some, Option.isNone_some, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : c.vis actor σ.row σ.db = true
    · by_cases h2 : v = σ.row.ver
      · subst h2
        simp only [h1, Option.any_some, ne_eq, not_true_eq_false, decide_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        split
        · rfl
        · split_ifs <;> simp_all
      · simp [h1, h2]
    · simp [h1]

/-- Rule: "an action route's observable effect equals the PATCH it computes": for an old value in From, the answer,
the stored record, the Request the Rule sees (its Action, derived) and the event are those of the PATCH of the same
body. -/
theorem action_is_a_patch (c : Conf F V) (actor : Actor) (a : Act F V) (inp : F → Option V) (v now : Nat)
    (σ : St F V) (h : a.fromOk σ.row.val = true) :
    engine c (actionCmd actor a inp v) now σ = engine c (asPatch (actionCmd actor a inp v)) now σ := by
  rw [route_then_from c _ now σ rfl]
  split <;> simp_all [actionCmd]

/-- Rule: "a value outside From of an action gets `move_refused`, never a state change": the action never commits,
and answers `move_refused` whenever the PATCH of the same body would commit. -/
theorem absent_action_refused (c : Conf F V) (actor : Actor) (m : Move F V) (inp : F → Option V) (v now : Nat)
    (σ : St F V) (h : σ.row.val m.field ∉ m.frm) :
    (engine c (actionCmd actor (.move m) inp v) now σ).code ≠ none ∧
    ((engine c (asPatch (actionCmd actor (.move m) inp v)) now σ).code = none →
      (engine c (actionCmd actor (.move m) inp v) now σ).code = some .moveRefused) := by
  rw [route_then_from c _ now σ rfl]
  have hf : (Act.move m).fromOk σ.row.val = false := by simp [Act.fromOk, h]
  split <;> simp_all [actionCmd, Out.code]

/-- A Rule that lets only the manager (actor 1) ship, by name. -/
def gateShip : Conf Fld S :=
  ⟨shop true, fun _ _ n => some n.val, fun q _ => q.action != some "ship" || q.actor == 1, fun _ _ _ => true⟩
def none_ : Fld → Option S := fun _ => none

/-- Control (the derivation): "with the Action named by the route, Bob's `PATCH {status: shipped}` bypasses the Rule that
gates `ship` and its event has no Action; with the derivation it is refused like the route, and the manager's PATCH
carries `ship` as the route does". -/
theorem action_named_by_route_bypassed :
    (pipe { derive := false } gateShip (setStatus .shipped) 0 (at_ .paid)).action = some none ∧
    (engine gateShip (setStatus .shipped) 0 (at_ .paid)).code = some .forbidden ∧
    (engine gateShip (actionCmd 2 (.move ship) none_ 1) 0 (at_ .paid)).code = some .forbidden ∧
    (engine gateShip { setStatus .shipped with actor := 1 } 0 (at_ .paid)).action = some (some "ship") ∧
    (engine gateShip (actionCmd 1 (.move ship) none_ 1) 0 (at_ .paid)).action = some (some "ship") := by
  decide

/-- Control (the derivation, on `action_is_a_patch` itself): "with the Action named by the route, Bob's `ship` route
and the PATCH of its body answer differently (403 against a commit)". -/
theorem action_is_a_patch_needs_derive :
    pipe { derive := false } gateShip (actionCmd 2 (.move ship) none_ 1) 0 (at_ .paid) ≠
      pipe { derive := false } gateShip (asPatch (actionCmd 2 (.move ship) none_ 1)) 0 (at_ .paid) := by
  intro h; have := congrArg Out.code h; revert this; decide

/-- Control (the From check): "on a flexible field the PATCH of `pay`'s body moves shipped to paid; the action route
refuses it" (the RT18 law `advertised_iff_from` said only that the control is drawn by From). -/
theorem from_check_needed :
    (engine (open_ (shop false)) (asPatch (actionCmd 2 (.move pay) none_ 1)) 0 (at_ .shipped)).code = none ∧
    (engine (open_ (shop false)) (actionCmd 2 (.move pay) none_ 1) 0 (at_ .shipped)).code = some .moveRefused := by
  decide

/-! ## `offered_implies_accepted` -/

/-- The probe of a move without input at a snapshot: the pipeline without the commit, with If-Match the record's
version, run with or without the Hook. -/
def offered (hk : Bool) (c : Conf F V) (actor : Actor) (a : Act F V) (t0 : Nat) (σ : St F V) : Bool :=
  (pipe { hook := hk } c (actionCmd actor a (fun _ => none) σ.row.ver) t0 σ).code = none

/-- Accepted by the engine, before the commit (a unique index may still refuse at commit). -/
def acceptedByEngine (c : Conf F V) (actor : Actor) (a : Act F V) (v t1 : Nat) (σ : St F V) : Bool :=
  (engine c (actionCmd actor a (fun _ => none) v) t1 σ).code = none

/-- The Rule and the visibility read the database only at `ks`. -/
def Reads (c : Conf F V) (ks : List Nat) : Prop :=
  ∀ d d' : Nat → Nat, (∀ k ∈ ks, d k = d' k) → (∀ q, c.rule q d = c.rule q d') ∧ ∀ a r, c.vis a r d = c.vis a r d'

/-- The Rule ignores the stamp (`updated_at`) of New. -/
def StampBlind (rule : Rule F V) : Prop := ∀ q d t, rule { q with new := { q.new with stamp := t } } d = rule q d

/-- The Rule does not depend on the clock: it ignores `Request.At`. -/
def AtBlind (rule : Rule F V) : Prop := ∀ q d t, rule { q with time := t } d = rule q d

/-- The Hook ignores the stamp (`updated_at`) of the record it is given. -/
def HookStampBlind (hook : Hook F V) : Prop := ∀ a o n t, hook a o { n with stamp := t } = hook a o n

/-- The answer of the engine depends on the snapshot only through the record and the read set, and not on the time,
for a Rule blind to the stamp. -/
theorem code_congr {c : Conf F V} {ks : List Nat} (hr : Reads c ks) (hst : StampBlind c.rule)
    (hat : AtBlind c.rule) (hhs : HookStampBlind c.hook) (cmd : Cmd F V)
    {t0 t1 : Nat} {σ σ' : St F V} (hrow : σ'.row = σ.row) (hdb : ∀ k ∈ ks, σ'.db k = σ.db k) :
    (engine c cmd t1 σ').code = (engine c cmd t0 σ).code := by
  obtain ⟨hrule, hvis⟩ := hr σ'.db σ.db hdb
  have hs : ∀ (a : Actor) (act : Option Name) (o : Rec F V) (n : F → V) (w : Nat),
      c.rule ⟨a, act, o, ⟨n, w, t1⟩, t1⟩ σ'.db = c.rule ⟨a, act, o, ⟨n, w, t0⟩, t0⟩ σ.db := by
    intro a act o n w
    rw [hrule]
    exact (hat ⟨a, act, o, ⟨n, w, t1⟩, t0⟩ σ.db t1).trans (hst ⟨a, act, o, ⟨n, w, t0⟩, t0⟩ σ.db t1)
  have hk : ∀ (a : Actor) (o : F → V) (n : F → V) (w : Nat), c.hook a o ⟨n, w, t1⟩ = c.hook a o ⟨n, w, t0⟩ :=
    fun a o n w => hhs a o ⟨n, w, t0⟩ t1
  simp only [engine, pipe, hrow, hvis, hs, hk]
  split_ifs <;> try rfl
  split <;> try rfl
  split_ifs <;> rfl

/-- Rule: "a control offered at a snapshot is accepted later by the engine" (before commit), for a move without input,
at a later snapshot `σ'` and time `t1` with the same record and If-Match the probed version, if: the probe runs the
Hook (`hh`); the record is the probed one (`hrow`); the reads of the Rule and of the visibility are unchanged (`hdb`);
the Rule does not depend on the clock, neither through `Request.At` (`hat`) nor through the stamp of New (`hst`); the
Hook ignores the stamp (`hhs`). The model's Rule and Hook are pure functions of their arguments, so the clock reaches
them only through `Request.At` and the stamp, both the one `now` of the request (one instant per call: the probe's
Rule sees `t0` twice, the write's `t1` twice).
What it does NOT say: that a control offered under a Rule that reads the clock is honoured (a grant that ends between
the probe and the write: `probe_reads_clock`; policy.md says such a rule may offer a control the write refuses); that
the write commits (a unique index may refuse at commit); anything when the record or the read set changed
(`probe_row_changed`, `probe_reads_changed`, `probe_vis_changed`); anything for a move with Input. The Hook here gets
no `Request.At`: a Go Hook that reads the clock needs the same hypothesis as the Rule. Non-vacuity: `offered_witness`. -/
theorem offered_implies_accepted {c : Conf F V} {ks : List Nat} {hk : Bool} {actor : Actor} {a : Act F V}
    {t0 t1 : Nat} {σ σ' : St F V} (hh : hk = true) (hr : Reads c ks) (hst : StampBlind c.rule)
    (hat : AtBlind c.rule) (hhs : HookStampBlind c.hook)
    (hrow : σ'.row = σ.row) (hdb : ∀ k ∈ ks, σ'.db k = σ.db k) (ho : offered hk c actor a t0 σ = true) :
    acceptedByEngine c actor a σ.row.ver t1 σ' = true := by
  subst hh
  simp only [offered, acceptedByEngine, decide_eq_true_eq] at ho ⊢
  rw [code_congr hr hst hat hhs _ hrow hdb (t0 := t0)]
  exact ho

/-- A Rule that reads a membership row (key 0) and nothing of the clock. -/
def memberC : Conf Fld S := ⟨shop true, fun _ _ n => some n.val, fun _ d => d 0 == 1, fun _ _ _ => true⟩

theorem memberC_hyps : Reads memberC [0] ∧ StampBlind memberC.rule ∧ AtBlind memberC.rule ∧
    HookStampBlind memberC.hook :=
  ⟨fun d d' h => ⟨fun _ => by simp [memberC, h 0 (by simp)], fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-- Non-vacuity of `offered_implies_accepted`: every hypothesis holds for `memberC` (a Rule that reads a membership),
the control `pay` is offered at time 0, and accepted at time 500 on a snapshot whose other rows changed. -/
theorem offered_witness :
    offered true memberC 2 (.move pay) 0 { at_ .new with db := fun _ => 1 } = true ∧
    acceptedByEngine memberC 2 (.move pay) 1 500 { at_ .new with db := fun k => if k = 0 then 1 else 7 } = true := by
  decide

/-- A grant that ends at time 100: the Rule reads `Request.At`, and neither the stamp nor the database. -/
def clockC : Conf Fld S := ⟨shop true, fun _ _ n => some n.val, fun q _ => decide (q.time < 100), fun _ _ _ => true⟩

/-- Control (`hat`): "a Rule that reads the clock (a grant ending at 100): offered at 50, refused at 150 on the same
record, while every other hypothesis holds" (`clockC_hyps`). -/
theorem probe_reads_clock :
    offered true clockC 2 (.move pay) 50 (at_ .new) = true ∧
    acceptedByEngine clockC 2 (.move pay) 1 150 (at_ .new) = false := by
  decide

theorem clockC_hyps : Reads clockC [] ∧ StampBlind clockC.rule ∧ HookStampBlind clockC.hook ∧ ¬ AtBlind clockC.rule :=
  ⟨fun _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => by
    have := h ⟨2, none, ⟨vals .new, 1, 0⟩, ⟨vals .new, 1, 0⟩, 0⟩ (fun _ => 0) 150
    revert this; decide⟩

/-- A Hook that turns `pay` into a jump to shipped. -/
def skipHook : Conf Fld S :=
  ⟨shop true, fun _ _ n => some (fun g => if g = .status ∧ n.val .status = .paid then .shipped else n.val g), fun _ _ => true,
    fun _ _ _ => true⟩

/-- Control (`hk`): "a probe without the Hook offers `pay`, and the engine refuses it (the Hook makes new to shipped)". -/
theorem probe_without_hook :
    offered false skipHook 2 (.move pay) 0 (at_ .new) = true ∧
    acceptedByEngine skipHook 2 (.move pay) 1 0 (at_ .new) = false := by
  decide

/-- Control (`hdb`): "a Rule that reads a membership: offered while the member row exists, refused once it is
deleted". -/
theorem probe_reads_changed :
    offered true memberC 2 (.move pay) 0 { at_ .new with db := fun _ => 1 } = true ∧
    acceptedByEngine memberC 2 (.move pay) 1 0 (at_ .new) = false := by
  decide

def stampC : Conf Fld S := ⟨shop true, fun _ _ n => some n.val, fun q _ => decide (q.new.stamp < 100), fun _ _ _ => true⟩

/-- Control (`hst`): "a Rule that reads `updated_at`: offered at time 50, refused at 150 on the same record". -/
theorem probe_reads_stamp :
    offered true stampC 2 (.move pay) 50 (at_ .new) = true ∧
    acceptedByEngine stampC 2 (.move pay) 1 150 (at_ .new) = false := by
  decide

def hookStampC : Conf Fld S :=
  ⟨shop true, fun _ _ n => if n.stamp < 100 then some n.val else none, fun _ _ => true, fun _ _ _ => true⟩

/-- `probe_reads_stamp` drops only `hst`: its Rule ignores `Request.At`. -/
theorem stampC_atBlind : AtBlind stampC.rule := fun _ _ _ => rfl

/-- Control (`hhs`): "a Hook that refuses from time 100 on (outside business hours): offered at 50, refused at 150 on
the same record". -/
theorem probe_hook_reads_stamp :
    offered true hookStampC 2 (.move pay) 50 (at_ .new) = true ∧
    acceptedByEngine hookStampC 2 (.move pay) 1 150 (at_ .new) = false := by
  decide

/-- Control (`hrow`): "the record moved on (version 2) since the probe: the probed If-Match answers 412". -/
theorem probe_row_changed :
    offered true (open_ (shop true)) 2 (.move pay) 0 (at_ .new) = true ∧
    (engine (open_ (shop true)) (actionCmd 2 (.move pay) (fun _ => none) 1) 0
      { at_ .new with row := ⟨vals .new, 2, 0⟩ }).code = some .preconditionFailed := by
  decide

def visMemberC : Conf Fld S := ⟨shop true, fun _ _ n => some n.val, fun _ _ => true, fun _ _ d => d 0 == 1⟩

/-- Control (`hdb`, the visibility half): "a get scope that reads a membership: offered while it exists, 404 once it is
deleted". -/
theorem probe_vis_changed :
    offered true visMemberC 2 (.move pay) 0 { at_ .new with db := fun _ => 1 } = true ∧
    (engine visMemberC (actionCmd 2 (.move pay) (fun _ => none) 1) 0 (at_ .new)).code = some .notFound := by
  decide

/-! ## `order_of_checks` -/

/-- Rule: "visibility, then If-Match, then the Hook, then the Rule, then `move_refused`": a hidden record is 404, an
action without If-Match 428, a stale client 412, whatever the record holds; `move_refused` is answered only when the
record is visible, If-Match is absent or fresh, the Hook accepted, the Enum check passed and the Rule allowed. -/
theorem order_of_checks (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) :
    (c.vis cmd.actor σ.row σ.db = false → engine c cmd now σ = .stop .notFound) ∧
    (c.vis cmd.actor σ.row σ.db = true → cmd.route.isSome = true → cmd.ifMatch = none →
      engine c cmd now σ = .stop .preconditionRequired) ∧
    (c.vis cmd.actor σ.row σ.db = true → ∀ v, cmd.ifMatch = some v → v ≠ σ.row.ver →
      engine c cmd now σ = .stop .preconditionFailed) ∧
    ((engine c cmd now σ).code = some .moveRefused →
      c.vis cmd.actor σ.row σ.db = true ∧ (cmd.ifMatch = none ∨ cmd.ifMatch = some σ.row.ver) ∧
      ∃ n, c.hook cmd.actor σ.row.val ⟨cmd.body σ.row.val, σ.row.ver + 1, now⟩ = some n ∧ (∀ f ∈ c.s.fields, n f ∈ c.s.vals f) ∧
        c.rule ⟨cmd.actor, single (movesOf c.s σ.row.val n), σ.row, ⟨n, σ.row.ver + 1, now⟩, now⟩ σ.db = true) := by
  refine ⟨fun hv => by simp [engine, pipe, hv], fun hv hr hi => by simp [engine, pipe, hv, hr, hi],
    fun hv v hi hne => by simp [engine, pipe, hv, hi, hne], fun h => ?_⟩
  by_cases h1 : c.vis cmd.actor σ.row σ.db = true
  swap
  · simp [engine, pipe, h1, Out.code] at h
  refine ⟨h1, ?_⟩
  have h2 : (cmd.route.isSome && cmd.ifMatch.isNone) = false := by
    cases hr : cmd.route.isSome <;> cases hi : cmd.ifMatch <;> simp_all [engine, pipe, Out.code]
  have hi : cmd.ifMatch = none ∨ cmd.ifMatch = some σ.row.ver := by
    cases hi : cmd.ifMatch with
    | none => exact .inl rfl
    | some v =>
      by_cases hv : v = σ.row.ver
      · exact .inr (by rw [hv])
      · simp [engine, pipe, h1, hi, hv, Out.code] at h
  refine ⟨hi, ?_⟩
  have h3 : cmd.ifMatch.any (fun v => decide (v ≠ σ.row.ver)) = false := by rcases hi with hi | hi <;> simp [hi]
  cases hH : c.hook cmd.actor σ.row.val ⟨cmd.body σ.row.val, σ.row.ver + 1, now⟩ with
  | none =>
    simp only [engine, pipe, h1, h2, h3, hH, Out.code, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | some n =>
    refine ⟨n, rfl, ?_⟩
    cases hE : c.s.fields.all (fun f => decide (n f ∈ c.s.vals f))
    · simp only [engine, pipe, h1, h2, h3, hH, hE, Out.code, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] at h
      cases h
    · refine ⟨by simpa using hE, ?_⟩
      cases hR : c.rule ⟨cmd.actor, single (movesOf c.s σ.row.val n), σ.row, ⟨n, σ.row.ver + 1, now⟩, now⟩ σ.db
      · simp only [engine, pipe, actOf, h1, h2, h3, hH, hE, hR, Out.code, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte] at h
        cases h
      · rfl

/-- Rule: "no existence oracle": two hidden snapshots answer the same, whatever their records. -/
theorem hidden_no_oracle (c : Conf F V) (cmd : Cmd F V) (now now' : Nat) (σ σ' : St F V)
    (h : c.vis cmd.actor σ.row σ.db = false) (h' : c.vis cmd.actor σ'.row σ'.db = false) :
    engine c cmd now σ = engine c cmd now' σ' := by
  rw [(order_of_checks c cmd now σ).1 h, (order_of_checks c cmd now' σ').1 h']

/-- Control: the move check before If-Match (the order the strict seat measured first). -/
def movesBeforeIfMatch (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) : Out F V :=
  if !c.vis cmd.actor σ.row σ.db then .stop .notFound
  else if !moveOk {} c cmd σ.row.val (cmd.body σ.row.val) then .stop .moveRefused else engine c cmd now σ

/-- Control: the move check before visibility. -/
def movesBeforeVis (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) : Out F V :=
  if !moveOk {} c cmd σ.row.val (cmd.body σ.row.val) then .stop .moveRefused else engine c cmd now σ

def hiddenC : Conf Fld S := ⟨shop true, fun _ _ n => some n.val, fun _ _ => true, fun _ _ _ => false⟩

/-- Control: "with the move check before If-Match a stale client (If-Match 0 on version 1) hears `move_refused`, not
412". -/
theorem moves_before_if_match :
    (movesBeforeIfMatch (open_ (shop true)) (actionCmd 2 (.move ship) none_ 0) 0 (at_ .new)).code =
      some .moveRefused ∧
    (engine (open_ (shop true)) (actionCmd 2 (.move ship) none_ 0) 0 (at_ .new)).code = some .preconditionFailed := by
  decide

/-- Control: "with the move check before visibility a hidden record answers 400 when shipped and 404 when paid (an
oracle of its state); the engine answers 404 to both". -/
theorem moves_before_visibility :
    (movesBeforeVis hiddenC (actionCmd 2 (.move cancel) none_ 1) 0 (at_ .shipped)).code = some .moveRefused ∧
    (movesBeforeVis hiddenC (actionCmd 2 (.move cancel) none_ 1) 0 (at_ .paid)).code = some .notFound ∧
    (engine hiddenC (actionCmd 2 (.move cancel) none_ 1) 0 (at_ .shipped)).code = some .notFound := by
  decide

/-! ## `outbox_action` -/

/-- Rule: "the event of a committed write carries `Action` = the derived move, on every route", the Action the Rule
saw, and the Old and New of the write. -/
theorem outbox_action {c : Conf F V} {cmd : Cmd F V} {now : Nat} {σ : St F V} {r : Rec F V} {q : Req F V}
    {ev : Event F V} (h : engine c cmd now σ = .ok r q ev) :
    ev.action = single (movesOf c.s σ.row.val r.val) ∧ q.action = ev.action ∧ ev.old = σ.row.val ∧
      ev.new = r.val := by
  obtain ⟨_, _, _, hq, he, _⟩ := pipe_ok h
  subst hq he
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem filterMap_single {α β : Type} {g : α → Option β} {x : α} {b : β} :
    ∀ {l : List α}, l.Nodup → x ∈ l → g x = some b → (∀ y ∈ l, y ≠ x → g y = none) → l.filterMap g = [b]
  | [], _, hx, _, _ => by simp at hx
  | z :: l, hl, hx, hgx, hgo => by
    rw [List.nodup_cons] at hl
    by_cases hz : z = x
    · subst hz
      have : l.filterMap g = [] := List.filterMap_eq_nil_iff.2
        (fun y hy => hgo y (List.mem_cons_of_mem _ hy) (fun h => hl.1 (h ▸ hy)))
      simp [hgx, this]
    · have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm hz
        · exact h
      rw [List.filterMap_cons, hgo z (by simp) hz]
      exact filterMap_single hl.2 hx' hgx (fun y hy => hgo y (List.mem_cons_of_mem _ hy))

/-- Rule: "a committed write that makes the declared move `m` (its field from a value of From to To, no other moved
field changed) carries `Action = m` on every route" (a raw PATCH, a PUT, a batch item, a Hook's output included). -/
theorem outbox_action_declared {c : Conf F V} (hd : DeclOk c.s) {m : Move F V} (hm : m ∈ c.s.moves) {cmd : Cmd F V}
    {now : Nat} {σ : St F V} {r : Rec F V} {q : Req F V} {ev : Event F V} (h : engine c cmd now σ = .ok r q ev)
    (ha : σ.row.val m.field ∈ m.frm) (hb : r.val m.field = m.dst)
    (hother : ∀ f ∈ c.s.fields, f ≠ m.field → r.val f = σ.row.val f) : ev.action = some m.name ∧ q.action = ev.action := by
  obtain ⟨h1, h2, _⟩ := outbox_action h
  refine ⟨?_, h2⟩
  rw [h1]
  have : movesOf c.s σ.row.val r.val = [m.name] := by
    unfold movesOf
    refine filterMap_single hd.fieldsNodup (hd.inVals m hm).1 ?_ ?_
    · rw [hb]; exact (derive_unique hd).1 m hm _ ha
    · intro y _ hy; rw [hother y ‹_› hy]; exact derive_self _ _ _
  rw [this]; rfl


theorem single_eq_some {l : List Name} {x : Name} (h : single l = some x) : l = [x] := by
  match l, h with
  | [y], h => simp only [single, Option.some.injEq] at h; rw [h]

/-- Rule: "the name in the event determines the move": a committed write whose event carries `x`, with `x` the name of
the declared move `m`, moved `m`'s field from a value of From to To, on every route. -/
theorem outbox_names_the_move {c : Conf F V} (hd : DeclOk c.s) {cmd : Cmd F V} {now : Nat} {σ : St F V}
    {r : Rec F V} {q : Req F V} {ev : Event F V} (h : engine c cmd now σ = .ok r q ev) {x : Name}
    (hx : ev.action = some x) {m : Move F V} (hm : m ∈ c.s.moves) (hmx : m.name = x) :
    σ.row.val m.field ∈ m.frm ∧ r.val m.field = m.dst := by
  obtain ⟨h1, _⟩ := outbox_action h
  rw [hx] at h1
  have hl := single_eq_some h1.symm
  have : x ∈ movesOf c.s σ.row.val r.val := by rw [hl]; simp
  obtain ⟨f, _, hf⟩ := List.mem_filterMap.1 this
  have hh := (name_determines_move hd hf).1 m hm hmx
  simp only [Move.hits, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨rfl, h2⟩, h3⟩ := hh
  exact ⟨h2, h3.symm⟩

/-! ## 18.2L L1: an Immutable field changes only by the move a command names, through its Input -/

/-- A declaration's `Input`, by move name (`Move.Input`; 18.2a lets it hold an Immutable field). -/
abbrev Inputs (F : Type) := Name → List F

/-- `checkImmutable` as 18.2a changes it (`engine/prepare.go`, on the values the Hook answers): each declared field
(`flds`) that is Immutable (`imm`) keeps its old value, unless it is in the Input of the move `named`. -/
def immOk (flds : List F) (imm : F → Bool) (ins : Inputs F) (named : Option Name) (o n : F → V) : Bool :=
  flds.all fun f => !imm f || decide (n f = o f) || named.any fun x => decide (f ∈ ins x)

/-- The Hook, then the Immutable check on its answer; `pick o n` is the move whose Input the check skips. -/
def immHook (flds : List F) (imm : F → Bool) (ins : Inputs F) (pick : (F → V) → (F → V) → Option Name)
    (h : Hook F V) : Hook F V :=
  fun a o r => (h a o r).bind fun n => if immOk flds imm ins (pick o n) o n then some n else none

/-- z0 after 18.2a: the check skips the Input of the move the command NAMES (its route: `POST /{id}/{name}` or
`Tx.Move`, Go's `wantKey`), never of a move derived from the values. A 400 `immutable` is the model's `invalid`. -/
def engineI (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (cmd : Cmd F V) (now : Nat)
    (σ : St F V) : Out F V :=
  engine { c with hook := immHook flds imm ins (fun _ _ => cmd.route.map Act.name) c.hook } cmd now σ

/-- A committed write's values are the Hook's answer on the body. -/
theorem engine_hook {c : Conf F V} {cmd : Cmd F V} {now : Nat} {σ : St F V} {r : Rec F V} {q : Req F V}
    {ev : Event F V} (h : engine c cmd now σ = .ok r q ev) :
    c.hook cmd.actor σ.row.val ⟨cmd.body σ.row.val, σ.row.ver + 1, now⟩ = some r.val := by
  unfold engine pipe at h
  split_ifs at h <;>
  · split at h
    · cases h
    · rename_i n hn
      split_ifs at h
      all_goals first | (cases h; done) | (cases h; simp_all)

/-- Rule (18.2L L1): "an Immutable field changes only by a move that is named (route, `Tx.Move`) and whose Input holds
it, never by a derived move; it covers the Hook's changes". A committed write that ends with another value of an
Immutable field than the record had, whatever its body and its Hook, came by a command whose route names a move with
that field in its Input. -/
theorem immutable_only_by_named_input (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V)
    (cmd : Cmd F V) (now : Nat) (σ : St F V) {r : Rec F V} {q : Req F V} {ev : Event F V}
    (h : engineI flds imm ins c cmd now σ = .ok r q ev) :
    ∀ f ∈ flds, imm f = true → r.val f ≠ σ.row.val f → ∃ a, cmd.route = some a ∧ f ∈ ins a.name := by
  intro f hf hi hne
  have hh := engine_hook h
  simp only [immHook] at hh
  cases hb : c.hook cmd.actor σ.row.val ⟨cmd.body σ.row.val, σ.row.ver + 1, now⟩ with
  | none => simp [hb] at hh
  | some n =>
    simp only [hb, Option.bind_some] at hh
    split_ifs at hh with hok
    simp only [Option.some.injEq] at hh; subst hh
    have := (List.all_eq_true.1 hok) f hf
    cases hr : cmd.route with
    | none => simp [hi, hne, hr] at this
    | some a => exact ⟨a, rfl, by simpa [hi, hne, hr] using this⟩

/-- Rule (18.2L L1, the derived move): "a write that names no move (a PATCH, a PUT, a batch item, a Hook's Writer
write) keeps every Immutable field, whatever move its values derive and whatever its Hook answers". -/
theorem unnamed_keeps_immutable (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V)
    (cmd : Cmd F V) (now : Nat) (σ : St F V) {r : Rec F V} {q : Req F V} {ev : Event F V}
    (hr : cmd.route = none) (h : engineI flds imm ins c cmd now σ = .ok r q ev) :
    ∀ f ∈ flds, imm f = true → r.val f = σ.row.val f := by
  intro f hf hi
  by_contra hne
  obtain ⟨a, ha, -⟩ := immutable_only_by_named_input flds imm ins c cmd now σ h f hf hi hne
  simp [hr] at ha

/-- `OpMove` (`engine/move.go`): the body may name only the move's Input, else 400 `unknown_field` (a MoveAny's value
of its field is its To, carried by `Act.any`); the command is the action route's. -/
def opMove (flds : List F) (ins : Inputs F) (actor : Actor) (a : Act F V) (inp : F → Option V) (v : Nat) :
    Option (Cmd F V) :=
  if flds.all fun g => (inp g).isNone || decide (g ∈ ins a.name) then some (actionCmd actor a inp v) else none

/-- Rule (18.2L L1, the body): "a named move's body sets only its Input, plus its Field": the command `OpMove` makes
names the action, and its body keeps every declared field that is neither the action's field (none for an action of
no Enum: then the body sets its Input alone) nor in its Input. -/
theorem named_body_sets_input (flds : List F) (ins : Inputs F) (actor : Actor) (a : Act F V) (inp : F → Option V)
    (v : Nat) (cmd : Cmd F V) (h : opMove flds ins actor a inp v = some cmd) :
    cmd.route = some a ∧ ∀ o, ∀ g ∈ flds, a.field ≠ some g → g ∉ ins a.name → cmd.body o g = o g := by
  unfold opMove at h
  split_ifs at h with hall
  cases h
  refine ⟨rfl, fun o g hg hf hi => ?_⟩
  have := (List.all_eq_true.1 hall) g hg
  simp only [hi, decide_false, Bool.or_false, Option.isNone_iff_eq_none] at this
  cases a with
  | move m =>
    have hne : g ≠ m.field := fun e => hf (by simp [Act.field, Act.sets, e])
    simp [actionCmd, actBody, Act.sets, hne, this]
  | any n f t =>
    have hne : g ≠ f := fun e => hf (by simp [Act.field, Act.sets, e])
    simp [actionCmd, actBody, Act.sets, hne, this]
  | plain n => simp [actionCmd, actBody, Act.sets, this]

/-- `OpMove` with no Input check (the mutant of the body law). -/
def opMoveLoose (actor : Actor) (a : Act F V) (inp : F → Option V) (v : Nat) : Option (Cmd F V) :=
  some (actionCmd actor a inp v)

/-- The order's note is Immutable; `ship` and the action of no Enum `verify` have the Input note, `pay` none. -/
def imm1 : Fld → Bool := fun g => decide (g = .note)
def ins1 : Inputs Fld := fun x => if x = "ship" ∨ x = "verify" then [.note] else []
def flds1 : List Fld := [.status, .note]

def noteOf : Out Fld S → Option S
  | .ok r _ _ => some (r.val .note)
  | .stop _ => none

/-- A Hook that writes the note. -/
def noteHook (c : Conf Fld S) : Conf Fld S :=
  { c with hook := fun _ _ r => some fun g => if g = .note then .cancelled else r.val g }

def inpNote : Fld → Option S := fun g => if g = .note then some .paid else none

/-- A PATCH from paid that sets status shipped and the note: its values derive `ship`. -/
def patch2 : Cmd Fld S := ⟨2, fun _ g => match g with | .status => .shipped | .note => .paid, none, none⟩

/-- Witness (L1): `POST /{id}/ship` with the note in its body changes the note; `pay`'s body may not name it; a PATCH
of the same values (deriving `ship`) is refused; the Hook cannot open the note under `pay`, and its change is the
move's under `ship`; a PATCH that keeps the note commits. -/
theorem immutable_witness :
    (opMove flds1 ins1 2 (.move ship) inpNote 1).map
      (fun cmd => noteOf (engineI flds1 imm1 ins1 (open_ (shop true)) cmd 0 (at_ .paid))) = some (some .paid) ∧
    (opMove flds1 ins1 2 (.move pay) inpNote 1).isNone = true ∧
    (engineI flds1 imm1 ins1 (open_ (shop true)) patch2 0 (at_ .paid)).code = some .invalid ∧
    (engineI flds1 imm1 ins1 (noteHook (open_ (shop true))) (actionCmd 2 (.move pay) (fun _ => none) 1) 0
      (at_ .new)).code = some .invalid ∧
    noteOf (engineI flds1 imm1 ins1 (noteHook (open_ (shop true))) (actionCmd 2 (.move ship) (fun _ => none) 1) 0
      (at_ .paid)) = some .cancelled ∧
    (engineI flds1 imm1 ins1 (open_ (shop true)) (setStatus .shipped) 0 (at_ .paid)).code = none := by
  decide

/-- The check skips the Input of the DERIVED move (the mutant of "named"). -/
def engineD (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (cmd : Cmd F V) (now : Nat)
    (σ : St F V) : Out F V :=
  engine { c with hook := immHook flds imm ins (fun o n => single (movesOf c.s o n)) c.hook } cmd now σ

/-- The check on the body, before the Hook (the mutant of "after the Hook"). -/
def bodyHook (flds : List F) (imm : F → Bool) (ins : Inputs F) (named : Option Name) (h : Hook F V) : Hook F V :=
  fun a o r => if immOk flds imm ins named o r.val = true then h a o r else none

def engineB (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (cmd : Cmd F V) (now : Nat)
    (σ : St F V) : Out F V :=
  engine { c with hook := bodyHook flds imm ins (cmd.route.map Act.name) c.hook } cmd now σ

/-- Control (L1): "skip the derived move's Input": the PATCH whose values derive `ship` changes the note, with no
named move. "Check the body, not the Hook's answer": under `pay` the Hook writes the note and it commits. z0 refuses
both (`immutable_witness`), so each mutant fails `immutable_only_by_named_input`. -/
theorem immutable_controls :
    noteOf (engineD flds1 imm1 ins1 (open_ (shop true)) patch2 0 (at_ .paid)) = some .paid ∧
    patch2.route.isNone = true ∧
    noteOf (engineB flds1 imm1 ins1 (noteHook (open_ (shop true))) (actionCmd 2 (.move pay) (fun _ => none) 1) 0
      (at_ .new)) = some .cancelled ∧
    ins1 (Act.name (.move pay : Act Fld S)) = [] := by
  decide

def inpStatus : Fld → Option S := fun g => if g = .status then some .shipped else none

/-- Witness (L1, an action of no Enum): `POST /{id}/verify` with the note in its body changes the note and leaves the
status; a PATCH of the same values is refused; a body naming the status (no Input of `verify`) is refused. -/
theorem plain_action_witness :
    (opMove flds1 ins1 2 (.plain "verify") inpNote 1).map
      (fun cmd => noteOf (engineI flds1 imm1 ins1 (open_ (shop true)) cmd 0 (at_ .paid))) = some (some .paid) ∧
    (opMove flds1 ins1 2 (.plain "verify") inpNote 1).map (fun cmd => cmd.body (vals .paid) .status) =
      some .paid ∧
    (engineI flds1 imm1 ins1 (open_ (shop true)) (setNote .paid) 0 (at_ .paid)).code = some .invalid ∧
    (opMove flds1 ins1 2 (.plain "verify") inpStatus 1).isNone = true := by
  decide

/-- Control (the body): "OpMove with no Input check": the action of no Enum `verify` changes the status, which is
neither its field (it has none) nor in its Input; `named_body_sets_input` fails for it. -/
theorem loose_body_control :
    (opMoveLoose 2 (.plain "verify" : Act Fld S) inpStatus 1).map (fun cmd => cmd.body (vals .paid) .status) =
      some .shipped ∧
    (Act.plain "verify" : Act Fld S).field = none ∧ Fld.status ∉ ins1 "verify" := by
  decide

/-! ## 18.62: Strict on any field -/

/-- A Strict field that no action `Sets` (any kind: a String, a Ref, an Int, an Enum with no edge). -/
def strictIn (s : Schema F V) (f : F) : Bool := s.strict f && !decide (f ∈ s.fields)

/-- z0 after 18.62: 18.2a's `checkImmutable` (on the Hook's answer, the Input of the NAMED action skipped) walks the
Immutable fields and the `strictIn` fields; a Strict field that an action sets keeps the edge rule of `coreOk`. -/
def engineS (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (cmd : Cmd F V) (now : Nat)
    (σ : St F V) : Out F V :=
  engineI flds (fun f => imm f || strictIn c.s f) ins c cmd now σ

/-- A step that names an action whose Input holds `f` (its route: `POST /{id}/{name}`, `Tx.Move`, a /batch operation). -/
def namesIn (ins : Inputs F) (f : F) : Step F V → Bool
  | .write cmd _ => cmd.route.any fun a => decide (f ∈ ins a.name)
  | .other _ => false

/-- Rule (18.62, RT85 S2): "widen `Strict()` to any field: it starts empty or at its Default and changes only by an
action whose Input names it". A committed write changes a Strict field of `flds` only by an action: a field that an
action sets by a legal step (the Enum rule, unchanged), any other only when the command names an action whose Input
holds it, whatever its body and its Hook. -/
theorem strict_any_by_action (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (cmd : Cmd F V)
    (now : Nat) (σ : St F V) {r : Rec F V} {q : Req F V} {ev : Event F V}
    (h : engineS flds imm ins c cmd now σ = .ok r q ev) (f : F) (hs : c.s.strict f = true) :
    (f ∈ c.s.fields → legal c.s f (σ.row.val f) (r.val f) = true) ∧
    (f ∈ flds → f ∉ c.s.fields → r.val f ≠ σ.row.val f → ∃ a, cmd.route = some a ∧ f ∈ ins a.name) :=
  ⟨fun hf => engine_legal (c := ⟨c.s, immHook flds (fun f => imm f || strictIn c.s f) ins
    (fun _ _ => cmd.route.map Act.name) c.hook, c.rule, c.vis⟩) hs hf h, fun hfl hf hne =>
    immutable_only_by_named_input flds _ ins c cmd now σ h f hfl (by simp [strictIn, hs, hf]) hne⟩

/-- Rule (18.62, the edge rule kept): "under Strict the values of a field that an action sets form a walk of legal
steps over any serial order", under the engine that also checks the Strict fields of any kind. -/
theorem strict_any_walk (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (f : F)
    (hs : c.s.strict f = true) (hf : f ∈ c.s.fields) :
    ∀ (σ : St F V) (ws : List (Step F V)),
      isWalk (fun a b => legal c.s f (a f) (b f)) (traceE (engineS flds imm ins c) σ ws) = true :=
  walkE (applyE_legal fun cmd _ _ _ _ _ h => (strict_any_by_action flds imm ins c cmd _ _ h f hs).1 hf)

/-- Rule (18.62, one step): "a Strict field that no action sets changes only by an action whose Input names it": any
step of the serial order (a write by any route, a change of the rest of the database) that changes it names such an
action. -/
theorem strict_in_step (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (f : F) (hfl : f ∈ flds)
    (hs : c.s.strict f = true) (hf : f ∉ c.s.fields) (σ : St F V) (w : Step F V)
    (hne : (applyE (engineS flds imm ins c) σ w).row.val f ≠ σ.row.val f) : namesIn ins f w = true := by
  cases w with
  | write cmd t =>
    simp only [applyE] at hne
    split at hne
    · next r q ev he =>
      obtain ⟨a, ha, hi⟩ := (strict_any_by_action flds imm ins c cmd t σ he f hs).2 hfl hf hne
      simp [namesIn, ha, hi]
    · exact absurd rfl hne
  | other d => exact absurd rfl hne

/-- Over a serial order with no step naming an action whose Input holds `f`, the field keeps its value. -/
theorem strict_in_keeps (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (f : F) (hfl : f ∈ flds)
    (hs : c.s.strict f = true) (hf : f ∉ c.s.fields) :
    ∀ (σ : St F V) (ws : List (Step F V)), (∀ w ∈ ws, namesIn ins f w = false) →
      ∀ v ∈ traceE (engineS flds imm ins c) σ ws, v f = σ.row.val f := by
  intro σ ws
  induction ws generalizing σ with
  | nil => intro _ v hv; simp only [traceE, List.mem_singleton] at hv; rw [hv]
  | cons w ws ih =>
    intro hn v hv
    have hw : (applyE (engineS flds imm ins c) σ w).row.val f = σ.row.val f := by
      by_contra hne
      have := strict_in_step flds imm ins c f hfl hs hf σ w hne
      simp [hn w (List.mem_cons_self ..)] at this
    simp only [traceE, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · rw [ih _ (fun w' hw' => hn w' (List.mem_cons_of_mem _ hw')) v hv, hw]

/-- A create under 18.62: `createOk` (the Enum check, a moved Strict field at the Default), and every Strict field of
`flds` at its start `dflt` (the Default; for an Optional field with no Default, the model's value of null). -/
def createS (flds : List F) (s : Schema F V) (n : F → V) : Bool :=
  createOk s n && flds.all fun f => !s.strict f || decide (n f = s.dflt f)

/-- The values of a record born by a create under 18.62, then along any serial order; nothing if refused. -/
def bornS (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (n : F → V) (now : Nat) (d : Nat → Nat)
    (ws : List (Step F V)) : List (F → V) :=
  if createS flds c.s n then traceE (engineS flds imm ins c) ⟨⟨n, 0, now⟩, d⟩ ws else []

/-- Rule (18.62, RT85 S2): "it starts empty or at its Default and changes only by an action whose Input names it". A
record created under Strict holds the start value of a Strict field that no action sets, at every point of any serial
order in which no step names an action whose Input holds the field. -/
theorem strict_any_born (flds : List F) (imm : F → Bool) (ins : Inputs F) (c : Conf F V) (f : F) (hfl : f ∈ flds)
    (hs : c.s.strict f = true) (hf : f ∉ c.s.fields) (n : F → V) (now : Nat) (d : Nat → Nat) (ws : List (Step F V))
    (hn : ∀ w ∈ ws, namesIn ins f w = false) : ∀ v ∈ bornS flds imm ins c n now d ws, v f = c.s.dflt f := by
  unfold bornS
  split
  · rename_i hc
    intro v hv
    rw [strict_in_keeps flds imm ins c f hfl hs hf _ ws hn v hv]
    simp only [createS, Bool.and_eq_true, List.all_eq_true] at hc
    simpa [hs] using hc.2 f hfl
  · simp

/-- The order's schema with every field Strict: status (an action sets it) and the note, which no action sets and
which has no Values (not an Enum: every value of it is outside them). -/
def shopS : Schema Fld S := { shop true with
  vals := fun f => if f = .status then (shop true).vals .status else [], strict := fun _ => true }

def noImm : Fld → Bool := fun _ => false

/-- The record at status `st` with the note `nt`. -/
def atN (st nt : S) : St Fld S := ⟨⟨fun g => if g = .status then st else nt, 1, 0⟩, fun _ => 0⟩

/-- Witness (18.62): a PATCH of the Strict note is refused, to the Default too; `ship` (Input note) and the action of no
Enum `verify` change it; a Hook's change under `pay` is refused; a PATCH whose values derive `ship` is refused (named,
not derived); the status still takes its edges and refuses others; a create starts the note at its Default only. -/
theorem strict_any_witness :
    (engineS flds1 noImm ins1 (open_ shopS) (setNote .paid) 0 (at_ .paid)).code = some .invalid ∧
    (engineS flds1 noImm ins1 (open_ shopS) (setNote .new) 0 (atN .paid .paid)).code = some .invalid ∧
    (opMove flds1 ins1 2 (.move ship) inpNote 1).map
      (fun cmd => noteOf (engineS flds1 noImm ins1 (open_ shopS) cmd 0 (at_ .paid))) = some (some .paid) ∧
    (opMove flds1 ins1 2 (.plain "verify") inpNote 1).map
      (fun cmd => noteOf (engineS flds1 noImm ins1 (open_ shopS) cmd 0 (at_ .new))) = some (some .paid) ∧
    (engineS flds1 noImm ins1 (noteHook (open_ shopS)) (actionCmd 2 (.move pay) (fun _ => none) 1) 0
      (at_ .new)).code = some .invalid ∧
    (engineS flds1 noImm ins1 (open_ shopS) patch2 0 (at_ .paid)).code = some .invalid ∧
    (engineS flds1 noImm ins1 (open_ shopS) (setStatus .shipped) 0 (at_ .paid)).code = none ∧
    (engineS flds1 noImm ins1 (open_ shopS) (setStatus .shipped) 0 (at_ .new)).code = some .moveRefused ∧
    createS flds1 shopS (vals .new) = true ∧ createS flds1 shopS (atN .new .paid).row.val = false := by
  decide

/-- `StrictFault` walked over every Strict field (the naive widening): the edge rule on the Hook's answer for each. -/
def naiveHook (flds : List F) (s : Schema F V) (h : Hook F V) : Hook F V :=
  fun a o r => (h a o r).bind fun n => if flds.all (fun f => !s.strict f || legal s f (o f) (n f)) then some n else none

def engineN (flds : List F) (c : Conf F V) (cmd : Cmd F V) (now : Nat) (σ : St F V) : Out F V :=
  engine { c with hook := naiveHook flds c.s c.hook } cmd now σ

/-- Controls (18.62), each fails `strict_in_step` or `strict_any_born`:
* the old engine (Strict on an Enum only; `checkImmutable` does not walk `strictIn`): a PATCH sets the note;
* the naive widening (`engineN`, `StrictFault` over every Strict field): a PATCH returns the note to the Default, the
  stale step, since a field of no Values is outside them at every value; and it refuses `ship`, the note's own action;
* the check skipping the DERIVED move's Input (`engineD` over `strictIn`): the PATCH deriving `ship` sets the note;
* the old create check (`createOk`, moved fields only): a create with the note at another value than the Default. -/
theorem strict_any_controls :
    noteOf (engineI flds1 noImm ins1 (open_ shopS) (setNote .paid) 0 (at_ .paid)) = some .paid ∧
    noteOf (engineN flds1 (open_ shopS) (setNote .new) 0 (atN .paid .paid)) = some .new ∧
    (opMove flds1 ins1 2 (.move ship) inpNote 1).map
      (fun cmd => (engineN flds1 (open_ shopS) cmd 0 (at_ .paid)).code) = some (some .invalid) ∧
    noteOf (engineD flds1 (strictIn shopS) ins1 (open_ shopS) patch2 0 (at_ .paid)) = some .paid ∧
    namesIn ins1 Fld.note (.write (setNote .paid) 0) = false ∧ namesIn ins1 Fld.note (.write patch2 0) = false ∧
    createOk shopS (atN .new .paid).row.val = true ∧ shopS.dflt .note ≠ .paid ∧
    namesIn ins1 Fld.note (.write (actionCmd 2 (.move pay) (fun _ => none) 1) 0) = false := by
  decide

/-- The narrowed `strictOk` holds on the story's schema, whose note is Strict and set by no action (the old clause,
"Strict needs a moved field", is false here). -/
theorem shopS_declOk : DeclOk shopS where
  pairs := by decide
  noLoop := by decide
  inVals := by decide
  oneAny := by decide
  anyIn := by decide
  fieldsNodup := by decide
  names := by decide
  notReserved := by decide
  strictOk := by intro f h _; cases f <;> simp_all [shopS, shop, pay]

/-- The order with only status Strict: the note is a plain field. -/
def shopE : Schema Fld S := { shopS with strict := fun f => decide (f = .status) }

/-- Witness (18.62, the other sides): a create with a non-Strict field at another value than its Default is accepted
(`createS` holds only the Strict fields); `engineS` still walks the Immutable fields: with the note Immutable and not
Strict a PATCH of it is refused, and without the mark it commits. -/
theorem strict_any_sides :
    createS flds1 shopE (atN .new .paid).row.val = true ∧
    (engineS flds1 imm1 ins1 (open_ shopE) (setNote .paid) 0 (at_ .paid)).code = some .invalid ∧
    noteOf (engineS flds1 noImm ins1 (open_ shopE) (setNote .paid) 0 (at_ .paid)) = some .paid := by
  decide
end Z0laws.Actions

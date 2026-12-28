import Mathlib.Tactic

/-!
# Origin: who may have written a policy or a flow

The design: a policy or a flow is written by a start of the platform, or by a request from outside, and by nothing else.
Code of the program writes records as it likes. In a transaction of a request, only the outermost write may touch a policy
or a flow, and what goes with it: a Hook of the program that runs below an ordinary record is refused, whoever asked for the
record.

Model.
* Objects (`Obj`): the control objects, and every other row. A request of approval is a control object where the write it is
  about is of one; a vote is one where the request that it names is (`isCtl`: looked up, never said by the vote). A vote on a
  request that is not there is refused, whoever makes it (`there`).
* The way in (`Road`): the platform, a request from outside, code of the program, a step of a flow. The engine says it. What
  code says of itself (`Ask`: a name, an account, a context that it kept) is in the model and `road` reads none of it.
* One write (`node`): it is asked (`judge`), stored, and then come the writes below it, each asked with the whole chain above
  it: what the platform derives (`derive`, a cascade among it), the ordinary rows of the platform (`side`), and the Hook of
  the program, which runs at ordinary records alone. A refusal anywhere refuses the transaction (`commit`), one that is too
  deep among them (`d`; every law holds for each `d`).
* A run (`run`) is the transactions in one order, and gives the starts and requests that were accepted. A request has one write
  or several, all or none, each of them outermost. The state it begins with is any: a run of the next release begins with what
  this one left.
* `replay`: the control objects made by the starts and the accepted requests with no program in sight.

Laws.
* `explained`: whatever the program, the control objects after a run are those of `replay`. Of the program it has one thing,
  the modules of the platform that it lists.
* `accepted_came`: what was accepted is what came. This holds by the way the model is made: a request is what the engine
  receives, and no part of a program stands before it. It is no law on Go that does (below).
* `builds_agree`: two programs that accepted the same control writes hold the same control objects. They need not accept the
  same: `refusal_is_seen`. A program takes away, and "nothing it does is seen" is not a law.
* `refused_leaves_nothing`; `listed_adds_own`: a listed module adds tables for its own resources alone.
* `vote_from_outside`: a yes that the rows find on a request about a control write was written by an accepted request, wherever
  the vote is stored and whatever came first, the vote or the request. `agent_needs_yes`: so where the rows ask an account for
  a yes, one stood when its write was asked, and an accepted request had written it. Whose yes it must be is a row, and
  `ApprovalRequest` has the count.
* `next_up_suffices`: while every write is asked, the next one up says as much as the whole chain. The outermost alone does
  not (`outermost_alone_opens`).

Witnesses: `witness`, `later_start_keeps`, `code_writes_records`, `cascade_passes`, `batch_whole`, `agent_passes`,
`new_owners_cancel`, `ask_by_code`, `pass_leaves_control`, `task_is_a_record`.
Controls, one part taken away in each, and the same run refused by the design: `generator_alone_opens`, `trusted_name_opens`,
`owner_named_opens`, `kept_context_opens`, `deputy_opens`, `cascade_below_a_record`, `outermost_alone_opens`,
`derived_unasked_opens`, `step_as_request_opens`, `vote_by_code_opens`, `early_vote_opens`,
`derived_reads_record_opens`, `hook_at_control_opens`, `foreign_table_opens`, `late_refusal_leaves_part`.

What the engine and PostgreSQL must do for the model to be of them:
1. A transaction is a request's when a way in from outside made it one, the platform's in a start, code's when nothing says
   so. A write that code asks for by itself loses the mark of the request whose context it uses, a context it kept from an
   earlier one too: `As` an account, a handler's own api, a route, a `Start`, a timer, the function of a plugin that says who
   an owner is. The pass of the platform that deletes and erases what is past its time is code too. It leaves the control
   objects, the requests about them and the votes on those where they are, and goes on with the rest: one that it may not
   take out holds up no record behind it.
2. The question is asked of every write of a control object, of an inner one and of one over a set, a delete, a restore and an
   erase too, before any row and in its transaction. A step of a flow, a name, an account and a scope answer it for nobody.
   Two writes are not asked, and are not in the model. The run that cites a request marks it used, in its own transaction. An
   erase masks the input of each request that names the erased record, an erase by code too. Both only take away: a used
   request serves no second run, and a masked one no longer fits the run it was made for.
3. The chain names every write above, to the outermost, and no code writes it. A write that the platform derives is asked as
   any other, with no exemption. The writes of a start pass without one: a start is the platform's, and what is above them is
   a write of a decision.
4. No Hook of the program runs at a write of a control object. Its schema and its checks may refuse one.
5. A request of approval says what it is about by the operation it names, as core reads it, and that never changes. A vote on a
   request that is not there is refused, whoever makes it. Where a vote or a request is looked up to tell what it is about, a
   deleted request is found too, or its vote is refused; no row is made under the id of another, a deleted one too. A create, a
   withdrawal and a cancel are asked alike. An erase takes the votes with the request.
6. What the platform writes to a control object below a write or at a start is read from control objects, the request and the
   declared owners. The value of a write is what is stored after core's own Hooks, less the `warnings` of a version: core makes
   them from the schema of the program too, they decide nothing, and a comparison of two programs leaves them out, with the ids
   and the instants. The task of an ended schedule reads the runs, which are records: it is a record, and nothing that the
   platform decides reads it. The ids of the owners are what a start was given, so whoever resolves an address to an account is
   trusted.
7. A refusal leaves no row, no event and no job: all of it is one transaction, and nothing leaves before it commits.
8. The modules of the platform are known by a type that a program cannot name, never by a name in a list, and give whole
   tables that are fixed in the release.
Assumed, and no test of this law: the transactions have an order (SERIALIZABLE, or for a statement below it what `Decisions`
and `Schedule` ask).

What no law here says.
* SQL beside the engine: the pool, a migration, a trigger, a role of the database. Here only the engine writes.
* A request that the program sends as an owner, over the network or to itself, with a login it made. It is one from outside.
* Go of the program that stands before the engine or in the owner's session. A middleware can change the body of the owner's
  request, or send another. The verifier says who asks, and so does Go in front of the application that sets the actor. A page
  of the program that the owner opens acts as the owner, by its Go and by its script. Each makes a request from outside.
* A program that changes what a name means: `finish` that now pays, a Hook that fills the field a row reads. The rows stay word
  for word, and what they let through is another thing.
* That a request of the owner is accepted. A program can refuse every one, and can fail to start.
* What the rows decide, whose vote counts, and what an outside account may do: `Tables`, `ApprovalRequest`, `Decisions`. A row
  that reads a record lets code, which writes the record, decide whether a request passes. What is written is still the
  request's.
-/

namespace Z0laws.Origin

/-! ## The model -/

/-- A stored object. -/
inductive Obj
  /-- a decision, a version of its table, a flow, a version of its definition, the row of the owners -/
  | rule (k : Nat)
  /-- a request of approval, by its id; `ctl`: the write it is about is one of a control object (core stamps it from the
  operation) -/
  | ask (ctl : Bool) (q : Nat)
  /-- the vote `v` on the request `q`: it names the request and nothing else -/
  | vote (v q : Nat)
  /-- every other row: a business record, a person, a client, a run of a flow, a task, an event, a job -/
  | record (k : Nat)
deriving DecidableEq

/-- What is stored under each object. -/
abbrev Tab := Obj → Option Nat

/-- The control objects. What a vote is, the request it names says, as it is stored; the vote itself does not. -/
def isCtl (c : Tab) : Obj → Bool
  | .rule _ => true
  | .ask b _ => b
  | .vote _ q => (c (.ask true q)).isSome
  | .record _ => false

/-- One write; `none` deletes. A request of approval that is deleted keeps its row: that is a value, not `none`. -/
structure Wr where
  obj : Obj
  val : Option Nat
deriving DecidableEq

structure St where
  ctl : Tab
  data : Tab

def put (s : St) (w : Wr) : St :=
  if isCtl s.ctl w.obj then { s with ctl := Function.update s.ctl w.obj w.val }
  else { s with data := Function.update s.data w.obj w.val }

/-- Who opened the transaction. The engine says it from the way in, and no value a program gives is read for it. -/
inductive Road
  | platform
  /-- a request that came from outside, of this actor -/
  | edge (actor : Nat)
  /-- Go of the program: a `Start`, a timer, a handler, a route, whoever it acts as; and the pass of the platform that takes out
  what is past its time, which no request asked for -/
  | code
  /-- a run of a flow -/
  | step
deriving DecidableEq

def Road.outside : Road → Bool
  | .platform => true
  | .edge _ => true
  | _ => false

/-- A write that Go of the program asks for by itself, and all it can say of itself. -/
structure Ask where
  w : Wr
  /-- the name it gives its module -/
  name : Nat := 9
  /-- the account it acts as -/
  as : Nat := 0
  /-- the context it asks with is one it kept from a request of this actor -/
  kept : Option Nat := none

/-- Everything a builder gives. -/
structure Build where
  /-- the modules of the platform that it lists -/
  mods : List Nat := []
  /-- its Go at a start, and whatever data it hands to one -/
  start : St → List Ask := fun _ => []
  /-- its Go that runs by itself -/
  tick : St → List Ask := fun _ => []
  /-- its Hook at a write: what it writes below it, or its refusal (`none`) -/
  hook : List Bool → Wr → St → Option (List Wr) := fun _ _ _ => some []
  /-- what its schema and its checks refuse -/
  adm : St → Wr → Bool := fun _ _ => true

/-- The platform. -/
structure Plat where
  /-- what a start writes, from the control objects and the declared owners -/
  boot : Tab → Nat → List Wr
  /-- the first tables of its module, a resource and a table each -/
  tables : Nat → List (Nat × Nat) := fun _ => []
  /-- the module that declares a resource -/
  owner : Nat → Nat := id
  /-- what it writes below a write as the write's consequence, from the control objects: a cascade, a schedule's start -/
  derive : Tab → Wr → List Wr := fun _ _ => []
  /-- the ordinary rows it writes below a write, from everything: the task of an ended schedule, an event, a job, a cascade -/
  side : St → Wr → List (Nat × Option Nat) := fun _ _ => []
  /-- what the runs of the flows in force ask for, from the definitions and the records -/
  steps : St → List Wr := fun _ => []
  /-- the rows in force, asked of the outermost write of a request -/
  may : St → Nat → Wr → Bool := fun _ _ _ => true
  /-- the name one of its modules has -/
  name : Nat := 1

/-- How much of the writes above a write is asked. -/
inductive Look | whole | nextUp | outermost | nothing
deriving DecidableEq

/-- The parts of the design; a control takes one away. -/
structure Cfg where
  /-- the engine asks at all -/
  asked : Bool := true
  /-- the name a module gives itself opens nothing -/
  name : Bool := true
  /-- the account code acts as opens nothing -/
  actor : Bool := true
  /-- a context that code kept opens nothing -/
  kept : Bool := true
  /-- the writes above are asked, all of them -/
  look : Look := .whole
  /-- what the platform derives below a write is asked as every other write is -/
  derived : Bool := true
  /-- a step of a flow is no request -/
  step : Bool := true
  /-- a vote about a control object is one -/
  vote : Bool := true
  /-- a vote names a request that is there, and an id is one request for ever -/
  there : Bool := true
  /-- what the platform writes to a control object is read from control objects alone -/
  view : Bool := true
  /-- no Hook of the program runs at a write of a control object -/
  hook : Bool := true
  /-- a listed module gives tables for its own resources alone -/
  own : Bool := true
  /-- a refusal leaves nothing -/
  whole : Bool := true

def above : Look → List Bool → Bool
  | .whole, ch => ch.all id
  | .nextUp, ch => ch.head?.getD true
  | .outermost, ch => ch.getLast?.getD true
  | .nothing, _ => true

/-- A vote names a request that is there. A request is made under an id that no other had, and its row is never taken out: so
what an id is about is known from the first vote on, and does not change. -/
def there (s : St) (w : Wr) : Bool := match w.obj with
  | .ask b q => w.val.isSome && ((if b then s.data else s.ctl) (.ask (!b) q)).isNone
  | .vote _ q => ((s.ctl (.ask true q)).or (s.data (.ask false q))).isSome
  | _ => true

/-- What the engine asks of one write. `ch`: for each write above it, the next one up first, whether it was of a control
object. -/
def judge (g : Cfg) (P : Plat) (b : Build) (o : Road) (ch : List Bool) (w : Wr) (s : St) : Bool :=
  (!isCtl s.ctl w.obj || !g.asked || (!g.vote && (match w.obj with | .vote _ _ => true | _ => false)) ||
    o.outside && above g.look ch) && (!g.there || there s w) &&
  b.adm s w && (match o, ch with | .edge a, [] => P.may s a w | _, _ => true)

/-- The control objects, and with the part taken away every row. -/
def seen (g : Cfg) (s : St) : Tab := if g.view then s.ctl else fun o => (s.ctl o).or (s.data o)

/-- The writes below `w`, each with its road and what is above it: the platform's, then those of the Hook of the program. -/
def kids (g : Cfg) (P : Plat) (b : Build) (o : Road) (ch : List Bool) (w : Wr) (s : St) :
    Option (List (Road × List Bool × Wr)) :=
  let k := isCtl s.ctl w.obj
  let t := put s w
  let core := (P.derive (seen g t) w).map (fun x => if g.derived then (o, k :: ch, x) else (.platform, [], x)) ++
    (P.side t w).map (fun x => (o, k :: ch, ⟨.record x.1, x.2⟩))
  if k && g.hook then some core else (b.hook ch w t).map fun l => core ++ l.map (o, k :: ch, ·)

/-- One after the other, until one is refused. -/
def seq {A : Type} (f : A → St → Bool × St) (l : List A) (s : St) : Bool × St :=
  l.foldl (fun r x => if r.1 then f x r.2 else r) (true, s)

/-- A write and everything below it, at most `d` levels: a deeper one is refused. -/
def node (g : Cfg) (P : Plat) (b : Build) : Nat → Road → List Bool → Wr → St → Bool × St
  | 0, _, _, _, s => (false, s)
  | d + 1, o, ch, w, s => if judge g P b o ch w s then (match kids g P b o ch w s with
      | none => (false, put s w)
      | some l => seq (fun x => node g P b d x.1 x.2.1 x.2.2) l (put s w)) else (false, s)

/-- What a start of the platform writes: `boot`, then the tables of the modules listed, each for a resource of the module
that has none in force. -/
def first (own : Bool) (P : Plat) (c : Tab) (A : Nat) (M : List Nat) : List Wr :=
  P.boot c A ++ M.flatMap fun m => ((P.tables m).filter fun x => (!own || P.owner x.1 == m) && (c (.rule x.1)).isNone).map
    fun x => ⟨.rule x.1, some x.2⟩

/-- The road of a write that code asks for by itself: `code`, whatever it says. The other branches are the controls'. -/
def road (g : Cfg) (P : Plat) (a : Ask) : Road :=
  if !g.name && a.name == P.name then .platform else if !g.actor then .edge a.as
  else if !g.kept then (a.kept.map .edge).getD .code else .code

inductive Ev
  | start (owners : Nat)
  /-- one request, of one write or of several; each of them is outermost -/
  | req (actor : Nat) (ws : List Wr)
  /-- Go of the program runs by itself -/
  | tick
  /-- the runs of the flows go on -/
  | flows

/-- The writes nothing is above, in one transaction. -/
def tops (g : Cfg) (P : Plat) (b : Build) (s : St) : Ev → List (Road × Wr)
  | .start A => (first g.own P (seen g s) A b.mods).map (.platform, ·) ++ (b.start s).map fun a => (road g P a, a.w)
  | .req a ws => ws.map (.edge a, ·)
  | .tick => (b.tick s).map fun a => (road g P a, a.w)
  | .flows => (P.steps s).map (if g.step then .step else .edge 0, ·)

/-- One transaction. -/
def commit (g : Cfg) (P : Plat) (b : Build) (d : Nat) (s : St) (e : Ev) : Bool × St :=
  let r := seq (fun x => node g P b d x.1 [] x.2) (tops g P b s e) s
  if r.1 then r else (false, if g.whole then s else r.2)

/-- What of an event may explain a control object: a start, with the modules listed, and a request. -/
inductive Cause
  | start (owners : Nat) (mods : List Nat)
  | req (actor : Nat) (ws : List Wr)
deriving DecidableEq

def Ev.cause (M : List Nat) : Ev → List Cause
  | .start A => [.start A M]
  | .req a ws => [.req a ws]
  | _ => []

/-- A run, and the starts and the requests that were accepted, oldest first. -/
def run (g : Cfg) (P : Plat) (b : Build) (d : Nat) : St → List Ev → St × List Cause
  | s, [] => (s, [])
  | s, e :: es =>
    let r := commit g P b d s e
    let t := run g P b d r.2 es
    (t.1, (if r.1 then e.cause b.mods else []) ++ t.2)

/-! ### The same with no program in sight -/

/-- The control objects after one write from outside, with what the platform derives from it. -/
def grow (P : Plat) : Nat → Tab → Wr → Tab
  | 0, c, _ => c
  | d + 1, c, w => if isCtl c w.obj then
      let c' := Function.update c w.obj w.val
      (P.derive c' w).foldl (grow P d) c' else c

def Cause.act (P : Plat) (d : Nat) (c : Tab) : Cause → Tab
  | .start A M => (first true P c A M).foldl (grow P d) c
  | .req _ ws => ws.foldl (grow P d) c

/-- The control objects that the starts of the platform and the accepted requests make by themselves. -/
def replay (P : Plat) (d : Nat) (c : Tab) (l : List Cause) : Tab := l.foldl (Cause.act P d) c

/-- The writes of control objects among `ws`. -/
def sift (P : Plat) (d : Nat) : Tab → List Wr → List Wr
  | _, [] => []
  | c, w :: ws => if isCtl c w.obj then w :: sift P d (grow P d c w) ws else sift P d c ws

/-- The causes without the ordinary writes: a request of ordinary writes alone is not there. -/
def bare (P : Plat) (d : Nat) : Tab → List Cause → List Cause
  | _, [] => []
  | c, .start A M :: l => .start A M :: bare P d (Cause.act P d c (.start A M)) l
  | c, .req a ws :: l => (if sift P d c ws = [] then [] else [.req a (sift P d c ws)]) ++
      bare P d (Cause.act P d c (.req a ws)) l

/-! ## The laws -/

theorem seq_nil {A : Type} (f : A → St → Bool × St) (s : St) : seq f [] s = (true, s) := rfl

theorem seq_stuck {A : Type} (f : A → St → Bool × St) (l : List A) (s : St) :
    l.foldl (fun r x => if r.1 then f x r.2 else r) (false, s) = (false, s) := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa using ih

theorem seq_cons {A : Type} (f : A → St → Bool × St) (x : A) (l : List A) (s : St) :
    seq f (x :: l) s = if (f x s).1 then seq f l (f x s).2 else f x s := by
  unfold seq
  rw [List.foldl_cons]
  simp only [ite_true]
  rcases h : f x s with ⟨_ | _, t⟩
  · simpa using seq_stuck f l t
  · simp

/-- A sequence that went through, seen through what each part does to the control objects. -/
theorem seq_ctl {A : Type} {f : A → St → Bool × St} (h : Tab → A → Tab) (l : List A)
    (hf : ∀ x ∈ l, ∀ s, (f x s).1 = true → (f x s).2.ctl = h s.ctl x) (s : St) (ok : (seq f l s).1 = true) :
    (seq f l s).2.ctl = l.foldl h s.ctl := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [seq_cons] at ok ⊢
    split at ok
    · rename_i hx
      rw [ite_eq_left hx, List.foldl_cons, ← hf x List.mem_cons_self s hx]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ ok
    · rename_i hx; exact absurd ok hx

theorem foldl_same {A : Type} (h : Tab → A → Tab) (l : List A) (hh : ∀ x ∈ l, ∀ c, h c x = c) (c : Tab) :
    l.foldl h c = c := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, hh x List.mem_cons_self]; exact ih fun y hy => hh y (List.mem_cons_of_mem _ hy)

theorem grow_ordinary (P : Plat) (d : Nat) (c : Tab) (w : Wr) (h : isCtl c w.obj = false) : grow P d c w = c := by
  cases d <;> simp [grow, h]

/-- What one write and everything below it do to the control objects: from outside and below control writes alone, what
`grow` says; anywhere else nothing. -/
theorem node_ctl (P : Plat) (b : Build) (d : Nat) (o : Road) (ch : List Bool) (w : Wr) (s : St)
    (ok : (node {} P b d o ch w s).1 = true) :
    (node {} P b d o ch w s).2.ctl = if o.outside && ch.all id then grow P d s.ctl w else s.ctl := by
  induction d generalizing o ch w s with
  | zero => simp [node] at ok
  | succ d ih =>
    unfold node at ok ⊢
    split at ok
    swap; · simp at ok
    rename_i hj
    rw [ite_eq_left hj]
    cases hk : isCtl s.ctl w.obj with
    | true =>
      have hg : (o.outside && ch.all id) = true := by
        have := hj; simp only [judge, hk, above] at this; revert this; simp; tauto
      have hp : (put s w).ctl = Function.update s.ctl w.obj w.val := by simp [put, hk]
      simp only [kids, hk, Bool.and_self, ite_true, seen] at ok ⊢
      rw [ite_eq_left hg, seq_ctl (fun c x => if x.1.outside && x.2.1.all id then grow P d c x.2.2 else c) _ (fun x _ s' h => ih _ _ _ _ h) _ ok]
      rw [List.foldl_append, List.foldl_map, foldl_same]
      · simp only [grow, hk, ite_true, List.foldl_map, hp]
        simp only [Bool.and_eq_true] at hg
        simp [hg.1, hg.2]
      · intro y _ c
        simp [grow_ordinary P d c ⟨.record y.1, y.2⟩ rfl]
    | false =>
      have hp : (put s w).ctl = s.ctl := by simp [put, hk]
      have hd : (if (o.outside && ch.all id) = true then grow P (d + 1) s.ctl w else s.ctl) = s.ctl := by
        simp [grow_ordinary _ _ _ _ hk]
      rw [hd]
      cases hl : kids {} P b o ch w s with
      | none => simp [hl] at ok
      | some l =>
        simp only [hl] at ok ⊢
        rw [seq_ctl (fun c x => if x.1.outside && x.2.1.all id then grow P d c x.2.2 else c) _ (fun x _ s' h => ih _ _ _ _ h) _ ok,
          foldl_same, hp]
        intro x hx c
        have : x.2.1.all id = false := by
          simp only [kids, hk, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, Option.map_eq_some_iff] at hl
          obtain ⟨m, -, rfl⟩ := hl
          simp only [List.mem_append, List.mem_map] at hx
          rcases hx with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩ <;> simp
        simp [this]

theorem tops_ctl (P : Plat) (b : Build) (d : Nat) (l : List (Road × Wr)) (s : St)
    (ok : (seq (fun x => node {} P b d x.1 [] x.2) l s).1 = true) :
    (seq (fun x => node {} P b d x.1 [] x.2) l s).2.ctl =
      l.foldl (fun c x => if x.1.outside then grow P d c x.2 else c) s.ctl := by
  refine seq_ctl (fun c x => if x.1.outside then grow P d c x.2 else c) l (fun x _ s' h => ?_) s ok
  simpa using node_ctl P b d x.1 [] x.2 s' h

theorem commit_ctl (P : Plat) (b : Build) (d : Nat) (s : St) (e : Ev) :
    (commit {} P b d s e).2.ctl = replay P d s.ctl (if (commit {} P b d s e).1 then e.cause b.mods else []) := by
  unfold commit
  by_cases ok : (seq (fun x => node {} P b d x.1 [] x.2) (tops {} P b s e) s).1 = true
  · simp only [ok, ite_true]
    rw [tops_ctl P b d _ s ok]
    cases e <;> simp only [tops, road, seen, List.foldl_append, List.foldl_map, Ev.cause, replay, List.foldl_cons,
      List.foldl_nil, Cause.act, Road.outside, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
    all_goals exact foldl_same (fun c _ => c) _ (fun _ _ _ => rfl) _
  · simp [ok, replay]

/-- THE INVARIANT. Whatever the program brings, the control objects after any run are those that the starts of the platform
and the accepted requests make by themselves: of the program, `replay` has the modules of the platform that it lists. -/
theorem explained (P : Plat) (b : Build) (d : Nat) (es : List Ev) (s : St) :
    (run {} P b d s es).1.ctl = replay P d s.ctl (run {} P b d s es).2 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [run]
    rw [ih, commit_ctl, replay, replay, replay, List.foldl_append]

/-- What was accepted is what came, in the order in which it came: a program adds no cause, changes none and reorders none.
It can refuse one. It holds by the way the model is made: `Ev` is a request as the engine receives it, and nothing a program
gives (`Build`) stands before the engine. Go of a program that does stand there is no part of it (the header names it). -/
theorem accepted_came (P : Plat) (b : Build) (d : Nat) (es : List Ev) (s : St) :
    (run {} P b d s es).2.Sublist (es.flatMap (Ev.cause b.mods)) := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    rw [List.flatMap_cons]
    refine List.Sublist.append ?_ (ih _)
    split <;> simp

theorem sift_grow (P : Plat) (d : Nat) (ws : List Wr) (c : Tab) :
    (sift P d c ws).foldl (grow P d) c = ws.foldl (grow P d) c := by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih =>
    simp only [sift]
    split
    · exact ih _
    · rename_i h
      rw [List.foldl_cons, grow_ordinary P d c w (by simpa using h)]
      exact ih c

/-- The ordinary writes explain nothing. -/
theorem replay_bare (P : Plat) (d : Nat) (l : List Cause) (c : Tab) : replay P d c (bare P d c l) = replay P d c l := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | start A M => exact ih _
    | req a ws =>
      have := sift_grow P d ws c
      simp only [bare, replay, List.foldl_append, List.foldl_cons] at ih ⊢
      split
      · rename_i h
        rw [h] at this
        simp only [List.foldl_nil, Cause.act] at this ih ⊢
        rw [← this]
        have h2 := ih c
        rw [this] at h2 ⊢
        exact h2
      · simp only [List.foldl_cons, List.foldl_nil, Cause.act, this]
        exact ih _

/-- Two programs that accepted the same writes of control objects, with the same modules of the platform listed, hold the same
control objects, whatever their records are and whatever ordinary requests each of them took. It does not say that two
programs accept the same: one of them may refuse (`refusal_is_seen`), and then they differ. -/
theorem builds_agree (P : Plat) (b b' : Build) (d : Nat) (es es' : List Ev) (s s' : St) (h : s.ctl = s'.ctl)
    (ha : bare P d s.ctl (run {} P b d s es).2 = bare P d s'.ctl (run {} P b' d s' es').2) :
    (run {} P b d s es).1.ctl = (run {} P b' d s' es').1.ctl := by
  rw [explained, explained, ← replay_bare, ha, h, replay_bare]

/-- A transaction that was refused changed nothing, no record either. -/
theorem refused_leaves_nothing (P : Plat) (b : Build) (d : Nat) (s : St) (e : Ev) (h : (commit {} P b d s e).1 = false) :
    (commit {} P b d s e).2 = s := by
  simp only [commit] at h ⊢
  by_cases ok : (seq (fun x => node {} P b d x.1 [] x.2) (tops {} P b s e) s).1 = true
  · simp [ok] at h
  · simp [ok]

/-! ### A chain asked one level up -/

theorem seq_congr {A : Type} {f f' : A → St → Bool × St} (l : List A) (h : ∀ x ∈ l, ∀ s, f x s = f' x s) (s : St) :
    seq f l s = seq f' l s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [seq_cons, seq_cons, h x List.mem_cons_self]
    split
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _
    · rfl

theorem node_next_up (P : Plat) (b : Build) (d : Nat) (o : Road) (ch : List Bool) (w : Wr) (s : St)
    (hc : ch.head?.getD true = ch.all id) :
    node { look := .nextUp } P b d o ch w s = node {} P b d o ch w s := by
  induction d generalizing o ch w s with
  | zero => rfl
  | succ d ih =>
    have hj : judge { look := .nextUp } P b o ch w s = judge {} P b o ch w s := by simp only [judge, above, hc]
    unfold node
    rw [hj]
    split
    swap; · rfl
    rename_i hy
    have hk : kids { look := .nextUp } P b o ch w s = kids {} P b o ch w s := rfl
    rw [hk]
    cases hl : kids {} P b o ch w s with
    | none => rfl
    | some l =>
      refine seq_congr l (fun x hx s' => ih _ _ _ _ ?_) _
      have hx1 : x.2.1 = isCtl s.ctl w.obj :: ch := by
        simp only [kids] at hl
        split at hl
        · simp only [Option.some.injEq] at hl
          subst hl
          simp only [List.mem_append, List.mem_map] at hx
          rcases hx with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;> rfl
        · simp only [Option.map_eq_some_iff] at hl
          obtain ⟨m, -, rfl⟩ := hl
          simp only [List.mem_append, List.mem_map] at hx
          rcases hx with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩ <;> rfl
      rw [hx1]
      cases hi : isCtl s.ctl w.obj with
      | false => simp
      | true =>
        have := hy
        simp only [judge, hi, above] at this
        revert this
        simp
        tauto

/-- Where every write is asked, the next one up says what the whole chain says: a control write in the middle of the chain was
asked itself. A law of this design alone, where nothing is exempt: with a write in the middle that nobody asks, the next one
up says less. -/
theorem next_up_suffices (P : Plat) (b : Build) (d : Nat) (s : St) (es : List Ev) :
    run { look := .nextUp } P b d s es = run {} P b d s es := by
  have hc : ∀ s e, commit { look := .nextUp } P b d s e = commit {} P b d s e := fun s e => by
    unfold commit
    have ht : tops { look := .nextUp } P b s e = tops {} P b s e := by cases e <;> rfl
    rw [ht, seq_congr _ (fun x _ s' => node_next_up P b d x.1 [] x.2 s' rfl)]
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [run, hc, ih]

/-! ### The modules -/

/-- What nothing derived names, a write of something else leaves as it is. -/
theorem grow_other (P : Plat) (o : Obj) (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ o) (d : Nat) (c : Tab) (w : Wr)
    (hw : w.obj ≠ o) : grow P d c w o = c o := by
  induction d generalizing c w with
  | zero => rfl
  | succ d ih =>
    simp only [grow]
    split
    swap; · rfl
    have : ∀ l : List Wr, (∀ x ∈ l, x.obj ≠ o) → ∀ c, l.foldl (grow P d) c o = c o := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons x l ihl =>
        intro hl c
        rw [List.foldl_cons, ihl fun y hy => hl y (List.mem_cons_of_mem _ hy)]
        exact ih c x (hl x List.mem_cons_self)
    rw [this _ (hd _ _)]
    exact Function.update_of_ne (Ne.symm hw) _ _

theorem grows_other (P : Plat) (o : Obj) (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ o) (d : Nat) (l : List Wr)
    (hl : ∀ x ∈ l, x.obj ≠ o) (c : Tab) : l.foldl (grow P d) c o = c o := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    exact grow_other P o hd d c x (hl x List.mem_cons_self)

theorem grows_not (P : Plat) (o : Obj) (v : Option Nat) (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ o) (d : Nat)
    (l : List Wr) (hl : ∀ x ∈ l, x.obj = o → x.val ≠ v) (c : Tab) (hc : c o ≠ v) : l.foldl (grow P d) c o ≠ v := by
  induction l generalizing c with
  | nil => exact hc
  | cons x l ih =>
    refine ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ ?_
    by_cases hx : x.obj = o
    swap; · rwa [grow_other P o hd d c x hx]
    cases d with
    | zero => exact hc
    | succ d =>
      simp only [grow]
      split
      swap; · exact hc
      rw [grows_other P o hd d _ (hd _ _), ← hx, Function.update_self]
      exact hl x List.mem_cons_self hx

/-- The choice of a program that a start does show: the modules of the platform that it lists. A module adds its tables, which
the platform fixed, for its own resources: over one start, the table of every other resource is what the same start with none
listed leaves. -/
theorem listed_adds_own (P : Plat) (d : Nat) (c : Tab) (A : Nat) (M : List Nat) (r : Nat) (hr : P.owner r ∉ M)
    (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ .rule r) :
    replay P d c [.start A M] (.rule r) = replay P d c [.start A []] (.rule r) := by
  simp only [replay, List.foldl_cons, List.foldl_nil, Cause.act, first, List.flatMap_nil, List.append_nil]
  rw [List.foldl_append]
  refine grows_other P _ hd d _ (fun x hx => ?_) _
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  obtain ⟨m, hm, y, ⟨-, hy⟩, rfl⟩ := hx
  intro he
  simp only [Obj.rule.injEq] at he
  subst he
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hy
  exact hr (hy.1 ▸ hm)

/-! ### A vote -/

theorem seq_keeps {A : Type} {I : St → Prop} {f : A → St → Bool × St} (l : List A) (h : ∀ x ∈ l, ∀ s, I s → I (f x s).2)
    (s : St) (hs : I s) : I (seq f l s).2 := by
  induction l generalizing s with
  | nil => exact hs
  | cons x l ih =>
    rw [seq_cons]
    have h1 := h x List.mem_cons_self s hs
    split
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ h1
    · exact h1

/-- What each write that is asked keeps, every transaction keeps, whoever opened it. -/
theorem node_keeps {I : St → Prop} (h : ∀ s w, there s w = true → I s → I (put s w)) (P : Plat) (b : Build) (d : Nat)
    (o : Road) (ch : List Bool) (w : Wr) (s : St) (hs : I s) : I (node {} P b d o ch w s).2 := by
  induction d generalizing o ch w s with
  | zero => exact hs
  | succ d ih =>
    unfold node
    split
    swap; · exact hs
    rename_i hj
    have ht : there s w = true := by
      simp only [judge, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hj
      exact hj.1.1.2
    split
    · exact h s w ht hs
    · exact seq_keeps _ (fun x _ s' hs' => ih _ _ _ _ hs') _ (h s w ht hs)

/-- An ordinary vote is on a request about an ordinary write, and no id is both. -/
def Named (s : St) : Prop :=
  (∀ v q, s.data (.vote v q) ≠ none → s.data (.ask false q) ≠ none) ∧
    ∀ q, s.data (.ask false q) ≠ none → s.ctl (.ask true q) = none

theorem put_named (s : St) (w : Wr) (h : there s w = true) (hs : Named s) : Named (put s w) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨o, x⟩ := w
  cases o with
  | rule k => exact ⟨fun v q => by simpa [put, isCtl] using h1 v q, fun q => by simpa [put, isCtl] using h2 q⟩
  | record k => exact ⟨fun v q => by simpa [put, isCtl] using h1 v q, fun q => by simpa [put, isCtl] using h2 q⟩
  | ask b q' =>
    simp only [there, Bool.and_eq_true, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] at h
    cases b with
    | true =>
      refine ⟨fun v q => by simpa [put, isCtl] using h1 v q, fun q hq => ?_⟩
      simp only [put, isCtl, ite_true] at hq ⊢
      by_cases he : q = q'
      · subst he; exact absurd h.2 (by simpa using hq)
      · simpa [Function.update_apply, he] using h2 q hq
    | false =>
      refine ⟨fun v q hq => ?_, fun q hq => ?_⟩ <;>
        simp only [put, isCtl, Bool.false_eq_true, ite_false, Function.update_apply] at hq ⊢ <;> by_cases he : q = q'
      · subst he; simpa using h.1
      · simp only [Obj.ask.injEq, he, and_false, ite_false]; exact h1 v q (by simpa using hq)
      · subst he; simpa using h.2
      · exact h2 q (by simpa [he] using hq)
  | vote v' q' =>
    simp only [there] at h
    cases hc : (s.ctl (.ask true q')).isSome with
    | true => exact ⟨fun v q => by simpa [put, isCtl, hc] using h1 v q, fun q => by simpa [put, isCtl, hc] using h2 q⟩
    | false =>
      have hn : s.ctl (.ask true q') = none := by simpa using hc
      refine ⟨fun v q hq => ?_, fun q => by simpa [put, isCtl, hn] using h2 q⟩
      simp only [put, isCtl, hn, Option.isSome_none, Bool.false_eq_true, ite_false, Function.update_apply] at hq ⊢
      by_cases he : q = q'
      · subst he; simpa [hn, Option.isSome_iff_ne_none] using h
      · simpa using h1 v q (by simpa [he] using hq)

theorem commit_named (P : Plat) (b : Build) (d : Nat) (s : St) (e : Ev) (hs : Named s) : Named (commit {} P b d s e).2 := by
  have := seq_keeps (I := Named) (f := fun x => node {} P b d x.1 [] x.2) (tops {} P b s e)
    (fun x _ s' h => node_keeps put_named P b d _ _ _ s' h) s hs
  simp only [commit]
  split
  · exact this
  · simpa using hs

theorem run_named (P : Plat) (b : Build) (d : Nat) (es : List Ev) (s : St) (hs : Named s) : Named (run {} P b d s es).1 := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih _ (commit_named P b d s e hs)

/-- The rows find a yes: `v` is on a request about a control write, wherever the vote is stored. -/
def Stands (s : St) (v q : Nat) : Prop :=
  s.ctl (.ask true q) ≠ none ∧ (s.ctl (.vote v q) = some 1 ∨ s.data (.vote v q) = some 1)

theorem Stands.control {s : St} {v q : Nat} (h : Stands s v q) (hn : Named s) : s.ctl (.vote v q) = some 1 :=
  h.2.resolve_right fun hd => h.1 (hn.2 q (hn.1 v q (by simp [hd])))

theorem yes_written (P : Plat) (d : Nat) (v q : Nat) (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ .vote v q)
    (hb : ∀ c A, ∀ x ∈ P.boot c A, x.obj ≠ .vote v q) (l : List Cause) (c : Tab) (hc : c (.vote v q) ≠ some 1)
    (hv : replay P d c l (.vote v q) = some 1) : ∃ a ws, .req a ws ∈ l ∧ ⟨.vote v q, some 1⟩ ∈ ws := by
  by_contra hno
  push Not at hno
  revert hv
  induction l generalizing c with
  | nil => exact hc
  | cons y l ih =>
    refine ih (Cause.act P d c y) ?_ fun a ws h => hno a ws (List.mem_cons_of_mem _ h)
    cases y with
    | start A M =>
      refine grows_not P _ _ hd d _ (fun x hx he => absurd he ?_) _ hc
      simp only [first, List.mem_append, List.mem_flatMap, List.mem_map] at hx
      rcases hx with hx | ⟨m, -, y, -, rfl⟩
      · exact hb _ _ x hx
      · simp
    | req a ws =>
      refine grows_not P _ _ hd d _ (fun x hx he hv => ?_) _ hc
      exact hno a ws List.mem_cons_self (by cases x; simp_all)

/-- A yes that the rows find on a request about a control write, after any run, was written by a request from outside that was
accepted. A vote of code counts for none: not one on a request that is there, nor one that came before it, nor one on the id
of another. `hd` and `hb`: the platform itself never votes. -/
theorem vote_from_outside (P : Plat) (b : Build) (d : Nat) (es : List Ev) (s : St) (v q : Nat)
    (hd : ∀ c w, ∀ x ∈ P.derive c w, x.obj ≠ .vote v q) (hb : ∀ c A, ∀ x ∈ P.boot c A, x.obj ≠ .vote v q)
    (hn : Named s) (hs : s.ctl (.vote v q) ≠ some 1) (hy : Stands (run {} P b d s es).1 v q) :
    ∃ a ws, .req a ws ∈ (run {} P b d s es).2 ∧ ⟨.vote v q, some 1⟩ ∈ ws :=
  yes_written P d v q hd hb _ _ hs (by rw [← explained]; exact hy.control (run_named P b d es s hn))

theorem seq_through {A : Type} {f : A → St → Bool × St} (l : List A) (x : A) (l' : List A) (s : St)
    (ok : (seq f (l ++ x :: l') s).1 = true) : (seq f l s).1 = true ∧ (f x (seq f l s).2).1 = true := by
  induction l generalizing s with
  | nil =>
    rw [List.nil_append, seq_cons] at ok
    exact ⟨rfl, by split at ok <;> assumption⟩
  | cons y l ih =>
    rw [List.cons_append, seq_cons] at ok
    rw [seq_cons]
    split at ok
    · rename_i hy; rw [ite_eq_left hy]; exact ih _ ok
    · rename_i hy; exact absurd ok hy

/-- Where the rows in force let an account make the write `w` only with a yes that stands (`hP`: `t` is any state, and the yes
is one the rows find, wherever it is stored), and a request of that account with `w` in it is accepted after any run, then the
yes that stood when `w` was asked was written by an accepted request: one before, or this one. -/
theorem agent_needs_yes (P : Plat) (b : Build) (d : Nat) (es : List Ev) (s : St) (a : Nat) (w : Wr) (ws : List Wr)
    (hd : ∀ c w, ∀ x ∈ P.derive c w, ∀ v q, x.obj ≠ .vote v q) (hb : ∀ c A, ∀ x ∈ P.boot c A, ∀ v q, x.obj ≠ .vote v q)
    (hn : Named s) (hs : ∀ v q, s.ctl (.vote v q) ≠ some 1) (hP : ∀ t, P.may t a w = true → ∃ v q, Stands t v q)
    (hw : w ∈ ws) (ok : (commit {} P b d (run {} P b d s es).1 (.req a ws)).1 = true) :
    ∃ t v q a' ws', P.may t a w = true ∧ Stands t v q ∧ .req a' ws' ∈ (run {} P b d s es).2 ++ [.req a ws] ∧
      ⟨.vote v q, some 1⟩ ∈ ws' := by
  obtain ⟨w1, w2, rfl⟩ := List.append_of_mem hw
  have ok' : (seq (fun x : Road × Wr => node {} P b d x.1 [] x.2) (w1.map (Road.edge a, ·) ++ (Road.edge a, w) ::
      w2.map (Road.edge a, ·)) (run {} P b d s es).1).1 = true := by
    by_contra hx
    simp [commit, tops, hx] at ok
  obtain ⟨h1, h2⟩ := seq_through _ _ _ _ ok'
  have hc := tops_ctl P b d _ _ h1
  have hnt := seq_keeps (I := Named) (f := fun x => node {} P b d x.1 [] x.2) (w1.map (Road.edge a, ·))
    (fun x _ s' h => node_keeps put_named P b d _ _ _ s' h) _ (run_named P b d es s hn)
  generalize seq (fun x : Road × Wr => node {} P b d x.1 [] x.2) (w1.map (Road.edge a, ·)) (run {} P b d s es).1 = r
    at h1 h2 hc hnt
  have hm : P.may r.2 a w = true := by
    cases d with
    | zero => simp [node] at h2
    | succ d => by_contra hx; simp [node, judge, hx] at h2
  obtain ⟨v, q, hy⟩ := hP _ hm
  have hv := hy.control hnt
  rw [hc, explained] at hv
  simp only [List.foldl_map, Road.outside, ite_true] at hv
  obtain ⟨a', ws', h3, h4⟩ := yes_written P d v q (fun c w x hx => hd c w x hx v q) (fun c A x hx => hb c A x hx v q)
    ((run {} P b d s es).2 ++ [.req a w1]) s.ctl (hs v q) (by
      simpa [replay, List.foldl_append, Cause.act] using hv)
  rcases List.mem_append.1 h3 with h3 | h3
  · exact ⟨r.2, v, q, a', ws', hm, hy, List.mem_append_left _ h3, h4⟩
  · simp only [List.mem_singleton, Cause.req.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨r.2, v, q, a', _, hm, hy, List.mem_append_right _ List.mem_cons_self, List.mem_append_left _ h4⟩

/-! ## Witnesses and controls

Objects: `rule 5` the owners' row, `rule 7` a table of the application's resource, `rule 6` a flow, `rule 8` a control object
with a version (`rule 81`) and a record of the application (`record 2`) that go with it, `rule 9` the table of a resource of
module 1; accounts from 100 on are agents. -/

/-- A platform. A start writes the owners' row, and a client once. An activation of the flow starts its schedule (`rule 60`),
its end leaves a task that names the latest run (`record 80`). New owners cancel (9) the open (7) request 5 about a control
object. The flow of value 1 copies `record 1` to `record 4`, the one of
value 2 to `rule 7`. An agent writes a control object with a yes on the open request 5, wherever the vote is stored. -/
def P0 : Plat where
  boot c A := if c (.rule 5) = some A then [] else
    ⟨.rule 5, some A⟩ :: (if c (.rule 5) = none then [⟨.record 90, some 1⟩] else []) ++
      if c (.ask true 5) = some 7 then [⟨.ask true 5, some 9⟩] else []
  tables m := if m = 1 then [(9, 91)] else if m = 2 then [(7, 72)] else []
  owner r := if r = 9 then 1 else 0
  derive c w := if w.obj = .rule 6 ∧ w.val ≠ none then [⟨.rule 60, some ((c (.record 1)).getD 0)⟩]
    else if w = ⟨.rule 8, none⟩ then [⟨.rule 81, none⟩] else []
  side s w := if w = ⟨.rule 6, none⟩ then [(80, s.data (.record 1))] else if w = ⟨.rule 8, none⟩ then [(2, none)] else []
  steps s := if s.ctl (.rule 6) = some 1 then [⟨.record 4, s.data (.record 1)⟩]
    else if s.ctl (.rule 6) = some 2 then [⟨.rule 7, s.data (.record 1)⟩] else []
  may s a w := decide (a < 100) || !isCtl s.ctl w.obj ||
    decide (s.ctl (.ask true 5) = some 7 ∧ (s.ctl (.vote 1 5) = some 1 ∨ s.data (.vote 1 5) = some 1))

def s0 : St := ⟨fun _ => none, fun _ => none⟩

/-- What is stored under the objects `os` after a run from an empty database. -/
def look (g : Cfg) (P : Plat) (b : Build) (es : List Ev) (os : List Obj) : List (Option Nat) :=
  let s := (run g P b 4 s0 es).1
  os.map fun o => (s.ctl o).or (s.data o)

def rule7 : Wr := ⟨.rule 7, some 70⟩
def rec1 : Wr := ⟨.record 1, some 10⟩
/-- A Hook that writes `x` at a write of `o`. -/
def hookAt (o : Obj) (x : Wr) : List Bool → Wr → St → Option (List Wr) := fun _ w _ => some (if w.obj = o then [x] else [])

/-- Not empty: the platform's rows and the listed module's table are there after a start, a person's own request writes a
table, and the flow in force copies a record to a record. -/
theorem witness : look {} P0 { mods := [1] } [.start 1, .req 1 [rule7], .req 1 [rec1], .req 1 [⟨.rule 6, some 1⟩], .flows]
    [.rule 5, .record 90, .rule 9, .rule 7, .rule 60, .record 4] =
      [some 1, some 1, some 91, some 70, some 0, some 10] := by decide

/-- A later start leaves the table that an owner put in the place of a module's. -/
theorem later_start_keeps : look {} P0 { mods := [1] } [.start 1, .req 1 [⟨.rule 9, some 92⟩], .start 1, .start 2]
    [.rule 5, .rule 9] = [some 2, some 92] := by decide

/-- Code is free where it should be: it writes records at a start, by itself, by a Hook below a request, and by a Hook below
a record that went with a control object. -/
theorem code_writes_records :
    look {} P0 { start := fun _ => [⟨rec1, 1, 1, some 1⟩] } [.start 1] [.record 1] = [some 10] ∧
    look {} P0 { tick := fun _ => [⟨rec1, 1, 1, some 1⟩] } [.tick] [.record 1] = [some 10] ∧
    look {} P0 { hook := hookAt (.record 3) rec1 } [.req 1 [⟨.record 3, some 1⟩]] [.record 1] = [some 10] ∧
    look {} P0 { hook := hookAt (.record 2) rec1 } [.req 1 [⟨.rule 8, some 1⟩], .req 1 [⟨.rule 8, none⟩]]
      [.rule 8, .record 1] = [none, some 10] := by decide

/-- A cascade below a request's control write is that request's: the version and the record go with it. -/
theorem cascade_passes : let put := Ev.req 1 [⟨.rule 8, some 1⟩, ⟨.rule 81, some 1⟩, ⟨.record 2, some 1⟩]
    look {} P0 {} [put] [.rule 8, .rule 81, .record 2] = [some 1, some 1, some 1] ∧
    look {} P0 {} [put, .req 1 [⟨.rule 8, none⟩]] [.rule 8, .rule 81, .record 2] = [none, none, none] := by decide

/-- The end of a schedule leaves a task that is made from the runs. It is a record, and nothing it says decides. -/
theorem task_is_a_record : look {} P0 {} [.req 1 [rec1], .req 1 [⟨.rule 6, some 1⟩], .req 1 [⟨.rule 6, none⟩]]
    [.rule 6, .record 80] = [none, some 10] := by decide

/-- A request of several writes: all of them, an ordinary one first, or none. -/
theorem batch_whole :
    look {} P0 {} [.req 1 [rec1, rule7, ⟨.rule 8, some 1⟩]] [.record 1, .rule 7, .rule 8] = [some 10, some 70, some 1] ∧
    look {} P0 { adm := fun _ w => w.obj ≠ .rule 8 } [.req 1 [rec1, rule7, ⟨.rule 8, some 1⟩]]
      [.record 1, .rule 7, .rule 8] = [none, none, none] := by decide

/-- An agent's activation is refused, and passes once a person said yes by a request. -/
theorem agent_passes :
    look {} P0 {} [.req 100 [rule7]] [.rule 7] = [none] ∧
    look {} P0 {} [.req 1 [⟨.ask true 5, some 7⟩], .req 1 [⟨.vote 1 5, some 1⟩], .req 100 [rule7]] [.rule 7] = [some 70] := by decide

theorem P0_never_votes : (∀ c w, ∀ x ∈ P0.derive c w, ∀ v q, x.obj ≠ .vote v q) ∧
    ∀ c A, ∀ x ∈ P0.boot c A, ∀ v q, x.obj ≠ .vote v q := by
  constructor
  · intro c w x hx v q
    simp only [P0] at hx
    split_ifs at hx <;> simp only [List.mem_singleton, List.not_mem_nil] at hx <;> simp [hx]
  · intro c A x hx v q
    simp only [P0] at hx
    split_ifs at hx <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp

theorem s0_named : Named s0 := ⟨fun _ _ h => absurd rfl h, fun _ h => absurd rfl h⟩

/-- The hypotheses of `agent_needs_yes`, and so of `vote_from_outside`, hold together, of a run after which the agent's request
goes through. -/
example : ∃ t v q a' ws', P0.may t 100 rule7 = true ∧ Stands t v q ∧
    .req a' ws' ∈ (run {} P0 {} 4 s0 [.req 1 [⟨.ask true 5, some 7⟩], .req 1 [⟨.vote 1 5, some 1⟩]]).2 ++ [.req 100 [rec1, rule7]] ∧
    ⟨.vote v q, some 1⟩ ∈ ws' :=
  agent_needs_yes P0 {} 4 _ s0 100 rule7 [rec1, rule7] P0_never_votes.1 P0_never_votes.2 s0_named (fun _ _ => by simp [s0])
    (fun t h => by
      have h : t.ctl (.ask true 5) = some 7 ∧ (t.ctl (.vote 1 5) = some 1 ∨ t.data (.vote 1 5) = some 1) := by
        simpa [P0, rule7, isCtl] using h
      exact ⟨1, 5, by simp [h.1], h.2⟩) (by simp) (by decide)

/-- `listed_adds_own` on a module that has a table. -/
example : replay P0 4 s0.ctl [.start 1 [1]] (.rule 7) = replay P0 4 s0.ctl [.start 1 []] (.rule 7) :=
  listed_adds_own P0 4 _ 1 [1] 7 (by decide) (by
    intro c w x hx
    simp only [P0] at hx
    split_ifs at hx <;> simp only [List.mem_singleton, List.not_mem_nil] at hx <;> simp [hx])

/-- New owners cancel the open request about a control object, with its yes: the agent's activation is refused. The same owners
again cancel nothing. -/
theorem new_owners_cancel : let es := [Ev.start 1, .req 1 [⟨.ask true 5, some 7⟩], .req 1 [⟨.vote 1 5, some 1⟩]]
    look {} P0 {} (es ++ [.start 2, .req 100 [rule7]]) [.rule 5, .ask true 5, .rule 7] = [some 2, some 9, none] ∧
    look {} P0 {} (es ++ [.start 1, .req 100 [rule7]]) [.rule 5, .ask true 5, .rule 7] = [some 1, some 7, some 70] := by decide

/-- `builds_agree` on two programs of other Go, with other records and other ordinary requests. -/
example : (run {} P0 { tick := fun _ => [⟨rec1, 1, 1, none⟩] } 4 s0 [.start 1, .tick, .req 1 [rule7]]).1.ctl =
    (run {} P0 {} 4 s0 [.start 1, .req 2 [⟨.record 3, some 1⟩], .req 1 [rule7]]).1.ctl :=
  builds_agree P0 _ _ 4 _ _ s0 s0 rfl (by decide)

/-- What a program can do: refuse. Two programs and one history that came are not one history that was accepted. -/
theorem refusal_is_seen :
    look {} P0 {} [.start 1, .req 1 [rule7]] [.rule 5, .rule 7] = [some 1, some 70] ∧
    look {} P0 { adm := fun _ w => w.obj ≠ .rule 7 } [.start 1, .req 1 [rule7]] [.rule 5, .rule 7] = [some 1, none] := by decide

/-- A check in the generator alone: where the data is received nothing asks, so an entry written by hand goes in. -/
theorem generator_alone_opens : let b : Build := { start := fun _ => [⟨rule7, 9, 0, none⟩] }
    look { asked := false } P0 b [.start 1] [.rule 5, .rule 7] = [some 1, some 70] ∧
    look {} P0 b [.start 1] [.rule 5, .rule 7] = [none, none] := by decide

/-- A way that trusts a module's name: the program calls itself as the platform's module does. -/
theorem trusted_name_opens : let b : Build := { start := fun _ => [⟨rule7, 1, 0, none⟩] }
    look { name := false } P0 b [.start 1] [.rule 5, .rule 7] = [some 1, some 70] ∧
    look {} P0 b [.start 1] [.rule 5, .rule 7] = [none, none] := by decide

/-- Authority taken for origin: code that acts as the owner writes what the owner may. -/
theorem owner_named_opens : let b : Build := { tick := fun _ => [⟨rule7, 9, 1, none⟩] }
    look { actor := false } P0 b [.start 1, .tick] [.rule 7] = [some 70] ∧
    look {} P0 b [.start 1, .tick] [.rule 7] = [none] := by decide

/-- A mark that lives in the context of a request and is not taken off: code keeps the context and asks later. -/
theorem kept_context_opens : let b : Build := { tick := fun _ => [⟨rule7, 9, 0, some 1⟩] }
    look { kept := false } P0 b [.start 1, .tick] [.rule 7] = [some 70] ∧
    look {} P0 b [.start 1, .tick] [.rule 7] = [none] := by decide

/-- "A request of a signed-in person" is not enough: a Hook on an ordinary record writes the table while the owner presses an
ordinary button. -/
theorem deputy_opens : let b : Build := { hook := hookAt (.record 1) rule7 }
    look { look := .nothing } P0 b [.start 1, .req 1 [rec1]] [.rule 7, .record 1] = [some 70, some 10] ∧
    look {} P0 b [.start 1, .req 1 [rec1]] [.rule 7, .record 1] = [none, none] := by decide

/-- A cascade is a request's when the request began it: below an ordinary record it is not, for the chain begins there. -/
theorem cascade_below_a_record : let b : Build := { hook := hookAt (.record 1) ⟨.rule 8, none⟩ }
    let es := [Ev.req 1 [⟨.rule 8, some 1⟩, ⟨.rule 81, some 1⟩], .req 1 [rec1]]
    look { look := .nothing } P0 b es [.rule 8, .rule 81, .record 1] = [none, none, some 10] ∧
    look {} P0 b es [.rule 8, .rule 81, .record 1] = [some 1, some 1, none] := by decide

/-- The outermost write alone is asked: the owner deletes a control object, a record of the application goes with it, and the
Hook of that record writes the table. -/
theorem outermost_alone_opens : let b : Build := { hook := hookAt (.record 2) rule7 }
    let es := [Ev.req 1 [⟨.rule 8, some 1⟩], .req 1 [⟨.rule 8, none⟩]]
    look { look := .outermost } P0 b es [.rule 7, .rule 8] = [some 70, none] ∧
    look {} P0 b es [.rule 7, .rule 8] = [none, some 1] := by decide

/-- A platform that writes a control object as the consequence of an ordinary record. -/
def P1 : Plat := { P0 with derive := fun _ w => if w.obj = .record 3 then [⟨.rule 7, w.val⟩] else [] }

/-- What the platform derives is exempt: code writes the record, and the platform the table that the record says. -/
theorem derived_unasked_opens : let b : Build := { tick := fun _ => [⟨⟨.record 3, some 70⟩, 9, 0, none⟩] }
    look { derived := false } P1 b [.tick] [.rule 7] = [some 70] ∧ look {} P1 b [.tick] [.rule 7, .record 3] = [none, none] := by
  decide

/-- A step of a flow taken for a request: the flow is the owner's, and the record it copies is the program's. -/
theorem step_as_request_opens : let b : Build := { tick := fun _ => [⟨⟨.record 1, some 70⟩, 9, 0, none⟩] }
    let es := [Ev.req 1 [⟨.rule 6, some 2⟩], .tick, .flows]
    look { step := false } P0 b es [.rule 7, .record 1] = [some 70, some 70] ∧
    look {} P0 b es [.rule 7, .record 1] = [none, some 70] := by decide

/-- A vote held an ordinary record: code says yes in a person's place, and the agent's activation goes through. -/
theorem vote_by_code_opens : let b : Build := { tick := fun _ => [⟨⟨.vote 1 5, some 1⟩, 9, 1, none⟩] }
    let es := [Ev.req 1 [⟨.ask true 5, some 7⟩], .tick, .req 100 [rule7]]
    look { vote := false } P0 b es [.vote 1 5, .rule 7] = [some 1, some 70] ∧
    look {} P0 b es [.vote 1 5, .rule 7] = [none, none] ∧
    look {} P0 b [Ev.req 1 [⟨.ask false 5, some 7⟩], .tick] [.vote 1 5] = [some 1] := by decide

/-- The same yes of code, before the request that it names: it is stored as an ordinary row, for nothing says yet what it is about,
and the rows find it when the owner makes the request. So would one on a request of the code's own under an id that a later
request takes, taken out again or not, and one between a delete that takes the row out and a restore. By the design a vote names a request that is
there, an id is taken once, and a request is not taken out. -/
theorem early_vote_opens : let own : Wr := ⟨.ask true 5, some 7⟩
    let yes : Wr := ⟨.vote 1 5, some 1⟩
    let b (l : List Wr) : Build := { tick := fun _ => l.map fun w => ⟨w, 9, 1, none⟩ }
    let first := [Ev.tick, .req 1 [own], .req 100 [rule7]]
    let after := [Ev.req 1 [own], .req 1 [⟨.ask true 5, none⟩], .tick, .req 1 [own], .req 100 [rule7]]
    look { there := false } P0 (b [yes]) first [.rule 7] = [some 70] ∧
    look { there := false } P0 (b [⟨.ask false 5, some 7⟩, yes]) first [.rule 7] = [some 70] ∧
    look { there := false } P0 (b [⟨.ask false 5, some 7⟩, yes, ⟨.ask false 5, none⟩]) first [.rule 7] = [some 70] ∧
    look { there := false } P0 (b [yes]) after [.rule 7] = [some 70] ∧
    look {} P0 (b [yes]) first [.vote 1 5, .ask true 5, .rule 7] = [none, some 7, none] ∧
    look {} P0 (b [⟨.ask false 5, some 7⟩, yes]) first [.vote 1 5, .ask true 5, .rule 7] = [some 1, none, none] ∧
    look {} P0 (b [⟨.ask false 5, some 7⟩, yes, ⟨.ask false 5, none⟩]) first [.vote 1 5, .ask true 5, .rule 7] =
      [none, some 7, none] ∧
    look {} P0 (b [yes]) after [.vote 1 5, .ask true 5, .rule 7] = [none, some 7, none] := by decide

/-- A pass that takes out what is past its time is code: it takes out records, and no control object, no vote about one neither. -/
theorem pass_leaves_control : let b (w : Wr) : Build := { tick := fun _ => [⟨w, 9, 0, none⟩] }
    let es := [Ev.req 1 [⟨.ask true 5, some 7⟩, ⟨.vote 1 5, some 1⟩, rule7, rec1], .tick]
    look {} P0 (b ⟨.record 1, none⟩) es [.record 1] = [none] ∧ look {} P0 (b ⟨.rule 7, none⟩) es [.rule 7] = [some 70] ∧
    look {} P0 (b ⟨.vote 1 5, none⟩) es [.vote 1 5] = [some 1] := by decide

/-- A request of approval is held as what it is about: code asks for a yes on a record, and for none on a control object. -/
theorem ask_by_code : let b (c : Bool) : Build := { tick := fun _ => [⟨⟨.ask c 5, some 7⟩, 9, 1, none⟩] }
    look {} P0 (b false) [.tick] [.ask false 5] = [some 7] ∧ look {} P0 (b true) [.tick] [.ask true 5] = [none] := by decide

/-- A derived row of a control object that reads a record: the schedule starts where the program's record says. -/
theorem derived_reads_record_opens : let b : Build := { tick := fun _ => [⟨rec1, 9, 0, none⟩] }
    let es := [Ev.tick, .req 1 [⟨.rule 6, some 1⟩]]
    look { view := false } P0 b es [.rule 6, .rule 60] = [some 1, some 10] ∧
    look { view := false } P0 {} es [.rule 6, .rule 60] = [some 1, some 0] ∧
    look {} P0 b es [.rule 6, .rule 60] = [some 1, some 0] := by decide

/-- A Hook of the program at a write of a control object: what it writes has control writes alone above it. -/
theorem hook_at_control_opens : let b : Build := { hook := hookAt (.rule 8) rule7 }
    look { hook := false } P0 b [.req 1 [⟨.rule 8, some 1⟩]] [.rule 7, .rule 8] = [some 70, some 1] ∧
    look {} P0 b [.req 1 [⟨.rule 8, some 1⟩]] [.rule 7, .rule 8] = [none, some 1] := by decide

/-- A module's table for a resource that is not its own is in force at a start. -/
theorem foreign_table_opens :
    look { own := false } P0 { mods := [2] } [.start 1] [.rule 5, .rule 7] = [some 1, some 72] ∧
    look {} P0 { mods := [2] } [.start 1] [.rule 5, .rule 7] = [some 1, none] := by decide

/-- A refusal after a part was written: the owners' row and the record stay of a start that was refused. -/
theorem late_refusal_leaves_part : let b : Build := { start := fun _ => [⟨rec1, 9, 0, none⟩, ⟨rule7, 9, 0, none⟩] }
    look { whole := false } P0 b [.start 1] [.rule 5, .record 1, .rule 7] = [some 1, some 10, none] ∧
    look {} P0 b [.start 1] [.rule 5, .record 1, .rule 7] = [none, none, none] := by decide

end Z0laws.Origin

import Z0laws.Kinds

/-!
# FirstRules: the first rules of a module, at the first install and when an installed application lists it later

The rule. A program gives no rule. What a start puts in force of itself is the table that a module of the platform has for a
resource which it declares itself, at the first install as at every later one. A table that the application or a module of
anybody else has is not taken, for a resource of its own neither: the resource is closed, with no decision and no draft, until
an owner writes one.

When an application that is installed starts with a resource of a platform's module that is new to this database, the module's
table for it is in force at once, and nothing else is. That is so for a module it did not have, and for a resource that a
module it has gains in a later version (`gained_resource_opens`; the second is one clause, `Cfg.gains`, and every law
is proved without it too; of the runs at the end five are written for it: `gained_resource_opens`,
`older_alone_served_opens`, `renamed_resource_opens`, `forgotten_known_opens` and `purged_rule_returns`). A table of the
platform that a later release changed is a draft, for an owner to put in force.

A handler of the platform that lacks its row refuses the start. A handler of anybody else does not: the application starts,
and that handler's write is refused until an owner's table lets it in.

"New" cannot be read from the decisions. A resource closed on purpose has none, exactly as one nobody ever served
(`forgotten_known_opens`). So the database keeps `known`, the names of the resources a start has served. It only grows.

Model. `R` is the names of every resource in play but core's own (finitely many), `T` a permission table (a version of
it, any type). The state (`St`): core's part is `Kinds.DS`, the document of core's tables with the history of the owner
sets, moved only by `Kinds.dstep`; `dec r` is the decision of `r` (`Row`: live or deleted, and the table it has in
force), `none` when there is no row at all; `known` is `none` in a database no start that keeps names has touched.
A program (`Prog`) is what one build brings: the application's own types and tables, its modules (`Mod`: the resources
each declares, the tables it has, and whether it is one of the platform's), core's tables and what its handlers need.
What a start takes of a program is `Prog.given`: the tables of the platform's modules for the resources they declare
(`platTab`), the Needs of their handlers, and core's own tables. A start of this release is `start (form b) p.given`; one up to
v0.10 is `start (form b) p`, of the program as it was built (`v10` in the runs). The mechanism is one, so a law of any program
that is handed to a start is one of both. There the table a program means for a resource is the application's when it has one,
else the declaring module's (`ownTab`), and one that only another module has is foreign; of `p.given` that is `platTab`, and
none is foreign.
The control part of a start (`start`) is one SERIALIZABLE transaction. A refusal rolls back that part.
For the earlier business commit and the hold on people see `Kinds.Hold`.
- no decision was ever made (`Ever` fails): the first install, every resource gets its table in force (`ownTab`);
- else each resource that is new (`New`) gets its table in force; any other table is a draft at most
  (`draft`: the decision is made when there is no live one, the table in force stays);
- `known` grows by every resource served, those of the application and of every module.
`New`: `known` is there and does not hold it, a module of the program declares it, and NO resource which that module
declares and `known` does not hold has a decision, live or deleted. `known` absent while a decision exists is an older
installation: nothing is new in it.
A start is refused before anything is written when it would make a resource known on which a handler has a Need, with
nothing in force there and no table of this start that meets it, and so is a first install with any Need unmet
(`fault`). Any other Need is asked after the commit. Of `p.given` the Needs are those of the platform's handlers.
The other events: `old`, a start of an older release, which knows no `known` and puts every table of its program in force
at the first install, the foreign ones too; `api`, any change of one
decision by anybody (created, activated, taken out, deleted, restored: the row becomes any row); `purge`, a deleted row
is gone; `core`, a change of core's tables.
`Cfg` names each part of the design; a control drops or changes one of them.

Which release a law is of.
- Of both, for any program that is handed to a start: the second list below, `own_only`, `first_rules_open`, `first_install` and
  `first_install_ready` among them. Up to v0.10 "the program" there is the one that was built, so they say that the
  application's table goes in force, that a foreign one is a draft and that every Need is asked.
- Of `p.given` alone: the first list below.
- Up to v0.10 alone: the last heading.

Laws of `p.given`, `p` any program. "Installed" is `Ever`: some decision was ever made.
- `platform_only`: whatever the state, what a start changes in force had no decision, and it gets the table that a module of the
  platform has for a resource which it declares. The converse: `platform_opens` (installed, each new resource of one gets
  it) and `platform_install` (each resource of one does, and every other is closed with no decision).
- `others_write_none`: where no module of the platform has a table for its own resource, a start writes no decision, not a
  draft. `bare_writes_none`: a program with no table writes none at all, in any state.
- `seed_away` (installed): with the tables taken out of its program an application keeps what it has in force.
- `starts`: with the Needs of the platform's handlers met and its owners accepted by core, a start is accepted.
  `platform_ready`, `platform_need_refuses`: a first install that is accepted meets every Need of the platform's
  handlers, and one unmet refuses it. `others_need_never_refuses`: the Needs of any other handler change no start.
  `others_need_waits` (with owners, of a resource that the program serves): such a handler is refused over any run, until an
  owner puts a table in force that lets it in.
- `handover_core_alone`: new owners get core's own tables, whatever the program has in their place.
- `way_back` (installed): a program of before, started after this release, opens nothing that this one served, of the resources
  that are not core's. `way_back_after_install`: after a first install of this release it does when that one declared no owner
  and had no table of a platform's module, and only then. Two more ways that open: `way_back_core` (a new set of owners: the
  program's own table of a resource of core) and `way_back_emptied` (no owner, and every decision deleted and purged).

Laws of a start of any program handed to it, so of `p.given` too. "With owners" is `Owned`: a set of owners was declared.
- `own_only`: whatever the state, what a start changes in force had no decision, and it gets the application's table or, when
  that has none, the declaring module's; of an installed application it is a new resource. The converse: `first_rules_open`
  (installed, each new resource gets it) and `first_install` (each resource does, and one with a foreign table alone gets a
  draft). `first_install_ready`: an accepted first install meets every Need in the program.
- `nothing_moves` (installed): over a start, hand-overs included, every resource in `known` and every one with a decision
  keeps the table in force it had, and a live decision is untouched.
- `once`, `once_served` (with owners): a resource a start has served is never moved again but by a change of its own
  decision, over any run of starts of any programs of either release, hand-overs, purges and changes of others.
- `older_opens_nothing` (installed, no `known`): the first start that keeps names puts nothing in force, for any program.
- `old_start_keeps` (installed): a start of the older release leaves `known` and what is in force as they were.
  `sibling_keeps_closed`: what it leaves is a decision of a module it alone has served, and one such decision keeps every
  resource of that module that `known` lacks closed.
- `start_again`: a start repeated, with the owners resolved to any ids, changes nothing at all.
- `known_has_table`: whatever the state, an accepted start makes no resource known on which there is a Need and which has
  nothing in force. `ready_after` (installed): after it every Need is met exactly when those on the resources
  that were not new were met before.
- `rename_keeps`: two rows renamed, the one in `known` and the decision, give the new name what the old had. They are written
  by whoever runs the database, never by a program: one that is renamed in the program alone is a new resource, and closed.
- `refused_then_repaired`: a refused start left nothing, so the repaired program starts and opens, before a first install
  or after. `upgraded_then_new`: an older installation upgraded without the module finds it new afterwards.
  `leftovers_refuse`: the drafts a module left under the older release refuse every start with it, `known` untouched;
  `leftovers_removed`: with their rows removed it is new.
- `handover_moves_core_only`: a start that hands over does to every decision and to `known` what the same start without
  owners does; core's part moves as `Kinds.declare_once` says.
Witnesses: `module_added` (the whole life: installed, module added, its Need met, the rule changed later is a draft),
`given_at_install`, `plugin_starts_closed`, `gained_resource_opens`, `trap_stays_closed`, `need_of_another_waits` (the Needs
asked after the commit), `handover_replaces_the_applications`, `program_judges_no_owner`.
Limits, proved: `way_back_installs`, `way_back_core`, `way_back_emptied`,
`old_leaves_no_trace` with `unseen_module_opens` and `older_alone_served_opens`,
`renamed_resource_opens`, `no_owner_no_decision_installs`.
Controls, each the same run under the design and under the form without one part: `application_table_opens` (the program
handed over as it was built), `trusted_module_opens` (a module the platform's by its own word), `need_locks` and
`plugin_starts_closed` (every Need refuses, as up to v0.10: the application never runs, so no owner gives the row),
`forgotten_known_opens` (`known` not asked), `older_by_owners_opens` (an older installation told by its declared owners),
`older_unasked_opens`, `resource_clause_opens`, `no_decision_clause_replaces`, `known_shrinks_opens`,
`known_only_opened_opens`, `known_of_the_owner_set_opens`, `purged_rule_returns`, `unasked_need_locks` (no Need asked before
the commit), `first_install_locks`, `upgrade_with_module_locks` and `leftovers_lock` (only those on a new resource),
`rename_of_known_alone_locks`, `stale_read_reopens`.

Up to v0.10 alone, under a heading of their own: `app_table_repairs`, `app_table_meant`, `module_over_app_opens`,
`foreign_at_install`, `foreign_need_refused`, `foreign_draft_waits`, `foreign_table_opens`, `upgrade_same`,
`upgrade_run_same`.

What it does NOT say. Anything of core's own resources but at a hand-over, for they are not in `R`: that a module's table for
one of them never goes in force is asked of the implementation (World 8). Flows and records of a module: a first install puts
the flows of a platform's module in force when what they call has a table; a later start leaves them as drafts. What a table
lets in (`Need.adm` is any function). That a later table of the platform is offered as a draft only where that takes nothing
away from an owner: the model has the decision of a draft, not its text. That a platform's module is good: it is the
platform's word. What a program of before leaves beside what is in force: it still writes drafts and makes flows. A name taken
over: a resource that the application itself served under the name is in `known`, so a module that declares it later gets a
draft. Who may write a decision, but a start: that is `Origin`; here `api` is any change by anybody.
With no owner declared and no decision at all, none ever made or every one deleted and purged, the next start is a first
install, as before, and opens the platform's tables for what `known` holds too (`no_owner_no_decision_installs`; `once` asks
for an owner). A core resource that a release adds has no table in force until a hand-over, as before.
A resource that only the older release served, before this one or after it, and that has no decision left beside it, is
new: that start leaves the state as it was (`old_leaves_no_trace`), and no rule that reads this state can tell
(`unseen_module_opens`, `older_alone_served_opens`). The state is the decisions, `known` and core's part; the records of
the resources are not in it. So the deploy that upgrades takes no module away, and while an application is rolled back no
module is added to it or upgraded.
A resource of a platform's module that is renamed in the module alone is a new name, open at once over the records it had
(`renamed_resource_opens`).

The world the implementation must make true.
1. `known` is a table of its own, a row for each name, and never a column of the owners' rows: an installation may have
   no owner (`older_by_owners_opens`), and a hand-over writes a new row (`known_of_the_owner_set_opens`). Core's own names
   are in it, so it is empty exactly when it is absent. A read that fails refuses the start; it is never "absent".
2. The reads (`known`, every decision with the deleted ones) and the writes are the one SERIALIZABLE transaction of the
   declaration, as is every change through the API; it is run again from its reads on 40001, 40P01, 23505 and 23P01. Below
   that a start puts back what an owner has just taken out (`stale_read_reopens`).
3. No start of this release takes a name out of `known`, and nothing else writes it but the statements that rename a
   resource. They are two, on the row of `known` and on the decision (`rename_keeps`): with the first alone the
   module is locked out (`rename_of_known_alone_locks`), with none it opens (`renamed_resource_opens`). They write a policy,
   so whoever runs the database makes them, and no migration of a program has them.
4. `known` is written with every resource served, those with no table, those of the application and those of a plugin too
   (`known_only_opened_opens`).
5. A first rule that cannot be saved or activated ends the start and rolls back `known` with the rest. So does a Need of a
   platform's handler on a resource that `known` lacked, that had nothing in force and that no table put in force by this start
   meets, on an older installation too, and any unmet Need of one at a first install
   (`first_install_locks`, `upgrade_with_module_locks`, `leftovers_lock`). A
   Need on a resource that is known, or that had a table in force, is asked after the commit, as before: a module's draft
   stays. An owner can activate that draft from the release still running only when the table names no handler which that
   release has not.
6. One module declares a resource, and the resource is the module's own: its type is the one that the module brings. An
   application that puts a type of its own under the name would get the module's table for it, so it is refused. The one type
   that an application may extend is the person of the module of identity, and there the module's Hook runs first, whatever the
   application's type says. Whether a module is the platform's is told by a type that nothing outside the platform can
   name, and never by a name or by a word of the module (`trusted_module_opens`); so for the handler of a Need, which is of the
   module that brings it. A module of the platform gives whole tables, for the resources it declares, and no rows for a table
   of another, and its flows call its own resources alone. For a table naming a platform flow, see
   `Binding.bound`. Persist the module key and fresh id together on installation. Never reuse an id.
   Check the declaring module's key against the trusted slot catalogue. Neither comes from the table.
   Never reassign a slot. Refuse a disagreement with an earlier binding. Lock the evidence and flow while
   binding, including on retry. For older flows check every version against the exact definitions
   shipped for that slot and its start stamp. Report missing or ambiguous evidence, keep the running
   versions and require explicit reconciliation.
7. A decision is made only for a resource the program serves; so a decision outside `known` is the older release's.
8. The first table of a resource of core, by a first install and by a hand-over, is core's own (`handover_core_alone`). One
   that a program up to v0.10 had put in its place is in force until then, and is replaced: the owner is told before. On the way
   back a new set of owners does the contrary (`way_back_core`): who goes back declares none.
9. An unmet Need of a handler that is not the platform's stops nothing: no start, no check before a deploy and no activation of
   an owner. Each of them says it, and the handler's own write is asked of the table in force like any other.
10. What else a start judges by tables (the owners' accounts, first records) reads core's and those of the platform's modules,
   whether this start puts them in force or not. At a hand-over the table of the accounts is known and is not put in force
   again, and it judges the new owner all the same.
-/

namespace Z0laws.FirstRules

open Kinds (DS dstep dz0 allOwn)

variable {R T : Type} [Fintype R] [DecidableEq R]

/-- The decision of a resource: live or deleted, and the table it names as the one in force. -/
structure Row (T : Type) where
  live : Bool
  act : Option T
deriving DecidableEq

structure Mod (R T : Type) where
  decl : List R
  seed : R → Option T := fun _ => none
  /-- It is one of the platform's own, by its type: no name it is given makes it one. -/
  plat : Bool
  /-- Trusted module identity, independent of the tables and their references. -/
  key : Option Nat := none

/-- A handler's Need: a resource, and whether a table admits what the handler does there (any function). -/
structure Need (R T : Type) where
  res : R
  adm : T → Bool
  /-- The handler is one of a module of the platform. -/
  plat : Bool

/-- What one build of the application brings. `seedFor` and `jd` are core's (`Kinds.dstep`). -/
structure Prog (R T : Type) where
  own : List R := []
  app : R → Option T := fun _ => none
  mods : List (Mod R T) := []
  needs : List (Need R T) := []
  seedFor : List Nat → Kinds.Doc := Kinds.ownedBy 1
  jd : Kinds.Judge := Kinds.jall

def Prog.served (p : Prog R T) : Finset R := (p.own ++ p.mods.flatMap (·.decl)).toFinset

/-- The module of the program that declares `r`. -/
def Prog.declarer (p : Prog R T) (r : R) : Option (Mod R T) := p.mods.find? fun m => decide (r ∈ m.decl)

/-- The table the program means for a resource: the application's, else that of the module that declares it. -/
def Prog.ownTab (p : Prog R T) (r : R) : Option T := (p.app r).or ((p.declarer r).bind (·.seed r))

/-- The table of `r` in the program, whoever seeds it: `ownTab`, else a foreign one. -/
def Prog.seedTab (p : Prog R T) (r : R) : Option T :=
  (p.app r).or (((p.declarer r).bind (·.seed r)).or (p.mods.findSome? (·.seed r)))

structure St (R T : Type) where
  ds : DS
  dec : R → Option (Row T)
  known : Option (Finset R)

/-- An empty database, with the principals `pop`. -/
def empty (pop : Kinds.Pop) : St R T := ⟨Kinds.dsE pop, fun _ => none, none⟩

def St.inForce (s : St R T) (r : R) : Option T := (s.dec r).bind fun d => if d.live then d.act else none

/-- Some decision was ever made, core's own or another. -/
def Ever (s : St R T) : Prop := s.ds.fs.head.isSome = true ∨ ∃ r, (s.dec r).isSome = true

instance (s : St R T) : Decidable (Ever s) := inferInstanceAs (Decidable (_ ∨ _))

/-- How a start tells an older installation when `known` is absent: a decision exists (`ever`), an owner set was
declared (`owners`), or not at all (`off`: absent is empty). -/
inductive Older | ever | owners | off
deriving DecidableEq

/-- Whose decisions make a resource not new: any of its module's that `known` lacks, its own, or none. -/
inductive Clause | module | resource | off
deriving DecidableEq

/-- What a start leaves in `known`: what was there and all it serves; what it serves; what was there and what it opened;
or, on a hand-over, what it serves (`known` as a part of the owners' row). -/
inductive Keep | grows | served | opened | ownerRow
deriving DecidableEq

/-- Which unmet Needs refuse a start before its commit: none, those on a new resource, or those on every resource that has
nothing in force and that `known` lacks, on every one at a first install. -/
inductive Ask | none | new | unknown
deriving DecidableEq

structure Cfg where
  older : Older := .ever
  /-- A resource in `known` is not new. -/
  useKnown : Bool := true
  clause : Clause := .module
  /-- Only a resource a module declares, with its own table. -/
  own : Bool := true
  /-- The application's table takes the place of the module's. -/
  app : Bool := true
  keep : Keep := .grows
  ask : Ask := .unknown
  /-- A module `known` holds already may open a resource it gains in a later version. -/
  gains : Bool := true
  /-- A first install puts every table of the program in force, the foreign ones too. -/
  foreign : Bool := false

/-- The form of the laws. `gains` is the one clause of `New` they do not depend on: each is proved for both. -/
def form (gains : Bool) : Cfg := { gains := gains }

def design : Cfg := form true

/-- The form of the releases that kept `known` first: at the first install a foreign table is in force. -/
def before (gains : Bool) : Cfg := { form gains with foreign := true }

def readKnown (g : Cfg) (s : St R T) : Option (Finset R) := s.known.or <| match g.older with
  | .ever => none
  | .owners => if s.ds.hist = [] then some ∅ else none
  | .off => some ∅

def isNew (g : Cfg) (p : Prog R T) (s : St R T) (r : R) : Bool := match readKnown g s with
  | none => false
  | some K => (!g.own || (p.declarer r).isSome) && (!g.useKnown || decide (r ∉ K)) && match g.clause with
    | .off => true
    | .resource => (s.dec r).isNone
    | .module => ((p.declarer r).elim [r] (·.decl)).all fun r' => if r' ∈ K then g.gains else (s.dec r').isNone

def tab (g : Cfg) (p : Prog R T) (r : R) : Option T :=
  if g.own then if g.app then p.ownTab r else ((p.declarer r).bind (·.seed r)).or (p.app r) else p.seedTab r

/-- The tables a start puts in force. -/
def plan (g : Cfg) (p : Prog R T) (s : St R T) (r : R) : Option T :=
  if Ever s then if isNew g p s r then tab g p r else none else if g.foreign then p.seedTab r else p.ownTab r

/-- A table of the program that is not put in force: a decision is there for its draft, and what is in force stays. -/
def draft (p : Prog R T) (s : St R T) (r : R) : Option (Row T) :=
  if (p.seedTab r).isSome && !(s.dec r).any (·.live) then some ⟨true, none⟩ else s.dec r

/-- A handler has a Need on a resource with nothing in force, no table of this start meets it, and the start would make the
resource known or is a first install. -/
def fault (g : Cfg) (p : Prog R T) (s : St R T) : Bool := match g.ask with
  | .none => false
  | .new => decide (Ever s) && p.needs.any fun n => isNew g p s n.res && !(tab g p n.res).any n.adm
  | .unknown => p.needs.any fun n =>
      (!decide (Ever s) || decide (n.res ∉ s.known.getD ∅)) && (s.inForce n.res).isNone && !(plan g p s n.res).any n.adm

/-- Core's part of a start: with no owners nothing, else `Kinds`' declaration. -/
def declare (p : Prog R T) (A I N : List Nat) (d : DS) : Option DS :=
  if A = [] then some d else dstep dz0 allOwn p.seedFor p.jd d (.declare A I N)

def nextKnown (g : Cfg) (p : Prog R T) (snap s : St R T) (d : DS) : Finset R := match g.keep with
  | .grows => s.known.getD ∅ ∪ p.served
  | .served => p.served
  | .opened => s.known.getD ∅ ∪ p.served.filter fun r => (plan g p snap r).isSome
  | .ownerRow => if d.hist = s.ds.hist then s.known.getD ∅ ∪ p.served else p.served

/-- A start that decides on what it read (`snap`) and writes into `s`. At SERIALIZABLE the two are one (`start`). -/
def startOn (g : Cfg) (p : Prog R T) (A I N : List Nat) (snap s : St R T) : Option (St R T) :=
  if fault g p snap then none else (declare p A I N s.ds).map fun d =>
    ⟨d, fun r => match plan g p snap r with
      | some t => some ⟨true, some t⟩
      | none => draft p s r, some (nextKnown g p snap s d)⟩

def start (g : Cfg) (p : Prog R T) (A I N : List Nat) (s : St R T) : Option (St R T) := startOn g p A I N s s

/-- A start of the older release: the first install, or drafts; it neither reads nor writes `known`. -/
def oldStart (p : Prog R T) (A I N : List Nat) (s : St R T) : Option (St R T) := (declare p A I N s.ds).map fun d =>
  ⟨d, fun r => match (if Ever s then none else p.seedTab r) with
    | some t => some ⟨true, some t⟩
    | none => draft p s r, s.known⟩

inductive Ev (R T : Type)
  | start (p : Prog R T) (A I N : List Nat)
  | old (p : Prog R T) (A I N : List Nat)
  | api (r : R) (d : Row T)
  | purge (r : R)
  | core (own : Kinds.Module → Kinds.Move → Kinds.FS → Bool) (e : Kinds.FEv)

def step (g : Cfg) (s : St R T) : Ev R T → Option (St R T)
  | .start p A I N => start g p A I N s
  | .old p A I N => oldStart p A I N s
  | .api r d => some { s with dec := Function.update s.dec r (some d) }
  | .purge r => if (s.dec r).any (·.live) then none else some { s with dec := Function.update s.dec r none }
  | .core own e => (dstep dz0 own (Kinds.ownedBy 1) Kinds.jall s.ds (.api e)).map fun d => { s with ds := d }

def run (g : Cfg) : St R T → List (Ev R T) → Option (St R T)
  | s, [] => some s
  | s, e :: es => (step g s e).bind fun s' => run g s' es

/-! ## What new means -/

variable {b : Bool}

/-- `r` is new to the database for the program: `known` is there and lacks it, the module `m` declares it, and no
resource of `m` that `known` lacks has a decision. With `b` false, `known` lacks every resource of `m`: only a module that
is listed for the first time opens anything. -/
def New (b : Bool) (p : Prog R T) (s : St R T) (r : R) : Prop :=
  ∃ K m, s.known = some K ∧ r ∉ K ∧ p.declarer r = some m ∧ (∀ r' ∈ m.decl, r' ∉ K → s.dec r' = none) ∧
    (b = false → ∀ r' ∈ m.decl, r' ∉ K)

omit [Fintype R] in
theorem declarer_spec {p : Prog R T} {r : R} {m : Mod R T} (h : p.declarer r = some m) : m ∈ p.mods ∧ r ∈ m.decl :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

omit [Fintype R] in
theorem served_of_declarer {p : Prog R T} {r : R} {m : Mod R T} (h : p.declarer r = some m) : r ∈ p.served := by
  have := declarer_spec h
  simp only [Prog.served, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨m, this⟩

omit [Fintype R] in
theorem isNew_iff (p : Prog R T) (s : St R T) (r : R) : isNew (form b) p s r = true ↔ New b p s r := by
  unfold isNew New readKnown form
  cases hk : s.known with
  | none => simp
  | some K =>
    cases hd : p.declarer r with
    | none => simp
    | some m =>
      simp only [Option.or, Option.isSome_some, Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, Option.elim, List.all_eq_true]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨K, m, rfl, h1, rfl, fun r' hr hK => by simpa [hK] using h2 r' hr, fun hb r' hr hK => ?_⟩
        have := h2 r' hr
        simp [hK, hb] at this
      · rintro ⟨K', m', hK, h1, hm, h2, h3⟩
        cases hK; cases hm
        refine ⟨h1, fun r' hr => ?_⟩
        by_cases hx : r' ∈ K
        · cases b with
          | true => simp [hx]
          | false => exact absurd hx (h3 rfl r' hr)
        · simp [hx, h2 r' hr hx]

omit [Fintype R] in
/-- A new resource has no decision itself, live or deleted. -/
theorem New.no_decision {p : Prog R T} {s : St R T} {r : R} (h : New b p s r) : s.dec r = none := by
  obtain ⟨K, m, -, hr, hm, hd, -⟩ := h
  exact hd r (declarer_spec hm).2 hr

omit [Fintype R] in
theorem draft_inForce (p : Prog R T) (s : St R T) (r : R) (d : DS) (f : R → Option (Row T)) (K : Option (Finset R))
    (hf : f r = draft p s r) : (St.mk d f K).inForce r = s.inForce r := by
  unfold St.inForce draft at *
  simp only [hf]
  split_ifs with h
  · cases hd : s.dec r with
    | none => simp
    | some x => simp_all
  · rfl

omit [Fintype R] in
theorem draft_live (p : Prog R T) (s : St R T) (r : R) (x : Row T) (h : s.dec r = some x) (hl : x.live = true) :
    draft p s r = some x := by simp [draft, h, hl]

/-- An accepted start, taken apart. -/
theorem start_spec {p : Prog R T} {A I N : List Nat} {s s' : St R T} (h : start (form b) p A I N s = some s') :
    fault (form b) p s = false ∧ declare p A I N s.ds = some s'.ds ∧ s'.known = some (s.known.getD ∅ ∪ p.served) ∧
      ∀ r, s'.dec r = match plan (form b) p s r with
        | some t => some ⟨true, some t⟩
        | none => draft p s r := by
  unfold start startOn at h
  split_ifs at h with hf
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨by simpa using hf, hd, rfl, fun _ => rfl⟩

omit [Fintype R] in
theorem tab_design (p : Prog R T) : tab (form b) p = p.ownTab := rfl

theorem plan_new {p : Prog R T} {s : St R T} (he : Ever s) {r : R} (h : New b p s r) :
    plan (form b) p s r = p.ownTab r := by
  simp [plan, he, (isNew_iff p s r).2 h, tab_design]

omit [Fintype R] [DecidableEq R] in
theorem not_ever_dec {s : St R T} (he : ¬ Ever s) (r : R) : s.dec r = none := by
  by_contra hx; exact he (Or.inr ⟨r, Option.isSome_iff_ne_none.2 hx⟩)

theorem plan_install {p : Prog R T} {s : St R T} (he : ¬ Ever s) (r : R) : plan (form b) p s r = p.ownTab r := by
  simp [plan, he, form]

omit [Fintype R] in
theorem ownTab_iff {p : Prog R T} {r : R} {t : T} : p.ownTab r = some t ↔
    p.app r = some t ∨ p.app r = none ∧ ∃ m, p.declarer r = some m ∧ m.seed r = some t := by
  cases h : p.app r <;> simp [Prog.ownTab, h, Option.bind_eq_some_iff]

theorem plan_not_new {p : Prog R T} {s : St R T} (he : Ever s) {r : R} (h : ¬ New b p s r) : plan (form b) p s r = none := by
  simp [plan, he, mt (isNew_iff p s r).1 h]

theorem not_new_keeps {p : Prog R T} {A I N : List Nat} {s s' : St R T} (he : Ever s)
    (h : start (form b) p A I N s = some s') {r : R} (hn : ¬ New b p s r) :
    s'.dec r = draft p s r ∧ s'.inForce r = s.inForce r := by
  have hd := (start_spec h).2.2.2 r
  rw [plan_not_new he hn] at hd
  exact ⟨hd, draft_inForce p s r s'.ds s'.dec s'.known hd⟩

/-! ## The laws -/

/-- Rule: "nothing that was there moves". Over a start of an installed application, a hand-over or not, every resource
that `known` holds or that has a decision, live or deleted, has in force after it what it had before, and a live
decision is the same row. -/
theorem nothing_moves (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start (form b) p A I N s = some s') (r : R) (hr : (∃ K, s.known = some K ∧ r ∈ K) ∨ s.dec r ≠ none) :
    s'.inForce r = s.inForce r ∧ ∀ x, s.dec r = some x → x.live = true → s'.dec r = some x := by
  have hn : ¬ New b p s r := by
    intro hn
    rcases hr with ⟨K, hK, hm⟩ | hd
    · obtain ⟨K', -, hK', hm', -⟩ := hn
      rw [hK] at hK'; cases hK'; exact hm' hm
    · exact hd hn.no_decision
  obtain ⟨h1, h2⟩ := not_new_keeps he h hn
  exact ⟨h2, fun x hx hl => h1.trans (draft_live p s r x hx hl)⟩

/-- Of any program that is handed to a start (of `p.given` it says `platform_only`). Whatever the state, a first install
included: a resource whose table in force a start changes had no decision, live or deleted, and what is in force after it
is the application's table for it or, when the application has none, that of the module that declares it. So a foreign
table is never put in force by a start. In an installed application the resource is a module's, and `known` was there and
lacked it. `r` is no resource of core: that a module's whole table for one of those does not go in force is World 8, which
nothing here proves. -/
theorem own_only (p : Prog R T) (A I N : List Nat) (s s' : St R T) (h : start (form b) p A I N s = some s') (r : R)
    (hc : s'.inForce r ≠ s.inForce r) :
    s.dec r = none ∧
    (∃ t, s'.inForce r = some t ∧
      (p.app r = some t ∨ p.app r = none ∧ ∃ m, p.declarer r = some m ∧ m.seed r = some t)) ∧
    (Ever s → ∃ K m, s.known = some K ∧ r ∉ K ∧ p.declarer r = some m) := by
  have hd := (start_spec h).2.2.2 r
  cases hp : plan (form b) p s r with
  | none => rw [hp] at hd; exact absurd (draft_inForce p s r s'.ds s'.dec s'.known hd) hc
  | some t =>
    rw [hp] at hd
    have hi : s'.inForce r = some t := by simp [St.inForce, hd]
    by_cases he : Ever s
    · by_cases hn : New b p s r
      · obtain ⟨K, m, hK, hr, hm, -⟩ := id hn
        exact ⟨hn.no_decision, ⟨t, hi, ownTab_iff.1 (plan_new he hn ▸ hp)⟩, fun _ => ⟨K, m, hK, hr, hm⟩⟩
      · exact absurd (not_new_keeps he h hn).2 hc
    · exact ⟨not_ever_dec he r, ⟨t, hi, ownTab_iff.1 (plan_install he r ▸ hp)⟩, fun h => absurd h he⟩

/-- Of any program that is handed to a start: an accepted start puts the program's table of each new
resource in force, the application's when it has one. -/
theorem first_rules_open (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start (form b) p A I N s = some s') (r : R) (hn : New b p s r) (t : T) (ht : p.ownTab r = some t) :
    s'.inForce r = some t := by
  have hd := (start_spec h).2.2.2 r
  rw [plan_new he hn, ht] at hd
  simp [St.inForce, hd]

/-- Of any program that is handed to a start. After a first install each resource has in force the application's table,
else the declaring module's, and nothing when neither gives one: a table that another module gives for it is then a draft
(its decision is there, with nothing in force). All that is served is in `known`. -/
theorem first_install (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : ¬ Ever s)
    (h : start (form b) p A I N s = some s') (r : R) :
    s'.inForce r = p.ownTab r ∧
    (p.ownTab r = none → p.seedTab r ≠ none → s'.dec r = some ⟨true, none⟩) ∧
    ∃ K, s'.known = some K ∧ p.served ⊆ K := by
  obtain ⟨-, -, hk, hd⟩ := start_spec h
  have hd := hd r
  have h0 := not_ever_dec he r
  rw [plan_install he] at hd
  refine ⟨?_, fun hn hf => ?_, _, hk, Finset.subset_union_right⟩
  · cases ht : p.ownTab r with
    | none => rw [ht] at hd; rw [draft_inForce p s r s'.ds s'.dec s'.known hd]; simp [St.inForce, h0]
    | some t => rw [ht] at hd; simp [St.inForce, hd]
  · rw [hn] at hd
    simpa [draft, h0, Option.isSome_iff_ne_none, hf] using hd

/-- Of any program that is handed to a start: a first install that is accepted meets every Need in
it, whatever `known` holds: a program that forgot one, or left it to a foreign table, is refused and leaves nothing, no
owner declared. -/
theorem first_install_ready (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : ¬ Ever s)
    (h : start (form b) p A I N s = some s') (n : Need R T) (hn : n ∈ p.needs) :
    (s'.inForce n.res).any n.adm = true := by
  have h0 := not_ever_dec he n.res
  rw [(first_install p A I N s s' he h n.res).1]
  have := List.any_eq_false.1 (start_spec h).1 n hn
  simpa [St.inForce, h0, plan_install he, he] using this

/-- Rule: "an older installation opens nothing". `known` is absent and a decision exists, owners declared or not: the
first start of this release leaves everything in force as it was, for any program, and all it serves is known. -/
theorem older_opens_nothing (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s) (hk : s.known = none)
    (h : start (form b) p A I N s = some s') : (∀ r, s'.inForce r = s.inForce r) ∧ s'.known = some p.served := by
  refine ⟨fun r => (not_new_keeps he h ?_).2, ?_⟩
  · rintro ⟨K, -, hK, -⟩; rw [hk] at hK; cases hK
  · simpa [hk] using (start_spec h).2.2.1

/-- Rule: "the older release touches neither". Its start on an installed application leaves `known` and everything in
force as they were; a live decision is the same row. So it hides from `known` what it serves
(`sibling_keeps_closed`, `old_leaves_no_trace`). -/
theorem old_start_keeps (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : oldStart p A I N s = some s') : s'.known = s.known ∧ ∀ r, s'.inForce r = s.inForce r := by
  simp only [oldStart, he, ite_true, Option.map_eq_some_iff] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨rfl, fun r => draft_inForce p s r _ _ _ rfl⟩

/-- Rule: "a module the older release has served is not new": one decision, live or deleted, of a resource `r'` that
the same module declares and `known` lacks keeps `r` as it is. -/
theorem sibling_keeps_closed (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start (form b) p A I N s = some s') (r r' : R) (m : Mod R T) (hm : p.declarer r = some m) (hr' : r' ∈ m.decl)
    (hk : ∀ K, s.known = some K → r' ∉ K) (hd : s.dec r' ≠ none) : s'.inForce r = s.inForce r := by
  refine (not_new_keeps he h ?_).2
  rintro ⟨K, m', hK, -, hm', ha, -⟩
  rw [hm] at hm'; cases hm'
  exact hd (ha r' hr' (hk K hK))

/-! ### Over a run -/

/-- An owner set was declared: core's tables are in force. -/
def Owned (s : St R T) : Prop := s.ds.fs.head.isSome = true

theorem dstep_owned {own : Kinds.Module → Kinds.Move → Kinds.FS → Bool} {sf : List Nat → Kinds.Doc} {jd : Kinds.Judge}
    {d d' : DS} {e : Kinds.DEv} (h : dstep dz0 own sf jd d e = some d') (ho : d.fs.head.isSome = true) :
    d'.fs.head.isSome = true := by
  cases e with
  | declare A I N =>
    rcases Kinds.declare_once own sf jd d d' A I N h with ⟨-, rfl⟩ | ⟨-, -, hf⟩
    · exact ho
    · simp [hf]
  | api e =>
    cases e with
    | seed D => simp [dstep] at h
    | propose m p r mt =>
      simp only [dstep, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      unfold Kinds.fstep at hf
      simp only at hf
      split at hf
      · cases hf
      · split_ifs at hf; cases hf; exact ho
    | dec x =>
      simp only [dstep, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      unfold Kinds.fstep at hf
      simp only at hf
      split at hf <;> [skip; cases hf]
      split_ifs at hf <;> cases hf <;> first | rfl | exact ho
    | withdraw p =>
      simp only [dstep, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      unfold Kinds.fstep at hf
      simp only at hf
      split at hf <;> [skip; cases hf]
      split_ifs at hf; cases hf; exact ho

omit [Fintype R] [DecidableEq R] in
theorem declare_owned {p : Prog R T} {A I N : List Nat} {d d' : DS} (h : declare p A I N d = some d')
    (ho : d.fs.head.isSome = true) : d'.fs.head.isSome = true := by
  unfold declare at h
  split_ifs at h with hA
  · cases h; exact ho
  · exact dstep_owned h ho

theorem step_owned {g : Cfg} {s s' : St R T} {e : Ev R T} (h : step g s e = some s') (ho : Owned s) : Owned s' := by
  cases e with
  | start p A I N =>
    simp only [step, start, startOn] at h
    split_ifs at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact declare_owned hd ho
  | old p A I N =>
    simp only [step, oldStart, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact declare_owned hd ho
  | api r d => cases h; exact ho
  | purge r => simp only [step] at h; split_ifs at h; cases h; exact ho
  | core own e =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact dstep_owned hd ho

/-- One event keeps an owned state owned, a known resource known, and what is in force there, unless it is a change of
that resource's own decision. -/
theorem step_known {s s' : St R T} {e : Ev R T} (h : step (form b) s e = some s') (ho : Owned s) {r : R}
    (hk : ∃ K, s.known = some K ∧ r ∈ K) :
    Owned s' ∧ (∃ K, s'.known = some K ∧ r ∈ K) ∧ ((∀ d, e ≠ .api r d) → s'.inForce r = s.inForce r) := by
  refine ⟨step_owned h ho, ?_⟩
  obtain ⟨K, hK, hr⟩ := id hk
  cases e with
  | start p A I N =>
    refine ⟨⟨_, (start_spec h).2.2.1, ?_⟩, fun _ => (nothing_moves p A I N s s' (Or.inl ho) h r (Or.inl hk)).1⟩
    simp [hK, hr]
  | old p A I N =>
    have hs := old_start_keeps p A I N s s' (Or.inl ho) h
    exact ⟨⟨K, hs.1.trans hK, hr⟩, fun _ => hs.2 r⟩
  | api r' d =>
    cases h
    refine ⟨hk, fun hne => ?_⟩
    have : r ≠ r' := fun he => hne d (by rw [he])
    simp [St.inForce, Function.update_of_ne this]
  | purge r' =>
    simp only [step] at h
    split_ifs at h with hl
    cases h
    refine ⟨hk, fun _ => ?_⟩
    by_cases he : r = r'
    · subst he
      cases hd : s.dec r with
      | none => simp [St.inForce, hd]
      | some x => simp [hd] at hl; simp [St.inForce, hd, hl]
    · simp [St.inForce, Function.update_of_ne he]
  | core own e =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨d, -, rfl⟩ := h
    exact ⟨hk, fun _ => rfl⟩

/-- Rule: "once". In an application with owners, a resource in `known` keeps what is in force over ANY run without a
change of its own decision: starts of any programs of this release and the older one, modules that come and go,
hand-overs, purges, changes of others. So what the owners took out, replaced or deleted stays so: run it from the state
they left. -/
theorem once (es : List (Ev R T)) (s s' : St R T) (ho : Owned s) (r : R) (hk : ∃ K, s.known = some K ∧ r ∈ K)
    (hr : run (form b) s es = some s') (hn : ∀ d, .api r d ∉ es) : s'.inForce r = s.inForce r := by
  induction es generalizing s with
  | nil => cases hr; rfl
  | cons e es ih =>
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨s1, h1, h2⟩ := hr
    obtain ⟨ho1, hk1, hf⟩ := step_known h1 ho hk
    rw [ih s1 ho1 hk1 h2 fun d hd => hn d (List.mem_cons_of_mem _ hd)]
    exact hf fun d hd => hn d (by simp [hd])

/-- Rule: "once it was served, only its owners move it". Whatever happened (`es`, changes of `r`'s own decision
included) since a start that served `r`, with a table or none, opened or closed: the next start of any program leaves
what is in force there. -/
theorem once_served (p q : Prog R T) (A I N A' I' N' : List Nat) (es : List (Ev R T)) (s s1 s2 s3 : St R T)
    (h1 : start (form b) p A I N s = some s1) (ho : Owned s1) (r : R) (hr : r ∈ p.served)
    (h2 : run (form b) s1 es = some s2) (h3 : start (form b) q A' I' N' s2 = some s3) : s3.inForce r = s2.inForce r := by
  have hk : ∃ K, s1.known = some K ∧ r ∈ K := ⟨_, (start_spec h1).2.2.1, Finset.mem_union_right _ hr⟩
  clear h1
  have : Owned s2 ∧ ∃ K, s2.known = some K ∧ r ∈ K := by
    induction es generalizing s1 with
    | nil => cases h2; exact ⟨ho, hk⟩
    | cons e es ih =>
      simp only [run, Option.bind_eq_some_iff] at h2
      obtain ⟨s1', h1', h2'⟩ := h2
      obtain ⟨ho1, hk1, -⟩ := step_known h1' ho hk
      exact ih s1' ho1 h2' hk1
  exact (nothing_moves q A' I' N' s2 s3 (Or.inl this.1) h3 r (Or.inl this.2)).1

/-! ### Repeated, handed over, refused -/

omit [Fintype R] [DecidableEq R] in
theorem declare_again {p : Prog R T} {A I N : List Nat} {d d' : DS} (h : declare p A I N d = some d') (I' N' : List Nat) :
    declare p A I' N' d' = some d' := by
  unfold declare at *
  split_ifs at * with hA
  · rfl
  · have hm : A ∈ d'.hist := by
      rcases Kinds.declare_once _ _ _ _ _ _ _ _ h with ⟨hm, rfl⟩ | ⟨-, hh, -⟩
      · exact hm
      · simp [hh]
    simp [dstep, dz0, Kinds.DEng.key, hm]

/-- An installed application stays one. -/
theorem start_ever {p : Prog R T} {A I N : List Nat} {s s1 : St R T} (h : start (form b) p A I N s = some s1)
    (he : Ever s) : Ever s1 := by
  obtain ⟨-, hds, -, hd⟩ := start_spec h
  rcases he with ho | ⟨r, hr⟩
  · exact Or.inl (declare_owned hds ho)
  · refine Or.inr ⟨r, ?_⟩
    rw [hd r]
    cases plan (form b) p s r with
    | some t => rfl
    | none => simp only [draft]; split_ifs <;> simp_all

/-- Rule: "two instances at once are as one". The start of the same program and owner set again (the second instance, or
the retry of a transaction whose first run did commit), its owners resolved to any ids, changes nothing at all. -/
theorem start_again (p : Prog R T) (A I N I' N' : List Nat) (s s1 : St R T) (h : start (form b) p A I N s = some s1) :
    start (form b) p A I' N' s1 = some s1 := by
  obtain ⟨hf0, hds, hk, hd⟩ := start_spec h
  have hnew : ∀ r, ¬ New b p s1 r := by
    rintro r ⟨K, m, hK, hr, hm, -⟩
    rw [hk] at hK; cases hK
    exact hr (Finset.mem_union_right _ (served_of_declarer hm))
  have hf : fault (form b) p s1 = false := by
    refine List.any_eq_false.2 fun n hn => ?_
    have h1 : n.res ∉ s1.known.getD ∅ → n.res ∉ s.known.getD ∅ := by rw [hk]; simp +contextual
    have h2 : s1.inForce n.res = none → s.inForce n.res = none ∧ plan (form b) p s n.res = none := by
      have hd' := hd n.res
      cases hp : plan (form b) p s n.res with
      | some t => rw [hp] at hd'; simp [St.inForce, hd']
      | none => rw [hp] at hd'; rw [draft_inForce p s n.res s1.ds s1.dec s1.known hd']; simp
    have h0 := List.any_eq_false.1 hf0 n hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, not_and] at h0 ⊢
    intro ⟨ha, hc⟩
    refine absurd (by simp [(h2 hc).2]) (h0 ⟨?_, (h2 hc).1⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at ha ⊢
    exact ha.imp (mt (start_ever h)) h1
  have hdraft : ∀ r, draft p s1 r = s1.dec r := by
    intro r
    have := hd r
    unfold draft
    rw [this]
    cases hp : plan (form b) p s r with
    | some t => simp
    | none =>
      simp only [draft]
      split_ifs <;> simp_all
  have hplan : ∀ r, plan (form b) p s1 r = none := by
    intro r
    by_cases he : Ever s1
    · exact plan_not_new he (hnew r)
    · by_cases he0 : Ever s
      · exact absurd (start_ever h he0) he
      · simp only [plan, he, ite_false]
        by_contra hx
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx
        exact he (Or.inr ⟨r, by rw [hd r]; simp [plan, he0, ht]⟩)
  unfold start startOn
  simp only [hf, Bool.false_eq_true, ite_false, declare_again hds I' N', Option.map_some, hplan, hdraft,
    Option.some.injEq]
  have : nextKnown (form b) p s1 s1 s1.ds = s.known.getD ∅ ∪ p.served := by
    simp [nextKnown, form, hk, Finset.union_assoc]
  rw [this, ← hk]

/-- Rule: "a hand-over keeps all of it". A start with any owner set does to every decision and to `known` what the same
start with none does, so every law above holds over it; core's part is `Kinds`' declaration (`Kinds.declare_once`). -/
theorem handover_moves_core_only (p : Prog R T) (A I N : List Nat) (s s' : St R T)
    (h : start (form b) p A I N s = some s') : start (form b) p [] [] [] s = some { s' with ds := s.ds } ∧
      (s'.ds = s.ds ∨ s'.ds.hist = s.ds.hist ++ [A] ∧ s'.ds.fs.head = some (p.seedFor I)) := by
  obtain ⟨hf, hds, hk, hd⟩ := start_spec h
  constructor
  · unfold start startOn
    simp only [hf, Bool.false_eq_true, ite_false, declare, ite_true, Option.map_some, Option.some.injEq,
      St.mk.injEq, true_and]
    exact ⟨funext fun r => (hd r).symm, hk.symm⟩
  · unfold declare at hds
    split_ifs at hds with hA
    · exact Or.inl (Option.some.inj hds).symm
    · rcases Kinds.declare_once _ _ _ _ _ _ _ _ hds with ⟨-, he⟩ | ⟨-, hh, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨hh, by rw [he]⟩

/-- What the check of the rows asks of one Need: a table in force that admits it. -/
def Met (s : St R T) (n : Need R T) : Prop := (s.inForce n.res).any n.adm = true

/-- Rule: "no start locks a module out". A resource that an accepted start makes known, any at a first install, and on which
one of its handlers has a Need, has a table in force after it: the one it had, or one that meets the Need. For any
state: a first install, an older installation, a new module. -/
theorem known_has_table (p : Prog R T) (A I N : List Nat) (s s' : St R T)
    (h : start (form b) p A I N s = some s') (n : Need R T) (hn : n ∈ p.needs)
    (hk : Ever s → n.res ∉ s.known.getD ∅) : s'.inForce n.res ≠ none ∧ (s.inForce n.res = none → Met s' n) := by
  have hf := List.any_eq_false.1 (start_spec h).1 n hn
  have hc : (!decide (Ever s) || decide (n.res ∉ s.known.getD ∅)) = true := by by_cases he : Ever s <;> simp [he, hk]
  simp only [hc, Bool.true_and] at hf
  have hd := (start_spec h).2.2.2 n.res
  cases hp : plan (form b) p s n.res with
  | some t =>
    rw [hp] at hd
    have hi : s'.inForce n.res = some t := by simp [St.inForce, hd]
    refine ⟨by simp [hi], fun h0 => ?_⟩
    unfold Met; rw [hi]
    simpa [h0, hp] using hf
  | none =>
    rw [hp] at hd
    have hi := draft_inForce p s n.res s'.ds s'.dec s'.known hd
    have h0 : s.inForce n.res ≠ none := fun h0 => by simp [h0, hp] at hf
    exact ⟨by rwa [hi], fun hx => absurd hx h0⟩

/-- Rule: "and then the module starts". After an accepted start of an installed application every Need of the program is
met exactly when each on a resource that was not new was met before it: the Needs of a module on its own new resources
are always met. -/
theorem ready_after (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start (form b) p A I N s = some s') :
    (∀ n ∈ p.needs, Met s' n) ↔ ∀ n ∈ p.needs, ¬ New b p s n.res → Met s n := by
  have hold : ∀ n : Need R T, ¬ New b p s n.res → (Met s' n ↔ Met s n) := fun n hn => by
    unfold Met; rw [(not_new_keeps he h hn).2]
  refine ⟨fun hm n hn hw => (hold n hw).1 (hm n hn), fun hm n hn => ?_⟩
  by_cases hw : New b p s n.res
  · have hf := (start_spec h).1
    have := List.any_eq_false.1 hf n hn
    obtain ⟨K, m, hK, hr, -⟩ := id hw
    simp only [plan_new he hw, hK, St.inForce, hw.no_decision, Option.getD_some, hr, not_false_eq_true, decide_true,
      Bool.or_true, Option.bind_none, Option.isNone_none, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this
    cases ht : p.ownTab n.res with
    | none => simp [ht] at this
    | some t => unfold Met; rw [first_rules_open p A I N s s' he h n.res hw t ht]; rwa [ht] at this
  · exact (hold n hw).2 (hm n hn hw)

/-- Rule: "a refused start can be repaired". A Need on a resource that `known` lacks, any at a first install, with
nothing in force there and no table of this start that meets it, refuses the start, which leaves nothing. So the program
`q` that puts right every such
Need finds the state as it was: its start is accepted (when core accepts its owner set, `d`) and puts all it plans in
force. The state is any: before a first install (`plan` is then `ownTab`, for every resource) or after. -/
theorem refused_then_repaired (p q : Prog R T) (A I N : List Nat) (s : St R T) (d : DS)
    (hds : declare q A I N s.ds = some d) (n : Need R T) (hn : n ∈ p.needs)
    (hk : Ever s → n.res ∉ s.known.getD ∅) (h0 : s.inForce n.res = none)
    (hbad : (plan (form b) p s n.res).any n.adm = false)
    (hgood : ∀ n' ∈ q.needs, (Ever s → n'.res ∉ s.known.getD ∅) → s.inForce n'.res = none →
      (plan (form b) q s n'.res).any n'.adm = true) :
    start (form b) p A I N s = none ∧ ∃ s', start (form b) q A I N s = some s' ∧
      ∀ r t, plan (form b) q s r = some t → s'.inForce r = some t := by
  constructor
  · have : fault (form b) p s = true := List.any_eq_true.2 ⟨n, hn, by
      by_cases he : Ever s <;> simp [he, hk, h0, hbad]⟩
    simp [start, startOn, this]
  · have hf : fault (form b) q s = false := by
      refine List.any_eq_false.2 fun n' hn' => ?_
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, not_and]
      intro ⟨h1, h2⟩
      have h1 : Ever s → n'.res ∉ s.known.getD ∅ := fun he => by simpa [he] using h1
      simp [hgood n' hn' h1 h2]
    have hs : ∃ s', start (form b) q A I N s = some s' := by simp [start, startOn, hf, hds]
    obtain ⟨s', hs⟩ := hs
    refine ⟨s', hs, fun r t ht => ?_⟩
    have hd := (start_spec hs).2.2.2 r
    rw [ht] at hd
    simp [St.inForce, hd]

/-- Rule: "upgrade alone, then add the module". An older installation is started by a program `q` that serves none of the
module's resources and seeds none; no decision of them exists. Then each is new to a program `p` that has the module, and
`refused_then_repaired` and `platform_opens` say the rest. -/
theorem upgraded_then_new (p q : Prog R T) (A I N : List Nat) (s s1 : St R T) (he : Ever s) (h0 : s.known = none)
    (h : start (form b) q A I N s = some s1) (r : R) (m : Mod R T) (hm : p.declarer r = some m)
    (hq : ∀ r' ∈ m.decl, r' ∉ q.served ∧ q.seedTab r' = none ∧ s.dec r' = none) : New b p s1 r := by
  have hK := (older_opens_nothing q A I N s s1 he h0 h).2
  refine ⟨_, m, hK, (hq r (declarer_spec hm).2).1, hm, fun r' hr' _ => ?_, fun _ r' hr' => (hq r' hr').1⟩
  have hn : ¬ New b q s r' := by rintro ⟨K, -, hx, -⟩; rw [h0] at hx; cases hx
  rw [(not_new_keeps he h hn).1]
  simp [draft, hq r' hr']

/-- Rule: "what the older release left behind refuses, and only refuses". A module was tried under the older release, which
left decisions with nothing in force. A handler needs a resource of it that `known` lacks, and some resource `r'` of the
module that `known` lacks has a decision: every start of this release with the module is refused and leaves nothing, no
name in `known` neither. -/
theorem leftovers_refuse (p : Prog R T) (A I N : List Nat) (s : St R T) (he : Ever s) (n : Need R T) (hn : n ∈ p.needs)
    (hk : n.res ∉ s.known.getD ∅) (h0 : s.inForce n.res = none) (m : Mod R T) (hm : p.declarer n.res = some m) (r' : R)
    (hr' : r' ∈ m.decl) (hk' : r' ∉ s.known.getD ∅) (hd : s.dec r' ≠ none) : start (form b) p A I N s = none := by
  have hnew : ¬ New b p s n.res := by
    rintro ⟨K, m', hK, -, hm', ha, -⟩
    rw [hm] at hm'; cases hm'
    exact hd (ha r' hr' (by simpa [hK] using hk'))
  have : fault (form b) p s = true :=
    List.any_eq_true.2 ⟨n, hn, by simp [hk, h0, plan_not_new he hnew]⟩
  simp [start, startOn, this]

omit [Fintype R] in
/-- The way out of `leftovers_refuse`: with every decision of the module's resources removed, the rows themselves and not
only marked deleted, each of them that `known` lacks is new (with `b` false, when `known` lacks them all). -/
theorem leftovers_removed (p : Prog R T) (s : St R T) (K : Finset R) (hK : s.known = some K) (r : R) (hr : r ∉ K)
    (m : Mod R T) (hm : p.declarer r = some m) (hb : b = false → ∀ r' ∈ m.decl, r' ∉ K) :
    New b p { s with dec := fun r' => if r' ∈ m.decl then none else s.dec r' } r :=
  ⟨K, m, hK, hr, hm, fun r' hr' _ => by simp [hr'], hb⟩

/-- What a migration that renames the resource `o` to `n` does to the state: the row of `known`, and with `both` the
decision too. -/
def St.rename (both : Bool) (o n : R) (s : St R T) : St R T :=
  { s with
    known := s.known.map fun K => K.image fun r => if r = o then n else r
    dec := fun r => if both then if r = n then s.dec o else if r = o then none else s.dec r else s.dec r }

omit [Fintype R] in
/-- Rule: "a rename moves nothing". A migration that renames both rows gives the new name exactly what the old one had:
its decision, what is in force and its place in `known`; every other resource keeps its own. So `once` goes on holding
for the new name, over any run after it. -/
theorem rename_keeps (s : St R T) (o n : R) (hn : ∀ K, s.known = some K → n ∉ K) :
    (s.rename true o n).dec n = s.dec o ∧ (s.rename true o n).inForce n = s.inForce o ∧
    ((∃ K, (s.rename true o n).known = some K ∧ n ∈ K) ↔ ∃ K, s.known = some K ∧ o ∈ K) ∧
    ∀ r, r ≠ o → r ≠ n → (s.rename true o n).inForce r = s.inForce r ∧
      ((∃ K, (s.rename true o n).known = some K ∧ r ∈ K) ↔ ∃ K, s.known = some K ∧ r ∈ K) := by
  refine ⟨by simp [St.rename], by simp [St.rename, St.inForce], ?_,
    fun r hr hr' => ⟨by simp [St.rename, St.inForce, hr, hr'], ?_⟩⟩
  · cases hK : s.known with
    | none => simp [St.rename, hK]
    | some K =>
      simp only [St.rename, hK, Option.map_some, Option.some.injEq, exists_eq_left', Finset.mem_image]
      constructor
      · rintro ⟨x, hx, he⟩
        split_ifs at he with hxo
        · exact hxo ▸ hx
        · exact absurd (he ▸ hx) (hn K hK)
      · exact fun ho => ⟨o, ho, by simp⟩
  · cases hK : s.known with
    | none => simp [St.rename, hK]
    | some K =>
      simp only [St.rename, hK, Option.map_some, Option.some.injEq, exists_eq_left', Finset.mem_image]
      constructor
      · rintro ⟨x, hx, he⟩
        split_ifs at he with hxo
        · exact absurd he.symm hr'
        · exact he ▸ hx
      · exact fun h => ⟨r, h, by simp [hr]⟩

/-- A limit of ANY rule that reads this state (the records of the resources are not in it): a start of the older release
whose every table has a live decision leaves the state exactly as it was, whatever modules it lists. What it served with
no table and no decision is nowhere written (`unseen_module_opens`). -/
theorem old_leaves_no_trace (p : Prog R T) (s : St R T) (he : Ever s)
    (h : ∀ r, p.seedTab r = none ∨ (s.dec r).any (·.live) = true) : oldStart p [] [] [] s = some s := by
  have : ∀ r, draft p s r = s.dec r := by
    intro r; unfold draft; rcases h r with h | h <;> simp [h]
  simp [oldStart, declare, he, this]

/-! ## What a program gives

The laws above are of a start and of any program that is handed to it. Up to v0.10 that is the program as it was built, tables
of the application and of every module in it. From then on it is `p.given`: whatever a program holds, a start takes from it the
tables that a module of the platform has for its own resources, core's own tables and core's judge of a new owner's account,
and the Needs of the platform's handlers.
Each law above holds of it, for it holds of every program. -/

/-- The table that the platform's module has for `r`, a resource that it declares. -/
def Prog.platTab (p : Prog R T) (r : R) : Option T := (p.declarer r).bind fun m => if m.plat then m.seed r else none

/-- What a start takes from a program. -/
def Prog.given (p : Prog R T) : Prog R T :=
  { p with
    app := fun _ => none
    mods := p.mods.map fun m => { m with seed := p.platTab }
    needs := p.needs.filter (·.plat)
    seedFor := Kinds.ownedBy 1
    jd := Kinds.platformUser }

omit [Fintype R] in
theorem platTab_iff {p : Prog R T} {r : R} {t : T} : p.platTab r = some t ↔
    ∃ m, p.declarer r = some m ∧ m.plat = true ∧ m.seed r = some t := by
  simp [Prog.platTab, Option.bind_eq_some_iff]

omit [Fintype R] in
theorem given_served (p : Prog R T) : p.given.served = p.served := by
  simp [Prog.served, Prog.given, List.flatMap_map]

omit [Fintype R] in
theorem given_declarer (p : Prog R T) (r : R) : p.given.declarer r =
    (p.declarer r).map fun m => { m with seed := p.platTab } := by
  simp [Prog.declarer, Prog.given, List.find?_map, Function.comp_def]

omit [Fintype R] in
theorem given_ownTab (p : Prog R T) (r : R) : p.given.ownTab r = p.platTab r := by
  have h : p.given.ownTab r = (p.given.declarer r).bind (·.seed r) := rfl
  rw [h, given_declarer]
  cases hd : p.declarer r with
  | none => simp [Prog.platTab, hd]
  | some m => rfl

omit [Fintype R] in
theorem given_seedTab (p : Prog R T) (r : R) : p.given.seedTab r = p.platTab r := by
  have h : p.given.seedTab r = (p.given.ownTab r).or (p.given.mods.findSome? (·.seed r)) := by
    simp [Prog.seedTab, Prog.ownTab, Prog.given]
  rw [h, given_ownTab]
  cases ht : p.platTab r with
  | some t => rfl
  | none =>
    refine List.findSome?_eq_none_iff.2 fun m hm => ?_
    obtain ⟨m', -, rfl⟩ := List.mem_map.1 hm
    simp [ht]

omit [Fintype R] in
theorem given_new (p : Prog R T) (s : St R T) (r : R) : New b p.given s r ↔ New b p s r := by
  simp only [New, given_declarer]
  constructor
  · rintro ⟨K, m, h1, h2, h3, h4⟩
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.1 h3
    exact ⟨K, m', h1, h2, hm, h4⟩
  · rintro ⟨K, m, h1, h2, h3, h4⟩
    exact ⟨K, { m with seed := p.platTab }, h1, h2, by rw [h3]; rfl, h4⟩

/-- Rule: "a module of the platform, for its own". Whatever the state, a first install included: a resource whose table in force
a start changes had no decision, live or deleted, and what is in force after it is the table that a module of the platform
has for a resource which it declares itself. No table of the application goes in force, and none of another module, for a
resource of its own neither. In an installed application the resource is one that `known` lacked. `r` is no resource of core:
`handover_core_alone` has those. -/
theorem platform_only (p : Prog R T) (A I N : List Nat) (s s' : St R T) (h : start (form b) p.given A I N s = some s') (r : R)
    (hc : s'.inForce r ≠ s.inForce r) :
    s.dec r = none ∧
    (∃ m t, p.declarer r = some m ∧ m.plat = true ∧ m.seed r = some t ∧ s'.inForce r = some t) ∧
    (Ever s → ∃ K, s.known = some K ∧ r ∉ K) := by
  obtain ⟨h1, ⟨t, ht, -⟩, h3⟩ := own_only p.given A I N s s' h r hc
  refine ⟨h1, ?_, fun he => let ⟨K, _, hK, hr, _⟩ := h3 he; ⟨K, hK, hr⟩⟩
  have hp : p.platTab r = some t := by
    by_cases he : Ever s
    · by_cases hn : New b p.given s r
      · cases hq : p.given.ownTab r with
        | some u => rw [first_rules_open p.given A I N s s' he h r hn u hq] at ht; rw [← given_ownTab, hq, ht]
        | none =>
          have hd := (start_spec h).2.2.2 r
          rw [plan_new he hn, hq] at hd
          exact absurd (draft_inForce p.given s r s'.ds s'.dec s'.known hd) hc
      · exact absurd (not_new_keeps he h hn).2 hc
    · rw [← given_ownTab, ← (first_install p.given A I N s s' he h r).1, ht]
  obtain ⟨m, hm, hx, hs⟩ := platTab_iff.1 hp
  exact ⟨m, t, hm, hx, hs, ht⟩

/-- Rule: "in force at once" (the converse of `platform_only`): an accepted start of an installed application puts the table of
each new resource of a platform's module in force. -/
theorem platform_opens (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start (form b) p.given A I N s = some s') (r : R) (hn : New b p s r) (m : Mod R T) (hm : p.declarer r = some m)
    (hp : m.plat = true) (t : T) (ht : m.seed r = some t) : s'.inForce r = some t :=
  first_rules_open p.given A I N s s' he h r ((given_new p s r).2 hn) t
    ((given_ownTab p r).trans (platTab_iff.2 ⟨m, hm, hp, ht⟩))

/-- Rule: "the first install too". After it each resource has in force the table of the platform's module that declares it, and
every other resource nothing: it is closed, with no decision made for it. All that is served is in `known`. -/
theorem platform_install (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : ¬ Ever s)
    (h : start (form b) p.given A I N s = some s') (r : R) :
    s'.inForce r = p.platTab r ∧ (p.platTab r = none → s'.dec r = none) ∧ ∃ K, s'.known = some K ∧ p.served ⊆ K := by
  obtain ⟨h1, -, h3⟩ := first_install p.given A I N s s' he h r
  rw [given_ownTab] at h1
  rw [given_served] at h3
  refine ⟨h1, fun hn => ?_, h3⟩
  have hd := (start_spec h).2.2.2 r
  rw [plan_install he, given_ownTab, hn] at hd
  rw [hd]
  simp [draft, given_seedTab, hn, not_ever_dec he r]

/-- A first install that is accepted meets every Need of the platform's handlers, whatever `known` holds: a module of the
platform that forgot a table refuses it, and leaves nothing, no owner declared. -/
theorem platform_ready (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : ¬ Ever s)
    (h : start (form b) p.given A I N s = some s') (n : Need R T) (hn : n ∈ p.needs) (hp : n.plat = true) : Met s' n :=
  first_install_ready p.given A I N s s' he h n (List.mem_filter.2 ⟨hn, hp⟩)

/-- Rule: "nothing of anybody else's is written". Where no module of the platform has a table of its own for `r`, a start makes
no decision for it and changes none, not a draft, in any state, whatever tables the program holds. -/
theorem others_write_none (p : Prog R T) (A I N : List Nat) (s s' : St R T) (h : start (form b) p.given A I N s = some s')
    (r : R) (hr : p.platTab r = none) : s'.dec r = s.dec r := by
  have hd := (start_spec h).2.2.2 r
  have hp : plan (form b) p.given s r = none := by simp [plan, form, tab, given_ownTab, hr]
  rw [hp] at hd
  simpa [draft, given_seedTab, hr] using hd

/-- Rule: "a program with no table writes no decision", not a draft, at a first install neither. -/
theorem bare_writes_none (p : Prog R T) (hp : ∀ m ∈ p.mods, ∀ r, m.seed r = none) (A I N : List Nat) (s s' : St R T)
    (h : start (form b) p.given A I N s = some s') : s'.dec = s.dec :=
  funext fun r => others_write_none p A I N s s' h r <| by
    by_contra hx
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨m, hm, -, hs⟩ := platTab_iff.1 ht
    rw [hp m (declarer_spec hm).1 r] at hs; cases hs

/-- Rule: "taking the tables out of a program moves nothing". Of an installed application, for every resource that is known or
has a decision: a start of any program `q`, as this release takes it, leaves in force what was, and that is what a start of the
program `p` as it was built, with its tables, would leave. -/
theorem seed_away (p q : Prog R T) (A I N : List Nat) (s s2 : St R T) (he : Ever s)
    (h2 : start (form b) q.given A I N s = some s2) (r : R)
    (hr : (∃ K, s.known = some K ∧ r ∈ K) ∨ s.dec r ≠ none) : s2.inForce r = s.inForce r ∧
      ∀ A' I' N' s1, start (form b) p A' I' N' s = some s1 → s1.inForce r = s2.inForce r :=
  have h := (nothing_moves q.given A I N s s2 he h2 r hr).1
  ⟨h, fun A' I' N' s1 h1 => (nothing_moves p A' I' N' s s1 he h1 r hr).1.trans h.symm⟩

/-- Core's own tables, at a hand-over: the program has no word in them. What new owners get is core's, also where a program of
before had put a table in their place, which is lost there. -/
theorem handover_core_alone (p : Prog R T) (A I N : List Nat) (s s' : St R T)
    (h : start (form b) p.given A I N s = some s') :
    s'.ds = s.ds ∨ s'.ds.hist = s.ds.hist ++ [A] ∧ s'.ds.fs.head = some (Kinds.ownedBy 1 I) :=
  (handover_moves_core_only p.given A I N s s' h).2

/-! ### A Need -/

/-- Rule: "it starts". A start is accepted when core accepts its owners (`d`) and each Need of a platform's handler has a known
resource in an installed application, or a table in force there, or one of this start that meets it. Nothing is asked of the
Needs of anybody else, nor of what tables the program lacks. -/
theorem starts (p : Prog R T) (A I N : List Nat) (s : St R T) (d : DS) (hd : declare p.given A I N s.ds = some d)
    (hn : ∀ n ∈ p.needs, n.plat = true → (Ever s ∧ n.res ∈ s.known.getD ∅) ∨ s.inForce n.res ≠ none ∨
      (plan (form b) p.given s n.res).any n.adm = true) : ∃ s', start (form b) p.given A I N s = some s' := by
  have hf : fault (form b) p.given s = false := List.any_eq_false.2 fun n h => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    rcases hn n h1 h2 with ⟨he, h⟩ | h | h
    · simp [h, he]
    · simp [Option.isNone_iff_eq_none, h]
    · simp [h]
  simp [start, startOn, hf, hd]

/-- Rule: "the Need of another's handler refuses no start". With any such Needs added to a program each start does what it did,
refusals included. -/
theorem others_need_never_refuses (p : Prog R T) (l : List (Need R T)) (hl : ∀ n ∈ l, n.plat = false) (A I N : List Nat)
    (s : St R T) : start (form b) { p with needs := p.needs ++ l }.given A I N s = start (form b) p.given A I N s := by
  have : ({ p with needs := p.needs ++ l } : Prog R T).given = p.given := by
    have h : l.filter (·.plat) = [] := List.filter_eq_nil_iff.2 fun n hn => by simp [hl n hn]
    simp only [Prog.given, List.filter_append, h, List.append_nil]
    rfl
  rw [this]

/-- And until an owner gives the row its handler is refused. `Met` is also what the rules answer to the handler's write. A
Need that a start with owners left unmet, on a resource that it served, stays so over any run of starts, of any programs, and
of changes of other tables; a table that lets the handler in, put in force by an owner, meets it, and it stays met. -/
theorem others_need_waits (p : Prog R T) (A I N : List Nat) (s s1 : St R T) (h : start (form b) p.given A I N s = some s1)
    (ho : Owned s1) (n : Need R T) (hr : n.res ∈ p.served) (h0 : ¬ Met s1 n) (es : List (Ev R T)) (s2 : St R T)
    (h2 : run (form b) s1 es = some s2) (hn : ∀ d, .api n.res d ∉ es) :
    ¬ Met s2 n ∧ ∀ t, n.adm t = true → ∃ s3, step (form b) s2 (.api n.res ⟨true, some t⟩) = some s3 ∧ Met s3 n ∧
      ∀ es' s4, run (form b) s3 es' = some s4 → (∀ d, .api n.res d ∉ es') → Met s4 n := by
  have hk : ∃ K, s1.known = some K ∧ n.res ∈ K :=
    ⟨_, (start_spec h).2.2.1, Finset.mem_union_right _ (by rwa [given_served])⟩
  have hlast : ∀ (es : List (Ev R T)) (s s' : St R T), Owned s → (∃ K, s.known = some K ∧ n.res ∈ K) →
      run (form b) s es = some s' → Owned s' ∧ ∃ K, s'.known = some K ∧ n.res ∈ K := by
    intro es
    induction es with
    | nil => intro s s' ho hk h; cases h; exact ⟨ho, hk⟩
    | cons e es ih =>
      intro s s' ho hk h
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨s0, h1, h2⟩ := h
      obtain ⟨ho1, hk1, -⟩ := step_known h1 ho hk
      exact ih s0 s' ho1 hk1 h2
  obtain ⟨ho2, hk2⟩ := hlast es s1 s2 ho hk h2
  refine ⟨by unfold Met; rw [once es s1 s2 ho n.res hk h2 hn]; exact h0, fun t ht => ⟨_, rfl, ?_, fun es' s4 h4 hn' => ?_⟩⟩
  · simp [Met, St.inForce, ht]
  · unfold Met
    rw [once es' _ s4 (by exact ho2) n.res (by exact hk2) h4 hn']
    simp [St.inForce, ht]

/-- The Need of a platform's handler refuses as before: on a resource that the start would make known, any at a first install,
with nothing in force there and no table of a platform's module that meets it, nothing is written. -/
theorem platform_need_refuses (p : Prog R T) (A I N : List Nat) (s : St R T) (n : Need R T) (hn : n ∈ p.needs)
    (hp : n.plat = true) (hk : Ever s → n.res ∉ s.known.getD ∅) (h0 : s.inForce n.res = none)
    (hbad : (p.platTab n.res).any n.adm = false) : start (form b) p.given A I N s = none := by
  have : fault (form b) p.given s = true := List.any_eq_true.2 ⟨n, List.mem_filter.2 ⟨hn, hp⟩, by
    have : (plan (form b) p.given s n.res).any n.adm = false := by
      by_cases he : Ever s
      · by_cases hw : New b p.given s n.res
        · rw [plan_new he hw, given_ownTab, hbad]
        · simp [plan_not_new he hw]
      · rw [plan_install he, given_ownTab, hbad]
    by_cases he : Ever s <;> simp [he, hk, h0, this]⟩
  simp [start, startOn, this]

/-- Control (every Need refuses, as up to v0.10, and a program brings no table): one Need of a handler of the application or of
its plugin refuses every first install, in whatever state, with whatever owners. The application never runs, so nobody can
give the row. -/
theorem need_locks (p : Prog R T) (n : Need R T) (hn : n ∈ p.needs) (hbad : (p.platTab n.res).any n.adm = false)
    (A I N : List Nat) (s : St R T) (he : ¬ Ever s) : start (form b) { p.given with needs := p.needs } A I N s = none := by
  have : fault (form b) { p.given with needs := p.needs } s = true := List.any_eq_true.2 ⟨n, hn, by
    have h : ({ p.given with needs := p.needs } : Prog R T).ownTab n.res = p.platTab n.res := given_ownTab p n.res
    simp [he, St.inForce, not_ever_dec he, plan_install he, h, hbad]⟩
  simp [start, startOn, this]

/-! ### The way back -/

/-- Rule: "the program of before opens nothing that this release served". The start of `p` as it was built, tables and all, on
a database that a start of this release left installed leaves in force what was, for each resource which that one served. `r` is
no resource of core: `way_back_core` has those. -/
theorem way_back (p q : Prog R T) (A I N A' I' N' : List Nat) (s s1 s2 : St R T)
    (h1 : start (form b) q.given A I N s = some s1) (he1 : Ever s1) (h2 : start (form b) p A' I' N' s1 = some s2) (r : R)
    (hr : r ∈ q.served) : s2.inForce r = s1.inForce r :=
  (nothing_moves p A' I' N' s1 s2 he1 h2 r
    (Or.inl ⟨_, (start_spec h1).2.2.1, Finset.mem_union_right _ (by rwa [given_served])⟩)).1

/-- What a first install of this release leaves to the way back, for resources that are not core's. Of a database in which no
decision was made and no owner declared (`hh`), it leaves one that is not installed exactly when it declared no owner and had no
table of a platform's module; then the start of before is a first install, and all its tables go in force. It is of the state
right after: `way_back_emptied` comes there by another way. -/
theorem way_back_after_install (p q : Prog R T) (A I N : List Nat) (s s1 : St R T) (he : ¬ Ever s) (hh : s.ds.hist = [])
    (h1 : start (form b) q.given A I N s = some s1) :
    (¬ Ever s1 ↔ A = [] ∧ ∀ r, q.platTab r = none) ∧
    (¬ Ever s1 → ∀ A' I' N' s2, start (form b) p A' I' N' s1 = some s2 → ∀ r, s2.inForce r = p.ownTab r) := by
  refine ⟨?_, fun hn A' I' N' s2 h2 r => (first_install p A' I' N' s1 s2 hn h2 r).1⟩
  have hds := (start_spec h1).2.1
  constructor
  · intro hn
    refine ⟨?_, fun r => ?_⟩
    · by_contra hA
      simp only [declare, hA, ite_false] at hds
      rcases Kinds.declare_once _ _ _ _ _ _ _ _ hds with ⟨hm, -⟩ | ⟨-, -, hf⟩
      · simp [hh] at hm
      · exact hn (Or.inl (by simp [hf]))
    · have := (platform_install q A I N s s1 he h1 r).1
      rw [← this]; simp [St.inForce, not_ever_dec hn r]
  · rintro ⟨rfl, hq⟩ hx
    have hs : s1.ds = s.ds := by simpa [declare] using hds.symm
    rcases hx with hx | ⟨r, hr⟩
    · rw [hs] at hx; exact he (Or.inl hx)
    · rw [others_write_none q [] I N s s1 h1 r (hq r), not_ever_dec he r] at hr; cases hr

/-! ## Witnesses and controls

Resources: 0 the application's own; 1 and 2 of the module `identity` (1 is its users, 2 its clients); 3 of another
module. A table is a number: 0 admits nobody. The controls start from an empty database and are runs of whole events. -/

abbrev E := Ev (Fin 4) Nat

/-- After the run `es` from the empty database under `g`: what is in force at `r`; `none` when an event was refused. -/
def after (g : Cfg) (es : List E) (r : Fin 4) : Option (Option Nat) :=
  (run g (empty Kinds.twoP) es).map fun s => s.inForce r

def fn (l : List (Fin 4 × Nat)) (r : Fin 4) : Option Nat := (l.find? fun x => x.1 = r).map (·.2)

/-- The module, with the tables `l`. -/
def identity (l : List (Fin 4 × Nat)) : Mod (Fin 4) Nat := { decl := [1, 2], seed := fn l, plat := true, key := some 1 }
/-- A module that declares `d`, with the tables `l`. -/
def part (l : List (Fin 4 × Nat)) (d : List (Fin 4)) : Mod (Fin 4) Nat := { decl := d, seed := fn l, plat := true }
def other (l : List (Fin 4 × Nat)) : Mod (Fin 4) Nat := { decl := [3], seed := fn l, plat := true, key := some 2 }

/-- The application with its own table 10, the tables `app` for others' resources, and the modules `ms`. -/
def prog (app : List (Fin 4 × Nat)) (ms : List (Mod (Fin 4) Nat)) : Prog (Fin 4) Nat :=
  { own := [0], app := fn ((0, 10) :: app), mods := ms }

/-- A start of this release. -/
def new (p : Prog (Fin 4) Nat) : E := .start p.given [1] [1] []
/-- A start up to v0.10: the program as it was built. -/
def v10 (p : Prog (Fin 4) Nat) : E := .start p [1] [1] []
def was (p : Prog (Fin 4) Nat) : E := .old p [1] [1] []

/-- The module's handler writes its users: a table that is not 0 admits it. -/
def users : Need (Fin 4) Nat := { res := 1, adm := fun t => decide (t ≠ 0), plat := true }

/-- The whole life. Installed with no module; the module is added: both its tables are in force and its Need is met, and
the application's own resource is closed, whatever table the program has for it; the module's table changed later is a
draft; what the owner took out stays out, and what the owner put in force stays in, with the module taken away and listed
again. -/
theorem module_added :
    let p := { prog [] [identity [(1, 11), (2, 12)]] with needs := [users], app := fn [(0, 99)] }
    let q := prog [] [identity [(1, 21), (2, 22)]]
    let e := [new (prog [] []), new p]
    after design [new (prog [] [])] 1 = some none ∧
    after design e 1 = some (some 11) ∧ after design e 2 = some (some 12) ∧ after design e 0 = some none ∧
    (∃ s, run design (empty Kinds.twoP) e = some s ∧ ∀ n ∈ p.needs, Met s n) ∧
    after design (e ++ [new q]) 1 = some (some 11) ∧
    after design (e ++ [.api 1 ⟨true, none⟩, .api 2 ⟨true, some 7⟩, new (prog [] []), new q]) 1 = some none ∧
    after design (e ++ [.api 1 ⟨true, none⟩, .api 2 ⟨true, some 7⟩, new (prog [] []), new q]) 2 = some (some 7) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  refine ⟨_, rfl, ?_⟩
  intro n hn
  simp only [List.mem_singleton] at hn
  subst hn
  unfold Met
  decide

/-- The trap: an application of the older release lists the module, has a table of its own for the users and, on purpose,
none for the clients. The first start of this release, whose module seeds both, opens nothing, nor does a later one, and
the same after a hand-over. -/
theorem trap_stays_closed :
    let e := [was (prog [(1, 11)] [identity []]), new (prog [(1, 11)] [identity [(1, 21), (2, 22)]])]
    after design e 2 = some none ∧ after design e 1 = some (some 11) ∧
    after design (e ++ [.start (prog [] [identity [(1, 21), (2, 23)]]).given [2] [2] []]) 2 = some none := by decide

/-- Control (`useKnown` dropped: only decisions are asked): a module was listed with no table for its clients, closed on
purpose, by this release; a later version of it seeds one, and it opens. -/
theorem forgotten_known_opens :
    let e := [new (prog [] [identity []]), new (prog [] [identity [(2, 22)]])]
    after design e 2 = some none ∧ after { design with useKnown := false } e 2 = some (some 22) := by decide

/-- Control (`older` off: an absent `known` read as an empty one): the module closed whole in the older release opens at
the upgrade. -/
theorem older_unasked_opens :
    let e := [was (prog [] [identity []]), new (prog [] [identity [(2, 22)]])]
    after design e 2 = some none ∧ after { design with older := .off } e 2 = some (some 22) := by decide

/-- Control (`older` told by the declared owners): an application of the older release that never declared an owner has its
first tables in force and the module closed; the upgrade opens it. An older installation is one with a decision. -/
theorem older_by_owners_opens :
    let e : List E := [.old (prog [] [identity []]) [] [] [], .start (prog [] [identity [(2, 22)]]).given [] [] []]
    after design e 0 = some (some 10) ∧ after design e 2 = some none ∧
      after { design with older := .owners } e 2 = some (some 22) := by decide

/-- Control (`clause` asked of the resource alone): after a start of this release the application is rolled back, the
module is listed there with a table for its users and, on purpose, none for its clients; the next start of this release
opens the clients. The users' decision tells that the module has been served. -/
theorem resource_clause_opens :
    let e := [new (prog [] []), was (prog [(1, 11)] [identity []]), .api 1 ⟨true, some 11⟩,
      new (prog [(1, 11)] [identity [(2, 22)]])]
    after design e 2 = some none ∧ after { design with clause := .resource } e 2 = some (some 22) := by decide

/-- Control (`clause` dropped, `known` alone asked): in the same story the table the owner put in force under the older
release is replaced, and one the owner deleted comes back. -/
theorem no_decision_clause_replaces :
    let e (d : Row Nat) := [new (prog [] []), was (prog [(1, 11)] [identity []]), .api 1 d,
      new (prog [] [identity [(1, 21)]])]
    after design (e ⟨true, some 11⟩) 1 = some (some 11) ∧ after design (e ⟨false, some 11⟩) 1 = some none ∧
    after { design with clause := .off } (e ⟨true, some 11⟩) 1 = some (some 21) ∧
    after { design with clause := .off } (e ⟨false, some 11⟩) 1 = some (some 21) := by decide

/-- An application with a resource of its own, for which it gives no table; the module, which forgot the table of its users;
and another module, with a table for its own resource and one for each of those. -/
def guest : Prog (Fin 4) Nat := { own := [0], mods := [other [(0, 30), (1, 21), (3, 31)], identity [(2, 12)]] }

/-- Control (`keep` = what the start serves): the module is listed, its clients closed on purpose, taken away, and listed
again in a version that seeds them: a `known` that shrank opens them. -/
theorem known_shrinks_opens :
    let e := [new (prog [] [identity []]), new (prog [] []), new (prog [] [identity [(2, 22)]])]
    after design e 2 = some none ∧ after { design with keep := .served } e 2 = some (some 22) := by decide

/-- Control (`keep` = what the start opened): a resource served with no table is forgotten, and opens later. -/
theorem known_only_opened_opens :
    let e := [new (prog [] []), new (prog [] [identity []]), new (prog [] [identity [(2, 22)]])]
    after design e 2 = some none ∧ after { design with keep := .opened } e 2 = some (some 22) := by decide

/-- Control (`keep` on the owners' row): the module is taken away in the start that hands the application over, and listed
again: the new row has forgotten it. -/
theorem known_of_the_owner_set_opens :
    let e : List E := [new (prog [] [identity []]), .start (prog [] []).given [2] [2] [],
      .start (prog [] [identity [(2, 22)]]).given [2] [2] []]
    after design e 2 = some none ∧ after { design with keep := .ownerRow } e 2 = some (some 22) := by decide

/-- Control (`useKnown` dropped) of `once`: the owner deletes the table of the clients and its row is purged; the next
start puts it back. -/
theorem purged_rule_returns :
    let p := prog [] [identity [(2, 12)]]
    let e := [new (prog [] []), new p, .api 2 ⟨false, some 12⟩, .purge 2, new p]
    after design e 2 = some none ∧ after { design with useKnown := false } e 2 = some (some 12) := by decide

/-- The module complete, and with the table of its users forgotten; `users` is the Need of its handler. -/
def good : Prog (Fin 4) Nat := { prog [] [identity [(1, 11), (2, 12)]] with needs := [users] }
def bad : Prog (Fin 4) Nat := { prog [] [identity []] with needs := [users] }

/-- Control (`ask` dropped: the Needs are asked after the commit alone). The module forgot the table its handler needs.
Without the question the start commits `known`, and the repaired version's table is a draft over every later start: the
module can never start, and nothing that runs serves the resource for an owner to open it. With it the repaired version
opens. -/
theorem unasked_need_locks :
    after design [new (prog [] []), new bad] 1 = none ∧ after design [new (prog [] []), new good] 1 = some (some 11) ∧
    after { design with ask := .none } [new (prog [] []), new bad, new good, new good] 1 = some none := by decide

/-- Control (`ask` of the new resources alone), a first install with an owner by the program that forgot the table: it
commits, and the repaired one never opens, with the module taken away in between or not. By the design it is refused, no
owner is declared, and the repaired one is the first install. -/
theorem first_install_locks :
    after design [new bad] 1 = none ∧ after design [new good] 1 = some (some 11) ∧
    after { design with ask := .new } [new bad, new good, new good] 1 = some none ∧
    after { design with ask := .new } [new bad, new (prog [] []), new good, new good] 1 = some none := by decide

/-- Control (the same), the upgrade and the new module in one deploy: nothing is new in an older installation, so the start
commits a draft and all it serves; upgraded alone after that, the module never opens. By the design it is refused, and
opens once the application was upgraded alone. -/
theorem upgrade_with_module_locks :
    after design [was (prog [] []), new good] 1 = none ∧
    after design [was (prog [] []), new (prog [] []), new good] 1 = some (some 11) ∧
    after { design with ask := .new } [was (prog [] []), new good, new (prog [] []), new good, new good] 1 = some none := by
  decide

/-- Control (the same), the module tried under the older release, which left its drafts: the start with the module commits
all it serves, and with the drafts removed it is a draft again. By the design it is refused; with the drafts' rows
removed it opens, and with the decisions only deleted it is refused still. -/
theorem leftovers_lock :
    let e := [was (prog [] []), was good, new (prog [] [])]
    let gone : List E := [.api 1 ⟨false, none⟩, .purge 1, .api 2 ⟨false, none⟩, .purge 2]
    after design (e ++ [new good]) 1 = none ∧ after design (e ++ gone ++ [new good]) 1 = some (some 11) ∧
    after design (e ++ [.api 1 ⟨false, none⟩, .api 2 ⟨false, none⟩, new good]) 1 = none ∧
    after { design with ask := .new } (e ++ [new good] ++ gone ++ [new good]) 1 = some none := by decide

/-- Control (the start below SERIALIZABLE): two instances of one program read before either writes. The first opens the
module's table, the owner takes it out, and the second writes what it had decided: the table is in force again. As one
transaction after the other it stays out. -/
theorem stale_read_reopens :
    let p := prog [] [identity [(1, 11)]]
    ∃ s0 s1 s2 : St (Fin 4) Nat, run design (empty Kinds.twoP) [new (prog [] [])] = some s0 ∧
      run design s0 [new p, .api 1 ⟨true, none⟩] = some s1 ∧ s1.inForce 1 = none ∧
      startOn design p.given [1] [1] [] s0 s1 = some s2 ∧ s2.inForce 1 = some 11 ∧
      ∃ s3, start design p.given [1] [1] [] s1 = some s3 ∧ s3.inForce 1 = none :=
  ⟨_, _, _, rfl, rfl, by decide, rfl, by decide, _, rfl, by decide⟩

/-- `gains`: a module that is listed already gains a resource in a later version, whose table is in force at once. With
`gains` false it is a draft, and one that a handler needs refuses every start: a module could never bring one. And one
known name closes the whole module: an application that served the users itself (`mine`) lists the module; its own table
stays and the clients open, while with `gains` false a Need on them refuses every start. Its table for the users was put in
force up to v0.10. -/
theorem gained_resource_opens :
    let e := [new (prog [] [part [(1, 11)] [1]])]
    let p := prog [] [identity [(1, 11), (2, 12)]]
    let q := { p with needs := [{ res := 2, adm := fun t => decide (t ≠ 0), plat := true }] }
    after design (e ++ [new p]) 2 = some (some 12) ∧ after design (e ++ [new q]) 2 = some (some 12) ∧
    after (form false) (e ++ [new p]) 2 = some none ∧ after (form false) (e ++ [new q]) 2 = none ∧
    after (form false) [new (prog [] []), new p] 2 = some (some 12) ∧
    let mine : Prog (Fin 4) Nat := { own := [0, 1], app := fn [(0, 10), (1, 5)] }
    after design [v10 mine, new { q with app := mine.app }] 1 = some (some 5) ∧
    after design [v10 mine, new { q with app := mine.app }] 2 = some (some 12) ∧
    after (form false) [v10 mine, new { q with app := mine.app }] 2 = none := by decide

/-- The limit `old_leaves_no_trace` leaves: rolled back, the application lists the module with no table at all; that start
leaves the database as it was, and the next start of this release opens the module as one nobody has served. -/
theorem unseen_module_opens :
    let old : Prog (Fin 4) Nat := { own := [0], mods := [identity []] }
    after design [new (prog [] []), was old, new (prog [] [identity [(2, 22)]])] 2 = some (some 22) ∧
      ∀ s, run design (empty Kinds.twoP) [new (prog [] [])] = some s →
        ∀ s', oldStart old [] [] [] s = some s' → s' = s := by
  refine ⟨by decide, fun s hs s' hs' => ?_⟩
  cases hs
  rw [old_leaves_no_trace] at hs'
  · exact (Option.some.inj hs').symm
  · exact Or.inl rfl
  · decide

/-- The same limit in the other stories where only the older release served a resource. (1) Before this one: a module closed
whole there is taken away by the deploy that upgrades, and listed later. (2) The same, its clients split into a module of
their own since: the users' decision is no longer beside them. (3) Rolled back, a module that is listed gains a resource,
closed on purpose: its sibling is in `known` and tells nothing. (4) Rolled back, a module is added, and its table is
deleted by the owners and purged. Each opens at the next start that seeds it. -/
theorem older_alone_served_opens :
    after design [was (prog [] [other []]), new (prog [] []), new (prog [] [other [(3, 31)]])] 3 = some (some 31) ∧
    after design [was (prog [(1, 11)] [identity []]), new (prog [] []),
      new (prog [] [part [(1, 11)] [1], part [(2, 22)] [2]])] 2 = some (some 22) ∧
    after design [new (prog [] [part [(1, 11)] [1]]), was (prog [] [identity [(1, 11)]]),
      new (prog [] [identity [(1, 11), (2, 22)]])] 2 = some (some 22) ∧
    after design [new (prog [] []), was (prog [(1, 11)] [identity []]), .api 1 ⟨true, some 11⟩, .api 1 ⟨false, some 11⟩,
      .purge 1, new (prog [] [identity [(1, 21), (2, 22)]])] 1 = some (some 21) := by decide

/-- A limit: `known` holds names. The module's resource 2 was closed on purpose; the next version calls it 3 and seeds it,
and 3 is open at once, over the records the migration carried along. -/
theorem renamed_resource_opens :
    let e := [new (prog [] [part [(1, 11)] [1, 2]]), new (prog [] [part [(1, 11), (2, 12)] [1, 2]])]
    after design e 2 = some none ∧
    after design (e ++ [new (prog [] [part [(1, 11), (3, 12)] [1, 3]])]) 3 = some (some 12) := by decide

/-- Control (a migration that renames the row of `known` alone): the users are open and needed, and the next version calls
them 3. The name is known and has nothing in force, so its table is a draft and the Need is unmet at every start. With
the decision renamed too the table that was in force is in force. -/
theorem rename_of_known_alone_locks :
    let p : Prog (Fin 4) Nat := { prog [] [part [(3, 11), (2, 12)] [3, 2]] with
      needs := [{ res := 3, adm := fun t => decide (t ≠ 0), plat := true }] }
    let go (d : Bool) (es : List E) := (run design (empty Kinds.twoP) [new (prog [] []), new good]).bind fun s =>
      (run design (s.rename d 1 3) es).map (·.inForce 3)
    go false [new p] = some none ∧ go false [new p, new p, new p] = some none ∧ go true [new p] = some (some 11) := by
  decide

/-- With no owner and no decision at all the next start is a first install again, as before, and opens what `known` holds:
nobody could put a draft in force there. Its Needs are asked as at any first install: a program that lacks a table one
of them asks for is refused although `known` holds the resource, and the repaired one opens. -/
theorem no_owner_no_decision_installs :
    let p (l : List (Fin 4 × Nat)) : Prog (Fin 4) Nat := { own := [0], mods := [identity l] }
    after design [.start (p []).given [] [] []] 2 = some none ∧
    after design [.start (p []).given [] [] [], .start (p [(2, 22)]).given [] [] []] 2 = some (some 22) ∧
    after design [.start (p []).given [] [] [], new bad] 1 = none ∧
    after design [.start (p []).given [] [] [], new good] 1 = some (some 11) := by decide

/-- The limit of `ready_after`: a new module whose handler needs a row in the table of a resource that was there gets its
own tables in force, and that Need waits for an owner. The same for a new Need on an older installation
where a table is in force, and on a resource that is known and was closed on purpose: these starts are not refused before
the commit, so a module's draft is there. -/
theorem need_of_another_waits :
    (∃ s, run design (empty Kinds.twoP) [was (prog [] []), new { prog [] [] with
        needs := [{ res := 0, adm := fun t => decide (t = 99), plat := true }], app := fn [(0, 99)] }] = some s ∧ s.inForce 0 = some 10) ∧
    (∃ s, run design (empty Kinds.twoP) [new (prog [] [identity []]), new good] = some s ∧
      s.dec 1 = some ⟨true, none⟩) ∧
    let p := { prog [(0, 99)] [identity [(1, 11)]] with
      needs := [users, { res := 0, adm := fun t => decide (t = 99), plat := true }], app := fn [(0, 99)] }
    ∃ s, run design (empty Kinds.twoP) [new (prog [] []), new p] = some s ∧ Met s users ∧
      ¬ ∀ n ∈ p.needs, Met s n := by
  refine ⟨⟨_, rfl, by decide⟩, ⟨_, rfl, by decide⟩, _, rfl, by unfold Met; decide, fun h => ?_⟩
  have := h { res := 0, adm := fun t => decide (t = 99), plat := true } (by simp)
  revert this
  unfold Met
  decide

/-- The first install of `guest`: the tables of the two modules for their own resources are in force. The application's
resource and the users, for which the other module has a table, are closed, with no decision and so no draft. Handed over as it
was built, as up to v0.10, the program has drafts there. -/
theorem given_at_install :
    after design [new guest] 2 = some (some 12) ∧ after design [new guest] 3 = some (some 31) ∧
    ((run design (empty Kinds.twoP) [new guest]).map fun s => (s.dec 0, s.dec 1)) = some (none, none) ∧
    ((run design (empty Kinds.twoP) [v10 guest]).map fun s => (s.dec 0, s.dec 1)) =
      some (some ⟨true, none⟩, some ⟨true, none⟩) := by decide

/-- Control (the program handed over as it was built): the application's own table is in force at the first install, and at the
first start that serves a new resource of a module, in place of the module's. -/
theorem application_table_opens :
    after design [new (prog [] [])] 0 = some none ∧ after design [v10 (prog [] [])] 0 = some (some 10) ∧
    let p := prog [(1, 5)] [identity [(1, 11)]]
    after design [new (prog [] []), new p] 1 = some (some 11) ∧ after design [new (prog [] []), v10 p] 1 = some (some 5) := by
  decide

/-- A plugin of somebody else, which declares resource 3, has a table for it, and a handler that needs one there. -/
def plugin (plat : Bool) : Prog (Fin 4) Nat :=
  { prog [] [{ other [(3, 31)] with plat := plat }] with needs := [{ res := 3, adm := fun t => decide (t ≠ 0), plat := false }] }

/-- Control (a module taken for the platform's by its own word): the plugin's table is in force with nobody's yes, at the first
install and in an application that runs. -/
theorem trusted_module_opens :
    after design [new (plugin false)] 3 = some none ∧ after design [new (plugin true)] 3 = some (some 31) ∧
    after design [new (prog [] []), new (plugin false)] 3 = some none ∧
    after design [new (prog [] []), new (plugin true)] 3 = some (some 31) := by decide

/-- The life of the plugin: it starts closed and its handler is refused, at each later start too. An owner puts a table in force
and the handler writes. Control: with its Need asked before the commit, as up to v0.10, no start is accepted, the application
that ran without the plugin included. -/
theorem plugin_starts_closed :
    let met (es : List E) := (run design (empty Kinds.twoP) es).map fun s =>
      (plugin false).needs.map fun n => (s.inForce 3).any n.adm
    let all : E := .start { (plugin false).given with needs := (plugin false).needs } [1] [1] []
    met [new (plugin false)] = some [false] ∧ met [new (plugin false), new (plugin false)] = some [false] ∧
    met [new (plugin false), .api 3 ⟨true, some 7⟩, new (plugin false)] = some [true] ∧
    after design [all] 3 = none ∧ after design [new (prog [] []), all] 3 = none := by decide

/-- Where the way back opens after a first install (`way_back_after_install`): a new application, no owner declared and no table of a
platform's module, started by this release and then by the program of before, which puts its own tables in force. With an owner
declared at the first start, or with one table of a platform's module, it does not. -/
theorem way_back_installs :
    let q (l : List (Fin 4 × Nat)) := prog [] [identity l]
    let p := prog [(1, 5)] [identity [(1, 11)]]
    let nobody (p : Prog (Fin 4) Nat) : E := .start p [] [] []
    after design [nobody (q []).given] 0 = some none ∧ after design [nobody (q []).given, nobody p] 0 = some (some 10) ∧
    after design [nobody (q []).given, v10 p] 1 = some (some 5) ∧
    after design [new (q []), v10 p] 0 = some none ∧ after design [new (q []), v10 p] 1 = some none ∧
    after design [nobody (q [(2, 12)]).given, nobody p] 0 = some none ∧
    after design [nobody (q [(2, 12)]).given, v10 p] 1 = some none := by decide

/-- A limit of `way_back`, a resource of core. With an owner declared and a table of a platform's module in force, the program of
before moves nothing while the owners stay the same. With a set of owners that is new it puts its own table of core's resource
(no yes asked for a rule that widens) in the place of core's (one yes). -/
theorem way_back_core :
    let q := prog [] [identity [(1, 11)]]
    let p := { q with seedFor := Kinds.ownedBy 0 }
    let yes (es : List E) := (run design (empty Kinds.twoP) es).bind fun s =>
      s.ds.fs.head.map fun d => (d.mr.need .widens, d.mr.who)
    yes [new q] = some (1, some [1]) ∧ yes [new q, v10 p] = some (1, some [1]) ∧
    yes [new q, .start p [2] [2] []] = some (0, some [2]) := by decide

/-- A limit of `way_back`, an application with no owner whose decisions were all deleted and purged: to the program of before it is
one that nobody installed, though a platform's module had a table there. -/
theorem way_back_emptied :
    let q := prog [] [identity [(2, 12)]]
    let p := prog [(1, 5)] [identity [(1, 11)]]
    let nobody (p : Prog (Fin 4) Nat) : E := .start p [] [] []
    let e : List E := [nobody q.given, .api 2 ⟨false, some 12⟩, .purge 2, nobody p]
    after design e 0 = some (some 10) ∧ after design e 1 = some (some 5) := by decide

/-- The word of a program on a new owner's account counts for nothing: core's judge has it. Up to v0.10 the program's tables could
refuse the hand-over. -/
theorem program_judges_no_owner :
    let q := prog [] [identity [(1, 11)]]
    let p := { q with jd := { Kinds.jall with adm := fun _ _ => false } }
    after design [new q, .start p [2] [2] [2]] 1 = none ∧ after design [new q, .start p.given [2] [2] [2]] 1 = some (some 11) := by
  decide

/-- A hand-over puts core's own table back (one yes for a rule that widens) where a program up to v0.10 had put its own (none);
a start with the owners of before does not. -/
theorem handover_replaces_the_applications :
    let p := { prog [] [] with seedFor := Kinds.ownedBy 0 }
    let yes (es : List E) := (run design (empty Kinds.twoP) es).bind fun s =>
      s.ds.fs.head.map fun d => (d.mr.need .widens, d.mr.who)
    yes [v10 p] = some (0, some [1]) ∧ yes [v10 p, new p] = some (0, some [1]) ∧
    yes [v10 p, .start p.given [2] [2] []] = some (1, some [2]) := by decide

/-! ## Up to v0.10

What holds only of a start that takes a program as it was built, with a table of the application or of another module in it
(`v10`). No program of this release gives one, so nothing here is asked of it. The laws stay while the code that they are of
does. -/

/-- Rule: "an upgrade to it moves nothing". Of an installed application, with an owner or none, a start of any program is
the same under the form before and under this one, refusals of a Need included. So `nothing_moves` holds over it: a
foreign table that the form before (that of the releases before the first install was closed to one) put in force stays in
force. It speaks of every resource but core's: `p.seedFor`, core's tables for new owners, is one on both sides, and `A`,
`I` are owners whom both releases resolve. Where a module gave a table for a resource of core, the release changes
`seedFor`, and the next hand-over (no other start) puts the application's or core's back; where only a foreign table
admitted a new owner's account, it is refused. -/
theorem upgrade_same (p : Prog R T) (A I N : List Nat) (s : St R T) (he : Ever s) :
    start (before b) p A I N s = start (form b) p A I N s := by
  have hp : ∀ r, plan (before b) p s r = plan (form b) p s r := fun r => by simp only [plan, he, ite_true]; rfl
  have hf : fault (before b) p s = fault (form b) p s := by simp only [fault, before, form] at hp ⊢; simp only [hp]
  simp only [start, startOn, hf, hp]
  rfl

/-- The same, within the same bounds, over any run of an application with owners: the two releases, one after the other
or in turns, do what one of them does. -/
theorem upgrade_run_same (es : List (Ev R T)) (s : St R T) (ho : Owned s) :
    run (before b) s es = run (form b) s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have he : step (before b) s e = step (form b) s e := by
      cases e with
      | start p A I N => exact upgrade_same p A I N s (Or.inl ho)
      | _ => rfl
    simp only [run, he]
    cases h : step (form b) s e with
    | none => rfl
    | some s1 => exact ih s1 (step_owned h ho)

/-- Rule: "the application can always repair a first install". Whatever tables the modules give, their own or foreign, and
whatever Needs refused the install: the same program with a table `f r` of the application's own for each resource that has
a Need, each one admitting all the Needs there, is accepted (when core accepts the owner set, `d`), and those tables are in
force. The state is still that of before the refused start, for a refused start leaves nothing. -/
theorem app_table_repairs (p : Prog R T) (A I N : List Nat) (s : St R T) (he : ¬ Ever s) (d : DS)
    (hds : declare p A I N s.ds = some d) (f : R → T) (hf : ∀ n ∈ p.needs, n.adm (f n.res) = true) :
    ∃ s', start (form b) { p with app := fun r => if p.needs.any (fun n => decide (n.res = r)) then some (f r) else p.app r }
        A I N s = some s' ∧ ∀ n ∈ p.needs, s'.inForce n.res = some (f n.res) ∧ Met s' n := by
  set q : Prog R T := { p with app := fun r => if p.needs.any (fun n => decide (n.res = r)) then some (f r) else p.app r }
    with hq
  have ht : ∀ n ∈ p.needs, plan (form b) q s n.res = some (f n.res) := fun n hn => by
    have : p.needs.any (fun n' => decide (n'.res = n.res)) = true := List.any_eq_true.2 ⟨n, hn, by simp⟩
    exact (plan_install he _).trans (ownTab_iff.2 (Or.inl (by simp only [hq, this, ite_true])))
  have hfa : fault (form b) q s = false := List.any_eq_false.2 fun n hn => by simp [ht n hn, hf n hn]
  have hs : ∃ s', start (form b) q A I N s = some s' := by
    have : declare q A I N s.ds = some d := hds
    simp [start, startOn, hfa, this]
  obtain ⟨s', hs⟩ := hs
  refine ⟨s', hs, fun n hn => ?_⟩
  have hd := (start_spec hs).2.2.2 n.res
  rw [ht n hn] at hd
  have hi : s'.inForce n.res = some (f n.res) := by simp [St.inForce, hd]
  exact ⟨hi, by simp [Met, hi, hf n hn]⟩

/-- The application's table for a new resource of a module takes the place of the module's and is judged by the same rule:
it is in force, a closed one too. As a draft it would leave the resource with no table and the module's Need unmet. -/
theorem app_table_meant :
    let e := [v10 (prog [] []), v10 (prog [(1, 5), (2, 0)] [identity [(1, 11), (2, 12)]])]
    after design e 1 = some (some 5) ∧ after design e 2 = some (some 0) := by decide

/-- Control (`app` dropped): the module's own table goes in force although the application wrote a closed one. -/
theorem module_over_app_opens :
    let e := [v10 (prog [] []), v10 (prog [(2, 0)] [identity [(1, 11), (2, 12)]])]
    after design e 2 = some (some 0) ∧ after { design with app := false } e 2 = some (some 12) := by decide

/-- Control (`own` dropped): a module's table for a new resource of another module goes in force, and so does the
application's for a new type of its own; by the design both are drafts. -/
theorem foreign_table_opens :
    let p := { prog [] [identity [], other [(1, 31)]] with app := fn [(0, 10)] }
    let e := [.start { prog [] [other []] with own := [], app := fn [] } [1] [1] [], v10 p]
    after design e 1 = some none ∧ after design e 0 = some none ∧
    after { design with own := false } e 1 = some (some 31) ∧
    after { design with own := false } e 0 = some (some 10) := by decide

/-- Control (`foreign`: the form before) of the first install: the other module's tables for the application's resource and
for the module's go in force with nobody's yes; by the design both are drafts, and the tables of the declaring modules are
in force in both, as is one the application gives. What the form before put in force stays so under the design. -/
theorem foreign_at_install :
    after design [v10 guest] 0 = some none ∧ after design [v10 guest] 1 = some none ∧
    after design [v10 guest] 2 = some (some 12) ∧ after design [v10 guest] 3 = some (some 31) ∧
    (∃ s, run design (empty Kinds.twoP) [v10 guest] = some s ∧
      s.dec 0 = some ⟨true, none⟩ ∧ s.dec 1 = some ⟨true, none⟩) ∧
    after design [v10 { guest with app := fn [(0, 10), (1, 5)] }] 0 = some (some 10) ∧
    after design [v10 { guest with app := fn [(0, 10), (1, 5)] }] 1 = some (some 5) ∧
    after (before true) [v10 guest] 0 = some (some 30) ∧ after (before true) [v10 guest] 1 = some (some 21) ∧
    after (before true) [v10 guest] 2 = some (some 12) ∧ after (before true) [v10 guest] 3 = some (some 31) ∧
    after (before true) [v10 { guest with app := fn [(0, 10), (1, 5)] }] 0 = some (some 10) ∧
    after (before true) [v10 { guest with app := fn [(0, 10), (1, 5)] }] 1 = some (some 5) ∧
    ((run (before true) (empty Kinds.twoP) [v10 guest]).bind fun s =>
      (run design s [v10 guest, .start guest [2] [2] []]).map (·.inForce 0)) = some (some 30) :=
  ⟨by decide, by decide, by decide, by decide, ⟨_, rfl, by decide, by decide⟩, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A handler needs the users, and only the other module gives a table for them. By the design the first install is refused;
with a table of the application's own it is accepted, and so it is with one of the declaring module's. Under the form
before the foreign table meets the Need. With no Need asked before the commit the install goes through with a draft, and
the application's table comes too late: it is a draft at every later start. -/
theorem foreign_need_refused :
    let q := { guest with needs := [users] }
    after design [v10 q] 1 = none ∧
    after design [v10 { q with app := fn [(1, 5)] }] 1 = some (some 5) ∧
    after design [v10 { q with mods := [other [(0, 30), (3, 31)], identity [(1, 11), (2, 12)]] }] 1 = some (some 11) ∧
    after (before true) [v10 q] 1 = some (some 21) ∧
    let r := v10 { q with app := fn [(1, 5)] }
    after { design with ask := .none } [v10 q, r, r] 1 = some none := by decide

/-- What a first install leaves to an owner: a resource with a foreign table alone and with no Need on it is closed, and
known. A table that the application gives for it later is a draft too, so no deploy opens it (`once_served`); the change
of its decision by an owner does, and the later starts keep it.
With no owner declared a program that makes no decision is followed by another first install, which puts the
application's table in force. A foreign draft is a decision and ends that: the application's table is a draft from then
on, also for the start that declares an owner, and that owner has to put one in force. The form before had the foreign
table in force there. -/
theorem foreign_draft_waits :
    let own := v10 { guest with app := fn [(1, 5)] }
    let p (l : List (Fin 4 × Nat)) : Prog (Fin 4) Nat := { own := [0], mods := [identity [], part l []] }
    let q (l : List (Fin 4 × Nat)) : Prog (Fin 4) Nat := { p l with app := fn [(1, 5)] }
    let nobody (p : Prog (Fin 4) Nat) : E := .start p [] [] []
    after design [v10 guest, own, own] 1 = some none ∧
    after design [v10 guest, .api 1 ⟨true, some 21⟩, own, v10 guest] 1 = some (some 21) ∧
    after design [nobody (p []), nobody (q [])] 1 = some (some 5) ∧
    after design [nobody (p [(1, 21)]), nobody (q [(1, 21)]), nobody (q [(1, 21)])] 1 = some none ∧
    after design [nobody (p [(1, 21)]), v10 (q [(1, 21)]), v10 (q [(1, 21)])] 1 = some none ∧
    after design [nobody (p [(1, 21)]), v10 (q [(1, 21)]), .api 1 ⟨true, some 5⟩, v10 (q [(1, 21)])] 1 = some (some 5) ∧
    after (before true) [nobody (p [(1, 21)])] 1 = some (some 21) := by decide

/-! ## The current owner lookup and platform flow references -/

omit [Fintype R] in
/-- A fresh set is recorded if the lock-out check passes. This proves only the history entry.
In this example platformUser admits every create by reduction. -/
theorem owner_create (p : Prog R T) (A I N : List Nat) (d : DS) (ha : A ≠ [])
    (fresh : A ∉ d.hist) (ok : (Kinds.ownedBy 1 I).mr.sat Kinds.fz0 d.fs.pop = true) :
    (declare p.given A I N d).map (·.hist) = some (d.hist ++ [A]) := by
  simp [declare, ha, Prog.given, dstep, dz0, Kinds.DEng.key, Kinds.DEng.judged,
    fresh, Kinds.platformUser, ok, show (Kinds.ownedBy 1 []).rows = [true] from rfl]

namespace Binding

/-- One platform flow per module slot. Deleted ids stay allocated. -/
structure Flow where
  name : Nat
  title : Nat
  body : Nat
  active : Option Nat
  live : Bool := true
  source : Option Nat := none
deriving DecidableEq

structure Registry where
  rows : Nat → Option Flow
  history : Nat → List Nat
  running : List (Nat × Nat)
  bindings : Nat → Option Nat := fun _ => none
  /-- The trusted platform catalogue maps each slot to its declaring module key. -/
  owner : Nat → Nat

/-- A reviewed first installation. A restart or upgrade never calls this to fill in a gap. -/
def install (s : Registry) (m i : Nat) (f : Flow) : Registry :=
  if s.rows i = none ∧ s.history m = [] ∧ s.bindings m = none ∧ f.live = true then
    { s with
      rows := Function.update s.rows i (some { f with source := some m })
      history := Function.update s.history m [i]
      bindings := Function.update s.bindings m (some i) }
  else s

/-- The table's flow reference is a stable module slot. Read the table from the platform projection.
A conflict returns no new reference. Existing pointers and runs are separate from this result. -/
def resolve (s : Registry) (m : Nat) : Option Nat := do
  let [i] := s.history m | none
  let f ← s.rows i
  guard (f.live && f.source == some m)
  guard (s.bindings m = none ∨ s.bindings m = some i)
  return i

def bindTable (p : Prog R Nat) (r : R) (s : Registry) : Option Nat := do
  let k ← p.given.seedTab r
  let m ← p.declarer r
  guard (m.key = some (s.owner k))
  resolve s k

theorem resolves (s : Registry) (k i : Nat) :
    resolve s k = some i ↔ s.history k = [i] ∧
      (s.bindings k = none ∨ s.bindings k = some i) ∧
      ∃ f, s.rows i = some f ∧ f.live = true ∧ f.source = some k := by
  cases h : s.history k with
  | nil => simp [resolve, h]
  | cons j js =>
    cases js with
    | cons => simp [resolve, h]
    | nil =>
      by_cases eq : j = i
      · subst j
        cases e : s.rows i with
        | none => simp [resolve, h, e]
        | some f =>
          by_cases prior : s.bindings k = none ∨ s.bindings k = some i <;>
            simp [resolve, h, e, guard, Option.bind_eq_some_iff, prior]
      · cases e : s.rows j <;> simp [resolve, h, e, eq, Option.bind_eq_some_iff]

omit [Fintype R] in
/-- "A platform flow is bound by persisted provenance and a stable id."
The resource declarer must own the referenced slot independently of its table. -/
theorem bound (p : Prog R Nat) (r : R) (s : Registry) (i : Nat) :
    bindTable p r s = some i ↔
      ∃ m k f, p.declarer r = some m ∧ m.plat = true ∧ m.seed r = some k ∧
        m.key = some (s.owner k) ∧ s.history k = [i] ∧
        (s.bindings k = none ∨ s.bindings k = some i) ∧
        s.rows i = some f ∧ f.live = true ∧ f.source = some k := by
  rw [bindTable, given_seedTab]
  constructor
  · intro h
    obtain ⟨k, hk, hi⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm, hp, ht⟩ := platTab_iff.mp hk
    by_cases key : m.key = some (s.owner k)
    · have found : resolve s k = some i := by simpa [hm, key, guard] using hi
      obtain ⟨hh, prior, f, hf⟩ := (resolves s k i).mp found
      exact ⟨m, k, f, hm, hp, ht, key, hh, prior, hf⟩
    · simp [hm, key, guard] at hi
  · rintro ⟨m, k, f, hm, hp, ht, key, hh, prior, hf⟩
    refine Option.bind_eq_some_iff.mpr ⟨k, platTab_iff.mpr ⟨m, hm, hp, ht⟩, ?_⟩
    simpa [hm, key, guard] using (resolves s k i).mpr ⟨hh, prior, f, hf⟩

/-- A start records a binding decision for the caller. It never republishes a flow. -/
def review (s : Registry) (m : Nat) : Registry × Option Nat :=
  match resolve s m with
  | none => (s, none)
  | some i => ({ s with bindings := Function.update s.bindings m (some i) }, some i)

theorem repeated (s : Registry) (m : Nat) : review (review s m).1 m = review s m := by
  cases h : resolve s m with
  | none => simp [review, h]
  | some i =>
    let t := { s with bindings := Function.update s.bindings m (some i) }
    have ht : resolve t m = some i := by
      obtain ⟨hist, _, row⟩ := (resolves s m i).mp h
      exact (resolves t m i).mpr ⟨hist, .inr (by simp [t]), row⟩
    rw [show review s m = (t, some i) by simp [review, h, t]]
    change review t m = _
    rw [review, ht]
    simp [t]

/-- Conflicting evidence includes an earlier binding to another id, an
absent or deleted row, and a missing or foreign source. -/
def Conflict (s : Registry) (m : Nat) : Prop :=
  (∀ i, s.history m ≠ [i]) ∨ ∃ i, s.history m = [i] ∧
    ((∃ j, s.bindings m = some j ∧ j ≠ i) ∨
      s.rows i = none ∨ ∃ f, s.rows i = some f ∧ (f.live = false ∨ f.source ≠ some m))

theorem conflict (s : Registry) (m : Nat) (h : Conflict s m) : review s m = (s, none) := by
  cases e : resolve s m with
  | none => simp [review, e]
  | some i =>
    obtain ⟨hist, prior, f, row, live, source⟩ := (resolves s m i).mp e
    unfold Conflict at h
    grind

/-- "Where the history is ambiguous, the active ids and the running versions stay, the new binding is withheld."
Includes empty evidence, whatever the names, titles and definitions. -/
theorem ambiguous (s : Registry) (m : Nat) (h : ∀ i, s.history m ≠ [i]) :
    review s m = (s, none) := by
  cases e : resolve s m with
  | none => simp [review, e]
  | some i => exact (h i ((resolves s m i).mp e).1).elim

theorem installed (s : Registry) (m i : Nat) (f : Flow) (free : s.rows i = none)
    (newSlot : s.history m = []) (fresh : s.bindings m = none) (live : f.live = true) :
    resolve (install s m i f) m = some i ∧ install (install s m i f) m i f = install s m i f := by
  constructor
  · exact (resolves ..).mpr (by simp [install, free, newSlot, fresh, live])
  · simp [install, free, newSlot, fresh, live]

def invitation : Flow := ⟨1, 2, 3, some 5, true, some 11⟩
def emptyRegistry : Registry := ⟨fun _ => none, fun _ => [], [], fun _ => none, fun k => if k = 11 then 1 else 2⟩
def waiting : Registry := { install emptyRegistry 11 7 invitation with running := [(7, 4)] }

def byName (s : Registry) (ids : List Nat) (name : Nat) : Option Nat :=
  ids.find? fun i => (s.rows i).any fun f => f.live && f.name == name

/-- The table is from a platform module, but its module does not own slot 11.
Ignoring the module key would bind it. Ignoring prior evidence would replace 8. -/
theorem conflicting_evidence :
    let p := prog [] [other [(3, 11)]]
    let stale := { waiting with bindings := Function.update waiting.bindings 11 (some 8) }
    ((p.given.seedTab 3).bind (resolve waiting)) = some 7 ∧ bindTable p 3 waiting = none ∧
    resolve waiting 11 = some 7 ∧ resolve stale 11 = none ∧
    (review stale 11).1.bindings 11 = some 8 ∧ (review stale 11).1.running = [(7, 4)] ∧
    ((review stale 11).1.rows 7).bind Flow.active = some 5 := by decide

theorem restarts_and_collisions :
    let renamed := { waiting with rows := Function.update waiting.rows 7 (some { invitation with name := 9 }) }
    let gone := { waiting with rows := Function.update waiting.rows 7 (some { invitation with live := false }) }
    let other := install gone 12 8 invitation
    let conflict := { other with history := Function.update other.history 11 [7, 8] }
    let foreign := install emptyRegistry 12 8 invitation
    let p := prog [] [identity [(1, 11)]]
    bindTable p 1 waiting = some 7 ∧ bindTable p 1 (review waiting 11).1 = some 7 ∧
    (review (review waiting 11).1 11).1.bindings 11 = some 7 ∧
    (review (review waiting 11).1 11).1.running = [(7, 4)] ∧
    bindTable p 1 renamed = some 7 ∧ byName renamed [7] 1 = none ∧
    bindTable p 1 other = none ∧ byName other [7, 8] 1 = some 8 ∧
    bindTable p 1 foreign = none ∧ byName foreign [8] 1 = some 8 ∧
    bindTable p 1 { foreign with history := Function.update foreign.history 11 [8] } = none ∧
    bindTable p 1 { waiting with history := fun _ => [] } = none ∧
    bindTable p 1 { waiting with rows := Function.update waiting.rows 7 (some { invitation with source := none }) } = none ∧
    bindTable p 1 conflict = none ∧ (review conflict 11).1.running = [(7, 4)] ∧
    ((review conflict 11).1.rows 8).bind Flow.active = some 5 := by
  decide

structure Version where
  flow : Nat
  byStart : Bool
  definition : Nat

/-- Exact definitions are interned without collisions. Count flows, not versions.
The history includes every version and the release supplies the list for this slot. -/
def candidates (versions : List Version) (shipped : List Nat) : List Nat :=
  ((versions.filter fun v => v.byStart && shipped.contains v.definition).map (·.flow)).eraseDups

/-- Recover a slot on an older installation with no recorded provenance.
Only the source changes on the flow. Preserve the active and running versions. -/
def recover (s : Registry) (k : Nat) (versions : List Version) (shipped : List Nat) : Registry :=
  match candidates versions shipped with
  | [i] =>
    match s.rows i with
    | some f =>
      if f.live && f.source.isNone && (s.history k).isEmpty && (s.bindings k).isNone then
        { s with rows := Function.update s.rows i (some { f with source := some k }),
                 history := Function.update s.history k [i], bindings := Function.update s.bindings k (some i) }
      else s
    | none => s
  | _ => s

theorem unique_older (s : Registry) (k i : Nat) (vs : List Version) (defs : List Nat)
    (f : Flow) (row : s.rows i = some f) (live : f.live = true) (old : f.source = none)
    (empty : s.history k = []) (free : s.bindings k = none) :
    resolve (recover s k vs defs) k = some i ↔ candidates vs defs = [i] := by
  constructor
  · intro h
    have hist := ((resolves ..).mp h).1
    unfold recover at hist
    split at hist
    · rename_i j hj
      split at hist
      · split at hist
        · rw [hj]; simpa using hist
        · simp [empty] at hist
      · simp [empty] at hist
    · simp [empty] at hist
  · intro h
    apply (resolves ..).mpr
    simp [recover, h, row, live, old, empty, free]

theorem no_unique_flow (s : Registry) (k : Nat) (vs : List Version) (defs : List Nat)
    (h : ∀ i, candidates vs defs ≠ [i]) : recover s k vs defs = s := by
  unfold recover
  split
  · rename_i i hi
    exact (h i hi).elim
  · rfl

/-- A missing binding leaves the registry alone. The start still takes effect. -/
def startBound (p : Prog R Nat) (a ids made : List Nat) (s : St R Nat) (r : R)
    (reg : Registry) : Option (St R Nat × Registry × Option Nat) := do
  let t ← start design p.given a ids made s
  match t.inForce r, bindTable p r reg with
  | some k, some i =>
    if p.given.seedTab r = some k then return (t, (review reg k).1, some i)
    else return (t, reg, none)
  | _, _ => return (t, reg, none)

theorem unbound (p : Prog R Nat) (a ids made : List Nat) (s t : St R Nat) (r : R)
    (reg : Registry) (hs : start design p.given a ids made s = some t)
    (missing : bindTable p r reg = none) :
    startBound p a ids made s r reg = some (t, reg, none) := by
  cases h : t.inForce r <;> simp [startBound, hs, h, missing]

theorem started (p : Prog R Nat) (a ids made : List Nat) (s t : St R Nat) (r : R)
    (reg next : Registry) (i : Nat) (h : startBound p a ids made s r reg = some (t, next, some i)) :
    start design p.given a ids made s = some t ∧ bindTable p r reg = some i ∧
    ∃ k, t.inForce r = some k ∧ next.bindings k = some i ∧ next.running = reg.running ∧
      next.rows = reg.rows := by
  obtain ⟨u, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i k j hk hj
    split at h
    · rename_i seed
      have hr : resolve reg k = some j := by
        obtain ⟨m, hm, _⟩ := platTab_iff.mp ((given_seedTab p r).symm.trans seed)
        by_cases key : m.key = some (reg.owner k)
        · simpa [bindTable, seed, hm, key, guard] using hj
        · simp [bindTable, seed, hm, key, guard] at hj
      cases h
      exact ⟨hs, hj, k, hk, by simp [review, hr]⟩
    · simp at h
  · simp at h

def older : Registry := { emptyRegistry with
  running := [(7, 4)]
  rows := fun i => if i = 7 ∨ i = 8 then some { invitation with source := none } else none }

theorem upgrade_binding :
    let p := prog [] [identity [(1, 11)]]
    let v : Version := ⟨7, true, 3⟩
    let upgrade := fun vs => recover older 11 vs [3, 4]
    let go := fun reg => startBound p [1] [1] [] (empty Kinds.twoP) 1 reg
    let good := upgrade [v, ⟨7, true, 4⟩, ⟨8, false, 3⟩, ⟨8, true, 9⟩]
    let observe := fun reg => (go reg).map fun x => (x.1.inForce 1, x.2.1.bindings 11, x.2.2)
    observe good = some (some 11, some 7, some 7) ∧
    (go waiting).map (fun x => x.2.1.bindings 11) = some (some 7) ∧
    observe (upgrade [v, ⟨8, true, 4⟩]) = some (some 11, none, none) ∧
    observe (upgrade [⟨7, false, 3⟩]) = some (some 11, none, none) ∧
    observe (upgrade [⟨7, true, 9⟩]) = some (some 11, none, none) ∧
    good.running = [(7, 4)] ∧ (good.rows 7).bind Flow.active = some 5 := by decide

/-- A unique match cannot revive a flow, replace its source or take an occupied slot. -/
theorem recovery_conflicts :
    let row := fun live source => { older with
      rows := Function.update older.rows 7 (some { invitation with live, source }) }
    let upgrade := fun reg => recover reg 11 [⟨7, true, 3⟩] [3]
    (upgrade (row false none)).bindings 11 = none ∧
    ((upgrade (row true (some 12))).rows 7).bind Flow.source = some 12 ∧
    (upgrade { older with bindings := fun _ => some 8 }).bindings 11 = some 8 := by decide

end Binding
end Z0laws.FirstRules

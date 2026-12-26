import Z0laws.Kinds

/-!
# FirstRules: the first rules of a module that an installed application lists later

The rule. When a running application starts with a module it did not have, the module's permission tables are in force at
once for the module's own resources that are new to this database, and for nothing else. Everything else a start finds
changed in the program is a draft, for an owner to put in force.

"New" cannot be read from the decisions. A resource closed on purpose has none, exactly as one nobody ever served
(`forgotten_known_opens`). So the database keeps `known`, the names of the resources a start has served. It only grows.

Model. `R` is the names of every resource in play but core's own (finitely many), `T` a permission table (a version of
it, any type). The state (`St`): core's part is `Kinds.DS`, the document of core's tables with the history of the owner
sets, moved only by `Kinds.dstep`; `dec r` is the decision of `r` (`Row`: live or deleted, and the table it has in
force), `none` when there is no row at all; `known` is `none` in a database no start of this release has touched.
A program (`Prog`) is what one build brings: the application's own types and tables, its modules (`Mod`: the resources
each declares and the tables it seeds), core's tables and what its handlers need. The table a program means for a
resource is the application's when it has one, else the declaring module's (`ownTab`).
A start (`start`) is one SERIALIZABLE transaction, or nothing (`none`: refused, all of it rolled back):
- no decision was ever made (`Ever` fails): the first install, every table of the program is in force, as before;
- else each resource that is new (`New`) gets its table in force; any other table of the program is a draft at most
  (`draft`: the decision is made when there is no live one, the table in force stays);
- `known` grows by every resource served.
`New`: `known` is there and does not hold it, a module of the program declares it, and NO resource which that module
declares and `known` does not hold has a decision, live or deleted. `known` absent while a decision exists is an older
installation: nothing is new in it. A Need of a handler on a new resource that its table does not meet refuses the start.
The other events: `old`, a start of the release before this one, which knows no `known`; `api`, any change of one
decision by anybody (created, activated, taken out, deleted, restored: the row becomes any row); `purge`, a deleted row
is gone; `core`, a change of core's tables.
`Cfg` names each part of the design; a control drops or changes one of them.

Laws.
- `nothing_moves`: over a start of an installed application, hand-overs included, every resource in `known` and every one
  with a decision keeps the table in force it had, and a live decision is untouched.
- `own_only`: what a start changes in force is a new resource, and it gets the application's table or, when that has
  none, the declaring module's. `first_rules_open` is the converse: each new resource gets it.
- `once`, `once_served`: a resource a start has served is never moved again but by a change of its own decision, over any
  run of starts of any programs of either release, hand-overs, purges and changes of others.
- `older_opens_nothing`: the first start of this release on an older installation puts nothing in force, for any program.
- `old_start_keeps`: a start of the older release leaves `known` and what is in force as they were.
  `sibling_keeps_closed`: what it leaves is a decision of a module it alone has served, and one such decision keeps every
  resource of that module that `known` lacks closed.
- `start_again`: a start repeated, with the owners resolved to any ids, changes nothing at all.
- `ready_after`: after an accepted start every Need is met exactly when those on the resources that were not new were met
  before. `refused_then_repaired`: a refused start left nothing, so the repaired program still finds its resource new.
- `handover_moves_core_only`: a start that hands over does to every decision and to `known` what the same start without
  owners does; core's part moves as `Kinds.declare_once` says.
- `first_install`: the first install is as before.
Witnesses: `module_added` (the whole life: installed, module added, its Need met, the rule changed later is a draft),
`app_table_meant`, `trap_stays_closed`. Limits, proved: `old_leaves_no_trace` with `unseen_module_opens`,
`need_of_another_waits`.
Controls, each the same run under the design and under the form without one part: `forgotten_known_opens` (`known` not
asked), `older_by_owners_opens` (an older installation told by its declared owners), `older_unasked_opens`,
`resource_clause_opens`, `no_decision_clause_replaces`, `foreign_table_opens`, `module_over_app_opens`,
`known_shrinks_opens`, `known_only_opened_opens`, `known_of_the_owner_set_opens`, `purged_rule_returns`,
`unasked_need_locks`, `stale_read_reopens`.

What it does NOT say. The table of a resource is the merged one: rows another entry adds to it (an extend) go in force
with it, whoever wrote them, and an extend of a table that was there is a draft. Flows and records of a module: a later
start leaves the first as drafts and never makes the second. What a table admits (`Need.adm` is any function). That a
module's tables are good: listing it is the deploy's word, as the first install is. A name taken over: a resource that
the application itself served under the name is in `known`, so a module that declares it later gets a draft.
With no owner declared, every decision deleted and every one purged, the next start is a first install again, as before
(`once` asks for an owner). A core resource that a release adds has no table in force until a hand-over, as before.
A module first served by the OLDER release after this one has run, and closed there with no decision at all, looks as if
nobody had ever served it (`old_leaves_no_trace`): no rule that reads the database can keep it closed
(`unseen_module_opens`). So while an application is rolled back, no module is added to it; or its table is written as a
closed one, which the application's own table is.

The world the implementation must make true.
1. `known` is a table of its own, a row for each name, and never a column of the owners' rows: an installation may have
   no owner (`older_by_owners_opens`), and a hand-over writes a new row (`known_of_the_owner_set_opens`). Core's own names
   are in it, so it is empty exactly when it is absent. A read that fails refuses the start; it is never "absent".
2. The reads (`known`, every decision with the deleted ones) and the writes are the one SERIALIZABLE transaction of the
   declaration, as is every change through the API; it is run again from its reads on 40001, 40P01, 23505 and 23P01. Below
   that a start puts back what an owner has just taken out (`stale_read_reopens`).
3. No start of this release takes a name out of `known`, and nothing else writes it.
4. `known` is written with every resource served, those with no table and those of the application too
   (`known_only_opened_opens`).
5. A first rule that cannot be saved or activated, and a Need on a new resource that its table does not meet or that has no
   table, end the start and roll back `known` with the rest (`unasked_need_locks`). A Need on any other resource is
   asked after the commit, as before: its draft has to stay for an owner to activate.
6. One module declares a resource, and one entry seeds it, but the application's, which replaces the module's.
7. A decision is made only for a resource the program serves; so a decision outside `known` is the older release's.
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

/-- A handler's Need: a resource, and whether a table admits what the handler does there (any function). -/
structure Need (R T : Type) where
  res : R
  adm : T → Bool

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

/-- The table the program means for a resource of a module: the application's, else the declaring module's. -/
def Prog.ownTab (p : Prog R T) (r : R) : Option T := (p.declarer r).bind fun m => (p.app r).or (m.seed r)

/-- The table of `r` in the program, whoever seeds it. -/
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
  /-- A Need on a new resource is asked before the commit. -/
  ask : Bool := true

def design : Cfg := {}

def readKnown (g : Cfg) (s : St R T) : Option (Finset R) := s.known.or <| match g.older with
  | .ever => none
  | .owners => if s.ds.hist = [] then some ∅ else none
  | .off => some ∅

def isNew (g : Cfg) (p : Prog R T) (s : St R T) (r : R) : Bool := match readKnown g s with
  | none => false
  | some K => (!g.own || (p.declarer r).isSome) && (!g.useKnown || decide (r ∉ K)) && match g.clause with
    | .off => true
    | .resource => (s.dec r).isNone
    | .module => ((p.declarer r).elim [r] (·.decl)).all fun r' => decide (r' ∈ K) || (s.dec r').isNone

def tab (g : Cfg) (p : Prog R T) (r : R) : Option T :=
  if g.own then if g.app then p.ownTab r else ((p.declarer r).bind (·.seed r)).or (p.app r) else p.seedTab r

/-- The tables a start puts in force. -/
def plan (g : Cfg) (p : Prog R T) (s : St R T) (r : R) : Option T :=
  if Ever s then if isNew g p s r then tab g p r else none else p.seedTab r

/-- A table of the program that is not put in force: a decision is there for its draft, and what is in force stays. -/
def draft (p : Prog R T) (s : St R T) (r : R) : Option (Row T) :=
  if (p.seedTab r).isSome && !(s.dec r).any (·.live) then some ⟨true, none⟩ else s.dec r

/-- A Need on a new resource that its table does not meet. -/
def fault (g : Cfg) (p : Prog R T) (s : St R T) : Bool :=
  decide (Ever s) && p.needs.any fun n => isNew g p s n.res && !(tab g p n.res).any n.adm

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
  if g.ask && fault g p snap then none else (declare p A I N s.ds).map fun d =>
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

/-- `r` is new to the database for the program: `known` is there and lacks it, the module `m` declares it, and no
resource of `m` that `known` lacks has a decision. -/
def New (p : Prog R T) (s : St R T) (r : R) : Prop :=
  ∃ K m, s.known = some K ∧ r ∉ K ∧ p.declarer r = some m ∧ ∀ r' ∈ m.decl, r' ∉ K → s.dec r' = none

omit [Fintype R] in
theorem declarer_spec {p : Prog R T} {r : R} {m : Mod R T} (h : p.declarer r = some m) : m ∈ p.mods ∧ r ∈ m.decl :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

omit [Fintype R] in
theorem served_of_declarer {p : Prog R T} {r : R} {m : Mod R T} (h : p.declarer r = some m) : r ∈ p.served := by
  have := declarer_spec h
  simp only [Prog.served, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨m, this⟩

omit [Fintype R] in
theorem isNew_iff (p : Prog R T) (s : St R T) (r : R) : isNew design p s r = true ↔ New p s r := by
  unfold isNew New readKnown design
  cases hk : s.known with
  | none => simp
  | some K =>
    cases hd : p.declarer r with
    | none => simp
    | some m =>
      simp only [Option.or, Option.isSome_some, Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, Option.elim, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨K, m, rfl, h1, rfl, fun r' hr hK => (h2 r' hr).resolve_left hK⟩
      · rintro ⟨K', m', hK, h1, hm, h2⟩
        cases hK; cases hm
        exact ⟨h1, fun r' hr => or_iff_not_imp_left.2 (h2 r' hr)⟩

omit [Fintype R] in
/-- A new resource has no decision itself, live or deleted. -/
theorem New.no_decision {p : Prog R T} {s : St R T} {r : R} (h : New p s r) : s.dec r = none := by
  obtain ⟨K, m, -, hr, hm, hd⟩ := h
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
theorem start_spec {p : Prog R T} {A I N : List Nat} {s s' : St R T} (h : start design p A I N s = some s') :
    fault design p s = false ∧ declare p A I N s.ds = some s'.ds ∧ s'.known = some (s.known.getD ∅ ∪ p.served) ∧
      ∀ r, s'.dec r = match plan design p s r with
        | some t => some ⟨true, some t⟩
        | none => draft p s r := by
  unfold start startOn at h
  split_ifs at h with hf
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨by simpa [design] using hf, hd, rfl, fun _ => rfl⟩

omit [Fintype R] in
theorem tab_design (p : Prog R T) : tab design p = p.ownTab := rfl

theorem plan_new {p : Prog R T} {s : St R T} (he : Ever s) {r : R} (h : New p s r) :
    plan design p s r = p.ownTab r := by
  simp [plan, he, (isNew_iff p s r).2 h, tab_design]

theorem plan_not_new {p : Prog R T} {s : St R T} (he : Ever s) {r : R} (h : ¬ New p s r) : plan design p s r = none := by
  simp [plan, he, mt (isNew_iff p s r).1 h]

theorem not_new_keeps {p : Prog R T} {A I N : List Nat} {s s' : St R T} (he : Ever s)
    (h : start design p A I N s = some s') {r : R} (hn : ¬ New p s r) :
    s'.dec r = draft p s r ∧ s'.inForce r = s.inForce r := by
  have hd := (start_spec h).2.2.2 r
  rw [plan_not_new he hn] at hd
  exact ⟨hd, draft_inForce p s r s'.ds s'.dec s'.known hd⟩

/-! ## The laws -/

/-- Rule: "nothing that was there moves". Over a start of an installed application, a hand-over or not, every resource
that `known` holds or that has a decision, live or deleted, has in force after it what it had before, and a live
decision is the same row. -/
theorem nothing_moves (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start design p A I N s = some s') (r : R) (hr : (∃ K, s.known = some K ∧ r ∈ K) ∨ s.dec r ≠ none) :
    s'.inForce r = s.inForce r ∧ ∀ x, s.dec r = some x → x.live = true → s'.dec r = some x := by
  have hn : ¬ New p s r := by
    intro hn
    rcases hr with ⟨K, hK, hm⟩ | hd
    · obtain ⟨K', -, hK', hm', -⟩ := hn
      rw [hK] at hK'; cases hK'; exact hm' hm
    · exact hd hn.no_decision
  obtain ⟨h1, h2⟩ := not_new_keeps he h hn
  exact ⟨h2, fun x hx hl => h1.trans (draft_live p s r x hx hl)⟩

/-- Rule: "its own only". What a start of an installed application changes in force is a new resource: a module of the
program declares it, `known` was there and lacked it, no decision of it existed; and what is in force is the
application's table for it or, when the application has none, that module's. -/
theorem own_only (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start design p A I N s = some s') (r : R) (hc : s'.inForce r ≠ s.inForce r) :
    ∃ K m t, s.known = some K ∧ r ∉ K ∧ m ∈ p.mods ∧ r ∈ m.decl ∧ s.dec r = none ∧ s'.inForce r = some t ∧
      (p.app r = some t ∨ p.app r = none ∧ m.seed r = some t) := by
  by_cases hn : New p s r
  · have hd := (start_spec h).2.2.2 r
    rw [plan_new he hn] at hd
    obtain ⟨K, m, hK, hr, hm, -⟩ := id hn
    have ho : p.ownTab r = (p.app r).or (m.seed r) := by simp [Prog.ownTab, hm]
    cases ht : p.ownTab r with
    | none => rw [ht] at hd; exact absurd (draft_inForce p s r s'.ds s'.dec s'.known hd) hc
    | some t =>
      rw [ht] at hd
      refine ⟨K, m, t, hK, hr, (declarer_spec hm).1, (declarer_spec hm).2, hn.no_decision, by simp [St.inForce, hd], ?_⟩
      rw [ho] at ht
      cases ha : p.app r with
      | none => rw [ha] at ht; exact Or.inr ⟨rfl, by simpa using ht⟩
      | some u => rw [ha] at ht; exact Or.inl (by simpa using ht)
  · exact absurd (not_new_keeps he h hn).2 hc

/-- Rule: "in force at once" (the converse of `own_only`): an accepted start puts the program's table of each new
resource in force, the application's when it has one. -/
theorem first_rules_open (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start design p A I N s = some s') (r : R) (hn : New p s r) (t : T) (ht : p.ownTab r = some t) :
    s'.inForce r = some t := by
  have hd := (start_spec h).2.2.2 r
  rw [plan_new he hn, ht] at hd
  simp [St.inForce, hd]

/-- The first install is as before: every table of the program is in force, and `known` holds all that is served. -/
theorem first_install (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : ¬ Ever s)
    (h : start design p A I N s = some s') (r : R) :
    s'.inForce r = p.seedTab r ∧ ∃ K, s'.known = some K ∧ p.served ⊆ K := by
  obtain ⟨-, -, hk, hd⟩ := start_spec h
  have hd := hd r
  refine ⟨?_, _, hk, Finset.subset_union_right⟩
  have h0 : s.dec r = none := by
    by_contra hx; exact he (Or.inr ⟨r, Option.isSome_iff_ne_none.2 hx⟩)
  simp only [plan, he, ite_false] at hd
  cases ht : p.seedTab r with
  | none => simp [ht, draft, h0] at hd; simp [St.inForce, hd]
  | some t => simp [ht] at hd; simp [St.inForce, hd]

/-- Rule: "an older installation opens nothing". `known` is absent and a decision exists, owners declared or not: the
first start of this release leaves everything in force as it was, for any program, and all it serves is known. -/
theorem older_opens_nothing (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s) (hk : s.known = none)
    (h : start design p A I N s = some s') : (∀ r, s'.inForce r = s.inForce r) ∧ s'.known = some p.served := by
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
    (h : start design p A I N s = some s') (r r' : R) (m : Mod R T) (hm : p.declarer r = some m) (hr' : r' ∈ m.decl)
    (hk : ∀ K, s.known = some K → r' ∉ K) (hd : s.dec r' ≠ none) : s'.inForce r = s.inForce r := by
  refine (not_new_keeps he h ?_).2
  rintro ⟨K, m', hK, -, hm', ha⟩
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

/-- One event keeps an owned state owned, a known resource known, and what is in force there, unless it is a change of
that resource's own decision. -/
theorem step_known {s s' : St R T} {e : Ev R T} (h : step design s e = some s') (ho : Owned s) {r : R}
    (hk : ∃ K, s.known = some K ∧ r ∈ K) :
    Owned s' ∧ (∃ K, s'.known = some K ∧ r ∈ K) ∧ ((∀ d, e ≠ .api r d) → s'.inForce r = s.inForce r) := by
  obtain ⟨K, hK, hr⟩ := id hk
  cases e with
  | start p A I N =>
    have hs := start_spec h
    refine ⟨declare_owned hs.2.1 ho, ⟨_, hs.2.2.1, ?_⟩, fun _ => (nothing_moves p A I N s s' (Or.inl ho) h r (Or.inl hk)).1⟩
    simp [hK, hr]
  | old p A I N =>
    have hs := old_start_keeps p A I N s s' (Or.inl ho) h
    refine ⟨?_, ⟨K, hs.1.trans hK, hr⟩, fun _ => hs.2 r⟩
    simp only [step, oldStart, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact declare_owned hd ho
  | api r' d =>
    cases h
    refine ⟨ho, hk, fun hne => ?_⟩
    have : r ≠ r' := fun he => hne d (by rw [he])
    simp [St.inForce, Function.update_of_ne this]
  | purge r' =>
    simp only [step] at h
    split_ifs at h with hl
    cases h
    refine ⟨ho, hk, fun _ => ?_⟩
    by_cases he : r = r'
    · subst he
      cases hd : s.dec r with
      | none => simp [St.inForce, hd]
      | some x => simp [hd] at hl; simp [St.inForce, hd, hl]
    · simp [St.inForce, Function.update_of_ne he]
  | core own e =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨dstep_owned hd ho, hk, fun _ => rfl⟩

/-- Rule: "once". In an application with owners, a resource in `known` keeps what is in force over ANY run without a
change of its own decision: starts of any programs of this release and the older one, modules that come and go,
hand-overs, purges, changes of others. So what the owners took out, replaced or deleted stays so: run it from the state
they left. -/
theorem once (es : List (Ev R T)) (s s' : St R T) (ho : Owned s) (r : R) (hk : ∃ K, s.known = some K ∧ r ∈ K)
    (hr : run design s es = some s') (hn : ∀ d, .api r d ∉ es) : s'.inForce r = s.inForce r := by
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
    (h1 : start design p A I N s = some s1) (ho : Owned s1) (r : R) (hr : r ∈ p.served)
    (h2 : run design s1 es = some s2) (h3 : start design q A' I' N' s2 = some s3) : s3.inForce r = s2.inForce r := by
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

/-- Rule: "two instances at once are as one". The start of the same program and owner set again (the second instance, or
the retry of a transaction whose first run did commit), its owners resolved to any ids, changes nothing at all. -/
theorem start_again (p : Prog R T) (A I N I' N' : List Nat) (s s1 : St R T) (h : start design p A I N s = some s1) :
    start design p A I' N' s1 = some s1 := by
  obtain ⟨-, hds, hk, hd⟩ := start_spec h
  have hnew : ∀ r, ¬ New p s1 r := by
    rintro r ⟨K, m, hK, hr, hm, -⟩
    rw [hk] at hK; cases hK
    exact hr (Finset.mem_union_right _ (served_of_declarer hm))
  have hf : fault design p s1 = false := by
    unfold fault
    rw [Bool.and_eq_false_iff]
    refine Or.inr (List.any_eq_false.2 fun n _ => ?_)
    simp [mt (isNew_iff p s1 n.res).1 (hnew n.res)]
  have hdraft : ∀ r, draft p s1 r = s1.dec r := by
    intro r
    have := hd r
    unfold draft
    rw [this]
    cases hp : plan design p s r with
    | some t => simp
    | none =>
      simp only [draft]
      split_ifs <;> simp_all
  have hplan : ∀ r, plan design p s1 r = none := by
    intro r
    by_cases he : Ever s1
    · exact plan_not_new he (hnew r)
    · by_cases he0 : Ever s
      · exfalso
        apply he
        rcases he0 with ho | ⟨r', hr'⟩
        · exact Or.inl (declare_owned hds ho)
        · refine Or.inr ⟨r', ?_⟩
          rw [hd r']
          cases plan design p s r' with
          | some t => rfl
          | none => simp only [draft]; split_ifs <;> simp_all
      · simp only [plan, he, ite_false]
        by_contra hx
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hx
        exact he (Or.inr ⟨r, by rw [hd r]; simp [plan, he0, ht]⟩)
  unfold start startOn
  simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false, declare_again hds I' N', Option.map_some, hplan, hdraft,
    Option.some.injEq]
  have : nextKnown design p s1 s1 s1.ds = s.known.getD ∅ ∪ p.served := by
    simp [nextKnown, design, hk, Finset.union_assoc]
  rw [this, ← hk]

/-- Rule: "a hand-over keeps all of it". A start with any owner set does to every decision and to `known` what the same
start with none does, so every law above holds over it; core's part is `Kinds`' declaration (`Kinds.declare_once`). -/
theorem handover_moves_core_only (p : Prog R T) (A I N : List Nat) (s s' : St R T)
    (h : start design p A I N s = some s') : start design p [] [] [] s = some { s' with ds := s.ds } ∧
      (s'.ds = s.ds ∨ s'.ds.hist = s.ds.hist ++ [A] ∧ s'.ds.fs.head = some (p.seedFor I)) := by
  obtain ⟨hf, hds, hk, hd⟩ := start_spec h
  constructor
  · unfold start startOn
    simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false, declare, ite_true, Option.map_some, Option.some.injEq,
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

/-- Rule: "and then the module starts". After an accepted start of an installed application every Need of the program is
met exactly when each on a resource that was not new was met before it: the Needs of a module on its own new resources
are always met. -/
theorem ready_after (p : Prog R T) (A I N : List Nat) (s s' : St R T) (he : Ever s)
    (h : start design p A I N s = some s') :
    (∀ n ∈ p.needs, Met s' n) ↔ ∀ n ∈ p.needs, ¬ New p s n.res → Met s n := by
  have hold : ∀ n : Need R T, ¬ New p s n.res → (Met s' n ↔ Met s n) := fun n hn => by
    unfold Met; rw [(not_new_keeps he h hn).2]
  refine ⟨fun hm n hn hw => (hold n hw).1 (hm n hn), fun hm n hn => ?_⟩
  by_cases hw : New p s n.res
  · have hf := (start_spec h).1
    simp only [fault, he, decide_true, Bool.true_and, List.any_eq_false] at hf
    have := hf n hn
    simp only [(isNew_iff p s n.res).2 hw, tab_design, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this
    cases ht : p.ownTab n.res with
    | none => simp [ht] at this
    | some t => unfold Met; rw [first_rules_open p A I N s s' he h n.res hw t ht]; rwa [ht] at this
  · exact (hold n hw).2 (hm n hn hw)

/-- Rule: "a refused start can be repaired". A Need on a new resource that the program's table does not meet, or that has
no table, refuses the start, which leaves nothing. So a program whose tables meet every Need on what is new to it finds the
resource as new as it was, its start is accepted (when core accepts its owner set, `d`), and opens it. -/
theorem refused_then_repaired (p q : Prog R T) (A I N : List Nat) (s : St R T) (d : DS)
    (hds : declare q A I N s.ds = some d) (he : Ever s) (n : Need R T)
    (hn : n ∈ p.needs) (hw : New p s n.res) (hbad : (p.ownTab n.res).any n.adm = false)
    (hq : New q s n.res) (t : T) (ht : q.ownTab n.res = some t)
    (hgood : ∀ n' ∈ q.needs, New q s n'.res → (q.ownTab n'.res).any n'.adm = true) :
    start design p A I N s = none ∧ ∃ s', start design q A I N s = some s' ∧ s'.inForce n.res = some t := by
  constructor
  · have : fault design p s = true := by
      simp only [fault, he, decide_true, Bool.true_and, List.any_eq_true]
      exact ⟨n, hn, by simp [(isNew_iff p s n.res).2 hw, tab_design, hbad]⟩
    simp [start, startOn, this, show design.ask = true from rfl]
  · have hf : fault design q s = false := by
      simp only [fault, he, decide_true, Bool.true_and, List.any_eq_false]
      intro n' hn'
      by_cases hx : New q s n'.res
      · simp [tab_design, hgood n' hn' hx]
      · simp [mt (isNew_iff q s n'.res).1 hx]
    have hs : ∃ s', start design q A I N s = some s' := by simp [start, startOn, hf, hds]
    obtain ⟨s', hs⟩ := hs
    exact ⟨s', hs, first_rules_open q A I N s s' he hs n.res hq t ht⟩

/-- A limit of ANY rule that reads the database: a start of the older release whose every table has a live decision
leaves the state exactly as it was, whatever modules it lists. What it served with no table and no decision is
nowhere written (`unseen_module_opens`). -/
theorem old_leaves_no_trace (p : Prog R T) (s : St R T) (he : Ever s)
    (h : ∀ r, p.seedTab r = none ∨ (s.dec r).any (·.live) = true) : oldStart p [] [] [] s = some s := by
  have : ∀ r, draft p s r = s.dec r := by
    intro r; unfold draft; rcases h r with h | h <;> simp [h]
  simp [oldStart, declare, he, this]

/-! ## Witnesses and controls

Resources: 0 the application's own; 1 and 2 of the module `identity` (1 is its users, 2 its clients); 3 of another
module. A table is a number: 0 admits nobody. The controls start from an empty database and are runs of whole events. -/

abbrev E := Ev (Fin 4) Nat

/-- After the run `es` from the empty database under `g`: what is in force at `r`; `none` when an event was refused. -/
def after (g : Cfg) (es : List E) (r : Fin 4) : Option (Option Nat) :=
  (run g (empty Kinds.twoP) es).map fun s => s.inForce r

def fn (l : List (Fin 4 × Nat)) (r : Fin 4) : Option Nat := (l.find? fun x => x.1 = r).map (·.2)

/-- The module, with the tables `l`. -/
def identity (l : List (Fin 4 × Nat)) : Mod (Fin 4) Nat := ⟨[1, 2], fn l⟩
def other (l : List (Fin 4 × Nat)) : Mod (Fin 4) Nat := ⟨[3], fn l⟩

/-- The application with its own table 10, the tables `app` for others' resources, and the modules `ms`. -/
def prog (app : List (Fin 4 × Nat)) (ms : List (Mod (Fin 4) Nat)) : Prog (Fin 4) Nat :=
  { own := [0], app := fn ((0, 10) :: app), mods := ms }

def new (p : Prog (Fin 4) Nat) : E := .start p [1] [1] []
def was (p : Prog (Fin 4) Nat) : E := .old p [1] [1] []

/-- The module's handler writes its users: a table that is not 0 admits it. -/
def users : Need (Fin 4) Nat := ⟨1, fun t => decide (t ≠ 0)⟩

/-- The whole life. Installed with no module; the module is added: both its tables are in force and its Need is met, the
application's own changed table is a draft; the module's table changed later is a draft; what the owner took out stays
out, and what the owner put in force stays in, with the module taken away and listed again. -/
theorem module_added :
    let p := { prog [] [identity [(1, 11), (2, 12)]] with needs := [users], app := fn [(0, 99)] }
    let q := prog [] [identity [(1, 21), (2, 22)]]
    let e := [new (prog [] []), new p]
    after design [new (prog [] [])] 1 = some none ∧
    after design e 1 = some (some 11) ∧ after design e 2 = some (some 12) ∧ after design e 0 = some (some 10) ∧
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
    after design (e ++ [.start (prog [] [identity [(1, 21), (2, 23)]]) [2] [2] []]) 2 = some none := by decide

/-- The application's table for a new resource of a module takes the place of the module's and is judged by the same rule:
it is in force, a closed one too. As a draft it would leave the resource with no table and the module's Need unmet. -/
theorem app_table_meant :
    let e := [new (prog [] []), new (prog [(1, 5), (2, 0)] [identity [(1, 11), (2, 12)]])]
    after design e 1 = some (some 5) ∧ after design e 2 = some (some 0) := by decide

/-- Control (`app` dropped): the module's own table goes in force although the application wrote a closed one. -/
theorem module_over_app_opens :
    let e := [new (prog [] []), new (prog [(2, 0)] [identity [(1, 11), (2, 12)]])]
    after design e 2 = some (some 0) ∧ after { design with app := false } e 2 = some (some 12) := by decide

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
    let e : List E := [.old (prog [] [identity []]) [] [] [], .start (prog [] [identity [(2, 22)]]) [] [] []]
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

/-- Control (`own` dropped): a module's table for a new resource of another module goes in force, and so does the
application's for a new type of its own; by the design both are drafts. -/
theorem foreign_table_opens :
    let p := { prog [] [identity [], other [(1, 31)]] with app := fn [(0, 10)] }
    let e := [.start { prog [] [other []] with own := [], app := fn [] } [1] [1] [], new p]
    after design e 1 = some none ∧ after design e 0 = some none ∧
    after { design with own := false } e 1 = some (some 31) ∧
    after { design with own := false } e 0 = some (some 10) := by decide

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
    let e : List E := [new (prog [] [identity []]), .start (prog [] []) [2] [2] [],
      .start (prog [] [identity [(2, 22)]]) [2] [2] []]
    after design e 2 = some none ∧ after { design with keep := .ownerRow } e 2 = some (some 22) := by decide

/-- Control (`useKnown` dropped) of `once`: the owner deletes the table of the clients and its row is purged; the next
start puts it back. -/
theorem purged_rule_returns :
    let p := prog [] [identity [(2, 12)]]
    let e := [new (prog [] []), new p, .api 2 ⟨false, some 12⟩, .purge 2, new p]
    after design e 2 = some none ∧ after { design with useKnown := false } e 2 = some (some 12) := by decide

/-- Control (`ask` dropped: the Needs are asked after the commit alone). The module forgot the table its handler needs.
Without the question the start commits `known`, and the repaired version's table is a draft over every later start: the
module can never start, and nothing that runs serves the resource for an owner to open it. With it the repaired version
opens. -/
theorem unasked_need_locks :
    let bad := { prog [] [identity []] with needs := [users] }
    let good := { prog [] [identity [(1, 11)]] with needs := [users] }
    after design [new (prog [] []), new bad] 1 = none ∧
    after design [new (prog [] []), new good] 1 = some (some 11) ∧
    after { design with ask := false } [new (prog [] []), new bad, new good, new good] 1 = some none := by decide

/-- Control (the start below SERIALIZABLE): two instances of one program read before either writes. The first opens the
module's table, the owner takes it out, and the second writes what it had decided: the table is in force again. As one
transaction after the other it stays out. -/
theorem stale_read_reopens :
    let p := prog [] [identity [(1, 11)]]
    ∃ s0 s1 s2 : St (Fin 4) Nat, run design (empty Kinds.twoP) [new (prog [] [])] = some s0 ∧
      run design s0 [new p, .api 1 ⟨true, none⟩] = some s1 ∧ s1.inForce 1 = none ∧
      startOn design p [1] [1] [] s0 s1 = some s2 ∧ s2.inForce 1 = some 11 ∧
      ∃ s3, start design p [1] [1] [] s1 = some s3 ∧ s3.inForce 1 = none :=
  ⟨_, _, _, rfl, rfl, by decide, rfl, by decide, _, rfl, by decide⟩

/-- The limit `old_leaves_no_trace` leaves: rolled back, the application lists the module with no table at all; that start
leaves the database as it was, and the next start of this release opens the module as one nobody has served. -/
theorem unseen_module_opens :
    let e := [new (prog [] []), was (prog [] [identity []])]
    after design (e ++ [new (prog [] [identity [(2, 22)]])]) 2 = some (some 22) ∧
      ∀ s, run design (empty Kinds.twoP) [new (prog [] [])] = some s →
        ∀ s', oldStart (prog [] [identity []]) [] [] [] s = some s' → s' = s := by
  refine ⟨by decide, fun s hs s' hs' => ?_⟩
  cases hs
  rw [old_leaves_no_trace] at hs'
  · exact (Option.some.inj hs').symm
  · exact Or.inl rfl
  · decide

/-- The limit of `ready_after`: a new module whose handler needs a row in the table of a resource that was there gets its
own tables in force and that one as a draft; the Need waits for an owner, as before. -/
theorem need_of_another_waits :
    let p := { prog [(0, 99)] [identity [(1, 11)]] with
      needs := [users, ⟨0, fun t => decide (t = 99)⟩], app := fn [(0, 99)] }
    ∃ s, run design (empty Kinds.twoP) [new (prog [] []), new p] = some s ∧ Met s users ∧
      ¬ ∀ n ∈ p.needs, Met s n := by
  refine ⟨_, rfl, by unfold Met; decide, fun h => ?_⟩
  have := h ⟨0, fun t => decide (t = 99)⟩ (by simp)
  revert this
  unfold Met
  decide

end Z0laws.FirstRules

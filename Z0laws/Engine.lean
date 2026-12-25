import Z0laws.Kinds
import Z0laws.Tables

/-! # The policy engine's store (L95; round tables 33 and 36, Epic 10)

Round table 98: the draft statuses, `draft_under_meta` and `edit_by_writer` model the superseded design (drafts edited
in place); versions are immutable now (`Decisions`). The trail laws (`trail_complete`, `trail_append_only`, the control
`head_without_trail`) stay the requirement the audit history meets (`Audit`).

L96b (`Kinds.lean`, "The engine") proves the judgement of a change: `judged_by_predecessor`, `no_lockout_at_activate`,
`seed_only_when_empty`, `empty_head_closed` (for the meta moves), `every_change_reachable`. This file adds what the
engine STORES and how a request READS it: immutable versions, one head, approvals as their own rows bound to the report
digest, an append-only hash-chained activation trail written with the head, the re-check at activation, rollback as the
same move, one evaluator (L93's `Tables.ans`) over the version the head names, read in the request's own transaction,
schema N and N-1, and the operator's seed and break-glass outside the API.

The judgement of one approval is L96b's `floorCheck` under the meta rows of the ACTIVE version, re-run at activation;
the count is L96b's (`need`, `max 1`, distinct actors); the lock-out test is L96b's `MetaRules.sat`. The module settings
of the brief (`activators`, `writer_may_activate`) are, since round table 36, the meta rows `need` and `sep`.

What it does NOT say: a rollback stays possible only through the lock-out check of the meta rules (L96b
`MetaRules.sat`) and the operator's break-glass: no law here says a rollback is always reachable; a company of one
rolls back alone after a re-check (witness `rollback_company_of_one`). -/

namespace Z0laws.Engine

open Z0laws.Kinds (Kind Kind.mayDecide Doc MetaRules Change Cls Dec Module Move Pop fz0 floorCheck)
open Z0laws.Approval (Principal)

/-- A version's life. A draft is the only state whose content may change. -/
inductive Status
  | draft
  | checked
  | active
  | retired
  deriving DecidableEq

/-- A version: the document (L96b's rows and meta rows), the decision tables L93 compiles, its `"schema"`, its writer
(set by the engine from the request), and the report digest the check stored (`none` while a draft). -/
structure Ver where
  doc : Doc
  tabs : List Tables.Table
  schema : Nat
  writer : Principal
  digest : Option Nat

/-- A version's content: everything but the digest the check stores. -/
def Ver.content (v : Ver) : Doc × List Tables.Table × Nat × Principal := (v.doc, v.tabs, v.schema, v.writer)

/-- An approval row: the version, the principal and the kind of its token, the report digest it approved. -/
structure Appr where
  ver : Nat
  by_ : Principal
  kind : Kind
  dg : Nat
  deriving DecidableEq

inductive TK
  | activate
  | rollback
  | seed
  | breakGlass
  deriving DecidableEq

/-- The hashed part of an activation row: every field but the chain: its position in the serial order, the version,
the version it replaced, its kind, the activator and the kind of its token (`none`: the operator), the report
digest. -/
structure Core where
  pos : Nat
  ver : Nat
  frm : Option Nat
  kind : TK
  actor : Option (Principal × Kind)
  dg : Option Nat
  deriving DecidableEq

/-- An activation row: its core, the previous row's hash and its own. -/
structure Row where
  core : Core
  prev : Nat
  hash : Nat
  deriving DecidableEq

/-- The fixed context of an install: L93's compiler and catalogue (`cfg cat res ex`), the binary's schema `N` (it reads
N and N-1), the check's report digest of a candidate against the active version (`rep`), the class of a change
(`cls`, the engine's diff, L96b's `Change.cls`), and the hash of a row (`H prev core`). -/
structure Ctx where
  cfg : Tables.Cfg
  cat : Tables.Cat
  res : Z0laws.Conditions.Res
  ex : Tables.Ex
  N : Nat
  rep : Ver → Ver → Nat
  cls : Doc → Doc → Cls
  H : Nat → Core → Nat

/-- The ENGINE's variants, each dropped by a control; z0: the defaults. `fresh` (a request reads the head in its own
transaction, not a polled snapshot), `closedEmpty` (no head closes), `old` (the meta rows of the ACTIVE version judge,
not the candidate's), `bind` (an approval counts only for the digest stored), `recheck` (activation re-runs the check),
`floor1` (`max 1`), `distinct` (distinct actors), `freeze` (only a draft is edited), `trail` (a head move appends a
row), `schemaWin` (schema N and N-1 only), `bgApi` (break-glass reachable from the API), `firstCaller` (an activation
on an empty head with no check). -/
structure Eng where
  fresh : Bool := true
  closedEmpty : Bool := true
  old : Bool := true
  bind : Bool := true
  recheck : Bool := true
  floor1 : Bool := true
  distinct : Bool := true
  freeze : Bool := true
  trail : Bool := true
  schemaWin : Bool := true
  bgApi : Bool := false
  firstCaller : Bool := false

def ez0 : Eng := {}

/-- The store and two ghosts. `snap` is a polled copy of the head (read only when `fresh` is dropped); `judged` logs
each request: its position, the version it was judged by, the answer. `clock` is the position of the next committed
transaction in the serial order. -/
structure S where
  pop : Pop
  vers : List (Ver × Status)
  head : Option Nat
  snap : Option Nat
  apprs : List Appr
  trail : List Row
  clock : Nat
  judged : List (Nat × Option Nat × Bool)

def s0 (pop : Pop) : S := ⟨pop, [], none, none, [], [], 0, []⟩

/-- The API: what a request over HTTP or MCP can ask. -/
inductive Api
  | req (q : Tables.Req) (r : Z0laws.Conditions.Rec)
  | draft (p : Principal) (k : Kind) (v : Ver)
  | edit (p : Principal) (k : Kind) (i : Nat) (v : Ver)
  | check (p : Principal) (k : Kind) (i : Nat)
  | approve (p : Principal) (k : Kind) (i : Nat)
  | activate (p : Principal) (k : Kind) (i : Nat)
  /-- Reachable only when `bgApi` (the control). -/
  | breakGlass (p : Principal) (k : Kind) (i : Nat)

/-- The operator's commands on the server, and the poller of the `fresh` control. -/
inductive Sys
  | seed (v : Ver)
  | breakGlass (i : Nat)
  | poll

inductive Ev
  | api (a : Api)
  | sys (s : Sys)

def S.at (s : S) (i : Nat) : Option (Ver × Status) := s.vers[i]?

/-- The version the head names. -/
def S.active (s : S) : Option Ver := s.head.bind fun i => (s.at i).map (·.1)

/-- The change a version proposes, as L96b's `floorCheck` reads it (module, writer, no confirmation yet). -/
def chg (v : Ver) : Change := ⟨.policy, v.writer, v.doc.rows, none, []⟩

/-- An approval row passes L96b's check under the meta rows `M` for a change of class `k` of `v`. -/
def okAppr (M : MetaRules) (k : Cls) (v : Ver) (a : Appr) : Bool :=
  floorCheck fz0 M k (chg v) ⟨.policy, .approve, a.by_, a.kind⟩

/-- The actors of the approval rows of version `i` that count: bound to the digest stored (when `bind`) and passing
the check under `M`. -/
def counted (g : Eng) (s : S) (M : MetaRules) (k : Cls) (i : Nat) (v : Ver) : List Nat :=
  ((s.apprs.filter fun a => a.ver == i && (!g.bind || some a.dg == v.digest) && okAppr M k v a).map (·.by_.actor))

def count (g : Eng) (s : S) (M : MetaRules) (k : Cls) (i : Nat) (v : Ver) : Nat :=
  if g.distinct then (counted g s M k i v).dedup.length else (counted g s M k i v).length

/-- A principal present, of a kind that may decide, allowed by `M`, a person where `M` keeps the move to persons. -/
def mayDo (s : S) (M : MetaRules) (mv : Move) (p : Principal) (k : Kind) : Bool :=
  decide ((p, k) ∈ s.pop) && k.mayDecide && M.allows p.actor && (!M.person mv || k == .person)

/-- A principal present, of a kind that may decide, allowed by `M` (L96b's proposal condition with `who`): may draft,
edit its own draft and check. -/
def mayAsk (s : S) (M : MetaRules) (p : Principal) (k : Kind) : Bool :=
  decide ((p, k) ∈ s.pop) && k.mayDecide && M.allows p.actor

/-- The hash of the last row of `t`, `p` for an empty `t`. -/
def lastH : Nat → List Row → Nat
  | p, [] => p
  | _, r :: t => lastH r.hash t

/-- The hash of the last row, 0 for an empty trail. -/
def lastHash (t : List Row) : Nat := lastH 0 t

def mkRow (C : Ctx) (s : S) (i : Nat) (tk : TK) (who : Option (Principal × Kind)) (dg : Option Nat) : Row :=
  let c : Core := ⟨s.clock, i, s.head, tk, who, dg⟩
  ⟨c, lastHash s.trail, C.H (lastHash s.trail) c⟩

/-- The one move of the head: `i` becomes active, the version it replaces retired, and (when `trail`) one row appended,
in the same transaction. -/
def moveHead (g : Eng) (C : Ctx) (s : S) (i : Nat) (tk : TK) (who : Option (Principal × Kind)) (dg : Option Nat) : S :=
  { s with head := some i,
           vers := s.vers.mapIdx fun j x => if j = i then (x.1, .active) else if some j = s.head then (x.1, .retired) else x,
           trail := if g.trail then s.trail ++ [mkRow C s i tk who dg] else s.trail }

/-- The ONE evaluator: no version (no head, or an id with no row) closes (when `closedEmpty`); a schema this binary
cannot read closes (when `schemaWin`); else L93's `Tables.ans` of the version's tables. -/
def evalV (g : Eng) (C : Ctx) (v : Option Ver) (q : Tables.Req) (r : Z0laws.Conditions.Rec) : Bool :=
  match v with
  | none => !g.closedEmpty
  | some v => if g.schemaWin && !(v.schema == C.N || v.schema + 1 == C.N) then false
    else Tables.ans C.cfg C.cat v.tabs C.res C.ex q r

/-- The meta rows that judge `v` (the ACTIVE version's when `old`). -/
def metaOf (g : Eng) (A v : Ver) : MetaRules := if g.old then A.doc.mr else v.doc.mr

/-- How many approvals an activation needs. -/
def needOf (g : Eng) (C : Ctx) (A v : Ver) : Nat :=
  if g.floor1 then max 1 ((metaOf g A v).need (C.cls A.doc v.doc)) else (metaOf g A v).need (C.cls A.doc v.doc)

/-- The conditions of an activation of `v` (status `st`, id `i`) by `p` of kind `k` over the active `A`. -/
def actOk (g : Eng) (C : Ctx) (s : S) (A v : Ver) (st : Status) (p : Principal) (k : Kind) (i : Nat) : Bool :=
  (st == .checked || st == .retired) && mayDo s (metaOf g A v) .activate p k &&
    (!g.recheck || v.digest == some (C.rep A v)) && v.doc.mr.sat fz0 s.pop &&
    decide (needOf g C A v ≤ count g s (metaOf g A v) (C.cls A.doc v.doc) i v)

/-- The activation of `i` (a rollback when `i` is retired): the activator may act under the ACTIVE meta rows; the
re-run check gives the digest stored; the candidate passes the lock-out test; and `need` (at least one) distinct
actors approved it, bound to that digest, each passing the check under the ACTIVE meta rows NOW. -/
def activ (g : Eng) (C : Ctx) (s : S) (p : Principal) (k : Kind) (i : Nat) : Option S :=
  match s.active, s.at i with
  | some A, some (v, st) =>
    if actOk g C s A v st p k i then
      some (moveHead g C s i (if st == .retired then .rollback else .activate) (some (p, k)) v.digest)
    else none
  | none, some (v, _) => if g.firstCaller then some (moveHead g C s i .activate (some (p, k)) v.digest) else none
  | _, none => none

def stepApi (g : Eng) (C : Ctx) (s : S) : Api → Option S
  | .req q r =>
    let h := if g.fresh then s.head else s.snap
    some { s with judged := s.judged ++ [(s.clock, h, evalV g C (h.bind fun i => (s.at i).map (·.1)) q r)] }
  | .draft p k v => match s.active with
    | some A => if mayAsk s A.doc.mr p k then
        some { s with vers := s.vers ++ [({ v with writer := p, digest := none }, .draft)] } else none
    | none => if g.firstCaller then some { s with vers := s.vers ++ [({ v with writer := p, digest := none }, .draft)] }
      else none
  | .edit p k i v => match s.active, s.at i with
    | some A, some (w, st) =>
      if (!g.freeze || st == .draft) && decide (p = w.writer) && mayAsk s A.doc.mr p k then
        some { s with vers := s.vers.set i ({ v with writer := w.writer, digest := if st == .draft then none else w.digest }, st) }
      else none
    | _, _ => none
  | .check p k i => match s.active, s.at i with
    | some A, some (v, st) =>
      if st != .active && mayAsk s A.doc.mr p k && v.doc.mr.sat fz0 s.pop then
        some { s with vers := s.vers.set i ({ v with digest := some (C.rep A v) }, if st == .draft then .checked else st) }
      else none
    | _, _ => none
  | .approve p k i => match s.active, s.at i with
    | some A, some (v, st) => match v.digest with
      | some dg =>
        if (st == .checked || st == .retired) && decide ((p, k) ∈ s.pop) &&
            okAppr (metaOf g A v) (C.cls A.doc v.doc) v ⟨i, p, k, dg⟩ &&
            (!g.distinct || !(s.apprs.any fun b => b.ver == i && b.by_.actor == p.actor && b.dg == dg)) then
          some { s with apprs := s.apprs ++ [⟨i, p, k, dg⟩] } else none
      | none => none
    | _, _ => none
  | .activate p k i => activ g C s p k i
  | .breakGlass _ _ i => if g.bgApi && i < s.vers.length then some (moveHead g C s i .breakGlass none none) else none

def stepSys (g : Eng) (C : Ctx) (s : S) : Sys → Option S
  | .seed v => if s.head.isNone && v.doc.mr.sat fz0 s.pop then
      some (moveHead g C { s with vers := s.vers ++ [(v, .checked)] } s.vers.length .seed none none) else none
  | .breakGlass i => match s.at i with
    | some (_, st) => if st != .draft && some i != s.head then some (moveHead g C s i .breakGlass none none) else none
    | none => none
  | .poll => some { s with snap := s.head }

/-- One committed transaction; it takes the next position of the serial order. -/
def step (g : Eng) (C : Ctx) (s : S) (e : Ev) : Option S :=
  (match e with | .api a => stepApi g C s a | .sys x => stepSys g C s x).map fun (s' : S) => { s' with clock := s.clock + 1 }

def run (g : Eng) (C : Ctx) : S → List Ev → Option S
  | s, [] => some s
  | s, e :: es => (step g C s e).bind fun s' => run g C s' es

/-! ## The trail -/

/-- Each row's `prev` is the previous row's hash (0 for the first) and its `hash` is `H prev core`. -/
def chainOk (H : Nat → Core → Nat) : Nat → List Row → Bool
  | _, [] => true
  | p, r :: rs => r.prev == p && r.hash == H p r.core && chainOk H r.hash rs

theorem chainOk_append (H : Nat → Core → Nat) : ∀ (p : Nat) (t : List Row) (r : Row), chainOk H p t = true →
    r.prev = lastH p t → r.hash = H r.prev r.core → chainOk H p (t ++ [r]) = true
  | p, [], r, _, h1, h2 => by simp_all [chainOk, lastH]
  | p, x :: t, r, h, h1, h2 => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.cons_append, chainOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h.1.1, h.1.2⟩, chainOk_append H x.hash t r h.2 h1 h2⟩

/-! ## The shape of a step -/

theorem moveHead_head (g : Eng) (C : Ctx) (s : S) (i : Nat) (tk : TK) (w : Option (Principal × Kind)) (dg : Option Nat) :
    (moveHead g C s i tk w dg).head = some i := rfl

/-- What one transaction does to the head, the trail and the log of requests: nothing; or one head move with its
row; or one request logged at its position with the head it read. -/
def Shape (C : Ctx) (s s' : S) : Prop :=
  s'.pop = s.pop ∧ s'.clock = s.clock ∧
  ((s'.head = s.head ∧ s'.trail = s.trail ∧ s'.judged = s.judged) ∨
   (∃ i tk w dg, s'.head = some i ∧ s'.trail = s.trail ++ [mkRow C s i tk w dg] ∧ s'.judged = s.judged) ∨
   (s'.head = s.head ∧ s'.trail = s.trail ∧ ∃ b, s'.judged = s.judged ++ [(s.clock, s.head, b)]))

theorem shape_move (C : Ctx) (s : S) (i : Nat) (tk : TK) (w : Option (Principal × Kind)) (dg : Option Nat) :
    Shape C s (moveHead ez0 C s i tk w dg) :=
  ⟨rfl, rfl, Or.inr (Or.inl ⟨i, tk, w, dg, rfl, by simp [moveHead, ez0], rfl⟩)⟩

theorem shape_activ (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat) (h : activ ez0 C s p k i = some s') :
    Shape C s s' := by
  unfold activ at h
  split at h
  · split at h
    · cases h; exact shape_move ..
    · cases h
  · simp [ez0] at h
  · cases h

theorem shape_api (C : Ctx) (s s' : S) (a : Api) (h : stepApi ez0 C s a = some s') : Shape C s s' := by
  cases a with
  | req q r =>
    simp only [stepApi, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, evalV ez0 C (s.head.bind fun i => (s.at i).map (·.1)) q r, by simp [ez0]⟩)⟩
  | activate p k i => exact shape_activ C s s' p k i h
  | breakGlass p k i => simp [stepApi, ez0] at h
  | draft p k v =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
  | edit p k i v =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
  | check p k i =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
  | approve p k i =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)

theorem shape_sys (C : Ctx) (s s' : S) (x : Sys) (h : stepSys ez0 C s x = some s') : Shape C s s' := by
  cases x with
  | seed v =>
    simp only [stepSys] at h; split_ifs at h; cases h
    exact ⟨rfl, rfl, Or.inr (Or.inl ⟨_, .seed, none, none, rfl, by simp [moveHead, ez0, mkRow], rfl⟩)⟩
  | breakGlass i =>
    simp only [stepSys] at h; split at h
    · split_ifs at h; cases h; exact shape_move ..
    · cases h
  | poll => simp only [stepSys, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- A step of z0 has the shape, and takes the next position. -/
theorem step_shape (C : Ctx) (s s' : S) (e : Ev) (h : step ez0 C s e = some s') :
    ∃ s₁, Shape C s s₁ ∧ s' = { s₁ with clock := s.clock + 1 } := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨s₁, h1, rfl⟩ := h
  cases e with
  | api a => exact ⟨s₁, shape_api C s s₁ a h1, rfl⟩
  | sys x => exact ⟨s₁, shape_sys C s s₁ x h1, rfl⟩

/-! ## The invariant of a run -/

/-- The head is the version of the last row; the chain holds; every row and every logged request sits before the
next position; every logged request was judged by the version of the last row before it. -/
def Inv (C : Ctx) (pop : Pop) (s : S) : Prop :=
  s.pop = pop ∧ s.head = (s.trail.getLast?).map (·.core.ver) ∧ chainOk C.H 0 s.trail = true ∧
  (∀ r ∈ s.trail, r.core.pos < s.clock) ∧
  ∀ j ∈ s.judged, j.1 < s.clock ∧ j.2.1 = ((s.trail.filter fun r => decide (r.core.pos < j.1)).getLast?).map (·.core.ver)

theorem inv_s0 (C : Ctx) (pop : Pop) : Inv C pop (s0 pop) := by
  refine ⟨rfl, rfl, rfl, by simp [s0], by simp [s0]⟩

theorem inv_step (C : Ctx) (pop : Pop) (s s' : S) (e : Ev) (hi : Inv C pop s) (h : step ez0 C s e = some s') :
    Inv C pop s' := by
  obtain ⟨s₁, ⟨hp, hc, hsh⟩, rfl⟩ := step_shape C s s' e h
  obtain ⟨hpop, hh, hch, hpos, hj⟩ := hi
  rcases hsh with ⟨h1, h2, h3⟩ | ⟨i, tk, w, dg, h1, h2, h3⟩ | ⟨h1, h2, b, h3⟩
  · refine ⟨hp.trans hpop, h1.trans (h2 ▸ hh), h2 ▸ hch, fun r hr => ?_, fun j hj' => ?_⟩
    · have := hpos r (h2 ▸ hr); simp; omega
    · rw [h3] at hj'; obtain ⟨a, b⟩ := hj j hj'; exact ⟨by simp; omega, h2 ▸ b⟩
  · refine ⟨hp.trans hpop, ?_, ?_, fun r hr => ?_, fun j hj' => ?_⟩
    · simp [h1, h2, mkRow]
    · rw [h2]; exact chainOk_append C.H 0 s.trail _ hch rfl rfl
    · rw [h2] at hr; rcases List.mem_append.1 hr with hr | hr
      · have := hpos r hr; simp; omega
      · simp only [List.mem_singleton] at hr; subst hr; simp [mkRow]
    · rw [h3] at hj'; obtain ⟨a, b⟩ := hj j hj'
      refine ⟨by simp; omega, ?_⟩
      rw [h2, List.filter_append, b]
      have hn : ¬ s.clock < j.1 := by omega
      simp [mkRow, hn]
  · refine ⟨hp.trans hpop, h1.trans (h2 ▸ hh), h2 ▸ hch, fun r hr => ?_, fun j hj' => ?_⟩
    · have := hpos r (h2 ▸ hr); simp; omega
    · rw [h3] at hj'; rcases List.mem_append.1 hj' with hj' | hj'
      · obtain ⟨a, b⟩ := hj j hj'; exact ⟨by simp; omega, h2 ▸ b⟩
      · simp only [List.mem_singleton] at hj'; subst hj'
        refine ⟨by simp, ?_⟩
        rw [h2, List.filter_eq_self.2 (fun r hr => by simpa using hpos r hr)]; exact hh

theorem inv_run (C : Ctx) (pop : Pop) : ∀ (es : List Ev) (s s' : S), Inv C pop s → run ez0 C s es = some s' →
    Inv C pop s'
  | [], s, s', hi, h => by cases h; exact hi
  | e :: es, s, s', hi, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h1, h2⟩ := h
    exact inv_run C pop es s₁ s' (inv_step C pop s s₁ e hi h1) h2

theorem mayDo_spec {s : S} {M : MetaRules} {mv : Move} {p : Principal} {k : Kind} (h : mayDo s M mv p k = true) :
    (p, k) ∈ s.pop ∧ k.mayDecide = true ∧ M.allows p.actor = true ∧ (M.person mv = true → k = .person) := by
  simp only [mayDo, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun hp => by rcases h4 with h4 | h4 <;> simp_all⟩

theorem mayAsk_spec {s : S} {M : MetaRules} {p : Principal} {k : Kind} (h : mayAsk s M p k = true) :
    (p, k) ∈ s.pop ∧ k.mayDecide = true ∧ M.allows p.actor = true := by
  simp only [mayAsk, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The laws -/

/-- Rule: "every request reads the head in its own transaction" (brief law 1, `head_serial`). In every run of z0 from
an empty install, every request was judged by the version of the LAST activation row ordered before it in the serial
order: a request ordered after an activation is never judged by the version it replaced (unless a later row put it
back). -/
theorem head_serial (C : Ctx) (pop : Pop) (es : List Ev) (s : S) (h : run ez0 C (s0 pop) es = some s) :
    ∀ j ∈ s.judged, j.2.1 = ((s.trail.filter fun r => decide (r.core.pos < j.1)).getLast?).map (·.core.ver) :=
  fun j hj => ((inv_run C pop es _ s (inv_s0 C pop) h).2.2.2.2 j hj).2

/-- Rule: "the activations are an append-only, hash-chained trail written with the head" (brief law 6,
`trail_complete`). In every run of z0 from an empty install: the head is the version of the last row, and every row's
`prev` is the previous row's hash and its `hash` is `H prev core`. -/
theorem trail_complete (C : Ctx) (pop : Pop) (es : List Ev) (s : S) (h : run ez0 C (s0 pop) es = some s) :
    s.head = (s.trail.getLast?).map (·.core.ver) ∧ chainOk C.H 0 s.trail = true :=
  let hi := inv_run C pop es _ s (inv_s0 C pop) h
  ⟨hi.2.1, hi.2.2.1⟩

/-- Rule: "every change of the head adds exactly one row, in the same transaction; rows are never removed or edited"
(brief law 6). Every committed transaction of z0 either leaves the head and the trail as they were, or moves the head
to `i` and appends exactly one row: version `i`, from the head before, at the transaction's own position, chained to
the last hash. -/
theorem trail_append_only (C : Ctx) (s s' : S) (e : Ev) (h : step ez0 C s e = some s') :
    (s'.head = s.head ∧ s'.trail = s.trail) ∨
    ∃ i r, s'.head = some i ∧ s'.trail = s.trail ++ [r] ∧ r.core.ver = i ∧ r.core.frm = s.head ∧
      r.core.pos = s.clock ∧ r.prev = lastHash s.trail ∧ r.hash = C.H r.prev r.core := by
  obtain ⟨s₁, ⟨-, -, hsh⟩, rfl⟩ := step_shape C s s' e h
  rcases hsh with ⟨h1, h2, -⟩ | ⟨i, tk, w, dg, h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨i, _, h1, h2, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨h1, h2⟩

/-- Rule: "one evaluator over the active version; no head closes; schema N and N-1" (brief law 2 `empty_closed`, and
the rolling deploy). TRUE BY DEFINITION: it reads `evalV` back; the content is in the controls `missing_head_open`
and `schema_any`, and World 1 and 2 pin the Go (the head read by key in the request's transaction; closed when none,
dangling or out of the window). A request z0 accepts logs the answer of L93's `Tables.ans` over the tables of the version the
head names, read in this transaction; with no head, a head naming no version, or a schema outside N and N-1, the
answer is `false`. -/
theorem one_evaluator (C : Ctx) (s s' : S) (q : Tables.Req) (r : Z0laws.Conditions.Rec)
    (h : step ez0 C s (.api (.req q r)) = some s') :
    ∃ b, s'.judged = s.judged ++ [(s.clock, s.head, b)] ∧
      b = match s.active with
        | none => false
        | some v => (decide (v.schema = C.N) || decide (v.schema + 1 = C.N)) &&
            Tables.ans C.cfg C.cat v.tabs C.res C.ex q r := by
  simp only [step, stepApi, Option.map_some, Option.some.injEq] at h; subst h
  refine ⟨_, rfl, ?_⟩
  simp only [S.active, ez0, ↓reduceIte]
  generalize (s.head.bind fun i => (s.at i).map (·.1)) = ov
  cases ov with
  | none => rfl
  | some v =>
    simp only [evalV]
    by_cases h1 : v.schema = C.N <;> by_cases h2 : v.schema + 1 = C.N <;> simp [h1, h2]

/-- Rule: "an activation needs the approvals the ACTIVE meta rows require, bound to the digest the check stored; it
re-runs the check and the lock-out test in its transaction; a rollback is the same move" (brief laws 3, 4, 5). An
activation z0 accepts: a version that is checked (or retired: a rollback); an activator present, of a kind that may
decide, allowed by the ACTIVE meta rows, a person if they keep `activate` to persons; the check re-run against the
CURRENT active version gives the digest stored; the candidate's meta rows pass the lock-out test; at least
`max 1 need` DISTINCT actors left approval rows of this version, bound to that digest, each passing L96b's
`floorCheck` under the ACTIVE meta rows at this transaction; and the head moves with a row of kind `rollback` exactly
when the version was retired. TRUE BY DEFINITION: it reads `actOk` back; the content is in the controls
(`draft_authorizes_itself`, `zero_activators`, `approval_twice_counted`, `unbound_confirmation`, `approval_unbound`)
and in World 4 (the Hook makes each check in the activation's transaction). -/
theorem activate_under_meta (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat)
    (h : activ ez0 C s p k i = some s') :
    ∃ A v st, s.active = some A ∧ s.at i = some (v, st) ∧ (st = .checked ∨ st = .retired) ∧
      ((p, k) ∈ s.pop ∧ k.mayDecide = true ∧ A.doc.mr.allows p.actor = true ∧
        (A.doc.mr.person .activate = true → k = .person)) ∧ v.digest = some (C.rep A v) ∧ v.doc.mr.sat fz0 s.pop = true ∧
      max 1 (A.doc.mr.need (C.cls A.doc v.doc)) ≤
        ((s.apprs.filter fun a => a.ver == i && some a.dg == v.digest &&
          okAppr A.doc.mr (C.cls A.doc v.doc) v a).map (·.by_.actor)).dedup.length ∧
      s' = moveHead ez0 C s i (if st = .retired then .rollback else .activate) (some (p, k)) v.digest := by
  cases hA : s.active with
  | none => cases hi : s.at i <;> simp [activ, hA, hi, ez0] at h
  | some A =>
    cases hi : s.at i with
    | none => simp [activ, hA, hi] at h
    | some x =>
      obtain ⟨v, st⟩ := x
      simp only [activ, hA, hi] at h
      split at h
      · rename_i hok
        cases h
        simp only [actOk, Bool.and_eq_true] at hok
        obtain ⟨⟨⟨⟨hst, hm⟩, hd⟩, hsat⟩, hn⟩ := hok
        refine ⟨A, v, st, rfl, rfl, by cases st <;> simp_all, mayDo_spec hm, by simpa [ez0] using hd, hsat,
          of_decide_eq_true hn, ?_⟩
        congr 1; cases st <;> simp_all
      · cases h

/-- Rule: "the row records the activator, the kind of its token and the digest" (brief law 4; audit round 2, N4). An
activation z0 accepts appends exactly one row, naming version `i`, the activator with its kind, and the digest the
re-run check gave. -/
theorem activation_row (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat)
    (h : activ ez0 C s p k i = some s') :
    ∃ A v st r, s.active = some A ∧ s.at i = some (v, st) ∧ s'.trail = s.trail ++ [r] ∧ r.core.ver = i ∧
      r.core.actor = some (p, k) ∧ r.core.dg = some (C.rep A v) := by
  obtain ⟨A, v, st, hA, hi, -, -, hd, -, -, rfl⟩ := activate_under_meta C s s' p k i h
  exact ⟨A, v, st, mkRow C s i (if st = .retired then .rollback else .activate) (some (p, k)) v.digest, hA, hi,
    by simp [moveHead, ez0], rfl, rfl, hd⟩

/-- Rule: "a failed check never moves the head" (brief, fail closed). If the check re-run against the active version
gives another digest than the one stored, or the candidate fails the lock-out test, z0 refuses the activation. -/
theorem failed_check_keeps_head (C : Ctx) (s : S) (p : Principal) (k : Kind) (i : Nat) (A v : Ver) (st : Status)
    (hA : s.active = some A) (hi : s.at i = some (v, st))
    (hf : v.digest ≠ some (C.rep A v) ∨ v.doc.mr.sat fz0 s.pop = false) : activ ez0 C s p k i = none := by
  cases h : activ ez0 C s p k i with
  | none => rfl
  | some s' =>
    obtain ⟨A', v', st', hA', hi', -, -, hd, hsat, -⟩ := activate_under_meta C s s' p k i h
    rw [hA] at hA'; rw [hi] at hi'; cases hA'; cases hi'
    rcases hf with hf | hf
    · exact absurd hd hf
    · rw [hf] at hsat; cases hsat

/-- Rule: "a rollback is an activation of a retired version, with every condition of the activation" (brief law 5).
Every API transaction of z0 that moves the head is an `activate` accepted by `activ` (so `activate_under_meta`
applies), and the row it appends is of kind `activate` or `rollback`, never `seed` or `breakGlass`. -/
theorem rollback_is_apply (C : Ctx) (s s' : S) (a : Api) (h : stepApi ez0 C s a = some s')
    (hm : s'.trail ≠ s.trail) :
    ∃ p k i, a = .activate p k i ∧ activ ez0 C s p k i = some s' ∧
      ∀ r ∈ s'.trail, r ∉ s.trail → r.core.kind = .activate ∨ r.core.kind = .rollback := by
  cases a with
  | activate p k i =>
    refine ⟨p, k, i, rfl, h, fun r hr hn => ?_⟩
    obtain ⟨A, v, st, -, -, -, -, -, -, -, rfl⟩ := activate_under_meta C s s' p k i h
    simp only [moveHead, ez0, ite_true, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact absurd hr hn
    · simp only [mkRow]; split <;> simp
  | req q r => simp only [stepApi, Option.some.injEq] at h; subst h; exact absurd rfl hm
  | breakGlass p k i => simp [stepApi, ez0] at h
  | draft p k v =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact absurd rfl hm)
  | edit p k i v =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact absurd rfl hm)
  | check p k i =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact absurd rfl hm)
  | approve p k i =>
    simp only [stepApi] at h; (repeat' split at h) <;> first | (cases h; done) | (cases h; exact absurd rfl hm)

/-- Rule: "no first caller: only the operator writes the first policy" (brief law 7, `no_first_caller`). From a state
with no head, every run of API transactions alone leaves no head, no version, no approval and no row: no API caller
can make themselves the administrator; only the system's `seed` writes the first head (`seed_only_when_empty`,
L96b). -/
theorem no_first_caller (C : Ctx) : ∀ (es : List Api) (s s' : S), s.head = none →
    run ez0 C s (es.map .api) = some s' →
    s'.head = none ∧ s'.trail = s.trail ∧ s'.vers.length = s.vers.length ∧ s'.apprs = s.apprs
  | [], s, s', _, h => by cases h; exact ⟨by assumption, rfl, rfl, rfl⟩
  | a :: es, s, s', hh, h => by
    simp only [List.map_cons, run, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h1, h2⟩ := h
    have hA : s.active = none := by simp [S.active, hh]
    have k1 : s₁.head = none ∧ s₁.trail = s.trail ∧ s₁.vers.length = s.vers.length ∧ s₁.apprs = s.apprs := by
      simp only [step, Option.map_eq_some_iff] at h1
      obtain ⟨s₂, h3, rfl⟩ := h1
      cases a with
      | req q r => simp only [stepApi, Option.some.injEq] at h3; subst h3; exact ⟨hh, rfl, rfl, rfl⟩
      | draft p k v => simp [stepApi, hA, ez0] at h3
      | edit p k i v => simp [stepApi, hA] at h3
      | check p k i => simp [stepApi, hA] at h3
      | approve p k i => simp [stepApi, hA] at h3
      | activate p k i =>
        simp only [stepApi, activ, hA] at h3; split at h3 <;> simp_all [ez0]
      | breakGlass p k i => simp [stepApi, ez0] at h3
    obtain ⟨a1, a2, a3, a4⟩ := no_first_caller C es s₁ s' k1.1 h2
    exact ⟨a1, a2.trans k1.2.1, a3.trans k1.2.2.1, a4.trans k1.2.2.2⟩

theorem mapIdx_fst (s : S) (i : Nat) :
    (s.vers.mapIdx fun j x => if j = i then (x.1, Status.active) else if some j = s.head then (x.1, .retired) else x).map
      (·.1) = s.vers.map (·.1) := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases s.vers[j]? <;> simp only [Option.map_none, Option.map_some]; split_ifs <;> rfl

/-- Rule: "break-glass is a system transaction; it moves the head and appends a row, never edits a version" (brief law
8, `break_glass_outside_api`). No API transaction of z0 appends a `seed` or `breakGlass` row (`rollback_is_apply`);
the operator's break-glass keeps every version's content, moves the head to an existing non-draft version, and
appends one `breakGlass` row with no actor. -/
theorem break_glass_outside_api (C : Ctx) (s s' : S) (i : Nat) (h : stepSys ez0 C s (.breakGlass i) = some s') :
    s'.vers.map (·.1) = s.vers.map (·.1) ∧ s'.head = some i ∧ (∃ v st, s.at i = some (v, st) ∧ st ≠ .draft) ∧
    s'.trail = s.trail ++ [mkRow C s i .breakGlass none none] := by
  simp only [stepSys] at h
  split at h
  · rename_i v st hi
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact ⟨mapIdx_fst s i, rfl, ⟨v, st, hi, hc.1⟩, by simp [moveHead, ez0]⟩
  · cases h

/-! ## Immutable versions and approval rows -/

/-- `l'` keeps every version of `l`, and a non-draft version keeps its content and stays non-draft. -/
def VK (l l' : List (Ver × Status)) : Prop :=
  l.length ≤ l'.length ∧ ∀ (i : Nat) (v : Ver) (st : Status), l[i]? = some (v, st) → st ≠ .draft →
    ∃ (v' : Ver) (st' : Status), l'[i]? = some (v', st') ∧ v'.content = v.content ∧ st' ≠ .draft

theorem vk_refl (l : List (Ver × Status)) : VK l l := ⟨le_refl _, fun _ v st h hs => ⟨v, st, h, rfl, hs⟩⟩

theorem vk_trans {a b c : List (Ver × Status)} (h1 : VK a b) (h2 : VK b c) : VK a c := by
  refine ⟨h1.1.trans h2.1, fun i v st h hs => ?_⟩
  obtain ⟨v1, st1, e1, c1, n1⟩ := h1.2 i v st h hs
  obtain ⟨v2, st2, e2, c2, n2⟩ := h2.2 i v1 st1 e1 n1
  exact ⟨v2, st2, e2, c2.trans c1, n2⟩

theorem vk_append (l : List (Ver × Status)) (x : Ver × Status) : VK l (l ++ [x]) := by
  refine ⟨by simp, fun i v st h hs => ⟨v, st, ?_, rfl, hs⟩⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem vk_set (l : List (Ver × Status)) (i : Nat) (v : Ver) (st : Status) (x : Ver × Status)
    (hi : l[i]? = some (v, st)) (hx : st ≠ .draft → x.1.content = v.content ∧ x.2 ≠ .draft) : VK l (l.set i x) := by
  refine ⟨by simp, fun j w sj h hs => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [hi] at h; cases h
    have hl : j < l.length := (List.getElem?_eq_some_iff.1 hi).1
    exact ⟨x.1, x.2, by simp [List.getElem?_set, hl], (hx hs).1, (hx hs).2⟩
  · exact ⟨w, sj, by rw [List.getElem?_set_ne (Ne.symm hj)]; exact h, rfl, hs⟩

theorem vk_move (C : Ctx) (s : S) (i : Nat) (tk : TK) (w : Option (Principal × Kind)) (dg : Option Nat) :
    VK s.vers (moveHead ez0 C s i tk w dg).vers := by
  refine ⟨by simp [moveHead], fun j v st h hs => ?_⟩
  simp only [moveHead, List.getElem?_mapIdx, h, Option.map_some]
  split_ifs
  · exact ⟨v, _, rfl, rfl, by simp⟩
  · exact ⟨v, _, rfl, rfl, by simp⟩
  · exact ⟨v, st, rfl, rfl, hs⟩

theorem vk_step (C : Ctx) (s s' : S) (e : Ev) (h : step ez0 C s e = some s') : VK s.vers s'.vers := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨s₁, h1, rfl⟩ := h
  change VK s.vers s₁.vers
  cases e with
  | sys x =>
    cases x with
    | seed v =>
      simp only [stepSys] at h1; split_ifs at h1; cases h1
      exact vk_trans (vk_append s.vers (v, .checked)) (vk_move C { s with vers := s.vers ++ [(v, .checked)] } _ _ _ _)
    | breakGlass i =>
      simp only [stepSys] at h1; split at h1
      · split_ifs at h1; cases h1; exact vk_move ..
      · cases h1
    | poll => simp only [stepSys, Option.some.injEq] at h1; subst h1; exact vk_refl _
  | api a =>
    cases a with
    | req q r => simp only [stepApi, Option.some.injEq] at h1; subst h1; exact vk_refl _
    | activate p k i =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := activate_under_meta C s s₁ p k i h1; exact vk_move ..
    | breakGlass p k i => simp [stepApi, ez0] at h1
    | draft p k v =>
      simp only [stepApi] at h1; (repeat' split at h1) <;> first | (cases h1; done) | (cases h1; exact vk_append ..)
    | approve p k i =>
      simp only [stepApi] at h1; (repeat' split at h1) <;> first | (cases h1; done) | (cases h1; exact vk_refl _)
    | edit p k i v =>
      simp only [stepApi] at h1
      cases hA : s.active with
      | none => simp [hA] at h1
      | some A =>
        cases hi : s.at i with
        | none => simp [hA, hi] at h1
        | some x =>
          obtain ⟨w, st⟩ := x
          simp only [hA, hi] at h1
          by_cases hc : ((!ez0.freeze || st == Status.draft) && decide (p = w.writer) && mayAsk s A.doc.mr p k) = true
          swap
          · rw [if_neg hc] at h1; cases h1
          rw [if_pos hc] at h1; cases h1
          have hd : st = .draft := by
            simp only [ez0, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
          exact vk_set _ _ w st _ hi fun hs => absurd hd hs
    | check p k i =>
      simp only [stepApi] at h1
      cases hA : s.active with
      | none => simp [hA] at h1
      | some A =>
        cases hi : s.at i with
        | none => simp [hA, hi] at h1
        | some x =>
          obtain ⟨w, st⟩ := x
          simp only [hA, hi] at h1
          by_cases hc : (st != Status.active && mayAsk s A.doc.mr p k && MetaRules.sat fz0 w.doc.mr s.pop) = true
          swap
          · rw [if_neg hc] at h1; cases h1
          rw [if_pos hc] at h1; cases h1
          exact vk_set _ _ w st _ hi fun hs => ⟨rfl, by cases st <;> simp_all⟩

/-- Rule: "versions are immutable once checked" (brief, the store). Along every run of z0, from any state, every
version that is not a draft keeps its content (document, tables, schema, writer) and never becomes a draft again;
no version is removed. Only its stored digest may change, by a re-check against the version active then. -/
theorem checked_immutable (C : Ctx) : ∀ (es : List Ev) (s s' : S), run ez0 C s es = some s' → VK s.vers s'.vers
  | [], s, s', h => by cases h; exact vk_refl _
  | e :: es, s, s', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h1, h2⟩ := h
    exact vk_trans (vk_step C s s₁ e h1) (checked_immutable C es s₁ s' h2)

/-! ## Who may draft, edit, check and approve; the seed; the approval rows; the chain -/

/-- Rule: "the meta rows of the ACTIVE version decide who may draft" (brief law 3). A draft z0 accepts comes from a
principal present (its token's kind, never the request's), of a kind that may decide, allowed by the active rows. -/
theorem draft_under_meta (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (v : Ver)
    (h : stepApi ez0 C s (.draft p k v) = some s') :
    ∃ A, s.active = some A ∧ (p, k) ∈ s.pop ∧ k.mayDecide = true ∧ A.doc.mr.allows p.actor = true := by
  simp only [stepApi] at h
  cases hA : s.active with
  | none => simp [hA, ez0] at h
  | some A =>
    simp only [hA] at h
    split at h
    · rename_i hc; exact ⟨A, rfl, mayAsk_spec hc⟩
    · cases h

/-- Rule: "only the writer edits, and only a draft" (four-eyes would be void if another could change what the writer
wrote: the audit's M15). An edit z0 accepts is by the writer of a draft, present, allowed by the active rows. -/
theorem edit_by_writer (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat) (v : Ver)
    (h : stepApi ez0 C s (.edit p k i v) = some s') :
    ∃ A w, s.active = some A ∧ s.at i = some (w, .draft) ∧ p = w.writer ∧ (p, k) ∈ s.pop ∧
      A.doc.mr.allows p.actor = true := by
  simp only [stepApi] at h
  cases hA : s.active with
  | none => simp [hA] at h
  | some A =>
    cases hi : s.at i with
    | none => simp [hA, hi] at h
    | some x =>
      obtain ⟨w, st⟩ := x
      simp only [hA, hi] at h
      by_cases hc : ((!ez0.freeze || st == Status.draft) && decide (p = w.writer) && mayAsk s A.doc.mr p k) = true
      · simp only [ez0, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hd, hw⟩, hm⟩ := hc
        subst hd
        exact ⟨A, w, rfl, rfl, hw, (mayAsk_spec hm).1, (mayAsk_spec hm).2.2⟩
      · rw [if_neg hc] at h; cases h

/-- Rule: "the lock-out check runs at check" (round table 36, section 4) and the active rows decide who checks. A
check z0 accepts: not the active version, a principal present allowed by the active rows, and the candidate's meta
rows pass the lock-out test; it stores the report digest against the CURRENT active version. -/
theorem check_under_meta (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat)
    (h : stepApi ez0 C s (.check p k i) = some s') :
    ∃ A w st, s.active = some A ∧ s.at i = some (w, st) ∧ st ≠ .active ∧ (p, k) ∈ s.pop ∧
      A.doc.mr.allows p.actor = true ∧ w.doc.mr.sat fz0 s.pop = true ∧
      s'.at i = some ({ w with digest := some (C.rep A w) }, if st = .draft then .checked else st) := by
  simp only [stepApi] at h
  cases hA : s.active with
  | none => simp [hA] at h
  | some A =>
    cases hi : s.at i with
    | none => simp [hA, hi] at h
    | some x =>
      obtain ⟨w, st⟩ := x
      simp only [hA, hi] at h
      by_cases hc : (st != Status.active && mayAsk s A.doc.mr p k && MetaRules.sat fz0 w.doc.mr s.pop) = true
      · rw [if_pos hc] at h; cases h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨hst, hm⟩, hsat⟩ := hc
        refine ⟨A, w, st, rfl, rfl, hst, (mayAsk_spec hm).1, (mayAsk_spec hm).2.2, hsat, ?_⟩
        have hl : i < s.vers.length := (List.getElem?_eq_some_iff.1 hi).1
        simp only [S.at, List.getElem?_set, hl, if_true]
        cases st <;> rfl
      · rw [if_neg hc] at h; cases h

/-- Rule: "an approval is a row of a principal present, bound to the digest, judged by the active rows" (brief law 4).
An approval z0 accepts: a checked or retired version with a stored digest `dg`; the principal present with the kind of
its token (a request cannot claim `person`: the audit's M13); L96b's `floorCheck` under the ACTIVE rows passes; no
earlier row of the same actor for this version and digest; and exactly that row is appended. -/
theorem approve_from_pop (C : Ctx) (s s' : S) (p : Principal) (k : Kind) (i : Nat)
    (h : stepApi ez0 C s (.approve p k i) = some s') :
    ∃ A v st dg, s.active = some A ∧ s.at i = some (v, st) ∧ (st = .checked ∨ st = .retired) ∧ v.digest = some dg ∧
      (p, k) ∈ s.pop ∧ okAppr A.doc.mr (C.cls A.doc v.doc) v ⟨i, p, k, dg⟩ = true ∧
      (∀ b ∈ s.apprs, ¬ (b.ver = i ∧ b.by_.actor = p.actor ∧ b.dg = dg)) ∧ s'.apprs = s.apprs ++ [⟨i, p, k, dg⟩] := by
  simp only [stepApi] at h
  cases hA : s.active with
  | none => simp [hA] at h
  | some A =>
    cases hi : s.at i with
    | none => simp [hA, hi] at h
    | some x =>
      obtain ⟨v, st⟩ := x
      simp only [hA, hi] at h
      cases hd : v.digest with
      | none => simp [hd] at h
      | some dg =>
        simp only [hd] at h
        split at h
        · rename_i hc; cases h
          simp only [ez0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hc
          obtain ⟨⟨⟨hst, hpop⟩, hok⟩, hu⟩ := hc
          refine ⟨A, v, st, dg, rfl, rfl, hst, hd, hpop, hok, fun b hb hb' => ?_, rfl⟩
          have := hu b hb; simp_all
        · cases h

/-- Rule: "the seed runs only on an empty head" (L96b `Kinds.seed_only_when_empty`, on the meta side; here on the
store). With a head, the operator's seed is refused. In z0 the seed's writes are `versionlife`'s create and
activation, marked as core's step by the declaration alone (18.46: `IsStep`, no row judges them). -/
theorem seed_refused_when_head_exists (C : Ctx) (s : S) (v : Ver) (hs : s.head ≠ none) :
    stepSys ez0 C s (.seed v) = none := by
  cases hh : s.head with
  | none => exact absurd hh hs
  | some _ => simp [stepSys, hh]

/-- Rule: "approvals are append-only rows" (brief, the store). No transaction of z0 removes or edits an approval
row: the rows before are a prefix of the rows after. -/
theorem approvals_append_only (C : Ctx) (s s' : S) (e : Ev) (h : step ez0 C s e = some s') : s.apprs <+: s'.apprs := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨s₁, h1, rfl⟩ := h
  change s.apprs <+: s₁.apprs
  cases e with
  | sys x =>
    cases x <;> simp only [stepSys] at h1 <;> (repeat' split at h1) <;>
      first | (cases h1; done) | (cases h1; exact List.prefix_refl _)
  | api a =>
    cases a <;> simp only [stepApi, activ] at h1 <;> (repeat' split at h1) <;>
      first | (cases h1; done) | (cases h1; exact List.prefix_refl _) | (cases h1; exact List.prefix_append _ _)

theorem lastH_snoc (p : Nat) (t : List Row) (r : Row) : lastH p (t ++ [r]) = r.hash := by
  induction t generalizing p with
  | nil => rfl
  | cons x t ih => exact ih x.hash

theorem chainOk_snoc (H : Nat → Core → Nat) (p : Nat) (t : List Row) (r : Row) :
    chainOk H p (t ++ [r]) = true ↔ chainOk H p t = true ∧ r.prev = lastH p t ∧ r.hash = H r.prev r.core := by
  induction t generalizing p with
  | nil =>
    simp only [List.nil_append, chainOk, lastH, Bool.and_true, Bool.and_eq_true, beq_iff_eq, true_and]
    constructor <;> rintro ⟨rfl, h2⟩ <;> exact ⟨rfl, h2⟩
  | cons x t ih =>
    simp only [List.cons_append, chainOk, Bool.and_eq_true, beq_iff_eq, lastH, ih]
    tauto

/-- Rule: "a removed, reordered or edited row is detected by the chain" (brief law 6). ASSUMED (World 7): `H` is
injective (collision resistant: every field of a row but the chain is in its `Core`) and no hash equals the genesis
`p`. Then two well-chained trails with the same last hash are equal: anchoring the last hash (the outbox event
`policy.activated` carries it) detects any change of any row. -/
theorem trail_tamper_evident (H : Nat → Core → Nat) (p : Nat)
    (hH : ∀ q c q' c', H q c = H q' c' → q = q' ∧ c = c') (hg : ∀ q c, H q c ≠ p) :
    ∀ (t t' : List Row), chainOk H p t = true → chainOk H p t' = true → lastH p t = lastH p t' → t = t' := by
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    intro t' _ h' he
    rcases List.eq_nil_or_concat t' with rfl | ⟨L, r, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at h' he; rw [lastH_snoc] at he
      exact absurd (he.trans ((chainOk_snoc H p L r).1 h').2.2).symm (hg _ _)
  | append_singleton t r ih =>
    intro t' h h' he
    rcases List.eq_nil_or_concat t' with rfl | ⟨L, r', rfl⟩
    · rw [lastH_snoc] at he
      exact absurd (((chainOk_snoc H p t r).1 h).2.2.symm.trans he) (hg _ _)
    · rw [List.concat_eq_append] at h' he; rw [lastH_snoc, lastH_snoc] at he
      obtain ⟨c1, p1, h1⟩ := (chainOk_snoc H p t r).1 h
      obtain ⟨c2, p2, h2⟩ := (chainOk_snoc H p L r').1 h'
      obtain ⟨hq, hc⟩ := hH _ _ _ _ (h1.symm.trans (he.trans h2))
      have hl := ih L c1 c2 (p1.symm.trans (hq.trans p2))
      subst hl
      obtain ⟨rc, rp, rh⟩ := r
      obtain ⟨rc', rp', rh'⟩ := r'
      simp_all

/-! ## Witnesses and controls (synthesis section 11: the operator seeds; Ana drafts; Mona approves; an AI activates) -/

def cat0 : Tables.Cat := ⟨fun _ => true, fun _ _ => true, fun _ => none, []⟩

/-- The report digest counts the tables of the active version and of the candidate (enough to tell the cases apart);
the class compares the rows; the hash is a sum (enough for the witnesses: collision resistance is World). -/
def C0 : Ctx := ⟨{}, cat0, 0, fun _ _ => false, 1, fun A v => 10 * A.tabs.length + v.tabs.length,
  fun A B => if A.rows = B.rows then .ordinary else .widens, fun p c => p + c.pos + c.ver + 1⟩

def tAllow : Tables.Table := ⟨0, [{ cells := [], eff := .allow }], false, .enforce⟩
def tDeny : Tables.Table := ⟨0, [{ cells := [], eff := .deny }], false, .enforce⟩

def ana : Principal := ⟨1, []⟩
def mona : Principal := ⟨2, []⟩
def lin : Principal := ⟨3, []⟩
/-- Ana's AI: actor 7 acting for Ana. -/
def ai : Principal := ⟨7, [1]⟩
def op : Principal := ⟨0, []⟩

def pop0 : Pop := [(ana, .person), (mona, .person), (lin, .person), (ai, .agent)]

/-- The seeded meta rows: `z0/policy-admin` with `widen`, `meta`, four-eyes on (L96b's `admin`). -/
def M1 : MetaRules := Kinds.admin 1 1 true

def ver (rows : List Bool) (M : MetaRules) (T : List Tables.Table) (sch : Nat := 1) : Ver := ⟨⟨rows, M⟩, T, sch, op, none⟩

def q0 : Tables.Req := ⟨fun _ => none, [], [], []⟩
def rq : Ev := .api (.req q0 (fun _ => none))

/-- What a run shows: the head, the kinds and actors of the trail, the answers. -/
def view (o : Option S) : Option (Option Nat × List TK × List (Option Nat) × List Bool) :=
  o.map fun s => (s.head, s.trail.map (·.core.kind), s.trail.map fun r => r.core.actor.map (·.1.actor), s.judged.map (·.2.2))

/-- The story: seed v0 (open), a request, Ana drafts v1 (closes everything), checks it, Mona approves, Ana's AI
activates it (an agent the meta rows allow; not a writer), a request; then a rollback: Ana re-checks v0 against the
CURRENT active, Lin approves, Mona activates, a request. -/
def story : List Ev :=
  [.sys (.seed (ver [false] M1 [tAllow])), rq, .api (.draft ana .person (ver [true] M1 [])), .api (.check ana .person 1),
   .api (.approve mona .person 1), .api (.activate ai .agent 1), rq,
   .api (.check ana .person 0), .api (.approve lin .person 0), .api (.activate mona .person 0), rq]

/-- Non-vacuity of every law above: the story runs in z0, the trail holds seed, activate (by the AI, actor 7, kind
agent), rollback (by Mona, a person), and the requests answer open, closed, open. -/
theorem story_runs : view (run ez0 C0 (s0 pop0) story) =
    some (some 0, [.seed, .activate, .rollback], [none, some 7, some 2], [true, false, true]) := by decide

/-- The trail records the activator's KIND: the AI as an agent, Mona as a person, the operator's seed as none. -/
theorem story_kinds : (run ez0 C0 (s0 pop0) story).map (fun s => s.trail.map fun r => r.core.actor.map (·.2)) =
    some [none, some .agent, some .person] := by decide

/-- Witness: with `need 2` (`policy-admin` `widen 2`), Mona alone cannot activate; with Lin it can. -/
theorem two_needed :
    view (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 2 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] (Kinds.admin 2 1 true) [])), .api (.check ana .person 1),
      .api (.approve mona .person 1), .api (.activate mona .person 1)]) = none ∧
    (view (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 2 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] (Kinds.admin 2 1 true) [])), .api (.check ana .person 1),
      .api (.approve mona .person 1), .api (.approve lin .person 1), .api (.activate mona .person 1)])).isSome := by
  decide

/-- Witness: the writer's approval never counts under four-eyes, and an AI's approval never counts (approve kept to
persons): Ana and her AI cannot approve Ana's draft. -/
theorem writer_and_ai_do_not_approve :
    (run ez0 C0 (s0 pop0) (story.take 4 ++ [.api (.approve ana .person 1)])).isNone ∧
    (run ez0 C0 (s0 pop0) (story.take 4 ++ [.api (.approve ai .agent 1)])).isNone := by decide

/-- The seed, a poll of the head, Ana's closing v1 activated by her AI, a request. -/
def polled : List Ev := [.sys (.seed (ver [false] M1 [tAllow])), .sys .poll] ++ (story.drop 2).take 4 ++ [rq]

/-- Control `polled_head_serves_old`: a request judged by a polled head after a revoking activation is judged by the
old version (answers open); z0 reads the head in the request's transaction (closed). -/
theorem polled_head_serves_old :
    (view (run { fresh := false } C0 (s0 pop0) polled)).map (·.2.2.2) = some [true] ∧
    (view (run ez0 C0 (s0 pop0) polled)).map (·.2.2.2) = some [false] := by decide

/-- Control `missing_head_open`: no head read as "no policy" opens; z0 closes. -/
theorem missing_head_open :
    (view (run { closedEmpty := false } C0 (s0 pop0) [rq])).map (·.2.2.2) = some [true] ∧
    (view (run ez0 C0 (s0 pop0) [rq])).map (·.2.2.2) = some [false] := by decide

/-- Control `schema_any`: a version of schema 3 on a binary of schema 1 answers by its tables; z0 closes. -/
theorem schema_any :
    (view (run { schemaWin := false } C0 (s0 pop0) [.sys (.seed (ver [false] M1 [tAllow] 3)), rq])).map (·.2.2.2) =
      some [true] ∧
    (view (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] M1 [tAllow] 3)), rq])).map (·.2.2.2) = some [false] := by
  decide

/-- The meta rows that let only Ana and Mona decide (one approval, no four-eyes), and those of Ana's draft, which let
everyone decide. -/
def Mab : MetaRules := { Kinds.admin 1 1 false with who := some [1, 2] }
def Mall : MetaRules := Kinds.admin 1 1 false

/-- Control `draft_authorizes_itself`: judged by the DRAFT's meta rows, Ana's AI (not allowed by the active rows)
approves... no: approve is kept to persons; Lin (not allowed by the active rows) approves and activates Ana's draft
that lets everyone decide. z0 judges by the active rows: refused. -/
theorem draft_authorizes_itself :
    (run { old := false } C0 (s0 pop0) [.sys (.seed (ver [false] Mab [tAllow])), .api (.draft ana .person (ver [true] Mall [])),
      .api (.check ana .person 1), .api (.approve lin .person 1), .api (.activate lin .person 1)]).isSome ∧
    (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] Mab [tAllow])), .api (.draft ana .person (ver [true] Mall [])),
      .api (.check ana .person 1), .api (.approve lin .person 1)]).isNone := by decide

/-- Control `zero_activators`: `need 0` without `max 1`: Ana's draft is activated with no approval at all. -/
theorem zero_activators :
    (run { floor1 := false } C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 0 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] M1 [])), .api (.check ana .person 1), .api (.activate ana .person 1)]).isSome ∧
    (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 0 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] M1 [])), .api (.check ana .person 1), .api (.activate ana .person 1)]).isNone := by
  decide

/-- Control `approval_twice_counted`: one person's two approvals counted as two (`need 2`). -/
theorem approval_twice_counted :
    (run { distinct := false } C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 2 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] M1 [])), .api (.check ana .person 1), .api (.approve mona .person 1),
      .api (.approve mona .person 1), .api (.activate mona .person 1)]).isSome ∧
    (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] (Kinds.admin 2 1 true) [tAllow])),
      .api (.draft ana .person (ver [true] M1 [])), .api (.check ana .person 1), .api (.approve mona .person 1),
      .api (.approve mona .person 1)]).isNone := by decide

/-- A run where the active version changes after v1 was checked: v1 (one table) and v2 (two tables) are drafted and
checked against v0; v2 is activated; v1's stored report is now stale (the re-check against v2 differs). -/
def stale : List Ev :=
  [.sys (.seed (ver [false] M1 [tAllow])), .api (.draft ana .person (ver [true] M1 [tAllow])),
   .api (.draft ana .person (ver [true] M1 [tAllow, tAllow])), .api (.check ana .person 1), .api (.check ana .person 2),
   .api (.approve mona .person 1), .api (.approve mona .person 2), .api (.activate mona .person 2)]

/-- Control `unbound_confirmation` (and `pointer_jump_rollback`): without the re-check, v1 is activated on a report
made against a version no longer active; z0 re-runs the check: refused. -/
theorem unbound_confirmation :
    (run { recheck := false } C0 (s0 pop0) (stale ++ [.api (.activate mona .person 1)])).isSome ∧
    (run ez0 C0 (s0 pop0) stale).isSome ∧ (run ez0 C0 (s0 pop0) (stale ++ [.api (.activate mona .person 1)])).isNone := by
  decide

/-- Control `approval_unbound`: v1 is re-checked against the CURRENT active v2 (a new digest); Mona's approval of
v1's OLD report still counts without the binding; z0 counts only approvals of the digest stored: refused. -/
theorem approval_unbound :
    (run { bind := false } C0 (s0 pop0) (stale ++ [.api (.check ana .person 1), .api (.activate lin .person 1)])).isSome ∧
    (run ez0 C0 (s0 pop0) (stale ++ [.api (.check ana .person 1)])).isSome ∧
    (run ez0 C0 (s0 pop0) (stale ++ [.api (.check ana .person 1), .api (.activate lin .person 1)])).isNone := by decide

/-- Control `first_caller_admin`: with a first-caller path, Ana drafts on an empty install and activates herself. -/
theorem first_caller_admin :
    (view (run { firstCaller := true } C0 (s0 pop0) [.api (.draft ana .person (ver [false] M1 [tAllow])),
      .api (.activate ana .person 0)])).map (·.1) = some (some 0) ∧
    (run ez0 C0 (s0 pop0) [.api (.draft ana .person (ver [false] M1 [tAllow]))]).isNone := by decide

/-- Control `break_glass_as_row`: break-glass reachable from the API: Ana's AI moves the head back with no approval. -/
theorem break_glass_as_row :
    (view (run { bgApi := true } C0 (s0 pop0) (story.take 6 ++ [.api (.breakGlass ai .agent 0)]))).map (·.1) =
      some (some 0) ∧
    (run ez0 C0 (s0 pop0) (story.take 6 ++ [.api (.breakGlass ai .agent 0)])).isNone := by decide

/-- Control `head_without_trail`: a head move without its row: the head names v1, the trail names nothing. -/
theorem head_without_trail :
    (run { trail := false } C0 (s0 pop0) (story.take 6)).map (fun s => (s.head, (s.trail.getLast?).map (·.core.ver))) =
      some (some 1, none) := by decide

/-- Control `edit_checked`: an edit of a CHECKED version after its approval (same report: a deny table for an allow
table) is activated, so what was approved is not what runs; z0 refuses the edit. -/
theorem edit_checked :
    (view (run { freeze := false } C0 (s0 pop0) [.sys (.seed (ver [false] M1 [tAllow])),
      .api (.draft ana .person (ver [true] M1 [tDeny])), .api (.check ana .person 1), .api (.approve mona .person 1),
      .api (.edit ana .person 1 (ver [true] M1 [tAllow])), .api (.activate mona .person 1), rq])).map (·.2.2.2) =
      some [true] ∧
    (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] M1 [tAllow])),
      .api (.draft ana .person (ver [true] M1 [tDeny])), .api (.check ana .person 1), .api (.approve mona .person 1),
      .api (.edit ana .person 1 (ver [true] M1 [tAllow]))]).isNone := by decide

/-- Ana, Mona and Ana's AI: v1 approved by Mona and activated; v2 approved by Mona and activated; v1 re-checked
against v2 for a rollback (the audit's P1 run). -/
def pop2 : Pop := [(ana, .person), (mona, .person), (ai, .agent)]

def rb : List Ev :=
  [.sys (.seed (ver [false] M1 [tAllow])), .api (.draft ana .person (ver [true] M1 [tAllow, tAllow])),
   .api (.check ana .person 1), .api (.approve mona .person 1), .api (.activate mona .person 1),
   .api (.draft ana .person (ver [false] M1 [tAllow, tAllow, tAllow])), .api (.check ana .person 2),
   .api (.approve mona .person 2), .api (.activate mona .person 2), .api (.check ana .person 1)]

/-- Witness (audit P1 fixed): in a company of two persons, the rollback to v1 after its re-check happens: Mona's old
approval no longer counts (stale digest), she approves the new digest, and activates. -/
theorem rollback_two_persons :
    (run ez0 C0 (s0 pop2) (rb ++ [.api (.activate mona .person 1)])).isNone ∧
    (view (run ez0 C0 (s0 pop2) (rb ++ [.api (.approve mona .person 1), .api (.activate mona .person 1)]))).map
      (·.2.1) = some [.seed, .activate, .activate, .rollback] := by decide

/-- Witness (audit M15): Mona cannot edit Ana's draft. -/
theorem edit_by_non_writer_refused :
    (run ez0 C0 (s0 pop0) [.sys (.seed (ver [false] M1 [tAllow])), .api (.draft ana .person (ver [true] M1 [tDeny])),
      .api (.edit mona .person 1 (ver [true] M1 [tAllow]))]).isNone := by decide

/-- Witness (audit round 2, N4): the rows carry the digests the checks stored: none for the seed, 10 for v1 checked
against v0, 1 for v0 re-checked against v1. A row whose digest is dropped fails it. -/
theorem story_digests : (run ez0 C0 (s0 pop0) story).map (fun s => s.trail.map (·.core.dg)) =
    some [none, some 10, some 1] := by decide

/-- Witness (audit round 2, record 5): a company of one (`policy-admin` with `widen 1`, no four-eyes) rolls back alone
after a re-check. -/
theorem rollback_company_of_one :
    (view (run ez0 C0 (s0 [(ana, .person)]) [.sys (.seed (ver [false] (Kinds.admin 1 1 false) [tAllow])),
      .api (.draft ana .person (ver [true] (Kinds.admin 1 1 false) [])), .api (.check ana .person 1),
      .api (.approve ana .person 1), .api (.activate ana .person 1), .api (.check ana .person 0),
      .api (.approve ana .person 0), .api (.activate ana .person 0)])).map (·.2.1) =
      some [.seed, .activate, .rollback] := by decide

end Z0laws.Engine

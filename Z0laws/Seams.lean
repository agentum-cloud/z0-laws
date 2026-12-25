import Mathlib.Tactic

/-!
# Seams: the write path under an ERP (round table 23)

Four seams of the core write path, found by building a sales module on z0 (docs/round-table-23/synthesis.md, "The
seams found" 1, 3, 4, 5; frappe.md, slice.md, data.md, v1split.md), and the stamp order inside a `/batch`.

Model and laws, one section each.
* `generated_read_back`. One record: its version, its stored body, and the log of every observation a client made
  of it (the answer of a write, a GET), each a pair (ETag version, body). A write builds a body from the stored one
  (`w`), the database's BEFORE trigger `trig` sets the generated columns (a number, a total), and z0 answers the row
  the database returned (`RETURNING`) at the new version. `touch` is a change made around z0 (a trigger of another
  table, an operator's SQL) and bumps the version (the world's duty). Law: in every run, two observations with one
  version show one body (the ETag names one body), and a write's answer is the stored row. Controls:
  `answer_without_returning` (z0 answers the body it built: the 200 has `number` empty at version 1, a GET at
  version 1 shows the number; slice.md's measurement), `touch_without_bump` (a trigger that changes a declared column
  without bumping the version: one ETag, two bodies; the documentation line of data.md).
* `writer_within_scope`. A write runs its guards (the actor's scope, the Rule with `Request.Via`, the Hook, the
  Strict move), then is applied, then the writes its Hook or move asks through the Writer run through the same
  engine, as the same actor, with `Via` naming the parent write, one level deeper; past the depth cap the engine
  refuses, and any refusal refuses the whole (the transaction rolls back: `Option`). Law: every write of a committed
  log, outer or inner, passed every guard for the request's actor in the state it was applied to; the inner ones
  carry their parent in `Via`. `reentry_refused`: a Hook that writes itself again is refused at every depth (no
  loop, nothing committed). Control: `ignore_permissions_writes` (an inner write that skips the guards, Frappe's
  `ignore_permissions`: a clerk without the ledger scope posts to the ledger). Non-vacuity: `submit_posts` (a clerk
  with both scopes submits an invoice and posts its entry via the submit; the same entry written directly is refused
  by the ledger's Rule "only via a submit"). Both laws hold by construction: `writer_within_scope` because `exec`
  runs the same guard on every write it applies, outer or inner, and `reentry_refused` because of the depth cap. They
  are kept as the specification the Go's Writer must follow (no `ignore_permissions` path, a cap on the depth), and
  the control shows what the construction rules out.
* `part_bumps_parent` and `approval_binds_aggregate`. Orders (version, body) and lines (parent, body, live). With
  the edge option `Part()` every write, create or delete of a line bumps its order's version in the same step. Law:
  a step never lowers a version, bumps the parent of the line it writes, and leaves an order's aggregate (its body
  and its lines) unchanged whenever its version is unchanged; so through any writes, an approval whose If-Match is the
  order's version at the preview approves exactly the aggregate previewed. Control: `line_write_keeps_version`
  (without `Part()`: a line edited after the preview, the order's version unchanged, the approval with the old
  If-Match passes on a changed aggregate; threats.md finding 3c). Non-vacuity: `bound_approval_passes` (a line of
  another order written after the preview; the approval with the old If-Match passes).
* `retry_budget_terminates`. A write retried on 40001 within a time budget: each attempt takes at least one unit of
  time, a conflict reruns, a commit stops; each attempt keys its Idempotency-Key window with `key at start` (the
  request instant and the attempt's start). The loop has fuel (Lean needs it); `loop_fuel` shows the answer stops
  depending on it once the fuel is at least the time units left, so the runner `retry` gives it exactly that, and
  only the deadline answers contention (with less fuel, fuel can answer it first: the audit's W5). Law: every
  attempt starts inside the budget, there are at most as many attempts as time units in it, the run either commits
  exactly once (its last attempt, and no attempt before it committed) or answers contention having committed none;
  each attempt keys `key at start`, so with z0's key (`fun at _ => win at`, the window of `Request.At`) every rerun
  keys one window. Controls, through the SAME loop: `count_loop_overruns` (ten attempts by count, each slow, start
  past the deadline, while the timed loop does not), `now_window_differs` (with the key read from the attempt's
  start, two reruns of one request key two windows; with z0's key, one). The model has no 40P01 (it is a second
  conflict outcome and behaves as 40001), no once-only retry on 23505 and 23P01, and no ambiguous commit (a commit
  whose answer is lost); none is claimed.
* `batch_stamps`. `/batch` item `i` is stamped `At + i` microseconds: the stamps are strictly increasing in the item
  order and the stamp equals `At` for item 0 only. Control: `same_stamp_batch` (every item stamped `At`: items 0 and
  1 share a stamp, so ordering by stamp cannot tell them apart and the stamp is not strictly monotone).

What these laws do NOT say: that z0's store issues `RETURNING` (the Go; a test with a trigger that numbers); that a
trigger outside z0 bumps the version (`touch` assumes it; the control shows the cost); what the Hook may write
(the target's own Rule decides; this law only says it is asked); the depth cap's value; that a rollback undoes the
effects outside the database (the outbox is written in the transaction: `Outbox`); anything about a line moved to
another order (the model's lines never change parent: `Part()` implies the edge is Immutable, or the move bumps
both); how long the budget is (2 s, or the deadline: slice.md) or that it removes the 409s (a measurement, not a
law); that an aborted attempt left nothing (SERIALIZABLE's rollback); the batch's own atomicity; anything about a later request's `At`
(item `i` at `At + i` µs can equal or pass it, so stamps order a batch, not requests).

The world the Go must make true: inserts and updates answer from `RETURNING` and the idempotent replay stores that
answer; every change of a declared column bumps the version; the Writer writes through the engine with the
request's actor, its depth is capped, and a refused inner write fails the outer one; `Part()` bumps the parent in the
same transaction as the line write, the delete and the create; an attempt is a fresh transaction that commits or
leaves nothing; a rerun happens only on a SQLSTATE the server reported, never on an unknown commit outcome (a lost
connection after COMMIT is answered, not retried); `Request.At` is fixed once per request and every rerun keys its window on it; a batch item `i` is
stamped `At + i` µs and nothing else stamps with `At` alone.
-/

namespace Z0laws.Seams

/-! ## `generated_read_back` -/

section ReadBack

variable {B : Type}

structure Rd (B : Type) where
  ver : Nat
  body : B
  log : List (Nat × B)

inductive Ev (B : Type)
  | write (w : B → B)
  | get
  | touch (f : B → B)

/-- One event; `ret`: the write answers the stored row; `bump`: a change around z0 bumps the version. -/
def stepRd (ret bump : Bool) (trig : B → B) (s : Rd B) : Ev B → Rd B
  | .write w => ⟨s.ver + 1, trig (w s.body), (s.ver + 1, if ret then trig (w s.body) else w s.body) :: s.log⟩
  | .get => ⟨s.ver, s.body, (s.ver, s.body) :: s.log⟩
  | .touch f => ⟨if bump then s.ver + 1 else s.ver, f s.body, s.log⟩

def runRd (ret bump : Bool) (trig : B → B) (s : Rd B) (es : List (Ev B)) : Rd B := es.foldl (stepRd ret bump trig) s

structure RdInv (s : Rd B) : Prop where
  now : ∀ o ∈ s.log, o.1 < s.ver ∨ (o.1 = s.ver ∧ o.2 = s.body)
  one : ∀ o ∈ s.log, ∀ o' ∈ s.log, o.1 = o'.1 → o.2 = o'.2

theorem rdInv_step (trig : B → B) (s : Rd B) (h : RdInv s) (e : Ev B) : RdInv (stepRd true true trig s e) := by
  cases e with
  | write w =>
    constructor
    · intro o ho
      simp only [stepRd, List.mem_cons, ite_true] at ho ⊢
      rcases ho with rfl | ho
      · exact .inr ⟨rfl, rfl⟩
      · rcases h.now o ho with h1 | h1 <;> left <;> omega
    · intro o ho o' ho' he
      simp only [stepRd, List.mem_cons, ite_true] at ho ho'
      have lt : ∀ x ∈ s.log, x.1 < s.ver + 1 := fun x hx => by rcases h.now x hx with h1 | h1 <;> omega
      rcases ho with rfl | ho <;> rcases ho' with rfl | ho'
      · rfl
      · have := lt o' ho'; simp at he; omega
      · have := lt o ho; simp at he; omega
      · exact h.one o ho o' ho' he
  | get =>
    have key : ∀ x ∈ s.log, x.1 = s.ver → x.2 = s.body := fun x hx he => by
      rcases h.now x hx with h1 | h1
      · omega
      · exact h1.2
    constructor
    · intro o ho
      simp only [stepRd, List.mem_cons] at ho ⊢
      rcases ho with rfl | ho
      · exact .inr ⟨rfl, rfl⟩
      · exact h.now o ho
    · intro o ho o' ho' he
      simp only [stepRd, List.mem_cons] at ho ho'
      rcases ho with rfl | ho <;> rcases ho' with rfl | ho'
      · rfl
      · exact (key o' ho' he.symm).symm
      · exact key o ho he
      · exact h.one o ho o' ho' he
  | touch f =>
    constructor
    · intro o ho
      simp only [stepRd, ite_true] at ho ⊢
      rcases h.now o ho with h1 | h1 <;> left <;> omega
    · exact h.one

/-- Rule: "what a write answers equals what the database stored: the ETag names one body". In every run, two
observations with one version show one body; a write answers the stored row at its new version. -/
theorem generated_read_back (trig : B → B) :
    (∀ (es : List (Ev B)) (b : B), ∀ o ∈ (runRd true true trig ⟨0, b, []⟩ es).log,
      ∀ o' ∈ (runRd true true trig ⟨0, b, []⟩ es).log, o.1 = o'.1 → o.2 = o'.2) ∧
    (∀ (s : Rd B) (w : B → B), (stepRd true true trig s (.write w)).log.head? =
      some ((stepRd true true trig s (.write w)).ver, (stepRd true true trig s (.write w)).body)) := by
  refine ⟨fun es b => ?_, fun s w => by simp [stepRd]⟩
  have : ∀ (es : List (Ev B)) (s : Rd B), RdInv s → RdInv (runRd true true trig s es) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e es ih => intro s h; exact ih _ (rdInv_step trig s h e)
  exact (this es _ ⟨by simp, by simp⟩).one

/-- A sales order: (amount, number); the trigger numbers it. -/
def numberIt : Nat × Nat → Nat × Nat := fun b => (b.1, 42)

/-- Control (`RETURNING`): "answered from the body z0 built, the write shows number 0 at version 1, the GET at
version 1 shows 42". -/
theorem answer_without_returning :
    (runRd false true numberIt ⟨0, (0, 0), []⟩ [.write fun b => (900, b.2), .get]).log = [(1, (900, 42)), (1, (900, 0))] := by
  decide

/-- Control (the version bump): "a trigger that changes the amount without bumping: two GETs at version 1 show two
bodies". -/
theorem touch_without_bump :
    (runRd true false numberIt ⟨0, (0, 0), []⟩ [.write fun b => (900, b.2), .touch fun b => (1, b.2), .get]).log =
      [(1, (1, 42)), (1, (900, 42))] := by
  decide

end ReadBack

/-! ## `writer_within_scope` -/

section Writer

variable {St W : Type}

abbrev Actor := Nat
/-- The log of applied writes: their `Via`, the state each was applied to, the write. -/
abbrev Log (St W : Type) := List (Option W × St × W)

/-- The engine's guards and effects. -/
structure Cfg (St W : Type) where
  scope : Actor → W → Bool
  rule : Actor → Option W → St → W → Bool
  hook : St → W → Bool
  strict : St → W → Bool
  apply : St → W → St
  inner : St → W → List W

def Cfg.ok (c : Cfg St W) (a : Actor) (via : Option W) (s : St) (w : W) : Bool :=
  c.scope a w && c.rule a via s w && c.hook s w && c.strict s w

/-- Run the inner writes one after the other with `f`, failing at the first refusal. -/
def goAll (f : St → W → Option (St × Log St W)) : St → List W → Option (St × Log St W)
  | s, [] => some (s, [])
  | s, w :: ws => match f s w with
    | none => none
    | some (s1, l1) => (goAll f s1 ws).map fun p => (p.1, l1 ++ p.2)

/-- The engine: guards, apply, then the inner writes as the same actor, one level deeper, `Via` the parent. -/
def exec (c : Cfg St W) : Nat → Actor → Option W → St → W → Option (St × Log St W)
  | 0, _, _, _, _ => none
  | n + 1, a, via, s, w =>
    if c.ok a via s w then
      (goAll (exec c n a (some w)) (c.apply s w) (c.inner s w)).map fun p => (p.1, (via, s, w) :: p.2)
    else none

theorem goAll_ok (P : Option W × St × W → Prop) (f : St → W → Option (St × Log St W))
    (hf : ∀ s w s' l, f s w = some (s', l) → ∀ e ∈ l, P e) :
    ∀ ws s s' l, goAll f s ws = some (s', l) → ∀ e ∈ l, P e := by
  intro ws
  induction ws with
  | nil => intro s s' l h; simp only [goAll, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | cons w ws ih =>
    intro s s' l h e he
    simp only [goAll] at h
    cases h1 : f s w with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨s1, l1⟩ := p
      simp only [h1, Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he2⟩ := h
      simp only [Prod.mk.injEq] at he2
      rw [← he2.2] at he
      rcases List.mem_append.1 he with he | he
      · exact hf s w s1 l1 h1 e he
      · exact ih s1 s2 l2 h2 e he

/-- Rule: "an inner write through the engine as the same actor never exceeds the actor's scope and keeps every
guard: Hook, Rule, Strict moves". Every write of a committed log passed the actor's scope, the Rule (with its
`Via`), the Hook and the Strict move in the state it was applied to. -/
theorem writer_within_scope (c : Cfg St W) (n : Nat) (a : Actor) (via : Option W) (s s' : St) (w : W)
    (l : Log St W) (h : exec c n a via s w = some (s', l)) :
    ∀ e ∈ l, c.scope a e.2.2 = true ∧ c.rule a e.1 e.2.1 e.2.2 = true ∧ c.hook e.2.1 e.2.2 = true ∧
      c.strict e.2.1 e.2.2 = true := by
  induction n generalizing via s s' w l with
  | zero => simp [exec] at h
  | succ n ih =>
    simp only [exec] at h
    split at h
    · rename_i hok
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he
      rw [← he.2]
      intro e he'
      rcases List.mem_cons.1 he' with rfl | he'
      · simp only [Cfg.ok, Bool.and_eq_true] at hok
        exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
      · exact goAll_ok _ _ (fun s1 w1 s1' l1 h1 => ih (some w) s1 s1' w1 l1 h1) _ _ _ _ h2 e he'
    · cases h

/-- Rule: "no re-entrancy loop": a write whose Hook writes itself again is refused at every depth, so nothing is
committed. -/
theorem reentry_refused (c : Cfg St W) (hin : ∀ s w, c.inner s w = [w]) (n : Nat) (a : Actor) (via : Option W)
    (s : St) (w : W) : exec c n a via s w = none := by
  induction n generalizing via s with
  | zero => rfl
  | succ n ih =>
    simp only [exec]
    split
    · simp [hin, goAll, ih]
    · rfl

/-- Writes: 0 submits an invoice, 1 posts a ledger entry; the state counts writes. The clerk 1 holds both scopes,
clerk 2 only the invoice's. The ledger's Rule: "only via a submit". -/
def shop : Cfg Nat Nat where
  scope a w := decide (w = 0) || decide (a = 1)
  rule _ via _ w := decide (w ≠ 1) || decide (via = some 0)
  hook _ _ := true
  strict _ _ := true
  apply s _ := s + 1
  inner _ w := if w = 0 then [1] else []

/-- Non-vacuity: clerk 1 submits and posts via the submit; the same post written directly is refused. -/
theorem submit_posts :
    exec shop 3 1 none 0 0 = some (2, [(none, 0, 0), (some 0, 1, 1)]) ∧ exec shop 3 1 none 0 1 = none := by
  decide

/-- An engine whose inner writes skip the guards (`ignore_permissions`). -/
def execIgnore (c : Cfg St W) (a : Actor) (via : Option W) (s : St) (w : W) : Option (St × Log St W) :=
  if c.ok a via s w then
    some ((c.inner s w).foldl c.apply (c.apply s w), (via, s, w) :: (c.inner s w).map fun x => (some w, s, x))
  else none

/-- Control (the inner write keeps the guards): "with `ignore_permissions`, clerk 2, who holds no ledger scope,
posts to the ledger through a submit; through the engine the submit is refused". -/
theorem ignore_permissions_writes :
    (execIgnore shop 2 none 0 0).map (·.2.map (·.2.2)) = some [0, 1] ∧ shop.scope 2 1 = false ∧
      exec shop 3 2 none 0 0 = none := by
  decide

end Writer

/-! ## `part_bumps_parent` and `approval_binds_aggregate` -/

section Part

structure Line where
  parent : Nat
  body : Nat
  live : Bool
deriving DecidableEq

structure Doc where
  orders : Nat → Nat × Nat
  lines : List Line

inductive Op
  | editOrder (o b : Nat)
  | addLine (o b : Nat)
  | editLine (i b : Nat)
  | delLine (i : Nat)

def upd (f : Nat → Nat × Nat) (i : Nat) (v : Nat × Nat) : Nat → Nat × Nat := fun j => if j = i then v else f j

def bump (part : Bool) (d : Doc) (o : Nat) : Doc :=
  if part then { d with orders := upd d.orders o ((d.orders o).1 + 1, (d.orders o).2) } else d

/-- One write; `part`: a line write bumps its order (the edge option `Part()`). -/
def stepD (part : Bool) (d : Doc) : Op → Doc
  | .editOrder o b => { d with orders := upd d.orders o ((d.orders o).1 + 1, b) }
  | .addLine o b => bump part { d with lines := d.lines ++ [⟨o, b, true⟩] } o
  | .editLine i b => match d.lines[i]? with
    | some l => bump part { d with lines := d.lines.set i { l with body := b } } l.parent
    | none => d
  | .delLine i => match d.lines[i]? with
    | some l => bump part { d with lines := d.lines.set i { l with live := false } } l.parent
    | none => d

def runD (part : Bool) (d : Doc) (ops : List Op) : Doc := ops.foldl (stepD part) d

def ver (d : Doc) (o : Nat) : Nat := (d.orders o).1

/-- The aggregate of order `o`: its body and its lines. -/
def agg (d : Doc) (o : Nat) : Nat × List (Nat × Bool) :=
  ((d.orders o).2, (d.lines.filter fun l => decide (l.parent = o)).map fun l => (l.body, l.live))

theorem filter_set_other (ls : List Line) (i o : Nat) (l l' : Line) (hi : ls[i]? = some l) (hp : l'.parent = l.parent)
    (ho : l.parent ≠ o) :
    (ls.set i l').filter (fun x => decide (x.parent = o)) = ls.filter fun x => decide (x.parent = o) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [hp, ho]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp [List.filter_cons, ih i hi]

theorem bump_ver (d : Doc) (o p : Nat) : ver (bump true d p) o = if o = p then ver d o + 1 else ver d o := by
  by_cases h : o = p <;> simp [bump, ver, upd, h]

theorem step_part (d : Doc) (op : Op) (o : Nat) :
    ver d o ≤ ver (stepD true d op) o ∧ (ver (stepD true d op) o = ver d o → agg (stepD true d op) o = agg d o) := by
  cases op with
  | editOrder o' b =>
    by_cases h : o = o'
    · subst h; simp [stepD, ver, upd]
    · simp [stepD, ver, agg, upd, h]
  | addLine o' b =>
    simp only [stepD]
    rw [bump_ver]
    by_cases h : o = o'
    · subst h; simp [ver]
    · simp only [h, ite_false]
      refine ⟨le_of_eq rfl, fun _ => ?_⟩
      simp [agg, bump, upd, h, Ne.symm h]
  | editLine i b =>
    simp only [stepD]
    cases hi : d.lines[i]? with
    | none => simp
    | some l =>
      simp only
      rw [bump_ver]
      by_cases h : o = l.parent
      · simp [h, ver]
      · simp only [h, ite_false]
        refine ⟨le_of_eq rfl, fun _ => ?_⟩
        have hf := filter_set_other d.lines i o l { l with body := b } hi rfl (Ne.symm h)
        simp only [agg, bump, upd, ite_true, h, ite_false]
        rw [hf]
  | delLine i =>
    simp only [stepD]
    cases hi : d.lines[i]? with
    | none => simp
    | some l =>
      simp only
      rw [bump_ver]
      by_cases h : o = l.parent
      · simp [h, ver]
      · simp only [h, ite_false]
        refine ⟨le_of_eq rfl, fun _ => ?_⟩
        have hf := filter_set_other d.lines i o l { l with live := false } hi rfl (Ne.symm h)
        simp only [agg, bump, upd, ite_true, h, ite_false]
        rw [hf]

/-- Rule: "a write or delete of a line bumps the parent's version in the same transaction": the line's order is
bumped; no version falls; an order whose version did not move kept its aggregate. -/
theorem part_bumps_parent (d : Doc) (op : Op) (o : Nat) :
    (ver d o ≤ ver (stepD true d op) o) ∧
    (ver (stepD true d op) o = ver d o → agg (stepD true d op) o = agg d o) ∧
    (∀ i b l, d.lines[i]? = some l → ver (stepD true d (.editLine i b)) l.parent = ver d l.parent + 1 ∧
      ver (stepD true d (.delLine i)) l.parent = ver d l.parent + 1) ∧
    (∀ b, ver (stepD true d (.addLine o b)) o = ver d o + 1) := by
  refine ⟨(step_part d op o).1, (step_part d op o).2, fun i b l hi => ?_, fun b => ?_⟩
  · simp [stepD, hi, ver, bump, upd]
  · simp [stepD, ver, bump, upd]

/-- The approval of order `o` with If-Match `v`. -/
def approveIf (d : Doc) (o v : Nat) : Option Doc :=
  if ver d o = v then some (stepD true d (.editOrder o 1)) else none

/-- Rule: "an approval is bound to the aggregate version of the order and its lines": through any writes, an
approval whose If-Match is the order's version at the preview succeeds only if the order and every line of it are
as previewed. -/
theorem approval_binds_aggregate (d : Doc) (ops : List Op) (o : Nat) :
    (ver d o ≤ ver (runD true d ops) o ∧ (ver (runD true d ops) o = ver d o → agg (runD true d ops) o = agg d o)) ∧
    (∀ d', approveIf (runD true d ops) o (ver d o) = some d' → agg (runD true d ops) o = agg d o) := by
  have key : ∀ (ops : List Op) (d : Doc), ver d o ≤ ver (runD true d ops) o ∧
      (ver (runD true d ops) o = ver d o → agg (runD true d ops) o = agg d o) := by
    intro ops
    induction ops with
    | nil => intro d; simp [runD]
    | cons op ops ih =>
      intro d
      obtain ⟨h1, h2⟩ := step_part d op o
      obtain ⟨h3, h4⟩ := ih (stepD true d op)
      simp only [runD, List.foldl_cons] at h3 h4 ⊢
      refine ⟨le_trans h1 h3, fun he => ?_⟩
      rw [h4 (by omega), h2 (by omega)]
  refine ⟨key ops d, fun d' h => ?_⟩
  unfold approveIf at h
  split at h
  · exact (key ops d).2 (by assumption)
  · cases h

def doc0 : Doc := ⟨fun _ => (3, 900), [⟨0, 10, true⟩]⟩

/-- Control (`Part()`): "without it, a line of order 0 edited after the preview keeps the order at version 3; the
approval with If-Match 3 passes on an aggregate that changed". -/
theorem line_write_keeps_version :
    ver (runD false doc0 [.editLine 0 99]) 0 = 3 ∧ agg (runD false doc0 [.editLine 0 99]) 0 ≠ agg doc0 0 ∧
      ver (runD true doc0 [.editLine 0 99]) 0 = 4 := by
  decide

/-- Non-vacuity: a line of order 1 is added after the preview of order 0; order 0 keeps version 3 and the approval
with If-Match 3 passes on the aggregate previewed. -/
theorem bound_approval_passes :
    (∃ d', approveIf (runD true doc0 [.addLine 1 5]) 0 3 = some d') ∧
      agg (runD true doc0 [.addLine 1 5]) 0 = agg doc0 0 := by
  refine ⟨⟨_, rfl⟩, by decide⟩

end Part

/-! ## `retry_budget_terminates` -/

section Retry

inductive Outcome
  | commit | conflict
deriving DecidableEq

inductive Res
  | committed (at_ : Nat)
  | contention
deriving DecidableEq

/-- The retry loop: attempt at `t` (taking `dur t + 1`), until a commit or the deadline `dl`; each attempt records
its start and the Idempotency-Key window it keys, `key at_ t`. -/
def loop (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ : Nat) :
    Nat → Nat → Res × List (Nat × Nat)
  | 0, _ => (.contention, [])
  | f + 1, t =>
    if dl ≤ t then (.contention, [])
    else match att t with
      | .commit => (.committed t, [(t, key at_ t)])
      | .conflict =>
        let p := loop att dur dl key at_ f (t + dur t + 1)
        (p.1, (t, key at_ t) :: p.2)

/-- The runner: fuel equal to the time units left. -/
def retry (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ t : Nat) :
    Res × List (Nat × Nat) :=
  loop att dur dl key at_ (dl - t) t

/-- With at least the time units left as fuel, the answer does not depend on the fuel. -/
theorem loop_fuel (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ : Nat) :
    ∀ f f' t, dl - t ≤ f → dl - t ≤ f' → loop att dur dl key at_ f t = loop att dur dl key at_ f' t := by
  intro f
  induction f with
  | zero =>
    intro f' t h _
    cases f' with
    | zero => rfl
    | succ f' => simp [loop, show dl ≤ t by omega]
  | succ f ih =>
    intro f' t h h'
    cases f' with
    | zero => simp [loop, show dl ≤ t by omega]
    | succ f' =>
      simp only [loop]
      split
      · rfl
      · cases att t with
        | commit => rfl
        | conflict => rw [ih f' _ (by omega) (by omega)]

/-- Rule: "a write retried on 40001 within a time budget either commits once or answers contention, never commits
twice, and the Idempotency-Key window is the same on every rerun". From instant `t` with deadline `dl`: every
attempt starts in `[t, dl)`; there are at most `dl - t` attempts; the result commits at an attempt that committed and
no other attempt committed, or is contention with no attempt committed; every attempt keys `key at_` of its start;
with z0's key every attempt keys the window of `At`; the runner's answer is the answer of any larger fuel. -/
theorem retry_budget_terminates (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat)
    (at_ : Nat) :
    (∀ f t, let p := loop att dur dl key at_ f t
      (∀ x ∈ p.2, t ≤ x.1 ∧ x.1 < dl) ∧ p.2.length ≤ dl - t ∧
      (p.2.filter fun x => decide (att x.1 = .commit)).length = (if p.1 = .contention then 0 else 1) ∧
      (∀ c, p.1 = .committed c → (c, key at_ c) ∈ p.2 ∧ att c = .commit) ∧
      (∀ x ∈ p.2, x.2 = key at_ x.1)) ∧
    (∀ (win : Nat → Nat) t, ∀ x ∈ (retry att dur dl (fun a _ => win a) at_ t).2, x.2 = win at_) ∧
    (∀ t f, dl - t ≤ f → loop att dur dl key at_ f t = retry att dur dl key at_ t) := by
  have main : ∀ (key : Nat → Nat → Nat) f t, let p := loop att dur dl key at_ f t
      (∀ x ∈ p.2, t ≤ x.1 ∧ x.1 < dl) ∧ p.2.length ≤ dl - t ∧
      (p.2.filter fun x => decide (att x.1 = .commit)).length = (if p.1 = .contention then 0 else 1) ∧
      (∀ c, p.1 = .committed c → (c, key at_ c) ∈ p.2 ∧ att c = .commit) ∧
      (∀ x ∈ p.2, x.2 = key at_ x.1) := by
    intro key f
    induction f with
    | zero => intro t; simp [loop]
    | succ f ih =>
      intro t
      simp only [loop]
      split
      · simp
      · rename_i hdl
        cases ha : att t with
        | commit => simp [ha]; omega
        | conflict =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih (t + dur t + 1)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨le_rfl, by omega⟩
            · have := h1 x hx; omega
          · simp only [List.length_cons]; omega
          · simp only [List.filter_cons, ha]; simpa using h3
          · intro c hc
            obtain ⟨m, hm⟩ := h4 c hc
            exact ⟨List.mem_cons_of_mem _ m, hm⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · rfl
            · exact h5 x hx
  exact ⟨main key, fun win t x hx => (main _ _ t).2.2.2.2 x hx,
    fun t f h => loop_fuel att dur dl key at_ f (dl - t) t h le_rfl⟩

/-- z0's key: the window (hours of 100) of the request instant. -/
def zkey (a _ : Nat) : Nat := a / 100
/-- The control's key: the window of the attempt's start. -/
def nowKey (_ t : Nat) : Nat := t / 100

/-- Non-vacuity: two conflicts then a commit, inside a budget of 10. -/
theorem retry_commits_once :
    retry (fun t => if t < 4 then .conflict else .commit) (fun _ => 1) 10 zkey 7 0 =
      (.committed 4, [(0, 0), (2, 0), (4, 0)]) := by
  decide

/-- Control (a time budget): "ten attempts by count (fuel 10, no real deadline), each taking 3, start past 10; the
timed runner with a deadline of 10 starts none past it". -/
theorem count_loop_overruns :
    (loop (fun _ => .conflict) (fun _ => 2) 1000 zkey 7 10 0).2.any (fun x => decide (10 ≤ x.1)) = true ∧
    (retry (fun _ => .conflict) (fun _ => 2) 10 zkey 7 0).2.all (fun x => decide (x.1 < 10)) = true := by
  decide

/-- Control (the window of `At`): "with the key read from the attempt's start, a request at 99 reruns at 101 and keys
another window; with z0's key, the same window". -/
theorem now_window_differs :
    (retry (fun t => if t < 100 then .conflict else .commit) (fun _ => 1) 200 nowKey 99 99).2.map (·.2) = [0, 1] ∧
    (retry (fun t => if t < 100 then .conflict else .commit) (fun _ => 1) 200 zkey 99 99).2.map (·.2) = [0, 0] := by
  decide

end Retry

/-! ## `batch_stamps` -/

/-- Item `i` of a `/batch` at `At` is stamped `At + i` microseconds. -/
def stamp (at_ i : Nat) : Nat := at_ + i

/-- Rule: "item i is stamped At + i µs": the stamps are strictly increasing in the item order, and equal `At` for item
0 only. -/
theorem batch_stamps (at_ : Nat) : StrictMono (stamp at_) ∧ ∀ i, stamp at_ i = at_ ↔ i = 0 := by
  refine ⟨fun i j h => by simp [stamp]; omega, fun i => by simp [stamp]⟩

/-- Every item stamped `At`. -/
def stampAt (at_ _ : Nat) : Nat := at_

/-- Control: "every item stamped `At`: items 0 and 1 share a stamp, so the stamps do not order the batch". -/
theorem same_stamp_batch : stampAt 5 0 = stampAt 5 1 ∧ ¬ StrictMono (stampAt 5) ∧ stamp 5 0 < stamp 5 1 := by
  refine ⟨rfl, fun h => ?_, by decide⟩
  have := h (show (0 : Nat) < 1 by decide)
  simp [stampAt] at this

end Z0laws.Seams

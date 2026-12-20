import Mathlib.Tactic

/-!
# FlowDecide: one decision per (run, node, try) across `flow_steps` and `flow_waits`

The defect: "Nothing serialises two drives of one run: `driveNow`, the wake and
the outbox delivery can overlap. Drive A registers the wait because `when` is TRUE at t1. Drive B read `waitRow` before A's
commit, judges `when` FALSE at t2, and makes a `skipped` row. The step Hook does not check for a wait row of that node and
try." The rule: "one decision per (node, try) across `flow_steps` and `flow_waits`. A `skipped` row and a wait row of the
same node and try never both commit."

`FlowSteps` is one drive as a pure function (one decision per step, in order) and `FlowWait` one wait per run with no try
and no `when`. Neither has two drives or the two tables, so this module models the rows of both tables under any
interleaving of drives, as `CredTx` sits on `Tokens`.

Model.
* A key `Key` is (run, node, try). A step row `SRow` has a key and a kind: `skipped` (its `when` was FALSE), `active`
  (a call or a delay was made), `refused` (a call refused before it was sent), or `ended e`. That last is the row a wait
  step ends in: completed `matched`, failed `wait_timeout`, or failed with a gone code. A gone code is the wait's
  `ended_code`, or a code a refused registration carries (`wait_record_gone`, `wait_read_refused`,
  `wait_deadline_invalid`). A wait row `WRow` has a key, a status and an `ended_code`.
* Transactions in their serial order. SERIALIZABLE gives one for the transactions that commit, and in it every Hook's
  read sees exactly the commits before it. A refused write writes nothing.
  - `mk r`: a `POST /flow_steps`.
  - `reg k st`: a `POST /flow_waits` that the Hook's own checks of the record let through, `st` what `until` and the
    deadline made it (any status: the laws hold for every one).
  - `settle k st c`: the conditional update that ends a waiting wait of `k` (FlowWait's `settle`).
  - `cancel k`: a stop of the run cancels it.
  - `other`: any write that touches neither table.
  No transaction changes the run, node or try of a row (the Hooks refuse it), and none deletes a row.
* The drives. A drive reads the rows in earlier transactions (`rows`, `waitRow`), so what it reads (`view`) is ANY earlier
  store, and it acts on it (`drive`):
  - a step row of the key: nothing new;
  - a wait of the key that ended: the end row of that wait (`endStep`);
  - a wait still waiting or cancelled: nothing new (a settle, which is `settle`);
  - neither: `when` TRUE registers the wait (`register`), FALSE makes the `skipped` row (`skip`).
  Laws over every list of `Tx` cover every interleaving of every drive's writes, from whatever it read.
* The Hooks (`Cfg`):
  - `stepKey`: the unique key of `flow_steps` (run, node, try). It is there today.
  - `waitKey` (NEW): the same unique key on `flow_waits`.
  - `stepReads` (NEW): the step Hook reads the wait of its key in its own transaction. A step row made over a wait is
    the end of that wait (`isEndOf`): the wait has ended, and the row's status and code are the wait's.
  - `regReads` (NEW): the wait Hook's create reads the step rows of its key in its own transaction, and refuses any.
  - `skipOnly`: a control. The step Hook refuses only a `skipped` row over a wait, the first option word for word.
  `today` has `stepKey` alone, and `fix` has the four. The Hooks' other checks (the run is running, `noOpenTry`, the
  record's read, the body's shape) are not modelled. They only refuse more, and a refused write writes nothing, so every
  law of `fix` holds with them; `single_drive_today` holds with them for the same reason.

Laws (`fix`).
* `one_decision_per_try`: every reachable store has at most one step row and at most one wait row of a key, and a step
  row of a key with a wait row is that wait's end.
* `skipped_and_wait_never_both`: the rule's sentence. No key has both a `skipped` row and a wait row.
* `wait_first_skip_refused` and `skip_first_wait_refused` are the two commit orders. Once a registration of `k`
  committed, any later `skipped` row of `k` writes nothing, whatever commits between. Once a `skipped` row committed, any
  later registration of `k` writes nothing.
* `two_drives_one_commits`: the finding's trace. Two drives read the same rows, in which `k` is undecided. One has `when`
  TRUE and one FALSE. In both commit orders exactly the first one's row is written.
* `redrive_follows`: a drive that reads the rows after another's decision makes no new decision. It makes nothing, or
  the end row of the wait that is there.
* `undecided_accepts` and `end_accepted` show the fix refuses nothing honest. An undecided key takes a skip, a call or a
  registration. The end row of the one ended wait of a key with no step row is accepted.
* `single_drive_today`: with one drive that reads the current rows (no overlap), today's Hooks already keep the
  invariant. The race is exactly the overlap.
Witnesses: `wait_then_end`, `new_try_registers`, `race_then_redrive`.
Controls (each on the trace where `fix` writes one decision):
* `today_both_commit`: today both rows commit, in both orders.
* `step_reads_only_both_commit`: the step Hook alone reads (`regReads` off). With the skip first, the registration
  commits over it. One side's read is not enough: SERIALIZABLE orders the reader first, and the writer of the other
  table checks nothing.
* `reg_reads_only_both_commit`: the wait Hook alone reads. With the wait first, the skip commits over it.
* `no_wait_key_two_waits`: with no unique key on `flow_waits`, two registrations of one key both commit.
* `skip_only_keeps_wrong_end`: with the first option word for word, a failed `wait_record_gone` row (another
  drive's refused registration) commits over a `matched` wait of the same try.

What the world must do.
* Every create of `flow_steps` and of `flow_waits` is one SERIALIZABLE transaction. Its Hook's read of the other table,
  by (run, node, try), is in that transaction, so the commits are one serial order (`exec`).
* No write changes the run, node or try of a row of either table, and no row of either table is deleted.
* The driver reads the new refusal as "the rows changed, read them again", as it reads a 409 (`redrive_follows`), never
  as a fault of the driver.

What it does NOT say. Which `when` is right. Each drive judged at its own instant, and either decision is one the run
could have made; the law is that only one commits. That the refused drive's read comes (the outbox's liveness). The
values the end row carries besides its status and code (the instant `decided_at` is the wait's, `FlowSteps`).
-/

namespace Z0laws.FlowDecide

/-- (run, node, try). -/
abbrev Key := ℕ × ℕ × ℕ

/-- The status of a wait row. -/
inductive WSt | waiting | matched | timeout | gone | cancelled
  deriving DecidableEq, Repr

/-- How a wait ended, as the step row of its end keeps it: completed `matched`, failed `wait_timeout`, failed with code `c`. -/
inductive End | matched | timeout | gone (c : ℕ)
  deriving DecidableEq, Repr

/-- The kind of a step row. -/
inductive SK | skipped | active | refused | ended (e : End)
  deriving DecidableEq, Repr

structure WRow where
  key : Key
  st : WSt
  code : ℕ
  deriving DecidableEq, Repr

structure SRow where
  key : Key
  kind : SK
  deriving DecidableEq, Repr

structure Store where
  steps : List SRow
  waits : List WRow
  deriving DecidableEq, Repr

def init : Store := ⟨[], []⟩

/-- The end of a wait that has ended (`wait` in flow_wait.go: matched, timeout, gone with its `ended_code`); none while it
waits, and none once cancelled. -/
def endOf (w : WRow) : Option End :=
  match w.st with
  | .matched => some .matched
  | .timeout => some .timeout
  | .gone => some (.gone w.code)
  | _ => none

/-- The step row of kind `k` is the end of the wait `w`. -/
def isEndOf (w : WRow) : SK → Bool
  | .ended e => endOf w == some e
  | _ => false

/-- The Hooks. -/
structure Cfg where
  stepKey : Bool := true
  waitKey : Bool := true
  stepReads : Bool := true
  regReads : Bool := true
  skipOnly : Bool := false

def fix : Cfg := {}
def today : Cfg := { waitKey := false, stepReads := false, regReads := false }

/-- What the step Hook lets be made over the wait `w` of the same key. -/
def overWait (g : Cfg) (w : WRow) (k : SK) : Bool := if g.skipOnly then k != .skipped else isEndOf w k

/-- The create of a step row: the unique key, then the wait of its key read in the same transaction. -/
def stepOk (g : Cfg) (s : Store) (r : SRow) : Bool :=
  (!g.stepKey || s.steps.all (·.key != r.key)) &&
  (!g.stepReads || s.waits.all (fun w => w.key != r.key || overWait g w r.kind))

/-- The create of a wait row: the unique key, then the step rows of its key read in the same transaction. -/
def regOk (g : Cfg) (s : Store) (k : Key) : Bool :=
  (!g.waitKey || s.waits.all (·.key != k)) && (!g.regReads || s.steps.all (·.key != k))

/-- The statuses a settle ends a wait in. -/
def isEnd : WSt → Bool
  | .matched | .timeout | .gone => true
  | _ => false

inductive Tx
  | mk (r : SRow)
  | reg (k : Key) (st : WSt)
  | settle (k : Key) (st : WSt) (c : ℕ)
  | cancel (k : Key)
  | other
  deriving DecidableEq

/-- The settle's conditional update: a waiting wait of `k` ends in `st` with code `c`. -/
def endW (k : Key) (st : WSt) (c : ℕ) (w : WRow) : WRow :=
  if w.key = k ∧ w.st = .waiting then ⟨w.key, st, c⟩ else w

/-- A stop cancels a waiting wait of `k`. -/
def cancelW (k : Key) (w : WRow) : WRow :=
  if w.key = k ∧ w.st = .waiting then ⟨w.key, .cancelled, w.code⟩ else w

def step (g : Cfg) (s : Store) : Tx → Store
  | .mk r => if stepOk g s r then ⟨s.steps ++ [r], s.waits⟩ else s
  | .reg k st => if regOk g s k then ⟨s.steps, s.waits ++ [⟨k, st, 0⟩]⟩ else s
  | .settle k st c => if isEnd st then ⟨s.steps, s.waits.map (endW k st c)⟩ else s
  | .cancel k => ⟨s.steps, s.waits.map (cancelW k)⟩
  | .other => s

def exec (g : Cfg) (h : List Tx) : Store := h.foldl (step g) init

theorem exec_append (g : Cfg) (h₁ h₂ : List Tx) : exec g (h₁ ++ h₂) = h₂.foldl (step g) (exec g h₁) := by
  simp [exec, List.foldl_append]

/-- What a drive of the wait step at `k` writes from the rows it read (`view`), with its `when` and what its registration
would make. -/
def drive (view : Store) (k : Key) (when_ : Bool) (st : WSt) : Option Tx :=
  if view.steps.any (·.key == k) then none
  else match view.waits.find? (·.key == k) with
    | some w => (endOf w).map fun e => .mk ⟨k, .ended e⟩
    | none => some (if when_ then .reg k st else .mk ⟨k, .skipped⟩)

/-! ## The invariant -/

/-- One decision per key: at most one step row, at most one wait row, and a step row over a wait is that wait's end. -/
structure One (s : Store) : Prop where
  steps1 : s.steps.Pairwise (fun a b => a.key ≠ b.key)
  waits1 : s.waits.Pairwise (fun a b => a.key ≠ b.key)
  ends : ∀ w ∈ s.waits, ∀ r ∈ s.steps, r.key = w.key → isEndOf w r.kind = true

theorem one_init : One init := ⟨List.Pairwise.nil, List.Pairwise.nil, by simp [init]⟩

theorem endOf_some {w : WRow} {e : End} (h : endOf w = some e) : w.st ≠ .waiting ∧ w.st ≠ .cancelled := by
  unfold endOf at h; split at h <;> simp_all

theorem isEndOf_ended {w : WRow} {k : SK} (h : isEndOf w k = true) : ∃ e, k = .ended e ∧ endOf w = some e := by
  cases k <;> simp_all [isEndOf]

theorem isEndOf_not_waiting {w : WRow} {k : SK} (h : isEndOf w k = true) : w.st ≠ .waiting := by
  obtain ⟨e, -, he⟩ := isEndOf_ended h; exact (endOf_some he).1

theorem isEndOf_not_cancelled {w : WRow} {k : SK} (h : isEndOf w k = true) : w.st ≠ .cancelled := by
  obtain ⟨e, -, he⟩ := isEndOf_ended h; exact (endOf_some he).2

/-- Two rows of a list with distinct keys and the same key are the same row. -/
theorem pairwise_key_eq {α : Type} {f : α → Key} :
    ∀ {l : List α}, l.Pairwise (fun a b => f a ≠ f b) → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, hp, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd hab (hp.1 b hb')
    · exact absurd hab.symm (hp.1 a ha')
    · exact pairwise_key_eq hp.2 ha' hb' hab

theorem pairwise_snoc {α : Type} {f : α → Key} {l : List α} {x : α} (hp : l.Pairwise (fun a b => f a ≠ f b))
    (hx : ∀ a ∈ l, f a ≠ f x) : (l ++ [x]).Pairwise (fun a b => f a ≠ f b) := by
  rw [List.pairwise_append]; exact ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hx a ha⟩

theorem endW_key (k : Key) (st : WSt) (c : ℕ) (w : WRow) : (endW k st c w).key = w.key := by
  unfold endW; split <;> rfl

theorem cancelW_key (k : Key) (w : WRow) : (cancelW k w).key = w.key := by
  unfold cancelW; split <;> rfl

theorem endW_ended {k : Key} {st : WSt} {c : ℕ} {w : WRow} (h : w.st ≠ .waiting) : endW k st c w = w := by
  unfold endW; simp [h]

theorem cancelW_ended {k : Key} {w : WRow} (h : w.st ≠ .waiting) : cancelW k w = w := by
  unfold cancelW; simp [h]

/-- A map of the waits that keeps every key and leaves alone every wait that is not waiting keeps `One`. -/
theorem one_map {s : Store} (f : WRow → WRow) (hk : ∀ w, (f w).key = w.key) (hf : ∀ w, w.st ≠ .waiting → f w = w)
    (hi : One s) : One ⟨s.steps, s.waits.map f⟩ where
  steps1 := hi.steps1
  waits1 := by
    rw [List.pairwise_map]; exact hi.waits1.imp fun h => by simpa [hk] using h
  ends := by
    intro w' hw' r hr hrk
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    have hrk' : r.key = w.key := by simpa [hk] using hrk
    have he := hi.ends w hw r hr hrk'
    rw [hf w (isEndOf_not_waiting he)]; exact he

theorem stepOk_fix (s : Store) (r : SRow) :
    stepOk fix s r = (s.steps.all (·.key != r.key) && s.waits.all (fun w => w.key != r.key || isEndOf w r.kind)) := rfl

theorem regOk_fix (s : Store) (k : Key) : regOk fix s k = (s.waits.all (·.key != k) && s.steps.all (·.key != k)) := rfl

theorem stepOk_today (s : Store) (r : SRow) : stepOk today s r = s.steps.all (·.key != r.key) := by
  simp [stepOk, today]

theorem regOk_today (s : Store) (k : Key) : regOk today s k = true := by simp [regOk, today]

theorem step_mk {g : Cfg} {s : Store} {r : SRow} (h : stepOk g s r = true) : step g s (.mk r) = ⟨s.steps ++ [r], s.waits⟩ := by
  simp [step, h]

theorem step_reg {g : Cfg} {s : Store} {k : Key} {st : WSt} (h : regOk g s k = true) :
    step g s (.reg k st) = ⟨s.steps, s.waits ++ [⟨k, st, 0⟩]⟩ := by
  simp [step, h]

/-- A step row of a key with no step row, made over waits of its key only as their end, keeps `One`. -/
theorem one_mk_of {s : Store} {r : SRow} (hi : One s) (hk : ∀ a ∈ s.steps, a.key ≠ r.key)
    (hw : ∀ w ∈ s.waits, w.key = r.key → isEndOf w r.kind = true) : One ⟨s.steps ++ [r], s.waits⟩ := by
  refine ⟨pairwise_snoc hi.steps1 hk, hi.waits1, ?_⟩
  intro w hwm r' hr' hrk
  rcases List.mem_append.1 hr' with hr' | hr'
  · exact hi.ends w hwm r' hr' hrk
  · rw [List.mem_singleton] at hr'; subst hr'; exact hw w hwm hrk.symm

/-- A wait row of a key with no wait row and no step row keeps `One`. -/
theorem one_reg_of {s : Store} {k : Key} (st : WSt) (hi : One s) (hw : ∀ w ∈ s.waits, w.key ≠ k)
    (hs : ∀ r ∈ s.steps, r.key ≠ k) : One ⟨s.steps, s.waits ++ [⟨k, st, 0⟩]⟩ := by
  refine ⟨hi.steps1, pairwise_snoc hi.waits1 hw, ?_⟩
  intro w hwm r hr hrk
  rcases List.mem_append.1 hwm with hwm | hwm
  · exact hi.ends w hwm r hr hrk
  · rw [List.mem_singleton] at hwm; subst hwm; exact absurd hrk (hs r hr)

theorem one_settle {g : Cfg} {s : Store} (hi : One s) (k : Key) (st : WSt) (c : ℕ) : One (step g s (.settle k st c)) := by
  simp only [step]; split
  · exact one_map _ (endW_key k st c) (fun _ h => endW_ended h) hi
  · exact hi

theorem one_cancel {g : Cfg} {s : Store} (hi : One s) (k : Key) : One (step g s (.cancel k)) :=
  one_map _ (cancelW_key k) (fun _ h => cancelW_ended h) hi

theorem one_step {s : Store} (hi : One s) (t : Tx) : One (step fix s t) := by
  cases t with
  | mk r =>
    by_cases h : stepOk fix s r = true
    · rw [step_mk h]
      rw [stepOk_fix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
      refine one_mk_of hi (fun a ha => by simpa using h.1 a ha) (fun w hw hk => ?_)
      have := h.2 w hw
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
      exact this.resolve_left (not_not.2 hk)
    · rwa [show step fix s (.mk r) = s by simp [step, h]]
  | reg k st =>
    by_cases h : regOk fix s k = true
    · rw [step_reg h]
      rw [regOk_fix, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
      exact one_reg_of st hi (fun w hw => by simpa using h.1 w hw) (fun r hr => by simpa using h.2 r hr)
    · rwa [show step fix s (.reg k st) = s by simp [step, h]]
  | settle k st c => exact one_settle hi k st c
  | cancel k => exact one_cancel hi k
  | other => exact hi

theorem one_foldl {s : Store} (hi : One s) : ∀ h : List Tx, One (h.foldl (step fix) s)
  | [] => hi
  | t :: h => one_foldl (one_step hi t) h

/-! ## The laws -/

/-- **One decision per (run, node, try).** Whatever the drives read and in whatever order their writes commit: at most
one step row and at most one wait row of a key, and a step row of a key that has a wait row is that wait's end (the wait
has ended, and the row has its status and code).
Law of the step Hook's create and the wait Hook's create (`internal/flow/steps.go`, `internal/flow/wait.go`). -/
theorem one_decision_per_try (h : List Tx) :
    let s := exec fix h
    s.steps.Pairwise (fun a b => a.key ≠ b.key) ∧ s.waits.Pairwise (fun a b => a.key ≠ b.key) ∧
      ∀ w ∈ s.waits, ∀ r ∈ s.steps, r.key = w.key → ∃ e, r.kind = .ended e ∧ endOf w = some e := by
  have hi := one_foldl one_init h
  exact ⟨hi.steps1, hi.waits1, fun w hw r hr hk => isEndOf_ended (hi.ends w hw r hr hk)⟩

/-- **The rule's sentence.** A `skipped` row and a wait row of the same key never both commit. -/
theorem skipped_and_wait_never_both (h : List Tx) (k : Key) :
    ¬ ((∃ w ∈ (exec fix h).waits, w.key = k) ∧ (∃ r ∈ (exec fix h).steps, r.key = k ∧ r.kind = .skipped)) := by
  rintro ⟨⟨w, hw, rfl⟩, ⟨r, hr, hrk, hsk⟩⟩
  have he := (one_foldl one_init h).ends w hw r hr hrk
  rw [hsk] at he; simp [isEndOf] at he

/-- Rows are never removed and keep their keys: a key that has a wait row keeps one. -/
theorem wait_stays (g : Cfg) (s : Store) (t : Tx) (k : Key) (h : ∃ w ∈ s.waits, w.key = k) :
    ∃ w ∈ (step g s t).waits, w.key = k := by
  obtain ⟨w, hw, rfl⟩ := h
  cases t with
  | mk r => simp only [step]; split <;> exact ⟨w, hw, rfl⟩
  | reg k' st => simp only [step]; split <;> [exact ⟨w, List.mem_append_left _ hw, rfl⟩; exact ⟨w, hw, rfl⟩]
  | settle k' st c =>
    simp only [step]; split
    · exact ⟨endW k' st c w, List.mem_map_of_mem hw, endW_key _ _ _ _⟩
    · exact ⟨w, hw, rfl⟩
  | cancel k' => exact ⟨cancelW k' w, List.mem_map_of_mem hw, cancelW_key _ _⟩
  | other => exact ⟨w, hw, rfl⟩

/-- A key that has a step row keeps one. -/
theorem step_stays (g : Cfg) (s : Store) (t : Tx) (k : Key) (h : ∃ r ∈ s.steps, r.key = k ∧ r.kind = .skipped) :
    ∃ r ∈ (step g s t).steps, r.key = k ∧ r.kind = .skipped := by
  obtain ⟨r, hr, hk⟩ := h
  cases t with
  | mk r' => simp only [step]; split <;> [exact ⟨r, List.mem_append_left _ hr, hk⟩; exact ⟨r, hr, hk⟩]
  | reg k' st => simp only [step]; split <;> exact ⟨r, hr, hk⟩
  | settle k' st c => simp only [step]; split <;> exact ⟨r, hr, hk⟩
  | cancel k' => exact ⟨r, hr, hk⟩
  | other => exact ⟨r, hr, hk⟩

theorem wait_stays_foldl (g : Cfg) (k : Key) : ∀ (h : List Tx) (s : Store), (∃ w ∈ s.waits, w.key = k) →
    ∃ w ∈ (h.foldl (step g) s).waits, w.key = k
  | [], _, hs => hs
  | t :: h, s, hs => wait_stays_foldl g k h _ (wait_stays g s t k hs)

theorem step_stays_foldl (g : Cfg) (k : Key) : ∀ (h : List Tx) (s : Store), (∃ r ∈ s.steps, r.key = k ∧ r.kind = .skipped) →
    ∃ r ∈ (h.foldl (step g) s).steps, r.key = k ∧ r.kind = .skipped
  | [], _, hs => hs
  | t :: h, s, hs => step_stays_foldl g k h _ (step_stays g s t k hs)

/-- A `skipped` row over a store that has a wait of its key writes nothing. -/
theorem skip_over_wait (s : Store) (k : Key) (h : ∃ w ∈ s.waits, w.key = k) :
    step fix s (.mk ⟨k, .skipped⟩) = s := by
  obtain ⟨w, hw, rfl⟩ := h
  have : stepOk fix s ⟨w.key, .skipped⟩ = false := by
    rw [stepOk_fix, Bool.and_eq_false_iff]; right
    rw [List.all_eq_false]; exact ⟨w, hw, by simp [isEndOf]⟩
  simp [step, this]

/-- A registration over a store that has a step row of its key writes nothing. -/
theorem reg_over_step (s : Store) (k : Key) (st : WSt) (h : ∃ r ∈ s.steps, r.key = k) :
    step fix s (.reg k st) = s := by
  obtain ⟨r, hr, rfl⟩ := h
  have : regOk fix s r.key = false := by
    rw [regOk_fix, Bool.and_eq_false_iff]; right
    rw [List.all_eq_false]; exact ⟨r, hr, by simp⟩
  simp [step, this]

/-- **Commit order 1: the wait first.** A registration of `k` that committed, then any writes, then a `skipped` row of `k`:
the skip writes nothing (the Go test's "answers `decided`, and no row"). -/
theorem wait_first_skip_refused (h₀ h₁ : List Tx) (k : Key) (st : WSt)
    (hc : ∃ w ∈ (exec fix (h₀ ++ [.reg k st])).waits, w.key = k) :
    step fix (exec fix (h₀ ++ [.reg k st] ++ h₁)) (.mk ⟨k, .skipped⟩) = exec fix (h₀ ++ [.reg k st] ++ h₁) := by
  apply skip_over_wait
  rw [exec_append]; exact wait_stays_foldl fix k h₁ _ hc

/-- **Commit order 2: the skip first.** A `skipped` row of `k` that committed, then any writes, then a registration of
`k`: the registration writes nothing. -/
theorem skip_first_wait_refused (h₀ h₁ : List Tx) (k : Key) (st : WSt)
    (hc : ∃ r ∈ (exec fix (h₀ ++ [.mk ⟨k, .skipped⟩])).steps, r.key = k ∧ r.kind = .skipped) :
    step fix (exec fix (h₀ ++ [.mk ⟨k, .skipped⟩] ++ h₁)) (.reg k st) = exec fix (h₀ ++ [.mk ⟨k, .skipped⟩] ++ h₁) := by
  apply reg_over_step
  rw [exec_append]
  obtain ⟨r, hr, hk, -⟩ := step_stays_foldl fix k h₁ _ hc
  exact ⟨r, hr, hk⟩

/-- An undecided key (no step row, no wait row) takes a step row of any kind and a registration: the fix refuses nothing
the first decision needs. -/
theorem undecided_accepts (s : Store) (k : Key) (kind : SK) (hs : ∀ r ∈ s.steps, r.key ≠ k)
    (hw : ∀ w ∈ s.waits, w.key ≠ k) : stepOk fix s ⟨k, kind⟩ = true ∧ regOk fix s k = true := by
  rw [stepOk_fix, regOk_fix]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨fun r hr => hs r hr, fun w hwm => Or.inl (hw w hwm)⟩, fun w hwm => hw w hwm, fun r hr => hs r hr⟩

/-- The end row of the one wait of a key that has ended, with no step row of the key yet, is accepted: the fix never
blocks the honest end of a wait. -/
theorem end_accepted (s : Store) (hi : One s) (w : WRow) (hw : w ∈ s.waits) (e : End) (he : endOf w = some e)
    (hs : ∀ r ∈ s.steps, r.key ≠ w.key) : stepOk fix s ⟨w.key, .ended e⟩ = true := by
  rw [stepOk_fix]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨fun r hr => hs r hr, fun w' hw' => ?_⟩
  by_cases hk : w'.key = w.key
  · right
    have : w' = w := pairwise_key_eq hi.waits1 hw' hw hk
    subst this; simp [isEndOf, he]
  · left; exact hk

/-- What a drive writes, case by case. -/
theorem drive_cases (view : Store) (k : Key) (wh : Bool) (st : WSt) :
    drive view k wh st = none ∨
    ((∀ r ∈ view.steps, r.key ≠ k) ∧ (∀ w ∈ view.waits, w.key ≠ k) ∧
      drive view k wh st = some (if wh then .reg k st else .mk ⟨k, .skipped⟩)) ∨
    ((∀ r ∈ view.steps, r.key ≠ k) ∧ ∃ w ∈ view.waits, w.key = k ∧ ∃ e, endOf w = some e ∧
      drive view k wh st = some (.mk ⟨k, .ended e⟩)) := by
  unfold drive
  by_cases ha : view.steps.any (·.key == k) = true
  · left; simp [ha]
  · have hs : ∀ r ∈ view.steps, r.key ≠ k := by
      intro r hr hk; exact ha (List.any_eq_true.2 ⟨r, hr, by simp [hk]⟩)
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases hf : view.waits.find? (·.key == k) with
    | none =>
      have hw : ∀ w ∈ view.waits, w.key ≠ k := by
        rw [List.find?_eq_none] at hf; intro w hw hk; exact hf w hw (by simp [hk])
      right; left; exact ⟨hs, hw, rfl⟩
    | some w =>
      have hwm := List.mem_of_find?_eq_some hf
      have hk : w.key = k := by simpa using List.find?_some hf
      rcases he : endOf w with _ | e
      · left; simp [he]
      · right; right; exact ⟨hs, w, hwm, hk, e, he, by simp [he]⟩

/-- **The finding's trace.** Two drives read the same rows `view`, in which `k` is undecided; one judges `when` TRUE, the
other FALSE. Their writes commit after any writes `h₀` (which leave `k` undecided), in either order: only the first one's
row is there. -/
theorem two_drives_one_commits (h₀ : List Tx) (k : Key) (st : WSt) (view : Store)
    (hv₁ : ∀ r ∈ view.steps, r.key ≠ k) (hv₂ : ∀ w ∈ view.waits, w.key ≠ k)
    (hs : ∀ r ∈ (exec fix h₀).steps, r.key ≠ k) (hw : ∀ w ∈ (exec fix h₀).waits, w.key ≠ k) :
    drive view k true st = some (.reg k st) ∧ drive view k false st = some (.mk ⟨k, .skipped⟩) ∧
    exec fix (h₀ ++ [.reg k st, .mk ⟨k, .skipped⟩]) = ⟨(exec fix h₀).steps, (exec fix h₀).waits ++ [⟨k, st, 0⟩]⟩ ∧
    exec fix (h₀ ++ [.mk ⟨k, .skipped⟩, .reg k st]) = ⟨(exec fix h₀).steps ++ [⟨k, .skipped⟩], (exec fix h₀).waits⟩ := by
  have hd : ∀ wh, drive view k wh st = some (if wh then .reg k st else .mk ⟨k, .skipped⟩) := by
    intro wh
    rcases drive_cases view k wh st with h | ⟨-, -, h⟩ | ⟨-, w, hwm, hk, -⟩
    · exfalso; revert h; unfold drive
      have : view.steps.any (·.key == k) = false := by
        rw [List.any_eq_false]; intro r hr; simpa using hv₁ r hr
      have hf : view.waits.find? (·.key == k) = none := by
        rw [List.find?_eq_none]; intro w hw; simpa using hv₂ w hw
      simp [this, hf]
    · exact h
    · exact absurd hk (hv₂ w hwm)
  obtain ⟨hok, hrok⟩ := undecided_accepts (exec fix h₀) k .skipped hs hw
  refine ⟨hd true, hd false, ?_, ?_⟩
  · rw [exec_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, step_reg hrok, skip_over_wait _ k ⟨⟨k, st, 0⟩, by simp, rfl⟩]
  · rw [exec_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, step_mk hok,
      reg_over_step _ k st ⟨⟨k, .skipped⟩, by simp, rfl⟩]

/-- **The redrive follows.** A drive that reads rows in which `k` is decided (a step row, or a wait row) makes no new
decision: nothing, or the end row of the wait that is there, as that wait ended. -/
theorem redrive_follows (view : Store) (k : Key) (when_ : Bool) (st : WSt)
    (hd : (∃ r ∈ view.steps, r.key = k) ∨ ∃ w ∈ view.waits, w.key = k) :
    drive view k when_ st = none ∨
      ∃ w ∈ view.waits, w.key = k ∧ ∃ e, endOf w = some e ∧ drive view k when_ st = some (.mk ⟨k, .ended e⟩) := by
  rcases drive_cases view k when_ st with h | ⟨hs, hw, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exfalso; rcases hd with ⟨r, hr, hk⟩ | ⟨w, hwm, hk⟩
    · exact hs r hr hk
    · exact hw w hwm hk
  · exact Or.inr h

/-! ## One drive at a time: today's Hooks already hold -/

/-- A transaction of one drive at a time: a drive's write from the CURRENT rows, a settle or a cancel. -/
inductive DTx
  | drive (k : Key) (when_ : Bool) (st : WSt)
  | settle (k : Key) (st : WSt) (c : ℕ)
  | cancel (k : Key)

def dstep (g : Cfg) (s : Store) : DTx → Store
  | .drive k w st => match drive s k w st with
    | some t => step g s t
    | none => s
  | .settle k st c => step g s (.settle k st c)
  | .cancel k => step g s (.cancel k)

theorem one_dstep_today {s : Store} (hi : One s) (t : DTx) : One (dstep today s t) := by
  cases t with
  | settle k st c => exact one_settle (g := today) hi k st c
  | cancel k => exact one_cancel (g := today) hi k
  | drive k wh st =>
    have hsk : ∀ r : SRow, r.key = k → (∀ a ∈ s.steps, a.key ≠ k) → stepOk today s r = true := by
      intro r hr hs; rw [stepOk_today, List.all_eq_true]; intro a ha; simpa [hr] using hs a ha
    rcases drive_cases s k wh st with h | ⟨hs, hw, h⟩ | ⟨hs, w, hwm, hk, e, he, h⟩
    · simp only [dstep, h]; exact hi
    · simp only [dstep, h]
      cases wh
      · simp only [Bool.false_eq_true, ite_false]
        rw [step_mk (hsk _ rfl hs)]
        exact one_mk_of hi (fun a ha => hs a ha) (fun w hwm hk => absurd hk (hw w hwm))
      · simp only [ite_true]
        rw [step_reg (regOk_today s k)]
        exact one_reg_of st hi hw hs
    · simp only [dstep, h]
      rw [step_mk (hsk _ rfl hs)]
      refine one_mk_of hi (fun a ha => hs a ha) (fun w' hw' hk' => ?_)
      have : w' = w := pairwise_key_eq hi.waits1 hw' hwm (by rw [hk]; exact hk')
      subst this; simp [isEndOf, he]

/-- **One drive at a time.** When every drive reads the current rows (no two overlap), today's Hooks (the unique key of
`flow_steps` alone) already keep one decision per key: the L1 race is exactly two drives that overlap. -/
theorem single_drive_today (h : List DTx) : One (h.foldl (dstep today) init) := by
  suffices ∀ (h : List DTx) (s : Store), One s → One (h.foldl (dstep today) s) from this h init one_init
  intro h; induction h with
  | nil => exact fun _ hs => hs
  | cons t h ih => exact fun s hs => ih _ (one_dstep_today hs t)

/-! ## Witnesses: the fix lets the honest paths through -/

def kA : Key := (1, 2, 1)

/-- Register, settle as matched, end the step: the wait row and its end row are both there. -/
theorem wait_then_end :
    exec fix [.reg kA .waiting, .settle kA .matched 0, .mk ⟨kA, .ended .matched⟩] =
      ⟨[⟨kA, .ended .matched⟩], [⟨kA, .matched, 0⟩]⟩ := by decide

/-- A wait of try 1 that timed out and its failed row, then try 2 (an operator's retry) registers again. -/
theorem new_try_registers :
    exec fix [.reg (1, 2, 1) .waiting, .settle (1, 2, 1) .timeout 0, .mk ⟨(1, 2, 1), .ended .timeout⟩,
      .reg (1, 2, 2) .waiting] =
      ⟨[⟨(1, 2, 1), .ended .timeout⟩], [⟨(1, 2, 1), .timeout, 0⟩, ⟨(1, 2, 2), .waiting, 0⟩]⟩ := by decide

/-- The finding's race under the fix, then the refused drive reads again: it settles nothing new, and after the wait
matches the end row is the wait's. -/
theorem race_then_redrive :
    exec fix [.reg kA .waiting, .mk ⟨kA, .skipped⟩] = ⟨[], [⟨kA, .waiting, 0⟩]⟩ ∧
      drive ⟨[], [⟨kA, .waiting, 0⟩]⟩ kA false .waiting = none ∧
      drive (step fix ⟨[], [⟨kA, .waiting, 0⟩]⟩ (.settle kA .matched 0)) kA false .waiting =
        some (.mk ⟨kA, .ended .matched⟩) ∧
      exec fix [.reg kA .waiting, .mk ⟨kA, .skipped⟩, .settle kA .matched 0, .mk ⟨kA, .ended .matched⟩] =
        ⟨[⟨kA, .ended .matched⟩], [⟨kA, .matched, 0⟩]⟩ := by decide

/-! ## Controls: each fails `one_decision_per_try` on a trace where the fix writes one decision -/

/-- **Today** (the step's unique key alone): two drives that read the same rows, one TRUE and one FALSE, both commit, in
both orders. The fix keeps the first. -/
theorem today_both_commit :
    drive init kA true .waiting = some (.reg kA .waiting) ∧ drive init kA false .waiting = some (.mk ⟨kA, .skipped⟩) ∧
    exec today [.reg kA .waiting, .mk ⟨kA, .skipped⟩] = ⟨[⟨kA, .skipped⟩], [⟨kA, .waiting, 0⟩]⟩ ∧
    exec today [.mk ⟨kA, .skipped⟩, .reg kA .waiting] = ⟨[⟨kA, .skipped⟩], [⟨kA, .waiting, 0⟩]⟩ ∧
    exec fix [.reg kA .waiting, .mk ⟨kA, .skipped⟩] = ⟨[], [⟨kA, .waiting, 0⟩]⟩ ∧
    exec fix [.mk ⟨kA, .skipped⟩, .reg kA .waiting] = ⟨[⟨kA, .skipped⟩], []⟩ := by decide

/-- **The step Hook alone reads** (the first option, with no read in the wait Hook): the skip first, then the
registration commits over it. SERIALIZABLE orders the reader first, and the writer of the other table checks nothing. -/
theorem step_reads_only_both_commit :
    exec { fix with regReads := false } [.mk ⟨kA, .skipped⟩, .reg kA .waiting] =
      ⟨[⟨kA, .skipped⟩], [⟨kA, .waiting, 0⟩]⟩ := by decide

/-- **The wait Hook alone reads:** the wait first, then the skip commits over it. -/
theorem reg_reads_only_both_commit :
    exec { fix with stepReads := false } [.reg kA .waiting, .mk ⟨kA, .skipped⟩] =
      ⟨[⟨kA, .skipped⟩], [⟨kA, .waiting, 0⟩]⟩ := by decide

/-- **No unique key on `flow_waits`** (today's schema): two drives that both judge `when` TRUE both register. -/
theorem no_wait_key_two_waits :
    exec { fix with waitKey := false } [.reg kA .matched, .reg kA .waiting] =
      ⟨[], [⟨kA, .matched, 0⟩, ⟨kA, .waiting, 0⟩]⟩ ∧
    exec fix [.reg kA .matched, .reg kA .waiting] = ⟨[], [⟨kA, .matched, 0⟩]⟩ := by decide

/-- **The step Hook refuses only `skipped`** (the first option word for word): drive B's registration was refused
(the record gone when B's transaction read it, code 5) after drive A's registration matched. B's failed row commits over
A's `matched` wait. The fix refuses it: the row over a wait is that wait's end. -/
theorem skip_only_keeps_wrong_end :
    exec { fix with skipOnly := true } [.reg kA .matched, .mk ⟨kA, .ended (.gone 5)⟩] =
      ⟨[⟨kA, .ended (.gone 5)⟩], [⟨kA, .matched, 0⟩]⟩ ∧
    exec fix [.reg kA .matched, .mk ⟨kA, .ended (.gone 5)⟩] = ⟨[], [⟨kA, .matched, 0⟩]⟩ := by decide

end Z0laws.FlowDecide

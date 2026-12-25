import Mathlib.Tactic

/-!
# FlowEach: the `each` step: bounded, never cut, in order, each item judged, one key per item (story 18.57, F5)

Source: hub `docs/round-table-85/flow.md` §3 "The `each` step" and the loop row of its table; Epic 18 story 18.57.
The draft: "`each` repeats a short list of steps for every record of a list: bounded, in order, inside the same run";
"At most `z0.flow.each_max` items (default 1,000; ceiling 10,000). A longer list is an incident, `each_too_many`, and
is never cut silently"; "Before the first item runs, the step row stores the item ids [...] A retry, a pause or a
deploy goes over the same items"; "The items run one at a time, in order"; "The key is `run:step:item:sub:try`. A
failed item makes the run an incident, and `retry` resumes at that item". L92's `fn_stored_output_kept` (z0-laws
906412d0, `FlowPure`, dropped by 636427d0) moves here as `snapshot_kept`.

Model, two machines.
1. The snapshot (`SW`). Delivery `a` reads, at its own instant, the list operation's answer `lst a` and the setting
   `set a`; it computes `snapOf`: the items when there are at most `N = min (set a) ceil` of them, else the incident
   `each_too_many` (`none`). The step row holds a version (`if_match`) and the stored snapshot. A delivery that finds a
   stored snapshot holds it and never recomputes; a commit stores what the delivery holds only at the version it read
   and only when nothing is stored. Deliveries interleave in any order (crashes: a delivery that takes no more actions).
2. The items (`IW`). The stored snapshot has `n` items and the body `m` calls; position `(i, j)` is call `j` of item
   `i`, numbered `k = i * m + j` (`pos`). Each position has its own row (done, try) and its key
   `(item, sub, try)`. A send (`IA.send`) goes to the resume point `cur`, the first position whose row is not done;
   its request is judged by `ok now p` (the judgement of a plain step at that instant, on that item's record: in z0
   `FlowAuthority.stepOKg` on the run's account; this model gives the `each` step no other gate); refused, the run is
   `incident` at `p`. Admitted, the request leaves with the row's key; the vendor (`mem`) answers a key it remembers
   with its stored answer and applies nothing, else applies (`acc`) or refuses; the answer is stored on the row
   (`st`; `st = false` is a crash after the request left). A refused answer makes the run `incident` at `p`. A
   `retry` move on the `incident` run reads the vendor first (`FlowTry`'s read before a new try, made atomic here):
   the effect found ends the row done; otherwise the row's next try opens. `eff` (ghost) is the position of every
   applied effect, `log` (ghost) the instant and position of every send.

Laws.
* `snapshot_kept`: once a snapshot is stored, every later action keeps it, whatever the later deliveries read
  (a record added, a setting changed, a deploy).
* `snapshot_whole_or_incident`: a stored snapshot is what some delivery read, WHOLE, with at most `min (set a) ceil`
  items (so at most `ceil`, whatever the setting), or the incident of a delivery whose list was longer than that.
* `item_judged_at_send`: every request sent was admitted by `ok` at the instant of its send, for its own position.
* `items_in_order`: a send goes to a position of the snapshot, and every position before it (an earlier item, or an
  earlier call of the same item) is done.
* `completed_item_paid_once`: every position's effect is applied at most once, and a done position's exactly once.
* `completed_never_resent`: after a position is done, no later send (redeliveries, incidents and retries included)
  is of it.
* The two machines composed (`CW`, `cstep`: an item action runs only on a stored snapshot of items, `n` its length):
  `incident_runs_nothing` (once `each_too_many` is stored, no item was sent, no effect applied, no row moved),
  `no_item_before_snapshot`, `sends_within_snapshot` (every send went to a position of the stored snapshot). Witness
  `incident_witness`; control `free_n_runs_after_incident` (a run of the mutant `cstepFree`: the item machine on a free `n`).

Witnesses: `race_if_match` (two deliveries read before either commits: the first commit wins),
`crash_resend_one_effect` (a request applied whose answer was not stored: the redelivery re-sends the same key, one
effect), `retry_resumes_at_item` (item 1 refused by the vendor, a retry opens its try 1, item 0 is never re-sent),
`retry_reads_before_new_try` (a request applied, then the rows refuse the redelivery's judgement; the retry's read finds
the effect: done, no second payment).
Controls, each turning ONE switch on actions where z0 keeps the law:
`cut_hides_items` (`cut`: a list of 3 under a setting of 2 runs 2 items), `no_ceiling_admits` (`capped`: a setting
above the ceiling admits more than `ceil` items), `recompute_changes_items` (`reuse`: a bill added between two
deliveries joins the run), `commit_without_if_match` (`ifMatch`: the later delivery overwrites the stored snapshot),
`key_without_item_skips_payment` (`item`: item 1's call shares item 0's key, the vendor dedups it, its row says done
and it was never paid), `retry_reenters_pays_twice` (`rows`: a retry re-enters the step with a step-level try and pays
item 0 again), `judged_once_sends_refused_item` (`perItem`: item 0's judgement reused for item 1, whose record the
rows refuse), `parallel_breaks_order` (`seq`: item 1 sent before item 0 is done).

What it does NOT say. The body's `when`, `expect` and outputs (each item's body is a `FlowSteps` run on that item's
bindings; not restated). That `each` equals its body unrolled once per stored item, so that the FlowSteps laws
carry over (RT85 flow.md), is not proved: the body here is `m` opaque calls. A send is atomic here (judge, send, the
vendor's answer, the row's update in one action; only `st = false` splits it): two deliveries in flight on one
position at once are not modelled, so "one at a time" is partly by construction (both would carry the same key; a
late try after a retry opened the next is FlowTry's landing window). The read before a new try has a witness
(`retry_reads_before_new_try`) and no control here; its control is FlowTry's. The vendor's window, the landing bound and the timing of the read before a new try: `FlowTry`
(here the vendor never forgets a key and the read is exact and atomic with the retry). Compensation of the completed
items (`FlowTry` laws 3 to 5 over the item rows). The save checks: at most 16 body steps, no `wait`, `delay` or nested
`each` (a validator, not a law here). That `ok` is `FlowAuthority`'s judge is a World line. The join outputs `count`
and `failed`. Which `$item` fields the snapshot keeps.

The world the Go must make true (each a test).
* The list is read once as the flow's account; more than `min(z0.flow.each_max, 10000)` items stores the incident
  `each_too_many` and runs no item, never a prefix (`cut_hides_items`); a setting above 10,000 is refused or capped
  (`no_ceiling_admits`).
* The snapshot (item ids and the named `$item` fields) is stored on the step row with `if_match` before the first item
  runs; a redelivery, a retry, a pause or a deploy reads the stored snapshot and never re-lists (`snapshot_kept`,
  `recompute_changes_items`); a test races two deliveries that both list before either commits
  (`race_if_match`, `commit_without_if_match`).
* Items run one at a time in snapshot order; the driver resumes at the first (item, sub) row not done
  (`items_in_order`, `parallel_breaks_order`).
* Each item's call is judged at its own transaction like a plain step, on that item's record (`item_judged_at_send`,
  `judged_once_sends_refused_item`).
* Nothing runs before the snapshot commits, and a stored `each_too_many` runs no item (`incident_runs_nothing`).
* Two concurrent deliveries of one run send at most one effect per (item, sub) (the send is atomic in the model).
* One row per (run, step, item, sub); the provider key is `run:step:item:sub:try` from that row, where `item` is the
  item's POSITION in the stored snapshot, not the record id (a list naming one record twice gets two keys and two
  effects)
  (`key_without_item_skips_payment`); a retry on the incident resumes at the failed item: its read before a new try
  (FlowTry), then its next try; done items are never re-sent and never re-tried (`retry_reenters_pays_twice`,
  `completed_never_resent`, `completed_item_paid_once`).
-/

namespace Z0laws.FlowEach

/-! ## The snapshot -/

/-- The fixed core ceiling of the setting `z0.flow.each_max`. -/
def ceil : ℕ := 10000

/-- The engine's choices for the snapshot; z0 is the default. `reuse`: a delivery holds a stored snapshot and never
recomputes it; `ifMatch`: a commit checks the row's version; `cut`: a long list is cut to the bound (z0: it is the
incident); `capped`: the setting is capped by `ceil`. -/
structure SEng where
  reuse : Bool := true
  ifMatch : Bool := true
  cut : Bool := false
  capped : Bool := true

def sz : SEng := {}

/-- The effective bound `N`. -/
def bnd (g : SEng) (s : ℕ) : ℕ := if g.capped then min s ceil else s

/-- What a delivery computes from the list it read and the setting: the items (`some`), or `each_too_many`
(`none`). -/
def snapOf {α : Type} (g : SEng) (s : ℕ) (xs : List α) : Option (List α) :=
  if xs.length ≤ bnd g s then some xs else if g.cut then some (xs.take (bnd g s)) else none

/-- The step row: its version (`if_match`) and the stored snapshot (`none`: nothing stored). -/
structure Row (α : Type) where
  ver : ℕ
  out : Option (Option (List α))

/-- The row and what each delivery holds: the version it read, the snapshot stored then, the snapshot it holds. -/
structure SW (α : Type) where
  row : Row α
  hold : ℕ → Option (ℕ × Option (Option (List α)) × Option (List α))

inductive SA
  | read (a : ℕ)
  | commit (a : ℕ)

/-- Delivery `a` reads the list `lst a` and the setting `set a` at its own instant. -/
def sstep {α : Type} (g : SEng) (lst : ℕ → List α) (set : ℕ → ℕ) (w : SW α) : SA → SW α
  | .read a =>
    if (w.hold a).isSome then w
    else { w with hold := Function.update w.hold a (some (w.row.ver, w.row.out,
      match g.reuse, w.row.out with
      | true, some r => r
      | _, _ => snapOf g (set a) (lst a))) }
  | .commit a =>
    match w.hold a with
    | some (v, x, r) =>
      if (w.row.ver = v ∨ g.ifMatch = false) ∧ (x = none ∨ g.reuse = false) then { w with row := ⟨v + 1, some r⟩ }
      else w
    | none => w

def sw0 {α : Type} : SW α := ⟨⟨0, none⟩, fun _ => none⟩

def srun {α : Type} (g : SEng) (lst : ℕ → List α) (set : ℕ → ℕ) (acts : List SA) : SW α :=
  acts.foldl (sstep g lst set) sw0

/-- Every delivery holds a version at most the row's; of the row's version, it read the row's snapshot. -/
def Fresh {α : Type} (w : SW α) : Prop :=
  ∀ a v x r, w.hold a = some (v, x, r) → v ≤ w.row.ver ∧ (v = w.row.ver → w.row.out = x)

theorem fresh_step {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) {w : SW α} (h : Fresh w) (x : SA) :
    Fresh (sstep sz lst set w x) ∧ ∀ y, w.row.out = some y → (sstep sz lst set w x).row.out = some y := by
  cases x with
  | read a =>
    simp only [sstep]
    split_ifs
    · exact ⟨h, fun _ hy => hy⟩
    · refine ⟨fun b v x r hb => ?_, fun _ hy => hy⟩
      simp only [Function.update_apply] at hb
      split_ifs at hb with hba
      · simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        exact ⟨le_refl _, fun _ => rfl⟩
      · exact h b v x r hb
  | commit a =>
    simp only [sstep]
    rcases hs : w.hold a with _ | ⟨v, x, r⟩
    · exact ⟨h, fun _ hy => hy⟩
    · simp only
      split_ifs with hc
      · obtain ⟨hv, hx⟩ := hc
        have hv : w.row.ver = v := by simpa [sz] using hv
        have hx' : x = none := by simpa [sz] using hx
        have hout : w.row.out = none := by rw [(h a v x r hs).2 hv.symm, hx']
        refine ⟨fun b v' x' r' hb => ?_, fun y hy => by rw [hout] at hy; cases hy⟩
        have := (h b v' x' r' hb).1
        exact ⟨by simp only; omega, fun he => by simp only at he; omega⟩
      · exact ⟨h, fun _ hy => hy⟩

theorem fresh_run {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) :
    ∀ (acts : List SA) (w : SW α), Fresh w →
      Fresh (acts.foldl (sstep sz lst set) w) ∧
        ∀ y, w.row.out = some y → (acts.foldl (sstep sz lst set) w).row.out = some y
  | [], _, h => ⟨h, fun _ hy => hy⟩
  | x :: acts, w, h => by
    have h1 := fresh_step lst set h x
    have h2 := fresh_run lst set acts _ h1.1
    exact ⟨h2.1, fun y hy => h2.2 y (h1.2 y hy)⟩

/-- Law (the draft: "Before the first item runs, the step row stores the item ids [...] A retry, a pause or a deploy
goes over the same items"; L92's `fn_stored_output_kept`): a snapshot stored after `acts` is the snapshot after
`acts ++ more`, whatever the later deliveries read. -/
theorem snapshot_kept {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (acts more : List SA) (y : Option (List α))
    (h : (srun sz lst set acts).row.out = some y) : (srun sz lst set (acts ++ more)).row.out = some y := by
  have h0 : Fresh (sw0 : SW α) := fun _ _ _ _ hb => by simp [sw0] at hb
  unfold srun at h ⊢
  rw [List.foldl_append]
  exact (fresh_run lst set more _ (fresh_run lst set acts _ h0).1).2 y h

/-- Every held and every stored snapshot is what some delivery computed from what it read. -/
def Read {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (w : SW α) : Prop :=
  (∀ r, w.row.out = some r → ∃ a, r = snapOf sz (set a) (lst a)) ∧
    ∀ b v x r, w.hold b = some (v, x, r) → ∃ a, r = snapOf sz (set a) (lst a)

theorem read_run {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) :
    ∀ (acts : List SA) (w : SW α), Read lst set w → Read lst set (acts.foldl (sstep sz lst set) w)
  | [], _, h => h
  | x :: acts, w, h => by
    apply read_run lst set acts
    obtain ⟨hr, hh⟩ := h
    cases x with
    | read a =>
      simp only [sstep]
      split_ifs
      · exact ⟨hr, hh⟩
      · refine ⟨hr, fun b v x r hb => ?_⟩
        simp only [Function.update_apply] at hb
        split_ifs at hb with hba
        · simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rcases ho : w.row.out with _ | r0
          · exact ⟨a, by simp [sz]⟩
          · exact hr r0 ho
        · exact hh b v x r hb
    | commit a =>
      simp only [sstep]
      rcases hs : w.hold a with _ | ⟨v, x, r⟩
      · exact ⟨hr, hh⟩
      · simp only
        split_ifs
        · exact ⟨fun r' hr' => by simp only [Option.some.injEq] at hr'; subst hr'; exact hh a v x r hs, hh⟩
        · exact ⟨hr, hh⟩

/-- Law (the draft: "At most `z0.flow.each_max` items (default 1,000; ceiling 10,000). A longer list is an incident,
`each_too_many`, and is never cut silently"): a stored list of items is the WHOLE list some delivery read, of at most
`min (set a) ceil` items (so at most `ceil`); a stored incident is a delivery's whose list was longer than that. -/
theorem snapshot_whole_or_incident {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (acts : List SA)
    (r : Option (List α)) (h : (srun sz lst set acts).row.out = some r) :
    ∃ a, (r = some (lst a) ∧ (lst a).length ≤ min (set a) ceil ∧ (lst a).length ≤ ceil) ∨
      (r = none ∧ min (set a) ceil < (lst a).length) := by
  have h0 : Read lst set (sw0 : SW α) := ⟨fun _ hr => by simp [sw0] at hr, fun _ _ _ _ hb => by simp [sw0] at hb⟩
  obtain ⟨a, rfl⟩ := (read_run lst set acts _ h0).1 r h
  refine ⟨a, ?_⟩
  by_cases hl : (lst a).length ≤ min (set a) ceil
  · exact Or.inl ⟨by simp [snapOf, bnd, sz, hl], hl, le_trans hl (min_le_right _ _)⟩
  · exact Or.inr ⟨by simp [snapOf, bnd, sz, hl], by omega⟩

/-! ### Snapshot witnesses and controls -/

def bills : ℕ → List ℕ := fun a => if a = 0 then [1, 2] else [1, 2, 3]
def thousand : ℕ → ℕ := fun _ => 1000

/-- Witness (two deliveries list before either commits; a bill is added between their reads): delivery 1 holds
`[1, 2, 3]` at version 0; z0 stores `[1, 2]` because `if_match` refuses delivery 1's commit. -/
theorem race_if_match :
    (srun sz bills thousand [.read 0, .read 1]).hold 1 = some (0, none, some [1, 2, 3]) ∧
    (srun sz bills thousand [.read 0, .read 1, .commit 0, .commit 1]).row.out = some (some [1, 2]) :=
  ⟨rfl, rfl⟩

/-- Control (`ifMatch` off): on the same actions delivery 1's commit overwrites `[1, 2]` with `[1, 2, 3]`. -/
theorem commit_without_if_match :
    (srun { ifMatch := false } bills thousand [.read 0, .read 1, .commit 0]).row.out = some (some [1, 2]) ∧
    (srun { ifMatch := false } bills thousand [.read 0, .read 1, .commit 0, .commit 1]).row.out =
      some (some [1, 2, 3]) :=
  ⟨rfl, rfl⟩

/-- Control (`reuse` off: a redelivery re-lists): delivery 0 stores `[1, 2]`; delivery 1 re-lists after a bill was
added and stores `[1, 2, 3]`; z0 keeps `[1, 2]`. -/
theorem recompute_changes_items :
    (srun { reuse := false } bills thousand [.read 0, .commit 0]).row.out = some (some [1, 2]) ∧
    (srun { reuse := false } bills thousand [.read 0, .commit 0, .read 1, .commit 1]).row.out =
      some (some [1, 2, 3]) ∧
    (srun sz bills thousand [.read 0, .commit 0, .read 1, .commit 1]).row.out = some (some [1, 2]) :=
  ⟨rfl, rfl, rfl⟩

/-- Control (`cut` on): three items under a setting of 2: the cutting engine stores `[1, 2]`, a list no delivery
read; z0 stores the incident. -/
theorem cut_hides_items :
    (srun { cut := true } (fun _ => [1, 2, 3]) (fun _ => 2) [.read 0, .commit 0]).row.out = some (some [1, 2]) ∧
    (srun sz (fun _ => [1, 2, 3]) (fun _ => 2) [.read 0, .commit 0]).row.out = some none :=
  ⟨rfl, rfl⟩

/-- Control (`capped` off): under a setting `s` above the ceiling, a list of more than `ceil` and at most `s` items
is admitted whole; z0 makes it the incident. -/
theorem no_ceiling_admits {α : Type} (s : ℕ) (xs : List α) (h1 : ceil < xs.length) (h2 : xs.length ≤ s) :
    snapOf { capped := false } s xs = some xs ∧ snapOf sz s xs = none := by
  simp only [snapOf, bnd, sz]
  constructor
  · simp [h2]
  · have : ¬ xs.length ≤ min s ceil := by omega
    simp [this]

/-! ## The items -/

/-- A position: (item, call of the body). -/
abbrev Pos := ℕ × ℕ

/-- Position number `k`: item `k / m`, call `k % m`. -/
def pos (m k : ℕ) : Pos := (k / m, k % m)

/-- A provider key: item, call, try. -/
abbrev Key := ℕ × ℕ × ℕ

/-- The engine's choices for the items; z0 is the default. `item`: the key carries the item; `rows`: a retry resumes
at the failed row with its next try (else it re-enters the step with a step-level try, its rows cleared); `perItem`:
each item's request is judged on its own (else item 0's judgement of the same call is reused); `seq`: one at a time
at the resume point (else any position of the snapshot not done). -/
structure IEng where
  item : Bool := true
  rows : Bool := true
  perItem : Bool := true
  seq : Bool := true

def iz : IEng := {}

/-- The run's rows of the `each` step and the vendor: the instant, each row's done and try, a step-level try (used
only with `rows` off), the incident, the vendor's memory of keys; ghosts: the position of every applied effect, the
instant and position of every send. -/
structure IW where
  now : ℕ
  done : Pos → Bool
  tr : Pos → ℕ
  stry : ℕ
  inc : Option Pos
  mem : Key → Option Bool
  eff : List Pos
  log : List (ℕ × Pos)

/-- The clock moves; a delivery sends at the resume point (`q`: the position a parallel engine would pick; `acc`:
the vendor's answer to a key it does not remember; `st`: the answer is stored, `false` a crash after the request
left); a `retry` move on the incident run. -/
inductive IA
  | tick
  | send (q : Pos) (acc st : Bool)
  | retry

def keyOf (g : IEng) (w : IW) (p : Pos) : Key :=
  (if g.item then p.1 else 0, p.2, if g.rows then w.tr p else w.stry)

/-- The resume point: the first position, in number order, whose row is not done. -/
def cur (n m : ℕ) (done : Pos → Bool) : Option Pos :=
  ((List.range (n * m)).find? fun k => !done (pos m k)).map (pos m)

def target (g : IEng) (n m : ℕ) (w : IW) (q : Pos) : Option Pos :=
  if g.seq then cur n m w.done else if q.1 < n ∧ q.2 < m ∧ w.done q = false then some q else none

def judged (g : IEng) (p : Pos) : Pos := if g.perItem then p else (0, p.2)

def istep (g : IEng) (n m : ℕ) (ok : ℕ → Pos → Bool) (w : IW) : IA → IW
  | .tick => { w with now := w.now + 1 }
  | .send q acc st =>
    match w.inc, target g n m w q with
    | none, some p =>
      if ok w.now (judged g p) then
        { w with log := (w.now, p) :: w.log,
                 eff := if (w.mem (keyOf g w p)).isNone && acc then p :: w.eff else w.eff,
                 mem := Function.update w.mem (keyOf g w p) (some ((w.mem (keyOf g w p)).getD acc)),
                 done := if st && (w.mem (keyOf g w p)).getD acc then Function.update w.done p true else w.done,
                 inc := if st && !(w.mem (keyOf g w p)).getD acc then some p else none }
      else { w with inc := some p }
    | _, _ => w
  | .retry =>
    match w.inc with
    | some p =>
      if g.rows then
        if w.mem (keyOf g w p) = some true then { w with done := Function.update w.done p true, inc := none }
        else { w with tr := Function.update w.tr p (w.tr p + 1), inc := none }
      else { w with stry := w.stry + 1, done := fun _ => false, inc := none }
    | none => w

def iw0 : IW := ⟨0, fun _ => false, fun _ => 0, 0, none, fun _ => none, [], []⟩

def irun (g : IEng) (n m : ℕ) (ok : ℕ → Pos → Bool) (acts : List IA) : IW := acts.foldl (istep g n m ok) iw0

theorem cur_spec {n m : ℕ} {done : Pos → Bool} {p : Pos} (h : cur n m done = some p) :
    ∃ k < n * m, p = pos m k ∧ done p = false ∧ ∀ j < k, done (pos m j) = true := by
  simp only [cur, Option.map_eq_some_iff, List.find?_range_eq_some, Bool.not_eq_true', Bool.not_not,
    List.mem_range] at h
  obtain ⟨k, ⟨hk, hlt, hj⟩, rfl⟩ := h
  exact ⟨k, hlt, rfl, by simpa using hk, hj⟩

@[simp] theorem iz_rows : iz.rows = true := rfl
@[simp] theorem target_iz (n m : ℕ) (w : IW) (q : Pos) : target iz n m w q = cur n m w.done := rfl
@[simp] theorem judged_iz (p : Pos) : judged iz p = p := rfl

/-- A z0 step changes the log only by one entry at the resume point. -/
theorem send_log (n m : ℕ) (ok : ℕ → Pos → Bool) (w : IW) (x : IA) :
    (istep iz n m ok w x).log = w.log ∨
      ∃ p, cur n m w.done = some p ∧ ok w.now p = true ∧ w.inc = none ∧
        (istep iz n m ok w x).log = (w.now, p) :: w.log := by
  cases x with
  | tick => exact Or.inl rfl
  | retry =>
    left
    rcases hi : w.inc with _ | p
    · simp [istep, hi]
    · simp only [istep, hi, iz_rows, ite_true]; split_ifs <;> rfl
  | send q acc st =>
    rcases hi : w.inc with _ | _
    · rcases hc : cur n m w.done with _ | p
      · left; simp [istep, hi, hc, target_iz]
      · by_cases hok : ok w.now p = true
        · exact Or.inr ⟨p, rfl, hok, rfl, by simp [istep, hi, hc, target_iz, judged_iz, hok]⟩
        · left; simp [istep, hi, hc, target_iz, judged_iz, hok]
    · left; simp [istep, hi]

/-- Law (the draft: "each item's step is judged as a plain request"): every request of the `each` step that was sent
was admitted by `ok` at the instant of its send, for its own position (its own item's record and call). -/
theorem item_judged_at_send (n m : ℕ) (ok : ℕ → Pos → Bool) (acts : List IA) :
    ∀ e ∈ (irun iz n m ok acts).log, ok e.1 e.2 = true := by
  unfold irun
  suffices ∀ (acts : List IA) (w : IW), (∀ e ∈ w.log, ok e.1 e.2 = true) →
      ∀ e ∈ (acts.foldl (istep iz n m ok) w).log, ok e.1 e.2 = true from this acts iw0 (by simp [iw0])
  intro acts
  induction acts with
  | nil => exact fun _ h => h
  | cons x acts ih =>
    intro w hw
    apply ih
    rcases send_log n m ok w x with h | ⟨p, -, hok, -, h⟩
    · rw [h]; exact hw
    · rw [h]; intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hok
      · exact hw e he

theorem lex_lt {m k : ℕ} (q : Pos) (hq : q.2 < m) (hl : q.1 < k / m ∨ (q.1 = k / m ∧ q.2 < k % m)) :
    q = pos m (q.1 * m + q.2) ∧ q.1 * m + q.2 < k := by
  have hm : 0 < m := by omega
  have hd : (q.1 * m + q.2) / m = q.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : (q.1 * m + q.2) % m = q.2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  refine ⟨by simp [pos, hd, hmod], ?_⟩
  have hk := Nat.div_add_mod k m
  rcases hl with hl | ⟨he, hl⟩
  · have h3 : (q.1 + 1) * m ≤ k / m * m := Nat.mul_le_mul_right m hl
    have h4 : (q.1 + 1) * m = q.1 * m + m := by ring
    have h5 : k / m * m = m * (k / m) := by ring
    omega
  · rw [he]
    have h5 : k / m * m = m * (k / m) := by ring
    omega

/-- Law (the draft: "The items run one at a time, in order"): a send of the `each` step, from ANY state, goes to a
position of the snapshot, and every position before it (an earlier item's call, or an earlier call of the same item)
is done. -/
theorem items_in_order (n m : ℕ) (ok : ℕ → Pos → Bool) (w : IW) (x : IA) (e : ℕ × Pos)
    (h : (istep iz n m ok w x).log = e :: w.log) :
    e.2.1 < n ∧ e.2.2 < m ∧
      ∀ q : Pos, q.2 < m → (q.1 < e.2.1 ∨ (q.1 = e.2.1 ∧ q.2 < e.2.2)) → w.done q = true := by
  rcases send_log n m ok w x with h' | ⟨p, hc, -, -, h'⟩
  · rw [h'] at h; exact absurd (congrArg List.length h) (by simp)
  · rw [h'] at h
    obtain rfl : (w.now, p) = e := (List.cons.inj h).1
    obtain ⟨k, hk, rfl, -, hj⟩ := cur_spec hc
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0] at hk
      · exact h0
    refine ⟨(Nat.div_lt_iff_lt_mul hm).2 hk, Nat.mod_lt _ hm, fun q hq hl => ?_⟩
    obtain ⟨hqe, hlt⟩ := lex_lt q hq hl
    rw [hqe]; exact hj _ hlt

/-! ### Each completed item is paid once and never re-sent -/

/-- z0's invariant: a key of a position applied only at its row's try; the effects of a position are the applied
answer of its row's key; a done row's key applied. -/
structure Inv (w : IW) : Prop where
  one : ∀ (p : Pos) t, w.mem (p.1, p.2, t) = some true → t = w.tr p
  cnt : ∀ p : Pos, w.eff.count p = if w.mem (p.1, p.2, w.tr p) = some true then 1 else 0
  dn : ∀ p : Pos, w.done p = true → w.mem (p.1, p.2, w.tr p) = some true

theorem keyOf_iz (w : IW) (p : Pos) : keyOf iz w p = (p.1, p.2, w.tr p) := rfl

theorem inv_step (n m : ℕ) (ok : ℕ → Pos → Bool) {w : IW} (hi : Inv w) (x : IA) : Inv (istep iz n m ok w x) := by
  cases x with
  | tick => exact ⟨hi.one, hi.cnt, hi.dn⟩
  | retry =>
    rcases hinc : w.inc with _ | p
    · have he : istep iz n m ok w .retry = w := by simp [istep, hinc]
      rw [he]; exact hi
    · by_cases hm : w.mem (p.1, p.2, w.tr p) = some true
      · have he : istep iz n m ok w .retry = { w with done := Function.update w.done p true, inc := none } := by
          simp [istep, hinc, hm, keyOf_iz]
        rw [he]
        refine ⟨hi.one, hi.cnt, fun p' hp' => ?_⟩
        by_cases hpp : p' = p
        · subst hpp; exact hm
        · exact hi.dn p' (by simpa [Function.update_apply, hpp] using hp')
      · have he : istep iz n m ok w .retry = { w with tr := Function.update w.tr p (w.tr p + 1), inc := none } := by
          simp [istep, hinc, hm, keyOf_iz]
        rw [he]
        have hno : ∀ t, w.mem (p.1, p.2, t) ≠ some true := fun t ht => hm (hi.one p t ht ▸ ht)
        refine ⟨fun p' t ht => ?_, fun p' => ?_, fun p' hp' => ?_⟩
        · by_cases hpp : p' = p
          · subst hpp; exact absurd ht (hno t)
          · simpa [Function.update_apply, hpp] using hi.one p' t ht
        · by_cases hpp : p' = p
          · subst hpp; simp [hno, hi.cnt p']
          · simpa [Function.update_apply, hpp] using hi.cnt p'
        · by_cases hpp : p' = p
          · subst hpp; exact absurd (hi.dn p' hp') hm
          · simpa [Function.update_apply, hpp] using hi.dn p' hp'
  | send q acc st =>
    rcases hinc : w.inc with _ | _
    · rcases hc : cur n m w.done with _ | p
      · have he : istep iz n m ok w (.send q acc st) = w := by simp [istep, hinc, hc]
        rw [he]; exact hi
      · obtain ⟨-, -, -, hnd, -⟩ := cur_spec hc
        by_cases hok : ok w.now p = true
        · have he : istep iz n m ok w (.send q acc st) =
              { w with log := (w.now, p) :: w.log,
                       eff := if (w.mem (p.1, p.2, w.tr p)).isNone && acc then p :: w.eff else w.eff,
                       mem := Function.update w.mem (p.1, p.2, w.tr p) (some ((w.mem (p.1, p.2, w.tr p)).getD acc)),
                       done := if st && (w.mem (p.1, p.2, w.tr p)).getD acc then Function.update w.done p true
                         else w.done,
                       inc := if st && !(w.mem (p.1, p.2, w.tr p)).getD acc then some p else none } := by
            simp only [istep, hinc, hc, target_iz, judged_iz, hok, keyOf_iz, ite_true]; rfl
          rw [he]
          refine ⟨fun p' t ht => ?_, fun p' => ?_, fun p' hp' => ?_⟩
          · by_cases hk : (p'.1, p'.2, t) = (p.1, p.2, w.tr p)
            · simp only [Prod.mk.injEq] at hk
              obtain ⟨h1, h2, rfl⟩ := hk
              have : p' = p := Prod.ext h1 h2
              subst this; rfl
            · exact hi.one p' t (by simpa [Function.update_apply, hk] using ht)
          · by_cases hpp : p' = p
            · subst hpp
              have hc0 := hi.cnt p'
              rcases hmk : w.mem (p'.1, p'.2, w.tr p') with _ | b
              · rw [hmk] at hc0
                cases acc <;> simp [hc0]
              · rw [hmk] at hc0
                simp [hc0]
            · have hk : (p'.1, p'.2, w.tr p') ≠ (p.1, p.2, w.tr p) := by
                intro hk; simp only [Prod.mk.injEq] at hk; exact hpp (Prod.ext hk.1 hk.2.1)
              have hu : Function.update w.mem (p.1, p.2, w.tr p) (some ((w.mem (p.1, p.2, w.tr p)).getD acc))
                  (p'.1, p'.2, w.tr p') = w.mem (p'.1, p'.2, w.tr p') := Function.update_of_ne hk _ _
              simp only [hu]
              rw [← hi.cnt p']
              split_ifs <;> simp [Ne.symm hpp]
          · by_cases hpp : p' = p
            · subst hpp
              have hd : (st && (w.mem (p'.1, p'.2, w.tr p')).getD acc) = true := by
                by_contra hne
                simp only [Bool.not_eq_true] at hne
                simp [hne, hnd] at hp'
              simp only [Bool.and_eq_true] at hd
              simp [hd.2]
            · have hk : (p'.1, p'.2, w.tr p') ≠ (p.1, p.2, w.tr p) := by
                intro hk; simp only [Prod.mk.injEq] at hk; exact hpp (Prod.ext hk.1 hk.2.1)
              simp only [Function.update_of_ne hk]
              apply hi.dn p'
              split_ifs at hp' <;> simpa [Function.update_apply, hpp] using hp'
        · have he : istep iz n m ok w (.send q acc st) = { w with inc := some p } := by
            simp [istep, hinc, hc, hok]
          rw [he]; exact ⟨hi.one, hi.cnt, hi.dn⟩
    · have he : istep iz n m ok w (.send q acc st) = w := by simp [istep, hinc]
      rw [he]; exact hi

theorem inv_run (n m : ℕ) (ok : ℕ → Pos → Bool) :
    ∀ (acts : List IA) (w : IW), Inv w → Inv (acts.foldl (istep iz n m ok) w)
  | [], _, h => h
  | x :: acts, _, h => inv_run n m ok acts _ (inv_step n m ok h x)

theorem inv0 : Inv iw0 := ⟨fun _ _ h => by simp [iw0] at h, fun _ => by simp [iw0], fun _ h => by simp [iw0] at h⟩

/-- Law (the draft: "a retry does not repeat a completed item: the try key carries the item index"): whatever the
deliveries, crashes, vendor answers, judgements and retries, every position's effect is applied at most once, and a
done position's exactly once. -/
theorem completed_item_paid_once (n m : ℕ) (ok : ℕ → Pos → Bool) (acts : List IA) (p : Pos) :
    (irun iz n m ok acts).eff.count p ≤ 1 ∧
      ((irun iz n m ok acts).done p = true → (irun iz n m ok acts).eff.count p = 1) := by
  have hi := inv_run n m ok acts iw0 inv0
  unfold irun
  refine ⟨by rw [hi.cnt p]; split_ifs <;> simp, fun hd => by rw [hi.cnt p, ite_eq_left_iff.2 (fun h => absurd (hi.dn p hd) h)]⟩

theorem done_step (n m : ℕ) (ok : ℕ → Pos → Bool) {w : IW} {p : Pos} (hd : w.done p = true) (x : IA) :
    (istep iz n m ok w x).done p = true ∧
      ∃ nw, (istep iz n m ok w x).log = nw ++ w.log ∧ ∀ e ∈ nw, e.2 ≠ p := by
  refine ⟨?_, ?_⟩
  · cases x with
    | tick => exact hd
    | retry =>
      rcases hinc : w.inc with _ | p'
      · simp [istep, hinc, hd]
      · by_cases hm : w.mem (p'.1, p'.2, w.tr p') = some true
        · simp [istep, hinc, hm, keyOf_iz, Function.update_apply, hd]
        · simp [istep, hinc, hm, keyOf_iz, hd]
    | send q acc st =>
      rcases hinc : w.inc with _ | _
      · rcases hc : cur n m w.done with _ | p'
        · simp [istep, hinc, hc, hd]
        · by_cases hok : ok w.now p' = true
          · simp only [istep, hinc, hc, target_iz, judged_iz, hok, ite_true]
            split_ifs <;> simp [Function.update_apply, hd]
          · simp [istep, hinc, hc, hok, hd]
      · simp [istep, hinc, hd]
  · rcases send_log n m ok w x with h | ⟨p', hc, -, -, h⟩
    · exact ⟨[], by simp [h], by simp⟩
    · refine ⟨[(w.now, p')], by simp [h], ?_⟩
      obtain ⟨-, -, -, hnd, -⟩ := cur_spec hc
      rintro e he rfl
      simp only [List.mem_singleton] at he
      subst he
      simp [hd] at hnd

/-- Law (the draft: "`retry` resumes at that item"): once a position's row is done, no later send (redeliveries,
crashes, incidents and retries included) is of that position. -/
theorem completed_never_resent (n m : ℕ) (ok : ℕ → Pos → Bool) (acts more : List IA) (p : Pos)
    (hd : (irun iz n m ok acts).done p = true) :
    ∃ nw, (irun iz n m ok (acts ++ more)).log = nw ++ (irun iz n m ok acts).log ∧ ∀ e ∈ nw, e.2 ≠ p := by
  unfold irun at hd ⊢
  rw [List.foldl_append]
  generalize acts.foldl (istep iz n m ok) iw0 = w at hd ⊢
  induction more generalizing w with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x more ih =>
    obtain ⟨hd', nw1, h1, hn1⟩ := done_step n m ok hd x
    obtain ⟨nw2, h2, hn2⟩ := ih _ hd'
    refine ⟨nw2 ++ nw1, by simp [List.foldl_cons, h2, h1], fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact hn2 e he
    · exact hn1 e he

/-! ### Item witnesses and controls -/

def yes : ℕ → Pos → Bool := fun _ _ => true

/-- Witness: a request applied whose answer was not stored (a crash after it left); the redelivery re-sends the same
key, the vendor answers from its memory: one effect, the row done. -/
theorem crash_resend_one_effect :
    let w := irun iz 1 1 yes [.send (0, 0) true false, .send (0, 0) true true]
    w.eff = [(0, 0)] ∧ w.log.length = 2 ∧ w.done (0, 0) = true := by decide

/-- Witness: two items of one call; the vendor refuses item 1's try 0, the run is `incident` at item 1; the retry's
read finds no effect and opens try 1, which is applied; item 0 was sent once. -/
theorem retry_resumes_at_item :
    let w := irun iz 2 1 yes [.send (0, 0) true true, .send (0, 0) false true, .retry, .send (0, 0) true true]
    w.eff = [(1, 0), (0, 0)] ∧ w.log.map (·.2) = [(1, 0), (1, 0), (0, 0)] ∧ w.tr (1, 0) = 1 ∧
      w.mem (1, 0, 0) = some false ∧ w.mem (1, 0, 1) = some true ∧ w.inc = none := by decide

/-- The rows refuse every request at instant 1 and let everything in after. -/
def blip : ℕ → Pos → Bool := fun t _ => t ≠ 1

/-- Witness: a request applied, its answer lost (crash); the rows then refuse the redelivery's judgement, so the run
is `incident`; the retry's read finds the effect and ends the row done: no new try, no second payment. -/
theorem retry_reads_before_new_try :
    let w := irun iz 1 1 blip [.send (0, 0) true false, .tick, .send (0, 0) true true, .retry]
    w.eff = [(0, 0)] ∧ w.done (0, 0) = true ∧ w.tr (0, 0) = 0 ∧ w.inc = none := by decide

/-- Control (`item` off: the key is `run:step:sub:try`): item 1's call carries item 0's key; the vendor dedups it,
item 1's row is done and it was never paid. z0 pays each. -/
theorem key_without_item_skips_payment :
    let acts : List IA := [.send (0, 0) true true, .send (0, 0) true true]
    let w := irun { item := false } 2 1 yes acts
    w.done (1, 0) = true ∧ w.eff.count (1, 0) = 0 ∧
      (irun iz 2 1 yes acts).eff = [(1, 0), (0, 0)] := by decide

/-- Item 1 is refused at instant 0, admitted after (its rows fixed). -/
def fixLater : ℕ → Pos → Bool := fun t p => p ≠ (1, 0) || t ≠ 0

/-- Control (`rows` off: a retry re-enters the step with a step-level try): item 0 paid, item 1 refused, the rows
fixed, a retry: item 0 is sent again under a new key and paid twice. z0 resumes at item 1. -/
theorem retry_reenters_pays_twice :
    let acts : List IA := [.send (0, 0) true true, .send (0, 0) true true, .tick, .retry,
      .send (0, 0) true true, .send (0, 0) true true]
    (irun { rows := false } 2 1 fixLater acts).eff.count (0, 0) = 2 ∧
      (irun iz 2 1 fixLater acts).eff = [(1, 0), (0, 0)] := by decide

/-- The rows refuse item 1's record. -/
def notItem1 : ℕ → Pos → Bool := fun _ p => p.1 != 1

/-- Control (`perItem` off: item 0's judgement reused): item 1, refused by the rows, is sent; z0 makes the run
`incident` at item 1 and sends nothing for it. -/
theorem judged_once_sends_refused_item :
    let acts : List IA := [.send (0, 0) true true, .send (0, 0) true true]
    (irun { perItem := false } 2 1 notItem1 acts).log = [(0, (1, 0)), (0, (0, 0))] ∧ notItem1 0 (1, 0) = false ∧
      (irun iz 2 1 notItem1 acts).log = [(0, (0, 0))] ∧ (irun iz 2 1 notItem1 acts).inc = some (1, 0) := by decide

/-- Control (`seq` off: a delivery may pick any position not done): item 1 is sent before item 0 is done; on the same
actions z0 sends item 0. -/
theorem parallel_breaks_order :
    (irun { seq := false } 2 1 yes [.send (1, 0) true true]).log = [(0, (1, 0))] ∧
      (irun { seq := false } 2 1 yes [.send (1, 0) true true]).done (0, 0) = false ∧
      (irun iz 2 1 yes [.send (1, 0) true true]).log = [(0, (0, 0))] := by decide

/-! ## The two machines composed (review of 18.57, M1)

One state holds the step row's snapshot machine (z0's `sz`) and the item rows. An item action runs only while the row
stores a snapshot of items `xs`, with `n = xs.length`; on no snapshot, or on the stored incident `each_too_many`, it
changes nothing. So the free `n` of the item laws is the stored snapshot's length. -/

/-- The composed state: the step row with the deliveries, and the item rows. -/
structure CW (α : Type) where
  s : SW α
  i : IW

inductive CA
  | snap (x : SA)
  | item (x : IA)

def cstep {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool) (w : CW α) : CA → CW α
  | .snap x => { w with s := sstep sz lst set w.s x }
  | .item x =>
    match w.s.row.out with
    | some (some xs) => { w with i := istep iz xs.length m ok w.i x }
    | _ => w

def crun {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool) (acts : List CA) : CW α :=
  acts.foldl (cstep lst set m ok) ⟨sw0, iw0⟩

/-- The composed invariant: the deliveries are fresh; with no snapshot or the incident stored, the item rows are
untouched; every send was to an item of the stored snapshot. -/
structure CInv {α : Type} (w : CW α) : Prop where
  fresh : Fresh w.s
  idle : (w.s.row.out = none ∨ w.s.row.out = some none) → w.i = iw0
  inSnap : ∀ xs, w.s.row.out = some (some xs) → ∀ e ∈ w.i.log, e.2.1 < xs.length

theorem cinv_step {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool) {w : CW α}
    (h : CInv w) (x : CA) : CInv (cstep lst set m ok w x) := by
  cases x with
  | snap x =>
    obtain ⟨hf, hk⟩ := fresh_step lst set h.fresh x
    rcases ho : w.s.row.out with _ | y
    · have hi := h.idle (Or.inl ho)
      exact ⟨hf, fun _ => hi, fun xs _ e he => by simp [cstep, hi, iw0] at he⟩
    · have ho' := hk y ho
      refine ⟨hf, fun hn => h.idle (Or.inr ?_), fun xs hx => h.inSnap xs (ho.trans ?_)⟩
      · simp only [cstep, ho', Option.some.injEq, reduceCtorEq, false_or] at hn; rw [ho, hn]
      · simpa only [cstep, ho'] using hx
  | item x =>
    rcases ho : w.s.row.out with _ | _ | xs
    · simpa [cstep, ho] using h
    · simpa [cstep, ho] using h
    · simp only [cstep, ho]
      refine ⟨h.fresh, fun hn => by simp [ho] at hn, fun ys hy e he => ?_⟩
      simp only [ho, Option.some.injEq] at hy; subst hy
      rcases send_log xs.length m ok w.i x with h' | ⟨p, -, -, -, h'⟩
      · rw [h'] at he; exact h.inSnap _ ho e he
      · rw [h'] at he
        rcases List.mem_cons.1 he with rfl | he
        · exact (items_in_order xs.length m ok w.i x _ h').1
        · exact h.inSnap _ ho e he

theorem cinv_run {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool) (acts : List CA) :
    CInv (crun lst set m ok acts) := by
  unfold crun
  suffices ∀ (acts : List CA) (w : CW α), CInv w → CInv (acts.foldl (cstep lst set m ok) w) from
    this acts _ ⟨fun _ _ _ _ hb => by simp [sw0] at hb, fun _ => rfl, fun _ h => by simp [sw0] at h⟩
  intro acts
  induction acts with
  | nil => exact fun _ h => h
  | cons x acts ih => exact fun w h => ih _ (cinv_step lst set m ok h x)

/-- Law (the draft: "A longer list is an incident, `each_too_many`"; the World line "runs no item"): once the step
row stores the incident, the run has sent no item, applied no effect, and no item row moved, whatever was
interleaved before or after. -/
theorem incident_runs_nothing {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool)
    (acts : List CA) (h : (crun lst set m ok acts).s.row.out = some none) : (crun lst set m ok acts).i = iw0 :=
  (cinv_run lst set m ok acts).idle (Or.inr h)

/-- Law (the draft: "Before the first item runs, the step row stores the item ids"): while no snapshot is stored,
no item is sent and no item row moved. -/
theorem no_item_before_snapshot {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool)
    (acts : List CA) (h : (crun lst set m ok acts).s.row.out = none) : (crun lst set m ok acts).i = iw0 :=
  (cinv_run lst set m ok acts).idle (Or.inl h)

/-- Law (`items_in_order`'s "a position of the snapshot", composed): every send of the run went to an item of the
snapshot the step row stores, by its position in it. -/
theorem sends_within_snapshot {α : Type} (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool)
    (acts : List CA) (xs : List α) (h : (crun lst set m ok acts).s.row.out = some (some xs)) :
    ∀ e ∈ (crun lst set m ok acts).i.log, e.2.1 < xs.length :=
  (cinv_run lst set m ok acts).inSnap xs h

/-- Witness: with a setting of 2, a list of 3 stores the incident, and the item actions after it send nothing; a
list of 2 stores the snapshot and its first item is sent. -/
theorem incident_witness :
    (crun (fun _ => [1, 2, 3]) (fun _ => 2) 1 yes [.snap (.read 0), .snap (.commit 0), .item (.send (0, 0) true true)]).i.log = [] ∧
    (crun (fun _ => [1, 2]) (fun _ => 2) 1 yes [.snap (.read 0), .snap (.commit 0), .item (.send (0, 0) true true)]).i.log ≠ [] := by
  decide

/-- The mutant of `cstep` with the link dropped: an item action runs whatever the row stores, on a free `n`. -/
def cstepFree {α : Type} (n : ℕ) (lst : ℕ → List α) (set : ℕ → ℕ) (m : ℕ) (ok : ℕ → Pos → Bool) (w : CW α) :
    CA → CW α
  | .snap x => { w with s := sstep sz lst set w.s x }
  | .item x => { w with i := istep iz n m ok w.i x }

/-- Control: the run of `incident_witness`'s first half through the mutant stores the incident and still sends an item
(`incident_runs_nothing` fails); z0's `cstep` on the same actions sends nothing. -/
theorem free_n_runs_after_incident :
    let acts : List CA := [.snap (.read 0), .snap (.commit 0), .item (.send (0, 0) true true)]
    let w := (acts.foldl (cstepFree 3 (fun _ => [1, 2, 3]) (fun _ => 2) 1 yes) ⟨sw0, iw0⟩ : CW ℕ)
    w.s.row.out = some none ∧ w.i.log ≠ [] ∧
      (crun (fun _ => [1, 2, 3]) (fun _ => 2) 1 yes acts : CW ℕ).i.log = [] := by
  decide

end Z0laws.FlowEach

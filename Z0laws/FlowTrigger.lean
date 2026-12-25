import Mathlib.Tactic
import Z0laws.FlowWait

/-!
# FlowTrigger: a trigger is judged at the write, against the versions active in the write's transaction; one run per
(event, version); a flow never triggers itself (story L111, rewritten by L-158 for `docs/flow-engine-draft.md`)

Source: `docs/flow-engine-draft.md` §2, §4, §5 of the hub; plan `tools/briefs/plan-158.md` §3 item 3 and the owner's
rulings of 2026-12-05 (Q3: a client start needs the active version, a record the starter can read and true criteria;
Q4: criteria read `$input` only, replaced by 18.56 (`docs/epics/18-design/18.56.md`, closes D165): criteria read both
images of the write, `$old` and `$new`, judged in the write's transaction; Q5: the save check `self_trigger` stays). The draft: `trigger` is `type` (the event
of an operation) and `criteria`, or empty: started by hand only; "`trigger_key` duy nhất nên một event chỉ tạo một
run". `actorKinds` is gone: "only what an agent created" is a criterion on the record's `created_kind`.

**P1 (accepted by Calvin on 2026-12-04).** `Match` lists the active versions of the write's event type in the write's
own transaction (`Read.inTx`). The laws of the activation order (`activated_then_fires`, `retired_never_fires`) are
stated for `Read.inTx` only; the control `cached_subscriptions_miss` shows a `Match` reading a copy taken by an earlier
transaction (`Read.cached`, refreshed by `Tx.refresh`) missing a write serialized after the activation.
`judged_at_write` and the run laws hold for both readings.

Model. Transactions in their serial order (SERIALIZABLE gives one): `activate v subs` (version `v` becomes active;
`subs` is what `Match` reads of it: its `trigger_type`, none for a version started by hand only, and its criteria; the
draft has one per version, the list is the general case), `retire v`, `refresh` (the cache's reload), `write w` (the
app's write of the record `w.id`: its event type `(res, op)` and `$input`, the record after it; `$old` is the record
as stored when the write is serialized, and the write stores `$input` in its place), `post ev v allowed` (one delivery's
`POST /flow_runs` for version `v` of event `ev`; `allowed` is the flow account's `Allowed(Get)` there, any value),
`save id r` (the record `id` as a write leaves it), `start v id sg fg` (a client's `POST /flow_runs {flow_version_id,
trigger_record_id}`: `sg`, `fg` the starter's and the flow's `Get`, any functions, APPLIED to the record as stored at
that point; a run when both hold, `v` is active there and its criteria hold on the record, `startOK`). Criteria are
`Option Rec → Option Rec → Bool` (18.56): `$old` then `$new`; a client start has no write, so it judges `$old` absent
and `$new` the stored record. `Eng.uniq` is the Unique `trigger_key = event:version`.

Laws.
* `judged_at_write`: after any transactions before and after a write, the tags of its event are `fires` of the write
  against what its `Match` read at the write and the row it replaced, whatever came after (a patch of the record, an
  activation, a retire, deliveries).
* 18.56 `old_is_the_replaced_row`: a write of a record that an earlier write left, with no write or save of it between
  in the serial order, is judged with `$old` = that earlier write's row. `one_transition_one_tag`: so with an edge
  criterion (true only when a predicate holds on `$old` and fails on `$new`, a threshold) two such writes are never both
  tagged `v`. Witness `threshold_one_run` (12 to 9 to 8: one tag; 8 to 5, 12 to 11: none). Controls
  `old_from_new_breaks` (`$old` read from the new row: the crossing never fires) and `old_from_stale_read_breaks`
  (`$old` from a read before the write: two concurrent patches from 12 both fire).
* `activated_then_fires` (P1): a write serialized after `activate v`, with no `retire v` between, whose type is the
  version's `trigger_type` and whose `$input` meets its criteria, is tagged `v`.
* `before_activation_never_fires`: a write serialized when `v` is not active is never tagged `v`, whatever is
  activated later. `retired_never_fires` (P1): the same after `retire v`.
* `one_run_per_event`: with the Unique key, the runs hold each `(event, version)` at most once, and only a tagged one
  (`runs_tagged`), under any deliveries; `delivered_runs`: an allowed delivery of a tagged pair leaves a run of it.
* `self_trigger_never_fires` (Q5): if every activation of `v` has trigger type `trig` (or none) and the definition
  passed `self_trigger` (no operation its steps call has type `trig`), a write made by `v`'s run is never tagged `v`.
* `client_start_needs_all` (Q3; the record `x` it judges is the input, the fields BOTH gets show: `FlowMask`
  `manual_start_masked`, L-158c): a client start makes a run exactly when the starter's `Get`, the flow's `Get`, `v`
  active and its criteria hold, all on the record as stored when the start is serialized. Witness and controls
  `client_start_controls` (one conjunct false each; criteria on a stale read; a retired version; a version never
  activated) and `client_start_stale_get`.
* L115 `event_type_injective`: the string `Event.Type()` names the pair `(res, op)` (section at the end).
* L-158b (draft §2, §5 item 13; Calvin 2026-12-06, one live run per flow and record): `wake_any_version` (the write's
  wake half reads the waiting rows, never the active versions: a waiting run of a retired version is woken;
  control `FlowWait.active_tag_loses_retired`); `create_once_and_settle_once` (the create half: one run per (event,
  version), only tagged; the wake half: a wait settles once under any redelivery; two separate models side by side,
  not one joint event); `one_live_run_per_record` (with the option on, the partial unique index on (flow, record) of
  live runs: at most one live run per (flow, record); a second create is skipped with a log line, OWNER-1 (A); two
  flows each have one; witness `one_live_run_witness`, control `option_off_two_live`). The option is per FLOW (lead
  ruling 2026-12-06): `flows.one_run_per_record`, an explicit boolean, default TRUE, set at the flow's creation, never
  recomputed when a version adds a `wait`, copied to each run; a change is refused while any run of the flow is live
  (a Hook on `flows`). So every create of a flow carries the same value while any run of it is live, which is part 2's
  hypothesis; the Go tests: v1 live, v2 activated, a second trigger on the record is skipped; a change refused while a
  run is live.
"Serialized after" is the serial order SERIALIZABLE gives, not the commit order. Structural laws: `one_run_per_event`
is the Unique guard of `step`, and `delivery_time_match_misses` is one hand-built evaluation of `fires`; the
conformance tests (T3) carry them.
Non-vacuity: `refund_fires`, `refund_patch_after_write_runs` (created `web`, patched to `import` before delivery, two
deliveries: one run), `refund_other_channel`, `agent_created_only` (Q4), `manual_only_version`.
Controls: `cached_subscriptions_miss` (P1), `no_unique_two_runs`, `delivery_time_match_misses` (a match judged at
delivery, on the record as it is then), `self_trigger_loops` (a step that calls the trigger's operation: its write is
tagged `v`).

What these laws do NOT say. That a tagged event is delivered at all (the outbox's liveness, L88). That `Allowed(Get)`
is stable between deliveries. Loops between two flows: `self_trigger` is one version's check (deferred). That
activating `v` retires the flow's other active version (the version life, shared with `decision_versions`); here
`retire` is its own transaction. A client start's repeat (its `Idempotency-Key`); who may start (a create row on
`flow_runs`, judged like any write). That `fires` is the Go `Match` (no bridge). Writes of `flow_*` (outside the model).

The world the Go must make true: `trigger_type` is a server column of `flow_versions` taken from the definition;
P1, the write's `Match` lists the active versions of the write's event type in the write's own transaction (never a
cache), judges their criteria on the write's own two images (18.56: `$old` the row the write's own read replaced, in
the same transaction, never a GET before it; `$new` the row it leaves; each `.write` here is a transaction of its own,
so when a Hook or an action writes one record twice in one transaction, the second write's `$old` is the row as
stored just before that write, inside the transaction, i.e. the first write's row, not the row at its start), and the outbox row is written in that transaction
with exactly the tags `Match` returned; `trigger_key` is a Unique constraint and 409 counts as done; an operation's
write has the event type of its operationId (`move.go:38`); `self_trigger` checks every operationId the definition
calls (T1). A client start, in the create Hook's transaction: `v` must be the active version (else 422), `Allowed(Get)`
as the starter (else 404) and as the flow, the record read in that transaction, the criteria on it with `$old` absent (else 422: a threshold flow answers
`criteria_not_met`); the run
stores `input` from that read (T3).
-/

namespace Z0laws.FlowTrigger

/-- A record (the fields the example's criteria read; `kind` is the system column `created_kind`). -/
structure Rec where
  channel : Nat
  amount : Nat
  kind : Nat

/-- An active version as `Match` reads it: its `trigger_type` (none: started by hand only) and its criteria, which
read the two images of the write (18.56): `$old`, the row the write replaced, then `$new` (= `$input`), the row it
leaves; none when there is none (`$old` of a create, `$new` of a delete). -/
structure Sub where
  ver : Nat
  trig : Option (Nat × Nat)
  crit : Option Rec → Option Rec → Bool

/-- An app write: its event type `(res, op)`, the record `id` it writes, and `$input`, the record after the write. -/
structure W where
  res : Nat
  op : Nat
  id : Nat
  input : Option Rec

inductive Tx
  | activate (v : Nat) (subs : List Sub)
  | retire (v : Nat)
  | refresh
  | write (w : W)
  | post (ev v : Nat) (allowed : Bool)
  | save (id : Nat) (r : Option Rec)
  | start (v id : Nat) (starterGet flowGet : Rec → Bool)

inductive Read | inTx | cached

structure Eng where
  read : Read
  uniq : Bool

/-- The plan's engine: P1 and the Unique key. -/
def plan : Eng := ⟨.inTx, true⟩

structure Store where
  subs : List Sub
  cache : List Sub
  rows : List (Nat × List Nat)
  runs : List (Nat × Nat)
  next : Nat
  recs : Nat → Option Rec
  cruns : List (Nat × Nat)

def init : Store := ⟨[], [], [], [], 0, fun _ => none, []⟩

/-- A client start's check, in its transaction: on the record as stored at that point of the serial order, the
starter's `Get`, the flow's `Get`, and `v` active there with its criteria true of the record. -/
def startOK (st : Store) (v id : Nat) (sg fg : Rec → Bool) : Bool :=
  match st.recs id with
    | some x => sg x && fg x && st.subs.any fun s => s.ver == v && s.crit none (some x)
    | none => false

/-- The flow handler's `Match`: the active versions whose `trigger_type` is the write's event type and whose criteria
hold on `old` (the row the write replaced) and `$input`. -/
def fires (subs : List Sub) (old : Option Rec) (w : W) : List Nat :=
  (subs.filter fun s => s.trig == some (w.res, w.op) && s.crit old w.input).map (·.ver)

def tagsOf (st : Store) (ev : Nat) : List Nat := ((st.rows.find? (·.1 == ev)).map (·.2)).getD []

def seen (g : Eng) (st : Store) : List Sub :=
  match g.read with
  | .inTx => st.subs
  | .cached => st.cache

def step (g : Eng) (st : Store) : Tx → Store
  | .activate v subs => { st with subs := st.subs ++ subs.map fun s => { s with ver := v } }
  | .retire v => { st with subs := st.subs.filter (·.ver != v) }
  | .refresh => { st with cache := st.subs }
  | .write w =>
    let t := fires (seen g st) (st.recs w.id) w
    { st with rows := if t = [] then st.rows else st.rows ++ [(st.next, t)], next := st.next + 1,
              recs := fun j => if j = w.id then w.input else st.recs j }
  | .post ev v ok =>
    if ok && (tagsOf st ev).contains v && !(g.uniq && st.runs.contains (ev, v)) then
      { st with runs := st.runs ++ [(ev, v)] }
    else st
  | .save id r => { st with recs := fun j => if j = id then r else st.recs j }
  | .start v id sg fg => if startOK st v id sg fg then { st with cruns := st.cruns ++ [(v, id)] } else st

def exec (g : Eng) (h : List Tx) : Store := h.foldl (step g) init

theorem exec_append (g : Eng) (h₁ h₂ : List Tx) : exec g (h₁ ++ h₂) = h₂.foldl (step g) (exec g h₁) := by
  simp [exec, List.foldl_append]

/-! ## Rows: the tags of an event never change after its write -/

def RowsOk (st : Store) : Prop := ∀ x ∈ st.rows, x.1 < st.next

theorem tagsOf_append_other {rows : List (Nat × List Nat)} {ev n : Nat} {t : List Nat} (hne : n ≠ ev) :
    ((rows ++ [(n, t)]).find? (·.1 == ev)) = rows.find? (·.1 == ev) := by
  rw [List.find?_append]
  cases rows.find? (·.1 == ev) <;> simp [List.find?, beq_eq_false_iff_ne.2 hne]

theorem find_none_of_lt {st : Store} (hr : RowsOk st) : st.rows.find? (·.1 == st.next) = none := by
  rw [List.find?_eq_none]
  intro x hx; have := hr x hx; simp; omega

theorem step_rows (g : Eng) (st : Store) (t : Tx) (hr : RowsOk st) :
    RowsOk (step g st t) ∧ st.next ≤ (step g st t).next ∧ ∀ ev < st.next, tagsOf (step g st t) ev = tagsOf st ev := by
  cases t with
  | write w =>
    simp only [step]
    split_ifs with he
    · exact ⟨fun x hx => Nat.lt_succ_of_lt (hr x hx), by simp, fun _ _ => rfl⟩
    · refine ⟨fun x hx => ?_, by simp, fun ev hev => ?_⟩
      · simp at hx; rcases hx with hx | rfl
        · exact Nat.lt_succ_of_lt (hr x hx)
        · simp
      · simp only [tagsOf]; rw [tagsOf_append_other (by omega)]
  | post ev v ok =>
    simp only [step]; split_ifs
    · exact ⟨hr, le_rfl, fun _ _ => rfl⟩
    · exact ⟨hr, le_rfl, fun _ _ => rfl⟩
  | activate | retire | refresh | save => exact ⟨hr, le_rfl, fun _ _ => rfl⟩
  | start => simp only [step]; split_ifs <;> exact ⟨hr, le_rfl, fun _ _ => rfl⟩

theorem fold_rows (g : Eng) : ∀ (h : List Tx) (st : Store), RowsOk st →
    RowsOk (h.foldl (step g) st) ∧ st.next ≤ (h.foldl (step g) st).next ∧
      ∀ ev < st.next, tagsOf (h.foldl (step g) st) ev = tagsOf st ev
  | [], st, hr => ⟨hr, le_rfl, fun _ _ => rfl⟩
  | t :: h, st, hr => by
    obtain ⟨h1, h2, h3⟩ := step_rows g st t hr
    obtain ⟨k1, k2, k3⟩ := fold_rows g h _ h1
    exact ⟨k1, h2.trans k2, fun ev hev => (k3 ev (by omega)).trans (h3 ev hev)⟩

theorem rows_ok (g : Eng) (h : List Tx) : RowsOk (exec g h) :=
  (fold_rows g h init (by simp [RowsOk, init])).1

theorem write_tags (g : Eng) (st : Store) (hr : RowsOk st) (w : W) :
    tagsOf (step g st (.write w)) st.next = fires (seen g st) (st.recs w.id) w := by
  simp only [step, tagsOf]
  split_ifs with he
  · simp [find_none_of_lt hr, he]
  · rw [List.find?_append, find_none_of_lt hr]; simp

/-- Law: the tags of a write's event are `fires` of that write against the subscriptions its `Match` read at the write
and the row it replaced (`$old`, the record as stored when the write is serialized), whatever any later transaction
does. -/
theorem judged_at_write (g : Eng) (h₁ h₂ : List Tx) (w : W) :
    tagsOf (exec g (h₁ ++ .write w :: h₂)) (exec g h₁).next =
      fires (seen g (exec g h₁)) ((exec g h₁).recs w.id) w := by
  rw [exec_append, List.foldl_cons]
  have hr := rows_ok g h₁
  rw [(fold_rows g h₂ _ (step_rows g _ (.write w) hr).1).2.2 _ (by simp [step]), write_tags g _ hr w]

/-! ## The activation order (P1) -/

theorem fires_mem {subs : List Sub} {old : Option Rec} {w : W} {s : Sub} (hs : s ∈ subs)
    (hm : s.trig = some (w.res, w.op) ∧ s.crit old w.input = true) : s.ver ∈ fires subs old w := by
  simp only [fires, List.mem_map, List.mem_filter]
  exact ⟨s, ⟨hs, by simp [hm.1, hm.2]⟩, rfl⟩

theorem mem_fires_crit {subs : List Sub} {old : Option Rec} {w : W} {v : Nat} (h : v ∈ fires subs old w) :
    ∃ s ∈ subs, s.ver = v ∧ s.crit old w.input = true := by
  simp only [fires, List.mem_map, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨s, ⟨hs, -, hc⟩, rfl⟩ := h
  exact ⟨s, hs, rfl, hc⟩

theorem mem_fires {subs : List Sub} {old : Option Rec} {w : W} {v : Nat} (h : v ∈ fires subs old w) :
    ∃ s ∈ subs, s.ver = v := by
  obtain ⟨s, hs, hv, -⟩ := mem_fires_crit h
  exact ⟨s, hs, hv⟩

/-- The transaction is not `retire v`. -/
def notRetire (v : Nat) : Tx → Bool
  | .retire u => u != v
  | _ => true

/-- The transaction is not `activate v _`. -/
def notActivate (v : Nat) : Tx → Bool
  | .activate u _ => u != v
  | _ => true

theorem keep_sub (g : Eng) (v : Nat) (s : Sub) (hv : s.ver = v) :
    ∀ (h : List Tx) (st : Store), h.all (notRetire v) = true → s ∈ st.subs → s ∈ (h.foldl (step g) st).subs
  | [], _, _, hs => hs
  | t :: h, st, ha, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine keep_sub g v s hv h _ ha.2 ?_
    cases t with
    | activate => simp [step, hs]
    | retire u => simp [notRetire] at ha; simp [step, hs, hv, Ne.symm ha.1]
    | refresh => exact hs
    | write | save => exact hs
    | post | start => simp only [step]; split_ifs <;> exact hs

/-- Law (P1): a write serialized after `activate v subs`, with no `retire v` between, whose snapshot meets one of the
activation's rows, is tagged `v`. -/
theorem activated_then_fires (h₁ h₂ h₃ : List Tx) (v : Nat) (subs : List Sub) (w : W) (s : Sub) (hs : s ∈ subs)
    (hm : s.trig = some (w.res, w.op) ∧ s.crit ((exec plan (h₁ ++ .activate v subs :: h₂)).recs w.id) w.input = true)
    (hr : h₂.all (notRetire v) = true) :
    v ∈ tagsOf (exec plan ((h₁ ++ .activate v subs :: h₂) ++ .write w :: h₃))
      (exec plan (h₁ ++ .activate v subs :: h₂)).next := by
  rw [judged_at_write]
  have hin : { s with ver := v } ∈ (exec plan (h₁ ++ [.activate v subs])).subs := by
    rw [exec_append]; simp only [List.foldl_cons, List.foldl_nil, step, List.mem_append, List.mem_map]
    exact Or.inr ⟨s, hs, rfl⟩
  have := keep_sub plan v _ rfl h₂ _ hr hin
  rw [← exec_append, List.append_assoc, List.singleton_append] at this
  exact fires_mem (w := w) this hm

theorem no_sub_kept (g : Eng) (v : Nat) :
    ∀ (h : List Tx) (st : Store), h.all (notActivate v) = true → (∀ s ∈ st.subs, s.ver ≠ v) →
      ∀ s ∈ (h.foldl (step g) st).subs, s.ver ≠ v
  | [], _, _, hs => hs
  | t :: h, st, ha, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine no_sub_kept g v h _ ha.2 ?_
    cases t with
    | activate u subs =>
      simp [notActivate] at ha
      intro s hs'; simp [step] at hs'
      rcases hs' with hs' | ⟨a, _, rfl⟩
      · exact hs s hs'
      · exact ha.1
    | retire u => intro s hs'; simp [step] at hs'; exact hs s hs'.1
    | refresh => exact hs
    | write | save => exact hs
    | post | start => simp only [step]; split_ifs <;> exact hs

theorem cache_no_sub (v : Nat) :
    ∀ (h : List Tx) (st : Store), h.all (notActivate v) = true → (∀ s ∈ st.subs, s.ver ≠ v) →
      (∀ s ∈ st.cache, s.ver ≠ v) → ∀ s ∈ (h.foldl (step plan) st).cache, s.ver ≠ v
  | [], _, _, _, hc => hc
  | t :: h, st, ha, hs, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine cache_no_sub v h _ ha.2 (no_sub_kept plan v [t] st (by simp [ha.1]) hs) ?_
    cases t with
    | refresh => exact hs
    | post | start => simp only [step]; split_ifs <;> exact hc
    | _ => exact hc

/-- Law: a write serialized when no row of `v` is in the store is never tagged `v`, whatever comes later (an
activation of `v` included). Holds for any reading of the subscriptions. -/
theorem before_activation_never_fires (g : Eng) (h₁ h₂ : List Tx) (v : Nat) (w : W)
    (hn : (∀ s ∈ (exec g h₁).subs, s.ver ≠ v) ∧ ∀ s ∈ (exec g h₁).cache, s.ver ≠ v) :
    v ∉ tagsOf (exec g (h₁ ++ .write w :: h₂)) (exec g h₁).next := by
  rw [judged_at_write]
  intro hv
  obtain ⟨s, hs, rfl⟩ := mem_fires hv
  cases hg : g.read <;> simp only [seen, hg] at hs
  · exact hn.1 s hs rfl
  · exact hn.2 s hs rfl

/-- The store before any transaction holds no row; with no `activate v` in `h₁`, no row of `v` at its end. -/
theorem never_activated (h₁ : List Tx) (v : Nat) (ha : h₁.all (notActivate v) = true) :
    (∀ s ∈ (exec plan h₁).subs, s.ver ≠ v) ∧ ∀ s ∈ (exec plan h₁).cache, s.ver ≠ v :=
  ⟨no_sub_kept plan v h₁ init ha (by simp [init]), cache_no_sub v h₁ init ha (by simp [init]) (by simp [init])⟩

/-- Law (P1): a write serialized after `retire v`, with no new `activate v` between, is never tagged `v`. -/
theorem retired_never_fires (h₁ h₂ h₃ : List Tx) (v : Nat) (w : W) (ha : h₂.all (notActivate v) = true) :
    v ∉ tagsOf (exec plan ((h₁ ++ .retire v :: h₂) ++ .write w :: h₃)) (exec plan (h₁ ++ .retire v :: h₂)).next := by
  rw [judged_at_write]
  intro hv
  obtain ⟨s, hs, hsv⟩ := mem_fires hv
  simp only [seen, plan] at hs
  have h0 : ∀ s ∈ (exec plan (h₁ ++ [.retire v])).subs, s.ver ≠ v := by
    rw [exec_append]; intro s hs; simp [step] at hs; exact hs.2
  have := no_sub_kept plan v h₂ _ ha h0
  rw [← exec_append, List.append_assoc, List.singleton_append] at this
  exact this s hs hsv

/-! ## One run per (version, event) -/

def RunsOk (st : Store) : Prop := st.runs.Nodup ∧ ∀ x ∈ st.runs, x.2 ∈ tagsOf st x.1

theorem tagged_lt {st : Store} (hr : RowsOk st) {ev v : Nat} (h : v ∈ tagsOf st ev) : ev < st.next := by
  simp only [tagsOf] at h
  cases hf : st.rows.find? (·.1 == ev) with
  | none => simp [hf] at h
  | some x =>
    have := List.find?_some hf; have hx := hr x (List.mem_of_find?_eq_some hf)
    simp at this; omega

theorem step_runs (st : Store) (t : Tx) (hr : RowsOk st) (hu : RunsOk st) : RunsOk (step plan st t) := by
  obtain ⟨_, _, ht⟩ := step_rows plan st t hr
  have keep : ∀ x ∈ st.runs, x.2 ∈ tagsOf (step plan st t) x.1 := fun x hx => by
    rw [ht _ (tagged_lt hr (hu.2 x hx))]; exact hu.2 x hx
  cases t with
  | post ev v ok =>
    simp only [step] at keep ⊢
    split_ifs at keep ⊢ with hc
    · simp only [plan, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, Bool.true_and] at hc
      refine ⟨List.nodup_append.2 ⟨hu.1, by simp, ?_⟩, fun x hx => ?_⟩
      · intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; rintro rfl; have := hc.2; simp at this; exact this ha
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact keep x hx
        · exact hc.1.2
    · exact ⟨hu.1, keep⟩
  | activate | retire | refresh | write | save => exact ⟨hu.1, keep⟩
  | start =>
    simp only [step] at keep ⊢
    split_ifs at keep ⊢ <;> exact ⟨hu.1, keep⟩

theorem fold_runs : ∀ (h : List Tx) (st : Store), RowsOk st → RunsOk st → RunsOk (h.foldl (step plan) st)
  | [], _, _, hu => hu
  | t :: h, st, hr, hu => fold_runs h _ (step_rows plan st t hr).1 (step_runs st t hr hu)

/-- Law: under any transactions, any number of deliveries by any number of runners included, with the Unique key, each
`(event, version)` has at most one run. -/
theorem one_run_per_event (h : List Tx) : (exec plan h).runs.Nodup :=
  (fold_runs h init (by simp [RowsOk, init]) (by simp [RunsOk, init])).1

/-- Law: every run is of a version its event was tagged with. -/
theorem runs_tagged (h : List Tx) (ev v : Nat) (hx : (ev, v) ∈ (exec plan h).runs) : v ∈ tagsOf (exec plan h) ev :=
  (fold_runs h init (by simp [RowsOk, init]) (by simp [RunsOk, init])).2 _ hx

theorem runs_grow (g : Eng) : ∀ (h : List Tx) (st : Store) (x : Nat × Nat), x ∈ st.runs → x ∈ (h.foldl (step g) st).runs
  | [], _, _, hx => hx
  | t :: h, st, x, hx => by
    refine runs_grow g h _ x ?_
    cases t with
    | post => simp only [step]; split_ifs <;> simp [hx]
    | start => simp only [step]; split_ifs <;> exact hx
    | _ => exact hx

/-- Law: an allowed delivery of a tagged pair leaves a run of it, whatever follows. -/
theorem delivered_runs (h₁ h₂ : List Tx) (ev v : Nat) (ht : v ∈ tagsOf (exec plan h₁) ev) :
    (ev, v) ∈ (exec plan (h₁ ++ .post ev v true :: h₂)).runs := by
  rw [exec_append, List.foldl_cons]
  refine runs_grow plan h₂ _ _ ?_
  simp only [step]
  split_ifs with hc
  · simp
  · simp only [plan, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      not_and, Bool.not_eq_false] at hc
    exact hc ht

/-! ## `self_trigger` -/

/-- A definition's operations, as event types: the steps' calls. -/
structure Def where
  calls : List (Nat × Nat)

/-- The save check `self_trigger`: no operation the definition calls has the trigger's event type. -/
def selfTriggerOk (trig : Nat × Nat) (d : Def) : Bool := !d.calls.contains trig

/-- Every activation of `v` has the trigger type `trig` or none (started by hand only). -/
def ActOk (v : Nat) (trig : Nat × Nat) : Tx → Prop
  | .activate u subs => u = v → ∀ s ∈ subs, ∀ t, s.trig = some t → t = trig
  | _ => True

def Typed (v : Nat) (trig : Nat × Nat) (subs : List Sub) : Prop :=
  ∀ s ∈ subs, s.ver = v → ∀ t, s.trig = some t → t = trig

theorem subs_typed (g : Eng) (v : Nat) (trig : Nat × Nat) :
    ∀ (h : List Tx) (st : Store), (∀ t ∈ h, ActOk v trig t) → Typed v trig st.subs → Typed v trig st.cache →
      Typed v trig (h.foldl (step g) st).subs ∧ Typed v trig (h.foldl (step g) st).cache
  | [], _, _, hs, hc => ⟨hs, hc⟩
  | t :: h, st, ha, hs, hc => by
    refine subs_typed g v trig h _ (fun t ht => ha t (List.mem_cons_of_mem _ ht)) ?_ ?_
    · cases t with
      | activate u subs =>
        have := ha _ List.mem_cons_self; simp only [ActOk] at this
        intro s hs'; simp [step] at hs'
        rcases hs' with hs' | ⟨a, ha', rfl⟩
        · exact hs s hs'
        · intro hu; simp at hu; exact this hu a ha'
      | retire => intro s hs'; simp [step] at hs'; exact hs s hs'.1
      | refresh | write | save => exact hs
      | post | start => simp only [step]; split_ifs <;> exact hs
    · cases t with
      | refresh => exact hs
      | post | start => simp only [step]; split_ifs <;> exact hc
      | _ => exact hc

/-- Law: a flow whose definition passed `self_trigger` and whose activations carry its trigger type (or none) never
tags a write made by its run's steps, at any point of any serial order. -/
theorem self_trigger_never_fires (g : Eng) (h₁ h₂ : List Tx) (v : Nat) (trig : Nat × Nat) (d : Def)
    (hp : selfTriggerOk trig d = true) (ha : ∀ t ∈ h₁, ActOk v trig t) (w : W) (hw : (w.res, w.op) ∈ d.calls) :
    v ∉ tagsOf (exec g (h₁ ++ .write w :: h₂)) (exec g h₁).next := by
  rw [judged_at_write]
  intro hv
  obtain ⟨hs, hc⟩ := subs_typed g v trig h₁ init ha (by simp [init, Typed]) (by simp [init, Typed])
  simp only [fires, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨s, ⟨hs', ht, _⟩, rfl⟩ := hv
  have hty : (w.res, w.op) = trig := by
    cases hg : g.read <;> simp only [seen, hg] at hs'
    · exact hs s hs' rfl _ ht
    · exact hc s hs' rfl _ ht
  have : trig ∈ d.calls := hty ▸ hw
  simp [selfTriggerOk, this] at hp

/-- Gets that allow every record, and a starter whose rows let it Get a record of channel `web` (0) only. -/
def yes : Rec → Bool := fun _ => true
def no : Rec → Bool := fun _ => false
def webOnly : Rec → Bool := fun r => r.channel == 0

/-! ## The draft's example: `refund_request.create`, criteria `$input.channel in [web, phone]` -/

/-- Channels: 0 web, 1 phone, 2 import. Kinds (`created_kind`): 0 person, 1 agent. Ops: 0 create, 2 patch, 3 update. -/
def refundCrit : Option Rec → Option Rec → Bool
  | _, some r => [0, 1].contains r.channel
  | _, none => false

def refundSub : Sub := ⟨0, some (0, 0), refundCrit⟩

def ask (channel amount kind : Nat) : W := ⟨0, 0, 0, some ⟨channel, amount, kind⟩⟩

/-- The record created `web` is patched to `import` before delivery. -/
def toImport : W := ⟨0, 2, 0, some ⟨2, 40, 0⟩⟩

/-- Non-vacuity: ann asks 40 on the web after the activation: event 0 is tagged with version 1. -/
theorem refund_fires : tagsOf (exec plan [.activate 1 [refundSub], .write (ask 0 40 0)]) 0 = [1] := by decide

/-- Non-vacuity (T3): created `web`, patched to `import` before delivery, delivered twice: one run, judged at write. -/
theorem refund_patch_after_write_runs :
    (exec plan [.activate 1 [refundSub], .write (ask 0 40 0), .write toImport, .post 0 1 true, .post 0 1 true]).runs =
      [(0, 1)] := by decide

/-- Non-vacuity: an `import` request is not tagged, and a delivery makes no run. -/
theorem refund_other_channel :
    (exec plan [.activate 1 [refundSub], .write (ask 2 60 0), .post 0 1 true]).runs = [] := by decide

/-- Witness (Q4): "only refunds an agent created" is `$input.created_kind eq agent`: an agent's request is tagged, a
person's is not. -/
theorem agent_created_only :
    let sub : Sub := ⟨0, some (0, 0), fun _ n => match n with | some r => r.kind == 1 | none => false⟩
    tagsOf (exec plan [.activate 1 [sub], .write (ask 0 60 1)]) 0 = [1] ∧
      tagsOf (exec plan [.activate 1 [sub], .write (ask 0 60 0)]) 0 = [] := by decide

/-- Witness (draft §4, trigger left empty: started by hand only): a version with no `trigger_type` is never tagged by
a write, and a client start of it makes a run. -/
theorem manual_only_version :
    let sub : Sub := ⟨0, none, fun _ _ => true⟩
    tagsOf (exec plan [.activate 1 [sub], .write (ask 0 40 0)]) 0 = [] ∧
      (exec plan [.activate 1 [sub], .save 0 (some ⟨0, 40, 0⟩), .start 1 0 yes yes]).cruns = [(1, 0)] := by decide

/-! ## Controls -/

/-- Control (P1): a `Match` that reads a copy of the active versions loaded before the activation misses a write
serialized after it; the plan's `Match` tags it. -/
theorem cached_subscriptions_miss :
    tagsOf (exec ⟨.cached, true⟩ [.refresh, .activate 1 [refundSub], .write (ask 0 40 0)]) 0 = [] ∧
      tagsOf (exec plan [.refresh, .activate 1 [refundSub], .write (ask 0 40 0)]) 0 = [1] := by decide

/-- Control: without the Unique `trigger_key`, two deliveries of one tagged event make two runs. -/
theorem no_unique_two_runs :
    (exec ⟨.inTx, false⟩ [.activate 1 [refundSub], .write (ask 0 40 0), .post 0 1 true, .post 0 1 true]).runs =
      [(0, 1), (0, 1)] := by decide

/-- Control (hand-built, one evaluation of `fires`, not a model of the rejected engine): a match judged at delivery, on
the record as it is then (patched to `import`), does not fire, where the write-time match ran it
(`refund_patch_after_write_runs`). -/
theorem delivery_time_match_misses : fires [{ refundSub with ver := 1 }] none ⟨0, 0, 0, some ⟨2, 40, 0⟩⟩ = [] := by
  decide

/-- Control: a flow triggered by `refund_request.update` (op 3) whose step calls `update_refund_request` fails
`self_trigger`, and its step's write is tagged with its own version. -/
theorem self_trigger_loops :
    selfTriggerOk (0, 3) ⟨[(0, 3)]⟩ = false ∧
      tagsOf (exec plan [.activate 1 [⟨0, some (0, 3), fun _ _ => true⟩], .write ⟨0, 3, 0, some ⟨0, 40, 0⟩⟩]) 0 = [1] := by
  decide

/-! ## `$old` and `$new` in the criteria (18.56) -/

/-- The record `id` is untouched by the transaction: not written, not saved. -/
def untouched (id : Nat) : Tx → Bool
  | .write w => w.id != id
  | .save j _ => j != id
  | _ => true

theorem keep_rec (g : Eng) (id : Nat) :
    ∀ (h : List Tx) (st : Store), h.all (untouched id) = true → (h.foldl (step g) st).recs id = st.recs id
  | [], _, _ => rfl
  | t :: h, st, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [List.foldl_cons, keep_rec g id h _ ha.2]
    cases t with
    | write w => simp [untouched] at ha; simp [step, Ne.symm ha.1]
    | save j r => simp [untouched] at ha; simp [step, Ne.symm ha.1]
    | post | start => simp only [step]; split_ifs <;> rfl
    | activate | retire | refresh => rfl

/-- Law (18.56): "the old image is the row the write replaced". A write `w₂` of the record that `w₁` wrote, with no
write or save of that record serialized between them, is judged with `$old` = the row `w₁` left, whatever else came
between (activations, retires, deliveries, writes of other records). So two writes of one record never both read the
same `$old`: SERIALIZABLE puts one after the other, and the second reads the first's row. -/
theorem old_is_the_replaced_row (g : Eng) (h₁ h₂ h₃ : List Tx) (w₁ w₂ : W) (hid : w₂.id = w₁.id)
    (hu : h₂.all (untouched w₁.id) = true) :
    tagsOf (exec g ((h₁ ++ .write w₁ :: h₂) ++ .write w₂ :: h₃)) (exec g (h₁ ++ .write w₁ :: h₂)).next =
      fires (seen g (exec g (h₁ ++ .write w₁ :: h₂))) w₁.input w₂ := by
  rw [judged_at_write]
  congr 1
  rw [← List.singleton_append, ← List.append_assoc, exec_append, keep_rec g _ h₂ _ (hid ▸ hu), exec_append]
  simp [step, hid]

/-- An edge criterion of version `v` among `subs`: every row of `v` holds only when `P` holds on `$old` and fails on
`$new` (a threshold: `$old.qty gte 10` and `$new.qty lt 10`). -/
def Edge (P : Option Rec → Bool) (v : Nat) (subs : List Sub) : Prop :=
  ∀ s ∈ subs, s.ver = v → ∀ o n, s.crit o n = true → P o = true ∧ P n = false

/-- Law (18.56): one transition makes at most one run. With an edge criterion at both writes, two writes of one record
serialized one after the other (no write or save of it between) are never both tagged `v`; a run needs a tag
(`runs_tagged`). -/
theorem one_transition_one_tag (g : Eng) (h₁ h₂ h₃ : List Tx) (w₁ w₂ : W) (hid : w₂.id = w₁.id)
    (hu : h₂.all (untouched w₁.id) = true) (P : Option Rec → Bool) (v : Nat)
    (he₁ : Edge P v (seen g (exec g h₁))) (he₂ : Edge P v (seen g (exec g (h₁ ++ .write w₁ :: h₂))))
    (h₁v : v ∈ tagsOf (exec g ((h₁ ++ .write w₁ :: h₂) ++ .write w₂ :: h₃)) (exec g h₁).next) :
    v ∉ tagsOf (exec g ((h₁ ++ .write w₁ :: h₂) ++ .write w₂ :: h₃)) (exec g (h₁ ++ .write w₁ :: h₂)).next := by
  rw [old_is_the_replaced_row g h₁ h₂ h₃ w₁ w₂ hid hu]
  rw [List.append_assoc, List.cons_append, judged_at_write] at h₁v
  obtain ⟨s, hs, hv, hc⟩ := mem_fires_crit h₁v
  intro h₂v
  obtain ⟨s', hs', hv', hc'⟩ := mem_fires_crit h₂v
  have := (he₁ s hs hv _ _ hc).2
  have := (he₂ s' hs' hv' _ _ hc').1
  simp_all

/-- A stock record: `amount` is the quantity. The threshold "stock fell below 10" on `item.patch` (op 2). -/
def below10 : Option Rec → Option Rec → Bool
  | some o, some n => decide (10 ≤ o.amount) && decide (n.amount < 10)
  | _, _ => false

def below10Sub : Sub := ⟨0, some (0, 2), below10⟩

def qty (op q : Nat) : W := ⟨0, op, 0, some ⟨0, q, 0⟩⟩

/-- Witness (18.56, the Go tests 2 and 3): created at 12, patched to 9, then to 8 (the race's loser, serialized
second, reads `$old` = 9): event 1 is tagged, event 2 is not; 8 to 5 and 12 to 11 are tagged by nothing. -/
theorem threshold_one_run :
    tagsOf (exec plan [.activate 1 [below10Sub], .write (qty 0 12), .write (qty 2 9), .write (qty 2 8)]) 1 = [1] ∧
      tagsOf (exec plan [.activate 1 [below10Sub], .write (qty 0 12), .write (qty 2 9), .write (qty 2 8)]) 2 = [] ∧
      tagsOf (exec plan [.activate 1 [below10Sub], .write (qty 0 8), .write (qty 2 5)]) 1 = [] ∧
      tagsOf (exec plan [.activate 1 [below10Sub], .write (qty 0 12), .write (qty 2 11)]) 1 = [] := by decide

/-- Control (18.56, brief; hand-built, one evaluation of `fires`, not a model of the rejected engine: the laws and
`threshold_one_run` are what pin `$old`): `$old` read from the new row. The patch from 12 to 8 judged with `$old` = the row it
leaves does not fire: the threshold never fires, where z0 (`$old` = 12) fires it. -/
theorem old_from_new_breaks :
    fires [{ below10Sub with ver := 1 }] (some ⟨0, 8, 0⟩) (qty 2 8) = [] ∧
      fires [{ below10Sub with ver := 1 }] (some ⟨0, 12, 0⟩) (qty 2 8) = [1] := by decide

/-- Control (18.56, design; hand-built, two evaluations of `fires`): `$old` from a read taken before the write (a GET
outside the write's transaction). Two concurrent patches 12 to 9 and 12 to 8 both read 12: both fire, two runs for one
transition, where z0 serializes them and tags one (`threshold_one_run`). -/
theorem old_from_stale_read_breaks :
    fires [{ below10Sub with ver := 1 }] (some ⟨0, 12, 0⟩) (qty 2 9) = [1] ∧
      fires [{ below10Sub with ver := 1 }] (some ⟨0, 12, 0⟩) (qty 2 8) = [1] := by decide

/-! ## The client start (L118, Q3) -/

/-- Law (`POST /flow_runs {flow_version_id, trigger_record_id}`, Q3): "a client start makes a run only if the version
is active, the starter may Get the record, the flow may Get it, and the version's criteria hold, all on the record as
stored when the start is serialized (not as the client read it)"; and it makes one when they all hold. -/
theorem client_start_needs_all (g : Eng) (h : List Tx) (v id : Nat) (sg fg : Rec → Bool)
    (hn : (v, id) ∉ (exec g h).cruns) :
    (v, id) ∈ (exec g (h ++ [.start v id sg fg])).cruns ↔
      ∃ x, (exec g h).recs id = some x ∧ sg x = true ∧ fg x = true ∧
        ∃ s ∈ (exec g h).subs, s.ver = v ∧ s.crit none (some x) = true := by
  rw [exec_append, List.foldl_cons, List.foldl_nil]
  simp only [step]
  split_ifs with hc
  · simp only [List.mem_append, List.mem_singleton, or_true, true_iff]
    unfold startOK at hc
    cases hr : (exec g h).recs id with
    | none => rw [hr] at hc; cases hc
    | some x =>
      rw [hr] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨s, hs, he⟩ := List.any_eq_true.1 h3
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      exact ⟨x, rfl, h1, h2, s, hs, he⟩
  · simp only [hn, false_iff]
    rintro ⟨x, hx, h1, h2, s, hs, hv, hcr⟩
    apply hc
    simp only [startOK, hx, h1, h2, Bool.true_and]
    exact List.any_eq_true.2 ⟨s, hs, by simp [hv, hcr]⟩

/-- Witness and controls of `client_start_needs_all`, one conjunct false each (T3): Ann's request created `web`; all
hold: one run; the starter cannot Get it, or the flow cannot: no run; the record patched to `import` before the start:
no run, though the criteria held on the record as first written; the version retired, or never activated (a draft):
no run. -/
theorem client_start_controls :
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .start 1 0 yes yes]).cruns = [(1, 0)] ∧
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .start 1 0 no yes]).cruns = [] ∧
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .start 1 0 yes no]).cruns = [] ∧
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .save 0 (some ⟨2, 40, 0⟩), .start 1 0 yes yes]).cruns
      = [] ∧ refundCrit none (some ⟨0, 40, 0⟩) = true ∧
    (exec plan [.activate 1 [refundSub], .retire 1, .save 0 (some ⟨0, 40, 0⟩), .start 1 0 yes yes]).cruns = [] ∧
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .start 2 0 yes yes]).cruns = [] := by
  decide

/-- Control (M2 of the L118 review): "a `Get` judged on a stale read starts a run z0 refuses". The starter may Get a
`web` record only; the client read the record as `web` (0), then it was patched to `phone` (1), which the criteria still
meet. z0 judges the starter's `Get` on the stored `phone` record: no run. An engine that judges it on the client's
earlier read (`start` given the constant answer of that read) makes a run. -/
theorem client_start_stale_get :
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .save 0 (some ⟨1, 40, 0⟩),
      .start 1 0 webOnly yes]).cruns = [] ∧ refundCrit none (some ⟨1, 40, 0⟩) = true ∧
    (exec plan [.activate 1 [refundSub], .save 0 (some ⟨0, 40, 0⟩), .save 0 (some ⟨1, 40, 0⟩),
      .start 1 0 (fun _ => webOnly ⟨0, 40, 0⟩) yes]).cruns = [(1, 0)] := by
  decide

/-! ## L115 EventType: the CloudEvents `type` string names the event type

The model above names an event type by the pair `(res, op)`; the Go names it by the string `Event.Type()` =
`<resource>.<move, else op>` (`refund_request.approve`, `refund_request.create`), which the trigger grammar and `$event.type`
read. `event_type_injective`: with resource names free of `.` and no move named like an operation (`New` refuses it),
two writes have the same string exactly when they have the same resource and the same operation or move, so judging a
trigger by the string is judging it by the pair. Controls: `dot_in_resource_clash`, `move_named_like_op_clash`.
Not modelled: that the Go's resource name is the exported one of CORE-OPS and that `New` refuses the clash (tests A8). -/

/-- What a write did: an operation (`create`, `update`, `delete`, ...) or a named move (`approve`). -/
inductive Verb | op (o : String) | move (m : String)
  deriving DecidableEq

def Verb.name : Verb → String
  | .op o => o
  | .move m => m

/-- `Event.Type()`: `<resource>.<move, else op>`. -/
def evType (res : String) (v : Verb) : String := res ++ "." ++ v.name

/-- A verb z0 accepts, for its operation names `ops`: an operation is one of them, a move is none of them. -/
def Verb.ok (ops : List String) : Verb → Prop
  | .op o => o ∈ ops
  | .move m => m ∉ ops

lemma sep_inj : ∀ (a b c d : List Char), '.' ∉ a → '.' ∉ b → a ++ '.' :: c = b ++ '.' :: d → a = b ∧ c = d
  | [], [], c, d, _, _, h => by simpa using h
  | [], x :: b, c, d, _, hb, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hb
  | x :: a, [], c, d, ha, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) ha
  | x :: a, y :: b, c, d, ha, hb, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      have := sep_inj a b c d (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hb (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

/-- Rule (L115): "`type` is injective": for resource names without `.` and verbs z0 accepts (a move is named like no
operation), two event types are equal exactly when the resources and the verbs are. -/
theorem event_type_injective (ops : List String) {r₁ r₂ : String} {v₁ v₂ : Verb} (h₁ : '.' ∉ r₁.toList)
    (h₂ : '.' ∉ r₂.toList) (hv₁ : v₁.ok ops) (hv₂ : v₂.ok ops) :
    evType r₁ v₁ = evType r₂ v₂ ↔ r₁ = r₂ ∧ v₁ = v₂ := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have hl := congrArg String.toList h
  simp only [evType, String.toList_append] at hl
  have := sep_inj _ _ _ _ h₁ h₂ (by simpa using hl)
  refine ⟨String.toList_inj.mp this.1, ?_⟩
  have hn : v₁.name = v₂.name := String.toList_inj.mp this.2
  cases v₁ <;> cases v₂ <;> simp_all [Verb.name, Verb.ok]

/-- Control (L115): "a resource name with `.` clashes": resource `a.b` with move `c` and resource `a` with move `b.c`
have one type. -/
theorem dot_in_resource_clash : evType "a.b" (.move "c") = evType "a" (.move "b.c") ∧ "a.b" ≠ "a" := by decide

/-- Control (L115): "a move named like an operation clashes": the move `create` of `refund_request` has the type of
its create; it is the verb `Verb.ok` refuses. -/
theorem move_named_like_op_clash :
    evType "refund_request" (.op "create") = evType "refund_request" (.move "create") ∧
      Verb.op "create" ≠ Verb.move "create" ∧ ¬ (Verb.move "create").ok ["create"] := by
  refine ⟨rfl, by decide, by simp [Verb.ok]⟩

/-- Non-vacuity of `event_type_injective`: `refund_request` with the operation `create` and the move `approve` meets
every hypothesis, and the two types differ. -/
example : '.' ∉ "refund_request".toList ∧ (Verb.op "create").ok ["create", "update"] ∧
    (Verb.move "approve").ok ["create", "update"] ∧
    evType "refund_request" (.op "create") ≠ evType "refund_request" (.move "approve") := by
  refine ⟨by decide, by simp [Verb.ok], by simp [Verb.ok], by decide⟩

/-! ## The wake half of a write; one live run per record (L-158b) -/

/-- Law: "Run đang chờ giữ version của nó, kể cả khi version đó đã `retired`": the write's wake `Match` reads the waiting
rows of the record, not the active versions: activating or retiring any version changes none of its wake rows, and
every waiting run of the record is woken whatever version it runs (`FlowWait.no_lost_wake` holds for every history,
activations and retirements included). -/
theorem wake_any_version (g : FlowWait.Eng) (hr : g.route = true) (hf : g.fresh = true) (s : FlowWait.Store)
    (key : Nat) (a : List Nat) :
    FlowWait.wakeRuns g { s with active := a } key = FlowWait.wakeRuns g s key ∧
    ∀ run w, run ∈ s.ids → s.waits run = some w → w.key = key → w.st = .waiting → run ∈ FlowWait.wakeRuns g s key :=
  ⟨by simp [FlowWait.wakeRuns, hr, hf], fun run w hi hw hk hs => FlowWait.mem_wakeRuns g hr hf s run key w hi hw hk hs⟩

/-- Law, two models side by side (not one joint event): "one event creates at most one run per matching active version"
(this file's create model: `one_run_per_event`, `runs_tagged`) and "each waiting run settles at most once"
(`FlowWait.one_outcome`: a wait leaves `waiting` once, under any redelivery of its wake rows), each under any history
of its own model. -/
theorem create_once_and_settle_once (h : List Tx) (g : FlowWait.Eng) (hg : FlowWait.Sound g) (hw : List FlowWait.Tx) :
    (exec plan h).runs.Nodup ∧ (∀ ev v, (ev, v) ∈ (exec plan h).runs → v ∈ tagsOf (exec plan h) ev) ∧
      ∀ run, (FlowWait.exec g hw).exits.count run ≤ 1 :=
  ⟨one_run_per_event h, fun ev v hx => runs_tagged h ev v hx, fun run => (FlowWait.one_outcome g hg hw run).1⟩

/-- A run as the partial unique index sees it: its flow, its trigger record, the flow's `one_run_per_record`
copied to it, and whether it is live (`running`, `incident`, `compensating`). -/
structure LRun where
  flow : Nat
  rcd : Nat
  one : Bool
  live : Bool
  deriving DecidableEq

/-- `create f r o`: an event or a start for flow `f` on record `r`, the option `o`; `finish f r`: the live runs of
`(f, r)` end (`done`, `compensated`, `terminated`). -/
inductive LTx
  | create (f r : Nat) (o : Bool)
  | finish (f r : Nat)

/-- The live runs of `(f, r)` with the option on (the rows of the partial unique index), and all live runs of `(f, r)`. -/
def liveOne (rs : List LRun) (f r : Nat) : Nat := rs.countP fun x => x.flow == f && x.rcd == r && x.live && x.one
def liveAll (rs : List LRun) (f r : Nat) : Nat := rs.countP fun x => x.flow == f && x.rcd == r && x.live

/-- A create with the option on, while the index holds a row of `(f, r)`, is skipped with a log line (OWNER-1 (A)). -/
def lstep (st : List LRun × List (Nat × Nat)) : LTx → List LRun × List (Nat × Nat)
  | .create f r o =>
    if o = true ∧ 0 < liveOne st.1 f r then (st.1, st.2 ++ [(f, r)]) else (st.1 ++ [⟨f, r, o, true⟩], st.2)
  | .finish f r => (st.1.map fun x => if x.flow = f ∧ x.rcd = r then { x with live := false } else x, st.2)

def lexec (h : List LTx) : List LRun × List (Nat × Nat) := h.foldl lstep ([], [])

theorem countP_map_le {α : Type} (p : α → Bool) (φ : α → α) (hφ : ∀ x, p (φ x) = true → p x = true) :
    ∀ l : List α, (l.map φ).countP p ≤ l.countP p
  | [] => le_rfl
  | x :: l => by
    have ih := countP_map_le p φ hφ l
    simp only [List.map_cons, List.countP_cons]
    by_cases h : p (φ x) = true
    · simp only [h, hφ x h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero]; split_ifs <;> omega

theorem lstep_one (st : List LRun × List (Nat × Nat)) (t : LTx) (hi : ∀ f r, liveOne st.1 f r ≤ 1) :
    ∀ f r, liveOne (lstep st t).1 f r ≤ 1 := by
  intro f r
  cases t with
  | create f' r' o =>
    simp only [lstep]
    split_ifs with hb
    · exact hi f r
    · simp only [liveOne, List.countP_append, List.countP_cons, List.countP_nil, zero_add] at hb ⊢
      by_cases hx : f' = f ∧ r' = r ∧ o = true
      · obtain ⟨rfl, rfl, rfl⟩ := hx
        have h0 : List.countP (fun x => x.flow == f' && x.rcd == r' && x.live && x.one) st.1 = 0 := by
          simp only [true_and, not_lt, Nat.le_zero] at hb; exact hb
        simp [h0]
      · have : ¬((f' == f && r' == r && true && o) = true) := by
          simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq]; tauto
        simp only [this, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hi f r
  | finish f' r' =>
    refine le_trans (countP_map_le _ _ (fun x hx => ?_) st.1) (hi f r)
    by_cases hc : x.flow = f' ∧ x.rcd = r' <;> simp_all

theorem lexec_one : ∀ (h : List LTx) (st : List LRun × List (Nat × Nat)), (∀ f r, liveOne st.1 f r ≤ 1) →
    ∀ f r, liveOne (h.foldl lstep st).1 f r ≤ 1
  | [], _, hi => hi
  | t :: h, st, hi => lexec_one h (lstep st t) (lstep_one st t hi)

theorem flow_one (f : Nat) : ∀ (h : List LTx) (st : List LRun × List (Nat × Nat)),
    (∀ x ∈ st.1, x.flow = f → x.one = true) → (∀ f' r' o, LTx.create f' r' o ∈ h → f' = f → o = true) →
    ∀ x ∈ (h.foldl lstep st).1, x.flow = f → x.one = true
  | [], _, hs, _ => hs
  | t :: h, st, hs, hh => by
    refine flow_one f h (lstep st t) ?_ (fun f' r' o hm => hh f' r' o (List.mem_cons_of_mem _ hm))
    intro x hx hf
    cases t with
    | create f' r' o =>
      simp only [lstep] at hx
      split_ifs at hx
      · exact hs x hx hf
      · rcases List.mem_append.1 hx with hx | hx
        · exact hs x hx hf
        · simp only [List.mem_singleton] at hx; subst hx; exact hh f' r' o (by simp) hf
    | finish f' r' =>
      simp only [lstep, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      by_cases hc : y.flow = f' ∧ y.rcd = r'
      · rw [if_pos hc] at hf ⊢; exact hs y hy hf
      · rw [if_neg hc] at hf ⊢; exact hs y hy hf

/-- Law (Calvin 2026-12-06, QUESTIONS L8): "mỗi flow chỉ có một run đang sống cho mỗi bản ghi; hai flow khác nhau cùng chờ
một bản ghi vẫn được phép, mỗi flow một run": under any creates and ends, at most one live run per (flow, record) has
the option on; when every create of flow `f` has the option on, `f` has at most one live run per record. -/
theorem one_live_run_per_record (h : List LTx) (f r : Nat) :
    liveOne (lexec h).1 f r ≤ 1 ∧
      ((∀ f' r' o, LTx.create f' r' o ∈ h → f' = f → o = true) → liveAll (lexec h).1 f r ≤ 1) := by
  have h1 := lexec_one h ([], []) (by simp [liveOne]) f r
  refine ⟨h1, fun hh => ?_⟩
  have hone := flow_one f h ([], []) (by simp) hh
  have : liveAll (lexec h).1 f r = liveOne (lexec h).1 f r := by
    unfold liveAll liveOne
    apply List.countP_congr
    intro x hx
    by_cases hf : x.flow = f
    · simp [hf, hone x hx hf]
    · simp [hf]
  rw [this]; exact h1

/-- Witness: flows 1 and 2 on record 7, each one live run; the second event of flow 1 is skipped with a log line; after
flow 1's run ends, a new event starts one. -/
theorem one_live_run_witness :
    liveAll (lexec [.create 1 7 true, .create 2 7 true, .create 1 7 true]).1 1 7 = 1 ∧
      liveAll (lexec [.create 1 7 true, .create 2 7 true, .create 1 7 true]).1 2 7 = 1 ∧
      (lexec [.create 1 7 true, .create 2 7 true, .create 1 7 true]).2 = [(1, 7)] ∧
      liveAll (lexec [.create 1 7 true, .create 2 7 true, .create 1 7 true, .finish 1 7, .create 1 7 true]).1 1 7 = 1 ∧
      (lexec [.create 1 7 true, .create 2 7 true, .create 1 7 true, .finish 1 7, .create 1 7 true]).1.length = 3 := by
  decide

/-- Control: the option off: two events of flow 1 on record 7 make two live runs. -/
theorem option_off_two_live : liveAll (lexec [.create 1 7 false, .create 1 7 false]).1 1 7 = 2 := by decide

end Z0laws.FlowTrigger

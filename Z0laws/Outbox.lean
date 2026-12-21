import Z0laws.Policy

/-!
# Outbox: one message per committed write, delivered by runners

The database holds the records and the outbox, a map from message id to a row (the message and its status). A system
step is a write command or a runner's transaction on one row. A policy-checked write (`Policy.pstep`) that succeeds
inserts its message at the next message id, pending with no claim made and due at the commit time, in the same step,
when its resource is in the handler's resource set `S` (`WithHandler(h, resources...)`; an empty `S` is every resource)
and it is not a restore of a live record; a successful write of a resource outside `S` commits its records and no
message; a restore of a live record changes nothing and writes no message (z0's `storetest/runner.go`: it is no
message); a refused write changes nothing. `S` is a parameter of the whole system: every law over reachable states holds
for every `S`. Changed with `S`: before it, a restore of a live record left a message here, unlike z0; now
`write_has_message` and `written_message_starts_pending` also take `restoresLive = false`, and `outbox_atomic_all` (the
old iff) has that conjunct on its right side. A runner moves a row through pending → claimed → delivered, or back to pending with a
later due time, or to dead after `N` claims. A claim also takes a claimed row whose lease ended (z0's `Claim` takes
`status = 'claimed' AND claimed_until <= now`); a success (`done`) from any runner delivers a message not yet delivered,
so a runner that outlived its lease and succeeded still ends the message delivered; a failure counts only from the runner
that holds the row.

Laws: `write_has_message`, `write_outside_no_message`, `written_message_starts_pending`, `no_message_without_write`,
`outbox_atomic_sel` and `outbox_atomic_reach` (the engine form of `Spec.Module.outbox_atomic` over `S`: a message iff
the write committed, is not a restore of a live record, and its resource is in `S`), `restore_live_no_message`,
`estep_empty` (`S = ∅` is `estepAll`, every resource), `write_has_message_all` and `outbox_atomic_all` (the
statements for `S = ∅`), `sreach_inv`; over every row of every reachable system state: `claim_exclusive`,
`retry_bounded`, `terminates`, `stuck_iff_delivered`, `late_success_delivers`, `delivered_is_final`, `success_never_dead`;
`effect_once_per_id` (a bridge of `Spec.Module.exactly_once`).
Controls: `claim_stale_two_holders`, `claim_without_lock_twice`, `dead_claimed_again`, `dual_write_loses_msg`,
`done_holder_only_loses`, `lost_lease_reachable`, `message_outside_set_fails`.

The runner's statements on `z0_outbox` run at READ COMMITTED. Added steps: `extend`
(holder only, status unchanged; `extend_id`: the identity on the model's state) and `purge` (a batch deletes the
delivered rows it names; `purge_only_delivered`, `purged_stays_gone`). Every law above is re-proved with them;
changed statements: `retry_bounded` (a dead row ends dead, delivered or purged), `delivered_is_final` (delivered or
purged), `success_never_dead` (delivered or purged, never dead). Laws of the order: `run_comm` (two rows),
`run_write_comm` (a row and a write of another id), `purge_write_comm`, `purge_run_comm`, `purge_purge_comm`,
`indep_comm`, `reorder_same` (two orders that keep each row's order leave the same database); the batch claim:
`batch_is_fold`, `batch_order_free`, `batch_reach` (each row of a batch under its own claim id `rid k`). Controls: `same_row_order_matters`, `batch_dup_not_fold`,
`purge_any_loses`, `shared_runner_stale_fail`, `extend_status_guard_needed`.

G7 (the outbox through the API, `outbox_message`): two admin statements on one row, each ONE READ COMMITTED statement
like the runner's. `m` is one (message, handler) row, named by its own unique key `message_id`: an event has one row
per handler and those rows share the event's `id`, so no G7 statement names a row by `id`. `requeue` (`POST
/outbox_messages/{message_id}/retry`) makes a dead row pending with no claim made, due at once; `discard` (`POST
/outbox_messages/{message_id}/discard`) deletes a dead row, or an orphan. Neither writes a record or a message. Laws:
`requeue_only_dead`, `discard_only_dead_or_orphan`, `admin_keeps_claimed`, `dead_row_frozen`,
`discarded_stays_gone`, `late_success_after_requeue`; changed: `retry_bounded` (at most `N` claims in any run with no
requeue that finds the row dead, so at most `N` since the last one; from the empty database at most `N` times one more
than those requeues), `stays` (the set is kept by a requeue, or no requeue in the run finds the row dead); re-proved
over runs that hold the new steps: `sreach_inv`, `claim_exclusive`, `delivered_is_final`, `purged_stays_gone`,
`success_never_dead`, `late_success_delivers` (any row, any database), `reorder_same` (`Indep.rows`: a runner
statement, a requeue and a discard on two rows commute, `row_comm`; with a purge batch without the row,
`purge_row_comm`). Controls: `requeue_claimed_breaks`, `done_then_requeue_redelivers`, `discard_live_pending_loses`,
`discard_claimed_breaks`.
The orphan: `orphan` reads the deployment, not the discarding instance: `gone` is that
no live instance runs the row's handler, decided inside the statement from the registry `z0_outbox_instances` (a row
per instance: its handlers and its last heartbeat, on PostgreSQL's clock; `Instances.lean`), with one more guard: the
row is not claimed or its claim's lease has run out (`exp`: `claimed_until < now()`; M3: the expired claim of a removed
handler is taken back by no runner, so without it no path clears the row). The guard stops a discard deleting rows a
runner holds inside its lease (`admin_keeps_claimed`, control `discard_claimed_breaks`; on the timed row
`Runner.orphan_discard_keeps_live_lease` and `orphan_discard_two_orders`, controls `orphan_discard_live_lease_loses`,
`orphan_discard_clock_ahead_loses`). The registry closes G7's two deploy windows (a handler a newer version added, a
handler a newer version removed while older instances still run it): a row whose handler some live instance runs is
never an orphan, whichever instance serves the discard (`Instances.live_instance_keeps_row`, control
`Instances.per_instance_orphan_loses`, G7's judgement by the discarding instance's own handlers). G7's start guard
(`enqueued_at` before the discarding instance's start) is gone: the registry covers what it guarded, and with it a row
written after that start would never become an orphan to it (`Instances.start_guard_never_orphan`).
The bridge to `Runner.lean`: a requeue never changes a claimed row, and a discard changes one
only when it finds the lease over (`admin_keeps_claimed`); on the timed row a discard never deletes a row while a
handler is inside its lease (`Runner.orphan_discard_keeps_live_lease`), so Runner's `lease_exclusive_per_handler`,
whose model has neither, is untouched by them. `exp` is free here (time is not modelled), so the untimed laws hold for
every lease; what `exp` may be of a held row is the timed law's. The bridge is the two models read side by side: no
theorem maps a `claimed rs a` row to a timed `held r u` row, or `exp` to `Runner.leaseOver now`; it is the same seam as
M2's (Runner's header, "TWO SEAMS").
Assumed: `gone` is decided inside the statement from the row's stored handler against the registry, never from
the request, on PostgreSQL's clock (`Instances.lean`'s Go-musts); a `match_failed`
row is outside the model: the Go guard refuses it too, which only narrows `requeueSt` (every law holds;
`requeue_only_dead`'s "a dead row is requeued" is for a dead row that is not `match_failed`); the policy question (the
`outbox_message` table with the row as Old) is not modelled: it reads the row before the statement. Every step keeps the
row's message, so the message the question judged is the one the statement changes; the model's row is (message,
status), and the statement's WHERE carries the judged values of the columns the resource shows that can change
(`status`, `attempts`, `last_error`, `due_at`), so an ABA between the question and the statement acts on
the values the policy judged, and a changed value matches no row (409 `stale`; `dead_row_frozen`).

Assumed, not proved: app writes run in one serial order (SERIALIZABLE) and none reads `z0_outbox` (test A6); each
runner statement (claim, batch claim, extend, done, fail, purge; G7's requeue and discard) is one READ COMMITTED
statement whose effect on a row
is computed from that row's latest committed value under the row's lock (`UPDATE`'s recheck, `FOR UPDATE SKIP
LOCKED`) and touches no other row's value, so its result is that of one serial order, the order of the locks on each
row (`reorder_same`; a batch is its single claims, `batch_is_fold`); a runner id names one claim (`r` here; one per row of a batch, never reused, `Runner.own_id_stale_end_noop`;
control `shared_runner_stale_fail`); the handler is idempotent by message id (the dedup row: `Spec.Module.wrap`, below).
Not proved: at least once (liveness). `effect_once_per_id` is at most once per id over any list of deliveries; that a
due message is claimed at all is not modelled, nor that a runner reports its outcome (a runner that dies after its
handler succeeded and before `done` commits loses that success; the message is claimed again).
Not modelled: time. The clocks of the instances (`claimed_until` is set by one instance and compared on another) and the
length of the lease are not modelled: a claim may take a claimed row at any step, which covers every lease and every
clock skew. So "exclusive" means the row names one holder: once a lease ends, the old runner may still be running its
handler while the new holder runs it too, and the dedup row is what keeps the effect once. The claim after the last
attempt (z0: a claim at attempts `N + 1`, then `Bury` without calling the handler) is one step to dead here, and is not
counted as a claim.
Not modelled: the handler's write-back through the API (`api.ServeHTTP` with `Idempotency-Key: e.ID`) is an ordinary
write, covered by the laws of `Policy.lean` and the idempotency law, not by this file; a name in `S` that is no resource
is refused when the app starts (`New` returns an error), so `S` here is any set of resource numbers; a resource is a
number, its name is not modelled.
Simplified: this is the law of an app with a handler (z0 without a handler writes no message at all); a failure sets only a later due time, z0's back-off (attempts^4) is not modelled, nor the jitter (± 10 %):
the untimed `fail r now` leaves the row due at any time the Go picks, so no law here reads the back-off instant; the
timed `Runner.lstep` frees a failed row at `now`, the earliest instant, and its invariant (`Runner.LInv`, whose `free`
holds for every due `d`) reads no due time of a free row; a `RetryAt`'s time is
exact (`Runner.retry_at_never_buries`) and takes no jitter; `ver`
is whatever the command carries, not tied to the record.

`Ev`, `wrap`, `IdInj` and `exactly_once` (the dedup row) were moved here, names and statements unchanged, from the
earlier `Spec/Module.lean` and `Spec/ModuleEvents.lean`.
-/

namespace Z0Laws.Spec.Module

/-- An event: its id and its payload. -/
abbrev Ev := ℕ × ℤ

section dedup
variable {σ : Type}

/-- A handler wrapped with its dedup row: an event whose id was seen is skipped; otherwise the effect and the row
are written together. Mechanism: the generated wrapper inserts `(handler, event_id)` into `z0.idempotency` in the
same `pgx.Tx` as the effect, under a unique key. -/
def wrap (h : Ev → σ → σ) : σ × Finset ℕ → Ev → σ × Finset ℕ :=
  fun p e => if e.1 ∈ p.2 then p else (h e p.1, insert e.1 p.2)

/-- Events with the same id are the same event (the id is the event's identity in the outbox). -/
def IdInj (L : List Ev) : Prop := ∀ e ∈ L, ∀ e' ∈ L, e.1 = e'.1 → e = e'

theorem wrap_fold_aux (h : Ev → σ → σ) :
    ∀ (L : List Ev), IdInj L → ∀ (s : σ) (seen : Finset ℕ),
      (L.foldl (wrap h) (s, seen)).1 = (L.filter (fun e => e.1 ∉ seen)).eraseDups.foldl (fun s e => h e s) s := by
  intro L
  induction L with
  | nil => intro _ s seen; simp
  | cons a l ih =>
      intro hid s seen
      have hl : IdInj l := fun e he e' he' => hid e (List.mem_cons_of_mem _ he) e' (List.mem_cons_of_mem _ he')
      by_cases ha : a.1 ∈ seen
      · simp only [List.foldl_cons, wrap, if_pos ha]
        rw [ih hl s seen]
        simp [List.filter_cons, ha]
      · simp only [List.foldl_cons, wrap, if_neg ha]
        rw [ih hl (h a s) (insert a.1 seen)]
        have hf : (List.filter (fun e => decide (e.1 ∉ seen)) (a :: l)) = a :: List.filter (fun e => decide (e.1 ∉ seen)) l := by
          simp [List.filter_cons, ha]
        rw [hf, List.eraseDups_cons]
        simp only [List.foldl_cons]
        congr 2
        rw [List.filter_filter]
        apply List.filter_congr
        intro e he
        have heq : e.1 = a.1 ↔ e = a := ⟨fun h' => hid e (List.mem_cons_of_mem _ he) a List.mem_cons_self h', fun h' => h' ▸ rfl⟩
        simp only [Finset.mem_insert, not_or, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        by_cases h1 : e = a <;> simp [h1, heq] at * <;> tauto

/-- **Exactly-once effect.** Whatever the delivery list (duplicates included), the handler's effect is that of the
first occurrences, in order. Mechanism: at-least-once delivery by the runner (it tries again, then the delivery is dead); the unique key on
`(handler, event_id)` in the effect's transaction. -/
theorem exactly_once (h : Ev → σ → σ) (L : List Ev) (hid : IdInj L) (s : σ) :
    (L.foldl (wrap h) (s, ∅)).1 = L.eraseDups.foldl (fun s e => h e s) s := by
  rw [wrap_fold_aux h L hid s ∅]
  simp

end dedup

end Z0Laws.Spec.Module

namespace Z0Laws.Outbox

open Z0Laws.Reference Z0Laws.Policy

variable {S : Finset ℕ}

/-- A write command: the resource, its policy configuration, the actor, the write, the version, the commit time. -/
structure Com where
  (res : ℕ) (pol : Conf) (a : Actor) (w : W) (ver now : ℕ)

structure Msg where
  (mid res : ℕ) (id : Id) (op : Op) (ver : ℕ) (actor : Actor)

/-- The status of a row: pending with the claims made so far and the due time, claimed by the runners that hold it
with the claims made so far, delivered, or dead. -/
inductive Status | pending (att due : ℕ) | claimed (rs : Finset ℕ) (att : ℕ) | delivered | dead
  deriving DecidableEq

/-- An outbox row: the message and its status. -/
structure Row where
  (msg : Msg) (st : Status)

/-- The database: the records, the outbox (message id → row), the next message id. -/
structure DB where
  (s : St) (ob : ℕ → Option Row) (next : ℕ)

def DB.empty : DB := ⟨Reference.empty, fun _ => none, 0⟩

def msgOf (db : DB) (c : Com) : Msg := ⟨db.next, c.res, c.w.id, c.w.op, c.ver, c.a⟩

/-- The handler's resource set `S` holds resource `r`: an empty `S` is every resource (`WithHandler(h)` with no names),
otherwise `r` is named in `S` (`WithHandler(h, "order", ...)`). -/
abbrev sel (S : Finset ℕ) (r : ℕ) : Prop := S = ∅ ∨ r ∈ S

lemma sel_empty (r : ℕ) : sel ∅ r := Or.inl rfl

/-- One write in one transaction, for the handler's resource set `S`: the records and, when the resource is in `S`
and the write is not a restore of a live record, the message's row commit together, or neither; any other successful
write commits its records and no row. -/
noncomputable def estep (S : Finset ℕ) (db : DB) (c : Com) : DB :=
  match pstep Guards.all c.pol c.a db.s c.w with
  | .ok s' => if sel S c.res ∧ c.w.restoresLive (db.s c.w.id) = false then ⟨s', Function.update db.ob db.next (some ⟨msgOf db c, .pending 0 c.now⟩), db.next + 1⟩
      else { db with s := s' }
  | _ => db

/-- Rule: "a successful write command of a resource in `S` appends one message to the outbox in the same step": the
records are the write's, the row at the next message id holds the command's message, and no other row changes. -/
theorem write_has_message {db : DB} {c : Com} {s' : St} (h : pstep Guards.all c.pol c.a db.s c.w = .ok s')
    (hS : sel S c.res) (hL : c.w.restoresLive (db.s c.w.id) = false) :
    (estep S db c).s = s' ∧ ((estep S db c).ob db.next).map Row.msg = some (msgOf db c) ∧
    ∀ k ≠ db.next, (estep S db c).ob k = db.ob k := by
  simp only [estep, h, ite_eq_left (And.intro hS hL)]; simp +contextual [Function.update_of_ne]

/-- Rule: "a successful write command of a resource outside `S` appends nothing": the records are the write's, the
outbox and the message counter are unchanged. -/
theorem write_outside_no_message {db : DB} {c : Com} {s' : St} (h : pstep Guards.all c.pol c.a db.s c.w = .ok s')
    (hS : ¬ sel S c.res) :
    (estep S db c).s = s' ∧ (estep S db c).ob = db.ob ∧ (estep S db c).next = db.next := by
  simp only [estep, h]; split_ifs with h'
  · exact absurd h'.1 hS
  · simp

/-- Rule: "a successful write's message is pending with 0 attempts" (due at the commit time). -/
theorem written_message_starts_pending {db : DB} {c : Com} {s' : St}
    (h : pstep Guards.all c.pol c.a db.s c.w = .ok s') (hS : sel S c.res)
    (hL : c.w.restoresLive (db.s c.w.id) = false) :
    ((estep S db c).ob db.next).map Row.st = some (.pending 0 c.now) := by
  simp [estep, h, ite_eq_left (And.intro hS hL)]

/-- Rule: "a restore of a live record writes no message" (z0 writes nothing for it), for every `S`: the outbox and the
message counter are unchanged. -/
theorem restore_live_no_message {db : DB} {c : Com} (hL : c.w.restoresLive (db.s c.w.id) = true) :
    (estep S db c).ob = db.ob ∧ (estep S db c).next = db.next := by
  unfold estep; split
  · rw [ite_eq_right (fun h => by simp [hL] at h)]; simp
  · simp

/-- Rule: "a refused command appends nothing": the whole database, outbox included, is unchanged, for every `S`. -/
theorem no_message_without_write {db : DB} {c : Com} (h : ∀ s', pstep Guards.all c.pol c.a db.s c.w ≠ .ok s') :
    estep S db c = db := by
  unfold estep; split
  · exact absurd ‹_› (h _)
  · rfl

/-- Rule (the engine form of `Spec.Module.outbox_atomic` over the resource set `S`): "there is a message for a write if
and only if the write committed and its resource is in `S`" (a restore of a live record is no message). On a database
with no row at the next message id (every reachable one, `outbox_atomic_reach`): the write leaves a row there exactly
when it committed, is not a restore of a live record, and its resource is in `S`; no other row changes, so it leaves at most one message; a committed write's records are committed whatever `S`. -/
theorem outbox_atomic_sel {db : DB} {c : Com} (hfree : db.ob db.next = none) :
    (((estep S db c).ob db.next).isSome ↔
      (∃ s', pstep Guards.all c.pol c.a db.s c.w = .ok s') ∧ sel S c.res ∧
        c.w.restoresLive (db.s c.w.id) = false) ∧
    (∀ k ≠ db.next, (estep S db c).ob k = db.ob k) ∧
    ∀ s', pstep Guards.all c.pol c.a db.s c.w = .ok s' → (estep S db c).s = s' := by
  unfold estep; split
  · rename_i s' h; split_ifs with hS
    · simp +contextual [h, hS, Function.update_of_ne]
    · simp [h, hS, hfree]
  · rename_i h; refine ⟨?_, fun _ _ => rfl, fun s' hs => absurd hs (h s')⟩
    simp only [hfree, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun ⟨s', hs⟩ => absurd hs (h s')

/-- A write that ignores the handler's resource set (every resource): it leaves a message on every commit but a
restore of a live record. -/
noncomputable def estepAll (db : DB) (c : Com) : DB :=
  match pstep Guards.all c.pol c.a db.s c.w with
  | .ok s' => if c.w.restoresLive (db.s c.w.id) = false then
      ⟨s', Function.update db.ob db.next (some ⟨msgOf db c, .pending 0 c.now⟩), db.next + 1⟩ else { db with s := s' }
  | _ => db

/-- "No names is every resource": the write step for `S = ∅` is `estepAll`, so every law over `SReach ∅` is a law of
the write that ignores the set. -/
theorem estep_empty (db : DB) (c : Com) : estep ∅ db c = estepAll db c := by
  unfold estep estepAll; split
  · simp [sel]
  · rfl

/-- `S = ∅` (every resource): a successful write that is not a restore of a live record appends one message, the
command's, and no other row changes. -/
theorem write_has_message_all {db : DB} {c : Com} {s' : St} (h : pstep Guards.all c.pol c.a db.s c.w = .ok s')
    (hL : c.w.restoresLive (db.s c.w.id) = false) :
    (estep ∅ db c).s = s' ∧ ((estep ∅ db c).ob db.next).map Row.msg = some (msgOf db c) ∧
    ∀ k ≠ db.next, (estep ∅ db c).ob k = db.ob k :=
  write_has_message h (sel_empty _) hL

/-- `S = ∅` (every resource): a message iff the write committed and is not a restore of a live record. -/
theorem outbox_atomic_all {db : DB} {c : Com} (hfree : db.ob db.next = none) :
    ((estep ∅ db c).ob db.next).isSome ↔
      (∃ s', pstep Guards.all c.pol c.a db.s c.w = .ok s') ∧ c.w.restoresLive (db.s c.w.id) = false := by
  simpa [sel_empty] using (outbox_atomic_sel (S := ∅) (c := c) hfree).1
/-! ## The runner and the system -/

/-- A runner's transaction on a row: claim at time `now`, done, or fail at time `now`. -/
inductive Act | claim (r now : ℕ) | done (r : ℕ) | fail (r now : ℕ)

/-- A step that leaves a row claimed is a successful claim (the claim after the last attempt, which buries, is not). -/
def Status.c : Status → ℕ
  | .claimed .. => 1
  | _ => 0

/-- One runner transaction on a status; `none` is a transaction that matched no row (it changes nothing). A claim of a
claimed row is the claim after its lease ended; `done` is z0's `WHERE id = $1 AND handler = $2 AND status <>
'delivered'` (one row: an event has one row per handler, `(id, handler)`), from any
runner; a failure (`Retry`, or `Bury` at the last attempt) matches only the runner that holds the row: a failure from a
runner that lost its lease changes nothing (z0 refuses it too), because the row is the new holder's to end, and a stale
failure must not undo that holder's claim or a success. -/
def next (N : ℕ) : Status → Act → Option Status
  | .pending k d, .claim r now => if d ≤ now then some (.claimed {r} (k + 1)) else none
  | .claimed _ k, .claim r _ => some (if k < N then .claimed {r} (k + 1) else .dead)
  | .delivered, .done _ => none
  | _, .done _ => some .delivered
  | .claimed rs k, .fail r now => if r ∈ rs then some (if k < N then .pending k (now + 1) else .dead) else none
  | _, _ => none

/-- `Extend(id, handler, runner, until)`: it matches the holder of a claimed row only and leaves the status as
it is; it writes `claimed_until`, which this model does not hold (time is not modelled), so on the model's state an
extend is the identity (`extend_id`). An extend that writes a future `claimed_until` carries the claim's fence
(its instance is live and runs the handler, `Instances.lean` must 10), or `Instances.orphan_within_bound` fails: a
runner of an instance whose heartbeat stopped would extend its lease for ever. -/
def extendSt (r : ℕ) : Status → Option Status
  | .claimed rs k => if r ∈ rs then some (.claimed rs k) else none
  | _ => none

/-- `Purge(before)`, one batch: it deletes the rows of `D` that are delivered and nothing else; `D` is any set
(the batch `LIMIT 10000` by `created_at < before` on `z0_outbox_done_idx`; the time bound is not modelled). -/
def purgeOb (D : Finset ℕ) (ob : ℕ → Option Row) : ℕ → Option Row :=
  fun k => if k ∈ D ∧ (ob k).map Row.st = some .delivered then none else ob k

/-- `Requeue(message_id)` (`POST /outbox_messages/{message_id}/retry`): ONE READ COMMITTED statement, `UPDATE
z0_outbox SET status = 'pending', attempts = 0, due_at = now() WHERE message_id = $1 AND status = 'dead' AND <the
judged values>` (and not `match_failed`, header). `message_id` is the row's own unique key: one (message, handler) row,
never the other handlers' rows of the same event. It matches a dead row only and makes it pending with no claim made,
due at once (time is not modelled: due `0` is due at every claim). -/
def requeueSt : Status → Option Status
  | .dead => some (.pending 0 0)
  | _ => none

/-- A claimed row: a runner holds it (`status = 'claimed'`). -/
def Status.held : Status → Bool
  | .claimed .. => true
  | _ => false

/-- An orphan: no live instance of the deployment runs row `m`'s handler (`gone`:
`Instances.liveFor` is false, read inside the statement from the registry `z0_outbox_instances` on PostgreSQL's clock),
AND the row is not claimed or its claim's lease has run out (`exp`: `claimed_until < now()`). Time is not modelled
here, and a claim takes a claimed row at any step (header), so `gone` and `exp` are any values; what they may be is
`Instances.lean`'s (`live_instance_keeps_row`, `orphan_within_bound`) and `Runner.lean`'s
(`orphan_discard_keeps_live_lease`). Controls: `discard_claimed_breaks` (and the timed
`orphan_discard_live_lease_loses`), `Instances.per_instance_orphan_loses` (`gone` read from one instance's own set). -/
def orphan (gone exp : Bool) (st : Status) : Bool := gone && (!st.held || exp)

/-- `Discard(message_id)`: ONE READ COMMITTED `DELETE FROM z0_outbox WHERE message_id = $1 AND <the judged
values> AND (status = 'dead' OR (NOT EXISTS (<a live instance running handler>) AND (status <> 'claimed' OR
claimed_until < now())))`; the second disjunct is `orphan` (header). -/
def discardable (gone exp : Bool) (st : Status) : Bool := orphan gone exp st || decide (st = .dead)

/-- A statement on row `m` that rewrites its status by `f` and keeps its message (`f` matches nothing: no change). -/
def setSt (f : Status → Option Status) (db : DB) (m : ℕ) : DB :=
  match db.ob m with
  | some row => match f row.st with
    | some st => { db with ob := Function.update db.ob m (some ⟨row.msg, st⟩) }
    | none => db
  | none => db

/-- A statement on row `m` that deletes it when `g` holds of its status. -/
def dropIf (g : Status → Bool) (db : DB) (m : ℕ) : DB :=
  match db.ob m with
  | some row => if g row.st then { db with ob := Function.update db.ob m none } else db
  | none => db

/-- One step of the system: a write command, a runner's transaction on the row of message `m`, an extend of the row
of `m` by runner `r`, a purge batch, or the requeue and discard of the row of `m` (the discard finding that no live
instance runs `m`'s handler when `gone`, and the row's lease over when `exp`). -/
inductive Sys | write (c : Com) | run (m : ℕ) (a : Act) | extend (m r : ℕ) | purge (D : Finset ℕ)
  | requeue (m : ℕ) | discard (m : ℕ) (gone exp : Bool)

/-- The system step; `nx` is the runner's transition (z0's is `next N`, a control changes it). -/
noncomputable def sstep (S : Finset ℕ) (nx : Status → Act → Option Status) (db : DB) : Sys → DB
  | .write c => estep S db c
  | .run m a => match db.ob m with
    | some row => match nx row.st a with
      | some st => { db with ob := Function.update db.ob m (some ⟨row.msg, st⟩) }
      | none => db
    | none => db
  | .extend m r => setSt (extendSt r) db m
  | .purge D => { db with ob := purgeOb D db.ob }
  | .requeue m => setSt requeueSt db m
  | .discard m g e => dropIf (discardable g e) db m

/-- Systems reached from the empty database, in one serial order of writes and runner transactions. -/
inductive SReach (S : Finset ℕ) (nx : Status → Act → Option Status) : DB → Prop
  | empty : SReach S nx DB.empty
  | step {db : DB} (x : Sys) : SReach S nx db → SReach S nx (sstep S nx db x)

/-- The successful claims a step makes on message `m`. -/
def cl (nx : Status → Act → Option Status) (m : ℕ) (db : DB) : Sys → ℕ
  | .run m' a => if m' = m then ((db.ob m).bind fun row => (nx row.st a).map Status.c).getD 0 else 0
  | _ => 0

/-- The successful claims a run of steps makes on message `m`. -/
noncomputable def claims (S : Finset ℕ) (nx : Status → Act → Option Status) (m : ℕ) : DB → List Sys → ℕ
  | _, [] => 0
  | db, x :: L => cl nx m db x + claims S nx m (sstep S nx db x) L

/-- A requeue of row `m` that finds it dead, so it matches; a requeue of a row that is not dead counts 0. -/
def rq (m : ℕ) (db : DB) : Sys → ℕ
  | .requeue m' => if m' = m ∧ (db.ob m).map Row.st = some .dead then 1 else 0
  | .write _ | .run _ _ | .extend _ _ | .purge _ | .discard _ _ _ => 0

/-- The requeues of row `m` in a run of steps that find it dead. -/
noncomputable def rqs (S : Finset ℕ) (nx : Status → Act → Option Status) (m : ℕ) : DB → List Sys → ℕ
  | _, [] => 0
  | db, x :: L => rq m db x + rqs S nx m (sstep S nx db x) L

/-- `setSt`'s effect on the row value. -/
def updS (f : Status → Option Status) : Option Row → Option Row
  | some row => match f row.st with
    | some st => some ⟨row.msg, st⟩
    | none => some row
  | none => none

/-- `dropIf`'s effect on the row value. -/
def updD (g : Status → Bool) : Option Row → Option Row
  | some row => if g row.st then none else some row
  | none => none

/-- A requeue or a discard of row `m` writes row `m` only, from row `m`'s current value only. -/
lemma setSt_eq (f : Status → Option Status) (db : DB) (m : ℕ) :
    setSt f db m = { db with ob := Function.update db.ob m (updS f (db.ob m)) } := by
  unfold setSt; split
  · rename_i row hm; split
    · rename_i st hst; simp [updS, hm, hst]
    · rename_i hst
      have : Function.update db.ob m (updS f (db.ob m)) = db.ob := by
        rw [show updS f (db.ob m) = db.ob m by simp [updS, hm, hst]]; exact Function.update_eq_self _ _
      simp [this]
  · rename_i hm
    have : Function.update db.ob m (updS f (db.ob m)) = db.ob := by
      rw [show updS f (db.ob m) = db.ob m by simp [updS, hm]]; exact Function.update_eq_self _ _
    simp [this]

lemma dropIf_eq (g : Status → Bool) (db : DB) (m : ℕ) :
    dropIf g db m = { db with ob := Function.update db.ob m (updD g (db.ob m)) } := by
  unfold dropIf; split
  · rename_i row hm; split_ifs with hg
    · simp [updD, hm, hg]
    · have : Function.update db.ob m (updD g (db.ob m)) = db.ob := by
        rw [show updD g (db.ob m) = db.ob m by simp [updD, hm, hg]]; exact Function.update_eq_self _ _
      simp [this]
  · rename_i hm
    have : Function.update db.ob m (updD g (db.ob m)) = db.ob := by
      rw [show updD g (db.ob m) = db.ob m by simp [updD, hm]]; exact Function.update_eq_self _ _
    simp [this]

/-- Well-formed statuses: a pending row has claims left, a claimed row has one holder. -/
def WF (N : ℕ) : Status → Prop
  | .pending k _ => k < N
  | .claimed rs k => k ≤ N ∧ rs.card = 1
  | _ => True

def pot (N : ℕ) : Status → ℕ
  | .pending k _ | .claimed _ k => N - k
  | _ => 0

/-- The claims left to message `m`: `N` before it is written, none once it is purged. -/
def P (N : ℕ) (db : DB) (m : ℕ) : ℕ := if db.next ≤ m then N else ((db.ob m).map fun row => pot N row.st).getD 0

/-- The outbox invariant: no row at or past the next message id, each row under its own id and well-formed. -/
def SInv (N : ℕ) (db : DB) : Prop :=
  (∀ k, db.next ≤ k → db.ob k = none) ∧ ∀ k row, db.ob k = some row → row.msg.mid = k ∧ WF N row.st

lemma next_wf {N : ℕ} {x y : Status} {a : Act} (hw : WF N x) (h : next N x a = some y) :
    WF N y ∧ pot N y + y.c ≤ pot N x := by
  cases x <;> cases a <;> simp only [next, reduceCtorEq] at h <;> (try split_ifs at h) <;> cases h
  all_goals simp_all [WF, pot, Status.c]
  all_goals omega

lemma sstep_s {nx : Status → Act → Option Status} {db : DB} {m : ℕ} {a : Act} :
    (sstep S nx db (.run m a)).s = db.s := by
  simp only [sstep]; split
  · split <;> rfl
  · rfl

lemma extendSt_eq {r : ℕ} {x y : Status} (h : extendSt r x = some y) : y = x := by
  cases x <;> simp only [extendSt, reduceCtorEq] at h; split_ifs at h; cases h; rfl

/-- On the model's state an extend changes nothing: it keeps the status, and the lease it moves is not modelled. -/
theorem extend_id (nx : Status → Act → Option Status) (db : DB) (m r : ℕ) : sstep S nx db (.extend m r) = db := by
  simp only [sstep, setSt]; split
  · rename_i row hm; split
    · rename_i st hst; rw [extendSt_eq hst]
      have : Function.update db.ob m (some ⟨row.msg, row.st⟩) = db.ob := by rw [← hm]; exact Function.update_eq_self _ _
      simp [this]
    · rfl
  · rfl

lemma purgeOb_some {D : Finset ℕ} {ob : ℕ → Option Row} {k : ℕ} {row : Row} (h : purgeOb D ob k = some row) :
    ob k = some row := by
  unfold purgeOb at h; split_ifs at h; exact h

lemma purgeOb_none {D : Finset ℕ} {ob : ℕ → Option Row} {k : ℕ} (h : ob k = none) : purgeOb D ob k = none := by
  simp [purgeOb, h]

lemma P_le (N : ℕ) (db : DB) (m : ℕ) : P N db m ≤ N := by
  unfold P; split_ifs
  · exact le_rfl
  · rcases db.ob m with _ | ⟨_, st⟩
    · simp
    · cases st <;> simp [pot]

/-- One system step keeps the invariant and spends a claim of `m` only from the claims left; a requeue that finds row
`m` dead gives back at most `N`. -/
lemma sstep_inv {N : ℕ} (hN : 0 < N) {db : DB} (x : Sys) (h : SInv N db) (m : ℕ) :
    SInv N (sstep S (next N) db x) ∧
      cl (next N) m db x + P N (sstep S (next N) db x) m ≤ P N db m + N * rq m db x := by
  obtain ⟨hf, hr⟩ := h
  cases x with
  | requeue m' =>
    simp only [cl, zero_add]
    rcases hm' : db.ob m' with _ | ⟨msg, st0⟩
    · have he : sstep S (next N) db (.requeue m') = db := by simp [sstep, setSt, hm']
      rw [he]; exact ⟨⟨hf, hr⟩, Nat.le_add_right _ _⟩
    have hlt : m' < db.next := by by_contra hc; simp [hf m' (by omega)] at hm'
    have hmid := (hr m' _ hm').1
    by_cases hd : st0 = .dead
    · subst hd
      have he : sstep S (next N) db (.requeue m') =
          { db with ob := Function.update db.ob m' (some ⟨msg, .pending 0 0⟩) } := by
        simp [sstep, setSt, hm', requeueSt]
      rw [he]; refine ⟨⟨fun k hk => ?_, fun k r hk => ?_⟩, ?_⟩
      · simp only at hk; simp [Function.update_of_ne (show k ≠ m' by omega), hf k hk]
      · simp only at hk; by_cases hkm : k = m'
        · subst hkm; simp only [Function.update_self, Option.some.injEq] at hk; subst hk; exact ⟨hmid, hN⟩
        · rw [Function.update_of_ne hkm] at hk; exact hr k r hk
      · by_cases hmm : m' = m
        · subst hmm; simp [P, hm', pot, rq, show ¬ db.next ≤ m' by omega]
        · simp [P, Function.update_of_ne (Ne.symm hmm), rq, hmm]
    · have he : sstep S (next N) db (.requeue m') = db := by
        cases st0 <;> first | exact absurd rfl hd | simp [sstep, setSt, hm', requeueSt]
      rw [he]; exact ⟨⟨hf, hr⟩, Nat.le_add_right _ _⟩
  | discard m' g e =>
    simp only [cl, rq, zero_add, mul_zero, add_zero]
    have he : sstep S (next N) db (.discard m' g e) =
        { db with ob := Function.update db.ob m' (updD (discardable g e) (db.ob m')) } :=
      dropIf_eq _ _ _
    rw [he]; refine ⟨⟨fun k hk => ?_, fun k r hk => ?_⟩, ?_⟩
    · by_cases hkm : k = m'
      · subst hkm; simp [updD, hf k hk]
      · simp [Function.update_of_ne hkm, hf k hk]
    · simp only at hk; by_cases hkm : k = m'
      · subst hkm; simp only [Function.update_self] at hk
        rcases hm' : db.ob k with _ | row
        · simp [updD, hm'] at hk
        · simp only [updD, hm'] at hk; split_ifs at hk; cases hk; exact hr k _ hm'
      · rw [Function.update_of_ne hkm] at hk; exact hr k r hk
    · by_cases hmm : m' = m
      · subst hmm; simp only [P, Function.update_self]; split_ifs
        · exact le_rfl
        · rcases db.ob m' with _ | row
          · simp [updD]
          · simp only [updD]; split_ifs <;> simp
      · simp [P, Function.update_of_ne (Ne.symm hmm)]
  | write c =>
    simp only [rq, mul_zero, add_zero]
    simp only [sstep, cl, zero_add]; unfold estep; split
    · split_ifs
      · refine ⟨⟨fun k hk => ?_, fun k row hk => ?_⟩, ?_⟩
        · simp only at hk; simp [Function.update_of_ne (show k ≠ db.next by omega), hf k (by omega)]
        · by_cases hkn : k = db.next
          · subst hkn; simp only [Function.update_self, Option.some.injEq] at hk; subst hk; exact ⟨rfl, hN⟩
          · simp only at hk; rw [Function.update_of_ne hkn] at hk; exact hr k row hk
        · by_cases hm : m = db.next
          · subst hm; simp [P, pot]
          · by_cases hlt : m < db.next
            · simp [P, Function.update_of_ne hm, show ¬ db.next ≤ m by omega, show ¬ db.next + 1 ≤ m by omega]
            · simp [P, show db.next ≤ m by omega, show db.next + 1 ≤ m by omega]
      · exact ⟨⟨hf, hr⟩, le_rfl⟩
    · exact ⟨⟨hf, hr⟩, le_rfl⟩
  | extend m' r => rw [extend_id]; exact ⟨⟨hf, hr⟩, by simp [cl, rq]⟩
  | purge D =>
    simp only [rq, mul_zero, add_zero]
    refine ⟨⟨fun k hk => purgeOb_none (hf k hk), fun k row hk => hr k row (purgeOb_some hk)⟩, ?_⟩
    simp only [sstep, cl, zero_add, P]
    by_cases h : db.next ≤ m
    · simp [h]
    · simp only [h, if_false]; unfold purgeOb; split_ifs <;> simp
  | run m' a =>
    simp only [rq, mul_zero, add_zero]
    rcases hm' : db.ob m' with _ | row
    · refine ⟨by simp only [sstep, hm']; exact ⟨hf, hr⟩, ?_⟩
      simp only [sstep, hm', cl]; split_ifs with h <;> simp_all
    rcases hst : next N row.st a with _ | st
    · refine ⟨by simp only [sstep, hm', hst]; exact ⟨hf, hr⟩, ?_⟩
      simp only [sstep, hm', hst, cl]; split_ifs with h <;> simp_all
    obtain ⟨hmid, hw⟩ := hr m' row hm'
    have hn := next_wf hw hst
    have hlt : m' < db.next := by by_contra hc; simp [hf m' (by omega)] at hm'
    refine ⟨⟨fun k hk => ?_, fun k r hk => ?_⟩, ?_⟩
    · simp only [sstep, hm', hst] at hk ⊢; simp [Function.update_of_ne (show k ≠ m' by omega), hf k hk]
    · simp only [sstep, hm', hst] at hk; by_cases hkm : k = m'
      · subst hkm; simp only [Function.update_self, Option.some.injEq] at hk; subst hk; exact ⟨hmid, hn.1⟩
      · rw [Function.update_of_ne hkm] at hk; exact hr k r hk
    · simp only [sstep, hm', hst, cl]; by_cases hmm : m' = m
      · subst hmm; simp [P, hm', hst, show ¬ db.next ≤ m' by omega]; omega
      · simp [P, Function.update_of_ne (Ne.symm hmm), hmm]

/-- Rule: "reachable systems keep `Reference`'s INV, and every row is under its own message id, well-formed, and
below the counter". -/
theorem sreach_inv {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) : Inv db.s ∧ SInv N db := by
  suffices PReach Guards.all db.s ∧ SInv N db from ⟨policy_preserves_inv this.1, this.2⟩
  induction h with
  | empty => exact ⟨.empty, fun _ _ => rfl, fun _ _ h => by simp [DB.empty] at h⟩
  | step x _ ih =>
    rename_i db _
    refine ⟨?_, (sstep_inv hN x ih.2 0).1⟩
    cases x with
    | write c => simp only [sstep]; unfold estep; split
                 · split_ifs <;> exact .step c.pol c.a c.w ih.1 ‹_›
                 · exact ih.1
    | run m a => rw [sstep_s]; exact ih.1
    | extend m r => rw [extend_id]; exact ih.1
    | purge D => exact ih.1
    | requeue m => simp only [sstep, setSt_eq]; exact ih.1
    | discard m g e => simp only [sstep, dropIf_eq]; exact ih.1

/-- `outbox_atomic_sel` on every reachable system: a write leaves a message iff it committed and its resource is in
`S`, and touches no other row. -/
theorem outbox_atomic_reach {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) (c : Com) :
    (((estep S db c).ob db.next).isSome ↔
      (∃ s', pstep Guards.all c.pol c.a db.s c.w = .ok s') ∧ sel S c.res ∧
        c.w.restoresLive (db.s c.w.id) = false) ∧
    ∀ k ≠ db.next, (estep S db c).ob k = db.ob k :=
  let h := outbox_atomic_sel (S := S) (c := c) ((sreach_inv hN h).2.1 _ le_rfl); ⟨h.1, h.2.1⟩

/-- Rule: "the row names one holder (`claimed_by`)", for every row of every reachable system; after a takeover (the
lease ended and another runner claimed the row) the old runner may still be running its handler. The claim is
one atomic transaction whose guard reads the current row (`FOR UPDATE SKIP LOCKED`); `claim_stale_two_holders` shows
a reachable system where a claim reading a stale row leaves two holders (header). G7: it holds over runs with requeues
and discards (a requeue matches no claimed row; `requeue_claimed_breaks`). Go test: a retry of a claimed row is 409
and leaves `claimed_by`, `attempts` and `claimed_until` as they were. -/
theorem claim_exclusive {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {msg : Msg}
    {rs : Finset ℕ} {k : ℕ} (hm : db.ob m = some ⟨msg, .claimed rs k⟩) {r₁ r₂ : ℕ} (h₁ : r₁ ∈ rs) (h₂ : r₂ ∈ rs) :
    r₁ = r₂ :=
  Finset.card_le_one.mp ((sreach_inv hN h).2.2 m _ hm).2.2.le r₁ h₁ r₂ h₂

lemma claims_le {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ∀ (L : List Sys) (db : DB), SInv N db → claims S (next N) m db L ≤ P N db m + N * rqs S (next N) m db L := by
  intro L; induction L with
  | nil => intro _ _; simp [claims, rqs]
  | cons x L ih =>
    intro db h; have := sstep_inv (S := S) hN x h m; have := ih _ this.1; simp only [claims, rqs, Nat.mul_add]
    omega

lemma sstep_next_le {nx : Status → Act → Option Status} (db : DB) (x : Sys) : db.next ≤ (sstep S nx db x).next := by
  cases x with
  | write c => simp only [sstep]; unfold estep; split
               · split_ifs <;> simp
               · exact le_rfl
  | run m a => simp only [sstep]; split
               · split <;> exact le_rfl
               · exact le_rfl
  | extend m r => rw [extend_id]
  | purge D => exact le_rfl
  | requeue m => simp [sstep, setSt_eq]
  | discard m g e => simp [sstep, dropIf_eq]

/-- A set of statuses that no runner transaction leaves stays, with the row's message, over any run, or the row is
purged (only a delivered row is, `purge_only_delivered`) or discarded; an id below the counter with no row
never holds one again. G7: a requeue keeps the set too, or no requeue in the run finds the row dead. -/
lemma stays (N : ℕ) (Q : Status → Prop) (hQ : ∀ x a y, Q x → next N x a = some y → Q y) {m : ℕ} :
    ∀ (L : List Sys) (db : DB) (msg : Msg), ((∀ x y, Q x → requeueSt x = some y → Q y) ∨ rqs S (next N) m db L = 0) →
      m < db.next → (db.ob m = none ∨ ∃ st, db.ob m = some ⟨msg, st⟩ ∧ Q st) →
      ((L.foldl (sstep S (next N)) db).ob m = none ∨
        ∃ st', (L.foldl (sstep S (next N)) db).ob m = some ⟨msg, st'⟩ ∧ Q st') := by
  intro L; induction L with
  | nil => intro _ _ _ _ h; exact h
  | cons x L ih =>
    intro db msg hR hlt hq
    have hR' : (∀ x y, Q x → requeueSt x = some y → Q y) ∨ rqs S (next N) m (sstep S (next N) db x) L = 0 := by
      rcases hR with h | h
      · exact Or.inl h
      · right; simp only [rqs] at h; omega
    have hlt' : m < (sstep S (next N) db x).next := lt_of_lt_of_le hlt (sstep_next_le db x)
    refine ih _ msg hR' hlt' ?_
    cases x with
    | requeue m' =>
      simp only [sstep, setSt_eq]
      by_cases hmm : m' = m
      · subst hmm; simp only [Function.update_self]
        rcases hq with hm | ⟨st, hm, hq⟩
        · left; simp [updS, hm]
        · right; rcases hy : requeueSt st with _ | y
          · exact ⟨st, by simp [updS, hm, hy], hq⟩
          · refine ⟨y, by simp [updS, hm, hy], ?_⟩
            rcases hR with hR | hR
            · exact hR _ _ hq hy
            · cases st <;> simp [requeueSt] at hy; simp [rqs, rq, hm] at hR
      · simp only [Function.update_of_ne (Ne.symm hmm)]; exact hq
    | discard m' g e =>
      simp only [sstep, dropIf_eq]
      by_cases hmm : m' = m
      · subst hmm; simp only [Function.update_self]
        rcases hq with hm | ⟨st, hm, hq⟩
        · left; simp [updD, hm]
        · simp only [updD, hm]; split_ifs
          · exact Or.inl rfl
          · exact Or.inr ⟨st, rfl, hq⟩
      · simp only [Function.update_of_ne (Ne.symm hmm)]; exact hq
    | write c =>
      have : (sstep S (next N) db (.write c)).ob m = db.ob m := by
        simp only [sstep]; unfold estep; split
        · split_ifs
          · simp [Function.update_of_ne (show m ≠ db.next by omega)]
          · rfl
        · rfl
      rw [this]; exact hq
    | run m' a =>
      by_cases hmm : m' = m
      · subst hmm; rcases hq with hm | ⟨st, hm, hq⟩
        · left; simp [sstep, hm]
        · right; rcases hy : next N st a with _ | y
          · exact ⟨st, by simp [sstep, hm, hy], hq⟩
          · exact ⟨y, by simp [sstep, hm, hy], hQ _ _ _ hq hy⟩
      · have : (sstep S (next N) db (.run m' a)).ob m = db.ob m := by
          simp only [sstep]; split
          · split
            · simp [Function.update_of_ne (Ne.symm hmm)]
            · rfl
          · rfl
        rw [this]; exact hq
    | extend m' r => rw [extend_id]; exact hq
    | purge D =>
      simp only [sstep, purgeOb]; split_ifs
      · exact Or.inl rfl
      · exact hq

lemma foldl_next_le {nx : Status → Act → Option Status} :
    ∀ (L : List Sys) (db : DB), db.next ≤ (L.foldl (sstep S nx) db).next := by
  intro L; induction L with
  | nil => intro _; exact le_rfl
  | cons x L ih => intro db; exact le_trans (sstep_next_le db x) (ih _)

lemma lt_next {N : ℕ} {db : DB} (h : SInv N db) {m : ℕ} {row : Row} (hm : db.ob m = some row) : m < db.next := by
  by_contra hc; simp [h.1 m (by omega)] at hm

/-- Rule: "a message is claimed at most N times, then it is dead and never claimed again": any run from the empty
database makes at most `N` successful claims on any message id; a dead row of a reachable system takes no claim in
any later run and stays dead. Changed with the lease: it stays dead or becomes delivered, since a late success
(`done` from a runner that outlived its lease) still delivers it. Changed with purge: a delivered row may then
be purged, so it may also end with no row (a dead row itself is never purged). Changed with G7's requeue: the bound is
per requeue that finds the row dead (`rqs`; a requeue of a row that is not dead counts 0, so a requeue that reset a
pending or claimed row would break (1)). (1) From the empty database a run makes at
most `N` claims on `m` for each requeue that finds `m` dead, plus `N`. (2) From any reachable system a run with no such
requeue makes at most `N`, so at most `N` claims follow the last one. (3) A dead row in a run with no such requeue
takes no claim and ends dead, delivered or with no row (a purge after a late `done`, or a discard).
Go test: a dead row, retried, is claimed again with attempts from 0 and is dead again after `N` more failures; a retry
of a row that is not dead leaves `attempts` as it is. -/
theorem retry_bounded {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (∀ L, claims S (next N) m DB.empty L ≤ N * (rqs S (next N) m DB.empty L + 1)) ∧
    (∀ db L, SReach S (next N) db → rqs S (next N) m db L = 0 → claims S (next N) m db L ≤ N) ∧
    ∀ db msg L, SReach S (next N) db → db.ob m = some ⟨msg, .dead⟩ → rqs S (next N) m db L = 0 →
      claims S (next N) m db L = 0 ∧ ((L.foldl (sstep S (next N)) db).ob m = some ⟨msg, .dead⟩ ∨
        (L.foldl (sstep S (next N)) db).ob m = some ⟨msg, .delivered⟩ ∨
        (L.foldl (sstep S (next N)) db).ob m = none) := by
  refine ⟨fun L => ?_, fun db L h hr => ?_, fun db msg L h hm hr => ⟨?_, ?_⟩⟩
  · have := claims_le (S := S) hN m L _ (sreach_inv (S := S) hN .empty).2
    have h0 : P N DB.empty m = N := by simp [P, DB.empty]
    rw [h0] at this; rw [Nat.mul_add, mul_one]; omega
  · have := claims_le (S := S) hN m L db (sreach_inv hN h).2; rw [hr, mul_zero, add_zero] at this
    exact this.trans (P_le N db m)
  rotate_left
  · rcases stays (S := S) N (fun x => x = .dead ∨ x = .delivered)
      (by rintro x a y (rfl | rfl) hy <;> cases a <;> simp [next] at hy; simp [← hy]) L db msg (Or.inr hr)
      (lt_next (sreach_inv hN h).2 hm) (Or.inr ⟨_, hm, Or.inl rfl⟩) with h0 | ⟨st', h1, h2⟩
    · exact Or.inr (Or.inr h0)
    · rcases h2 with rfl | rfl <;> simp [h1]
  have := claims_le (S := S) hN m L db (sreach_inv hN h).2
  simp [P, hm, pot, hr, show ¬ db.next ≤ m from not_le.mpr (lt_next (sreach_inv hN h).2 hm)] at this; exact this

def μ (N : ℕ) : Status → ℕ
  | .pending k _ => 3 * (N - k) + 1
  | .claimed _ k => 3 * (N - k) + 2
  | .dead => 1
  | .delivered => 0

/-- Rule: "each runner step strictly decreases a measure (pending attempts left)": on any row of a reachable system
a successful runner transaction writes its new status into that row, which is well-formed and of a smaller `μ`, so a
row takes at most `μ N` successful runner transactions. -/
theorem terminates {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {row : Row} {a : Act}
    {st : Status} (hm : db.ob m = some row) (ha : next N row.st a = some st) :
    (sstep S (next N) db (.run m a)).ob m = some ⟨row.msg, st⟩ ∧ μ N st < μ N row.st ∧ WF N st := by
  have hw := ((sreach_inv hN h).2.2 m row hm).2
  refine ⟨by simp [sstep, hm, ha], ?_, (next_wf hw ha).1⟩
  obtain ⟨msg, x⟩ := row; simp only at ha hw ⊢
  cases x <;> cases a <;> simp only [next, reduceCtorEq] at ha <;> (try split_ifs at ha) <;> cases ha
  all_goals simp_all [WF, μ]
  all_goals omega

/-- Rule: "a message is stuck exactly when it is delivered": on a row of a reachable system, no runner transaction
changes the database exactly when the row is delivered (a pending row is claimable once due, a claimed or dead one can
be done). A dead row is not stuck only because a late `done` from any runner can still deliver it; it takes no claim
and no failure (`retry_bounded`), so a dead message ends dead or delivered. -/
theorem stuck_iff_delivered {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {row : Row}
    (hm : db.ob m = some row) :
    (∀ a, sstep S (next N) db (.run m a) = db) ↔ row.st = .delivered := by
  have hw := ((sreach_inv hN h).2.2 m row hm).2
  have none_of : ∀ a, sstep S (next N) db (.run m a) = db → next N row.st a = none := by
    intro a ha; rcases hst : next N row.st a with _ | st
    · rfl
    · have h1 := (terminates hN h hm hst).1; rw [ha, hm] at h1
      have h2 := (terminates hN h hm hst).2.1; simp only [Option.some.injEq] at h1
      have h3 := congrArg Row.st h1; simp only at h3; rw [← h3] at h2; omega
  constructor
  · intro hs; obtain ⟨msg, x⟩ := row; simp only at hw ⊢
    cases x with
    | pending k d => simpa [next] using none_of (.claim 0 d) (hs _)
    | claimed rs k => simpa [next] using none_of (.done 0) (hs _)
    | delivered => simp
    | dead => simpa [next] using none_of (.done 0) (hs _)
  · intro hf a; obtain ⟨msg, x⟩ := row; simp only at hf; subst hf; cases a <;> simp [sstep, hm, next]

/-! ## A success is never lost -/

/-- Rule: "a runner that lost its lease and then reports success leaves the message `delivered`": on any row, a
`done` from any runner `r`, whether it holds the row or not (another runner claimed it after `r`'s lease ended, failed
it back to pending, or buried it), leaves the row delivered with its message. `lost_lease_reachable` shows a reachable
row whose holder is not the runner that succeeds; `done_holder_only_loses` shows a holder-only `done` fails this. -/
theorem late_success_delivers (N : ℕ) {db : DB} {m : ℕ} {row : Row} (hm : db.ob m = some row) (r : ℕ) :
    (sstep S (next N) db (.run m (.done r))).ob m = some ⟨row.msg, .delivered⟩ := by
  obtain ⟨msg, x⟩ := row; cases x <;> simp [sstep, hm, next]

/-- Rule: "no `retry`, `bury` or `claim` changes a delivered message": no runner transaction matches a delivered
status (a failure is `retry` or, at the last attempt, `bury`), and a delivered row of a reachable system stays
delivered, with its message, in every later run of writes, runner transactions, extends and purges, or is purged.
Changed with purge: before it the row stayed delivered; now it stays delivered or has no row, and an id with no
row never holds one again (`purged_stays_gone`), so a purged message is never claimed, retried or redelivered. G7: it
holds over runs with requeues and discards (a requeue matches no delivered row; a discard of one leaves no row).
Go test: a retry of a delivered row is 409 `not_dead` and the row stays delivered (`done_then_requeue_redelivers`). -/
theorem delivered_is_final {N : ℕ} (hN : 0 < N) :
    (∀ a, next N .delivered a = none) ∧
    ∀ (db : DB) (m : ℕ) (msg : Msg) (L : List Sys), SReach S (next N) db → db.ob m = some ⟨msg, .delivered⟩ →
      (L.foldl (sstep S (next N)) db).ob m = some ⟨msg, .delivered⟩ ∨ (L.foldl (sstep S (next N)) db).ob m = none := by
  have hd : ∀ a, next N .delivered a = none := by intro a; cases a <;> rfl
  refine ⟨hd, fun db m msg L h hm => ?_⟩
  rcases stays N (· = .delivered) (by rintro x a y rfl hy; simp [hd] at hy) L db msg
    (Or.inl (by rintro x y rfl hy; simp [requeueSt] at hy))
    (lt_next (sreach_inv hN h).2 hm) (Or.inr ⟨_, hm, rfl⟩) with h0 | ⟨st', h1, rfl⟩
  · exact Or.inr h0
  · exact Or.inl h1

/-- Rule: "a purged message never comes back": an id below the counter with no row (in a reachable system only
a purge leaves one) has no row after any later run; no write reuses it (a write takes the counter, the Go's UUID v4). -/
theorem purged_stays_gone (N : ℕ) {db : DB} {m : ℕ} (hlt : m < db.next) (hm : db.ob m = none) (L : List Sys) :
    (L.foldl (sstep S (next N)) db).ob m = none := by
  rcases stays (S := S) N (fun _ => False) (by simp) L db ⟨0, 0, 0, .create, 0, 0⟩ (Or.inl (by simp)) hlt (Or.inl hm)
    with h | ⟨_, _, h⟩
  · exact h
  · exact h.elim

/-- Rule: "a purge deletes delivered rows only": after a purge batch every row is the same as before, or it was
delivered, named in the batch, and is gone. Pending, claimed and dead rows stay. -/
theorem purge_only_delivered (nx : Status → Act → Option Status) (db : DB) (D : Finset ℕ) (m : ℕ) :
    (sstep S nx db (.purge D)).ob m = db.ob m ∨
      (m ∈ D ∧ (db.ob m).map Row.st = some .delivered ∧ (sstep S nx db (.purge D)).ob m = none) := by
  simp only [sstep, purgeOb]; split_ifs with h
  · exact Or.inr ⟨h.1, h.2, rfl⟩
  · exact Or.inl rfl

lemma sreach_foldl {nx : Status → Act → Option Status} :
    ∀ (L : List Sys) {db : DB}, SReach S nx db → SReach S nx (L.foldl (sstep S nx) db) := by
  intro L; induction L with
  | nil => intro _ h; exact h
  | cons x L ih => intro _ h; exact ih (.step x h)

/-- Rule: "the dead state is reached only by failures: a message whose handler ever succeeded is never `dead`". Over
any run `L` from a reachable system in which message `m` is written: if `L` holds a success `done r` for `m` (from any
runner, at any point), the row of `m` ends delivered, so not dead. A success that is never reported (the runner dies
first) is outside the model (header). Changed with purge: it ends delivered or purged (a purge takes delivered
rows only), never dead. -/
theorem success_never_dead {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {row : Row}
    (hm : db.ob m = some row) {L : List Sys} {r : ℕ} (hL : Sys.run m (.done r) ∈ L) :
    ((L.foldl (sstep S (next N)) db).ob m = some ⟨row.msg, .delivered⟩ ∨ (L.foldl (sstep S (next N)) db).ob m = none) ∧
      ((L.foldl (sstep S (next N)) db).ob m).map Row.st ≠ some .dead := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hL
  have hlt := lt_next (sreach_inv hN h).2 hm
  have hlt₁ : m < (L₁.foldl (sstep S (next N)) db).next := lt_of_lt_of_le hlt (foldl_next_le L₁ db)
  have h₁ := sreach_foldl L₁ h
  suffices H : ((L₂.foldl (sstep S (next N)) (sstep S (next N) (L₁.foldl (sstep S (next N)) db) (.run m (.done r)))).ob m
      = some ⟨row.msg, .delivered⟩ ∨
      (L₂.foldl (sstep S (next N)) (sstep S (next N) (L₁.foldl (sstep S (next N)) db) (.run m (.done r)))).ob m = none) by
    simp only [List.foldl_append, List.foldl_cons]; refine ⟨H, ?_⟩; rcases H with H | H <;> simp [H]
  rcases stays (S := S) N (fun _ => True) (by simp) L₁ db row.msg (Or.inl (by simp)) hlt (Or.inr ⟨_, hm, trivial⟩)
    with h0 | ⟨st, h1, -⟩
  · refine Or.inr (purged_stays_gone N ?_ ?_ L₂)
    · exact lt_of_lt_of_le hlt₁ (sstep_next_le _ _)
    · simp [sstep, h0]
  · exact (delivered_is_final hN).2 _ m row.msg L₂ (.step _ h₁) (late_success_delivers (S := S) N h1 r)

/-! ## Delivery: the effect once per message id -/

/-- The handler of a delivered message id: it reads the message's row by id from the outbox. -/
def hOf {σ : Type} (ob : ℕ → Option Row) (h : Msg → σ → σ) (e : Spec.Module.Ev) (s : σ) : σ :=
  match ob e.1 with
  | some row => h row.msg s
  | none => s

def evOf (i : ℕ) : Spec.Module.Ev := (i, 0)

/-- Rule: "with the dedup row the handler's effect happens once per message id even if delivery repeats": whatever
the list `D` of delivered ids (retries and redeliveries included), the wrapped handler has the effect of each id's
first delivery, in order. At most once per id: that every message is delivered at least once is NOT proved (`D` is
any list, not tied to the delivered rows). A bridge of `Spec.Module.exactly_once`. -/
theorem effect_once_per_id {σ : Type} (ob : ℕ → Option Row) (h : Msg → σ → σ) (D : List ℕ) (s : σ) :
    ((D.map evOf).foldl (Spec.Module.wrap (hOf ob h)) (s, ∅)).1 =
      (D.map evOf).eraseDups.foldl (fun s e => hOf ob h e s) s := by
  refine Spec.Module.exactly_once _ _ ?_ s
  intro e he e' he' hid
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; obtain ⟨j, -, rfl⟩ := List.mem_map.mp he'
  simp_all [evOf]

/-! ## The runner's statements at READ COMMITTED -/

/-- A runner transaction's effect on one row value (`none`: no row, nothing to match). -/
def upd (nx : Status → Act → Option Status) (a : Act) : Option Row → Option Row
  | some row => match nx row.st a with
    | some st => some ⟨row.msg, st⟩
    | none => some row
  | none => none

lemma sstep_write (nx : Status → Act → Option Status) (db : DB) (c : Com) : sstep S nx db (.write c) = estep S db c := rfl

lemma sstep_purge (nx : Status → Act → Option Status) (db : DB) (D : Finset ℕ) :
    sstep S nx db (.purge D) = { db with ob := purgeOb D db.ob } := rfl

/-- A runner transaction on row `m` writes row `m` only, from row `m`'s current value only. -/
lemma sstep_run (nx : Status → Act → Option Status) (db : DB) (m : ℕ) (a : Act) :
    sstep S nx db (.run m a) = { db with ob := Function.update db.ob m (upd nx a (db.ob m)) } := by
  simp only [sstep]; split
  · rename_i row hm; split
    · rename_i st hst; simp [upd, hm, hst]
    · rename_i hst
      have : Function.update db.ob m (upd nx a (db.ob m)) = db.ob := by
        rw [show upd nx a (db.ob m) = db.ob m by simp [upd, hm, hst]]; exact Function.update_eq_self _ _
      simp [this]
  · rename_i hm
    have : Function.update db.ob m (upd nx a (db.ob m)) = db.ob := by
      rw [show upd nx a (db.ob m) = db.ob m by simp [upd, hm]]; exact Function.update_eq_self _ _
    simp [this]

/-- Rule: "runner statements on different rows commute": for every transition `nx`, a runner transaction on
row `m` and one on row `m' ≠ m`, in either order, leave the same database. -/
theorem run_comm (nx : Status → Act → Option Status) (db : DB) {m m' : ℕ} (h : m ≠ m') (a b : Act) :
    sstep S nx (sstep S nx db (.run m a)) (.run m' b) = sstep S nx (sstep S nx db (.run m' b)) (.run m a) := by
  simp only [sstep_run, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]

/-- Rule: "a runner statement commutes with a write that inserts another row": a runner transaction on row
`m` and an app write whose message takes another id (`m ≠ db.next`) leave the same database in either order. The
write reads no row of the outbox (the SERIALIZABLE app write never reads `z0_outbox`; test A6). -/
theorem run_write_comm (nx : Status → Act → Option Status) (db : DB) (c : Com) {m : ℕ} (a : Act) (hm : m ≠ db.next) :
    sstep S nx (sstep S nx db (.write c)) (.run m a) = sstep S nx (sstep S nx db (.run m a)) (.write c) := by
  rw [sstep_write, sstep_write, sstep_run, sstep_run]; unfold estep
  cases hs : pstep Guards.all c.pol c.a db.s c.w <;> simp only [hs]
  split_ifs
  · simp only [msgOf, Function.update_of_ne hm]; rw [Function.update_comm hm]
  · rfl

/-- Rule: "a purge batch commutes with every write": the write's new row is pending, never purged. -/
theorem purge_write_comm (nx : Status → Act → Option Status) (db : DB) (c : Com) (D : Finset ℕ) :
    sstep S nx (sstep S nx db (.write c)) (.purge D) = sstep S nx (sstep S nx db (.purge D)) (.write c) := by
  rw [sstep_write, sstep_write, sstep_purge, sstep_purge]; unfold estep
  cases hs : pstep Guards.all c.pol c.a db.s c.w <;> simp only [hs]
  split_ifs
  · simp only [msgOf]; congr 1; funext k; by_cases hk : k = db.next
    · subst hk; simp [purgeOb]
    · simp [purgeOb, Function.update_of_ne hk]
  · rfl

/-- Rule: "a purge batch commutes with a runner statement on a row outside the batch". -/
theorem purge_run_comm (nx : Status → Act → Option Status) (db : DB) (D : Finset ℕ) {m : ℕ} (a : Act) (hm : m ∉ D) :
    sstep S nx (sstep S nx db (.run m a)) (.purge D) = sstep S nx (sstep S nx db (.purge D)) (.run m a) := by
  rw [sstep_run, sstep_run, sstep_purge, sstep_purge]; congr 1; funext k; by_cases hk : k = m
  · subst hk; simp [purgeOb, hm]
  · simp [purgeOb, Function.update_of_ne hk]

/-- Rule: "two purge batches commute". -/
theorem purge_purge_comm (nx : Status → Act → Option Status) (db : DB) (D D' : Finset ℕ) :
    sstep S nx (sstep S nx db (.purge D)) (.purge D') = sstep S nx (sstep S nx db (.purge D')) (.purge D) := by
  rw [sstep_purge, sstep_purge, sstep_purge, sstep_purge]; congr 1; funext k; simp only [purgeOb]
  split_ifs <;> simp_all

/-- The row a one-row statement writes, from that row's value only: a runner transaction, a requeue or a discard. -/
def Sys.rowId : Sys → Option ℕ
  | .run m _ | .requeue m | .discard m _ _ => some m
  | .write _ | .extend _ _ | .purge _ => none

lemma sstep_rowId (nx : Status → Act → Option Status) {x : Sys} {m : ℕ} (h : x.rowId = some m) :
    ∃ F : Option Row → Option Row, ∀ db, sstep S nx db x = { db with ob := Function.update db.ob m (F (db.ob m)) } := by
  cases x with
  | run m' a => simp only [Sys.rowId, Option.some.injEq] at h; subst h; exact ⟨upd nx a, fun db => sstep_run nx db _ a⟩
  | requeue m' => simp only [Sys.rowId, Option.some.injEq] at h; subst h; exact ⟨updS requeueSt, fun db => setSt_eq _ db _⟩
  | discard m' g e =>
    simp only [Sys.rowId, Option.some.injEq] at h; subst h; exact ⟨updD (discardable g e), fun db => dropIf_eq _ db _⟩
  | write c => simp [Sys.rowId] at h
  | extend m' r => simp [Sys.rowId] at h
  | purge D => simp [Sys.rowId] at h

/-- Rule: "one-row statements on different rows commute": runner transactions, requeues and discards, for
every transition `nx`. Go test: none beyond `run_comm`'s; each statement names its one row by its unique key (the
runner's by `id` and `handler`, the requeue's and the discard's by `message_id`) and reads no other. -/
theorem row_comm (nx : Status → Act → Option Status) (db : DB) {x y : Sys} {m m' : ℕ} (hx : x.rowId = some m)
    (hy : y.rowId = some m') (h : m ≠ m') :
    sstep S nx (sstep S nx db x) y = sstep S nx (sstep S nx db y) x := by
  obtain ⟨F, hF⟩ := sstep_rowId (S := S) nx hx; obtain ⟨G, hG⟩ := sstep_rowId (S := S) nx hy
  simp only [hF, hG, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]

/-- Rule: "a purge batch commutes with a one-row statement on a row outside the batch". -/
theorem purge_row_comm (nx : Status → Act → Option Status) (db : DB) (D : Finset ℕ) {x : Sys} {m : ℕ}
    (hx : x.rowId = some m) (hm : m ∉ D) :
    sstep S nx (sstep S nx db x) (.purge D) = sstep S nx (sstep S nx db (.purge D)) x := by
  obtain ⟨F, hF⟩ := sstep_rowId (S := S) nx hx
  rw [hF, hF, sstep_purge, sstep_purge]; congr 1; funext k; by_cases hk : k = m
  · subst hk; simp [purgeOb, hm]
  · simp [purgeOb, Function.update_of_ne hk]

/-- Steps that touch no common row, whatever the state: one-row statements (runner transactions, requeues, discards)
on two rows, a one-row statement and a purge batch without its row, two purges, a write and a purge, an extend and
anything. A write and a runner statement are independent when the statement's row is not the write's new row
(`run_write_comm`, a condition on the state). -/
inductive Indep : Sys → Sys → Prop
  | rows {x y : Sys} {m m' : ℕ} : x.rowId = some m → y.rowId = some m' → m ≠ m' → Indep x y
  | rowPurge {x : Sys} {m : ℕ} (D : Finset ℕ) : x.rowId = some m → m ∉ D → Indep x (.purge D)
  | purgeRow {x : Sys} {m : ℕ} (D : Finset ℕ) : x.rowId = some m → m ∉ D → Indep (.purge D) x
  | purges (D D' : Finset ℕ) : Indep (.purge D) (.purge D')
  | writePurge (c : Com) (D : Finset ℕ) : Indep (.write c) (.purge D)
  | purgeWrite (c : Com) (D : Finset ℕ) : Indep (.purge D) (.write c)
  | extendL (m r : ℕ) (x : Sys) : Indep (.extend m r) x
  | extendR (m r : ℕ) (x : Sys) : Indep x (.extend m r)

theorem indep_comm (nx : Status → Act → Option Status) {x y : Sys} (h : Indep x y) (db : DB) :
    sstep S nx (sstep S nx db x) y = sstep S nx (sstep S nx db y) x := by
  cases h with
  | rows hx hy h => exact row_comm nx db hx hy h
  | rowPurge D hx h => exact purge_row_comm nx db D hx h
  | purgeRow D hx h => exact (purge_row_comm nx db D hx h).symm
  | purges D D' => exact purge_purge_comm nx db D D'
  | writePurge c D => exact purge_write_comm nx db c D
  | purgeWrite c D => exact (purge_write_comm nx db c D).symm
  | extendL m r x => simp [extend_id]
  | extendR m r x => simp [extend_id]

/-- Two orders of the same steps that differ by swaps of independent neighbours: they keep the order of the steps on
each row (the row lock's order at READ COMMITTED) and of the writes. -/
inductive Reorder : List Sys → List Sys → Prop
  | refl (L : List Sys) : Reorder L L
  | swap (p q : List Sys) {x y : Sys} : Indep x y → Reorder (p ++ x :: y :: q) (p ++ y :: x :: q)
  | trans {L₁ L₂ L₃ : List Sys} : Reorder L₁ L₂ → Reorder L₂ L₃ → Reorder L₁ L₃

/-- Rule: "per-row order gives one serial order": two orders of the same steps that keep the per-row order
(`Reorder`) leave the same database, from any database, for every transition. So the runner's statements, each on its
own row under that row's lock at READ COMMITTED, need no serial order over the whole outbox: the order of the locks on
each row fixes the result, and every law above, stated over one serial order, holds for it. -/
theorem reorder_same (nx : Status → Act → Option Status) {L L' : List Sys} (h : Reorder L L') (db : DB) :
    L.foldl (sstep S nx) db = L'.foldl (sstep S nx) db := by
  induction h with
  | refl => rfl
  | swap p q hi => simp only [List.foldl_append, List.foldl_cons, indep_comm nx hi]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A batch claim, one statement (`UPDATE ... FROM (SELECT ... LIMIT n FOR UPDATE SKIP LOCKED)`): every row of `ms`
gets its claim computed from its own current value, at once; the others are unchanged. PostgreSQL updates a row of an
`UPDATE ... FROM` once, so only membership in `ms` counts. Each row of the batch gets its own claim id, `rid k`
(a `claimed_by` per row: one claim per goroutine); a batch under one shared id is `rid = fun _ => r`. -/
noncomputable def claimBatch (nx : Status → Act → Option Status) (db : DB) (ms : List ℕ) (rid : ℕ → ℕ) (now : ℕ) :
    DB :=
  { db with ob := fun k => if k ∈ ms then upd nx (.claim (rid k) now) (db.ob k) else db.ob k }

/-- Rule: "a batch claim is the fold of single claims": on distinct rows (a key appears once in the
subquery) the batch, each row under its own claim id `rid k`, leaves the database that claiming its rows one by one
with those ids leaves, for every transition, so every law over runs of single claims (`claim_exclusive`,
`retry_bounded`, ...) holds for runs with batches. -/
theorem batch_is_fold (nx : Status → Act → Option Status) (rid : ℕ → ℕ) (now : ℕ) :
    ∀ (ms : List ℕ) (db : DB), ms.Nodup →
      claimBatch nx db ms rid now = ms.foldl (fun db m => sstep S nx db (.run m (.claim (rid m) now))) db := by
  intro ms; induction ms with
  | nil => intro db _; simp [claimBatch]
  | cons m t ih =>
    intro db hd; rw [List.nodup_cons] at hd
    rw [List.foldl_cons, ← ih _ hd.2]; simp only [claimBatch, sstep_run]; congr 1; funext k
    by_cases hk : k = m
    · subst hk; simp [hd.1]
    · simp [hk, Function.update_of_ne hk]

/-- Rule: "the rows of a batch may be locked in any order": two orders of the same distinct rows claim alike. -/
theorem batch_order_free (nx : Status → Act → Option Status) (rid : ℕ → ℕ) (now : ℕ) {ms ms' : List ℕ}
    (hp : ms.Perm ms') (hd : ms.Nodup) (db : DB) :
    ms.foldl (fun db m => sstep S nx db (.run m (.claim (rid m) now))) db =
      ms'.foldl (fun db m => sstep S nx db (.run m (.claim (rid m) now))) db := by
  rw [← batch_is_fold nx rid now ms db hd, ← batch_is_fold nx rid now ms' db (hp.nodup_iff.mp hd)]
  simp only [claimBatch, hp.mem_iff]

/-- A batch from a reachable system is reachable. -/
theorem batch_reach (nx : Status → Act → Option Status) {db : DB} (h : SReach S nx db) {ms : List ℕ} (hd : ms.Nodup)
    (rid : ℕ → ℕ) (now : ℕ) : SReach S nx (claimBatch nx db ms rid now) := by
  rw [batch_is_fold (S := S) nx rid now ms db hd]
  clear hd; induction ms generalizing db with
  | nil => exact h
  | cons m t ih => exact ih (.step _ h)

/-! ## G7: requeue and discard -/

/-- Rule: "a retry changes a dead row only, and every dead row": a requeue writes no record and no message, changes
no other row, leaves row `m` as it is unless it was dead, and makes a dead row pending with no claim made, due at once,
with its message. Row `m` is one (message, handler) row named by its unique key `message_id`; the other handlers' rows
of the same event are other rows, so they are unchanged. Go test: `Requeue` is one statement `... WHERE message_id =
$1 AND status = 'dead' AND <the judged values>` (and not `match_failed`) at READ COMMITTED
(`current_setting('transaction_isolation')` is `read committed`); a dead row goes pending with `attempts = 0` and is
then delivered; a retry of a pending, claimed, delivered or `match_failed` row matches no row and is 409 `not_dead`,
the row unchanged (`claimed_by`, `attempts`, `claimed_until` kept); a retry inserts no `z0_outbox` row, so no handler
gets an event from it; two handlers on one event, both rows dead: a retry of one leaves the other dead, and a policy
row that denies one handler refuses its row however the other handler's row is reached. -/
theorem requeue_only_dead (nx : Status → Act → Option Status) (db : DB) (m : ℕ) :
    (sstep S nx db (.requeue m)).s = db.s ∧ (sstep S nx db (.requeue m)).next = db.next ∧
    (∀ k ≠ m, (sstep S nx db (.requeue m)).ob k = db.ob k) ∧
    ((sstep S nx db (.requeue m)).ob m = db.ob m ∨
      ∃ msg, db.ob m = some ⟨msg, .dead⟩ ∧ (sstep S nx db (.requeue m)).ob m = some ⟨msg, .pending 0 0⟩) ∧
    ∀ msg, db.ob m = some ⟨msg, .dead⟩ → (sstep S nx db (.requeue m)).ob m = some ⟨msg, .pending 0 0⟩ := by
  simp only [sstep, setSt_eq]
  refine ⟨trivial, trivial, fun k hk => Function.update_of_ne hk _ _, ?_, fun msg hm => by simp [hm, updS, requeueSt]⟩
  simp only [Function.update_self]
  rcases db.ob m with _ | ⟨msg, st⟩
  · exact Or.inl rfl
  · cases st <;> simp [updS, requeueSt]

/-- Rule: "a discard deletes a dead row or an orphan, and nothing else": it writes no record and no message,
changes no other row, and leaves row `m` as it is unless the row is dead or an orphan (`orphan`: no live instance runs
its handler, and it is not claimed or its claim's lease has run out), in which case the row is gone. A pending or
delivered row of a handler some live instance runs stays; so does a claimed row whose lease is live, and a claimed row
of a handler some live instance runs whatever its lease (its runner takes it back). Go test: `Discard` is one
statement `DELETE ... WHERE message_id = $1 AND <the judged values> AND (status = 'dead' OR (NOT EXISTS (SELECT 1 FROM
z0_outbox_instances WHERE handler = ANY(handlers) AND beat_at >= now() - <B>) AND (status <> 'claimed' OR claimed_until
< now())))` at READ COMMITTED; a dead row goes; a pending row of a handler no registry row runs goes; a claimed row of
such a handler whose `claimed_until` is in the past (M3: a day ago) goes, and `GET` is then 404; the same row with
`claimed_until` in the future is 409 `not_dead` and keeps `claimed_by`, `attempts` and `claimed_until`; a claimed row
of a handler a live registry row runs with `claimed_until` in the past is 409 and stays; a pending, claimed or delivered
row of a handler a live registry row runs is 409 `not_dead` and stays, whichever instance serves the discard; the
handler sets are the registry's, never from the request; `beat_at`, the bound and `claimed_until < now()` are read on
PostgreSQL's clock (`Instances.lean`'s Go-musts); two handlers on one event, both rows dead: a discard of one leaves the
other; a discard inserts no `z0_outbox` row. -/
theorem discard_only_dead_or_orphan (nx : Status → Act → Option Status) (db : DB) (m : ℕ) (g e : Bool) :
    (sstep S nx db (.discard m g e)).s = db.s ∧ (sstep S nx db (.discard m g e)).next = db.next ∧
    (∀ k ≠ m, (sstep S nx db (.discard m g e)).ob k = db.ob k) ∧
    ((sstep S nx db (.discard m g e)).ob m = db.ob m ∨
      (∃ row, db.ob m = some row ∧ (row.st = .dead ∨ orphan g e row.st = true)) ∧
        (sstep S nx db (.discard m g e)).ob m = none) ∧
    ∀ row, db.ob m = some row → (row.st = .dead ∨ orphan g e row.st = true) →
      (sstep S nx db (.discard m g e)).ob m = none := by
  simp only [sstep, dropIf_eq]
  refine ⟨trivial, trivial, fun k hk => Function.update_of_ne hk _ _, ?_, fun row hm hg => ?_⟩
  · simp only [Function.update_self]
    rcases db.ob m with _ | row
    · exact Or.inl rfl
    · simp only [updD]; split_ifs with hg
      · refine Or.inr ⟨⟨row, rfl, ?_⟩, rfl⟩; simp only [discardable, Bool.or_eq_true, decide_eq_true_eq] at hg; tauto
      · exact Or.inl rfl
  · have hd : discardable g e row.st = true := by
      simp only [discardable, Bool.or_eq_true, decide_eq_true_eq]; tauto
    simp [updD, hm, hd]

/-- Rule (the bridge to `Runner.lean`): "a retry never changes a claimed row, and a
discard changes one only when its lease has run out": on any database, a requeue, and a discard that finds the row's
lease live (`exp` false: `claimed_until >= now()`), whatever the registry says, leave every claimed row as it is. A discard that finds the lease over may delete a claimed orphan (M3: the expired claim of a removed handler,
which no runner takes back); `Runner.lean`'s `orphan_discard_keeps_live_lease` shows, on the timed row, that such a
discard never deletes a row while a handler is inside its lease, so `lease_exclusive_per_handler`, whose model has no
requeue and no discard, is untouched: no admin statement cuts a live lease. Controls: `requeue_claimed_breaks` (the
requeue without its status guard), `discard_claimed_breaks` (the orphan without its claimed guard), and the timed
`orphan_discard_live_lease_loses`. Go test: a retry of a claimed row is 409 and leaves `claimed_by`, `attempts` and
`claimed_until` as they were, whatever its lease; a discard of a claimed row whose `claimed_until` is in the future is
409 and leaves them as they were, whether or not a live instance runs the handler. -/
theorem admin_keeps_claimed (nx : Status → Act → Option Status) (db : DB) (m g) {k : ℕ} {msg : Msg} {rs : Finset ℕ}
    {a : ℕ} (hk : db.ob k = some ⟨msg, .claimed rs a⟩) :
    (sstep S nx db (.requeue m)).ob k = db.ob k ∧ (sstep S nx db (.discard m g false)).ob k = db.ob k := by
  simp only [sstep, setSt_eq, dropIf_eq]
  by_cases hkm : k = m
  · subst hkm; simp [hk, updS, updD, requeueSt, discardable, orphan, Status.held]
  · simp [Function.update_of_ne hkm]

/-- Rule: "a dead row changes only by a late `done`, a requeue or a discard": on a reachable system, every step
leaves a dead row dead with its message, except a `done` (any runner; the row becomes delivered), a requeue of it
(pending with no claim made) and a discard of it (gone). No claim, failure, extend, purge or write touches it. So the
policy question, which read the row dead before the statement, and the statement's status guard judge the same row
unless one of those three committed between them. Each step keeps the row's message, so the message the question
judged is the one the statement changes, and the row is dead at both. A requeue, N claims and N failures between them
can bring the row back to dead (ABA); the model's row is (message, status) and is then equal, but the columns it does
not hold (`attempts`, `last_error`, `due_at`) may differ. So the statement's WHERE carries the values the question
judged of every column the resource shows that can change (`status`, `attempts`, `last_error`, `due_at`): equal values are what the policy judged, so an ABA is harmless; a changed value matches no row, 409 `stale`. Go
test: a late `Done` racing a retry (`-count=20`): the row ends delivered, or pending then delivered, never with two
holders; a purge never deletes a dead row; a retry after the policy read, when a `Done` committed between, is 409 and
the row stays delivered; a retry or a discard after the policy read, when `last_error` (or `attempts`, `due_at`)
changed between, is 409 `stale` and the row is unchanged. -/
theorem dead_row_frozen {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {msg : Msg}
    (hm : db.ob m = some ⟨msg, .dead⟩) (x : Sys) :
    (sstep S (next N) db x).ob m = some ⟨msg, .dead⟩ ∨
      ((∃ r, x = .run m (.done r)) ∧ (sstep S (next N) db x).ob m = some ⟨msg, .delivered⟩) ∨
      (x = .requeue m ∧ (sstep S (next N) db x).ob m = some ⟨msg, .pending 0 0⟩) ∨
      ((∃ g e, x = .discard m g e) ∧ (sstep S (next N) db x).ob m = none) := by
  have hlt := lt_next (sreach_inv hN h).2 hm
  cases x with
  | write c =>
    left; simp only [sstep]; unfold estep; split
    · split_ifs
      · simp [Function.update_of_ne (show m ≠ db.next by omega), hm]
      · exact hm
    · exact hm
  | run m' a =>
    by_cases hmm : m' = m
    · subst hmm; cases a with
      | claim r now => left; simp [sstep, hm, next]
      | fail r now => left; simp [sstep, hm, next]
      | done r => right; left; exact ⟨⟨r, rfl⟩, by simp [sstep, hm, next]⟩
    · left; rw [sstep_run]; simp [Function.update_of_ne (Ne.symm hmm), hm]
  | extend m' r => left; rw [extend_id]; exact hm
  | purge D => left; simp [sstep, purgeOb, hm]
  | requeue m' =>
    by_cases hmm : m' = m
    · subst hmm; right; right; left; exact ⟨rfl, by simp [sstep, setSt, hm, requeueSt]⟩
    · left; simp [sstep, setSt_eq, Function.update_of_ne (Ne.symm hmm), hm]
  | discard m' g e =>
    by_cases hmm : m' = m
    · subst hmm; right; right; right; exact ⟨⟨g, e, rfl⟩, by simp [sstep, dropIf, hm, discardable]⟩
    · left; simp [sstep, dropIf_eq, Function.update_of_ne (Ne.symm hmm), hm]

/-- Rule (with `purged_stays_gone`): "a discarded message never comes back": on a reachable system, a discard of a
dead row or of an orphan leaves no row, and no later run of any steps brings one back (no write reuses the key). Go
test: after a discard, `GET /outbox_messages/{message_id}` is 404, a retry of it is 404 or 409, and no runner delivers
it; `message_id` is `gen_random_uuid()`, never reused. -/
theorem discarded_stays_gone {N : ℕ} (hN : 0 < N) {db : DB} (h : SReach S (next N) db) {m : ℕ} {row : Row}
    (hm : db.ob m = some row) {g e : Bool} (hg : row.st = .dead ∨ orphan g e row.st = true) (L : List Sys) :
    (sstep S (next N) db (.discard m g e)).ob m = none ∧
      (L.foldl (sstep S (next N)) (sstep S (next N) db (.discard m g e))).ob m = none := by
  have hd := discard_only_dead_or_orphan (S := S) (next N) db m g e
  have h0 := hd.2.2.2.2 row hm hg
  exact ⟨h0, purged_stays_gone N (by rw [hd.2.1]; exact lt_next (sreach_inv hN h).2 hm) h0 L⟩

/-! ## Controls -/

/-- A claim without the lock: its guard reads a stale status `snap` (read before another runner's claim committed),
then it adds itself to the holders. -/
def claimStale (snap : Status) (r now : ℕ) (x : Status) : Status :=
  match snap, x with
  | .pending _ d, .claimed rs k => if d ≤ now then .claimed (insert r rs) k else x
  | _, _ => x

/-- An outbox with one row, message `7`. -/
def ob1 : ℕ → Option Row := fun k => if k = 7 then some ⟨⟨7, 0, 1, .create, 1, 0⟩, .pending 0 0⟩ else none

/-- Control: "a claim without the lock leaves two holders; the dedup row is needed even when the lock works". Runner `1`
claims message `7`; the locked claim of runner `2` (after the lease ended; time is not modelled) takes the row from
runner `1`, so the row names one holder; the stale claim adds runner `2` to the holders, two holders (the lock half,
third conjunct). After a takeover the old runner may still run its handler, so the correct system also delivers
twice: the counter without dedup is 2, with the dedup row 1, whether the claim holds the lock or not. -/
theorem claim_without_lock_twice :
    next 2 (.pending 0 0) (.claim 1 0) = some (.claimed {1} 1) ∧
    next 2 (.claimed {1} 1) (.claim 2 0) = some (.claimed {2} 2) ∧
    claimStale (.pending 0 0) 2 0 (.claimed {1} 1) = .claimed {1, 2} 1 ∧
    ([7, 7].map evOf).foldl (fun s e => hOf ob1 (fun _ s => s + 1) e s) (0 : ℕ) = 2 ∧
    (([7, 7].map evOf).foldl (Spec.Module.wrap (hOf ob1 (fun _ s => s + 1))) ((0 : ℕ), ∅)).1 = 1 := by
  refine ⟨rfl, rfl, ?_, by decide, by decide⟩
  simp only [claimStale, zero_le, ite_true]; exact congrArg (Status.claimed · 1) (Finset.pair_comm 2 1)

/-- An open policy and a create of record `1`, committed at time `0`. -/
def cOpen : Com := ⟨0, { pol := some fun _ _ _ _ => .scope fun _ _ => True }, 0, .create 1 [], 1, 0⟩

/-- The system after the write of `cOpen`: record `1`, and message `0` pending. -/
noncomputable def db1 : DB :=
  ⟨Function.update empty 1 (some ⟨true, []⟩),
    Function.update (fun _ => none) 0 (some ⟨msgOf DB.empty cOpen, .pending 0 0⟩), 1⟩

lemma pstep_cOpen : pstep Guards.all cOpen.pol cOpen.a empty cOpen.w = .ok (Function.update empty 1 (some ⟨true, []⟩)) := by
  simp [pstep, core, W.hooked, noHook, W.withRefs, cOpen, scopeOf, Guards.all, W.op, W.targeted, W.new, W.cmd, W.refs, W.restoresLive, step, empty, CheckA, lift]

lemma reach_db1 (nx : Status → Act → Option Status) : SReach ∅ nx db1 := by
  have hp : pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = _ := pstep_cOpen
  have h : sstep ∅ nx DB.empty (.write cOpen) = db1 := by simp only [sstep, estep, hp]; simp [db1, cOpen, DB.empty, sel, W.restoresLive]
  exact h ▸ .step _ .empty

/-- A runner that may claim a dead message (its guard does not exclude dead rows). -/
def nextNoDead (N : ℕ) : Status → Act → Option Status
  | .dead, .claim r _ => some (.claimed {r} (N + 1))
  | x, a => next N x a

/-- Control: "a dead message that is claimed again". In the reachable system `db1`, with `N = 1`: claim, fail
(dead), claim: the guard refuses the last claim (one claim in all); without it the dead message is claimed a second
time, more than `N`. -/
theorem dead_claimed_again :
    SReach ∅ (next 1) db1 ∧ SReach ∅ (nextNoDead 1) db1 ∧
    claims ∅ (next 1) 0 db1 [.run 0 (.claim 0 0), .run 0 (.fail 0 0), .run 0 (.claim 0 5)] = 1 ∧
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0), .run 0 (.claim 0 5)].foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st =
      some .dead ∧
    claims ∅ (nextNoDead 1) 0 db1 [.run 0 (.claim 0 0), .run 0 (.fail 0 0), .run 0 (.claim 0 5)] = 2 := by
  refine ⟨reach_db1 _, reach_db1 _, ?_, ?_, ?_⟩ <;> decide

/-- A runner whose claim reads a stale row: it also claims a row already claimed, adding itself to the holders. -/
def nextStale (N : ℕ) : Status → Act → Option Status
  | .claimed rs k, .claim r _ => some (.claimed (insert r rs) k)
  | x, a => next N x a

/-- Control: "a claim that does not read the current row lets two runners hold one message", in a reachable system.
From `db1`, runner `0` claims message `0`, then runner `1` claims it too: with the stale claim both hold it, so the
conclusion of `claim_exclusive` fails; with `next` the second claim (the lease of runner `0` ended) takes the row and
runner `1` alone holds it. -/
theorem claim_stale_two_holders :
    SReach ∅ (nextStale 2) ([.run 0 (.claim 0 0), .run 0 (.claim 1 0)].foldl (sstep ∅ (nextStale 2)) db1) ∧
    (([.run 0 (.claim 0 0), .run 0 (.claim 1 0)].foldl (sstep ∅ (nextStale 2)) db1).ob 0).map Row.st =
      some (.claimed {1, 0} 1) ∧
    (([.run 0 (.claim 0 0), .run 0 (.claim 1 0)].foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st =
      some (.claimed {1} 2) :=
  ⟨.step (.run 0 (.claim 1 0)) (.step (.run 0 (.claim 0 0)) (reach_db1 (nextStale 2))), by decide, by decide⟩

/-- The lost lease, with `N = 2`: runner `0` claims message `0`, its lease ends and
runner `1` claims it, runner `0`'s handler succeeds (`done 0`), runner `0` claims it again after runner `1`'s lease
ended (the claim after the last attempt: dead), runner `1`'s handler succeeds (`done 1`). -/
def lostLease : List Sys :=
  [.run 0 (.claim 0 0), .run 0 (.claim 1 0), .run 0 (.done 0), .run 0 (.claim 0 0), .run 0 (.done 1)]

/-- Non-vacuity of `late_success_delivers`: a reachable system whose row `0` is held by runner `1` alone, so runner
`0` lost its lease; its `done` delivers the row. -/
theorem lost_lease_reachable :
    SReach ∅ (next 2) (lostLease.take 2 |>.foldl (sstep ∅ (next 2)) db1) ∧
    (((lostLease.take 2).foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st = some (.claimed {1} 2) ∧
    (((lostLease.take 3).foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st = some .delivered :=
  ⟨sreach_foldl _ (reach_db1 _), by decide, by decide⟩

/-- `done` from the holder only, as z0 did before (`WHERE ... AND claimed_by = $runner`). -/
def nextHolderDone (N : ℕ) : Status → Act → Option Status
  | .claimed rs _, .done r => if r ∈ rs then some .delivered else none
  | _, .done _ => none
  | x, a => next N x a

/-- Control: "a `done` from the holder only loses a success". In the reachable lost-lease run, both handlers succeed:
with `nextHolderDone` both `done`s are refused, the row ends dead (the conclusions of `late_success_delivers` and
`success_never_dead` fail); with `next` the first `done` delivers it and it stays delivered. -/
theorem done_holder_only_loses :
    SReach ∅ (nextHolderDone 2) db1 ∧
    (((lostLease.take 3).foldl (sstep ∅ (nextHolderDone 2)) db1).ob 0).map Row.st = some (.claimed {1} 2) ∧
    ((lostLease.foldl (sstep ∅ (nextHolderDone 2)) db1).ob 0).map Row.st = some .dead ∧
    ((lostLease.foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st = some .delivered :=
  ⟨reach_db1 _, by decide, by decide, by decide⟩

/-- Non-vacuity of `claim_exclusive`: the state after one claim of message `0` in `db1` is reachable and its row is
claimed by exactly one runner. -/
example : SReach ∅ (next 2) (sstep ∅ (next 2) db1 (.run 0 (.claim 0 0))) ∧
    ((sstep ∅ (next 2) db1 (.run 0 (.claim 0 0))).ob 0).map Row.st = some (.claimed {0} 1) :=
  ⟨.step _ (reach_db1 _), by decide⟩

/-- Non-vacuity of `retry_bounded`: from `db1` with `N = 2` message `0` is claimed twice (by
two runners in turn) and delivered; the bound `N` is reached. -/
example : claims ∅ (next 2) 0 db1 [.run 0 (.claim 0 0), .run 0 (.fail 0 0), .run 0 (.claim 1 1), .run 0 (.done 1)] = 2 ∧
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0), .run 0 (.claim 1 1), .run 0 (.done 1)].foldl (sstep ∅ (next 2))
      db1).ob 0).map Row.st = some .delivered := by
  constructor <;> decide

/-- The message written after the commit, in a separate transaction (dual write); `published = false` is a crash
between the two. -/
noncomputable def dualStep (published : Bool) (db : DB) (c : Com) : DB :=
  match pstep Guards.all c.pol c.a db.s c.w with
  | .ok s' => ⟨s', if published then Function.update db.ob db.next (some ⟨msgOf db c, .pending 0 c.now⟩) else db.ob,
      db.next + 1⟩
  | _ => db

/-- Control: "a message written in a separate transaction from its command is lost on a crash" (the engine form of
`Spec.Module.dual_write_loses`). The record is committed and the outbox is empty; `estep` has both. -/
theorem dual_write_loses_msg :
    (dualStep false DB.empty cOpen).s 1 = some ⟨true, []⟩ ∧ (dualStep false DB.empty cOpen).ob 0 = none ∧
    (estep ∅ DB.empty cOpen).s 1 = some ⟨true, []⟩ ∧
    (estep ∅ DB.empty cOpen).ob 0 = some ⟨msgOf DB.empty cOpen, .pending 0 0⟩ := by
  have hp : pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = _ := pstep_cOpen
  simp only [dualStep, estep, hp]; simp [cOpen, DB.empty, sel, W.restoresLive]

/-- Control: "a write of a resource outside `S` that leaves a message fails `outbox_atomic_sel`". With `S = {5}` the
write `cOpen` (resource `0`, committed) is outside `S`: `estepAll` leaves a message at id `0`, so the iff of
`outbox_atomic_sel` is false for it; `estep {5}` commits the record and leaves no message. -/
theorem message_outside_set_fails :
    ¬ ((((estepAll DB.empty cOpen).ob DB.empty.next).isSome ↔
      (∃ s', pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = .ok s') ∧ sel {5} cOpen.res ∧
        cOpen.w.restoresLive (DB.empty.s cOpen.w.id) = false)) ∧
    (estep {5} DB.empty cOpen).s 1 = some ⟨true, []⟩ ∧ (estep {5} DB.empty cOpen).ob 0 = none := by
  have hp : pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = _ := pstep_cOpen
  simp only [estepAll, estep, hp]; simp [cOpen, DB.empty, sel, W.restoresLive]

/-- Non-vacuity of the `r ∈ S` side: with `S = {0}` the reachable write of `cOpen` (resource `0`) leaves its message. -/
example : SReach {0} (next 2) (sstep {0} (next 2) DB.empty (.write cOpen)) ∧
    ((estep {0} DB.empty cOpen).ob 0).isSome := by
  have hp : pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = _ := pstep_cOpen
  refine ⟨.step _ .empty, ?_⟩
  simp only [estep, hp]; simp [cOpen, DB.empty, sel, W.restoresLive]

/-- Non-vacuity outside `S`: with `S = {5}` the same write is reachable, commits record `1` and leaves no row. -/
example : SReach {5} (next 2) (sstep {5} (next 2) DB.empty (.write cOpen)) ∧
    (sstep {5} (next 2) DB.empty (.write cOpen)).ob 0 = none ∧
    (sstep {5} (next 2) DB.empty (.write cOpen)).s 1 = some ⟨true, []⟩ := by
  have hp : pstep Guards.all cOpen.pol cOpen.a DB.empty.s cOpen.w = _ := pstep_cOpen
  refine ⟨.step _ .empty, ?_, ?_⟩ <;> simp only [sstep, estep, hp] <;> simp [cOpen, DB.empty, sel]

/-! ### Controls of the READ COMMITTED statements -/

/-- Control: "two steps on the same row do not commute", so `Indep` must keep them apart and the row lock's
order is load-bearing. From the reachable `db1`: a claim then the holder's failure leaves the row pending; the failure
first matches nothing and the claim leaves it claimed. -/
theorem same_row_order_matters :
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0)].foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st = some (.pending 1 1) ∧
    (([.run 0 (.fail 0 0), .run 0 (.claim 0 0)].foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st =
      some (.claimed {0} 1) := by
  constructor <;> decide

/-- Control: "a batch that names a row twice is not the fold": the fold claims row `0` twice (two attempts
spent), the one statement once. `batch_is_fold` needs distinct rows; the subquery selects each key once. -/
theorem batch_dup_not_fold :
    ((claimBatch (next 3) db1 [0, 0] (fun _ => 0) 0).ob 0).map Row.st = some (.claimed {0} 1) ∧
    (([0, 0].foldl (fun db m => sstep ∅ (next 3) db (.run m (.claim 0 0))) db1).ob 0).map Row.st =
      some (.claimed {0} 2) := by
  constructor <;> decide

/-- Non-vacuity of `batch_is_fold`'s per-row ids: from the reachable `db1`, a batch of row `0` under the id
`rid 0 = 5` leaves it claimed by `5`, the id the row's own goroutine ends it with. -/
example : ((claimBatch (next 3) db1 [0] (fun k => k + 5) 0).ob 0).map Row.st = some (.claimed {5} 1) := by decide

/-- A purge without the status filter (`DELETE ... WHERE created_at < $1`). -/
def purgeAny (D : Finset ℕ) (ob : ℕ → Option Row) : ℕ → Option Row := fun k => if k ∈ D then none else ob k

/-- Control: "a purge without `status = 'delivered'` loses a message": in the reachable `db1` message `0` is
pending; `purgeAny` deletes it before any delivery (and `purged_stays_gone`: it never comes back), `purgeOb` keeps it. -/
theorem purge_any_loses :
    purgeAny {0} db1.ob 0 = none ∧ (purgeOb {0} db1.ob 0).map Row.st = some (.pending 0 0) := by
  constructor <;> decide

/-- Control: "workers of one Runner that share its runner id let a stale failure undo a later claim". With
`N = 3` from the reachable `db1`: worker A of runner `0` claims message `0`; its lease ends and worker B of the same
runner `0` claims it (attempt 2); A's late failure matches `claimed_by = 0` and sets the row pending while B still runs
the handler, so a third claimer may take it. With an id per claim (B is `5`) A's failure matches nothing and B keeps
the row. The model's runner `r` is one claim: the Go gives each claim its own id (`claimed_by`, never reused, never a
slot or runner number) and matches an end and an extend on it. -/
theorem shared_runner_stale_fail :
    (([.run 0 (.claim 0 0), .run 0 (.claim 0 0), .run 0 (.fail 0 0)].foldl (sstep ∅ (next 3)) db1).ob 0).map Row.st =
      some (.pending 2 1) ∧
    (([.run 0 (.claim 0 0), .run 0 (.claim 5 0), .run 0 (.fail 0 0)].foldl (sstep ∅ (next 3)) db1).ob 0).map Row.st =
      some (.claimed {5} 2) := by
  constructor <;> decide

/-- An extend that writes `status = 'claimed'` and matches `claimed_by` only: a delivered row keeps its last
`claimed_by` in the table, so the holder's extend racing its own `Done` turns it back into a claimed row. -/
def extendRevive (r : ℕ) : Status → Option Status
  | .delivered => some (.claimed {r} 1)
  | x => extendSt r x

/-- Control: "an extend that sets the status revives a delivered message": `extendSt` matches no delivered row;
`extendRevive` turns it claimed, and a later claim (its lease ended) takes it, so the message is delivered again and
`delivered_is_final` fails (a delivered row is reachable: `lost_lease_reachable`). -/
theorem extend_status_guard_needed :
    extendSt 0 .delivered = none ∧ extendRevive 0 .delivered = some (.claimed {0} 1) ∧
    next 2 (.claimed {0} 1) (.claim 1 0) = some (.claimed {1} 2) := by
  refine ⟨rfl, rfl, rfl⟩

/-- Non-vacuity of `extend_id`'s holder guard: on a reachable claimed row, the holder's extend matches and a stranger's
does not; both leave the database as it is. -/
example : extendSt 0 (.claimed {0} 1) = some (.claimed {0} 1) ∧ extendSt 1 (.claimed {0} 1) = none := by decide

/-- Non-vacuity of `purge_only_delivered`'s deleting side: from the reachable `db1`, after a claim and a `done`, a purge
of `{0}` deletes message `0`, a purge of `{1}` keeps it. -/
example : ((sstep ∅ (next 2) ([.run 0 (.claim 0 0), .run 0 (.done 0)].foldl (sstep ∅ (next 2)) db1) (.purge {0})).ob 0)
      = none ∧
    ((sstep ∅ (next 2) ([.run 0 (.claim 0 0), .run 0 (.done 0)].foldl (sstep ∅ (next 2)) db1) (.purge {1})).ob 0).map
      Row.st = some .delivered := by
  constructor <;> decide

/-! ### G7: witnesses and controls -/

/-- Non-vacuity of `requeue_only_dead`, `dead_row_frozen` and the per-requeue `retry_bounded` (the Go test "dead, then
pending with 0 attempts, then delivered"): from the reachable `db1` with `N = 1`, message `0` is claimed and fails
(dead, one claim); a requeue makes it pending with no claim made; it is claimed again and delivered. Two claims in all,
more than `N` and equal to `N` times one more than the one requeue that found the row dead, so the bound of (1) is
reached. -/
theorem requeue_dead_delivers :
    SReach ∅ (next 1) ([.run 0 (.claim 0 0), .run 0 (.fail 0 0)].foldl (sstep ∅ (next 1)) db1) ∧
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0)].foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st = some .dead ∧
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0), .requeue 0].foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st =
      some (.pending 0 0) ∧
    (([.run 0 (.claim 0 0), .run 0 (.fail 0 0), .requeue 0, .run 0 (.claim 1 0), .run 0 (.done 1)].foldl
      (sstep ∅ (next 1)) db1).ob 0).map Row.st = some .delivered ∧
    claims ∅ (next 1) 0 db1
      [.run 0 (.claim 0 0), .run 0 (.fail 0 0), .requeue 0, .run 0 (.claim 1 0), .run 0 (.done 1)] = 2 ∧
    rqs ∅ (next 1) 0 db1
      [.run 0 (.claim 0 0), .run 0 (.fail 0 0), .requeue 0, .run 0 (.claim 1 0), .run 0 (.done 1)] = 1 :=
  ⟨sreach_foldl _ (reach_db1 _), by decide, by decide, by decide, by decide, by decide⟩

/-- Runner `0` claims, its lease ends and runner `1` claims (with `N = 1`: dead), an admin requeues, runner `2` claims,
then runner `0`'s handler, still running from before the requeue, succeeds. -/
def lateRq : List Sys :=
  [.run 0 (.claim 0 0), .run 0 (.claim 1 0), .requeue 0, .run 0 (.claim 2 0), .run 0 (.done 0)]

/-- Rule: "a late success delivers after a requeue". `late_success_delivers` holds of any row of any database,
so of a requeued one; this is its witness on a reachable run: the row was dead, then requeued and held by runner `2`,
and the `done` of runner `0`, which held it before the requeue, delivers it. Go test: `Done` matches `status <>
'delivered'` and not the holder, so a success that outlived a retry still ends the row delivered. -/
theorem late_success_after_requeue :
    SReach ∅ (next 1) ((lateRq.take 4).foldl (sstep ∅ (next 1)) db1) ∧
    (((lateRq.take 2).foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st = some .dead ∧
    (((lateRq.take 4).foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st = some (.claimed {2} 1) ∧
    ((lateRq.foldl (sstep ∅ (next 1)) db1).ob 0).map Row.st = some .delivered :=
  ⟨sreach_foldl _ (reach_db1 _), by decide, by decide, by decide⟩

/-- Every lease is live: no claim takes a claimed row (z0's claim of a claimed row needs `claimed_until <= now`). -/
def nextLive (N : ℕ) : Status → Act → Option Status
  | .claimed _ _, .claim _ _ => none
  | x, a => next N x a

/-- A requeue without its status guard (`UPDATE ... SET status = 'pending', attempts = 0 WHERE message_id = $1`). -/
def requeueAny : Status → Option Status := fun _ => some (.pending 0 0)

/-- The reachable `db1` after runner `0` claimed message `0`, every lease live. -/
noncomputable def dHeld : DB := sstep ∅ (nextLive 2) db1 (.run 0 (.claim 0 0))

/-- Control: "a requeue without its status guard cuts a live lease". The law it breaks is `admin_keeps_claimed`
(and `requeue_only_dead`'s "row `m` is unchanged unless it was dead"): `requeueAny` changes a claimed row. The row still
names one holder, so `claim_exclusive` holds; the consequence is the one `Runner.lean`'s `lease_exclusive_per_handler`
forbids (two runners inside live leases), whose model has no requeue, hence the bridge `admin_keeps_claimed`. Every
lease is live (`nextLive`). Runner `0` holds message `0`. With z0's requeue the row is not dead, so the requeue matches
nothing; runner `1`'s claim is refused, and runner `0` alone holds the row. With `requeueAny`, the row goes pending
under runner `0`'s live lease. Runner `1` then claims it, a second successful claim with no end between, so two runners
run the handler at once. The attempts are reset, and runner `0`'s failure now matches nothing, so its outcome is
lost. -/
theorem requeue_claimed_breaks :
    SReach ∅ (nextLive 2) dHeld ∧ (dHeld.ob 0).map Row.st = some (.claimed {0} 1) ∧
    cl (nextLive 2) 0 db1 (.run 0 (.claim 0 0)) = 1 ∧
    cl (nextLive 2) 0 (sstep ∅ (nextLive 2) dHeld (.requeue 0)) (.run 0 (.claim 1 0)) = 0 ∧
    ((sstep ∅ (nextLive 2) (sstep ∅ (nextLive 2) dHeld (.requeue 0)) (.run 0 (.claim 1 0))).ob 0).map Row.st =
      some (.claimed {0} 1) ∧
    ((setSt requeueAny dHeld 0).ob 0).map Row.st = some (.pending 0 0) ∧
    cl (nextLive 2) 0 (setSt requeueAny dHeld 0) (.run 0 (.claim 1 0)) = 1 ∧
    ((sstep ∅ (nextLive 2) (setSt requeueAny dHeld 0) (.run 0 (.claim 1 0))).ob 0).map Row.st =
      some (.claimed {1} 1) ∧
    ((sstep ∅ (nextLive 2) (sstep ∅ (nextLive 2) (setSt requeueAny dHeld 0) (.run 0 (.claim 1 0)))
      (.run 0 (.fail 0 0))).ob 0).map Row.st = some (.claimed {1} 1) :=
  ⟨.step _ (reach_db1 _), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The reachable `db1` after runner `0` claimed message `0` and its handler succeeded. -/
noncomputable def dDone : DB := [.run 0 (.claim 0 0), .run 0 (.done 0)].foldl (sstep ∅ (next 2)) db1

/-- Control: "a retry racing a late `Done` without the status guard delivers twice" (the Go test "a late `Done`
racing a retry"). The `Done` commits first and the row is delivered. z0's requeue then matches nothing and the row
stays delivered. `requeueAny` makes it pending, and runner `1` claims the delivered message again, so the conclusion of
`delivered_is_final` fails. -/
theorem done_then_requeue_redelivers :
    SReach ∅ (next 2) dDone ∧ (dDone.ob 0).map Row.st = some .delivered ∧
    ((sstep ∅ (next 2) dDone (.requeue 0)).ob 0).map Row.st = some .delivered ∧
    ((setSt requeueAny dDone 0).ob 0).map Row.st = some (.pending 0 0) ∧
    ((sstep ∅ (next 2) (setSt requeueAny dDone 0) (.run 0 (.claim 1 0))).ob 0).map Row.st = some (.claimed {1} 1) :=
  ⟨sreach_foldl _ (reach_db1 _), by decide, by decide, by decide, by decide⟩

/-- Control: "a discard without its guard loses a live handler's message". In the reachable `db1`, message `0` is
pending and its handler is the instance's (`gone` false). A `DELETE ... WHERE message_id = $1` (`dropIf` that always holds)
deletes it, and the claim and `done` that follow find no row, so the message is never delivered (`purged_stays_gone`).
z0's discard matches nothing, and the same claim and `done` deliver it. -/
theorem discard_live_pending_loses :
    SReach ∅ (next 2) db1 ∧ (db1.ob 0).map Row.st = some (.pending 0 0) ∧
    (dropIf (fun _ => true) db1 0).ob 0 = none ∧
    ([.run 0 (.claim 0 0), .run 0 (.done 0)].foldl (sstep ∅ (next 2)) (dropIf (fun _ => true) db1 0)).ob 0 = none ∧
    (([.discard 0 false false, .run 0 (.claim 0 0), .run 0 (.done 0)].foldl (sstep ∅ (next 2)) db1).ob 0).map Row.st =
      some .delivered :=
  ⟨reach_db1 _, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity of `discard_only_dead_or_orphan` and `discarded_stays_gone`: in the reachable `db1` the pending message
`0` is an orphan when no live instance runs its handler, and that discard deletes it; a discard of the dead message `0`
(with `N = 1`, after a claim and a failure) deletes it too. -/
example : orphan true false (.pending 0 0) = true ∧ (sstep ∅ (next 2) db1 (.discard 0 true false)).ob 0 = none ∧
    ([.run 0 (.claim 0 0), .run 0 (.fail 0 0), .discard 0 false false].foldl (sstep ∅ (next 1)) db1).ob 0 = none := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- The orphan test without its claimed guard, the lease ignored. -/
def orphanAnyHeld (gone _ : Bool) (_ : Status) : Bool := gone

/-- A discard finding `gone` and the lease over when `exp`, whose orphan test is `o`. -/
def discardWith (o : Bool → Bool → Status → Bool) (gone exp : Bool) (db : DB) (m : ℕ) : DB :=
  dropIf (fun st => o gone exp st || decide (st = .dead)) db m

/-- The reachable `db1` after runner `0` claimed message `0` (`N = 2`). -/
noncomputable def dHeld2 : DB := sstep ∅ (next 2) db1 (.run 0 (.claim 0 0))

/-- Control: "an orphan without the claimed guard deletes a row a runner holds". Message `0`'s handler is
run by no live instance (`gone`; for instance a runner whose instance's heartbeat is late, `Instances.lean`), while
runner `0` holds the row inside its lease (`exp` false). z0's discard matches nothing (a claim whose lease is live is
never an orphan); runner `0`'s failure makes the row pending, runner `1` claims it and delivers it. `orphanAnyHeld`
deletes the claimed row, so `admin_keeps_claimed` fails for it, runner `0`'s failure finds no row, and the message is
never delivered: the at-least-once the claimed guard keeps for a live holder is lost. The timed form, with the lease
and the clock, is `Runner.orphan_discard_live_lease_loses`. -/
theorem discard_claimed_breaks :
    SReach ∅ (next 2) dHeld2 ∧ (dHeld2.ob 0).map Row.st = some (.claimed {0} 1) ∧
    ((sstep ∅ (next 2) dHeld2 (.discard 0 true false)).ob 0).map Row.st = some (.claimed {0} 1) ∧
    (([.discard 0 true false, .run 0 (.fail 0 0), .run 0 (.claim 1 1), .run 0 (.done 1)].foldl (sstep ∅ (next 2))
      dHeld2).ob 0).map Row.st = some .delivered ∧
    (discardWith orphanAnyHeld true false dHeld2 0).ob 0 = none ∧
    ([.run 0 (.fail 0 0), .run 0 (.claim 1 1), .run 0 (.done 1)].foldl (sstep ∅ (next 2))
      (discardWith orphanAnyHeld true false dHeld2 0)).ob 0 = none :=
  ⟨.step _ (reach_db1 _), by decide, by decide, by decide, by decide, by decide⟩

/-- Non-vacuity of the expired claim: in the reachable `dHeld2`, where runner `0` holds message `0`, a discard
that finds no live instance running its handler deletes the claimed orphan when it finds the lease over, keeps it when
it finds the lease live, and a discard that finds a live instance running the handler keeps it whatever the lease
(its runner takes it back). -/
example : (sstep ∅ (next 2) dHeld2 (.discard 0 true true)).ob 0 = none ∧
    ((sstep ∅ (next 2) dHeld2 (.discard 0 true false)).ob 0).map Row.st = some (.claimed {0} 1) ∧
    ((sstep ∅ (next 2) dHeld2 (.discard 0 false true)).ob 0).map Row.st = some (.claimed {0} 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Z0Laws.Outbox

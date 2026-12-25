import Z0laws.Runner

/-!
# OutboxRows: one outbox row per (message, handler), and the match taken at the write (stories 9.4, 9.5)

`Runner`'s header names the seam change: one outbox row per (message, handler). This module models it. A write
commits a record (or deletes it); in the same transaction it writes one row `(event, handler, tags)` for each handler
whose resources hold the write's resource and that selects it: a handler without a match selects every such write
(tags empty), a handler with one selects a write when its match returns tags. Each row then runs alone: its own
status, due time, lease and attempts.

Model. A handler: an id, its resources, an optional `match` on the write's request (`Req`, `z0.Request`'s part that
counts: the write's context `C` (actor, move, `At`), the records of the write's transaction snapshot, the old record,
none on a create, and the new, none on a delete). A write: the record id, its resource, its context, the new record.
The store: the records, the rows, the next event id. `tx` is one write transaction: committed, it writes the record
and the rows and takes the event id; aborted (a refusal, a serialization failure, a crash) it changes nothing. The
runners: a machine per row (`Mach`: a step and the calls a step makes), keyed by any `K` (`K = ℕ × ℕ`, (event,
handler), in the controls), and any interleaving of events `(row, action)` (`grun`), each naming one row; the calls go
to a log tagged with the row.

Laws.
* `rows_of_commit`: the specification of `tx` (its atomicity is the world's: one transaction): a committed write
  leaves exactly the rows `(event, h, tags h req)` of the handlers that select it, at most one per handler, with the
  record; an aborted write leaves the store as it was. Content: the membership and the per-event `Nodup`.
* `row_projection`: given that every statement names exactly one row (a world line, not a theorem: `gstep` is built
  so), a row's state and calls over any interleaving are those of a run of its own events alone.
  `wide_statement_touches_siblings` and `claim_without_handler_filter` show the line is load-bearing.
* `handler_rows_independent`: with `Runner`'s attempt machine per row (`handlers_all_or_retry` on `[h]`), `h`'s row is
  delivered iff one of its own first `N` answers succeeded, and the calls to `h` are exactly `made N 0` of its own
  answers (one per answer until the first success, at most `N`). The third part, every log entry names its own row,
  is `amach`'s definition (row k calls k); its control is `claim_without_handler_filter`.
* `tags_are_write_time`: after any writes before and after, every row of the write's event and handler `h` carries
  `h`'s match on that write's request, and there is one iff `h` selected the write.
* Per row, `Runner`'s laws (law 4 of L88), through `row_projection`: `rows_lease_exclusive`
  (`lease_exclusive_per_handler`, each row with the lease `L h`) and `rows_retry_at_never_buries` (`before_time`).
Non-vacuity: `rows_of_commit_example`, `independent_example`, `tags_example` (a delete, a handler without a match),
`rows_lease_example` (`Runner.outlived` on row 0 beside another row), `rows_retry_at_example`.
Controls: `match_at_delivery_sees_later_state` (match on the store at delivery: `draft→sent` then `sent→paid`, and
the first event carries `paid`'s tags, or none), `one_row_per_message_recalls` (`Runner.redelivered_to_all`: a
handler that waits calls the other at every tick; per row, once), `rows_after_commit_lose` (rows in their own
transaction: a crash between leaves the record written and no row), `wide_statement_touches_siblings` (a statement
keyed by the event only, `WHERE id = $1`: handler 1's failure calls handler 0 again, and handler 0's success delivers
handler 1's row), `claim_without_handler_filter` (a claim that takes any free row of the event: handler 1's row is
delivered by handler 0's call, and handler 1 is never called).

What these laws do NOT say. That a runner polls, so that a due row is claimed at all (liveness); a handler renamed or
removed leaves its rows unclaimed for ever (`hs` is fixed for the run); a handler added at run time sees only later
writes. That the effect of a handler is once: two runners may run one row (`Runner.outlived_lease_two_running`); once
is the handler's key. Clocks that drift beyond the lease (`Runner.clock_skew_two_holders`). A match that reads outside
the write's transaction (another connection, a cache filled by another transaction, the clock after commit): the
model's match is a function of the write's request and snapshot; `lateTags` is the shape of the bad one. The order of
one handler's rows across events. The calls under leases, crashes, `RetryAt` and a second runner of a row: the exact
count is stated for the attempt machine (`amach`, Bool answers); `lmach` and `rmach` (Runner's lease and `RetryAt`
machines) are state only, and the three model one Go row three ways with no bridge between them. Writes outside the
engine: a foreign-key cascade, a trigger or raw SQL changes a record with no row and no match. The purge, `Close`.

The world the Go must make true: the enqueue writes one row per selected handler inside the write's transaction (the
same SERIALIZABLE transaction as the record; a retry re-runs both); `Match` reads only the write's `z0.Request` and its
transaction, never a later read; a handler with a nil `Match` gets a row, with empty tags, for every write of its
resources; the tags round-trip exactly (order, duplicates, nil and empty alike); the event id is never reused by a
later write, retries included (a retry takes a fresh id, or the same id only for the same write); record ids are
unique across resources; only engine writes enqueue (a cascade or raw SQL leaves no row: say so in the docs); handler
ids are unique in a registry; every statement on a row (claim, `Done`, `Retry`, `Bury`, `RetryAt`) names (id, handler)
and keeps the holder guard (`WHERE claimed_by = $me`); a claim takes one row of one handler, no batch claims; each
handler's runners claim only its rows, with that handler's own lease; the purge deletes per (id, handler), only rows
that are themselves delivered or dead (a purge by event, or by the event's age, deletes a sibling's pending row).
-/

namespace Z0laws.OutboxRows

open Z0laws.Runner

/-! ## The write and its rows -/

/-- What a match sees (`z0.Request`): the write's context (actor, move, `At`), the records of the write's transaction
snapshot, the old record (none on a create), the new (none on a delete). -/
structure Req (C R : Type) where
  ctx : C
  snap : ℕ → Option R
  old : Option R
  new : Option R

/-- A handler: its id, the resources it listens to, and its match, if any. -/
structure Hd (C R T : Type) where
  id : ℕ
  res : List ℕ
  mt : Option (Req C R → List T)

/-- A write: the record id, its resource, its context, the new record (none: a delete). -/
structure Wr (C R : Type) where
  rid : ℕ
  res : ℕ
  ctx : C
  new : Option R

/-- An outbox row: the event, the handler, the tags. -/
structure ORow (T : Type) where
  ev : ℕ
  h : ℕ
  tags : List T
deriving DecidableEq

/-- The store: the records, the outbox rows, the next event id. -/
structure Db (R T : Type) where
  recs : ℕ → Option R
  rows : List (ORow T)
  next : ℕ

variable {C R T : Type}

/-- The request of write `w` on the store `db`, inside its transaction. -/
def req (db : Db R T) (w : Wr C R) : Req C R := ⟨w.ctx, db.recs, db.recs w.rid, w.new⟩

/-- The tags handler `h` gives a request: its match's, or none without a match. -/
def tagsOf (h : Hd C R T) (q : Req C R) : List T := match h.mt with
  | some f => f q
  | none => []

/-- Handler `h` selects the write: its resources hold the write's, and it has no match or its match gives tags. -/
def picks (res : ℕ) (q : Req C R) (h : Hd C R T) : Bool :=
  decide (res ∈ h.res) && (h.mt.isNone || !(tagsOf h q).isEmpty)

/-- The rows of event `e`: one per selected handler, with its tags. -/
def enq (hs : List (Hd C R T)) (e res : ℕ) (q : Req C R) : List (ORow T) :=
  (hs.filter (picks res q)).map fun h => ⟨e, h.id, tagsOf h q⟩

/-- One write transaction: committed, it writes the record and its rows and takes the event id; aborted, nothing. -/
def tx (hs : List (Hd C R T)) (db : Db R T) (w : Wr C R) (ok : Bool) : Db R T :=
  if ok then ⟨Function.update db.recs w.rid w.new, db.rows ++ enq hs db.next w.res (req db w), db.next + 1⟩
  else db

def runW (hs : List (Hd C R T)) (db : Db R T) (ws : List (Wr C R × Bool)) : Db R T :=
  ws.foldl (fun d p => tx hs d p.1 p.2) db

def db0 : Db R T := ⟨fun _ => none, [], 0⟩

/-- Rule (9.4): "a committed write leaves one row per handler whose resources match, written in the write's
transaction; an aborted write leaves none". The specification of `tx` (that it is one transaction is the world's):
the rows added are exactly `enq`, a row `(event, h, tags h req)` for a handler `h` that holds the write's resource
and has no match or whose match gives tags; at most one per handler; the record is written with them; an aborted
write leaves the store as it was. -/
theorem rows_of_commit (hs : List (Hd C R T)) (hid : (hs.map Hd.id).Nodup) (db : Db R T) (w : Wr C R) :
    (tx hs db w true).rows = db.rows ++ enq hs db.next w.res (req db w) ∧
    (∀ x, x ∈ enq hs db.next w.res (req db w) ↔ ∃ h ∈ hs, w.res ∈ h.res ∧
      (h.mt = none ∨ tagsOf h (req db w) ≠ []) ∧ x = ⟨db.next, h.id, tagsOf h (req db w)⟩) ∧
    ((enq hs db.next w.res (req db w)).map ORow.h).Nodup ∧
    (tx hs db w true).recs w.rid = w.new ∧
    tx hs db w false = db := by
  refine ⟨by simp [tx], fun x => ?_, ?_, by simp [tx], by simp [tx]⟩
  · simp only [enq, picks, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Option.isNone_iff_eq_none, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
    constructor
    · rintro ⟨h, ⟨hm, hr, hne⟩, rfl⟩; exact ⟨h, hm, hr, hne, rfl⟩
    · rintro ⟨h, hm, hr, hne, rfl⟩; exact ⟨h, ⟨hm, hr, hne⟩, rfl⟩
  · simp only [enq, List.map_map]
    exact ((List.filter_sublist (l := hs)).map Hd.id).nodup hid

/-- Every row's event is before the next. -/
def Inv (db : Db R T) : Prop := ∀ x ∈ db.rows, x.ev < db.next

theorem inv_tx (hs : List (Hd C R T)) {db : Db R T} (hi : Inv db) (w : Wr C R) (ok : Bool) :
    Inv (tx hs db w ok) := by
  cases ok
  · simpa [tx] using hi
  · intro x hx
    simp only [tx, ite_true, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (hi x hx).trans (Nat.lt_succ_self _)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.lt_succ_self _

theorem inv_run (hs : List (Hd C R T)) :
    ∀ (ws : List (Wr C R × Bool)) (db : Db R T), Inv db → Inv (runW hs db ws) := by
  intro ws; induction ws with
  | nil => intro db h; exact h
  | cons p ws ih => intro db h; exact ih _ (inv_tx hs h p.1 p.2)

/-- Later writes only append rows, of later events. -/
theorem run_grows (hs : List (Hd C R T)) : ∀ (ws : List (Wr C R × Bool)) (db : Db R T),
    db.next ≤ (runW hs db ws).next ∧ ∃ ex, (runW hs db ws).rows = db.rows ++ ex ∧ ∀ x ∈ ex, db.next ≤ x.ev := by
  intro ws; induction ws with
  | nil => intro db; exact ⟨le_rfl, [], by simp [runW], by simp⟩
  | cons p ws ih =>
    intro db
    obtain ⟨hn, ex, hr, hxe⟩ := ih (tx hs db p.1 p.2)
    have hstep : db.next ≤ (tx hs db p.1 p.2).next ∧ ∃ e1, (tx hs db p.1 p.2).rows = db.rows ++ e1 ∧
        ∀ x ∈ e1, db.next ≤ x.ev := by
      rcases p with ⟨w, _ | _⟩
      · exact ⟨by simp [tx], [], by simp [tx], by simp⟩
      · refine ⟨by simp [tx], enq hs db.next w.res (req db w), by simp [tx], fun x hx => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact le_rfl
    obtain ⟨hn1, e1, hr1, hx1⟩ := hstep
    refine ⟨hn1.trans hn, e1 ++ ex, by simp only [runW, List.foldl_cons] at hr ⊢; rw [hr, hr1, List.append_assoc],
      fun x hx => ?_⟩
    rcases List.mem_append.1 hx with h | h
    · exact hx1 x h
    · exact hn1.trans (hxe x h)

/-- Rule (9.5): "a handler decides at the moment of the write whether the write concerns it; the tags it gets are
the ones its match gave on the write's request, whatever was written after". After any writes `ws1`, the write `w`
committed as event `e`, then any writes `ws2` (to the same record or not, committed or not): every row of `(e, h)`
carries `h`'s tags on `w`'s request (its context, its snapshot, its old and new records), and such a row exists iff
`h` selected `w`. -/
theorem tags_are_write_time (hs : List (Hd C R T)) (hid : (hs.map Hd.id).Nodup) (ws1 ws2 : List (Wr C R × Bool))
    (w : Wr C R) (h : Hd C R T) (hh : h ∈ hs) :
    let d1 := runW hs db0 ws1
    let d3 := runW hs (tx hs d1 w true) ws2
    (∀ x ∈ d3.rows, x.ev = d1.next → x.h = h.id → x.tags = tagsOf h (req d1 w)) ∧
    ((∃ x ∈ d3.rows, x.ev = d1.next ∧ x.h = h.id) ↔ picks w.res (req d1 w) h = true) := by
  intro d1 d3
  have hi : Inv d1 := inv_run hs ws1 db0 (by simp [Inv, db0])
  obtain ⟨_, ex, hr, hex⟩ := run_grows hs ws2 (tx hs d1 w true)
  have hd3 : d3.rows = d1.rows ++ enq hs d1.next w.res (req d1 w) ++ ex := by
    show (runW hs (tx hs d1 w true) ws2).rows = _
    rw [hr]; simp [tx]
  have hnx : (tx hs d1 w true).next = d1.next + 1 := by simp [tx]
  have hen := (rows_of_commit hs hid d1 w).2.1
  refine ⟨fun x hx he hxh => ?_, ⟨fun ⟨x, hx, he, hxh⟩ => ?_, fun hp => ?_⟩⟩
  · rw [hd3] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact absurd he (Nat.ne_of_lt (hi x hx))
      · obtain ⟨h', hm', _, _, rfl⟩ := (hen x).1 hx
        have : h' = h := List.inj_on_of_nodup_map hid hm' hh hxh
        subst this; rfl
    · have := hex x hx; rw [hnx] at this; omega
  · rw [hd3] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact absurd he (Nat.ne_of_lt (hi x hx))
      · obtain ⟨h', hm', hr', hne', rfl⟩ := (hen x).1 hx
        have : h' = h := List.inj_on_of_nodup_map hid hm' hh hxh
        subst this
        simp only [picks, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Option.isNone_iff_eq_none,
          Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
        exact ⟨hr', hne'⟩
    · have := hex x hx; rw [hnx] at this; omega
  · refine ⟨⟨d1.next, h.id, tagsOf h (req d1 w)⟩, ?_, rfl, rfl⟩
    rw [hd3]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨h, List.mem_filter.2 ⟨hh, hp⟩, rfl⟩))

/-! ## Rows run alone -/

/-- The machine of one row: a step, and the calls (or any output) a step makes. -/
structure Mach (S A O : Type) where
  step : S → A → S
  out : S → A → List O

variable {K S A O : Type} [DecidableEq K]

/-- The events of row `k`, in order. -/
def own (k : K) (es : List (K × A)) : List A := (es.filter fun e => e.1 = k).map Prod.snd

/-- A run of one row alone: its state and its calls. -/
def run1 (m : Mach S A O) (s : S) (as : List A) : S × List O :=
  as.foldl (fun p a => (m.step p.1 a, p.2 ++ m.out p.1 a)) (s, [])

/-- One event of an interleaving, a statement that names one row `e.1`: that row steps; its calls go to the log,
tagged with the row. -/
def gstep (m : K → Mach S A O) (p : (K → S) × List (K × O)) (e : K × A) : (K → S) × List (K × O) :=
  (Function.update p.1 e.1 ((m e.1).step (p.1 e.1) e.2), p.2 ++ ((m e.1).out (p.1 e.1) e.2).map (e.1, ·))

def grun (m : K → Mach S A O) (st : K → S) (es : List (K × A)) : (K → S) × List (K × O) :=
  es.foldl (gstep m) (st, [])

/-- The calls of row `k` in the log. -/
def calls (k : K) (log : List (K × O)) : List O := (log.filter fun e => e.1 = k).map Prod.snd

theorem run1_acc (m : Mach S A O) : ∀ (as : List A) (s : S) (c : List O),
    as.foldl (fun p a => (m.step p.1 a, p.2 ++ m.out p.1 a)) (s, c) = ((run1 m s as).1, c ++ (run1 m s as).2) := by
  intro as; induction as with
  | nil => intro s c; simp [run1]
  | cons a as ih => intro s c; simp only [run1, List.foldl_cons, List.nil_append]; rw [ih, ih]; simp

theorem run1_cons (m : Mach S A O) (s : S) (a : A) (as : List A) :
    run1 m s (a :: as) = ((run1 m (m.step s a) as).1, m.out s a ++ (run1 m (m.step s a) as).2) := by
  unfold run1; simp only [List.foldl_cons, List.nil_append]; exact run1_acc m as _ _

/-- Rule (9.4): "each handler has its own row: another row's events never touch it", given that every statement
names exactly one row (a world line: `gstep` is built so; `wide_statement_touches_siblings` and
`claim_without_handler_filter` break it). Over any interleaving of the events of all rows, row `k`'s state is that
of a run of its own events alone, and the calls it logs are that run's calls. -/
theorem row_projection (m : K → Mach S A O) (k : K) : ∀ (es : List (K × A)) (st : K → S) (log : List (K × O)),
    (es.foldl (gstep m) (st, log)).1 k = (run1 (m k) (st k) (own k es)).1 ∧
    calls k (es.foldl (gstep m) (st, log)).2 = calls k log ++ (run1 (m k) (st k) (own k es)).2 := by
  intro es; induction es with
  | nil => intro st log; simp [own, run1]
  | cons e es ih =>
    intro st log
    obtain ⟨k', a⟩ := e
    simp only [List.foldl_cons, gstep]
    rw [(ih _ _).1, (ih _ _).2]
    by_cases hk : k' = k
    · subst hk
      simp only [own, List.filter_cons, decide_true, ite_true, List.map_cons, Function.update_self]
      simp only [run1, List.foldl_cons, List.nil_append]
      rw [run1_acc, run1_acc]
      simp [calls, List.filter_append, List.filter_map, Function.comp_def, run1]
    · have hk' : ¬ k = k' := fun h => hk h.symm
      simp only [own, List.filter_cons, hk, decide_false, Bool.false_eq_true, ite_false,
        Function.update_of_ne hk']
      simp [calls, List.filter_append, List.filter_map, Function.comp_def, hk]

/-- Calls that name their row stay so in the log. -/
theorem log_names {m : K → Mach S A K} (hm : ∀ k s a, ∀ o ∈ (m k).out s a, o = k) :
    ∀ (es : List (K × A)) (st : K → S) (log : List (K × K)), (∀ e ∈ log, e.2 = e.1) →
      ∀ e ∈ (es.foldl (gstep m) (st, log)).2, e.2 = e.1 := by
  intro es; induction es with
  | nil => intro st log h; simpa using h
  | cons e es ih =>
    intro st log h
    refine ih _ _ fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx; exact hm _ _ _ o ho

/-! ## `handler_rows_independent`: `Runner`'s attempt machine, one handler per row -/

/-- The row of handler `k`: `Runner.attempt` with the handlers `[k]`; an event is `k`'s answer at one attempt. -/
def amach (N : ℕ) (k : K) : Mach MS Bool K where
  step s b := (attempt N deliver [k] (s, []) fun _ => b).1
  out s b := (attempt N deliver [k] (s, []) fun _ => b).2

omit [DecidableEq K] in
theorem attempt_acc (N : ℕ) (hs : List K) (s : MS) (c : List K) (res : K → Bool) :
    attempt N deliver hs (s, c) res =
      ((attempt N deliver hs (s, []) res).1, c ++ (attempt N deliver hs (s, []) res).2) := by
  cases s <;> simp [attempt]

omit [DecidableEq K] in
theorem amach_run (N : ℕ) (k : K) : ∀ (as : List Bool) (s : MS) (c : List K),
    (as.map fun b (_ : K) => b).foldl (attempt N deliver [k]) (s, c) =
      ((run1 (amach N k) s as).1, c ++ (run1 (amach N k) s as).2) := by
  intro as; induction as with
  | nil => intro s c; simp [run1]
  | cons b as ih =>
    intro s c
    simp only [List.map_cons, List.foldl_cons, run1, List.nil_append]
    rw [attempt_acc, ih, run1_acc]
    simp [amach]

omit [DecidableEq K] in
theorem out_amach (N : ℕ) (k : K) (s : MS) (b : Bool) : ∀ o ∈ (amach N k).out s b, o = k := by
  cases s <;> simp [amach, attempt, deliver_eq]

/-- The attempts a row makes on the answers `as`, `k` attempts made: one per answer up to the first success, at most
`N - k`. -/
def made (N k : ℕ) (as : List Bool) : ℕ := min (N - k) (min as.length (as.findIdx (fun b => b) + 1))

omit [DecidableEq K] in
theorem amach_stuck (N : ℕ) (k : K) (s : MS) (hs : s = .delivered ∨ s = .dead) :
    ∀ as, run1 (amach N k) s as = (s, []) := by
  intro as; induction as with
  | nil => rfl
  | cons b as ih =>
    simp only [run1, List.foldl_cons, List.nil_append]
    rcases hs with rfl | rfl <;> simpa [amach, attempt, run1] using ih

omit [DecidableEq K] in
theorem amach_calls (N : ℕ) (k : K) : ∀ (as : List Bool) (j : ℕ), j < N →
    (run1 (amach N k) (.pending j) as).2 = List.replicate (made N j as) k := by
  intro as; induction as with
  | nil => intro j _; simp [run1, made]
  | cons b as ih =>
    intro j hj
    have hout : (amach N k).out (.pending j) b = [k] := by simp [amach, attempt, deliver_eq]
    have hst : (amach N k).step (.pending j) b =
        if b then .delivered else if j + 1 < N then .pending (j + 1) else .dead := by
      simp [amach, attempt, deliver_eq]
    rw [run1_cons, hout, hst]
    cases b
    · by_cases hj1 : j + 1 < N
      · have hm : made N j (false :: as) = made N (j + 1) as + 1 := by
          simp only [made, List.findIdx_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega
        simp only [Bool.false_eq_true, ite_false, hj1, ite_true, ih (j + 1) hj1, hm, List.replicate_succ,
          List.singleton_append]
      · have hm : made N j (false :: as) = 1 := by
          simp only [made, List.findIdx_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]; omega
        simp only [Bool.false_eq_true, ite_false, hj1, amach_stuck N k _ (.inr rfl), hm]; rfl
    · have hm : made N j (true :: as) = 1 := by
        simp only [made, List.findIdx_cons, List.length_cons, ↓reduceIte]; omega
      simp only [ite_true, amach_stuck N k _ (.inl rfl), hm]; rfl

/-- Rule (9.4): "a handler that fails or waits makes no other handler be called again". Over any interleaving of the
answers of all handlers, each on its own row (every event names one row): `h`'s row is delivered iff one of its own
first `N` answers succeeded; the calls to `h` are exactly `made N 0` of its own answers (one per answer up to its
first success, at most `N`), whatever the other rows answered; every call in the log names its own row (`amach`'s
definition; its control is `claim_without_handler_filter`). -/
theorem handler_rows_independent (N : ℕ) (hN : 0 < N) (es : List (K × Bool)) (h : K) :
    let g := grun (amach N) (fun _ => .pending 0) es
    (g.1 h = .delivered ↔ ∃ j, ∃ hj : j < (own h es).length, j < N ∧ (own h es)[j] = true) ∧
    calls h g.2 = List.replicate (made N 0 (own h es)) h ∧
    ∀ e ∈ g.2, e.2 = e.1 := by
  intro g
  have hp := row_projection (amach N) h es (fun _ => .pending 0) []
  have ha := handlers_all_or_retry N hN [h] ((own h es).map fun b (_ : K) => b)
  simp only [attempts, amach_run, List.nil_append] at ha
  simp only [calls, List.filter_nil, List.map_nil, List.nil_append] at hp
  refine ⟨?_, hp.2.trans (amach_calls N h _ 0 hN), log_names (out_amach N) es _ [] (by simp)⟩
  rw [show g.1 h = _ from hp.1, ha.1]
  simp

/-- Non-vacuity: handler 1 fails three times around handler 0's one success; 0 is delivered and called once, 1 is
pending and called three times. -/
theorem independent_example :
    let g := grun (amach 10) (fun _ => .pending 0) [((1 : ℕ), false), (0, true), (1, false), (1, false)]
    g.1 0 = .delivered ∧ g.1 1 = .pending 3 ∧ calls 0 g.2 = [0] ∧ calls 1 g.2 = [1, 1, 1] := by
  decide

/-! ## Per row, `Runner`'s lease and `RetryAt` laws -/

/-- Each row with its handler's lease `L k`, on one clock. -/
def lmach (L : K → ℕ) (k : K) : Mach LS LAct Unit := ⟨lstep (L k) fun _ => 0, fun _ _ => []⟩

theorem run1_fst (m : Mach S A O) : ∀ (as : List A) (s : S), (run1 m s as).1 = as.foldl m.step s := by
  intro as; induction as with
  | nil => intro s; rfl
  | cons a as ih => intro s; simp only [run1, List.foldl_cons, List.nil_append]; rw [run1_acc]; exact ih _

/-- `lease_exclusive_per_handler` on every row: over any interleaving of the runners of all rows, each with its own
lease, at most one runner of a row is inside its lease (at the row's last instant). -/
theorem rows_lease_exclusive (L : K → ℕ) (es : List (K × LAct)) (k : K) :
    (live ((grun (lmach L) (fun _ => ls0) es).1 k)).length ≤ 1 := by
  rw [grun, (row_projection (lmach L) k es _ []).1, run1_fst]
  exact lease_exclusive_per_handler (L k) (own k es)

/-- Non-vacuity: `Runner.outlived` on row 0 (two runners in flight, one inside its lease), with row 1's runners
between. -/
theorem rows_lease_example :
    let s := (grun (lmach fun _ => 60) (fun _ => ls0)
      [((0 : ℕ), .claim 0 0), (1, .claim 5 10), (1, .stop 5 20 .err), (0, .claim 1 70)]).1 0
    s.holds.length = 2 ∧ (live s).length = 1 := by
  decide

/-- Each row with `Runner.nextR` (claims, successes, failures, `RetryAt`; a crash is a claim with no answer). -/
def rmach (N : ℕ) (_ : K) : Mach Z0Laws.Outbox.Status RAct Unit := ⟨fun s a => (nextR N s a).getD s, fun _ _ => []⟩

/-- `retry_at_never_buries` (part a) on every row: a row due at `T` whose own claims all come before `T` is pending
at `T` with its claims, or delivered, whatever the other rows did (their failures and `RetryAt`s included). -/
theorem rows_retry_at_never_buries (N : ℕ) (es : List (K × RAct)) (st : K → Z0Laws.Outbox.Status) (k : K)
    (j T : ℕ) (h0 : st k = .pending j T) (hb : Before T (own k es)) :
    (grun (rmach N) st es).1 k = .pending j T ∨ (grun (rmach N) st es).1 k = .delivered := by
  rw [grun, (row_projection (rmach N) k es st []).1, run1_fst, h0]
  exact before_time N j T _ hb

/-- Non-vacuity: row 1 claims, waits (`RetryAt`), claims and fails while row 0, due at 5, stays pending. -/
theorem rows_retry_at_example :
    (grun (rmach 10) (fun _ => .pending 0 5) [((1 : ℕ), .base (.claim 7 5)), (1, .retryAt 7 9),
      (1, .base (.claim 7 9)), (1, .base (.fail 7 10))]).1 0 = .pending 0 5 := by
  decide

/-! ## Controls -/

/-- Control: "one row per message" (`Runner.redelivered_to_all`): handler 1 waits (fails) three times and handler 0,
which succeeded, is called at every one; with a row per handler, 0 is called once (`independent_example`). -/
theorem one_row_per_message_recalls :
    attempts 10 deliver ab firstFails = (.delivered, [0, 1, 0, 1]) ∧
    attempts 10 deliver ab (List.replicate 3 fun h => decide (h ≠ 1)) = (.pending 3, [0, 1, 0, 1, 0, 1]) ∧
    calls 0 (grun (amach 10) (fun _ => .pending 0) [((1 : ℕ), false), (0, true), (1, false), (1, false)]).2 = [0] := by
  exact ⟨redelivered_to_all, by decide, by decide⟩

/-- Rows keyed by (event, handler). -/
abbrev EH := ℕ × ℕ

/-- A statement keyed by the event only (`WHERE id = $1`): it applies to every row of the event in `rs`. -/
def gstepWide (rs : List EH) (m : EH → Mach MS Bool EH) (p : (EH → MS) × List (EH × EH)) (e : EH × Bool) :
    (EH → MS) × List (EH × EH) :=
  (rs.filter fun k => k.1 = e.1.1).foldl (fun q k => gstep m q (k, e.2)) p

/-- Control: "a statement keyed by the event only": handler 1's failure on event 0 also calls handler 0 again and
spends its attempt, and handler 0's success delivers handler 1's row; keyed by (event, handler), handler 0 is called
once and handler 1's row stays pending. -/
theorem wide_statement_touches_siblings :
    let es : List (EH × Bool) := [((0, 1), false), ((0, 0), true)]
    let w := es.foldl (gstepWide [(0, 0), (0, 1)] (amach 10)) (fun _ => .pending 0, [])
    let g := grun (amach 10) (fun _ => .pending 0) es
    calls (0, 0) w.2 = [(0, 0), (0, 0)] ∧ w.1 (0, 1) = .delivered ∧
    calls (0, 0) g.2 = [(0, 0)] ∧ g.1 (0, 1) = .pending 1 := by
  decide

/-- A claim without the handler filter: handler `e.1.2`'s runner takes the first free row of event `e.1.1` in `rs`,
whatever its handler, and calls its own handler. -/
def gstepAny (rs : List EH) (N : ℕ) (p : (EH → MS) × List (EH × EH)) (e : EH × Bool) : (EH → MS) × List (EH × EH) :=
  let k := (rs.find? fun k => k.1 = e.1.1 && p.1 k == .pending 0).getD e.1
  (Function.update p.1 k ((amach N e.1).step (p.1 k) e.2), p.2 ++ ((amach N e.1).out (p.1 k) e.2).map (k, ·))

/-- Control: "a claim without the handler filter": handler 0's runner takes handler 1's row of event 0 and succeeds;
handler 1's row is delivered and handler 1 is never called, and the log has a call to handler 0 on handler 1's row
(the third part of `handler_rows_independent` fails). -/
theorem claim_without_handler_filter :
    let es : List (EH × Bool) := [((0, 0), true)]
    let a := es.foldl (gstepAny [(0, 1), (0, 0)] 10) (fun _ => .pending 0, [])
    a.1 (0, 1) = .delivered ∧ (a.2.filter fun e => e.2 = (0, 1)) = [] ∧ a.2 = [((0, 1), (0, 0))] ∧
    (grun (amach 10) (fun _ => .pending 0) es).1 (0, 1) = .pending 0 := by
  decide

/-- An invoice: record 0, resource 0; 0 draft, 1 sent, 2 paid. -/
def tagStatus : Hd Unit ℕ ℕ := ⟨0, [0], some fun q => match q.new with | some n => [n] | none => []⟩
def enteredSent : Hd Unit ℕ ℕ := ⟨1, [0], some fun q => if q.new = some 1 ∧ q.old ≠ some 1 then [1] else []⟩
/-- A handler without a match: every write of resource 0, tags empty. -/
def audit : Hd Unit ℕ ℕ := ⟨2, [0], none⟩
def inv : List (Hd Unit ℕ ℕ) := [tagStatus, enteredSent, audit]
def dDraft : Db ℕ ℕ := ⟨fun i => if i = 0 then some 0 else none, [], 0⟩
def sendPay : List (Wr Unit ℕ × Bool) := [(⟨0, 0, (), some 1⟩, true), (⟨0, 0, (), some 2⟩, true)]

/-- Non-vacuity of `rows_of_commit` and `tags_are_write_time`: `draft→sent` leaves a row for each handler, tagged
`sent` (`audit`'s empty); `sent→paid` rows for `tagStatus` and `audit`; the delete one row, for `audit`. -/
theorem tags_example :
    (runW inv dDraft (sendPay ++ [(⟨0, 0, (), none⟩, true)])).rows =
      [⟨0, 0, [1]⟩, ⟨0, 1, [1]⟩, ⟨0, 2, []⟩, ⟨1, 0, [2]⟩, ⟨1, 2, []⟩, ⟨2, 2, []⟩] := by
  decide

theorem rows_of_commit_example : (tx inv dDraft ⟨0, 0, (), some 1⟩ false).rows = [] ∧
    (tx inv dDraft ⟨0, 0, (), some 1⟩ true).rows = [⟨0, 0, [1]⟩, ⟨0, 1, [1]⟩, ⟨0, 2, []⟩] ∧
    (tx inv dDraft ⟨0, 1, (), some 1⟩ true).rows = [] := by
  decide

/-- Match taken at delivery on the stored record (the request built from the store then: old and new both the
stored one, the row has no other). -/
def lateTags (h : Hd Unit ℕ ℕ) (db : Db ℕ ℕ) (rid : ℕ) : List ℕ := tagsOf h ⟨(), db.recs, db.recs rid, db.recs rid⟩

/-- Control: "match at delivery": after `draft→sent` then `sent→paid`, the first event's delivery to `tagStatus`
carries `paid` (2) instead of `sent` (1), and `enteredSent` gets nothing; the rows written at the write carry `sent`. -/
theorem match_at_delivery_sees_later_state :
    lateTags tagStatus (runW inv dDraft sendPay) 0 = [2] ∧ lateTags enteredSent (runW inv dDraft sendPay) 0 = [] ∧
    ((runW inv dDraft sendPay).rows.filter fun x => x.ev = 0).map ORow.tags = [[1], [1], []] := by
  decide

/-- Rows written after the commit, in their own transaction; `crash` between the two. -/
def txSplit (hs : List (Hd C R T)) (db : Db R T) (w : Wr C R) (crash : Bool) : Db R T :=
  let d1 : Db R T := ⟨Function.update db.recs w.rid w.new, db.rows, db.next + 1⟩
  if crash then d1 else { d1 with rows := db.rows ++ enq hs db.next w.res (req db w) }

/-- Control: "rows after the commit": a crash between the two transactions leaves the invoice sent and no row, for
three handlers that select it; in one transaction a crash aborts both (`rows_of_commit`'s last part). -/
theorem rows_after_commit_lose :
    (txSplit inv dDraft ⟨0, 0, (), some 1⟩ true).recs 0 = some 1 ∧
    (txSplit inv dDraft ⟨0, 0, (), some 1⟩ true).rows = [] ∧
    enq inv 0 0 (req dDraft ⟨0, 0, (), some 1⟩) ≠ [] ∧
    (tx inv dDraft ⟨0, 0, (), some 1⟩ false).recs 0 = some 0 ∧ (tx inv dDraft ⟨0, 0, (), some 1⟩ false).rows = [] := by
  decide

end Z0laws.OutboxRows

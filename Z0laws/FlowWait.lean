import Z0laws.Cond3

/-!
# FlowWait: a wait on a record by its level, woken by a write or its own poll row, settled once

The rules: an `until` that cannot be computed keeps waiting, the deadline ends it, nothing is sent; the deadline is at
most 90 days, the poll period `P` a setting; several waits of one run, each polled on its own. Numbered as in the flow
engine's design: "Create the `flow_waits` row and read the target record, judging `until` in the **same** SERIALIZABLE
transaction" (6); "Wait on the current state. Approved, then withdrawn before the run wakes: the run does not go on"
(7); "Every write of a record that has a `waiting` row leaves a new outbox row for the engine; every waiting run keeps
its outbox row due at `min(deadline, now + P)`: a lost wake only delays by at most P" (8); "`matched` or `timeout` is
settled in a transaction that reads the record and the database clock again, by a conditional move out of `waiting`;
a later signal, a late timer and a resent event change nothing. `timeout` is written only when `until` is really not
true at that moment. Only after `matched` is the next call step's row created" (9); "Every wait has a deadline, at most
90 days" (10); "an `until` that cannot be computed (a field now NULL) is not yet: the run waits on until the deadline;
a deleted record ... makes the run `incident` at once (`wait_record_gone`)" (11); "each wait registered in its own
create's transaction with its own poll row keyed by (run, node, try); its row settles it or returns
`RetryAt(min(deadline, now+P))`; the row ends once the wait leaves `waiting`."

Model. Transactions in their serial order (SERIALIZABLE gives one); the clock is the database clock (`now`, minutes).
A wait is named by its key `k`, which stands for its (run, node, try): `flow_waits` is unique on it, so a key registers
once. A run may have several waits: one per wait step and try, waiting one after the other or at once.
* `reg k run ver key u tmo`: the wait `k` of the run `run` (of version `ver`) registers on the record `key` (a resource
  and an id) with `until` `u` (a `Cond3` condition on the record's fields, judged three-valued by `judge`) and timeout
  `tmo`. In ONE transaction (`Eng.one`) it inserts the `flow_waits` row and reads the record: gone: `gone`
  (`wait_record_gone`); `until` TRUE: `matched` at once; else `waiting`, deadline `now + tmo`, and the wait's OWN poll
  row (an outbox row keyed by `k`) due at `min(deadline, now + P)`. A timeout of 0 or above `maxT` (90 days) is refused.
* `write key r`: an app write leaves the record `r` (`none`: deleted); its `Match` reads the waiting rows of `key` in the
  write's transaction and leaves one wake row per waiting wait (`wakes`; the value of `until` on `r` is carried only for
  the `edge` control).
* `settle k` (a wake row delivered) and `poll k` (the wait's own poll row delivered, when due): the settle transaction
  re-reads the record and the clock and moves the wait out of `waiting` by a conditional update: gone, `matched`
  (`until` TRUE), `timeout` (`deadline ≤ now`), or else stays; a poll that stays rewrites its own row to
  `min(deadline, now + P)` (its `RetryAt`) and stamps `seen := now`. A wake row never reschedules anything. A poll
  delivery that finds its wait out of `waiting` (by this delivery or earlier) ends its row (`endRow`).
* `send k`: the next step's row is created only after `matched`, once (`sent`).
* `tick d` (the clock), `claim k` (a worker reads the record before settling; only the `live` control uses it),
  `activate v`, `retire v` (versions; only the `route` control reads them), `ins k` (the `one` control's second
  transaction).
Ghosts: `mlog` (each write of `matched`, with `until` on the record as stored in that transaction), `tlog` (each write of
`timeout`, with `until` on the stored record and whether `deadline ≤ now` there), `exits` (each move out of `waiting`),
`wt` (the clock of each record's last write).

Laws (z0's engine, `Sound`: every switch on, `maxT ≤ 90 days`).
* `no_lost_wake`: the registration's own check sees a record that is TRUE when it is serialized (matched at once), and a
  write serialized after the registration that makes `until` TRUE finds the wait decided or itself appends a NEW wake
  row for it, whatever rows the wait already had.
* `wake_sound`: every sent step follows a `matched` written by a transaction whose own read of the stored record made
  `until` TRUE; a step is sent at most once.
* `one_outcome`: a wait leaves `waiting` at most once, and once out of it no transaction changes its row (later
  signals, late timers and redelivered events change nothing).
* `timeout_only_if_not_true`: every `timeout` was written by a transaction in which `until` on the stored record was
  not TRUE and the deadline had passed on the database clock; every timed-out wait has such a write.
* `deadline_bounded`: every wait's deadline is after its registration and at most `maxT`, so at most 90 days, after it,
  and no transaction moves it (`wait_fixed`).
* `own_row_due`: every waiting wait has its own row, due at `min(deadline, last look + P)`, its last look at or
  after its registration and not after now.
* `polled_by_own_registration`: a wait registered at `t0` and still waiting, whose row has not been
  delivered since, has its row due at exactly `min(t0 + timeout, t0 + P)`, whatever every other transaction did in
  between (the other waits of its run registering, settling, timing out, their rows delivered; writes; wakes); a
  delivery of its row at or after that instant looks at it: it leaves `waiting` or its last look is that delivery.
* `row_ends`: once a wait has left `waiting` no transaction moves its row (it stays as it was or ends), and its
  delivery when due ends it.
* `leaves_waiting_by_deadline_plus_P`: with no wake row delivered at all, after a delivery of a wait's row the wait
  still waiting is before its deadline and was judged on a live read less than `P` ago, so a record TRUE since a write
  at least `P` earlier has been matched.
* `level_not_edge`: a settle whose read of the stored record is not TRUE leaves a waiting wait waiting before its
  deadline, whatever writes made `until` TRUE in between (approve then revert: still waiting, nothing sent).
* `undetermined_keeps_waiting`: `until` undetermined on the stored record keeps the wait waiting
  before the deadline and nothing is sent; at the deadline it times out.
* `secret_never_steers_wait`: with `until` blind to the Secret fields (`Blind`: what `Conditions.bind` makes true at
  publish by refusing a Secret field tested), a record that differs only in Secret fields gives the same registration
  status and the same status after a settle.
Witnesses: `approved_before_registering`, `wake_then_settle`, `poll_catches_lost_wake`, `timeout_at_deadline`,
`undetermined_waits_then_times_out`, `late_signals_change_nothing`, `timeout_over_bound_refused`,
`two_waits_own_deadlines`, `row_ended_after_wake`.
Controls (each turns one switch of `Eng`, or drops one hypothesis, and fails one law): `split_check_loses_wake` (`one`: check, then insert in a
second transaction: a write between them leaves no wake row and the check saw FALSE), `active_tag_loses_retired`
(`route`: wakes routed by the active versions' tags: a wait of a retired version is never woken), `edge_pays_reverted`
(`level`: the settle believes the wake row's value: approve then revert pays, from a matched whose stored record was
FALSE), `stale_read_times_out` (`live`: a timeout decided on a read taken before the settle's transaction writes
`timeout` while the stored record is TRUE), `dedupe_loses_wake` (`fresh`: no wake row for a wait that already has one:
approve, revert, approve again leaves no new row), `uncond_settle_exits_twice` (`cond`: the settle's update without
`AND status='waiting'`: a late poll writes `timeout` over `matched`), `wake_reschedules_past_deadline` (`own`: a wake
row's settle rewrites the poll row to `now + P`: the wait still waits at its deadline), `run_row_loses_later_wait`
(`perWait`, C1: one poll row per run, which a later wait registered from a wake's drive does not move: the later wait
is first looked at when the run's row comes, after its deadline), `secret_until_steers` (an `until` on a Secret field:
the run's progress shows the Secret).

What it does NOT say. That a wake row or a poll row is ever delivered (the outbox's liveness): the liveness laws
assume the poll row's delivery. `terminate` and `compensate` while waiting (FlowMoves v2, phase 2). That a key
registers once is the database's (`flow_waits` unique on run, node, try; `FlowDecide`); a retry's new wait is a new key.
The authority of the read: `recs` is the record as the run's principal reads it, its get's mask applied, and a refused
read is a `none` that exits `gone`; which code it ends with (`wait_record_gone` or `wait_read_refused`) and the mask
are `FlowMask` (`masked_never_steers_wait`, `masked_until_waits`, `two_codes`). That `judge` is Go's judge
(Cond3's laws). `delay` steps. Writes that leave no event: they are writes here too, and only the poll
row covers them in Go. The `deadline` form (an absolute instant), the 7-day default and an operation removed from the
catalogue while waiting: only the `timeout` form is modeled. The `at` scan's next due:
`FlowAt`'s laws (`due_attempted`, `cursor_covered`) hold for passes at any instants, so when a pass runs is free there.

The world the Go must make true (each a test): the list at the end of this file.
-/

namespace Z0laws.FlowWait

open Z0laws.Cond3

abbrev R := Cond3.Rec ℕ
abbrev U := Cond3.Cond ℕ ℕ

/-- `until` judged three-valued on the record: `some true`, `some false`, or undetermined. -/
def judge (u : U) (r : R) : Option Bool := evC [] (fun _ => []) r r u

inductive St | waiting | matched | timeout | gone
  deriving DecidableEq

/-- A `flow_waits` row (its key (run, node, try) is the index of `Store.waits`): its run, version, record, `until`,
registration time, deadline, last live judgement, status. -/
structure Wait where
  run : ℕ
  ver : ℕ
  key : ℕ
  u : U
  t0 : ℕ
  dl : ℕ
  seen : ℕ
  st : St

/-- The engine. z0: all switches on. `P` the poll period, `maxT` the bound of a timeout (90 days in minutes).
`fresh` off: a write leaves no wake row for a wait that already has one (dedupe); `cond` off: the settle's update has no
`AND status='waiting'`; `own` off: a wake row's settle that stays rewrites the poll row to `now + P`; `perWait` off (the earlier
Go): the poll row is the run's own row, and a registration writes it only when the run has none (a later
wait's `RetryAt`, returned to a wake delivery's drive, is dropped: `flow_wait.go:259-263`). -/
structure Eng where
  one : Bool := true
  route : Bool := true
  level : Bool := true
  live : Bool := true
  fresh : Bool := true
  cond : Bool := true
  own : Bool := true
  perWait : Bool := true
  P : ℕ := 5
  maxT : ℕ := 129600

def z0 : Eng := {}

/-- z0's engine: every switch on, and the bound of a timeout at most 90 days. -/
structure Sound (g : Eng) : Prop where
  one : g.one = true
  route : g.route = true
  level : g.level = true
  live : g.live = true
  fresh : g.fresh = true
  cond : g.cond = true
  own : g.own = true
  perWait : g.perWait = true
  bound : g.maxT ≤ 129600

theorem sound_z0 : Sound z0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- The poll row the looks at the wait `k` of the run `run` go through: z0 the wait's own, keyed by `k`; `perWait` off
the run's. -/
def pk (g : Eng) (k run : ℕ) : ℕ := if g.perWait then k else run

theorem pk_sound {g : Eng} (hg : Sound g) (k run : ℕ) : pk g k run = k := by simp [pk, hg.perWait]

/-- The store; every map from ℕ but `recs` and `wt` (records) and `poll` (rows, at `pk`) is keyed by the wait's key. -/
structure Store where
  recs : ℕ → Option R
  wt : ℕ → ℕ
  now : ℕ
  ids : List ℕ
  waits : ℕ → Option Wait
  poll : ℕ → Option ℕ
  wakes : List (ℕ × Option Bool)
  sent : List ℕ
  active : List ℕ
  pend : ℕ → Option Wait
  snap : ℕ → Option (Option R × ℕ)
  mlog : List (ℕ × Option Bool)
  tlog : List (ℕ × Option Bool × Bool)
  exits : List ℕ

def init : Store :=
  ⟨fun _ => none, fun _ => 0, 0, [], fun _ => none, fun _ => none, [], [], [], fun _ => none, fun _ => none, [], [], []⟩

def put {α : Type} (f : ℕ → α) (k : ℕ) (a : α) : ℕ → α := fun j => if j = k then a else f j

@[simp] theorem put_self {α : Type} (f : ℕ → α) (k : ℕ) (a : α) : put f k a k = a := by simp [put]
@[simp] theorem put_ne {α : Type} (f : ℕ → α) {k j : ℕ} (a : α) (h : j ≠ k) : put f k a j = f j := by simp [put, h]

inductive Tx
  | reg (k run ver key : ℕ) (u : U) (tmo : ℕ)
  | ins (k : ℕ)
  | write (key : ℕ) (r : Option R)
  | tick (d : ℕ)
  | claim (k : ℕ)
  | settle (k : ℕ)
  | poll (k : ℕ)
  | send (k : ℕ)
  | activate (v : ℕ)
  | retire (v : ℕ)

/-- `until` on the record as stored in this transaction. -/
def stored (s : Store) (w : Wait) : Option Bool := (s.recs w.key).bind (judge w.u)

/-- The status a settle writes on the record `rd` and the clock `t` it read; `hit`: `until` TRUE as the engine reads
it. A record gone: `gone`; TRUE: `matched`; else at or past the deadline: `timeout`; else the wait stays `waiting`. -/
def decSt (w : Wait) (rd : Option R) (t : ℕ) (hit : Bool) : St :=
  match rd with
  | none => .gone
  | some _ => if hit = true then .matched else if w.dl ≤ t then .timeout else .waiting

/-- A settle that leaves the wait waiting writes nothing, unless it is the poll row's own delivery (`repoll`). -/
def stays (x : St) (repoll : Bool) : Bool := x == .waiting && !repoll

/-- The settle's write, one conditional update out of `waiting`; a poll that stays stamps `seen` and rewrites its own
poll row to `min(deadline, t + P)` (its `RetryAt`). -/
def decideW (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit repoll : Bool) : Store :=
  if stays (decSt w rd t hit) repoll then s
  else
    { s with
        waits := put s.waits k
          (some (if decSt w rd t hit = .waiting then { w with seen := t } else { w with st := decSt w rd t hit })),
        poll := if decSt w rd t hit = .waiting then put s.poll (pk g k w.run) (some (min w.dl (t + g.P))) else s.poll,
        mlog := if decSt w rd t hit = .matched then s.mlog ++ [(k, stored s w)] else s.mlog,
        tlog := if decSt w rd t hit = .timeout then s.tlog ++ [(k, stored s w, decide (w.dl ≤ s.now))] else s.tlog,
        exits := if decSt w rd t hit = .waiting then s.exits else s.exits ++ [k] }

/-- What the settle reads: z0 the record and the clock in its own transaction; `live` off: a worker's earlier read. -/
def readOf (g : Eng) (s : Store) (k : ℕ) (w : Wait) : Option R × ℕ :=
  if g.live then (s.recs w.key, s.now) else (s.snap k).getD (s.recs w.key, s.now)

/-- z0: `until` on what the settle read; `level` off: a wake row carried TRUE at its write (an edge). -/
def hitOf (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) : Bool :=
  if g.level then rd.bind (judge w.u) == some true else s.wakes.contains (k, some true)

def settle (g : Eng) (s : Store) (k : ℕ) (repoll : Bool) : Store :=
  match s.waits k with
  | some w =>
    if w.st = .waiting ∨ g.cond = false then
      if g.own || repoll then
        decideW g s k w (readOf g s k w).1 (readOf g s k w).2 (hitOf g s k w (readOf g s k w).1) repoll
      else
        let s1 := decideW g s k w (readOf g s k w).1 (readOf g s k w).2 (hitOf g s k w (readOf g s k w).1) repoll
        { s1 with poll := put s1.poll (pk g k w.run) (some (s.now + g.P)) }
    else s
  | none => s

/-- The end of a poll row's delivery: a wait out of `waiting` ends its row (the delivery returns no `RetryAt`). -/
def endRow (g : Eng) (s : Store) (k : ℕ) : Store :=
  { s with poll := match s.waits k with
      | some w => if w.st = .waiting then s.poll else put s.poll (pk g k w.run) none
      | none => s.poll }

/-- The status a registration writes: gone, `matched` at once, or `waiting`. -/
def regSt (s : Store) (key : ℕ) (u : U) : St :=
  match s.recs key with
  | none => .gone
  | some r => if judge u r = some true then .matched else .waiting

/-- A registration is taken: the key has no wait yet, and `0 < timeout ≤ maxT`. -/
def regOk (g : Eng) (s : Store) (k tmo : ℕ) : Bool :=
  (s.waits k).isNone && (s.pend k).isNone && decide (0 < tmo) && decide (tmo ≤ g.maxT)

/-- The registration: insert the row and judge the record in one transaction (z0), and a waiting wait's own poll row
in that transaction; `one` off: the row of a wait that must wait is kept aside (`pend`) for a second transaction
`ins`; `perWait` off: the row is the run's, written only when the run has none. -/
def regW (g : Eng) (s : Store) (k run ver key : ℕ) (u : U) (tmo : ℕ) : Store :=
  if regOk g s k tmo then
    { s with
        ids := s.ids ++ [k],
        waits := if regSt s key u = .waiting ∧ g.one = false then s.waits
          else put s.waits k (some ⟨run, ver, key, u, s.now, s.now + tmo, s.now, regSt s key u⟩),
        pend := if regSt s key u = .waiting ∧ g.one = false
          then put s.pend k (some ⟨run, ver, key, u, s.now, s.now + tmo, s.now, regSt s key u⟩) else s.pend,
        poll := if regSt s key u = .waiting ∧ g.one = true ∧ (g.perWait = true ∨ s.poll run = none)
          then put s.poll (pk g k run) (some (min (s.now + tmo) (s.now + g.P))) else s.poll,
        mlog := if regSt s key u = .matched then s.mlog ++ [(k, (s.recs key).bind (judge u))] else s.mlog,
        exits := if regSt s key u = .waiting then s.exits else s.exits ++ [k] }
  else s

/-- The write's `Match`: the waiting waits of the record (z0: whatever their version; `route` off: only those of an
active version). -/
def wakeRuns (g : Eng) (s : Store) (key : ℕ) : List ℕ :=
  s.ids.filter fun k => match s.waits k with
    | some w => decide (w.key = key) && decide (w.st = .waiting) && (g.route || decide (w.ver ∈ s.active)) &&
        (g.fresh || !(s.wakes.any fun x => x.1 == k))
    | none => false

def step (g : Eng) (s : Store) : Tx → Store
  | .reg k run ver key u tmo => regW g s k run ver key u tmo
  | .ins k =>
    if g.one then s else
      match s.pend k with
      | some w =>
        if (s.waits k).isNone then
          { s with waits := put s.waits k (some w), poll := put s.poll (pk g k w.run) (some (min w.dl (s.now + g.P))),
                   pend := put s.pend k none }
        else s
      | none => s
  | .write key r =>
    { s with recs := put s.recs key r, wt := put s.wt key s.now,
             wakes := s.wakes ++ (wakeRuns g s key).map fun k => (k, (s.waits k).bind fun w => r.bind (judge w.u)) }
  | .tick d => { s with now := s.now + d }
  | .claim k =>
    match s.waits k with
    | some w => { s with snap := put s.snap k (some (s.recs w.key, s.now)) }
    | none => s
  | .settle k => settle g s k false
  | .poll k =>
    match s.waits k with
    | some w =>
      match s.poll (pk g k w.run) with
      | some d => if d ≤ s.now then endRow g (settle g s k true) k else s
      | none => s
    | none => s
  | .send k =>
    match s.waits k with
    | some w => if w.st = .matched ∧ k ∉ s.sent then { s with sent := s.sent ++ [k] } else s
    | none => s
  | .activate v => { s with active := s.active ++ [v] }
  | .retire v => { s with active := s.active.filter (· ≠ v) }

def exec (g : Eng) (h : List Tx) : Store := h.foldl (step g) init

def stOf (s : Store) (k : ℕ) : Option St := (s.waits k).map (·.st)

theorem exec_append (g : Eng) (h₁ h₂ : List Tx) : exec g (h₁ ++ h₂) = h₂.foldl (step g) (exec g h₁) := by
  simp [exec, List.foldl_append]

theorem exec_snoc (g : Eng) (h : List Tx) (t : Tx) : exec g (h ++ [t]) = step g (exec g h) t := by
  simp [exec_append]

theorem foldl_inv (g : Eng) (P : Store → Prop) (hs : ∀ s t, P s → P (step g s t)) :
    ∀ (h : List Tx) (s : Store), P s → P (h.foldl (step g) s)
  | [], _, hp => hp
  | t :: h, s, hp => foldl_inv g P hs h _ (hs s t hp)

theorem exec_inv (g : Eng) (P : Store → Prop) (h0 : P init) (hs : ∀ s t, P s → P (step g s t)) (h : List Tx) :
    P (exec g h) :=
  foldl_inv g P hs h init h0

/-! ## The settle and the registration, case by case -/

theorem decSt_matched {w : Wait} {rd : Option R} {t : ℕ} {hit : Bool} (h : decSt w rd t hit = .matched) :
    rd.isSome ∧ hit = true := by
  unfold decSt at h; split at h
  · cases h
  · split_ifs at h with h1 <;> simp_all

theorem decSt_timeout {w : Wait} {rd : Option R} {t : ℕ} {hit : Bool} (h : decSt w rd t hit = .timeout) :
    rd.isSome ∧ hit = false ∧ w.dl ≤ t := by
  unfold decSt at h; split at h
  · cases h
  · split_ifs at h with h1 h2 <;> simp_all

theorem decSt_waiting {w : Wait} {rd : Option R} {t : ℕ} {hit : Bool} (h : decSt w rd t hit = .waiting) :
    rd.isSome ∧ hit = false ∧ t < w.dl := by
  unfold decSt at h; split at h
  · cases h
  · split_ifs at h with h1 h2 <;> simp_all

theorem decSt_of {w : Wait} {r : R} {t : ℕ} {hit : Bool} (hh : hit = false) (ht : t < w.dl) :
    decSt w (some r) t hit = .waiting := by
  simp [decSt, hh, Nat.not_le.2 ht]

theorem stays_iff (x : St) (rp : Bool) : stays x rp = true ↔ x = .waiting ∧ rp = false := by
  cases x <;> cases rp <;> simp [stays]

theorem decideW_stay (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool)
    (h : stays (decSt w rd t hit) rp = true) : decideW g s k w rd t hit rp = s := by
  simp [decideW, h]

/-- Under z0's switches the settle reads the record and the clock in its own transaction, and judges `until` there. -/
theorem settle_sound (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) :
    settle g s k rp = match s.waits k with
      | some w => if w.st = .waiting then decideW g s k w (s.recs w.key) s.now (stored s w == some true) rp else s
      | none => s := by
  simp only [settle, readOf, hitOf, hg.live, hg.level, hg.cond, hg.own, Bool.true_or, Bool.true_eq_false, or_false,
    ↓reduceIte]
  rfl

/-- A delivery of a poll row: nothing, or the settle followed by the end of a finished wait's row. -/
theorem poll_cases (g : Eng) (s : Store) (k : ℕ) :
    step g s (.poll k) = s ∨ step g s (.poll k) = endRow g (settle g s k true) k := by
  simp only [step]
  split
  · split
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- Under z0's switches a delivery of the wait's row is due exactly when its wait has a row at or before now. -/
theorem poll_step (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) :
    (∃ w d, s.waits k = some w ∧ s.poll k = some d ∧ d ≤ s.now ∧
      step g s (.poll k) = endRow g (settle g s k true) k) ∨
    (step g s (.poll k) = s ∧ ∀ w d, s.waits k = some w → s.poll k = some d → s.now < d) := by
  cases hw : s.waits k with
  | none => exact Or.inr ⟨by simp [step, hw], fun _ _ h => by cases h⟩
  | some w =>
    cases hd : s.poll k with
    | none => exact Or.inr ⟨by simp [step, hw, pk_sound hg, hd], fun _ _ _ h => by cases h⟩
    | some d =>
      by_cases hle : d ≤ s.now
      · exact Or.inl ⟨w, d, rfl, rfl, hle, by simp [step, hw, pk_sound hg, hd, hle]⟩
      · refine Or.inr ⟨by simp [step, hw, pk_sound hg, hd, hle], fun _ _ _ h => ?_⟩
        cases h; omega

/-- An invariant that does not read the poll rows and holds after a settle holds after a poll's delivery. -/
theorem poll_inv (g : Eng) (P : Store → Prop) (hp : ∀ s p, P s → P { s with poll := p }) (s : Store) (k : ℕ)
    (hs : P s) (hset : P (settle g s k true)) : P (step g s (.poll k)) := by
  rcases poll_cases g s k with h | h <;> rw [h]
  · exact hs
  · unfold endRow; exact hp _ _ hset

/-! ## How one transaction may change one wait -/

/-- Not at all; from none (a registration); or a waiting row gets a new status or `seen`, its other fields kept. -/
def Moves (o o' : Option Wait) : Prop :=
  o' = o ∨ o = none ∨ ∃ w w', o = some w ∧ w.st = .waiting ∧ o' = some w' ∧
    w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl

theorem decideW_waits (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool) (j : ℕ) :
    (decideW g s k w rd t hit rp).waits j = s.waits j ∨
      ∃ w', (decideW g s k w rd t hit rp).waits j = some w' ∧ j = k ∧
        w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl := by
  by_cases h1 : stays (decSt w rd t hit) rp = true
  · rw [decideW_stay g s k w rd t hit rp h1]; exact Or.inl rfl
  · by_cases hj : j = k
    · subst hj
      right
      refine ⟨if decSt w rd t hit = .waiting then { w with seen := t } else { w with st := decSt w rd t hit },
        by simp [decideW, h1], rfl, ?_⟩
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · left; simp [decideW, h1, hj]

theorem settle_moves (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (j : ℕ) :
    Moves (s.waits j) ((settle g s k rp).waits j) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · rcases decideW_waits g s k w _ _ _ rp j with h | ⟨w', h, rfl, h1, h2, h3, h4, h5⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨w, w', hw, hs, h, h1, h2, h3, h4, h5⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem regW_waits_ne (g : Eng) (s : Store) (k run ver key : ℕ) (u : U) (tmo j : ℕ) (hj : j ≠ k) :
    (regW g s k run ver key u tmo).waits j = s.waits j := by
  unfold regW; split_ifs <;> simp [hj]

theorem step_moves (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (j : ℕ) :
    Moves (s.waits j) ((step g s t).waits j) := by
  cases t with
  | reg k run ver key u tmo =>
    by_cases hj : j = k
    · subst hj
      by_cases h0 : regOk g s j tmo = true
      · right; left; simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h0; exact h0.1.1.1
      · left; simp [step, regW, h0]
    · left; exact regW_waits_ne g s k run ver key u tmo j hj
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact Or.inl rfl
  | write key r => exact Or.inl rfl
  | tick d => exact Or.inl rfl
  | claim k => simp only [step]; split <;> exact Or.inl rfl
  | settle k => exact settle_moves g hg s k false j
  | poll k =>
    rcases poll_cases g s k with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact settle_moves g hg s k true j
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact Or.inl rfl
  | activate v => exact Or.inl rfl
  | retire v => exact Or.inl rfl

/-- Law (one_outcome, the row): "a later signal, a late timer and a resent event change nothing": once a wait is out of
`waiting`, no transaction changes its row. -/
theorem decided_stays (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (k : ℕ) (w : Wait) (hw : (exec g h₁).waits k = some w)
    (hd : w.st ≠ .waiting) : (exec g (h₁ ++ h₂)).waits k = some w := by
  rw [exec_append]
  generalize exec g h₁ = s at hw
  induction h₂ generalizing s with
  | nil => exact hw
  | cons t h ih =>
    apply ih
    rcases step_moves g hg s t k with h' | h' | ⟨w1, w', h1, h2, -⟩
    · rw [h', hw]
    · rw [hw] at h'; cases h'
    · rw [hw] at h1; cases h1; exact absurd h2 hd

/-- Law (deadline_bounded, part 2): no transaction moves a registered wait's version, record, `until`, registration time
or deadline. -/
theorem wait_fixed (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (k : ℕ) (w : Wait) (hw : (exec g h₁).waits k = some w) :
    ∃ w', (exec g (h₁ ++ h₂)).waits k = some w' ∧
      w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl := by
  rw [exec_append]
  generalize exec g h₁ = s at hw
  induction h₂ generalizing s w with
  | nil => exact ⟨w, hw, rfl, rfl, rfl, rfl, rfl⟩
  | cons t h ih =>
    rcases step_moves g hg s t k with h' | h' | ⟨w1, w', h1, -, h3, e1, e2, e3, e4, e5⟩
    · exact ih w _ (by rw [h', hw])
    · rw [hw] at h'; cases h'
    · rw [hw] at h1; cases h1
      obtain ⟨w'', h4, f1, f2, f3, f4, f5⟩ := ih w' _ h3
      exact ⟨w'', h4, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5⟩

/-! ## Exits: a wait leaves `waiting` at most once -/

def exitCount (o : Option Wait) : ℕ :=
  match o with
  | some w => if w.st = .waiting then 0 else 1
  | none => 0

def ExitsInv (s : Store) : Prop := ∀ k, s.exits.count k = exitCount (s.waits k)

theorem exits_decideW (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool)
    (hi : ExitsInv s) (hw : s.waits k = some w) (hs : w.st = .waiting) :
    ExitsInv (decideW g s k w rd t hit rp) := by
  intro j
  by_cases h1 : stays (decSt w rd t hit) rp = true
  · rw [decideW_stay g s k w rd t hit rp h1]; exact hi j
  · simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk
      have h0 := hi j
      rw [hw] at h0; simp only [exitCount, hs, ↓reduceIte] at h0
      split_ifs with hx <;> simp [exitCount, h0, hs, hx, List.count_append]
    · split_ifs <;> simp [hjk, hi j, List.count_append, List.count_cons, Ne.symm hjk]

theorem exits_settle (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (hi : ExitsInv s) :
    ExitsInv (settle g s k rp) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · exact exits_decideW g s k w _ _ _ rp hi hw hs
    · exact hi
  · exact hi

theorem exits_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : ExitsInv s) : ExitsInv (step g s t) := by
  cases t with
  | reg k run ver key u tmo =>
    intro j
    simp only [step, regW]
    by_cases h0 : regOk g s k tmo = true
    · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      have hn : s.waits k = none := by
        simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h0; exact h0.1.1.1
      by_cases hj : j = k
      · subst hj
        have h1 := hi j
        rw [hn] at h1; simp only [exitCount] at h1
        split_ifs with hx <;> simp [exitCount, h1, hx, List.count_append]
      · split_ifs <;> simp [hj, hi j, List.count_append, List.count_cons, Ne.symm hj]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi j
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact exits_settle g hg s k false hi
  | poll k => exact poll_inv g ExitsInv (fun _ _ h => h) s k hi (exits_settle g hg s k true hi)
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law (one_outcome): "at most one of matched/timeout": every wait leaves `waiting` at most once. With
`decided_stays`: the status it leaves with is final. -/
theorem one_outcome (g : Eng) (hg : Sound g) (h : List Tx) (k : ℕ) :
    (exec g h).exits.count k ≤ 1 ∧
      ∀ h₂ w, (exec g h).waits k = some w → w.st ≠ .waiting → (exec g (h ++ h₂)).waits k = some w := by
  have hi : ExitsInv (exec g h) := exec_inv g ExitsInv (fun _ => by simp [init, exitCount]) (exits_step g hg) h
  refine ⟨?_, fun h₂ w hw hd => decided_stays g hg h h₂ k w hw hd⟩
  rw [hi k]; unfold exitCount; split <;> (try split_ifs) <;> simp

/-! ## Case lemmas -/

theorem settle_cases (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) :
    ((∀ w, s.waits k = some w → w.st ≠ .waiting) ∧ settle g s k rp = s) ∨
    ∃ w, s.waits k = some w ∧ w.st = .waiting ∧
      settle g s k rp = decideW g s k w (s.recs w.key) s.now (stored s w == some true) rp := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · exact Or.inr ⟨w, hw, hs, rfl⟩
    · exact Or.inl ⟨fun w' hw' => by rw [hw] at hw'; cases hw'; exact hs, rfl⟩
  · exact Or.inl ⟨fun w' hw' => by simp_all, rfl⟩

theorem decideW_sent (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool) :
    (decideW g s k w rd t hit rp).sent = s.sent ∧ (decideW g s k w rd t hit rp).ids = s.ids ∧
      (decideW g s k w rd t hit rp).pend = s.pend ∧ (decideW g s k w rd t hit rp).now = s.now ∧
      (decideW g s k w rd t hit rp).recs = s.recs ∧ (decideW g s k w rd t hit rp).wt = s.wt := by
  unfold decideW; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem settle_waits_ne (g : Eng) (hg : Sound g) (s : Store) (k j : ℕ) (rp : Bool) (hj : j ≠ k) :
    (settle g s k rp).waits j = s.waits j := by
  rcases settle_cases g hg s k rp with ⟨-, h⟩ | ⟨w, -, -, h⟩
  · rw [h]
  · rw [h]
    rcases decideW_waits g s k w _ _ _ rp j with h' | ⟨_, -, hjk, -⟩
    · exact h'
    · exact absurd hjk hj

theorem regSt_matched {s : Store} {key : ℕ} {u : U} (h : regSt s key u = .matched) :
    (s.recs key).bind (judge u) = some true := by
  unfold regSt at h; split at h
  · cases h
  · rename_i r hr; split_ifs at h with h1; simp [hr, h1]

theorem regSt_waiting {s : Store} {key : ℕ} {u : U} (h : regSt s key u = .waiting) :
    (s.recs key).bind (judge u) ≠ some true := by
  unfold regSt at h; split at h
  · cases h
  · rename_i r hr; split_ifs at h with h1; simp [hr, h1]

theorem regSt_ne_timeout (s : Store) (key : ℕ) (u : U) : regSt s key u ≠ .timeout := by
  unfold regSt; split
  · simp
  · split_ifs <;> simp

theorem regOk_none {g : Eng} {s : Store} {k tmo : ℕ} (h : regOk g s k tmo = true) : s.waits k = none := by
  simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1

/-! ## ids: every row is listed (the write's `Match` reads them all) -/

def IdsInv (s : Store) : Prop := (∀ k w, s.waits k = some w → k ∈ s.ids) ∧ ∀ k, s.pend k = none

theorem ids_settle (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (hi : IdsInv s) :
    IdsInv (settle g s k rp) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · obtain ⟨-, hids, hp, -⟩ := decideW_sent g s k w (s.recs w.key) s.now (stored s w == some true) rp
      refine ⟨fun j w' hw' => ?_, by rw [hp]; exact hi.2⟩
      rw [hids]
      rcases decideW_waits g s k w _ _ _ rp j with h | ⟨w'', -, rfl, -⟩
      · rw [h] at hw'; exact hi.1 j w' hw'
      · exact hi.1 _ w hw
    · exact hi
  · exact hi

theorem ids_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : IdsInv s) : IdsInv (step g s t) := by
  cases t with
  | reg k run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s k tmo = true
    · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨fun j w hw => ?_, hi.2⟩
      by_cases hj : j = k
      · subst hj; simp
      · simp only [put_ne _ _ hj] at hw; exact List.mem_append_left _ (hi.1 j w hw)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact ids_settle g hg s k false hi
  | poll k => exact poll_inv g IdsInv (fun _ _ h => h) s k hi (ids_settle g hg s k true hi)
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

theorem ids_inv (g : Eng) (hg : Sound g) (h : List Tx) : IdsInv (exec g h) :=
  exec_inv g IdsInv ⟨fun _ _ h => by simp [init] at h, fun _ => rfl⟩ (ids_step g hg) h

/-! ## wake_sound -/

def WSInv (s : Store) : Prop :=
  (∀ k w, s.waits k = some w → w.st = .matched → (k, some true) ∈ s.mlog) ∧
  (∀ x ∈ s.mlog, x.2 = some true) ∧
  (∀ k ∈ s.sent, ∃ w, s.waits k = some w ∧ w.st = .matched) ∧ s.sent.Nodup

theorem ws_decideW (g : Eng) (s : Store) (k : ℕ) (w : Wait) (rp : Bool) (hi : WSInv s)
    (hw : s.waits k = some w) (hs : w.st = .waiting) :
    WSInv (decideW g s k w (s.recs w.key) s.now (stored s w == some true) rp) := by
  by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
  · rw [decideW_stay g s k w _ _ _ rp h1]; exact hi
  · obtain ⟨hm, hl, hsent, hnd⟩ := hi
    simp only [WSInv, decideW, h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun j w' hw' hm' => ?_, fun x hx => ?_, fun j hj => ?_, hnd⟩
    · by_cases hj : j = k
      · subst hj
        simp only [put_self, Option.some.injEq] at hw'
        subst hw'
        split_ifs at hm' with hx
        · simp [hs] at hm'
        · simp only at hm'
          have hh := (decSt_matched hm').2
          simp only [beq_iff_eq] at hh
          rw [if_pos hm']; simp [hh]
      · simp only [put_ne _ _ hj] at hw'
        have := hm j w' hw' hm'
        split_ifs <;> simp [this]
    · split_ifs at hx with hxm
      · rcases List.mem_append.1 hx with hx | hx
        · exact hl x hx
        · simp only [List.mem_singleton] at hx; subst hx
          have hh := (decSt_matched hxm).2
          simpa using hh
      · exact hl x hx
    · obtain ⟨w', hw', hm'⟩ := hsent j hj
      refine ⟨w', ?_, hm'⟩
      by_cases hjr : j = k
      · subst hjr; rw [hw] at hw'; cases hw'; rw [hs] at hm'; cases hm'
      · simp [hjr, hw']

theorem ws_settle (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (hi : WSInv s) :
    WSInv (settle g s k rp) := by
  rcases settle_cases g hg s k rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]; exact ws_decideW g s k w rp hi hw hs

theorem ws_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : WSInv s) : WSInv (step g s t) := by
  cases t with
  | reg k run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s k tmo = true
    · have hn := regOk_none h0
      obtain ⟨hm, hl, hsent, hnd⟩ := hi
      simp only [WSInv, h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨fun j w hw hmj => ?_, fun x hx => ?_, fun j hj => ?_, hnd⟩
      · by_cases hj : j = k
        · subst hj
          simp only [put_self, Option.some.injEq] at hw; subst hw
          simp only at hmj
          simp [hmj, regSt_matched hmj]
        · simp only [put_ne _ _ hj] at hw
          have := hm j w hw hmj
          split_ifs <;> simp [this]
      · split_ifs at hx with hxm
        · rcases List.mem_append.1 hx with hx | hx
          · exact hl x hx
          · simp only [List.mem_singleton] at hx; subst hx; exact regSt_matched hxm
        · exact hl x hx
      · obtain ⟨w', hw', hm'⟩ := hsent j hj
        have hj' : j ≠ k := fun e => by subst e; rw [hn] at hw'; cases hw'
        exact ⟨w', by simp [hj', hw'], hm'⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact ws_settle g hg s k false hi
  | poll k => exact poll_inv g WSInv (fun _ _ h => h) s k hi (ws_settle g hg s k true hi)
  | send k =>
    simp only [step]
    split
    · rename_i w hw
      split_ifs with hc
      · obtain ⟨hm, hl, hsent, hnd⟩ := hi
        refine ⟨hm, hl, fun j hj => ?_, ?_⟩
        · rcases List.mem_append.1 hj with hj | hj
          · exact hsent j hj
          · simp only [List.mem_singleton] at hj; subst hj; exact ⟨w, hw, hc.1⟩
        · exact (List.perm_append_singleton k s.sent).nodup_iff.2 (List.Nodup.cons hc.2 hnd)
      · exact hi
    · exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "a step is sent only after a settle whose own read made `until` TRUE": every wait whose next step was sent has
a `matched` written by a transaction in which `until` on the record as stored there was TRUE, every `matched` was so
written, and the step is sent at most once. -/
theorem wake_sound (g : Eng) (hg : Sound g) (h : List Tx) :
    (∀ k ∈ (exec g h).sent, (k, some true) ∈ (exec g h).mlog) ∧ (∀ x ∈ (exec g h).mlog, x.2 = some true) ∧
      (exec g h).sent.Nodup := by
  obtain ⟨hm, hl, hsent, hnd⟩ :=
    exec_inv g WSInv ⟨fun _ _ h => by simp [init] at h, by simp [init], by simp [init], by simp [init]⟩ (ws_step g hg) h
  refine ⟨fun k hr => ?_, hl, hnd⟩
  obtain ⟨w, hw, hmw⟩ := hsent k hr
  exact hm k w hw hmw

/-! ## timeout_only_if_not_true -/

def TLInv (s : Store) : Prop :=
  (∀ x ∈ s.tlog, x.2.1 ≠ some true ∧ x.2.2 = true) ∧
  ∀ k w, s.waits k = some w → w.st = .timeout → ∃ j b, (k, j, b) ∈ s.tlog

theorem tl_settle (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (hi : TLInv s) :
    TLInv (settle g s k rp) := by
  rcases settle_cases g hg s k rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]
    by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
    · rw [decideW_stay g s k w _ _ _ rp h1]; exact hi
    · obtain ⟨hl, ht⟩ := hi
      simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => ?_, fun j w' hw' ht' => ?_⟩
      · try dsimp only at hx
        split_ifs at hx with hxt
        · rcases List.mem_append.1 hx with hx | hx
          · exact hl x hx
          · simp only [List.mem_singleton] at hx; subst hx
            obtain ⟨-, hh, hd⟩ := decSt_timeout hxt
            simp only [beq_eq_false_iff_ne, ne_eq] at hh
            exact ⟨hh, by simpa using hd⟩
        · exact hl x hx
      · try dsimp only at hw'
        by_cases hj : j = k
        · subst hj
          simp only [put_self, Option.some.injEq] at hw'; subst hw'
          split_ifs at ht' with hx
          · simp [hs] at ht'
          · simp only at ht'
            exact ⟨stored s w, true, by
              have := decSt_timeout ht'
              simp [ht', this.2.2]⟩
        · simp only [put_ne _ _ hj] at hw'
          obtain ⟨j', b, hb⟩ := ht j w' hw' ht'
          exact ⟨j', b, by split_ifs <;> simp [hb]⟩

theorem tl_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : TLInv s) : TLInv (step g s t) := by
  cases t with
  | reg k run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s k tmo = true
    · simp only [TLInv, h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨hi.1, fun j w hw ht => ?_⟩
      by_cases hj : j = k
      · subst hj
        simp only [put_self, Option.some.injEq] at hw; subst hw
        exact absurd ht (regSt_ne_timeout s key u)
      · simp only [put_ne _ _ hj] at hw; exact hi.2 j w hw ht
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact tl_settle g hg s k false hi
  | poll k => exact poll_inv g TLInv (fun _ _ h => h) s k hi (tl_settle g hg s k true hi)
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "`timeout` is written only when `until` is really not true at that moment": every `timeout` was written by a transaction in
which `until` on the record as stored there was not TRUE and the deadline had passed on the database clock; every
timed-out wait has such a write. -/
theorem timeout_only_if_not_true (g : Eng) (hg : Sound g) (h : List Tx) :
    (∀ x ∈ (exec g h).tlog, x.2.1 ≠ some true ∧ x.2.2 = true) ∧
      ∀ k w, (exec g h).waits k = some w → w.st = .timeout → ∃ j b, (k, j, b) ∈ (exec g h).tlog :=
  exec_inv g TLInv ⟨by simp [init], fun _ _ h => by simp [init] at h⟩ (tl_step g hg) h

/-! ## deadline_bounded -/

def DLInv (g : Eng) (s : Store) : Prop := ∀ k w, s.waits k = some w → w.t0 < w.dl ∧ w.dl ≤ w.t0 + g.maxT

theorem dl_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : DLInv g s) : DLInv g (step g s t) := by
  have hset : ∀ k rp, DLInv g (settle g s k rp) := by
    intro k rp j w' hw'
    rw [settle_sound g hg] at hw'
    split at hw'
    · rename_i w hw
      split_ifs at hw' with hs
      · rcases decideW_waits g s k w _ _ _ rp j with h | ⟨w'', h, rfl, -, -, -, e4, e5⟩
        · rw [h] at hw'; exact hi j w' hw'
        · rw [h] at hw'; cases hw'; rw [e4, e5]; exact hi _ w hw
      · exact hi j w' hw'
    · exact hi j w' hw'
  cases t with
  | reg k run ver key u tmo =>
    intro j w hw
    by_cases hj : j = k
    · subst hj
      simp only [step, regW] at hw
      by_cases h0 : regOk g s j tmo = true
      · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false, put_self, Option.some.injEq] at hw
        subst hw
        simp only [regOk, Bool.and_eq_true, decide_eq_true_eq] at h0
        exact ⟨by simp; omega, by simp; omega⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hw; exact hi j w hw
    · rw [show (step g s (.reg k run ver key u tmo)).waits j = s.waits j from
        regW_waits_ne g s k run ver key u tmo j hj] at hw
      exact hi j w hw
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact hset k false
  | poll k => exact poll_inv g (DLInv g) (fun _ _ h => h) s k hi (hset k true)
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "every wait has a deadline, at most 90 days": every wait's deadline is after its registration and at most `maxT`
after it, so at most 90 days (129600 minutes) after it; with `wait_fixed`, no later transaction moves it. -/
theorem deadline_bounded (g : Eng) (hg : Sound g) (h : List Tx) (k : ℕ) (w : Wait)
    (hw : (exec g h).waits k = some w) : w.t0 < w.dl ∧ w.dl ≤ w.t0 + g.maxT ∧ w.dl ≤ w.t0 + 129600 := by
  have h1 := exec_inv g (DLInv g) (fun _ _ h => by simp [init] at h) (dl_step g hg) h k w hw
  exact ⟨h1.1, h1.2, le_trans h1.2 (Nat.add_le_add_left hg.bound _)⟩

/-! ## The wait's own poll row: due at `min(deadline, last look + P)`, a lost wake costs at most `P` -/

/-- Every waiting wait has its own row, due exactly at `min(deadline, last look + P)`, its last look at or after its
registration and not after now; a record last written before that look is not TRUE. -/
def FPInv (g : Eng) (s : Store) : Prop := ∀ k w, s.waits k = some w → w.st = .waiting →
  w.t0 ≤ w.seen ∧ w.seen ≤ s.now ∧ s.poll k = some (min w.dl (w.seen + g.P)) ∧
    (s.wt w.key < w.seen → stored s w ≠ some true)

theorem fp_settle (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (rp : Bool) (hi : FPInv g s) :
    FPInv g (settle g s k rp) := by
  rcases settle_cases g hg s k rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]
    by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
    · rw [decideW_stay g s k w _ _ _ rp h1]; exact hi
    · simp only [FPInv, decideW, h1, Bool.false_eq_true, ↓reduceIte, pk_sound hg]
      intro j w' hw' hs'
      by_cases hj : j = k
      · subst hj
        simp only [put_self, Option.some.injEq] at hw'; subst hw'
        by_cases hx : decSt w (s.recs w.key) s.now (stored s w == some true) = .waiting
        · simp only [hx, ↓reduceIte, put_self] at hs' ⊢
          obtain ⟨-, hh, -⟩ := decSt_waiting hx
          simp only [beq_eq_false_iff_ne, ne_eq] at hh
          obtain ⟨h0, h0', -⟩ := hi j w hw hs
          exact ⟨le_trans h0 h0', le_rfl, trivial, fun _ => by simpa [stored] using hh⟩
        · simp only [hx, ↓reduceIte] at hs'
      · simp only [put_ne _ _ hj] at hw'
        obtain ⟨h0, h1', h2', h4'⟩ := hi j w' hw' hs'
        refine ⟨h0, h1', ?_, h4'⟩
        split_ifs <;> simp [hj, h2']

theorem fp_endRow (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (hi : FPInv g s) : FPInv g (endRow g s k) := by
  intro j w hw hs
  change s.waits j = some w at hw
  obtain ⟨h0, h1, h2, h3⟩ := hi j w hw hs
  refine ⟨h0, h1, ?_, h3⟩
  unfold endRow
  cases hwk : s.waits k with
  | none => exact h2
  | some w0 =>
    dsimp only
    by_cases hs0 : w0.st = .waiting
    · simp only [hs0, ↓reduceIte]; exact h2
    · simp only [hs0, ↓reduceIte, pk_sound hg]
      by_cases hj : j = k
      · subst hj; rw [hw] at hwk; cases hwk; exact absurd hs hs0
      · rw [put_ne _ _ hj]; exact h2

theorem fp_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : FPInv g s) : FPInv g (step g s t) := by
  cases t with
  | reg k run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s k tmo = true
    · simp only [FPInv, h0, ↓reduceIte, hg.one, hg.perWait, pk_sound hg, Bool.true_eq_false, and_false, true_or,
        and_true]
      intro j w hw hs
      by_cases hj : j = k
      · subst hj
        simp only [put_self, Option.some.injEq] at hw; subst hw
        simp only at hs
        exact ⟨le_rfl, le_rfl, by simp [hs], fun _ => regSt_waiting hs⟩
      · simp only [put_ne _ _ hj] at hw
        obtain ⟨a, b, c, d⟩ := hi j w hw hs
        refine ⟨a, b, ?_, d⟩
        split_ifs <;> simp [hj, c]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins k => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r =>
    intro j w hw hs
    obtain ⟨a, b, c, d⟩ := hi j w hw hs
    refine ⟨a, b, c, fun hlt => ?_⟩
    by_cases hk : w.key = key
    · simp only [step, hk, put_self] at hlt; omega
    · simpa [step, stored, hk] using d (by simpa [step, hk] using hlt)
  | tick n =>
    intro j w hw hs
    obtain ⟨a, b, c, d⟩ := hi j w hw hs
    exact ⟨a, by simp only [step]; omega, c, d⟩
  | claim k => simp only [step]; split <;> exact hi
  | settle k => exact fp_settle g hg s k false hi
  | poll k =>
    rcases poll_cases g s k with h | h <;> rw [h]
    · exact hi
    · exact fp_endRow g hg _ k (fp_settle g hg s k true hi)
  | send k => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

theorem fp_inv (g : Eng) (hg : Sound g) (h : List Tx) : FPInv g (exec g h) :=
  exec_inv g (FPInv g) (fun _ _ h => by simp [init] at h) (fp_step g hg) h

/-- Law: "every waiting run keeps its outbox row due at `min(deadline, now + P)`": in any history, every
waiting wait has its own row, due at `min(deadline, last look + P)`; its last look is at or after its registration and
not after now. -/
theorem own_row_due (g : Eng) (hg : Sound g) (h : List Tx) (k : ℕ) (w : Wait) (hw : (exec g h).waits k = some w)
    (hs : w.st = .waiting) :
    (exec g h).poll k = some (min w.dl (w.seen + g.P)) ∧ w.t0 ≤ w.seen ∧ w.seen ≤ (exec g h).now := by
  obtain ⟨a, b, c, -⟩ := fp_inv g hg h k w hw hs
  exact ⟨c, a, b⟩

/-- A transaction other than the delivery of the wait's own row never moves its last look: a wait waiting after it was
waiting before it, with the same `seen`. -/
theorem step_seen (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (k : ℕ) (ht : t ≠ .poll k) (w : Wait)
    (hw : s.waits k = some w) :
    ∃ w', (step g s t).waits k = some w' ∧ (w'.st = .waiting → w.st = .waiting ∧ w'.seen = w.seen) := by
  have same : ∀ s' : Store, s'.waits k = s.waits k →
      ∃ w', s'.waits k = some w' ∧ (w'.st = .waiting → w.st = .waiting ∧ w'.seen = w.seen) :=
    fun s' he => ⟨w, by rw [he, hw], fun h => ⟨h, rfl⟩⟩
  have hset : ∀ k' rp, (k' = k → rp = false) →
      ∃ w', (settle g s k' rp).waits k = some w' ∧ (w'.st = .waiting → w.st = .waiting ∧ w'.seen = w.seen) := by
    intro k' rp hrp
    by_cases hk : k = k'
    · subst hk
      have hr := hrp rfl; subst hr
      rcases settle_cases g hg s k false with ⟨-, h⟩ | ⟨w0, hw0, -, h⟩
      · exact same _ (by rw [h])
      · rw [hw] at hw0; cases hw0
        rw [h]
        by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) false = true
        · rw [decideW_stay g s k w _ _ _ false h1]; exact same _ rfl
        · have hx : decSt w (s.recs w.key) s.now (stored s w == some true) ≠ .waiting := by
            intro hx; simp [stays, hx] at h1
          exact ⟨{ w with st := decSt w (s.recs w.key) s.now (stored s w == some true) },
            by simp [decideW, h1, hx], fun h' => absurd h' hx⟩
    · exact same _ (settle_waits_ne g hg s k' k rp hk)
  cases t with
  | reg k' run ver key u tmo =>
    by_cases hk : k = k'
    · subst hk
      have h0 : regOk g s k tmo = false := by simp [regOk, hw]
      exact same _ (by simp [step, regW, h0])
    · exact same _ (regW_waits_ne g s k' run ver key u tmo k hk)
  | ins k' => exact same _ (by simp [step, hg.one])
  | write key r => exact same _ rfl
  | tick d => exact same _ rfl
  | claim k' => exact same _ (by simp only [step]; split <;> rfl)
  | settle k' => exact hset k' false (fun _ => rfl)
  | poll k' =>
    have hk : k' ≠ k := fun e => ht (by rw [e])
    rcases poll_cases g s k' with h | h <;> rw [h]
    · exact same _ rfl
    · exact hset k' true (fun e => absurd e hk)
  | send k' => exact same _ (by simp only [step]; split <;> (try split_ifs) <;> rfl)
  | activate v => exact same _ rfl
  | retire v => exact same _ rfl

/-- A delivery of a waiting wait's row looks at it: the wait leaves `waiting`, or its last look is now. -/
theorem settle_looks (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (w : Wait) (hw : s.waits k = some w)
    (hs : w.st = .waiting) :
    ∀ w', (settle g s k true).waits k = some w' → w'.st = .waiting → w'.seen = s.now := by
  intro w' hw' hs'
  rcases settle_cases g hg s k true with ⟨hn, -⟩ | ⟨w0, hw0, -, h⟩
  · exact absurd hs (hn w hw)
  · rw [hw] at hw0; cases hw0
    rw [h] at hw'
    have h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) true = false := by simp [stays]
    simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte, put_self, Option.some.injEq] at hw'
    subst hw'
    split_ifs at hs' ⊢ with hx
    · rfl
    · exact absurd hs' hx

/-- Law: "each wait registered in its own create's transaction with its own poll row keyed by (run, node,
try)": a wait `k` registered at `t0` with timeout `tmo`, still waiting after any history `h₂` that delivers none of its
own row, has its row due at exactly `min(t0 + tmo, t0 + P)`: `min(deadline, registration + P)`. `h₂` is any: the other
waits of its run register, settle, time out and have their rows delivered, records are written, wakes delivered (a
wake's settle of `k` itself included). A delivery of its row at or after that instant looks at it: it leaves `waiting`,
or its last look is that delivery (then `own_row_due` and `leaves_waiting_by_deadline_plus_P` go on). -/
theorem polled_by_own_registration (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (k run ver key : ℕ) (u : U) (tmo : ℕ)
    (hn : (exec g h₁).waits k = none) (ht : 0 < tmo) (hm : tmo ≤ g.maxT) (hp : ∀ t ∈ h₂, t ≠ .poll k) (w : Wait)
    (hw : (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).waits k = some w) (hs : w.st = .waiting) :
    w.t0 = (exec g h₁).now ∧ w.dl = (exec g h₁).now + tmo ∧ w.seen = (exec g h₁).now ∧
      (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).poll k =
        some (min ((exec g h₁).now + tmo) ((exec g h₁).now + g.P)) ∧
      (min ((exec g h₁).now + tmo) ((exec g h₁).now + g.P) ≤ (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).now →
        ∀ w', (step g (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)) (.poll k)).waits k = some w' →
          w'.st = .waiting → w'.seen = (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).now) := by
  have hpend := (ids_inv g hg h₁).2 k
  have h0 : regOk g (exec g h₁) k tmo = true := by simp [regOk, hn, hpend, ht, hm]
  have hreg : (exec g (h₁ ++ [.reg k run ver key u tmo])).waits k =
      some ⟨run, ver, key, u, (exec g h₁).now, (exec g h₁).now + tmo, (exec g h₁).now, regSt (exec g h₁) key u⟩ := by
    rw [exec_snoc]; simp [step, regW, h0, hg.one]
  have he : h₁ ++ Tx.reg k run ver key u tmo :: h₂ = (h₁ ++ [.reg k run ver key u tmo]) ++ h₂ := by simp
  rw [he] at hw ⊢
  -- the last look stays the registration's while no delivery of the wait's own row comes
  have hseen : ∀ (h : List Tx) (s : Store) (w0 : Wait), (∀ t ∈ h, t ≠ .poll k) → s.waits k = some w0 →
      (w0.st = .waiting → w0.seen = (exec g h₁).now) →
      ∃ w', (h.foldl (step g) s).waits k = some w' ∧ (w'.st = .waiting → w'.seen = (exec g h₁).now) := by
    intro h
    induction h with
    | nil => exact fun s w0 _ hw0 hs0 => ⟨w0, hw0, hs0⟩
    | cons t h ih =>
      intro s w0 hp' hw0 hs0
      obtain ⟨w1, hw1, hs1⟩ := step_seen g hg s t k (hp' t (List.mem_cons_self ..)) w0 hw0
      exact ih _ w1 (fun t' ht' => hp' t' (List.mem_cons_of_mem _ ht')) hw1
        (fun h' => by obtain ⟨a, b⟩ := hs1 h'; rw [b]; exact hs0 a)
  obtain ⟨w1, hw1, hs1⟩ := hseen h₂ _ _ hp hreg (fun _ => rfl)
  rw [← exec_append, hw] at hw1
  have e1 : w = w1 := Option.some.inj hw1
  have hsn : w.seen = (exec g h₁).now := by rw [e1]; exact hs1 (by rw [← e1]; exact hs)
  obtain ⟨w2, hw2, -, -, -, e4, e5⟩ := wait_fixed g hg _ h₂ k _ hreg
  have e2 : w = w2 := Option.some.inj (hw.symm.trans hw2)
  have ht0 : w.t0 = (exec g h₁).now := by rw [e2]; exact e4
  have hdl : w.dl = (exec g h₁).now + tmo := by rw [e2]; exact e5
  obtain ⟨-, -, hrow, -⟩ := fp_inv g hg _ k w hw hs
  refine ⟨ht0, hdl, hsn, by rw [hrow, hdl, hsn], fun hle w' hw' hs' => ?_⟩
  rcases poll_step g hg (exec g ((h₁ ++ [.reg k run ver key u tmo]) ++ h₂)) k with
    ⟨_, d, -, hd, -, hst⟩ | ⟨-, hnd⟩
  · rw [hst] at hw'
    exact settle_looks g hg _ k w hw hs w' hw' hs'
  · have := hnd w _ hw hrow
    rw [hdl, hsn] at this
    omega

/-- Law: "a lost wake only delays by at most P", with every wake row lost (the history `h` is any, a delivered
wake row or none) and the wait's row delivered: right after that delivery a wait still waiting is before its
deadline (so a delivery at or after the deadline has moved it out of `waiting`), its last live judgement is less than
`P` old, and so a record that judges `until` TRUE and was last written `P` or more before has been matched. -/
theorem leaves_waiting_by_deadline_plus_P (g : Eng) (hg : Sound g) (hP : 0 < g.P) (h : List Tx) (k : ℕ) (w : Wait)
    (hw : (exec g (h ++ [.poll k])).waits k = some w) (hs : w.st = .waiting) :
    (exec g (h ++ [.poll k])).now < w.dl ∧ (exec g (h ++ [.poll k])).now < w.seen + g.P ∧
      ((exec g (h ++ [.poll k])).wt w.key + g.P ≤ (exec g (h ++ [.poll k])).now →
        stored (exec g (h ++ [.poll k])) w ≠ some true) := by
  have hfp' := fp_inv g hg (h ++ [.poll k]) k w hw hs
  have key : (exec g (h ++ [.poll k])).now < w.dl ∧ (exec g (h ++ [.poll k])).now < w.seen + g.P := by
    rw [exec_snoc] at hw ⊢
    have hfp := fp_inv g hg h
    generalize exec g h = s at hw hfp
    rcases poll_step g hg s k with ⟨_, _, -, -, -, he⟩ | ⟨he, hnd⟩
    · rw [he] at hw ⊢
      change (settle g s k true).waits k = some w at hw
      change (settle g s k true).now < w.dl ∧ (settle g s k true).now < w.seen + g.P
      rcases settle_cases g hg s k true with ⟨hn, he'⟩ | ⟨w0, hw0, hs0, he'⟩
      · rw [he'] at hw; exact absurd hs (hn w hw)
      · rw [he'] at hw ⊢
        rw [(decideW_sent g s k w0 _ _ _ true).2.2.2.1]
        have h1 : stays (decSt w0 (s.recs w0.key) s.now (stored s w0 == some true)) true = false := by
          simp [stays]
        simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte, put_self, Option.some.injEq] at hw
        subst hw
        split_ifs at hs ⊢ with hx
        · exact ⟨(decSt_waiting hx).2.2, by simp; omega⟩
        · simp at hs; exact absurd hs hx
    · rw [he] at hw ⊢
      obtain ⟨-, -, hd', -⟩ := hfp k w hw hs
      have := hnd w _ hw hd'
      exact ⟨lt_of_lt_of_le this (min_le_left _ _), lt_of_lt_of_le this (min_le_right _ _)⟩
  refine ⟨key.1, key.2, fun hle => hfp'.2.2.2 (by omega)⟩

/-! ## The row ends once the wait leaves `waiting` -/

theorem settle_poll (g : Eng) (hg : Sound g) (s : Store) (k j : ℕ) (rp : Bool) :
    (settle g s k rp).poll j = s.poll j ∨ (j = k ∧ ∃ w, s.waits k = some w ∧ w.st = .waiting) := by
  rcases settle_cases g hg s k rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · left; rw [h]
  · by_cases hj : j = k
    · exact Or.inr ⟨hj, w, hw, hs⟩
    · left; rw [h]; unfold decideW; split_ifs <;> simp [pk_sound hg, hj]

/-- One transaction and a finished wait: its row stays as it was or ends. -/
theorem row_after_exit (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (k : ℕ) (w : Wait) (hw : s.waits k = some w)
    (hs : w.st ≠ .waiting) : (step g s t).poll k = s.poll k ∨ (step g s t).poll k = none := by
  have hset : ∀ k' rp, (settle g s k' rp).poll k = s.poll k := by
    intro k' rp
    rcases settle_poll g hg s k' k rp with h | ⟨rfl, w', hw', hs'⟩
    · exact h
    · rw [hw] at hw'; cases hw'; exact absurd hs' hs
  cases t with
  | reg k' run ver key u tmo =>
    left
    by_cases hk : k = k'
    · subst hk
      have h0 : regOk g s k tmo = false := by simp [regOk, hw]
      simp [step, regW, h0]
    · simp only [step, regW]; split_ifs <;> simp [pk_sound hg, hk]
  | ins k' => left; simp [step, hg.one]
  | write key r => exact Or.inl rfl
  | tick d => exact Or.inl rfl
  | claim k' => left; simp only [step]; split <;> rfl
  | settle k' => exact Or.inl (hset k' false)
  | poll k' =>
    rcases poll_cases g s k' with h | h <;> rw [h]
    · exact Or.inl rfl
    · unfold endRow
      cases hwk : (settle g s k' true).waits k' with
      | none => exact Or.inl (hset k' true)
      | some w' =>
        dsimp only
        by_cases hs' : w'.st = .waiting
        · simp only [hs', ↓reduceIte]; exact Or.inl (hset k' true)
        · simp only [hs', ↓reduceIte, pk_sound hg]
          by_cases hk : k = k'
          · subst hk; exact Or.inr (by simp)
          · left; rw [put_ne _ _ hk]; exact hset k' true
  | send k' => left; simp only [step]; split <;> (try split_ifs) <;> rfl
  | activate v => exact Or.inl rfl
  | retire v => exact Or.inl rfl

/-- Law: "the row ends once the wait leaves `waiting`": once a wait has left `waiting`, no transaction moves its
row: after any history it is the row it had then, or ended (an ended row is never made again); and a delivery of it when
due ends it (the delivery returns no `RetryAt`). -/
theorem row_ends (g : Eng) (hg : Sound g) (h₁ : List Tx) (k : ℕ) (w : Wait) (hw : (exec g h₁).waits k = some w)
    (hs : w.st ≠ .waiting) :
    (∀ h₂, (exec g (h₁ ++ h₂)).poll k = (exec g h₁).poll k ∨ (exec g (h₁ ++ h₂)).poll k = none) ∧
      ∀ d, (exec g h₁).poll k = some d → d ≤ (exec g h₁).now → (exec g (h₁ ++ [.poll k])).poll k = none := by
  refine ⟨fun h₂ => ?_, fun d hd hle => ?_⟩
  · rw [exec_append]
    have : ∀ (h : List Tx) (s : Store), s.waits k = some w →
        (s.poll k = (exec g h₁).poll k ∨ s.poll k = none) →
        ((h.foldl (step g) s).poll k = (exec g h₁).poll k ∨ (h.foldl (step g) s).poll k = none) := by
      intro h
      induction h with
      | nil => exact fun _ _ hp => hp
      | cons t h ih =>
        intro s hws hp
        apply ih
        · rcases step_moves g hg s t k with h' | h' | ⟨w1, -, h1, h2, -⟩
          · rw [h', hws]
          · rw [hws] at h'; cases h'
          · rw [hws] at h1; cases h1; exact absurd h2 hs
        · rcases row_after_exit g hg s t k w hws hs with h' | h'
          · rw [h']; exact hp
          · exact Or.inr h'
    exact this h₂ _ hw (Or.inl rfl)
  · rw [exec_snoc]
    rcases poll_step g hg (exec g h₁) k with ⟨_, _, -, -, -, he⟩ | ⟨-, hnd⟩
    · rw [he]
      rcases settle_cases g hg (exec g h₁) k true with ⟨-, he'⟩ | ⟨w0, hw0, hs0, -⟩
      · rw [he']; simp [endRow, hw, hs, pk_sound hg]
      · rw [hw] at hw0; cases hw0; exact absurd hs0 hs
    · have := hnd w d hw hd; omega

/-! ## The write's wake, the registration's check -/

theorem mem_wakeRuns (g : Eng) (hr : g.route = true) (hf : g.fresh = true) (s : Store) (k key : ℕ) (w : Wait)
    (hi : k ∈ s.ids) (hw : s.waits k = some w) (hk : w.key = key) (hs : w.st = .waiting) :
    k ∈ wakeRuns g s key := by
  simp [wakeRuns, hi, hw, hk, hs, hr, hf]

/-- Law: "approved before the run reaches the wait: the run sees it at once; a concurrent write ... the retry sees
the other"; "every write of a record that has a `waiting` row leaves a new outbox row for the engine": the registration's own check matches a
record that judges `until` TRUE when the registration is serialized; and a write serialized after the registration
that makes `until` TRUE finds the wait already decided or itself leaves a NEW wake row for it (in the rows that write
appended, whatever wake rows the wait already had: control `dedupe_loses_wake`). -/
theorem no_lost_wake (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (k run ver key : ℕ) (u : U) (tmo : ℕ) (r : R)
    (hn : (exec g h₁).waits k = none) (ht : 0 < tmo) (hm : tmo ≤ g.maxT) (hr : judge u r = some true) :
    ((exec g h₁).recs key = some r → stOf (exec g (h₁ ++ [.reg k run ver key u tmo])) k = some .matched) ∧
    ∃ w, (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).waits k = some w ∧ w.key = key ∧ w.u = u ∧
      (w.st ≠ .waiting ∨
        (k, some true) ∈ (exec g (h₁ ++ .reg k run ver key u tmo :: h₂ ++ [.write key (some r)])).wakes.drop
          (exec g (h₁ ++ .reg k run ver key u tmo :: h₂)).wakes.length) := by
  have hp := (ids_inv g hg h₁).2 k
  have h0 : regOk g (exec g h₁) k tmo = true := by
    simp [regOk, hn, hp, ht, hm]
  have hreg : (exec g (h₁ ++ [.reg k run ver key u tmo])).waits k =
      some ⟨run, ver, key, u, (exec g h₁).now, (exec g h₁).now + tmo, (exec g h₁).now, regSt (exec g h₁) key u⟩ := by
    rw [exec_snoc]; simp [step, regW, h0, hg.one]
  refine ⟨fun hk => ?_, ?_⟩
  · rw [stOf, hreg]; simp [regSt, hk, hr]
  · obtain ⟨w, hw, -, hk, hu, -, -⟩ := wait_fixed g hg (h₁ ++ [.reg k run ver key u tmo]) h₂ k _ hreg
    have he : h₁ ++ Tx.reg k run ver key u tmo :: h₂ = (h₁ ++ [.reg k run ver key u tmo]) ++ h₂ := by simp
    rw [he]
    simp only at hk hu
    refine ⟨w, hw, hk, hu, ?_⟩
    by_cases hs : w.st = .waiting
    · right
      rw [exec_snoc]
      have hids := (ids_inv g hg ((h₁ ++ [.reg k run ver key u tmo]) ++ h₂)).1 k w hw
      have hmem := mem_wakeRuns g hg.route hg.fresh _ k key w hids hw hk hs
      simp only [step, List.drop_left, List.mem_map]
      have hw' : (exec g (h₁ ++ Tx.reg k run ver key u tmo :: h₂)).waits k = some w := by rw [he]; exact hw
      exact ⟨k, hmem, by simp [hw', hu, hr]⟩
    · exact Or.inl hs

/-! ## Level, not edge; undetermined keeps waiting -/

/-- Law: "approved, then withdrawn before the run wakes: the run does not go on. An event only says which record
changed; the record's stored state decides": a settle (a wake row or the poll row) whose read of the stored record does not make `until`
TRUE leaves a waiting wait waiting before its deadline, writes no `matched` and sends nothing, whatever writes came
before. -/
theorem level_not_edge (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (w : Wait) (hw : s.waits k = some w)
    (hs : w.st = .waiting) (hr : (s.recs w.key).isSome) (hn : stored s w ≠ some true) (hd : s.now < w.dl)
    (t : Tx) (ht : t = .settle k ∨ t = .poll k) :
    stOf (step g s t) k = some .waiting ∧ (step g s t).sent = s.sent ∧ (step g s t).mlog = s.mlog := by
  have hx : decSt w (s.recs w.key) s.now (stored s w == some true) = .waiting := by
    obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 hr
    rw [hr']; exact decSt_of (by simpa using hn) hd
  have hset : ∀ rp, stOf (settle g s k rp) k = some .waiting ∧ (settle g s k rp).sent = s.sent ∧
      (settle g s k rp).mlog = s.mlog := by
    intro rp
    rcases settle_cases g hg s k rp with ⟨hn', -⟩ | ⟨w0, hw0, hs0, he⟩
    · exact absurd hs (hn' w hw)
    · rw [hw] at hw0; cases hw0
      rw [he]
      by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
      · rw [decideW_stay g s k w _ _ _ rp h1]; exact ⟨by simp [stOf, hw, hs], rfl, rfl⟩
      · simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte]
        simp [hx, stOf, hs]
  rcases ht with rfl | rfl
  · exact hset false
  · rcases poll_cases g s k with h | h <;> rw [h]
    · exact ⟨by simp [stOf, hw, hs], rfl, rfl⟩
    · exact hset true

/-- Law: "an `until` that cannot be computed keeps waiting, the deadline ends it, nothing is sent":
on a stored record where `until` is undetermined, a settle before the deadline leaves the wait waiting and sends
nothing; a settle at or after the deadline writes `timeout`. -/
theorem undetermined_keeps_waiting (g : Eng) (hg : Sound g) (s : Store) (k : ℕ) (w : Wait) (r : R)
    (hw : s.waits k = some w) (hs : w.st = .waiting) (hr : s.recs w.key = some r) (hu : judge w.u r = none) :
    (∀ t, (t = .settle k ∨ t = .poll k) → s.now < w.dl →
      stOf (step g s t) k = some .waiting ∧ (step g s t).sent = s.sent) ∧
    (w.dl ≤ s.now → stOf (step g s (.settle k)) k = some .timeout) := by
  have hn : stored s w ≠ some true := by simp [stored, hr, hu]
  refine ⟨fun t ht hd => ?_, fun hd => ?_⟩
  · obtain ⟨h1, h2, -⟩ := level_not_edge g hg s k w hw hs (by simp [hr]) hn hd t ht
    exact ⟨h1, h2⟩
  · simp only [step]
    rcases settle_cases g hg s k false with ⟨hn', -⟩ | ⟨w0, hw0, hs0, he⟩
    · exact absurd hs (hn' w hw)
    · rw [hw] at hw0; cases hw0
      rw [he]
      have hx : decSt w (s.recs w.key) s.now (stored s w == some true) = .timeout := by
        simp [decSt, hr, stored, hu, hd]
      simp [decideW, stays, hx, stOf]

/-! ## A Secret field never steers a wait -/

/-- Two records equal outside the Secret fields `sec`. -/
def AgreeOff (sec : ℕ → Bool) (r r' : R) : Prop := ∀ f, sec f = false → r.v f = r'.v f ∧ r.s f = r'.s f

/-- `until` reads no Secret field: records equal outside them judge it the same. A hypothesis here; z0 makes it true at
publish: `until` is bound by `Conditions.bind`, which refuses a Secret field tested (`fieldOk`,
`Conditions.secret_never_steers`, control `Conditions.secret_field_steers`). -/
def Blind (sec : ℕ → Bool) (u : U) : Prop := ∀ r r', AgreeOff sec r r' → judge u r = judge u r'

/-- Law (an `until` reading a Secret field is refused at save): with `until` blind to the Secret fields, two
stores whose record `key` differs only in Secret fields give the same registration status and the same status after a
settle (a wake row's or the poll row's): a Secret value never steers whether a run continues, waits or times out. -/
theorem secret_never_steers_wait (g : Eng) (hg : Sound g) (sec : ℕ → Bool) (s : Store) (key : ℕ) (r r' : R)
    (hk : s.recs key = some r) (ha : AgreeOff sec r r') (k : ℕ) (rp : Bool) (u : U) (hu : Blind sec u)
    (hb : ∀ w, s.waits k = some w → Blind sec w.u) :
    regSt s key u = regSt { s with recs := put s.recs key (some r') } key u ∧
    stOf (settle g s k rp) k = stOf (settle g { s with recs := put s.recs key (some r') } k rp) k := by
  refine ⟨by simp [regSt, hk, hu r r' ha], ?_⟩
  rw [settle_sound g hg, settle_sound g hg]
  rcases hw : s.waits k with _ | w
  · simp [hw, stOf]
  · simp only
    by_cases hs : w.st = .waiting
    · simp only [hs, ↓reduceIte]
      have hst : stored s w = stored { s with recs := put s.recs key (some r') } w := by
        by_cases hkw : w.key = key
        · simp [stored, hkw, hk, hb w hw r r' ha]
        · simp [stored, hkw]
      have hd : decSt w (s.recs w.key) s.now (stored s w == some true) =
          decSt w ((put s.recs key (some r')) w.key) s.now
            (stored { s with recs := put s.recs key (some r') } w == some true) := by
        rw [← hst]
        by_cases hkw : w.key = key
        · simp [decSt, hkw, hk]
        · simp [hkw]
      simp only [stOf, decideW]
      rw [← hd]
      split_ifs <;> rfl
    · simp [hs, stOf, hw]

/-! ## Witnesses: the refund waiting for its approval (record 7, field 0: 1 pending, 2 approved) -/

def uA : U := .cmp .eq (.col 0) (.lit 2)
def recS (v : Option ℚ) : R := ⟨fun f => if f = 0 then v else none, fun _ => none⟩
def rP : R := recS (some 1)
def rA : R := recS (some 2)
/-- The status field NULL. -/
def rN : R := recS none
/-- The wait 0 of run 0, version 1, waits on record 7 until `status eq approved`, timeout 60 minutes. -/
def regA : Tx := .reg 0 0 1 7 uA 60

/-- Witness: "approved before the run reaches the wait: the run sees it at once" and pays once. -/
theorem approved_before_registering :
    stOf (exec z0 [.write 7 (some rA), regA, .send 0, .send 0]) 0 = some .matched ∧
      (exec z0 [.write 7 (some rA), regA, .send 0, .send 0]).sent = [0] := by decide +kernel

/-- Witness: approved while waiting: the write leaves a wake row, its settle matches, the step is sent once. -/
theorem wake_then_settle :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .send 0, .send 0]
    (exec z0 h).wakes = [(0, some true)] ∧ stOf (exec z0 h) 0 = some .matched ∧ (exec z0 h).sent = [0] ∧
      (exec z0 h).mlog = [(0, some true)] := by decide +kernel

/-- Witness (`leaves_waiting_by_deadline_plus_P`): the wake row of the approval is never delivered; the wait's poll row,
due at `min(60, 0 + 5)`, is delivered at 6: matched, sent. Without that delivery the run still waits. -/
theorem poll_catches_lost_wake :
    stOf (exec z0 [.write 7 (some rP), regA, .tick 1, .write 7 (some rA), .tick 5]) 0 = some .waiting ∧
      stOf (exec z0 [.write 7 (some rP), regA, .tick 1, .write 7 (some rA), .tick 5, .poll 0]) 0 = some .matched ∧
      (exec z0 [.write 7 (some rP), regA, .tick 1, .write 7 (some rA), .tick 5, .poll 0, .send 0]).sent = [0] := by
  decide +kernel

/-- Witness: never approved: the poll row at 59 keeps it waiting, at 60 (the deadline) it times out. -/
theorem timeout_at_deadline :
    stOf (exec z0 [.write 7 (some rP), regA, .tick 59, .poll 0]) 0 = some .waiting ∧
      stOf (exec z0 [.write 7 (some rP), regA, .tick 60, .poll 0]) 0 = some .timeout ∧
      (exec z0 [.write 7 (some rP), regA, .tick 60, .poll 0]).tlog = [(0, some false, true)] := by decide +kernel

/-- Witness: the status NULL: undetermined; the poll at 5 keeps it waiting, at 60 it times out. -/
theorem undetermined_waits_then_times_out :
    stOf (exec z0 [.write 7 (some rN), regA, .tick 5, .poll 0]) 0 = some .waiting ∧
      stOf (exec z0 [.write 7 (some rN), regA, .tick 5, .poll 0, .tick 55, .poll 0]) 0 = some .timeout ∧
      judge uA rN = none := by decide +kernel

/-- Witness (`one_outcome`): matched, then the timer, a revert, a redelivered wake and a second send change nothing. -/
theorem late_signals_change_nothing :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .tick 60, .poll 0, .write 7 (some rP),
      .settle 0, .send 0, .send 0]
    stOf (exec z0 h) 0 = some .matched ∧ (exec z0 h).exits = [0] ∧ (exec z0 h).sent = [0] ∧
      (exec z0 h).tlog = [] := by decide +kernel

/-- Witness (`deadline_bounded`): a timeout above 90 days is refused; 90 days is taken. -/
theorem timeout_over_bound_refused :
    stOf (exec z0 [.write 7 (some rP), .reg 0 0 1 7 uA 129601]) 0 = none ∧
      stOf (exec z0 [.write 7 (some rP), .reg 0 0 1 7 uA 129600]) 0 = some .waiting := by decide +kernel

/-- Witness (`polled_by_own_registration`, the acceptance case: "two waits of one run each time out at their own
deadline"): run 0 waits at once on record 7 (wait 10, timeout 7) and on record 8 (wait 11, registered at 1, timeout 2),
both pending. Wait 11's own row is due at `min(3, 6) = 3`: at 3 it times out and its row ends, while wait 10's row stays
due at 5 and wait 10 waits; its delivery at 5 looks and rewrites its row to `min(7, 10) = 7`, and at 7 wait 10 times
out. -/
theorem two_waits_own_deadlines :
    let h := [.write 7 (some rP), .write 8 (some rP), .reg 10 0 1 7 uA 7, .tick 1, .reg 11 0 1 8 uA 2, .tick 2,
      .poll 11, .poll 10]
    stOf (exec z0 h) 11 = some .timeout ∧ (exec z0 h).poll 11 = none ∧
      stOf (exec z0 h) 10 = some .waiting ∧ (exec z0 h).poll 10 = some 5 ∧ (exec z0 h).now = 3 ∧
      stOf (exec z0 (h ++ [.tick 2, .poll 10])) 10 = some .waiting ∧
      (exec z0 (h ++ [.tick 2, .poll 10])).poll 10 = some 7 ∧
      stOf (exec z0 (h ++ [.tick 2, .poll 10, .tick 2, .poll 10])) 10 = some .timeout ∧
      (exec z0 (h ++ [.tick 2, .poll 10, .tick 2, .poll 10])).tlog =
        [(11, some false, true), (10, some false, true)] := by
  decide +kernel

/-- Witness (`row_ends`): approved and matched by its wake row; the wait's own row stays due at 5, and its delivery at
5 ends it. -/
theorem row_ended_after_wake :
    (exec z0 [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .tick 5]).poll 0 = some 5 ∧
      (exec z0 [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .tick 5, .poll 0]).poll 0 = none ∧
      stOf (exec z0 [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .tick 5, .poll 0]) 0 = some .matched := by
  decide +kernel

/-! ## Controls -/

/-- Control (`no_lost_wake`, `one` off): "check before insert in two transactions": the check reads pending (FALSE), the
approval is written between the check and the insert, its `Match` finds no row: no wake row, the run waits on an
approved record. z0, same history: the write leaves the wake row. -/
theorem split_check_loses_wake :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .ins 0]
    judge uA rP = some false ∧ judge uA rA = some true ∧
      stOf (exec { one := false } h) 0 = some .waiting ∧ (exec { one := false } h).wakes = [] ∧
      (exec z0 h).wakes = [(0, some true)] := by decide +kernel

/-- Control (`wake_any_version`, `route` off): "a wake routed by the active version's tag": version 1 is retired and 2
activated while wait 0 (version 1) waits; the approval wakes nobody. z0 wakes it. -/
theorem active_tag_loses_retired :
    let h := [.activate 1, .write 7 (some rP), regA, .retire 1, .activate 2, .write 7 (some rA)]
    (exec { route := false } h).wakes = [] ∧ (exec z0 h).wakes = [(0, some true)] := by decide +kernel

/-- Control (`level_not_edge`, `wake_sound`, `level` off): "edge reading pays on a reverted approval": approved, then
reverted to pending before the settle; the edge engine believes the wake row's TRUE: matched with the stored record
FALSE (`mlog`), and sends. z0 keeps waiting and sends nothing. -/
theorem edge_pays_reverted :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .write 7 (some rP), .settle 0, .send 0]
    (exec { level := false } h).sent = [0] ∧ (exec { level := false } h).mlog = [(0, some false)] ∧
      stOf (exec z0 h) 0 = some .waiting ∧ (exec z0 h).sent = [] := by decide +kernel

/-- Control (`timeout_only_if_not_true`, `live` off): "a timeout written from a read outside the settle's transaction":
a worker reads pending at the deadline, the approval commits, then the settle writes `timeout` from the old read while
the stored record is TRUE. z0's settle re-reads: matched. -/
theorem stale_read_times_out :
    let h := [.write 7 (some rP), regA, .tick 60, .claim 0, .write 7 (some rA), .settle 0]
    stOf (exec { live := false } h) 0 = some .timeout ∧ (exec { live := false } h).tlog = [(0, some true, true)] ∧
      stOf (exec z0 h) 0 = some .matched := by decide +kernel

/-- Control (`no_lost_wake`, `fresh` off): "an engine that leaves no wake row for a wait that already has one": approve
(row 1), revert (no row), the settle of row 1 reads pending and stays, approve again: no new row, and the wait waits on
an approved record until its poll row. z0: every write leaves its own row. -/
theorem dedupe_loses_wake :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .write 7 (some rP), .settle 0, .write 7 (some rA)]
    (exec { fresh := false } h).wakes = [(0, some true)] ∧ stOf (exec { fresh := false } h) 0 = some .waiting ∧
      (exec z0 h).wakes = [(0, some true), (0, some false), (0, some true)] := by decide +kernel

/-- Control (`one_outcome`, `cond` off): "the settle's update without `AND status='waiting'`": matched, then reverted;
the poll row delivered past the deadline writes `timeout` over `matched`: the wait leaves `waiting` twice. z0: matched,
once. -/
theorem uncond_settle_exits_twice :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .write 7 (some rP), .tick 60, .poll 0]
    stOf (exec { cond := false } h) 0 = some .timeout ∧ (exec { cond := false } h).exits = [0, 0] ∧
      stOf (exec z0 h) 0 = some .matched ∧ (exec z0 h).exits = [0] := by decide +kernel

/-- Control (`leaves_waiting_by_deadline_plus_P`, `own` off): "a wake row reschedules the poll row": at 58 a write
(still pending) is settled from its wake row, which rewrites the poll row to 63; the poll row's delivery at the deadline
60 finds it not due, and the wait is still waiting at its deadline. z0's wake settle writes nothing: the poll row (due
at 5) times it out at 60. -/
theorem wake_reschedules_past_deadline :
    let h := [.write 7 (some rP), regA, .tick 58, .write 7 (some rP), .settle 0, .tick 2, .poll 0]
    stOf (exec { own := false } h) 0 = some .waiting ∧ (exec { own := false } h).now = 60 ∧
      stOf (exec z0 h) 0 = some .timeout := by decide +kernel

/-- Control (`polled_by_own_registration`, `perWait` off: the earlier Go, `flow_wait.go:259-263`): one poll row per
run. Run 0 waits on record 7 (wait 10, timeout 60): the run's row is due at 5. The approval's wake row settles wait 10
(matched) and its drive goes on to wait 11 on record 8 (registered at 1, timeout 2, deadline 3); that drive's
`RetryAt(3)` is dropped by the wake, so the run's row stays due at 5. At 3, wait 11's deadline, a delivery finds no row
due: wait 11 is still waiting and was not looked at (its last look is still its registration at 1: the last part of
the law fails); it times out at 5, when the run's row comes. z0, same
history: wait 11's own row is due at 3, and it times out at its deadline. -/
theorem run_row_loses_later_wait :
    let h := [.write 7 (some rP), .write 8 (some rP), .reg 10 0 1 7 uA 60, .tick 1, .write 7 (some rA), .settle 10,
      .send 10, .reg 11 0 1 8 uA 2, .tick 2, .poll 11]
    stOf (exec { perWait := false } h) 10 = some .matched ∧ (exec { perWait := false } h).now = 3 ∧
      stOf (exec { perWait := false } h) 11 = some .waiting ∧
      ((exec { perWait := false } h).waits 11).map (·.seen) = some 1 ∧ (exec { perWait := false } h).poll 0 = some 5 ∧
      stOf (exec { perWait := false } (h ++ [.tick 2, .poll 11])) 11 = some .timeout ∧
      stOf (exec z0 h) 10 = some .matched ∧ stOf (exec z0 h) 11 = some .timeout := by decide +kernel

/-- `until` `field3 eq 1`; field 3 is Secret. -/
def uS : U := .cmp .eq (.col 3) (.lit 1)
def recT (v : Option ℚ) : R := ⟨fun f => if f = 3 then v else none, fun _ => none⟩

/-- Control (`secret_never_steers_wait`, `Blind` dropped): an `until` that reads a Secret field: on two records equal
but in that field one run continues and the other waits, so the run's progress leaks a bit of the Secret. It is the
`until` the publish refuses (`Conditions.secret_field_steers`). -/
theorem secret_until_steers :
    stOf (exec z0 [.write 7 (some (recT (some 1))), .reg 0 0 1 7 uS 60]) 0 = some .matched ∧
      stOf (exec z0 [.write 7 (some (recT (some 2))), .reg 0 0 1 7 uS 60]) 0 = some .waiting ∧
      AgreeOff (fun f => decide (f = 3)) (recT (some 1)) (recT (some 2)) :=
  ⟨by decide +kernel, by decide +kernel, fun f hf => by simp_all [recT]⟩

/-! ## What PostgreSQL and the Go must do (each a test)

1. `polled_by_own_registration`, `own_row_due` (`reg`, `Eng.perWait`): the create of a `flow_waits` row that ends
   `waiting` leaves, in the same transaction (`Outbox.outbox_atomic_all`, the write-time match), one outbox row of its
   own keyed by the wait's (run, node, try), due at `min(deadline, now + P)`. Test (the C1 regression, control
   `run_row_loses_later_wait`): a run whose first wait is matched by a wake and whose drive, inside that wake's
   delivery, registers a second wait with a deadline shorter than P: the second wait times out at its own deadline,
   not at the run's or the first wait's row.
2. `two_waits_own_deadlines`: two waits of one run waiting at once, each with its own deadline: each times out at its
   own (acceptance: "two waits of one run each time out at their own deadline", with P at 5 minutes).
3. `regW`: a create that ends at once (`matched`, or refused as gone) leaves no poll row. Test: count the outbox rows of
   the wait's key.
4. `decideW`, `own_row_due`: a delivery of the wait's row re-reads the record and the database's clock in the settle's
   transaction; it ends the wait (`matched`, `timeout`, gone) or returns `RetryAt(min(deadline, now + P))`, never later.
   Test: a delivery before the deadline with `until` FALSE returns a `RetryAt` at or before the deadline.
5. `row_ends`: a delivery that finds its wait out of `waiting` (ended by a wake, a sibling drive, or this delivery)
   returns no `RetryAt`, so the row ends; nothing makes a row of a finished wait again. Test: after a wake matches the
   wait, its own row ends at its next delivery and no `flow_waits` row out of `waiting` has a pending row past it.
6. `polled_by_own_registration` (its `h₂` any), `Eng.own`: nothing but the wait's own delivery moves its row: not a
   wake's settle, not another wait of the run, not a drive's `RetryAt` that a wake returns (`wake` may keep dropping
   it). Test: a wake delivery that settles wait 1 and drives the run into wait 2 leaves wait 2's row as its create made
   it.
7. Kept: one transaction for the create and the read (`split_check_loses_wake`); one wake row per write per
   waiting wait (`no_lost_wake`, `dedupe_loses_wake`); the settle re-reads the stored record (`level_not_edge`,
   `stale_read_times_out`); the conditional update `AND status = 'waiting'` (`one_outcome`,
   `uncond_settle_exits_twice`); `timeout` only when `until` is not TRUE on the database's clock
   (`timeout_only_if_not_true`); a deadline at most 90 days (`deadline_bounded`).
8. The key: `flow_waits` unique on (run, node, try) (`FlowDecide`), and the outbox row's key unique per wait, so a
   create retried on 40001 leaves one wait and one row (`regOk`: a key registers once).
-/

end Z0laws.FlowWait

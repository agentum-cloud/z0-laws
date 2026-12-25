import Z0laws.Cond3

/-!
# FlowWait: a run waits on a record by its level, is woken by a write or its poll row, and settles once (story L-158b)

Source: `docs/flow-engine-draft.md` §4 (`wait`) and §5 items 6 to 11 of the hub; `docs/round-table-60/synthesis.md`;
lead rulings of 2026-12-06 in `tools/briefs/flow2/QUESTIONS.md` (L3 (b): an `until` that cannot be computed keeps
waiting, the deadline ends it, nothing is sent; L5: the deadline at most 90 days, the poll period `P` a setting).

The draft: "Tạo dòng `flow_waits` và đọc bản ghi đích, xét `until` trong **cùng** transaction SERIALIZABLE" (6); "Chờ theo
trạng thái hiện tại. Duyệt rồi rút lại trước khi run thức thì run không chạy tiếp" (7); "Mỗi lần ghi bản ghi có dòng
`waiting` để lại một dòng outbox mới cho engine; mỗi run đang chờ giữ dòng outbox của nó hẹn ở `min(hạn, bây giờ + P)`:
mất một lần đánh thức thì chỉ chậm tối đa P" (8); "`matched` hay `timeout` được chốt trong một transaction đọc lại bản ghi
và đồng hồ database, bằng một chuyển trạng thái có điều kiện ra khỏi `waiting`; tín hiệu sau, timer đến muộn và event gửi
lại không đổi gì. `timeout` chỉ được ghi khi lúc đó `until` thật sự chưa đúng. Sau `matched`, dòng bước gọi kế tiếp mới
được tạo" (9); "Mỗi lần chờ có hạn, tối đa 90 ngày" (10); "`until` không tính được (field đang NULL) là chưa, run chờ tiếp
tới hạn; bản ghi đã xóa ... thì run thành `incident` ngay (`wait_record_gone`)" (11).

Model. Transactions in their serial order (SERIALIZABLE gives one); the clock is the database clock (`now`, minutes).
* `reg run ver key u tmo`: the wait step of `run` (of version `ver`) registers on the record `key` (a resource and an id)
  with `until` `u` (a `Cond3` condition on the record's fields, judged three-valued by `judge`) and timeout `tmo`. In
  ONE transaction (`Eng.one`) it inserts the `flow_waits` row and reads the record: gone: `gone` (`wait_record_gone`);
  `until` TRUE: `matched` at once; else `waiting`, deadline `now + tmo`, and the run's poll row due at
  `min(deadline, now + P)`. A timeout of 0 or above `maxT` (90 days) is refused. One wait per run here (a retry's new
  wait, L6, is phase 2).
* `write key r`: an app write leaves the record `r` (`none`: deleted); its `Match` reads the waiting rows of `key` in the
  write's transaction and leaves one wake row per waiting run (`wakes`; the value of `until` on `r` is carried only for
  the `edge` control).
* `settle run` (a wake row delivered) and `poll run` (the run's poll row delivered, when due): the settle transaction
  re-reads the record and the clock and moves the wait out of `waiting` by a conditional update: gone, `matched`
  (`until` TRUE), `timeout` (`deadline ≤ now`), or else stays; a poll that stays rewrites its own poll row to
  `min(deadline, now + P)` and stamps `seen := now`. A wake row never reschedules anything.
* `send run`: the next step's row is created only after `matched`, once (`sent`).
* `tick d` (the clock), `claim run` (a worker reads the record before settling; only the `live` control uses it),
  `activate v`, `retire v` (versions; only the `route` control reads them), `ins run` (the `one` control's second
  transaction).
Ghosts: `mlog` (each write of `matched`, with `until` on the record as stored in that transaction), `tlog` (each write of
`timeout`, with `until` on the stored record and whether `deadline ≤ now` there), `exits` (each move out of `waiting`),
`wt` (the clock of each record's last write).

Laws (z0's engine, `Sound`: every switch on, `maxT ≤ 90 days`).
* `no_lost_wake`: the registration's own check sees a record that is TRUE when it is serialized (matched at once), and a
  write serialized after the registration that makes `until` TRUE finds the run decided or itself appends a NEW wake row
  for it, whatever rows the run already had.
* `wake_sound`: every sent step follows a `matched` written by a transaction whose own read of the stored record made
  `until` TRUE; a step is sent at most once.
* `one_outcome`: a wait leaves `waiting` at most once, and once out of it no transaction changes its row (later
  signals, late timers and redelivered events change nothing).
* `timeout_only_if_not_true`: every `timeout` was written by a transaction in which `until` on the stored record was
  not TRUE and the deadline had passed on the database clock; every timed-out wait has such a write.
* `deadline_bounded`: every wait's deadline is after its registration and at most `maxT`, so at most 90 days, after it,
  and no transaction moves it (`wait_fixed`).
* `leaves_waiting_by_deadline_plus_P`: with no wake row delivered at all, after a delivery of a run's poll row the run
  still waiting is before its deadline and was judged on a live read less than `P` ago, so a record TRUE since a write at
  least `P` earlier has been matched.
* `level_not_edge`: a settle whose read of the stored record is not TRUE leaves a waiting run waiting before its
  deadline, whatever writes made `until` TRUE in between (approve then revert: still waiting, nothing sent).
* `undetermined_keeps_waiting` (QUESTIONS L3 (b)): `until` undetermined on the stored record keeps the run waiting before
  the deadline and nothing is sent; at the deadline it times out.
* `secret_never_steers_wait`: with `until` blind to the Secret fields (`Blind`: what `Conditions.bind` makes true at
  publish by refusing a Secret field tested), a record that differs only in Secret fields gives the same registration
  status and the same status after a settle.
Witnesses:`approved_before_registering`, `wake_then_settle`, `poll_catches_lost_wake`, `timeout_at_deadline`,
`undetermined_waits_then_times_out`, `late_signals_change_nothing`, `timeout_over_bound_refused`.
Controls (each turns one switch of `Eng`, or drops one hypothesis, and fails one law): `split_check_loses_wake` (`one`: check, then insert in a
second transaction: a write between them leaves no wake row and the check saw FALSE), `active_tag_loses_retired`
(`route`: wakes routed by the active versions' tags: a run of a retired version is never woken), `edge_pays_reverted`
(`level`: the settle believes the wake row's value: approve then revert pays, from a matched whose stored record was
FALSE), `stale_read_times_out` (`live`: a timeout decided on a read taken before the settle's transaction writes
`timeout` while the stored record is TRUE), `dedupe_loses_wake` (`fresh`: no wake row for a run that already has one:
approve, revert, approve again leaves no new row), `uncond_settle_exits_twice` (`cond`: the settle's update without
`AND status='waiting'`: a late poll writes `timeout` over `matched`), `wake_reschedules_past_deadline` (`own`: a wake
row's settle rewrites the poll row to `now + P`: the run still waits at its deadline), `secret_until_steers` (an
`until` on a Secret field: the run's progress shows the Secret).

What it does NOT say. That a wake row or a poll row is ever delivered (the outbox's liveness, L88): the liveness law
assumes the poll row's delivery. Several waits of one run (a retry, L6), `terminate` and `compensate` while waiting
(FlowMoves v2, phase 2). The authority of the read: `recs` is the record as the run's principal reads it, its get's mask
applied, and a refused read is a `none` that exits `gone`; which code it ends with (`wait_record_gone` or
`wait_read_refused`) and the mask are `FlowMask` (L-158c: `masked_never_steers_wait`, `masked_until_waits`,
`two_codes`). That `judge` is
Go's judge (Cond3's laws). `delay` steps. Writes that leave no event (QUESTIONS L14): they are writes here too, and
only the poll row covers them in Go. The `deadline` form (an absolute instant), the 7-day default and an operation
removed from the catalogue while waiting (draft §5 item 13): only the `timeout` form is modeled.

The world the Go must make true (each a test): see the handoff of L-158b, `What PostgreSQL must do`.
-/

namespace Z0laws.FlowWait

open Z0laws.Cond3

abbrev R := Cond3.Rec ℕ
abbrev U := Cond3.Cond ℕ ℕ

/-- `until` judged three-valued on the record: `some true`, `some false`, or undetermined. -/
def judge (u : U) (r : R) : Option Bool := evC [] (fun _ => []) r r u

inductive St | waiting | matched | timeout | gone
  deriving DecidableEq

/-- A `flow_waits` row: version, record, `until`, registration time, deadline, last live judgement, status. -/
structure Wait where
  ver : ℕ
  key : ℕ
  u : U
  t0 : ℕ
  dl : ℕ
  seen : ℕ
  st : St

/-- The engine. z0: all switches on. `P` the poll period, `maxT` the bound of a timeout (90 days in minutes).
`fresh` off: a write leaves no wake row for a run that already has one (dedupe); `cond` off: the settle's update has no
`AND status='waiting'`; `own` off: a wake row's settle that stays rewrites the poll row to `now + P`. -/
structure Eng where
  one : Bool := true
  route : Bool := true
  level : Bool := true
  live : Bool := true
  fresh : Bool := true
  cond : Bool := true
  own : Bool := true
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
  bound : g.maxT ≤ 129600

theorem sound_z0 : Sound z0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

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
  | reg (run ver key : ℕ) (u : U) (tmo : ℕ)
  | ins (run : ℕ)
  | write (key : ℕ) (r : Option R)
  | tick (d : ℕ)
  | claim (run : ℕ)
  | settle (run : ℕ)
  | poll (run : ℕ)
  | send (run : ℕ)
  | activate (v : ℕ)
  | retire (v : ℕ)

/-- `until` on the record as stored in this transaction. -/
def stored (s : Store) (w : Wait) : Option Bool := (s.recs w.key).bind (judge w.u)

/-- The status a settle writes on the record `rd` and the clock `t` it read; `hit`: `until` TRUE as the engine reads
it. A record gone: `gone`; TRUE: `matched`; else at or past the deadline: `timeout`; else the run stays `waiting`. -/
def decSt (w : Wait) (rd : Option R) (t : ℕ) (hit : Bool) : St :=
  match rd with
  | none => .gone
  | some _ => if hit = true then .matched else if w.dl ≤ t then .timeout else .waiting

/-- A settle that leaves the run waiting writes nothing, unless it is the poll row's own delivery (`repoll`). -/
def stays (x : St) (repoll : Bool) : Bool := x == .waiting && !repoll

/-- The settle's write, one conditional update out of `waiting`; a poll that stays stamps `seen` and rewrites its own
poll row to `min(deadline, t + P)`. -/
def decideW (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit repoll : Bool) : Store :=
  if stays (decSt w rd t hit) repoll then s
  else
    { s with
        waits := put s.waits run
          (some (if decSt w rd t hit = .waiting then { w with seen := t } else { w with st := decSt w rd t hit })),
        poll := if decSt w rd t hit = .waiting then put s.poll run (some (min w.dl (t + g.P))) else s.poll,
        mlog := if decSt w rd t hit = .matched then s.mlog ++ [(run, stored s w)] else s.mlog,
        tlog := if decSt w rd t hit = .timeout then s.tlog ++ [(run, stored s w, decide (w.dl ≤ s.now))] else s.tlog,
        exits := if decSt w rd t hit = .waiting then s.exits else s.exits ++ [run] }

/-- What the settle reads: z0 the record and the clock in its own transaction; `live` off: a worker's earlier read. -/
def readOf (g : Eng) (s : Store) (run : ℕ) (w : Wait) : Option R × ℕ :=
  if g.live then (s.recs w.key, s.now) else (s.snap run).getD (s.recs w.key, s.now)

/-- z0: `until` on what the settle read; `level` off: a wake row carried TRUE at its write (an edge). -/
def hitOf (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) : Bool :=
  if g.level then rd.bind (judge w.u) == some true else s.wakes.contains (run, some true)

def settle (g : Eng) (s : Store) (run : ℕ) (repoll : Bool) : Store :=
  match s.waits run with
  | some w =>
    if w.st = .waiting ∨ g.cond = false then
      if g.own || repoll then
        decideW g s run w (readOf g s run w).1 (readOf g s run w).2 (hitOf g s run w (readOf g s run w).1) repoll
      else
        let s1 := decideW g s run w (readOf g s run w).1 (readOf g s run w).2 (hitOf g s run w (readOf g s run w).1) repoll
        { s1 with poll := put s1.poll run (some (s.now + g.P)) }
    else s
  | none => s

/-- The status a registration writes: gone, `matched` at once, or `waiting`. -/
def regSt (s : Store) (key : ℕ) (u : U) : St :=
  match s.recs key with
  | none => .gone
  | some r => if judge u r = some true then .matched else .waiting

/-- A registration is taken: the run has no wait yet, and `0 < timeout ≤ maxT`. -/
def regOk (g : Eng) (s : Store) (run tmo : ℕ) : Bool :=
  (s.waits run).isNone && (s.pend run).isNone && decide (0 < tmo) && decide (tmo ≤ g.maxT)

/-- The registration: insert the row and judge the record in one transaction (z0); `one` off: the row of a run that
must wait is kept aside (`pend`) for a second transaction `ins`. -/
def regW (g : Eng) (s : Store) (run ver key : ℕ) (u : U) (tmo : ℕ) : Store :=
  if regOk g s run tmo then
    { s with
        ids := s.ids ++ [run],
        waits := if regSt s key u = .waiting ∧ g.one = false then s.waits
          else put s.waits run (some ⟨ver, key, u, s.now, s.now + tmo, s.now, regSt s key u⟩),
        pend := if regSt s key u = .waiting ∧ g.one = false
          then put s.pend run (some ⟨ver, key, u, s.now, s.now + tmo, s.now, regSt s key u⟩) else s.pend,
        poll := if regSt s key u = .waiting ∧ g.one = true
          then put s.poll run (some (min (s.now + tmo) (s.now + g.P))) else s.poll,
        mlog := if regSt s key u = .matched then s.mlog ++ [(run, (s.recs key).bind (judge u))] else s.mlog,
        exits := if regSt s key u = .waiting then s.exits else s.exits ++ [run] }
  else s

/-- The write's `Match`: the waiting runs of the record (z0: whatever their version; `route` off: only those of an
active version). -/
def wakeRuns (g : Eng) (s : Store) (key : ℕ) : List ℕ :=
  s.ids.filter fun run => match s.waits run with
    | some w => decide (w.key = key) && decide (w.st = .waiting) && (g.route || decide (w.ver ∈ s.active)) &&
        (g.fresh || !(s.wakes.any fun x => x.1 == run))
    | none => false

def step (g : Eng) (s : Store) : Tx → Store
  | .reg run ver key u tmo => regW g s run ver key u tmo
  | .ins run =>
    if g.one then s else
      match s.pend run with
      | some w =>
        if (s.waits run).isNone then
          { s with waits := put s.waits run (some w), poll := put s.poll run (some (min w.dl (s.now + g.P))),
                   pend := put s.pend run none }
        else s
      | none => s
  | .write key r =>
    { s with recs := put s.recs key r, wt := put s.wt key s.now,
             wakes := s.wakes ++ (wakeRuns g s key).map fun run => (run, (s.waits run).bind fun w => r.bind (judge w.u)) }
  | .tick d => { s with now := s.now + d }
  | .claim run =>
    match s.waits run with
    | some w => { s with snap := put s.snap run (some (s.recs w.key, s.now)) }
    | none => s
  | .settle run => settle g s run false
  | .poll run =>
    match s.poll run with
    | some d => if d ≤ s.now then settle g s run true else s
    | none => s
  | .send run =>
    match s.waits run with
    | some w => if w.st = .matched ∧ run ∉ s.sent then { s with sent := s.sent ++ [run] } else s
    | none => s
  | .activate v => { s with active := s.active ++ [v] }
  | .retire v => { s with active := s.active.filter (· ≠ v) }

def exec (g : Eng) (h : List Tx) : Store := h.foldl (step g) init

def stOf (s : Store) (run : ℕ) : Option St := (s.waits run).map (·.st)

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

theorem decideW_stay (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool)
    (h : stays (decSt w rd t hit) rp = true) : decideW g s run w rd t hit rp = s := by
  simp [decideW, h]

/-- Under z0's switches the settle reads the record and the clock in its own transaction, and judges `until` there. -/
theorem settle_sound (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) :
    settle g s run rp = match s.waits run with
      | some w => if w.st = .waiting then decideW g s run w (s.recs w.key) s.now (stored s w == some true) rp else s
      | none => s := by
  simp only [settle, readOf, hitOf, hg.live, hg.level, hg.cond, hg.own, Bool.true_or, Bool.true_eq_false, or_false,
    ↓reduceIte]
  rfl

/-! ## How one transaction may change one run's wait -/

/-- Not at all; from none (a registration); or a waiting row gets a new status or `seen`, its other fields kept. -/
def Moves (o o' : Option Wait) : Prop :=
  o' = o ∨ o = none ∨ ∃ w w', o = some w ∧ w.st = .waiting ∧ o' = some w' ∧
    w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl

theorem decideW_waits (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool) (j : ℕ) :
    (decideW g s run w rd t hit rp).waits j = s.waits j ∨
      ∃ w', (decideW g s run w rd t hit rp).waits j = some w' ∧ j = run ∧
        w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl := by
  by_cases h1 : stays (decSt w rd t hit) rp = true
  · rw [decideW_stay g s run w rd t hit rp h1]; exact Or.inl rfl
  · by_cases hj : j = run
    · subst hj
      right
      refine ⟨if decSt w rd t hit = .waiting then { w with seen := t } else { w with st := decSt w rd t hit },
        by simp [decideW, h1], rfl, ?_⟩
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · left; simp [decideW, h1, hj]

theorem settle_moves (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (j : ℕ) :
    Moves (s.waits j) ((settle g s run rp).waits j) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · rcases decideW_waits g s run w _ _ _ rp j with h | ⟨w', h, rfl, h1, h2, h3, h4, h5⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨w, w', hw, hs, h, h1, h2, h3, h4, h5⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem regW_waits_ne (g : Eng) (s : Store) (run ver key : ℕ) (u : U) (tmo j : ℕ) (hj : j ≠ run) :
    (regW g s run ver key u tmo).waits j = s.waits j := by
  unfold regW; split_ifs <;> simp [hj]

theorem step_moves (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (j : ℕ) :
    Moves (s.waits j) ((step g s t).waits j) := by
  cases t with
  | reg run ver key u tmo =>
    by_cases hj : j = run
    · subst hj
      by_cases h0 : regOk g s j tmo = true
      · right; left; simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h0; exact h0.1.1.1
      · left; simp [step, regW, h0]
    · left; exact regW_waits_ne g s run ver key u tmo j hj
  | ins run =>
    simp only [step]
    by_cases hj : j = run
    · subst hj
      by_cases hn : (s.waits j).isNone = true
      · right; left; simpa using hn
      · left; split_ifs <;> (try split) <;> (try split_ifs) <;> simp_all
    · left; split_ifs <;> (try split) <;> (try split_ifs) <;> simp [hj]
  | write key r => exact Or.inl rfl
  | tick d => exact Or.inl rfl
  | claim run => simp only [step]; split <;> exact Or.inl rfl
  | settle run => exact settle_moves g hg s run false j
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact settle_moves g hg s run true j
      · exact Or.inl rfl
    · exact Or.inl rfl
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact Or.inl rfl
  | activate v => exact Or.inl rfl
  | retire v => exact Or.inl rfl

/-- Law (one_outcome, the row): "tín hiệu sau, timer đến muộn và event gửi lại không đổi gì": once a wait is out of
`waiting`, no transaction changes its row. -/
theorem decided_stays (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (run : ℕ) (w : Wait) (hw : (exec g h₁).waits run = some w)
    (hd : w.st ≠ .waiting) : (exec g (h₁ ++ h₂)).waits run = some w := by
  rw [exec_append]
  generalize exec g h₁ = s at hw
  induction h₂ generalizing s with
  | nil => exact hw
  | cons t h ih =>
    apply ih
    rcases step_moves g hg s t run with h' | h' | ⟨w1, w', h1, h2, -⟩
    · rw [h', hw]
    · rw [hw] at h'; cases h'
    · rw [hw] at h1; cases h1; exact absurd h2 hd

/-- Law (deadline_bounded, part 2): no transaction moves a registered wait's version, record, `until`, registration time
or deadline. -/
theorem wait_fixed (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (run : ℕ) (w : Wait) (hw : (exec g h₁).waits run = some w) :
    ∃ w', (exec g (h₁ ++ h₂)).waits run = some w' ∧
      w'.ver = w.ver ∧ w'.key = w.key ∧ w'.u = w.u ∧ w'.t0 = w.t0 ∧ w'.dl = w.dl := by
  rw [exec_append]
  generalize exec g h₁ = s at hw
  induction h₂ generalizing s w with
  | nil => exact ⟨w, hw, rfl, rfl, rfl, rfl, rfl⟩
  | cons t h ih =>
    rcases step_moves g hg s t run with h' | h' | ⟨w1, w', h1, -, h3, e1, e2, e3, e4, e5⟩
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

def ExitsInv (s : Store) : Prop := ∀ run, s.exits.count run = exitCount (s.waits run)

theorem exits_decideW (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool)
    (hi : ExitsInv s) (hw : s.waits run = some w) (hs : w.st = .waiting) :
    ExitsInv (decideW g s run w rd t hit rp) := by
  intro k
  by_cases h1 : stays (decSt w rd t hit) rp = true
  · rw [decideW_stay g s run w rd t hit rp h1]; exact hi k
  · simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hkr : k = run
    · subst hkr
      have h0 := hi k
      rw [hw] at h0; simp only [exitCount, hs, ↓reduceIte] at h0
      split_ifs with hx <;> simp [exitCount, h0, hs, hx, List.count_append]
    · split_ifs <;> simp [hkr, hi k, List.count_append, List.count_cons, Ne.symm hkr]

theorem exits_settle (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (hi : ExitsInv s) :
    ExitsInv (settle g s run rp) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · exact exits_decideW g s run w _ _ _ rp hi hw hs
    · exact hi
  · exact hi

theorem exits_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : ExitsInv s) : ExitsInv (step g s t) := by
  cases t with
  | reg run ver key u tmo =>
    intro j
    simp only [step, regW]
    by_cases h0 : regOk g s run tmo = true
    · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      have hn : s.waits run = none := by
        simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h0; exact h0.1.1.1
      by_cases hj : j = run
      · subst hj
        have h1 := hi j
        rw [hn] at h1; simp only [exitCount] at h1
        split_ifs with hx <;> simp [exitCount, h1, hx, List.count_append]
      · split_ifs <;> simp [hj, hi j, List.count_append, List.count_cons, Ne.symm hj]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi j
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact exits_settle g hg s run false hi
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact exits_settle g hg s run true hi
      · exact hi
    · exact hi
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law (one_outcome): "at most one of matched/timeout": every wait leaves `waiting` at most once. With
`decided_stays`: the status it leaves with is final. -/
theorem one_outcome (g : Eng) (hg : Sound g) (h : List Tx) (run : ℕ) :
    (exec g h).exits.count run ≤ 1 ∧
      ∀ h₂ w, (exec g h).waits run = some w → w.st ≠ .waiting → (exec g (h ++ h₂)).waits run = some w := by
  have hi : ExitsInv (exec g h) := exec_inv g ExitsInv (fun _ => by simp [init, exitCount]) (exits_step g hg) h
  refine ⟨?_, fun h₂ w hw hd => decided_stays g hg h h₂ run w hw hd⟩
  rw [hi run]; unfold exitCount; split <;> (try split_ifs) <;> simp

/-! ## Case lemmas -/

theorem settle_cases (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) :
    ((∀ w, s.waits run = some w → w.st ≠ .waiting) ∧ settle g s run rp = s) ∨
    ∃ w, s.waits run = some w ∧ w.st = .waiting ∧
      settle g s run rp = decideW g s run w (s.recs w.key) s.now (stored s w == some true) rp := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · exact Or.inr ⟨w, hw, hs, rfl⟩
    · exact Or.inl ⟨fun w' hw' => by rw [hw] at hw'; cases hw'; exact hs, rfl⟩
  · exact Or.inl ⟨fun w' hw' => by simp_all, rfl⟩

theorem decideW_sent (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rd : Option R) (t : ℕ) (hit rp : Bool) :
    (decideW g s run w rd t hit rp).sent = s.sent ∧ (decideW g s run w rd t hit rp).ids = s.ids ∧
      (decideW g s run w rd t hit rp).pend = s.pend ∧ (decideW g s run w rd t hit rp).now = s.now ∧
      (decideW g s run w rd t hit rp).recs = s.recs ∧ (decideW g s run w rd t hit rp).wt = s.wt := by
  unfold decideW; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

theorem regOk_none {g : Eng} {s : Store} {run tmo : ℕ} (h : regOk g s run tmo = true) : s.waits run = none := by
  simp only [regOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1

/-! ## ids: every row is listed (the write's `Match` reads them all) -/

def IdsInv (s : Store) : Prop := (∀ run w, s.waits run = some w → run ∈ s.ids) ∧ ∀ run, s.pend run = none

theorem ids_settle (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (hi : IdsInv s) :
    IdsInv (settle g s run rp) := by
  rw [settle_sound g hg]
  split
  · rename_i w hw
    split_ifs with hs
    · obtain ⟨-, hids, hp, -⟩ := decideW_sent g s run w (s.recs w.key) s.now (stored s w == some true) rp
      refine ⟨fun j w' hw' => ?_, by rw [hp]; exact hi.2⟩
      rw [hids]
      rcases decideW_waits g s run w _ _ _ rp j with h | ⟨w'', -, rfl, -⟩
      · rw [h] at hw'; exact hi.1 j w' hw'
      · exact hi.1 _ w hw
    · exact hi
  · exact hi

theorem ids_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : IdsInv s) : IdsInv (step g s t) := by
  cases t with
  | reg run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s run tmo = true
    · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨fun j w hw => ?_, hi.2⟩
      by_cases hj : j = run
      · subst hj; simp
      · simp only [put_ne _ _ hj] at hw; exact List.mem_append_left _ (hi.1 j w hw)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact ids_settle g hg s run false hi
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact ids_settle g hg s run true hi
      · exact hi
    · exact hi
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

theorem ids_inv (g : Eng) (hg : Sound g) (h : List Tx) : IdsInv (exec g h) :=
  exec_inv g IdsInv ⟨fun _ _ h => by simp [init] at h, fun _ => rfl⟩ (ids_step g hg) h

/-! ## wake_sound -/

def WSInv (s : Store) : Prop :=
  (∀ run w, s.waits run = some w → w.st = .matched → (run, some true) ∈ s.mlog) ∧
  (∀ x ∈ s.mlog, x.2 = some true) ∧
  (∀ run ∈ s.sent, ∃ w, s.waits run = some w ∧ w.st = .matched) ∧ s.sent.Nodup

theorem ws_decideW (g : Eng) (s : Store) (run : ℕ) (w : Wait) (rp : Bool) (hi : WSInv s)
    (hw : s.waits run = some w) (hs : w.st = .waiting) :
    WSInv (decideW g s run w (s.recs w.key) s.now (stored s w == some true) rp) := by
  by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
  · rw [decideW_stay g s run w _ _ _ rp h1]; exact hi
  · obtain ⟨hm, hl, hsent, hnd⟩ := hi
    simp only [WSInv, decideW, h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun j w' hw' hm' => ?_, fun x hx => ?_, fun j hj => ?_, hnd⟩
    · by_cases hj : j = run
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
      by_cases hjr : j = run
      · subst hjr; rw [hw] at hw'; cases hw'; rw [hs] at hm'; cases hm'
      · simp [hjr, hw']

theorem ws_settle (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (hi : WSInv s) :
    WSInv (settle g s run rp) := by
  rcases settle_cases g hg s run rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]; exact ws_decideW g s run w rp hi hw hs

theorem ws_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : WSInv s) : WSInv (step g s t) := by
  cases t with
  | reg run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s run tmo = true
    · have hn := regOk_none h0
      obtain ⟨hm, hl, hsent, hnd⟩ := hi
      simp only [WSInv, h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨fun j w hw hmj => ?_, fun x hx => ?_, fun j hj => ?_, hnd⟩
      · by_cases hj : j = run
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
        have hj' : j ≠ run := fun e => by subst e; rw [hn] at hw'; cases hw'
        exact ⟨w', by simp [hj', hw'], hm'⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact ws_settle g hg s run false hi
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact ws_settle g hg s run true hi
      · exact hi
    · exact hi
  | send run =>
    simp only [step]
    split
    · rename_i w hw
      split_ifs with hc
      · obtain ⟨hm, hl, hsent, hnd⟩ := hi
        refine ⟨hm, hl, fun j hj => ?_, ?_⟩
        · rcases List.mem_append.1 hj with hj | hj
          · exact hsent j hj
          · simp only [List.mem_singleton] at hj; subst hj; exact ⟨w, hw, hc.1⟩
        · exact (List.perm_append_singleton run s.sent).nodup_iff.2 (List.Nodup.cons hc.2 hnd)
      · exact hi
    · exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "a step is sent only after a settle whose own read made `until` TRUE": every run whose next step was sent has
a `matched` written by a transaction in which `until` on the record as stored there was TRUE, every `matched` was so
written, and the step is sent at most once. -/
theorem wake_sound (g : Eng) (hg : Sound g) (h : List Tx) :
    (∀ run ∈ (exec g h).sent, (run, some true) ∈ (exec g h).mlog) ∧ (∀ x ∈ (exec g h).mlog, x.2 = some true) ∧
      (exec g h).sent.Nodup := by
  obtain ⟨hm, hl, hsent, hnd⟩ :=
    exec_inv g WSInv ⟨fun _ _ h => by simp [init] at h, by simp [init], by simp [init], by simp [init]⟩ (ws_step g hg) h
  refine ⟨fun run hr => ?_, hl, hnd⟩
  obtain ⟨w, hw, hmw⟩ := hsent run hr
  exact hm run w hw hmw

/-! ## timeout_only_if_not_true -/

def TLInv (s : Store) : Prop :=
  (∀ x ∈ s.tlog, x.2.1 ≠ some true ∧ x.2.2 = true) ∧
  ∀ run w, s.waits run = some w → w.st = .timeout → ∃ j b, (run, j, b) ∈ s.tlog

theorem tl_settle (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (hi : TLInv s) :
    TLInv (settle g s run rp) := by
  rcases settle_cases g hg s run rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]
    by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
    · rw [decideW_stay g s run w _ _ _ rp h1]; exact hi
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
        by_cases hj : j = run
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
  | reg run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s run tmo = true
    · simp only [TLInv, h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false]
      refine ⟨hi.1, fun j w hw ht => ?_⟩
      by_cases hj : j = run
      · subst hj
        simp only [put_self, Option.some.injEq] at hw; subst hw
        exact absurd ht (regSt_ne_timeout s key u)
      · simp only [put_ne _ _ hj] at hw; exact hi.2 j w hw ht
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact tl_settle g hg s run false hi
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact tl_settle g hg s run true hi
      · exact hi
    · exact hi
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "`timeout` chỉ được ghi khi lúc đó `until` thật sự chưa đúng": every `timeout` was written by a transaction in
which `until` on the record as stored there was not TRUE and the deadline had passed on the database clock; every
timed-out wait has such a write. -/
theorem timeout_only_if_not_true (g : Eng) (hg : Sound g) (h : List Tx) :
    (∀ x ∈ (exec g h).tlog, x.2.1 ≠ some true ∧ x.2.2 = true) ∧
      ∀ run w, (exec g h).waits run = some w → w.st = .timeout → ∃ j b, (run, j, b) ∈ (exec g h).tlog :=
  exec_inv g TLInv ⟨by simp [init], fun _ _ h => by simp [init] at h⟩ (tl_step g hg) h

/-! ## deadline_bounded -/

def DLInv (g : Eng) (s : Store) : Prop := ∀ run w, s.waits run = some w → w.t0 < w.dl ∧ w.dl ≤ w.t0 + g.maxT

theorem dl_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : DLInv g s) : DLInv g (step g s t) := by
  have hset : ∀ run rp, DLInv g (settle g s run rp) := by
    intro run rp j w' hw'
    rw [settle_sound g hg] at hw'
    split at hw'
    · rename_i w hw
      split_ifs at hw' with hs
      · rcases decideW_waits g s run w _ _ _ rp j with h | ⟨w'', h, rfl, -, -, -, e4, e5⟩
        · rw [h] at hw'; exact hi j w' hw'
        · rw [h] at hw'; cases hw'; rw [e4, e5]; exact hi _ w hw
      · exact hi j w' hw'
    · exact hi j w' hw'
  cases t with
  | reg run ver key u tmo =>
    intro j w hw
    by_cases hj : j = run
    · subst hj
      simp only [step, regW] at hw
      by_cases h0 : regOk g s j tmo = true
      · simp only [h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false, put_self, Option.some.injEq] at hw
        subst hw
        simp only [regOk, Bool.and_eq_true, decide_eq_true_eq] at h0
        exact ⟨by simp; omega, by simp; omega⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hw; exact hi j w hw
    · rw [show (step g s (.reg run ver key u tmo)).waits j = s.waits j from regW_waits_ne g s run ver key u tmo j hj] at hw
      exact hi j w hw
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r => exact hi
  | tick d => exact hi
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact hset run false
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact hset run true
      · exact hi
    · exact hi
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

/-- Law: "Mỗi lần chờ có hạn, tối đa 90 ngày": every wait's deadline is after its registration and at most `maxT`
after it, so at most 90 days (129600 minutes) after it; with `wait_fixed`, no later transaction moves it. -/
theorem deadline_bounded (g : Eng) (hg : Sound g) (h : List Tx) (run : ℕ) (w : Wait)
    (hw : (exec g h).waits run = some w) : w.t0 < w.dl ∧ w.dl ≤ w.t0 + g.maxT ∧ w.dl ≤ w.t0 + 129600 := by
  have h1 := exec_inv g (DLInv g) (fun _ _ h => by simp [init] at h) (dl_step g hg) h run w hw
  exact ⟨h1.1, h1.2, le_trans h1.2 (Nat.add_le_add_left hg.bound _)⟩

/-! ## The poll row: a lost wake costs at most `P` -/

def FPInv (g : Eng) (s : Store) : Prop := ∀ run w, s.waits run = some w → w.st = .waiting →
  w.seen ≤ s.now ∧ (∃ d, s.poll run = some d ∧ d ≤ w.dl ∧ d ≤ w.seen + g.P) ∧
    (s.wt w.key < w.seen → stored s w ≠ some true)

theorem fp_settle (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (rp : Bool) (hi : FPInv g s) :
    FPInv g (settle g s run rp) := by
  rcases settle_cases g hg s run rp with ⟨-, h⟩ | ⟨w, hw, hs, h⟩
  · rw [h]; exact hi
  · rw [h]
    by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
    · rw [decideW_stay g s run w _ _ _ rp h1]; exact hi
    · simp only [FPInv, decideW, h1, Bool.false_eq_true, ↓reduceIte]
      intro j w' hw' hs'
      by_cases hj : j = run
      · subst hj
        simp only [put_self, Option.some.injEq] at hw'; subst hw'
        by_cases hx : decSt w (s.recs w.key) s.now (stored s w == some true) = .waiting
        · simp only [hx, ↓reduceIte, reduceCtorEq, put_self] at hs' ⊢
          obtain ⟨-, hh, hd⟩ := decSt_waiting hx
          simp only [beq_eq_false_iff_ne, ne_eq] at hh
          refine ⟨le_rfl, ⟨_, rfl, min_le_left _ _, min_le_right _ _⟩, fun _ => ?_⟩
          simpa [stored] using hh
        · simp only [hx, ↓reduceIte] at hs'
      · simp only [put_ne _ _ hj] at hw'
        obtain ⟨h1', ⟨d, hd, h2', h3'⟩, h4'⟩ := hi j w' hw' hs'
        refine ⟨h1', ⟨d, ?_, h2', h3'⟩, h4'⟩
        split_ifs <;> simp [hj, hd]

theorem fp_step (g : Eng) (hg : Sound g) (s : Store) (t : Tx) (hi : FPInv g s) : FPInv g (step g s t) := by
  cases t with
  | reg run ver key u tmo =>
    simp only [step, regW]
    by_cases h0 : regOk g s run tmo = true
    · simp only [FPInv, h0, ↓reduceIte, hg.one, Bool.true_eq_false, and_false, and_true]
      intro j w hw hs
      by_cases hj : j = run
      · subst hj
        simp only [put_self, Option.some.injEq] at hw; subst hw
        simp only at hs
        refine ⟨le_rfl, ⟨_, by simp [hs], min_le_left _ _, min_le_right _ _⟩, fun _ => ?_⟩
        exact regSt_waiting hs
      · simp only [put_ne _ _ hj] at hw
        obtain ⟨h1', ⟨d, hd, h2', h3'⟩, h4'⟩ := hi j w hw hs
        refine ⟨h1', ⟨d, ?_, h2', h3'⟩, h4'⟩
        split_ifs <;> simp [hj, hd]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hi
  | ins run => simp only [step, hg.one, ↓reduceIte]; exact hi
  | write key r =>
    intro j w hw hs
    obtain ⟨h1', h2', h4'⟩ := hi j w hw hs
    refine ⟨h1', h2', fun hlt => ?_⟩
    by_cases hk : w.key = key
    · simp only [step, hk, put_self] at hlt; omega
    · simpa [step, stored, hk] using h4' (by simpa [step, hk] using hlt)
  | tick d =>
    intro j w hw hs
    obtain ⟨h1', h2', h4'⟩ := hi j w hw hs
    exact ⟨by simp only [step]; omega, h2', h4'⟩
  | claim run => simp only [step]; split <;> exact hi
  | settle run => exact fp_settle g hg s run false hi
  | poll run =>
    simp only [step]
    split
    · split_ifs
      · exact fp_settle g hg s run true hi
      · exact hi
    · exact hi
  | send run => simp only [step]; split <;> (try split_ifs) <;> exact hi
  | activate v => exact hi
  | retire v => exact hi

theorem fp_inv (g : Eng) (hg : Sound g) (h : List Tx) : FPInv g (exec g h) :=
  exec_inv g (FPInv g) (fun _ _ h => by simp [init] at h) (fp_step g hg) h

/-- Law: "mất một lần đánh thức thì chỉ chậm tối đa P", with every wake row lost (the history `h` is any, a delivered
wake row or none) and the run's poll row delivered: right after that delivery a run still waiting is before its
deadline (so a delivery at or after the deadline has moved it out of `waiting`), its last live judgement is less than
`P` old, and so a record that judges `until` TRUE and was last written `P` or more before has been matched. -/
theorem leaves_waiting_by_deadline_plus_P (g : Eng) (hg : Sound g) (hP : 0 < g.P) (h : List Tx) (run : ℕ) (w : Wait)
    (hw : (exec g (h ++ [.poll run])).waits run = some w) (hs : w.st = .waiting) :
    (exec g (h ++ [.poll run])).now < w.dl ∧ (exec g (h ++ [.poll run])).now < w.seen + g.P ∧
      ((exec g (h ++ [.poll run])).wt w.key + g.P ≤ (exec g (h ++ [.poll run])).now →
        stored (exec g (h ++ [.poll run])) w ≠ some true) := by
  have hfp' := fp_inv g hg (h ++ [.poll run]) run w hw hs
  have key : (exec g (h ++ [.poll run])).now < w.dl ∧ (exec g (h ++ [.poll run])).now < w.seen + g.P := by
    rw [exec_snoc] at hw ⊢
    have hfp := fp_inv g hg h
    generalize exec g h = s at hw hfp
    simp only [step] at hw ⊢
    split at hw
    · rename_i d hd
      split_ifs at hw ⊢ with hdue
      · rcases settle_cases g hg s run true with ⟨hn, he⟩ | ⟨w0, hw0, hs0, he⟩
        · rw [he] at hw; exact absurd hs (hn w hw)
        · rw [he] at hw
          rw [show (settle g s run true).now = s.now from by rw [he]; exact (decideW_sent g s run w0 _ _ _ true).2.2.2.1]
          have h1 : stays (decSt w0 (s.recs w0.key) s.now (stored s w0 == some true)) true = false := by
            simp [stays]
          simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte, put_self, Option.some.injEq] at hw
          subst hw
          split_ifs at hs ⊢ with hx
          · exact ⟨(decSt_waiting hx).2.2, by simp; omega⟩
          · simp at hs; exact absurd hs hx
      · obtain ⟨-, ⟨d', hd', h2, h3⟩, -⟩ := hfp run w hw hs
        rw [hd] at hd'; cases hd'
        exact ⟨by omega, by omega⟩
    · rename_i hn
      obtain ⟨-, ⟨d', hd', -⟩, -⟩ := hfp run w hw hs
      rw [hn] at hd'; cases hd'
  refine ⟨key.1, key.2, fun hle => hfp'.2.2 (by omega)⟩

/-! ## The write's wake, the registration's check -/

theorem mem_wakeRuns (g : Eng) (hr : g.route = true) (hf : g.fresh = true) (s : Store) (run key : ℕ) (w : Wait)
    (hi : run ∈ s.ids) (hw : s.waits run = some w) (hk : w.key = key) (hs : w.st = .waiting) :
    run ∈ wakeRuns g s key := by
  simp [wakeRuns, hi, hw, hk, hs, hr, hf]

/-- Law: "Duyệt trước khi run tới bước chờ thì run thấy ngay; một lần ghi chạy đồng thời thì ... lần thử lại thấy bên kia";
"Mỗi lần ghi bản ghi có dòng `waiting` để lại một dòng outbox mới cho engine": the registration's own check matches a
record that judges `until` TRUE when the registration is serialized; and a write serialized after the registration
that makes `until` TRUE finds the run already decided or itself leaves a NEW wake row for it (in the rows that write
appended, whatever wake rows the run already had: control `dedupe_loses_wake`). -/
theorem no_lost_wake (g : Eng) (hg : Sound g) (h₁ h₂ : List Tx) (run ver key : ℕ) (u : U) (tmo : ℕ) (r : R)
    (hn : (exec g h₁).waits run = none) (ht : 0 < tmo) (hm : tmo ≤ g.maxT) (hr : judge u r = some true) :
    ((exec g h₁).recs key = some r → stOf (exec g (h₁ ++ [.reg run ver key u tmo])) run = some .matched) ∧
    ∃ w, (exec g (h₁ ++ .reg run ver key u tmo :: h₂)).waits run = some w ∧ w.key = key ∧ w.u = u ∧
      (w.st ≠ .waiting ∨
        (run, some true) ∈ (exec g (h₁ ++ .reg run ver key u tmo :: h₂ ++ [.write key (some r)])).wakes.drop
          (exec g (h₁ ++ .reg run ver key u tmo :: h₂)).wakes.length) := by
  have hp := (ids_inv g hg h₁).2 run
  have h0 : regOk g (exec g h₁) run tmo = true := by
    simp [regOk, hn, hp, ht, hm]
  have hreg : (exec g (h₁ ++ [.reg run ver key u tmo])).waits run =
      some ⟨ver, key, u, (exec g h₁).now, (exec g h₁).now + tmo, (exec g h₁).now, regSt (exec g h₁) key u⟩ := by
    rw [exec_snoc]; simp [step, regW, h0, hg.one]
  refine ⟨fun hk => ?_, ?_⟩
  · rw [stOf, hreg]; simp [regSt, hk, hr]
  · obtain ⟨w, hw, -, hk, hu, -, -⟩ := wait_fixed g hg (h₁ ++ [.reg run ver key u tmo]) h₂ run _ hreg
    have he : h₁ ++ Tx.reg run ver key u tmo :: h₂ = (h₁ ++ [.reg run ver key u tmo]) ++ h₂ := by simp
    rw [he]
    simp only at hk hu
    refine ⟨w, hw, hk, hu, ?_⟩
    by_cases hs : w.st = .waiting
    · right
      rw [exec_snoc]
      have hids := (ids_inv g hg ((h₁ ++ [.reg run ver key u tmo]) ++ h₂)).1 run w hw
      have hmem := mem_wakeRuns g hg.route hg.fresh _ run key w hids hw hk hs
      simp only [step, List.drop_left, List.mem_map]
      have hw' : (exec g (h₁ ++ Tx.reg run ver key u tmo :: h₂)).waits run = some w := by rw [he]; exact hw
      exact ⟨run, hmem, by simp [hw', hu, hr]⟩
    · exact Or.inl hs

/-! ## Level, not edge; undetermined keeps waiting -/

/-- Law: "Duyệt rồi rút lại trước khi run thức thì run không chạy tiếp. Event chỉ nói bản ghi nào đổi; trạng thái đã lưu
của bản ghi quyết định": a settle (a wake row or the poll row) whose read of the stored record does not make `until`
TRUE leaves a waiting run waiting before its deadline, writes no `matched` and sends nothing, whatever writes came
before. -/
theorem level_not_edge (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (w : Wait) (hw : s.waits run = some w)
    (hs : w.st = .waiting) (hr : (s.recs w.key).isSome) (hn : stored s w ≠ some true) (hd : s.now < w.dl)
    (t : Tx) (ht : t = .settle run ∨ t = .poll run) :
    stOf (step g s t) run = some .waiting ∧ (step g s t).sent = s.sent ∧ (step g s t).mlog = s.mlog := by
  have hx : decSt w (s.recs w.key) s.now (stored s w == some true) = .waiting := by
    obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 hr
    rw [hr']; exact decSt_of (by simpa using hn) hd
  have hset : ∀ rp, stOf (settle g s run rp) run = some .waiting ∧ (settle g s run rp).sent = s.sent ∧
      (settle g s run rp).mlog = s.mlog := by
    intro rp
    rcases settle_cases g hg s run rp with ⟨hn', -⟩ | ⟨w0, hw0, hs0, he⟩
    · exact absurd hs (hn' w hw)
    · rw [hw] at hw0; cases hw0
      rw [he]
      by_cases h1 : stays (decSt w (s.recs w.key) s.now (stored s w == some true)) rp = true
      · rw [decideW_stay g s run w _ _ _ rp h1]; exact ⟨by simp [stOf, hw, hs], rfl, rfl⟩
      · simp only [decideW, h1, Bool.false_eq_true, ↓reduceIte]
        simp [hx, stOf, hs]
  rcases ht with rfl | rfl
  · exact hset false
  · simp only [step]
    split
    · split_ifs
      · exact hset true
      · exact ⟨by simp [stOf, hw, hs], rfl, rfl⟩
    · exact ⟨by simp [stOf, hw, hs], rfl, rfl⟩

/-- Law (QUESTIONS L3 (b)): "an `until` that cannot be computed keeps waiting, the deadline ends it, nothing is sent":
on a stored record where `until` is undetermined, a settle before the deadline leaves the run waiting and sends
nothing; a settle at or after the deadline writes `timeout`. -/
theorem undetermined_keeps_waiting (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (w : Wait) (r : R)
    (hw : s.waits run = some w) (hs : w.st = .waiting) (hr : s.recs w.key = some r) (hu : judge w.u r = none) :
    (∀ t, (t = .settle run ∨ t = .poll run) → s.now < w.dl →
      stOf (step g s t) run = some .waiting ∧ (step g s t).sent = s.sent) ∧
    (w.dl ≤ s.now → stOf (step g s (.settle run)) run = some .timeout) := by
  have hn : stored s w ≠ some true := by simp [stored, hr, hu]
  refine ⟨fun t ht hd => ?_, fun hd => ?_⟩
  · obtain ⟨h1, h2, -⟩ := level_not_edge g hg s run w hw hs (by simp [hr]) hn hd t ht
    exact ⟨h1, h2⟩
  · simp only [step]
    rcases settle_cases g hg s run false with ⟨hn', -⟩ | ⟨w0, hw0, hs0, he⟩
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

/-- Law (draft §4: an `until` reading a Secret field is refused at save): with `until` blind to the Secret fields, two
stores whose record `key` differs only in Secret fields give the same registration status and the same status after a
settle (a wake row's or the poll row's): a Secret value never steers whether a run continues, waits or times out. -/
theorem secret_never_steers_wait (g : Eng) (hg : Sound g) (sec : ℕ → Bool) (s : Store) (key : ℕ) (r r' : R)
    (hk : s.recs key = some r) (ha : AgreeOff sec r r') (run : ℕ) (rp : Bool) (u : U) (hu : Blind sec u)
    (hb : ∀ w, s.waits run = some w → Blind sec w.u) :
    regSt s key u = regSt { s with recs := put s.recs key (some r') } key u ∧
    stOf (settle g s run rp) run = stOf (settle g { s with recs := put s.recs key (some r') } run rp) run := by
  refine ⟨by simp [regSt, hk, hu r r' ha], ?_⟩
  rw [settle_sound g hg, settle_sound g hg]
  rcases hw : s.waits run with _ | w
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
/-- Run 0 of version 1 waits on record 7 until `status eq approved`, timeout 60 minutes. -/
def regA : Tx := .reg 0 1 7 uA 60

/-- Witness: "approved before the run reaches the wait: the run sees it at once" and pays once. -/
theorem approved_before_registering :
    stOf (exec z0 [.write 7 (some rA), regA, .send 0, .send 0]) 0 = some .matched ∧
      (exec z0 [.write 7 (some rA), regA, .send 0, .send 0]).sent = [0] := by decide +kernel

/-- Witness: approved while waiting: the write leaves a wake row, its settle matches, the step is sent once. -/
theorem wake_then_settle :
    let h := [.write 7 (some rP), regA, .write 7 (some rA), .settle 0, .send 0, .send 0]
    (exec z0 h).wakes = [(0, some true)] ∧ stOf (exec z0 h) 0 = some .matched ∧ (exec z0 h).sent = [0] ∧
      (exec z0 h).mlog = [(0, some true)] := by decide +kernel

/-- Witness (`leaves_waiting_by_deadline_plus_P`): the wake row of the approval is never delivered; the run's poll row,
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

/-- Witness (QUESTIONS L3 (b)): the status NULL: undetermined; the poll at 5 keeps it waiting, at 60 it times out. -/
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
    stOf (exec z0 [.write 7 (some rP), .reg 0 1 7 uA 129601]) 0 = none ∧
      stOf (exec z0 [.write 7 (some rP), .reg 0 1 7 uA 129600]) 0 = some .waiting := by decide +kernel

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
activated while run 0 (version 1) waits; the approval wakes nobody. z0 wakes it. -/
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

/-- Control (`no_lost_wake`, `fresh` off): "an engine that leaves no wake row for a run that already has one": approve
(row 1), revert (no row), the settle of row 1 reads pending and stays, approve again: no new row, and the run waits on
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
60 finds it not due, and the run is still waiting at its deadline. z0's wake settle writes nothing: the poll row (due
at 5) times it out at 60. -/
theorem wake_reschedules_past_deadline :
    let h := [.write 7 (some rP), regA, .tick 58, .write 7 (some rP), .settle 0, .tick 2, .poll 0]
    stOf (exec { own := false } h) 0 = some .waiting ∧ (exec { own := false } h).now = 60 ∧
      stOf (exec z0 h) 0 = some .timeout := by decide +kernel

/-- `until` `field3 eq 1`; field 3 is Secret. -/
def uS : U := .cmp .eq (.col 3) (.lit 1)
def recT (v : Option ℚ) : R := ⟨fun f => if f = 3 then v else none, fun _ => none⟩

/-- Control (`secret_never_steers_wait`, `Blind` dropped): an `until` that reads a Secret field: on two records equal
but in that field one run continues and the other waits, so the run's progress leaks a bit of the Secret. It is the
`until` the publish refuses (`Conditions.secret_field_steers`). -/
theorem secret_until_steers :
    stOf (exec z0 [.write 7 (some (recT (some 1))), .reg 0 1 7 uS 60]) 0 = some .matched ∧
      stOf (exec z0 [.write 7 (some (recT (some 2))), .reg 0 1 7 uS 60]) 0 = some .waiting ∧
      AgreeOff (fun f => decide (f = 3)) (recT (some 1)) (recT (some 2)) :=
  ⟨by decide +kernel, by decide +kernel, fun f hf => by simp_all [recT]⟩

end Z0laws.FlowWait

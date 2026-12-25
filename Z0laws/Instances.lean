import Z0laws.Runner

/-!
# Instances: an orphan is a row whose handler no live instance of the deployment runs (W6-OR)

G7's orphan was judged by the instance that served the discard: a row whose handler is not among THAT instance's
handlers. With two instances that run different handler sets (a rolling deploy), the discard served by one deletes a
row the other runs (deferred.md, "The outbox orphan is judged per instance"; control `per_instance_orphan_loses`). The
orphan is now the deployment's: a registry `z0_outbox_instances` holds one row per instance, the handlers it runs and
its last heartbeat on PostgreSQL's clock, and a handler is live while some row that names it beat within the bound `B`.

Model. One row of one (message, handler `h`), with the lease `L`, is `Runner.lean`'s timed row (`LS`, `lstep`, `dstep`,
reused); the registry is a list of instances (`Inst`: an id, its handlers, its last heartbeat). Events, in one serial
order: a heartbeat (`beat i H now`: instance `i` upserts its handlers `H` and `beat_at = now`), a graceful stop
(`leave i`: its row deleted), a claim by runner `r` of instance `i` (fenced: only while `i` is live and runs `h`), the
end of a handler (Runner's `stop`), and a discard (the orphan: no live instance runs `h`, and `Runner.dstep`'s lease
guard). The discarding instance does not appear: the judgement is the registry's. Every instant is PostgreSQL's (one
clock, as `Runner.lean`'s lease model; `go_clock_behind_loses` shows a heartbeat stamped by an instance's clock fails).

Laws.
* `live_instance_keeps_row`: a row whose handler some live instance runs (its last heartbeat named the handler, within
  `B` of the discard) is never deleted as an orphan, whichever instance serves the discard, from any state.
* `orphan_within_bound` (liveness under a bound): if no heartbeat that names `h` comes after `T`, every discard after
  `T + B + L` (and after the row's last transaction) deletes the row: the instances' entries are stale by `T + B`,
  and the fenced claim gives no lease past `T + B + L`.
* `dead_claim_released` and `taken_once`: a claim whose lease ran out is released whatever its instance's heartbeat (the
  lease alone releases it): a runner of a live instance that runs `h` takes it, a runner of an instance that is not
  live takes nothing, and with no live instance the discard deletes it; on every reachable state the row has at most
  one handler inside its lease and no discard deletes it while one is (`Runner.lease_exclusive_per_handler` and
  `Runner.orphan_discard_keeps_live_lease`, carried by `row_lrun`), so no delivery beyond Runner's at-least-once.
* `restart_changed_set`: after a restart with a changed handler set, a handler is live iff the new process runs it (until
  its beat ages by `B`) or another live entry does; a graceful restart (`leave`) drops the old set at once, a crash
  leaves the old entry live until its last beat plus `B` (then `orphan_within_bound`).
* `purge_keeps_live`: the purge of registry entries older than `K ≥ B` at the instant `p` changes no liveness at any
  instant `d ≥ p`.
Controls: `per_instance_orphan_loses` (G7's judgement by one instance's own handlers deletes a row another live instance
runs: `live_instance_keeps_row` fails), `go_clock_behind_loses` (a heartbeat stamped by an instance clock 40 behind
PostgreSQL's makes a live instance look dead: `live_instance_keeps_row` fails), `unbounded_liveness_never_orphan` (a
registered instance live for ever: `orphan_within_bound` fails), `unfenced_claim_never_orphan` (a claim not fenced by
its instance's heartbeat: a late instance keeps the row held past any bound, `orphan_within_bound` fails),
`start_guard_never_orphan` (G7's start guard kept beside the registry: whether a row becomes an orphan then depends on
which instance serves the discard, so `orphan_within_bound`, stated for any serving instance, fails; while the writer
is live the registry already keeps the row, must 3; so W6-OR deletes the guard).

What these laws do NOT say. That a running instance beats on time: "live" is the heartbeat, by definition. An instance
whose heartbeat is late by more than `B` is not live: its runners claim nothing (the fence) and its handlers' rows may
be discarded; a write it commits in that window (writes are SERIALIZABLE and never read the registry) leaves a row that
is an orphan if no live instance runs its handler. The write is not modelled: that a new row is kept is
`live_instance_keeps_row` with must 3 (the writer beats before its first write), not one theorem. A rolling deploy or a
rollback that leaves no instance of a handler for more than `B` makes its rows discardable (docs/outbox.md says so).
The extend of a lease (`Outbox.lean`'s `extend`) is not modelled on the timed row: `orphan_within_bound` needs every
write of a future `claimed_until` to be fenced (must 10). Which instance a runner belongs to is not modelled: in
`claim i r now` the instance `i` is the claiming process's own id (must 5's `$me`). That a discard is wise: it is an
operator's act, judged by rows.

The world the Go must make true (each a Go test in PostgreSQL; every statement on `z0_outbox` and
`z0_outbox_instances` is ONE READ COMMITTED statement, Calvin 2026-12-04's exception kept, and no SERIALIZABLE
transaction reads either table):
1. The registry `z0_outbox_instances (id uuid PRIMARY KEY, handlers text[] NOT NULL, beat_at timestamptz NOT NULL)`.
   Test: the test that no SERIALIZABLE transaction reads `z0_outbox` (A6) covers this table too.
2. A heartbeat is ONE statement `INSERT ... VALUES ($me, $handlers, now()) ON CONFLICT (id) DO UPDATE SET handlers =
   EXCLUDED.handlers, beat_at = now()` (`upsert`): `beat_at` is PostgreSQL's `now()`, never a Go time. Test: with the
   runner's `Now` a day off, `beat_at` lies between two `SELECT now()` around the beat (`go_clock_behind_loses`).
3. An instance has a fresh id per process; it beats once, synchronously, before its first write that can enqueue (the
   start's seeds, a plugin's init writes, schedules and flows, requests) and before its first runner, then every `P`.
   `B` and `P` are deployment-wide constants with `B >= 3P` (no theorem needs it: it only limits a live instance
   looking dead; a deploy that changes them keeps `B_new >= 3 P_old`); the bound of `orphan_within_bound` is `B + L`.
   Test: after the start the registry holds the instance's row with exactly its handler names, and a write of the
   start (a seed) finds that row there already.
4. A graceful stop deletes the instance's row (`leave`: `DELETE ... WHERE id = $me`) after its runners, its server's
   drain and its heartbeat loop have stopped (a beat after it would put the row back; a write after it leaves an orphan
   at once). Test: after `Close` the row is gone and no beat puts it back, and a pending row of a handler only that
   instance ran is discarded at once (`restart_changed_set`).
5. The claim is fenced (`runsLive`): `claimSQL`'s WHERE adds `EXISTS (SELECT 1 FROM z0_outbox_instances WHERE id = $me
   AND $handler = ANY(handlers) AND beat_at >= now() - B)`. Test: with the instance's `beat_at` set to `now() - B - 1s`,
   `Claim` returns nothing and the row is unchanged; after a beat it claims (`unfenced_claim_never_orphan`).
6. The discard's orphan (`liveFor`): `NOT EXISTS (SELECT 1 FROM z0_outbox_instances WHERE z0_outbox.handler =
   ANY(handlers) AND beat_at >= now() - B) AND (status <> 'claimed' OR claimed_until < now())`, beside `status =
   'dead'`; `Store.Handlers`, `Store.Started` and the start guard (`enqueued_at < $start`) are deleted. Tests: two fresh
   registry rows A {h1, h2} and B {h1}: a discard of a pending `h2` row is 409 `not_dead` whichever instance serves it
   (`live_instance_keeps_row`, `per_instance_orphan_loses`); with A's `beat_at` at `now() - B - 1s` the same discard
   deletes it (`orphan_within_bound`), also for a row enqueued after the serving instance started
   (`start_guard_never_orphan`); with no live instance and `claimed_until` in the future it is 409 and keeps
   `claimed_by`, `attempts` and `claimed_until`. The `NOT EXISTS` reads the registry at the statement's snapshot, not
   at the row lock (READ COMMITTED rechecks only the row): a beat, a claim and a failed handler run between the snapshot
   and the lock end as discard-first (the lease guard is rechecked, so a live lease is still kept); a test does not
   expect a beat committed after the snapshot to save the row.
7. Restart (`restart_changed_set`): A leaves and A' beats with {h1}: a pending `h2` row is discarded at once and an `h1`
   row is 409; A crashes (no leave) and A' beats with {h1}: the `h2` row is 409 until A's `beat_at + B`, then deleted.
8. A dead instance's claim (`dead_claim_released`, `taken_once`): a row claimed by a runner of an instance whose
   `beat_at` is stale, `claimed_until` in the past: a runner of a live instance that runs the handler claims it
   (`attempts + 1`, its own `claimed_by`, a new `claimed_until`), the stale instance's runner claims nothing, and with
   no live instance the discard deletes it; a `Discard` racing a live runner's `Claim` (`-count=20`): the row is gone
   and the claim takes nothing, or the claim holds it and the discard is 409, never both.
9. Liveness compares `beat_at` with `now()` only, both PostgreSQL's; no Go time enters it. `claimed_until` is still
   written from the runner's Go clock (`Runner.lean`'s clock assumption, unchanged), so in Go the bound is
   `T + B + L + skew` when a runner's clock runs ahead (the safe direction: a row kept longer); the tests of musts 6
   and 7 put their instants well past the bound, never at `T + B + L + 1`.
10. `claimed_until` is set to a future time only by `claimSQL`, which is fenced (must 5); an extend of the lease, if one
   is built (`Outbox.lean`'s `extend`), carries the same `EXISTS` fence as the claim, or a runner of an instance whose
   heartbeat stopped extends its lease for ever and every discard is 409. Test: no statement on `z0_outbox` but
   `claimSQL` writes `claimed_until` other than to NULL.
11. The registry is purged: entries with `beat_at < now() - K`, `K >= B` (a constant), are deleted by the hourly prune,
   ONE READ COMMITTED statement (`purge_keeps_live`: no liveness changes). Test: after the prune an entry older than `K`
   is gone and a fresh one stays.
-/

namespace Z0laws.Instances

open Z0laws.Runner

/-- One row of the registry `z0_outbox_instances`: an instance (one process), the handlers it runs, its last heartbeat
(`beat_at`, PostgreSQL's `now()`). -/
structure Inst where
  id : ℕ
  hs : List ℕ
  hb : ℕ
deriving DecidableEq

abbrev Reg := List Inst

/-- The heartbeat of instance `i` with its handlers `H` at the database instant `now`: `INSERT ... ON CONFLICT (id) DO
UPDATE SET handlers = EXCLUDED.handlers, beat_at = now()`. -/
def upsert (i : ℕ) (H : List ℕ) (now : ℕ) (reg : Reg) : Reg := ⟨i, H, now⟩ :: reg.filter (·.id ≠ i)

/-- An entry is live at `now` while its heartbeat is no older than `B`: `beat_at >= now() - B`. -/
def fresh (B now : ℕ) (x : Inst) : Bool := decide (now ≤ x.hb + B)

/-- Some live instance runs handler `h` at `now` (the discard's `EXISTS`). -/
def liveFor (B now h : ℕ) (reg : Reg) : Bool := reg.any fun x => decide (h ∈ x.hs) && fresh B now x

/-- Instance `i` is live at `now` and runs `h` (the claim's fence). -/
def runsLive (B now i h : ℕ) (reg : Reg) : Bool :=
  reg.any fun x => decide (x.id = i) && decide (h ∈ x.hs) && fresh B now x

/-- The row of one (message, handler `h`) (`none`: deleted) and the registry. -/
structure IS where
  row : Option LS
  reg : Reg
deriving DecidableEq

/-- A heartbeat, a graceful stop, a claim by runner `r` of instance `i`, the end of runner `r`'s handler, a discard. -/
inductive IAct
  | beat (i : ℕ) (H : List ℕ) (now : ℕ)
  | leave (i : ℕ)
  | claim (i r now : ℕ)
  | stop (r now : ℕ) (o : LOut)
  | discard (now : ℕ)

/-- One statement. A claim runs only while its instance is live and runs `h`, then is Runner's claim; a discard is a
no-op while some live instance runs `h`, else Runner's discard (its lease guard). -/
def istep (h L B : ℕ) (s : IS) : IAct → IS
  | .beat i H now => ⟨s.row, upsert i H now s.reg⟩
  | .leave i => ⟨s.row, s.reg.filter (·.id ≠ i)⟩
  | .claim i r now => if runsLive B now i h s.reg then ⟨dstep L 0 s.row (.run (.claim r now)), s.reg⟩ else s
  | .stop r now o => ⟨dstep L 0 s.row (.run (.stop r now o)), s.reg⟩
  | .discard now => if liveFor B now h s.reg then s else ⟨dstep L 0 s.row (.discard now), s.reg⟩

def irun (h L B : ℕ) (s : IS) (as : List IAct) : IS := as.foldl (istep h L B) s

/-- The row written (free, due at `0`), and no instance yet. -/
def is0 : IS := ⟨some ls0, []⟩

/-- A heartbeat or a stop of instance `i`. -/
def touches (i : ℕ) : IAct → Bool
  | .beat j _ _ => decide (j = i)
  | .leave j => decide (j = i)
  | _ => false

/-! ## The row is Runner's row -/

/-- On every reachable state the row is deleted, or it is Runner's timed row after some runner transactions. -/
theorem row_lrun (h L B : ℕ) (as : List IAct) :
    (irun h L B is0 as).row = none ∨ ∃ bs, (irun h L B is0 as).row = some (lrun L (fun _ => 0) ls0 bs) := by
  have key : ∀ (o : Option LS), (o = none ∨ ∃ bs, o = some (lrun L (fun _ => 0) ls0 bs)) → ∀ x : LAct,
      (dstep L 0 o (.run x) = none ∨ ∃ bs, dstep L 0 o (.run x) = some (lrun L (fun _ => 0) ls0 bs)) := by
    rintro o (rfl | ⟨bs, rfl⟩) x
    · exact Or.inl rfl
    · exact Or.inr ⟨bs ++ [x], by simp [dstep, lrun, List.foldl_append]⟩
  suffices ∀ (as : List IAct) (s : IS), (s.row = none ∨ ∃ bs, s.row = some (lrun L (fun _ => 0) ls0 bs)) →
      ((irun h L B s as).row = none ∨ ∃ bs, (irun h L B s as).row = some (lrun L (fun _ => 0) ls0 bs)) from
    this as is0 (Or.inr ⟨[], rfl⟩)
  intro as
  induction as with
  | nil => intro s hs; exact hs
  | cons a as ih =>
    intro s hs
    apply ih
    cases a with
    | beat i H now => exact hs
    | leave i => exact hs
    | claim i r now =>
      simp only [istep]; split_ifs
      · exact key _ hs _
      · exact hs
    | stop r now o => exact key _ hs _
    | discard now =>
      simp only [istep]; split_ifs
      · exact hs
      · rcases hs with h0 | ⟨bs, hb⟩
        · left; simp [h0, dstep]
        · simp only [hb, dstep]; split_ifs
          · exact Or.inl rfl
          · exact Or.inr ⟨bs, rfl⟩

/-- A discard that leaves Runner's row as it is leaves the whole state as it is. -/
theorem discard_keeps {h L B : ℕ} {s : IS} {x : LS} {d : ℕ} (hx : s.row = some x)
    (hk : dstep L 0 (some x) (.discard d) = some x) : istep h L B s (.discard d) = s := by
  obtain ⟨row, reg⟩ := s
  simp only at hx; subst hx
  simp only [istep]; split_ifs
  · rfl
  · rw [hk]

/-! ## `live_instance_keeps_row` -/

theorem mem_step {h L B : ℕ} {s : IS} {x : Inst} (hx : x ∈ s.reg) (a : IAct) (ha : touches x.id a = false) :
    x ∈ (istep h L B s a).reg := by
  cases a with
  | beat j H now =>
    simp only [touches, decide_eq_false_iff_not] at ha
    simp only [istep, upsert, List.mem_cons, List.mem_filter]
    exact Or.inr ⟨hx, by simpa using Ne.symm ha⟩
  | leave j =>
    simp only [touches, decide_eq_false_iff_not] at ha
    simp only [istep, List.mem_filter]
    exact ⟨hx, by simpa using Ne.symm ha⟩
  | claim i r now => simp only [istep]; split_ifs <;> exact hx
  | stop r now o => exact hx
  | discard now => simp only [istep]; split_ifs <;> exact hx

theorem mem_run {h L B : ℕ} {x : Inst} : ∀ (post : List IAct) (s : IS), x ∈ s.reg →
    (∀ a ∈ post, touches x.id a = false) → x ∈ (irun h L B s post).reg := by
  intro post
  induction post with
  | nil => intro s hx _; exact hx
  | cons a post ih =>
    intro s hx hp
    exact ih _ (mem_step hx a (hp a List.mem_cons_self)) (fun b hb => hp b (List.mem_cons_of_mem _ hb))

/-- Rule (W6-OR): "a row whose handler some live instance runs is never an orphan". From any state, after any
statements `pre`, a heartbeat of instance `i` naming handler `h` at the database instant `t`, and any statements
`post` with no later heartbeat or stop of `i` (other instances may beat, stop or restart, runners may claim and end,
discards may run), a discard at any instant `d ≤ t + B` (instance `i` is live then) changes nothing, whichever instance
serves it. Controls: `per_instance_orphan_loses` (the judgement by the serving instance's own handlers),
`go_clock_behind_loses` (the heartbeat stamped by the instance's clock). Go tests: musts 2, 6. -/
theorem live_instance_keeps_row (h L B : ℕ) (s : IS) (pre post : List IAct) (i : ℕ) (H : List ℕ) (t d : ℕ)
    (hh : h ∈ H) (hpost : ∀ a ∈ post, touches i a = false) (hd : d ≤ t + B) :
    istep h L B (irun h L B s (pre ++ .beat i H t :: post)) (.discard d) =
      irun h L B s (pre ++ .beat i H t :: post) := by
  have hm : (⟨i, H, t⟩ : Inst) ∈ (irun h L B s (pre ++ .beat i H t :: post)).reg := by
    have : irun h L B s (pre ++ .beat i H t :: post) =
        irun h L B (istep h L B (irun h L B s pre) (.beat i H t)) post := by
      simp [irun, List.foldl_append]
    rw [this]
    exact mem_run post _ (by simp [istep, upsert]) hpost
  have hl : liveFor B d h (irun h L B s (pre ++ .beat i H t :: post)).reg = true :=
    List.any_eq_true.2 ⟨_, hm, by simp [hh, fresh, hd]⟩
  simp only [istep, hl, if_true]

/-! ## `orphan_within_bound` -/

/-- Every registry entry that names `h` beat at or before `T`, and every lease of the row ends by `T + B + L`. -/
def Bounded (h L B T : ℕ) (s : IS) : Prop :=
  (∀ x ∈ s.reg, h ∈ x.hs → x.hb ≤ T) ∧ ∀ y, s.row = some y → ∀ r u, y.st = .held r u → u ≤ T + B + L

/-- The end of a handler never makes a row held that was not held so. -/
theorem stop_held {L r now : ℕ} {o : LOut} {y : LS} {r' u : ℕ}
    (h : (lstep L (fun _ => 0) y (.stop r now o)).st = .held r' u) : y.st = .held r' u := by
  simp only [lstep] at h
  split_ifs at h
  · rcases o with _ | _ | T | _ <;> rcases hs : y.st with d | ⟨r'', u'⟩ | _ <;> simp only [hs] at h <;>
      (try split_ifs at h) <;> first | exact h | (cases h <;> rfl)
  · exact h

theorem bounded_step {h L B T : ℕ} {s : IS} (hs : Bounded h L B T s) (a : IAct)
    (ha : ∀ i H t, a = .beat i H t → h ∈ H → t ≤ T) : Bounded h L B T (istep h L B s a) := by
  obtain ⟨hreg, hrow⟩ := hs
  cases a with
  | beat i H now =>
    refine ⟨fun x hx hx' => ?_, hrow⟩
    simp only [istep, upsert, List.mem_cons, List.mem_filter] at hx
    rcases hx with rfl | ⟨hx, _⟩
    · exact ha i H _ rfl hx'
    · exact hreg x hx hx'
  | leave i =>
    exact ⟨fun x hx hx' => hreg x (List.mem_filter.1 hx).1 hx', hrow⟩
  | claim i r now =>
    simp only [istep]
    split_ifs with hl
    · refine ⟨hreg, fun y hy r' u hu => ?_⟩
      obtain ⟨x, hx, hxl⟩ := List.any_eq_true.1 hl
      simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at hxl
      have hxT := hreg x hx hxl.1.2
      rcases hr : s.row with _ | y0
      · rw [hr] at hy; cases hy
      · rw [hr] at hy
        simp only [dstep, Option.some.injEq] at hy
        subst hy
        simp only [lstep, Nat.add_zero] at hu ⊢
        split_ifs at hu with hc
        · cases hu; omega
        · exact hrow y0 hr r' u hu
    · exact ⟨hreg, hrow⟩
  | stop r now o =>
    refine ⟨hreg, fun y hy r' u hu => ?_⟩
    rcases hr : s.row with _ | y0
    · simp [istep, hr, dstep] at hy
    · simp only [istep, hr, dstep, Option.some.injEq] at hy
      subst hy
      exact hrow y0 hr r' u (stop_held hu)
  | discard now =>
    simp only [istep]
    split_ifs
    · exact ⟨hreg, hrow⟩
    · refine ⟨hreg, fun y hy r' u hu => ?_⟩
      rcases hr : s.row with _ | y0
      · simp [hr, dstep] at hy
      · simp only [hr, dstep] at hy
        split_ifs at hy <;> cases hy <;> exact hrow _ hr r' u hu

theorem bounded_run {h L B T : ℕ} : ∀ (as : List IAct) (s : IS), Bounded h L B T s →
    (∀ i H t, IAct.beat i H t ∈ as → h ∈ H → t ≤ T) → Bounded h L B T (irun h L B s as) := by
  intro as
  induction as with
  | nil => intro s hs _; exact hs
  | cons a as ih =>
    intro s hs hb
    exact ih _ (bounded_step hs a (fun i H t he hH => hb i H t (he ▸ List.mem_cons_self) hH))
      (fun i H t hm hH => hb i H t (List.mem_cons_of_mem _ hm) hH)

/-- Rule (W6-OR, liveness under a bound): "a row whose handler no live instance runs becomes an orphan within the
heartbeat bound". After any statements from the written row in which no heartbeat that names `h` comes after the
database instant `T` (every instance that ran `h` crashed, stopped, or restarted without it), a discard at any instant
`d > T + B + L`, after the row's last transaction, deletes the row, whatever its status (free, held, delivered): every
registry entry naming `h` is stale by `T + B`, and the fenced claim gave no lease past `T + B + L`. Controls:
`unbounded_liveness_never_orphan`, `unfenced_claim_never_orphan`, `start_guard_never_orphan`. Go tests: musts 5, 6, 7. -/
theorem orphan_within_bound (h L B T : ℕ) (as : List IAct) (hbeat : ∀ i H t, IAct.beat i H t ∈ as → h ∈ H → t ≤ T)
    (d : ℕ) (hd : T + B + L < d) (hc : ∀ y, (irun h L B is0 as).row = some y → y.clock ≤ d) :
    (istep h L B (irun h L B is0 as) (.discard d)).row = none := by
  have hb := bounded_run (L := L) (B := B) as is0 ⟨by simp [is0], by simp [is0, ls0]⟩ hbeat
  generalize irun h L B is0 as = s at hb hc
  obtain ⟨hreg, hrow⟩ := hb
  have hl : liveFor B d h s.reg = false := by
    rw [liveFor, List.any_eq_false]
    intro x hx
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, not_and, not_le]
    intro hx'; have := hreg x hx hx'; omega
  simp only [istep, hl, Bool.false_eq_true, ↓reduceIte]
  rcases hr : s.row with _ | y
  · rfl
  · have hov : leaseOver d y.st = true := by
      rcases hs : y.st with d' | ⟨r, u⟩ | _
      · rfl
      · have := hrow y hr r u hs; simp only [leaseOver, decide_eq_true_eq]; omega
      · rfl
    simp [dstep, hc y hr, hov]

/-! ## A dead instance's claim -/

/-- Rule (W6-OR): "a dead instance's claim is released, and the row is taken once". The model holds no instance of the
holder: a held row names its runner only, so the release cannot depend on the holder's heartbeat; the lease alone
releases it. The content is (1): a held row whose lease ended by `c` (`claimed_until ≤ c`) is taken by a claim made as
an instance that is live and runs `h`, which holds it with a new lease. (2) and (3) are the fence and the discard of
`istep` read off: a claim made as an instance that is not live (the dead one), or that does not run `h`, takes
nothing; with no live instance running `h`, a discard after the lease ended deletes the row. That a runner claims only
as its own process (`i` is must 5's `$me`, never a parameter from outside) is the world's, checked by must 8's test.
Once: `taken_once`. Go test: must 8. -/
theorem dead_claim_released (h L B : ℕ) (s : IS) (y : LS) (hy : s.row = some y) (r u : ℕ) (hu : y.st = .held r u) :
    (∀ j r' c, runsLive B c j h s.reg = true → u ≤ c → y.clock ≤ c →
        (istep h L B s (.claim j r' c)).row.map LS.st = some (.held r' (c + L))) ∧
    (∀ j r' c, runsLive B c j h s.reg = false → istep h L B s (.claim j r' c) = s) ∧
    (∀ d, liveFor B d h s.reg = false → u < d → y.clock ≤ d → (istep h L B s (.discard d)).row = none) := by
  refine ⟨fun j r' c hl huc hcl => ?_, fun j r' c hl => by simp [istep, hl], fun d hl hud hcl => ?_⟩
  · simp [istep, hl, hy, dstep, lstep, hcl, canClaim, hu, huc]
  · simp [istep, hl, hy, dstep, hcl, leaseOver, hu, hud]

/-- Rule (W6-OR): "the row is taken once" (no delivery beyond Runner's at-least-once). On every reachable state the row
has at most one handler inside its lease, and a discard at an instant when a handler is inside its lease leaves the
state as it is (the row not delivered): `Runner.lease_exclusive_per_handler` and
`Runner.orphan_discard_keeps_live_lease` hold with the registry, its fence and the deployment's orphan. So a released
claim is taken by one runner, or deleted by one discard, never both inside one lease. Go test: must 8 (the race). -/
theorem taken_once (h L B : ℕ) (as : List IAct) (x : LS) (hx : (irun h L B is0 as).row = some x) :
    (live x).length ≤ 1 ∧
    ∀ d, (∃ k ∈ x.holds, d < k.stop) → x.st ≠ .delivered →
      istep h L B (irun h L B is0 as) (.discard d) = irun h L B is0 as := by
  rcases row_lrun h L B as with h0 | ⟨bs, hb⟩
  · rw [h0] at hx; cases hx
  · rw [hb] at hx
    have hx' := Option.some.inj hx
    subst hx'
    exact ⟨lease_exclusive_per_handler L bs,
      fun d hl hd => discard_keeps hb (orphan_discard_keeps_live_lease L bs d hl hd)⟩

/-! ## `restart_changed_set` -/

/-- Rule (W6-OR): "a restart with a changed handler set". After a heartbeat of a new process `i'` with the handlers
`H'` at `t`, handler `h` is live at `d` iff `i'` runs it and `d ≤ t + B`, or another entry is live for it; a graceful
restart (the old process `i` left first) has no old entry, a crash restart keeps the old entry until its last beat plus
`B` (then `orphan_within_bound` with `T` that beat). Go test: musts 4, 7. -/
theorem restart_changed_set (h L B : ℕ) (s : IS) (i i' : ℕ) (H' : List ℕ) (t d : ℕ) :
    liveFor B d h (irun h L B s [.leave i, .beat i' H' t]).reg =
      ((decide (h ∈ H') && decide (d ≤ t + B)) || liveFor B d h ((s.reg.filter (·.id ≠ i)).filter (·.id ≠ i'))) ∧
    liveFor B d h (istep h L B s (.beat i' H' t)).reg =
      ((decide (h ∈ H') && decide (d ≤ t + B)) || liveFor B d h (s.reg.filter (·.id ≠ i'))) := by
  constructor <;> simp [irun, istep, upsert, liveFor, fresh]

/-- Non-vacuity of `restart_changed_set`: process `0` runs handlers `0` and `1` and beats at `0` (`B = 30`). Restarted
gracefully as `2` with `[1]` at `5`: at `6` handler `0` is not live (its rows are orphans at once) and handler `1` is.
Restarted after a crash: at `6` handler `0` is still live (the old entry), at `31` it is not. -/
example :
    let s := irun 0 60 30 is0 [.beat 0 [0, 1] 0]
    liveFor 30 6 0 (irun 0 60 30 s [.leave 0, .beat 2 [1] 5]).reg = false ∧
    liveFor 30 6 1 (irun 0 60 30 s [.leave 0, .beat 2 [1] 5]).reg = true ∧
    liveFor 30 6 0 (istep 0 60 30 s (.beat 2 [1] 5)).reg = true ∧
    liveFor 30 31 0 (istep 0 60 30 s (.beat 2 [1] 5)).reg = false := by
  decide

/-! ## `purge_keeps_live` -/

/-- The prune of the registry at the instant `p`: entries whose beat is older than `K` go (`DELETE ... WHERE beat_at <
now() - K`). -/
def purgeReg (K p : ℕ) (reg : Reg) : Reg := reg.filter fun x => decide (p ≤ x.hb + K)

/-- Rule (W6-OR, L-4 of the review): "the prune of stale registry entries changes no liveness". With `B ≤ K`, at any
instant `d` at or after the prune's `p`, a handler is live, and an instance is live and runs it, after the prune iff
before it: every entry the prune deletes beat more than `K ≥ B` before `p ≤ d`, so it is not fresh at `d`. Go test:
must 11. -/
theorem purge_keeps_live (B K p d h i : ℕ) (hBK : B ≤ K) (hpd : p ≤ d) (reg : Reg) :
    liveFor B d h (purgeReg K p reg) = liveFor B d h reg ∧ runsLive B d i h (purgeReg K p reg) = runsLive B d i h reg := by
  have key : ∀ x ∈ reg, fresh B d x = true → decide (p ≤ x.hb + K) = true := by
    intro x _ hx; simp only [fresh, decide_eq_true_eq] at hx ⊢; omega
  constructor
  · rw [Bool.eq_iff_iff]; simp only [liveFor, purgeReg, List.any_filter, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨x, hx, -, h2⟩; exact ⟨x, hx, h2⟩
    · rintro ⟨x, hx, h2⟩; exact ⟨x, hx, key x hx h2.2, h2⟩
  · rw [Bool.eq_iff_iff]; simp only [runsLive, purgeReg, List.any_filter, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨x, hx, -, h2⟩; exact ⟨x, hx, h2⟩
    · rintro ⟨x, hx, h2⟩; exact ⟨x, hx, key x hx h2.2, h2⟩

/-- Non-vacuity of `purge_keeps_live`: entries of instances `0` (beat at `0`) and `1` (beat at `90`), `B = 30`,
`K = 60`; the prune at `100` deletes instance `0`'s entry only, and handler `0` is live at `100` (instance `1`) before
and after it. -/
example : purgeReg 60 100 [⟨0, [0], 0⟩, ⟨1, [0], 90⟩] = [⟨1, [0], 90⟩] ∧
    liveFor 30 100 0 [⟨0, [0], 0⟩, ⟨1, [0], 90⟩] = true := by
  decide

/-! ## Non-vacuity -/

/-- Two instances: `0` runs handler `0`, `1` runs handler `1`; both beat at `0`. -/
def two : List IAct := [.beat 0 [0] 0, .beat 1 [1] 0]

/-- Non-vacuity of `live_instance_keeps_row` and `taken_once`: instance `1` beats again at `20`; the discard at `25`
keeps the row of handler `0` (instance `0` is live to `30`). Instance `0`'s runner `5` claims at `0` (lease `60`) and
dies; instance `0` beats no more. At `70` instance `2`, which runs `0`, beats and its runner `6` claims: the row is held
by `6` to `130`, one handler inside its lease, and a discard at `80` keeps it. -/
example :
    istep 0 60 30 (irun 0 60 30 is0 (two ++ [.beat 1 [1] 20])) (.discard 25) = irun 0 60 30 is0 (two ++ [.beat 1 [1] 20]) ∧
    let s := irun 0 60 30 is0 (two ++ [.claim 0 5 0, .beat 2 [0] 70, .claim 2 6 70])
    s.row.map LS.st = some (.held 6 130) ∧ s.row.map (fun x => (live ⟨x.st, x.holds, 80⟩).length) = some 1 ∧
      istep 0 60 30 s (.discard 80) = s := by
  decide

/-- Non-vacuity of `orphan_within_bound` and `dead_claim_released`: instance `0` runs handler `0`, beats at `0`, its
runner `5` claims at `0` (lease `60`), and the instance dies (`T = 0`, `B = 30`, `L = 60`). The discard at `91` deletes
the row; at `50` it keeps it (the instance's entry is stale, but the lease is live). A runner of the dead instance at
`70` takes nothing. -/
example :
    let s := irun 0 60 30 is0 [.beat 0 [0] 0, .claim 0 5 0]
    (istep 0 60 30 s (.discard 91)).row = none ∧ istep 0 60 30 s (.discard 50) = s ∧
      istep 0 60 30 s (.claim 0 7 70) = s := by
  decide

/-! ## Controls -/

/-- G7's discard, judged by the handlers `own` of the instance that serves it (`handler <> ALL($own)`). -/
def g7Discard (h L : ℕ) (own : List ℕ) (s : IS) (d : ℕ) : IS :=
  if h ∈ own then s else ⟨dstep L 0 s.row (.discard d), s.reg⟩

/-- Control (deferred.md, "judged per instance"): "an orphan judged by one instance's own handlers deletes a row another
live instance runs". Instances `0` (handler `0`) and `1` (handler `1`) beat at `0`; the row of handler `0` is pending.
A discard at `10` served by instance `1`: z0's keeps the row (instance `0` is live: `live_instance_keeps_row` with
`t = 0`, `d = 10 ≤ 30`), and instance `0`'s runner `5` claims it at `20` and delivers it; G7's deletes it, and the
claim takes nothing: the message is lost. -/
theorem per_instance_orphan_loses :
    (irun 0 60 30 is0 (two ++ [.discard 10, .claim 0 5 20, .stop 5 21 .ok])).row.map LS.st = some .delivered ∧
    (g7Discard 0 60 [1] (irun 0 60 30 is0 two) 10).row = none ∧
    (irun 0 60 30 (g7Discard 0 60 [1] (irun 0 60 30 is0 two) 10) [.claim 0 5 20, .stop 5 21 .ok]).row = none := by
  decide

/-- The heartbeat stamped by the instance's own clock, `k` behind PostgreSQL's. -/
def istepGoClock (h L B k : ℕ) (s : IS) : IAct → IS
  | .beat i H now => ⟨s.row, upsert i H (now - k) s.reg⟩
  | a => istep h L B s a

/-- Control (clock: liveness judged by the database clock only): "a heartbeat stamped by the instance's clock makes a
live instance look dead". Instance `0` runs handler `0` and beats at the database instant `100`; its clock is `40`
behind. A discard at `100` (`B = 30`): z0's keeps the row (`beat_at = now()`); with `beat_at` from the instance's clock
(`60`) the entry is stale at once and the row is deleted, though the instance beat at that instant. -/
theorem go_clock_behind_loses :
    istep 0 60 30 (irun 0 60 30 is0 [.beat 0 [0] 100]) (.discard 100) = irun 0 60 30 is0 [.beat 0 [0] 100] ∧
    ([IAct.beat 0 [0] 100, .discard 100].foldl (istepGoClock 0 60 30 40) is0).row = none := by
  decide

/-- The discard with liveness unbounded: a registered instance is live for ever. -/
def discardEver (h L : ℕ) (s : IS) (d : ℕ) : IS :=
  if s.reg.any (fun x => decide (h ∈ x.hs)) then s else ⟨dstep L 0 s.row (.discard d), s.reg⟩

/-- Control: "liveness without the bound never makes an orphan". Instance `0` runs handler `0`, beats at `0` and
crashes. z0's discard at `100` deletes the row (`orphan_within_bound`, `T = 0`); with an entry live for ever no discard
ever does. -/
theorem unbounded_liveness_never_orphan :
    (istep 0 60 30 (irun 0 60 30 is0 [.beat 0 [0] 0]) (.discard 100)).row = none ∧
    ∀ d, discardEver 0 60 (irun 0 60 30 is0 [.beat 0 [0] 0]) d = irun 0 60 30 is0 [.beat 0 [0] 0] := by
  refine ⟨by decide, fun d => ?_⟩
  have : (irun 0 60 30 is0 [.beat 0 [0] 0]).reg.any (fun x => decide (0 ∈ x.hs)) = true := by decide
  simp only [discardEver, this, ite_true]

/-- The claim without the fence. -/
def istepNoFence (h L B : ℕ) (s : IS) : IAct → IS
  | .claim _ r now => ⟨dstep L 0 s.row (.run (.claim r now)), s.reg⟩
  | a => istep h L B s a

/-- Control: "a claim not fenced by its instance's heartbeat keeps the row past any bound". Instance `0` runs handler
`0` and beats at `0` only (its heartbeat stops, its runner does not); its runner claims at `100` and a discard comes at
`120 > T + B + L = 90`. z0's fence refuses the claim and the discard deletes the row; unfenced, the claim holds the row
to `160` and the discard keeps it (the runner can claim again at every lease's end, so no bound holds). -/
theorem unfenced_claim_never_orphan :
    (irun 0 60 30 is0 [.beat 0 [0] 0, .claim 0 1 100, .discard 120]).row = none ∧
    ([IAct.beat 0 [0] 0, .claim 0 1 100, .discard 120].foldl (istepNoFence 0 60 30) is0).row.map LS.st =
      some (.held 1 160) := by
  decide

/-- G7's start guard kept: the discarding instance, started at `start`, deletes only a row enqueued before it. -/
def discardStart (h L B start enq : ℕ) (s : IS) (d : ℕ) : IS :=
  if enq < start then istep h L B s (.discard d) else s

/-- Control: "G7's start guard kept beside the registry makes the answer depend on the serving instance". Instance `1`
(handler `1`) starts and beats at `5`; instance `0` (handler `0`) beats and writes the row at `10`, then crashes.
z0's discard at `1000` deletes the row (`orphan_within_bound`, `T = 10`); with the start guard, a discard served by
instance `1` (started at `5`, before the write) never does, while one served by an instance started after `10` would.
So `orphan_within_bound`, stated for any serving instance, fails with the guard; while the writer is live the registry
keeps the row without it (must 3). So W6-OR deletes the start guard. -/
theorem start_guard_never_orphan :
    (istep 0 60 30 (irun 0 60 30 is0 [.beat 1 [1] 5, .beat 0 [0] 10]) (.discard 1000)).row = none ∧
    ∀ d, discardStart 0 60 30 5 10 (irun 0 60 30 is0 [.beat 1 [1] 5, .beat 0 [0] 10]) d =
      irun 0 60 30 is0 [.beat 1 [1] 5, .beat 0 [0] 10] := by
  refine ⟨by decide, fun d => ?_⟩
  simp [discardStart]

end Z0laws.Instances

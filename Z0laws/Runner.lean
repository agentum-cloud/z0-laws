import Z0laws.Outbox

/-!
# Runner: the outbox seams a flow needs: `RetryAt`, a lease per handler, several handlers

The outbox seams a flow interpreter needs: `RetryAt` (a wait has no clock
otherwise), k runners with a lease per handler (one slow LLM call stalls every flow), and several handlers on one
message (docs/outbox.md).

Model. `RetryAt` reuses `Outbox`'s row status (`pending` with its claims and due time, `claimed`, `delivered`, `dead`)
and its transition `Outbox.next`; `nextR` adds `retryAt r T`: from the holder, back to pending due at `T` with the claim
given back; from a runner that lost its lease, nothing. The lease model is one row of one (message, handler) with its
lease `L`: free and due, held by a runner until an instant (written from that runner's clock), or delivered; a ghost
list of the handlers in flight (runner, claim instant, end of its lease in real time); events claim (at a real
instant, reading the runner's clock `now + skew r`) and stop (a success, a failure, a `RetryAt T`, or a crash), in one
serial order of nondecreasing instants; a failure or a `RetryAt` frees the row only from its holder. Several handlers: one delivery calls every handler in order whatever the others answered
(`deliver`, the `errors.Join` of all), and the message is done when every one succeeded; `attempt` is the message's
status over `N` attempts.

Laws.
* `retry_at_never_buries`: for a row due at `T`: any transactions whose claims all come before `T` leave it pending at
  `T` with its claims, or delivered (a late success), never dead and never claimed; a claim at or after `T` takes it;
  a `RetryAt` from its holder brings it back with the claims it had, so any number of waits never brings it nearer to
  dead (`waits_pending`, `twenty_waits`: 20 waits on a message of 10 attempts).
* `lease_exclusive_per_handler`: on one clock, after any transactions of any number of runners on one (message,
  handler), `RetryAt` included, at most one handler in flight is inside its lease.
* G7, the discard of an orphan whose lease has run out: `orphan_discard_keeps_live_lease` (a discard
  never deletes a row, not delivered, while a handler is inside its lease); `orphan_discard_two_orders` (with a
  runner that would reclaim the row, the claim first and then a discard inside the new lease: the lease guard refuses
  it; the order itself is the row lock's, assumed). Controls: `orphan_discard_live_lease_loses` (the guard ignoring the lease),
  `orphan_discard_clock_ahead_loses` (PostgreSQL's clock ahead of the runners'). `Instances` builds on `dstep` the instances
  of a deployment, their heartbeats and handler sets (`Instances.lean`).
* `own_id_stale_end_noop` (a claim id per claim, several deliveries of one handler in flight on one instance):
  once claim `r` no longer holds the row and no later claim uses the id `r`, every failure and `RetryAt` it sends
  changes nothing (the run is the run without them); its success still delivers (`Outbox.late_success_delivers`).
  `lease_exclusive_per_handler`'s ghost list drops every hold of `r` at `stop r`, so it names the deliveries in flight
  only when each claim has its own `r`: the same Go-must (control `reused_id_ghost_drops_holder`).
* `handlers_all_or_retry`: the message is delivered iff one of its first `N` attempts had every handler succeed, and
  the calls made are every handler, in order, once per attempt made: a handler that succeeded is called again when
  another failed.
Non-vacuity: `twenty_waits`, `outlived_lease_two_running` (two handlers in flight, one inside its lease: a handler that
outlives its lease is delivered twice), `redelivered_to_all`.
Controls: `retry_as_failure_buries` (`RetryAt` counted as an attempt buries a waiting flow at its tenth wait),
`retry_ignoring_time_claims_early` (the back-off of a failure instead of the time: claimed at 2 for a wait until 100),
`retry_at_from_stale_runner` and `stale_retry_at_two_holders` (audit W3, mutation M1: `RetryAt` without the holder
guard gives back the new holder's attempt, and frees the row inside the new holder's lease), `clock_skew_two_holders`
(a runner's clock 40 ahead takes the row inside the other's lease), `no_lease_two_holders`,
`reused_id_stale_end_acts` (a later claim under the lost claim's id, and the failure ends the new claim),
`reused_id_ghost_drops_holder` (the same reuse in the timed model: a third claim takes the row inside the second
claim's lease, and the ghost list still counts one handler inside its lease),
`first_error_only_delivers` (mutant O2b of 8.2b2, `errors.Join(errs[:1]...)`: delivered with handler 1 failed; and a
delivery that stops at the first failure leaves handler 1 uncalled).

What these laws do NOT say. That a runner polls, so that a due message is claimed at all (liveness): "delivered once
its time has come" is that a claim at or after `T` takes it. That `RetryAt` ends: a handler may answer it for ever, so
`Outbox.terminates` does not extend to it; the flow's `run_terminates` (a wait has a timeout) bounds it, only if the
wait's handler counts each `RetryAt` as a tick on the step row (a world line below); any other handler that answers
`RetryAt` has no bound at all. That the
effect of two handlers in flight is once: that is the handler's key (`Outbox.effect_once_per_id`, with the key
`Event.ID` and the module). Anything with clocks that drift (the control shows the law fails; docs/outbox.md says so).
TWO SEAMS: `lease_exclusive_per_handler` and `retry_at_never_buries` model one outbox row per (message, handler);
`handlers_all_or_retry` models 8.2b2's Go, one row per message (one 60 s lease and ten attempts per message, the
handlers in sequence, all again on any failure: docs/outbox.md). The two do not compose: with one row, a flow
handler's `RetryAt` either redelivers the message's other handlers at every wait tick or delivers them with the flow
pending. The seam change is one outbox row per (message, handler), written at enqueue for each handler whose resources
match, each with its own status, due time, lease and attempts; then `handlers_all_or_retry` describes the superseded
design, and the lease and `RetryAt` laws apply per row. Back-off times, the 7-day purge, `Close`.

The world the Go must make true: `RetryAt` is not an error: it sets `due_at` to its time and gives the attempt back,
only from the runner that holds the claim (`WHERE claimed_by = $me`); the flow's wait handler counts each `RetryAt` as
a tick on the step row, in the step's transaction, and fails the node at its timeout; the outbox has one row per
(message, handler); a claim takes a pending row only when `due_at <= now` and a claimed row only
when `claimed_until <= now`, in one transaction (`FOR UPDATE SKIP LOCKED`); a claim that did not commit starts no
delivery (`lease_exclusive_per_handler`'s claim event is a committed transaction: a handler started on an
uncommitted claim would run with no lease while another runner claims the row; test
`TestAClaimThatDidNotCommitStartsNoDelivery`); the clocks of the instances agree (or the
lease is longer than their drift); G7's orphan discard compares PostgreSQL's `now()` (the transaction's start, earlier
than the statement, which errs toward keeping the row) with `claimed_until`, written from the claiming runner's Go
clock, so PostgreSQL's clock is not ahead of a claiming runner's by more than the lease's margin
(`orphan_discard_clock_ahead_loses`; docs/outbox.md records it beside the instances' clocks); the handler's context
ends with its lease, measured from the instant the claim wrote into `claimed_until` (a deadline of
`Lease` started after the claim's transaction commits outlives `claimed_until` by the claim's latency, and an orphan
discard in that gap deletes the row of a running handler; the Go: `Lease - (Now() - now)`, and a test that the
handler's `ctx.Deadline()` is no later than `claimed_until`); every handler of a message is called at
every attempt whatever the others answered, and the message is marked delivered only when all returned nil; every
handler is idempotent by its key. Runners (one claim loop per handler, a batch claim, a goroutine per row): every claim
writes its own `claimed_by`, one per row of a batch and never reused (`own_id_stale_end_noop`, controls
`reused_id_stale_end_acts`, `Outbox.shared_runner_stale_fail`), and `Retry`, `Wait` and `Bury` match on it; each row's
handler deadline is measured from the batch's own `now` (the instant written into `claimed_until`), not from the
goroutine's start; a `Wait` keeps the handler's time exactly (no jitter); only a failure's back-off is jittered.
-/

namespace Z0laws.Runner

open Z0Laws.Outbox

/-! ## `retry_at_never_buries` -/

/-- A runner's transaction with `RetryAt`: one of the outbox's (`Outbox.Act`), or runner `r`'s handler answering
"again at `T`" (not an error). -/
inductive RAct
  | base (a : Act)
  | retryAt (r T : ℕ)

/-- The runner's transition with `RetryAt`: the outbox's (`Outbox.next`), and a `RetryAt` from the runner that holds
the row puts it back to pending, due at `T`, and gives the claim back (the attempt is not counted); a `RetryAt` from
a runner that lost its lease changes nothing, like its failure. -/
def nextR (N : ℕ) : Status → RAct → Option Status
  | st, .base a => next N st a
  | .claimed rs k, .retryAt r T => if r ∈ rs then some (.pending (k - 1) T) else none
  | _, .retryAt _ _ => none

/-- A run of transactions on one row; a transaction that matches no row changes nothing. -/
def rrun (N : ℕ) (st : Status) (as : List RAct) : Status := as.foldl (fun x a => (nextR N x a).getD x) st

/-- Before `T`: every claim of the list is at an instant before `T`. -/
def Before (T : ℕ) (as : List RAct) : Prop := ∀ r now, RAct.base (.claim r now) ∈ as → now < T

theorem before_time (N k T : ℕ) : ∀ (as : List RAct), Before T as →
    rrun N (.pending k T) as = .pending k T ∨ rrun N (.pending k T) as = .delivered := by
  intro as
  induction as with
  | nil => intro _; exact Or.inl rfl
  | cons a as ih =>
    intro hb
    have hb' : Before T as := fun r now h => hb r now (List.mem_cons_of_mem _ h)
    have hdel : ∀ bs : List RAct, rrun N .delivered bs = .delivered := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ihb =>
        simp only [rrun, List.foldl_cons] at ihb ⊢
        rcases b with ⟨_ | _ | _⟩ | _ <;> simpa [nextR, next] using ihb
    simp only [rrun, List.foldl_cons]
    cases a with
    | base a =>
      cases a with
      | claim r' now' =>
        have := hb r' now' (by simp)
        have hn : nextR N (.pending k T) (.base (.claim r' now')) = none := by simp [nextR, next]; omega
        rw [hn]; exact ih hb'
      | done r' =>
        have : nextR N (.pending k T) (.base (.done r')) = some .delivered := by simp [nextR, next]
        rw [this]; exact Or.inr (hdel as)
      | fail r' now' =>
        have : nextR N (.pending k T) (.base (.fail r' now')) = none := by simp [nextR, next]
        rw [this]; exact ih hb'
    | retryAt r T' =>
      have : nextR N (.pending k T) (.retryAt r T') = none := by simp [nextR]
      rw [this]; exact ih hb'

/-- Rule: "a message with a retry-at time is never buried before its time and is delivered once its time has come".
For a row due at `T` with `k` claims made: (a) any transactions whose claims all come before `T` leave it
pending at `T` with its claims, or delivered (a late success of an earlier holder), never dead and never claimed; (b)
a claim at or after `T` takes it; (c) a `RetryAt` from its holder brings it back to pending at the new time with the
claims it had, so any number of waits (claim, then `RetryAt`) never brings it nearer to dead. -/
theorem retry_at_never_buries (N k T : ℕ) :
    (∀ as, Before T as → rrun N (.pending k T) as = .pending k T ∨ rrun N (.pending k T) as = .delivered) ∧
    (∀ r now, T ≤ now → nextR N (.pending k T) (.base (.claim r now)) = some (.claimed {r} (k + 1))) ∧
    (∀ r now T', T ≤ now → rrun N (.pending k T) [.base (.claim r now), .retryAt r T'] = .pending k T') := by
  refine ⟨before_time N k T, fun r now h => by simp [nextR, next, h], fun r now T' h => ?_⟩
  simp [rrun, nextR, next, h]

/-- `n` waits of one flow: each claims at its due time, then answers `RetryAt` one tick later. -/
def waits : ℕ → ℕ → List RAct
  | 0, _ => []
  | n + 1, t => [.base (.claim 0 t), .retryAt 0 (t + 1)] ++ waits n (t + 1)

theorem waits_pending (N : ℕ) : ∀ n t, rrun N (.pending 0 t) (waits n t) = .pending 0 (t + n) := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    have := (retry_at_never_buries N 0 t).2.2 0 t (t + 1) le_rfl
    simp only [waits, rrun, List.foldl_append] at this ih ⊢
    rw [this, ih]; congr 1; omega

/-- Non-vacuity: a flow waits 20 times on a message with 10 attempts and is still pending, due at its last time. -/
theorem twenty_waits : rrun 10 (.pending 0 0) (waits 20 0) = .pending 0 20 := waits_pending 10 20 0

/-- `RetryAt` as a failure: the handler answers an error, and the time it wanted is lost. -/
def asFailure : List RAct → List RAct
  | [] => []
  | .retryAt r T :: as => .base (.fail r T) :: asFailure as
  | a :: as => a :: asFailure as

/-- Control: "`RetryAt` counted as an attempt": the 20 waits of the flow, each a failure, bury the message at its
tenth, long before the time it waits for. -/
theorem retry_as_failure_buries : rrun 10 (.pending 0 0) (asFailure (waits 20 0)) = .dead := by decide

/-- Control: "`RetryAt` that ignores its time" (the back-off of a failure, due one tick after): a flow that waits until
100 is claimed at 2. -/
theorem retry_ignoring_time_claims_early :
    rrun 10 (.pending 0 0) [.base (.claim 0 0), .base (.fail 0 1), .base (.claim 1 2)] = .claimed {1} 2 ∧
    rrun 10 (.pending 0 0) [.base (.claim 0 0), .retryAt 0 100, .base (.claim 1 2)] = .pending 0 100 := by
  decide

/-- `RetryAt` without the holder guard (a mutation). -/
def nextNoGuard (N : ℕ) : Status → RAct → Option Status
  | .claimed _ k, .retryAt _ T => some (.pending (k - 1) T)
  | st, a => nextR N st a

/-- Control (audit W3): "`RetryAt` from any runner": runner 0, whose claim runner 1 took over, answers `RetryAt`, and
the attempt runner 1 took is given back (2 claims counted instead of 3); z0's guard refuses runner 0's answer. -/
theorem retry_at_from_stale_runner :
    [RAct.base (.claim 0 0), .base (.claim 1 0), .retryAt 0 0, .base (.claim 2 0)].foldl
      (fun x a => (nextNoGuard 10 x a).getD x) (.pending 0 0) = .claimed {2} 2 ∧
    rrun 10 (.pending 0 0) [.base (.claim 0 0), .base (.claim 1 0), .retryAt 0 0, .base (.claim 2 0)] =
      .claimed {2} 3 := by
  decide

/-! ## A claim id per claim -/

/-- An end that only the holder may make, sent by claim `r`: its failure (`Retry`, `Bury`) or its `RetryAt` (`Wait`).
`done` is not one: a success from any claim delivers. -/
def RAct.endOf (r : ℕ) : RAct → Bool
  | .base (.fail r' _) => r' == r
  | .retryAt r' _ => r' == r
  | _ => false

/-- A claim made under the id `r`. -/
def RAct.claimsAs (r : ℕ) : RAct → Bool
  | .base (.claim r' _) => r' == r
  | _ => false

/-- Claim `r` does not hold the row. -/
def NotHeldBy (r : ℕ) : Status → Prop
  | .claimed rs _ => r ∉ rs
  | _ => True

lemma notHeld_step (N r : ℕ) {x : Status} (hx : NotHeldBy r x) (a : RAct) (ha : a.claimsAs r = false) :
    NotHeldBy r ((nextR N x a).getD x) := by
  rcases a with (⟨r', t⟩ | r' | ⟨r', t⟩) | ⟨r', T⟩ <;> cases x <;>
    simp_all [nextR, next, NotHeldBy, RAct.claimsAs] <;> split_ifs <;> simp_all [NotHeldBy, eq_comm]

/-- Rule (the positive form of `Outbox.shared_runner_stale_fail`): "each claim gets its own `claimed_by`, so a
delivery whose lease ended and whose row was claimed again cannot end that row": once claim `r` no longer holds the
row and no later claim uses the id `r` (a fresh id per claim), every failure and every `RetryAt` claim `r` sends
afterwards changes nothing: the run is the run without them, for any interleaving of the other claims' steps. With
one shared id the hypothesis fails and so does the conclusion (`reused_id_stale_end_acts`). -/
theorem own_id_stale_end_noop (N r : ℕ) :
    ∀ (as : List RAct) (st : Status), NotHeldBy r st → (∀ a ∈ as, a.claimsAs r = false) →
      rrun N st as = rrun N st (as.filter fun a => !a.endOf r) := by
  intro as
  induction as with
  | nil => intro _ _ _; rfl
  | cons a as ih =>
    intro st hst hc
    have ha : a.claimsAs r = false := hc a (by simp)
    have hc' : ∀ b ∈ as, b.claimsAs r = false := fun b hb => hc b (List.mem_cons_of_mem _ hb)
    by_cases he : a.endOf r = true
    · have hnone : nextR N st a = none := by
        rcases a with (⟨r', t⟩ | r' | ⟨r', t⟩) | ⟨r', T⟩ <;> cases st <;>
          simp_all [nextR, next, NotHeldBy, RAct.endOf]
      simp only [rrun, List.foldl_cons, hnone, Option.getD_none, List.filter_cons, he, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih st hst hc'
    · simp only [Bool.not_eq_true] at he
      simp only [rrun, List.foldl_cons, List.filter_cons, he, Bool.not_false, ↓reduceIte] at ih ⊢
      exact ih _ (notHeld_step N r hst a ha) hc'

/-- Non-vacuity: claim `0` took the row, its lease ended and claim `5` took it (attempt 2); claim `0`'s late failure
and late `RetryAt` both match nothing, and claim `5` still holds the row. -/
example : rrun 3 (.claimed {5} 2) [.base (.fail 0 9), .retryAt 0 9] = .claimed {5} 2 ∧
    NotHeldBy 0 (.claimed {5} 2) := ⟨by decide, by simp [NotHeldBy]⟩

/-- Control: "a later claim that reuses the id": from a row held by claim `7`, which claim `0` lost, a claim
under the id `0` again (a shared runner id) and a failure under `0`: the run leaves the row pending at attempt 2 while
the run without the failure leaves it claimed. The model cannot tell the stale delivery's failure from the new one's:
`own_id_stale_end_noop` needs no later claim under `r`. -/
theorem reused_id_stale_end_acts :
    rrun 3 (.claimed {7} 1) [.base (.claim 0 0), .base (.fail 0 0)] = .pending 2 1 ∧
    rrun 3 (.claimed {7} 1) ([RAct.base (.claim 0 0), .base (.fail 0 0)].filter fun a => !a.endOf 0) =
      .claimed {0} 2 := by
  decide

/-! ## `lease_exclusive_per_handler` -/

/-- A handler running: its runner, when it claimed, when its lease ends (in real time). A ghost: the Go has no such
row; it names the handlers in flight. -/
structure Hold where
  r : ℕ
  claim : ℕ
  stop : ℕ
deriving DecidableEq

/-- The row of one (message, handler): free and due at a time, held by a runner until a time (as written by that
runner's clock), or delivered. -/
inductive LSt
  | free (due : ℕ)
  | held (r u : ℕ)
  | delivered
deriving DecidableEq

/-- The row, the handlers running (newest first), and the real time of the last transaction. -/
structure LS where
  st : LSt
  holds : List Hold
  clock : ℕ
deriving DecidableEq

/-- How a handler ends: success, an error, `RetryAt T`, or a crash (it stops; the row is unchanged). -/
inductive LOut
  | ok
  | err
  | retry (T : ℕ)
  | crash

/-- A claim by runner `r` at real time `now`; the end of runner `r`'s handler at `now`, with its outcome. -/
inductive LAct
  | claim (r now : ℕ)
  | stop (r now : ℕ) (o : LOut)

/-- A claim reading the clock `c` may take the row. -/
def canClaim (c : ℕ) : LSt → Bool
  | .free due => decide (due ≤ c)
  | .held _ u => decide (u ≤ c)
  | .delivered => false

/-- One transaction, the lease `L` of the handler, runner `r`'s clock ahead of real time by `skew r` (z0's model: 0).
A claim reads its runner's clock: it takes a free row due by then or a held row whose lease ended by then, and writes
the end of the lease from that clock; the handler's context ends `L` after the claim, in real time. A success from any
runner delivers (a success is never lost); a failure from the holder frees the row, due now; a `RetryAt T` from the
holder frees it, due at `T`; a failure or a `RetryAt` from a runner that lost its lease changes nothing (the holder
guard). -/
def lstep (L : ℕ) (skew : ℕ → ℕ) (s : LS) : LAct → LS
  | .claim r now =>
    if s.clock ≤ now ∧ canClaim (now + skew r) s.st = true then
      ⟨.held r (now + skew r + L), ⟨r, now, now + L⟩ :: s.holds, now⟩
    else s
  | .stop r now o =>
    if s.clock ≤ now then
      ⟨match o, s.st with
        | .ok, _ => .delivered
        | .err, .held r' _ => if r' = r then .free now else s.st
        | .retry T, .held r' _ => if r' = r then .free T else s.st
        | _, st => st,
       s.holds.filter (·.r ≠ r), now⟩
    else s

def lrun (L : ℕ) (skew : ℕ → ℕ) (s : LS) (as : List LAct) : LS := as.foldl (lstep L skew) s

def ls0 : LS := ⟨.free 0, [], 0⟩

/-- The handlers inside their lease at the current instant. -/
def live (s : LS) : List Hold := s.holds.filter fun h => decide (s.clock < h.stop)

/-- The lease invariant (one clock): every handler but the newest has its lease over; every handler's lease ends by
the row's lease end (held) or by now (free); every handler of another runner than the holder has its lease over. -/
structure LInv (s : LS) : Prop where
  tail : ∀ h ∈ s.holds.tail, h.stop ≤ s.clock
  held : ∀ r u, s.st = .held r u → ∀ h ∈ s.holds, h.stop ≤ u
  free : ∀ d, s.st = .free d → ∀ h ∈ s.holds, h.stop ≤ s.clock
  other : ∀ r u, s.st = .held r u → ∀ h ∈ s.holds, h.r ≠ r → h.stop ≤ s.clock

theorem tail_filter (p : Hold → Bool) (l : List Hold) (c : ℕ) (ht : ∀ h ∈ l.tail, h.stop ≤ c) :
    ∀ h ∈ (l.filter p).tail, h.stop ≤ c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h hh
    by_cases hx : p x
    · simp only [List.filter_cons, hx, ↓reduceIte, List.tail_cons] at hh
      exact ht h (by simpa using (List.mem_filter.1 hh).1)
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte] at hh
      have hall : ∀ y ∈ l, y.stop ≤ c := fun y hy => ht y (by simpa using hy)
      exact hall h (List.mem_of_mem_tail hh |> fun hm => (List.mem_filter.1 hm).1)

theorem linv_step (L : ℕ) {s : LS} (hi : LInv s) (a : LAct) : LInv (lstep L (fun _ => 0) s a) := by
  cases a with
  | claim r now =>
    simp only [lstep, Nat.add_zero]
    split_ifs with hc
    · obtain ⟨hcl, hcan⟩ := hc
      have hold : ∀ h ∈ s.holds, h.stop ≤ now := by
        intro h hh
        rcases hs : s.st with d | ⟨r', u⟩ | _ <;> rw [hs] at hcan <;> simp only [canClaim, decide_eq_true_eq,
          Bool.false_eq_true] at hcan
        · exact (hi.free d hs h hh).trans hcl
        · exact (hi.held r' u hs h hh).trans hcan
      refine ⟨fun h hh => hold h (by simpa using hh), fun r' u he h hh => ?_, fun d he => (by cases he),
        fun r' u he h hh hr => ?_⟩
      · cases he
        rcases List.mem_cons.1 hh with rfl | hh
        · exact le_rfl
        · exact (hold h hh).trans (Nat.le_add_right _ _)
      · cases he
        rcases List.mem_cons.1 hh with rfl | hh
        · exact absurd rfl hr
        · exact hold h hh
    · exact hi
  | stop r now o =>
    simp only [lstep]
    split_ifs with hc
    · refine ⟨?_, fun r' u he h hh => ?_, fun d he h hh => ?_, fun r' u he h hh hr => ?_⟩
      · exact fun h hh => (tail_filter _ s.holds s.clock hi.tail h hh).trans hc
      · have hm := (List.mem_filter.1 hh).1
        rcases o with _ | _ | T | _ <;> rcases hs : s.st with d | ⟨r'', u'⟩ | _ <;> simp only [hs] at he <;>
          (try split_ifs at he) <;> (try cases he) <;> exact hi.held _ _ hs h hm
      · have hm := (List.mem_filter.1 hh)
        simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hm
        rcases o with _ | _ | T | _ <;> rcases hs : s.st with d' | ⟨r'', u'⟩ | _ <;> simp only [hs] at he <;>
          (try split_ifs at he with hrr) <;> (try cases he) <;>
          first
          | exact (hi.free _ hs h hm.1).trans hc
          | (subst hrr; exact (hi.other _ _ hs h hm.1 hm.2).trans hc)
      · have hm := (List.mem_filter.1 hh).1
        rcases o with _ | _ | T | _ <;> rcases hs : s.st with d | ⟨r'', u'⟩ | _ <;> simp only [hs] at he <;>
          (try split_ifs at he) <;> (try cases he) <;> exact (hi.other _ _ hs h hm hr).trans hc
    · exact hi

theorem linv_run (L : ℕ) : ∀ (as : List LAct) (s : LS), LInv s → LInv (lrun L (fun _ => 0) s as) := by
  intro as
  induction as with
  | nil => intro s h; exact h
  | cons a as ih => intro s h; exact ih _ (linv_step L h a)

/-- Rule: "with k runners and a lease per handler, at most one runner holds a given (message, handler) at a time within
its lease". On one clock, after any transactions of any number of runners on the row of one (message, handler) with
its lease `L`, at most one handler in flight is inside its lease; it is the newest. Handlers past their lease may
still run beside it (a handler that outlives its lease: the next law's witness). -/
theorem lease_exclusive_per_handler (L : ℕ) (as : List LAct) :
    (live (lrun L (fun _ => 0) ls0 as)).length ≤ 1 := by
  have hi := linv_run L as ls0 ⟨by simp [ls0], by simp [ls0], by simp [ls0], by simp [ls0]⟩
  generalize lrun L (fun _ => 0) ls0 as = s at hi
  unfold live
  rcases hh : s.holds with _ | ⟨x, l⟩
  · simp
  · have ht := hi.tail; rw [hh] at ht
    have : l.filter (fun h => decide (s.clock < h.stop)) = [] := by
      rw [List.filter_eq_nil_iff]; intro h hm; simpa using ht h hm
    simp only [List.filter_cons, this]; split_ifs <;> simp

/-- Runner 0 claims at 0 with a lease of 60 and is still running at 70, when runner 1 claims. -/
def outlived : List LAct := [.claim 0 0, .claim 1 70]

/-- Non-vacuity, and "a handler that outlives its lease may be delivered twice": two handlers are in flight at 70,
one inside its lease; the effect is once only because the handler is idempotent by its key. -/
theorem outlived_lease_two_running :
    (lrun 60 (fun _ => 0) ls0 outlived).holds.length = 2 ∧ (live (lrun 60 (fun _ => 0) ls0 outlived)).length = 1 := by
  decide

/-- Control: "a claim before the lease ends": the second claim at 30 is refused; a runner whose clock runs 40 ahead
takes it at real 30, and two handlers are inside their lease. -/
theorem clock_skew_two_holders :
    (live (lrun 60 (fun _ => 0) ls0 [.claim 0 0, .claim 1 30])).length = 1 ∧
    (live (lrun 60 (fun r => if r = 1 then 40 else 0) ls0 [.claim 0 0, .claim 1 30])).length = 2 := by
  decide

/-- Control: "a claim reuses the id of a claim whose lease ended" (lease 60). A claims as `0` at 0; its lease ends and
B claims at 70, lease to 130. If B reuses the id `0`, A's late failure at 71 matches B's claim and frees the row, the
ghost list drops B's hold with A's, and C (runner 1) takes the row at 72 while B still runs inside its lease: two
handlers inside their lease, and `live` counts one. With B's own id `5`, A's failure changes nothing and C's claim is
refused. -/
theorem reused_id_ghost_drops_holder :
    (lrun 60 (fun _ => 0) ls0 [.claim 0 0, .claim 0 70, .stop 0 71 .err, .claim 1 72]).st = .held 1 132 ∧
      (lrun 60 (fun _ => 0) ls0 [.claim 0 0, .claim 0 70, .stop 0 71 .err, .claim 1 72]).holds = [⟨1, 72, 132⟩] ∧
      (lrun 60 (fun _ => 0) ls0 [.claim 0 0, .claim 5 70, .stop 0 71 .err, .claim 1 72]).st = .held 5 130 ∧
      (lrun 60 (fun _ => 0) ls0 [.claim 0 0, .claim 5 70, .stop 0 71 .err, .claim 1 72]).holds = [⟨5, 70, 130⟩] := by
  decide

/-- Control: "no lease": a claim that takes a held row at any time, and two handlers are inside their lease. -/
theorem no_lease_two_holders :
    (live (lrun 0 (fun _ => 0) ls0 [.claim 0 0, .claim 1 30])).length = 0 ∧
    (live ([LAct.claim 0 0, .claim 1 30].foldl (fun s a => match a with
      | .claim r now => ⟨.held r now, ⟨r, now, now + 60⟩ :: s.holds, now⟩
      | a => lstep 60 (fun _ => 0) s a) ls0)).length = 2 := by
  decide

/-- The lease model's step without the holder guard on `RetryAt`. -/
def lstepNoGuard (L : ℕ) (s : LS) : LAct → LS
  | .stop r now (.retry T) =>
    if s.clock ≤ now then
      ⟨match s.st with | .held _ _ => .free T | st => st, s.holds.filter (·.r ≠ r), now⟩
    else s
  | a => lstep L (fun _ => 0) s a

/-- Control (audit W3, in the lease model): runner 0 outlives its lease, runner 1 claims, runner 0 answers `RetryAt
70`: without the guard the row is free at once and runner 2 claims inside runner 1's lease; with it, runner 2's claim
is refused. -/
theorem stale_retry_at_two_holders :
    let E : List LAct := [.claim 0 0, .claim 1 70, .stop 0 71 (.retry 70), .claim 2 72]
    (live (E.foldl (lstepNoGuard 60) ls0)).length = 2 ∧ (live (lrun 60 (fun _ => 0) ls0 E)).length = 1 := by
  decide

/-! ## G7: the discard of an orphan whose lease has run out -/

/-- The claimed guard of G7's orphan discard on the timed row (`Outbox.orphan`'s `exp`): `status <>
'claimed' OR claimed_until < now()`, with `now` the clock the statement reads. -/
def leaseOver (now : ℕ) : LSt → Bool
  | .held _ u => decide (u < now)
  | _ => true

/-- A transaction on the timed row: a runner's, or G7's discard at real time `now` when the row is an orphan by
`Outbox.orphan`'s other guard (no live instance runs its handler: `Instances.lean` adds the registry). -/
inductive DAct
  | run (a : LAct)
  | discard (now : ℕ)

/-- The timed row with the discard; `none` is the row deleted, which no later transaction matches (a claim, a success,
a failure: `WHERE message_id`/`(id, handler)` finds no row). The discard reads the database's clock, ahead of real time
by `dskew` (z0's model: 0, one clock), and deletes the row when `leaseOver` holds then; one out of real-time order
changes nothing, like `lstep`. The runners' clocks are one clock (`lstep` with no skew). -/
def dstep (L dskew : ℕ) : Option LS → DAct → Option LS
  | some s, .run a => some (lstep L (fun _ => 0) s a)
  | some s, .discard now => if s.clock ≤ now ∧ leaseOver (now + dskew) s.st = true then none else some s
  | none, _ => none

theorem dstep_none (L dskew : ℕ) : ∀ as : List DAct, as.foldl (dstep L dskew) none = none := by
  intro as; induction as with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih

/-- Rule (G7): "a discard never deletes a row while a handler is inside its lease", so an orphan's
claim may be discarded once its lease has run out and never before. On one clock, after any transactions of any
number of runners on the row of one (message, handler) with its lease `L`, a discard at an instant when some handler
in flight is still inside its lease leaves the row as it is, unless the row is delivered (nothing is left to deliver;
a handler still in flight on it is one that outlived its lease, its effect once by its key, and its end then matches no
row). So the discard of an expired orphan claim never takes a row from a live holder: `lease_exclusive_per_handler`
and the at-least-once of a live holder (its failure frees the row, `orphan_discard_live_lease_loses`) are untouched.
Controls: `orphan_discard_live_lease_loses` (the guard ignoring the lease), `orphan_discard_clock_ahead_loses` (the
database's clock ahead of the runners'). Go test: an expired claim of a handler no live instance runs (`claimed_until`
a day ago) is deleted by `Discard`; with `claimed_until` one minute ahead it is 409 and kept, with
`claimed_by`, `attempts` and `claimed_until`; the guard is `claimed_until < now()` on PostgreSQL's clock (strict, a conservative choice: `<=` satisfies this law
too, since at `now = claimed_until` no handler is inside its lease). -/
theorem orphan_discard_keeps_live_lease (L : ℕ) (as : List LAct) (now : ℕ)
    (hlive : ∃ h ∈ (lrun L (fun _ => 0) ls0 as).holds, now < h.stop)
    (hdel : (lrun L (fun _ => 0) ls0 as).st ≠ .delivered) :
    dstep L 0 (some (lrun L (fun _ => 0) ls0 as)) (.discard now) = some (lrun L (fun _ => 0) ls0 as) := by
  have hi := linv_run L as ls0 ⟨by simp [ls0], by simp [ls0], by simp [ls0], by simp [ls0]⟩
  generalize lrun L (fun _ => 0) ls0 as = s at hi hlive hdel ⊢
  obtain ⟨h, hh, hlt⟩ := hlive
  simp only [dstep, Nat.add_zero]
  rw [ite_eq_right]
  rintro ⟨hc, hov⟩
  rcases hs : s.st with d | ⟨r, u⟩ | _
  · exact absurd ((hi.free d hs h hh).trans hc) (not_le.mpr hlt)
  · rw [hs] at hov; simp only [leaseOver, decide_eq_true_eq] at hov
    exact absurd ((hi.held r u hs h hh).trans hov.le) (not_le.mpr hlt)
  · exact hdel hs

/-- The two orders of a discard and a claim of the same row (G7), on the model's definitions: no law
of the race, which is the world's. The runner's claim takes a held row whose lease ended by its clock (`canClaim`,
z0's `claimSQL`: `status = 'claimed' AND claimed_until <= $now`). Assumed, not proved (header of `Outbox.lean`): the
discard and the claim are one READ COMMITTED statement each, the row's lock (`FOR UPDATE SKIP LOCKED` in the claim)
puts them in one order, and the `DELETE` rechecks its whole WHERE on the newest row; the judged `attempts` in that
WHERE is a second guard, since a claim changes it and a discard after it is then `stale` whatever the lease. Given
that: claim first, the claim takes the row with a new lease to `c + L`, and a discard after it in real time and before
`c + L` is refused by the lease guard (not by its instant: the clock check passes), so the row stays held by the
claimer. Discard first: when it deletes the row, no handler is inside its lease then, which is
`orphan_discard_keeps_live_lease`, the safety law; a deleted row is `none`, which no later transaction matches
(`dstep_none`). Go test (`-count=20`): a `Discard` of an expired claim of a removed handler racing a `Claim` of that
handler (a Store that runs it): the row is gone and the claim takes nothing, or the claim holds the row with its new
`claimed_until` and the discard is 409 (`stale`: the claim changed `attempts`, or `not_dead`); never a claim that
returns the row with the row gone. -/
theorem orphan_discard_two_orders (L : ℕ) (as : List LAct) (r c d : ℕ)
    (hc : (lrun L (fun _ => 0) ls0 as).clock ≤ c) (hcan : canClaim c (lrun L (fun _ => 0) ls0 as).st = true)
    (hcd : c ≤ d) (hd : d < c + L) :
    (lstep L (fun _ => 0) (lrun L (fun _ => 0) ls0 as) (.claim r c)).st = .held r (c + L) ∧
    (lstep L (fun _ => 0) (lrun L (fun _ => 0) ls0 as) (.claim r c)).clock ≤ d ∧
    leaseOver d (lstep L (fun _ => 0) (lrun L (fun _ => 0) ls0 as) (.claim r c)).st = false ∧
    dstep L 0 (dstep L 0 (some (lrun L (fun _ => 0) ls0 as)) (.run (.claim r c))) (.discard d) =
      some (lstep L (fun _ => 0) (lrun L (fun _ => 0) ls0 as) (.claim r c)) := by
  generalize lrun L (fun _ => 0) ls0 as = s at hc hcan ⊢
  have hst : (lstep L (fun _ => 0) s (.claim r c)).st = .held r (c + L) := by
    simp [lstep, hc, hcan]
  have hcl : (lstep L (fun _ => 0) s (.claim r c)).clock = c := by
    simp [lstep, hc, hcan]
  have hov : leaseOver d (lstep L (fun _ => 0) s (.claim r c)).st = false := by
    simp [hst, leaseOver, hd.le]
  refine ⟨hst, hcl.symm ▸ hcd, hov, ?_⟩
  simp only [dstep, Nat.add_zero, hov]
  rw [ite_eq_right (fun h => absurd h.2 (by simp))]

/-- Non-vacuity of the two laws: runner `0` claims at `0` with a lease of `60`; at `71` its lease is over, runner `1`
would reclaim the row (`canClaim`), and a discard at `71` deletes it, with no handler inside its lease; with the claim
of runner `1` at `70` first, the discard at `71` keeps the row held by runner `1`. A discard at `10`, inside runner
`0`'s lease, keeps the row. -/
example : canClaim 70 (lrun 60 (fun _ => 0) ls0 [.claim 0 0]).st = true ∧
    dstep 60 0 (some (lrun 60 (fun _ => 0) ls0 [.claim 0 0])) (.discard 71) = none ∧
    (live ⟨(lrun 60 (fun _ => 0) ls0 [.claim 0 0]).st, (lrun 60 (fun _ => 0) ls0 [.claim 0 0]).holds, 71⟩).length = 0 ∧
    (([.run (.claim 0 0), .run (.claim 1 70), .discard 71] : List DAct).foldl (dstep 60 0) (some ls0)).map LS.st =
      some (.held 1 130) ∧
    dstep 60 0 (some (lrun 60 (fun _ => 0) ls0 [.claim 0 0])) (.discard 10) =
      some (lrun 60 (fun _ => 0) ls0 [.claim 0 0]) := by
  decide

/-- The discard with its claimed guard ignoring the lease: it deletes a held row at any instant. -/
def dstepNoLease (L : ℕ) : Option LS → DAct → Option LS
  | some s, .discard now => if s.clock ≤ now then none else some s
  | o, a => dstep L 0 o a

/-- Control (G7, the timed `Outbox.discard_claimed_breaks`): "a discard that ignores the lease loses a live
holder's message". Runner `0` claims at `0` with a lease of `60`; an orphan discard at `10`, inside that lease; runner
`0`'s handler fails at `20`; runner `1` claims at `30`. z0's discard keeps the row (`leaseOver` is false), the failure
frees it and runner `1` holds it; without the lease guard the row is gone and nothing delivers the message. -/
theorem orphan_discard_live_lease_loses :
    let E : List DAct := [.run (.claim 0 0), .discard 10, .run (.stop 0 20 .err), .run (.claim 1 30)]
    (E.foldl (dstep 60 0) (some ls0)).map LS.st = some (.held 1 90) ∧ E.foldl (dstepNoLease 60) (some ls0) = none := by
  decide

/-- Control (G7): "a database clock ahead of the runners' cuts a live lease": the same history with the discard at
real `30`, inside runner `0`'s lease to `60`. On one clock it keeps the row; with the database's clock `40` ahead it
reads `70`, finds the lease over, and the message is lost. So the law needs `claimed_until` (written from the claiming
instance's clock) and PostgreSQL's `now()` to agree, or the lease to be longer than their drift, as
`clock_skew_two_holders` needs of the runners. -/
theorem orphan_discard_clock_ahead_loses :
    let E : List DAct := [.run (.claim 0 0), .discard 30, .run (.stop 0 40 .err), .run (.claim 1 50)]
    (E.foldl (dstep 60 0) (some ls0)).map LS.st = some (.held 1 110) ∧ E.foldl (dstep 60 40) (some ls0) = none := by
  decide

/-! ## `handlers_all_or_retry` -/

variable {H : Type}

/-- One delivery to the handlers `hs`, in order: each is called whatever the others answered (an error or a panic is
its error), and the message is done when every error is nil (`errors.Join` of all). The calls made, and done. -/
def deliver (hs : List H) (res : H → Bool) : List H × Bool :=
  hs.foldl (fun acc h => (acc.1 ++ [h], acc.2 && res h)) ([], true)

theorem deliver_eq (hs : List H) (res : H → Bool) : deliver hs res = (hs, hs.all res) := by
  unfold deliver
  suffices ∀ (c : List H) (b : Bool), hs.foldl (fun acc h => (acc.1 ++ [h], acc.2 && res h)) (c, b) =
      (c ++ hs, b && hs.all res) by simpa using this [] true
  induction hs with
  | nil => intro c b; simp
  | cons h hs ih => intro c b; simp [ih, Bool.and_assoc]

/-- The message's status: pending after `k` deliveries, delivered, dead. -/
inductive MS
  | pending (k : ℕ)
  | delivered
  | dead
deriving DecidableEq

/-- A delivery attempt (`N` attempts in all, the outbox's `MaxAttempts`): the world's answer of each handler; the
calls made so far. -/
def attempt (N : ℕ) (dl : List H → (H → Bool) → List H × Bool) (hs : List H) : MS × List H → (H → Bool) → MS × List H
  | (.pending k, calls), res =>
    let r := dl hs res
    (if r.2 then .delivered else if k + 1 < N then .pending (k + 1) else .dead, calls ++ r.1)
  | x, _ => x

def attempts (N : ℕ) (dl : List H → (H → Bool) → List H × Bool) (hs : List H) (A : List (H → Bool)) : MS × List H :=
  A.foldl (attempt N dl hs) (.pending 0, [])

theorem attempts_from (N : ℕ) (hs : List H) : ∀ (A : List (H → Bool)) (k : ℕ) (calls : List H), k < N →
    let x := A.foldl (attempt N deliver hs) (.pending k, calls)
    (x.1 = .delivered ↔ ∃ j, ∃ hj : j < A.length, j < N - k ∧ ∀ h ∈ hs, A[j] h = true) ∧
    ∃ m, m ≤ A.length ∧ m ≤ N - k ∧ x.2 = calls ++ (List.replicate m hs).flatten := by
  intro A
  induction A with
  | nil => intro k calls _; simp only [List.foldl_nil]; exact ⟨by simp, 0, by simp, by simp, by simp⟩
  | cons res A ih =>
    intro k calls hk
    simp only [List.foldl_cons, attempt, deliver_eq]
    by_cases ha : hs.all res = true
    · simp only [ha, ↓reduceIte]
      have hd : ∀ (B : List (H → Bool)) (c : List H),
          B.foldl (attempt N deliver hs) (MS.delivered, c) = (MS.delivered, c) := by
        intro B; induction B with
        | nil => intro c; rfl
        | cons b B ihb => intro c; simp only [List.foldl_cons, attempt]; exact ihb c
      rw [hd]
      refine ⟨⟨fun _ => ⟨0, by simp, by omega, fun h hh => by simpa using List.all_eq_true.1 ha h hh⟩,
        fun _ => rfl⟩, 1, by simp, by omega, by simp⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hk1 : k + 1 < N
      · simp only [hk1, ↓reduceIte]
        obtain ⟨h1, m, hm1, hm2, hm3⟩ := ih (k + 1) (calls ++ hs) hk1
        refine ⟨h1.trans ⟨fun ⟨j, hj, hjN, hall⟩ => ⟨j + 1, (by simp; omega), (by omega), (by simpa using hall)⟩,
          fun ⟨j, hj, hjN, hall⟩ => ?_⟩, m + 1, (by simp; omega), (by omega), ?_⟩
        · rcases j with _ | j
          · exact absurd (List.all_eq_true.2 fun h hh => by simpa using hall h hh) ha
          · exact ⟨j, by simp at hj; omega, by omega, by simpa using hall⟩
        · rw [hm3]; simp [List.replicate_succ]
      · simp only [hk1, ↓reduceIte]
        have hd : ∀ (B : List (H → Bool)) (c : List H), B.foldl (attempt N deliver hs) (MS.dead, c) = (MS.dead, c) := by
          intro B; induction B with
          | nil => intro c; rfl
          | cons b B ihb => intro c; simp only [List.foldl_cons, attempt]; exact ihb c
        rw [hd]
        refine ⟨⟨fun h => (by cases h), fun ⟨j, hj, hjN, hall⟩ => ?_⟩, 1, by simp, by omega, by simp⟩
        have hj0 : j = 0 := by omega
        subst hj0
        exact absurd (List.all_eq_true.2 fun h hh => by simpa using hall h hh) ha

/-- Rule: "a message is delivered only when every handler succeeded; a failure redelivers to all" (docs/outbox.md). After any answers of the handlers over the attempts: the message is delivered iff one of the
first `N` attempts had every handler succeed; and the handlers called are every handler, in order, once per attempt
made, so a handler that succeeded is called again when another failed. -/
theorem handlers_all_or_retry (N : ℕ) (hN : 0 < N) (hs : List H) (A : List (H → Bool)) :
    ((attempts N deliver hs A).1 = .delivered ↔ ∃ j, ∃ hj : j < A.length, j < N ∧ ∀ h ∈ hs, A[j] h = true) ∧
    ∃ m, m ≤ A.length ∧ m ≤ N ∧ (attempts N deliver hs A).2 = (List.replicate m hs).flatten := by
  have := attempts_from N hs A 0 [] hN
  simpa [attempts] using this

/-- Two handlers: 0 fails at the first attempt, both succeed at the second. -/
def ab : List ℕ := [0, 1]
def firstFails : List (ℕ → Bool) := [fun h => decide (h ≠ 0), fun _ => true]
def secondFails : List (ℕ → Bool) := [fun h => decide (h ≠ 1)]

/-- Non-vacuity: the first attempt fails at handler 0, the second delivers; both handlers are called twice. -/
theorem redelivered_to_all :
    attempts 10 deliver ab firstFails = (.delivered, [0, 1, 0, 1]) := by decide

/-- Only the first handler's error counts (mutant O2b of 8.2b2: `errors.Join(errs[:1]...)`). -/
def deliverFirst (hs : List H) (res : H → Bool) : List H × Bool := (hs, (hs.take 1).all res)

/-- The handlers called until the first failure. -/
def deliverShort (hs : List H) (res : H → Bool) : List H × Bool :=
  (hs.takeWhile res ++ (hs.dropWhile res).take 1, hs.all res)

/-- Controls: "only the first error counts": handler 1 failed and the message is delivered; "stop at the first
failure": handler 1 is not called at the first attempt. -/
theorem first_error_only_delivers :
    (attempts 10 deliverFirst ab secondFails).1 = .delivered ∧ (attempts 10 deliver ab secondFails).1 = .pending 1 ∧
    (attempts 10 deliverShort ab firstFails).2 = [0, 0, 1] := by
  decide

end Z0laws.Runner

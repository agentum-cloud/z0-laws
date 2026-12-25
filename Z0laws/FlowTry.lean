import Z0laws.FlowAuthority
import Z0laws.Flow

/-!
# FlowTry: the try key, a read before a new try, compensation (story L91, Epic 11; L-159: `incident`)

Round table 28 items 5 and 6. A call to the outside world (a payment) cannot join a SERIALIZABLE transaction; the
vendor deduplicates by an idempotency key only for a while (Stripe forgets a key after 24 hours), and a request whose
answer was lost may still land. `Flow.step_exactly_once_effect` proves one effect per (run, step) for ONE try with a key
that never expires. This module adds `retry{until, max}` (several tries, a vendor that forgets) and `compensate` (a
failed run undoes, in reverse, what it committed; what cannot be undone ends the run `incident`). Since L-159 the run's
statuses and moves (`retry`, `compensate`, `terminate`) of the flow-engine draft are `FlowMoves`, over these machines.

Model.
* The vendor (`TW`): its applied effects `eff`, its memory `mem` of a key (the instant of its FIRST LANDING and its
  answer), the requests in flight `fl`. A request sent at `t` lands strictly before `t + land` or never (`.land` is
  refused after that), a remembered key answers its stored answer and applies nothing while `now < first landing + win`,
  a key it does not remember is applied (with an output) or refused, as the world chooses (`acc`). A read of the object
  (`.vread`) answers the output of an applied effect, or not done.
* The step row `Row` of (run, node): its version (`if_match`), the try `k`, the try's first-send instant, the node's
  last-send instant, the try's stored definite outcome (`ok o`, `no`; `none`: not sent or unknown), the sends counted
  (the step's time budget), the node's end. Deliveries (`Dl`) read the row, act on what they read, crash anywhere (they
  stop), and redeliver (a new delivery); the clock moves (`.tick`).
* z0's rule (`tz`): the key of try `k` is `(k, 0)`: from the row, never from a delivery. A send is a transaction that
  records the instant on the row (`if_match`), then the request leaves; it is allowed while the try's outcome is not
  stored, the node has not ended, the budget is not spent, and, for a re-send of the try, while
  `now + land < first + win`. A definite answer is stored on the row (`if_match`) before it is used; `ok o` ends the
  node done when `until o` holds; a stored `no`, or the try `max`, ends it failed at `max`. A NEW try opens only after a
  read made at or after the node's LAST send + `land` (`.reopen`, `if_match`): not done opens `k + 1` (or fails the node
  at `max`); an effect found ends the node holding it (it commits; done if `until` holds of its output, failed
  otherwise: a retry would pay again). Past the window an unknown try is closed by such a read and the next try opens: there is no re-send of a key
  past its window.
* A spent budget (F1): `giveUp` ends the node only from its row: a stored outcome ends it (done if `ok` and `until`
  holds); an unknown one only through a read made at or after the last send + `land`: not done fails it (nothing
  applied, nothing in flight can land), the effect found ends it holding the effect. With no usable read the node has
  no end here: the run is `incident` (`FlowMoves`). `giveUp` with `stop` ends a node by the same rule before its budget
  is spent (the run stops retrying it: a `compensate` move resolves it).
* The draft (L-159) has no automatic new try: in `FlowMoves` a `.reopen` of a step is taken only after a `retry` move,
  and the laws here hold for any actions, so for those; `max` is any bound (Go keeps none: the laws hold for every one).
* The record bridged to the row (B1): a node COMMITS when its row holds an applied effect (`committedRow`:
  `out = some (ok _)`, stored or found by the read), whether or not `until` held; an `until` that is false ends the
  node failed AFTER that commit, so the run fails and the node is planned and compensated (D7 stays: no retry after an
  applied effect). The run's record (`RE`) is read from its nodes' rows (`recOf`).
* Compensation: a node (`CNode`) declares at most one `compensate` (`validC`); the stored definition (`judged`) holds
  the compensation targets as calls (the targets high impact reads; since L118 the allow-list grants nothing). On a
  failed run the plan is the committed nodes that declare one, in reverse commit order (`plan`); each compensation is a step of its own (its own try machine: laws
  1 and 2 on the undo key; its end read from its row by `coutOf`), judged by L90's `stepOKg` (the rows, as the
  flow's own account) at the state its transaction reads, under its own action (`okJ`); the driver (`drive`) stops at the first that cannot complete (its
  machine capped or refused, or `stepOKg` refused) and ends `incident` with the REMAINING plan (`rest`, read from the
  undo rows: the planned nodes whose undo has not committed), that node first; all complete: `compensated`.

Laws.
* `node_effect_at_most_once` (law 1): for ANY actions of any number of deliveries, any vendor answers and any instants,
  with `land < win` and a validated `max`: at most one effect; every key sent is `(k, 0)` with `1 ≤ k ≤ max`; after
  any further actions a stored outcome stays the try's while the try stays, every later send is of a later try, and an
  ended node keeps its row and sends nothing (`step_shape`, `outcome_final`). Witnesses `resend_same_try_one_effect`
  (an unknown outcome, a re-send of the same try that answers ok: one effect; the lost request can no longer land),
  `until_false_ends_failed`. Controls, each turning ONE switch of `TEng` on actions where z0 makes one effect:
  `new_try_without_read_pays_twice`, `read_before_landing_pays_twice`, `read_after_first_send_pays_twice` (the bound
  from the try's first send: a re-send is still in flight), `resend_past_window_pays_twice`,
  `resend_near_window_end_pays_twice` (`now < first + win`: the re-send lands after the vendor forgot),
  `reopen_without_if_match_pays_twice`, `stale_writes_without_if_match` (a stale send pays twice; a stale store reverts
  a node that ended done), `key_per_delivery_pays_twice` (`Flow.key_per_delivery_calls_twice` on this machine),
  `until_retry_pays_twice` (D7), `blind_read_pays_twice` (a read that misses the applied effect), and at the log
  `send_after_store` (a send after a stored outcome).
* `tries_bounded` (law 2): the try is between 1 and `max`, the sends ever made are the row's count and at most the
  budget. Witness and control `three_refusals_fail` (three refused tries, keys 1 to 3, the node failed, nothing sent
  after; a budget of 2 sends two). The run: `Flow.run_terminates`; a wait's ticks: `Runner.retry_at_never_buries`.
  The end at a spent budget: `budget_end_safe` (witness), `give_up_without_read_loses_payment` (control).
* `committed_iff_effect` (B1): once the node has ended, the vendor applied an effect for it exactly when its row holds
  an applied outcome, and nothing changes either afterwards. `applied_is_planned`: from the rows' record, every ended
  node with an applied effect that declares a compensation is planned, and every planned node's row holds one.
  Witnesses `until_false_commits` (P1: the payment applied, `until` false: committed, refunded), `records_from_rows`;
  controls `plan_from_done_skips_refund` (P1b: an engine that plans from `fin = some true` only: the payment taken,
  the run `compensated` with no refund and nothing left), `give_up_without_read_loses_payment`.
* `compensate_committed_only_once` (law 3): the plan is exactly the committed nodes that declare a compensation, with
  no repetition when no node commits twice; what is compensated is a prefix of the plan, all of it when the run ends
  `compensated`, never a node that did not commit; each effect at most once by law 1 on its key. Controls
  `compensate_uncommitted` (an engine that compensates every node that STARTED refunds a payment never taken: its row
  holds no applied effect), `key_per_delivery_pays_twice` (the undo keyed per delivery refunds twice).
* `compensate_reverse_order` (law 4): what is compensated is a sublist of the commits reversed. Control
  `compensate_forward_order` (release the stock before the refund).
* `failure_never_silent` (law 5): once the world has answered every planned compensation, the run ends `compensated`
  (all done, nothing left) or `incident` with the remaining plan (what was done followed by `rest` is the plan),
  `incident` exactly when one could not complete. Witnesses `shop_compensated` (refund then release, each under its
  own action, judged by L90; capped refund, or the rows narrowed before the compensation: `incident`, rest `[1, 0]`;
  P4: the refund done, the release capped: done `[1]`, rest `[0]`), `provider_down_incident` (a provider down past
  the budget ends the compensation through the read: `incident`, not `running` for ever). Controls
  `skip_failed_compensation`, `rest_names_only_failing`.
* `validator_one_compensate` (law 6): the nodes pass `Flow.valid`; at most one `compensate`, none on a wait or a pure
  node, a literal target, among the targets of `judged`. Witness and controls `validator_controls` (one clause each).

What it does NOT say. That a vendor keeps its promises: the window `win`, the landing bound `land`, a read that sees
every applied effect of the object (World; `blind_read_pays_twice` shows what a blind read costs). `land < win` is a
hypothesis; the proof uses it for the first send. The vendor here remembers a key from its first LANDING; the proof
uses only `first send ≤ first landing`, so the same rule is safe for a vendor that remembers from the first send (D4).
That a compensation restores the business state (it calls a control; what it means is the module's). Liveness: a node
may wait for ever for a world answer; `drive` is `running` while answers are missing; a spent budget with no usable
read has no end here (the run is `incident`). Parallel branches, `each`, sub-flows. Money arithmetic. The compensation's request
`x.q` is given, as in L90 (a World line: it carries the compensation's own action and record). `drive`'s judgement `ok`
is any function in laws 3 to 5 (they hold for every one); z0's is `okJ`, and a compensation's `COut` is read from its
own machine's row by `coutOf` in the witnesses, not proved of every machine (the undo key's effect at most once is law
1 on that machine). That "a failed compensation is retried" is the shared try machine's rule, not a law of `drive`.
A node under `on_error: continue` committed: it is compensated like any other (`plan` reads only the commits). That a
node commits at most once is `Flow`'s step row. `until` on a control with no effect (a poll) is not modelled. Several
nodes: one machine per (run, node, phase), keys never shared (World). The moves on an `incident` run are `FlowMoves`. A
step of unknown outcome settled by a principal's claim (18.32) is `FlowSettle`.

The world the Go must make true (each a test).
* (9.21) The step row is unique on (run, node) and holds the try number, the try's first-send instant, the node's last
  send instant, the stored outcome and the sends counted; every row write carries `if_match`
  (`reopen_without_if_match_pays_twice`, `stale_writes_without_if_match`). The provider key is `run:node:try` from the
  row (`key_per_delivery_pays_twice`). A send records its instant on the row in a committed transaction BEFORE the
  request leaves, and the landing bound counts from that instant: the adapter's client deadline is ABSOLUTE from that
  committed instant (`context.WithDeadline(sentAt + Lclient)`), never derived from the lease or the delivery's context
  (a lease can run an hour and still be in flight after a takeover); L is that deadline plus the vendor's acceptance
  bound. ONE clock: the row's send instant and the read's instant are the database's (`now()` in the transaction, or
  `Request.At` only where it is the database's), never an instance's clock (outbox leases are timed by the instances'
  clocks; a fast instance would make "at or after last + L" early in real time). An unknown outcome re-sends the same
  key only while `now + L < first + W` (`resend_near_window_end_pays_twice`, `resend_past_window_pays_twice`; NOT
  "within W"). A new try opens only after the adapter's read made at or after the LAST send + L says not done
  (`read_after_first_send_pays_twice`, `read_before_landing_pays_twice`, `new_try_without_read_pays_twice`). The read
  is consistent with landings: the adapter reads the object by a key it holds (the idempotency key or the id the
  vendor returned), or L includes the read's lag (a search that is eventually consistent, as Stripe's, lags about a
  minute) (`blind_read_pays_twice`). A read that finds the effect stores it on the row and ends the node: done if
  `until` holds of its output, otherwise failed AFTER it commits; never a next try (`until_retry_pays_twice`). A
  definite answer is stored on the row before it is used, and no send follows a stored outcome (`send_after_store`);
  retries stop at `max` or `until`; the sends are counted on the row against the step's budget (a `RetryAt` tick
  counted on the step row; the budget is a count of sends, Go maps its time budget onto it). A node or a compensation
  whose budget is spent ends ONLY through a read made at or after last + L: not done: failed; the effect found: it
  commits; no read possible: the run is `incident` (`budget_end_safe`,
  `give_up_without_read_loses_payment`, `provider_down_incident`). The flow handler never lets its outbox row go
  `dead` with an unknown try: a vendor outcome is stored on the step row and the handler returns `RetryAt`;
  `Handler.Attempts` is not the try count. Committed ⇔ the row holds an applied effect (`committed_iff_effect`).
* (9.23) At most one `compensate` per node, none on a wait or a pure node, a literal target, among the
  definition's targets; each compensation is judged by the rows as the flow's account; on failure the nodes whose row holds an applied effect (a node failed by
  `until` included) are compensated in reverse commit order (`applied_is_planned`, `plan_from_done_skips_refund`),
  each a step of its own keyed `run:node:undo:try` (the undo has tries too: the key carries the try, as law 1), under
  its own action and record; a compensation that cannot complete ends the run `incident`, the remaining plan read
  from the undo rows (`rest_names_only_failing`); the payment-mirror demo shows a refund after a failed later node
  (`shop_compensated`) and a refund after a payment whose `until` failed (`until_false_commits`).
* (9.38) Every committed node with a `compensate` is planned (not only the last); a failed compensation is retried under
  the same try rule, then `incident`; a compensation is judged by L90's `stepOK` at its own instant
  (`shop_compensated` part 5: the rows narrowed). A `compensate` move on the `incident` run resumes from the first
  node of the remaining plan; the earlier-committed nodes are never forgotten (P4 in `shop_compensated`).
* (Adapters) Each adapter control declares its read, its window `W` and a landing bound `L < W`; the vendor must
  remember a key at least until the first send + W (the weaker promise is enough, D4); the fake vendor of `examples/`
  tests a lost answer, a late landing, an expired key and a read that lags.
-/

namespace Z0laws.FlowTry

/-! ## The vendor, the step row, the deliveries -/

/-- A provider key: the try number and a tag (z0: `0`; the key-per-delivery control: the delivery + 1). -/
abbrev Key := Nat × Nat

/-- A definite answer of the vendor: applied with its output, or refused. -/
inductive Res
  | ok (o : Nat)
  | no
deriving DecidableEq

/-- The parameters: the landing bound `land` (a request sent at `t` lands strictly before `t + land` or never), the
vendor's window `win` (a key is remembered for `win` after its first landing), the step's time budget `budget` (sends
counted on the row), the node's `retry.max` and its `until` (`done`, on the stored output). -/
structure Pm where
  land : Nat
  win : Nat
  budget : Nat
  max : Nat
  done : Nat → Bool

/-- The step row of (run, node): its version (`if_match`), the try `k`, the first-send instant of the try, the last
send instant of the node, the stored definite outcome of the try (`none`: not sent or unknown), the sends counted, the
end of the node (`some true` done, `some false` failed). -/
structure Row where
  ver : Nat
  k : Nat
  first : Option Nat
  last : Nat
  out : Option Res
  sends : Nat
  fin : Option Bool
deriving DecidableEq

/-- A delivery: the row as it read it (or last wrote it), the answer it received, its read of the vendor's object
(the instant and the output found, `none`: not done). -/
structure Dl where
  snap : Option Row
  ans : Option (Key × Res)
  rd : Option (Nat × Option Nat)

/-- A request in flight: its key, its send instant, its sender. -/
structure Cp where
  key : Key
  t0 : Nat
  src : Nat
deriving DecidableEq

/-- The world: the clock, the row, the deliveries, the requests in flight, the vendor's applied effects and its
memory of keys (first landing, answer); ghost: every request ever sent. -/
structure TW where
  now : Nat
  row : Row
  loc : Nat → Dl
  fl : List Cp
  eff : List (Key × Nat)
  mem : Key → Option (Nat × Res)
  log : List Cp

/-- The actions: the clock moves; a delivery reads the row; sends (a transaction records the send on the row with
`if_match`, then the request leaves); the request `j` in flight lands (`acc`: the vendor applies with output `o`, or
refuses, when it does not remember the key); a delivery stores its answer (`if_match`); reads the vendor's object;
reopens the node after a read (`if_match`); ends a node whose budget is spent, or that the run stops retrying (`giveUp`
with `stop`: a `compensate` move, L-159), by the same rule (`if_match`: a stored outcome ends it; an unknown one only
through a read made at or after the last send + `land`). A delivery that crashes takes no
more actions; a redelivery is a new one. -/
inductive TA
  | tick
  | read (a : Nat)
  | send (a : Nat)
  | land (j : Nat) (acc : Option Nat)
  | store (a : Nat)
  | vread (a : Nat)
  | reopen (a : Nat)
  | giveUp (a : Nat) (stop : Bool := false)

/-- The engine's choices the controls turn, one each: a new try only after a read (`read`), the read at or after the
landing bound (`bound`), the bound counted from the last send (`fromLast`), a re-send only inside the window (`win`),
the window shortened by the landing bound (`winL`: a re-send at `now` only if `now + land < first + win`),
`if_match` on every row write (`ifMatch`), the key tagged by the delivery (`tag`), a read that sees the applied effect
(`blind`: it always says not done), an `until` false on a found effect opening the next try (`untilRetry`), no send
after a stored outcome (`outGuard`), a spent budget ended only through a read (`giveRead`). z0: the defaults. -/
structure TEng where
  read : Bool := true
  bound : Bool := true
  fromLast : Bool := true
  win : Bool := true
  winL : Bool := true
  ifMatch : Bool := true
  tag : Bool := false
  blind : Bool := false
  untilRetry : Bool := false
  outGuard : Bool := true
  giveRead : Bool := true

def tz : TEng := {}

def keyOf (g : TEng) (a k : Nat) : Key := (k, if g.tag then a + 1 else 0)

def fresh (g : TEng) (w : TW) (s : Row) : Bool := !g.ifMatch || decide (s.ver = w.row.ver)

def winOK (g : TEng) (P : Pm) (now : Nat) : Option Nat → Bool
  | none => true
  | some f => !g.win || decide (now + (if g.winL then P.land else 0) < f + P.win)

def outOK (g : TEng) (s : Row) : Bool := !g.outGuard || s.out == none

theorem outOK_tz {s : Row} : outOK tz s = (s.out == none) := by simp [outOK, tz]

def canSend (g : TEng) (P : Pm) (w : TW) (s : Row) : Bool :=
  fresh g w s && s.fin == none && outOK g s && decide (s.sends < P.budget) && winOK g P w.now s.first

/-- What a read of the vendor's object answers: the output of the applied effect, or not done. -/
def readOf (g : TEng) (w : TW) : Option Nat := if g.blind then none else w.eff.head?.map (·.2)

theorem readOf_tz {w : TW} : readOf tz w = w.eff.head?.map (·.2) := rfl

/-- The end of the node after storing outcome `r` of try `k`. -/
def finOf (P : Pm) (k : Nat) : Res → Option Bool
  | .ok o => if P.done o then some true else if k < P.max then none else some false
  | .no => if k < P.max then none else some false

/-- Delivery `a` writes the row `r` and holds it. -/
def put (w : TW) (a : Nat) (r : Row) : TW :=
  { w with row := r, loc := Function.update w.loc a ⟨some r, none, none⟩ }

/-- Delivery `a` records a send of key `key` on its row `s` and the request leaves. -/
def sendW (w : TW) (a : Nat) (key : Key) (s : Row) : TW :=
  let r : Row := { s with ver := w.row.ver + 1, first := some (s.first.getD w.now), last := w.now, sends := s.sends + 1 }
  { put w a r with fl := ⟨key, w.now, a⟩ :: w.fl, log := ⟨key, w.now, a⟩ :: w.log }

def answer (w : TW) (a : Nat) (key : Key) (r : Res) : TW :=
  { w with loc := Function.update w.loc a { (w.loc a) with ans := some (key, r) } }

/-- The vendor processes a request it does not remember. -/
def applyV (w : TW) (fl' : List Cp) (c : Cp) : Option Nat → TW
  | some o =>
    answer { w with fl := fl', eff := (c.key, o) :: w.eff, mem := Function.update w.mem c.key (some (w.now, .ok o)) }
      c.src c.key (.ok o)
  | none => answer { w with fl := fl', mem := Function.update w.mem c.key (some (w.now, .no)) } c.src c.key .no

def landing (P : Pm) (w : TW) (fl' : List Cp) (c : Cp) (acc : Option Nat) : TW :=
  match w.mem c.key with
  | some (l, r) => if w.now < l + P.win then answer { w with fl := fl' } c.src c.key r else applyV w fl' c acc
  | none => applyV w fl' c acc

/-- The read is usable: made at or after the bound. -/
def rdOK (g : TEng) (P : Pm) (s : Row) : Option (Nat × Option Nat) → Option (Option Nat)
  | some (t, fo) =>
    if !g.bound || decide ((if g.fromLast then s.last else s.first.getD s.last) + P.land ≤ t) then some fo else none
  | none => none

def nextTry (P : Pm) (w : TW) (s : Row) : Row :=
  if s.k < P.max then { s with ver := w.row.ver + 1, k := s.k + 1, first := none, out := none }
  else { s with ver := w.row.ver + 1, fin := some false }

/-- A read found the effect with output `o`: the row holds it (the node COMMITS) and the node ends, done if `until`
holds of `o`, failed otherwise (D7: no retry after an applied effect; `untilRetry` is the control). -/
def foundRow (g : TEng) (P : Pm) (w : TW) (s : Row) (o : Nat) : Row :=
  if g.untilRetry && !P.done o then nextTry P w s
  else { s with ver := w.row.ver + 1, out := some (s.out.getD (.ok o)), fin := some (P.done o) }

theorem foundRow_tz {P : Pm} {w : TW} {s : Row} {o : Nat} :
    foundRow tz P w s o = { s with ver := w.row.ver + 1, out := some (s.out.getD (.ok o)), fin := some (P.done o) } := by
  simp [foundRow, tz]

def reopenRow (g : TEng) (P : Pm) (w : TW) (s : Row) (rd : Option (Nat × Option Nat)) : Option Row :=
  if g.read then
    match rdOK g P s rd with
    | some (some o) => some (foundRow g P w s o)
    | some none => some (nextTry P w s)
    | none => none
  else some (nextTry P w s)

/-- The end of a node whose budget is spent (F1): a stored outcome ends it (done if `ok` and `until` holds); an
unknown one only through a read made at or after the last send + `land`: not done fails it (nothing applied, nothing
can land), the effect found ends it holding the effect (it COMMITS); no usable read: no end here (the run is
`incident`). `giveRead` off: the control that fails the node with no read. -/
def giveUpRow (g : TEng) (P : Pm) (w : TW) (s : Row) (rd : Option (Nat × Option Nat)) : Option Row :=
  match s.out with
  | some r => some { s with ver := w.row.ver + 1, fin := some (match r with | .ok o => P.done o | .no => false) }
  | none =>
    match (if g.giveRead then rdOK g P s rd else some none) with
    | some (some o) => some { s with ver := w.row.ver + 1, out := some (.ok o), fin := some (P.done o) }
    | some none => some { s with ver := w.row.ver + 1, fin := some false }
    | none => none

theorem giveUpRow_spec {P : Pm} {w : TW} {s : Row} {rd : Option (Nat × Option Nat)} {r : Row}
    (h : giveUpRow tz P w s rd = some r) :
    r.ver = w.row.ver + 1 ∧ r.k = s.k ∧ r.first = s.first ∧ r.last = s.last ∧ r.sends = s.sends ∧
    (s.out ≠ none → r.out = s.out) := by
  unfold giveUpRow at h
  rcases hs : s.out with _ | x
  · have hg : tz.giveRead = true := rfl
    simp only [hs, hg, ↓reduceIte] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [hs]
  · simp only [hs, Option.some.injEq] at h; subst h; simp [hs]

def tstep (g : TEng) (P : Pm) (w : TW) : TA → TW
  | .tick => { w with now := w.now + 1 }
  | .read a =>
    if (w.loc a).snap = none then { w with loc := Function.update w.loc a ⟨some w.row, none, none⟩ } else w
  | .send a =>
    match (w.loc a).snap with
    | some s =>
      if canSend g P w s then
        sendW w a (keyOf g a s.k) s
      else w
    | none => w
  | .land j acc =>
    match w.fl[j]? with
    | some c => if w.now < c.t0 + P.land then landing P w (w.fl.eraseIdx j) c acc else w
    | none => w
  | .store a =>
    match (w.loc a).snap, (w.loc a).ans with
    | some s, some (key, r) =>
      if fresh g w s && s.fin == none && s.out == none && key == keyOf g a s.k then
        put w a { s with ver := w.row.ver + 1, out := some r, fin := finOf P s.k r }
      else w
    | _, _ => w
  | .vread a =>
    match (w.loc a).snap with
    | some _ => { w with loc := Function.update w.loc a { (w.loc a) with rd := some (w.now, readOf g w) } }
    | none => w
  | .reopen a =>
    match (w.loc a).snap with
    | some s =>
      if fresh g w s && s.fin == none && (s.out != none || s.first != none) then
        match reopenRow g P w s (w.loc a).rd with
        | some r => put w a r
        | none => w
      else w
    | none => w
  | .giveUp a stop =>
    match (w.loc a).snap with
    | some s =>
      if fresh g w s && s.fin == none && (stop || decide (P.budget ≤ s.sends)) then
        match giveUpRow g P w s (w.loc a).rd with
        | some r => put w a r
        | none => w
      else w
    | none => w

def row0 : Row := ⟨0, 1, none, 0, none, 0, none⟩
def tw0 : TW := ⟨0, row0, fun _ => ⟨none, none, none⟩, [], [], fun _ => none, []⟩

def trun (g : TEng) (P : Pm) (acts : List TA) : TW := acts.foldl (tstep g P) tw0

/-! ## The invariant of z0's rule -/

structure Inv (P : Pm) (w : TW) : Prop where
  snap : ∀ a s, (w.loc a).snap = some s → s.ver ≤ w.row.ver ∧ (s.ver = w.row.ver → s = w.row)
  cp : ∀ c ∈ w.fl, c.key.2 = 0 ∧ c.key.1 ≤ w.row.k ∧ c.t0 ≤ w.row.last ∧
    (c.key.1 < w.row.k → c.t0 + P.land ≤ w.now) ∧
    (c.key.1 = w.row.k → ∃ f, w.row.first = some f ∧ f ≤ c.t0 ∧ c.t0 + P.land < f + P.win)
  mem : ∀ k t r, w.mem (k, 0) = some (t, r) → k ≤ w.row.k ∧ (k = w.row.k → ∃ f, w.row.first = some f ∧ f ≤ t)
  eff : w.eff.length ≤ 1
  effK : ∀ e ∈ w.eff, e.1 = (w.row.k, 0) ∧ ∃ t, w.mem e.1 = some (t, .ok e.2)
  rd : ∀ a t fo, (w.loc a).rd = some (t, fo) → t ≤ w.now ∧ ∀ s, (w.loc a).snap = some s → s.ver = w.row.ver →
    s.last + P.land ≤ t → fo = none → w.eff = [] ∧ ∀ c ∈ w.fl, c.t0 + P.land ≤ t
  last : w.row.last ≤ w.now
  first : ∀ f, w.row.first = some f → f ≤ w.row.last
  k1 : 1 ≤ w.row.k
  kmax : w.row.k ≤ P.max
  sends : w.log.length = w.row.sends ∧ w.row.sends ≤ P.budget
  log : ∀ c ∈ w.log, c.key.2 = 0 ∧ 1 ≤ c.key.1 ∧ c.key.1 ≤ w.row.k

theorem inv0 (P : Pm) (h1 : 1 ≤ P.max) : Inv P tw0 where
  snap := by simp [tw0]
  cp := by simp [tw0]
  mem := by simp [tw0]
  eff := by simp [tw0]
  effK := by simp [tw0]
  rd := by simp [tw0]
  last := by simp [tw0, row0]
  first := by simp [tw0, row0]
  k1 := by simp [tw0, row0]
  kmax := by simpa [tw0, row0] using h1
  sends := by simp [tw0, row0]
  log := by simp [tw0]

theorem tz_read : tz.read = true := rfl

theorem fresh_tz {w : TW} {s : Row} : fresh tz w s = decide (s.ver = w.row.ver) := by simp [fresh, tz]

/-- An answer changes only the receiver's answer. -/
theorem inv_answer {P : Pm} {w : TW} (hi : Inv P w) (b : Nat) (key : Key) (r : Res) : Inv P (answer w b key r) := by
  have hs : ∀ x, ((answer w b key r).loc x).snap = (w.loc x).snap := by
    intro x; by_cases hx : x = b
    · subst hx; simp [answer]
    · simp [answer, Function.update_of_ne hx]
  have hr : ∀ x, ((answer w b key r).loc x).rd = (w.loc x).rd := by
    intro x; by_cases hx : x = b
    · subst hx; simp [answer]
    · simp [answer, Function.update_of_ne hx]
  exact { hi with
    snap := fun x s h => hi.snap x s (by rw [← hs x]; exact h)
    rd := fun x t fo h => by
      rw [hr x] at h
      obtain ⟨h1, h2⟩ := hi.rd x t fo h
      exact ⟨h1, fun s hsn => h2 s (by rw [← hs x]; exact hsn)⟩ }

theorem inv_sub {P : Pm} {w : TW} (hi : Inv P w) {fl' : List Cp} (hsub : ∀ x ∈ fl', x ∈ w.fl) :
    Inv P { w with fl := fl' } :=
  { hi with
    cp := fun c hc => hi.cp c (hsub c hc)
    rd := fun a t fo h => by
      obtain ⟨h1, h2⟩ := hi.rd a t fo h
      exact ⟨h1, fun s hs hv hl hf => ⟨(h2 s hs hv hl hf).1, fun c hc => (h2 s hs hv hl hf).2 c (hsub c hc)⟩⟩ }

/-- A row write `r` by delivery `a` whose version is one above: every other snapshot is stale. -/
theorem put_snap {w : TW} (hsn : ∀ a s, (w.loc a).snap = some s → s.ver ≤ w.row.ver) {a : Nat} {r : Row}
    (hv : r.ver = w.row.ver + 1) :
    ∀ b s, ((put w a r).loc b).snap = some s → s.ver ≤ r.ver ∧ (s.ver = r.ver → s = r) := by
  intro b s h
  by_cases hb : b = a
  · subst hb; simp only [put, Function.update_self, Option.some.injEq] at h; subst h; exact ⟨le_refl _, fun _ => rfl⟩
  · simp only [put, Function.update_of_ne hb] at h
    have := hsn b s h
    exact ⟨by omega, fun h' => by omega⟩

theorem put_rd {w : TW} (hsn : ∀ a s, (w.loc a).snap = some s → s.ver ≤ w.row.ver) {a : Nat} {r : Row}
    (hv : r.ver = w.row.ver + 1) :
    ∀ b t fo, ((put w a r).loc b).rd = some (t, fo) → ∀ s, ((put w a r).loc b).snap = some s → s.ver ≠ r.ver := by
  intro b t fo h s hs
  by_cases hb : b = a
  · subst hb; simp [put] at h
  · simp only [put, Function.update_of_ne hb] at hs
    have := hsn b s hs
    omega

theorem put_rd_t {w : TW} {a : Nat} {r : Row} :
    ∀ b t fo, ((put w a r).loc b).rd = some (t, fo) → (w.loc b).rd = some (t, fo) := by
  intro b t fo h
  by_cases hb : b = a
  · subst hb; simp [put] at h
  · simpa only [put, Function.update_of_ne hb] using h

/-- A row write that keeps the try, its first send, the last send and the count: the invariant holds after it. -/
theorem inv_put_same {P : Pm} {w : TW} (hi : Inv P w) {a : Nat} {r : Row} (hv : r.ver = w.row.ver + 1)
    (hk : r.k = w.row.k) (hf : r.first = w.row.first) (hl : r.last = w.row.last) (hs : r.sends = w.row.sends) :
    Inv P (put w a r) where
  snap := put_snap (fun a s h => (hi.snap a s h).1) hv
  cp := fun c hc => by
    simp only [put, hk, hf, hl] at hc ⊢; exact hi.cp c hc
  mem := fun k t x h => by simp only [put, hk, hf] at h ⊢; exact hi.mem k t x h
  eff := hi.eff
  effK := fun e he => by simp only [put, hk] at he ⊢; exact hi.effK e he
  rd := fun b t fo h => by
    refine ⟨(hi.rd b t fo (put_rd_t b t fo h)).1, fun s hs hsv => ?_⟩
    exact absurd hsv (put_rd (fun a s h => (hi.snap a s h).1) hv b t fo h s hs)
  last := by simp only [put, hl]; exact hi.last
  first := fun f h => by simp only [put, hf, hl] at h ⊢; exact hi.first f h
  k1 := by simp only [put, hk]; exact hi.k1
  kmax := by simp only [put, hk]; exact hi.kmax
  sends := by simp only [put, hs]; exact hi.sends
  log := fun c hc => by simp only [put, hk] at hc ⊢; exact hi.log c hc

theorem inv_landing {P : Pm} {w : TW} (hi : Inv P w) (hLW : P.land < P.win) {c : Cp} (hc : c ∈ w.fl)
    (hn : w.now < c.t0 + P.land) {fl' : List Cp} (hsub : ∀ x ∈ fl', x ∈ w.fl) (acc : Option Nat) :
    Inv P (landing P w fl' c acc) := by
  obtain ⟨h2, hk, hl, hlt, heq⟩ := hi.cp c hc
  have hkk : c.key.1 = w.row.k := by
    by_contra hne; have := hlt (lt_of_le_of_ne hk hne); omega
  obtain ⟨f, hf, hfc, hfw⟩ := heq hkk
  have hkey : c.key = (w.row.k, 0) := Prod.ext hkk h2
  have hnow : c.t0 ≤ w.now := le_trans hl hi.last
  unfold landing
  rcases hm : w.mem c.key with _ | ⟨l, r⟩
  · have he : w.eff = [] := by
      cases hE : w.eff with
      | nil => rfl
      | cons e es =>
        obtain ⟨he1, t, hm'⟩ := hi.effK e (by simp [hE])
        rw [he1, ← hkey, hm] at hm'; cases hm'
    have hmem : ∀ (x : Res) k t r, Function.update w.mem c.key (some (w.now, x)) (k, 0) = some (t, r) →
        k ≤ w.row.k ∧ (k = w.row.k → ∃ f, w.row.first = some f ∧ f ≤ t) := by
      intro x k t r h
      by_cases hkc : (k, 0) = c.key
      · rw [hkc, Function.update_self] at h
        cases h
        rw [hkey] at hkc; cases hkc
        exact ⟨le_refl _, fun _ => ⟨f, hf, by omega⟩⟩
      · rw [Function.update_of_ne hkc] at h; exact hi.mem k t r h
    show Inv P (applyV w fl' c acc); unfold applyV
    cases acc with
    | none =>
      apply inv_answer
      exact { inv_sub hi hsub with
        mem := hmem .no
        effK := fun e he' => by simp only [he] at he'; cases he' }
    | some o =>
      apply inv_answer
      exact { inv_sub hi hsub with
        mem := hmem (.ok o)
        eff := by simp [he]
        effK := fun e he' => by
          simp only [he, List.mem_singleton] at he'
          subst he'
          exact ⟨hkey, w.now, by simp⟩
        rd := fun a t fo h => by
          obtain ⟨h1, h2⟩ := hi.rd a t fo h
          refine ⟨h1, fun s hs hv hl hf0 => ?_⟩
          have := (h2 s hs hv hl hf0).2 c hc
          omega }
  · obtain ⟨_, hf'⟩ := hi.mem _ _ _ (by rw [← hkey]; exact hm)
    obtain ⟨f', hf'', hfl⟩ := hf' rfl
    rw [hf] at hf''; cases hf''
    have hlt : w.now < l + P.win := by omega
    simp only [hlt, ↓reduceIte]
    exact inv_answer (inv_sub hi hsub) _ _ _

theorem inv_step (P : Pm) (hLW : P.land < P.win) {w : TW} (hi : Inv P w) (x : TA) : Inv P (tstep tz P w x) := by
  cases x with
  | tick =>
    exact { hi with
      cp := fun c hc => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hi.cp c hc
        exact ⟨h1, h2, h3, fun h => by have := h4 h; show c.t0 + P.land ≤ w.now + 1; omega, h5⟩
      rd := fun a t fo h => by
        obtain ⟨h1, h2⟩ := hi.rd a t fo h
        exact ⟨by show t ≤ w.now + 1; omega, h2⟩
      last := by have := hi.last; show w.row.last ≤ w.now + 1; omega }
  | read a =>
    simp only [tstep]
    split_ifs with hn
    · exact { hi with
        snap := fun b s h => by
          by_cases hb : b = a
          · subst hb; simp only [Function.update_self, Option.some.injEq] at h; subst h; exact ⟨le_refl _, fun _ => rfl⟩
          · simp only [Function.update_of_ne hb] at h; exact hi.snap b s h
        rd := fun b t fo h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.rd b t fo h }
    · exact hi
  | send a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact hi
    · simp only []
      split_ifs with hc
      · simp only [canSend, fresh_tz, outOK_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hv, hfin⟩, hout⟩, hb⟩, hwin⟩ := hc
        have hsr : s = w.row := (hi.snap a s hs).2 hv
        subst hsr
        have hsn : ∀ a s, (w.loc a).snap = some s → s.ver ≤ w.row.ver := fun a s h => (hi.snap a s h).1
        have hf0 : ∀ f, w.row.first = some f → f ≤ w.now := fun f h => le_trans (hi.first f h) hi.last
        exact {
          snap := put_snap hsn rfl
          cp := fun c hc => by
            simp only [sendW, put, List.mem_cons] at hc ⊢
            rcases hc with rfl | hc
            · refine ⟨by simp [keyOf, tz], by simp [keyOf], le_refl _, fun h => by simp [keyOf] at h, fun _ => ?_⟩
              cases hfw : w.row.first with
              | none => exact ⟨w.now, rfl, le_refl _, by show w.now + P.land < w.now + P.win; omega⟩
              | some f =>
                simp only [hfw, winOK, tz, Bool.not_true, Bool.false_or, decide_eq_true_eq, ↓reduceIte] at hwin
                exact ⟨f, rfl, hf0 f hfw, hwin⟩
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hi.cp c hc
              refine ⟨h1, h2, le_trans h3 hi.last, h4, fun he => ?_⟩
              obtain ⟨f, hf, hft, hfw⟩ := h5 he
              exact ⟨f, by simp [hf], hft, hfw⟩
          mem := fun k t r h => by
            simp only [sendW, put] at h ⊢
            obtain ⟨h1, h2⟩ := hi.mem k t r h
            refine ⟨h1, fun he => ?_⟩
            obtain ⟨f, hf, hft⟩ := h2 he
            exact ⟨f, by simp [hf], hft⟩
          eff := hi.eff
          effK := fun e he => hi.effK e he
          rd := fun b t fo h => by
            refine ⟨(hi.rd b t fo (put_rd_t b t fo h)).1, fun s hs hsv => ?_⟩
            exact absurd hsv (put_rd hsn rfl b t fo h s hs)
          last := le_refl _
          first := fun f h => by
            simp only [sendW, put, Option.some.injEq] at h ⊢
            cases hfw : w.row.first with
            | none => simp [hfw] at h; omega
            | some f' => simp [hfw] at h; subst h; exact hf0 f' hfw
          k1 := hi.k1
          kmax := hi.kmax
          sends := by simp only [sendW, put, List.length_cons]; have := hi.sends; omega
          log := fun c hc => by
            simp only [sendW, put, List.mem_cons] at hc ⊢
            rcases hc with rfl | hc
            · exact ⟨by simp [keyOf, tz], by simp [keyOf]; exact hi.k1, by simp [keyOf]⟩
            · exact hi.log c hc }
      · exact hi
  | land j acc =>
    simp only [tstep]
    rcases hc : w.fl[j]? with _ | c
    · exact hi
    · simp only []
      split_ifs with hn
      · exact inv_landing hi hLW (List.mem_of_getElem? hc) hn (fun x hx => List.mem_of_mem_eraseIdx hx) acc
      · exact hi
  | store a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact hi
    · rcases ha : (w.loc a).ans with _ | ⟨key, r⟩
      · exact hi
      · simp only []
        split_ifs with hc
        · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq] at hc
          have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1.1
          subst hsr
          exact inv_put_same hi rfl rfl rfl rfl rfl
        · exact hi
  | vread a =>
    simp only [tstep, readOf_tz]
    rcases hs : (w.loc a).snap with _ | s
    · exact hi
    · exact { hi with
        snap := fun b s' h => by
          by_cases hb : b = a
          · subst hb; simp only [Function.update_self, hs, Option.some.injEq] at h; subst h; exact hi.snap b _ hs
          · simp only [Function.update_of_ne hb] at h; exact hi.snap b s' h
        rd := fun b t fo h => by
          by_cases hb : b = a
          · subst hb
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨le_refl _, fun s' hs' hv hl hf0 => ?_⟩
            have hs'' : s = s' := by simpa [hs] using hs'
            subst hs''
            have hsr : s = w.row := (hi.snap b s hs).2 hv
            subst hsr
            refine ⟨?_, fun c hc => ?_⟩
            · cases hE : w.eff with
              | nil => rfl
              | cons e es => simp [hE] at hf0
            · have := (hi.cp c hc).2.2.1; omega
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.rd b t fo h }
  | reopen a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact hi
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        rcases hrd : (w.loc a).rd with _ | ⟨t, fo⟩
        · simp [reopenRow, tz, rdOK]; exact hi
        · by_cases hb : w.row.last + P.land ≤ t
          · have hro : rdOK tz P w.row (some (t, fo)) = some fo := by simp [rdOK, tz, hb]
            cases fo with
            | some o =>
              simp only [reopenRow, tz_read, hro, ↓reduceIte, foundRow_tz]
              exact inv_put_same hi rfl rfl rfl rfl rfl
            | none =>
              obtain ⟨ht, h2⟩ := hi.rd a t none hrd
              obtain ⟨he, hfl⟩ := h2 w.row hs rfl hb rfl
              simp only [reopenRow, tz_read, hro, ↓reduceIte, nextTry]
              split_ifs with hk
              · have hsn : ∀ a s, (w.loc a).snap = some s → s.ver ≤ w.row.ver := fun a s h => (hi.snap a s h).1
                exact {
                  snap := put_snap hsn rfl
                  cp := fun c hc => by
                    simp only [put] at hc ⊢
                    obtain ⟨h1, h2, h3, -, -⟩ := hi.cp c hc
                    have := hfl c hc
                    exact ⟨h1, by omega, h3, fun _ => by omega, fun h => by omega⟩
                  mem := fun k t' r h => by
                    simp only [put] at h ⊢
                    have := (hi.mem k t' r h).1
                    exact ⟨by omega, fun h => by omega⟩
                  eff := hi.eff
                  effK := fun e he' => by simp only [put, he] at he'; cases he'
                  rd := fun b t fo h => by
                    refine ⟨(hi.rd b t fo (put_rd_t b t fo h)).1, fun s hs hsv => ?_⟩
                    exact absurd hsv (put_rd hsn rfl b t fo h s hs)
                  last := hi.last
                  first := fun f h => by simp [put] at h
                  k1 := by simp only [put]; omega
                  kmax := by simp only [put]; omega
                  sends := hi.sends
                  log := fun c hc => by
                    simp only [put] at hc ⊢
                    obtain ⟨h1, h2, h3⟩ := hi.log c hc
                    exact ⟨h1, h2, by omega⟩ }
              · exact inv_put_same hi rfl rfl rfl rfl rfl
          · have hro : rdOK tz P w.row (some (t, fo)) = none := by simp [rdOK, tz, hb]
            simp only [reopenRow, tz_read, hro, ↓reduceIte]; exact hi
      · exact hi
  | giveUp a stop =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact hi
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        rcases hg : giveUpRow tz P w w.row (w.loc a).rd with _ | r
        · exact hi
        · obtain ⟨h1, h2, h3, h4, h5, -⟩ := giveUpRow_spec hg
          exact inv_put_same hi h1 h2 h3 h4 h5
      · exact hi

theorem inv_run (P : Pm) (hLW : P.land < P.win) :
    ∀ (acts : List TA) (w : TW), Inv P w → Inv P (acts.foldl (tstep tz P) w) := by
  intro acts
  induction acts with
  | nil => intro w h; exact h
  | cons x acts ih => intro w h; exact ih _ (inv_step P hLW h x)

theorem landing_row {P : Pm} {w : TW} {fl' : List Cp} {c : Cp} {acc : Option Nat} :
    (landing P w fl' c acc).row = w.row ∧ (landing P w fl' c acc).log = w.log := by
  unfold landing
  rcases w.mem c.key with _ | ⟨l, r⟩
  · cases acc <;> simp [applyV, answer]
  · simp only []; split_ifs
    · simp [answer]
    · cases acc <;> simp [applyV, answer]

/-- One step of z0 from a reachable state: the try never goes back; a stored outcome stays while the try stays; an
ended node's row and the sends no longer change; a send is of the current try, made only while its outcome is not
stored and the node has not ended. -/
theorem step_shape (P : Pm) {w : TW} (hi : Inv P w) (x : TA) :
    let w' := tstep tz P w x
    w.row.k ≤ w'.row.k ∧ (w'.row.k = w.row.k → w.row.out ≠ none → w'.row.out = w.row.out) ∧
    (w.row.fin ≠ none → w'.row = w.row ∧ w'.log = w.log) ∧
    (w'.log = w.log ∨ (w.row.out = none ∧ w.row.fin = none ∧ ∃ c, w'.log = c :: w.log ∧ c.key.1 = w.row.k)) := by
  intro w'
  cases x with
  | tick => simp [w', tstep]
  | read a => simp only [w', tstep]; split_ifs <;> simp
  | send a =>
    simp only [w', tstep]
    rcases hs : (w.loc a).snap with _ | s
    · simp
    · simp only []
      split_ifs with hc
      · simp only [canSend, fresh_tz, outOK_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hv, hfin⟩, hout⟩, -⟩, -⟩ := hc
        have hsr : s = w.row := (hi.snap a s hs).2 hv
        subst hsr
        refine ⟨by simp [sendW, put], fun _ h => absurd hout h, fun h => absurd hfin h, Or.inr ⟨hout, hfin, _, rfl, ?_⟩⟩
        simp [keyOf, tz]
      · simp
  | land j acc =>
    simp only [w', tstep]
    rcases w.fl[j]? with _ | c
    · simp
    · simp only []; split_ifs
      · rw [landing_row.1, landing_row.2]; simp
      · simp
  | store a =>
    simp only [w', tstep]
    rcases hs : (w.loc a).snap with _ | s
    · simp
    · rcases (w.loc a).ans with _ | ⟨key, r⟩
      · simp
      · simp only []
        split_ifs with hc
        · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1.1
          subst hsr
          exact ⟨by simp [put], fun _ h => absurd hc.1.2 h, fun h => absurd hc.1.1.2 h, Or.inl rfl⟩
        · simp
  | vread a =>
    simp only [w', tstep]
    rcases (w.loc a).snap with _ | s <;> simp
  | reopen a =>
    simp only [w', tstep]
    rcases hs : (w.loc a).snap with _ | s
    · simp
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        have hfin := hc.1.2
        rcases hro : rdOK tz P w.row (w.loc a).rd with _ | _ | o
        · simp [reopenRow, tz_read, hro]
        · simp only [reopenRow, tz_read, hro, ↓reduceIte, nextTry]
          split_ifs
          · exact ⟨by simp [put], fun h => by simp [put] at h, fun h => absurd hfin h, Or.inl rfl⟩
          · exact ⟨by simp [put], fun _ h => by simp [put], fun h => absurd hfin h, Or.inl rfl⟩
        · simp only [reopenRow, tz_read, hro, ↓reduceIte, foundRow_tz]
          refine ⟨by simp [put], fun _ h => ?_, fun h => absurd hfin h, Or.inl rfl⟩
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
          simp [put, hy]
      · simp
  | giveUp a stop =>
    simp only [w', tstep]
    rcases hs : (w.loc a).snap with _ | s
    · simp
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        rcases hg : giveUpRow tz P w w.row (w.loc a).rd with _ | r
        · simp
        · obtain ⟨-, h2, -, -, -, h6⟩ := giveUpRow_spec hg
          exact ⟨by simp [put, h2], fun _ h => by simp [put, h6 h], fun h => absurd hc.1.2 h, Or.inl rfl⟩
      · simp

theorem trun_append (g : TEng) (P : Pm) (acts more : List TA) :
    trun g P (acts ++ more) = more.foldl (tstep g P) (trun g P acts) := by
  simp [trun, List.foldl_append]

theorem k_mono (P : Pm) (hLW : P.land < P.win) {w : TW} (hi : Inv P w) :
    ∀ more : List TA, w.row.k ≤ (more.foldl (tstep tz P) w).row.k := by
  intro more
  induction more generalizing w with
  | nil => exact le_refl _
  | cons x more ih => exact le_trans (step_shape P hi x).1 (ih (inv_step P hLW hi x))

/-- The trace form of `step_shape`: after any further actions, an outcome stored for try `k` is still the try's while
the try is `k`, every later send is of a later try, and an ended node stays as it ended, with no send. -/
theorem outcome_final (P : Pm) (hLW : P.land < P.win) {w : TW} (hi : Inv P w) :
    ∀ (more : List TA),
    let w' := more.foldl (tstep tz P) w
    (w.row.out ≠ none → (w'.row.k = w.row.k → w'.row.out = w.row.out) ∧
      ∃ new, w'.log = new ++ w.log ∧ ∀ c ∈ new, w.row.k < c.key.1) ∧
    (w.row.fin ≠ none → w'.row = w.row ∧ w'.log = w.log) := by
  intro more
  induction more using List.reverseRecOn with
  | nil => simp
  | append_singleton more x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    set v := more.foldl (tstep tz P) w
    have hv : Inv P v := inv_run P hLW more w hi
    obtain ⟨hk, hout, hfin, hlog⟩ := step_shape P hv x
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · obtain ⟨ihk, new, hn, hnew⟩ := ih1 hne
      by_cases hvk : v.row.k = w.row.k
      · have hvo := ihk hvk
        refine ⟨fun h' => by rw [hout (by omega) (by rw [hvo]; exact hne), hvo], ?_⟩
        rcases hlog with hl | ⟨ho, -, -⟩
        · exact ⟨new, by rw [hl, hn], hnew⟩
        · exact absurd (hvo ▸ ho) hne
      · have hlt : w.row.k < v.row.k := by
          have : w.row.k ≤ v.row.k := k_mono P hLW hi more
          omega
        refine ⟨fun h' => by omega, ?_⟩
        rcases hlog with hl | ⟨-, -, c, hl, hc⟩
        · exact ⟨new, by rw [hl, hn], hnew⟩
        · exact ⟨c :: new, by rw [hl, hn]; rfl, fun c' hc' => by
            rcases List.mem_cons.1 hc' with rfl | h
            · omega
            · exact hnew c' h⟩
    · obtain ⟨h1, h2⟩ := ih2 hne
      have hf : v.row.fin ≠ none := by rw [h1]; exact hne
      obtain ⟨h3, h4⟩ := hfin hf
      exact ⟨by rw [h3, h1], by rw [h4, h2]⟩

/-! ## Law 1 `node_effect_at_most_once`, law 2 `tries_bounded` -/

/-- Rule (law 1): "under z0's rule the vendor applies at most one effect for the node across all its tries; every key
sent is (run, node, k) with k at most retry.max; a stored definite outcome never changes and no send follows it".
For ANY actions (any number of deliveries, each may crash anywhere, any interleaving, any vendor answers, any instants
the clock reaches), with the landing bound under the window (`P.land < P.win`, World) and a validated `max`: the
vendor applied at most one effect; every request ever sent carried the key `(k, 0)` with `1 ≤ k ≤ max` (the tag `0`:
the key is the row's, never the delivery's); after any further actions, an outcome stored for the current try is
still the try's while the try stays, every later send is of a later try, and an ended node keeps its end and sends
nothing. -/
theorem node_effect_at_most_once (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List TA) :
    let w := trun tz P acts
    w.eff.length ≤ 1 ∧ (∀ c ∈ w.log, c.key.2 = 0 ∧ 1 ≤ c.key.1 ∧ c.key.1 ≤ P.max) ∧
    ∀ more : List TA, let w' := trun tz P (acts ++ more)
      (w.row.out ≠ none → (w'.row.k = w.row.k → w'.row.out = w.row.out) ∧
        ∃ new, w'.log = new ++ w.log ∧ ∀ c ∈ new, w.row.k < c.key.1) ∧
      (w.row.fin ≠ none → w'.row = w.row ∧ w'.log = w.log) := by
  intro w
  have hi : Inv P w := inv_run P hLW acts tw0 (inv0 P h1)
  refine ⟨hi.eff, fun c hc => ?_, fun more => ?_⟩
  · obtain ⟨a, b, c'⟩ := hi.log c hc; exact ⟨a, b, le_trans c' hi.kmax⟩
  · simp only [trun_append]; exact outcome_final P hLW hi more

/-- Rule (law 2): "a node makes at most `retry.max` tries, and its sends are bounded by the step's time budget counted
on the step row". After any actions: the try is between 1 and `max`, and the requests ever sent are at most the
budget (each send counted on the row in the transaction that records it). The run as a whole: `Flow.run_terminates`;
a wait's ticks: `Runner.retry_at_never_buries`'s World line (a `RetryAt` counted on the step row). -/
theorem tries_bounded (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List TA) :
    let w := trun tz P acts
    1 ≤ w.row.k ∧ w.row.k ≤ P.max ∧ w.log.length ≤ P.budget ∧ w.log.length = w.row.sends := by
  intro w
  have hi : Inv P w := inv_run P hLW acts tw0 (inv0 P h1)
  exact ⟨hi.k1, hi.kmax, hi.sends.1 ▸ hi.sends.2, hi.sends.1⟩

/-! ## The record bridged to the row (B1): a node commits exactly when the vendor applied its effect -/

/-- The row holds an applied effect: the node COMMITS (B1), whether or not `until` held of its output. -/
def committedRow (r : Row) : Bool := match r.out with | some (.ok _) => true | _ => false

/-- The bridge invariant: an answer held by a delivery is the vendor's memory of its key (for the current key, its
answer); the row's stored outcome is the vendor's memory of the current key; the vendor's memory of an applied current
key is an effect; a read that found an output found an effect; an ended node with no outcome has nothing applied and
nothing in flight that can still land. -/
structure Inv2 (P : Pm) (w : TW) : Prop where
  ans : ∀ a key r, (w.loc a).ans = some (key, r) →
    ∃ t r', w.mem key = some (t, r') ∧ (key = (w.row.k, 0) → r' = r)
  out : ∀ r, w.row.out = some r → ∃ t, w.mem (w.row.k, 0) = some (t, r)
  memE : ∀ t o, w.mem (w.row.k, 0) = some (t, .ok o) → ((w.row.k, 0), o) ∈ w.eff
  rdF : ∀ a t o, (w.loc a).rd = some (t, some o) → ∃ key, (key, o) ∈ w.eff
  finN : w.row.fin ≠ none → w.row.out = none → w.eff = [] ∧ ∀ c ∈ w.fl, c.t0 + P.land ≤ w.now

theorem inv2_0 (P : Pm) : Inv2 P tw0 where
  ans := by simp [tw0]
  out := by simp [tw0, row0]
  memE := by simp [tw0]
  rdF := by simp [tw0]
  finN := by simp [tw0, row0]

theorem inv2_answer {P : Pm} {w : TW} (h2 : Inv2 P w) (b : Nat) (key : Key) (r : Res)
    (hm : ∃ t, w.mem key = some (t, r)) : Inv2 P (answer w b key r) :=
  { h2 with
    ans := fun x key' r' h => by
      by_cases hx : x = b
      · subst hx
        simp only [answer, Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, ht⟩ := hm
        exact ⟨t, _, ht, fun _ => rfl⟩
      · exact h2.ans x key' r' (by simpa [answer, Function.update_of_ne hx] using h)
    rdF := fun x t o h => by
      by_cases hx : x = b
      · subst hx; exact h2.rdF x t o (by simpa [answer] using h)
      · exact h2.rdF x t o (by simpa [answer, Function.update_of_ne hx] using h) }

theorem inv2_sub {P : Pm} {w : TW} (h2 : Inv2 P w) {fl' : List Cp} (hsub : ∀ x ∈ fl', x ∈ w.fl) :
    Inv2 P { w with fl := fl' } :=
  { h2 with finN := fun h h' => ⟨(h2.finN h h').1, fun c hc => (h2.finN h h').2 c (hsub c hc)⟩ }

theorem inv2_put {P : Pm} {w : TW} (h2 : Inv2 P w) {a : Nat} {r : Row} (hk : r.k = w.row.k)
    (hout : ∀ x, r.out = some x → ∃ t, w.mem (w.row.k, 0) = some (t, x))
    (hfin : r.fin ≠ none → r.out = none → w.eff = [] ∧ ∀ c ∈ w.fl, c.t0 + P.land ≤ w.now) :
    Inv2 P (put w a r) where
  ans := fun b key x h => by
    by_cases hb : b = a
    · subst hb; simp [put] at h
    · have := h2.ans b key x (by simpa [put, Function.update_of_ne hb] using h)
      simpa only [put, hk] using this
  out := fun x h => by simpa only [put, hk] using hout x h
  memE := fun t o h => by
    simp only [put, hk] at h ⊢; exact h2.memE t o h
  rdF := fun b t o h => by
    by_cases hb : b = a
    · subst hb; simp [put] at h
    · exact h2.rdF b t o (by simpa [put, Function.update_of_ne hb] using h)
  finN := fun h h' => hfin h h'

theorem inv2_landing {P : Pm} {w : TW} (hi : Inv P w) (h2 : Inv2 P w) (hLW : P.land < P.win) {c : Cp}
    (hc : c ∈ w.fl) (hn : w.now < c.t0 + P.land) {fl' : List Cp} (hsub : ∀ x ∈ fl', x ∈ w.fl) (acc : Option Nat) :
    Inv2 P (landing P w fl' c acc) := by
  obtain ⟨h2', hk, hl, hlt, heq⟩ := hi.cp c hc
  have hkk : c.key.1 = w.row.k := by
    by_contra hne; have := hlt (lt_of_le_of_ne hk hne); omega
  obtain ⟨f, hf, hfc, hfw⟩ := heq hkk
  have hkey : c.key = (w.row.k, 0) := Prod.ext hkk h2'
  have hfinN : w.row.fin ≠ none → w.row.out = none → False := fun h h' => by
    have := (h2.finN h h').2 c hc; omega
  unfold landing
  rcases hm : w.mem c.key with _ | ⟨l, r⟩
  · have hno : w.row.out = none := by
      rcases ho : w.row.out with _ | x
      · rfl
      · obtain ⟨t, ht⟩ := h2.out x ho; rw [← hkey, hm] at ht; cases ht
    have hans : ∀ (x : Res) b key r', (w.loc b).ans = some (key, r') →
        ∃ t r'', Function.update w.mem c.key (some (w.now, x)) key = some (t, r'') ∧ (key = (w.row.k, 0) → r'' = r') := by
      intro x b key r' h
      obtain ⟨t, r'', hm', hr⟩ := h2.ans b key r' h
      have hne : key ≠ c.key := fun he => by rw [he, hm] at hm'; cases hm'
      exact ⟨t, r'', by rw [Function.update_of_ne hne]; exact hm', hr⟩
    show Inv2 P (applyV w fl' c acc)
    unfold applyV
    cases acc with
    | none =>
      apply inv2_answer _ _ _ _ ⟨w.now, by simp⟩
      exact {
        ans := hans .no
        out := fun r h => absurd (show w.row.out = some r from h) (by simp [hno])
        memE := fun t o h => by
          have h' : Function.update w.mem c.key (some (w.now, .no)) (w.row.k, 0) = some (t, .ok o) := h
          rw [← hkey, Function.update_self] at h'; simp at h'
        rdF := h2.rdF
        finN := fun h h' => (hfinN h h').elim }
    | some o =>
      apply inv2_answer _ _ _ _ ⟨w.now, by simp⟩
      exact {
        ans := hans (.ok o)
        out := fun r h => absurd (show w.row.out = some r from h) (by simp [hno])
        memE := fun t o' h => by
          have h' : Function.update w.mem c.key (some (w.now, .ok o)) (w.row.k, 0) = some (t, .ok o') := h
          rw [← hkey, Function.update_self] at h'
          simp only [Option.some.injEq, Prod.mk.injEq, Res.ok.injEq] at h'
          obtain ⟨-, rfl⟩ := h'
          show ((w.row.k, 0), o) ∈ (c.key, o) :: w.eff
          rw [hkey]; exact List.mem_cons_self
        rdF := fun x t o' h => let ⟨k, hk⟩ := h2.rdF x t o' h; ⟨k, List.mem_cons_of_mem _ hk⟩
        finN := fun h h' => (hfinN h h').elim }
  · obtain ⟨_, hf'⟩ := hi.mem _ _ _ (by rw [← hkey]; exact hm)
    obtain ⟨f', hf'', hfl⟩ := hf' rfl
    rw [hf] at hf''; cases hf''
    have hlt : w.now < l + P.win := by omega
    simp only [hlt, ↓reduceIte]
    exact inv2_answer (inv2_sub h2 hsub) _ _ _ ⟨l, hm⟩

theorem inv2_step (P : Pm) (hLW : P.land < P.win) {w : TW} (hi : Inv P w) (h2 : Inv2 P w) (x : TA) :
    Inv2 P (tstep tz P w x) := by
  cases x with
  | tick =>
    exact { h2 with finN := fun h h' => ⟨(h2.finN h h').1, fun c hc => by
      have := (h2.finN h h').2 c hc; show c.t0 + P.land ≤ w.now + 1; omega⟩ }
  | read a =>
    simp only [tstep]
    split_ifs with hn
    · exact { h2 with
        ans := fun b key r h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · exact h2.ans b key r (by simpa [Function.update_of_ne hb] using h)
        rdF := fun b t o h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · exact h2.rdF b t o (by simpa [Function.update_of_ne hb] using h) }
    · exact h2
  | send a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact h2
    · simp only []
      split_ifs with hc
      · simp only [canSend, fresh_tz, outOK_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hv, hfin⟩, hout⟩, -⟩, -⟩ := hc
        have hsr : s = w.row := (hi.snap a s hs).2 hv
        subst hsr
        exact {
          ans := fun b key r h => by
            by_cases hb : b = a
            · subst hb; simp [sendW, put] at h
            · exact h2.ans b key r (by simpa [sendW, put, Function.update_of_ne hb] using h)
          out := fun r h => by simp [sendW, put, hout] at h
          memE := fun t o h => h2.memE t o h
          rdF := fun b t o h => by
            by_cases hb : b = a
            · subst hb; simp [sendW, put] at h
            · exact h2.rdF b t o (by simpa [sendW, put, Function.update_of_ne hb] using h)
          finN := fun h => by simp [sendW, put, hfin] at h }
      · exact h2
  | land j acc =>
    simp only [tstep]
    rcases hc : w.fl[j]? with _ | c
    · exact h2
    · simp only []
      split_ifs with hn
      · exact inv2_landing hi h2 hLW (List.mem_of_getElem? hc) hn (fun x hx => List.mem_of_mem_eraseIdx hx) acc
      · exact h2
  | store a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact h2
    · rcases ha : (w.loc a).ans with _ | ⟨key, r⟩
      · exact h2
      · simp only []
        split_ifs with hc
        · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨⟨⟨hv, -⟩, -⟩, hkey⟩ := hc
          have hsr : s = w.row := (hi.snap a s hs).2 hv
          subst hsr
          have hk : key = (w.row.k, 0) := by simpa [keyOf, tz] using hkey
          obtain ⟨t, r', hm, hr⟩ := h2.ans a key r ha
          refine inv2_put h2 rfl (fun x hx => ?_) (fun _ h => by simp at h)
          simp only [Option.some.injEq] at hx
          subst hx
          exact ⟨t, by rw [← hk, hm, hr hk]⟩
        · exact h2
  | vread a =>
    simp only [tstep, readOf_tz]
    rcases hs : (w.loc a).snap with _ | s
    · exact h2
    · exact { h2 with
        ans := fun b key r h => by
          by_cases hb : b = a
          · subst hb; exact h2.ans b key r (by simpa using h)
          · exact h2.ans b key r (by simpa [Function.update_of_ne hb] using h)
        rdF := fun b t o h => by
          by_cases hb : b = a
          · subst hb
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, h⟩ := h
            rcases he : w.eff with _ | ⟨e, es⟩
            · simp [he] at h
            · simp only [he, List.head?_cons, Option.map_some, Option.some.injEq] at h
              exact ⟨e.1, by rw [← h]; exact List.mem_cons_self⟩
          · exact h2.rdF b t o (by simpa [Function.update_of_ne hb] using h) }
  | reopen a =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact h2
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        have hfin : w.row.fin = none := hc.1.2
        rcases hrd : (w.loc a).rd with _ | ⟨t, fo⟩
        · simp [reopenRow, tz, rdOK]; exact h2
        · by_cases hb : w.row.last + P.land ≤ t
          · have hro : rdOK tz P w.row (some (t, fo)) = some fo := by simp [rdOK, tz, hb]
            cases fo with
            | some o =>
              simp only [reopenRow, tz_read, hro, ↓reduceIte, foundRow_tz]
              refine inv2_put h2 rfl (fun x hx => ?_) (fun _ h => by simp at h)
              rcases ho : w.row.out with _ | y
              · simp only [ho, Option.getD_none, Option.some.injEq] at hx
                subst hx
                obtain ⟨key, hke⟩ := h2.rdF a t o hrd
                obtain ⟨hk, t', ht⟩ := hi.effK _ hke
                exact ⟨t', by rw [← hk]; exact ht⟩
              · simp only [ho, Option.getD_some, Option.some.injEq] at hx
                subst hx; exact h2.out _ ho
            | none =>
              obtain ⟨ht, h2'⟩ := hi.rd a t none hrd
              obtain ⟨he, hfl⟩ := h2' w.row hs rfl hb rfl
              simp only [reopenRow, tz_read, hro, ↓reduceIte, nextTry]
              split_ifs with hk
              · exact {
                  ans := fun b key r h => by
                    by_cases hb' : b = a
                    · subst hb'; simp [put] at h
                    · obtain ⟨t', r', hm, -⟩ := h2.ans b key r (by simpa [put, Function.update_of_ne hb'] using h)
                      refine ⟨t', r', hm, fun hkey => ?_⟩
                      exfalso
                      simp only [put] at hkey
                      subst hkey
                      have := (hi.mem _ _ _ hm).1; omega
                  out := fun r h => by simp [put] at h
                  memE := fun t' o h => by
                    exfalso; simp only [put] at h; have := (hi.mem _ _ _ h).1; omega
                  rdF := fun b t' o h => by
                    by_cases hb' : b = a
                    · subst hb'; simp [put] at h
                    · exact h2.rdF b t' o (by simpa [put, Function.update_of_ne hb'] using h)
                  finN := fun h => absurd hfin (by simpa [put] using h) }
              · exact inv2_put h2 rfl (fun x hx => h2.out x hx) (fun _ _ => ⟨he, fun c hc => le_trans (hfl c hc) ht⟩)
          · have hro : rdOK tz P w.row (some (t, fo)) = none := by simp [rdOK, tz, hb]
            simp only [reopenRow, tz_read, hro, ↓reduceIte]; exact h2
      · exact h2
  | giveUp a stop =>
    simp only [tstep]
    rcases hs : (w.loc a).snap with _ | s
    · exact h2
    · simp only []
      split_ifs with hc
      · simp only [fresh_tz, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hsr : s = w.row := (hi.snap a s hs).2 hc.1.1
        subst hsr
        have hg : tz.giveRead = true := rfl
        unfold giveUpRow
        rcases ho : w.row.out with _ | y
        · simp only [hg, ↓reduceIte]
          rcases hrd : (w.loc a).rd with _ | ⟨t, fo⟩
          · simp only [rdOK]; exact h2
          · by_cases hb : w.row.last + P.land ≤ t
            · have hro : rdOK tz P w.row (some (t, fo)) = some fo := by simp [rdOK, tz, hb]
              rw [hro]
              cases fo with
              | some o =>
                refine inv2_put h2 rfl (fun x hx => ?_) (fun _ h => by simp at h)
                simp only [Option.some.injEq] at hx
                subst hx
                obtain ⟨key, hke⟩ := h2.rdF a t o hrd
                obtain ⟨hk, t', ht⟩ := hi.effK _ hke
                exact ⟨t', by rw [← hk]; exact ht⟩
              | none =>
                obtain ⟨ht, h2'⟩ := hi.rd a t none hrd
                obtain ⟨he, hfl⟩ := h2' w.row hs rfl hb rfl
                exact inv2_put h2 rfl (fun x hx => by simp [ho] at hx)
                  (fun _ _ => ⟨he, fun c hc => le_trans (hfl c hc) ht⟩)
            · have hro : rdOK tz P w.row (some (t, fo)) = none := by simp [rdOK, tz, hb]
              rw [hro]; exact h2
        · exact inv2_put h2 rfl (fun x hx => by simp at hx; subst hx; exact h2.out _ ho) (fun _ h => by simp at h)
      · exact h2

theorem inv2_run (P : Pm) (hLW : P.land < P.win) :
    ∀ (acts : List TA) (w : TW), Inv P w → Inv2 P w → Inv2 P (acts.foldl (tstep tz P) w) := by
  intro acts
  induction acts with
  | nil => intro w _ h; exact h
  | cons x acts ih => intro w hi h; exact ih _ (inv_step P hLW hi x) (inv2_step P hLW hi h x)

/-- Once the node has ended, no action changes the vendor's effects. -/
theorem eff_step_ended (P : Pm) {w : TW} (hi : Inv P w) (h2 : Inv2 P w) (hf : w.row.fin ≠ none) (x : TA) :
    (tstep tz P w x).eff = w.eff := by
  cases x
  case land j acc =>
    simp only [tstep]
    rcases hc : w.fl[j]? with _ | c
    · rfl
    · simp only []
      split_ifs with hn
      · have hcm := List.mem_of_getElem? hc
        obtain ⟨h2', hk, hl, hlt, heq⟩ := hi.cp c hcm
        have hkk : c.key.1 = w.row.k := by
          by_contra hne; have := hlt (lt_of_le_of_ne hk hne); omega
        have hkey : c.key = (w.row.k, 0) := Prod.ext hkk h2'
        rcases ho : w.row.out with _ | r
        · have := (h2.finN hf ho).2 c hcm; omega
        · obtain ⟨t, ht⟩ := h2.out r ho
          rw [← hkey] at ht
          obtain ⟨f, hf', hfc, hfw⟩ := heq hkk
          obtain ⟨_, hm⟩ := hi.mem _ _ _ (by rw [← hkey]; exact ht)
          obtain ⟨f', hf'', hfl⟩ := hm rfl
          rw [hf'] at hf''; cases hf''
          have hlt' : w.now < t + P.win := by omega
          simp [landing, ht, hlt', answer]
      · rfl
  all_goals (simp only [tstep]; repeat' split) <;> rfl

theorem eff_ended (P : Pm) (hLW : P.land < P.win) {w : TW} (hi : Inv P w) (h2 : Inv2 P w) (hf : w.row.fin ≠ none) :
    ∀ more : List TA, (more.foldl (tstep tz P) w).eff = w.eff ∧ (more.foldl (tstep tz P) w).row = w.row := by
  intro more
  induction more generalizing w with
  | nil => simp
  | cons x more ih =>
    simp only [List.foldl_cons]
    have hr := ((step_shape P hi x).2.2.1 hf).1
    have he := eff_step_ended P hi h2 hf x
    obtain ⟨h1, h1'⟩ := ih (inv_step P hLW hi x) (inv2_step P hLW hi h2 x) (by rw [hr]; exact hf)
    exact ⟨h1.trans he, h1'.trans hr⟩

/-- Rule (B1, the bridge of the record to the row): "a node commits exactly when its row holds an applied effect,
whether or not `until` holds". For ANY actions (as law 1), once the node has ended (done, failed at `max`, failed by
`until`, failed or committed at a spent budget): the vendor applied an effect for it exactly when its row holds an
applied outcome (`committedRow`: `out = some (ok _)`, stored or found by the read), and no further action changes
either the vendor's effects or the row. So a run's record built from its rows (`recOf`) plans every node the vendor
charged (`applied_is_planned`), and never a node it did not. Control `give_up_without_read_loses_payment`. -/
theorem committed_iff_effect (P : Pm) (hLW : P.land < P.win) (h1 : 1 ≤ P.max) (acts : List TA)
    (hf : (trun tz P acts).row.fin ≠ none) :
    ((trun tz P acts).eff ≠ [] ↔ committedRow (trun tz P acts).row = true) ∧
    ∀ more : List TA, (trun tz P (acts ++ more)).eff = (trun tz P acts).eff ∧
      (trun tz P (acts ++ more)).row = (trun tz P acts).row := by
  have hi : Inv P (trun tz P acts) := inv_run P hLW acts tw0 (inv0 P h1)
  have h2 : Inv2 P (trun tz P acts) := inv2_run P hLW acts tw0 (inv0 P h1) (inv2_0 P)
  refine ⟨⟨fun he => ?_, fun hc => ?_⟩, fun more => by rw [trun_append]; exact eff_ended P hLW hi h2 hf more⟩
  · obtain ⟨e, he'⟩ : ∃ e, e ∈ (trun tz P acts).eff := by
      cases hE : (trun tz P acts).eff with
      | nil => exact absurd hE he
      | cons e es => exact ⟨e, by simp⟩
    obtain ⟨hk, t, ht⟩ := hi.effK e he'
    rcases ho : (trun tz P acts).row.out with _ | r
    · exact absurd (h2.finN hf ho).1 he
    · obtain ⟨t', ht'⟩ := h2.out r ho
      rw [← hk, ht] at ht'
      simp only [Option.some.injEq, Prod.mk.injEq] at ht'
      obtain ⟨-, rfl⟩ := ht'
      simp [committedRow, ho]
  · unfold committedRow at hc
    rcases ho : (trun tz P acts).row.out with _ | r
    · simp [ho] at hc
    · cases r with
      | no => simp [ho] at hc
      | ok o =>
        obtain ⟨t, ht⟩ := h2.out _ ho
        exact List.ne_nil_of_mem (h2.memE t o ht)

/-! ## Witnesses and controls of laws 1 and 2 -/

/-- Landing bound 1, window 3, budget 10, `max` 3, `until` always true. -/
def P0 : Pm := ⟨1, 3, 10, 3, fun _ => true⟩

/-- Delivery 0 sends at 0 and its request is lost; delivery 1 (a redelivery) re-sends the same try at 1, inside the
window; that request lands and is applied (output 5); delivery 1 stores `ok 5`; the lost request can no longer land. -/
def lostThenResend : List TA := [.read 0, .send 0, .tick, .read 1, .send 1, .land 0 (some 5), .store 1]

/-- Witness (law 1): "an unknown outcome, a re-send of the same try that answers ok: one effect": the node is done,
one effect, both sends carried the key (1, 0), and the first request cannot land afterwards. -/
theorem resend_same_try_one_effect :
    let w := trun tz P0 lostThenResend
    w.eff = [((1, 0), 5)] ∧ w.row.fin = some true ∧ w.row.out = some (.ok 5) ∧ w.log.map (·.key) = [(1, 0), (1, 0)] ∧
    (trun tz P0 (lostThenResend ++ [.land 0 (some 6)])).eff.length = 1 := by
  decide

/-- Delivery 0 sends try 1 (its answer lost, the request still in flight), opens the next try, sends it; both
requests land and are applied. -/
def noRead : List TA := [.read 0, .send 0, .reopen 0, .send 0, .land 0 (some 5), .land 0 (some 6)]

/-- Control `new_try_without_read_pays_twice`: "try 1 lost its answer, try 2 opens with no read: two effects"; z0 on
the same actions refuses the reopen (no read), re-sends try 1 under its key and the vendor applies one effect. -/
theorem new_try_without_read_pays_twice :
    (trun { read := false } P0 noRead).eff.length = 2 ∧ (trun tz P0 noRead).eff.length = 1 := by
  decide

/-- Delivery 0 sends try 1 at 0, reads the object at 0 (not done: the request has not landed), opens try 2, sends it;
both land. -/
def earlyRead : List TA := [.read 0, .send 0, .vread 0, .reopen 0, .send 0, .land 0 (some 5), .land 0 (some 6)]

/-- Control `read_before_landing_pays_twice`: "the read made before first-send + L says not done, try 2 opens, try 1
lands: two effects"; z0 refuses the reopen (the read is before the landing bound): one effect. -/
theorem read_before_landing_pays_twice :
    (trun { bound := false } P0 earlyRead).eff.length = 2 ∧ (trun tz P0 earlyRead).eff.length = 1 := by
  decide

/-- Delivery 0 sends try 1 at 0 (lost), re-sends it at 1 (in flight), reads at 1 (one landing bound after the FIRST
send, not after the last), opens try 2 and sends; try 2 lands, then the re-send of try 1. -/
def firstRead : List TA :=
  [.read 0, .send 0, .tick, .send 0, .vread 0, .reopen 0, .send 0, .land 0 (some 5), .land 0 (some 6)]

/-- Control `read_after_first_send_pays_twice` (the bound counted from the try's first send, as the brief's wording
has it, instead of from the last send): a re-send inside the window is still in flight at the read: two effects; z0
counts from the last send and refuses the reopen: one effect. -/
theorem read_after_first_send_pays_twice :
    (trun { fromLast := false } P0 firstRead).eff.length = 2 ∧ (trun tz P0 firstRead).eff.length = 1 := by
  decide

/-- Delivery 0 sends at 0; the request lands and is applied, the answer is lost; at 3 (the window, 3, has passed since
the landing) the same key is sent again and lands at 3. -/
def pastWindow : List TA := [.read 0, .send 0, .land 0 (some 5), .tick, .tick, .tick, .send 0, .land 0 (some 6)]

/-- Control `resend_past_window_pays_twice`: "the same key re-sent after W with no read: the vendor forgot it, two
effects"; z0 refuses the re-send outside the window. -/
theorem resend_past_window_pays_twice :
    (trun { win := false } P0 pastWindow).eff.length = 2 ∧ (trun tz P0 pastWindow).eff.length = 1 := by
  decide

/-- Deliveries 0 and 1 both read the object after try 1's landing bound (not done); 0 opens try 2, sends, it lands
(applied, the answer lost); 1, from its stale row, opens try 2 again (no `if_match`), which clears the first-send
instant; two ticks later it sends try 2 again and re-sends it inside ITS window, landing past the vendor's memory of
the first landing. -/
def staleReopen : List TA :=
  [.read 0, .send 0, .tick, .read 1, .vread 0, .vread 1, .reopen 0, .send 0, .land 0 (some 5), .reopen 1, .tick,
    .tick, .send 1, .tick, .send 1, .land 0 (some 6)]

/-- Control `reopen_without_if_match_pays_twice`: the row write of a stale delivery that skips `if_match` resets the
try's first send: two effects; z0 refuses the stale write: one effect. -/
theorem reopen_without_if_match_pays_twice :
    (trun { ifMatch := false } P0 staleReopen).eff.length = 2 ∧ (trun tz P0 staleReopen).eff.length = 1 := by
  decide

/-- (Landing bound 2, window 3.) Delivery 0 sends at 0; the request lands at once and is applied, the answer is lost;
at 2 (inside the window counted from the send, but less than one landing bound before its end) the same key is
re-sent; it lands at 3, when the vendor has forgotten the key (remembered from 0 for 3). -/
def lateResend : List TA := [.read 0, .send 0, .land 0 (some 5), .tick, .tick, .send 0, .tick, .land 0 (some 6)]

/-- Control `resend_near_window_end_pays_twice` (the brief's "within W of its first send", `now < first + W`): the
re-send lands past the vendor's memory: two effects; z0 re-sends only while `now + L < first + W`: one effect. -/
theorem resend_near_window_end_pays_twice :
    (trun { winL := false } { P0 with land := 2 } lateResend).eff.length = 2 ∧
    (trun tz { P0 with land := 2 } lateResend).eff.length = 1 := by
  decide

/-- Witness (law 1, `until`): "an `until` false on an applied effect does not open a new try": the try answers ok 5,
`until` refuses 5; the read finds the effect, the node ends failed; one effect, one key. -/
theorem until_false_ends_failed :
    let w := trun tz { P0 with done := fun _ => false }
      [.read 0, .send 0, .land 0 (some 5), .store 0, .tick, .vread 0, .reopen 0, .send 0]
    w.eff.length = 1 ∧ w.row.fin = some false ∧ w.row.k = 1 ∧ w.log.length = 1 := by
  decide

/-- Deliveries 0 and 1 read the fresh row; 0 sends at 0, its request is applied, the answer lost; at 3 the vendor has
forgotten the key; 1 sends from its stale row (no first send on it). -/
def staleSend : List TA := [.read 0, .read 1, .send 0, .land 0 (some 5), .tick, .tick, .tick, .send 1, .land 0 (some 6)]

/-- Delivery 0's try 1 is refused (the answer held, not stored); delivery 1 reads past the landing bound, opens try 2,
sends, it is applied and stored: the node is done; then delivery 0 stores its stale answer. -/
def staleStore : List TA :=
  [.read 0, .send 0, .land 0 none, .tick, .read 1, .vread 1, .reopen 1, .send 1, .land 0 (some 7), .store 1, .store 0]

/-- Controls (law 1, `if_match` on the send and on the store): "a send from a stale row with no `if_match` takes the
row for a fresh try: past the vendor's memory, two effects"; "a store from a stale row with no `if_match` overwrites
a node that ended done: the stored outcome changes (the node is back at try 1, not ended)"; z0 refuses both writes. -/
theorem stale_writes_without_if_match :
    (trun { ifMatch := false } P0 staleSend).eff.length = 2 ∧ (trun tz P0 staleSend).eff.length = 1 ∧
    (trun tz P0 staleStore.dropLast).row.fin = some true ∧
    (trun { ifMatch := false } P0 staleStore).row.fin = none ∧ (trun tz P0 staleStore).row.fin = some true := by
  decide

/-- Two deliveries each send try 1 inside the window; both land. -/
def twoDeliveries : List TA := [.read 0, .send 0, .land 0 (some 5), .read 1, .send 1, .land 0 (some 6)]

/-- Control `key_per_delivery_pays_twice` (the try machine's form of `Flow.key_per_delivery_calls_twice`, used by law 3
for the undo key): "the key tagged by the delivery: the vendor sees two keys and applies twice"; z0: one effect. -/
theorem key_per_delivery_pays_twice :
    (trun { tag := true } P0 twoDeliveries).eff.length = 2 ∧ (trun tz P0 twoDeliveries).eff.length = 1 := by
  decide

/-- Three tries, each refused definitely: each new try after a read past the landing bound. -/
def threeRefusals : List TA :=
  [.read 0, .send 0, .land 0 none, .store 0, .tick, .vread 0, .reopen 0,
   .send 0, .land 0 none, .store 0, .tick, .vread 0, .reopen 0,
   .send 0, .land 0 none, .store 0, .tick, .vread 0, .reopen 0, .send 0]

/-- Witness (law 2): "three tries refused: the node fails at `max` and sends nothing more": keys (1,0), (2,0), (3,0),
the node failed, no effect; the reopen and the send after the third refusal change nothing. Control (the budget
conjunct): with a budget of 2 the third try is never sent. -/
theorem three_refusals_fail :
    let w := trun tz P0 threeRefusals
    w.row.k = 3 ∧ w.row.fin = some false ∧ w.log.map (·.key) = [(3, 0), (2, 0), (1, 0)] ∧ w.eff = [] ∧
    (trun tz { P0 with budget := 2 } threeRefusals).log.length = 2 := by
  decide

/-! ## Law 6 `validator_one_compensate`: the declaration -/

/-- A node of a definition with its compensation: `Flow`'s node, whether it is a pure node (L92's `fn`), and its
`compensate` entries (the validator allows at most one). -/
structure CNode where
  base : Flow.Node
  pure : Bool
  comp : List Flow.Target
deriving DecidableEq

abbrev CDef := List CNode

/-- The validator's check of node `i`: `Flow`'s check, at most one `compensate`, none on a `wait` or a pure node, and
its target a literal (as `Flow.targets_in_allowlist`'s call targets). -/
def CNode.okC (i : Nat) (n : CNode) : Bool :=
  n.base.ok i && decide (n.comp.length ≤ 1) &&
  (n.comp.isEmpty || (!n.pure && (match n.base.kind with | .wait _ => false | _ => true))) &&
  n.comp.all (fun t => match t with | .lit _ _ => true | .ref _ => false)

def validC (d : CDef) : Bool := (List.range d.length).all fun i => match d[i]? with
  | some n => n.okC i
  | none => false

/-- The compensation target a node declares. -/
def compOf (n : CNode) : Option (Nat × Nat) := match n.comp with
  | [.lit r c] => some (r, c)
  | _ => none

def compNode (rc : Nat × Nat) : Flow.Node := ⟨.call (.lit rc.1 rc.2), [], some 1, some 1⟩

/-- The definition stored on the version: the nodes, and one call per compensation target, so the compensation
targets are among the targets `Flow.allow` computes (high impact reads them; since L118 they grant nothing). -/
def judged (d : CDef) : Flow.Def := d.map (·.base) ++ (d.filterMap compOf).map compNode

theorem validC_node {d : CDef} (hv : validC d = true) {i : Nat} {n : CNode} (h : d[i]? = some n) :
    n.okC i = true := by
  have hi : i < d.length := (List.getElem?_eq_some_iff.1 h).1
  have := List.all_eq_true.1 hv i (List.mem_range.2 hi)
  simpa [h] using this

/-- Rule (law 6): "the validator refuses a node with two `compensate`, a `compensate` on a `wait` or a pure node, and a
compensation target that is not a literal; the compensation targets join the definition's targets". A
definition the validator accepts: its nodes pass `Flow`'s validator (so `Flow.run_terminates` holds of them); every
node has at most one `compensate`, none on a wait or a pure node, every target a literal, and a node that declares one
has its target among the targets of the stored definition, which also holds every call target of the nodes. -/
theorem validator_one_compensate {d : CDef} (hv : validC d = true) :
    Flow.valid (d.map (·.base)) = true ∧
    (∀ n ∈ d, n.comp.length ≤ 1 ∧ (n.comp ≠ [] → n.pure = false ∧ ∀ t, n.base.kind ≠ .wait t) ∧
      (∀ t ∈ n.comp, ∃ r c, t = .lit r c) ∧ (n.comp ≠ [] → ∃ rc, compOf n = some rc) ∧
      ∀ rc, compOf n = some rc → rc ∈ Flow.allow (judged d)) ∧
    ∀ rc ∈ Flow.allow (d.map (·.base)), rc ∈ Flow.allow (judged d) := by
  refine ⟨?_, fun n hn => ?_, fun rc h => ?_⟩
  · unfold Flow.valid
    apply List.all_eq_true.2
    intro i hi
    rw [List.length_map, List.mem_range] at hi
    have h : d[i]? = some d[i] := List.getElem?_eq_getElem hi
    have hok := validC_node hv h
    simp only [CNode.okC, Bool.and_eq_true] at hok
    simp only [List.getElem?_map, h, Option.map_some]
    exact hok.1.1.1
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hn
    have hok := validC_node hv hi
    simp only [CNode.okC, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
      Bool.not_eq_true', List.all_eq_true] at hok
    obtain ⟨⟨⟨-, hlen⟩, hw⟩, hlit⟩ := hok
    have hlit' : ∀ t ∈ n.comp, ∃ r c, t = .lit r c := by
      intro t ht
      have := hlit t ht
      rcases t with ⟨r, c⟩ | p
      · exact ⟨r, c, rfl⟩
      · simp at this
    refine ⟨hlen, fun hne => ?_, hlit', fun hne => ?_, fun rc hrc => ?_⟩
    · rcases hw with h | ⟨hp, hk⟩
      · exact absurd h hne
      · refine ⟨hp, fun t ht => ?_⟩
        rw [ht] at hk; simp at hk
    · rcases hc : n.comp with _ | ⟨t, _ | ⟨t', ts⟩⟩
      · exact absurd hc hne
      · obtain ⟨r, c, rfl⟩ := hlit' t (by simp [hc])
        exact ⟨(r, c), by simp [compOf, hc]⟩
      · rw [hc] at hlen; simp at hlen
    · unfold judged Flow.allow
      rw [List.flatMap_append]
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨compNode rc, ?_, by simp [compNode]⟩)
      exact List.mem_map.2 ⟨rc, List.mem_filterMap.2 ⟨n, hn, hrc⟩, rfl⟩
  · unfold judged Flow.allow at *
    rw [List.flatMap_append]
    exact List.mem_append_left _ h

/-- A valid call node (`Flow.Node.ok 0`), a valid wait. -/
def payN : Flow.Node := ⟨.call (.lit 1 1), [], some 1, some 1⟩
def waitN : Flow.Node := ⟨.wait (some 1), [], some 1, some 1⟩

/-- Witness and controls (law 6), one clause each against the accepted node `⟨payN, false, [.lit 1 2]⟩`: two
`compensate`; one on a wait; one on a pure node; a target by path. -/
theorem validator_controls :
    validC [⟨payN, false, [.lit 1 2]⟩] = true ∧
    validC [⟨payN, false, [.lit 1 2, .lit 1 3]⟩] = false ∧
    validC [⟨waitN, false, [.lit 1 2]⟩] = false ∧ validC [⟨waitN, false, []⟩] = true ∧
    validC [⟨payN, true, [.lit 1 2]⟩] = false ∧
    validC [⟨payN, false, [.ref 0]⟩] = false := by
  decide

/-! ## Laws 3, 4, 5: compensation of a failed run -/

/-- What a run did before it failed, in order: a node started, a node committed. -/
inductive RE
  | start (n : Nat)
  | commit (n : Nat)
deriving DecidableEq

def commitsOf : List RE → List Nat := List.filterMap fun e => match e with | .commit n => some n | _ => none
def startsOf : List RE → List Nat := List.filterMap fun e => match e with | .start n => some n | _ => none

/-- Node `n` declares a compensation. -/
def declares (d : CDef) (n : Nat) : Bool := ((d[n]?).bind compOf).isSome

/-- The engine's choices the controls turn: compensate the nodes that STARTED (`started`), in forward order (`fwd`),
skip a compensation that could not complete (`skip`), commit only a node that ended done (`fromDone`, the record not
bridged to the row), a remaining plan naming only the failing node (`one`). z0: the defaults. -/
structure CEng where
  started : Bool := false
  fwd : Bool := false
  skip : Bool := false
  fromDone : Bool := false
  one : Bool := false

def cz : CEng := {}

/-- B1: a node commits when its row holds an applied effect (`committedRow`), whether or not `until` held; the
control `fromDone` commits only a node that ended done. -/
def commitR (g : CEng) (r : Row) : Bool := if g.fromDone then r.fin == some true else committedRow r

/-- The run's record from its nodes' rows, in the order they ran: each started, and committed when its row says so. -/
def recOf (g : CEng) : List (Nat × Row) → List RE
  | [] => []
  | (n, r) :: ns => .start n :: ((if commitR g r then [RE.commit n] else []) ++ recOf g ns)

theorem mem_commits_recOf (g : CEng) (n : Nat) : ∀ ns : List (Nat × Row),
    n ∈ commitsOf (recOf g ns) ↔ ∃ r, (n, r) ∈ ns ∧ commitR g r = true := by
  intro ns
  induction ns with
  | nil => simp [recOf, commitsOf]
  | cons x ns ih =>
    obtain ⟨m, r⟩ := x
    have h : commitsOf (recOf g ((m, r) :: ns)) = (if commitR g r then [m] else []) ++ commitsOf (recOf g ns) := by
      simp only [recOf]; unfold commitsOf; split_ifs <;> simp
    rw [h, List.mem_append, ih]
    split_ifs with hc <;> aesop

/-- The compensations to run: the nodes that declare one, in the reverse of the commit order. -/
def plan (g : CEng) (d : CDef) (ev : List RE) : List Nat :=
  let base := (if g.started then startsOf ev else commitsOf ev).filter (declares d)
  if g.fwd then base else base.reverse

/-- A compensation's own try machine's end (laws 1 and 2 on the key `(run, node, undo, k)`): done, failed at its cap, or
refused definitely. -/
inductive COut
  | done
  | capped
  | refused
deriving DecidableEq

inductive End
  | running
  | compensated
  | incident
deriving DecidableEq

/-- A compensation's machine end read from its row (R6, F1): done; failed holding a definite refusal; failed otherwise
(at `max`, or at a spent budget through a read that found nothing); not ended: no answer yet (`running`). -/
def coutOf (r : Row) : Option COut := match r.fin with
  | some true => some .done
  | some false => some (if r.out == some .no then .refused else .capped)
  | none => none

/-- The end of the compensation: the nodes compensated in order, the run's end, `rest`: the
REMAINING plan, the node that could not complete first (F2: the earlier-committed nodes are recorded, not forgotten). -/
structure CR where
  done : List Nat
  fin : End
  rest : List Nat
deriving DecidableEq

/-- What the world gives each compensation step: the state its transaction reads, the request Go builds for it, and the
end of its try machine. -/
abbrev CE := FlowAuthority.W × FlowAuthority.Call × COut

/-- The compensation of node `n` calls the node's declared target (bound to the node, never the request's). -/
def compCall (d : CDef) (n : Nat) (x : FlowAuthority.Call) : FlowAuthority.Call :=
  { x with c := ((d[n]?).bind compOf).getD x.c }

/-- A compensation completes: L90's `stepOK` allows it at its own instant (the run `r` started by `s`) AND its try
machine ended done. -/
def okJ (keys : List (Sources.SetSrc × Conditions.V)) (i : Nat) (r : Conditions.V)
    (s : List Conditions.V) (d : CDef) (n : Nat) (e : CE) : Bool :=
  FlowAuthority.stepOKg FlowAuthority.sz0 keys e.1 i r s (compCall d n e.2.1) && e.2.2 == .done

/-- The compensation driver: each planned node in order; one that cannot complete ends the run `incident` with the
remaining plan from it (z0), or is skipped (`skip`); no world answer yet: `running`. -/
def drive (g : CEng) (ok : Nat → CE → Bool) : List Nat → List CE → CR
  | [], _ => ⟨[], .compensated, []⟩
  | _ :: _, [] => ⟨[], .running, []⟩
  | n :: ns, e :: es =>
    if ok n e then
      let r := drive g ok ns es
      ⟨n :: r.done, r.fin, r.rest⟩
    else if g.skip then drive g ok ns es
    else ⟨[], .incident, if g.one then [n] else n :: ns⟩

theorem drive_prefix (ok : Nat → CE → Bool) : ∀ (p : List Nat) (ws : List CE),
    (drive cz ok p ws).done <+: p ∧
    ((drive cz ok p ws).fin = .compensated ↔ p.length ≤ ws.length ∧ (p.zip ws).all (fun e => ok e.1 e.2) = true) ∧
    ((drive cz ok p ws).fin = .incident ↔ (p.zip ws).all (fun e => ok e.1 e.2) = false) ∧
    ((drive cz ok p ws).fin = .incident →
      (drive cz ok p ws).rest ≠ [] ∧ (drive cz ok p ws).done ++ (drive cz ok p ws).rest = p) ∧
    ((drive cz ok p ws).fin ≠ .incident → (drive cz ok p ws).rest = []) ∧
    ((drive cz ok p ws).fin = .compensated → (drive cz ok p ws).done = p) := by
  intro p
  induction p with
  | nil => intro ws; simp [drive]
  | cons n ns ih =>
    intro ws
    cases ws with
    | nil => simp [drive]
    | cons e es =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih es
      by_cases hok : ok n e = true
      · simp only [drive, hok, ↓reduceIte, List.zip_cons_cons, List.all_cons, Bool.true_and, List.length_cons,
          Nat.add_le_add_iff_right]
        refine ⟨List.cons_prefix_cons.2 ⟨rfl, h1⟩, h2, h3, fun h => ?_, h5, fun h => by rw [h6 h]⟩
        obtain ⟨hne, heq⟩ := h4 h
        exact ⟨hne, by rw [List.cons_append, heq]⟩
      · simp only [Bool.not_eq_true] at hok
        simp [drive, hok, cz]

/-- Rule (law 3): "on any failed run, the set of compensated nodes is exactly the committed nodes that declare one;
each is compensated at most once; never a node that did not commit". For any record of the run, any definition and
any answers of the world (`ok` is any judgement of a compensation; z0's is `okJ`): the plan holds exactly the
committed nodes that declare a compensation, without repetition when the commits have none (a node commits once:
`Flow`'s step row); what is compensated is a prefix of the plan, all of it when the run ends `compensated`, and only
committed nodes. Each compensation's effect is at most once by law 1 on its own key (`node_effect_at_most_once`; the
control `key_per_delivery_pays_twice` is the undo keyed per delivery). -/
theorem compensate_committed_only_once (d : CDef) (ev : List RE) (ok : Nat → CE → Bool) (ws : List CE) :
    let p := plan cz d ev
    let R := drive cz ok p ws
    (∀ n, n ∈ p ↔ n ∈ commitsOf ev ∧ declares d n = true) ∧ ((commitsOf ev).Nodup → p.Nodup) ∧
    R.done <+: p ∧ (R.fin = .compensated → R.done = p) ∧ ∀ n ∈ R.done, n ∈ commitsOf ev := by
  intro p R
  have hp : p = ((commitsOf ev).filter (declares d)).reverse := rfl
  obtain ⟨h1, -, -, -, -, h6⟩ := drive_prefix ok p ws
  refine ⟨fun n => by simp [hp, List.mem_filter], fun hn => by rw [hp]; exact List.nodup_reverse.2 (hn.filter _), h1, h6,
    fun n hn => ?_⟩
  have := h1.subset hn
  rw [hp, List.mem_reverse, List.mem_filter] at this
  exact this.1

/-- Rule (law 3 bridged to the row, B1): "every node whose effect the vendor applied is compensated, a node it did not
charge never is". For the nodes of a run, each its own try machine under z0's rule (any actions, `land < win`, a
validated `max`), and the run's record read from their rows (`recOf`): a node that ended with an effect applied (done,
or failed by `until` or at a spent budget) and declares a compensation is in the plan; every planned node's row holds
an applied effect, and the vendor applied one if the node ended. Control `plan_from_done_skips_refund` (P1b: an
engine that commits only a node that ended done leaves a payment taken, unrefunded, with nothing left). -/
theorem applied_is_planned (d : CDef) (ns : List (Nat × Pm × List TA))
    (hP : ∀ x ∈ ns, x.2.1.land < x.2.1.win ∧ 1 ≤ x.2.1.max) :
    let ev := recOf cz (ns.map fun x => (x.1, (trun tz x.2.1 x.2.2).row))
    (∀ x ∈ ns, (trun tz x.2.1 x.2.2).row.fin ≠ none → (trun tz x.2.1 x.2.2).eff ≠ [] → declares d x.1 = true →
      x.1 ∈ plan cz d ev) ∧
    (∀ n ∈ plan cz d ev, ∃ x ∈ ns, x.1 = n ∧ committedRow (trun tz x.2.1 x.2.2).row = true ∧
      ((trun tz x.2.1 x.2.2).row.fin ≠ none → (trun tz x.2.1 x.2.2).eff ≠ [])) := by
  intro ev
  have hplan : ∀ n, n ∈ plan cz d ev ↔ n ∈ commitsOf ev ∧ declares d n = true := by
    intro n
    have hp : plan cz d ev = ((commitsOf ev).filter (declares d)).reverse := rfl
    simp [hp, List.mem_filter]
  refine ⟨fun x hx hf he hd => ?_, fun n hn => ?_⟩
  · obtain ⟨hLW, h1⟩ := hP x hx
    have hc := ((committed_iff_effect x.2.1 hLW h1 x.2.2 hf).1).1 he
    rw [hplan, mem_commits_recOf]
    exact ⟨⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, by simp [commitR, cz, hc]⟩, hd⟩
  · obtain ⟨hc, -⟩ := (hplan n).1 hn
    rw [mem_commits_recOf] at hc
    obtain ⟨r, hr, hcr⟩ := hc
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hr
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    have hcr' : committedRow (trun tz x.2.1 x.2.2).row = true := by simpa [commitR, cz] using hcr
    obtain ⟨hLW, h1⟩ := hP x hx
    exact ⟨x, hx, rfl, hcr', fun hf => ((committed_iff_effect x.2.1 hLW h1 x.2.2 hf).1).2 hcr'⟩

/-- Rule (law 4): "the compensations commit in the reverse of the nodes' commit order". What is compensated is a
sublist of the commits reversed. -/
theorem compensate_reverse_order (d : CDef) (ev : List RE) (ok : Nat → CE → Bool) (ws : List CE) :
    List.Sublist (drive cz ok (plan cz d ev) ws).done (commitsOf ev).reverse := by
  have h1 := (drive_prefix ok (plan cz d ev) ws).1.sublist
  exact h1.trans List.filter_sublist.reverse

/-- Rule (law 5): "a failed run ends `compensated` (every compensation done) or `incident`; `incident`
exactly when some compensation could not complete (at its cap, refused definitely, or refused by `stepOK`)". Once the
world has answered every planned compensation, the run is not left running: it ends `compensated` exactly when every
compensation completed (and then all are done, nothing left), and `incident` exactly when one did not, with `rest`
the REMAINING plan (not empty; what was done followed by `rest` is the whole plan, the node that could
not complete first). In z0 a compensation completes exactly when L90's `stepOKg` allows its call to the declared
target in the state it reads AND its try machine ended done (`okJ`); its machine's end is read from its row
(`coutOf`), and a provider down past the budget ends it through the read (`provider_down_incident`), never `running`
for ever. -/
theorem failure_never_silent (d : CDef) (ev : List RE) (ok : Nat → CE → Bool) (ws : List CE)
    (hw : (plan cz d ev).length ≤ ws.length) :
    let p := plan cz d ev
    let R := drive cz ok p ws
    (R.fin = .compensated ∧ R.done = p ∧ R.rest = [] ∨ R.fin = .incident ∧ R.rest ≠ [] ∧ R.done ++ R.rest = p) ∧
    (R.fin = .compensated ↔ (p.zip ws).all (fun e => ok e.1 e.2) = true) ∧
    (R.fin = .incident ↔ (p.zip ws).all (fun e => ok e.1 e.2) = false) := by
  intro p R
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := drive_prefix ok p ws
  refine ⟨?_, by rw [h2]; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩, h3⟩
  cases hall : (p.zip ws).all (fun e => ok e.1 e.2)
  · exact Or.inr ⟨h3.2 hall, h4 (h3.2 hall)⟩
  · have hc : R.fin = .compensated := h2.2 ⟨hw, hall⟩
    exact Or.inl ⟨hc, h6 hc, h5 (by rw [hc]; decide)⟩

/-! ## Witnesses and controls of laws 3 to 6, over L90's step decision -/

/-- A shop: reserve stock (1,3), compensated by releasing it (1,4); pay (1,1), compensated by a refund (1,2); ship
(1,5), with no compensation. -/
def dShop : CDef :=
  [⟨⟨.call (.lit 1 3), [], some 1, some 1⟩, false, [.lit 1 4]⟩,
   ⟨⟨.call (.lit 1 1), [0], some 3, some 1⟩, false, [.lit 1 2]⟩,
   ⟨⟨.call (.lit 1 5), [1], some 1, some 1⟩, false, []⟩]

/-- Stock reserved and committed, payment taken and committed, shipping started and failed. -/
def evShop : List RE := [.start 0, .commit 0, .start 1, .commit 1, .start 2]
/-- The payment started and failed with NO effect applied at the vendor (its row holds no applied outcome): no payment
was taken. -/
def evNoPay : List RE := [.start 0, .commit 0, .start 1]

/-- P1's payment: `max` 1, `until` refuses every output. -/
def pFail : Pm := { P0 with max := 1, done := fun _ => false }
/-- P1: the payment is applied (output 5) and its answer stored; `until` refuses it: the node ends failed holding the
effect. -/
def payFailed : List TA := [.read 0, .send 0, .land 0 (some 5), .store 0]

/-- The shop's rows: the stock reserved (done), the payment's row as given, the shipping refused three times (failed,
nothing applied). -/
def shopRows (pay : Row) : List (Nat × Row) :=
  [(0, (trun tz P0 lostThenResend).row), (1, pay), (2, (trun tz P0 threeRefusals).row)]

/-- Witness (B1): the records of the shop are read from rows of real try machines: `evShop` (the payment done) and
`evNoPay` (the payment refused three times: nothing applied, no commit). -/
theorem records_from_rows :
    recOf cz (shopRows (trun tz P0 lostThenResend).row) = evShop ∧
    recOf cz ((shopRows (trun tz P0 threeRefusals).row).take 2) = evNoPay ∧
    (trun tz P0 threeRefusals).eff = [] := by
  decide

def sRefund : Conditions.V := .str 140
def sRelease : Conditions.V := .str 141
/-- Ana may pay, refund and release (each compensation its own action, R5). -/
def tShop : FlowAuthority.PT :=
  Cond3.perm [] [(true, FlowAuthority.eqReq 0 Tables.sPay), (true, FlowAuthority.eqReq 0 sRefund),
    (true, FlowAuthority.eqReq 0 sRelease)]
def xRef : FlowAuthority.Call := ⟨(1, 2), Sources.rqR sRefund, FlowAuthority.noRec⟩
def xRel : FlowAuthority.Call := ⟨(1, 4), Sources.rqR sRelease, FlowAuthority.noRec⟩

/-- The state after the policy is seeded and Ana publishes `defn` as the flow `fF`. -/
def wShopD (more : List FlowAuthority.FEv) : Option FlowAuthority.W :=
  FlowAuthority.wrun FlowAuthority.sz0 [] FlowAuthority.w0
    ([FlowAuthority.seed tShop, .publish FlowAuthority.anaP FlowAuthority.fF FlowAuthority.nm] ++ more)

def okShop : Nat → CE → Bool :=
  okJ [] 0 FlowAuthority.run1 [FlowAuthority.ana] dShop

/-- The world's answer to each planned compensation: the refund (node 1) under its request, ending `o1`; the release
under its own, ending `o0`. -/
def shopWs (w : FlowAuthority.W) (p : List Nat) (o1 o0 : COut) : List CE :=
  p.map fun n => if n = 1 then (w, xRef, o1) else (w, xRel, o0)

def shopRunE (g : CEng) (more : List FlowAuthority.FEv) (ev : List RE) (o1 o0 : COut) :
    Option CR :=
  (wShopD more).map fun w => drive g okShop (plan g dShop ev) (shopWs w (plan g dShop ev) o1 o0)

def shopRun (g : CEng) (more : List FlowAuthority.FEv) (o1 o0 : COut) : Option CR :=
  shopRunE g more evShop o1 o0

/-- Witnesses (laws 3, 4, 5): the definition is accepted; the failed shop run refunds, then releases the stock, each
under its own action, judged by L90 at their instants, and ends `compensated`; with the refund's try machine capped, or
the rows narrowed before the compensation (L90's `stepOK` refuses: no row admits the flow), it ends `incident` with the
remaining plan, the refund then the release; P4: the refund done, the release capped: `incident`
with the release left, the refund kept as done. -/
theorem shop_compensated :
    validC dShop = true ∧ plan cz dShop evShop = [1, 0] ∧
    shopRun cz [] .done .done = some ⟨[1, 0], .compensated, []⟩ ∧
    shopRun cz [] .capped .done = some ⟨[], .incident, [1, 0]⟩ ∧
    shopRun cz FlowAuthority.narrow .done .done = some ⟨[], .incident, [1, 0]⟩ ∧
    shopRun cz [] .done .capped = some ⟨[1], .incident, [0]⟩ := by
  decide +kernel

/-- Control `compensate_uncommitted` (law 3): "an engine that compensates every node that STARTED refunds a payment
never taken": the payment started and its row holds no applied effect (`records_from_rows`: refused three times, the
vendor applied nothing); z0 releases the stock only. -/
theorem compensate_uncommitted :
    plan { started := true } dShop evNoPay = [1, 0] ∧ plan cz dShop evNoPay = [0] := by
  decide

/-- Control (law 4): "forward order releases the stock before the refund": the forward plan is `[0, 1]`, and what it
compensates is not a sublist of the commits reversed. -/
theorem compensate_forward_order :
    plan { fwd := true } dShop evShop = [0, 1] ∧
    ¬ List.Sublist (drive { fwd := true } (fun _ _ => true) (plan { fwd := true } dShop evShop)
        [(FlowAuthority.w0, xRef, .done), (FlowAuthority.w0, xRef, .done)]).done (commitsOf evShop).reverse := by
  decide

/-- Control `skip_failed_compensation` (law 5): "an engine that skips a compensation that could not complete ends
`compensated` with a payment taken and not refunded": the refund capped, the stock released, nothing left; z0
is `incident` with the remaining plan. -/
theorem skip_failed_compensation :
    shopRun { skip := true } [] .capped .done = some ⟨[0], .compensated, []⟩ ∧
    shopRun cz [] .capped .done = some ⟨[], .incident, [1, 0]⟩ := by
  decide +kernel

/-- Control (law 5, F2): "a remaining plan naming only the failing node": the refund capped, `rest` names the refund,
and the stock still reserved (node 0, planned) is recorded nowhere: what was done and `rest` are not the plan. z0's
`rest` is `[1, 0]`. -/
theorem rest_names_only_failing :
    shopRun { one := true } [] .capped .done = some ⟨[], .incident, [1]⟩ ∧
    [] ++ [1] ≠ plan cz dShop evShop := by
  decide +kernel

/-! ## Witnesses and controls of the fix round: B1, F1, D7, R2, R3 -/

/-- Witness (B1, P1 and `applied_is_planned`): the payment applied, `until` refusing it, `max` 1: the node ends failed
holding the effect, so it COMMITS; the record read from the rows plans the refund and the release, and the run ends
`compensated` (the payment refunded). -/
theorem until_false_commits :
    (trun tz pFail payFailed).eff = [((1, 0), 5)] ∧ (trun tz pFail payFailed).row.fin = some false ∧
    committedRow (trun tz pFail payFailed).row = true ∧
    recOf cz (shopRows (trun tz pFail payFailed).row) = evShop ∧
    shopRunE cz [] (recOf cz (shopRows (trun tz pFail payFailed).row)) .done .done =
      some ⟨[1, 0], .compensated, []⟩ := by
  decide +kernel

/-- Control `plan_from_done_skips_refund` (B1, P1b): "an engine that commits only a node that ENDED DONE": the payment
taken (one effect) is not in its plan; the run ends `compensated` with the stock released, NO refund, nothing left. -/
theorem plan_from_done_skips_refund :
    (trun tz pFail payFailed).eff.length = 1 ∧
    plan { fromDone := true } dShop (recOf { fromDone := true } (shopRows (trun tz pFail payFailed).row)) = [0] ∧
    shopRunE { fromDone := true } []
      (recOf { fromDone := true } (shopRows (trun tz pFail payFailed).row)) .done .done =
      some ⟨[0], .compensated, []⟩ := by
  decide +kernel

/-- The applied effect found by the read, `until` refusing it, `max` 3: the second try's request lands too. -/
def foundTwice : List TA := [.read 0, .send 0, .land 0 (some 5), .tick, .vread 0, .reopen 0, .send 0, .land 0 (some 6)]

/-- Control `until_retry_pays_twice` (D7; the brief's literal reading, M5): "an `until` false on a found effect opens
the next try": two effects; z0 ends the node failed holding the effect (it commits): one effect. -/
theorem until_retry_pays_twice :
    (trun { untilRetry := true } { P0 with done := fun _ => false } foundTwice).eff.length = 2 ∧
    (trun tz { P0 with done := fun _ => false } foundTwice).eff.length = 1 ∧
    (trun tz { P0 with done := fun _ => false } foundTwice).row.fin = some false ∧
    committedRow (trun tz { P0 with done := fun _ => false } foundTwice).row = true := by
  decide

/-- Control `blind_read_pays_twice` (R3, M2): "a read that does not see the applied effect": it says not done, the next
try opens and is applied: two effects; z0's read finds it and ends the node done: one effect. -/
theorem blind_read_pays_twice :
    (trun { blind := true } P0 foundTwice).eff.length = 2 ∧ (trun tz P0 foundTwice).eff.length = 1 ∧
    (trun tz P0 foundTwice).row.fin = some true := by
  decide

/-- Control `send_after_store` (R2, M1, at the log): "a send allowed after the try's outcome is stored": `ok 5` is
stored (`until` refuses it, `max` 3, the node not ended), then the same delivery sends again: two sends; z0: one. -/
theorem send_after_store :
    (trun { outGuard := false } { P0 with done := fun _ => false }
      [.read 0, .send 0, .land 0 (some 5), .store 0, .send 0]).log.length = 2 ∧
    (trun tz { P0 with done := fun _ => false } [.read 0, .send 0, .land 0 (some 5), .store 0, .send 0]).log.length = 1 ∧
    (trun tz { P0 with done := fun _ => false }
      [.read 0, .send 0, .land 0 (some 5), .store 0, .send 0]).row.out = some (.ok 5) := by
  decide

/-- A budget of one send. -/
def p1 : Pm := { P0 with budget := 1 }
/-- P2: try 1 sent (lost), a read past the bound opens try 2, which the budget never lets leave. -/
def stuck : List TA := [.read 0, .send 0, .tick, .tick, .vread 0, .reopen 0, .send 0]

/-- Witness (F1, P2 and P3 turned to the safe end): stuck at try 2 with the budget spent, a read past the bound and
`giveUp` end the node failed with nothing applied, and the lost request can no longer land; with a request in flight
(P3) there is no end before such a read; the request lands, the read finds it, the node commits. -/
theorem budget_end_safe :
    (trun tz p1 stuck).row.fin = none ∧ (trun tz p1 stuck).row.k = 2 ∧
    (trun tz p1 (stuck ++ [.vread 0, .giveUp 0])).row.fin = some false ∧
    committedRow (trun tz p1 (stuck ++ [.vread 0, .giveUp 0])).row = false ∧
    (trun tz p1 (stuck ++ [.vread 0, .giveUp 0, .land 0 (some 5)])).eff = [] ∧
    (trun tz p1 [.read 0, .send 0, .giveUp 0]).row.fin = none ∧
    (trun tz p1 [.read 0, .send 0, .land 0 (some 5), .tick, .vread 0, .giveUp 0]).row.fin = some true ∧
    committedRow (trun tz p1 [.read 0, .send 0, .land 0 (some 5), .tick, .vread 0, .giveUp 0]).row = true := by
  decide

/-- A send whose budget is spent, ended at once, then its request lands. -/
def giveBlind : List TA := [.read 0, .send 0, .giveUp 0, .land 0 (some 5)]

/-- Control `give_up_without_read_loses_payment` (F1, P3: "Go fails the step" when the budget is spent): the node ends
failed with no read, the request in flight lands: an effect applied on a node that did not commit (no compensation
will be planned: `committed_iff_effect` fails); z0 does not end the node without the read. -/
theorem give_up_without_read_loses_payment :
    (trun { giveRead := false } p1 giveBlind).row.fin = some false ∧
    (trun { giveRead := false } p1 giveBlind).eff.length = 1 ∧
    committedRow (trun { giveRead := false } p1 giveBlind).row = false ∧
    (trun tz p1 giveBlind).row.fin = none := by
  decide

/-- A compensation whose provider is down: one send lost, the budget spent, a read past the bound. -/
def downActs : List TA := [.read 0, .send 0, .tick, .vread 0, .giveUp 0]

/-- Witness (law 5, F1: "a provider down past budget" for a compensation): before `giveUp` the machine has no end (the
run would be `running`); the read says not done and `giveUp` ends it failed with nothing applied; read from its row it
is `capped`, and the shop run ends `incident` with the remaining plan. -/
theorem provider_down_incident :
    coutOf (trun tz p1 downActs.dropLast).row = none ∧ (trun tz p1 downActs).eff = [] ∧
    coutOf (trun tz p1 downActs).row = some .capped ∧
    shopRun cz [] ((coutOf (trun tz p1 downActs).row).getD .done) .done =
      some ⟨[], .incident, [1, 0]⟩ := by
  decide +kernel

end Z0laws.FlowTry

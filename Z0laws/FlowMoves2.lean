import Mathlib.Tactic
import Z0laws.FlowTrigger

/-!
# FlowMoves v2: a run that waits, pauses, resumes, stops; the run's token (story L-158b phase 2, L91)

Source: `docs/flow-engine-draft.md` §5 items 9, 14 to 19 of the hub; `tools/briefs/flow2/QUESTIONS.md` L6, L7, L16, L17 and
OWNER-2 (Calvin 2026-12-06: A, keep the old end). The draft: "`pause` chuyển run sang `paused` và ghi `paused_at` ... lần chốt
`matched`/`timeout` cần run `running`, nên timer, lần đánh thức hay event gửi lại tới khi run đang dừng không đổi gì; dòng chờ
vẫn `waiting`. Dòng outbox của run tới khi run đang dừng thì kết thúc, không hẹn lại" (15); "Token của run chỉ hợp lệ khi run
`running`, nên lần gửi mà transaction của operation đọc thấy `paused` bị từ chối và không có hiệu lực; bước đó ... được gửi lại
cùng khóa sau `resume`; lời từ chối này không được lưu làm câu trả lời của khóa" (16); "`resume` chuyển run về `running`, xóa
`paused_at` và để lại một dòng outbox mới ... bước chờ chốt theo bản ghi hiện tại (`until` đúng thì `matched`, kể cả khi đã quá
hạn; chưa đúng mà quá hạn thì `timeout` rồi `incident`; còn lại thì chờ tiếp với dòng hẹn `min(hạn, bây giờ + P)`)" (17);
"`pause` không đổi hạn đã lưu" (18); "`terminate`, `compensate` từ `paused` như từ `running`: dòng chờ thành `cancelled` trong
cùng transaction. Run `paused` vẫn tính là đang sống" (19); "`terminate` và `compensate` từ một run đang chờ chuyển dòng chờ
sang `cancelled` ... Token của run chỉ hợp lệ khi run còn `running`, kiểm trong transaction của chính operation" (14).

Model. One run of a definition of `len` steps; step `n` is a wait (`wait n`) or a call. Transactions in their serial
order (SERIALIZABLE gives one); `now` is the database clock (minutes).
* `enter`: the driver, reading the run `running`, enters the current step: a call creates its step row and sends its
  request under the step's key (`fl` in flight, `log` every request sent); a wait registers its row (`regW`: deadline
  from `dk`: `dur t` is entered + `t`, `inst (some t)` the instant `t` capped at entered + `maxT`, `inst none` (NULL or
  not an instant) is `incident wait_deadline_invalid`; `until` TRUE on the record is `matched` at once, else a
  deadline already past is `timeout`, else `waiting` with the poll row at `min(deadline, now + P)`).
* `resend`: the driver, reading `running`, or `compensating` before the plan is built, resends the current call under
  the SAME key while no answer is stored.
* `land i biz`: the operation's transaction for the `i`-th forward request in flight: an answer stored under the key
  is replayed (no effect); else the run's token is checked by reading the run in this transaction (amended L7, the
  forward key, `fwdOk`): `running`, or `compensating` before the plan is built: the operation runs (`biz`: applied,
  its answer stored; else a business refusal, stored); otherwise `run_not_running`, nothing stored (`keepRef` on: the
  refusal stored as the key's answer).
* `adv`: the run `running`, the current step done (a call answered applied, a wait `matched`): the next step, `done`
  after the last. `fail`: a call answered refused: `incident`.
* `write b` (`until` on the target record becomes `b`), `tick d`, `wake` (a wake row delivered), `poll` (the run's
  outbox row delivered when due). A settle (`wake`, `poll`) re-reads the run's status (`stChk`) and the record and
  moves the current wait out of `waiting` only while `running` (FlowWait's settle: TRUE `matched`, else past the
  deadline `timeout` and `incident`, else stays; a poll that stays rewrites its row to `min(deadline, now + P)`). A poll
  row delivered while the run is not `running` ends, not rescheduled.
* `pause` (from `running`, also with a `waiting` wait): `paused`, `paused_at := now`. `resume` (from `paused`):
  `running`, `paused_at` cleared, a new outbox row due now; with `freeze` (OWNER-2 hook, OFF in Go: the owner chose A) a
  `waiting` duration wait's deadline moves by the paused time, capped (`cap`) at entered + `maxT`.
* `terminate`, and a `compensate` z0 accepts (z0 18.42: one with a target; FlowMoves v1 refuses one with nothing to
  undo, and the waits stay), from `running`, `paused`, `incident`: every `waiting` wait row is `cancelled` in the same
  transaction; `compensate` sets `compensating`. `mkplan` (`compensating`, no plan yet): only when no step is unknown
  (`settle1st`), it stores the plan and marks the run row (`planned`). `undo`: the driver sends the undo request of
  the first step of the stored plan whose undo has not taken effect, under that step's UNDO key. `uland i`: the undo
  operation's transaction: a stored answer is replayed; else its token (amended L7, the undo key) is accepted only
  while `compensating` and only for a step of the stored plan: applied, its answer stored; else refused, nothing
  stored. `fin`: the plan built and every undo in it applied: `compensated`.
* `retry` (from `incident`, not undoing, z0 18.2a): when the current wait timed out (L6), the run re-enters the wait,
  which registers a new row (new id, fresh deadline); a refused call's retry is FlowMoves v1's (not here). A `retry`
  of an undoing run is refused; `compensate` resumes an `incident` met while compensating.
The undo plan: the call steps reached whose key holds an applied answer, in reverse index order, read by `mkplan`.

Laws (z0's engine, `Sound`: `stChk`, `tok`, `split`, `settle1st`, `rsOut` on, `keepRef` off, `cap` on; `freeze`
either value).
* `paused_sends_nothing`: a transaction that starts on a `paused` run sends no request, applies and stores nothing
  under any key, creates no wait row, does not advance, sends no undo.
* `pause_vs_send` (L16, amended L7): a forward operation whose transaction reads the run neither `running` nor
  `compensating` before the plan has no effect and stores no answer (`land_not_running`); over any history every step's effect happens at most once, a key's applied answer is stored
  exactly when the effect happened, and every call step the run has passed had its effect exactly once. Witness
  `pause_send_resume_once` (sent, paused, refused, resumed, resent with the same key: applied once, the run goes on).
* `pause_vs_settle`: while `paused`, every transaction but `resume`, `terminate`, `compensate` leaves every wait row
  and the run's status unchanged (timers, wakes, redeliveries settle nothing); `settled_stands`: a `matched` or
  `cancelled` row never changes again (a settle before the pause stands; the next step waits for `resume`:
  `paused_sends_nothing`).
* `resume_settles_current` (freeze off): after `resume`, the delivered outbox row settles on the record read then:
  `matched` if `until` is TRUE even past the deadline, `timeout` and `incident` only if past it and not TRUE, else
  waiting with the poll row at `min(deadline, now + P)`.
* `pause_keeps_deadline`: no transaction changes a wait row's deadline, except, with `freeze` on, the `resume` of a
  `waiting` duration wait, to `min(old + paused time, entered + maxT)`; an instant deadline never moves; every
  deadline stays ≤ entered + `maxT` (≤ 90 days) under both values of `freeze` (`deadline_bounded2`).
* `terminate_from_paused`: from `paused`, `terminate` cancels the waiting rows; afterwards no transaction changes the
  status, a wait row, an effect, a stored answer or the requests sent (`terminated_absorbs`).
* `terminate_then_send_refused` (L7): a request in flight when `terminate` commits lands with no effect.
* `wait_sends_nothing`: no request is ever sent for a wait step, and the undo plan holds no wait step.
* `stop_cancels_wait`: `terminate` and a `compensate` z0 accepts (18.42: with a target) from `running`, `paused` or
  `incident` cancel every waiting row in their own transaction.
* `compensate_only_resolves_unknown`: once `compensate` has committed, the run never advances and an answered step
  keeps its answer and effect: only the step unknown at `compensate` can still take effect, under its own key.
  `plan_after_settled`: when the plan is built, no call step sent is unknown (no blind undo). `plan_freezes_effects`:
  once the plan is built, no effect, stored answer or the plan changes, and the plan stays the applied call steps.
  `uland_refused`: an undo whose transaction reads the run not `compensating`, or names a step outside the plan, has
  no effect and stores nothing. `undo_in_reverse`: the undos applied are a prefix of the plan, each at most once,
  exactly when its undo key holds an answer; `compensated_undoes_effects`: at `compensated` they are exactly the call
  steps whose effect happened, in reverse order, each once, none a wait.
* `undoing_quiet`: while undoing, no wait row is `waiting` and no poll is pending (true of z0: `compensate` cancels
  them, and an undoing run never runs again; it held before 18.2a too). Its third part, not `incident`, is a limit of
  this model, not a law of z0 (see "What it does NOT say"). z0 18.2a: `retry_refused_while_undoing`;
  `compensate_resumes_an_undoing_incident`: on an `incident`, undoing, quiet run (v1 reaches it by a refused undo),
  `compensate` gives exactly the former `retry`'s state, `compensating`, nothing else changed.
* `paused_is_live`: `paused` is live; from `paused` only `terminate` frees the (flow, record) slot of FlowTrigger's
  `one_live_run_per_record`.
Witnesses: `pause_send_resume_once`, `instant_deadline_rules` (L17), `resume_matches_past_deadline`, `resume_times_out`, `resume_keeps_waiting`,
`freeze_moves_duration_only`, `compensate_while_waiting`, `compensate_quiets_a_live_wait`, `compensate_resends_unknown`.
Controls (each turns one switch, except where said, and fails one law): `stored_refusal_loses_step` (`keepRef`: the first part of
`pause_vs_send`, nothing stored), `settle_no_status_settles_paused`
(`stChk`: a wake while paused writes `matched`, a due poll writes `timeout` and turns `paused` into `incident`),
`no_token_pays_after_terminate` (`tok`), `freeze_no_cap_passes_bound` (`cap`), `blind_plan_leaves_unknown`
(`settle1st`: the plan built while a step is unknown; `plan_after_settled` fails), `one_token_rule_pays_after_plan`
(`split` and `settle1st` off: a forward request applies after the plan and is never undone; the two are redundant
defences, so this control turns both, and shows each alone holds), `resume_without_outbox_never_settles` (`rsOut`: a
wait past its deadline never settles after `resume`).

What it does NOT say. A step is one key and one answer here: FlowTry's machine (a lost answer, a vendor's read, a new
try on `retry`) and FlowMoves v1's resolution of unknown steps stay as proved there; an undo's own
machine is v1's: an undo here is one key with one applied answer; a refused or failed undo, `incident` and its
`retry` are not modeled). So nothing here moves a `compensating` run to `incident` (`fail`, the settle, `enter` and
`adv` all need `running`): `undoing_incident_unreachable` and `Quiet`'s third part are true of this model only. Go makes
a compensating run `incident` (a refused undo, a plan step with no undo, a driver fault while compensating, an empty
plan); FlowMoves v1 covers a refused undo and, with z0 18.42, the empty plan and the refusal of a `compensate` with
nothing to undo, which this model (no `dc`; its `compensate` is never refused) does not have: its `fin` ends
`compensated` on an empty plan, so rule 3 of 18.42 ("never `compensated` with nothing undone") is proved in FlowMoves
v1 only, for runs without waits. FlowMoves v1's `mayUndo` counts a step sent with no stored outcome and not ended; the
Go counts the rows `active` and `failed` with `outcome_unknown`. Two Go tests pin the mapping: an `active` row exists
only once the request is recorded sent; a row the resolution ended with no outcome (v1 `giveUp`: `fin = some false`,
`out = none`, nothing applied) is not a target, or, if the Go counts it, the Go is laxer than the model (the
`compensate` is accepted, then refused by the plan's own `outcome_unknown` or ended by the late empty plan). A wait
whose `expect` lists `wait_timeout` (FlowSteps, 18.55): its timeout completes the step, so it is never an incident,
so never `retry`; this model's timed-out wait (`timeout` and `incident`, `retry`) is a wait with no `expect`. One wait
row per step, one target record whose `until` is TRUE or not (FlowWait has the three-valued judge, the wake rows,
`gone`). `delay` steps. The save-time refusal of a deadline literal in the past
(L17) is not modeled; a past instant at registration is (it times out unless TRUE).

The world the Go must make true (each a test of S13, S18, S19): see the handoffs of L-158b phase 2 and its fix round
(F2-L03). The serial order here is one the database must give: every forward or undo operation reads its run row
`FOR SHARE` in its own SERIALIZABLE transaction (so `compensate`, `mkplan` and `fin`, which update that row, cannot
commit between the token check and the effect), the plan is read in the transaction that marks the row, an effect
and its answer commit in the transaction that checked the token, and a token whose run row is missing is refused.
-/

namespace Z0laws.FlowMoves2

open Z0laws.FlowWait (put put_self put_ne)

inductive St | running | paused | incident | compensating | done | compensated | terminated
  deriving DecidableEq

inductive WSt | waiting | matched | timeout | cancelled
  deriving DecidableEq

/-- A wait's deadline: `dur t` (a `timeout`, a duration from entering), `inst t` (a `deadline`, an instant resolved at
registration; `none`: NULL or not an instant). -/
inductive DK
  | dur (t : ℕ)
  | inst (t : Option ℕ)
  deriving DecidableEq

def DK.isDur : DK → Bool
  | .dur _ => true
  | .inst _ => false

structure Ctx where
  len : ℕ
  wait : ℕ → Bool
  dk : ℕ → DK
  P : ℕ
  maxT : ℕ

/-- A `timeout` above `maxT` is refused at save; `maxT` is at most 90 days (minutes). -/
structure Ok (X : Ctx) : Prop where
  dur : ∀ n t, X.dk n = .dur t → t ≤ X.maxT
  bound : X.maxT ≤ 129600

/-- The engine's switches. z0: the defaults (`freeze` is the OWNER-2 hook, off in Go). -/
structure Eng where
  stChk : Bool := true
  tok : Bool := true
  keepRef : Bool := false
  freeze : Bool := false
  cap : Bool := true
  split : Bool := true
  settle1st : Bool := true
  rsOut : Bool := true

def z0 : Eng := {}

structure Sound (g : Eng) : Prop where
  stChk : g.stChk = true
  tok : g.tok = true
  keepRef : g.keepRef = false
  cap : g.cap = true
  split : g.split = true
  settle1st : g.settle1st = true
  rsOut : g.rsOut = true

theorem sound_z0 : Sound z0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sound_freeze : Sound { freeze := true } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `flow_waits` row: id, entered, deadline, `deadline_kind = duration`, status. -/
structure W where
  id : ℕ
  t0 : ℕ
  dl : ℕ
  dur : Bool
  st : WSt
  deriving DecidableEq

structure RS where
  st : St
  node : ℕ
  ent : Bool
  undoing : Bool
  now : ℕ
  pa : Option ℕ
  tru : Bool
  waits : ℕ → Option W
  nid : ℕ
  poll : Option ℕ
  fl : List ℕ
  log : List ℕ
  ans : ℕ → Option Bool
  eff : ℕ → ℕ
  /-- The undo plan is built (written on the run row). -/
  planned : Bool
  /-- The stored undo plan. -/
  pl : List ℕ
  /-- Undo requests in flight (an undo key names its step). -/
  ufl : List ℕ
  /-- An applied answer stored under the step's undo key. -/
  uans : ℕ → Bool
  /-- How many times the step's undo took effect. -/
  ueff : ℕ → ℕ
  /-- The undos applied, in order. -/
  ulog : List ℕ

def s0 : RS :=
  ⟨.running, 0, false, false, 0, none, false, fun _ => none, 0, none, [], [], fun _ => none, fun _ => 0,
   false, [], [], fun _ => false, fun _ => 0, []⟩

def dlOf (X : Ctx) (now : ℕ) : DK → ℕ
  | .dur t => now + t
  | .inst (some t) => min t (now + X.maxT)
  | .inst none => now

def regSt (s : RS) (dl : ℕ) : WSt := if s.tru then .matched else if dl ≤ s.now then .timeout else .waiting

/-- The registration: the row and the judgement of the record in one transaction (FlowWait). -/
def regW (X : Ctx) (s : RS) : RS :=
  if X.dk s.node = .inst none then { s with ent := true, st := .incident }
  else
    { s with ent := true, nid := s.nid + 1,
             waits := put s.waits s.node
               (some ⟨s.nid, s.now, dlOf X s.now (X.dk s.node), (X.dk s.node).isDur, regSt s (dlOf X s.now (X.dk s.node))⟩),
             poll := if regSt s (dlOf X s.now (X.dk s.node)) = .waiting
               then some (min (dlOf X s.now (X.dk s.node)) (s.now + X.P)) else s.poll,
             st := if regSt s (dlOf X s.now (X.dk s.node)) = .timeout then .incident else s.st }

/-- The settle: re-reads the run's status (`stChk`), the record and the clock; one conditional update out of
`waiting`. -/
def settle (g : Eng) (X : Ctx) (s : RS) (rp : Bool) : RS :=
  match s.waits s.node with
  | some w =>
    if w.st = .waiting ∧ (s.st = .running ∨ g.stChk = false) then
      { s with waits := put s.waits s.node (some { w with st := regSt s w.dl }),
               poll := if regSt s w.dl = .waiting then (if rp then some (min w.dl (s.now + X.P)) else s.poll) else none,
               st := if regSt s w.dl = .timeout then .incident else s.st }
    else s
  | none => s

/-- The token rule for a FORWARD key (amended L7): accepted while `running`, and while `compensating` until the plan
is built (the resend of a step left unknown). `split` off: one rule for both key kinds, `running` or `compensating`.
`tok` off: no token. -/
def fwdOk (g : Eng) (s : RS) : Bool :=
  !g.tok || s.st == .running || (s.st == .compensating && (!s.planned || !g.split))

/-- The operation's transaction for the `i`-th forward request in flight. -/
def land (g : Eng) (s : RS) (i : ℕ) (biz : Bool) : RS :=
  match s.fl[i]? with
  | none => s
  | some k =>
    if (s.ans k).isSome then { s with fl := s.fl.eraseIdx i }
    else if fwdOk g s = true then
      (if biz then { s with fl := s.fl.eraseIdx i, ans := put s.ans k (some true), eff := put s.eff k (s.eff k + 1) }
       else { s with fl := s.fl.eraseIdx i, ans := put s.ans k (some false) })
    else if g.keepRef then { s with fl := s.fl.eraseIdx i, ans := put s.ans k (some false) }
    else { s with fl := s.fl.eraseIdx i }

def frz (g : Eng) (X : Ctx) (s : RS) (w : W) : W :=
  if w.st = .waiting ∧ w.dur = true then
    { w with dl := if g.cap then min (w.dl + (s.now - s.pa.getD s.now)) (w.t0 + X.maxT)
                   else w.dl + (s.now - s.pa.getD s.now) }
  else w

def cancelW (w : W) : W := if w.st = .waiting then { w with st := .cancelled } else w

def stoppable (x : St) : Bool := x == .running || x == .paused || x == .incident

def curDone (X : Ctx) (s : RS) : Bool :=
  if X.wait s.node then (s.waits s.node).any (·.st == .matched) else s.ans s.node == some true

def curTimeout (s : RS) : Bool := (s.waits s.node).any (·.st == .timeout)

/-- The undo plan: the call steps reached whose key holds an applied answer, in reverse index order. -/
def plan (X : Ctx) (s : RS) : List ℕ :=
  ((List.range (s.node + 1)).filter fun n => !X.wait n && s.ans n == some true).reverse

/-- The first step of the stored plan whose undo has not taken effect. -/
def target (s : RS) : Option ℕ := s.pl.find? fun n => decide (n ∉ s.ulog)

/-- The current step is unknown: a call sent with no answer stored under its key. -/
def unk (X : Ctx) (s : RS) : Bool := s.ent && !X.wait s.node && s.ans s.node == none

/-- The undo operation's transaction for the `i`-th undo request in flight. The token rule for an UNDO key (amended
L7): accepted only while `compensating`, and only for a step of the stored plan; a stored answer is replayed first;
a refusal is not stored. -/
def uland (s : RS) (i : ℕ) : RS :=
  match s.ufl[i]? with
  | none => s
  | some k =>
    if s.uans k = true then { s with ufl := s.ufl.eraseIdx i }
    else if s.st = .compensating ∧ k ∈ s.pl then
      { s with ufl := s.ufl.eraseIdx i, uans := put s.uans k true, ueff := put s.ueff k (s.ueff k + 1),
               ulog := s.ulog ++ [k] }
    else { s with ufl := s.ufl.eraseIdx i }

inductive Ev
  | enter
  | resend
  | land (i : ℕ) (biz : Bool)
  | adv
  | fail
  | write (b : Bool)
  | tick (d : ℕ)
  | wake
  | poll
  | pause
  | resume
  | terminate
  | compensate
  | mkplan
  | undo
  | uland (i : ℕ)
  | fin
  | retry

def step (g : Eng) (X : Ctx) (s : RS) : Ev → RS
  | .enter =>
    if s.st = .running ∧ s.ent = false ∧ s.node < X.len then
      (if X.wait s.node then regW X s else { s with ent := true, fl := s.fl ++ [s.node], log := s.log ++ [s.node] })
    else s
  | .resend =>
    if (s.st = .running ∨ (s.st = .compensating ∧ s.planned = false)) ∧ s.ent = true ∧ X.wait s.node = false ∧
        s.ans s.node = none then
      { s with fl := s.fl ++ [s.node], log := s.log ++ [s.node] } else s
  | .land i biz => land g s i biz
  | .adv =>
    if s.st = .running ∧ s.ent = true ∧ curDone X s = true then
      { s with node := s.node + 1, ent := false, st := if s.node + 1 < X.len then .running else .done } else s
  | .fail =>
    if s.st = .running ∧ s.ent = true ∧ X.wait s.node = false ∧ s.ans s.node = some false then
      { s with st := .incident } else s
  | .write b => { s with tru := b }
  | .tick d => { s with now := s.now + d }
  | .wake => settle g X s false
  | .poll =>
    match s.poll with
    | some d =>
      if d ≤ s.now then (if s.st = .running ∨ g.stChk = false then settle g X s true else { s with poll := none })
      else s
    | none => s
  | .pause => if s.st = .running then { s with st := .paused, pa := some s.now } else s
  | .resume =>
    if s.st = .paused then
      { s with st := .running, pa := none, poll := if g.rsOut then some s.now else s.poll,
               waits := if g.freeze then fun n => (s.waits n).map (frz g X s) else s.waits } else s
  | .terminate =>
    if stoppable s.st then { s with st := .terminated, waits := fun n => (s.waits n).map cancelW, poll := none }
    else s
  | .compensate =>
    if stoppable s.st then
      { s with st := .compensating, undoing := true, waits := fun n => (s.waits n).map cancelW, poll := none }
    else s
  | .mkplan =>
    if s.st = .compensating ∧ s.planned = false ∧ (unk X s = false ∨ g.settle1st = false) then
      { s with planned := true, pl := plan X s } else s
  | .undo =>
    if s.st = .compensating then
      (match target s with
       | some n => { s with ufl := s.ufl ++ [n] }
       | none => s)
    else s
  | .uland i => uland s i
  | .fin => if s.st = .compensating ∧ s.planned = true ∧ target s = none then { s with st := .compensated } else s
  | .retry =>
    if s.st = .incident ∧ s.undoing = false ∧ curTimeout s then { s with st := .running, ent := false } else s

def run (g : Eng) (X : Ctx) (s : RS) (h : List Ev) : RS := h.foldl (step g X) s
def exec (g : Eng) (X : Ctx) (h : List Ev) : RS := run g X s0 h

theorem run_append (g : Eng) (X : Ctx) (s : RS) (h₁ h₂ : List Ev) :
    run g X s (h₁ ++ h₂) = run g X (run g X s h₁) h₂ := by
  simp [run, List.foldl_append]

theorem run_inv (g : Eng) (X : Ctx) (P : RS → Prop) (hs : ∀ s e, P s → P (step g X s e)) :
    ∀ (h : List Ev) (s : RS), P s → P (run g X s h)
  | [], _, h0 => h0
  | e :: h, s, h0 => run_inv g X P hs h (step g X s e) (hs s e h0)

/-! ## Shapes of the transactions -/

theorem settle_form (g : Eng) (X : Ctx) (s : RS) (rp : Bool) :
    ∃ wa po st, settle g X s rp = { s with waits := wa, poll := po, st := st } := by
  unfold settle
  split
  · split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨s.waits, s.poll, s.st, rfl⟩
  · exact ⟨s.waits, s.poll, s.st, rfl⟩

theorem land_form (g : Eng) (s : RS) (i : ℕ) (biz : Bool) :
    ∃ fl an ef, land g s i biz = { s with fl := fl, ans := an, eff := ef } := by
  unfold land
  split
  · exact ⟨s.fl, s.ans, s.eff, rfl⟩
  · split_ifs <;> exact ⟨_, _, _, rfl⟩

theorem uland_form (s : RS) (i : ℕ) :
    ∃ a b c d, uland s i = { s with ufl := a, uans := b, ueff := c, ulog := d } := by
  unfold uland
  split
  · exact ⟨s.ufl, s.uans, s.ueff, s.ulog, rfl⟩
  · split_ifs <;> exact ⟨_, _, _, _, rfl⟩

theorem regW_form (X : Ctx) (s : RS) :
    ∃ en ni wa po st, regW X s = { s with ent := en, nid := ni, waits := wa, poll := po, st := st } := by
  unfold regW
  split
  · exact ⟨_, s.nid, s.waits, s.poll, _, rfl⟩
  · exact ⟨_, _, _, _, _, rfl⟩

/-- An operation whose transaction reads the run not `running` has no effect and stores no answer (z0). -/
theorem land_not_running (g : Eng) (hg : Sound g) (s : RS) (i : ℕ) (biz : Bool) (h : s.st ≠ .running)
    (h2 : s.st ≠ .compensating ∨ s.planned = true) :
    (land g s i biz).eff = s.eff ∧ (land g s i biz).ans = s.ans := by
  have hf : fwdOk g s = false := by
    rcases h2 with h2 | h2 <;> simp [fwdOk, hg.tok, hg.split, h, h2]
  unfold land
  split
  · exact ⟨rfl, rfl⟩
  · simp [hf, hg.keepRef]

/-- The settle moves the current row only while the run is `running` (z0). -/
theorem settle_not_running (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (rp : Bool) (h : s.st ≠ .running) :
    settle g X s rp = s := by
  unfold settle
  split
  · simp [h, hg.stChk]
  · rfl

/-! ## The effects invariant -/

structure InvE (X : Ctx) (s : RS) : Prop where
  e1 : ∀ n, s.eff n ≤ 1
  e2 : ∀ n, s.eff n = 1 ↔ s.ans n = some true
  fl : ∀ k ∈ s.fl, X.wait k = false
  log : ∀ k ∈ s.log, X.wait k = false
  past : ∀ n < s.node, X.wait n = false → s.ans n = some true

theorem invE0 (X : Ctx) : InvE X s0 :=
  ⟨fun _ => by simp [s0], fun _ => by simp [s0], by simp [s0], by simp [s0], by simp [s0]⟩

theorem invE_of (X : Ctx) (s t : RS) (hi : InvE X s) (h1 : t.eff = s.eff) (h2 : t.ans = s.ans) (h3 : t.fl = s.fl)
    (h4 : t.log = s.log) (h5 : t.node = s.node) : InvE X t :=
  ⟨by rw [h1]; exact hi.e1, by rw [h1, h2]; exact hi.e2, by rw [h3]; exact hi.fl, by rw [h4]; exact hi.log,
   by rw [h5, h2]; exact hi.past⟩

theorem mem_snoc_call (X : Ctx) (l : List ℕ) (x : ℕ) (hl : ∀ k ∈ l, X.wait k = false) (hx : X.wait x = false) :
    ∀ k ∈ l ++ [x], X.wait k = false := by
  intro k hk
  rcases List.mem_append.1 hk with h | h
  · exact hl k h
  · simp at h; subst h; exact hx

theorem invE_ref (X : Ctx) (s : RS) (hi : InvE X s) (k : ℕ) (hn : s.ans k = none) (fl : List ℕ)
    (hf : ∀ x ∈ fl, X.wait x = false) : InvE X { s with fl := fl, ans := put s.ans k (some false) } := by
  have h0 : s.eff k ≠ 1 := fun h => by simp [(hi.e2 k).1 h] at hn
  refine ⟨hi.e1, fun n => ?_, hf, hi.log, fun n hn' hw => ?_⟩
  · by_cases h : n = k
    · subst h; simp [h0]
    · simp [h, hi.e2 n]
  · have hp := hi.past n hn' hw
    have : n ≠ k := by rintro rfl; simp [hn] at hp
    simp [this, hp]

theorem invE_land (g : Eng) (X : Ctx) (s : RS) (hi : InvE X s) (i : ℕ) (biz : Bool) : InvE X (land g s i biz) := by
  unfold land
  split
  · exact hi
  · rename_i k hk
    have hsub : ∀ x ∈ s.fl.eraseIdx i, X.wait x = false :=
      fun x hx => hi.fl x ((List.eraseIdx_sublist _ _).subset hx)
    split_ifs with ha hr hb hkr
    · exact ⟨hi.e1, hi.e2, hsub, hi.log, hi.past⟩
    · have hn : s.ans k = none := by simpa using ha
      have h0 : s.eff k = 0 := by
        have h1 := hi.e1 k
        have h2 : s.eff k ≠ 1 := fun h => by simp [(hi.e2 k).1 h] at hn
        omega
      refine ⟨fun n => ?_, fun n => ?_, hsub, hi.log, fun n hn' hw => ?_⟩
      · by_cases h : n = k
        · subst h; simp [h0]
        · simp [h, hi.e1 n]
      · by_cases h : n = k
        · subst h; simp [h0]
        · simp [h, hi.e2 n]
      · have hp := hi.past n hn' hw
        have : n ≠ k := by rintro rfl; simp [hn] at hp
        simp [this, hp]
    · exact invE_ref X s hi k (by simpa using ha) _ hsub
    · exact invE_ref X s hi k (by simpa using ha) _ hsub
    · exact ⟨hi.e1, hi.e2, hsub, hi.log, hi.past⟩

theorem invE_settle (g : Eng) (X : Ctx) (s : RS) (hi : InvE X s) (rp : Bool) : InvE X (settle g X s rp) := by
  obtain ⟨a, b, c, h⟩ := settle_form g X s rp
  rw [h]; exact invE_of X s _ hi rfl rfl rfl rfl rfl

theorem invE_step (g : Eng) (X : Ctx) (s : RS) (hi : InvE X s) (e : Ev) : InvE X (step g X s e) := by
  cases e with
  | enter =>
    simp only [step]
    split_ifs with h1 h2
    · obtain ⟨en, ni, wa, po, st, hr⟩ := regW_form X s
      rw [hr]; exact invE_of X s _ hi rfl rfl rfl rfl rfl
    · have hw : X.wait s.node = false := by simpa using h2
      exact ⟨hi.e1, hi.e2, mem_snoc_call X _ _ hi.fl hw, mem_snoc_call X _ _ hi.log hw, hi.past⟩
    · exact hi
  | resend =>
    simp only [step]
    split_ifs with h1
    · exact ⟨hi.e1, hi.e2, mem_snoc_call X _ _ hi.fl h1.2.2.1, mem_snoc_call X _ _ hi.log h1.2.2.1, hi.past⟩
    · exact hi
  | land i biz => exact invE_land g X s hi i biz
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact invE_of X s _ hi rfl rfl rfl rfl rfl
  | adv =>
    simp only [step]
    split_ifs with h1
    · refine ⟨hi.e1, hi.e2, hi.fl, hi.log, fun n hn hw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact hi.past n hn hw
      · have := h1.2.2; simp [curDone, hw] at this; exact this
    · refine ⟨hi.e1, hi.e2, hi.fl, hi.log, fun n hn hw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact hi.past n hn hw
      · have := h1.2.2; simp [curDone, hw] at this; exact this
    · exact hi
  | wake => exact invE_settle g X s hi false
  | poll =>
    simp only [step]
    split
    · split_ifs
      · exact invE_settle g X s hi true
      · exact invE_of X s _ hi rfl rfl rfl rfl rfl
      · exact hi
    · exact hi
  | undo =>
    simp only [step]
    split_ifs
    · split
      · exact invE_of X s _ hi rfl rfl rfl rfl rfl
      · exact hi
    · exact hi
  | _ => simp only [step]; (try split_ifs) <;> first | exact hi | exact invE_of X s _ hi rfl rfl rfl rfl rfl

/-! ## The undo invariant -/

theorem find_next (l p : List ℕ) (hn : l.Nodup) (hp : p <+: l) (x : ℕ)
    (hx : l.find? (fun y => decide (y ∉ p)) = some x) : p ++ [x] <+: l := by
  obtain ⟨t, rfl⟩ := hp
  have hpn : p.find? (fun y => decide (y ∉ p)) = none := by
    rw [List.find?_eq_none]; intro y hy; simpa using hy
  rw [List.find?_append, hpn, Option.none_or] at hx
  cases t with
  | nil => simp at hx
  | cons a t =>
    have ha : a ∉ p := fun hm => (List.disjoint_of_nodup_append hn) hm (List.mem_cons_self ..)
    simp [List.find?_cons, ha] at hx
    subst hx
    exact ⟨t, by simp⟩

theorem prefix_full (l p : List ℕ) (hn : l.Nodup) (hp : p <+: l)
    (h : l.find? (fun y => decide (y ∉ p)) = none) : p = l := by
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => simp
  | cons a t =>
    exfalso
    have ha : a ∉ p := fun hm => (List.disjoint_of_nodup_append hn) hm (List.mem_cons_self ..)
    rw [List.find?_eq_none] at h
    exact (h a (by simp)) (by simpa using ha)

theorem plan_nodup (X : Ctx) (s : RS) : (plan X s).Nodup :=
  List.nodup_reverse.2 (List.Nodup.filter _ List.nodup_range)

theorem pl_of_np (s : RS) (h : s.pl = []) : target s = none := by simp [target, h]

structure InvU (X : Ctx) (s : RS) : Prop where
  und : s.undoing = true → s.st ≠ .running ∧ s.st ≠ .paused
  cu : s.st = .compensating ∨ s.st = .compensated → s.undoing = true
  np : s.planned = false → s.pl = [] ∧ s.ulog = [] ∧ s.ufl = [] ∧ (∀ n, s.ueff n = 0) ∧ (∀ n, s.uans n = false) ∧
    s.st ≠ .compensated
  pst : s.planned = true → s.st = .compensating ∨ s.st = .compensated
  ppl : s.planned = true → s.pl = plan X s
  sf : s.planned = true → unk X s = false
  pre : s.ulog <+: s.pl
  ue : ∀ n, (s.uans n = true ↔ n ∈ s.ulog) ∧ s.ueff n = if n ∈ s.ulog then 1 else 0
  ufl : ∀ k ∈ s.ufl, k ∈ s.ulog ∨ target s = some k
  cmp : s.st = .compensated → target s = none

/-- A state whose plan is not built. -/
theorem invU_np (X : Ctx) (t : RS) (hp : t.planned = false)
    (hund : t.undoing = true → t.st ≠ .running ∧ t.st ≠ .paused)
    (hcu : t.st = .compensating ∨ t.st = .compensated → t.undoing = true)
    (h1 : t.pl = []) (h2 : t.ulog = []) (h3 : t.ufl = []) (h4 : ∀ n, t.ueff n = 0) (h5 : ∀ n, t.uans n = false)
    (h6 : t.st ≠ .compensated) : InvU X t :=
  ⟨hund, hcu, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩, fun h => by simp [hp] at h, fun h => by simp [hp] at h,
   fun h => by simp [hp] at h, by rw [h1, h2], fun n => by simp [h2, h4, h5], by simp [h3],
   fun h => absurd h h6⟩

theorem invU0 (X : Ctx) : InvU X s0 :=
  invU_np X s0 rfl (by simp [s0]) (by simp [s0]) rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (by simp [s0])

theorem invU_of (X : Ctx) (s t : RS) (hi : InvU X s) (h1 : t.undoing = s.undoing) (h2 : t.st = s.st)
    (h3 : t.planned = s.planned) (h4 : t.pl = s.pl) (h5 : t.ulog = s.ulog) (h6 : t.ufl = s.ufl)
    (h7 : t.uans = s.uans) (h8 : t.ueff = s.ueff) (h9 : t.node = s.node) (h10 : t.ans = s.ans)
    (h11 : t.ent = s.ent) : InvU X t := by
  have hp : plan X t = plan X s := by simp [plan, h9, h10]
  have hu : unk X t = unk X s := by simp [unk, h9, h10, h11]
  have ht : target t = target s := by simp [target, h4, h5]
  exact ⟨by rw [h1, h2]; exact hi.und, by rw [h1, h2]; exact hi.cu,
    by rw [h3, h4, h5, h6, h7, h8, h2]; exact hi.np, by rw [h3, h2]; exact hi.pst, by rw [h3, h4, hp]; exact hi.ppl,
    by rw [h3, hu]; exact hi.sf, by rw [h4, h5]; exact hi.pre, by rw [h5, h7, h8]; exact hi.ue,
    by rw [h6, ht, h5]; exact hi.ufl, by rw [h2, ht]; exact hi.cmp⟩

theorem not_undoing (X : Ctx) (s : RS) (hi : InvU X s) (h : s.st = .running ∨ s.st = .paused) : s.undoing = false := by
  cases hu : s.undoing
  · rfl
  · have := hi.und hu; rcases h with h | h <;> simp_all

theorem np_of (X : Ctx) (s : RS) (hi : InvU X s) (h : s.st ≠ .compensating ∧ s.st ≠ .compensated) :
    s.planned = false := by
  cases hp : s.planned
  · rfl
  · rcases hi.pst hp with h' | h'
    · exact absurd h' h.1
    · exact absurd h' h.2

theorem pl_nodup (X : Ctx) (s : RS) (hi : InvU X s) : s.pl.Nodup := by
  cases hp : s.planned
  · rw [(hi.np hp).1]; exact List.nodup_nil
  · rw [hi.ppl hp]; exact plan_nodup X s

theorem regW_u (X : Ctx) (s : RS) : (regW X s).undoing = s.undoing ∧ (regW X s).ulog = s.ulog ∧
    (regW X s).node = s.node ∧ (regW X s).ans = s.ans ∧ ((regW X s).st = s.st ∨ (regW X s).st = .incident) := by
  unfold regW
  split
  · simp
  · by_cases h : regSt s (dlOf X s.now (X.dk s.node)) = .timeout <;> simp [h]

theorem settle_st (g : Eng) (X : Ctx) (s : RS) (rp : Bool) :
    (settle g X s rp).st = s.st ∨ (settle g X s rp).st = .incident := by
  unfold settle
  split
  · next w _ =>
    split
    · by_cases h : regSt s w.dl = .timeout <;> simp [h]
    · simp
  · simp

theorem settle_waits (g : Eng) (X : Ctx) (s : RS) (rp : Bool) :
    (settle g X s rp).waits = s.waits ∨ ∃ w, s.waits s.node = some w ∧ w.st = .waiting ∧
      (settle g X s rp).waits = put s.waits s.node (some { w with st := regSt s w.dl }) := by
  unfold settle
  split
  · next w hw =>
    split
    · next h => exact Or.inr ⟨w, hw, h.1, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem invU_live (X : Ctx) (s t : RS) (hi : InvU X s) (hs : s.st = .running ∨ s.st = .paused)
    (h1 : t.undoing = s.undoing) (h3 : t.planned = s.planned) (h4 : t.pl = s.pl) (h5 : t.ulog = s.ulog)
    (h6 : t.ufl = s.ufl) (h7 : t.uans = s.uans) (h8 : t.ueff = s.ueff)
    (hc : t.st ≠ .compensating ∧ t.st ≠ .compensated) : InvU X t := by
  have hu := not_undoing X s hi hs
  have hp : s.planned = false := np_of X s hi (by rcases hs with h | h <;> simp [h])
  obtain ⟨a, b, c, d, e, _⟩ := hi.np hp
  exact invU_np X t (h3.trans hp) (fun h => by rw [h1, hu] at h; cases h)
    (fun h => by rcases h with h | h; exact absurd h hc.1; exact absurd h hc.2)
    (h4.trans a) (h5.trans b) (h6.trans c) (fun n => by rw [h8]; exact d n) (fun n => by rw [h7]; exact e n) hc.2

/-- An undo request whose transaction reads the run not `compensating`, or that names a step outside the stored
plan, has no effect and stores no answer (amended L7, the undo key). -/
theorem uland_refused (s : RS) (i : ℕ) (h : s.st ≠ .compensating ∨ ∀ k, s.ufl[i]? = some k → k ∉ s.pl) :
    (uland s i).ueff = s.ueff ∧ (uland s i).uans = s.uans ∧ (uland s i).ulog = s.ulog := by
  unfold uland
  split
  · exact ⟨rfl, rfl, rfl⟩
  · next k hk =>
    split_ifs with h1 h2
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso
      rcases h with h | h
      · exact h h2.1
      · exact h k hk h2.2
    · exact ⟨rfl, rfl, rfl⟩

theorem invU_uland (X : Ctx) (s : RS) (hi : InvU X s) (i : ℕ) : InvU X (uland s i) := by
  have hsub : ∀ x ∈ s.ufl.eraseIdx i, x ∈ s.ufl := fun x hx => (List.eraseIdx_sublist _ _).subset hx
  have hdrop : ∀ t : RS, t.ufl = s.ufl.eraseIdx i → t.undoing = s.undoing → t.st = s.st → t.planned = s.planned →
      t.pl = s.pl → t.ulog = s.ulog → t.uans = s.uans → t.ueff = s.ueff → t.node = s.node → t.ans = s.ans →
      t.ent = s.ent → InvU X t := by
    intro t h6 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
    have hp : plan X t = plan X s := by simp [plan, h9, h10]
    have hu : unk X t = unk X s := by simp [unk, h9, h10, h11]
    have ht : target t = target s := by simp [target, h4, h5]
    refine ⟨by rw [h1, h2]; exact hi.und, by rw [h1, h2]; exact hi.cu, fun hq => ?_, by rw [h3, h2]; exact hi.pst,
      by rw [h3, h4, hp]; exact hi.ppl, by rw [h3, hu]; exact hi.sf, by rw [h4, h5]; exact hi.pre,
      by rw [h5, h7, h8]; exact hi.ue, fun k hk => ?_, by rw [h2, ht]; exact hi.cmp⟩
    · rw [h3] at hq
      obtain ⟨a, b, c, d, e, f⟩ := hi.np hq
      exact ⟨h4.trans a, h5.trans b, by rw [h6, c]; simp, by rw [h8]; exact d, by rw [h7]; exact e, by rw [h2]; exact f⟩
    · rw [h6] at hk; rw [ht, h5]; exact hi.ufl k (hsub k hk)
  unfold uland
  split
  · exact hi
  · next k hk =>
    split_ifs with h1 h2
    · exact hdrop _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · have hkm : k ∈ s.ufl := List.mem_of_getElem? hk
      have hnu : k ∉ s.ulog := fun hm => h1 (((hi.ue k).1).2 hm)
      have htk : target s = some k := by
        rcases hi.ufl k hkm with h | h
        · exact absurd h hnu
        · exact h
      have hpl : s.planned = true := by
        cases hq : s.planned
        · have := (hi.np hq).1; rw [this] at h2; simp at h2
        · rfl
      have he0 : s.ueff k = 0 := by rw [((hi.ue k).2)]; simp [hnu]
      have hpre : s.ulog ++ [k] <+: s.pl := find_next _ _ (pl_nodup X s hi) hi.pre k htk
      refine ⟨hi.und, hi.cu, fun hq => by simp [hpl] at hq, hi.pst, hi.ppl, hi.sf, hpre, fun n => ?_,
        fun x hx => ?_, fun hc => by simp [h2.1] at hc⟩
      · by_cases hn : n = k
        · subst hn; simp [he0]
        · simp [hn, ((hi.ue n).1), ((hi.ue n).2)]
      · left
        rcases hi.ufl x (hsub x hx) with h | h
        · exact List.mem_append_left _ h
        · rw [htk] at h; cases h; simp
    · exact hdrop _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem invU_step (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hi : InvU X s) (e : Ev) :
    InvU X (step g X s e) := by
  cases e with
  | enter =>
    simp only [step]
    split_ifs with h1 h2
    · obtain ⟨a, b, c, d, f⟩ := regW_u X s
      obtain ⟨en, ni, wa, po, st, hr⟩ := regW_form X s
      rw [hr] at f ⊢
      dsimp only at f
      exact invU_live X s _ hi (Or.inl h1.1) rfl rfl rfl rfl rfl rfl rfl
        (by rcases f with f | f <;> simp [f, h1.1])
    · exact invU_live X s _ hi (Or.inl h1.1) rfl rfl rfl rfl rfl rfl rfl (by simp [h1.1])
    · exact hi
  | resend =>
    simp only [step]
    split_ifs
    · exact invU_of X s _ hi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact hi
  | land i biz =>
    simp only [step]
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    by_cases hr : s.st = .running
    · rw [h]; exact invU_live X s _ hi (Or.inl hr) rfl rfl rfl rfl rfl rfl rfl (by simp [hr])
    by_cases hc : s.st = .compensating ∧ s.planned = false
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi.np hc.2
      rw [h]; exact invU_np X _ hc.2 hi.und hi.cu a1 a2 a3 a4 a5 a6
    · have := (land_not_running g hg s i biz hr (by
        by_cases h' : s.st = .compensating
        · right; simpa [h'] using hc
        · exact Or.inl h')).2
      rw [h] at this ⊢
      exact invU_of X s _ hi rfl rfl rfl rfl rfl rfl rfl rfl rfl this rfl
  | adv =>
    simp only [step]
    split
    · next h1 => exact invU_live X s _ hi (Or.inl h1.1) rfl rfl rfl rfl rfl rfl rfl (by split <;> simp)
    · exact hi
  | fail =>
    simp only [step]
    split_ifs with h1
    · exact invU_live X s _ hi (Or.inl h1.1) rfl rfl rfl rfl rfl rfl rfl (by simp)
    · exact hi
  | wake =>
    simp only [step]
    by_cases hr : s.st = .running
    · obtain ⟨a, b, c, h⟩ := settle_form g X s false
      have hc := settle_st g X s false
      rw [h] at hc ⊢
      exact invU_live X s _ hi (Or.inl hr) rfl rfl rfl rfl rfl rfl rfl (by rcases hc with rfl | rfl <;> simp [hr])
    · rw [settle_not_running g hg X s false hr]; exact hi
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · have hr : s.st = .running := by rcases h2 with h2 | h2; exact h2; simp [hg.stChk] at h2
        obtain ⟨a, b, c, h⟩ := settle_form g X s true
        have hc := settle_st g X s true
        rw [h] at hc ⊢
        exact invU_live X s _ hi (Or.inl hr) rfl rfl rfl rfl rfl rfl rfl (by rcases hc with rfl | rfl <;> simp [hr])
      · exact invU_of X s _ hi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact hi
    · exact hi
  | pause =>
    simp only [step]
    split_ifs with h1
    · exact invU_live X s _ hi (Or.inl h1) rfl rfl rfl rfl rfl rfl rfl (by simp)
    · exact hi
  | resume =>
    simp only [step]
    split
    · next h1 => exact invU_live X s _ hi (Or.inr h1) rfl rfl rfl rfl rfl rfl rfl (by simp)
    · exact hi
  | terminate =>
    simp only [step]
    split
    · next h1 =>
      have hp : s.planned = false := np_of X s hi (by constructor <;> intro h <;> simp [h, stoppable] at h1)
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hi.np hp
      exact invU_np X _ hp (fun _ => by simp) (fun h => by simp at h) a1 a2 a3 a4 a5 (by simp)
    · exact hi
  | compensate =>
    simp only [step]
    split
    · next h1 =>
      have hp : s.planned = false := np_of X s hi (by constructor <;> intro h <;> simp [h, stoppable] at h1)
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hi.np hp
      exact invU_np X _ hp (fun _ => by simp) (fun _ => rfl) a1 a2 a3 a4 a5 (by simp)
    · exact hi
  | mkplan =>
    simp only [step]
    split_ifs with h1
    · have hun : unk X s = false := by rcases h1.2.2 with h | h; exact h; simp [hg.settle1st] at h
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hi.np h1.2.1
      refine ⟨hi.und, hi.cu, fun h => by simp at h, fun _ => Or.inl h1.1, fun _ => rfl, fun _ => hun,
        by simp [a2], fun n => ?_, by simp [a3], fun h => by simp [h1.1] at h⟩
      simp [a2, a4, a5]
    · exact hi
  | undo =>
    simp only [step]
    split
    · next h1 =>
      split
      · next n hn =>
        refine ⟨hi.und, hi.cu, fun hq => ?_, hi.pst, hi.ppl, hi.sf, hi.pre, hi.ue, fun k hk => ?_, hi.cmp⟩
        · rw [pl_of_np s (hi.np hq).1] at hn; cases hn
        · rcases List.mem_append.1 hk with h | h
          · exact hi.ufl k h
          · simp at h; subst h; exact Or.inr hn
      · exact hi
    · exact hi
  | uland i => exact invU_uland X s hi i
  | fin =>
    simp only [step]
    split
    · next h1 =>
      exact ⟨fun _ => by simp, fun _ => hi.cu (Or.inl h1.1), fun hq => by simp [h1.2.1] at hq,
        fun _ => Or.inr rfl, hi.ppl, hi.sf, hi.pre, hi.ue, hi.ufl, fun _ => h1.2.2⟩
    · exact hi
  | retry =>
    simp only [step]
    split
    · next h1 =>
      have hp : s.planned = false := np_of X s hi (by simp [h1.1])
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hi.np hp
      exact invU_np X _ hp (fun h => by simp [h1.2.1] at h) (fun h => by simp at h) a1 a2 a3 a4 a5 (by simp)
    · exact hi
  | write b => exact invU_of X s _ hi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | tick d => exact invU_of X s _ hi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## The wait-row invariant -/

structure InvW (X : Ctx) (s : RS) : Prop where
  dl : ∀ n w, s.waits n = some w → w.dl ≤ w.t0 + X.maxT
  id : ∀ n w, s.waits n = some w → w.id < s.nid
  pos : ∀ n w, s.waits n = some w → n < s.node ∨ (n = s.node ∧ (s.ent = true ∨ w.st = .timeout))

theorem invW0 (X : Ctx) : InvW X s0 := ⟨by simp [s0], by simp [s0], by simp [s0]⟩

theorem invW_of (X : Ctx) (s t : RS) (hi : InvW X s) (h1 : t.waits = s.waits) (h2 : t.nid = s.nid)
    (h3 : t.node = s.node) (h4 : t.ent = s.ent) : InvW X t :=
  ⟨by rw [h1]; exact hi.dl, by rw [h1, h2]; exact hi.id, by rw [h1, h3, h4]; exact hi.pos⟩

theorem dlOf_le (X : Ctx) (hX : Ok X) (n now : ℕ) (h : X.dk n ≠ .inst none) :
    dlOf X now (X.dk n) ≤ now + X.maxT := by
  cases hk : X.dk n with
  | dur t => simp [dlOf]; exact hX.dur n t hk
  | inst t =>
    cases t with
    | none => exact absurd hk h
    | some t => simp [dlOf]

theorem invW_settle (g : Eng) (X : Ctx) (s : RS) (hi : InvW X s) (rp : Bool) : InvW X (settle g X s rp) := by
  obtain ⟨a, b, c, h⟩ := settle_form g X s rp
  rcases settle_waits g X s rp with hw | ⟨w, hw, hws, hw'⟩
  · rw [h] at hw ⊢; exact invW_of X s _ hi hw rfl rfl rfl
  · rw [h] at hw' ⊢
    simp only [] at hw'
    subst hw'
    refine ⟨fun n v hv => ?_, fun n v hv => ?_, fun n v hv => ?_⟩
    · by_cases hn : n = s.node
      · subst hn; simp at hv; subst hv; exact hi.dl _ w hw
      · simp [hn] at hv; exact hi.dl n v hv
    · by_cases hn : n = s.node
      · subst hn; simp at hv; subst hv; exact hi.id _ w hw
      · simp [hn] at hv; exact hi.id n v hv
    · by_cases hn : n = s.node
      · refine Or.inr ⟨hn, Or.inl ?_⟩
        rcases hi.pos _ w hw with h' | ⟨_, h' | h'⟩
        · omega
        · exact h'
        · simp [hws] at h'
      · simp [hn] at hv; exact hi.pos n v hv

theorem invW_step (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (s : RS) (hi : InvW X s) (e : Ev) :
    InvW X (step g X s e) := by
  cases e with
  | enter =>
    simp only [step]
    split_ifs with h1 h2
    · unfold regW
      split
      · exact ⟨hi.dl, hi.id, fun n w hw => by
          rcases hi.pos n w hw with h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl rfl⟩⟩
      · next h3 =>
        refine ⟨fun n w hw => ?_, fun n w hw => ?_, fun n w hw => ?_⟩
        · by_cases hn : n = s.node
          · subst hn; simp at hw; subst hw; exact dlOf_le X hX _ _ h3
          · simp [hn] at hw; exact hi.dl n w hw
        · by_cases hn : n = s.node
          · subst hn; simp at hw; subst hw; simp
          · simp [hn] at hw; have := hi.id n w hw; simp; omega
        · by_cases hn : n = s.node
          · exact Or.inr ⟨hn, Or.inl rfl⟩
          · simp [hn] at hw
            rcases hi.pos n w hw with h | ⟨h, _⟩
            · exact Or.inl h
            · exact absurd h hn
    · exact ⟨hi.dl, hi.id, fun n w hw => by
        rcases hi.pos n w hw with h | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, Or.inl rfl⟩⟩
    · exact hi
  | adv =>
    simp only [step]
    split
    · exact ⟨hi.dl, hi.id, fun n w hw => by rcases hi.pos n w hw with h | ⟨h, _⟩ <;> (left; simp; omega)⟩
    · exact hi
  | wake => exact invW_settle g X s hi false
  | poll =>
    simp only [step]
    split
    · split_ifs
      · exact invW_settle g X s hi true
      · exact invW_of X s _ hi rfl rfl rfl rfl
      · exact hi
    · exact hi
  | resume =>
    simp only [step]
    split
    · split
      · refine ⟨fun n w hw => ?_, fun n w hw => ?_, fun n w hw => ?_⟩ <;>
          obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw
        · have hc := hg.cap
          unfold frz; split_ifs <;> first | simp [hi.dl n w0 hw0] | simp_all
        · unfold frz; split_ifs <;> simpa using hi.id n w0 hw0
        · unfold frz; split_ifs <;> simpa using hi.pos n w0 hw0
      · exact invW_of X s _ hi rfl rfl rfl rfl
    · exact hi
  | terminate | compensate =>
    simp only [step]
    split
    · refine ⟨fun n w hw => ?_, fun n w hw => ?_, fun n w hw => ?_⟩ <;>
        obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.1 hw
      · unfold cancelW; split_ifs <;> simpa using hi.dl n w0 hw0
      · unfold cancelW; split_ifs <;> simpa using hi.id n w0 hw0
      · unfold cancelW
        split_ifs with hc
        · rcases hi.pos n w0 hw0 with h | ⟨h, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, Or.inl (by rcases h' with h' | h'; exact h'; simp [hc] at h')⟩
        · exact hi.pos n w0 hw0
    · exact hi
  | retry =>
    simp only [step]
    split
    · next h3 =>
      refine ⟨hi.dl, hi.id, fun n w hw => ?_⟩
      dsimp only at hw
      rcases hi.pos n w hw with h | ⟨hn, _⟩
      · exact Or.inl h
      · subst hn
        right; refine ⟨rfl, Or.inr ?_⟩
        simp only [curTimeout, hw, Option.any_some, beq_iff_eq] at h3; exact h3.2.2
    · exact hi
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    simp only [step]; rw [h]; exact invW_of X s _ hi rfl rfl rfl rfl
  | resend | fail | pause | fin | mkplan =>
    simp only [step]; split
    · exact invW_of X s _ hi rfl rfl rfl rfl
    · exact hi
  | undo =>
    simp only [step]; split
    · split
      · exact invW_of X s _ hi rfl rfl rfl rfl
      · exact hi
    · exact hi
  | write b => exact invW_of X s _ hi rfl rfl rfl rfl
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact invW_of X s _ hi rfl rfl rfl rfl
  | tick d => exact invW_of X s _ hi rfl rfl rfl rfl

/-! ## The laws -/

structure Inv (X : Ctx) (s : RS) : Prop where
  e : InvE X s
  u : InvU X s
  w : InvW X s

theorem inv_run (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) (s : RS) (hi : Inv X s) :
    Inv X (run g X s h) :=
  run_inv g X (Inv X) (fun s e hi => ⟨invE_step g X s hi.e e, invU_step g hg X s hi.u e, invW_step g hg X hX s hi.w e⟩)
    h s hi

theorem inv_exec (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) : Inv X (exec g X h) :=
  inv_run g hg X hX h s0 ⟨invE0 X, invU0 X, invW0 X⟩

/-- Law (draft §5 item 15, 16): a transaction that starts on a `paused` run sends no request, applies and stores
nothing under any key, creates no wait row, does not advance and sends no undo. -/
theorem paused_sends_nothing (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hp : s.st = .paused) (e : Ev) :
    (step g X s e).log = s.log ∧ (step g X s e).eff = s.eff ∧ (step g X s e).ans = s.ans ∧
      (step g X s e).node = s.node ∧ (step g X s e).nid = s.nid ∧ (step g X s e).ulog = s.ulog := by
  cases e with
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    have := land_not_running g hg s i biz (by simp [hp]) (Or.inl (by simp [hp]))
    simp only [step]; rw [h] at this ⊢; exact ⟨rfl, this.1, this.2, rfl, rfl, rfl⟩
  | uland i =>
    have := (uland_refused s i (Or.inl (by simp [hp]))).2.2
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h] at this ⊢; exact ⟨rfl, rfl, rfl, rfl, rfl, this⟩
  | wake => simp only [step]; rw [settle_not_running g hg X s false (by simp [hp])]; simp
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · simp [hp, hg.stChk] at h2
      · simp
      · simp
    · simp
  | _ => simp [step, hp, stoppable]

/-- Law (draft §5 item 15): while `paused`, every transaction but `resume`, `terminate`, `compensate` leaves every
wait row and the run's status unchanged: a timer, a wake or a redelivery settles nothing. -/
theorem pause_vs_settle (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hp : s.st = .paused) (e : Ev)
    (he : e ≠ .resume ∧ e ≠ .terminate ∧ e ≠ .compensate) :
    (step g X s e).waits = s.waits ∧ (step g X s e).st = .paused := by
  cases e with
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    simp only [step]; rw [h]; exact ⟨rfl, hp⟩
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact ⟨rfl, hp⟩
  | wake => simp only [step]; rw [settle_not_running g hg X s false (by simp [hp])]; exact ⟨rfl, hp⟩
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · simp [hp, hg.stChk] at h2
      · exact ⟨rfl, hp⟩
      · exact ⟨rfl, hp⟩
    · exact ⟨rfl, hp⟩
  | resume => exact absurd rfl he.1
  | terminate => exact absurd rfl he.2.1
  | compensate => exact absurd rfl he.2.2
  | _ => simp [step, hp]

/-- One transaction leaves a `matched` or `cancelled` row as it is. -/
theorem settled_step (g : Eng) (X : Ctx) (s : RS) (hi : InvW X s) (n : ℕ) (w : W) (hw : s.waits n = some w)
    (hs : w.st = .matched ∨ w.st = .cancelled) (e : Ev) : (step g X s e).waits n = some w := by
  have hnw : w.st ≠ .waiting := by rcases hs with h | h <;> simp [h]
  have hnt : w.st ≠ .timeout := by rcases hs with h | h <;> simp [h]
  have hset : ∀ rp, (settle g X s rp).waits n = some w := by
    intro rp
    rcases settle_waits g X s rp with h | ⟨v, hv, hvs, h⟩
    · rw [h]; exact hw
    · rw [h]
      by_cases hn : n = s.node
      · subst hn; rw [hv] at hw; cases hw; exact absurd hvs hnw
      · simp [hn, hw]
  cases e with
  | enter =>
    simp only [step]
    split_ifs with h1 h2
    · unfold regW
      split
      · exact hw
      · by_cases hn : n = s.node
        · exfalso
          rcases hi.pos n w hw with h | ⟨_, h | h⟩
          · omega
          · simp [h1.2.1] at h
          · exact hnt h
        · simp [hn, hw]
    · exact hw
    · exact hw
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    simp only [step]; rw [h]; exact hw
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact hw
  | wake => exact hset false
  | poll =>
    simp only [step]
    split
    · split_ifs
      · exact hset true
      · exact hw
      · exact hw
    · exact hw
  | resume =>
    simp only [step]
    split
    · split
      · simp [hw, frz, hnw]
      · exact hw
    · exact hw
  | terminate | compensate =>
    simp only [step]
    split
    · simp [hw, cancelW, hnw]
    · exact hw
  | undo =>
    simp only [step]
    split
    · split
      · exact hw
      · exact hw
    · exact hw
  | retry =>
    simp only [step]
    split
    · exact hw
    · exact hw
  | _ => simp only [step]; (try split) <;> exact hw

/-- Law: a `matched` or `cancelled` wait row never changes again (a settle before the pause stands; with
`paused_sends_nothing`, the next step waits for `resume`). -/
theorem settled_stands (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h₁ h₂ : List Ev) (n : ℕ) (w : W)
    (hw : (exec g X h₁).waits n = some w) (hs : w.st = .matched ∨ w.st = .cancelled) :
    (exec g X (h₁ ++ h₂)).waits n = some w := by
  have := run_inv g X (fun t => Inv X t ∧ t.waits n = some w)
    (fun t e ⟨hi, ht⟩ => ⟨⟨invE_step g X t hi.e e, invU_step g hg X t hi.u e, invW_step g hg X hX t hi.w e⟩,
      settled_step g X t hi.w n w ht hs e⟩) h₂ (exec g X h₁) ⟨inv_exec g hg X hX h₁, hw⟩
  rw [exec, run_append]; exact this.2

/-- Law (L16, amended L7, draft §5 item 16): a forward operation whose transaction reads the run not `running` and not
`compensating` before the plan is built (`paused`, after `terminate`, `incident`, or once the plan is built) has no effect and stores no answer under its key; over any history a step's effect
happens at most once, the key holds an applied answer exactly when it happened, and every call step the run passed had
its effect exactly once. So a send refused while `paused` is resent with the same key after `resume` and applies once. -/
theorem pause_vs_send (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) (n : ℕ) :
    ((exec g X h).st ≠ .running → ((exec g X h).st ≠ .compensating ∨ (exec g X h).planned = true) →
        ∀ i biz, (land g (exec g X h) i biz).eff = (exec g X h).eff ∧
        (land g (exec g X h) i biz).ans = (exec g X h).ans) ∧
      (exec g X h).eff n ≤ 1 ∧ ((exec g X h).eff n = 1 ↔ (exec g X h).ans n = some true) ∧
      (n < (exec g X h).node → X.wait n = false → (exec g X h).eff n = 1) := by
  have hi := (inv_exec g hg X hX h).e
  exact ⟨fun hr hc i biz => land_not_running g hg _ i biz hr hc, hi.e1 n, hi.e2 n,
    fun hn hw => (hi.e2 n).2 (hi.past n hn hw)⟩

/-- Law (draft §5 item 17, freeze off): after `resume`, the run is `running` with an outbox row due now, and its
delivery settles the wait on the record read then: `matched` if `until` is TRUE even past the deadline, `timeout` and
`incident` only if past it and not TRUE, else still waiting with the poll row at `min(deadline, now + P)`. -/
theorem resume_settles_current (g : Eng) (hg : Sound g) (hf : g.freeze = false) (X : Ctx) (s : RS)
    (hp : s.st = .paused) (w : W) (hw : s.waits s.node = some w) (hws : w.st = .waiting) :
    (step g X s .resume).st = .running ∧ (step g X s .resume).poll = some s.now ∧
      (step g X s .resume).waits = s.waits ∧
      (step g X (step g X s .resume) .poll).waits s.node =
        some { w with st := if s.tru then .matched else if w.dl ≤ s.now then .timeout else .waiting } ∧
      (s.tru = false → w.dl ≤ s.now → (step g X (step g X s .resume) .poll).st = .incident) ∧
      (s.tru = false → s.now < w.dl → (step g X (step g X s .resume) .poll).poll = some (min w.dl (s.now + X.P))) := by
  refine ⟨by simp [step, hp], by simp [step, hp, hg.rsOut], by simp [step, hp, hf], ?_, ?_, ?_⟩ <;>
    simp [step, hp, hf, hg.rsOut, settle, hw, hws, regSt]
  · intro ht hd; simp [ht, hd]
  · intro ht hd; simp [ht, Nat.not_le.2 hd]

/-- Law (draft §5 item 18, OWNER-2): no transaction changes a wait row's deadline, except, with `freeze` on, the
`resume` of a `waiting` duration wait, to `min(old + paused time, entered + maxT)`. -/
theorem pause_keeps_deadline (g : Eng) (X : Ctx) (s : RS) (hi : InvW X s) (e : Ev) (n : ℕ) (w w' : W)
    (hw : s.waits n = some w) (hw' : (step g X s e).waits n = some w') (hid : w'.id = w.id) :
    w'.dl = w.dl ∨ (g.freeze = true ∧ e = .resume ∧ s.st = .paused ∧ w.st = .waiting ∧ w.dur = true ∧
      w'.dl = (if g.cap then min (w.dl + (s.now - s.pa.getD s.now)) (w.t0 + X.maxT)
               else w.dl + (s.now - s.pa.getD s.now))) := by
  have same : (step g X s e).waits n = s.waits n → w'.dl = w.dl := by
    intro h; rw [h, hw] at hw'; cases hw'; rfl
  have hset : ∀ rp, (settle g X s rp).waits n = some w' → w'.dl = w.dl := by
    intro rp h
    rcases settle_waits g X s rp with h2 | ⟨v, hv, _, h2⟩
    · rw [h2, hw] at h; cases h; rfl
    · rw [h2] at h
      by_cases hn : n = s.node
      · subst hn; rw [hv] at hw; cases hw; simp at h; rw [← h]
      · simp [hn, hw] at h; rw [← h]
  cases e with
  | enter =>
    simp only [step] at hw'
    split_ifs at hw' with h1 h2
    · unfold regW at hw'
      split at hw'
      · left; dsimp only at hw'; rw [hw] at hw'; cases hw'; rfl
      · by_cases hn : n = s.node
        · subst hn; simp at hw'; subst hw'; have := hi.id _ w hw; simp at hid; omega
        · simp [hn, hw] at hw'; left; rw [← hw']
    · left; rw [hw] at hw'; cases hw'; rfl
    · left; rw [hw] at hw'; cases hw'; rfl
  | wake => left; exact hset false hw'
  | poll =>
    simp only [step] at hw'
    split at hw'
    · split_ifs at hw'
      · left; exact hset true hw'
      · left; rw [hw] at hw'; cases hw'; rfl
      · left; rw [hw] at hw'; cases hw'; rfl
    · left; rw [hw] at hw'; cases hw'; rfl
  | resume =>
    simp only [step] at hw'
    split at hw'
    · next hp =>
      split at hw'
      · next hfz =>
        simp [hw] at hw'; subst hw'
        by_cases hc : w.st = .waiting ∧ w.dur = true
        · right; refine ⟨hfz, rfl, hp, hc.1, hc.2, ?_⟩; rw [frz, if_pos hc]
        · left; rw [frz, if_neg hc]
      · left; rw [hw] at hw'; cases hw'; rfl
    · left; rw [hw] at hw'; cases hw'; rfl
  | terminate | compensate =>
    simp only [step] at hw'
    split at hw'
    · simp [hw] at hw'; subst hw'; left; unfold cancelW; split_ifs <;> rfl
    · left; rw [hw] at hw'; cases hw'; rfl
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    simp only [step] at hw'; rw [h] at hw'; left; rw [hw] at hw'; cases hw'; rfl
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step] at hw'; rw [h] at hw'; left; rw [hw] at hw'; cases hw'; rfl
  | _ =>
    left; simp only [step] at hw'
    (try split at hw') <;> (try split at hw') <;> (try split at hw') <;> (rw [hw] at hw'; cases hw'; rfl)

/-- Law: an instant deadline (`deadline_kind = instant`, a promise to a customer) never moves, under both values of
`freeze`. -/
theorem instant_deadline_fixed (g : Eng) (X : Ctx) (s : RS) (hi : InvW X s) (e : Ev) (n : ℕ) (w w' : W)
    (hw : s.waits n = some w) (hw' : (step g X s e).waits n = some w') (hid : w'.id = w.id) (hd : w.dur = false) :
    w'.dl = w.dl := by
  rcases pause_keeps_deadline g X s hi e n w w' hw hw' hid with h | h
  · exact h
  · simp [hd] at h

/-- Law (L5, L17, OWNER-2): every wait's deadline is at most `maxT` (90 days) after it was entered, under both values
of `freeze`. -/
theorem deadline_bounded2 (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) (n : ℕ) (w : W)
    (hw : (exec g X h).waits n = some w) : w.dl ≤ w.t0 + 129600 :=
  le_trans ((inv_exec g hg X hX h).w.dl n w hw) (by have := hX.bound; omega)

/-- A `terminated` run: no transaction changes its status, a wait row, an effect, a stored answer, the requests sent
or the undos. -/
theorem terminated_step (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (ht : s.st = .terminated) (e : Ev) :
    (step g X s e).st = .terminated ∧ (step g X s e).waits = s.waits ∧ (step g X s e).eff = s.eff ∧
      (step g X s e).ans = s.ans ∧ (step g X s e).log = s.log ∧ (step g X s e).ulog = s.ulog := by
  cases e with
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    have := land_not_running g hg s i biz (by simp [ht]) (Or.inl (by simp [ht]))
    simp only [step]; rw [h] at this ⊢; exact ⟨ht, rfl, this.1, this.2, rfl, rfl⟩
  | uland i =>
    have := (uland_refused s i (Or.inl (by simp [ht]))).2.2
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h] at this ⊢; exact ⟨ht, rfl, rfl, rfl, rfl, this⟩
  | wake => simp only [step]; rw [settle_not_running g hg X s false (by simp [ht])]; simp [ht]
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · simp [ht, hg.stChk] at h2
      · simp [ht]
      · simp [ht]
    · simp [ht]
  | _ => simp [step, ht, stoppable]

theorem terminated_absorbs (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (ht : s.st = .terminated) (h : List Ev) :
    (run g X s h).st = .terminated ∧ (run g X s h).waits = s.waits ∧ (run g X s h).eff = s.eff ∧
      (run g X s h).ans = s.ans ∧ (run g X s h).log = s.log ∧ (run g X s h).ulog = s.ulog := by
  refine run_inv g X (fun t => t.st = .terminated ∧ t.waits = s.waits ∧ t.eff = s.eff ∧ t.ans = s.ans ∧
    t.log = s.log ∧ t.ulog = s.ulog) (fun t e ht' => ?_) h s ⟨ht, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, f, k⟩ := terminated_step g hg X t ht'.1 e
  exact ⟨a, b.trans ht'.2.1, c.trans ht'.2.2.1, d.trans ht'.2.2.2.1, f.trans ht'.2.2.2.2.1, k.trans ht'.2.2.2.2.2⟩

/-- Law (draft §5 items 14, 19): `terminate` and a `compensate` z0 accepts (18.42: with a target; one with nothing
to undo is refused in FlowMoves v1 and keeps the waits) from `running`, `paused` or `incident` cancel every waiting
row in their own transaction. -/
theorem stop_cancels_wait (g : Eng) (X : Ctx) (s : RS) (hs : s.st = .running ∨ s.st = .paused ∨ s.st = .incident)
    (n : ℕ) (w : W) (hw : s.waits n = some w) (hws : w.st = .waiting) :
    (step g X s .terminate).waits n = some { w with st := .cancelled } ∧ (step g X s .terminate).st = .terminated ∧
      (step g X s .compensate).waits n = some { w with st := .cancelled } ∧
      (step g X s .compensate).st = .compensating := by
  have : stoppable s.st = true := by rcases hs with h | h | h <;> simp [stoppable, h]
  simp [step, this, hw, cancelW, hws]

/-- Law (draft §5 item 19): from `paused`, `terminate` cancels the waiting rows; afterwards no transaction changes the
status, a wait row, an effect, a stored answer or the requests sent. -/
theorem terminate_from_paused (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hp : s.st = .paused) (h : List Ev) :
    (∀ n w, s.waits n = some w → w.st = .waiting →
      (run g X s (.terminate :: h)).waits n = some { w with st := .cancelled }) ∧
      (run g X s (.terminate :: h)).st = .terminated ∧
      (run g X s (.terminate :: h)).eff = s.eff ∧ (run g X s (.terminate :: h)).log = s.log := by
  have ht : (step g X s .terminate).st = .terminated := by simp [step, hp, stoppable]
  obtain ⟨a, b, c, _, f, _⟩ := terminated_absorbs g hg X _ ht h
  have hr : run g X s (.terminate :: h) = run g X (step g X s .terminate) h := rfl
  refine ⟨fun n w hw hws => ?_, by rw [hr]; exact a, by rw [hr, c]; simp [step, hp, stoppable], by
    rw [hr, f]; simp [step, hp, stoppable]⟩
  rw [hr, b]; exact (stop_cancels_wait g X s (Or.inr (Or.inl hp)) n w hw hws).1

/-- Law (L7, draft §5 item 14): a request in flight when `terminate` commits lands with no effect: no effect, stored
answer or request happens after a `terminate`. -/
theorem terminate_then_send_refused (g : Eng) (hg : Sound g) (X : Ctx) (h₁ h₂ : List Ev)
    (ht : (exec g X h₁).st = .terminated) :
    (exec g X (h₁ ++ h₂)).eff = (exec g X h₁).eff ∧ (exec g X (h₁ ++ h₂)).ans = (exec g X h₁).ans ∧
      (exec g X (h₁ ++ h₂)).log = (exec g X h₁).log := by
  rw [exec, run_append]
  obtain ⟨_, _, c, d, f, _⟩ := terminated_absorbs g hg X _ ht h₂
  exact ⟨c, d, f⟩

/-- Law (draft §5 item 14, phase 2 item 5): no request is ever sent for a wait step, and the undo plan holds no wait
step (the plan's filter). -/
theorem wait_sends_nothing (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) :
    (∀ k ∈ (exec g X h).log, X.wait k = false) ∧ ∀ k ∈ plan X (exec g X h), X.wait k = false := by
  refine ⟨(inv_exec g hg X hX h).e.log, fun k hk => ?_⟩
  simp [plan] at hk; exact hk.2.1

theorem land_answered (g : Eng) (s : RS) (i : ℕ) (biz : Bool) (n : ℕ) (hn : (s.ans n).isSome) :
    (land g s i biz).ans n = s.ans n ∧ (land g s i biz).eff n = s.eff n := by
  unfold land
  split
  · exact ⟨rfl, rfl⟩
  · next k _ =>
    by_cases hk : n = k
    · subst hk; simp [hn]
    · split_ifs <;> simp [hk]

theorem undoing_step (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hi : InvU X s) (hu : s.undoing = true) (e : Ev) :
    (step g X s e).undoing = true ∧ (step g X s e).node = s.node ∧
      ∀ n, (s.ans n).isSome → (step g X s e).ans n = s.ans n ∧ (step g X s e).eff n = s.eff n := by
  have hr := (hi.und hu).1
  have hp := (hi.und hu).2
  cases e with
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    have := land_answered g s i biz
    simp only [step]; rw [h] at this ⊢; exact ⟨hu, rfl, this⟩
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | wake => simp only [step]; rw [settle_not_running g hg X s false hr]; exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · simp [hr, hg.stChk] at h2
      · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | undo =>
    simp only [step]
    split
    · split
      · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨hu, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | retry => simp only [step]; split_ifs <;> simp_all
  | _ => simp only [step]; (try split_ifs) <;> simp_all

/-- Only `compensate` sets `undoing`. -/
theorem undoing_keep (g : Eng) (X : Ctx) (s : RS) (e : Ev) (he : e ≠ .compensate) :
    (step g X s e).undoing = s.undoing := by
  cases e with
  | land i biz => obtain ⟨a, b, c, h⟩ := land_form g s i biz; simp only [step]; rw [h]
  | uland i => obtain ⟨a, b, c, d, h⟩ := uland_form s i; simp only [step]; rw [h]
  | wake => obtain ⟨a, b, c, h⟩ := settle_form g X s false; simp only [step]; rw [h]
  | poll =>
    obtain ⟨a, b, c, h⟩ := settle_form g X s true
    simp only [step]; split
    · split_ifs
      · rw [h]
      · rfl
      · rfl
    · rfl
  | enter =>
    simp only [step]; split_ifs
    · exact (regW_u X s).1
    · rfl
    · rfl
  | compensate => exact absurd rfl he
  | undo => simp only [step]; split <;> (try split) <;> rfl
  | _ => simp only [step] <;> (try split_ifs) <;> rfl

/-- While a run is undoing: no wait row is `waiting`, no poll is pending (both true of z0), the run is not `incident`
(true of this model only: nothing here moves a `compensating` run to `incident`; Go does). -/
def Quiet (s : RS) : Prop :=
  s.undoing = true → (∀ n w, s.waits n = some w → w.st ≠ .waiting) ∧ s.poll = none ∧ s.st ≠ .incident

theorem quiet_step (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hi : InvU X s) (hq : Quiet s) (e : Ev) :
    Quiet (step g X s e) := by
  intro hu'
  by_cases hu : s.undoing = true
  · obtain ⟨hw, hp, hn⟩ := hq hu
    have hr := (hi.und hu).1
    have hpa := (hi.und hu).2
    cases e with
    | land i biz => obtain ⟨a, b, c, h⟩ := land_form g s i biz; simp only [step]; rw [h]; exact ⟨hw, hp, hn⟩
    | uland i => obtain ⟨a, b, c, d, h⟩ := uland_form s i; simp only [step]; rw [h]; exact ⟨hw, hp, hn⟩
    | wake => simp only [step]; rw [settle_not_running g hg X s false hr]; exact ⟨hw, hp, hn⟩
    | poll => have h : step g X s .poll = s := by simp only [step, hp]
              rw [h]; exact ⟨hw, hp, hn⟩
    | undo => simp only [step]; split <;> (try split) <;> exact ⟨hw, hp, hn⟩
    | compensate | terminate =>
      have hst : stoppable s.st = false := by cases h : s.st <;> simp_all [stoppable]
      simp only [step, hst]; exact ⟨hw, hp, hn⟩
    | enter => have h : step g X s .enter = s := by simp [step, hr]
               rw [h]; exact ⟨hw, hp, hn⟩
    | adv => have h : step g X s .adv = s := by simp [step, hr]
             rw [h]; exact ⟨hw, hp, hn⟩
    | fail => have h : step g X s .fail = s := by simp [step, hr]
              rw [h]; exact ⟨hw, hp, hn⟩
    | pause => have h : step g X s .pause = s := by simp [step, hr]
               rw [h]; exact ⟨hw, hp, hn⟩
    | resume => have h : step g X s .resume = s := by simp [step, hpa]
                rw [h]; exact ⟨hw, hp, hn⟩
    | retry => have h : step g X s .retry = s := by simp [step, hu]
               rw [h]; exact ⟨hw, hp, hn⟩
    | resend | mkplan => simp only [step]; split_ifs <;> exact ⟨hw, hp, hn⟩
    | fin =>
      simp only [step]; split_ifs
      · exact ⟨hw, hp, by simp⟩
      · exact ⟨hw, hp, hn⟩
    | write b | tick d => exact ⟨hw, hp, hn⟩
  · have hf : s.undoing = false := by simpa using hu
    by_cases he : e = .compensate
    · subst he
      simp only [step] at hu' ⊢
      split
      · refine ⟨fun n w h => ?_, rfl, by simp⟩
        cases hwn : s.waits n with
        | none => simp [hwn] at h
        | some w0 =>
          simp only [hwn, Option.map_some] at h
          cases h; unfold cancelW; split <;> simp_all
      · simp_all
    · rw [undoing_keep g X s e he, hf] at hu'; simp at hu'

/-- Invariant: every reachable state is `Quiet` (it held before 18.2a too). `compensate` cancels every `waiting` row
and clears the poll; afterwards no wait is registered or settled, since each needs a `running` run, and an undoing run
is never `running` again (`InvU.und`): true of z0. Nothing makes the run `incident` either, but only because this
model has no event that moves a `compensating` run there (a model limit, see `undoing_incident_unreachable`). -/
theorem undoing_quiet (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) : Quiet (exec g X h) :=
  (run_inv g X (fun t => Inv X t ∧ Quiet t)
    (fun t e ⟨hi, hq⟩ => ⟨⟨invE_step g X t hi.e e, invU_step g hg X t hi.u e, invW_step g hg X hX t hi.w e⟩,
      quiet_step g hg X t hi.u hq e⟩) h s0 ⟨⟨invE0 X, invU0 X, invW0 X⟩, fun h => by simp [s0] at h⟩).2

/-- A LIMIT OF THIS MODEL, not a law of z0: no event here moves a `compensating` run to `incident` (`fail`, the settle,
`enter` and `adv` need `running`; no refused undo, missing undo or driver fault is modeled), so no reachable run is
`incident` while undoing, and the former `retry` branch that resumed a compensation never fired here. Go reaches that
state (a refused undo, a plan step with no undo, a driver fault while compensating); FlowMoves v1 covers a refused
undo. -/
theorem undoing_incident_unreachable (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) :
    ¬ ((exec g X h).st = .incident ∧ (exec g X h).undoing = true) :=
  fun ⟨hs, hu⟩ => (undoing_quiet g hg X hX h hu).2.2 hs

/-- z0 18.2a: a `retry` of a run that is undoing changes nothing: refused, whatever its status. -/
theorem retry_refused_while_undoing (g : Eng) (X : Ctx) (s : RS) (h : s.undoing = true) : step g X s .retry = s := by
  simp [step, h]

/-- z0 18.2a, about the move (any state, not only those reached here): on an `incident` run that is undoing and
`Quiet` (what `undoing_quiet` gives every reachable undoing run), `compensate` yields exactly the state the former
`retry` gave, `{ s with st := .compensating }`: it cancels no wait and clears no poll that was live. In this model no
reachable state meets the hypotheses (`undoing_incident_unreachable`); FlowMoves v1 reaches them by a refused undo. -/
theorem compensate_resumes_an_undoing_incident (g : Eng) (X : Ctx) (s : RS) (hs : s.st = .incident)
    (hu : s.undoing = true) (hw : ∀ n w, s.waits n = some w → w.st ≠ .waiting) (hp : s.poll = none) :
    step g X s .compensate = { s with st := .compensating } := by
  have hc : (fun n => (s.waits n).map cancelW) = s.waits := by
    funext n
    cases hwn : s.waits n with
    | none => rfl
    | some w => simp [cancelW, hw n w hwn]
  simp only [step, hs, stoppable]
  rw [hc]
  cases s
  simp_all

/-- Law (amended L7, draft §5 item 4): once `compensate` has committed, the run never advances, and an answered step
keeps its answer and its effect: a step's effect can change only while its key holds no answer, under its own key, so
the only step that can still take effect is the one unknown at `compensate` (resent with the same key before the plan
is built, `compensate_resends_unknown`). -/
theorem compensate_only_resolves_unknown (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h₁ h₂ : List Ev)
    (hu : (exec g X h₁).undoing = true) (n : ℕ) (hn : ((exec g X h₁).ans n).isSome) :
    (exec g X (h₁ ++ h₂)).node = (exec g X h₁).node ∧ (exec g X (h₁ ++ h₂)).ans n = (exec g X h₁).ans n ∧
      (exec g X (h₁ ++ h₂)).eff n = (exec g X h₁).eff n := by
  have := run_inv g X (fun t => Inv X t ∧ t.undoing = true ∧ t.node = (exec g X h₁).node ∧
      t.ans n = (exec g X h₁).ans n ∧ t.eff n = (exec g X h₁).eff n)
    (fun t e ⟨hi, hu', h1, h2, h3⟩ => by
      obtain ⟨a, b, c⟩ := undoing_step g hg X t hi.u hu' e
      obtain ⟨c1, c2⟩ := c n (by rw [h2]; exact hn)
      exact ⟨⟨invE_step g X t hi.e e, invU_step g hg X t hi.u e, invW_step g hg X hX t hi.w e⟩, a, b.trans h1,
        c1.trans h2, c2.trans h3⟩) h₂ (exec g X h₁) ⟨inv_exec g hg X hX h₁, hu, rfl, rfl, rfl⟩
  have hx : exec g X (h₁ ++ h₂) = run g X (exec g X h₁) h₂ := by rw [exec, run_append]; rfl
  rw [hx]
  exact this.2.2

/-- One transaction on a run whose plan is built: no step's effect or stored answer changes, the run does not
advance, the stored plan does not change. -/
theorem planned_step (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hi : InvU X s) (hp : s.planned = true) (e : Ev) :
    (step g X s e).planned = true ∧ (step g X s e).eff = s.eff ∧ (step g X s e).ans = s.ans ∧
      (step g X s e).node = s.node ∧ (step g X s e).pl = s.pl := by
  have hs := hi.pst hp
  have hr : s.st ≠ .running := by rcases hs with h | h <;> simp [h]
  have hpa : s.st ≠ .paused := by rcases hs with h | h <;> simp [h]
  have hst : stoppable s.st = false := by rcases hs with h | h <;> simp [h, stoppable]
  cases e with
  | land i biz =>
    obtain ⟨a, b, c, h⟩ := land_form g s i biz
    have := land_not_running g hg s i biz hr (Or.inr hp)
    simp only [step]; rw [h] at this ⊢; exact ⟨hp, this.1, this.2, rfl, rfl⟩
  | uland i =>
    obtain ⟨a, b, c, d, h⟩ := uland_form s i
    simp only [step]; rw [h]; exact ⟨hp, rfl, rfl, rfl, rfl⟩
  | wake => simp only [step]; rw [settle_not_running g hg X s false hr]; exact ⟨hp, rfl, rfl, rfl, rfl⟩
  | poll =>
    simp only [step]
    split
    · split_ifs with h1 h2
      · simp [hr, hg.stChk] at h2
      · exact ⟨hp, rfl, rfl, rfl, rfl⟩
      · exact ⟨hp, rfl, rfl, rfl, rfl⟩
    · exact ⟨hp, rfl, rfl, rfl, rfl⟩
  | undo =>
    simp only [step]
    split
    · split
      · exact ⟨hp, rfl, rfl, rfl, rfl⟩
      · exact ⟨hp, rfl, rfl, rfl, rfl⟩
    · exact ⟨hp, rfl, rfl, rfl, rfl⟩
  | fin => simp only [step]; split <;> exact ⟨hp, rfl, rfl, rfl, rfl⟩
  | retry => simp only [step]; rcases hs with h | h <;> simp [h, hp]
  | _ => simp [step, hr, hpa, hst, hp]

/-- Law (amended L7): once the plan is built, no step's effect or stored answer changes, the run never advances, and
the stored plan stays the call steps whose key holds an applied answer, in reverse order: a forward request that lands
after the plan is refused (`land_not_running`), so no applied effect is left out of the plan. -/
theorem plan_freezes_effects (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h₁ h₂ : List Ev)
    (hp : (exec g X h₁).planned = true) :
    (exec g X (h₁ ++ h₂)).eff = (exec g X h₁).eff ∧ (exec g X (h₁ ++ h₂)).ans = (exec g X h₁).ans ∧
      (exec g X (h₁ ++ h₂)).node = (exec g X h₁).node ∧ (exec g X (h₁ ++ h₂)).pl = (exec g X h₁).pl ∧
      (exec g X (h₁ ++ h₂)).pl = plan X (exec g X (h₁ ++ h₂)) := by
  have := run_inv g X (fun t => Inv X t ∧ t.planned = true ∧ t.eff = (exec g X h₁).eff ∧
      t.ans = (exec g X h₁).ans ∧ t.node = (exec g X h₁).node ∧ t.pl = (exec g X h₁).pl)
    (fun t e ⟨hi, hp', h1, h2, h3, h4⟩ => by
      obtain ⟨a, b, c, d, f⟩ := planned_step g hg X t hi.u hp' e
      exact ⟨⟨invE_step g X t hi.e e, invU_step g hg X t hi.u e, invW_step g hg X hX t hi.w e⟩, a, b.trans h1,
        c.trans h2, d.trans h3, f.trans h4⟩) h₂ (exec g X h₁) ⟨inv_exec g hg X hX h₁, hp, rfl, rfl, rfl, rfl⟩
  have hx : exec g X (h₁ ++ h₂) = run g X (exec g X h₁) h₂ := by rw [exec, run_append]; rfl
  rw [hx]
  obtain ⟨hi, hp2, a, b, c, d⟩ := this
  exact ⟨a, b, c, d, hi.u.ppl hp2⟩

/-- Law (no blind undo, draft §5 item 4): when the plan is built, no call step the run sent is unknown: the current
step, if it is a call that was sent, holds an answer, and every call step before it holds an applied answer. -/
theorem plan_after_settled (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev)
    (hp : (exec g X h).planned = true) :
    unk X (exec g X h) = false ∧ ∀ n < (exec g X h).node, X.wait n = false → (exec g X h).ans n = some true :=
  ⟨(inv_exec g hg X hX h).u.sf hp, (inv_exec g hg X hX h).e.past⟩

/-- Law: the undos that took effect are a prefix of the stored plan (reverse index order), and each step's undo takes
effect at most once, exactly when an applied answer is stored under its undo key. -/
theorem undo_in_reverse (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev) :
    (exec g X h).ulog <+: (exec g X h).pl ∧
      ∀ n, (exec g X h).ueff n ≤ 1 ∧ ((exec g X h).ueff n = 1 ↔ (exec g X h).uans n = true) := by
  have hi := (inv_exec g hg X hX h).u
  refine ⟨hi.pre, fun n => ?_⟩
  rw [(hi.ue n).2, (hi.ue n).1]
  split_ifs with hm <;> simp [hm]

/-- Law: at `compensated`, the undos that took effect are exactly the call steps whose effect happened, in reverse
order, none a wait step, each once. -/
theorem compensated_undoes_effects (g : Eng) (hg : Sound g) (X : Ctx) (hX : Ok X) (h : List Ev)
    (hc : (exec g X h).st = .compensated) :
    (exec g X h).ulog = ((List.range ((exec g X h).node + 1)).filter
      fun n => !X.wait n && decide ((exec g X h).eff n = 1)).reverse ∧
      ∀ n, (exec g X h).ueff n = if n ∈ (exec g X h).ulog then 1 else 0 := by
  have hi := inv_exec g hg X hX h
  have hp : (exec g X h).planned = true := by
    cases hq : (exec g X h).planned
    · exact absurd hc (hi.u.np hq).2.2.2.2.2
    · rfl
  refine ⟨?_, fun n => (hi.u.ue n).2⟩
  rw [prefix_full _ _ (pl_nodup X _ hi.u) hi.u.pre (hi.u.cmp hc), hi.u.ppl hp]
  unfold plan
  congr 1
  apply List.filter_congr
  intro n _
  simp only [hi.e.e2 n]
  congr 1
  generalize (exec g X h).ans n = o
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

def live : St → Bool
  | .done | .compensated | .terminated => false
  | _ => true

/-- Law (draft §5 item 19): `paused` is live; from `paused` only `terminate` frees the (flow, record) slot of
`FlowTrigger.one_live_run_per_record`. -/
theorem paused_is_live (g : Eng) (hg : Sound g) (X : Ctx) (s : RS) (hp : s.st = .paused) (e : Ev)
    (hl : live (step g X s e).st = false) : live .paused = true ∧ e = .terminate := by
  refine ⟨rfl, ?_⟩
  by_cases h1 : e = .resume
  · subst h1; simp [step, hp, live] at hl
  by_cases h2 : e = .terminate
  · exact h2
  by_cases h3 : e = .compensate
  · subst h3; simp [step, hp, stoppable, live] at hl
  have := (pause_vs_settle g hg X s hp e ⟨h1, h2, h3⟩).2
  rw [this] at hl; simp [live] at hl

/-! ## Witnesses and controls -/

/-- One call step. -/
def X1 : Ctx := ⟨1, fun _ => false, fun _ => .dur 4320, 5, 129600⟩
/-- A wait of 72 hours (4320 minutes), then a call. -/
def Xw : Ctx := ⟨2, fun n => n == 0, fun _ => .dur 4320, 5, 129600⟩
/-- A wait on an instant deadline (4320), then a call. -/
def Xi : Ctx := ⟨2, fun n => n == 0, fun _ => .inst (some 4320), 5, 129600⟩
/-- Two calls, a wait, a call. -/
def Xc : Ctx := ⟨4, fun n => n == 2, fun _ => .dur 4320, 5, 129600⟩

theorem ok_X1 : Ok X1 := ⟨fun _ _ h => by cases h; decide, by decide⟩
theorem ok_Xw : Ok Xw := ⟨fun _ _ h => by cases h; decide, by decide⟩
theorem ok_Xc : Ok Xc := ⟨fun _ _ h => by cases h; decide, by decide⟩

def pauseSend : List Ev := [.enter, .pause, .land 0 true, .resume, .resend, .land 0 true, .adv]

/-- Witness (L16): sent, paused, the operation refused (`run_not_running`, nothing stored), resumed, resent with the
same key: applied once, the run goes on to `done`. -/
theorem pause_send_resume_once :
    (exec z0 X1 (pauseSend.take 3)).eff 0 = 0 ∧ (exec z0 X1 (pauseSend.take 3)).ans 0 = none ∧
      (exec z0 X1 pauseSend).eff 0 = 1 ∧ (exec z0 X1 pauseSend).ans 0 = some true ∧
      (exec z0 X1 pauseSend).st = .done ∧ (exec z0 X1 pauseSend).log = [0, 0] := by
  decide

/-- Control (`keepRef`): the refusal stored as the key's answer: after `resume` the key replays it, the step is
never applied, the run cannot go on and ends `incident`. -/
theorem stored_refusal_loses_step :
    (exec { keepRef := true } X1 pauseSend).eff 0 = 0 ∧
      (exec { keepRef := true } X1 pauseSend).ans 0 = some false ∧
      (exec { keepRef := true } X1 pauseSend).node = 0 ∧
      (exec { keepRef := true } X1 (pauseSend ++ [.fail])).st = .incident := by
  decide

/-- Witness (item 17): paused at once, 5000 minutes pass (past the 4320 deadline), the record is approved: a wake and
the due poll while paused settle nothing; after `resume` the poll matches, past the deadline. -/
theorem resume_matches_past_deadline :
    ((exec z0 Xw [.enter, .pause, .tick 5000, .write true, .wake, .poll]).waits 0).map (·.st) = some .waiting ∧
      (exec z0 Xw [.enter, .pause, .tick 5000, .write true, .wake, .poll]).st = .paused ∧
      ((exec z0 Xw [.enter, .pause, .tick 5000, .write true, .wake, .poll, .resume, .poll]).waits 0).map (·.st)
        = some .matched := by
  decide

/-- Witness (item 17): resumed past the deadline, not approved: `timeout`, `incident`. -/
theorem resume_times_out :
    ((exec z0 Xw [.enter, .pause, .tick 5000, .resume, .poll]).waits 0).map (·.st) = some .timeout ∧
      (exec z0 Xw [.enter, .pause, .tick 5000, .resume, .poll]).st = .incident := by
  decide

/-- Witness (item 17, OWNER-2 A): the 72-hour wait paused at 10 h for 10 h keeps its end (4320); resumed, the poll
waits again at `min(deadline, now + P)`. -/
theorem resume_keeps_waiting :
    ((exec z0 Xw [.enter, .tick 600, .pause, .tick 600, .resume, .poll]).waits 0).map (·.dl) = some 4320 ∧
      ((exec z0 Xw [.enter, .tick 600, .pause, .tick 600, .resume, .poll]).waits 0).map (·.st) = some .waiting ∧
      (exec z0 Xw [.enter, .tick 600, .pause, .tick 600, .resume, .poll]).poll = some 1205 := by
  decide

/-- Witness (the `freeze` hook on): the duration wait's end moves by the paused 10 h (4920); an instant one does not. -/
theorem freeze_moves_duration_only :
    ((exec { freeze := true } Xw [.enter, .tick 600, .pause, .tick 600, .resume]).waits 0).map (·.dl) = some 4920 ∧
      ((exec { freeze := true } Xi [.enter, .tick 600, .pause, .tick 600, .resume]).waits 0).map (·.dl) = some 4320 := by
  decide

/-- Control (`cap` off): a freeze with no cap passes 90 days after entering; with the cap it stops at it. -/
theorem freeze_no_cap_passes_bound :
    ((exec { freeze := true, cap := false } Xw [.enter, .pause, .tick 200000, .resume]).waits 0).map (·.dl)
        = some 204320 ∧
      ((exec { freeze := true } Xw [.enter, .pause, .tick 200000, .resume]).waits 0).map (·.dl) = some 129600 := by
  decide

/-- Control (`stChk` off): the settle does not re-read the run: a wake while paused writes `matched`, a due poll past
the deadline writes `timeout` and turns `paused` into `incident`. -/
theorem settle_no_status_settles_paused :
    ((exec { stChk := false } Xw [.enter, .pause, .write true, .wake]).waits 0).map (·.st) = some .matched ∧
      (exec { stChk := false } Xw [.enter, .pause, .tick 5000, .poll]).st = .incident := by
  decide

/-- Control (`tok` off): a request in flight when `terminate` commits lands and applies its effect; z0 refuses it. -/
theorem no_token_pays_after_terminate :
    (exec { tok := false } X1 [.enter, .terminate, .land 0 true]).eff 0 = 1 ∧
      (exec z0 X1 [.enter, .terminate, .land 0 true]).eff 0 = 0 := by
  decide

def compEs : List Ev :=
  [.enter, .land 0 true, .adv, .enter, .land 0 true, .adv, .enter, .compensate, .mkplan, .undo, .uland 0, .undo,
   .uland 0, .fin]

/-- Witness: two calls applied, then a wait; `compensate` while waiting cancels the wait; the plan is [1, 0]; each
undo is a request under its own key, applied while `compensating`; the wait step is never undone. -/
theorem compensate_while_waiting :
    (exec z0 Xc compEs).ulog = [1, 0] ∧ (exec z0 Xc compEs).st = .compensated ∧
      (exec z0 Xc compEs).ueff 0 = 1 ∧ (exec z0 Xc compEs).ueff 1 = 1 ∧
      ((exec z0 Xc compEs).waits 2).map (·.st) = some .cancelled := by
  decide

/-- Witness (`undoing_quiet`, z0 18.2a): a wait registered (`waiting`, a poll due); `compensate` cancels it and clears
the poll, the run undoing; a `retry` then changes nothing. A run `incident` by a timed-out wait, not undoing, is still
re-entered by `retry`. -/
theorem compensate_quiets_a_live_wait :
    ((exec z0 Xw [.enter]).waits 0).map (·.st) = some .waiting ∧ (exec z0 Xw [.enter]).poll.isSome = true ∧
      (exec z0 Xw [.enter, .compensate]).undoing = true ∧
      ((exec z0 Xw [.enter, .compensate]).waits 0).map (·.st) = some .cancelled ∧
      (exec z0 Xw [.enter, .compensate]).poll = none ∧
      (exec z0 Xw [.enter, .compensate, .retry]).st = .compensating ∧
      (exec z0 Xw [.enter, .pause, .tick 5000, .resume, .poll]).st = .incident ∧
      (exec z0 Xw [.enter, .pause, .tick 5000, .resume, .poll, .retry]).st = .running := by
  decide

def resendEs : List Ev :=
  [.enter, .land 0 true, .adv, .enter, .compensate, .mkplan, .resend, .land 1 true, .mkplan, .undo, .uland 0, .undo,
   .uland 0, .fin, .land 0 true]

/-- Witness (no blind undo): step 1 sent with no answer when `compensate` commits; the plan cannot be built while it is
unknown; the driver resends it with the SAME key while `compensating`, it applies once, the plan is [1, 0], both are
undone; the first request, landing last, replays the stored answer. -/
theorem compensate_resends_unknown :
    (exec z0 Xc (resendEs.take 6)).planned = false ∧ (exec z0 Xc resendEs).eff 1 = 1 ∧
      (exec z0 Xc resendEs).pl = [1, 0] ∧ (exec z0 Xc resendEs).ulog = [1, 0] ∧
      (exec z0 Xc resendEs).st = .compensated := by
  decide

/-- Control (`settle1st` off, the plan built while a step is unknown): the step's request is refused once the plan is
built, so it is never applied and never undone, but the run ends `compensated` with a step it sent still unknown
(`plan_after_settled` fails). z0 builds no plan while it is unknown. -/
theorem blind_plan_leaves_unknown :
    (exec { settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).st = .compensated ∧
      (exec { settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).ans 0 = none ∧
      (exec { settle1st := false } X1 [.enter, .compensate, .mkplan]).planned = true ∧
      unk X1 (exec { settle1st := false } X1 [.enter, .compensate, .mkplan]) = true ∧
      (exec z0 X1 [.enter, .compensate, .mkplan]).planned = false := by
  decide

/-- Control (one token rule for both key kinds, `running` or `compensating`, with the plan built blind): a forward
request that lands after the plan applies and is never undone (`compensated_undoes_effects` fails). Each defence
alone stops it: with the split rule the request is refused; with the plan built only after the step is settled, the
effect is in the plan and undone. -/
theorem one_token_rule_pays_after_plan :
    (exec { split := false, settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).eff 0 = 1 ∧
      (exec { split := false, settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).ulog = [] ∧
      (exec { split := false, settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).st
        = .compensated ∧
      (exec { settle1st := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .fin]).eff 0 = 0 ∧
      (exec { split := false } X1 [.enter, .compensate, .mkplan, .land 0 true, .mkplan, .undo, .uland 0, .fin]).ulog
        = [0] := by
  decide

/-- Control (`rsOut` off, `resume` inserts no outbox row): the poll row delivered while paused ended, so after `resume`
nothing settles the wait: past its deadline it stays `waiting` and the run `running`; z0 settles `timeout`. -/
theorem resume_without_outbox_never_settles :
    ((exec { rsOut := false } Xw [.enter, .pause, .tick 5000, .poll, .resume, .poll, .tick 5000, .poll]).waits 0).map
        (·.st) = some .waiting ∧
      (exec { rsOut := false } Xw [.enter, .pause, .tick 5000, .poll, .resume, .poll, .tick 5000, .poll]).st
        = .running ∧
      ((exec z0 Xw [.enter, .pause, .tick 5000, .poll, .resume, .poll]).waits 0).map (·.st) = some .timeout := by
  decide

/-- Witness (L17): an instant already past at registration times out at once unless `until` is TRUE; an instant
beyond 90 days is capped at entered + 90 days; NULL (not an instant) is `incident` with no wait row. -/
theorem instant_deadline_rules :
    ((exec z0 ⟨2, fun n => n == 0, fun _ => .inst (some 5), 5, 129600⟩ [.tick 10, .enter]).waits 0).map (·.st)
        = some .timeout ∧
      (exec z0 ⟨2, fun n => n == 0, fun _ => .inst (some 5), 5, 129600⟩ [.tick 10, .enter]).st = .incident ∧
      ((exec z0 ⟨2, fun n => n == 0, fun _ => .inst (some 5), 5, 129600⟩ [.tick 10, .write true, .enter]).waits 0).map
        (·.st) = some .matched ∧
      ((exec z0 ⟨2, fun n => n == 0, fun _ => .inst (some 999999), 5, 129600⟩ [.enter]).waits 0).map (·.dl)
        = some 129600 ∧
      (exec z0 ⟨2, fun n => n == 0, fun _ => .inst none, 5, 129600⟩ [.enter]).st = .incident ∧
      (exec z0 ⟨2, fun n => n == 0, fun _ => .inst none, 5, 129600⟩ [.enter]).waits 0 = none := by
  decide

end Z0laws.FlowMoves2

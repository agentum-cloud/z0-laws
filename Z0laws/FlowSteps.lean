import Z0laws.Cond3

/-!
# FlowSteps: steps decided once in list order; `when` and `end` judged three-valued; a `wait` step (v4); values are terms (v5)

The rules: a reference to a step that did not run is undetermined, as a NULL in policy. v4: "One output, `outcome`:
`matched` or `timeout`"; "past the deadline, `outcome` is `timeout` and the run becomes `incident`". v5: "A flow step's values are terms of the one grammar ... A term that cannot be computed
(division by zero, NULL, a wrong type) is a run incident, as an uncomputable value already is. It is never a silent
default"; "determinism: no effect, and no clock but the run's instant".

A flow is a trigger and steps that "run one after another, top to bottom". `when`: "false skips the step; one that
cannot be computed makes the run an incident; the same condition tree as policy". `end`: "true stops the run, done". A
refused call, or
one still unknown at the end of the key window, makes the run `incident`, keeping the steps done.

Model. A condition (`Cnd`) is `Cond3`'s tree, the one judge of policy (`evC`, Kleene `all`/`any`), whose `$input.k`
reads the `k`-th reference of `refs`: a field of the run's input (`.input f`) or an output of a step (`.out j o`). Bind
(`bindR`): an input field is its value or empty; an output of a step that completed is its value or empty; an output of
a step that did not complete (skipped, not yet decided, or later in the list) cannot be computed (`Slot.one none`), so
every comparison with it is NULL and `all` with a FALSE conjunct is still FALSE. A step: its `when`, the references
its `parameters` and `requestBody` read (`vals`), its `end`. A `delay` step is a step whose call always answers. The data
a run meets (`Data`): the input, the outputs each call answers, whether a call answered (`ok`: false is refused, or
unknown at the end of the key window), the outcome of each wait (`wo`: matched or timeout, as `FlowWait` settles it),
and the instant each step reads as `now` (`inst i`, v5: stored once for the step when it is first decided, read by every later drive). v5: a
value (`Val`, a parameter or a member of the `requestBody`) is a term of Cond3's grammar (`Ex`: literals, NULL,
references, arithmetic; the built-ins of `Builtins` are such nodes) over its references, `now` among them (`Ref.now`);
its three values are Cond3's `evE` on the bound references with no store (`evV`). The NULL of the design is the value of
a reference to a step that did not complete, which Cond3 calls "cannot be computed"; an
empty field of a completed step is a value, empty, and is sent as NULL, as a bare reference to it is today. `body` is
every value's term computed, or none.
A `wait` step (`Step.wait`) completes when its wait matched, or when it timed out and its `expect` lists
`wait_timeout` (`Step.expect`); any other end is `incident` (`Why.wait`); its output `outcome` binds as a value (`outQ`)
once the step completed, and its output `code` (`codeO`) as empty on a match and `wait_timeout` on a timeout. `dec1` decides one step on the steps completed before it: `when` FALSE skips,
undetermined is `incident`; a value that cannot be computed is `incident` (v5; v1 to v4 said "a value reading a step
that did not complete"); a call that did not answer is `incident`; then `end` is judged with the step's own outputs: TRUE ends the run, FALSE goes on,
undetermined is `incident`. `runFrom` decides in order and stops at `ended` or `incident`.

Laws.
* `decided_in_order`: the decided indices are `0, ..., k-1`, `k ≤` the number of steps.
* `nothing_after_end`, `nothing_after_incident`: a step that ends the run, or makes it `incident`, is the last decision.
* `decision_binds_prefix`: every decision is `dec1` of its step on exactly the steps decided `done` BEFORE it in this
  run (`ranBefore`): a step reads no later step and no skipped step as run.
* `skipped_iff_when_false`: a decided step is skipped iff it has a `when` and Cond3 judges it FALSE.
* `undetermined_is_incident`: a `when` judged undetermined makes the step `incident`; a step completes (`done` or
  `ended`) only if its `when` is absent or TRUE, its values read completed steps only, its call answered, and its `end`
  is absent or decided (TRUE: `ended`, FALSE: `done`).
* `outcome_incident_iff`: the run's outcome is `incident` iff some decision is `incident`; otherwise `done`.
* `wait_timeout_is_incident` (v4, amended with "its `expect` does not list `wait_timeout`"): a wait step
  completes only when its wait matched; not skipped, its values bound, and not matched, it is `incident` (`Why.wait`).
  `wait_outcome_determined` (v4, the same hypothesis; any output but `code`): a wait step decided `done` binds its
  `outcome` for every later step as the value `matched`, never as "cannot be computed".
* `wait_timeout_expected_goes_on`: a wait whose `expect` lists `wait_timeout`
  and that timed out is decided `done` (no `end`), and every later step reads its `code` as `wait_timeout`; another end
  (`wo = none`: the record gone, the read refused) stays `incident`. `wait_matched_no_code`: a matched wait's `code`
  binds as empty, so `ne null` is FALSE and `eq null` TRUE on it.
* v5: `body_spec` (what a step sends is its terms' values; `none` exactly when one cannot be computed);
  `uncomputable_value_is_incident` (a decided step is `incident` for a value iff its `when` is absent or TRUE and one
  value cannot be computed: never a value replaced by a default); `value_reads_not_run_incident` (the v1 to v4 rule
  as a consequence: a flow term reading a step that did not complete before it cannot be computed, `evE_fails`);
  `step_reads_only` (determinism: a step's decision and body read only the input, the outputs of the steps
  completed before it, its own answer and its stored instant); `value_reads_no_store` (a flow term, `flowE`, reads no
  store and no record: no effect).
* v5, a run driven again: a drive is `run` over the instants it reads (`withInst`); a first drive that stopped
  before step `p` decided `d.take p`. `redrive_extends` (R1 closed: a later drive that keeps the stored instants of
  the steps already decided extends the first drive's decisions; an `end` read back keeps its first answer, whatever
  the later clock); `redrive_same_body` (a step read back sends the body it sent first); `when_kept_at_stored_instant`
  (a `when` judged TRUE at the stored instant, a wait registered, is never skipped by a later drive reading that
  instant, whatever the wait's answer has become). `dec1_inst`, `body_inst`: a step reads the instants at itself only.
Witnesses v5: `order_story` (`{"*": [$input.qty, $steps.p.price]}`: 21; the price step skipped: `incident`; a NULL
price is sent as NULL), `per_head_story` (300 over 3: 100 and `now + 86400`; over 0: `incident`).
Controls v5: `default_fallback_completes` (`dflt`: a division by zero sent as NULL and the run `done`; a reference to a
skipped step sent as NULL), `end_rejudged_flips` (R1: an `end` judged again at the drive's clock, as
`flow_driver.go:647` does today, ends at step 0 a run the first drive took past it), `wait_when_rejudged_pays` (a
wait's `when` judged again at each poll, `flow_driver.go:665` today, skips a timed-out approval and pays),
`body_rebound_differs` (values bound again at the drive's clock: another due date under one key),
`count_value_reads_store` (an aggregate in a value reads the store: why `flowE` excludes it).
Witnesses v4: `refund_wait` (50 skips the wait and pays; 150 approved pays once; 150 timed out is `incident`
and pays nothing), `outcome_read_after_wait`; with `expect`: `refund_wait_expect` (approved: the `eq null` step runs and the
`ne null` step is skipped; timed out: the reverse, the run `done`; the request gone: `incident`).
Control: `expect_ignored_breaks` (`wait_timeout_is_incident` without its `expect` hypothesis is false on
`refund_wait_expect`'s timeout).
Witnesses: `refund_50` (give done, wait, look and expire skipped: `expire.when` is `all` of FALSE and an
undetermined `look.status`, so FALSE), `refund_150_pending` (wait, look, expire done), `refund_150_approved` (expire
skipped), `votes_short_end` (`evaluate` answers deny, `end` TRUE: the run ends `done`, no `incident`),
`undetermined_when_incident` (a `when` reading only a skipped step).
Controls: `two_valued_skips_expire` (undetermined read as FALSE: a definition whose `look` is mistakenly guarded skips
`expire` and ends `done` with nothing expired and nothing paid, where z0 stops `incident`; the same reading agrees with
z0 on `refund_50`, so the control turns on the undetermined case only); `not_run_error_breaks_refund_50` (the old rule
`step_not_run`: any reference to a step that did not complete is a run error, makes the example's own refund of 50
`incident`).

What it does NOT say. The data are arbitrary (`Data`), so nothing about which branch a record takes; `wo` is given, the
wait itself (registration, wake, settle, deadline) is `FlowWait`; `wo` at a step that is not a wait is assumed `none`
(the engine writes an outcome for waits only). The call's
authority (`FlowAuthority`), its key and resends (`Flow`, `FlowTry`), the moves on an `incident` run (`FlowMoves`).
A call's answer and its `expect` (a code, or a row: which refusal answers the call) are `FlowExpect`, which
gives this run the `ok` and `out` of a call (`FlowExpect.lift`).
That a reference names a declared output (`unknown_path`: the save check; the model binds `code` on every
wait, the save check refuses it on a wait without `expect`). The save check that references point to
earlier steps: forward references are not refused here, they bind as undetermined (`decision_binds_prefix`). A run
resumed after a crash: `run` is one pass; v5 models the drives as runs over the instants each reads (`withInst`), with
the data (each call's answer) the same for every drive; the step rows themselves are the world's. v5: the types of values (the
save check); the values as text (Cond3's values are `ℚ`; `Builtins` proves the text functions); which instant a step
stores (`inst` is any instant fixed for the step: the Go-must list chooses it); a `when` judged at another instant
than the step's values (the model reads one instant per step); a wait whose `vals` (its record id) are NULL completes
here, where the Go refuses it (`register`), as `each.parameters` does.

The world the Go must make true (each a test): Bind gives an output of a step that did not complete the "cannot be
computed" value, never `step_not_run` and never NULL-as-empty (`eq null` on it is undetermined, not TRUE); a step's
`when` and `end` are judged by core's three-valued judge; the engine decides steps in list order, one step row per
decision, binds a step's conditions on the steps completed before it, judges `end` with the step's own outputs, and
writes `incident` for an undetermined `when`, an undetermined `end`, a value that reads a step that did not complete,
and a refused call (or one unknown at the end of the key window); a wait step's row is `incident` (`wait_timeout`) on
a timeout and `done` with `outcome = matched` on a match; `$steps.<wait>.outcome` binds to that stored value in the
model, but `outcome` is not a declared output in the Go yet (a wait takes no `outputs`, so the save check answers
`unknown_path` for it; declaring it is a feature for later). With `expect`,
a wait whose `expect` lists `wait_timeout` keeps a timed-out row failed with `code = wait_timeout` and the run goes on
(a deadline already past at registration included); `$steps.<wait>.code` binds to that code, and to NULL on a match;
`wait_record_gone` and `wait_read_refused` stay incidents under `expect`; the save check takes `wait_timeout` only in a
wait's `expect` (`bad_code` otherwise) and declares `code` only with `expect` (`unknown_path` otherwise).
v5: the driver computes a step's values as terms of the one grammar on the step's reading, and a value that
cannot be computed makes the run `incident` (`value`) with nothing sent and no default; the save check refuses in a
flow value every node `flowE` excludes (a record field, an aggregate, `exists`, `values`, `path`); `now` in a value, a
`when` and an `end` is the step's stored instant, chosen once before the step's `when` and read by every later
drive (the `end` read back, the wait polled, every send under the step's key), never the drive's clock.
-/

namespace Z0laws.FlowSteps

open Z0laws.Cond3

/-- A reference: a field of the run's input (`$input.f`), output `o` of step `j` (`$steps.j.o`), or `now` (v5). -/
inductive Ref | input (f : ℕ) | out (j o : ℕ) | now
  deriving DecidableEq

/-- A condition of a flow: Cond3's tree; its `$input.k` is `refs[k]`. -/
structure Cnd where
  refs : List Ref
  c : Cond ℕ ℕ

/-- A value of a step (v5): one parameter or one member of the `requestBody`, a term of Cond3's grammar
(`Ex`); its `$input.k` is `refs[k]`. A bare reference is the term `.inp 0` on one reference (`rv`). -/
structure Val where
  refs : List Ref
  e : Ex ℕ ℕ

/-- A step: its `when`, its values, its `end`, whether it is a `wait` (else a call or a `delay`), and whether its
`expect` lists `wait_timeout` (the save check takes no other code on a wait and no `expect` on a delay, so
`expect` is read on a wait only). -/
structure Step where
  when? : Option Cnd
  vals : List Val
  end? : Option Cnd
  wait : Bool
  expect : Bool

/-- The data a run meets: the input, each call's outputs, whether each call answered, the outcome of each wait
(`wo i`: `some true` matched, `some false` timed out; `none` at a wait is any other end, `wait_record_gone` or
`wait_read_refused`; `none` at a step that is not a wait), and the instant step `i` reads as `now` (`inst i`: one
instant per step, stored once, the same on every send of the step; v5). -/
structure Data where
  inp : ℕ → Option ℚ
  out : ℕ → ℕ → Option ℚ
  ok : ℕ → Bool
  wo : ℕ → Option Bool
  inst : ℕ → ℚ

/-- A wait's output `outcome`: 1 `matched`, 0 `timeout`. -/
def outQ (b : Bool) : ℚ := if b then 1 else 0

/-- The output `code` of a step (a wait that lists `expect` declares it), and the value `wait_timeout`. -/
def codeO : ℕ := 1
def timeoutQ : ℚ := 1

/-- Bind at instant `t`: a step that did not complete gives the value that cannot be computed; a wait that completed
gives its `outcome`, always a value, and its `code`: empty (NULL) when it matched, `wait_timeout` when it timed out;
`now` gives `t`. -/
def bindT (D : Data) (t : ℚ) (ran : ℕ → Bool) : Ref → Slot
  | .input f => .one (some (D.inp f))
  | .out j o =>
    if ran j then .one (some (match D.wo j with
      | some b => if o = codeO then (if b then none else some timeoutQ) else some (outQ b)
      | none => D.out j o)) else .one none
  | .now => .one (some (some t))

/-- Bind for step `i`: `now` is the step's stored instant. -/
def bindR (D : Data) (i : ℕ) (ran : ℕ → Bool) : Ref → Slot := bindT D (D.inst i) ran

def r0 : Rec ℕ := ⟨fun _ => none, fun _ => none⟩

/-- Cond3's judge on the bound references: `some true`, `some false`, or undetermined (`none`). -/
def holds3 (D : Data) (i : ℕ) (ran : ℕ → Bool) (k : Cnd) : Option Bool :=
  evC (k.refs.map (bindR D i ran)) (fun _ => []) r0 r0 k.c

/-- A value's three values at instant `t` (Cond3's `evE`): computed, empty (NULL), or cannot be computed (`none`). The
store is empty: a flow value reads no record (`flowE`). -/
def evAt (D : Data) (t : ℚ) (ran : ℕ → Bool) (v : Val) : Option (Option ℚ) :=
  evE (v.refs.map (bindT D t ran)) (fun _ => []) r0 r0 v.e

/-- A value of step `i`, at the step's instant. -/
def evV (D : Data) (i : ℕ) (ran : ℕ → Bool) (v : Val) : Option (Option ℚ) := evAt D (D.inst i) ran v

/-- `mapM` in `Option`, written out: `none` as soon as one is `none`. -/
def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => (f a).bind fun b => (mapO f as).map (b :: ·)

inductive Why | when_ | value | call | end_ | wait
  deriving DecidableEq

inductive Dec | skipped | done | ended | incident (w : Why)
  deriving DecidableEq

/-- Switches for the controls; z0 is all off. `two`: undetermined read as FALSE. `strict`: a reference to a step that
did not complete is a run error (the old `step_not_run`). `dflt` (v5): a value that cannot be computed is sent as a
default, NULL, instead of making the run `incident`. -/
structure Mode where
  two : Bool := false
  strict : Bool := false
  dflt : Bool := false

def z0 : Mode := {}

/-- What is sent of one value: its three values; under `dflt`, one that cannot be computed becomes NULL. -/
def sendV (g : Mode) (D : Data) (i : ℕ) (ran : ℕ → Bool) (v : Val) : Option (Option ℚ) :=
  if g.dflt then some ((evV D i ran v).getD none) else evV D i ran v

/-- The values a step sends (its parameters and `requestBody`), or `none`: one cannot be computed. -/
def body (g : Mode) (D : Data) (i : ℕ) (ran : ℕ → Bool) (vs : List Val) : Option (List (Option ℚ)) :=
  mapO (sendV g D i ran) vs

def refsRan (ran : ℕ → Bool) (k : Cnd) : Bool :=
  k.refs.all fun | .out j _ => ran j | _ => true

def judgeM (g : Mode) (D : Data) (i : ℕ) (ran : ℕ → Bool) (k : Cnd) : Option Bool :=
  if g.strict && !refsRan ran k then none
  else if g.two then some ((holds3 D i ran k).getD false) else holds3 D i ran k

def upd (ran : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun j => if j = i then true else ran j

/-- The step's own result: a call that answered, a wait that matched, a wait that timed out and expects
`wait_timeout`: `none`; else why not (`call`; `wait`, a timeout not expected or another end). -/
def answered (D : Data) (i : ℕ) (s : Step) : Option Why :=
  if s.wait then (if D.wo i = some true ∨ (s.expect = true ∧ D.wo i = some false) then none else some .wait)
  else if D.ok i then none else some .call

/-- After a `when` that does not skip: the values (v5: every term computed, or `incident`), the call or the wait,
then `end` with the step's own outputs. -/
def tail1 (g : Mode) (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) : Dec :=
  match body g D i ran s.vals with
  | none => .incident .value
  | some _ => match answered D i s with
    | some w => .incident w
    | none => match s.end?.map (judgeM g D i (upd ran i)) with
      | some none => .incident .end_
      | some (some true) => .ended
      | _ => .done

/-- One step, on the steps completed before it (`ran`). -/
def dec1 (g : Mode) (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) : Dec :=
  match s.when?.map (judgeM g D i ran) with
  | some none => .incident .when_
  | some (some false) => .skipped
  | _ => tail1 g D i s ran

def stops : Dec → Bool
  | .ended | .incident _ => true
  | _ => false

def runFrom (g : Mode) (D : Data) : ℕ → List Step → (ℕ → Bool) → List (ℕ × Dec)
  | _, [], _ => []
  | i, s :: rest, ran =>
    if stops (dec1 g D i s ran) then [(i, dec1 g D i s ran)]
    else (i, dec1 g D i s ran) :: runFrom g D (i + 1) rest (if dec1 g D i s ran = .done then upd ran i else ran)

def runG (g : Mode) (d : List Step) (D : Data) : List (ℕ × Dec) := runFrom g D 0 d fun _ => false

abbrev run := runG z0

/-- Step `j` completed before step `i` in the run `R`. -/
def ranBefore (R : List (ℕ × Dec)) (i j : ℕ) : Bool := decide (j < i ∧ (j, Dec.done) ∈ R)

inductive Outcome | done | incident
  deriving DecidableEq

def outcome (R : List (ℕ × Dec)) : Outcome :=
  if R.any (fun x => match x.2 with | .incident _ => true | _ => false) then .incident else .done

/-! ## Order -/

theorem runFrom_indices (g : Mode) (D : Data) :
    ∀ (rest : List Step) (i : ℕ) (ran : ℕ → Bool), ∃ k ≤ rest.length,
      (runFrom g D i rest ran).map Prod.fst = List.range' i k
  | [], i, _ => ⟨0, by simp [runFrom]⟩
  | s :: rest, i, ran => by
    simp only [runFrom]
    split
    · exact ⟨1, by simp⟩
    · obtain ⟨k, hk, h⟩ := runFrom_indices g D rest (i + 1)
        (if dec1 g D i s ran = .done then upd ran i else ran)
      exact ⟨k + 1, by simp; omega, by simp [h, List.range'_succ]⟩

/-- Law: steps are decided once each, in list order: the decided indices are `0, ..., k-1`. -/
theorem decided_in_order (d : List Step) (D : Data) :
    ∃ k ≤ d.length, (run d D).map Prod.fst = List.range k := by
  obtain ⟨k, hk, h⟩ := runFrom_indices z0 D d 0 fun _ => false
  exact ⟨k, hk, by simpa [runG, List.range_eq_range'] using h⟩

theorem runFrom_ge (g : Mode) (D : Data) (rest : List Step) (i : ℕ) (ran : ℕ → Bool) (x : ℕ × Dec)
    (hx : x ∈ runFrom g D i rest ran) : i ≤ x.1 := by
  obtain ⟨k, -, h⟩ := runFrom_indices g D rest i ran
  have : x.1 ∈ List.range' i k := h ▸ List.mem_map_of_mem hx
  simp [List.mem_range'] at this; omega

theorem runFrom_stop_last (g : Mode) (D : Data) :
    ∀ (rest : List Step) (i : ℕ) (ran : ℕ → Bool) (l₁ l₂ : List (ℕ × Dec)) (x : ℕ × Dec),
      runFrom g D i rest ran = l₁ ++ x :: l₂ → stops x.2 = true → l₂ = []
  | [], _, _, l₁, l₂, x, h, _ => by simp [runFrom] at h
  | s :: rest, i, ran, l₁, l₂, x, h, hx => by
    simp only [runFrom] at h
    split at h
    · rcases l₁ with _ | ⟨a, l₁⟩
      · exact (List.cons.inj h).2.symm
      · simp at h
    · rename_i hs
      rcases l₁ with _ | ⟨a, l₁⟩
      · simp at h; rw [← h.1] at hx; simp [hs] at hx
      · simp at h
        exact runFrom_stop_last g D rest (i + 1) _ l₁ l₂ x h.2 hx

theorem last_of_stop {R : List (ℕ × Dec)} (hR : ∀ l₁ l₂ x, R = l₁ ++ x :: l₂ → stops x.2 = true → l₂ = [])
    {y : ℕ × Dec} (h : y ∈ R) (hy : stops y.2 = true) : R.getLast? = some y := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h
  rw [hl, hR l₁ l₂ y hl hy]; simp

/-- Law: nothing after an `end`: a step that ends the run is the last decision. -/
theorem nothing_after_end (d : List Step) (D : Data) (i : ℕ) (h : (i, Dec.ended) ∈ run d D) :
    (run d D).getLast? = some (i, .ended) :=
  last_of_stop (fun l₁ l₂ x hl hx => runFrom_stop_last z0 D d 0 _ l₁ l₂ x hl hx) h rfl

/-- Law: nothing after an `incident`: the step that made the run `incident` is the last decision. -/
theorem nothing_after_incident (d : List Step) (D : Data) (i : ℕ) (w : Why) (h : (i, Dec.incident w) ∈ run d D) :
    (run d D).getLast? = some (i, .incident w) :=
  last_of_stop (fun l₁ l₂ x hl hx => runFrom_stop_last z0 D d 0 _ l₁ l₂ x hl hx) h rfl

/-! ## Each decision binds the steps completed before it -/

theorem runFrom_prefix (g : Mode) (D : Data) (d : List Step) :
    ∀ (rest : List Step) (i : ℕ) (ran : ℕ → Bool) (P : List (ℕ × Dec)), d.drop i = rest →
      (∀ x ∈ P, x.1 < i) → (∀ j, ran j = true ↔ (j, Dec.done) ∈ P) →
      ∀ x ∈ runFrom g D i rest ran, ∃ s, d[x.1]? = some s ∧
        x.2 = dec1 g D x.1 s (ranBefore (P ++ runFrom g D i rest ran) x.1)
  | [], _, _, _, _, _, _, x, hx => by simp [runFrom] at hx
  | s :: rest, i, ran, P, hd, hP, hran, x, hx => by
    have hs : d[i]? = some s := by
      have := congrArg (·[0]?) hd; simpa [List.getElem?_drop] using this
    have hrest : d.drop (i + 1) = rest := by rw [← List.drop_drop, hd]; rfl
    have hge := fun y hy => runFrom_ge g D (s :: rest) i ran y hy
    have hb : ranBefore (P ++ runFrom g D i (s :: rest) ran) i = ran := by
      funext j
      rw [ranBefore, Bool.eq_iff_iff, decide_eq_true_iff, hran, List.mem_append]
      constructor
      · rintro ⟨hj, h | h⟩
        · exact h
        · have := hge _ h; simp at this; omega
      · intro h; exact ⟨hP _ h, Or.inl h⟩
    have hri : ran i = false := by
      cases h : ran i
      · rfl
      · have := hP _ ((hran i).1 h); simp at this
    by_cases hst : stops (dec1 g D i s ran) = true
    · have hR : runFrom g D i (s :: rest) ran = [(i, dec1 g D i s ran)] := by simp [runFrom, hst]
      rw [hR] at hx; simp at hx; subst hx
      exact ⟨s, hs, by show dec1 g D i s ran = _; rw [hb]⟩
    · have hR : runFrom g D i (s :: rest) ran = (i, dec1 g D i s ran) ::
          runFrom g D (i + 1) rest (if dec1 g D i s ran = .done then upd ran i else ran) := by
        simp [runFrom, hst]
      rw [hR] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨s, hs, by show dec1 g D i s ran = _; rw [hb]⟩
      · have hran' : ∀ j, (if dec1 g D i s ran = .done then upd ran i else ran) j = true ↔
            (j, Dec.done) ∈ P ++ [(i, dec1 g D i s ran)] := by
          intro j
          by_cases hj : j = i
          · subst hj
            have hi : (j, Dec.done) ∉ P := fun h => by rw [← hran] at h; simp [hri] at h
            by_cases hdn : dec1 g D j s ran = .done
            · simp [hdn, upd]
            · simp [hdn, hri, hi, Ne.symm hdn]
          · by_cases hdn : dec1 g D i s ran = .done <;> simp [hdn, upd, hj, hran j]
        obtain ⟨s', hs', he⟩ := runFrom_prefix g D d rest (i + 1) _ (P ++ [(i, dec1 g D i s ran)]) hrest
          (fun y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact Nat.lt_succ_of_lt (hP y hy)
            · simp at hy; subst hy; simp) hran' x hx
        refine ⟨s', hs', ?_⟩
        rw [he, hR, List.append_assoc, List.singleton_append]

/-- Law: every decision of a run is `dec1` of its step on exactly the steps decided `done` before it in that run. -/
theorem decision_binds_prefix (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ x.2 = dec1 z0 D x.1 s (ranBefore (run d D) x.1) := by
  have := runFrom_prefix z0 D d d 0 (fun _ => false) [] rfl (by simp) (by simp) x hx
  simpa [runG] using this

theorem judgeM_z0 (D : Data) (i : ℕ) (ran : ℕ → Bool) (k : Cnd) : judgeM z0 D i ran k = holds3 D i ran k := by
  simp [judgeM, z0]

theorem sendV_z0 (D : Data) (i : ℕ) (ran : ℕ → Bool) (v : Val) : sendV z0 D i ran v = evV D i ran v := by
  simp [sendV, z0]

theorem tail1_not (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) :
    tail1 z0 D i s ran ≠ .skipped ∧ tail1 z0 D i s ran ≠ .incident .when_ := by
  have ha : answered D i s ≠ some .when_ := by unfold answered; split_ifs <;> simp
  unfold tail1
  rcases hb : body z0 D i ran s.vals with _ | vs
  · simp
  · rcases h : answered D i s with _ | w
    · simp only
      split <;> simp
    · rw [h] at ha
      exact ⟨by simp, by simpa using ha⟩

theorem tail1_complete (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool)
    (h : tail1 z0 D i s ran = .done ∨ tail1 z0 D i s ran = .ended) :
    (body z0 D i ran s.vals).isSome = true ∧ answered D i s = none ∧
      ∀ k, s.end? = some k → holds3 D i (upd ran i) k = some (decide (tail1 z0 D i s ran = .ended)) := by
  unfold tail1 at h ⊢
  rcases hb : body z0 D i ran s.vals with _ | vs <;> simp [hb] at h ⊢
  rcases ha : answered D i s with _ | w <;> simp [ha] at h ⊢
  rcases he : s.end? with _ | k
  · simp
  · rcases hk : holds3 D i (upd ran i) k with _ | _ | _ <;> simp_all [judgeM_z0]

/-- `tail1` makes the step `incident` for a value exactly when a value cannot be computed. -/
theorem tail1_value (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) :
    tail1 z0 D i s ran = .incident .value ↔ body z0 D i ran s.vals = none := by
  have ha : answered D i s ≠ some .value := by unfold answered; split_ifs <;> simp
  unfold tail1
  rcases hb : body z0 D i ran s.vals with _ | vs
  · simp
  · rcases h : answered D i s with _ | w
    · simp only
      split <;> simp
    · rw [h] at ha
      simpa using ha

theorem dec1_cases (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) :
    (s.when? = none ∧ dec1 z0 D i s ran = tail1 z0 D i s ran) ∨
    (∃ k, s.when? = some k ∧ holds3 D i ran k = none ∧ dec1 z0 D i s ran = .incident .when_) ∨
    (∃ k, s.when? = some k ∧ holds3 D i ran k = some false ∧ dec1 z0 D i s ran = .skipped) ∨
    (∃ k, s.when? = some k ∧ holds3 D i ran k = some true ∧ dec1 z0 D i s ran = tail1 z0 D i s ran) := by
  unfold dec1
  rcases hw : s.when? with _ | k
  · simp
  · rcases hj : holds3 D i ran k with _ | _ | _ <;> simp [judgeM_z0, hj]

/-- Law: a decided step is skipped iff it has a `when` and Cond3 judges it FALSE on the steps completed before it. -/
theorem skipped_iff_when_false (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧
      (x.2 = .skipped ↔ ∃ k, s.when? = some k ∧ holds3 D x.1 (ranBefore (run d D) x.1) k = some false) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  refine ⟨s, hs, ?_⟩
  rw [he]
  have hn := tail1_not D x.1 s (ranBefore (run d D) x.1)
  rcases dec1_cases D x.1 s (ranBefore (run d D) x.1) with ⟨hw, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩
  · simp [hw, h, hn.1]
  all_goals simp [hw, hj, h, hn.1]

/-- Law: an undetermined `when` makes the step `incident`; a step completes only on determined conditions: its `when`
absent or TRUE, every value computed (v5: `body` is `some`; `body_spec` says each is its term's value), its call
answered, and its `end` absent or FALSE (`done`) or TRUE (`ended`). -/
theorem undetermined_is_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧
      (∀ k, s.when? = some k → holds3 D x.1 (ranBefore (run d D) x.1) k = none → x.2 = .incident .when_) ∧
      (x.2 = .done ∨ x.2 = .ended →
        (∀ k, s.when? = some k → holds3 D x.1 (ranBefore (run d D) x.1) k = some true) ∧
        (body z0 D x.1 (ranBefore (run d D) x.1) s.vals).isSome = true ∧ answered D x.1 s = none ∧
        (∀ k, s.end? = some k →
          holds3 D x.1 (upd (ranBefore (run d D) x.1) x.1) k = some (decide (x.2 = .ended)))) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  refine ⟨s, hs, ?_⟩
  rw [he]
  generalize ranBefore (run d D) x.1 = ran
  rcases dec1_cases D x.1 s ran with ⟨hw, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩
  · rw [h]; exact ⟨by simp [hw], fun hc => ⟨by simp [hw], tail1_complete D x.1 s ran hc⟩⟩
  · rw [h]; exact ⟨fun _ _ _ => rfl, fun hc => by simp at hc⟩
  · rw [h]; exact ⟨by simp [hw, hj], fun hc => by simp at hc⟩
  · rw [h]; exact ⟨by simp [hw, hj], fun hc => ⟨by simp [hw, hj], tail1_complete D x.1 s ran hc⟩⟩

/-- Law: the run's outcome is `incident` iff some decision is `incident`. -/
theorem outcome_incident_iff (d : List Step) (D : Data) :
    outcome (run d D) = .incident ↔ ∃ i w, (i, Dec.incident w) ∈ run d D := by
  unfold outcome
  constructor
  · intro h; split_ifs at h with ha
    obtain ⟨⟨i, x⟩, hm, hx⟩ := List.any_eq_true.1 ha
    cases x <;> simp at hx
    exact ⟨i, _, hm⟩
  · rintro ⟨i, w, hm⟩
    have ha : (run d D).any (fun x => match x.2 with | .incident _ => true | _ => false) = true :=
      List.any_eq_true.2 ⟨_, hm, rfl⟩
    simp [ha]

/-! ## Values are terms (v5) -/

theorem mapO_spec {α β : Type} (f : α → Option β) :
    ∀ (as : List α) (bs : List β), mapO f as = some bs ↔ List.Forall₂ (fun a b => f a = some b) as bs
  | [], bs => by cases bs <;> simp [mapO]
  | a :: as, [] => by
      refine iff_of_false ?_ (by rintro ⟨⟩)
      simp only [mapO]
      rcases f a with _ | b <;> rcases mapO f as with _ | l <;> simp
  | a :: as, b :: bs => by
      rw [List.forall₂_cons, ← mapO_spec f as bs]
      simp only [mapO]
      rcases f a with _ | b' <;> simp
      rcases mapO f as with _ | l <;> simp
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem mapO_none {α β : Type} (f : α → Option β) :
    ∀ as : List α, mapO f as = none ↔ ∃ a ∈ as, f a = none
  | [] => by simp [mapO]
  | a :: as => by
      have ih := mapO_none f as
      simp only [mapO, List.mem_cons, exists_eq_or_imp]
      rcases f a with _ | b
      · simp
      · simp only [Option.bind_some, Option.map_eq_none_iff, reduceCtorEq, false_or]; exact ih

theorem body_z0 (D : Data) (i : ℕ) (ran : ℕ → Bool) (vs : List Val) :
    body z0 D i ran vs = mapO (evV D i ran) vs := by
  have : sendV z0 D i ran = evV D i ran := funext (sendV_z0 D i ran)
  simp only [body, this]

/-- Law (v5): what a step sends is its terms' values. `body` is `some qs` exactly when every value `v` computes to the
matching `q` (a value, or NULL, which is sent as NULL); it is `none` exactly when some value cannot be computed. -/
theorem body_spec (D : Data) (i : ℕ) (ran : ℕ → Bool) (vs : List Val) :
    (∀ qs, body z0 D i ran vs = some qs ↔ List.Forall₂ (fun v q => evV D i ran v = some q) vs qs) ∧
    (body z0 D i ran vs = none ↔ ∃ v ∈ vs, evV D i ran v = none) := by
  rw [body_z0]; exact ⟨mapO_spec _ vs, mapO_none _ vs⟩

/-- Law (v5): "a term that cannot be computed is a run incident, never a silent default". A decided step is
`incident` for a value exactly when its `when` is absent or TRUE and one of its values cannot be computed (a division
by zero, a reference to a step that did not complete, any failure of Cond3's grammar). So a step never sends a body
with a value replaced, and, by `nothing_after_incident`, no later step is decided. -/
theorem uncomputable_value_is_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧
      (x.2 = .incident .value ↔
        (∀ k, s.when? = some k → holds3 D x.1 (ranBefore (run d D) x.1) k = some true) ∧
        ∃ v ∈ s.vals, evV D x.1 (ranBefore (run d D) x.1) v = none) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  refine ⟨s, hs, ?_⟩
  rw [he]
  generalize ranBefore (run d D) x.1 = ran
  have hb := (body_spec D x.1 ran s.vals).2
  rcases dec1_cases D x.1 s ran with ⟨hw, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩
  · rw [h, tail1_value, hb]; simp [hw]
  · rw [h]; simp [hw, hj]
  · rw [h]; simp [hw, hj]
  · rw [h, tail1_value, hb]; simp [hw, hj]

/-- A term of a flow value: literals, NULL, `$input.k` and arithmetic. No record field (a flow has no record judged)
and no aggregate, `exists`, `values` or `path` (a flow value reads no store); the save check refuses the rest. The
built-ins of `Builtins` are such nodes too: a failure in an argument fails (`Builtins.fails_propagate`). -/
def flowE : Ex ℕ ℕ → Bool
  | .lit _ => true
  | .null => true
  | .inp _ => true
  | .ar _ a b => flowE a && flowE b
  | _ => false

/-- The term reads `$input.k`. -/
def readsI (k : ℕ) : Ex ℕ ℕ → Bool
  | .inp i => i == k
  | .ar _ a b => readsI k a || readsI k b
  | _ => false

theorem evE_fails (env : Env) (db : DB ℕ ℕ) (o r : Rec ℕ) (k : ℕ) (hk : env.get k = none) :
    ∀ e : Ex ℕ ℕ, flowE e = true → readsI k e = true → evE env db o r e = none
  | .inp i, _, hr => by
      simp [readsI] at hr; subst hr; simp [evE, hk]
  | .ar op a b, hf, hr => by
      simp only [flowE, Bool.and_eq_true] at hf
      simp only [readsI, Bool.or_eq_true] at hr
      rcases hr with ha | hb
      · simp [evE, evE_fails env db o r k hk a hf.1 ha, arE]
      · rw [evE, evE_fails env db o r k hk b hf.2 hb]
        rcases evE env db o r a with _ | x <;> rfl
  | .lit _, _, hr => by simp [readsI] at hr
  | .null, _, hr => by simp [readsI] at hr
  | .col _, hf, _ => by simp [flowE] at hf
  | .outer _, hf, _ => by simp [flowE] at hf
  | .ag _ _ _ _, hf, _ => by simp [flowE] at hf

/-- Law (v5, the old `valsOk` rule as a consequence): a value whose term reads a step that did not complete before it
(skipped, not yet decided, or later in the list) cannot be computed, so the step is `incident` for the value whenever
its `when` is absent or TRUE. -/
theorem value_reads_not_run_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ ∀ v ∈ s.vals, ∀ k j o, flowE v.e = true → readsI k v.e = true →
      v.refs[k]? = some (.out j o) → ranBefore (run d D) x.1 j = false →
      (∀ c, s.when? = some c → holds3 D x.1 (ranBefore (run d D) x.1) c = some true) → x.2 = .incident .value := by
  obtain ⟨s, hs, h⟩ := uncomputable_value_is_incident d D x hx
  refine ⟨s, hs, fun v hv k j o hf hr hk hj hw => h.2 ⟨hw, v, hv, ?_⟩⟩
  apply evE_fails _ _ _ _ k _ v.e hf hr
  simp [Env.get, Env.getS, List.getElem?_map, hk, bindT, hj, Slot.val]

theorem bindT_congr (D D' : Data) (t : ℚ) (ran : ℕ → Bool) (hin : D.inp = D'.inp)
    (hout : ∀ j, ran j = true → D.out j = D'.out j ∧ D.wo j = D'.wo j) : bindT D t ran = bindT D' t ran := by
  funext r
  cases r with
  | input f => simp [bindT, hin]
  | out j o =>
      by_cases h : ran j = true
      · simp [bindT, h, (hout j h).1, (hout j h).2]
      · simp [bindT, h]
  | now => rfl

/-- Law (v5, determinism: no effect, no clock but the step's instant): a step's decision and the body it sends
read only the run's input, the outputs of the steps completed before it, its own answer (`ok`, `wo` and its outputs,
which its `end` reads) and its stored instant `inst i`. Two runs that agree on these decide the step alike and send the
same values, whatever the outputs of the steps that did not complete and the instants of the other steps. -/
theorem step_reads_only (D D' : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) (hin : D.inp = D'.inp)
    (hout : ∀ j, (ran j = true ∨ j = i) → D.out j = D'.out j ∧ D.wo j = D'.wo j) (hok : D.ok i = D'.ok i)
    (hat : D.inst i = D'.inst i) :
    dec1 z0 D i s ran = dec1 z0 D' i s ran ∧ body z0 D i ran s.vals = body z0 D' i ran s.vals := by
  have h1 : bindR D i ran = bindR D' i ran := by
    simp only [bindR, hat]; exact bindT_congr D D' _ ran hin fun j h => hout j (Or.inl h)
  have h2 : bindR D i (upd ran i) = bindR D' i (upd ran i) := by
    simp only [bindR, hat]
    refine bindT_congr D D' _ _ hin fun j h => hout j ?_
    by_cases hj : j = i
    · exact Or.inr hj
    · simp [upd, hj] at h; exact Or.inl h
  have hb : body z0 D i ran s.vals = body z0 D' i ran s.vals := by
    have hv : evV D i ran = evV D' i ran := by
      funext v; unfold evV evAt
      rw [show bindT D (D.inst i) ran = bindT D' (D'.inst i) ran from h1]
    rw [body_z0, body_z0, hv]
  have ha : answered D i s = answered D' i s := by
    simp [answered, hok, (hout i (Or.inr rfl)).2]
  have hj : judgeM z0 D i ran = judgeM z0 D' i ran := by
    funext k; simp only [judgeM_z0, holds3, h1]
  have hj' : judgeM z0 D i (upd ran i) = judgeM z0 D' i (upd ran i) := by
    funext k; simp only [judgeM_z0, holds3, h2]
  refine ⟨?_, hb⟩
  have ht : tail1 z0 D i s ran = tail1 z0 D' i s ran := by
    unfold tail1; rw [hb, ha, hj']
  unfold dec1; rw [hj, ht]

/-- Law (v5): a value's term reads no store and no record: a flow term gives the same three values whatever the store
and the records, so evaluating it has no effect and no read. The control is `count_value_reads_store`. -/
theorem value_reads_no_store (env : Env) (db db' : DB ℕ ℕ) (o o' r r' : Rec ℕ) :
    ∀ e : Ex ℕ ℕ, flowE e = true → evE env db o r e = evE env db' o' r' e
  | .lit _, _ => by simp [evE]
  | .null, _ => by simp [evE]
  | .inp _, _ => by simp [evE]
  | .ar op a b, hf => by
      simp only [flowE, Bool.and_eq_true] at hf
      simp only [evE, value_reads_no_store env db db' o o' r r' a hf.1, value_reads_no_store env db db' o o' r r' b hf.2]
  | .col _, hf => by simp [flowE] at hf
  | .outer _, hf => by simp [flowE] at hf
  | .ag _ _ _ _, hf => by simp [flowE] at hf

/-! ## A run driven again (v5, D2: one instant per step, stored once)

The driver is not one pass: it drives a run again and again (a call answered, a wait woken, a delay over, a crash). A
drive at clock `c` reads back every step already decided (its row) and decides the next ones. z0: a step stores
one instant when it is first decided (before its `when`; for a wait, with its wait row), and every later drive reads
that instant for the step's `when`, values and `end`; only a step first decided at this drive reads `c`. A drive is
`run` over the data with the instants `f` it reads (`withInst`); a first drive that stopped before step `p` decided
`d.take p`. -/

/-- The data with the instants `f` (the instant each step reads at this drive). -/
def withInst (D : Data) (f : ℕ → ℚ) : Data := ⟨D.inp, D.out, D.ok, D.wo, f⟩

theorem bindT_withInst (D : Data) (f : ℕ → ℚ) : bindT (withInst D f) = bindT D := rfl

theorem sendV_inst (g : Mode) (D : Data) (f : ℕ → ℚ) (j : ℕ) (ran : ℕ → Bool) (hf : f j = D.inst j) :
    sendV g (withInst D f) j ran = sendV g D j ran := by
  funext v
  have : evV (withInst D f) j ran v = evV D j ran v := by
    simp only [evV, evAt, bindT_withInst]; rw [show (withInst D f).inst j = D.inst j from hf]
  simp only [sendV, this]

/-- A step's body reads the data's instants at that step only. -/
theorem body_inst (g : Mode) (D : Data) (f : ℕ → ℚ) (j : ℕ) (ran : ℕ → Bool) (vs : List Val) (hf : f j = D.inst j) :
    body g (withInst D f) j ran vs = body g D j ran vs := by
  simp only [body, sendV_inst g D f j ran hf]

/-- A step's decision reads the data's instants at that step only. -/
theorem dec1_inst (g : Mode) (D : Data) (f : ℕ → ℚ) (j : ℕ) (s : Step) (ran : ℕ → Bool) (hf : f j = D.inst j) :
    dec1 g (withInst D f) j s ran = dec1 g D j s ran := by
  have hh : ∀ ran k, holds3 (withInst D f) j ran k = holds3 D j ran k := by
    intro ran k
    simp only [holds3, bindR, bindT_withInst]; rw [show (withInst D f).inst j = D.inst j from hf]
  have hjm : ∀ ran, judgeM g (withInst D f) j ran = judgeM g D j ran := by
    intro ran; funext k; simp only [judgeM, hh]
  have hb : ∀ ran, body g (withInst D f) j ran s.vals = body g D j ran s.vals := fun ran => body_inst g D f j ran _ hf
  have ha : answered (withInst D f) j s = answered D j s := rfl
  unfold dec1 tail1
  simp only [hjm, hb, ha]

theorem runFrom_inst (g : Mode) (D : Data) (f : ℕ → ℚ) :
    ∀ (rest : List Step) (i : ℕ) (ran : ℕ → Bool), (∀ j, i ≤ j → j < i + rest.length → f j = D.inst j) →
      runFrom g (withInst D f) i rest ran = runFrom g D i rest ran
  | [], _, _, _ => rfl
  | s :: rest, i, ran, h => by
      have hd := dec1_inst g D f i s ran (h i le_rfl (by simp))
      have ih := fun ran' => runFrom_inst g D f rest (i + 1) ran'
        (fun j hj hj' => h j (by omega) (by simp only [List.length_cons]; omega))
      simp only [runFrom, hd, ih]

theorem runFrom_take (g : Mode) (D : Data) :
    ∀ (rest : List Step) (q i : ℕ) (ran : ℕ → Bool), runFrom g D i (rest.take q) ran <+: runFrom g D i rest ran
  | [], _, _, _ => by simp [runFrom]
  | _ :: _, 0, _, _ => by simp [runFrom]
  | s :: rest, q + 1, i, ran => by
      simp only [List.take_succ_cons, runFrom]
      split
      · exact List.prefix_refl _
      · obtain ⟨t, ht⟩ := runFrom_take g D rest q (i + 1) (if dec1 g D i s ran = .done then upd ran i else ran)
        exact ⟨t, by rw [List.cons_append, ht]⟩

/-- Law (v5): a later drive never changes a decision an earlier drive made. Take a first drive that
decided the steps before `p`, each at its instant `f i`, and any later drive whose instants keep the stored ones for
those steps (`f' i = f i` for `i < p`) and read anything for the rest (the later clock). The first drive's decisions
are a prefix of the later drive's: an `end` read back is judged at its stored instant and gives its first answer, a
completed step stays completed, and the run is not ended or skipped differently. -/
theorem redrive_extends (d : List Step) (D : Data) (p : ℕ) (f f' : ℕ → ℚ) (h : ∀ i < p, f' i = f i) :
    run (d.take p) (withInst D f) <+: run d (withInst D f') := by
  have e : run (d.take p) (withInst D f) = run (d.take p) (withInst D f') := by
    show runFrom z0 (withInst (withInst D f') f) 0 (d.take p) _ = runFrom z0 (withInst D f') 0 (d.take p) _
    rw [runFrom_inst z0 (withInst D f') f]
    intro j _ hj
    simp only [List.length_take, Nat.zero_add] at hj
    exact (h j (by omega)).symm
  rw [e]
  exact runFrom_take z0 (withInst D f') d p 0 _

/-- Law (v5): a step read back sends the body it sent first: its values are bound at its stored instant on every
drive. -/
theorem redrive_same_body (D : Data) (f f' : ℕ → ℚ) (i : ℕ) (hi : f' i = f i) (ran : ℕ → Bool) (vs : List Val) :
    body z0 (withInst D f') i ran vs = body z0 (withInst D f) i ran vs := by
  exact body_inst z0 (withInst D f) f' i ran vs hi

/-- Law (v5, the wait's `when`): a step whose `when` was judged TRUE at its stored instant (a wait registered,
its instant on the wait row) is never skipped, nor made `incident` by its `when`, by a later drive that reads the same
instant for it, whatever its own answer has become (`wo`, `ok`, its outputs). -/
theorem when_kept_at_stored_instant (D D' : Data) (p : ℕ) (s : Step) (ran : ℕ → Bool) (k : Cnd)
    (hin : D.inp = D'.inp) (hout : ∀ j, ran j = true → D.out j = D'.out j ∧ D.wo j = D'.wo j)
    (hat : D.inst p = D'.inst p) (hw : s.when? = some k) (ht : holds3 D p ran k = some true) :
    dec1 z0 D' p s ran ≠ .skipped ∧ dec1 z0 D' p s ran ≠ .incident .when_ := by
  have h1 : bindR D p ran = bindR D' p ran := by
    simp only [bindR, hat]; exact bindT_congr D D' _ ran hin hout
  have ht' : holds3 D' p ran k = some true := by rw [← ht]; simp only [holds3, h1]
  rcases dec1_cases D' p s ran with ⟨hw', -⟩ | ⟨k', hw', hj, -⟩ | ⟨k', hw', hj, -⟩ | ⟨k', hw', -, h⟩
  · rw [hw] at hw'; cases hw'
  · rw [hw] at hw'; cases hw'; rw [ht'] at hj; cases hj
  · rw [hw] at hw'; cases hw'; rw [ht'] at hj; cases hj
  · rw [h]; exact tail1_not D' p s ran

/-! ## The example refund -/

/-- `$input.0` is the amount; `look`'s output 0 is the status (1 pending, 2 approved). -/
def amtGt (n : ℚ) : Cnd := ⟨[.input 0], .cmp .lt (.lit n) (.inp 0)⟩
def amtLe (n : ℚ) : Cnd := ⟨[.input 0], .cmp .le (.inp 0) (.lit n)⟩
def pending : ℚ := 1
def approved : ℚ := 2

/-- A bare reference as a value: the term `$input.0` on that one reference. -/
def rv (r : Ref) : Val := ⟨[r], .inp 0⟩

/-- give (when amount ≤ 100), wait (when amount > 100, a delay), look (when amount > 100, reads the request), expire
(when `all` of amount > 100 and `$steps.look.status eq pending`). -/
def refund (lookBound : ℚ) : List Step :=
  [⟨some (amtLe 100), [rv (.input 1)], none, false, false⟩, ⟨some (amtGt 100), [], none, false, false⟩,
   ⟨some (amtGt lookBound), [rv (.input 1)], none, false, false⟩,
   ⟨some ⟨[.input 0, .out 2 0], .all [.cmp .lt (.lit 100) (.inp 0), .cmp .eq (.inp 1) (.lit pending)]⟩, [rv (.input 1)],
     none, false, false⟩]

def dat (amount : ℚ) (status : ℚ) : Data := ⟨fun f => if f = 0 then some amount else some 7, fun _ _ => some status,
  fun _ => true, fun _ => none, fun _ => 0⟩

/-- Witness: 50 is paid (give done), wait, look and expire skipped: `expire.when` is FALSE although `look.status`
cannot be computed, because its amount conjunct is FALSE. The run is `done`. -/
theorem refund_50 :
    run (refund 100) (dat 50 pending) = [(0, .done), (1, .skipped), (2, .skipped), (3, .skipped)] ∧
      outcome (run (refund 100) (dat 50 pending)) = .done := by decide +kernel

/-- Witness: 150 waits, reads, and expires the pending request. -/
theorem refund_150_pending :
    run (refund 100) (dat 150 pending) = [(0, .skipped), (1, .done), (2, .done), (3, .done)] := by decide +kernel

/-- Witness: 150 approved before `look`: `expire` is skipped, the run is `done`. -/
theorem refund_150_approved :
    run (refund 100) (dat 150 approved) = [(0, .skipped), (1, .done), (2, .done), (3, .skipped)] ∧
      outcome (run (refund 100) (dat 150 approved)) = .done := by decide +kernel

/-- Witness ("wait for enough votes"): a step calls `evaluate` and `end` reads its own `effect` (0 deny): deny ends
the run `done`, no `incident`, and the payout after it is never decided; allow goes on to the payout. -/
def votes : List Step :=
  [⟨none, [rv (.input 0)], some ⟨[.out 0 0], .cmp .eq (.inp 0) (.lit 0)⟩, false, false⟩,
   ⟨none, [rv (.input 0)], none, false, false⟩]

theorem votes_short_end :
    run votes ⟨fun _ => some 5, fun _ _ => some 0, fun _ => true, fun _ => none, fun _ => 0⟩ = [(0, .ended)] ∧
      outcome (run votes ⟨fun _ => some 5, fun _ _ => some 0, fun _ => true, fun _ => none, fun _ => 0⟩) = .done ∧
      run votes ⟨fun _ => some 5, fun _ _ => some 1, fun _ => true, fun _ => none, fun _ => 0⟩ =
        [(0, .done), (1, .done)] := by decide +kernel

/-- Witness: a `when` that reads only a skipped step (`$steps.look.status eq pending` alone) is undetermined: the run
is `incident` at that step; `eq null` on it is undetermined too, not TRUE. -/
theorem undetermined_when_incident :
    let d : List Step := [⟨some (amtGt 100), [], none, false, false⟩,
      ⟨some ⟨[.out 0 0], .cmp .eq (.inp 0) (.lit pending)⟩, [], none, false, false⟩]
    let d' : List Step := [⟨some (amtGt 100), [], none, false, false⟩,
      ⟨some ⟨[.out 0 0], .isNull (.inp 0)⟩, [], none, false, false⟩]
    run d (dat 50 pending) = [(0, .skipped), (1, .incident .when_)] ∧
      run d' (dat 50 pending) = [(0, .skipped), (1, .incident .when_)] := by decide +kernel

/-- Witness: a value reading a skipped step cannot be sent: `incident`; a refused call: `incident`, steps kept. -/
theorem value_and_call_incident :
    run [⟨some (amtGt 100), [], none, false, false⟩, ⟨none, [rv (.out 0 0)], none, false, false⟩] (dat 50 pending) =
        [(0, .skipped), (1, .incident .value)] ∧
      run (refund 100) ⟨(dat 50 pending).inp, (dat 50 pending).out, fun _ => false, fun _ => none, fun _ => 0⟩ =
        [(0, .incident .call)] := by
  decide +kernel

/-! ## The wait step (v4) -/

theorem answered_none (D : Data) (i : ℕ) (s : Step) :
    answered D i s = none ↔ (s.wait = true → D.wo i = some true ∨ (s.expect = true ∧ D.wo i = some false)) ∧
      (s.wait = false → D.ok i = true) := by
  unfold answered
  by_cases hw : s.wait = true
  · simp only [hw, ite_true]; split_ifs with h <;> simp [h]
  · simp only [hw]; split_ifs <;> simp_all

theorem tail1_wait (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) (hw : s.wait = true)
    (hwo : ¬ (D.wo i = some true ∨ (s.expect = true ∧ D.wo i = some false)))
    (hv : (body z0 D i ran s.vals).isSome = true) : tail1 z0 D i s ran = .incident .wait := by
  have ha : answered D i s = some .wait := by simp only [answered, hw, ite_true]; exact ite_eq_right_of_eq_false _ _ (eq_false hwo)
  obtain ⟨vs, hb⟩ := Option.isSome_iff_exists.1 hv
  simp [tail1, ha, hb]

/-- A wait not skipped, whose `when` is determined and whose values bind, and whose wait neither matched nor timed out
under `expect`, is `incident` with `Why.wait`. -/
theorem wait_not_answered (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true ∨ (s.expect = true ∧ D.wo x.1 = some false)) ∧
      (¬ (D.wo x.1 = some true ∨ (s.expect = true ∧ D.wo x.1 = some false)) → x.2 ≠ .skipped →
        x.2 ≠ .incident .when_ → (body z0 D x.1 (ranBefore (run d D) x.1) s.vals).isSome = true →
          x.2 = .incident .wait)) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  obtain ⟨s', hs', -, hc⟩ := undetermined_is_incident d D x hx
  rw [hs] at hs'; cases hs'
  refine ⟨s, hs, fun hw => ⟨fun hd => ((answered_none D x.1 s).1 (hc hd).2.2.1).1 hw, fun hwo hsk hwh hv => ?_⟩⟩
  rw [he] at hsk hwh ⊢
  rcases dec1_cases D x.1 s (ranBefore (run d D) x.1) with ⟨-, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩
  · rw [h]; exact tail1_wait D x.1 s _ hw hwo hv
  · exact absurd h hwh
  · exact absurd h hsk
  · rw [h]; exact tail1_wait D x.1 s _ hw hwo hv

/-- Law: "past the deadline, `outcome` is `timeout` and the run becomes `incident`", for a wait whose `expect` does not list
`wait_timeout`: it completes (`done` or `ended`) only when its wait matched; not skipped by its `when`, its
`when` determined, its values bound and its wait not matched, it is `incident` with `Why.wait`. -/
theorem wait_timeout_is_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true → s.expect = false →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true) ∧
      (D.wo x.1 ≠ some true → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        (body z0 D x.1 (ranBefore (run d D) x.1) s.vals).isSome = true → x.2 = .incident .wait)) := by
  obtain ⟨s, hs, hc⟩ := wait_not_answered d D x hx
  refine ⟨s, hs, fun hw he => ⟨fun hd => ?_, fun hwo => (hc hw).2 (by simp [he, hwo])⟩⟩
  rcases (hc hw).1 hd with h | h
  · exact h
  · simp [he] at h

/-- Law: a wait whose `expect` lists `wait_timeout` and that timed out goes on: not skipped, its `when`
determined, its values bound and with no `end`, it is decided `done`, and every later step reads its `code` as the
value `wait_timeout`. Any other end of the wait (`wo = none`: the record gone, the read refused) stays `incident`. -/
theorem wait_timeout_expected_goes_on (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true → s.expect = true →
      (D.wo x.1 = some false → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        (body z0 D x.1 (ranBefore (run d D) x.1) s.vals).isSome = true → s.end? = none →
        x.2 = .done ∧ ∀ i, x.1 < i → bindR D i (ranBefore (run d D) i) (.out x.1 codeO) = .one (some (some timeoutQ))) ∧
      (D.wo x.1 = none → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        (body z0 D x.1 (ranBefore (run d D) x.1) s.vals).isSome = true → x.2 = .incident .wait)) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  obtain ⟨s', hs', hc⟩ := wait_not_answered d D x hx
  rw [hs] at hs'; cases hs'
  refine ⟨s, hs, fun hw hex => ⟨fun hwo hsk hwh hv hend => ?_, fun hwo => (hc hw).2 (by simp [hwo])⟩⟩
  have ht : tail1 z0 D x.1 s (ranBefore (run d D) x.1) = .done := by
    obtain ⟨vs, hb⟩ := Option.isSome_iff_exists.1 hv
    simp [tail1, answered, hw, hex, hwo, hb, hend]
  have hd : x.2 = .done := by
    rw [he] at hsk hwh ⊢
    rcases dec1_cases D x.1 s (ranBefore (run d D) x.1) with ⟨-, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩
    · rw [h, ht]
    · exact absurd h hwh
    · exact absurd h hsk
    · rw [h, ht]
  refine ⟨hd, fun i hi => ?_⟩
  have hm : (x.1, Dec.done) ∈ run d D := by rw [← hd]; exact hx
  simp [bindR, bindT, ranBefore, hi, hm, hwo, codeO]

/-- Law: a wait that matched keeps no `code`: every later step reads `$steps.w.code` as empty, so
`ne null` is FALSE and `eq null` TRUE on it. -/
theorem wait_matched_no_code (d : List Step) (D : Data) (j : ℕ) (hj : (j, Dec.done) ∈ run d D)
    (hm : D.wo j = some true) (i : ℕ) (hi : j < i) :
    bindR D i (ranBefore (run d D) i) (.out j codeO) = .one (some none) := by
  simp [bindR, bindT, ranBefore, hi, hj, hm]

/-- Law: "One output, `outcome`", always determined once the step is decided: a wait step whose `expect` does not list
`wait_timeout`, decided `done`, binds its `outcome` for every later step as the value `matched` (whatever output name
is read but `code`, which `expect` gives the wait), never as "cannot be computed". -/
theorem wait_outcome_determined (d : List Step) (D : Data) (j : ℕ) (s : Step) (hj : (j, Dec.done) ∈ run d D)
    (hs : d[j]? = some s) (hw : s.wait = true) (hx : s.expect = false) (i o : ℕ) (hi : j < i) (ho : o ≠ codeO) :
    bindR D i (ranBefore (run d D) i) (.out j o) = .one (some (some (outQ true))) := by
  obtain ⟨s', hs', hc⟩ := wait_timeout_is_incident d D (j, .done) hj
  simp only at hs' hc
  rw [hs] at hs'; cases hs'
  have hwo := (hc hw hx).1 (by simp)
  simp [bindR, bindT, ranBefore, hi, hj, hwo, ho]

/-- The example refund: hold (a call reading `$input.id`), approval (a wait, when amount > 100), pay (a call
reading `$input.id` and `$steps.hold.hold_id`). -/
def refundW : List Step :=
  [⟨none, [rv (.input 1)], none, false, false⟩, ⟨some (amtGt 100), [], none, true, false⟩,
   ⟨none, [rv (.input 1), rv (.out 0 0)], none, false, false⟩]

/-- Amount, every call answers, the approval's outcome `wo`. -/
def datW (amount : ℚ) (wo : Option Bool) : Data :=
  ⟨fun f => if f = 0 then some amount else some 7, fun _ _ => some 3, fun _ => true, fun j => if j = 1 then wo else none,
    fun _ => 0⟩

/-- Witness: "Request 50: `approval` is skipped, paid at once. Request 150: the run waits until the request is `approved`, then pays
once; past 72 hours the run becomes `incident`": 50 skips the wait and pays; 150 approved pays once; 150 timed out is
`incident` at the wait and the payout is never decided. -/
theorem refund_wait :
    run refundW (datW 50 none) = [(0, .done), (1, .skipped), (2, .done)] ∧
      run refundW (datW 150 (some true)) = [(0, .done), (1, .done), (2, .done)] ∧
      run refundW (datW 150 (some false)) = [(0, .done), (1, .incident .wait)] ∧
      outcome (run refundW (datW 150 (some false))) = .incident := by decide +kernel

/-- Witness (`wait_outcome_determined`): a later `when` reading `$steps.approval.outcome eq matched` is TRUE after the
approval; with the approval skipped (50) the same `when` is undetermined: `incident`. -/
theorem outcome_read_after_wait :
    run (refundW ++ [⟨some ⟨[.out 1 0], .cmp .eq (.inp 0) (.lit (outQ true))⟩, [], none, false, false⟩])
        (datW 150 (some true)) = [(0, .done), (1, .done), (2, .done), (3, .done)] ∧
      run (refundW ++ [⟨some ⟨[.out 1 0], .cmp .eq (.inp 0) (.lit (outQ true))⟩, [], none, false, false⟩])
        (datW 50 none) = [(0, .done), (1, .skipped), (2, .done), (3, .incident .when_)] := by decide +kernel

/-- The refund with `expect: ["wait_timeout"]` on the approval: hold; approval (a wait, when amount > 100);
pay when `$steps.approval.code eq null` (matched); remind when `$steps.approval.code ne null` (timed out). -/
def refundWE : List Step :=
  [⟨none, [rv (.input 1)], none, false, false⟩, ⟨some (amtGt 100), [], none, true, true⟩,
   ⟨some ⟨[.out 1 codeO], .isNull (.inp 0)⟩, [rv (.input 1), rv (.out 0 0)], none, false, false⟩,
   ⟨some ⟨[.out 1 codeO], .notNull (.inp 0)⟩, [rv (.input 1)], none, false, false⟩]

/-- Witness (the Go tests 2, 3 and 5): approved, the payout runs and the reminder is skipped; timed out, the
payout is skipped, the reminder runs and the run ends `done`; the request gone (another end) is still `incident`. -/
theorem refund_wait_expect :
    run refundWE (datW 150 (some true)) = [(0, .done), (1, .done), (2, .done), (3, .skipped)] ∧
      run refundWE (datW 150 (some false)) = [(0, .done), (1, .done), (2, .skipped), (3, .done)] ∧
      outcome (run refundWE (datW 150 (some false))) = .done ∧
      run refundWE (datW 150 none) = [(0, .done), (1, .incident .wait)] := by decide +kernel

/-! ## Controls -/

/-- Control: undetermined read as FALSE (`two`). With `look` mistakenly guarded (amount > 1000), a refund of 150 skips
`expire` and ends `done`: nothing expired, nothing paid, nobody told. z0 stops `incident` at `expire`. On the example's
refund of 50 both readings agree, so the switch bites only on the undetermined `when`. -/
theorem two_valued_skips_expire :
    runG { two := true } (refund 1000) (dat 150 pending) = [(0, .skipped), (1, .done), (2, .skipped), (3, .skipped)] ∧
      outcome (runG { two := true } (refund 1000) (dat 150 pending)) = .done ∧
      run (refund 1000) (dat 150 pending) = [(0, .skipped), (1, .done), (2, .skipped), (3, .incident .when_)] ∧
      runG { two := true } (refund 100) (dat 50 pending) = run (refund 100) (dat 50 pending) := by decide +kernel

/-- Control: the old rule (`step_not_run`, `strict`): a reference to a step that did not complete is a run error.
The example's own refund of 50 becomes `incident` at `expire` instead of `done`. -/
theorem not_run_error_breaks_refund_50 :
    runG { strict := true } (refund 100) (dat 50 pending) =
      [(0, .done), (1, .skipped), (2, .skipped), (3, .incident .when_)] := by decide +kernel

/-- Control: `wait_timeout_is_incident` without its hypothesis `s.expect = false` is false: the refund whose
approval expects `wait_timeout` decides the timed-out approval `done`. -/
theorem expect_ignored_breaks :
    ¬ ∀ (d : List Step) (D : Data) (x : ℕ × Dec), x ∈ run d D → ∃ s, d[x.1]? = some s ∧ (s.wait = true →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true)) := by
  intro h
  obtain ⟨s, hs, hc⟩ := h refundWE (datW 150 (some false)) (1, .done) (by decide +kernel)
  simp only [refundWE, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs
  simp [datW] at hc

/-! ## Values are terms (v5): witnesses and controls -/

/-- An order: step 0 reads the price (when `$input.kind eq 1`), step 1 sends `{"*": [$input.qty, $steps.p.price]}`.
`$input.0` is the quantity, `$input.1` the kind. -/
def orderV : List Val := [⟨[.input 0, .out 0 0], .ar .mul (.inp 0) (.inp 1)⟩]

def order : List Step :=
  [⟨some ⟨[.input 1], .cmp .eq (.inp 0) (.lit 1)⟩, [], none, false, false⟩, ⟨none, orderV, none, false, false⟩]

def datO (qty kind : ℚ) (price : Option ℚ) (at1 : ℚ) : Data :=
  ⟨fun f => if f = 0 then some qty else if f = 1 then some kind else none, fun _ _ => price, fun _ => true,
    fun _ => none, fun i => if i = 1 then at1 else 0⟩

/-- Witness (the design's example): quantity 3 at price 7 sends 21 and the run is `done`; with the price step skipped
the product cannot be computed and the run is `incident` at step 1; a NULL price is a value (empty), sent as NULL. -/
theorem order_story :
    run order (datO 3 1 (some 7) 0) = [(0, .done), (1, .done)] ∧
      body z0 (datO 3 1 (some 7) 0) 1 (ranBefore (run order (datO 3 1 (some 7) 0)) 1) orderV =
        some [some 21] ∧
      run order (datO 3 2 (some 7) 0) = [(0, .skipped), (1, .incident .value)] ∧
      run order (datO 3 1 none 0) = [(0, .done), (1, .done)] ∧
      body z0 (datO 3 1 none 0) 1 (fun j => j = 0) orderV = some [none] := by
  decide +kernel

/-- A refund paid per head: `{"/": [$input.amount, $input.heads]}`, and `{"+": [now, 86400]}` as its due date. -/
def perHeadV : List Val := [⟨[.input 0, .input 1], .ar .div (.inp 0) (.inp 1)⟩, ⟨[.now], .ar .add (.inp 0) (.lit 86400)⟩]

def perHead : List Step := [⟨none, perHeadV, none, false, false⟩]

def datH (heads : ℚ) : Data :=
  ⟨fun f => if f = 0 then some 300 else some heads, fun _ _ => none, fun _ => true, fun _ => none, fun _ => 1000⟩

/-- Witness: 300 over 3 heads sends 100 and the due date `now + 86400` read at the step's instant 1000; over 0 heads
the division cannot be computed and the run is `incident`, nothing sent. -/
theorem per_head_story :
    run perHead (datH 3) = [(0, .done)] ∧ body z0 (datH 3) 0 (fun _ => false) perHeadV = some [some 100, some 87400] ∧
      run perHead (datH 0) = [(0, .incident .value)] := by
  decide +kernel

/-- **Control** ("an uncomputable value falls back to a default", `dflt`): the division by zero is sent as NULL and the
run ends `done`, where z0 stops `incident`; a reference to a skipped step is sent as NULL too, breaking the old rule
(`value_and_call_incident`). -/
theorem default_fallback_completes :
    runG { dflt := true } perHead (datH 0) = [(0, .done)] ∧
      body { dflt := true } (datH 0) 0 (fun _ => false) perHeadV = some [none, some 87400] ∧
      run perHead (datH 0) = [(0, .incident .value)] ∧
      runG { dflt := true } order (datO 3 2 (some 7) 0) = [(0, .skipped), (1, .done)] ∧
      run order (datO 3 2 (some 7) 0) = [(0, .skipped), (1, .incident .value)] := by
  decide +kernel

/-- A call whose `end` is `now > 100` (step 0), then a call (step 1). -/
def endNow : List Step :=
  [⟨none, [], some ⟨[.now], .cmp .lt (.lit 100) (.inp 0)⟩, false, false⟩, ⟨none, [], none, false, false⟩]

/-- **Control** (`end` judged again at the drive's clock, `flow_driver.go:647` today). A first drive at 50 decides
step 0 `done` (`end` FALSE) and stops. z0's second drive at 150 keeps 50 for step 0 and goes on to step 1; a second
drive that judges the read-back `end` at 150 ends the run at step 0: the first drive's decision is not a prefix of it. -/
theorem end_rejudged_flips :
    run (endNow.take 1) (withInst (dat 0 0) fun _ => 50) = [(0, .done)] ∧
      run endNow (withInst (dat 0 0) fun i => if i < 1 then 50 else 150) = [(0, .done), (1, .done)] ∧
      run endNow (withInst (dat 0 0) fun _ => 150) = [(0, .ended)] ∧
      ¬ (run (endNow.take 1) (withInst (dat 0 0) fun _ => 50) <+: run endNow (withInst (dat 0 0) fun _ => 150)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [show run (endNow.take 1) (withInst (dat 0 0) fun _ => 50) = [(0, .done)] by decide +kernel,
    show run endNow (withInst (dat 0 0) fun _ => 150) = [(0, .ended)] by decide +kernel]
  rintro ⟨t, ht⟩; simp at ht

/-- An approval wait while `now < 100` (step 0), then the payout (step 1). -/
def waitNow : List Step :=
  [⟨some ⟨[.now], .cmp .lt (.inp 0) (.lit 100)⟩, [], none, true, false⟩, ⟨none, [], none, false, false⟩]

/-- Every call answers; the wait's outcome `wo`. -/
def datWN (wo : Option Bool) : Data := ⟨fun _ => some 0, fun _ _ => none, fun _ => true, fun j => if j = 0 then wo else none,
  fun _ => 0⟩

/-- **Control** (a wait's `when` judged again at each poll, `flow_driver.go:665` today). The wait was registered at 50
(`when` TRUE) and then timed out. z0 reads 50 for it and stops `incident` at the wait; a poll that judges the `when`
again at 150 skips the wait and pays. -/
theorem wait_when_rejudged_pays :
    run waitNow (withInst (datWN (some false)) fun _ => 50) = [(0, .incident .wait)] ∧
      run waitNow (withInst (datWN (some false)) fun i => if i < 1 then 50 else 150) = [(0, .incident .wait)] ∧
      run waitNow (withInst (datWN (some false)) fun _ => 150) = [(0, .skipped), (1, .done)] := by
  decide +kernel

/-- **Control** (values bound again at the drive's clock): `perHead`'s step sent at 1000, and sent again under the same
key at a drive at 1060, carries another due date; at its stored instant (`redrive_same_body`) it carries 87400. -/
theorem body_rebound_differs :
    body z0 (withInst (datH 3) fun _ => 1000) 0 (fun _ => false) perHeadV = some [some 100, some 87400] ∧
      body z0 (withInst (datH 3) fun _ => 1060) 0 (fun _ => false) perHeadV = some [some 100, some 87460] := by
  decide +kernel

/-- **Control** (`value_reads_no_store` needs `flowE`): `count` of a resource is a term of Cond3's grammar, and it gives
0 on an empty store and 1 on a store with one row: a value with an aggregate reads the store, so the save check
refuses it in a flow. -/
theorem count_value_reads_store :
    evE [] (fun _ => []) r0 r0 (.ag .count 0 0 (.all []) : Ex ℕ ℕ) = some (some 0) ∧
      evE [] (fun _ => [r0]) r0 r0 (.ag .count 0 0 (.all []) : Ex ℕ ℕ) = some (some 1) := by
  decide +kernel

end Z0laws.FlowSteps

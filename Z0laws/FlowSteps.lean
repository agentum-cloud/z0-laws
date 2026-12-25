import Z0laws.Cond3

/-!
# FlowSteps: steps decided once in list order; `when` and `end` judged three-valued; a `wait` step (story L-158, v4 by L-158b)

Source: `docs/flow-engine-draft.md` §4, §5 of the hub; plan `tools/briefs/plan-158.md` §3 item 1; the owner's ruling
2026-12-05 (Q1): a reference to a step that did not run is undetermined, as a NULL in policy. v4 (L-158b, round table 60,
`docs/flow-engine-draft.md` §4 `wait`): "Một đầu ra `outcome`: `matched` hoặc `timeout`"; "quá hạn thì `outcome` là
`timeout` và run thành `incident`" (§5 item 10).

The draft: a flow is a trigger and steps "chạy lần lượt từ trên xuống". `when`: "sai thì bỏ qua bước; không tính được
thì run thành incident; cùng cây điều kiện với policy". `end`: "đúng thì dừng run, xong". §5 item 3: a refused call, or
one still unknown at the end of the key window, makes the run `incident`, keeping the steps done.

Model. A condition (`Cnd`) is `Cond3`'s tree, the one judge of policy (`evC`, Kleene `all`/`any`), whose `$input.k`
reads the `k`-th reference of `refs`: a field of the run's input (`.input f`) or an output of a step (`.out j o`). Bind
(`bindR`): an input field is its value or empty; an output of a step that completed is its value or empty; an output of
a step that did not complete (skipped, not yet decided, or later in the list) cannot be computed (`Slot.one none`), so
every comparison with it is NULL and `all` with a FALSE conjunct is still FALSE. A step: its `when`, the references
its `parameters` and `requestBody` read (`vals`), its `end`. A `delay` step is a step whose call always answers. The data
a run meets (`Data`): the input, the outputs each call answers, whether a call answered (`ok`: false is refused, or
unknown at the end of the key window), and the outcome of each wait (`wo`: matched or timeout, as `FlowWait` settles it).
A `wait` step (`Step.wait`) completes when its wait matched, or (18.55) when it timed out and its `expect` lists
`wait_timeout` (`Step.expect`); any other end is `incident` (`Why.wait`); its output `outcome` binds as a value (`outQ`)
once the step completed, and its output `code` (`codeO`) as empty on a match and `wait_timeout` on a timeout. `dec1` decides one step on the steps completed before it: `when` FALSE skips,
undetermined is `incident`; a value reading a step that did not complete is `incident` (it cannot be sent); a call
that did not answer is `incident`; then `end` is judged with the step's own outputs: TRUE ends the run, FALSE goes on,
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
* `wait_timeout_is_incident` (v4, amended by 18.55 with "its `expect` does not list `wait_timeout`"): a wait step
  completes only when its wait matched; not skipped, its values bound, and not matched, it is `incident` (`Why.wait`).
  `wait_outcome_determined` (v4, the same hypothesis; any output but `code`): a wait step decided `done` binds its
  `outcome` for every later step as the value `matched`, never as "cannot be computed".
* 18.55 (`docs/epics/18-design/18.55.md`): `wait_timeout_expected_goes_on`: a wait whose `expect` lists `wait_timeout`
  and that timed out is decided `done` (no `end`), and every later step reads its `code` as `wait_timeout`; another end
  (`wo = none`: the record gone, the read refused) stays `incident`. `wait_matched_no_code`: a matched wait's `code`
  binds as empty, so `ne null` is FALSE and `eq null` TRUE on it.
Witnesses v4 (draft §4): `refund_wait` (50 skips the wait and pays; 150 approved pays once; 150 timed out is `incident`
and pays nothing), `outcome_read_after_wait`; 18.55: `refund_wait_expect` (approved: the `eq null` step runs and the
`ne null` step is skipped; timed out: the reverse, the run `done`; the request gone: `incident`).
Control 18.55: `expect_ignored_breaks` (`wait_timeout_is_incident` without its `expect` hypothesis is false on
`refund_wait_expect`'s timeout).
Witnesses (draft §4): `refund_50` (give done, wait, look and expire skipped: `expire.when` is `all` of FALSE and an
undetermined `look.status`, so FALSE), `refund_150_pending` (wait, look, expire done), `refund_150_approved` (expire
skipped), `votes_short_end` (`evaluate` answers deny, `end` TRUE: the run ends `done`, no `incident`),
`undetermined_when_incident` (a `when` reading only a skipped step).
Controls: `two_valued_skips_expire` (undetermined read as FALSE: a definition whose `look` is mistakenly guarded skips
`expire` and ends `done` with nothing expired and nothing paid, where z0 stops `incident`; the same reading agrees with
z0 on `refund_50`, so the control turns on the undetermined case only); `not_run_error_breaks_refund_50` (the old rule,
L89 `step_not_run`: any reference to a step that did not complete is a run error, makes the draft's own refund of 50
`incident`).

What it does NOT say. The data are arbitrary (`Data`), so nothing about which branch a record takes; `wo` is given, the
wait itself (registration, wake, settle, deadline) is `FlowWait`; `wo` at a step that is not a wait is assumed `none`
(the engine writes an outcome for waits only). The call's
authority (`FlowAuthority`), its key and resends (`Flow`, `FlowTry`), the moves on an `incident` run (`FlowMoves`).
That a reference names a declared output (`unknown_path`: the save check; the model binds `code` on every
wait, the save check refuses it on a wait without `expect`). The save check that references point to
earlier steps: forward references are not refused here, they bind as undetermined (`decision_binds_prefix`). A run
resumed after a crash: the model is one pass; the driver's step rows are the world's.

The world the Go must make true (each a test): Bind gives an output of a step that did not complete the "cannot be
computed" value, never `step_not_run` and never NULL-as-empty (`eq null` on it is undetermined, not TRUE); a step's
`when` and `end` are judged by core's three-valued judge; the engine decides steps in list order, one step row per
decision, binds a step's conditions on the steps completed before it, judges `end` with the step's own outputs, and
writes `incident` for an undetermined `when`, an undetermined `end`, a value that reads a step that did not complete,
and a refused call (or one unknown at the end of the key window); a wait step's row is `incident` (`wait_timeout`) on
a timeout and `done` with `outcome = matched` on a match; `$steps.<wait>.outcome` binds to that stored value in the
model, but `outcome` is not a declared output in the Go yet (a wait takes no `outputs`, so the save check answers
`unknown_path` for it; declaring it is a feature for later). 18.55:
a wait whose `expect` lists `wait_timeout` keeps a timed-out row failed with `code = wait_timeout` and the run goes on
(a deadline already past at registration included); `$steps.<wait>.code` binds to that code, and to NULL on a match;
`wait_record_gone` and `wait_read_refused` stay incidents under `expect`; the save check takes `wait_timeout` only in a
wait's `expect` (`bad_code` otherwise) and declares `code` only with `expect` (`unknown_path` otherwise).
-/

namespace Z0laws.FlowSteps

open Z0laws.Cond3

/-- A reference: a field of the run's input (`$input.f`), or output `o` of step `j` (`$steps.j.o`). -/
inductive Ref | input (f : ℕ) | out (j o : ℕ)
  deriving DecidableEq

/-- A condition of a flow: Cond3's tree; its `$input.k` is `refs[k]`. -/
structure Cnd where
  refs : List Ref
  c : Cond ℕ ℕ

/-- A step: its `when`, the references its values read, its `end`, whether it is a `wait` (else a call or a
`delay`), and whether its `expect` lists `wait_timeout` (18.55; the save check takes no other code on a wait and no
`expect` on a delay, so `expect` is read on a wait only). -/
structure Step where
  when? : Option Cnd
  vals : List Ref
  end? : Option Cnd
  wait : Bool
  expect : Bool

/-- The data a run meets: the input, each call's outputs, whether each call answered, and the outcome of each wait
(`wo i`: `some true` matched, `some false` timed out; `none` at a wait is any other end, `wait_record_gone` or
`wait_read_refused`; `none` at a step that is not a wait). -/
structure Data where
  inp : ℕ → Option ℚ
  out : ℕ → ℕ → Option ℚ
  ok : ℕ → Bool
  wo : ℕ → Option Bool

/-- A wait's output `outcome`: 1 `matched`, 0 `timeout`. -/
def outQ (b : Bool) : ℚ := if b then 1 else 0

/-- The output `code` of a step (18.55: a wait that lists `expect` declares it), and the value `wait_timeout`. -/
def codeO : ℕ := 1
def timeoutQ : ℚ := 1

/-- Bind: a step that did not complete gives the value that cannot be computed; a wait that completed gives its
`outcome`, always a value, and its `code`: empty (NULL) when it matched, `wait_timeout` when it timed out. -/
def bindR (D : Data) (ran : ℕ → Bool) : Ref → Slot
  | .input f => .one (some (D.inp f))
  | .out j o =>
    if ran j then .one (some (match D.wo j with
      | some b => if o = codeO then (if b then none else some timeoutQ) else some (outQ b)
      | none => D.out j o)) else .one none

def r0 : Rec ℕ := ⟨fun _ => none, fun _ => none⟩

/-- Cond3's judge on the bound references: `some true`, `some false`, or undetermined (`none`). -/
def holds3 (D : Data) (ran : ℕ → Bool) (k : Cnd) : Option Bool :=
  evC (k.refs.map (bindR D ran)) (fun _ => []) r0 r0 k.c

def valsOk (ran : ℕ → Bool) (vs : List Ref) : Bool :=
  vs.all fun | .input _ => true | .out j _ => ran j

inductive Why | when_ | value | call | end_ | wait
  deriving DecidableEq

inductive Dec | skipped | done | ended | incident (w : Why)
  deriving DecidableEq

/-- Switches for the controls; z0 is both off. `two`: undetermined read as FALSE. `strict`: a reference to a step that
did not complete is a run error (the old `step_not_run`). -/
structure Mode where
  two : Bool := false
  strict : Bool := false

def z0 : Mode := {}

def refsRan (ran : ℕ → Bool) (k : Cnd) : Bool := valsOk ran k.refs

def judgeM (g : Mode) (D : Data) (ran : ℕ → Bool) (k : Cnd) : Option Bool :=
  if g.strict && !refsRan ran k then none
  else if g.two then some ((holds3 D ran k).getD false) else holds3 D ran k

def upd (ran : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun j => if j = i then true else ran j

/-- The step's own result: a call that answered, a wait that matched, a wait that timed out and expects
`wait_timeout`: `none`; else why not (`call`; `wait`, a timeout not expected or another end). -/
def answered (D : Data) (i : ℕ) (s : Step) : Option Why :=
  if s.wait then (if D.wo i = some true ∨ (s.expect = true ∧ D.wo i = some false) then none else some .wait)
  else if D.ok i then none else some .call

/-- After a `when` that does not skip: the values, the call or the wait, then `end` with the step's own outputs. -/
def tail1 (g : Mode) (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) : Dec :=
  if !valsOk ran s.vals then .incident .value
  else match answered D i s with
    | some w => .incident w
    | none => match s.end?.map (judgeM g D (upd ran i)) with
      | some none => .incident .end_
      | some (some true) => .ended
      | _ => .done

/-- One step, on the steps completed before it (`ran`). -/
def dec1 (g : Mode) (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) : Dec :=
  match s.when?.map (judgeM g D ran) with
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

theorem judgeM_z0 (D : Data) (ran : ℕ → Bool) (k : Cnd) : judgeM z0 D ran k = holds3 D ran k := by
  simp [judgeM, z0]

theorem tail1_not (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) :
    tail1 z0 D i s ran ≠ .skipped ∧ tail1 z0 D i s ran ≠ .incident .when_ := by
  have ha : answered D i s ≠ some .when_ := by unfold answered; split_ifs <;> simp
  unfold tail1
  split_ifs
  · simp
  · rcases h : answered D i s with _ | w
    · simp only
      split <;> simp
    · rw [h] at ha
      exact ⟨by simp, by simpa using ha⟩

theorem tail1_complete (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool)
    (h : tail1 z0 D i s ran = .done ∨ tail1 z0 D i s ran = .ended) :
    valsOk ran s.vals = true ∧ answered D i s = none ∧
      ∀ k, s.end? = some k → holds3 D (upd ran i) k = some (decide (tail1 z0 D i s ran = .ended)) := by
  unfold tail1 at h ⊢
  by_cases hv : valsOk ran s.vals <;> simp [hv] at h ⊢
  rcases ha : answered D i s with _ | w <;> simp [ha] at h ⊢
  rcases he : s.end? with _ | k
  · simp
  · rcases hk : holds3 D (upd ran i) k with _ | _ | _ <;> simp_all [judgeM_z0]

theorem dec1_cases (D : Data) (i : ℕ) (s : Step) (ran : ℕ → Bool) :
    (s.when? = none ∧ dec1 z0 D i s ran = tail1 z0 D i s ran) ∨
    (∃ k, s.when? = some k ∧ holds3 D ran k = none ∧ dec1 z0 D i s ran = .incident .when_) ∨
    (∃ k, s.when? = some k ∧ holds3 D ran k = some false ∧ dec1 z0 D i s ran = .skipped) ∨
    (∃ k, s.when? = some k ∧ holds3 D ran k = some true ∧ dec1 z0 D i s ran = tail1 z0 D i s ran) := by
  unfold dec1
  rcases hw : s.when? with _ | k
  · simp
  · rcases hj : holds3 D ran k with _ | _ | _ <;> simp [judgeM_z0, hj]

/-- Law: a decided step is skipped iff it has a `when` and Cond3 judges it FALSE on the steps completed before it. -/
theorem skipped_iff_when_false (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧
      (x.2 = .skipped ↔ ∃ k, s.when? = some k ∧ holds3 D (ranBefore (run d D) x.1) k = some false) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  refine ⟨s, hs, ?_⟩
  rw [he]
  have hn := tail1_not D x.1 s (ranBefore (run d D) x.1)
  rcases dec1_cases D x.1 s (ranBefore (run d D) x.1) with ⟨hw, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩ | ⟨k, hw, hj, h⟩
  · simp [hw, h, hn.1]
  all_goals simp [hw, hj, h, hn.1]

/-- Law: an undetermined `when` makes the step `incident`; a step completes only on determined conditions: its `when`
absent or TRUE, its values reading completed steps only, its call answered, and its `end` absent or FALSE (`done`) or
TRUE (`ended`). -/
theorem undetermined_is_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧
      (∀ k, s.when? = some k → holds3 D (ranBefore (run d D) x.1) k = none → x.2 = .incident .when_) ∧
      (x.2 = .done ∨ x.2 = .ended →
        (∀ k, s.when? = some k → holds3 D (ranBefore (run d D) x.1) k = some true) ∧
        valsOk (ranBefore (run d D) x.1) s.vals = true ∧ answered D x.1 s = none ∧
        (∀ k, s.end? = some k →
          holds3 D (upd (ranBefore (run d D) x.1) x.1) k = some (decide (x.2 = .ended)))) := by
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

/-! ## The draft's refund (§4) -/

/-- `$input.0` is the amount; `look`'s output 0 is the status (1 pending, 2 approved). -/
def amtGt (n : ℚ) : Cnd := ⟨[.input 0], .cmp .lt (.lit n) (.inp 0)⟩
def amtLe (n : ℚ) : Cnd := ⟨[.input 0], .cmp .le (.inp 0) (.lit n)⟩
def pending : ℚ := 1
def approved : ℚ := 2

/-- give (when amount ≤ 100), wait (when amount > 100, a delay), look (when amount > 100, reads the request), expire
(when `all` of amount > 100 and `$steps.look.status eq pending`). -/
def refund (lookBound : ℚ) : List Step :=
  [⟨some (amtLe 100), [.input 1], none, false, false⟩, ⟨some (amtGt 100), [], none, false, false⟩,
   ⟨some (amtGt lookBound), [.input 1], none, false, false⟩,
   ⟨some ⟨[.input 0, .out 2 0], .all [.cmp .lt (.lit 100) (.inp 0), .cmp .eq (.inp 1) (.lit pending)]⟩, [.input 1],
     none, false, false⟩]

def dat (amount : ℚ) (status : ℚ) : Data := ⟨fun f => if f = 0 then some amount else some 7, fun _ _ => some status,
  fun _ => true, fun _ => none⟩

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

/-- Witness (draft §4, "chờ đủ phiếu"): a step calls `evaluate` and `end` reads its own `effect` (0 deny): deny ends
the run `done`, no `incident`, and the payout after it is never decided; allow goes on to the payout. -/
def votes : List Step :=
  [⟨none, [.input 0], some ⟨[.out 0 0], .cmp .eq (.inp 0) (.lit 0)⟩, false, false⟩, ⟨none, [.input 0], none, false, false⟩]

theorem votes_short_end :
    run votes ⟨fun _ => some 5, fun _ _ => some 0, fun _ => true, fun _ => none⟩ = [(0, .ended)] ∧
      outcome (run votes ⟨fun _ => some 5, fun _ _ => some 0, fun _ => true, fun _ => none⟩) = .done ∧
      run votes ⟨fun _ => some 5, fun _ _ => some 1, fun _ => true, fun _ => none⟩ = [(0, .done), (1, .done)] := by decide +kernel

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
    run [⟨some (amtGt 100), [], none, false, false⟩, ⟨none, [.out 0 0], none, false, false⟩] (dat 50 pending) =
        [(0, .skipped), (1, .incident .value)] ∧
      run (refund 100) ⟨(dat 50 pending).inp, (dat 50 pending).out, fun _ => false, fun _ => none⟩ = [(0, .incident .call)] := by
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
    (hv : valsOk ran s.vals = true) : tail1 z0 D i s ran = .incident .wait := by
  have ha : answered D i s = some .wait := by simp only [answered, hw, ite_true]; exact ite_eq_right_of_eq_false _ _ (eq_false hwo)
  simp [tail1, ha, hv]

/-- A wait not skipped, whose `when` is determined and whose values bind, and whose wait neither matched nor timed out
under `expect`, is `incident` with `Why.wait`. -/
theorem wait_not_answered (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true ∨ (s.expect = true ∧ D.wo x.1 = some false)) ∧
      (¬ (D.wo x.1 = some true ∨ (s.expect = true ∧ D.wo x.1 = some false)) → x.2 ≠ .skipped →
        x.2 ≠ .incident .when_ → valsOk (ranBefore (run d D) x.1) s.vals = true → x.2 = .incident .wait)) := by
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

/-- Law: "quá hạn thì `outcome` là `timeout` và run thành `incident`", for a wait whose `expect` does not list
`wait_timeout` (18.55): it completes (`done` or `ended`) only when its wait matched; not skipped by its `when`, its
`when` determined, its values bound and its wait not matched, it is `incident` with `Why.wait`. -/
theorem wait_timeout_is_incident (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true → s.expect = false →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true) ∧
      (D.wo x.1 ≠ some true → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        valsOk (ranBefore (run d D) x.1) s.vals = true → x.2 = .incident .wait)) := by
  obtain ⟨s, hs, hc⟩ := wait_not_answered d D x hx
  refine ⟨s, hs, fun hw he => ⟨fun hd => ?_, fun hwo => (hc hw).2 (by simp [he, hwo])⟩⟩
  rcases (hc hw).1 hd with h | h
  · exact h
  · simp [he] at h

/-- Law (18.55): a wait whose `expect` lists `wait_timeout` and that timed out goes on: not skipped, its `when`
determined, its values bound and with no `end`, it is decided `done`, and every later step reads its `code` as the
value `wait_timeout`. Any other end of the wait (`wo = none`: the record gone, the read refused) stays `incident`. -/
theorem wait_timeout_expected_goes_on (d : List Step) (D : Data) (x : ℕ × Dec) (hx : x ∈ run d D) :
    ∃ s, d[x.1]? = some s ∧ (s.wait = true → s.expect = true →
      (D.wo x.1 = some false → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        valsOk (ranBefore (run d D) x.1) s.vals = true → s.end? = none →
        x.2 = .done ∧ ∀ i, x.1 < i → bindR D (ranBefore (run d D) i) (.out x.1 codeO) = .one (some (some timeoutQ))) ∧
      (D.wo x.1 = none → x.2 ≠ .skipped → x.2 ≠ .incident .when_ →
        valsOk (ranBefore (run d D) x.1) s.vals = true → x.2 = .incident .wait)) := by
  obtain ⟨s, hs, he⟩ := decision_binds_prefix d D x hx
  obtain ⟨s', hs', hc⟩ := wait_not_answered d D x hx
  rw [hs] at hs'; cases hs'
  refine ⟨s, hs, fun hw hex => ⟨fun hwo hsk hwh hv hend => ?_, fun hwo => (hc hw).2 (by simp [hwo])⟩⟩
  have ht : tail1 z0 D x.1 s (ranBefore (run d D) x.1) = .done := by
    simp [tail1, answered, hw, hex, hwo, hv, hend]
  have hd : x.2 = .done := by
    rw [he] at hsk hwh ⊢
    rcases dec1_cases D x.1 s (ranBefore (run d D) x.1) with ⟨-, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩ | ⟨k, -, -, h⟩
    · rw [h, ht]
    · exact absurd h hwh
    · exact absurd h hsk
    · rw [h, ht]
  refine ⟨hd, fun i hi => ?_⟩
  have hm : (x.1, Dec.done) ∈ run d D := by rw [← hd]; exact hx
  simp [bindR, ranBefore, hi, hm, hwo, codeO]

/-- Law (18.55): a wait that matched keeps no `code`: every later step reads `$steps.w.code` as empty, so
`ne null` is FALSE and `eq null` TRUE on it. -/
theorem wait_matched_no_code (d : List Step) (D : Data) (j : ℕ) (hj : (j, Dec.done) ∈ run d D)
    (hm : D.wo j = some true) (i : ℕ) (hi : j < i) :
    bindR D (ranBefore (run d D) i) (.out j codeO) = .one (some none) := by
  simp [bindR, ranBefore, hi, hj, hm]

/-- Law: "Một đầu ra `outcome`", always determined once the step is decided: a wait step whose `expect` does not list
`wait_timeout`, decided `done`, binds its `outcome` for every later step as the value `matched` (whatever output name
is read but `code`, which 18.55 gave the wait), never as "cannot be computed". -/
theorem wait_outcome_determined (d : List Step) (D : Data) (j : ℕ) (s : Step) (hj : (j, Dec.done) ∈ run d D)
    (hs : d[j]? = some s) (hw : s.wait = true) (hx : s.expect = false) (i o : ℕ) (hi : j < i) (ho : o ≠ codeO) :
    bindR D (ranBefore (run d D) i) (.out j o) = .one (some (some (outQ true))) := by
  obtain ⟨s', hs', hc⟩ := wait_timeout_is_incident d D (j, .done) hj
  simp only at hs' hc
  rw [hs] at hs'; cases hs'
  have hwo := (hc hw hx).1 (by simp)
  simp [bindR, ranBefore, hi, hj, hwo, ho]

/-- The draft's refund (§4): hold (a call reading `$input.id`), approval (a wait, when amount > 100), pay (a call
reading `$input.id` and `$steps.hold.hold_id`). -/
def refundW : List Step :=
  [⟨none, [.input 1], none, false, false⟩, ⟨some (amtGt 100), [], none, true, false⟩,
   ⟨none, [.input 1, .out 0 0], none, false, false⟩]

/-- Amount, every call answers, the approval's outcome `wo`. -/
def datW (amount : ℚ) (wo : Option Bool) : Data :=
  ⟨fun f => if f = 0 then some amount else some 7, fun _ _ => some 3, fun _ => true, fun j => if j = 1 then wo else none⟩

/-- Witness (draft §4): "Phiếu 50: `approval` bị bỏ qua, chi ngay. Phiếu 150: run chờ tới khi phiếu `approved` rồi chi
một lần; quá 72 giờ thì run thành `incident`": 50 skips the wait and pays; 150 approved pays once; 150 timed out is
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

/-- The refund with `expect: ["wait_timeout"]` on the approval (18.55): hold; approval (a wait, when amount > 100);
pay when `$steps.approval.code eq null` (matched); remind when `$steps.approval.code ne null` (timed out). -/
def refundWE : List Step :=
  [⟨none, [.input 1], none, false, false⟩, ⟨some (amtGt 100), [], none, true, true⟩,
   ⟨some ⟨[.out 1 codeO], .isNull (.inp 0)⟩, [.input 1, .out 0 0], none, false, false⟩,
   ⟨some ⟨[.out 1 codeO], .notNull (.inp 0)⟩, [.input 1], none, false, false⟩]

/-- Witness (18.55, the Go tests 2, 3 and 5): approved, the payout runs and the reminder is skipped; timed out, the
payout is skipped, the reminder runs and the run ends `done`; the request gone (another end) is still `incident`. -/
theorem refund_wait_expect :
    run refundWE (datW 150 (some true)) = [(0, .done), (1, .done), (2, .done), (3, .skipped)] ∧
      run refundWE (datW 150 (some false)) = [(0, .done), (1, .done), (2, .skipped), (3, .done)] ∧
      outcome (run refundWE (datW 150 (some false))) = .done ∧
      run refundWE (datW 150 none) = [(0, .done), (1, .incident .wait)] := by decide +kernel

/-! ## Controls -/

/-- Control: undetermined read as FALSE (`two`). With `look` mistakenly guarded (amount > 1000), a refund of 150 skips
`expire` and ends `done`: nothing expired, nothing paid, nobody told. z0 stops `incident` at `expire`. On the draft's
refund of 50 both readings agree, so the switch bites only on the undetermined `when`. -/
theorem two_valued_skips_expire :
    runG { two := true } (refund 1000) (dat 150 pending) = [(0, .skipped), (1, .done), (2, .skipped), (3, .skipped)] ∧
      outcome (runG { two := true } (refund 1000) (dat 150 pending)) = .done ∧
      run (refund 1000) (dat 150 pending) = [(0, .skipped), (1, .done), (2, .skipped), (3, .incident .when_)] ∧
      runG { two := true } (refund 100) (dat 50 pending) = run (refund 100) (dat 50 pending) := by decide +kernel

/-- Control: the old rule (L89 `step_not_run`, `strict`): a reference to a step that did not complete is a run error.
The draft's own refund of 50 becomes `incident` at `expire` instead of `done`. -/
theorem not_run_error_breaks_refund_50 :
    runG { strict := true } (refund 100) (dat 50 pending) =
      [(0, .done), (1, .skipped), (2, .skipped), (3, .incident .when_)] := by decide +kernel

/-- Control (18.55): `wait_timeout_is_incident` without its hypothesis `s.expect = false` is false: the refund whose
approval expects `wait_timeout` decides the timed-out approval `done`. -/
theorem expect_ignored_breaks :
    ¬ ∀ (d : List Step) (D : Data) (x : ℕ × Dec), x ∈ run d D → ∃ s, d[x.1]? = some s ∧ (s.wait = true →
      (x.2 = .done ∨ x.2 = .ended → D.wo x.1 = some true)) := by
  intro h
  obtain ⟨s, hs, hc⟩ := h refundWE (datW 150 (some false)) (1, .done) (by decide +kernel)
  simp only [refundWE, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs
  simp [datW] at hc

end Z0laws.FlowSteps

import Z0laws.FlowWait

/-!
# FlowMask: a run reads what its get shows: the input of a manual start, and the record a wait judges (story L-158c)

Source: the 15.8 reviews (`verdict-f2-sec` findings 2, 4, 5; `verdict-f2-spec` finding 1) and the lead's rulings
(FIX-F2): "the input of a manual start holds only the fields that BOTH the starter's masked get AND the flow account's
get show (intersection) ... The criteria are judged on that masked input, so a hidden field reads as undetermined
(three-valued: not met, never admitted)"; "`until` is judged on what the run's get shows (the run principal's mask); a
masked field is undetermined and the wait goes on to its deadline"; "`settle` tells a refused read
(`wait_read_refused`) from a gone record (`wait_record_gone`)".

Model.
1. A get's mask `m : ℕ → Bool` (`m f`: the field is shown). `mask m r` keeps the shown fields and reads every hidden one
   NULL (Go: absent from the answer, so `$input.f` and the record's `f` read NULL). Records and conditions are
   FlowWait's (`R`, `U`, three-valued `judge`).
2. A manual start (`manualStart`): the record as stored (`none`: no such record), whether the starter's get and the flow
   account's get accept it (`sOK r`, `fOK r`: functions of the STORED record, so their rows may read a hidden field),
   their masks (`ms`, `mf`), the trigger's criteria `crit`. The input is `startInput ms mf r = mask (ms ∧ mf) r`. The
   answer (`Ans`, Go's three refusals): `not_found` (no record, or the starter's get refuses), `flow_not_allowed`,
   `criteria_not_met`, or the run with the input.
3. The wait's read of its target as the run (`runRead`): no record: `gone`; a record the run's get refuses: `refused`;
   else `seen (mask m r)`. `endCode`: `gone` ends the wait `wait_record_gone`, `refused` `wait_read_refused`. FlowWait's
   `recs` is `viewOf` of this read: its laws (no lost wake, one outcome, timeout only if not TRUE, ...) are about what
   the run reads.

Laws.
* `manual_start_masked`: a run is made iff both gets accept and `crit` is TRUE on the input; the input holds no field
  hidden from either get and every field both show as stored.
* `hidden_never_steers_start`: two records that agree on the fields both gets show, and that both gets accept alike,
  give the same answer and the same input: the criteria never decide on a hidden field. `only_the_refusal_bit`: with
  the flow's admission free, the answers differ only by a `flow_not_allowed` (the bit the lead accepts, 2026-12-07).
* `hidden_field_undetermined`: a comparison on a hidden field is undetermined, so such criteria never accept and such
  an `until` never matches.
* `masked_never_steers_wait`: two records that agree on the fields the run's get shows give the same registration
  status and the same status after any settle.
* `masked_until_waits`: an `until` comparing a field the run's get hides keeps a waiting run waiting before its deadline
  (nothing sent) and times it out at the deadline (FlowWait `undetermined_keeps_waiting` on the run's read).
* `two_codes`: `wait_record_gone` exactly when no record is stored, `wait_read_refused` exactly when one is stored and
  the run's get refuses it. A table of `runRead` and `endCode`: FlowWait's `settle` is not wired to the code (its
  `gone` is both); its value is the control `refused_read_as_gone`, and Go's TestHiddenRecordIncident.
Witness: `oracle_closed` (part 1). Controls: `raw_input_oracle` (the input is the raw record: the hidden amount 700 is
stored and the criteria `100 < amount` answer 7 vs 700), `flow_admission_bit` (the flow's get row reads the hidden
amount: 7 `flow_not_allowed`, 700 `criteria_not_met`), `raw_until_decides_masked` (an `until` judged on the raw row
matches on a hidden field), `refused_read_as_gone` (a refused read folded into `gone`, as before 15.8's fix, gives
`wait_record_gone`).

What it does NOT say. Which fields a get shows (the `fields` of the get rows: `Policy`, `Records`); whether a get
admits (`FlowAuthority`, `Decisions`). That the starter's and the flow's reads are of one version of the record (one
transaction: a World item). The trigger path of an event start (its read is the flow account's get alone; the event's
writer is not asked).

The world the Go must make true (each a test).
* Manual start: `flow_not_allowed` stays a distinct answer (lead 2026-12-07; docs/deferred.md, low): the starter learns
  one bit of the flow account's read rows, never a value. The input is the intersection of the starter's masked get and the flow account's get, the criteria are
  judged on it, the 201 answer and every read of the run show only it (`TestManualStartInputIsMasked`: oracle 7 vs 700
  answers the same).
* A wait's registration and every settle read the target through the run's masked get (`ReadAs`) and judge `until` on
  that (`TestUntilIsJudgedOnWhatTheRunReads`); a refused read writes `ended_code = wait_read_refused`, a missing record
  `wait_record_gone` (`TestHiddenRecordIncident` asserts the code).
-/

namespace Z0laws.FlowMask

open Z0laws.Cond3
open Z0laws.FlowWait

/-- What a get shows: the shown fields as stored, every hidden field NULL. -/
def mask (m : ℕ → Bool) (r : R) : R :=
  ⟨fun f => if m f then r.v f else none, fun f => if m f then r.s f else none⟩

theorem mask_agree (m : ℕ → Bool) (r r' : R) (h : AgreeOff (fun f => !m f) r r') : mask m r = mask m r' := by
  have hv : ∀ f, m f = true → r.v f = r'.v f ∧ r.s f = r'.s f := fun f hf => h f (by simp [hf])
  simp only [mask, Rec.mk.injEq]
  constructor <;> funext f <;> by_cases hf : m f <;> simp [hf, hv]

/-- A comparison of a field with a literal: undetermined when the field is hidden. -/
theorem hidden_field_undetermined (m : ℕ → Bool) (r : R) (c : Cmp) (f : ℕ) (q : ℚ) (hf : m f = false) :
    FlowWait.judge (.cmp c (.col f) (.lit q)) (mask m r) = none ∧ FlowWait.judge (.cmp c (.lit q) (.col f)) (mask m r) = none := by
  simp [FlowWait.judge, evC, evE, cmpV, mask, hf]

/-! ## The input of a manual start -/

/-- The input: the fields both the starter's get and the flow account's get show. -/
def startInput (ms mf : ℕ → Bool) (r : R) : R := mask (fun f => ms f && mf f) r

/-- The answer of a manual start (Go: 404 `not_found`, 422 `flow_not_allowed`, 422 `criteria_not_met`, 201 with the
run's input). -/
inductive Ans
  | notFound
  | flowNotAllowed
  | criteriaNotMet
  | made (inp : R)

/-- Which answer, as a number (for the witnesses). -/
def Ans.tag : Ans → ℕ
  | .notFound => 0
  | .flowNotAllowed => 1
  | .criteriaNotMet => 2
  | .made _ => 3

/-- A manual start. `sOK r` and `fOK r`: whether the starter's get and the flow account's get accept the STORED record
`r` (their rows may read any field of it, hidden or not). No record, or the starter's get refuses: `not_found`; the
flow's get refuses: `flow_not_allowed`; `crit` not TRUE on the input: `criteria_not_met`; else the run with the input. -/
def manualStart (sOK fOK : R → Bool) (ms mf : ℕ → Bool) (crit : U) : Option R → Ans
  | none => .notFound
  | some r =>
    if sOK r = false then .notFound
    else if fOK r = false then .flowNotAllowed
    else if FlowWait.judge crit (startInput ms mf r) = some true then .made (startInput ms mf r)
    else .criteriaNotMet

/-- Rule (the mask of a manual start): a run is made with input `inp` exactly when the record is stored, both gets
accept it, the criteria are TRUE on the input, and the input is the intersection of the two masks; it holds no field
hidden from either get, and every field both show as stored. -/
theorem manual_start_masked (sOK fOK : R → Bool) (ms mf : ℕ → Bool) (crit : U) (raw : Option R) (inp : R) :
    (manualStart sOK fOK ms mf crit raw = .made inp ↔ ∃ r, raw = some r ∧ sOK r = true ∧ fOK r = true ∧
      FlowWait.judge crit (startInput ms mf r) = some true ∧ inp = startInput ms mf r) ∧
    (manualStart sOK fOK ms mf crit raw = .made inp → ∀ r, raw = some r → ∀ f,
      ((ms f = false ∨ mf f = false) → inp.v f = none ∧ inp.s f = none) ∧
      (ms f = true → mf f = true → inp.v f = r.v f ∧ inp.s f = r.s f)) := by
  have key : manualStart sOK fOK ms mf crit raw = .made inp ↔ ∃ r, raw = some r ∧ sOK r = true ∧ fOK r = true ∧
      FlowWait.judge crit (startInput ms mf r) = some true ∧ inp = startInput ms mf r := by
    cases raw with
    | none => simp [manualStart]
    | some r =>
      simp only [manualStart, Option.some.injEq, exists_eq_left']
      by_cases h1 : sOK r = false
      · simp [h1]
      · by_cases h2 : fOK r = false
        · simp [h1, h2]
        · by_cases h3 : FlowWait.judge crit (startInput ms mf r) = some true
          · have h1' : sOK r = true := by simpa using h1
            have h2' : fOK r = true := by simpa using h2
            simp only [h1', h2', h3, if_true, Bool.true_eq_false, if_false, Ans.made.injEq, true_and]
            exact eq_comm
          · simp [h1, h2, h3]
  refine ⟨key, fun hs r hr f => ?_⟩
  obtain ⟨r', hr', -, -, -, rfl⟩ := key.1 hs
  rw [hr] at hr'; cases hr'
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · rcases h with h | h <;> simp [startInput, mask, h]
  · simp [startInput, mask, h1, h2]

/-- Rule ("a hidden field never steers the criteria nor reaches the input"): two stored records that agree on every
field both gets show, and that both gets accept alike, give the same answer: the same run with the same input, or the
same refusal. The hypothesis on the admissions is the one bit the lead accepts (2026-12-07): the flow's get rows may
read a field the starter cannot see, and the starter then learns `flow_not_allowed` (control `flow_admission_bit`);
`only_the_refusal_bit` says that is all it learns. -/
theorem hidden_never_steers_start (sOK fOK : R → Bool) (ms mf : ℕ → Bool) (crit : U) (r r' : R)
    (h : AgreeOff (fun f => !(ms f && mf f)) r r') (hs : sOK r = sOK r') (hf : fOK r = fOK r') :
    manualStart sOK fOK ms mf crit (some r) = manualStart sOK fOK ms mf crit (some r') := by
  have e : startInput ms mf r = startInput ms mf r' := mask_agree _ r r' h
  simp only [manualStart, e, hs, hf]

/-- Rule ("the refusal bit and nothing more"): on two stored records that agree on every field both gets show and that
the starter's get admits alike, the answers are equal unless one of them is `flow_not_allowed`. -/
theorem only_the_refusal_bit (sOK fOK : R → Bool) (ms mf : ℕ → Bool) (crit : U) (r r' : R)
    (h : AgreeOff (fun f => !(ms f && mf f)) r r') (hs : sOK r = sOK r') :
    manualStart sOK fOK ms mf crit (some r) = manualStart sOK fOK ms mf crit (some r') ∨
      (manualStart sOK fOK ms mf crit (some r)).tag = 1 ∨ (manualStart sOK fOK ms mf crit (some r')).tag = 1 := by
  by_cases hf : fOK r = fOK r'
  · exact Or.inl (hidden_never_steers_start sOK fOK ms mf crit r r' h hs hf)
  · by_cases h1 : sOK r = false
    · left; simp [manualStart, h1, ← hs]
    · right
      cases h2 : fOK r
      · left; simp [manualStart, h1, h2, Ans.tag]
      · right
        have h3 : fOK r' = false := by rw [h2] at hf; simpa using Ne.symm hf
        have h4 : sOK r' ≠ false := by rwa [← hs]
        simp [manualStart, h3, h4, Ans.tag]

/-! ## The record a wait judges -/

/-- The wait's read of its target as the run. -/
inductive Read
  | gone
  | refused
  | seen (r : R)

/-- No record: `gone`; the run's get refuses it: `refused`; else what the run's get shows. -/
def runRead (ok : Bool) (m : ℕ → Bool) : Option R → Read
  | none => .gone
  | some r => if ok then .seen (mask m r) else .refused

/-- `flow_waits.ended_code`. -/
inductive Code | waitRecordGone | waitReadRefused
  deriving DecidableEq

def endCode : Read → Option Code
  | .gone => some .waitRecordGone
  | .refused => some .waitReadRefused
  | .seen _ => none

/-- What FlowWait's laws FlowWait.judge (`recs`): the record the run reads; a gone or refused read ends the wait (`gone`). -/
def viewOf : Read → Option R
  | .seen r => some r
  | _ => none

/-- Rule (two codes): `wait_record_gone` exactly when no record is stored; `wait_read_refused` exactly when one is
stored and the run's get refuses it; a read the run is allowed has no end code. -/
theorem two_codes (ok : Bool) (m : ℕ → Bool) (raw : Option R) :
    (endCode (runRead ok m raw) = some .waitRecordGone ↔ raw = none) ∧
    (endCode (runRead ok m raw) = some .waitReadRefused ↔ raw.isSome ∧ ok = false) ∧
    (endCode (runRead ok m raw) = none ↔ raw.isSome ∧ ok = true) := by
  cases raw <;> cases ok <;> simp [runRead, endCode]

/-- Rule (`until` on the masked record): two stored records that agree on every field the run's get shows give the
same registration status and the same status after any settle, whatever `until` reads. -/
theorem masked_never_steers_wait (g : Eng) (s : Store) (key : ℕ) (ok : Bool) (m : ℕ → Bool) (r r' : R)
    (h : AgreeOff (fun f => !m f) r r') (run : ℕ) (rp : Bool) (u : U) :
    regSt { s with recs := put s.recs key (viewOf (runRead ok m (some r))) } key u =
      regSt { s with recs := put s.recs key (viewOf (runRead ok m (some r'))) } key u ∧
    stOf (settle g { s with recs := put s.recs key (viewOf (runRead ok m (some r))) } run rp) run =
      stOf (settle g { s with recs := put s.recs key (viewOf (runRead ok m (some r'))) } run rp) run := by
  simp [runRead, mask_agree m r r' h]

/-- Rule ("a masked field is undetermined and the wait goes on to its deadline"): a waiting run whose `until` compares
a field the run's get hides, on the record the run reads, stays waiting before its deadline under a settle or a poll
(nothing sent), and times out at the deadline. -/
theorem masked_until_waits (g : Eng) (hg : Sound g) (s : Store) (run : ℕ) (w : Wait) (m : ℕ → Bool) (r : R)
    (c : Cmp) (f : ℕ) (q : ℚ) (hw : s.waits run = some w) (hs : w.st = .waiting)
    (hr : s.recs w.key = viewOf (runRead true m (some r))) (hu : w.u = .cmp c (.col f) (.lit q)) (hf : m f = false) :
    (∀ t, (t = .settle run ∨ t = .poll run) → s.now < w.dl →
      stOf (step g s t) run = some .waiting ∧ (step g s t).sent = s.sent) ∧
    (w.dl ≤ s.now → stOf (step g s (.settle run)) run = some .timeout) :=
  undetermined_keeps_waiting g hg s run w (mask m r) hw hs (by simpa [runRead, viewOf] using hr)
    (by rw [hu]; exact (hidden_field_undetermined m r c f q hf).1)

/-! ## Witnesses and controls -/

/-- A refund: field 3 is the amount. The starter's get hides it, the flow's shows it. -/
def amt : ℕ := 3
def refund (a : ℚ) : R := ⟨fun f => if f = amt then some a else none, fun _ => none⟩
def showAll : ℕ → Bool := fun _ => true
def hideAmt : ℕ → Bool := fun f => f != amt
/-- The criteria `100 < $input.amount`. -/
def big : U := .cmp .lt (.lit 100) (.col amt)

def yes : R → Bool := fun _ => true
/-- The flow's get row `allow read where 100 < amount`: it reads the field the starter's get hides. -/
def flowBig : R → Bool := fun r => FlowWait.judge big r == some true

/-- Witness (`hidden_never_steers_start`): "the amount hidden from the starter, both gets admitting: 7 and 700 both
answer `criteria_not_met` (the criteria read NULL); with the amount shown, 700 makes the run". -/
theorem oracle_closed :
    (manualStart yes yes hideAmt showAll big (some (refund 7))).tag = 2 ∧
    (manualStart yes yes hideAmt showAll big (some (refund 700))).tag = 2 ∧
    (manualStart yes yes showAll showAll big (some (refund 700))).tag = 3 := by
  decide +kernel

/-- Control (`hidden_never_steers_start`, the hypothesis `fOK r = fOK r'` dropped; the accepted bit): "the flow's
get row reads the hidden amount: 7 answers `flow_not_allowed`, 700 `criteria_not_met`: the starter learns whether
`100 < amount` through the flow's refusal, and nothing else (`only_the_refusal_bit`)". -/
theorem flow_admission_bit :
    (manualStart yes flowBig hideAmt showAll big (some (refund 7))).tag = 1 ∧
    (manualStart yes flowBig hideAmt showAll big (some (refund 700))).tag = 2 := by
  decide +kernel

/-- The start before the fix: the input is the raw record. -/
def rawStart (crit : U) : Option R → Option R
  | none => none
  | some r => if FlowWait.judge crit r == some true then some r else none

/-- Control (`manual_start_masked`, `hidden_never_steers_start`): "with the raw record as the input, both gets
admitting, a start answers 7 vs 700 on a field the starter's get hides, and stores the hidden 700". -/
theorem raw_input_oracle :
    (rawStart big (some (refund 7))).isNone = true ∧
    ((rawStart big (some (refund 700))).map fun r => r.v amt) = some (some 700) ∧
    AgreeOff (fun f => !(hideAmt f && showAll f)) (refund 7) (refund 700) := by
  refine ⟨by decide +kernel, by decide +kernel, fun f hf => ?_⟩
  have : f ≠ amt := by simpa [hideAmt, showAll] using hf
  simp [refund, this]

/-- Control (`masked_never_steers_wait`): "an `until` on the raw row matches on the hidden field and waits on another
value: two records equal on what the run reads part; on what the run reads, both wait". -/
theorem raw_until_decides_masked :
    stOf (exec z0 [.write 7 (some (recT (some 1))), .reg 0 1 7 uS 60]) 0 = some .matched ∧
    stOf (exec z0 [.write 7 (some (recT (some 2))), .reg 0 1 7 uS 60]) 0 = some .waiting ∧
    stOf (exec z0 [.write 7 (viewOf (runRead true hideAmt (some (recT (some 1))))), .reg 0 1 7 uS 60]) 0 =
      some .waiting := by
  decide +kernel

/-- Control (`two_codes`): "a refused read folded into `gone` (FlowWait's `none`, the code read from the view) ends
the wait `wait_record_gone`". -/
def foldedCode (rd : Read) : Option Code := if (viewOf rd).isNone then some .waitRecordGone else none

theorem refused_read_as_gone :
    foldedCode (runRead false showAll (some (refund 7))) = some .waitRecordGone ∧
    endCode (runRead false showAll (some (refund 7))) = some .waitReadRefused := by
  decide +kernel

end Z0laws.FlowMask

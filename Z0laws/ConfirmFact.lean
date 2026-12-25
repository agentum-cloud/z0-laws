import Z0laws.OnlyEffect

/-!
# ConfirmFact: a handler's own write that confirms a fact needs no row (story 18.48, D2 narrowed)

Source: hub `docs/round-table-85/synthesis.md`, correction 3 and owner decision 2 (Calvin, 2026-12-10): "D2 covers only
an action the handler owns and declares by name as confirming a fact. `Only` alone, or kind `unknown` alone, is not
enough. `invite`, `disable`, `factor_reset` and the other admin actions stay judged by the permission table." The
adversary's B3 (`docs/round-table-85/adversary.md`): those admin actions are permissions, run for a person through
`AsHandlerFor(h, p)`; a fact (`proof`, a confirmed factor) is the handler's own write with no person behind it. The
ruling of 2026-12-10 (L4): a fact a module establishes is the module's code, never a row.

Model. z0's judge after 18.27c is `OnlyEffect.guardedR`: the key check, Derive and the 404, the effect check, then the
rows. D2 is one stage between the effect check and the rows (`factStage`). It admits a write when all of these hold,
and hands on to the rows otherwise:
* the write's action `a` (named or derived: `actR`) is declared by name as confirming a fact (`Confirms`, a flag on
  `a`'s Only entry);
* `a`'s Only owner is a handler `m` (never core's route) and the request carries `m`'s mark (`Handler = m`);
* nobody is behind the request: no actor, kind `unknown`, no agent chain. With `m`'s mark this is exactly the request
  `AsHandler` of `m`'s issued handle builds (`fact_admit_is_holder`), on either transport (`write_back_default`);
* the write is an outer write (no parent): a Hook's inner write, even inside `m`'s own Do, is judged by the rows.
The stage stands before the rows, so no row, allow or deny, decides a fact write (RT85 `policy.md`: "whatever the rows
say"); it stands after the guards, so it skips none of them (`fact_skips_no_guard`).

World (the Go test list in the story's handoff): Go's stage reads the same request fields and the parent the judge
has; the assembly refuses a `Confirms` flag on an action the handler does not own (the stage asks the owner anyway, so
such a flag admits nothing here). From the review of 18.48 (L1 to L3), Go tests: `fact` does not read the op, so
only the action route (`POST /res/{id}/{action}`, or `Request.Move` on a PATCH) carries a confirming action to D2,
and a PUT or a DELETE that names it is not admitted by D2; an anonymous visitor through `AsHandlerFor` is `nullPrin`
(no actor, kind unknown, no via, no token), the test names that Principal, and identity confirms a fact for a visitor
only after its own check of the link or code; what a confirming write may contain (M1, the 18.48 Go row).
-/

namespace Z0laws.ConfirmFact

open Z0laws.ModuleWrite
open Z0laws.OnlyEffect
open Z0laws.Kinds (Kind)

variable {St W : Type}

/-- `Confirms r a`: the Only entry of action `a` on resource `r` declares, by the action's name, that `a` confirms a
fact (identity's `proof`, a confirmed factor). -/
abbrev Confirms := Nat → Nat → Bool

/-- D2's test on one write `x` with parent `par` (`none`: an outer write), its action read by `act`. -/
def fact (o : OnlyR) (cf : Confirms) (act : RW → Option Nat) (q : Req) (par : Option RW) (x : RW) : Bool :=
  match act x, q.handler with
  | some a, some m => cf x.w.res a && decide (o.act x.w.res a = some (.handler m)) && q.actor.isNone &&
      decide (q.kind = .unknown) && q.via.isNone && par.isNone
  | _, _ => false

/-- A stage that admits where `b` holds and hands on elsewhere. -/
def admitIf (b : Req → Option W → St → W → Bool) : Stage St W := fun q p s w => if b q p s w then some true else none

/-- `F` first, then the rows. -/
def orElse (F rows : Stage St W) : Stage St W := fun q p s w =>
  match F q p s w with
  | some b => some b
  | none => rows q p s w

def factStage (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) : Stage St RW :=
  admitIf fun q p s x => fact o cf (actR sch get s) q p x

/-- z0 after 18.48: L5's guards, then D2, then the rows. -/
def guardedD (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) (cr : Nat)
    (rows : Stage St RW) : Req → Option RW → St → RW → Bool :=
  guardedR sch get o cr (orElse (factStage sch get o cf) rows)

/-- Rows that let every write in: with them the judge answers "the guards pass". -/
def allowAll : Stage St W := fun _ _ _ _ => some true

/-- A guard never admits: it refuses or hands on. -/
def Refusing (g : Stage St W) : Prop := ∀ q p s w, g q p s w ≠ some true

/-! ## Lemmas -/

theorem judge_admitIf (b : Req → Option W → St → W → Bool) (rows : Stage St W) :
    ∀ gs : List (Stage St W), (∀ g ∈ gs, Refusing g) → ∀ q p s w,
      judge (gs ++ [orElse (admitIf b) rows]) q p s w =
        ((b q p s w && judge (gs ++ [allowAll]) q p s w) || judge (gs ++ [rows]) q p s w) := by
  intro gs
  induction gs with
  | nil =>
    intro _ q p s w
    cases hb : b q p s w <;> cases hr : rows q p s w <;> simp [judge, orElse, admitIf, allowAll, hb, hr]
  | cons g gs ih =>
    intro hg q p s w
    have hgr := hg g List.mem_cons_self q p s w
    cases hgq : g q p s w with
    | none =>
      simp only [List.cons_append, judge, hgq]
      exact ih (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) q p s w
    | some c =>
      cases c
      · simp [judge, hgq]
      · exact absurd hgq hgr

theorem judge_le_allow (rows : Stage St W) : ∀ (gs : List (Stage St W)) q p s w,
    judge (gs ++ [rows]) q p s w = true → judge (gs ++ [allowAll]) q p s w = true := by
  intro gs
  induction gs with
  | nil => intro q p s w _; rfl
  | cons g gs ih =>
    intro q p s w h
    simp only [List.cons_append, judge] at h ⊢
    cases hg : g q p s w with
    | none => rw [hg] at h; exact ih q p s w h
    | some c => rw [hg] at h; exact h

theorem guards_refusing (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cr : Nat) :
    ∀ g ∈ [keyStageR sch get o, dStageR sch get cr, fxStageR sch get o], Refusing g := by
  intro g hg q p s x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [keyStageR, onlyStage]; split <;> simp
  · simp only [dStageR]; split <;> simp
  · simp only [fxStageR]; split <;> simp

/-- The request `AsHandler` of a handle named `m` builds at instant `t`. -/
def holderReq (m t : Nat) : Req := ⟨none, .unknown, true, some m, some m, t, none, none⟩

/-- `AsHandlerFor(h, p)` with a principal that holds nothing builds `AsHandler(h)`'s request. -/
def nullPrin : Prin := ⟨none, .unknown, none, none⟩

/-! ## Laws -/

/-- Rule (D2's whole effect): "D2 admits exactly the facts that pass the guards; every other write is judged as
before". For ANY rows, the judge with D2 answers `fact && (the guards pass) || (the judge before D2, same rows)`. -/
theorem fact_then_rows (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) (cr : Nat)
    (rows : Stage St RW) (q : Req) (p : Option RW) (s : St) (x : RW) :
    guardedD sch get o cf cr rows q p s x =
      ((fact o cf (actR sch get s) q p x && guardedR sch get o cr allowAll q p s x) ||
        guardedR sch get o cr rows q p s x) :=
  judge_admitIf (fun q p s x => fact o cf (actR sch get s) q p x) rows _ (guards_refusing sch get o cr) q p s x

/-- Rule: "D2 skips no guard": whatever the rows, a write the judge with D2 admits passes the key check, Derive and
the 404, and the effect check. -/
theorem fact_skips_no_guard (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) (cr : Nat)
    (rows : Stage St RW) (q : Req) (p : Option RW) (s : St) (x : RW)
    (h : guardedD sch get o cf cr rows q p s x = true) : guardedR sch get o cr allowAll q p s x = true := by
  rw [fact_then_rows] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (Bool.and_eq_true_iff.1 h).2
  · exact judge_le_allow rows [keyStageR sch get o, dStageR sch get cr, fxStageR sch get o] q p s x h

/-- Rule (owner decision 2, the positive half): "an action the handler owns and declares by name as confirming a fact
admits that handler's own write with no row". With `h` issued by the assembly, its `AsHandler` request (and, for a
name with a Func, its write-back with no authority, the same request) writing an outer write whose action `a` is
`h`'s by Only and declared confirming, that passes the guards, is admitted under ANY rows, deny-all and none included. -/
theorem fact_admits_holder (r : Reg) (hr : r.ok) (t : Nat) (h : Handle) (hh : h ∈ r.modules)
    (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) (cr : Nat) (s : St) (x : RW) (a : Nat)
    (ha : actR sch get s x = some a) (hc : cf x.w.res a = true) (ho : o.act x.w.res a = some (.handler h.name))
    (hg : guardedR sch get o cr allowAll (holderReq h.name t) none s x = true) :
    build r t (.asModule h) = some (holderReq h.name t) ∧
    (h.name ∈ r.handlers → sendCtx r t (.writeBack h.name) none = some (holderReq h.name t)) ∧
    ∀ rows, guardedD sch get o cf cr rows (holderReq h.name t) none s x = true := by
  have hb : build r t (.asModule h) = some (holderReq h.name t) := by simp [build, hh, holderReq]
  refine ⟨hb, fun hn => ?_, fun rows => ?_⟩
  · obtain ⟨h', hh', hn', he, -⟩ := write_back_default r hr t h.name hn
    have : h' = h := (module_mark_unforgeable r hr t).2.2.1 h' hh' h hh hn'
    subst this
    rw [he]; exact hb
  · rw [fact_then_rows]
    have hf : fact o cf (actR sch get s) (holderReq h.name t) none x = true := by
      simp [fact, ha, holderReq, hc, ho]
    simp [hf, hg]

/-- Rule (owner decision 2, who): "`Only` alone, or kind `unknown` alone, is not enough": a request D2 admits carries
the mark of the handler `m` that owns the write's action by Only, the action is declared confirming, the write has no
parent, and the request is exactly `AsHandler`'s of THE handle the assembly issued for `m` (or `AsHandlerFor` of that
handle with a principal holding nothing, which builds the same request). -/
theorem fact_admit_is_holder (r : Reg) (hr : r.ok) (t : Nat) (src : Src) (q : Req) (hb : build r t src = some q)
    (o : OnlyR) (cf : Confirms) (act : RW → Option Nat) (p : Option RW) (x : RW) (hf : fact o cf act q p x = true) :
    p = none ∧ ∃ a h, act x = some a ∧ cf x.w.res a = true ∧ o.act x.w.res a = some (.handler h.name) ∧
      h ∈ r.modules ∧ (∀ h' ∈ r.modules, h'.name = h.name → h' = h) ∧ q = holderReq h.name t ∧
      (src = .asModule h ∨ src = .asModuleFor h nullPrin) := by
  unfold fact at hf
  split at hf
  · rename_i a m hax hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hf
    obtain ⟨⟨⟨⟨⟨hc, ho⟩, hac⟩, hk⟩, hv⟩, hp⟩ := hf
    obtain ⟨h, hh, hn, hs⟩ := (module_mark_unforgeable r hr t).1 src q m hb hq
    subst hn
    have huniq : ∀ h' ∈ r.modules, h'.name = h.name → h' = h :=
      fun h' hh' he => (module_mark_unforgeable r hr t).2.2.1 h' hh' h hh he
    refine ⟨hp, a, h, hax, hc, ho, hh, huniq, ?_⟩
    rcases hs with rfl | ⟨pp, rfl⟩
    · obtain ⟨-, rfl⟩ := build_eq hb
      exact ⟨rfl, .inl rfl⟩
    · obtain ⟨-, hok, rfl⟩ := build_eq hb
      obtain ⟨pa, pk, pv, pt⟩ := pp
      simp only at hac hk hv
      subst hac hk hv
      have : pt = none := by simpa [Prin.ok] using hok
      subst this
      exact ⟨rfl, .inr rfl⟩
  · cases hf

/-- Rule (owner decision 2, the rest is judged by rows): for ANY rows, the judge with D2 answers as the judge before it
(1) on a write whose action is not declared confirming, though its handler owns it by Only (`disable`, `invite`,
`factor_reset`, `enable`, `end_sessions`, every admin action), whoever sends it; (2) on every request that is not
`AsHandler`'s of an issued handle: a network request or `As(p)` (no mark: kind `unknown` alone), `AsHandlerFor(h, p)`
with a person or an agent behind it (the admin's Do); (3) on a Hook's inner write. -/
theorem rows_judge_the_rest (r : Reg) (hr : r.ok) (t : Nat) (src : Src) (q : Req) (hb : build r t src = some q)
    (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR) (cf : Confirms) (cr : Nat) (rows : Stage St RW)
    (p : Option RW) (s : St) (x : RW) :
    ((∀ a, actR sch get s x = some a → cf x.w.res a = false) →
      guardedD sch get o cf cr rows q p s x = guardedR sch get o cr rows q p s x) ∧
    ((∀ h, src ≠ .asModule h ∧ src ≠ .asModuleFor h nullPrin) →
      guardedD sch get o cf cr rows q p s x = guardedR sch get o cr rows q p s x) ∧
    (p.isSome = true → guardedD sch get o cf cr rows q p s x = guardedR sch get o cr rows q p s x) := by
  have key : fact o cf (actR sch get s) q p x = false →
      guardedD sch get o cf cr rows q p s x = guardedR sch get o cr rows q p s x := by
    intro hf; rw [fact_then_rows, hf]; simp
  refine ⟨fun hc => key ?_, fun hs => key ?_, fun hp => key ?_⟩
  · rw [Bool.eq_false_iff]; intro hf
    obtain ⟨-, a, h, ha, hca, -⟩ := fact_admit_is_holder r hr t src q hb o cf _ p x hf
    rw [hc a ha] at hca; cases hca
  · rw [Bool.eq_false_iff]; intro hf
    obtain ⟨-, a, h, -, -, -, -, -, -, hsrc⟩ := fact_admit_is_holder r hr t src q hb o cf _ p x hf
    rcases hsrc with e | e
    · exact (hs h).1 e
    · exact (hs h).2 e
  · rw [Bool.eq_false_iff]; intro hf
    obtain ⟨hp0, -⟩ := fact_admit_is_holder r hr t src q hb o cf _ p x hf
    rw [hp0] at hp; cases hp

/-- Rule (L4 to L5 kept): for a Do whose rule is the judge with D2, under `New`, every entry, fn's or a Hook's, whose
record holds the effect of an Only action of owner `m` was made for `m` (`OnlyEffect.only_effect_do`). -/
theorem only_effect_kept {H : Type} (e : Eng St RW H) (sch : Nat → Sch) (get : St → RW → Option Rec) (o : OnlyR)
    (cf : Confirms) (cr : Nat) (rows : Stage St RW) (q : Req) (hwf : wf sch o.enc cr)
    (he : ∀ p s x, e.c.rule q p s x = guardedD sch get o cf cr rows q p s x) :
    ∀ fn db db', e.run q fn db = some db' → ∃ new, e.Leaves q db db' new ∧
      ∀ y ∈ new, ∀ a ∈ (sch y.2.2.w.res).moves, ∀ m, o.act y.2.2.w.res a.name = some m →
        effect (sch y.2.2.w.res) a (get y.2.1 y.2.2) y.2.2.w.new = true → ownerOf q y.1 y.2.2 = some m :=
  only_effect_do e sch get o cr (orElse (factStage sch get o cf) rows) q hwf he

/-! ## Witnesses and controls

Resource 6 `user`, owned actions with no Enum: 5 `proof` (declared confirming), 20 `disable`, 21 `invite`, 22
`factor_reset`, all four Only(identity = handler 7, `idH`). Resource 4 has no Only. Requests from `ModuleWrite`: `qM`
is `AsHandler(idH)`, `qMA` is `AsHandlerFor(idH, alice)` (a person), and `qU` is a network request of a principal with
no actor and kind `unknown`. -/

def mvOf (n : Nat) : Mv := ⟨n, none, none, [], []⟩
def schU : Nat → Sch := fun _ => ⟨[mvOf 5, mvOf 20, mvOf 21, mvOf 22], fun _ => 0, fun _ => []⟩
def oU : OnlyR :=
  ⟨fun _ _ => none, fun r a => if r = 6 ∧ (a = 5 ∨ a = 20 ∨ a = 21 ∨ a = 22) then some (.handler 7) else none⟩
def cfU : Confirms := fun r a => decide (r = 6 ∧ a = 5)
def sU : KS := [((6, 1), [0]), ((4, 1), [0])]
/-- `POST /users/1/{a}`. -/
def onU (a : Nat) : RW := ⟨⟨6, 3, [0], some a⟩, 1, none⟩
/-- A PATCH of record 1 of resource 4. -/
def xPlain : RW := ⟨⟨4, 2, [1], none⟩, 1, none⟩
def qU : Req := ⟨none, .unknown, false, none, none, 5, none, none⟩
def denyAll : Stage KS RW := fun _ _ _ _ => some false
def noRow : Stage KS RW := fun _ _ _ _ => none
def zD (rows : Stage KS RW) : Req → Option RW → KS → RW → Bool := guardedD schU getK oU cfU 1 rows

/-- Non-vacuity: identity's own `proof` is admitted with deny-all rows and with none, and its write-back with no
authority sends that request; on a missing record (404) it is refused, deny-all or not; identity's own `disable`,
`invite`, `factor_reset` are refused with no row (Only alone admits nothing); the admin's `disable` through identity's
Do is admitted by an allow row and refused without one; `proof` for a person is refused with no row. -/
theorem d2_witness :
    qM = holderReq idH.name 5 ∧
    build reg 5 (.asModule idH) = some qM ∧
    sendCtx regW 5 (.writeBack 7) none = some qM ∧
    zD denyAll qM none sU (onU 5) = true ∧
    zD noRow qM none sU (onU 5) = true ∧
    zD noRow qM none sU ⟨⟨6, 3, [0], some 5⟩, 2, none⟩ = false ∧
    zD noRow qM none sU (onU 20) = false ∧
    zD noRow qM none sU (onU 21) = false ∧
    zD noRow qM none sU (onU 22) = false ∧
    zD allowR qMA none sU (onU 20) = true ∧
    zD noRow qMA none sU (onU 20) = false ∧
    zD noRow qMA none sU (onU 5) = false := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- A mutant of D2's stage: `b` in place of `fact`. -/
def zM (b : Req → Option RW → KS → RW → Bool) (rows : Stage KS RW) : Req → Option RW → KS → RW → Bool :=
  guardedR schU getK oU 1 (orElse (admitIf b) rows)

/-- Only alone: the action is owned by the mark's handler. -/
def mOnly (q : Req) (_ : Option RW) (s : KS) (x : RW) : Bool :=
  match actR schU getK s x, q.handler with
  | some a, some m => decide (oU.act x.w.res a = some (.handler m))
  | _, _ => false

/-- Kind `unknown` alone. -/
def mUnknown (q : Req) (_ : Option RW) (_ : KS) (_ : RW) : Bool := q.actor.isNone && decide (q.kind = .unknown)

/-- Owned and declared, nobody-behind not asked. -/
def mPerson (q : Req) (_ : Option RW) (s : KS) (x : RW) : Bool :=
  match actR schU getK s x, q.handler with
  | some a, some m => cfU x.w.res a && decide (oU.act x.w.res a = some (.handler m))
  | _, _ => false

/-- `fact` without the parent check. -/
def mHook (q : Req) (_ : Option RW) (s : KS) (x : RW) : Bool := fact oU cfU (actR schU getK s) q none x

/-- Controls, each against the correct judge on the same input with the same rows. (1) Only alone lets `disable`
through with no row, for identity's own handle and for the admin's Do; (2) kind `unknown` alone lets a network
request with no actor PATCH a resource with no row; (3) without the nobody-behind check, `proof` for a person passes
with no row; (4) without the parent check, a Hook's inner `proof` inside identity's Do passes with no row; (5) D2 after
the rows: a deny row refuses identity's own `proof`. -/
theorem d2_controls :
    (zM mOnly noRow qM none sU (onU 20) = true ∧ zD noRow qM none sU (onU 20) = false) ∧
    (zM mOnly noRow qMA none sU (onU 20) = true ∧ zD noRow qMA none sU (onU 20) = false) ∧
    (zM mUnknown noRow qU none sU xPlain = true ∧ zD noRow qU none sU xPlain = false) ∧
    (zM mPerson noRow qMA none sU (onU 5) = true ∧ zD noRow qMA none sU (onU 5) = false) ∧
    (zM mHook noRow qM (some xPlain) sU (onU 5) = true ∧ zD noRow qM (some xPlain) sU (onU 5) = false) ∧
    (guardedR schU getK oU 1 (orElse denyAll (factStage schU getK oU cfU)) qM none sU (onU 5) = false ∧
      zD denyAll qM none sU (onU 5) = true) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end Z0laws.ConfirmFact

import Mathlib.Tactic
import Z0laws.Decisions

/-!
# SettingsApproval: a confirmed setting change applies exactly what the counted approvals approved (story 15.6)

Round table 98 and G6: `contrib/settings/approval.go` is deleted by G6; the setting's PATCH is then governed by
`ApprovalRequest.run_binds` (with `authors`), and this module goes with that file.

Source: `docs/policy-engine-draft.md` §2 (the refund: a proposal on the row, approvals as records, a move a row allows
when it counts enough approvals of the version it applies) and §8 of the hub; plan `tools/briefs/plan-156.md` §3.
A table is judged by `Cond3.judge`; permission tables are `Cond3.perm` (PRIORITY over `[deny, allow]`, default deny).
Who may propose, approve or confirm, how many approvals count, and whether the proposer is kept apart are rows of the
tables, never Go: the laws hold for every table that carries the two rows below, whatever its other rows say.

Model. Settings rows (`St.sets`, the row at index `i` has `id = i`): the stored `value`, the `proposed_value`, and
the record `version`, bumped by every write. Approvals (`St.apprs`, resource `setting_approvals`): `setting_id`,
`record_version` (sent by the approver), `created_by` (stamped), and a ghost `seen`: the proposed value of the setting
when the approval was written. Events, each judged by a table: `write k p c` (a direct write of `value`), `propose k p
c` (writes `proposed_value`), `confirm k p c` (writes `value` from `$old.proposed_value`; `c` is a value the request
body carries, which z0 ignores), all three judged by the settings table `tS` on the setting's row with the request
bound into it (`act`, `actor`, as Bind makes `$request.action` and `$actor.id` literals); `approve k p n` creates an
approval of setting `k` at `record_version` `n`, judged by the approvals table `tA` on the new record (`$new`). A
confirm needs a pending proposal (the move's from-state, `proposed_value not null`) and leaves it in place.

The three rows (DATA; the documented `examples/settings-approval` rows):
- `createRow` on `setting_approvals` (deny): `$request.action eq create and count(settings where id eq
  $new.setting_id and version eq $new.record_version) ne 1`: an approval is created only at the setting's current
  version.
- `confirmRow m` on `settings` (deny): `$request.action eq confirm and count(setting_approvals where setting_id eq
  $record.id and record_version eq $old.version) lt m`, for a count `m ≥ 1` (more rows, such as a separation row that
  counts only approvals by someone other than the proposer, are further deny rows and only refuse more).
- `needsRow K` on `settings` (deny, `needs-approval`): `$request.action eq write and key in K`: a key that needs
  approval is never written directly.

Laws.
- `approval_binds_version` (`inv_run`): in every reachable state, an approval names a stored setting, its
  `record_version` is at most the setting's version, and equal only when the approval saw the current proposed value.
- `confirm_applies_approved`: an accepted `confirm` of `k` writes exactly `value := proposed_value` of the version it
  read, bumps the version and changes nothing else (no other setting, no approval, the proposal kept, the body's
  value ignored); at least `m` approvals cite that version, and every approval citing it saw exactly that proposed
  value. "m approvals" are m approvers only under the unique (`setting_id`, `record_version`, `created_by`) (World).
- `value_changes_only_by_confirm`: under `needsRow K`, every accepted step that changes the `value` of a row whose key
  is in `K` is a `confirm` of that row, so `confirm_applies_approved` applies to it.
Non-vacuity: `settings_approval_story`. Controls: `future_version_breaks` (the approvals table without `createRow`:
an approval of version v+1, then an edit to v+1, counts for content it never saw), `body_value_breaks` (the confirm
takes the value from the body: applies 9, approved 5), `no_bump_breaks` (a proposal that keeps the version: the
approval of 5 counts for 6), `direct_write_breaks` (without `needsRow` a governed key is written with no approval).

What it does NOT say: who may write, propose, approve or confirm, or the kinds (rows, not modelled: the laws hold for
any); bounds (`Settings`); the proposal of a reset (`proposed_value` null is "nothing pending" here); reads; the
DELETE (reset) and the restore of a row, which change the value in force too: not covered here, the Go row
`needs-approval-delete` lists them for the keys in `K`; the force path, an operator command outside every row by design,
logged in `z0_operator_log` (Go test `TestForceCarriesNoApprovalOver`); the table in force and its activation (`Decisions`: fixed `tS` and `tA` here).

The world the Go must make true: every write of a setting row (value, proposal, confirm) bumps `version` in the same
transaction; the id of a setting row is never reused (UUID v4, 409 on a used id, no purge), and a delete or restore
does not change `proposed_value` without bumping `version`; the unique (`setting_id`, `record_version`, `created_by`)
on `setting_approvals`, so the `m` approvals `confirmRow m` counts are `m` actors; the row's `key` is immutable;
approvals are append-only (no update; `setting_id`, `record_version` and
`created_by` immutable); `created_by` is stamped from the principal; the `setting_approvals` create and the `confirm`
each read the settings rows and the approvals in their own SERIALIZABLE transaction; the confirm writes `value` from
the stored `proposed_value` and never from the body; `id` is unique per setting row.
-/

namespace Z0laws.SettingsApproval

open Z0laws.Cond3
open Z0laws.Decisions (allK_some2 allK_some3)

/-- Fields: of a setting (`id`, `ver`), of an approval (`sid`, `rv`, `cby`), and the bound request (`act`,
`actor`). -/
inductive SF | id | key | sid | rv | cby | ver | act | actor
  deriving DecidableEq
inductive SR | approvals | settings
  deriving DecidableEq

abbrev Actor := ℕ
abbrev Val := ℕ

structure Sv where
  id : ℕ
  key : ℕ
  value : Option Val
  prop : Option Val
  ver : ℕ
  deriving DecidableEq

structure Ap where
  sid : ℕ
  rv : ℕ
  by_ : Actor
  /-- Ghost: the proposed value of the setting when the approval was written. -/
  seen : Option Val
  deriving DecidableEq

structure St where
  sets : List Sv
  apprs : List Ap

inductive Act
  | write (k : ℕ) (p : Actor) (c : Val)
  | propose (k : ℕ) (p : Actor) (c : Val)
  | approve (k : ℕ) (p : Actor) (n : ℕ)
  | confirm (k : ℕ) (p : Actor) (c : Val)

def actWrite : ℚ := 1
def actPropose : ℚ := 2
def actConfirm : ℚ := 3
def actCreate : ℚ := 4

def setRec (y : Sv) : Rec SF :=
  ⟨fun | .id => some (y.id : ℚ) | .key => some (y.key : ℚ) | .ver => some (y.ver : ℚ) | _ => none, fun _ => none⟩

def apprRec (a : Ap) : Rec SF :=
  ⟨fun | .sid => some (a.sid : ℚ) | .rv => some (a.rv : ℚ) | .cby => some (a.by_ : ℚ) | _ => none, fun _ => none⟩

def dbOf (s : St) : DB SF SR
  | .approvals => s.apprs.map apprRec
  | .settings => s.sets.map setRec

/-- The setting `y` as the record decided, with the request bound into it. -/
def recS (y : Sv) (act : ℚ) (p : Actor) : Rec SF :=
  ⟨fun | .id => some (y.id : ℚ) | .key => some (y.key : ℚ) | .ver => some (y.ver : ℚ) | .act => some act
       | .actor => some (p : ℚ) | _ => none, fun _ => none⟩

/-- The new approval (`$new`) as the record decided. -/
def recA (k n : ℕ) (p : Actor) : Rec SF :=
  ⟨fun | .sid => some (k : ℚ) | .rv => some (n : ℚ) | .cby => some (p : ℚ) | .act => some actCreate
       | .actor => some (p : ℚ) | _ => none, fun _ => none⟩

/-- The table `t` allows the request on record `r`. -/
def allows (t : Table SF SR) (s : St) (r : Rec SF) : Bool :=
  decide ((judge t (dbOf s) r).map Prod.fst = some allow)

/-- The choice the control varies: the confirm takes its value from the body. -/
structure Eng where
  bodyVal : Bool
  /-- A proposal that keeps the version (world item: every write bumps it). -/
  noBump : Bool

def z0 : Eng := ⟨false, false⟩

def upd (s : St) (k : ℕ) (y : Sv) : St := { s with sets := s.sets.set k y }

def step (g : Eng) (tS tA : Table SF SR) (s : St) : Act → Option St
  | .write k p c => match s.sets[k]? with
    | some y => if allows tS s (recS y actWrite p) then some (upd s k { y with value := some c, ver := y.ver + 1 })
      else none
    | none => none
  | .propose k p c => match s.sets[k]? with
    | some y => if allows tS s (recS y actPropose p) then
      some (upd s k { y with prop := some c, ver := if g.noBump then y.ver else y.ver + 1 })
      else none
    | none => none
  | .approve k p n =>
    if allows tA s (recA k n p) then some { s with apprs := ⟨k, n, p, (s.sets[k]?).bind Sv.prop⟩ :: s.apprs }
    else none
  | .confirm k p c => match s.sets[k]? with
    | some y => match y.prop with
      | some v => if allows tS s (recS y actConfirm p) then
          some (upd s k { y with value := some (if g.bodyVal then c else v), ver := y.ver + 1 })
        else none
      | none => none
    | none => none

def run (g : Eng) (tS tA : Table SF SR) : St → List Act → Option St
  | s, [] => some s
  | s, e :: es => match step g tS tA s e with
    | none => none
    | some s' => run g tS tA s' es

/-! ## The two rows -/

/-- `count(settings where id eq $new.setting_id and version eq $new.record_version)`. -/
def cntS : Ex SF SR :=
  .ag .count .settings .id (.all [.cmp .eq (.col .id) (.outer .sid), .cmp .eq (.col .ver) (.outer .rv)])

/-- The create row of `setting_approvals` (deny): an approval not at the setting's current version. -/
def createRow : Cond SF SR := .all [.cmp .eq (.col .act) (.lit actCreate), .cmp .ne cntS (.lit 1)]

/-- `count(setting_approvals where setting_id eq $record.id and record_version eq $old.version)`. -/
def cntA : Ex SF SR :=
  .ag .count .approvals .sid (.all [.cmp .eq (.col .sid) (.outer .id), .cmp .eq (.col .rv) (.outer .ver)])

/-- The confirm row of `settings` (deny): fewer than `m` approvals of the version the confirm reads. -/
def confirmRow (m : ℕ) : Cond SF SR := .all [.cmp .eq (.col .act) (.lit actConfirm), .cmp .lt cntA (.lit m)]

def lits (K : List ℕ) : List (Ex SF SR) := K.map fun (k : ℕ) => Ex.lit ((k : ℕ) : ℚ)

/-- The `needs-approval` row of `settings` (deny): a direct write of a key in `K`. -/
def needsRow (K : List ℕ) : Cond SF SR := .all [.cmp .eq (.col .act) (.lit actWrite), .isIn (.col .key) (lits K)]

def CarriesN (K : List ℕ) (t : Table SF SR) : Prop := ∃ ins rows, t = perm ins rows ∧ (false, needsRow K) ∈ rows

def CarriesA (t : Table SF SR) : Prop := ∃ ins rows, t = perm ins rows ∧ (false, createRow) ∈ rows
def CarriesC (m : ℕ) (t : Table SF SR) : Prop := ∃ ins rows, t = perm ins rows ∧ (false, confirmRow m) ∈ rows

lemma cntS_eval (env : Env) (s : St) (k n : ℕ) (p : Actor) :
    evE env (dbOf s) (recA k n p) (recA k n p) cntS =
      some (some ((s.sets.filter fun y => y.id = k ∧ y.ver = n).length : ℚ)) := by
  have hw : ∀ y : Sv, evC env (dbOf s) (recA k n p) (setRec y)
      (.all [.cmp .eq (.col .id) (.outer .sid), .cmp .eq (.col .ver) (.outer .rv)]) =
      some (decide (y.id = k ∧ y.ver = n)) := by
    intro y
    simp only [evC, evL, evE, setRec, recA, Option.join_some, cmpV, allK_some2, Cmp.test]
    by_cases h1 : y.id = k <;> by_cases h2 : y.ver = n <;> simp [h1, h2]
  simp only [cntS, evE, dbOf, List.all_map, Function.comp_def, hw, Option.isSome_some, List.filter_map,
    aggV, List.length_map]
  simp

lemma createRow_eval (env : Env) (s : St) (k n : ℕ) (p : Actor) :
    evC env (dbOf s) (recA k n p) (recA k n p) createRow =
      some (((s.sets.filter fun y => y.id = k ∧ y.ver = n).length : ℚ) != 1) := by
  simp only [createRow, evC, evL]
  rw [cntS_eval]
  simp only [evE, recA, Option.join_some, cmpV, Cmp.test, allK_some2]
  simp [actCreate]

lemma cntA_eval (env : Env) (s : St) (y : Sv) (act : ℚ) (p : Actor) :
    evE env (dbOf s) (recS y act p) (recS y act p) cntA =
      some (some ((s.apprs.filter fun a => a.sid = y.id ∧ a.rv = y.ver).length : ℚ)) := by
  have hw : ∀ a : Ap, evC env (dbOf s) (recS y act p) (apprRec a)
      (.all [.cmp .eq (.col .sid) (.outer .id), .cmp .eq (.col .rv) (.outer .ver)]) =
      some (decide (a.sid = y.id ∧ a.rv = y.ver)) := by
    intro a
    simp only [evC, evL, evE, apprRec, recS, Option.join_some, cmpV, allK_some2, Cmp.test]
    by_cases h1 : a.sid = y.id <;> by_cases h2 : a.rv = y.ver <;> simp [h1, h2]
  simp only [cntA, evE, dbOf, List.all_map, Function.comp_def, hw, Option.isSome_some, List.filter_map,
    aggV, List.length_map]
  simp

lemma confirmRow_eval (env : Env) (s : St) (y : Sv) (p : Actor) (m : ℕ) :
    evC env (dbOf s) (recS y actConfirm p) (recS y actConfirm p) (confirmRow m) =
      some (decide (((s.apprs.filter fun a => a.sid = y.id ∧ a.rv = y.ver).length : ℚ) < m)) := by
  simp only [confirmRow, evC, evL]
  rw [cntA_eval]
  simp only [evE, recS, Option.join_some, cmpV, Cmp.test, allK_some2]
  simp

lemma kOr_some (a b : Bool) : kOr (some a) (some b) = some (a || b) := by cases a <;> cases b <;> rfl

lemma isIn_eval (env : Env) (db : DB SF SR) (o r : Rec SF) (x : ℕ) (hx : r.v .key = some (x : ℚ)) :
    ∀ K : List ℕ, evC env db o r (.isIn (.col .key) (lits K)) = some (decide (x ∈ K))
  | [] => by simp [evC, evEs, anyK, lits]
  | k :: K => by
    have ih := isIn_eval env db o r x hx K
    simp only [evC, lits, List.map_cons, evEs, evE, hx, Option.join_some, anyK, List.foldr_cons] at ih ⊢
    rw [ih, cmpV, kOr_some]
    by_cases h : x = k
    · subst h; simp [Cmp.test]
    · have : (x : ℚ) ≠ (k : ℚ) := by exact_mod_cast h
      simp [Cmp.test, h, this]

lemma needsRow_eval (env : Env) (s : St) (y : Sv) (p : Actor) (K : List ℕ) :
    evC env (dbOf s) (recS y actWrite p) (recS y actWrite p) (needsRow K) = some (decide (y.key ∈ K)) := by
  simp only [needsRow]
  have ha : evC env (dbOf s) (recS y actWrite p) (recS y actWrite p) (.cmp .eq (.col .act) (.lit actWrite)) =
      some true := by simp [evC, evE, recS, cmpV, Cmp.test]
  rw [evC, evL, evL, evL, isIn_eval env _ _ _ y.key rfl K, ha, allK_some2]
  simp

/-! ## The invariant: an approval binds the version it cites -/

/-- What every reachable state keeps: the row at index `i` has id `i`; an approval names a stored setting, its
`record_version` is at most the setting's version, and equal only on the proposed value it saw. -/
structure SInv (s : St) : Prop where
  ids : ∀ (i : ℕ) (y : Sv), s.sets[i]? = some y → y.id = i
  appr : ∀ a ∈ s.apprs, ∃ y : Sv, s.sets[a.sid]? = some y ∧ a.rv ≤ y.ver ∧ (a.rv = y.ver → a.seen = y.prop)

lemma get_upd {s : St} {k : ℕ} {y : Sv} (hy : s.sets[k]? = some y) (y' : Sv) (i : ℕ) :
    (upd s k y').sets[i]? = if i = k then some y' else s.sets[i]? := by
  have hk : k < s.sets.length := (List.getElem?_eq_some_iff.1 hy).1
  simp only [upd, List.getElem?_set]
  by_cases h : i = k
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

/-- A write of one row that keeps its id and raises its version keeps the invariant. -/
lemma inv_upd {s : St} {k : ℕ} {y y' : Sv} (hi : SInv s) (hy : s.sets[k]? = some y) (hid : y'.id = y.id)
    (hv : y.ver < y'.ver) : SInv (upd s k y') := by
  refine ⟨fun i z hz => ?_, fun a ha => ?_⟩
  · rw [get_upd hy] at hz
    split_ifs at hz with h
    · cases hz; rw [hid, hi.ids k y hy, h]
    · exact hi.ids i z hz
  · obtain ⟨z, hz, hle, heq⟩ := hi.appr a ha
    rw [get_upd hy]
    by_cases h : a.sid = k
    · subst h; rw [hy] at hz; cases hz
      exact ⟨y', by simp, by omega, fun he => by omega⟩
    · exact ⟨z, by simp [h, hz], hle, heq⟩

/-- An approval accepted under `createRow` cites the current version of a stored setting. -/
lemma approve_current {tA : Table SF SR} (hA : CarriesA tA) {s : St} (hi : SInv s) {k n : ℕ} {p : Actor}
    (h : allows tA s (recA k n p) = true) : ∃ y, s.sets[k]? = some y ∧ y.ver = n := by
  obtain ⟨ins, rows, ht, hd⟩ := hA
  simp only [allows, decide_eq_true_eq, ht] at h
  have hf := ((decide_spec ins rows _ _).1 h).2 _ hd rfl
  rw [createRow_eval] at hf
  simp only [Option.some.injEq, bne_eq_false_iff_eq] at hf
  have hn : 1 ≤ (s.sets.filter fun y => y.id = k ∧ y.ver = n).length := by
    have : ((s.sets.filter fun y => y.id = k ∧ y.ver = n).length : ℚ) = (1 : ℕ) := by simpa using hf
    exact_mod_cast this.ge
  obtain ⟨y, hm⟩ := List.length_pos_iff_exists_mem.1 hn
  rw [List.mem_filter] at hm
  obtain ⟨hm, hp⟩ := hm
  simp only [decide_eq_true_eq] at hp
  obtain ⟨i, hi', hget⟩ := List.getElem_of_mem hm
  have hs : s.sets[i]? = some y := by rw [List.getElem?_eq_getElem hi', hget]
  have := hi.ids i y hs
  rw [hp.1] at this; subst this
  exact ⟨y, hs, hp.2⟩

theorem inv_step {tS tA : Table SF SR} (hA : CarriesA tA) {s s' : St} (hi : SInv s) (e : Act)
    (h : step z0 tS tA s e = some s') : SInv s' := by
  cases e with
  | write k p c =>
    simp only [step] at h
    cases hy : s.sets[k]? with
    | none => simp [hy] at h
    | some y =>
      simp only [hy] at h; split_ifs at h; cases h
      exact inv_upd hi hy rfl (by simp)
  | propose k p c =>
    simp only [step] at h
    cases hy : s.sets[k]? with
    | none => simp [hy] at h
    | some y =>
      simp only [hy, z0, Bool.false_eq_true, ite_false] at h; split_ifs at h; cases h
      exact inv_upd hi hy rfl (by simp)
  | confirm k p c =>
    simp only [step] at h
    cases hy : s.sets[k]? with
    | none => simp [hy] at h
    | some y =>
      simp only [hy] at h
      cases hp : y.prop with
      | none => simp [hp] at h
      | some v =>
        simp only [hp, z0, Bool.false_eq_true, ite_false] at h; split_ifs at h; cases h
        exact inv_upd hi hy rfl (by simp)
  | approve k p n =>
    simp only [step] at h
    split_ifs at h with ha; cases h
    obtain ⟨y, hy, hv⟩ := approve_current hA hi ha
    refine ⟨hi.ids, fun a hm => ?_⟩
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨y, hy, by simp [hv], fun _ => by simp [hy]⟩
    · exact hi.appr a hm

theorem inv_run {tS tA : Table SF SR} (hA : CarriesA tA) :
    ∀ (es : List Act) (s s' : St), SInv s → run z0 tS tA s es = some s' → SInv s'
  | [], s, s', hi, h => by cases h; exact hi
  | e :: es, s, s', hi, h => by
    simp only [run] at h
    cases hs : step z0 tS tA s e with
    | none => simp [hs] at h
    | some s1 => simp only [hs] at h; exact inv_run hA es s1 s' (inv_step hA hi e hs) h

/-- Rule: "an approval is created only at the setting's current version (a data row), and every write bumps the
version": from any state the invariant holds of (a start with no approvals does), in every state reached, an approval
whose `record_version` equals its setting's current `version` saw exactly the setting's current proposed value. -/
theorem approval_binds_version {tS tA : Table SF SR} (hA : CarriesA tA) (es : List Act) (s0 s : St) (h0 : SInv s0)
    (h : run z0 tS tA s0 es = some s) :
    ∀ a ∈ s.apprs, ∀ y, s.sets[a.sid]? = some y → a.rv = y.ver → a.seen = y.prop := by
  intro a ha y hy he
  obtain ⟨y', hy', -, hb⟩ := (inv_run hA es s0 s h0 h).appr a ha
  rw [hy] at hy'; cases hy'; exact hb he

/-! ## Law: a confirm applies exactly what the counted approvals approved -/

/-- Rule: "a confirm applies exactly the `proposed_value` of the version the counted approvals cite": under a
settings table carrying `confirmRow m` and an approvals table carrying `createRow`, in any state `s`
reached from a state the invariant holds of (a start with no approvals), an accepted `confirm k p c` read the setting
`y` with the pending proposal `v`; the new state is the old one with only `value := v` and the version bumped on row `k` (no other row, no approval, the proposal kept,
the body's `c` unused); at least `m` approvals cite `y`'s version (one at least for any `m ≥ 1`), and every approval
citing it saw exactly `v`; they are `m` actors under the unique (`setting_id`, `record_version`, `created_by`). -/
theorem confirm_applies_approved {tS tA : Table SF SR} {m : ℕ} (hC : CarriesC m tS)
    (hA : CarriesA tA) (es : List Act) {s0 s s' : St} (h0 : SInv s0) (hr : run z0 tS tA s0 es = some s)
    {k : ℕ} {p : Actor} {c : Val} (h : step z0 tS tA s (.confirm k p c) = some s') :
    ∃ y v, s.sets[k]? = some y ∧ y.prop = some v ∧
      s' = upd s k { y with value := some v, ver := y.ver + 1 } ∧
      m ≤ (s.apprs.filter fun a => a.sid = k ∧ a.rv = y.ver).length ∧
      ∀ a ∈ s.apprs, a.sid = k → a.rv = y.ver → a.seen = some v := by
  have hi := inv_run hA es s0 s h0 hr
  simp only [step] at h
  cases hy : s.sets[k]? with
  | none => simp [hy] at h
  | some y =>
    simp only [hy] at h
    cases hp : y.prop with
    | none => simp [hp] at h
    | some v =>
      simp only [hp, z0, Bool.false_eq_true, ite_false] at h
      split_ifs at h with hal
      cases h
      have hid : y.id = k := hi.ids k y hy
      obtain ⟨ins, rows, ht, hd⟩ := hC
      simp only [allows, decide_eq_true_eq, ht] at hal
      have hf := ((decide_spec ins rows _ _).1 hal).2 _ hd rfl
      rw [confirmRow_eval] at hf
      simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hf
      have hn : m ≤ (s.apprs.filter fun a => a.sid = y.id ∧ a.rv = y.ver).length := by exact_mod_cast hf
      rw [hid] at hn
      refine ⟨y, v, rfl, hp, by rw [hp], hn, fun a ha hs hr => ?_⟩
      obtain ⟨z, hz, -, hb⟩ := hi.appr a ha
      rw [hs, hy] at hz; cases hz
      rw [hb hr, hp]

/-! ## Law: a key that needs approval changes its value only by a confirm -/

/-- Rule: "a key that needs approval changes `value` only by an approved confirm": under a settings table carrying
`needsRow K`, every accepted step that changes the `value` of a row whose key is in `K` is a `confirm` of that row
(and so, under `confirmRow m` and `createRow`, `confirm_applies_approved` says what it applies). -/
theorem value_changes_only_by_confirm {tS tA : Table SF SR} {K : List ℕ} (hN : CarriesN K tS) {s s' : St} {e : Act}
    (h : step z0 tS tA s e = some s') {i : ℕ} {y y' : Sv} (hy : s.sets[i]? = some y) (hk : y.key ∈ K)
    (hy' : s'.sets[i]? = some y') (hv : y'.value ≠ y.value) : ∃ p c, e = .confirm i p c := by
  cases e with
  | write k p c =>
    exfalso
    simp only [step] at h
    cases hy0 : s.sets[k]? with
    | none => simp [hy0] at h
    | some y0 =>
      simp only [hy0] at h; split_ifs at h with hal; cases h
      rw [get_upd hy0] at hy'
      split_ifs at hy' with hik
      · subst hik; rw [hy] at hy0; cases hy0
        obtain ⟨ins, rows, ht, hd⟩ := hN
        simp only [allows, decide_eq_true_eq, ht] at hal
        have hf := ((decide_spec ins rows _ _).1 hal).2 _ hd rfl
        rw [needsRow_eval] at hf
        simp only [Option.some.injEq, decide_eq_false_iff_not] at hf
        exact hf hk
      · rw [hy] at hy'; cases hy'; exact hv rfl
  | propose k p c =>
    exfalso
    simp only [step] at h
    cases hy0 : s.sets[k]? with
    | none => simp [hy0] at h
    | some y0 =>
      simp only [hy0, z0, Bool.false_eq_true, ite_false] at h; split_ifs at h; cases h
      rw [get_upd hy0] at hy'
      split_ifs at hy' with hik
      · subst hik; rw [hy] at hy0; cases hy0; cases hy'; exact hv rfl
      · rw [hy] at hy'; cases hy'; exact hv rfl
  | approve k p n =>
    exfalso
    simp only [step] at h
    split_ifs at h; cases h
    rw [hy] at hy'; cases hy'; exact hv rfl
  | confirm k p c =>
    simp only [step] at h
    cases hy0 : s.sets[k]? with
    | none => simp [hy0] at h
    | some y0 =>
      simp only [hy0] at h
      cases hp : y0.prop with
      | none => simp [hp] at h
      | some v =>
        simp only [hp, z0, Bool.false_eq_true, ite_false] at h; split_ifs at h; cases h
        rw [get_upd hy0] at hy'
        split_ifs at hy' with hik
        · exact ⟨p, c, by rw [hik]⟩
        · rw [hy] at hy'; cases hy'; exact absurd rfl hv

/-! ## Witnesses and controls (persons 1, 2; settings 0 and 1 at version 0, nothing stored) -/

/-- A witness settings table: everyone may write, propose and confirm, and `confirmRow 1`. Not the shipped seed. -/
def tS1 : Table SF SR := perm [] [(true, .all []), (false, confirmRow 1)]

/-- A witness approvals table: everyone may approve, and `createRow`. -/
def tA1 : Table SF SR := perm [] [(true, .all []), (false, createRow)]

/-- The approvals table without `createRow`. -/
def tA0 : Table SF SR := perm [] [(true, .all [])]

/-- Setting 0 has key 10 (needs approval in `tSN`), setting 1 key 11. -/
def st0 : St := ⟨[⟨0, 10, none, none, 0⟩, ⟨1, 11, none, none, 0⟩], []⟩

theorem st0_inv : SInv st0 :=
  ⟨fun i y h => by
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp only [st0, List.length_cons, List.length_nil] at hlt
    interval_cases i <;> rfl, fun a h => by simp [st0] at h⟩

theorem tS1_carries : CarriesC 1 tS1 := ⟨[], _, rfl, by simp [tS1]⟩
theorem tA1_carries : CarriesA tA1 := ⟨[], _, rfl, by simp [tA1]⟩

def valOf (s : St) (k : ℕ) : Option Val := (s.sets[k]?).bind Sv.value

/-- Non-vacuity: person 1 proposes 5, person 2 approves version 1, the confirm applies 5 (the body's 9 ignored). An
approval of a stale version is refused; an approval followed by a new proposal does not count; a confirm with no
approval is refused; an approval of setting 1 does not count for setting 0. -/
theorem settings_approval_story :
    (run z0 tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 1, .confirm 0 1 9]).map (valOf · 0) = some (some 5) ∧
    run z0 tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 0] = none ∧
    run z0 tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 1, .propose 0 1 6, .confirm 0 1 0] = none ∧
    run z0 tS1 tA1 st0 [.propose 0 1 5, .confirm 0 1 0] = none ∧
    run z0 tS1 tA1 st0 [.propose 0 1 5, .propose 1 1 5, .approve 1 2 1, .confirm 0 1 0] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **future_version_breaks.** Without `createRow`: person 2 approves version 2 of setting 0 while version 1 holds the
proposal 7; person 1 proposes 8 (version 2); the confirm applies 8, which the one counted approval never saw (it saw
7). With `createRow` the approval of the future version is refused. -/
theorem future_version_breaks :
    (run z0 tS1 tA0 st0 [.propose 0 1 7, .approve 0 2 2, .propose 0 1 8, .confirm 0 1 0]).map
      (fun s => (valOf s 0, s.apprs.map fun a => (a.rv, a.seen))) = some (some 8, [(2, some 7)]) ∧
    run z0 tS1 tA1 st0 [.propose 0 1 7, .approve 0 2 2] = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **body_value_breaks.** The confirm takes its value from the body: 5 proposed and approved, the confirm applies 9;
z0 applies 5. -/
theorem body_value_breaks :
    (run ⟨true, false⟩ tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 1, .confirm 0 1 9]).map (valOf · 0) = some (some 9) ∧
    (run z0 tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 1, .confirm 0 1 9]).map (valOf · 0) = some (some 5) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **no_bump_breaks.** A proposal that keeps the version: person 1 proposes 5 (version stays 0), person 2 approves
version 0, person 1 proposes 6 (still version 0), the confirm applies 6, which the one counted approval never saw
(it saw 5). In z0 the same story (the approval at the current version, 1) is refused at the confirm. -/
theorem no_bump_breaks :
    (run ⟨false, true⟩ tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 0, .propose 0 1 6, .confirm 0 1 0]).map
      (fun s => (valOf s 0, s.apprs.map fun a => (a.rv, a.seen))) = some (some 6, [(0, some 5)]) ∧
    run z0 tS1 tA1 st0 [.propose 0 1 5, .approve 0 2 1, .propose 0 1 6, .confirm 0 1 0] = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A witness settings table with the `needs-approval` row for key 10. -/
def tSN : Table SF SR := perm [] [(true, .all []), (false, confirmRow 1), (false, needsRow [10])]

theorem tSN_carries : CarriesN [10] tSN ∧ CarriesC 1 tSN := ⟨⟨[], _, rfl, by simp [tSN]⟩, ⟨[], _, rfl, by simp [tSN]⟩⟩

/-- **direct_write_breaks.** Without `needsRow` (`tS1`), a direct write sets the governed key 10 (setting 0) to 9 with
no proposal and no approval. With it (`tSN`) that write is refused, a write of key 11 passes, and the approved path
still applies 5. -/
theorem direct_write_breaks :
    (run z0 tS1 tA1 st0 [.write 0 1 9]).map (valOf · 0) = some (some 9) ∧
    run z0 tSN tA1 st0 [.write 0 1 9] = none ∧
    (run z0 tSN tA1 st0 [.write 1 1 9]).map (valOf · 1) = some (some 9) ∧
    (run z0 tSN tA1 st0 [.propose 0 1 5, .approve 0 2 1, .confirm 0 1 9]).map (valOf · 0) = some (some 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.SettingsApproval

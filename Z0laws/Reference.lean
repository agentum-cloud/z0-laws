import Mathlib.Tactic

/-!
# References between records

A record may name other records (an order's `customer_id` names a customer). Records are deleted softly: a delete sets
`live` to false and keeps the row; "live" means not deleted. The engine makes exactly two checks:

* (A, Go `checkTargets` in `internal/engine/refs.go`) a create, an update (replace, patch) and a restore of record `i`
  succeed only if every target it names other than `i` itself is live at that moment, else 400 `unknown_reference`; a
  target equal to `i` is skipped: the write makes `i` live; an update of a live record reads only the
  targets of the Refs the write names, and a target it keeps is live by `Inv` (`updNamed`, `named_update_eq_step`);
* (B, Go `checkNotNamed`) a delete of a record `T` succeeds only if no live record other than `T` names `T`, else 409
  `referenced`; `T` naming itself is skipped: it goes with the delete (`self_naming_*`, `two_cycle_not_deletable`).

The law (`Inv`): every live record names only targets that exist and are live. `step_preserves` and `reachable_inv`
prove the two checks keep it; `drop_*` prove each check is needed; `write_skew_breaks_inv` proves that two commands
passing their checks on one snapshot break it, which is why the writes run above snapshot isolation (SERIALIZABLE).

A write whose Hook queues more writes (creates, updates, restores, deletes, each with its own queue, to a bounded depth;
`exec`, `exec_preserves`, `delete_chain_preserves`) makes, for a delete, check B of its target after its own queue, in
the same transaction; the old order, before the queue, refused the good case.

Erase (`POST /{plural}/{id}/erase`) is the one hard delete: it removes a DELETED record (Needs
`StateDeleted`) and makes check C: no stored record (live or deleted) other than it names it (Go: the `DELETE`'s foreign
keys, 23503 answered 409 `referenced`). It keeps `Inv` without C (a deleted record has no live referrer under `Inv`);
C keeps `InvStored`, a stored record names stored records only (`erase_preserves`, `drop_erase_check`). An erased id
answers no restore (`erased_no_restore`) and may be created again (`erased_id_reusable`, decided: no change).

Retention (section "Deletion times and the retention pass"): with the clock of each delete, a deleted referrer of a
deleted target was deleted no later than it (`deleted_before_target`); with erase windows monotone along references,
every referrer of a due record is due (`due_referrers_due`), so some due record always passes check C
(`due_erasable`): the pass is never blocked for good by whole commands. Controls: windows against the references block
it (`window_check_needed`); a Hook's cascade can store a deleted cycle that no erase passes
(`cascade_cycle_blocks_erase`). So the pass erases a SET in one statement (`Cmd.eraseSet`, check `CheckCS`; the erase
of one record is the set of one, `erase_set_of_one`): over transactions with Hook cascades to any depth
(`texec`, which is `exec H false true`, `texec_exec`), the set of all due records is closed and its erase passes
(`due_set_erasable`, witness `cascade_cycle_set_erased`, control `cascade_window_check_needed`). A round of the pass
takes at most `N` due seeds and ADDS every stored record that names a member, to a fixpoint (`Clo`): the closure of
due seeds is due, closed, and erased in one statement (`due_closure_erasable`), so the cap bounds the seeds and a due
set of any size is gone within as many rounds as records are due (`pass_rounds_erase_all`; a cap of one erases the
cycle, `cascade_cycle_one_seed_erased`). A member refused at its erase stays, with every member it names
(`drop_refused_closed`, control `drop_refused_alone_open`). Those transactions keep `InvStored` (`hreach_stored`).

Assumed, not proved: the database runs whole commands in one serial order (SERIALIZABLE; PostgreSQL's SSI provides it
when the reads named in `write_skew_breaks_inv` are made); a create needs an id with no stored record (an erased id
qualifies). Not proved: the SQL that implements the checks, and PostgreSQL's concurrency control.

The world the Go must make true for erase and retention:
1. Erase runs on a deleted record only, in ONE SERIALIZABLE transaction; its `DELETE` comes after the rows judged it
   and after its `in_use`, release and announce steps, so a refusal leaves nothing.
2. Check C is the `DELETE`'s foreign keys: every Ref column has one, 23503 answers 409 `referenced`; a Ref without a
   foreign key needs the same read in the transaction. A self reference goes with its row.
3. `deleted_at` follows the serial order of the deletes (`TReach`'s `T.now ≤ tm`). A clock read before the
   transaction may run behind it by the request's duration δ: then a referrer is due at most δ after its target, so
   one pass later; the pass is delayed, never blocked.
4. The windows are `Mono` (`CheckSetting`: `erase_after@r ≤ erase_after@t` per Ref edge, 0 read as never, in the
   transaction of the setting's write); the pass waits `max(w, F)` with `F` the outbox floor.
5. The pass erases closed sets (`due_closure_erasable`, `pass_rounds_erase_all`), and loops over resource groups, not
   resources (a group: resources closed under Ref edges both ways, so a cycle never spans two groups). A round of a
   group takes up to N due deleted records, oldest `deleted_at` first (the seeds: the cap bounds the seeds only), then
   ADDS every stored record that names a member, to a fixpoint (`Clo`; under `Mono` each one added is due). In the
   set's ONE SERIALIZABLE transaction, for each member and before the statement: the rows judge its erase, its
   `in_use` read, `ReleaseFile` for each File field (Files World), announce. A member refused there, or not due (the
   δ of item 3), stays stored, and so does every member it names, to a fixpoint (`drop_refused_closed`; dropping it
   alone leaves the set open, `drop_refused_alone_open`). The rest is removed by ONE SQL statement over every table
   of the group, a data-modifying CTE: `WITH d1 AS (DELETE FROM t1 WHERE id = ANY($1)), ... DELETE FROM tn WHERE id =
   ANY($n)` (two separate `DELETE`s of a cycle across two tables fail with 23503 on the first, measured on
   PostgreSQL 18). Each member's audit mask runs in its `AFTER DELETE` (Audit World 5), inside that statement. The
   foreign keys are NO ACTION, checked at the end of the statement. 23503 means "skip this group this round". Tests:
   a two-record cascade cycle across two resources (`cascade_cycle_set_erased`), and a due cycle longer than the cap
   erased in one round from one seed (`cascade_cycle_one_seed_erased`, with a cap of 1).
6. `keep_for@r` (the pass's soft delete, a `delete` with check B) is refused while an edge names `r`; not proved here.

The state is a total function `Id → Option Rec` (`none`: never used), so a write is one `Function.update`. One id
space: the Go code skips a target only of the record's own resource equal to its id, the same record as `t = i` here.
Check B's query is assumed to return a live record naming `T` other than `T` when one exists (the Go one reads two
rows). A purge (hard delete) needs check B and a ban on reusing purged ids. A migration adding a reference column to a
table with rows must itself establish `Inv` (a foreign key proves existence, not liveness).
-/

namespace Z0Laws.Reference

abbrev Id := ℕ

structure Rec where
  live : Bool
  refs : List Id

abbrev St := Id → Option Rec

def empty : St := fun _ => none

/-- `t` exists and is live. -/
def Live (s : St) (t : Id) : Prop := ∃ r, s t = some r ∧ r.live = true

/-- The invariant: every live record names only targets that exist and are live. -/
def Inv (s : St) : Prop := ∀ i r, s i = some r → r.live = true → ∀ t ∈ r.refs, Live s t

/-- Check A of a write making `i` live (Go `checkTargets`): every named target other than `i` itself is live. -/
def CheckA (s : St) (i : Id) (refs : List Id) : Prop := ∀ t ∈ refs, t ≠ i → Live s t

/-- Check B of a delete of `t` (Go `checkNotNamed`): no live record other than `t` names `t`. -/
def CheckB (s : St) (t : Id) : Prop := ∀ j r, s j = some r → r.live = true → j ≠ t → t ∉ r.refs

/-- Check C of an erase of `t` (Go: the `DELETE`'s foreign keys, 23503): no stored record other than `t`, live or
deleted, names `t`. -/
def CheckC (s : St) (t : Id) : Prop := ∀ j r, s j = some r → j ≠ t → t ∉ r.refs

/-- Check C of the erase of a set `S` in one statement (Go: one statement over the set, a data-modifying CTE across tables; PostgreSQL checks a NO ACTION
foreign key at the end of the statement, so members may name each other): no stored record outside `S` names a member
of `S`. -/
def CheckCS (s : St) (S : Set Id) : Prop := ∀ j r, s j = some r → j ∉ S → ∀ t ∈ r.refs, t ∉ S

open Classical in
/-- The state with every member of `S` removed. -/
noncomputable def wipe (s : St) (S : Set Id) : St := fun j => if j ∈ S then none else s j

/-- Every stored record, live or deleted, names only stored records (what a foreign key keeps). -/
def InvStored (s : St) : Prop := ∀ i r, s i = some r → ∀ t ∈ r.refs, s t ≠ none

inductive Cmd
  | create (i : Id) (refs : List Id) | update (i : Id) (refs : List Id) | delete (i : Id) | restore (i : Id)
  | erase (i : Id) | eraseSet (S : Set Id)

inductive Res | ok (s : St) | refused

/-- Which checks the engine makes; `Checks.all` is z0's engine, the others drop one check. -/
structure Checks where
  (create update delete restore erase : Bool := true)

def Checks.all : Checks := {}

open Classical in
/-- One whole command. Create needs an id with no stored record; update and delete a live record; restore and erase a
deleted one; erase removes the row. -/
noncomputable def step (ch : Checks) (s : St) : Cmd → Res
  | .create i refs =>
    if s i = none ∧ (ch.create → CheckA s i refs) then .ok (Function.update s i (some ⟨true, refs⟩))
    else .refused
  | .update i refs => match s i with
    | some r => if r.live ∧ (ch.update → CheckA s i refs) then
        .ok (Function.update s i (some ⟨true, refs⟩)) else .refused
    | none => .refused
  | .delete i => match s i with
    | some r => if r.live ∧ (ch.delete → CheckB s i) then
        .ok (Function.update s i (some ⟨false, r.refs⟩)) else .refused
    | none => .refused
  | .restore i => match s i with
    | some r => if r.live = false ∧ (ch.restore → CheckA s i r.refs) then
        .ok (Function.update s i (some ⟨true, r.refs⟩)) else .refused
    | none => .refused
  | .erase i => match s i with
    | some r => if r.live = false ∧ (ch.erase → CheckC s i) then .ok (Function.update s i none) else .refused
    | none => .refused
  | .eraseSet S =>
    if (∀ i ∈ S, ∃ r, s i = some r ∧ r.live = false) ∧ (ch.erase → CheckCS s S) then .ok (wipe s S) else .refused

/-- States reached from the empty state by successful commands, one after another. -/
inductive Reach (ch : Checks) : St → Prop
  | empty : Reach ch empty
  | step {s s' : St} (c : Cmd) : Reach ch s → step ch s c = .ok s' → Reach ch s'

/-- Writing a live record at `i` keeps every live target live. -/
lemma live_update {s : St} {t i : Id} (h : Live s t) (refs : List Id) :
    Live (Function.update s i (some ⟨true, refs⟩)) t := by
  by_cases hti : t = i
  · subst hti; exact ⟨⟨true, refs⟩, by simp, rfl⟩
  · obtain ⟨r, hr, hl⟩ := h; exact ⟨r, by simp [hti, hr], hl⟩

/-- The new record is live, names checked targets (or itself, now live), and every other record keeps its targets
live. -/
lemma inv_write {s : St} {i : Id} {refs : List Id} (hs : Inv s) (hA : CheckA s i refs) :
    Inv (Function.update s i (some ⟨true, refs⟩)) := by
  intro j r hj hl t ht
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
    by_cases hti : t = j
    · subst hti; exact ⟨⟨true, refs⟩, by simp, rfl⟩
    exact live_update (hA t ht hti) refs
  · rw [Function.update_of_ne hji] at hj; exact live_update (hs j r hj hl t ht) refs

/-- An erase keeps `Inv` under any checks: the erased record was deleted, so under `Inv` no live record names it. -/
lemma inv_erase {ch : Checks} {s s' : St} {i : Id} (hs : Inv s) (h : step ch s (.erase i) = .ok s') : Inv s' := by
  simp only [step] at h; split at h
  · rename_i r0 hr0
    split_ifs at h with hc; cases h
    intro j r hj hl t ht
    have hji : j ≠ i := by rintro rfl; simp at hj
    rw [Function.update_of_ne hji] at hj
    obtain ⟨r', hr', hl'⟩ := hs j r hj hl t ht
    have hti : t ≠ i := by rintro rfl; rw [hr0] at hr'; cases hr'; simp [hc.1] at hl'
    exact ⟨r', by simp [hti, hr'], hl'⟩
  · cases h

/-- The erase of a set keeps the invariant except at `P`, under any checks: every member was deleted, so no live
record names it unless it is in `P`. -/
lemma invEx_eraseSet {ch : Checks} {P : Set Id} {s s' : St} {S : Set Id}
    (hs : ∀ i r, s i = some r → r.live = true → ∀ u ∈ r.refs, u ∉ P → Live s u)
    (h : step ch s (.eraseSet S) = .ok s') : ∀ i r, s' i = some r → r.live = true → ∀ u ∈ r.refs, u ∉ P → Live s' u := by
  simp only [step] at h; split_ifs at h with hc; cases h
  intro j r hj hl u hu hup
  have hjS : j ∉ S := by intro hm; simp [wipe, hm] at hj
  simp only [wipe, hjS, if_false] at hj
  obtain ⟨r', hr', hl'⟩ := hs j r hj hl u hu hup
  have huS : u ∉ S := by
    intro hm; obtain ⟨r0, hr0, hl0⟩ := hc.1 u hm; rw [hr0] at hr'; cases hr'; simp [hl0] at hl'
  exact ⟨r', by simp [wipe, huS, hr'], hl'⟩

lemma inv_eraseSet {ch : Checks} {s s' : St} {S : Set Id} (hs : Inv s) (h : step ch s (.eraseSet S) = .ok s') :
    Inv s' :=
  fun j r hj hl u hu => invEx_eraseSet (P := ∅) (fun i r hi hl u hu _ => hs i r hi hl u hu) h j r hj hl u hu
    (Set.notMem_empty u)

/-- The erase of one record is the erase of the set of one: the same answer and the same state under any checks. -/
theorem erase_set_of_one (ch : Checks) (s : St) (i : Id) : step ch s (.eraseSet {i}) = step ch s (.erase i) := by
  have hw : wipe s {i} = Function.update s i none := by
    funext j; by_cases h : j = i <;> simp [wipe, h]
  have hc : CheckCS s {i} ↔ CheckC s i := by
    constructor
    · intro h j r hj hji ht; exact h j r hj hji i ht rfl
    · intro h j r hj hji t ht htS
      rw [Set.mem_singleton_iff] at htS hji; subst htS; exact h j r hj hji ht
  cases hs : s i with
  | none => simp [step, hs]
  | some r =>
    simp only [step, hs, hw]
    have hS : (∀ j ∈ ({i} : Set Id), ∃ r, s j = some r ∧ r.live = false) ↔ r.live = false := by simp [hs]
    by_cases h1 : r.live = false ∧ (ch.erase = true → CheckC s i)
    · rw [if_pos h1, if_pos ⟨hS.2 h1.1, fun h => hc.2 (h1.2 h)⟩]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨hS.1 h.1, fun h' => hc.1 (h.2 h')⟩)]

/-- Rule: "INV holds before and the command succeeds => INV holds after", for create, update, delete, restore and
erase (of one record or of a set). -/
theorem step_preserves {s s' : St} (c : Cmd) (hs : Inv s) (h : step Checks.all s c = .ok s') : Inv s' := by
  cases c with
  | create i refs =>
    simp only [step] at h; split_ifs at h with hc; cases h; exact inv_write hs (hc.2 rfl)
  | update i refs =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h; exact inv_write hs (hc.2 rfl)
    · cases h
  | restore i =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h; exact inv_write hs (hc.2 rfl)
    · cases h
  | delete i =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h
      intro j r hj hl t ht
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
      rw [Function.update_of_ne hji] at hj
      obtain ⟨r', hr', hl'⟩ := hs j r hj hl t ht
      by_cases hti : t = i
      · subst hti; exact absurd ht (hc.2 rfl j r hj hl hji)
      · exact ⟨r', by simp [hti, hr'], hl'⟩
    · cases h
  | erase i => exact inv_erase hs h
  | eraseSet S => exact inv_eraseSet hs h

/-- Rule: "any sequence of successful commands from the empty state keeps INV". A history is modelled as one serial
order of whole commands: that SERIALIZABLE gives such an order is an assumption of the model, not proved here. -/
theorem reachable_inv {s : St} (h : Reach Checks.all s) : Inv s := by
  induction h with
  | empty => intro i r hi; simp [empty] at hi
  | step c _ hst ih => exact step_preserves c ih hst

/-! ## Concrete traces: ids `1` (an order) and `2` (a customer) -/

/-- The customer, live, naming nothing. -/
noncomputable def sC : St := Function.update empty 2 (some ⟨true, []⟩)
/-- The order, live, naming the live customer. -/
noncomputable def sOC : St := Function.update sC 1 (some ⟨true, [2]⟩)
/-- The order deleted, the customer live. -/
noncomputable def sOd : St := Function.update sOC 1 (some ⟨false, [2]⟩)
/-- Both deleted: a deleted order names a deleted customer. -/
noncomputable def sBoth : St := Function.update sOd 2 (some ⟨false, []⟩)

lemma reach_sC (ch : Checks) : Reach ch sC :=
  .step (.create 2 []) .empty (by simp [step, empty, CheckA, sC])

lemma reach_sOC (ch : Checks) : Reach ch sOC :=
  .step (.create 1 [2]) (reach_sC ch) (by simp [step, sC, empty, CheckA, Live, sOC])

lemma checkB_sOC_1 : CheckB sOC 1 := by
  intro j r hj _ _; unfold sOC sC at hj
  by_cases h1 : j = 1
  · subst h1; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp
  by_cases h2 : j = 2
  · subst h2; simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, Function.update_of_ne,
      Function.update_self, Option.some.injEq] at hj; subst hj; simp
  simp [h1, h2, empty] at hj

lemma reach_sOd (ch : Checks) : Reach ch sOd :=
  have h1 : sOC 1 = some ⟨true, [2]⟩ := by simp [sOC]
  .step (.delete 1) (reach_sOC ch) (by simp [step, h1, checkB_sOC_1, sOd])

lemma checkB_sOd_2 : CheckB sOd 2 := by
  intro j r hj hl _; unfold sOd sOC sC at hj
  by_cases h1 : j = 1
  · subst h1; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
  by_cases h2 : j = 2
  · subst h2; simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, Function.update_of_ne,
      Function.update_self, Option.some.injEq] at hj; subst hj; simp
  simp [h1, h2, empty] at hj

lemma reach_sBoth (ch : Checks) : Reach ch sBoth :=
  have h2 : sOd 2 = some ⟨true, []⟩ := by simp [sOd, sOC, sC]
  .step (.delete 2) (reach_sOd ch) (by simp [step, h2, checkB_sOd_2, sBoth])

/-- In `s`, live record `i` names `t`, and `t` is not live: the invariant fails. -/
lemma not_inv {s : St} {i t : Id} {r : Rec} (hi : s i = some r) (hl : r.live = true) (ht : t ∈ r.refs)
    (hd : ¬ Live s t) : ¬ Inv s := fun h => hd (h i r hi hl t ht)

/-- Non-vacuity: "a reachable state in which a live record names a live target", so A and B protect something. -/
theorem nonvacuous_live_ref :
    Reach Checks.all sOC ∧ Inv sOC ∧ sOC 1 = some ⟨true, [2]⟩ ∧ Live sOC 2 :=
  ⟨reach_sOC _, reachable_inv (reach_sOC _), by simp [sOC], ⟨⟨true, []⟩, by simp [sOC, sC], rfl⟩⟩

/-- Non-vacuity of the update branch: with all checks on, the live order may be updated to name the live customer. -/
example : ∃ s', step Checks.all sOC (.update 1 [2]) = .ok s' :=
  ⟨_, by simp [step, sOC, CheckA, Live, sC, Checks.all]; rfl⟩

/-- Non-vacuity of the restore branch: with all checks on, the deleted order naming the live customer is restored. -/
example : ∃ s', step Checks.all sOd (.restore 1) = .ok s' :=
  ⟨_, by simp [step, sOd, sOC, CheckA, Live, sC, Checks.all]; rfl⟩

/-- Non-vacuity: "a deleted record may name anything: INV only constrains live records": in a reachable state the
deleted order names the deleted customer and INV holds; the restore of the order is refused by check A (it is what
re-establishes INV), and without check A the same restore succeeds and breaks INV. -/
theorem deleted_may_name_deleted :
    Reach Checks.all sBoth ∧ Inv sBoth ∧ sBoth 1 = some ⟨false, [2]⟩ ∧ ¬ Live sBoth 2 ∧
    step Checks.all sBoth (.restore 1) = .refused ∧
    ∃ s', step { restore := false } sBoth (.restore 1) = .ok s' ∧ ¬ Inv s' := by
  have h2 : ¬ Live sBoth 2 := by simp [Live, sBoth]
  have h1 : sBoth 1 = some ⟨false, [2]⟩ := by simp [sBoth, sOd]
  refine ⟨reach_sBoth _, reachable_inv (reach_sBoth _), h1, h2, ?_,
    Function.update sBoth 1 (some ⟨true, [2]⟩), ?_, ?_⟩
  · simp [step, h1, CheckA, h2, Checks.all]
  · simp [step, h1]
  · exact not_inv (i := 1) (t := 2) (r := ⟨true, [2]⟩) (by simp) rfl (by simp) (by simp [Live, sBoth])

/-- Necessity of check A at restore: without it a reachable state violates INV. -/
theorem drop_restore_check : ∃ s, Reach { restore := false } s ∧ ¬ Inv s := by
  obtain ⟨s', hs', hbad⟩ := (deleted_may_name_deleted).2.2.2.2.2
  exact ⟨s', .step _ (reach_sBoth _) hs', hbad⟩

/-- Necessity of check A at create: without it a reachable state violates INV (an order naming a customer that does
not exist). -/
theorem drop_create_check : ∃ s, Reach { create := false } s ∧ ¬ Inv s :=
  ⟨_, .step (.create 1 [2]) .empty (by simp [step, empty]; rfl),
    not_inv (i := 1) (t := 2) (r := ⟨true, [2]⟩) (by simp) rfl (by simp) (by simp [Live, empty])⟩

/-- Necessity of check A at update: without it a reachable state violates INV. -/
theorem drop_update_check : ∃ s, Reach { update := false } s ∧ ¬ Inv s :=
  ⟨_, .step (.update 2 [3]) (reach_sC _) (by simp [step, sC]; rfl),
    not_inv (i := 2) (t := 3) (r := ⟨true, [3]⟩) (by simp) rfl (by simp) (by simp [Live, empty])⟩

/-- Necessity of check B at delete: without it a reachable state violates INV (a live order naming a deleted
customer). -/
theorem drop_delete_check : ∃ s, Reach { delete := false } s ∧ ¬ Inv s :=
  ⟨_, .step (.delete 2) (reach_sOC _) (by simp [step, sOC, sC]; rfl),
    not_inv (i := 1) (t := 2) (r := ⟨true, [2]⟩) (by simp) rfl (by simp) (by simp [Live])⟩

/-- Necessity of an isolation above snapshot isolation (z0 uses SERIALIZABLE; a row lock taken by the create would
also prevent it), shown by write skew. On the snapshot `sC` (customer 2 live, no order), `create 1 [2]` passes
check A and `delete 2` passes check B; under snapshot isolation without conflict detection both commit, each writing
its own row, and the result has a live order naming a deleted customer. In either serial order the second command is
refused. For PostgreSQL's SSI to see the conflict the SQL must make these reads inside the transaction: a create, an
update and a restore each read the liveness of every target they name (an update or a restore races a delete of its
target exactly as the create does), and the delete reads the live rows naming the record (a predicate read of
`customer_id = c AND deleted_at IS NULL`). The 64-pair PostgreSQL test is the empirical counterpart; it must
cover create, update and restore each against a delete of the customer. -/
theorem write_skew_breaks_inv :
    Inv sC ∧ step Checks.all sC (.create 1 [2]) = .ok sOC ∧
    step Checks.all sC (.delete 2) = .ok (Function.update sC 2 (some ⟨false, []⟩)) ∧
    ¬ Inv (fun i => if i = 1 then sOC i else Function.update sC 2 (some ⟨false, []⟩) i) ∧
    step Checks.all sOC (.delete 2) = .refused ∧
    step Checks.all (Function.update sC 2 (some ⟨false, []⟩)) (.create 1 [2]) = .refused := by
  have hB : CheckB sC 2 := by
    intro j r hj _ _; unfold sC at hj
    by_cases h2 : j = 2
    · subst h2; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp
    simp [h2, empty] at hj
  have hc : sC 2 = some ⟨true, []⟩ := by simp [sC]
  refine ⟨reachable_inv (reach_sC _), (by simp [step, sC, empty, CheckA, Live, sOC]),
    (by simp [step, hc, hB, Checks.all]),
    not_inv (i := 1) (t := 2) (r := ⟨true, [2]⟩) (by simp [sOC]) rfl (by simp) (by simp [Live]), ?_, ?_⟩
  · have hB' : ¬ CheckB sOC 2 := fun h => h 1 ⟨true, [2]⟩ (by simp [sOC]) rfl (by simp) (by simp)
    have hc' : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
    simp [step, hc', hB', Checks.all]
  · simp [step, CheckA, Live, sC, Checks.all]

/-! ## A record naming itself, and a cycle of two (the skips of checks A and B) -/

/-- Rule: "creating a record that names only itself is accepted, and the state keeps INV": check A skips the target
equal to the record's own id, which the write makes live. -/
theorem self_naming_create_ok {s : St} {i : Id} (hs : Inv s) (hi : s i = none) :
    step Checks.all s (.create i [i]) = .ok (Function.update s i (some ⟨true, [i]⟩)) ∧
    Inv (Function.update s i (some ⟨true, [i]⟩)) := by
  have hA : CheckA s i [i] := by intro t ht hne; exact absurd (List.mem_singleton.mp ht) hne
  exact ⟨by simp [step, hi, hA], inv_write hs hA⟩

/-- Record `1`, live, naming only itself. -/
noncomputable def sSelf : St := Function.update empty 1 (some ⟨true, [1]⟩)
/-- The same record deleted. -/
noncomputable def sSelfD : St := Function.update sSelf 1 (some ⟨false, [1]⟩)

lemma reach_sSelf : Reach Checks.all sSelf :=
  .step (.create 1 [1]) .empty (self_naming_create_ok (fun _ _ h => by simp [empty] at h) rfl).1

/-- Rule: "a live record naming only itself can be deleted (check B skips it) and then restored (check A skips it)",
from a reachable state, and every state on the way keeps INV. Negative control: check B without the skip (no live
record names `1`) fails on `sSelf`, so without it the record could never be deleted. -/
theorem self_naming_deletable :
    Reach Checks.all sSelf ∧ step Checks.all sSelf (.delete 1) = .ok sSelfD ∧ Reach Checks.all sSelfD ∧
    Inv sSelfD ∧ step Checks.all sSelfD (.restore 1) = .ok sSelf ∧
    ¬ (∀ j r, sSelf j = some r → r.live = true → 1 ∉ r.refs) := by
  have h1 : sSelf 1 = some ⟨true, [1]⟩ := by simp [sSelf]
  have hB : CheckB sSelf 1 := by
    intro j r hj _ hne; simp [sSelf, hne, empty] at hj
  have hdel : step Checks.all sSelf (.delete 1) = .ok sSelfD := by simp [step, h1, hB, sSelfD]
  have hD1 : sSelfD 1 = some ⟨false, [1]⟩ := by simp [sSelfD]
  have hA : CheckA sSelfD 1 [1] := by intro t ht hne; exact absurd (List.mem_singleton.mp ht) hne
  have hR : Reach Checks.all sSelfD := .step _ reach_sSelf hdel
  refine ⟨reach_sSelf, hdel, hR, reachable_inv hR, ?_, fun h => h 1 _ h1 rfl (by simp)⟩
  simp only [step, hD1, hA, Checks.all]; simp [sSelfD, sSelf]

/-- The order `1` and the customer `2`, live, naming each other (reached by `update 2 [1]` from `sOC`). -/
noncomputable def sCycle : St := Function.update sOC 2 (some ⟨true, [1]⟩)

/-- Rule: "a record naming a live other is still protected": in a reachable state two live records name each other,
and a delete of either is refused by check B (the Go code's 409 `referenced`). A cycle of two is not deletable one by
one without first changing one reference. -/
theorem two_cycle_not_deletable :
    Reach Checks.all sCycle ∧ sCycle 1 = some ⟨true, [2]⟩ ∧ sCycle 2 = some ⟨true, [1]⟩ ∧
    step Checks.all sCycle (.delete 1) = .refused ∧ step Checks.all sCycle (.delete 2) = .refused := by
  have h1 : sCycle 1 = some ⟨true, [2]⟩ := by simp [sCycle, sOC]
  have h2 : sCycle 2 = some ⟨true, [1]⟩ := by simp [sCycle]
  have hO2 : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
  have hA : CheckA sOC 2 [1] := by
    intro t ht _; rw [List.mem_singleton.mp ht]; exact ⟨⟨true, [2]⟩, by simp [sOC], rfl⟩
  have hR : Reach Checks.all sCycle :=
    .step (.update 2 [1]) (reach_sOC _) (by simp [step, hO2, hA, sCycle])
  have hB1 : ¬ CheckB sCycle 1 := fun h => h 2 _ h2 rfl (by simp) (by simp)
  have hB2 : ¬ CheckB sCycle 2 := fun h => h 1 _ h1 rfl (by simp) (by simp)
  exact ⟨hR, h1, h2, by simp [step, h1, hB1, Checks.all], by simp [step, h2, hB2, Checks.all]⟩

/-! ## A write whose Hook queues more writes (Go `OpDelete`, `Writer`, `runQueue`)

A write may have a Hook that queues more writes: creates, updates, patches, restores and deletes (a patch is an update
of the record's references here). They run in the same SERIALIZABLE transaction, after the write, each as a client's
write would, and each has its own queue, to a depth bounded by `maxDepth` (here the fuel `n`, Go's `maxDepth + 1` = 5: levels 0 to
`n - 1` run; a command that needs more fuel is refused). A queued write is a `Cmd`: create, update and restore make check A (`step`); a delete is a
chain: its target `t` is stored as deleted first, its own queue runs, and then check B of `t` is made on the state
after that queue (`post`; `pre` = check B first, the old order). Every refusal refuses the whole command: `refused`
carries no state (the transaction fails; Go-must 1). The Hook is a function `H` of the state it runs on and of the
command, as far as the model cares an arbitrary one. The engine is `exec H false true`; the old order is
`exec H true false`. -/

/-- The queued commands, one after another; the first refusal refuses all. -/
def runWith (f : St → Cmd → Res) : St → List Cmd → Res
  | s, [] => .ok s
  | s, c :: cs => match f s c with
    | .ok s1 => runWith f s1 cs
    | .refused => .refused

open Classical in
/-- A write that is not a delete: its check A (`step`), then its queue. -/
noncomputable def execW (run : St → List Cmd → Res) (H : St → Cmd → List Cmd) (s : St) (c : Cmd) : Res :=
  match step Checks.all s c with
  | .ok s1 => run s1 (H s1 c)
  | .refused => .refused

open Classical in
/-- One command with its Hook's queue, nested to depth `n` (fuel; `0` refuses: the depth bound). -/
noncomputable def exec (H : St → Cmd → List Cmd) (pre post : Bool) : ℕ → St → Cmd → Res
  | 0, _, _ => .refused
  | n + 1, s, .delete t =>
    match s t with
    | some r =>
      if r.live ∧ (pre → CheckB s t) then
        match runWith (exec H pre post n) (Function.update s t (some ⟨false, r.refs⟩))
            (H (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) with
        | .ok s' => if post → CheckB s' t then .ok s' else .refused
        | .refused => .refused
      else .refused
    | none => .refused
  | n + 1, s, .create i refs => execW (runWith (exec H pre post n)) H s (.create i refs)
  | n + 1, s, .update i refs => execW (runWith (exec H pre post n)) H s (.update i refs)
  | n + 1, s, .restore i => execW (runWith (exec H pre post n)) H s (.restore i)
  | n + 1, s, .erase i => execW (runWith (exec H pre post n)) H s (.erase i)
  | n + 1, s, .eraseSet S => execW (runWith (exec H pre post n)) H s (.eraseSet S)

/-- The invariant except for targets in `P`, the deletes stored and not yet checked: live records may still name them. -/
def InvEx (P : Set Id) (s : St) : Prop :=
  ∀ i r, s i = some r → r.live = true → ∀ u ∈ r.refs, u ∉ P → Live s u

lemma invEx_of_inv {s : St} (hs : Inv s) (P : Set Id) : InvEx P s :=
  fun i r hi hl u hu _ => hs i r hi hl u hu

/-- Storing the delete of `t` leaves the invariant everywhere except at targets in `P` and `t`. -/
lemma invEx_store {P : Set Id} {s : St} {t : Id} {r : Rec} (hs : InvEx P s) (ht : s t = some r) :
    InvEx (insert t P) (Function.update s t (some ⟨false, r.refs⟩)) := by
  intro j r' hj hl u hu hup
  have hut : u ≠ t := fun h => hup (by rw [h]; exact Set.mem_insert _ _)
  have hP : u ∉ P := fun h => hup (Set.mem_insert_of_mem _ h)
  by_cases hjt : j = t
  · subst hjt; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
  rw [Function.update_of_ne hjt] at hj
  obtain ⟨r'', hr'', hl''⟩ := hs j r' hj hl u hu hP
  exact ⟨r'', by simp [hut, hr''], hl''⟩

lemma invEx_write {P : Set Id} {s : St} {i : Id} {refs : List Id} (hs : InvEx P s) (hA : CheckA s i refs) :
    InvEx P (Function.update s i (some ⟨true, refs⟩)) := by
  intro j r hj hl u hu hup
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
    by_cases hui : u = j
    · subst hui; exact ⟨⟨true, refs⟩, by simp, rfl⟩
    exact live_update (hA u hu hui) refs
  · rw [Function.update_of_ne hji] at hj; exact live_update (hs j r hj hl u hu hup) refs

/-- A flat delete (check B before, no queue) keeps the invariant except at targets in `P`. -/
lemma invEx_delete {P : Set Id} {s s' : St} (q : Id) (hs : InvEx P s) (h : step Checks.all s (.delete q) = .ok s') :
    InvEx P s' := by
  simp only [step] at h; split at h
  · split_ifs at h with hc; cases h
    intro j r hj hl u hu hup
    by_cases hjq : j = q
    · subst hjq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
    rw [Function.update_of_ne hjq] at hj
    obtain ⟨r', hr', hl'⟩ := hs j r hj hl u hu hup
    by_cases huq : u = q
    · subst huq; exact absurd hu (hc.2 rfl j r hj hl hjq)
    · exact ⟨r', by simp [huq, hr'], hl'⟩
  · cases h

lemma invEx_step {P : Set Id} {s s' : St} (c : Cmd) (hs : InvEx P s) (h : step Checks.all s c = .ok s') :
    InvEx P s' := by
  cases c with
  | delete q => exact invEx_delete q hs h
  | create i refs => simp only [step] at h; split_ifs at h with hc; cases h; exact invEx_write hs (hc.2 rfl)
  | update i refs =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h; exact invEx_write hs (hc.2 rfl)
    · cases h
  | restore i =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h; exact invEx_write hs (hc.2 rfl)
    · cases h
  | erase i =>
    simp only [step] at h; split at h
    · rename_i r0 hr0
      split_ifs at h with hc; cases h
      intro j r hj hl u hu hup
      have hji : j ≠ i := by rintro rfl; simp at hj
      rw [Function.update_of_ne hji] at hj
      obtain ⟨r', hr', hl'⟩ := hs j r hj hl u hu hup
      have hui : u ≠ i := by rintro rfl; rw [hr0] at hr'; cases hr'; simp [hc.1] at hl'
      exact ⟨r', by simp [hui, hr'], hl'⟩
    · cases h
  | eraseSet S => exact invEx_eraseSet hs h

lemma invEx_runWith {P : Set Id} {f : St → Cmd → Res}
    (hf : ∀ {s s' : St} (c : Cmd), InvEx P s → f s c = .ok s' → InvEx P s') :
    ∀ (cs : List Cmd) {s s' : St}, InvEx P s → runWith f s cs = .ok s' → InvEx P s'
  | [], s, s', hs, h => by simp only [runWith, Res.ok.injEq] at h; subst h; exact hs
  | q :: qs, s, s', hs, h => by
    simp only [runWith] at h
    split at h
    · rename_i s1 hq; exact invEx_runWith hf qs (hf q hs hq) h
    · cases h

lemma invEx_execW {P : Set Id} {run : St → List Cmd → Res} {H : St → Cmd → List Cmd}
    (hr : ∀ {s s' : St} (cs : List Cmd), InvEx P s → run s cs = .ok s' → InvEx P s') {s s' : St} (c : Cmd)
    (hs : InvEx P s) (h : execW run H s c = .ok s') : InvEx P s' := by
  simp only [execW] at h
  split at h
  · rename_i s1 hst; exact hr _ (invEx_step c hs hst) h
  · cases h

/-- Nested queues of any writes keep `InvEx P`, for every set `P` of pending deletes: an inner delete of `q` goes from
`P` to `insert q P` (stored), keeps it through its own queue, and returns to `P` by its check B after that queue. -/
lemma invEx_exec {H : St → Cmd → List Cmd} {pre : Bool} :
    ∀ (n : ℕ) (P : Set Id) {s s' : St} (c : Cmd), InvEx P s → exec H pre true n s c = .ok s' → InvEx P s'
  | 0, _, _, _, _, _, h => by simp [exec] at h
  | n + 1, P, s, s', c, hs, h => by
    have ih : ∀ (P : Set Id) {s s' : St} (c : Cmd), InvEx P s → exec H pre true n s c = .ok s' →
        InvEx P s' := fun P _ _ c hs h => invEx_exec n P c hs h
    cases c with
    | delete t =>
      simp only [exec] at h
      split at h
      · rename_i r ht
        split_ifs at h with hc
        split at h
        · rename_i s2 hq
          split_ifs at h with hB; cases h
          have hx := invEx_runWith (fun c hs h => ih (insert t P) c hs h) _ (invEx_store hs ht) hq
          intro j r' hj hl u hu hup
          by_cases hut : u = t
          · subst hut
            by_cases hjt : j = u
            · subst hjt; exact ⟨r', hj, hl⟩
            · exact absurd hu (hB (by simp) j r' hj hl hjt)
          · exact hx j r' hj hl u hu (by simp [hut, hup])
        · cases h
      · cases h
    | create i refs => exact invEx_execW (fun cs hs h => invEx_runWith (fun c hs h => ih P c hs h) cs hs h) _ hs h
    | update i refs => exact invEx_execW (fun cs hs h => invEx_runWith (fun c hs h => ih P c hs h) cs hs h) _ hs h
    | restore i => exact invEx_execW (fun cs hs h => invEx_runWith (fun c hs h => ih P c hs h) cs hs h) _ hs h
    | erase i => exact invEx_execW (fun cs hs h => invEx_runWith (fun c hs h => ih P c hs h) cs hs h) _ hs h
    | eraseSet S => exact invEx_execW (fun cs hs h => invEx_runWith (fun c hs h => ih P c hs h) cs hs h) _ hs h

/-- Rule: "after a write and its Hook's queued writes, to any depth, no live row names a deleted row: referential
integrity holds at commit". From `Inv s`, any command whose queue (of creates, updates, patches, restores and
deletes, each with its own queue, each delete making check B after its own queue) all succeeds, gives `Inv s'`.
Negative controls: `chain_before_refuses_good_case`, `chain_skip_breaks_inv`, `chain_nested_create_needs_check_B`. -/
theorem exec_preserves {H : St → Cmd → List Cmd} {pre : Bool} {n : ℕ} {s s' : St} {c : Cmd} (hs : Inv s)
    (h : exec H pre true n s c = .ok s') : Inv s' :=
  fun j r hj hl u hu => invEx_exec n ∅ c (invEx_of_inv hs ∅) h j r hj hl u hu (Set.notMem_empty u)

/-- The delete case: a delete of `t`, its Hook's queue (nested), then check B of `t`, gives `Inv s'`. -/
theorem delete_chain_preserves {H : St → Cmd → List Cmd} {pre : Bool} {n : ℕ} {s s' : St} {t : Id}
    (hs : Inv s) (h : exec H pre true n s (.delete t) = .ok s') : Inv s' :=
  exec_preserves hs h

/-- The same at every reachable state. -/
theorem delete_chain_reachable {H : St → Cmd → List Cmd} {pre : Bool} {n : ℕ} {s s' : St} {t : Id}
    (hs : Reach Checks.all s) (h : exec H pre true n s (.delete t) = .ok s') : Inv s' :=
  delete_chain_preserves (reachable_inv hs) h

/-- The depth bound: a command that needs more nesting than the fuel is refused. -/
theorem exec_zero_refused (H : St → Cmd → List Cmd) (pre post : Bool) (s : St) (c : Cmd) :
    exec H pre post 0 s c = .refused := rfl

/-- Rule: "a delete whose referrers are not all removed is still refused": if the queue succeeds and a live record
other than `t` still names `t` in the state it leaves, the command is refused. -/
theorem chain_refuses_referenced {H : St → Cmd → List Cmd} {n : ℕ} {s s2 : St} {t : Id} {r : Rec}
    (ht : s t = some r) (hl : r.live = true)
    (hq : runWith (exec H false true n) (Function.update s t (some ⟨false, r.refs⟩))
      (H (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) = .ok s2)
    (hB : ¬ CheckB s2 t) : exec H false true (n + 1) s (.delete t) = .refused := by
  simp [exec, ht, hl, hq, hB]

/-- Rule: "a failed queued write refuses the whole delete, with nothing kept": any refusal in the queue (at any depth,
since a refused inner command refuses its queue) gives `refused`, which carries no state. -/
theorem chain_failed_queue_refuses {H : St → Cmd → List Cmd} {n : ℕ} {s : St} {t : Id} {r : Rec}
    (ht : s t = some r) (hl : r.live = true)
    (hq : runWith (exec H false true n) (Function.update s t (some ⟨false, r.refs⟩))
      (H (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) = .refused) :
    exec H false true (n + 1) s (.delete t) = .refused := by
  simp [exec, ht, hl, hq]

/-- A delete whose queue succeeds and whose check B (when `post`) passes succeeds with the queue's state. -/
theorem chain_ok {H : St → Cmd → List Cmd} {post : Bool} {n : ℕ} {s s2 : St} {t : Id} {r : Rec}
    (ht : s t = some r) (hl : r.live = true)
    (hq : runWith (exec H false post n) (Function.update s t (some ⟨false, r.refs⟩))
      (H (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) = .ok s2)
    (hB : post = true → CheckB s2 t) : exec H false post (n + 1) s (.delete t) = .ok s2 := by
  simp only [exec, ht, hl, hq, true_and]
  split_ifs
  all_goals first | rfl | (rename_i hh; exact absurd (And.intro hl (fun h => by simp at h)) hh)

/-- A queued restore or create, after its check A, runs its own queue. -/
lemma exec_restore {H : St → Cmd → List Cmd} {pre post : Bool} {n : ℕ} {s s1 : St} {i : Id}
    (h : step Checks.all s (.restore i) = .ok s1) :
    exec H pre post (n + 1) s (.restore i) = runWith (exec H pre post n) s1 (H s1 (.restore i)) := by
  simp [exec, execW, h]

lemma exec_create {H : St → Cmd → List Cmd} {pre post : Bool} {n : ℕ} {s s1 : St} {i : Id} {refs : List Id}
    (h : step Checks.all s (.create i refs) = .ok s1) :
    exec H pre post (n + 1) s (.create i refs) = runWith (exec H pre post n) s1 (H s1 (.create i refs)) := by
  simp [exec, execW, h]

/-- The Hook of the examples: deleting the customer `2` queues the delete of the order `1`. -/
def hk1 : St → Cmd → List Cmd := fun _ c => match c with
  | .delete 2 => [.delete 1]
  | _ => []

lemma sOC_2 : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
lemma sOC_1 : sOC 1 = some ⟨true, [2]⟩ := by simp [sOC]
lemma not_checkB_sOC : ¬ CheckB sOC 2 := fun h => h 1 ⟨true, [2]⟩ sOC_1 rfl (by simp) (by simp)

/-- Non-vacuity of the refusal: no Hook queue, the order `1` still names the customer `2`: refused. -/
theorem chain_unremoved_referrer_refused : exec (fun _ _ => []) false true 1 sOC (.delete 2) = .refused := by
  have hB : ¬ CheckB (Function.update sOC 2 (some ⟨false, []⟩)) 2 :=
    fun h => h 1 ⟨true, [2]⟩ (by simp [sOC]) rfl (by simp) (by simp)
  exact chain_refuses_referenced (n := 0) (r := ⟨true, []⟩) sOC_2 rfl (by simp [runWith]) hB

/-- Non-vacuity of the failed queue: the queued id `7` was never used, so its delete is refused, and so is the whole
command. -/
theorem chain_failed_queue_example :
    exec (fun _ c => match c with | .delete 2 => [.delete 7] | _ => []) false true 2 sOC (.delete 2) = .refused := by
  refine chain_failed_queue_refuses (n := 1) (r := ⟨true, []⟩) sOC_2 rfl ?_
  simp [runWith, exec, sOC, sC, empty]

/-- The state after the delete of `2` is stored. -/
noncomputable abbrev sOC2 : St := Function.update sOC 2 (some ⟨false, []⟩)
/-- Then the delete of `1` is stored too. -/
noncomputable abbrev sOC21 : St := Function.update sOC2 1 (some ⟨false, [2]⟩)

lemma sOC2_1 : sOC2 1 = some ⟨true, [2]⟩ := by simp [sOC]

lemma checkB_sOC21_1 : CheckB sOC21 1 := by
  intro j r hj hl hj1
  by_cases h2 : j = 2
  · subst h2; simp [sOC2] at hj; subst hj; simp at hl
  · simp [sOC2, hj1, h2, sOC, sC, empty] at hj

lemma checkB_sOC21_2 : CheckB sOC21 2 := by
  intro j r hj hl _
  by_cases h1 : j = 1
  · subst h1; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
  · by_cases h2 : j = 2
    · subst h2; simp [sOC2] at hj; subst hj; simp at hl
    · simp [sOC2, h1, h2, sOC, sC, empty] at hj

lemma exec_inner_1 : exec hk1 false true 1 sOC2 (.delete 1) = .ok sOC21 :=
  chain_ok (n := 0) (r := ⟨true, [2]⟩) sOC2_1 rfl (by simp [runWith, hk1]) (fun _ => checkB_sOC21_1)

/-- Non-vacuity of the good case, the one the old order refused: the customer `2` is named by the order `1`, whose
delete the Hook queues; the delete of `2` succeeds, and the result is a state with `Inv`. -/
theorem chain_good_case : ∃ s', exec hk1 false true 2 sOC (.delete 2) = .ok s' ∧ Inv s' := by
  have hc : exec hk1 false true 2 sOC (.delete 2) = .ok sOC21 :=
    chain_ok (n := 1) (r := ⟨true, []⟩) sOC_2 rfl (by simp [runWith, hk1, exec_inner_1]) (fun _ => checkB_sOC21_2)
  exact ⟨_, hc, delete_chain_preserves (reachable_inv (reach_sOC _)) hc⟩

/-- Negative control, the old bug: making check B of `t` first (`pre`), before the queued deletes, and not again,
refuses the good case that `chain_good_case` accepts. -/
theorem chain_before_refuses_good_case : exec hk1 true false 2 sOC (.delete 2) = .refused ∧
    ∃ s', exec hk1 false true 2 sOC (.delete 2) = .ok s' := by
  refine ⟨?_, ?_⟩
  · simp [exec, sOC_2, not_checkB_sOC]
  · obtain ⟨s', h, _⟩ := chain_good_case; exact ⟨s', h⟩

/-- Order `3` too names the customer `2` (reached by a create from `sOC`). -/
noncomputable def s3 : St := Function.update sOC 3 (some ⟨true, [2]⟩)

lemma reach_s3 : Reach Checks.all s3 :=
  .step (.create 3 [2]) (reach_sOC _)
    (by have : sOC 3 = none := by simp [sOC, sC, empty]
        simp [step, this, CheckA, Live, sOC_2, s3])

/-- Negative control for the moved check, with a non-empty queue: orders `1` and `3` name the customer `2`; the queue
removes only `1`. Without check B of `2` after the queue the delete succeeds and a live order names a deleted
customer; the engine refuses. -/
theorem chain_skip_breaks_inv : Reach Checks.all s3 ∧ exec hk1 false true 3 s3 (.delete 2) = .refused ∧
    ∃ s', exec hk1 false false 3 s3 (.delete 2) = .ok s' ∧ ¬ Inv s' := by
  have h2 : s3 2 = some ⟨true, []⟩ := by simp [s3, sOC_2]
  have h1 : s3 1 = some ⟨true, [2]⟩ := by simp [s3, sOC_1]
  have h3 : s3 3 = some ⟨true, [2]⟩ := by simp [s3]
  have ha1 : Function.update s3 2 (some (⟨false, []⟩ : Rec)) 1 = some ⟨true, [2]⟩ := by simp [h1]
  have ha3 : Function.update s3 2 (some (⟨false, []⟩ : Rec)) 3 = some ⟨true, [2]⟩ := by simp [h3]
  have hB1 : CheckB (Function.update (Function.update s3 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩)) 1 := by
    intro j r hj hl hj1
    by_cases hj2 : j = 2
    · subst hj2; simp [hj1] at hj; subst hj; simp at hl
    by_cases hj3 : j = 3
    · subst hj3; simp [hj1, h3] at hj; subst hj; simp
    · simp [hj1, hj2, hj3, s3, sOC, sC, empty] at hj
  have hin : ∀ b : Bool, exec hk1 false b 2 (Function.update s3 2 (some (⟨false, []⟩ : Rec))) (.delete 1) =
      .ok (Function.update (Function.update s3 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩)) := fun b =>
    chain_ok (n := 1) (r := ⟨true, [2]⟩) ha1 rfl (by simp [runWith, hk1]) (fun _ => hB1)
  have hnb : ¬ CheckB (Function.update (Function.update s3 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩)) 2 :=
    fun h => h 3 ⟨true, [2]⟩ (by simp [h3]) rfl (by simp) (by simp)
  refine ⟨reach_s3, ?_, Function.update (Function.update s3 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩),
    ?_, ?_⟩
  · refine chain_refuses_referenced (n := 2) (r := ⟨true, []⟩) h2 rfl ?_ hnb
    simp [runWith, hk1, hin]
  · exact chain_ok (n := 2) (r := ⟨true, []⟩) h2 rfl (by simp [runWith, hk1, hin]) (fun h => by simp at h)
  · exact not_inv (i := 3) (t := 2) (r := ⟨true, [2]⟩) (by simp [h3]) rfl (by simp) (by simp [Live])

/-- The Hook of the last control: deleting the customer `2` (when no order `5` exists yet) queues a restore of `2`, a
create of the order `5` naming it, and a delete of `2` again. -/
noncomputable def hk3 : St → Cmd → List Cmd := fun s c => match c with
  | .delete 2 => if s 5 = none then [.restore 2, .create 5 [2], .delete 2] else []
  | _ => []

/-- A queued restore and create can ADD a referrer to the record being deleted (check A passes after a queued restore
of `t`); a check B at some delete must catch it, here the inner one. From `sC` (customer 2 live), the delete of `2`
whose Hook queues a restore of `2`, a create of an order `5` naming `2`, and a delete of `2`: the engine refuses at the
inner delete's check B (made after its own queue, on the state with the order `5`; the old order refuses it too, at its
check B first); with no check B anywhere (`post = false`, `pre = false`) it succeeds and a live order names a deleted
customer, so `Inv` breaks. -/
theorem chain_nested_create_needs_check_B : Reach Checks.all sC ∧ exec hk3 false true 3 sC (.delete 2) = .refused ∧
    ∃ s', exec hk3 false false 3 sC (.delete 2) = .ok s' ∧ ¬ Inv s' := by
  have hO : sC 2 = some (⟨true, []⟩ : Rec) := by simp [sC]
  have h5 : Function.update sC 2 (some (⟨false, []⟩ : Rec)) 5 = none := by simp [sC, empty]
  have hA2 : CheckA (Function.update sC 2 (some (⟨false, []⟩ : Rec))) 2 [] := by intro u hu; simp at hu
  have hrs : step Checks.all (Function.update sC 2 (some (⟨false, []⟩ : Rec))) (.restore 2) =
      .ok (Function.update (Function.update sC 2 (some (⟨false, []⟩ : Rec))) 2 (some ⟨true, []⟩)) := by
    simp [step, hA2, Checks.all]
  set b := Function.update (Function.update sC 2 (some (⟨false, []⟩ : Rec))) 2 (some (⟨true, []⟩ : Rec)) with hb
  have hC5 : sC 5 = none := by simp [sC, empty]
  have hb5 : b 5 = none := by simp [hb, hC5]
  have hA5 : CheckA b 5 [2] := by
    intro u hu _; rw [List.mem_singleton.mp hu]; exact ⟨⟨true, []⟩, by simp [hb], rfl⟩
  have hcr : step Checks.all b (.create 5 [2]) = .ok (Function.update b 5 (some ⟨true, [2]⟩)) := by
    simp [step, hb5, hA5]
  set c := Function.update b 5 (some (⟨true, [2]⟩ : Rec)) with hc
  have hc2 : c 2 = some ⟨true, []⟩ := by simp [hc, hb]
  have hc5 : c 5 = some ⟨true, [2]⟩ := by simp [hc]
  have hH : hk3 (Function.update sC 2 (some (⟨false, []⟩ : Rec))) (.delete 2) =
      [.restore 2, .create 5 [2], .delete 2] := by simp [hk3, hC5]
  have hHd : hk3 (Function.update c 2 (some (⟨false, []⟩ : Rec))) (.delete 2) = [] := by simp [hk3, hc]
  have hr : ∀ pb : Bool, exec hk3 false pb 2 (Function.update sC 2 (some (⟨false, []⟩ : Rec))) (.restore 2) = .ok b :=
    fun _ => by rw [exec_restore hrs]; simp [hk3, runWith]
  have hcr' : ∀ pb : Bool, exec hk3 false pb 2 b (.create 5 [2]) = .ok c :=
    fun _ => by rw [exec_create hcr]; simp [hk3, runWith]
  have hnb : ¬ CheckB (Function.update c 2 (some (⟨false, []⟩ : Rec))) 2 :=
    fun h => h 5 ⟨true, [2]⟩ (by simp [hc5]) rfl (by simp) (by simp)
  have hd' : exec hk3 false false 2 c (.delete 2) = .ok (Function.update c 2 (some ⟨false, []⟩)) :=
    chain_ok (n := 1) (r := ⟨true, []⟩) hc2 rfl (by simp [runWith, hHd]) (fun h => by simp at h)
  have hd : exec hk3 false true 2 c (.delete 2) = .refused :=
    chain_refuses_referenced (n := 1) (r := ⟨true, []⟩) hc2 rfl (by simp [runWith, hHd]) hnb
  refine ⟨reach_sC _, ?_, Function.update c 2 (some ⟨false, []⟩), ?_, ?_⟩
  · refine chain_failed_queue_refuses (n := 2) (r := ⟨true, []⟩) hO rfl ?_
    simp [runWith, hH, hr, hcr', hd]
  · exact chain_ok (n := 2) (r := ⟨true, []⟩) hO rfl (by simp [runWith, hH, hr, hcr', hd']) (fun h => by simp at h)
  · exact not_inv (i := 5) (t := 2) (r := ⟨true, [2]⟩) (by simp [hc5]) rfl (by simp) (by simp [Live])

/-! ## A declared cascade (`EdgeBuilder.Cascade()`)

The rule: "what belongs to a person points to the account and goes with it; each delete is still
judged and audited". `Cascade()` on an edge says a delete of its target deletes the live referrers through it. It is no
new mechanism: it is the delete chain above with one Hook, `casc`, which the engine derives from the declarations (Go
`queueCascade`, `// Law: Reference.cascade_is_chain`).

Model. `E j`: record `j`'s edge to its target is declared `Cascade()` (data: the resource and field of `j`); `dom` the
ids in use, distinct (Go pages the live referrers by `(created_at, id)`). No count caps the
children: every live cascade referrer is queued, and only the depth bound (`exec`'s fuel, Go's `maxDepth`) bounds the
chain; it is finite because the store is (`dom`). This model has no judge:
each child is a `Cmd.delete` run by `exec` exactly as a client's delete, so whatever refuses a delete (its own check B,
its own cascade, and in Go the rows with `Outer` = the parent's delete, and the Hook) refuses the parent.

Law `cascade_is_chain`: a committed cascade delete keeps `Inv` (`delete_chain_preserves`); a refused child refuses the
parent with nothing kept (`chain_failed_queue_refuses`); the depth bound refuses (`exec_zero_refused`, and a child
past it refuses the parent: `cascade_witness`); with no edge declared `Cascade()` a live referrer refuses (restrict
stays the default); when every live referrer is a cascade one and the queue commits, the parent commits and no cascade referrer is left live (the positive half: the post-check refuses only for
a restrict referrer); a committed cascade changes only the parent and records whose edge is declared `Cascade()`, each
only its deleted mark, its references kept (`Frame`: a `created_by`, were it a reference, is not touched). Witnesses
`cascade_witness`, `cascade_two_witness`. Controls `never_cascade_breaks` (a Hook that never cascades meets the first five conjuncts and fails
the sixth), `outside_chain_breaks`: a child deleted outside the chain (an SQL `ON DELETE CASCADE`, a store write) skips
the child's own check B, and a record naming the child by a restrict edge is left naming a deleted record.

The world the Go must make true: `queueCascade` queues one Handle delete per live referrer of each cascade
`Inbound`, judged with `Outer`, each with its outbox and audit rows; check B of the parent after the queue; (C2) the
depth bound `maxDepth`, and no count of the children (no 1000-write cap; a test deletes a parent with
more than 1000 cascade children in one transaction; `cascade_two_witness`); the cascade runs under the request's time
budget, and an abort (the budget passed, a 40001 past the retries) commits nothing (a test: a cascade cut by its
deadline leaves the parent and every child live, and no outbox row); (C3) a refused child fails the whole
transaction; (C4) no SQL `ON DELETE CASCADE` on an engine edge (P1's FK on `identity.token.grant_id` acts only at a hard
erase); (C5) restrict is the default.
-/

/-- The live records other than `t` naming `t` through an edge declared `Cascade()`. -/
def kids (E : Id → Bool) (dom : List Id) (s : St) (t : Id) : List Id :=
  dom.filter (fun j => E j && decide (j ≠ t) && match s j with
    | some r => r.live && decide (t ∈ r.refs)
    | none => false)

/-- The cascade Hook: a delete of `t` queues the deletes of all its cascade referrers. -/
def casc (E : Id → Bool) (dom : List Id) : St → Cmd → List Cmd
  | s, .delete t => (kids E dom s t).map .delete
  | _, _ => []

/-- A frame: every record is unchanged, or it was live, is in `A`, and is now deleted with its references kept. -/
def Frame (A : Id → Prop) (s s' : St) : Prop :=
  ∀ i, s' i = s i ∨ (A i ∧ ∃ r, s i = some r ∧ r.live = true ∧ s' i = some ⟨false, r.refs⟩)

lemma frame_trans {A : Id → Prop} {s1 s2 s3 : St} (h1 : Frame A s1 s2) (h2 : Frame A s2 s3) : Frame A s1 s3 := by
  intro i
  rcases h1 i with e1 | ⟨hA, r, hr, hl, e1⟩
  · rcases h2 i with e2 | ⟨hA2, r2, hr2, hl2, e2⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨hA2, r2, e1 ▸ hr2, hl2, e2⟩
  · rcases h2 i with e2 | ⟨-, r2, hr2, hl2, -⟩
    · exact .inr ⟨hA, r, hr, hl, e2.trans e1⟩
    · rw [e1] at hr2; cases hr2; simp at hl2

/-- A queue of deletes, each of which keeps the frame and leaves its target deleted, keeps the frame and leaves every
target deleted. -/
lemma run_frame {A : Id → Prop} {f : St → Cmd → Res}
    (hf : ∀ {s s' : St} {t : Id}, A t → f s (.delete t) = .ok s' →
      Frame A s s' ∧ ∃ r, s t = some r ∧ r.live = true ∧ s' t = some ⟨false, r.refs⟩) :
    ∀ (ids : List Id) {s s' : St}, (∀ j ∈ ids, A j) → runWith f s (ids.map .delete) = .ok s' →
      Frame A s s' ∧ ∀ j ∈ ids, ∃ refs, s' j = some ⟨false, refs⟩
  | [], s, s', _, h => by
    simp only [List.map_nil, runWith, Res.ok.injEq] at h; subst h
    exact ⟨fun _ => .inl rfl, by simp⟩
  | j :: js, s, s', hA, h => by
    simp only [List.map_cons, runWith] at h
    split at h
    · rename_i s1 h1
      obtain ⟨f1, r, -, -, e1⟩ := hf (hA j (by simp)) h1
      obtain ⟨f2, hd⟩ := run_frame hf js (fun q hq => hA q (by simp [hq])) h
      refine ⟨frame_trans f1 f2, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · rcases f2 q with e2 | ⟨-, r2, hr2, hl2, -⟩
        · exact ⟨r.refs, e2.trans e1⟩
        · rw [e1] at hr2; cases hr2; simp at hl2
      · exact hd q hq
    · cases h

/-- The cascade's queue is a list of deletes of records whose edge is declared `Cascade()`. -/
lemma casc_ids (E : Id → Bool) (dom : List Id) (s : St) (t : Id) :
    ∃ ids : List Id, (∀ j ∈ ids, E j = true ∧ j ∈ dom) ∧ casc E dom s (.delete t) = ids.map .delete := by
  refine ⟨kids E dom s t, fun j hj => ?_, rfl⟩
  obtain ⟨hd, h2⟩ := List.mem_filter.1 hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, hd⟩

/-- A committed cascade delete of `t` (in `A`) changes only records of `A`: each was live and is now deleted with its
references; `t` itself ends deleted. -/
lemma casc_frame {E : Id → Bool} {dom : List Id} {A : Id → Prop} (hA : ∀ j, E j = true → j ∈ dom → A j) :
    ∀ (n : ℕ) {s s' : St} {t : Id}, A t → exec (casc E dom) false true n s (.delete t) = .ok s' →
      Frame A s s' ∧ ∃ r, s t = some r ∧ r.live = true ∧ s' t = some ⟨false, r.refs⟩
  | 0, _, _, _, _, h => by simp [exec] at h
  | n + 1, s, s', t, ht, h => by
    simp only [exec] at h
    split at h
    · rename_i r hst
      split_ifs at h with hc
      split at h
      · rename_i s2 hq
        split_ifs at h with hB
        cases h
        obtain ⟨ids, hids, he⟩ := casc_ids E dom (Function.update s t (some ⟨false, r.refs⟩)) t
        rw [he] at hq
        obtain ⟨f2, -⟩ := run_frame (fun hAt h => casc_frame hA n hAt h) ids
          (fun j hj => hA j (hids j hj).1 (hids j hj).2) hq
        have f1 : Frame A s (Function.update s t (some ⟨false, r.refs⟩)) := by
          intro i
          by_cases hit : i = t
          · subst hit; exact .inr ⟨ht, r, hst, hc.1, by simp⟩
          · exact .inl (by simp [hit])
        refine ⟨frame_trans f1 f2, r, hst, hc.1, ?_⟩
        rcases f2 t with e2 | ⟨-, r2, hr2, hl2, -⟩
        · rw [e2]; simp
        · simp at hr2; subst hr2; simp at hl2
      · cases h
    · cases h

/-- Rule (no count of children): "a declared cascade is the delete chain, each child an
engine delete, bounded in depth, and it deletes what it declares": with the Hook the declarations derive, a committed
delete keeps referential integrity; a refused child refuses the parent, nothing kept; fuel 0 refuses (the depth
bound); with no edge declared `Cascade()`, a live referrer refuses; when every live referrer of `t` is a cascade one
and the queue commits, the parent commits and no cascade referrer is left live (so the post-check refuses only for a restrict
referrer); a committed cascade changes only `t` and records whose edge is declared `Cascade()`, each only its deleted
mark (its references, a `created_by` were it one, kept). Control `never_cascade_breaks`: a Hook that never cascades
meets conjuncts 1 to 5 and fails the sixth. -/
theorem cascade_is_chain (E : Id → Bool) (dom : List Id) (n : ℕ) {s : St} {t : Id} (hs : Inv s) :
    (∀ s', exec (casc E dom) false true n s (.delete t) = .ok s' → Inv s') ∧
    (∀ r, s t = some r → r.live = true →
      runWith (exec (casc E dom) false true n) (Function.update s t (some ⟨false, r.refs⟩))
        (casc E dom (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) = .refused →
      exec (casc E dom) false true (n + 1) s (.delete t) = .refused) ∧
    exec (casc E dom) false true 0 s (.delete t) = .refused ∧
    (∀ r j rj, s t = some r → r.live = true → s j = some rj → rj.live = true → j ≠ t → t ∈ rj.refs →
      exec (casc (fun _ => false) dom) false true (n + 1) s (.delete t) = .refused) ∧
    (∀ r s2, s t = some r → r.live = true →
      (∀ j rj, s j = some rj → rj.live = true → j ≠ t → t ∈ rj.refs → E j = true ∧ j ∈ dom) →
      runWith (exec (casc E dom) false true n) (Function.update s t (some ⟨false, r.refs⟩))
        (casc E dom (Function.update s t (some ⟨false, r.refs⟩)) (.delete t)) = .ok s2 →
      exec (casc E dom) false true (n + 1) s (.delete t) = .ok s2 ∧
        ∀ j ∈ kids E dom (Function.update s t (some ⟨false, r.refs⟩)) t, ∃ refs, s2 j = some ⟨false, refs⟩) ∧
    (∀ s', exec (casc E dom) false true n s (.delete t) = .ok s' →
      Frame (fun i => i = t ∨ (E i = true ∧ i ∈ dom)) s s') := by
  refine ⟨fun s' h => delete_chain_preserves hs h, fun r ht hl hq => chain_failed_queue_refuses ht hl hq,
    exec_zero_refused _ _ _ _ _, fun r j rj ht hl hj hlj hjt hin => ?_,
    fun r s2 ht hl hall hq => ?_, fun s' h =>
      (casc_frame (A := fun i => i = t ∨ (E i = true ∧ i ∈ dom)) (fun j h1 h2 => .inr ⟨h1, h2⟩) n (.inl rfl) h).1⟩
  · have hq : casc (fun _ => false) dom (Function.update s t (some ⟨false, r.refs⟩)) (.delete t) = [] := by
      simp [casc, kids]
    refine chain_refuses_referenced ht hl (by rw [hq]; rfl) (fun hb => hb j rj ?_ hlj hjt hin)
    rw [Function.update_of_ne hjt]; exact hj
  · have hq' : casc E dom (Function.update s t (some ⟨false, r.refs⟩)) (.delete t) =
        (kids E dom (Function.update s t (some ⟨false, r.refs⟩)) t).map .delete := rfl
    have hkd : ∀ j ∈ kids E dom (Function.update s t (some ⟨false, r.refs⟩)) t, E j = true ∧ j ∈ dom := by
      intro j hj; obtain ⟨hd, h2⟩ := List.mem_filter.1 hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact ⟨h2.1.1, hd⟩
    rw [hq'] at hq
    obtain ⟨f2, hdead⟩ := run_frame (A := fun i => E i = true ∧ i ∈ dom)
      (fun hAt h => casc_frame (A := fun i => E i = true ∧ i ∈ dom) (fun j h1 h2 => ⟨h1, h2⟩) n hAt h) _ hkd hq
    refine ⟨chain_ok ht hl (by rw [hq']; exact hq) (fun _ => ?_), hdead⟩
    intro j rj hj hlj hjt hin
    have hj1 : Function.update s t (some ⟨false, r.refs⟩) j = some rj := by
      rcases f2 j with e2 | ⟨-, r2, -, -, e2⟩
      · rw [← e2]; exact hj
      · rw [e2] at hj; cases hj; simp at hlj
    have hj0 : s j = some rj := by rwa [Function.update_of_ne hjt] at hj1
    obtain ⟨hE, hd⟩ := hall j rj hj0 hlj hjt hin
    have hk' : j ∈ kids E dom (Function.update s t (some ⟨false, r.refs⟩)) t := by
      refine List.mem_filter.2 ⟨hd, ?_⟩
      rw [hj1]; simp [hE, hjt, hlj, hin]
    obtain ⟨refs, hr⟩ := hdead j hk'
    rw [hr] at hj; cases hj; simp at hlj

/-- Witness (`cascade_is_chain`): "the order `1` names the customer `2` by a cascade edge: the customer's delete deletes
the order and commits with `Inv`; with restrict (no cascade declared) it is refused; with the depth bound one level
(the order's delete needs a second) it is refused". -/
theorem cascade_witness :
    exec (casc (fun j => decide (j = 1)) [1, 2]) false true 2 sOC (.delete 2) = .ok sOC21 ∧ Inv sOC21 ∧
    exec (casc (fun _ => false) [1, 2]) false true 2 sOC (.delete 2) = .refused ∧
    exec (casc (fun j => decide (j = 1)) [1, 2]) false true 1 sOC (.delete 2) = .refused := by
  have hq1 : casc (fun j => decide (j = 1)) [1, 2] sOC2 (.delete 2) = [.delete 1] := by rfl
  have hq2 : casc (fun j => decide (j = 1)) [1, 2] sOC21 (.delete 1) = [] := by rfl
  have hin : exec (casc (fun j => decide (j = 1)) [1, 2]) false true 1 sOC2 (.delete 1) = .ok sOC21 :=
    chain_ok (n := 0) (r := ⟨true, [2]⟩) sOC2_1 rfl (by rw [hq2]; rfl) (fun _ => checkB_sOC21_1)
  have hc : exec (casc (fun j => decide (j = 1)) [1, 2]) false true 2 sOC (.delete 2) = .ok sOC21 :=
    chain_ok (n := 1) (r := ⟨true, []⟩) sOC_2 rfl (by rw [hq1]; simp [runWith, hin]) (fun _ => checkB_sOC21_2)
  have hI : Inv sOC := reachable_inv (reach_sOC _)
  refine ⟨hc, delete_chain_preserves hI hc,
    (cascade_is_chain (fun _ => false) [1, 2] 1 hI).2.2.2.1 ⟨true, []⟩ 1 ⟨true, [2]⟩ sOC_2 rfl sOC_1 rfl
      (by decide) (by simp),
    (cascade_is_chain (fun j => decide (j = 1)) [1, 2] 0 hI).2.1 ⟨true, []⟩ sOC_2 rfl
      (by rw [show Function.update sOC 2 (some (⟨false, []⟩ : Rec)) = sOC2 from rfl, hq1]; simp [runWith, exec])⟩

/-- Two orders `1` and `3` naming the customer `2`. -/
noncomputable def sT : St := Function.update sOC 3 (some ⟨true, [2]⟩)
noncomputable abbrev sT2 : St := Function.update sT 2 (some ⟨false, []⟩)
noncomputable abbrev sT21 : St := Function.update sT2 1 (some ⟨false, [2]⟩)
noncomputable abbrev sT213 : St := Function.update sT21 3 (some ⟨false, [2]⟩)

/-- Both orders' edges are declared `Cascade()`. -/
def eT : Id → Bool := fun j => decide (j = 1 ∨ j = 3)

lemma checkB_sT21_1 : CheckB sT21 1 := by
  intro j r hj hl _
  simp only [sT21, sT2, sT, sOC, sC, empty, Function.update_apply] at hj
  split_ifs at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> simp_all

lemma checkB_sT213_3 : CheckB sT213 3 := by
  intro j r hj hl _
  simp only [sT213, sT21, sT2, sT, sOC, sC, empty, Function.update_apply] at hj
  split_ifs at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> simp_all

lemma checkB_sT213_2 : CheckB sT213 2 := by
  intro j r hj hl _
  simp only [sT213, sT21, sT2, sT, sOC, sC, empty, Function.update_apply] at hj
  split_ifs at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> simp_all

/-- Witness (`cascade_is_chain` with no count): "the customer `2` with two
cascade orders `1` and `3`: its delete queues both, each an engine delete with its own check B, and the chain commits
with both deleted and `Inv`". Any number of children is the same proof (the positive conjunct has no count premise). -/
theorem cascade_two_witness :
    exec (casc eT [1, 2, 3]) false true 2 sT (.delete 2) = .ok sT213 ∧ Inv sT213 := by
  have hq : casc eT [1, 2, 3] sT2 (.delete 2) = [.delete 1, .delete 3] := by
    simp [casc, kids, eT, sT, sOC, sC, empty, Function.update_apply]
  have hq1 : casc eT [1, 2, 3] sT21 (.delete 1) = [] := by
    simp [casc, kids, eT, sT, sOC, sC, empty, Function.update_apply]
  have hq3 : casc eT [1, 2, 3] sT213 (.delete 3) = [] := by
    simp [casc, kids, eT, sT, sOC, sC, empty, Function.update_apply]
  have h1 : exec (casc eT [1, 2, 3]) false true 1 sT2 (.delete 1) = .ok sT21 :=
    chain_ok (n := 0) (r := ⟨true, [2]⟩) (by simp [sT, sOC]) rfl (by rw [hq1]; rfl) (fun _ => checkB_sT21_1)
  have h3 : exec (casc eT [1, 2, 3]) false true 1 sT21 (.delete 3) = .ok sT213 :=
    chain_ok (n := 0) (r := ⟨true, [2]⟩) (by simp [sT]) rfl (by rw [hq3]; rfl) (fun _ => checkB_sT213_3)
  have hc : exec (casc eT [1, 2, 3]) false true 2 sT (.delete 2) = .ok sT213 :=
    chain_ok (n := 1) (r := ⟨true, []⟩) (by simp [sT, sOC, sC]) rfl
      (by rw [hq]; simp [runWith, h1, h3]) (fun _ => checkB_sT213_2)
  have hI : Inv sT := reachable_inv (.step (.create 3 [2]) (reach_sOC _)
    (by simp [step, sOC, sC, empty, CheckA, Live, sT]))
  exact ⟨hc, delete_chain_preserves hI hc⟩

/-- Control (`cascade_is_chain`'s sixth conjunct): "a Hook that never cascades: the order `1` is the
customer's only live referrer, its edge declared `Cascade()`, and the (empty) queue
commits; yet the customer's delete is refused. The law's Hook commits it (`cascade_witness`)". -/
theorem never_cascade_breaks :
    (∀ j rj, sOC j = some rj → rj.live = true → j ≠ 2 → 2 ∈ rj.refs → decide (j = 1) = true ∧ j ∈ [1, 2]) ∧
    runWith (exec (fun _ _ => []) false true 0) sOC2 [] = .ok sOC2 ∧
    exec (fun _ _ => []) false true 1 sOC (.delete 2) = .refused := by
  refine ⟨fun j rj hj hl hne hin => ?_, rfl, chain_unremoved_referrer_refused⟩
  by_cases h1 : j = 1
  · subst h1; exact ⟨by decide, by simp⟩
  · simp [sOC, sC, empty, Function.update, h1, hne] at hj

/-- A line `4` naming the order `1` by a restrict edge. -/
noncomputable def s4 : St := Function.update sOC 4 (some ⟨true, [1]⟩)
/-- The customer and the order deleted outside the chain: the order's check B skipped. -/
noncomputable def s4raw : St := Function.update (Function.update s4 2 (some ⟨false, []⟩)) 1 (some ⟨false, [2]⟩)

/-- Control (`cascade_is_chain`, "each child runs its own checks"; the judge is Go's `Outer`): "the order's edge
cascades, the line's is restrict: the chain refuses the customer's delete at the order's own check B; deleting the order
outside the chain (a hand-built store write, no step relation) skips that check and leaves the live line naming a deleted
order". -/
theorem outside_chain_breaks :
    Reach Checks.all s4 ∧ exec (casc (fun j => decide (j = 1)) [1, 2, 4]) false true 3 s4 (.delete 2) = .refused ∧
    ¬ Inv s4raw := by
  have h2 : s4 2 = some ⟨true, []⟩ := by simp [s4, sOC_2]
  have h1 : Function.update s4 2 (some (⟨false, []⟩ : Rec)) 1 = some ⟨true, [2]⟩ := by simp [s4, sOC_1]
  have hq1 : casc (fun j => decide (j = 1)) [1, 2, 4] (Function.update s4 2 (some (⟨false, []⟩ : Rec)))
      (.delete 2) = [.delete 1] := by rfl
  have hq2 : casc (fun j => decide (j = 1)) [1, 2, 4]
      (Function.update (Function.update s4 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩)) (.delete 1) = [] := by
    rfl
  have hnb : ¬ CheckB (Function.update (Function.update s4 2 (some (⟨false, []⟩ : Rec))) 1 (some ⟨false, [2]⟩)) 1 :=
    fun h => h 4 ⟨true, [1]⟩ (by simp [s4]) rfl (by simp) (by simp)
  have hin : exec (casc (fun j => decide (j = 1)) [1, 2, 4]) false true 2
      (Function.update s4 2 (some (⟨false, []⟩ : Rec))) (.delete 1) = .refused :=
    chain_refuses_referenced (n := 1) (r := ⟨true, [2]⟩) h1 rfl (by rw [hq2]; rfl) hnb
  refine ⟨.step (.create 4 [1]) (reach_sOC _) ?_, chain_failed_queue_refuses (n := 2) (r := ⟨true, []⟩) h2 rfl ?_,
    ?_⟩
  · have : sOC 4 = none := by simp [sOC, sC, empty]
    simp [step, this, CheckA, Live, sOC_1, s4]
  · rw [hq1]; simp [runWith, hin]
  · exact not_inv (i := 4) (t := 1) (r := ⟨true, [1]⟩) (by simp [s4raw, s4]) rfl (by simp) (by simp [Live, s4raw])

/-! ## Erase: check C, `InvStored`, the erased id

`erase t` removes a deleted record (Go `engine.OpErase`, `tx.Erase`: a `DELETE` in one SERIALIZABLE transaction). Its
check C is the `DELETE`'s foreign keys: a stored row other than `t` naming `t` fails it with 23503, answered 409
`referenced`. -/

lemma live_stored {s : St} {t : Id} (h : Live s t) : s t ≠ none := by
  obtain ⟨r, hr, _⟩ := h; simp [hr]

/-- Writing a record at `i` whose targets other than `i` are stored keeps `InvStored`. -/
lemma stored_update {s : St} {i : Id} {b : Bool} {refs : List Id} (hs : InvStored s)
    (hr : ∀ t ∈ refs, t ≠ i → s t ≠ none) : InvStored (Function.update s i (some ⟨b, refs⟩)) := by
  intro j r hj t ht
  by_cases hti : t = i
  · subst hti; simp
  rw [Function.update_of_ne hti]
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; exact hr t ht hti
  · rw [Function.update_of_ne hji] at hj; exact hs j r hj t ht

/-- Every whole command of z0's engine keeps `InvStored`: check A makes every new target live, a delete keeps the row,
and check C refuses the erase of a named record. -/
theorem stored_step_preserves {s s' : St} (c : Cmd) (hs : InvStored s) (h : step Checks.all s c = .ok s') :
    InvStored s' := by
  cases c with
  | create i refs =>
    simp only [step] at h; split_ifs at h with hc; cases h
    exact stored_update hs (fun t ht hti => live_stored (hc.2 rfl t ht hti))
  | update i refs =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h
      exact stored_update hs (fun t ht hti => live_stored (hc.2 rfl t ht hti))
    · cases h
  | restore i =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h
      exact stored_update hs (fun t ht hti => live_stored (hc.2 rfl t ht hti))
    · cases h
  | delete i =>
    simp only [step] at h; split at h
    · rename_i r0 hr0
      split_ifs at h with hc; cases h
      exact stored_update hs (fun t ht _ => hs i r0 hr0 t ht)
    · cases h
  | erase i =>
    simp only [step] at h; split at h
    · split_ifs at h with hc; cases h
      intro j r hj t ht
      have hji : j ≠ i := by rintro rfl; simp at hj
      rw [Function.update_of_ne hji] at hj
      have hti : t ≠ i := by rintro rfl; exact hc.2 rfl j r hj hji ht
      rw [Function.update_of_ne hti]; exact hs j r hj t ht
    · cases h
  | eraseSet S =>
    simp only [step] at h; split_ifs at h with hc; cases h
    intro j r hj t ht
    have hjS : j ∉ S := by intro hm; simp [wipe, hm] at hj
    simp only [wipe, hjS, if_false] at hj
    have htS : t ∉ S := hc.2 rfl j r hj hjS t ht
    simp only [wipe, htS, if_false]; exact hs j r hj t ht

/-- Rule: "an erase that passes its checks keeps both laws": every live record names live records only
(`Inv`), and every stored record, live or deleted, names stored records only (`InvStored`). -/
theorem erase_preserves {s s' : St} {t : Id} (hs : Inv s) (hS : InvStored s)
    (h : step Checks.all s (.erase t) = .ok s') : Inv s' ∧ InvStored s' :=
  ⟨inv_erase hs h, stored_step_preserves _ hS h⟩

/-- Every state reached by whole commands keeps `InvStored`. -/
theorem reachable_stored {s : St} (h : Reach Checks.all s) : InvStored s := by
  induction h with
  | empty => intro i r hi; simp [empty] at hi
  | step c _ hst ih => exact stored_step_preserves c ih hst

lemma sBoth_1 : sBoth 1 = some ⟨false, [2]⟩ := by simp [sBoth, sOd]
lemma sBoth_2 : sBoth 2 = some ⟨false, []⟩ := by simp [sBoth]

/-- `sBoth` with the customer `2` erased, with no check C. -/
noncomputable def sNoC : St := Function.update sBoth 2 none

/-- Necessity of check C: from the reachable `sBoth` (the deleted order `1` names the deleted customer `2`), z0 refuses
the erase of `2`; without check C it passes, and the state keeps `Inv` (no live record is involved) but breaks
`InvStored`: the order names a record that no longer exists, and its restore would find no row to check. -/
theorem drop_erase_check :
    step Checks.all sBoth (.erase 2) = .refused ∧ step { erase := false } sBoth (.erase 2) = .ok sNoC ∧
    Reach { erase := false } sNoC ∧ Inv sNoC ∧ ¬ InvStored sNoC := by
  have hC : ¬ CheckC sBoth 2 := fun h => h 1 _ sBoth_1 (by decide) (by simp)
  have hok : step { erase := false } sBoth (.erase 2) = .ok sNoC := by simp [step, sBoth_2, sNoC]
  refine ⟨by simp [step, sBoth_2, hC, Checks.all], hok, .step _ (reach_sBoth _) hok,
    inv_erase (reachable_inv (reach_sBoth _)) hok, fun h => ?_⟩
  exact h 1 ⟨false, [2]⟩ (by simp [sNoC, sBoth_1]) 2 (by simp) (by simp [sNoC])

/-- Rule: "an erased record is gone for good": after an erase of `t` no record is stored at `t`, and a restore,
an update, a delete and another erase of `t` are refused under any checks. Only a create can use the id again
(`erased_id_reusable`). -/
theorem erased_no_restore {ch ch' : Checks} {s s' : St} {t : Id} (h : step ch s (.erase t) = .ok s')
    (refs : List Id) :
    s' t = none ∧ step ch' s' (.restore t) = .refused ∧ step ch' s' (.update t refs) = .refused ∧
      step ch' s' (.delete t) = .refused ∧ step ch' s' (.erase t) = .refused := by
  have ht : s' t = none := by
    simp only [step] at h; split at h
    · split_ifs at h; cases h; simp
    · cases h
  simp [step, ht]

/-- `sBoth` with the order `1` erased. -/
noncomputable def sE1 : St := Function.update sBoth 1 none

lemma checkC_sBoth_1 : CheckC sBoth 1 := by
  intro j r hj hj1
  by_cases h2 : j = 2
  · subst h2; rw [sBoth_2] at hj; cases hj; simp
  · simp [sBoth, sOd, sOC, sC, empty, hj1, h2] at hj

lemma sE1_2 : sE1 2 = some ⟨false, []⟩ := by simp [sE1, sBoth_2]

lemma checkC_sE1_2 : CheckC sE1 2 := by
  intro j r hj hj2
  by_cases h1 : j = 1
  · subst h1; simp [sE1] at hj
  · simp [sE1, sBoth, sOd, sOC, sC, empty, h1, hj2] at hj

lemma erase_sBoth_1 : step Checks.all sBoth (.erase 1) = .ok sE1 := by
  simp [step, sBoth_1, checkC_sBoth_1, sE1]

lemma reach_sE1 : Reach Checks.all sE1 := .step _ (reach_sBoth _) erase_sBoth_1

/-- Non-vacuity, an erase chain: in a reachable state the deleted order `1` names the deleted customer `2`; the erase
of the customer is refused (check C), the order's passes, then the customer's passes and no record is left; the live
order of `sOC` cannot be erased. -/
theorem erase_chain :
    Reach Checks.all sBoth ∧ step Checks.all sBoth (.erase 2) = .refused ∧
    step Checks.all sBoth (.erase 1) = .ok sE1 ∧ step Checks.all sE1 (.erase 2) = .ok (Function.update sE1 2 none) ∧
    Reach Checks.all (Function.update sE1 2 none) ∧ (∀ i, Function.update sE1 2 none i = none) ∧
    step Checks.all sOC (.erase 1) = .refused := by
  have h2 : step Checks.all sE1 (.erase 2) = .ok (Function.update sE1 2 none) := by
    simp [step, sE1_2, checkC_sE1_2]
  refine ⟨reach_sBoth _, (drop_erase_check).1, erase_sBoth_1, h2, .step _ reach_sE1 h2, fun i => ?_, ?_⟩
  · by_cases h2' : i = 2
    · subst h2'; simp
    · by_cases h1 : i = 1
      · subst h1; simp [sE1]
      · simp [sE1, sBoth, sOd, sOC, sC, empty, h1, h2']
  · simp [step, sOC_1]

/-- Control (kept as it is): an erased id is free, and a create may use it again: here the
order id `1` after its erase, from a reachable state; both laws hold after. In Go the new record shares the rows that
name the id (audit, outbox); for an `Actor()` resource that reuse needs its own decision. -/
theorem erased_id_reusable :
    sE1 1 = none ∧ ∃ s', step Checks.all sE1 (.create 1 []) = .ok s' ∧ Reach Checks.all s' ∧ Inv s' ∧ InvStored s' := by
  have h1 : sE1 1 = none := by simp [sE1]
  have hok : step Checks.all sE1 (.create 1 []) = .ok (Function.update sE1 1 (some ⟨true, []⟩)) := by
    simp [step, h1, CheckA]
  have hR := Reach.step _ reach_sE1 hok
  exact ⟨h1, _, hok, hR, reachable_inv hR, reachable_stored hR⟩

/-! ## Deletion times and the retention pass (`z0_retention`, `z0.data.erase_after`)

Each whole command runs at a clock `tm` no earlier than the previous command's; a delete stamps its record with that
clock (`del`, Go `deleted_at`) and with its position in the serial order (`ord`). The pass at clock `x` erases a
deleted record whose delete is at least `max (w i) F` old: `w` its resource's window (`⊤` for Go's 0, never) and `F` the
outbox floor (8 days). The model is the whole commands of `Reach`, with no Hook queue: a queue stores several deletes in
one transaction, and `cascade_cycle_blocks_erase` shows what that allows; the next section covers it. -/

/-- A state with, per record, the clock of its last delete (`del`) and its position in the serial order (`ord`); the
clock of the last command (`now`) and the number of commands (`n`). -/
structure TSt where
  s : St
  del : Id → ℕ
  ord : Id → ℕ
  now : ℕ
  n : ℕ

/-- A delete stamps its record; no other command stamps. -/
def stamp : Cmd → (Id → ℕ) → ℕ → Id → ℕ
  | .delete i, f, v => Function.update f i v
  | _, f, _ => f

/-- States reached from the empty state by whole commands, each at a clock no earlier than the previous one. -/
inductive TReach : TSt → Prop
  | empty : TReach ⟨empty, fun _ => 0, fun _ => 0, 0, 0⟩
  | step {T : TSt} {s' : St} (c : Cmd) (tm : ℕ) : TReach T → T.now ≤ tm → step Checks.all T.s c = .ok s' →
      TReach ⟨s', stamp c T.del tm, stamp c T.ord T.n, tm, T.n + 1⟩

theorem treach_reach {T : TSt} (h : TReach T) : Reach Checks.all T.s := by
  induction h with
  | empty => exact .empty
  | step c tm _ _ hst ih => exact .step c ih hst

/-- What a timed state keeps: every deleted record was deleted at or before `now`, before the `n`-th command; a deleted
record other than its target, naming a deleted target, was deleted no later than it, and earlier in the serial order. -/
def TInv (T : TSt) : Prop :=
  (∀ j r, T.s j = some r → r.live = false → T.del j ≤ T.now ∧ T.ord j < T.n) ∧
  ∀ i r t rt, T.s i = some r → r.live = false → t ∈ r.refs → t ≠ i → T.s t = some rt → rt.live = false →
    T.del i ≤ T.del t ∧ T.ord i < T.ord t

/-- A command that leaves every deleted record as it was, stamping nothing, keeps `TInv`. -/
lemma tinv_keep {T : TSt} {s' : St} {tm : ℕ} (hT : TInv T) (hle : T.now ≤ tm)
    (hs' : ∀ j r, s' j = some r → r.live = false → T.s j = some r) :
    TInv ⟨s', T.del, T.ord, tm, T.n + 1⟩ := by
  refine ⟨fun j r hj hl => ?_, fun i r t rt hi hl ht hti htt hlt => ?_⟩
  · obtain ⟨h1, h2⟩ := hT.1 j r (hs' j r hj hl) hl
    exact ⟨h1.trans hle, Nat.lt_succ_of_lt h2⟩
  · exact hT.2 i r t rt (hs' i r hi hl) hl ht hti (hs' t rt htt hlt) hlt

lemma keep_live {s : St} {i : Id} {refs : List Id} :
    ∀ j r, Function.update s i (some ⟨true, refs⟩) j = some r → r.live = false → s j = some r := by
  intro j r hj hl
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; subst hj; simp at hl
  · rwa [Function.update_of_ne hji] at hj

lemma keep_none {s : St} {i : Id} : ∀ j r, Function.update s i none j = some r → r.live = false → s j = some r := by
  intro j r hj _
  by_cases hji : j = i
  · subst hji; simp at hj
  · rwa [Function.update_of_ne hji] at hj

lemma keep_wipe {s : St} {S : Set Id} : ∀ j r, wipe s S j = some r → r.live = false → s j = some r := by
  intro j r hj _
  by_cases hjS : j ∈ S
  · simp [wipe, hjS] at hj
  · simpa [wipe, hjS] using hj

lemma tinv_step {T : TSt} {s' : St} {c : Cmd} {tm : ℕ} (hT : TInv T) (hI : Inv T.s) (hle : T.now ≤ tm)
    (h : step Checks.all T.s c = .ok s') : TInv ⟨s', stamp c T.del tm, stamp c T.ord T.n, tm, T.n + 1⟩ := by
  cases c with
  | create i refs =>
    simp only [step] at h; split_ifs at h; cases h; exact tinv_keep hT hle keep_live
  | update i refs =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact tinv_keep hT hle keep_live
    · cases h
  | restore i =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact tinv_keep hT hle keep_live
    · cases h
  | erase i =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact tinv_keep hT hle keep_none
    · cases h
  | eraseSet S => simp only [step] at h; split_ifs at h; cases h; exact tinv_keep hT hle keep_wipe
  | delete i =>
    simp only [step] at h; split at h
    · rename_i r0 hr0
      split_ifs at h with hc; cases h
      refine ⟨fun j r hj hl => ?_, fun a r b rb ha hl hb hba hbb hlb => ?_⟩ <;> dsimp only at *
      · by_cases hji : j = i
        · subst hji; simp [stamp]
        · rw [Function.update_of_ne hji] at hj
          obtain ⟨h1, h2⟩ := hT.1 j r hj hl
          simp only [stamp, Function.update_of_ne hji]
          exact ⟨h1.trans hle, Nat.lt_succ_of_lt h2⟩
      · by_cases hai : a = i
        · -- the deleted record names a deleted target: under `Inv` it was live naming a live target
          subst hai
          simp only [Function.update_self, Option.some.injEq] at ha; subst ha
          rw [Function.update_of_ne hba] at hbb
          obtain ⟨r', h1, h2⟩ := hI a r0 hr0 hc.1 b hb
          rw [hbb] at h1; cases h1; simp [hlb] at h2
        · rw [Function.update_of_ne hai] at ha
          obtain ⟨h1, h2⟩ := hT.1 a r ha hl
          by_cases hbi : b = i
          · subst hbi; simp only [stamp, Function.update_self, Function.update_of_ne hai]
            exact ⟨h1.trans hle, h2⟩
          · rw [Function.update_of_ne hbi] at hbb
            simp only [stamp, Function.update_of_ne hai, Function.update_of_ne hbi]
            exact hT.2 a r b rb ha hl hb hba hbb hlb
    · cases h

theorem treach_inv {T : TSt} (h : TReach T) : TInv T := by
  induction h with
  | empty => exact ⟨fun j r hj => by simp [empty] at hj, fun i r _ _ hi => by simp [empty] at hi⟩
  | step c tm hr hle hst ih => exact tinv_step ih (reachable_inv (treach_reach hr)) hle hst

/-- Rule: "a deleted referrer of a deleted target was deleted no later than it": in a state reached by whole
commands, a deleted record naming a deleted record other than itself has the earlier or equal delete clock, and comes
strictly earlier in the serial order (the target's check B saw it not live). -/
theorem deleted_before_target {T : TSt} (h : TReach T) {i t : Id} {r rt : Rec} (hi : T.s i = some r)
    (hl : r.live = false) (ht : t ∈ r.refs) (hti : t ≠ i) (htt : T.s t = some rt) (hlt : rt.live = false) :
    T.del i ≤ T.del t ∧ T.ord i < T.ord t :=
  (treach_inv h).2 i r t rt hi hl ht hti htt hlt

/-- Record `i` is due for erase at the pass's clock `x`: it is deleted and its delete is at least `max (w i) F` old. -/
def Due (T : TSt) (w : Id → ℕ∞) (F : ℕ∞) (x : ℕ) (i : Id) : Prop :=
  ∃ r, T.s i = some r ∧ r.live = false ∧ (T.del i : ℕ∞) + max (w i) F ≤ x

/-- The windows are monotone along references (Go `CheckSetting`: `erase_after@r ≤ erase_after@t` for each Ref edge
`r → t`, 0 read as `⊤`): a referrer's window is at most its target's. -/
def Mono (T : TSt) (w : Id → ℕ∞) : Prop := ∀ i r t, T.s i = some r → t ∈ r.refs → t ≠ i → w i ≤ w t

/-- Rule (the window check): "with windows monotone along references, every referrer of a due record is due":
it is deleted (a live one would break `Inv`), deleted no later than its target, under a window no longer. -/
theorem due_referrers_due {T : TSt} (h : TReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w) {t i : Id}
    {r : Rec} (hd : Due T w F x t) (hi : T.s i = some r) (ht : t ∈ r.refs) (hti : t ≠ i) : Due T w F x i := by
  obtain ⟨rt, htt, hlt, hx⟩ := hd
  have hl : r.live = false := by
    cases hr : r.live
    · rfl
    · obtain ⟨r', h1, h2⟩ := reachable_inv (treach_reach h) i r hi hr t ht
      rw [htt] at h1; cases h1; simp [hlt] at h2
  refine ⟨r, hi, hl, le_trans ?_ hx⟩
  have h1 := (deleted_before_target h hi hl ht hti htt hlt).1
  exact add_le_add (by exact_mod_cast h1) (max_le_max (hw i r t hi ht hti) le_rfl)

/-- Rule: "the pass is never blocked for good": in a state reached by whole commands, with monotone windows,
when some record is due, some due record passes the erase's checks (the due record first in the serial order of
deletes: a referrer would be due and earlier). -/
theorem due_erasable {T : TSt} (h : TReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w)
    (hex : ∃ t, Due T w F x t) : ∃ t, Due T w F x t ∧ ∃ s', step Checks.all T.s (.erase t) = .ok s' := by
  classical
  have hk : ∃ k, ∃ t, Due T w F x t ∧ T.ord t = k := by
    obtain ⟨t, ht⟩ := hex; exact ⟨_, t, ht, rfl⟩
  obtain ⟨t, hdt, hkt⟩ := Nat.find_spec hk
  refine ⟨t, hdt, ?_⟩
  obtain ⟨rt, htt, hlt, _⟩ := id hdt
  have hC : CheckC T.s t := by
    intro j r hj hjt htr
    have hdj := due_referrers_due h hw hdt hj htr (Ne.symm hjt)
    obtain ⟨rj, hj', hlj, _⟩ := id hdj
    rw [hj] at hj'; cases hj'
    have hlt' := (deleted_before_target h hj hlj htr (Ne.symm hjt) htt hlt).2
    exact Nat.find_min hk (hkt ▸ hlt') ⟨j, hdj, rfl⟩
  exact ⟨Function.update T.s t none, by simp [step, htt, hlt, hC, Checks.all]⟩

/-- The trace of the witnesses: from the empty state at clock 0, create the customer `2` and the order `1` naming it,
delete the order at clock 10 and the customer at clock 20. -/
lemma treach_both : ∃ T, TReach T ∧ T.s = sBoth ∧ T.del 1 = 10 ∧ T.del 2 = 20 := by
  have h0 : TReach ⟨empty, fun _ => 0, fun _ => 0, 0, 0⟩ := .empty
  have h1 := TReach.step (.create 2 []) 0 h0 le_rfl (s' := sC) (by simp [step, empty, CheckA, sC])
  have h2 := TReach.step (.create 1 [2]) 0 h1 le_rfl (s' := sOC) (by simp [step, sC, empty, CheckA, Live, sOC])
  have h3 := TReach.step (.delete 1) 10 h2 (by simp) (s' := sOd) (by simp [step, sOC_1, checkB_sOC_1, sOd])
  have h4 := TReach.step (.delete 2) 20 h3 (by simp) (s' := sBoth)
    (by have : sOd 2 = some ⟨true, []⟩ := by simp [sOd, sOC, sC]
        simp [step, this, checkB_sOd_2, sBoth])
  exact ⟨_, h4, rfl, by simp [stamp], by simp [stamp]⟩

/-- Non-vacuity of the pass: on that trace, at clock 30 with windows 5 and floor 8 both records are due, the
customer's erase is refused and the order's passes; at clock 25 the order is due and the customer is not. -/
theorem pass_witness :
    ∃ T, TReach T ∧ T.s = sBoth ∧ Due T (fun _ => 5) 8 30 1 ∧ Due T (fun _ => 5) 8 30 2 ∧
      step Checks.all T.s (.erase 2) = .refused ∧ step Checks.all T.s (.erase 1) = .ok sE1 ∧
      Due T (fun _ => 5) 8 25 1 ∧ ¬ Due T (fun _ => 5) 8 25 2 := by
  obtain ⟨T, hT, hs, h1, h2⟩ := treach_both
  refine ⟨T, hT, hs, ⟨_, hs ▸ sBoth_1, rfl, ?_⟩, ⟨_, hs ▸ sBoth_2, rfl, ?_⟩, hs ▸ (drop_erase_check).1,
    hs ▸ erase_sBoth_1, ⟨_, hs ▸ sBoth_1, rfl, ?_⟩, fun ⟨r, _, _, hx⟩ => ?_⟩
  all_goals simp [h1, h2] at *
  all_goals norm_num at *

/-- Control (the window check): the order's window `⊤` (never) is longer than the customer's 5, against `Mono`. At
clock 30 the customer is due and the only record naming it is never due, so its erase is refused at every pass: the
pass is blocked for good. -/
theorem window_check_needed :
    ∃ T, TReach T ∧ ¬ Mono T (fun i => if i = 1 then ⊤ else 5) ∧ Due T (fun i => if i = 1 then ⊤ else 5) 8 30 2 ∧
      (∀ x, ¬ Due T (fun i => if i = 1 then ⊤ else 5) 8 x 1) ∧ step Checks.all T.s (.erase 2) = .refused := by
  obtain ⟨T, hT, hs, h1, h2⟩ := treach_both
  refine ⟨T, hT, fun hm => ?_, ⟨_, hs ▸ sBoth_2, rfl, ?_⟩, fun x ⟨r, _, _, hx⟩ => ?_, hs ▸ (drop_erase_check).1⟩
  · have := hm 1 _ 2 (hs ▸ sBoth_1) (by simp) (by decide); simp at this
  · simp [h2]; norm_num
  · simp at hx

/-- Control: a Hook's cascade can store a deleted cycle that no erase passes. From the reachable `sCycle` (order `1`
and customer `2` name each other, live), the delete of `2` whose Hook queues the delete of `1` succeeds in one
transaction; in the result both are deleted and name each other, and check C refuses the erase of each. So
a single `erase` (and, `erase_set_of_one`, a set of one) cannot remove it: the pass erases the due set at once
(`due_set_erasable`, `cascade_cycle_set_erased`). -/
theorem cascade_cycle_blocks_erase :
    let s2 := Function.update (Function.update sCycle 2 (some ⟨false, [1]⟩)) 1 (some ⟨false, [2]⟩)
    Reach Checks.all sCycle ∧ exec hk1 false true 2 sCycle (.delete 2) = .ok s2 ∧ Inv s2 ∧
      step Checks.all s2 (.erase 1) = .refused ∧ step Checks.all s2 (.erase 2) = .refused := by
  intro s2
  have hc1 : sCycle 1 = some ⟨true, [2]⟩ := by simp [sCycle, sOC]
  have hc2 : sCycle 2 = some ⟨true, [1]⟩ := by simp [sCycle]
  have h21 : s2 1 = some ⟨false, [2]⟩ := by simp [s2]
  have h22 : s2 2 = some ⟨false, [1]⟩ := by simp [s2]
  have hB1 : CheckB s2 1 := by
    intro j r hj hl hj1
    by_cases h2 : j = 2
    · subst h2; rw [h22] at hj; cases hj; simp at hl
    · simp [s2, hj1, h2, sCycle, sOC, sC, empty] at hj
  have hB2 : CheckB s2 2 := by
    intro j r hj hl _
    by_cases h1 : j = 1
    · subst h1; rw [h21] at hj; cases hj; simp at hl
    · by_cases h2 : j = 2
      · subst h2; rw [h22] at hj; cases hj; simp at hl
      · simp [s2, h1, h2, sCycle, sOC, sC, empty] at hj
  have hin : exec hk1 false true 1 (Function.update sCycle 2 (some ⟨false, [1]⟩)) (.delete 1) = .ok s2 :=
    chain_ok (n := 0) (r := ⟨true, [2]⟩) (by simp [hc1]) rfl (by simp [runWith, hk1, s2]) (fun _ => hB1)
  have hc : exec hk1 false true 2 sCycle (.delete 2) = .ok s2 :=
    chain_ok (n := 1) (r := ⟨true, [1]⟩) hc2 rfl (by simp [runWith, hk1, hin]) (fun _ => hB2)
  have hR := two_cycle_not_deletable.1
  have hC1 : ¬ CheckC s2 1 := fun h => h 2 _ h22 (by decide) (by simp)
  have hC2 : ¬ CheckC s2 2 := fun h => h 1 _ h21 (by decide) (by simp)
  exact ⟨hR, hc, delete_chain_preserves (reachable_inv hR) hc, by simp [step, h21, hC1, Checks.all],
    by simp [step, h22, hC2, Checks.all]⟩

/-! ## Transactions with Hook cascades, and the pass by sets

`cascade_cycle_blocks_erase` shows that one erase at a time can be blocked for good. The pass therefore erases a SET
of due records in one statement (`Cmd.eraseSet`, check `CheckCS`): PostgreSQL checks a NO ACTION foreign key at the end
of the statement, so the members may name each other. Here the history is whole transactions (`texec`: a command and
its Hook's queue, nested, as `exec H false true`, `texec_exec`), each at one clock `tm` no earlier than the previous;
every delete in it, queued ones included, stamps its record with `tm`. The pass's own transactions are among them (a
set erase with no Hook). `ord` and `n` of `TSt` are not used here. -/

/-- A state and the delete clock of each record. -/
abbrev TS := St × (Id → ℕ)

/-- The queued commands, one after another; the first refusal refuses all. -/
def trun (f : TS → Cmd → Option TS) : TS → List Cmd → Option TS
  | x, [] => some x
  | x, c :: cs => match f x c with
    | some y => trun f y cs
    | none => none

/-- A write that is not a delete: `step`, then its queue; the clocks are kept. -/
noncomputable def texecW (run : TS → List Cmd → Option TS) (H : St → Cmd → List Cmd) (x : TS) (c : Cmd) :
    Option TS :=
  match step Checks.all x.1 c with
  | .ok s1 => run (s1, x.2) (H s1 c)
  | .refused => none

open Classical in
/-- `exec H false true` (z0's engine) with the clock: a delete stamps its record with the transaction's `tm`. -/
noncomputable def texec (H : St → Cmd → List Cmd) (tm : ℕ) : ℕ → TS → Cmd → Option TS
  | 0, _, _ => none
  | n + 1, x, .delete t =>
    match x.1 t with
    | some r =>
      if r.live then
        match trun (texec H tm n) (Function.update x.1 t (some ⟨false, r.refs⟩), Function.update x.2 t tm)
            (H (Function.update x.1 t (some ⟨false, r.refs⟩)) (.delete t)) with
        | some y => if CheckB y.1 t then some y else none
        | none => none
      else none
    | none => none
  | n + 1, x, .create i refs => texecW (trun (texec H tm n)) H x (.create i refs)
  | n + 1, x, .update i refs => texecW (trun (texec H tm n)) H x (.update i refs)
  | n + 1, x, .restore i => texecW (trun (texec H tm n)) H x (.restore i)
  | n + 1, x, .erase i => texecW (trun (texec H tm n)) H x (.erase i)
  | n + 1, x, .eraseSet S => texecW (trun (texec H tm n)) H x (.eraseSet S)

lemma trun_run {f : TS → Cmd → Option TS} {g : St → Cmd → Res}
    (hf : ∀ {x y : TS} (c : Cmd), f x c = some y → g x.1 c = .ok y.1) :
    ∀ (cs : List Cmd) {x y : TS}, trun f x cs = some y → runWith g x.1 cs = .ok y.1
  | [], x, y, h => by simp only [trun, Option.some.injEq] at h; subst h; rfl
  | c :: cs, x, y, h => by
    simp only [trun] at h; split at h
    · rename_i z hz; simp only [runWith, hf c hz]; exact trun_run hf cs h
    · cases h

/-- The timed transaction is z0's engine: its state is the one `exec H false true` gives. -/
theorem texec_exec {H : St → Cmd → List Cmd} {tm : ℕ} :
    ∀ (n : ℕ) {x y : TS} (c : Cmd), texec H tm n x c = some y → exec H false true n x.1 c = .ok y.1
  | 0, _, _, _, h => by simp [texec] at h
  | n + 1, x, y, c, h => by
    have ih : ∀ {x y : TS} (c : Cmd), texec H tm n x c = some y → exec H false true n x.1 c = .ok y.1 :=
      fun c h => texec_exec n c h
    cases c
    case delete t =>
      simp only [texec] at h; split at h
      · rename_i r ht
        split_ifs at h with hl
        split at h
        · rename_i z hz
          split_ifs at h with hB; cases h
          have hq := trun_run ih _ hz
          simp only [exec, ht, hl, true_and, Bool.false_eq_true, false_implies, ↓reduceIte]
          simp only at hq; rw [hq]; simp [hB]
        · cases h
      · cases h
    all_goals
      simp only [texec, texecW] at h; split at h
      · rename_i s1 hs1; simp only [exec, execW, hs1]; exact trun_run ih _ h
      · cases h

/-- What holds inside a transaction at clock `tm`, with `P` the deletes stored and not yet checked: the invariant
except at `P`; every deleted record was deleted at or before `tm`; a deleted referrer of a deleted target was deleted
no later than it; a deleted member of `P` was deleted at `tm`. -/
def K (P : Set Id) (tm : ℕ) (x : TS) : Prop :=
  InvEx P x.1 ∧ (∀ j r, x.1 j = some r → r.live = false → x.2 j ≤ tm) ∧
  (∀ i r t rt, x.1 i = some r → r.live = false → t ∈ r.refs → t ≠ i → x.1 t = some rt → rt.live = false →
    x.2 i ≤ x.2 t) ∧
  (∀ t ∈ P, ∀ rt, x.1 t = some rt → rt.live = false → x.2 t = tm)

/-- A step that is not a delete turns no record deleted. -/
lemma step_keeps_deleted {s s1 : St} {c : Cmd} (hc : ∀ t, c ≠ .delete t) (h : step Checks.all s c = .ok s1) :
    ∀ j r, s1 j = some r → r.live = false → s j = some r := by
  cases c with
  | create i refs => simp only [step] at h; split_ifs at h; cases h; exact keep_live
  | update i refs =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact keep_live
    · cases h
  | restore i =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact keep_live
    · cases h
  | erase i =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact keep_none
    · cases h
  | eraseSet S => simp only [step] at h; split_ifs at h; cases h; exact keep_wipe
  | delete t => exact absurd rfl (hc t)

lemma k_step {P : Set Id} {tm : ℕ} {x : TS} {s1 : St} {c : Cmd} (hc : ∀ t, c ≠ .delete t) (hK : K P tm x)
    (h : step Checks.all x.1 c = .ok s1) : K P tm (s1, x.2) := by
  have hk := step_keeps_deleted hc h
  obtain ⟨h1, h2, h3, h4⟩ := hK
  exact ⟨invEx_step c h1 h, fun j r hj hl => h2 j r (hk j r hj hl) hl,
    fun i r t rt hi hl ht hti htt hlt => h3 i r t rt (hk i r hi hl) hl ht hti (hk t rt htt hlt) hlt,
    fun t hP rt ht hl => h4 t hP rt (hk t rt ht hl) hl⟩

lemma k_trun {P : Set Id} {tm : ℕ} {f : TS → Cmd → Option TS}
    (hf : ∀ {x y : TS} (c : Cmd), K P tm x → f x c = some y → K P tm y) :
    ∀ (cs : List Cmd) {x y : TS}, K P tm x → trun f x cs = some y → K P tm y
  | [], x, y, hx, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hx
  | c :: cs, x, y, hx, h => by
    simp only [trun] at h; split at h
    · rename_i z hz; exact k_trun hf cs (hf c hx hz) h
    · cases h

/-- Storing the delete of the live `t` at `tm`: its live targets that are deleted are pending (`P`), so deleted at
`tm` too; its deleted referrers were deleted at or before `tm`. -/
lemma k_store {P : Set Id} {tm : ℕ} {x : TS} {t : Id} {r : Rec} (hK : K P tm x) (ht : x.1 t = some r)
    (hl : r.live = true) :
    K (insert t P) tm (Function.update x.1 t (some ⟨false, r.refs⟩), Function.update x.2 t tm) := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  refine ⟨invEx_store h1 ht, fun j rj hj hlj => ?_, fun i ri u ru hi hli hu hui hut hlu => ?_,
    fun u hu ru hut hlu => ?_⟩ <;> dsimp only at *
  · by_cases hjt : j = t
    · subst hjt; simp
    · rw [Function.update_of_ne hjt] at hj ⊢; exact h2 j rj hj hlj
  · by_cases hit : i = t
    · subst hit
      simp only [Function.update_self, Option.some.injEq] at hi; subst hi
      rw [Function.update_of_ne hui] at hut ⊢
      have huP : u ∈ P := by
        by_contra hn
        obtain ⟨r', h5, h6⟩ := h1 i r ht hl u hu hn
        rw [hut] at h5; cases h5; simp [hlu] at h6
      simp [h4 u huP ru hut hlu]
    · rw [Function.update_of_ne hit] at hi ⊢
      by_cases hut' : u = t
      · subst hut'; simp only [Function.update_self]; exact h2 i ri hi hli
      · rw [Function.update_of_ne hut'] at hut ⊢; exact h3 i ri u ru hi hli hu hui hut hlu
  · by_cases hut' : u = t
    · subst hut'; simp
    · rw [Function.update_of_ne hut'] at hut ⊢
      exact h4 u ((Set.mem_insert_iff.mp hu).resolve_left hut') ru hut hlu

/-- After the queue, check B of `t` gives back `P`. -/
lemma k_checkB {P : Set Id} {tm : ℕ} {z : TS} {t : Id} (hx : K (insert t P) tm z) (hB : CheckB z.1 t) :
    K P tm z := by
  refine ⟨fun j r' hj hl u hu hup => ?_, hx.2.1, hx.2.2.1, fun u hu => hx.2.2.2 u (Set.mem_insert_of_mem _ hu)⟩
  by_cases hut : u = t
  · subst hut
    by_cases hjt : j = u
    · subst hjt; exact ⟨r', hj, hl⟩
    · exact absurd hu (hB j r' hj hl hjt)
  · exact hx.1 j r' hj hl u hu (by simp [hut, hup])

lemma k_texec {H : St → Cmd → List Cmd} {tm : ℕ} :
    ∀ (n : ℕ) (P : Set Id) {x y : TS} (c : Cmd), K P tm x → texec H tm n x c = some y → K P tm y
  | 0, _, _, _, _, _, h => by simp [texec] at h
  | n + 1, P, x, y, c, hK, h => by
    have ih : ∀ (P : Set Id) {x y : TS} (c : Cmd), K P tm x → texec H tm n x c = some y → K P tm y :=
      fun P _ _ c hK h => k_texec n P c hK h
    cases c
    case delete t =>
      simp only [texec] at h; split at h
      · rename_i r ht
        split_ifs at h with hl
        split at h
        · rename_i z hz
          split_ifs at h with hB; cases h
          exact k_checkB (k_trun (fun c hK h => ih (insert t P) c hK h) _ (k_store hK ht hl) hz) hB
        · cases h
      · cases h
    all_goals
      simp only [texec, texecW] at h; split at h
      · rename_i s1 hs1
        exact k_trun (fun c hK h => ih P c hK h) _ (k_step (fun _ => Cmd.noConfusion) hK hs1) h
      · cases h

/-- States reached from the empty state by transactions with any Hook and any depth, each at a clock no earlier than
the previous one. -/
inductive HReach : TSt → Prop
  | empty : HReach ⟨empty, fun _ => 0, fun _ => 0, 0, 0⟩
  | step {T : TSt} {y : TS} (H : St → Cmd → List Cmd) (n : ℕ) (c : Cmd) (tm : ℕ) : HReach T → T.now ≤ tm →
      texec H tm n (T.s, T.del) c = some y → HReach ⟨y.1, y.2, T.ord, tm, T.n⟩

/-- What a state between transactions keeps. -/
def HInv (T : TSt) : Prop :=
  Inv T.s ∧ (∀ j r, T.s j = some r → r.live = false → T.del j ≤ T.now) ∧
  ∀ i r t rt, T.s i = some r → r.live = false → t ∈ r.refs → t ≠ i → T.s t = some rt → rt.live = false →
    T.del i ≤ T.del t

theorem hreach_inv {T : TSt} (h : HReach T) : HInv T := by
  induction h with
  | empty => exact ⟨fun i r hi => by simp [empty] at hi, fun j r hj => by simp [empty] at hj,
      fun i r _ _ hi => by simp [empty] at hi⟩
  | step H n c tm _ hle hx ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hK := k_texec n ∅ c ⟨invEx_of_inv h1 ∅, fun j r hj hl => (h2 j r hj hl).trans hle, h3,
      fun t ht => absurd ht (Set.notMem_empty t)⟩ hx
    exact ⟨fun j r hj hl u hu => hK.1 j r hj hl u hu (Set.notMem_empty u), hK.2.1, hK.2.2.1⟩

/-- Rule: "a deleted referrer of a deleted target was deleted no later than it", in every state
reached by transactions with Hook cascades to any depth (the pass's set erases included). A cascade deletes both in
one transaction at one clock, so the clocks may be equal and there is no strict serial order
(compare `deleted_before_target`, whole commands only). -/
theorem cascade_deleted_before_target {T : TSt} (h : HReach T) {i t : Id} {r rt : Rec} (hi : T.s i = some r)
    (hl : r.live = false) (ht : t ∈ r.refs) (hti : t ≠ i) (htt : T.s t = some rt) (hlt : rt.live = false) :
    T.del i ≤ T.del t :=
  (hreach_inv h).2.2 i r t rt hi hl ht hti htt hlt

/-- Rule: "with windows monotone along references, every referrer of a due record is due", cascades
included. -/
theorem cascade_referrers_due {T : TSt} (h : HReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w) {t i : Id}
    {r : Rec} (hd : Due T w F x t) (hi : T.s i = some r) (ht : t ∈ r.refs) (hti : t ≠ i) : Due T w F x i := by
  obtain ⟨rt, htt, hlt, hx⟩ := hd
  have hl : r.live = false := by
    cases hr : r.live
    · rfl
    · obtain ⟨r', h1, h2⟩ := (hreach_inv h).1 i r hi hr t ht
      rw [htt] at h1; cases h1; simp [hlt] at h2
  refine ⟨r, hi, hl, le_trans ?_ hx⟩
  exact add_le_add (by exact_mod_cast cascade_deleted_before_target h hi hl ht hti htt hlt)
    (max_le_max (hw i r t hi ht hti) le_rfl)

/-- Rule: "the pass erases every due record, in one statement, and is never blocked": in every state
reached by transactions with Hook cascades (deleted cycles included) and the pass's own set erases, with monotone
windows, the set `D` of all due records is closed (no stored record outside it names a member), its erase in one
statement passes, and the pass's transaction (no Hook) reaches a state of the same kind where no member is stored.
Every due record is in `D`. Control: `cascade_cycle_blocks_erase` (one record at a time is not enough; with
`erase_set_of_one`, a set of one is that erase). Witness: `cascade_cycle_set_erased`. -/
theorem due_set_erasable {T : TSt} (h : HReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w) :
    CheckCS T.s {t | Due T w F x t} ∧
    step Checks.all T.s (.eraseSet {t | Due T w F x t}) = .ok (wipe T.s {t | Due T w F x t}) ∧
    (∀ tm, T.now ≤ tm → HReach ⟨wipe T.s {t | Due T w F x t}, T.del, T.ord, tm, T.n⟩) ∧
    ∀ t, Due T w F x t → wipe T.s {t | Due T w F x t} t = none := by
  have hC : CheckCS T.s {t | Due T w F x t} := by
    intro j r hj hjD t ht htD
    have hjt : t ≠ j := by rintro rfl; exact hjD htD
    exact hjD (cascade_referrers_due h hw htD hj ht hjt)
  have hst : step Checks.all T.s (.eraseSet {t | Due T w F x t}) = .ok (wipe T.s {t | Due T w F x t}) := by
    have hD : ∀ i ∈ {t | Due T w F x t}, ∃ r, T.s i = some r ∧ r.live = false :=
      fun i ⟨r, hr, hl, _⟩ => ⟨r, hr, hl⟩
    simp only [step]; exact if_pos ⟨hD, fun _ => hC⟩
  refine ⟨hC, hst, fun tm hle => ?_, fun t ht => by simp [wipe, Set.mem_setOf_eq.mpr ht]⟩
  exact HReach.step (fun _ _ => []) 1 (.eraseSet {t | Due T w F x t}) tm h hle (y := (wipe T.s _, T.del))
    (by simp only [texec, texecW, hst]; rfl)

/-- A write that is not a delete, with no Hook, is one step. -/
lemma texec_plain {tm : ℕ} {x : TS} {s1 : St} {c : Cmd} (hc : ∀ t, c ≠ .delete t)
    (h : step Checks.all x.1 c = .ok s1) : texec (fun _ _ => []) tm 1 x c = some (s1, x.2) := by
  cases c
  case delete t => exact absurd rfl (hc t)
  all_goals simp only [texec, texecW, h]; rfl

/-- The deleted cycle of `cascade_cycle_blocks_erase`, and its delete clocks. -/
noncomputable def sCycD : St := Function.update (Function.update sCycle 2 (some ⟨false, [1]⟩)) 1 (some ⟨false, [2]⟩)

def dCyc : Id → ℕ := Function.update (Function.update (fun _ => 0) 2 10) 1 10

lemma sCycD_1 : sCycD 1 = some ⟨false, [2]⟩ := by simp [sCycD]
lemma sCycD_2 : sCycD 2 = some ⟨false, [1]⟩ := by simp [sCycD]
lemma sCycD_rest {j : Id} (h1 : j ≠ 1) (h2 : j ≠ 2) : sCycD j = none := by
  simp [sCycD, h1, h2, sCycle, sOC, sC, empty]

/-- The trace: create the customer `2` and the order `1` naming it, let `2` name `1` (clock 0), then delete `2` at
clock 10 with the Hook that deletes `1` (`hk1`): both are deleted at 10 and name each other. -/
lemma hreach_cycD : HReach ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ := by
  have h0 : HReach ⟨empty, fun _ => 0, fun _ => 0, 0, 0⟩ := .empty
  have h1 := HReach.step _ 1 (.create 2 []) 0 h0 le_rfl
    (texec_plain (x := (empty, fun _ => 0)) (s1 := sC) (fun _ => Cmd.noConfusion)
      (by simp [step, empty, CheckA, sC]))
  have h2 := HReach.step _ 1 (.create 1 [2]) 0 h1 le_rfl
    (texec_plain (x := (sC, fun _ => 0)) (s1 := sOC) (fun _ => Cmd.noConfusion)
      (by simp [step, sC, empty, CheckA, Live, sOC]))
  have hO2 : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
  have hA : CheckA sOC 2 [1] := by
    intro t ht _; rw [List.mem_singleton.mp ht]; exact ⟨⟨true, [2]⟩, by simp [sOC], rfl⟩
  have h3 := HReach.step _ 1 (.update 2 [1]) 0 h2 le_rfl
    (texec_plain (x := (sOC, fun _ => 0)) (s1 := sCycle) (fun _ => Cmd.noConfusion)
      (by simp [step, hO2, hA, sCycle]))
  have hc1 : sCycle 1 = some ⟨true, [2]⟩ := by simp [sCycle, sOC]
  have hc2 : sCycle 2 = some ⟨true, [1]⟩ := by simp [sCycle]
  have hB1 : CheckB sCycD 1 := by
    intro j r hj hl hj1
    by_cases h2 : j = 2
    · subst h2; rw [sCycD_2] at hj; cases hj; simp at hl
    · rw [sCycD_rest hj1 h2] at hj; cases hj
  have hB2 : CheckB sCycD 2 := by
    intro j r hj hl hj2
    by_cases h1 : j = 1
    · subst h1; rw [sCycD_1] at hj; cases hj; simp at hl
    · rw [sCycD_rest h1 hj2] at hj; cases hj
  have hin : texec hk1 10 1 (Function.update sCycle 2 (some ⟨false, [1]⟩), Function.update (fun _ => 0) 2 10)
      (.delete 1) = some (sCycD, dCyc) := by
    have e1 : (Function.update sCycle 2 (some ⟨false, [1]⟩)) 1 = some ⟨true, [2]⟩ := by simp [hc1]
    have e2 : Function.update (Function.update sCycle 2 (some ⟨false, [1]⟩)) 1 (some ⟨false, [2]⟩) = sCycD := rfl
    have e3 : hk1 sCycD (.delete 1) = [] := rfl
    simp only [texec, e1, ↓reduceIte, e2, e3, trun, hB1]
    rfl
  have hcas : texec hk1 10 2 (sCycle, fun _ => 0) (.delete 2) = some (sCycD, dCyc) := by
    simp only [texec, hc2, ↓reduceIte]
    have e3 : hk1 (Function.update sCycle 2 (some ⟨false, [1]⟩)) (.delete 2) = [.delete 1] := rfl
    simp only [e3, trun, hin, hB2, ↓reduceIte]
  exact HReach.step hk1 2 (.delete 2) 10 h3 (by simp) hcas

/-- Witness: on that trace, at clock 30 with windows 5 and floor 8, both records are due; each erase alone
is refused (`cascade_cycle_blocks_erase`), the erase of the due set passes and leaves no record at all. -/
theorem cascade_cycle_set_erased :
    ∃ T, HReach T ∧ T.s = sCycD ∧ Mono T (fun _ => 5) ∧ Due T (fun _ => 5) 8 30 1 ∧ Due T (fun _ => 5) 8 30 2 ∧
      step Checks.all T.s (.erase 1) = .refused ∧ step Checks.all T.s (.erase 2) = .refused ∧
      step Checks.all T.s (.eraseSet {t | Due T (fun _ => 5) 8 30 t}) = .ok (fun _ => none) := by
  have hd1 : Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun _ => 5) 8 30 1 := ⟨_, sCycD_1, rfl, by simp [dCyc]; norm_num⟩
  have hd2 : Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun _ => 5) 8 30 2 := ⟨_, sCycD_2, rfl, by simp [dCyc]; norm_num⟩
  refine ⟨_, hreach_cycD, rfl, fun _ _ _ _ _ _ => le_rfl, hd1, hd2,
    (cascade_cycle_blocks_erase).2.2.2.1, (cascade_cycle_blocks_erase).2.2.2.2, ?_⟩
  rw [(due_set_erasable hreach_cycD (fun _ _ _ _ _ _ => le_rfl)).2.1]
  congr 1; funext j
  by_cases hD : Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun _ => 5) 8 30 j
  · simp [wipe, hD]
  · have hj1 : j ≠ 1 := by rintro rfl; exact hD hd1
    have hj2 : j ≠ 2 := by rintro rfl; exact hD hd2
    simp [wipe, hD, sCycD_rest hj1 hj2]

/-- Control (the window check, cascades included): on the same reachable cycle, the order's window `⊤` (never) is
longer than the customer's 5, against `Mono`. At every clock the order is never due; whenever the customer is due, the
set of due records is not closed and its erase is refused: the customer is never erased. -/
theorem cascade_window_check_needed :
    HReach ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ ∧ ¬ Mono ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun i => if i = 1 then ⊤ else 5) ∧
    Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun i => if i = 1 then ⊤ else 5) 8 30 2 ∧
    ∀ x, ¬ Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun i => if i = 1 then ⊤ else 5) 8 x 1 ∧
      (Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun i => if i = 1 then ⊤ else 5) 8 x 2 →
        step Checks.all sCycD (.eraseSet {t | Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩
          (fun i => if i = 1 then ⊤ else 5) 8 x t}) = .refused) := by
  have hn1 : ∀ x, ¬ Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun i => if i = 1 then ⊤ else 5) 8 x 1 :=
    fun x ⟨r, _, _, hx⟩ => by simp at hx
  refine ⟨hreach_cycD, fun hm => ?_, ⟨_, sCycD_2, rfl, by simp [dCyc]; norm_num⟩, fun x => ⟨hn1 x, fun h2 => ?_⟩⟩
  · have := hm 1 _ 2 sCycD_1 (by simp) (by decide); simp at this
  · simp only [step]
    refine if_neg (fun ⟨_, hC⟩ => hC rfl 1 _ sCycD_1 (hn1 x) 2 (by simp) h2)

/-! ## The pass's rounds: seeds closed under referrers

A round reads at most `N` due records (the seeds). Its set is the seeds closed under referrers, `Clo`: every stored
record that names a member is added, to a fixpoint. The closure is closed whatever the seeds (`clo_checkCS`); under
`Mono` it is due (`clo_due`), so the cap bounds the seeds, not the set erased. -/

/-- The seeds `S` closed under referrers: a stored record naming a member is a member. -/
inductive Clo (s : St) (S : Set Id) : Id → Prop
  | seed {t : Id} : t ∈ S → Clo s S t
  | ref {t j : Id} {r : Rec} : Clo s S t → s j = some r → t ∈ r.refs → Clo s S j

/-- No stored record outside the closure names a member: the closure passes check `CheckCS`, whatever the seeds. -/
lemma clo_checkCS (s : St) (S : Set Id) : CheckCS s {t | Clo s S t} :=
  fun _ _ hj hjC _ ht htC => hjC (Clo.ref htC hj ht)

/-- Under `Mono`, the closure of due seeds is due (`cascade_referrers_due`, by induction on the closure). -/
lemma clo_due {T : TSt} (h : HReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w) {S : Set Id}
    (hS : ∀ t ∈ S, Due T w F x t) {t : Id} (ht : Clo T.s S t) : Due T w F x t := by
  induction ht with
  | seed h0 => exact hS _ h0
  | @ref t j r _ hj htr ih =>
    by_cases hjt : t = j
    · subst hjt; exact ih
    · exact cascade_referrers_due h hw ih hj htr hjt

/-- Rule: "a round erases its due seeds together with every record that names them, in one
statement, whatever the cap": in every state reached by transactions with Hook cascades, with monotone windows, for
any set `S` of due seeds (one, `N`, or all), the closure of `S` under referrers holds `S`, is due and closed, its erase
in one statement passes, and the pass's transaction reaches a state of the same kind. -/
theorem due_closure_erasable {T : TSt} (h : HReach T) {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (hw : Mono T w)
    {S : Set Id} (hS : ∀ t ∈ S, Due T w F x t) :
    S ⊆ {t | Clo T.s S t} ∧ (∀ t, Clo T.s S t → Due T w F x t) ∧ CheckCS T.s {t | Clo T.s S t} ∧
    step Checks.all T.s (.eraseSet {t | Clo T.s S t}) = .ok (wipe T.s {t | Clo T.s S t}) ∧
    (∀ tm, T.now ≤ tm → HReach ⟨wipe T.s {t | Clo T.s S t}, T.del, T.ord, tm, T.n⟩) := by
  have hD : ∀ t, Clo T.s S t → Due T w F x t := fun t ht => clo_due h hw hS ht
  have hst : step Checks.all T.s (.eraseSet {t | Clo T.s S t}) = .ok (wipe T.s {t | Clo T.s S t}) := by
    have hd : ∀ i ∈ {t | Clo T.s S t}, ∃ r, T.s i = some r ∧ r.live = false :=
      fun i hi => by obtain ⟨r, hr, hl, _⟩ := hD i hi; exact ⟨r, hr, hl⟩
    simp only [step]; exact if_pos ⟨hd, fun _ => clo_checkCS _ _⟩
  refine ⟨fun t ht => Clo.seed ht, hD, clo_checkCS _ _, hst, fun tm hle => ?_⟩
  exact HReach.step (fun _ _ => []) 1 (.eraseSet {t | Clo T.s S t}) tm h hle (y := (wipe T.s _, T.del))
    (by simp only [texec, texecW, hst]; rfl)

/-- One round of the pass: the seeds `pick T`, closed under referrers, erased in one statement. -/
noncomputable def passRound (pick : TSt → Set Id) (T : TSt) : TSt :=
  ⟨wipe T.s {t | Clo T.s (pick T) t}, T.del, T.ord, T.now, T.n⟩

lemma due_wipe {T : TSt} {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} {C : Set Id} {t : Id} :
    Due ⟨wipe T.s C, T.del, T.ord, T.now, T.n⟩ w F x t ↔ Due T w F x t ∧ t ∉ C := by
  classical
  by_cases hC : t ∈ C <;> simp [Due, wipe, hC]

lemma mono_wipe {T : TSt} {w : Id → ℕ∞} (hw : Mono T w) (C : Set Id) :
    Mono ⟨wipe T.s C, T.del, T.ord, T.now, T.n⟩ w := by
  classical
  intro i r t hi ht hti
  by_cases hC : i ∈ C
  · simp [wipe, hC] at hi
  · simp only [wipe, hC, if_false] at hi; exact hw i r t hi ht hti

/-- Rule: "a due set of any size is erased, whatever the cap": rounds of the pass at clock `x`
whose seeds are due, and not empty while anything is due (any cap of at least one), started in a reachable state with
monotone windows and finitely many due records, reach after as many rounds as records are due a reachable state where
nothing is due at `x`. A cycle longer than the cap goes whole in the round that seeds one of its members. -/
theorem pass_rounds_erase_all {w : Id → ℕ∞} {F : ℕ∞} {x : ℕ} (pick : TSt → Set Id)
    (hp : ∀ T, ∀ t ∈ pick T, Due T w F x t) (hne : ∀ T, (∃ t, Due T w F x t) → (pick T).Nonempty) :
    ∀ (n : ℕ) (T : TSt), HReach T → Mono T w → {t | Due T w F x t}.Finite → {t | Due T w F x t}.ncard ≤ n →
      HReach ((passRound pick)^[n] T) ∧ ∀ t, ¬ Due ((passRound pick)^[n] T) w F x t := by
  intro n
  induction n with
  | zero =>
    intro T h _ hf hn
    have he : {t | Due T w F x t} = ∅ := (Set.ncard_eq_zero hf).mp (Nat.le_zero.mp hn)
    simp only [Function.iterate_zero, id]
    exact ⟨h, fun t ht => by
      have : t ∈ {t | Due T w F x t} := ht
      rw [he] at this; exact this⟩
  | succ n ih =>
    intro T h hw hf hn
    rw [Function.iterate_succ_apply]
    have hR : HReach (passRound pick T) := (due_closure_erasable h hw (hp T)).2.2.2.2 T.now le_rfl
    have hD : {t | Due (passRound pick T) w F x t} = {t | Due T w F x t} \ {t | Clo T.s (pick T) t} := by
      ext t; exact due_wipe
    refine ih _ hR (mono_wipe hw _) (hD ▸ hf.diff) ?_
    rw [hD]
    by_cases hex : ∃ t, Due T w F x t
    · obtain ⟨p, hpm⟩ := hne T hex
      have hss : {t | Due T w F x t} \ {t | Clo T.s (pick T) t} ⊂ {t | Due T w F x t} :=
        (Set.ssubset_iff_of_subset Set.diff_subset).mpr ⟨p, hp T p hpm, fun hm => hm.2 (Clo.seed hpm)⟩
      have := Set.ncard_lt_ncard hss hf
      omega
    · have he : {t | Due T w F x t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun t ht => hex ⟨t, ht⟩)
      simp [he]

/-- Witness (a cap of one): on the reachable deleted cycle, the seed `{1}` alone is refused
(`erase_set_of_one`, `cascade_cycle_blocks_erase`); closed under referrers it holds `2` too, its erase passes and
leaves no record. -/
theorem cascade_cycle_one_seed_erased :
    step Checks.all sCycD (.eraseSet {1}) = .refused ∧ Clo sCycD {1} 2 ∧
    step Checks.all sCycD (.eraseSet {t | Clo sCycD {1} t}) = .ok (fun _ => none) := by
  have hd1 : Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun _ => 5) 8 30 1 := ⟨_, sCycD_1, rfl, by simp [dCyc]; norm_num⟩
  have hS : ∀ t ∈ ({1} : Set Id), Due ⟨sCycD, dCyc, fun _ => 0, 10, 0⟩ (fun _ => 5) 8 30 t := by
    intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hd1
  have h1 : Clo sCycD {1} 1 := Clo.seed rfl
  have h2 : Clo sCycD {1} 2 := Clo.ref h1 sCycD_2 (by simp)
  refine ⟨by rw [erase_set_of_one]; exact (cascade_cycle_blocks_erase).2.2.2.1, h2, ?_⟩
  rw [(due_closure_erasable hreach_cycD (fun _ _ _ _ _ _ => le_rfl) hS).2.2.2.1]
  congr 1; funext j
  by_cases hj : Clo sCycD {1} j
  · simp [wipe, hj]
  · have hj1 : j ≠ 1 := by rintro rfl; exact hj h1
    have hj2 : j ≠ 2 := by rintro rfl; exact hj h2
    simp [wipe, hj, sCycD_rest hj1 hj2]

/-- The records the refused members `R` name, to a fixpoint. -/
inductive Fwd (s : St) (R : Set Id) : Id → Prop
  | seed {t : Id} : t ∈ R → Fwd s R t
  | ref {j t : Id} {r : Rec} : Fwd s R j → s j = some r → t ∈ r.refs → Fwd s R t

/-- Rule: "a refused member stays, with every member it names": if the set `C` is closed and the
members `R` are refused (by the rows or `in_use`, or not due), then `C` without `R` and everything `R` names, to a
fixpoint, is closed too. -/
theorem drop_refused_closed {s : St} {C : Set Id} (hC : CheckCS s C) (R : Set Id) :
    CheckCS s (C \ {t | Fwd s R t}) := by
  intro j r hj hjm t ht htm
  by_cases hjC : j ∈ C
  · have hjF : Fwd s R j := by
      by_contra hn; exact hjm ⟨hjC, hn⟩
    exact htm.2 (Fwd.ref hjF hj ht)
  · exact hC j r hj hjC t ht htm.1

/-- Control: on the deleted cycle, `{1, 2}` is closed; with `1` refused, dropping `1` alone leaves `2`,
which the stored `1` names: the set is open and its erase refused. Dropping what `1` names, to a fixpoint, is closed. -/
theorem drop_refused_alone_open :
    CheckCS sCycD {1, 2} ∧ ¬ CheckCS sCycD ({1, 2} \ {1}) ∧ CheckCS sCycD ({1, 2} \ {t | Fwd sCycD {1} t}) := by
  have hC : CheckCS sCycD {1, 2} := by
    intro j r hj hjC _ _ _
    have hj1 : j ≠ 1 := by rintro rfl; simp at hjC
    have hj2 : j ≠ 2 := by rintro rfl; simp at hjC
    rw [sCycD_rest hj1 hj2] at hj; cases hj
  exact ⟨hC, fun h => h 1 _ sCycD_1 (by simp) 2 (by simp) (by simp), drop_refused_closed hC _⟩

lemma stored_delete {s : St} {t : Id} {r : Rec} (hs : InvStored s) (ht : s t = some r) :
    InvStored (Function.update s t (some ⟨false, r.refs⟩)) :=
  stored_update hs (fun u hu _ => hs t r ht u hu)

lemma trun_stored {f : TS → Cmd → Option TS}
    (hf : ∀ {x y : TS} (c : Cmd), InvStored x.1 → f x c = some y → InvStored y.1) :
    ∀ (cs : List Cmd) {x y : TS}, InvStored x.1 → trun f x cs = some y → InvStored y.1
  | [], x, y, hx, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hx
  | c :: cs, x, y, hx, h => by
    simp only [trun] at h; split at h
    · rename_i z hz; exact trun_stored hf cs (hf c hx hz) h
    · cases h

lemma texec_stored {H : St → Cmd → List Cmd} {tm : ℕ} :
    ∀ (n : ℕ) {x y : TS} (c : Cmd), InvStored x.1 → texec H tm n x c = some y → InvStored y.1
  | 0, _, _, _, _, h => by simp [texec] at h
  | n + 1, x, y, c, hx, h => by
    have ih : ∀ {x y : TS} (c : Cmd), InvStored x.1 → texec H tm n x c = some y → InvStored y.1 :=
      fun c hx h => texec_stored n c hx h
    cases c
    case delete t =>
      simp only [texec] at h; split at h
      · rename_i r ht
        split_ifs at h with hl
        split at h
        · rename_i z hz
          split_ifs at h with hB; cases h
          exact trun_stored ih _ (stored_delete hx ht) hz
        · cases h
      · cases h
    all_goals
      simp only [texec, texecW] at h; split at h
      · rename_i s1 hs1; exact trun_stored ih _ (stored_step_preserves _ hx hs1) h
      · cases h

/-- Every state reached by transactions with Hook cascades to any depth (the pass's set erases included)
keeps `InvStored`: a stored record names stored records only. -/
theorem hreach_stored {T : TSt} (h : HReach T) : InvStored T.s := by
  induction h with
  | empty => intro i r hi; simp [empty] at hi
  | step H n c tm _ _ hx ih => exact texec_stored n c ih hx

/-! ## A leaf's raw delete

The identity module writes its private tables (`token`, `mfa`, `recovery`, …) with raw SQL outside the engine: a
revoke, a rotation's use, the cut and the hourly prune are each `UPDATE … SET deleted_at = now() WHERE … AND deleted_at
IS NULL`. No check B runs there. A LEAF is a set `L` of ids that no stored record names: no edge targets the resource
(`Private()` refuses one at start; `api_keys.minted_by_token` stays a value, not an edge).

Law `leaf_delete_preserves`: on a leaf, check B holds of every member in every state (so the engine's check would
answer the same), the raw soft delete of ANY members keeps `Inv` and the leaf, and the raw delete of one live member is
the engine's own delete. Witness `leaf_witness` (the order of `sOC`, which nothing names). Control
`named_raw_delete_breaks`: the raw delete of the customer, which the order names, leaves a live record naming a deleted
one (the engine refuses it, 409).
-/

/-- No stored record names a member of `L`. -/
def Leaf (s : St) (L : Id → Bool) : Prop := ∀ j r, s j = some r → ∀ t ∈ r.refs, L t = false

/-- The raw soft delete of the members `P` picks (one `UPDATE … SET deleted_at … WHERE`): each record kept, deleted,
with its references. -/
def rawDel (s : St) (P : Id → Bool) : St := fun j => if P j then (s j).map (fun r => ⟨false, r.refs⟩) else s j

/-- Rule: "the module's raw revoke and prune of a leaf need no check B". On a leaf `L`: check B holds of
every member; the raw soft delete of any members of `L` keeps `Inv` and keeps `L` a leaf; and the raw delete of one
live member is the engine's delete of it, with its checks. -/
theorem leaf_delete_preserves {s : St} {L P : Id → Bool} (hs : Inv s) (hL : Leaf s L)
    (hP : ∀ t, P t = true → L t = true) :
    (∀ t, L t = true → CheckB s t) ∧ Inv (rawDel s P) ∧ Leaf (rawDel s P) L ∧
    ∀ t r, L t = true → s t = some r → r.live = true → step Checks.all s (.delete t) = .ok (rawDel s (· == t)) := by
  have hB : ∀ t, L t = true → CheckB s t := fun t ht j r hj _ _ hin => by simp [hL j r hj t hin] at ht
  refine ⟨hB, ?_, ?_, ?_⟩
  · intro j r hj hl t ht
    unfold rawDel at hj
    by_cases hpj : P j = true
    · rw [if_pos hpj] at hj
      obtain ⟨r0, -, rfl⟩ := Option.map_eq_some_iff.1 hj
      simp at hl
    · rw [if_neg hpj] at hj
      have hLt : L t = false := hL j r hj t ht
      have hPt : P t = false := by
        cases hpt : P t
        · rfl
        · rw [hP t hpt] at hLt; cases hLt
      obtain ⟨r', hr', hl'⟩ := hs j r hj hl t ht
      exact ⟨r', by simp [rawDel, hPt, hr'], hl'⟩
  · intro j r hj t ht
    unfold rawDel at hj
    by_cases hpj : P j = true
    · rw [if_pos hpj] at hj
      obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.1 hj
      exact hL j r0 hr0 t ht
    · rw [if_neg hpj] at hj; exact hL j r hj t ht
  · intro t r ht hr hl
    simp only [step, hr]
    rw [if_pos ⟨hl, fun _ => hB t ht⟩]
    congr 1
    funext j
    by_cases hj : j = t
    · subst hj; simp [rawDel, hr]
    · simp [rawDel, hj]

/-- The order is a leaf of `sOC`: nothing names id 1. -/
lemma leaf_sOC : Leaf sOC (· == 1) := by
  intro j r hj t ht
  unfold sOC sC at hj
  by_cases h1 : j = 1
  · subst h1; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
    simp only [List.mem_singleton] at ht; subst ht; rfl
  by_cases h2 : j = 2
  · subst h2; simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, Function.update_of_ne,
      Function.update_self, Option.some.injEq] at hj; subst hj; simp at ht
  simp [h1, h2, empty] at hj

/-- Witness (`leaf_delete_preserves` not vacuous): in `sOC` the order (id 1) is a leaf; its raw delete keeps `Inv` and
is the engine's delete. -/
theorem leaf_witness :
    Inv (rawDel sOC (· == 1)) ∧ step Checks.all sOC (.delete 1) = .ok (rawDel sOC (· == 1)) := by
  have hs : Inv sOC := reachable_inv (reach_sOC _)
  have h := leaf_delete_preserves hs leaf_sOC (P := (· == 1)) (fun _ h => h)
  exact ⟨h.2.1, h.2.2.2 1 ⟨true, [2]⟩ rfl (by simp [sOC]) rfl⟩

/-- Control (`named_raw_delete_breaks`): the customer (id 2) is named by the live order. Its raw soft delete leaves the
order live and naming a deleted record (`Inv` fails); the engine's delete is refused (409 `referenced`). -/
theorem named_raw_delete_breaks : ¬ Inv (rawDel sOC (· == 2)) ∧ step Checks.all sOC (.delete 2) = .refused := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : rawDel sOC (· == 2) 1 = some ⟨true, [2]⟩ := by simp [rawDel, sOC]
    obtain ⟨r, hr, hl⟩ := h 1 ⟨true, [2]⟩ h1 rfl 2 (by simp)
    simp [rawDel, sOC, sC] at hr
    subst hr; simp at hl
  · have h2 : sOC 2 = some ⟨true, []⟩ := by simp [sOC, sC]
    simp only [step, h2]
    rw [if_neg]
    intro hb
    exact hb.2 rfl 1 ⟨true, [2]⟩ (by simp [sOC]) rfl (by decide) (by simp)

/-! ## A private row's raw insert, and no restore

The module's raw SQL also INSERTS private rows (a token at a login or a rotation, a TOTP factor, recovery codes, a
password, an OTP) and may change an edge column. No engine check A runs there, so the statement must read each named
parent's liveness itself. Law `raw_put_preserves`: such a write, with check A, keeps `Inv`, and it IS the engine's
create (an id never used) or update (a live record), the same state. `parentless_put_needs_no_read`: a row naming no
parent but itself passes check A in every state, so a table with no parent edge needs no read. Control
`unread_parent_put_breaks`: after the parent's delete (its cascade ended the live children), an insert that does not
read the parent leaves a live row naming a deleted one; the engine's create is refused. The other serial order, the
insert first, is the cascade's: the parent's delete then ends the new row with the others (`SetWrite.const_set_once`).

Law `deleted_stays_deleted` (the restore-off mark): every command but a restore of `i` leaves a deleted
record `i` deleted or erased. A resource with no restore operation is never live again once deleted. Controls
`restore_undeletes` (the excluded command: a restore of a deleted record makes it live under every check set),
`drop_restore_check` (a restore without check A) and, in the identity laws, `Tokens.restore_breaks_revocation`.
-/

/-- Rule: "a raw write making a private row live, or changing its edge column, reads each named
parent's liveness in its own statement". With check A it keeps `Inv`, and it is the engine's create of an unused id
and the engine's update of a live record, with the same state. -/
theorem raw_put_preserves {s : St} {i : Id} {refs : List Id} (hs : Inv s) (hA : CheckA s i refs) :
    Inv (Function.update s i (some ⟨true, refs⟩)) ∧
    (s i = none → step Checks.all s (.create i refs) = .ok (Function.update s i (some ⟨true, refs⟩))) ∧
    (∀ r, s i = some r → r.live = true →
      step Checks.all s (.update i refs) = .ok (Function.update s i (some ⟨true, refs⟩))) := by
  refine ⟨inv_write hs hA, fun hi => ?_, fun r hi hl => ?_⟩
  · simp only [step]; rw [if_pos ⟨hi, fun _ => hA⟩]
  · simp only [step, hi]; rw [if_pos ⟨hl, fun _ => hA⟩]

/-- A row that names no parent (or only itself) passes check A in every state: its table needs no read. -/
theorem parentless_put_needs_no_read {i : Id} {refs : List Id} (h : ∀ t ∈ refs, t = i) (s : St) : CheckA s i refs :=
  fun t ht hti => absurd (h t ht) hti

/-- Control (`unread_parent_put_breaks`): the customer (id 2) deleted, as its cascade leaves it. An insert of the
order 1 naming it that does not read it leaves a live record naming a deleted one (`Inv` fails); the engine's create,
check A, is refused. -/
theorem unread_parent_put_breaks :
    Inv (Function.update sC 2 (some ⟨false, []⟩)) ∧
    ¬ Inv (Function.update (Function.update sC 2 (some ⟨false, []⟩)) 1 (some ⟨true, [2]⟩)) ∧
    step Checks.all (Function.update sC 2 (some ⟨false, []⟩)) (.create 1 [2]) = .refused := by
  refine ⟨?_, ?_, by simp [step, CheckA, Live, sC, Checks.all]⟩
  · intro j r hj hl t _
    by_cases h2 : j = 2
    · subst h2; simp at hj; subst hj; simp at hl
    · simp [h2, sC, empty] at hj
  · intro h
    obtain ⟨r, hr, hl⟩ := h 1 ⟨true, [2]⟩ (by simp) rfl 2 (by simp)
    simp at hr; subst hr; simp at hl

/-- Rule ("a revoke is a DELETE that is never undone"): every command but a restore of `i` leaves a deleted
record `i` deleted or erased, under any checks. -/
theorem deleted_stays_deleted {ch : Checks} {s s' : St} {c : Cmd} {i : Id} {r : Rec} (hi : s i = some r)
    (hl : r.live = false) (hc : c ≠ .restore i) (h : step ch s c = .ok s') :
    s' i = none ∨ ∃ r', s' i = some r' ∧ r'.live = false := by
  cases c with
  | create k refs =>
    simp only [step] at h; split_ifs at h with hk; cases h
    by_cases hki : i = k
    · subst hki; rw [hi] at hk; exact absurd hk.1 (by simp)
    · exact .inr ⟨r, by simp [Function.update_of_ne hki, hi], hl⟩
  | update k refs =>
    simp only [step] at h; split at h
    · rename_i rk hk
      split_ifs at h with hc'; cases h
      by_cases hki : i = k
      · subst hki; rw [hi] at hk; cases hk; simp [hl] at hc'
      · exact .inr ⟨r, by simp [Function.update_of_ne hki, hi], hl⟩
    · cases h
  | delete k =>
    simp only [step] at h; split at h
    · rename_i rk hk
      split_ifs at h; cases h
      by_cases hki : i = k
      · subst hki; exact .inr ⟨⟨false, rk.refs⟩, by simp, rfl⟩
      · exact .inr ⟨r, by simp [Function.update_of_ne hki, hi], hl⟩
    · cases h
  | restore k =>
    have hki : i ≠ k := fun e => hc (by rw [e])
    simp only [step] at h; split at h
    · split_ifs at h; cases h; exact .inr ⟨r, by simp [Function.update_of_ne hki, hi], hl⟩
    · cases h
  | erase k =>
    simp only [step] at h; split at h
    · split_ifs at h; cases h
      by_cases hki : i = k
      · subst hki; exact .inl (by simp)
      · exact .inr ⟨r, by simp [Function.update_of_ne hki, hi], hl⟩
    · cases h
  | eraseSet S =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hS : i ∈ S
    · exact .inl (by simp [wipe, hS])
    · exact .inr ⟨r, by simp [wipe, hS, hi], hl⟩

/-- Control (`restore_undeletes`, of `deleted_stays_deleted`'s exclusion `c ≠ .restore i`): the one excluded command, a
restore of a deleted record with no parent, makes it live again under every check set, so a resource is kept deleted
only by having no restore operation. -/
theorem restore_undeletes (ch : Checks) (s : St) (h : s 5 = some ⟨false, []⟩) :
    step ch s (.restore 5) = .ok (Function.update s 5 (some ⟨true, []⟩)) := by
  simp only [step, h]
  rw [if_pos ⟨rfl, fun _ t ht _ => by simp at ht⟩]

/-! ## An update reads the targets it names

The engine's check A of an update of a live record reads the targets of the Refs the write names (the
client's body names the field, or its value changes; `RefScope.judged`) and not the targets of the Refs it keeps (left
out of the body, untouched by the Hook, so copied from the record before). A create and a restore read every target
(`RefScope.rows_judge_every_edge_of_create_restore`; a restore without it breaks `Inv`, `drop_restore_check`). In this
model a write is a list of targets, so the update is split into `named ++ kept`, with `kept` drawn from the record
before: an unnamed Ref left unjudged carries the old value (`RefScope.kept_from_old`). -/

open Classical in
/-- The update of record `i` as z0's engine runs it: the record must be live, and check A reads the
`named` targets only; the `kept` targets are written as they were. -/
noncomputable def updNamed (s : St) (i : Id) (named kept : List Id) : Res :=
  match s i with
  | some r => if r.live = true ∧ CheckA s i named then .ok (Function.update s i (some ⟨true, named ++ kept⟩))
    else .refused
  | none => .refused

/-- Rule: "a kept target of a live record is live": under `Inv`, every target the live record before names, so every
target an update keeps, passes check A without a read. -/
theorem kept_live {s : St} {i : Id} {r : Rec} {kept : List Id} (hs : Inv s) (hi : s i = some r) (hl : r.live = true)
    (hk : ∀ t ∈ kept, t ∈ r.refs) : CheckA s i kept :=
  fun t ht _ => hs i r hi hl t (hk t ht)

/-- Rule: "check A that reads only the named targets answers as check A that reads all of them": under `Inv`, with the
kept targets drawn from the record before, this update is the update of `Reference` (`step`) of the whole
record: the same answer and the same state. -/
theorem named_update_eq_step {s : St} {i : Id} {named kept : List Id} (hs : Inv s)
    (hk : ∀ r, s i = some r → ∀ t ∈ kept, t ∈ r.refs) :
    updNamed s i named kept = step Checks.all s (.update i (named ++ kept)) := by
  cases hi : s i with
  | none => simp [updNamed, step, hi]
  | some r =>
    by_cases hl : r.live = true
    · have hK := kept_live hs hi hl (hk r hi)
      have e : CheckA s i (named ++ kept) ↔ CheckA s i named :=
        ⟨fun h t ht => h t (List.mem_append_left _ ht), fun h t ht hti =>
          (List.mem_append.1 ht).elim (fun h1 => h t h1 hti) (fun h2 => hK t h2 hti)⟩
      classical
      simp only [updNamed, step, hi, Checks.all, true_implies, e]
    · simp [updNamed, step, hi, hl]

/-- Rule: "the update that reads the named targets keeps INV" (`step_preserves` for the narrowed check A). -/
theorem named_update_preserves {s s' : St} {i : Id} {named kept : List Id} (hs : Inv s)
    (hk : ∀ r, s i = some r → ∀ t ∈ kept, t ∈ r.refs) (h : updNamed s i named kept = .ok s') : Inv s' :=
  step_preserves _ hs (by rw [← named_update_eq_step hs hk]; exact h)

/-- A delete of a target that a live record other than it names is refused (check B). -/
lemma delete_named_refused {s : St} {j t : Id} {r : Rec} (hj : s j = some r) (hl : r.live = true) (ht : t ∈ r.refs)
    (hjt : j ≠ t) : step Checks.all s (.delete t) = .refused := by
  simp only [step]; split
  · rw [if_neg]; rintro ⟨_, hB⟩; exact hB rfl j r hj hl hjt ht
  · rfl

/-- Rule: "a kept edge has no write skew": a delete of a target the update keeps is refused by check B both on the
snapshot the update read and after it commits, so the update and that delete never both pass on one snapshot
(unlike a named edge, `write_skew_breaks_inv`, which is why writes with Refs stay SERIALIZABLE). This is a lemma on
one state; it rules out the race only if a concurrent update of the same row `i` (one that moves the edge away, so
that a delete of `t` passes) conflicts with this one: first-updater-wins, which PostgreSQL gives at REPEATABLE READ
and SERIALIZABLE (40001 on the second updater). At READ COMMITTED a PATCH built on an old snapshot rewrites the whole
record and can put back an edge another transaction moved away before deleting its target; z0 runs these writes
SERIALIZABLE. -/
theorem kept_target_undeletable {s : St} {i t : Id} {r : Rec} {named kept : List Id} (hi : s i = some r)
    (hl : r.live = true) (hk : ∀ t ∈ kept, t ∈ r.refs) (ht : t ∈ kept) (hti : t ≠ i) :
    step Checks.all s (.delete t) = .refused ∧
    ∀ s', updNamed s i named kept = .ok s' → step Checks.all s' (.delete t) = .refused := by
  refine ⟨delete_named_refused hi hl (hk t ht) (Ne.symm hti), fun s' h => ?_⟩
  simp only [updNamed, hi] at h; split_ifs at h; cases h
  exact delete_named_refused (j := i) (r := ⟨true, named ++ kept⟩) (by simp) rfl
    (List.mem_append_right _ ht) (Ne.symm hti)

/-- Witness and control. Witness: in `sOC` the live order 1 names no target in the write and keeps the customer 2: the
update passes with no read and keeps `Inv`, and the delete of the customer is refused. Control (`hk` is needed): a
"kept" target that the record before does not name (the absent 5, which the engine must never classify as kept: a
create's default, a replace's value) passes the narrowed check and breaks `Inv`. -/
theorem named_update_cases :
    updNamed sOC 1 [] [2] = .ok (Function.update sOC 1 (some ⟨true, [2]⟩)) ∧
    Inv (Function.update sOC 1 (some ⟨true, [2]⟩)) ∧ step Checks.all sOC (.delete 2) = .refused ∧
    updNamed sOC 1 [] [5] = .ok (Function.update sOC 1 (some ⟨true, [5]⟩)) ∧
    ¬ Inv (Function.update sOC 1 (some ⟨true, [5]⟩)) := by
  have h1 : sOC 1 = some ⟨true, [2]⟩ := by simp [sOC]
  have hu : updNamed sOC 1 [] [2] = .ok (Function.update sOC 1 (some ⟨true, [2]⟩)) := by
    simp [updNamed, h1, CheckA]
  refine ⟨hu, named_update_preserves (reachable_inv (reach_sOC _)) (fun r hr t ht => by
      rw [h1] at hr; cases hr; exact ht) hu,
    (kept_target_undeletable (named := []) h1 rfl (fun t ht => ht) (by simp) (by decide)).1,
    by simp [updNamed, h1, CheckA], ?_⟩
  exact not_inv (i := 1) (t := 5) (r := ⟨true, [5]⟩) (by simp) rfl (by simp) (by simp [Live, sOC, sC, empty])

end Z0Laws.Reference

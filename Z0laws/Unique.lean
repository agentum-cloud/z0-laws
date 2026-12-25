import Mathlib.Tactic

/-!
# Unique: at most one live record holds a tuple

Calvin (round table 12): a resource may declare a unique constraint over several fields (an edge is its `<name>_id`
field), e.g. `(order_id, tag_id)` of a join resource: at most one LIVE record has a given tuple. The single-field
`Unique()` is the one-element tuple. Before this file no law of z0 covered `Unique()` (the Elixir-era
`Spec/KeyReplay.lean`, now in the tag `z0laws-pre-restart`, is about replaying a key verdict at a snapshot, not about the
live index); this is the first.

The model. A record is live or deleted (soft delete keeps the row) and has a value or NULL (`none`) for each field. A
resource declares a list of tuples `T`. Two records clash on a tuple when every member of the tuple is non-NULL in the
first and the two have equal values on every member (`Clash`). NULL: a tuple with a NULL member never clashes. This is
PostgreSQL's default for a unique index (NULLS DISTINCT; z0's DDL never says NULLS NOT DISTINCT), and what both stores
do today for one field: the PostgreSQL store's partial unique index `... WHERE deleted_at IS NULL`, and the memory
store's `clash` (`internal/memstore/memstore.go`), which skips a NULL value on either side; `model.Field.Unique` says
"a NULL is never equal to another". The two stores agree today. For a tuple the memory store must skip the tuple when
any member is NULL on the written record (a NULL member of the other record then makes the values differ), as the
index does.

The engine (`step`): a create, an update (replace), a patch and a restore of a deleted record write a live record at
`i`; each is refused with `conflict` (409 `unique_conflict`) when another live record clashes with it on a declared
tuple (`Free`), and changes nothing then. A delete frees its tuples (the deleted row is not live, the index is partial)
and checks none. A restore of a live record answers ok and changes nothing (z0's `OpRestore`). A create of a taken id,
a write of a missing or deleted id, a delete of a deleted one answer `refused` (409 on the id, or 404), not this law's.

Laws: `unique_tuple_invariant` (every command keeps `Inv`, from any state that satisfies it; `reachable_inv` from the
empty state), `unique_conflict_iff_dup` (a write answers conflict exactly when, written, it would leave a duplicate: the
check refuses nothing else), `unique_conflict_changes_nothing`, `unique_single_is_tuple_one` (today's one-field rule,
as the memory store's `clash` reads, is the case of one-element tuples), the accepted disclosure
`unique_conflict_ignores_sight` and `unique_conflict_discloses`. Witnesses: `delete_frees_tuple`,
`null_member_never_conflicts`. Control: `unique_without_restore_check` (a restore that does not check makes a duplicate).

Patch is modelled by its merge: each field of the patch overwrites (a null sets NULL), the others are kept; a field
check or a hook after the merge is not modelled (the record the store writes is the one checked). Values are compared
after z0's normalization (NFC text, lower-case email, canonical IP and domain; `model.Compare` by type): two values
equal here are the ones z0 stores equal.

Assumed, not proved: whole commands run in one serial order (SERIALIZABLE, with the retry on 40001 and 40P01 and once
on 23505); a refused command writes nothing (one transaction, rolled back). Not modelled: concurrency (the probe trigger
and the transaction-scoped advisory lock per constraint key that the Go uses so writers of one key queue); the index
names and how a store maps a violated index to its field; the field named in the 409 (schema data, the same for every
holder); an empty tuple (the Go must refuse it at declaration; here it would allow one live record); ids (fresh on
create; a client-chosen id taken by a deleted record is 409 on `id`, `Policy.create_existing_id_discloses`); the policy
(below); a migration that adds a tuple to a table holding duplicates (it must fail, as `CREATE UNIQUE INDEX` does).

The accepted disclosure (`docs/policy.md`, "Accepted disclosures"): a unique value is global, so a write whose tuple a
record the actor cannot see holds answers the same conflict as a visible one. `step` takes no actor: the answer is a
function of the state, and `unique_conflict_ignores_sight` says which, a conflict exactly when a live record clashes,
whoever can see it. `unique_conflict_discloses`: two states that agree on every record an actor sees answer one create
differently (conflict, ok). It is NOT stated over the `Policy` model, whose records carry no field values (that needs a
rewrite of `Policy`): there the rule is asked before the store, so a write the rule refuses answers its refusal first,
and the conflict is seen only by a write the rule allows.
-/

namespace Z0Laws.Unique

abbrev Id := ℕ
/-- A field name; an edge is its `<name>_id` field. -/
abbrev Field := ℕ
/-- A value after z0's normalization. -/
abbrev Val := ℕ

structure Rec where
  live : Bool
  /-- `none` is NULL. -/
  vals : Field → Option Val

abbrev St := Id → Option Rec
abbrev Tuple := List Field

def empty : St := fun _ => none

/-- `r` clashes with `q` on `t`: no member of `t` is NULL in `r`, and `r` and `q` are equal on every member. -/
def Clash (t : Tuple) (r q : Rec) : Prop := (∀ f ∈ t, r.vals f ≠ none) ∧ ∀ f ∈ t, r.vals f = q.vals f

/-- The law: no two live records clash on a declared tuple. -/
def Inv (T : List Tuple) (s : St) : Prop :=
  ∀ t ∈ T, ∀ a b ra rb, a ≠ b → s a = some ra → s b = some rb → ra.live = true → rb.live = true → ¬ Clash t ra rb

/-- The check of a write of `r` at `i`: no other live record clashes with `r` on a declared tuple. -/
def Free (T : List Tuple) (s : St) (i : Id) (r : Rec) : Prop :=
  ∀ t ∈ T, ∀ j q, j ≠ i → s j = some q → q.live = true → ¬ Clash t r q

def write (s : St) (i : Id) (r : Rec) : St := Function.update s i (some r)

/-- A patch: `some v` overwrites a field with `v` (`none` is null), `none` keeps it. -/
def merge (v : Field → Option Val) (p : Field → Option (Option Val)) : Field → Option Val :=
  fun f => (p f).getD (v f)

inductive Cmd
  | create (i : Id) (vals : Field → Option Val) | update (i : Id) (vals : Field → Option Val)
  | patch (i : Id) (p : Field → Option (Option Val)) | delete (i : Id) | restore (i : Id)

inductive Ans | ok | conflict | refused
  deriving DecidableEq

/-- Whether a restore checks the tuples; `Checks.all` is z0's engine. -/
structure Checks where
  (restore : Bool := true)

def Checks.all : Checks := {}

open Classical in
/-- Write `r` at `i` if `chk` is off or the tuples are free, else answer conflict and keep the state. -/
noncomputable def commit (chk : Bool) (T : List Tuple) (s : St) (i : Id) (r : Rec) : St × Ans :=
  if chk = true → Free T s i r then (write s i r, .ok) else (s, .conflict)

/-- One whole command: the state after it and its answer. -/
noncomputable def step (ch : Checks) (T : List Tuple) (s : St) : Cmd → St × Ans
  | .create i vals => match s i with
    | none => commit true T s i ⟨true, vals⟩
    | some _ => (s, .refused)
  | .update i vals => match s i with
    | some r => if r.live then commit true T s i ⟨true, vals⟩ else (s, .refused)
    | none => (s, .refused)
  | .patch i p => match s i with
    | some r => if r.live then commit true T s i ⟨true, merge r.vals p⟩ else (s, .refused)
    | none => (s, .refused)
  | .delete i => match s i with
    | some r => if r.live then (write s i ⟨false, r.vals⟩, .ok) else (s, .refused)
    | none => (s, .refused)
  | .restore i => match s i with
    | some r => if r.live then (s, .ok) else commit ch.restore T s i ⟨true, r.vals⟩
    | none => (s, .refused)

/-- The live record a command would write and where, when the row is as the command needs (no check made): create a
fresh id, update and patch a live one, restore a deleted one. A delete and a restore of a live record write none. -/
def Cmd.target (s : St) : Cmd → Option (Id × Rec)
  | .create i vals => match s i with | none => some (i, ⟨true, vals⟩) | some _ => none
  | .update i vals => match s i with | some r => if r.live then some (i, ⟨true, vals⟩) else none | none => none
  | .patch i p => match s i with | some r => if r.live then some (i, ⟨true, merge r.vals p⟩) else none | none => none
  | .delete _ => none
  | .restore i => match s i with | some r => if r.live then none else some (i, ⟨true, r.vals⟩) | none => none

/-- Commands run one after another from `s`. -/
noncomputable def run (ch : Checks) (T : List Tuple) (s : St) : List Cmd → St
  | [] => s
  | c :: cs => run ch T (step ch T s c).1 cs

/-- States reached from the empty state by commands, one after another. -/
inductive Reach (ch : Checks) (T : List Tuple) : St → Prop
  | empty : Reach ch T empty
  | step {s : St} (c : Cmd) : Reach ch T s → Reach ch T (step ch T s c).1

lemma clash_symm {t : Tuple} {r q : Rec} (h : Clash t r q) : Clash t q r :=
  ⟨fun f hf => (h.2 f hf) ▸ h.1 f hf, fun f hf => (h.2 f hf).symm⟩

/-- Given the law, the check of a live write is exactly "the law holds after it". -/
lemma free_iff {T : List Tuple} {s : St} {i : Id} {r : Rec} (hs : Inv T s) (hr : r.live = true) :
    Free T s i r ↔ Inv T (write s i r) := by
  constructor
  · intro hf t ht a b ra rb hab ha hb hla hlb hc
    by_cases hai : a = i
    · subst hai
      have hbi : b ≠ a := Ne.symm hab
      simp only [write, Function.update_self, Option.some.injEq] at ha; subst ha
      rw [write, Function.update_of_ne hbi] at hb
      exact hf t ht b rb hbi hb hlb hc
    · rw [write, Function.update_of_ne hai] at ha
      by_cases hbi : b = i
      · subst hbi
        simp only [write, Function.update_self, Option.some.injEq] at hb; subst hb
        exact hf t ht a ra hai ha hla (clash_symm hc)
      · rw [write, Function.update_of_ne hbi] at hb
        exact hs t ht a b ra rb hab ha hb hla hlb hc
  · intro h t ht j q hj hq hl hc
    exact h t ht i j r q (Ne.symm hj) (by simp [write]) (by simp [write, hj, hq]) hr hl hc

lemma commit_ok {T : List Tuple} {s : St} {i : Id} {r : Rec} (h : Free T s i r) :
    commit true T s i r = (write s i r, .ok) := by simp [commit, h]

lemma commit_unchecked {T : List Tuple} {s : St} {i : Id} {r : Rec} :
    commit false T s i r = (write s i r, .ok) := by simp [commit]

lemma step_create {ch : Checks} {T : List Tuple} {s : St} {i : Id} {v : Field → Option Val} (hi : s i = none) :
    step ch T s (.create i v) = commit true T s i ⟨true, v⟩ := by simp [step, hi]

lemma step_delete {ch : Checks} {T : List Tuple} {s : St} {i : Id} {r : Rec} (hi : s i = some r) (hl : r.live = true) :
    step ch T s (.delete i) = (write s i ⟨false, r.vals⟩, .ok) := by simp [step, hi, hl]

lemma step_restore {ch : Checks} {T : List Tuple} {s : St} {i : Id} {r : Rec} (hi : s i = some r)
    (hl : r.live = false) : step ch T s (.restore i) = commit ch.restore T s i ⟨true, r.vals⟩ := by
  simp [step, hi, hl]

lemma commit_preserves {T : List Tuple} {s : St} {i : Id} {r : Rec} (hs : Inv T s) (hr : r.live = true) :
    Inv T (commit true T s i r).1 := by
  unfold commit; split_ifs with h
  · exact (free_iff hs hr).mp (h rfl)
  · exact hs

lemma commit_conflict {T : List Tuple} {s : St} {i : Id} {r : Rec} :
    (commit true T s i r).2 = .conflict ↔ ¬ Free T s i r := by
  unfold commit; split_ifs with h <;> simp_all

lemma delete_preserves {T : List Tuple} {s : St} {i : Id} {v : Field → Option Val} (hs : Inv T s) :
    Inv T (write s i ⟨false, v⟩) := by
  intro t ht a b ra rb hab ha hb hla hlb
  by_cases hai : a = i
  · subst hai; simp only [write, Function.update_self, Option.some.injEq] at ha; subst ha; simp at hla
  by_cases hbi : b = i
  · subst hbi; simp only [write, Function.update_self, Option.some.injEq] at hb; subst hb; simp at hlb
  rw [write, Function.update_of_ne hai] at ha; rw [write, Function.update_of_ne hbi] at hb
  exact hs t ht a b ra rb hab ha hb hla hlb

/-- Every command of z0's engine (create, update, patch, delete, restore) keeps the law: from a state where no two
live records hold an equal tuple, none does after it. -/
lemma step_preserves {T : List Tuple} {s : St} (c : Cmd) (hs : Inv T s) : Inv T (step Checks.all T s c).1 := by
  cases c with
  | create i v =>
    dsimp only [step]; split
    · exact commit_preserves hs rfl
    · exact hs
  | update i v =>
    dsimp only [step]; split
    · split_ifs; exacts [commit_preserves hs rfl, hs]
    · exact hs
  | patch i p =>
    dsimp only [step]; split
    · split_ifs; exacts [commit_preserves hs rfl, hs]
    · exact hs
  | delete i =>
    dsimp only [step]; split
    · split_ifs; exacts [delete_preserves hs, hs]
    · exact hs
  | restore i =>
    dsimp only [step]; split
    · split_ifs; exacts [hs, commit_preserves hs rfl]
    · exact hs

/-- (a) The set of live records never holds two with an equal full tuple: any sequence of commands, from a state where
no two do, leaves none that do. -/
theorem unique_tuple_invariant {T : List Tuple} {s : St} (cs : List Cmd) (hs : Inv T s) :
    Inv T (run Checks.all T s cs) := by
  induction cs generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih (step_preserves c hs)

/-- From the empty state, every reached state satisfies the law. -/
theorem reachable_inv {T : List Tuple} {s : St} (h : Reach Checks.all T s) : Inv T s := by
  induction h with
  | empty => intro _ _ _ _ _ _ _ ha; simp [empty] at ha
  | step c _ ih => exact step_preserves c ih

/-- The check refuses only duplicates: from a state satisfying the law, a command answers conflict exactly when it is
a write (create, update, patch, restore of a deleted record) whose record, written, would break the law. -/
theorem unique_conflict_iff_dup {T : List Tuple} {s : St} (c : Cmd) (hs : Inv T s) :
    (step Checks.all T s c).2 = .conflict ↔ ∃ i r, c.target s = some (i, r) ∧ ¬ Inv T (write s i r) := by
  cases c with
  | create i v =>
    dsimp only [step, Cmd.target]; split
    · simp [commit_conflict, free_iff hs]
    · simp
  | update i v =>
    dsimp only [step, Cmd.target]; split
    · split_ifs <;> simp [commit_conflict, free_iff hs]
    · simp
  | patch i p =>
    dsimp only [step, Cmd.target]; split
    · split_ifs <;> simp [commit_conflict, free_iff hs]
    · simp
  | delete i =>
    dsimp only [step, Cmd.target]; split
    · split_ifs <;> simp
    · simp
  | restore i =>
    dsimp only [step, Cmd.target]; split
    · split_ifs <;> simp [Checks.all, commit_conflict, free_iff hs]
    · simp

/-- (b) A refused write, a conflict or any other refusal, leaves the state as it was, with or without the restore
check. -/
theorem unique_conflict_changes_nothing {ch : Checks} {T : List Tuple} {s : St} (c : Cmd)
    (h : (step ch T s c).2 ≠ .ok) : (step ch T s c).1 = s := by
  have hc : ∀ {b i r}, (commit b T s i r).2 ≠ .ok → (commit b T s i r).1 = s := by
    intro b i r; unfold commit; split_ifs <;> simp
  revert h
  cases c <;> (dsimp only [step]; split <;> (try split_ifs) <;> first | exact hc | simp)

/-- Today's one-field `Unique()`, as the memory store's `clash` reads it: a write of `r` at `i` is free when, for each
unique field `f` and each other live record `q`, it is not the case that `r`'s value is non-NULL, `q`'s is non-NULL
and they are equal. -/
def FreeSingle (F : List Field) (s : St) (i : Id) (r : Rec) : Prop :=
  ∀ f ∈ F, ∀ j q, j ≠ i → s j = some q → q.live = true → ¬ (r.vals f ≠ none ∧ q.vals f ≠ none ∧ r.vals f = q.vals f)

/-- (c) The one-field `Unique()` is the one-element tuple: declaring the fields `F` unique one by one is the tuple
check over `[f]` for each `f ∈ F`, write by write. -/
theorem unique_single_is_tuple_one (F : List Field) (s : St) (i : Id) (r : Rec) :
    Free (F.map fun f => [f]) s i r ↔ FreeSingle F s i r := by
  simp only [Free, FreeSingle, List.mem_map, Clash]
  constructor
  · rintro h f hf j q hj hq hl ⟨h1, h2, h3⟩
    exact h [f] ⟨f, hf, rfl⟩ j q hj hq hl ⟨fun g hg => by rw [List.mem_singleton] at hg; exact hg ▸ h1,
      fun g hg => by rw [List.mem_singleton] at hg; exact hg ▸ h3⟩
  · rintro h t ⟨f, hf, rfl⟩ j q hj hq hl ⟨h1, h3⟩
    have m := List.mem_singleton_self f
    have e := h3 f m
    exact h f hf j q hj hq hl ⟨h1 f m, e ▸ h1 f m, e⟩

/-! ## Witnesses and the control, on one unique field `0` (`T1 = [[0]]`) -/

def T1 : List Tuple := [[0]]
def vA : Field → Option Val := fun f => if f = 0 then some 7 else none

/-- A two-field tuple `(0, 1)` with field `1` NULL in both. -/
def T2 : List Tuple := [[0, 1]]

lemma free_empty {T : List Tuple} {i : Id} {r : Rec} : Free T empty i r := by
  intro _ _ _ _ _ hq; simp [empty] at hq

lemma write_self {s : St} {i : Id} {r : Rec} : write s i r i = some r := by simp [write]

lemma write_ne {s : St} {i j : Id} {r : Rec} (h : j ≠ i) : write s i r j = s j := by
  simp [write, Function.update_of_ne h]

/-- In a state holding only `q` at `h`, a write of `r` at `i ≠ h` is free when `q` is deleted or does not clash. -/
lemma free_one {T : List Tuple} {h i : Id} {q r : Rec} (hn : q.live = true → ∀ t ∈ T, ¬ Clash t r q) :
    Free T (write empty h q) i r := by
  intro t ht j q' _ hq hl
  by_cases hj : j = h
  · subst hj; rw [write_self] at hq; cases hq; exact hn hl t ht
  · rw [write_ne hj] at hq; simp [empty] at hq

lemma clashA : Clash [0] ⟨true, vA⟩ ⟨true, vA⟩ := ⟨by simp [vA], by simp⟩

/-- The state after `create 1` with value 7. -/
def s1 : St := write empty 1 ⟨true, vA⟩

lemma create1 (T : List Tuple) : step Checks.all T empty (.create 1 vA) = (s1, .ok) := by
  rw [step_create rfl, commit_ok free_empty]; rfl

/-- Witness: after `create 1` with 7, a create of `2` with 7 conflicts; after a delete of `1`, the same create is
accepted (a delete frees the tuple). -/
theorem delete_frees_tuple :
    step Checks.all T1 empty (.create 1 vA) = (s1, .ok) ∧
    (step Checks.all T1 s1 (.create 2 vA)).2 = .conflict ∧
    step Checks.all T1 s1 (.delete 1) = (write s1 1 ⟨false, vA⟩, .ok) ∧
    (step Checks.all T1 (write s1 1 ⟨false, vA⟩) (.create 2 vA)).2 = .ok := by
  have h12 : s1 2 = none := by rw [s1, write_ne (by decide)]; rfl
  refine ⟨create1 T1, ?_, step_delete write_self rfl, ?_⟩
  · rw [step_create h12, commit_conflict]
    intro hf; exact hf [0] (by simp [T1]) 1 ⟨true, vA⟩ (by decide) write_self rfl clashA
  · have hd : write s1 1 ⟨false, vA⟩ = write empty 1 ⟨false, vA⟩ := by simp [s1, write]
    rw [hd, step_create (by rw [write_ne (by decide)]; rfl), commit_ok (free_one (by simp))]

/-- Witness for NULL: under the tuple `(0, 1)`, two live records equal on field `0` and NULL on field `1` both get in,
so the state holds two live records equal on field `0`. -/
theorem null_member_never_conflicts :
    step Checks.all T2 empty (.create 1 vA) = (s1, .ok) ∧
    step Checks.all T2 s1 (.create 2 vA) = (write s1 2 ⟨true, vA⟩, .ok) ∧
    ¬ Inv [[0]] (write s1 2 ⟨true, vA⟩) := by
  have h12 : s1 2 = none := by rw [s1, write_ne (by decide)]; rfl
  refine ⟨create1 T2, ?_, ?_⟩
  · rw [step_create h12, s1, commit_ok (free_one ?_)]
    intro _ t ht hc; simp [T2] at ht; subst ht; exact hc.1 1 (by simp) (by simp [vA])
  · intro hi
    exact hi [0] (by simp) 2 1 ⟨true, vA⟩ ⟨true, vA⟩ (by decide) write_self
      (by rw [write_ne (by decide)]; exact write_self) rfl rfl clashA

/-- The state of the control: `1` deleted with 7, `2` live with 7. -/
def sR : St := write (write empty 1 ⟨false, vA⟩) 2 ⟨true, vA⟩

/-- The trace create `1` with 7, delete `1`, create `2` with 7 reaches `sR`, with or without the restore check. -/
lemma reach_sR (ch : Checks) : run ch T1 empty [.create 1 vA, .delete 1, .create 2 vA] = sR := by
  have e1 : step ch T1 empty (.create 1 vA) = (write empty 1 ⟨true, vA⟩, .ok) := by
    rw [step_create rfl, commit_ok free_empty]
  simp only [run, e1]
  rw [step_delete write_self rfl]
  dsimp only
  have hd : write (write empty 1 ⟨true, vA⟩) 1 ⟨false, vA⟩ = write empty 1 ⟨false, vA⟩ := by simp [write]
  rw [hd, step_create (by rw [write_ne (by decide)]; rfl), commit_ok (free_one (by simp))]
  rfl

/-- (d) Control: if a restore does not check the tuples, a restore makes a duplicate. After create `1` with 7, delete
`1`, create `2` with 7 (`reach_sR`), the unchecked restore of `1` is accepted and leaves two live records holding 7;
z0's engine answers the same restore conflict. -/
theorem unique_without_restore_check :
    run { restore := false } T1 empty [.create 1 vA, .delete 1, .create 2 vA] = sR ∧
    step { restore := false } T1 sR (.restore 1) = (write sR 1 ⟨true, vA⟩, .ok) ∧
    ¬ Inv T1 (write sR 1 ⟨true, vA⟩) ∧
    (step Checks.all T1 sR (.restore 1)).2 = .conflict := by
  have h1 : sR 1 = some ⟨false, vA⟩ := by rw [sR, write_ne (by decide)]; exact write_self
  have h2 : sR 2 = some ⟨true, vA⟩ := write_self
  refine ⟨reach_sR _, by rw [step_restore h1 rfl]; exact commit_unchecked, ?_, ?_⟩
  · intro hi
    exact hi [0] (by simp [T1]) 1 2 ⟨true, vA⟩ ⟨true, vA⟩ (by decide) write_self
      (by rw [write_ne (by decide)]; exact h2) rfl rfl clashA
  · rw [step_restore h1 rfl, Checks.all, commit_conflict]
    intro hf; exact hf [0] (by simp [T1]) 2 ⟨true, vA⟩ (by decide) h2 rfl clashA

/-- (e) The accepted disclosure, the rule: a create of a fresh id answers conflict exactly when some other live record
clashes with it on a declared tuple. The actor is no input of `step`: a holder the actor cannot see counts as a visible
one, and the answer is the same `conflict` for both. -/
theorem unique_conflict_ignores_sight {T : List Tuple} {s : St} {i : Id} {v : Field → Option Val} (hi : s i = none) :
    (step Checks.all T s (.create i v)).2 = .conflict ↔
      ∃ t ∈ T, ∃ j q, j ≠ i ∧ s j = some q ∧ q.live = true ∧ Clash t ⟨true, v⟩ q := by
  rw [step_create hi, commit_conflict, Free]
  push Not; rfl

def vB : Field → Option Val := fun f => if f = 0 then some 8 else none
/-- The state an actor who sees only record `3` sees: `3` live with 8. -/
def sV : St := write empty 3 ⟨true, vB⟩
/-- `sV` and a record `1` with 7 the actor cannot see. -/
def sH : St := write sV 1 ⟨true, vA⟩

/-- (e) The accepted disclosure, a case: an actor who sees only record `3` cannot tell `sH` from `sV` by a get (they
agree on every record it sees), yet the same create of 7 answers conflict in `sH` and ok in `sV`: the conflict tells
that an invisible record holds 7. -/
theorem unique_conflict_discloses :
    Inv T1 sH ∧ (∀ j, j = 3 → sH j = sV j) ∧
    (step Checks.all T1 sH (.create 2 vA)).2 = .conflict ∧ (step Checks.all T1 sV (.create 2 vA)).2 = .ok := by
  have hAB : ¬ Clash [0] ⟨true, vA⟩ ⟨true, vB⟩ := fun h => by have := h.2 0 (by simp); simp [vA, vB] at this
  have nAB : ∀ t ∈ T1, ¬ Clash t ⟨true, vA⟩ ⟨true, vB⟩ := by intro t ht; simp [T1] at ht; subst ht; exact hAB
  have hs2 : Inv T1 sV := (free_iff (s := empty) (fun _ _ _ _ _ _ _ ha => by simp [empty] at ha) rfl).mp free_empty
  have hinv : Inv T1 sH := (free_iff hs2 rfl).mp (free_one fun _ => nAB)
  have h2 : sV 2 = none := by rw [sV, write_ne (by decide)]; rfl
  have h12 : sH 2 = none := by rw [sH, write_ne (by decide)]; exact h2
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rintro j rfl; exact write_ne (by decide)
  · rw [unique_conflict_ignores_sight h12]
    exact ⟨[0], by simp [T1], 1, ⟨true, vA⟩, by decide, write_self, rfl, clashA⟩
  · rw [step_create h2, sV, commit_ok (free_one fun _ => nAB)]

end Z0Laws.Unique

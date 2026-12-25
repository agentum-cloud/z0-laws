import Mathlib.Tactic
import Z0laws.OutboxRows

/-!
# Audit: the history of a record is the audit rows its committed writes leave (round table 98, Calvin's D-Q1 (a))

Source: round table 98 (`docs/round-table-98/synthesis.md`, "History write path", Calvin's answer to D-Q1 on
2026-12-12: the history of a CRUD resource is audit diffs carrying `record_version`; no snapshot tables), math §4 (the
activation history cannot come from the outbox), `docs/deferred.md:370` (Calvin 2026-12-04: change history is audit's).

Model. Records by key (resource, id): a version (0: never written) and a value. A write: its key, its operation or
action (`patch`, `activate`, ...), the new value (none: a delete). `tx` is one write transaction: committed, it writes
the record with version + 1 and, when the record's resource is audited (`aud`: the trigger of `contrib/audit` is on its
table), appends ONE row `(key, record_version = NEW.version, action, old, new)` in the same transaction; aborted (a
refusal, a rolled-back `/batch`, a serialization failure) it changes nothing. Rows are never deleted (no purge in the
model); the one update is the erase's mask (18.29, D-Q2 (a)). A row also carries the field names, who and when; the
store also holds the `input` rows of `approval_requests` and `flow_runs`, each with its own key and the records it
names; an audited approval's rows carry its input.

Laws.
- `audit_row_of_commit` (the shape of `OutboxRows.rows_of_commit`): a committed write of an audited resource appends
  exactly its row, `record_version` the record's new version, old and new values; a committed write of a resource the
  trigger does not cover appends none; an aborted write leaves the store as it was.
- `history_is_versions`: after any trace from the empty store, the rows of an audited record, in order, carry the
  record versions 1, 2, ..., its version: one row per committed write, none for an aborted one, none lost.
- `version_counts`: a record's version is the number of committed writes to it.
- `rows_only_grow`: later writes only append rows.
- `erase_scrubs` (18.29, D-Q2 (a)): the erase of a record, in its transaction, leaves no value of it in its audit rows,
  in an input naming it, or in the audit rows of a record whose input names it (an audited `approval_requests` row);
  its rows keep version, action, field names, who and when, in order, then one erase row with no field and no value;
  every other record keeps the shape of its rows, and is unchanged unless its input names the record; other inputs
  are unchanged. `inv_erase`: `history_is_versions` holds across erases in the model (the erase row carries the next
  version; in Go, per incarnation, World 4). Controls: `delete_keeps_value` (the trigger without the DELETE branch
  keeps the value), `scrub_by_id_masks_other` (a mask by id alone masks another resource's record),
  `erase_masks_approval_trail` (a mask of the record's rows alone leaves its value in an approval's trail);
  non-vacuity `erase_inputs_witness`.
Controls: `outbox_is_no_history` (`OutboxRows.tx` with no handler leaves no row for a committed write: the outbox
cannot be the history), `untriggered_leaves_no_row` (a committed write to a resource without the trigger, such as
core's `decision` before `audit.SQL` iterates every stored resource, leaves no history).

What it does NOT say: the diff's content beyond old and new (which fields, Secret and Digest values masked:
`contrib/audit/sql.go:37`); who reads the rows (closed by default); retention (`keep_for`, a purge from the horizon);
values of the erased record copied into OTHER records' rows or inputs that do not name it; the SQL.

The world the Go must make true (round table 98 PostgreSQL acceptance cases 10 and 11):
1. The audit trigger is installed on every stored resource of `z0.Operations(rs)`, core's `decision` and `flow`
   included; an activate leaves `{active_version_id: [old, new]}` with action `activate`.
2. The row is written by a trigger in the write's own transaction: a refused write or a rolled-back `/batch` leaves none.
3. Each row carries `record_version = NEW.version`; every committed write that bumps the version writes one row (a
   `Part` bump of the parent included, else the law is about the rows written and gaps are allowed: name the exception).
4. Rows are append-only (no UPDATE or DELETE but the erase's mask and the `keep_for` purge); no Secret value is in any
   row. A retention setting below "forever" makes `history_is_versions` false as stated: the law is then restated from
   the purge horizon (the rows of a record carry its versions from the first one kept). An erased id reused by a
   create restarts at version 1 (World 5), so in Go the law holds per incarnation: the rows from the id's last erase
   row on carry the versions 1, 2, ... of its present incarnation (the model's versions go on past the erase).
5. The erase (`AFTER DELETE`), all in the `DELETE`'s transaction and in this order: (a) masks `input` to its names on
   the `approval_requests` and `flow_runs` rows naming the record (this UPDATE is a write: the audit trigger of
   `approval_requests` writes its row, with the old input, before (c)); (b) masks `changes` to names only on the rows
   with the record's `resource` AND `record_id`; (c) masks the `input` key of `changes` to names only on every audit
   row of each `approval_requests` row of (a), that write's own row included (`flow_runs` carries no trigger, World 1);
   (d) inserts one `erase` row with `{}` and `record_version = OLD.version + 1`, who and when of the erase. A set erase
   (Reference World 5) runs this for every member, through each member's `AFTER DELETE` in the one statement. A create
   that reuses an erased id (Reference.erased_id_reusable) restarts at version 1 (World 4).
-/

namespace Z0laws.Audit

/-- A key: (resource, record id). -/
abbrev Key := ℕ × ℕ

/-- A write: its key, action, new value; the field names it changes (the trigger computes them from OLD and NEW), who
writes, and when. -/
structure Wr (V : Type) where
  key : Key
  act : ℕ
  new : Option V
  names : List ℕ
  who : ℕ
  tm : ℕ

/-- An audit row: key, `record_version`, action, the old and new values, the field names, who and when. -/
structure Row (V : Type) where
  key : Key
  rv : ℕ
  act : ℕ
  old : Option V
  new : Option V
  names : List ℕ
  who : ℕ
  tm : ℕ

/-- A row of `approval_requests` or `flow_runs`: its own key (its audit rows, if its resource is audited, carry its
`input`), the records it names (an approval's target, a run's trigger record), the field names of its `input`, and the
input's value. -/
structure Inp (V : Type) where
  key : Key
  refs : List Key
  names : List ℕ
  input : Option V

structure Db (V : Type) where
  recs : Key → ℕ × Option V
  rows : List (Row V)
  inputs : List (Inp V)

variable {V : Type}

/-- The audit row of write `w` on `db`. -/
def row (db : Db V) (w : Wr V) : Row V :=
  ⟨w.key, (db.recs w.key).1 + 1, w.act, (db.recs w.key).2, w.new, w.names, w.who, w.tm⟩

/-- One write transaction: committed, the record and (if audited) its row; aborted, nothing. -/
def tx (aud : ℕ → Bool) (db : Db V) (w : Wr V) (ok : Bool) : Db V :=
  if ok then
    ⟨Function.update db.recs w.key ((db.recs w.key).1 + 1, w.new),
      db.rows ++ (if aud w.key.1 then [row db w] else []), db.inputs⟩
  else db

def runW (aud : ℕ → Bool) (db : Db V) (ws : List (Wr V × Bool)) : Db V := ws.foldl (fun d p => tx aud d p.1 p.2) db

def db0 : Db V := ⟨fun _ => (0, none), [], []⟩

/-- The history of record `k`: its rows, in order. -/
def hist (db : Db V) (k : Key) : List (Row V) := db.rows.filter fun r => r.key == k

/-- Rule (D-Q1 (a)): "a committed write leaves one audit row in its own transaction, carrying `record_version`; an
aborted one leaves none". -/
theorem audit_row_of_commit (aud : ℕ → Bool) (db : Db V) (w : Wr V) :
    (tx aud db w true).rows = db.rows ++ (if aud w.key.1 then [row db w] else []) ∧
    (row db w).rv = ((tx aud db w true).recs w.key).1 ∧ (row db w).new = ((tx aud db w true).recs w.key).2 ∧
    (row db w).old = (db.recs w.key).2 ∧
    tx aud db w false = db := by
  simp [tx, row]

/-- Later writes only append rows. -/
theorem rows_only_grow (aud : ℕ → Bool) : ∀ (ws : List (Wr V × Bool)) (db : Db V),
    ∃ ex, (runW aud db ws).rows = db.rows ++ ex := by
  intro ws; induction ws with
  | nil => intro db; exact ⟨[], by simp [runW]⟩
  | cons p ws ih =>
    intro db
    obtain ⟨ex, hex⟩ := ih (tx aud db p.1 p.2)
    have h1 : ∃ e1, (tx aud db p.1 p.2).rows = db.rows ++ e1 := by
      rcases p with ⟨w, _ | _⟩
      · exact ⟨[], by simp [tx]⟩
      · exact ⟨if aud w.key.1 then [row db w] else [], by simp [tx]⟩
    obtain ⟨e1, he1⟩ := h1
    exact ⟨e1 ++ ex, by simp only [runW, List.foldl_cons] at hex ⊢; rw [hex, he1, List.append_assoc]⟩

/-- What every reachable store keeps: an audited record's rows carry the versions 1 to its version, in order. -/
def Inv (aud : ℕ → Bool) (db : Db V) : Prop :=
  ∀ k, aud k.1 = true → (hist db k).map Row.rv = List.range' 1 (db.recs k).1

theorem inv_tx (aud : ℕ → Bool) {db : Db V} (hi : Inv aud db) (w : Wr V) (ok : Bool) : Inv aud (tx aud db w ok) := by
  cases ok
  · simpa [tx] using hi
  · intro k hk
    have h0 := hi k hk
    by_cases hkw : w.key = k
    · subst hkw
      simp only [Inv, hist, tx, ite_true, hk, List.filter_append, List.map_append, Function.update_self] at h0 ⊢
      rw [h0, List.range'_concat]
      simp [row, Nat.add_comm]
    · have hne : (w.key == k) = false := by simpa using hkw
      simp only [hist, tx, ite_true, List.filter_append, List.map_append,
        Function.update_of_ne (Ne.symm hkw)] at h0 ⊢
      split_ifs <;> simp [row, hne, h0]

theorem inv_run (aud : ℕ → Bool) : ∀ (ws : List (Wr V × Bool)) (db : Db V), Inv aud db → Inv aud (runW aud db ws) := by
  intro ws; induction ws with
  | nil => intro db h; exact h
  | cons p ws ih => intro db h; exact ih _ (inv_tx aud h p.1 p.2)

theorem inv_db0 (aud : ℕ → Bool) : Inv aud (db0 : Db V) := fun k _ => by simp [hist, db0]

/-- Rule (I3 with audit, D-Q1 (a)): "the history of a record is one audit row per committed write, none lost": after
any trace of writes (committed or aborted, to any records) from the empty store, the rows of an audited record carry,
in order, the record versions 1, 2, ..., up to its present version. -/
theorem history_is_versions (aud : ℕ → Bool) (ws : List (Wr V × Bool)) (k : Key) (hk : aud k.1 = true) :
    (hist (runW aud db0 ws) k).map Row.rv = List.range' 1 ((runW aud db0 ws).recs k).1 :=
  inv_run aud ws db0 (inv_db0 aud) k hk

/-- A record's version is its version before plus the number of committed writes to it. -/
theorem version_counts (aud : ℕ → Bool) (k : Key) : ∀ (ws : List (Wr V × Bool)) (db : Db V),
    ((runW aud db ws).recs k).1 = (db.recs k).1 + (ws.filter fun p => p.2 && p.1.key == k).length := by
  intro ws; induction ws with
  | nil => intro db; simp [runW]
  | cons p ws ih =>
    intro db
    simp only [runW, List.foldl_cons] at ih ⊢
    rw [ih]
    rcases p with ⟨w, _ | _⟩
    · simp [tx]
    · by_cases hkw : w.key = k
      · subst hkw; simp [tx]; omega
      · have hne : (w.key == k) = false := by simpa using hkw
        simp [tx, hne, Function.update_of_ne (Ne.symm hkw)]

/-- **outbox_is_no_history** (control, math §4). The outbox is no history: a committed write whose resource no handler
listens to leaves no outbox row at all (and delivered rows are purged after 7 days, `docs/outbox.md:66`). -/
theorem outbox_is_no_history {C R T : Type} (db : OutboxRows.Db R T) (w : OutboxRows.Wr C R) :
    (OutboxRows.tx ([] : List (OutboxRows.Hd C R T)) db w true).rows = db.rows := by
  simp [OutboxRows.tx, OutboxRows.enq]

/-- **untriggered_leaves_no_row** (control, F of the audit fix). A resource the trigger does not cover (core's
`decision` and `flow` before `audit.SQL` iterates every stored resource) has no history: a committed write, an
activation included, appends no row. -/
theorem untriggered_leaves_no_row (aud : ℕ → Bool) (db : Db V) (w : Wr V) (h : aud w.key.1 = false) :
    (tx aud db w true).rows = db.rows := by
  simp [tx, h]

/-- Non-vacuity: decision 7 of resource 1 is activated twice (versions 1 and 2), a third activation aborts; its
history holds two rows, versions 1 and 2, the second with old 5 and new 6. -/
theorem history_example :
    let ws : List (Wr ℕ × Bool) :=
      [(⟨(1, 7), 0, some 5, [0], 3, 10⟩, true), (⟨(1, 7), 0, some 6, [0], 3, 11⟩, true),
       (⟨(1, 7), 0, some 9, [0], 3, 12⟩, false)]
    (hist (runW (fun _ => true) db0 ws) (1, 7)).map (fun r => (r.rv, r.old, r.new)) =
      [(1, none, some 5), (2, some 5, some 6)] := by
  decide +kernel

/-! ## Erase (story 18.29, Calvin's D-Q2 (a), 2026-12-12)

An erase masks the history in its own transaction: the audit rows of the record keep the field names, who and when,
and lose their values; `approval_requests.input` and `flow_runs.input` of the rows naming the record lose theirs. -/

/-- A row of the erased record, masked: the values go, the rest stays. -/
def Row.scrub (r : Row V) : Row V := { r with old := none, new := none }

/-- An input naming the erased record, masked: the value goes, the names stay. -/
def Inp.scrub (i : Inp V) : Inp V := { i with input := none }

/-- The row the erase appends: no field, no value, the next `record_version`, who and when. -/
def eraseRow (db : Db V) (k : Key) (ae who tm : ℕ) : Row V := ⟨k, (db.recs k).1 + 1, ae, none, none, [], who, tm⟩

/-- The keys whose audit rows the erase of `k` masks: `k`, and every record of an input naming `k` (an
`approval_requests` row: its audit rows carry that input, a value of `k`; in the model a row's value of such a record
is its input, and its other fields, which hold no value of `k`, are not modelled). -/
def masks (db : Db V) (k k' : Key) : Bool := k' == k || db.inputs.any fun i => decide (k ∈ i.refs) && i.key == k'

/-- The erase of record `k` by `who` at `tm`, action `ae`: ONE transaction (the trigger's DELETE branch and the masks of
`approval_requests` and `flow_runs`, in the erase's transaction). Every audit row of `k` (by resource AND id) and of a
record whose input names `k` is masked, the erase row is appended (audited resources only), every input naming `k` is
masked, the record is gone. -/
def erase (aud : ℕ → Bool) (db : Db V) (k : Key) (ae who tm : ℕ) : Db V :=
  ⟨Function.update db.recs k ((db.recs k).1 + 1, none),
   (db.rows.map fun r => if masks db k r.key then r.scrub else r) ++
     (if aud k.1 then [eraseRow db k ae who tm] else []),
   db.inputs.map fun i => if k ∈ i.refs then i.scrub else i⟩

lemma filter_scrub (p : Key → Bool) (k' : Key) : ∀ rows : List (Row V),
    (rows.map fun r => if p r.key then r.scrub else r).filter (fun r => r.key == k') =
      (rows.filter fun r => r.key == k').map fun r => if p r.key then r.scrub else r
  | [] => rfl
  | r :: rs => by
    have ih := filter_scrub p k' rs
    by_cases h : p r.key <;> by_cases h' : r.key = k' <;> simp_all [Row.scrub, List.filter_cons]

lemma masks_self (db : Db V) (k : Key) : masks db k k = true := by simp [masks]

lemma hist_erase_self (aud : ℕ → Bool) (db : Db V) (k : Key) (ae who tm : ℕ) :
    hist (erase aud db k ae who tm) k =
      (hist db k).map Row.scrub ++ (if aud k.1 then [eraseRow db k ae who tm] else []) := by
  simp only [hist, erase, List.filter_append, filter_scrub]
  congr 1
  · apply List.map_congr_left; intro r hr
    simp only [List.mem_filter, beq_iff_eq] at hr; simp [hr.2, masks_self]
  · split_ifs <;> simp [eraseRow]

/-- The history of another record: its rows, in order, masked if its input names `k`. -/
lemma hist_erase_ne (aud : ℕ → Bool) (db : Db V) {k k' : Key} (h : k' ≠ k) (ae who tm : ℕ) :
    hist (erase aud db k ae who tm) k' = (hist db k').map fun r => if masks db k k' then r.scrub else r := by
  simp only [hist, erase, List.filter_append, filter_scrub]
  have h2 : (if aud k.1 then [eraseRow db k ae who tm] else []).filter (fun r => r.key == k') = [] := by
    split_ifs <;> simp [eraseRow, Ne.symm h]
  rw [h2, List.append_nil]
  apply List.map_congr_left; intro r hr
  simp only [List.mem_filter, beq_iff_eq] at hr; simp [hr.2]

lemma hist_erase_other (aud : ℕ → Bool) (db : Db V) {k k' : Key} (h : masks db k k' = false) (ae who tm : ℕ) :
    hist (erase aud db k ae who tm) k' = hist db k' := by
  have hne : k' ≠ k := by rintro rfl; simp [masks_self] at h
  rw [hist_erase_ne aud db hne]; simp [h]

/-- Rule (18.29, D-Q2 (a)): "an erase masks the history in its own transaction; no value of the record survives". After
the erase of record `k`: no value of `k` is left in its audit rows, nor in an input that names it, nor in the audit
rows of a record whose input names it (an audited `approval_requests` row); its history is the same rows, in order,
each keeping its version, action, field names, who and when, then one erase row with no field and no value; every
other record's rows keep their versions, actions, names, who and when, and are unchanged unless its input names `k`;
every input keeps its key, references and names, and one that does not name `k` is unchanged; the record is gone. -/
theorem erase_scrubs (aud : ℕ → Bool) (db : Db V) (k : Key) (ae who tm : ℕ) :
    (∀ r ∈ hist (erase aud db k ae who tm) k, r.old = none ∧ r.new = none) ∧
    (∀ i ∈ db.inputs, k ∈ i.refs → ∀ r ∈ hist (erase aud db k ae who tm) i.key, r.old = none ∧ r.new = none) ∧
    (∀ i ∈ (erase aud db k ae who tm).inputs, k ∈ i.refs → i.input = none) ∧
    (hist (erase aud db k ae who tm) k).map (fun r => (r.key, r.rv, r.act, r.names, r.who, r.tm)) =
      (hist db k).map (fun r => (r.key, r.rv, r.act, r.names, r.who, r.tm)) ++
        (if aud k.1 then [(k, (db.recs k).1 + 1, ae, [], who, tm)] else []) ∧
    (∀ k', k' ≠ k → (hist (erase aud db k ae who tm) k').map (fun r => (r.key, r.rv, r.act, r.names, r.who, r.tm)) =
      (hist db k').map (fun r => (r.key, r.rv, r.act, r.names, r.who, r.tm))) ∧
    (∀ k', masks db k k' = false → hist (erase aud db k ae who tm) k' = hist db k') ∧
    (erase aud db k ae who tm).inputs.map (fun i => (i.key, i.refs, i.names)) =
      db.inputs.map (fun i => (i.key, i.refs, i.names)) ∧
    (∀ i ∈ db.inputs, k ∉ i.refs → i ∈ (erase aud db k ae who tm).inputs) ∧
    ((erase aud db k ae who tm).recs k).2 = none := by
  have h1 : ∀ r ∈ hist (erase aud db k ae who tm) k, r.old = none ∧ r.new = none := by
    intro r hr
    rw [hist_erase_self] at hr
    simp only [List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r0, _, rfl⟩ | hr
    · exact ⟨rfl, rfl⟩
    · split_ifs at hr <;> simp_all [eraseRow]
  refine ⟨h1, fun i hi hk r hr => ?_, fun i hi hk => ?_, ?_, fun k' h => ?_,
    fun k' h => hist_erase_other aud db h ae who tm, ?_, fun i hi hk => ?_, by simp [erase]⟩
  · by_cases hik : i.key = k
    · rw [hik] at hr; exact h1 r hr
    · rw [hist_erase_ne aud db hik] at hr
      have hm : masks db k i.key = true := by
        simp only [masks, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact Or.inr ⟨i, hi, hk, rfl⟩
      simp only [hm, ite_true, List.mem_map] at hr
      obtain ⟨r0, _, rfl⟩ := hr; exact ⟨rfl, rfl⟩
  · simp only [erase, List.mem_map] at hi
    obtain ⟨i0, _, rfl⟩ := hi
    split_ifs at hk ⊢ with h0
    · rfl
    · simp_all
  · rw [hist_erase_self]; split_ifs <;> simp [Row.scrub, eraseRow, Function.comp_def]
  · rw [hist_erase_ne aud db h, List.map_map]
    by_cases hm : masks db k k' = true <;> simp [hm, Row.scrub, Function.comp_def]
  · simp only [erase, List.map_map]
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]; split_ifs <;> simp [Inp.scrub]
  · simp only [erase, List.mem_map]
    exact ⟨i, hi, by simp [hk]⟩

/-- `history_is_versions` holds across erases in the model, where the erase row carries the next version and the
versions go on. Go restarts a reused id at version 1 (World 5), so there the law holds per incarnation: the rows of a
record from its last erase row on carry the versions of its present incarnation. -/
theorem inv_erase (aud : ℕ → Bool) {db : Db V} (hi : Inv aud db) (k : Key) (ae who tm : ℕ) :
    Inv aud (erase aud db k ae who tm) := by
  intro k' hk
  by_cases h : k' = k
  · subst h
    rw [hist_erase_self, List.map_append, List.map_map]
    have h0 := hi k' hk
    simp only [Function.comp_def, Row.scrub] at h0 ⊢
    rw [h0]; simp only [hk, eraseRow, erase, Function.update_self, ite_true, List.map_cons, List.map_nil]
    rw [List.range'_concat]; congr 2; omega
  · rw [hist_erase_ne aud db h, List.map_map]
    have e : (Row.rv ∘ fun r : Row V => if masks db k k' then r.scrub else r) = Row.rv := by
      funext r; by_cases hm : masks db k k' = true <;> simp [hm, Row.scrub]
    rw [e]; simpa [erase, Function.update_of_ne h] using hi k' hk

/-- Control (no mask): a delete without the DELETE branch, the trigger as it was (a row with `new` none), leaves the
erased record's value 5 in its history; z0's erase leaves none. -/
theorem delete_keeps_value :
    let db := runW (fun _ => true) (db0 : Db ℕ) [(⟨(1, 7), 0, some 5, [0], 3, 10⟩, true), (⟨(1, 7), 2, none, [0], 3, 11⟩, true)]
    (hist db (1, 7)).map (fun r => (r.old, r.new)) = [(none, some 5), (some 5, none)] ∧
    (hist (erase (fun _ => true) db (1, 7) 4 3 12) (1, 7)).map (fun r => (r.old, r.new)) =
      [(none, none), (none, none), (none, none)] := by
  decide +kernel

/-- Control (a mask by record id alone): record 7 of resource 1 is erased; resource 2 also has a record 7. Masking the
rows whose id is 7, whatever the resource, masks the other record's value 9; z0's erase (by resource and id) keeps it. -/
theorem scrub_by_id_masks_other :
    let db := runW (fun _ => true) (db0 : Db ℕ) [(⟨(1, 7), 0, some 5, [0], 3, 10⟩, true), (⟨(2, 7), 0, some 9, [0], 3, 11⟩, true)]
    (db.rows.map fun r => if r.key.2 = 7 then r.scrub else r).map (fun r => r.new) = [none, none] ∧
    (hist (erase (fun _ => true) db (1, 7) 4 3 12) (2, 7)).map (fun r => r.new) = [some 9] := by
  decide +kernel

/-- Non-vacuity of the inputs: an approval request naming record (1, 7), with input 5, and one naming (1, 8), with
input 6; the erase of (1, 7) masks the first and keeps the second. -/
theorem erase_inputs_witness :
    let db : Db ℕ := ⟨fun _ => (1, some 5), [], [⟨(2, 3), [(1, 7)], [0], some 5⟩, ⟨(2, 4), [(1, 8)], [0], some 6⟩]⟩
    (erase (fun _ => true) db (1, 7) 4 3 12).inputs.map (fun i => (i.names, i.input)) = [([0], none), ([0], some 6)] := by
  decide +kernel

/-- Control and witness (review M3, an audited `approval_requests`): record (1, 7) holds 5; approval (2, 3) names it
and its audit row carries its input 5; approval (2, 4) names (1, 8) with input 6. A mask of the rows of (1, 7) alone
leaves 5 in the approval's trail; z0's erase masks it, keeps its version, and keeps the other approval's 6. -/
theorem erase_masks_approval_trail :
    let d := runW (fun _ => true) (db0 : Db ℕ) [(⟨(1, 7), 0, some 5, [0], 3, 10⟩, true),
      (⟨(2, 3), 0, some 5, [0], 3, 11⟩, true), (⟨(2, 4), 0, some 6, [0], 3, 12⟩, true)]
    let db : Db ℕ := ⟨d.recs, d.rows, [⟨(2, 3), [(1, 7)], [0], some 5⟩, ⟨(2, 4), [(1, 8)], [0], some 6⟩]⟩
    (db.rows.map fun r => if r.key = (1, 7) then r.scrub else r).map (fun r => r.new) = [none, some 5, some 6] ∧
    (hist (erase (fun _ => true) db (1, 7) 4 3 13) (2, 3)).map (fun r => (r.rv, r.new)) = [(1, none)] ∧
    (hist (erase (fun _ => true) db (1, 7) 4 3 13) (2, 4)).map (fun r => (r.rv, r.new)) = [(1, some 6)] := by
  decide +kernel

end Z0laws.Audit

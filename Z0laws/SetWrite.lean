import Mathlib.Tactic

/-!
# SetWrite: a delete or a patch over a filter, judged as one statement

The design: an engine delete or patch over a filter, judged as one statement, which ends the refusal at 1000 grants.
The credential cut deletes a user's grants, keys and links in its own transaction with this set delete; the cut fails
closed, the filter reads the masked columns, and each record has one event. The Go it replaces:
identity's paging loops (`endLiveRows`, `writesPerDo`, `pruneBatch`), each a `tx.Delete` per id with its own judgement.

> an engine delete or patch over a filter, judged as one statement, equals the judging of each member: a set write
> commits exactly when the per-record writes would each be allowed (rule, mask, Hook refusal, check B, the cascade
> bound), with the same outbox rows.

Model. A store is a list of records (a record's id is its position), each live or deleted (a delete is soft: `dead`),
naming other records (`refs`, its edges) and holding its user fields (`val`). The engine of one deploy (`Eng`), for the
request's principal: `see` (the get rule's row decision: what a GET of the record answers), `view` (the caller's masked
view of the record, `Mask.mv`: the fields its mask hides are emptied), `may` (the write rule, with the field mask of a
patch, on the stored record and the record written), `hook` (the resource's Hook: a refusal, or the record it leaves),
`casc` (a delete's cascade, the `Cascade()` edges and the Hook's queue, each inner write judged through the engine as
`Seams.writer_within_scope` says: the ids it deletes, or a refusal, a refused inner write or the depth bound passed),
and `rows` (the outbox rows of one write, `OutboxRows.rows_of_commit`: any function of the write and of the snapshot,
so a handler's `Match` is any function too). Each is ANY function: the laws hold for every rule, mask, Hook, cascade
and handler set.

`plan` is the per-record engine on a snapshot `s` (Go `finish` with `target` and `commit`): the record is live and the
caller can get it, the Hook does not refuse, the rule allows the record written, and for a delete the cascade passes;
it gives the writes (the member, and for a delete its cascade). A write list is applied ONCE per record (`uniq`: the
first write of each id; a record reached twice, a member and another member's cascade child or a child of two, is one
write with one event). `one` is the per-record write `tx.Delete` or `tx.Patch` of one id: `plan`, its writes once
each, check B (Go `checkNotNamed`: no live record other than a deleted one names it, read after the cascade), the
outbox rows of each write.

The set write (`setW`, z0's design): its members are exactly what the caller's LIST with that filter returns
(`members`: the live records the get rule shows whose MASKED view matches `F`, as `Mask`'s list filters the masked
record); every member is planned on the statement's ONE snapshot; any refusal refuses the whole and writes nothing;
the writes of all members once each; check B is judged once for the set, after every write (a member named only by
records the set deletes passes, as `Reference.CheckCS` for the erase of a set); the rows are each write's rows.

The design's choice, and why.
* A record the caller may not SEE is not a member, as a list leaves it out, and the filter reads only what the
  caller's mask shows (`members_noninterference`): which records are members depends on nothing the caller cannot
  read. The other choices leak: a hidden match that refuses the whole (`hidden_refuses_leaks`) and a filter over the
  raw record (`set_filter_raw_breaks`: `PATCH where salary > 150` tells a caller who cannot read salaries which records
  have one, `MaskWrite`'s rule for a write's answer). A by-id write of a hidden record is a 404, the answer of an absent
  id; exclusion is its set form.
* A member the caller sees and may not WRITE (the rule, the mask, the Hook, the cascade bound, check B) refuses the
  whole statement: the per-record writes in one `Do` refuse the whole the same way, and a partial write would leave a
  caller that asked "end all of these" with some live and no way to know which.
* A handler's set (`byList := false`: nothing leaks to a handler's code) refuses the whole on a member it cannot see:
  `handler_set_exact` is the set delete `Offboard`'s cut runs, every matching row deleted or nothing.

Laws.
* `set_is_each`: when no record a member's writes touch names a record ANOTHER member's writes delete (`NoInner`),
  the set write commits exactly when each member's own write (`one`, judged on the same snapshot: rule, mask, Hook,
  cascade bound, check B) would commit; its writes are the members' writes, each record once (one event); the store
  after it is each member's write in place, and nothing else changes.
* `each_then_set` (no hypothesis): if every member's own write would commit, the set commits. What the set adds is
  only a cycle inside the set (`two_cycle_set_passes`), never a dangling reference.
* `set_rows_each`: when no two members' writes touch one record, the outbox rows are the concatenation of each
  member's rows, in id order.
* `members_are_list`, `members_noninterference`: a member is a live record the get rule shows whose masked view
  matches the filter; two stores that agree on what the caller can read (row decision and masked view) have the same
  members.
* `handler_set_exact`: a handler's set delete over a filter on a list of rows commits exactly when every live matching
  row is one the handler sees and may delete, and leaves exactly those deleted (the bridge to
  `Offboard.cut_is_set_delete`); a matching row it cannot see refuses the whole (control
  `hidden_row_handler_refuses`).
* Atomicity is the world's: the set write answers a state and its rows, or a refusal and nothing (one SERIALIZABLE
  transaction).
Witnesses: `set_witness`, `set_witness_noInner`, `cascade_witness` (a member named by its cascade child passes; named by
a live record outside, refused), `two_cycle_set_passes`, `dup_child_one_event` (a record two
members' cascades reach is written once). Controls: `filter_only_breaks`, `skip_hook_breaks`, `no_rows_breaks`,
`hidden_refuses_leaks`, `set_filter_raw_breaks`, `dup_child_one_event`'s second half (without `uniq` the record has two
events).

What the Go must satisfy (the Go test list; each a hypothesis or a definition here, unless marked):
- [ ] the members come from the list's own query path (the get rule's row SQL and the filter on the MASKED columns,
  `Mask`'s `CASE WHEN`), live records only; the set write never builds a WHERE of its own over raw columns; tests: a
  filter on a field the caller's mask hides matches as an empty value (two stores that differ only in that hidden
  value: the same members, `members_noninterference`; the same answer as well when no rule or Hook reads that field,
  `MaskWrite`'s `hrule`); a record the get rule hides is not written;
- [ ] every member is judged on the statement's snapshot, as `tx.Delete` / `tx.Patch` of its id judges it, BEFORE any
  write of the statement or any write a Hook queues (R-1): the get rule, the Hook (a refusal refuses the whole), the
  write rule with the mask of a patch, any Exists or count of the rule over the same table (403, nothing written), the
  cascade with its depth bound; tests: one member of three refused by a row, by the Hook, by the bound: nothing
  written, no outbox row; a rule "not the user's last grant" over a set of two;
- [ ] check B once, after every member's writes and cascades: a member named only by a record the set deletes passes;
  one named by a live record outside the set is 409 `referenced` for the whole (tests: two members naming each other;
  a member named by an outside record). The 409 is the per-record delete's answer too: a record the caller cannot get
  that names a member refuses the set (a non-claim of `members_noninterference`, as of `MaskWrite`);
- [ ] each written record (a member, a cascade child) is written once with ONE event and the rows its handlers select,
  as the per-record write emits them; a record reached twice is one write (test: a child of two members, one event);
- [ ] (a Go test; the answer body is not modelled) the answer names or counts the members only, never a cascade child
  the caller cannot get (R-5);
- [ ] no write cap: a set of 5,000 members commits in one statement (the refusal at 1000 grants, clients.go:78, goes);
- [ ] the whole statement is ONE SERIALIZABLE transaction (retried on 40001/40P01): a refusal or an abort leaves no
  write and no outbox row.

Not modelled: the creates and patches a Hook queues (`Seams.writer_within_scope`; here a cascade deletes); check A of a
patch's new edges (`Reference`, per member as a single patch); the answer's body; ids beyond the list; the order of a
set's writes. Every member is judged on the snapshot (R-1 above); then the set writes every member first, and only
then each member's event, outbox rows and cascade, so a member's `Match` and a write its Hook queues see every member
written, not the snapshot (here `rows` and `casc` read the snapshot). The rules of a cascade child see every member
written too, and a queued write that names another member is refused 422 `unknown_reference`. So the Go line "the
rows its handlers select, as the per-record write emits them" holds only for a `Match` that reads no other member.
-/

namespace Z0laws.SetWrite

/-- A stored record: deleted or not, the ids it names, its user fields. Its id is its position in the store. -/
structure Rec where
  live : Bool
  refs : List ℕ
  val : ℕ
  deriving DecidableEq, Repr

abbrev St := List Rec

/-- A set write's operation: a delete, or a merge patch (its value: abstract). -/
inductive Op
  | del
  | patch (v : ℕ)
  deriving DecidableEq, Repr

/-- One write: the id, the record as stored in the snapshot, the record written. -/
abbrev Wr := ℕ × Rec × Rec

/-- A soft delete. -/
def dead (r : Rec) : Rec := { r with live := false }

/-- The record the operation makes of the stored one, before the Hook. -/
def made : Op → Rec → Rec
  | .del, r => dead r
  | .patch v, r => { r with val := v }

/-- The engine of one deploy for the request's principal (see the header). -/
structure Eng (M : Type) where
  see : St → ℕ → Rec → Bool
  view : St → ℕ → Rec → Rec
  may : St → ℕ → Rec → Rec → Bool
  hook : St → ℕ → Op → Rec → Rec → Option Rec
  casc : St → ℕ → Option (List ℕ)
  rows : St → Wr → List M

/-- The set write's variants, each dropped by a control; z0: the defaults. `byList` (a record the caller cannot see is
left out), `masked` (the filter reads the masked view), `judge` (each member is asked the get and the write rule),
`hook` (each member's Hook is asked), `emit` (each write leaves its outbox rows), `once` (a record is written once). -/
structure Var where
  byList : Bool := true
  masked : Bool := true
  judge : Bool := true
  hook : Bool := true
  emit : Bool := true
  once : Bool := true

variable {M : Type}

/-- A cascade child's write: its stored record, deleted. -/
def kid (s : St) (k : ℕ) : Option Wr := s[k]?.map fun rk => (k, rk, dead rk)

/-- The record written: a delete writes the stored record deleted; a patch the record the Hook leaves, live. -/
def final (w : Op) (r h : Rec) : Rec :=
  match w with
  | .del => dead r
  | .patch _ => { h with live := true }

/-- The per-record engine on the snapshot `s` (Go `finish`: `target`, then `commit`): the writes of `w` on `i`, or a
refusal (`none`). -/
def planV (v : Var) (e : Eng M) (s : St) (w : Op) (i : ℕ) : Option (List Wr) :=
  match s[i]? with
  | none => none
  | some r =>
    if r.live && (!v.judge || e.see s i r) then
      match (if v.hook then e.hook s i w r (made w r) else some (made w r)) with
      | none => none
      | some h =>
        if !v.judge || e.may s i r (final w r h) then
          match w with
          | .del => (e.casc s i).map fun ks => (i, r, final w r h) :: ks.filterMap (kid s)
          | .patch _ => some [(i, r, final w r h)]
        else none
    else none

/-- z0's per-record engine. -/
def plan (e : Eng M) (s : St) (w : Op) (i : ℕ) : Option (List Wr) := planV {} e s w i

/-- The first write of each record: one write, one event per record. -/
def uniq (l : List Wr) : List Wr := l.foldr (fun x acc => x :: acc.filter (fun y => y.1 != x.1)) []

/-- The writes applied in order. -/
def applyW (s : St) (ws : List Wr) : St := ws.foldl (fun s x => s.set x.1 x.2.2) s

/-- Check B (Go `checkNotNamed`), read on the state after the writes: for each write that deletes a live record, no live
record other than it names it. -/
def checkB (s' : St) (ws : List Wr) : Bool :=
  ws.all fun x => !(x.2.1.live && !x.2.2.live) ||
    (List.range s'.length).all fun j =>
      decide (j = x.1) || match s'[j]? with
        | some r => !(r.live && decide (x.1 ∈ r.refs))
        | none => true

/-- The per-record write of one id (`tx.Delete`, `tx.Patch`): its state and outbox rows, or a refusal. -/
def one (e : Eng M) (s : St) (w : Op) (i : ℕ) : Option (St × List M) :=
  match plan e s w i with
  | none => none
  | some ws =>
    if checkB (applyW s (uniq ws)) (uniq ws) then some (applyW s (uniq ws), (uniq ws).flatMap (e.rows s)) else none

/-- The members of a set write over the filter `F`: the records the caller's list with `F` returns. -/
def membersV (v : Var) (e : Eng M) (s : St) (F : Rec → Bool) : List ℕ :=
  (List.range s.length).filter fun i =>
    match s[i]? with
    | some r => r.live && F (if v.masked then e.view s i r else r) && (!v.byList || !v.judge || e.see s i r)
    | none => false

def members (e : Eng M) (s : St) (F : Rec → Bool) : List ℕ := membersV {} e s F

/-- A set write: every member planned on the one snapshot `s`, one statement, each record once, check B once, the rows
of each write. -/
def setV (v : Var) (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) : Option (St × List M) :=
  match (membersV v e s F).mapM (planV v e s w) with
  | none => none
  | some pss =>
    let ws := if v.once then uniq pss.flatten else pss.flatten
    if checkB (applyW s ws) ws then
      some (applyW s ws, if v.emit then ws.flatMap (e.rows s) else [])
    else none

/-- z0's set write. -/
def setW (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) : Option (St × List M) := setV {} e s F w

/-- The ids member `i`'s own write touches (the member and its cascade). -/
def written (e : Eng M) (s : St) (w : Op) (i : ℕ) : List ℕ := ((plan e s w i).getD []).map (·.1)

/-- No record that one member's writes do not touch, and another member's writes do, names a record the first member's
writes delete: the members do not reach each other by an edge (`two_cycle_set_passes` is the case left out). A record
both members' writes touch is allowed: it is written once (`dup_child_one_event`). -/
def NoInner (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) : Prop :=
  ∀ i ∈ members e s F, ∀ i' ∈ members e s F, ∀ x ∈ written e s w i, ∀ j ∈ written e s w i', j ∉ written e s w i →
    ∀ r, s[j]? = some r → r.live = true → x ∉ r.refs

/-- No record is touched by two members' writes. -/
def DisjW (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) : Prop :=
  ∀ i ∈ members e s F, ∀ i' ∈ members e s F, i ≠ i' → ∀ j ∈ written e s w i, j ∉ written e s w i'

/-! ## The store after writes -/

theorem length_applyW (ws : List Wr) : ∀ s : St, (applyW s ws).length = s.length := by
  induction ws with
  | nil => intro s; rfl
  | cons x ws ih => intro s; change (applyW (s.set x.1 x.2.2) ws).length = _; rw [ih]; simp

theorem get_applyW_not {j : ℕ} (ws : List Wr) : ∀ s : St, (∀ x ∈ ws, x.1 ≠ j) → (applyW s ws)[j]? = s[j]? := by
  induction ws with
  | nil => intro s _; rfl
  | cons x ws ih =>
    intro s h
    change (applyW (s.set x.1 x.2.2) ws)[j]? = _
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.getElem?_set_ne (h x (List.mem_cons_self ..))]

theorem get_applyW_const {j : ℕ} {a : Rec} (ws : List Wr) : ∀ s : St, j < s.length → (∃ x ∈ ws, x.1 = j) →
    (∀ x ∈ ws, x.1 = j → x.2.2 = a) → (applyW s ws)[j]? = some a := by
  induction ws with
  | nil => intro s _ h; simp at h
  | cons x ws ih =>
    intro s hj hex hall
    change (applyW (s.set x.1 x.2.2) ws)[j]? = _
    by_cases hw : ∃ y ∈ ws, y.1 = j
    · exact ih _ (by simpa using hj) hw (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    · push Not at hw
      have hx : x.1 = j := by
        obtain ⟨y, hy, hyj⟩ := hex
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hyj
        · exact absurd hyj (hw y hy)
      rw [get_applyW_not ws _ hw, List.getElem?_set, if_pos hx, if_pos (hx ▸ hj), hall x (List.mem_cons_self ..) hx]

/-! ## The writes of a plan -/

/-- A delete's writes: each is the stored record of its id, deleted. -/
theorem plan_del {e : Eng M} {s : St} {i : ℕ} {ps : List Wr} (h : plan e s .del i = some ps) :
    ∀ x ∈ ps, s[x.1]? = some x.2.1 ∧ x.2.2 = dead x.2.1 := by
  dsimp only [plan, planV] at h
  simp only [Bool.not_true, Bool.false_or, ite_true] at h
  split at h
  · cases h
  · rename_i r hr
    split_ifs at h
    split at h
    · cases h
    · split_ifs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ks, -, rfl⟩ := h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hr, rfl⟩
      · obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hx
        simp only [kid, Option.map_eq_some_iff] at hk
        obtain ⟨rk, hrk, rfl⟩ := hk
        exact ⟨hrk, rfl⟩

/-- A patch writes one record, its own, live. -/
theorem plan_patch {e : Eng M} {s : St} {i v : ℕ} {ps : List Wr} (h : plan e s (.patch v) i = some ps) :
    ∃ r n, ps = [(i, r, n)] ∧ s[i]? = some r ∧ n.live = true := by
  dsimp only [plan, planV] at h
  simp only [Bool.not_true, Bool.false_or, ite_true] at h
  split at h
  · cases h
  · rename_i r hr
    split_ifs at h
    split at h
    · cases h
    · split_ifs at h
      cases h
      exact ⟨r, _, rfl, hr, rfl⟩

/-- Check B is true of writes that delete nothing. -/
theorem checkB_live (s' : St) (ws : List Wr) (h : ∀ x ∈ ws, x.2.2.live = true) : checkB s' ws = true := by
  unfold checkB
  rw [List.all_eq_true]
  intro x hx
  simp [h x hx]

/-- Check B of deletes, on the store before them: no live record whose id the writes do not touch names a record
they delete. -/
theorem checkB_del {s : St} {ws : List Wr} (hg : ∀ x ∈ ws, s[x.1]? = some x.2.1 ∧ x.2.2 = dead x.2.1) :
    checkB (applyW s ws) ws = true ↔
      ∀ x ∈ ws, x.2.1.live = true → ∀ j r, s[j]? = some r → r.live = true → j ∉ ws.map (·.1) → x.1 ∉ r.refs := by
  unfold checkB
  rw [List.all_eq_true]
  constructor
  · intro h x hx hl j r hj hr hjn hin
    have hxd : x.2.2.live = false := by rw [(hg x hx).2]; rfl
    have h1 := h x hx
    simp only [hl, hxd, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, List.all_eq_true,
      List.mem_range] at h1
    have hjl : j < (applyW s ws).length := by
      rw [length_applyW]; exact (List.getElem?_eq_some_iff.1 hj).1
    have hne : ∀ y ∈ ws, y.1 ≠ j := fun y hy hyj => hjn (List.mem_map.2 ⟨y, hy, hyj⟩)
    have h2 := h1 j hjl
    rw [get_applyW_not ws s hne, hj] at h2
    have hjx : j ≠ x.1 := fun e => hne x hx e.symm
    simp [hjx, hr, hin] at h2
  · intro h x hx
    by_cases hl : x.2.1.live = true
    · have hxd : x.2.2.live = false := by rw [(hg x hx).2]; rfl
      simp only [hl, hxd, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, List.all_eq_true,
        List.mem_range]
      intro j hjl
      by_cases hjx : j = x.1
      · simp [hjx]
      · simp only [hjx, decide_false, Bool.false_or]
        by_cases hjw : ∃ y ∈ ws, y.1 = j
        · obtain ⟨y, hy, hyj⟩ := hjw
          have hs : (applyW s ws)[j]? = some (dead y.2.1) := by
            refine get_applyW_const ws s (by rw [length_applyW] at hjl; exact hjl) ⟨y, hy, hyj⟩ ?_
            intro z hz hzj
            have e1 := (hg z hz).1; have e2 := (hg y hy).1
            rw [hzj] at e1; rw [hyj] at e2
            rw [(hg z hz).2, Option.some.inj (e1.symm.trans e2)]
          rw [hs]; simp [dead]
        · push Not at hjw
          rw [get_applyW_not ws s hjw]
          cases hj : s[j]? with
          | none => rfl
          | some r =>
            by_cases hr : r.live = true
            · have := h x hx hl j r hj hr (fun hm => by
                obtain ⟨y, hy, hyj⟩ := List.mem_map.1 hm; exact hjw y hy hyj)
              simp [hr, this]
            · simp [hr]
    · simp [hl]

/-! ## Lists of plans -/

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.mapM f).isSome = true ↔ ∀ a ∈ l, (f a).isSome = true
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons]
    cases hf : f a with
    | none => simp [hf]
    | some b =>
      have ih := mapM_isSome f l
      cases hl : l.mapM f with
      | none =>
        have hn : ¬ ∀ c ∈ l, (f c).isSome = true := fun h => by have := ih.2 h; rw [hl] at this; cases this
        simp only [hf, hl, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.isSome_none,
          Bool.false_eq_true, false_iff]
        exact fun h => hn (fun c hc => h c (List.mem_cons_of_mem _ hc))
      | some bs =>
        have hs : ∀ c ∈ l, (f c).isSome = true := ih.1 (by rw [hl]; rfl)
        simpa [hf, hl] using hs

theorem mapM_mem {α β : Type} (f : α → Option (List β)) :
    ∀ (l : List α) (ys : List (List β)), l.mapM f = some ys →
      ∀ x, x ∈ ys.flatten ↔ ∃ a ∈ l, ∃ p, f a = some p ∧ x ∈ p
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp [hf, hl] at h
        subst h
        intro x
        rw [List.flatten_cons, List.mem_append, mapM_mem f l bs hl x]
        constructor
        · rintro (hx | ⟨c, hc, p, hp, hx⟩)
          · exact ⟨a, List.mem_cons_self .., b, hf, hx⟩
          · exact ⟨c, List.mem_cons_of_mem _ hc, p, hp, hx⟩
        · rintro ⟨c, hc, p, hp, hx⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · rw [hf] at hp; cases hp; exact .inl hx
          · exact .inr ⟨c, hc, p, hp, hx⟩

theorem mapM_flatMap {α β γ : Type} (f : α → Option (List β)) (g : β → List γ) :
    ∀ (l : List α) (ys : List (List β)), l.mapM f = some ys →
      ys.flatten.flatMap g = l.flatMap (fun a => ((f a).map (·.flatMap g)).getD [])
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp [hf, hl] at h
        subst h
        rw [List.flatten_cons, List.flatMap_append, List.flatMap_cons, mapM_flatMap f g l bs hl, hf]
        rfl

/-! ## One write per record -/

theorem uniq_cons (x : Wr) (l : List Wr) : uniq (x :: l) = x :: (uniq l).filter (fun y => y.1 != x.1) := rfl

theorem uniq_sub : ∀ {l : List Wr} {x : Wr}, x ∈ uniq l → x ∈ l
  | [], x, h => by simp [uniq] at h
  | y :: l, x, h => by
    rw [uniq_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (uniq_sub (List.mem_filter.1 h).1)

theorem uniq_ids : ∀ (l : List Wr) (j : ℕ), (∃ x ∈ uniq l, x.1 = j) ↔ (∃ x ∈ l, x.1 = j)
  | [], j => by simp [uniq]
  | y :: l, j => by
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, uniq_sub hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [uniq_cons]
      by_cases hy : y.1 = x.1
      · exact ⟨y, List.mem_cons_self .., hy⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hy
        · obtain ⟨z, hz, hzx⟩ := (uniq_ids l x.1).2 ⟨x, hx, rfl⟩
          refine ⟨z, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hz, ?_⟩), hzx⟩
          rw [hzx]; simpa using Ne.symm hy

theorem uniq_nodup : ∀ l : List Wr, ((uniq l).map (·.1)).Nodup
  | [] => by simp [uniq]
  | y :: l => by
    rw [uniq_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, (List.filter_sublist.map _).nodup (uniq_nodup l)⟩
    obtain ⟨z, hz, hzy⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 hz).2
    simp [hzy] at this

theorem uniq_append_disj : ∀ (l1 l2 : List Wr), (∀ x ∈ l1, ∀ y ∈ l2, x.1 ≠ y.1) →
    uniq (l1 ++ l2) = uniq l1 ++ uniq l2
  | [], l2, _ => rfl
  | x :: l1, l2, h => by
    rw [List.cons_append, uniq_cons, uniq_append_disj l1 l2 (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb),
      uniq_cons, List.filter_append, List.cons_append]
    congr 2
    apply List.filter_eq_self.2
    intro y hy
    have := h x (List.mem_cons_self ..) y (uniq_sub hy)
    simpa using Ne.symm this

theorem uniq_flatten_disj : ∀ pss : List (List Wr), pss.Pairwise (fun p q => ∀ x ∈ p, ∀ y ∈ q, x.1 ≠ y.1) →
    uniq pss.flatten = (pss.map uniq).flatten
  | [], _ => rfl
  | p :: ps, h => by
    have h' := List.pairwise_cons.1 h
    rw [List.flatten_cons, uniq_append_disj, uniq_flatten_disj ps h'.2]
    · rfl
    · intro x hx y hy
      obtain ⟨q, hq, hyq⟩ := List.mem_flatten.1 hy
      exact h'.1 q hq x hx y hyq

/-! ## Lists of plans -/

theorem mapM_mem_val {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ y ∈ ys, ∃ a ∈ l, f a = some y
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp [hf, hl] at h
        subst h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., hf⟩
        · obtain ⟨c, hc, hfc⟩ := mapM_mem_val f l bs hl y hy
          exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩

theorem mapM_pairwise {α β : Type} (f : α → Option β) (R : β → β → Prop) :
    ∀ (l : List α) (ys : List β), l.Nodup → l.mapM f = some ys →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ p q, f a = some p → f b = some q → R p q) → ys.Pairwise R
  | [], ys, _, h, _ => by simp at h; subst h; simp
  | a :: l, ys, hn, h, hR => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp [hf, hl] at h
        subst h
        have hn' := List.nodup_cons.1 hn
        refine List.pairwise_cons.2 ⟨fun q hq => ?_, mapM_pairwise f R l bs hn'.2 hl
          (fun c hc d hd hcd p q hp hq => hR c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd) hcd p q hp hq)⟩
        obtain ⟨c, hc, hfc⟩ := mapM_mem_val f l bs hl q hq
        exact hR a (List.mem_cons_self ..) c (List.mem_cons_of_mem _ hc) (fun e => hn'.1 (e ▸ hc)) b q hf hfc

theorem mapM_flatten_map {α β γ : Type} (f : α → Option β) (h : β → List γ) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      (ys.map h).flatten = l.flatMap (fun a => ((f a).map h).getD [])
  | [], ys, hm => by simp at hm; subst hm; simp
  | a :: l, ys, hm => by
    rw [List.mapM_cons] at hm
    cases hf : f a with
    | none => simp [hf] at hm
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at hm
      | some bs =>
        simp [hf, hl] at hm
        subst hm
        rw [List.map_cons, List.flatten_cons, List.flatMap_cons, mapM_flatten_map f h l bs hl, hf]
        rfl

/-! ## Check B of the writes of plans -/

/-- Each write is its record of the snapshot, deleted. -/
def Good (s : St) (ws : List Wr) : Prop := ∀ x ∈ ws, s[x.1]? = some x.2.1 ∧ x.2.2 = dead x.2.1

/-- No live record the writes leave names a record they delete (check B of deletes, on the snapshot). -/
def Clear (s : St) (ws : List Wr) : Prop :=
  ∀ x ∈ ws, x.2.1.live = true → ∀ j r, s[j]? = some r → r.live = true → j ∉ ws.map (·.1) → x.1 ∉ r.refs

theorem clear_uniq {s : St} {ws : List Wr} (hg : Good s ws) : Clear s (uniq ws) ↔ Clear s ws := by
  have hids : ∀ j, j ∈ (uniq ws).map (·.1) ↔ j ∈ ws.map (·.1) := fun j => by
    simp only [List.mem_map]; exact uniq_ids ws j
  constructor
  · intro h x hx hl j r hj hr hjn
    obtain ⟨y, hy, hyx⟩ := (uniq_ids ws x.1).2 ⟨x, hx, rfl⟩
    have e : y.2.1 = x.2.1 := by
      have e1 := (hg y (uniq_sub hy)).1
      have e2 := (hg x hx).1
      rw [hyx] at e1
      exact Option.some.inj (e1.symm.trans e2)
    have := h y hy (e ▸ hl) j r hj hr (fun hm => hjn ((hids j).1 hm))
    rwa [hyx] at this
  · intro h x hx hl j r hj hr hjn
    exact h x (uniq_sub hx) hl j r hj hr (fun hm => hjn ((hids j).2 hm))

/-- Check B of writes taken from plans, each record once: for a delete it is `Clear` of the writes; a patch deletes
nothing. -/
theorem checkB_plans {e : Eng M} {s : St} {w : Op} {ws : List Wr}
    (hp : ∀ x ∈ ws, ∃ i p, plan e s w i = some p ∧ x ∈ p) :
    checkB (applyW s (uniq ws)) (uniq ws) = true ↔ (w = .del → Clear s ws) := by
  cases w with
  | del =>
    have hg : Good s ws := fun x hx => by obtain ⟨i, p, hpi, hxp⟩ := hp x hx; exact plan_del hpi x hxp
    rw [checkB_del (fun x hx => hg x (uniq_sub hx))]
    exact ⟨fun h _ => (clear_uniq hg).1 h, fun h => (clear_uniq hg).2 (h rfl)⟩
  | patch v =>
    refine ⟨fun _ h => (by cases h), fun _ => checkB_live _ _ (fun x hx => ?_)⟩
    obtain ⟨i, p, hpi, hxp⟩ := hp x (uniq_sub hx)
    obtain ⟨r, n, rfl, -, hn⟩ := plan_patch hpi
    rw [List.mem_singleton] at hxp; subst hxp; exact hn

theorem one_isSome (e : Eng M) (s : St) (w : Op) (i : ℕ) :
    (one e s w i).isSome = true ↔ ∃ p, plan e s w i = some p ∧ (w = .del → Clear s p) := by
  unfold one
  cases hp : plan e s w i with
  | none => simp
  | some p =>
    have hc := checkB_plans (e := e) (w := w) (fun x hx => ⟨i, p, hp, hx⟩)
    simp only [Option.some.injEq, exists_eq_left']
    rw [← hc]
    by_cases h : checkB (applyW s (uniq p)) (uniq p) = true <;> simp [h]

/-- The set write of z0, unfolded. -/
theorem setW_eq (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) :
    setW e s F w = match (members e s F).mapM (plan e s w) with
      | none => none
      | some pss => if checkB (applyW s (uniq pss.flatten)) (uniq pss.flatten) then
          some (applyW s (uniq pss.flatten), (uniq pss.flatten).flatMap (e.rows s)) else none := rfl

/-! ## The members -/

/-- **members_are_list.** A member is a live record the get rule shows whose masked view matches the filter (the rows of
the caller's list with that filter, `Mask`'s `page` reads the masked record), each such record is one, and the members
are distinct ids. -/
theorem members_are_list (e : Eng M) (s : St) (F : Rec → Bool) (i : ℕ) :
    (i ∈ members e s F ↔
      ∃ r, s[i]? = some r ∧ r.live = true ∧ F (e.view s i r) = true ∧ e.see s i r = true) ∧
      (members e s F).Nodup := by
  refine ⟨?_, (List.nodup_range).filter _⟩
  unfold members membersV
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    rw [List.getElem?_eq_getElem hi] at h ⊢
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, ite_true] at h
    exact ⟨_, rfl, h.1.1, h.1.2, h.2⟩
  · rintro ⟨r, hr, hl, hf, hs⟩
    refine ⟨(List.getElem?_eq_some_iff.1 hr).1, ?_⟩
    rw [hr]; simp [hl, hf, hs]

/-- What the caller can read of record `i`: nothing when it is deleted or the get rule hides it, else its masked view. -/
def readable (e : Eng M) (s : St) (i : ℕ) : Option Rec :=
  match s[i]? with
  | some r => if r.live && e.see s i r then some (e.view s i r) else none
  | none => none

theorem members_readable (e : Eng M) (s : St) (F : Rec → Bool) :
    members e s F =
      (List.range s.length).filter (fun i => match readable e s i with | some v => F v | none => false) := by
  unfold members membersV readable
  apply List.filter_congr
  intro i _
  cases s[i]? with
  | none => rfl
  | some r =>
    dsimp only
    cases hl : r.live <;> cases hs : e.see s i r <;> simp [hl, hs]

/-- **members_noninterference.** Two stores of one length on which the caller reads the same (`readable`: the get
rule's decision and the masked view) have the same members, for every filter: no value the mask hides and no record
the get rule hides decides which records the set writes. Non-claims: check B (a hidden record naming a member answers
409, as the per-record delete does) and a rule or Hook that reads other records. -/
theorem members_noninterference (e : Eng M) (s t : St) (F : Rec → Bool) (hl : s.length = t.length)
    (hr : ∀ i, readable e s i = readable e t i) : members e s F = members e t F := by
  rw [members_readable, members_readable, hl]
  apply List.filter_congr
  intro i _
  rw [hr i]

/-! ## The law -/

/-- What one member adds to the set's check B, either way. -/
theorem clear_each_set {e : Eng M} {s : St} {F : Rec → Bool} {w : Op} {pss : List (List Wr)}
    (hp : (members e s F).mapM (plan e s w) = some pss) :
    (∀ i ∈ members e s F, ∀ p, plan e s w i = some p → Clear s p) → Clear s pss.flatten := by
  intro h x hx hl j r hj hr hjn
  obtain ⟨i, hi, p, hpi, hxp⟩ := (mapM_mem (plan e s w) _ pss hp x).1 hx
  refine h i hi p hpi x hxp hl j r hj hr (fun hm => hjn ?_)
  obtain ⟨y, hy, hyj⟩ := List.mem_map.1 hm
  exact List.mem_map.2 ⟨y, (mapM_mem (plan e s w) _ pss hp y).2 ⟨i, hi, p, hpi, hy⟩, hyj⟩

theorem clear_set_each {e : Eng M} {s : St} {F : Rec → Bool} {w : Op} {pss : List (List Wr)}
    (hni : NoInner e s F w) (hp : (members e s F).mapM (plan e s w) = some pss) :
    Clear s pss.flatten → ∀ i ∈ members e s F, ∀ p, plan e s w i = some p → Clear s p := by
  intro h i hi p hpi x hx hl j r hj hr hjn
  have hxs : x ∈ pss.flatten := (mapM_mem (plan e s w) _ pss hp x).2 ⟨i, hi, p, hpi, hx⟩
  by_cases hjw : j ∈ pss.flatten.map (·.1)
  · obtain ⟨y, hy, hyj⟩ := List.mem_map.1 hjw
    obtain ⟨i', hi', p', hpi', hyp'⟩ := (mapM_mem (plan e s w) _ pss hp y).1 hy
    have hxw : x.1 ∈ written e s w i := by
      simp only [written, hpi, Option.getD_some]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    have hjw' : j ∈ written e s w i' := by
      simp only [written, hpi', Option.getD_some]; exact List.mem_map.2 ⟨y, hyp', hyj⟩
    have hjn' : j ∉ written e s w i := by simp only [written, hpi, Option.getD_some]; exact hjn
    exact hni i hi i' hi' x.1 hxw j hjw' hjn' r hj hr
  · exact h x hxs hl j r hj hr hjw

/-- **each_then_set** (no hypothesis). If every member's own write would commit on the snapshot, the set write
commits: the set's check B reads a store with every member's deletes, a superset of each one's. -/
theorem each_then_set (e : Eng M) (s : St) (F : Rec → Bool) (w : Op)
    (h : ∀ i ∈ members e s F, (one e s w i).isSome = true) : (setW e s F w).isSome = true := by
  have hm : ((members e s F).mapM (plan e s w)).isSome = true :=
    (mapM_isSome _ _).2 (fun i hi => by obtain ⟨p, hp', -⟩ := (one_isSome e s w i).1 (h i hi); simp [hp'])
  obtain ⟨pss, hp⟩ := Option.isSome_iff_exists.1 hm
  have hc : checkB (applyW s (uniq pss.flatten)) (uniq pss.flatten) = true := by
    rw [checkB_plans (fun x hx => by
      obtain ⟨i, -, p, hpi, hxp⟩ := (mapM_mem (plan e s w) _ pss hp x).1 hx; exact ⟨i, p, hpi, hxp⟩)]
    intro hd
    refine clear_each_set hp (fun i hi p hpi => ?_)
    obtain ⟨p', hp', hc⟩ := (one_isSome e s w i).1 (h i hi)
    rw [hpi] at hp'; cases hp'; exact hc hd
  rw [setW_eq, hp]; simp [hc]

/-- **set_is_each.** When no member reaches another by an edge (`NoInner`), the set write commits exactly when the
per-record write of each member, judged on the same snapshot (the get rule, the masked filter, the write rule and its
mask, the Hook, the cascade bound, check B), would commit. Its writes are the members' writes, each record once: the
outbox rows are those of a list of writes with distinct ids, exactly the ids the members' writes touch, each one a write
of a member's own plan. After it, every id a member's write touches holds what that write leaves, and every other id is
as it was. -/
theorem set_is_each (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) (hni : NoInner e s F w) :
    ((setW e s F w).isSome = true ↔ ∀ i ∈ members e s F, (one e s w i).isSome = true) ∧
    ∀ s' out, setW e s F w = some (s', out) →
      (∃ ws : List Wr, out = ws.flatMap (e.rows s) ∧ (ws.map (·.1)).Nodup ∧
        (∀ j, j ∈ ws.map (·.1) ↔ ∃ i ∈ members e s F, j ∈ written e s w i) ∧
        ∀ x ∈ ws, ∃ i ∈ members e s F, ∃ p, plan e s w i = some p ∧ x ∈ p) ∧
      (∀ j, (∀ i ∈ members e s F, j ∉ written e s w i) → s'[j]? = s[j]?) ∧
      ∀ i ∈ members e s F, ∀ j ∈ written e s w i, ∀ si oi, one e s w i = some (si, oi) → s'[j]? = si[j]? := by
  have hsome : ∀ pss, (members e s F).mapM (plan e s w) = some pss →
      ∀ x, x ∈ pss.flatten ↔ ∃ i ∈ members e s F, ∃ p, plan e s w i = some p ∧ x ∈ p :=
    fun pss h => mapM_mem (plan e s w) _ pss h
  have hplans : ∀ pss, (members e s F).mapM (plan e s w) = some pss →
      ∀ x ∈ pss.flatten, ∃ i p, plan e s w i = some p ∧ x ∈ p := fun pss hp x hx => by
    obtain ⟨i, -, p, hpi, hxp⟩ := (hsome pss hp x).1 hx; exact ⟨i, p, hpi, hxp⟩
  refine ⟨⟨fun hs i hi => ?_, each_then_set e s F w⟩, ?_⟩
  · rw [setW_eq] at hs
    cases hp : (members e s F).mapM (plan e s w) with
    | none => rw [hp] at hs; cases hs
    | some pss =>
      rw [hp] at hs
      have hc : checkB (applyW s (uniq pss.flatten)) (uniq pss.flatten) = true := by
        by_contra hc; simp [hc] at hs
      have hall := clear_set_each hni hp ∘ ((checkB_plans (hplans pss hp)).1 hc)
      have his : (plan e s w i).isSome = true := (mapM_isSome _ _).1 (by rw [hp]; rfl) i hi
      obtain ⟨p, hpi⟩ := Option.isSome_iff_exists.1 his
      exact (one_isSome e s w i).2 ⟨p, hpi, fun hd => hall hd i hi p hpi⟩
  · intro s' out hset
    rw [setW_eq] at hset
    cases hp : (members e s F).mapM (plan e s w) with
    | none => rw [hp] at hset; cases hset
    | some pss =>
      rw [hp] at hset
      simp only at hset
      split_ifs at hset with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hset
      obtain ⟨rfl, rfl⟩ := hset
      have hall := clear_set_each hni hp ∘ ((checkB_plans (hplans pss hp)).1 hc)
      refine ⟨⟨uniq pss.flatten, rfl, uniq_nodup _, fun j => ?_, fun x hx => (hsome pss hp x).1 (uniq_sub hx)⟩, ?_, ?_⟩
      · rw [show (j ∈ (uniq pss.flatten).map (·.1)) ↔ ∃ x ∈ uniq pss.flatten, x.1 = j by simp [List.mem_map],
          uniq_ids]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨i, hi, p, hpi, hxp⟩ := (hsome pss hp x).1 hx
          exact ⟨i, hi, by simp only [written, hpi, Option.getD_some]; exact List.mem_map.2 ⟨x, hxp, rfl⟩⟩
        · rintro ⟨i, hi, hj⟩
          cases hpi : plan e s w i with
          | none => simp [written, hpi] at hj
          | some p =>
            simp only [written, hpi, Option.getD_some] at hj
            obtain ⟨x, hxp, rfl⟩ := List.mem_map.1 hj
            exact ⟨x, (hsome pss hp x).2 ⟨i, hi, p, hpi, hxp⟩, rfl⟩
      · intro j hj
        apply get_applyW_not
        intro y hy hyj
        obtain ⟨i, hi, p, hpi, hyp⟩ := (hsome pss hp y).1 (uniq_sub hy)
        exact hj i hi (by simp only [written, hpi, Option.getD_some]; exact List.mem_map.2 ⟨y, hyp, hyj⟩)
      · intro i hi j hj si oi hsi
        cases hpi : plan e s w i with
        | none => simp [one, hpi] at hsi
        | some p =>
          unfold one at hsi
          rw [hpi] at hsi
          simp only at hsi
          split_ifs at hsi
          simp only [Option.some.injEq, Prod.mk.injEq] at hsi
          obtain ⟨rfl, -⟩ := hsi
          simp only [written, hpi, Option.getD_some] at hj
          obtain ⟨x, hxp, rfl⟩ := List.mem_map.1 hj
          have hxs : x ∈ pss.flatten := (hsome pss hp x).2 ⟨i, hi, p, hpi, hxp⟩
          have hlen : x.1 < s.length := by
            cases w with
            | del => exact (List.getElem?_eq_some_iff.1 (plan_del hpi x hxp).1).1
            | patch v =>
              obtain ⟨r, n, rfl, hr, -⟩ := plan_patch hpi
              rw [List.mem_singleton] at hxp; subst hxp
              exact (List.getElem?_eq_some_iff.1 hr).1
          -- every write of the statement to x.1 writes x.2.2, and so does the member's own
          have hsame : ∀ y ∈ pss.flatten, y.1 = x.1 → y.2.2 = x.2.2 := by
            intro y hy hyx
            obtain ⟨i', -, p', hpi', hyp'⟩ := (hsome pss hp y).1 hy
            cases w with
            | del =>
              have e1 := plan_del hpi' y hyp'; have e2 := plan_del hpi x hxp
              rw [hyx] at e1
              rw [e1.2, e2.2, Option.some.inj (e1.1.symm.trans e2.1)]
            | patch v =>
              obtain ⟨r', n', rfl, -, -⟩ := plan_patch hpi'
              obtain ⟨r, n, rfl, -, -⟩ := plan_patch hpi
              rw [List.mem_singleton] at hyp' hxp; subst hyp'; subst hxp
              simp only at hyx; subst hyx
              rw [hpi] at hpi'; cases hpi'; rfl
          rw [get_applyW_const _ s hlen ((uniq_ids _ _).2 ⟨x, hxs, rfl⟩) (fun y hy hyx => hsame y (uniq_sub hy) hyx),
            get_applyW_const _ s hlen ((uniq_ids _ _).2 ⟨x, hxp, rfl⟩)
              (fun y hy hyx => hsame y ((hsome pss hp y).2 ⟨i, hi, p, hpi, uniq_sub hy⟩) hyx)]

theorem flatMap_flatten' {α β : Type} (g : α → List β) : ∀ L : List (List α),
    L.flatten.flatMap g = (L.map (fun p => p.flatMap g)).flatten
  | [] => rfl
  | p :: L => by rw [List.flatten_cons, List.flatMap_append, flatMap_flatten' g L]; rfl

/-- **set_rows_each.** When no member reaches another by an edge (`NoInner`) and no record is touched by two members'
writes (`DisjW`), a committed set write's outbox rows are the concatenation of each member's own rows, in id order. -/
theorem set_rows_each (e : Eng M) (s : St) (F : Rec → Bool) (w : Op) (hni : NoInner e s F w) (hd : DisjW e s F w)
    (s' : St) (out : List M) (h : setW e s F w = some (s', out)) :
    out = (members e s F).flatMap (fun i => ((one e s w i).map Prod.snd).getD []) := by
  have hone : ∀ i ∈ members e s F, (one e s w i).isSome = true :=
    (set_is_each e s F w hni).1.1 (by rw [h]; rfl)
  rw [setW_eq] at h
  cases hp : (members e s F).mapM (plan e s w) with
  | none => rw [hp] at h; cases h
  | some pss =>
    rw [hp] at h
    simp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hw : ∀ i p, plan e s w i = some p → ∀ x ∈ p, x.1 ∈ written e s w i := fun i p hpi x hx => by
      simp only [written, hpi, Option.getD_some]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    have hpw : pss.Pairwise (fun p q => ∀ x ∈ p, ∀ y ∈ q, x.1 ≠ y.1) :=
      mapM_pairwise (plan e s w) _ _ pss (members_are_list e s F 0).2 hp
        (fun a ha b hb hab p q hpa hqb x hx y hy hxy => hd a ha b hb hab x.1 (hw a p hpa x hx) (hxy ▸ hw b q hqb y hy))
    rw [uniq_flatten_disj pss hpw, flatMap_flatten', List.map_map]
    change (pss.map (fun p => (uniq p).flatMap (e.rows s))).flatten = _
    rw [mapM_flatten_map (plan e s w) (fun p => (uniq p).flatMap (e.rows s)) _ pss hp]
    apply List.flatMap_congr
    intro i hi
    obtain ⟨p, hpi, -⟩ := (one_isSome e s w i).1 (hone i hi)
    have hcb : checkB (applyW s (uniq p)) (uniq p) = true := by
      have := hone i hi; unfold one at this; rw [hpi] at this
      by_contra hn; simp [hn] at this
    simp [one, hpi, hcb]

/-! ## A handler's set delete over a list of rows (the bridge to `Offboard`) -/

/-- The store of a list of rows of another model: row `i` is live as `live` says, names nothing, holds its position. -/
def storeOf {α : Type} (live : α → Bool) (l : List α) : St := l.mapIdx fun i x => ⟨live x, [], i⟩

/-- A handler that sees row `i` as `vis` says (its get rows) and may delete it as `ok` says (its delete rows, Hook,
cascade and check B, judged on the row), with no cascade; one outbox row per write. -/
def engOf {α : Type} (l : List α) (vis ok : α → Bool) : Eng ℕ where
  see _ i _ := (l[i]?.map vis).getD false
  view _ _ r := r
  may _ i _ _ := (l[i]?.map ok).getD false
  hook _ _ _ _ n := some n
  casc _ _ := some []
  rows _ x := [x.1]

/-- The filter `hit` on the row a record stands for. -/
def filterOf {α : Type} (l : List α) (hit : α → Bool) (r : Rec) : Bool := (l[r.val]?.map hit).getD false

theorem checkB_norefs (s' : St) (ws : List Wr) (h : ∀ r ∈ s', r.refs = []) : checkB s' ws = true := by
  unfold checkB
  rw [List.all_eq_true]
  intro x _
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range]
  right
  intro j _
  cases hj : s'[j]? with
  | none => simp
  | some r => simp [h r (List.mem_of_getElem? hj)]

theorem applyW_mem (P : Rec → Prop) (ws : List Wr) : ∀ s : St, (∀ r ∈ s, P r) → (∀ x ∈ ws, P x.2.2) →
    ∀ r ∈ applyW s ws, P r := by
  induction ws with
  | nil => intro s hs _; exact hs
  | cons x ws ih =>
    intro s hs hw
    change ∀ r ∈ applyW (s.set x.1 x.2.2) ws, P r
    refine ih _ (fun r hr => ?_) (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · exact hs r hr
    · exact hw x (List.mem_cons_self ..)

/-- **handler_set_exact.** A handler's set delete (`byList := false`) over the filter `hit` on a list of rows commits
exactly when every live row that `hit` picks is one the handler sees (`vis`) and may delete (`ok`): a matching row it
cannot see refuses the whole (`hidden_row_handler_refuses`). Then it leaves exactly those rows deleted and every other
row as it was. -/
theorem handler_set_exact {α : Type} (live hit vis ok : α → Bool) (l : List α) :
    ((setV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit) .del).isSome =
      l.all (fun x => !(live x && hit x) || (vis x && ok x))) ∧
    ∀ s' out, setV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit) .del = some (s', out) →
      s'.map (·.live) = l.map (fun x => live x && !hit x) := by
  have hs : ∀ i, (storeOf live l)[i]? = l[i]?.map (fun x => (⟨live x, [], i⟩ : Rec)) := fun i => by simp [storeOf]
  have hmem : ∀ i, i ∈ membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit) ↔
      ∃ x, l[i]? = some x ∧ live x = true ∧ hit x = true := by
    intro i
    unfold membersV
    rw [List.mem_filter, List.mem_range, hs]
    cases hx : l[i]? with
    | none =>
      simp only [Option.map_none, Bool.false_eq_true, and_false, reduceCtorEq, false_and, exists_false]
    | some x =>
      have hi : i < (storeOf live l).length := by
        simp only [storeOf, List.length_mapIdx]; exact (List.getElem?_eq_some_iff.1 hx).1
      simp [hi, filterOf, engOf, hx]
  have hplan : ∀ i x, l[i]? = some x → live x = true →
      planV { byList := false } (engOf l vis ok) (storeOf live l) .del i =
        if vis x && ok x then some [(i, (⟨live x, [], i⟩ : Rec), dead ⟨live x, [], i⟩)] else none := by
    intro i x hx hl
    cases hv : vis x <;> cases hok : ok x <;> simp [planV, hs, hx, hl, engOf, made, final, kid, hv, hok]
  have hone : ∀ i ∈ membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit), ∀ p,
      planV { byList := false } (engOf l vis ok) (storeOf live l) .del i = some p →
        ∃ x, l[i]? = some x ∧ p = [(i, (⟨live x, [], i⟩ : Rec), dead ⟨live x, [], i⟩)] := by
    intro i hi p hp
    obtain ⟨x, hx, hl, -⟩ := (hmem i).1 hi
    rw [hplan i x hx hl] at hp
    split_ifs at hp; cases hp; exact ⟨x, hx, rfl⟩
  have hall : (l.all fun x => !(live x && hit x) || (vis x && ok x)) = true ↔
      ∀ i ∈ membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit),
        (planV { byList := false } (engOf l vis ok) (storeOf live l) .del i).isSome = true := by
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      obtain ⟨x, hx, hl, hh⟩ := (hmem i).1 hi
      have := h x (List.mem_of_getElem? hx)
      simp only [hl, hh, Bool.and_self, Bool.not_true, Bool.false_or] at this
      rw [hplan i x hx hl, if_pos this]; rfl
    · intro h x hxl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxl
      have hx : l[i]? = some l[i] := List.getElem?_eq_getElem hi
      by_cases hlh : live l[i] = true ∧ hit l[i] = true
      · have := h i ((hmem i).2 ⟨_, hx, hlh.1, hlh.2⟩)
        rw [hplan i _ hx hlh.1] at this
        split_ifs at this with hk
        · simp [hk]
        · simp at this
      · simp only [not_and] at hlh
        cases hlv : live l[i] <;> simp_all
  -- the writes of the statement, each record once
  have hres : ∀ pss, (membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit)).mapM
      (planV { byList := false } (engOf l vis ok) (storeOf live l) .del) = some pss →
      checkB (applyW (storeOf live l) (uniq pss.flatten)) (uniq pss.flatten) = true ∧
      ∀ j : ℕ, (applyW (storeOf live l) (uniq pss.flatten))[j]?.map Rec.live =
        l[j]?.map (fun x => live x && !hit x) := by
    intro pss hp
    have hw : ∀ y ∈ pss.flatten, ∃ x, l[y.1]? = some x ∧ live x = true ∧ hit x = true ∧
        y = (y.1, (⟨live x, [], y.1⟩ : Rec), dead ⟨live x, [], y.1⟩) := by
      intro y hy
      obtain ⟨i, hi, p, hpi, hyp⟩ := (mapM_mem _ _ pss hp y).1 hy
      obtain ⟨x, hx, rfl⟩ := hone i hi p hpi
      rw [List.mem_singleton] at hyp; subst hyp
      obtain ⟨x', hx', hl', hh'⟩ := (hmem i).1 hi
      rw [hx] at hx'; cases hx'
      exact ⟨x, hx, hl', hh', rfl⟩
    refine ⟨checkB_norefs _ _ (applyW_mem (fun r : Rec => r.refs = []) _ _ (fun r hr => ?_) (fun y hy => ?_)), fun j => ?_⟩
    · obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
      have := hs i
      rw [List.getElem?_eq_getElem hi, hri] at this
      cases hx : l[i]? with
      | none => rw [hx] at this; cases this
      | some x => rw [hx] at this; cases this; rfl
    · obtain ⟨x, -, -, -, hy'⟩ := hw y (uniq_sub hy); rw [hy']; rfl
    · cases hx : l[j]? with
      | none =>
        have hj : (storeOf live l)[j]? = none := by rw [hs, hx]; rfl
        have hlen : ¬ j < (storeOf live l).length := fun h => by
          rw [List.getElem?_eq_getElem h] at hj; cases hj
        rw [List.getElem?_eq_none (by rw [length_applyW]; omega)]; rfl
      | some x =>
        by_cases hm : live x = true ∧ hit x = true
        · have hjm := (hmem j).2 ⟨x, hx, hm.1, hm.2⟩
          have hsome : (planV { byList := false } (engOf l vis ok) (storeOf live l) .del j).isSome = true :=
            (mapM_isSome _ _).1 (by rw [hp]; rfl) j hjm
          obtain ⟨p, hpj⟩ := Option.isSome_iff_exists.1 hsome
          obtain ⟨x', hx', rfl⟩ := hone j hjm p hpj
          rw [hx] at hx'; cases hx'
          have hlen : j < (storeOf live l).length := by
            simp only [storeOf, List.length_mapIdx]; exact (List.getElem?_eq_some_iff.1 hx).1
          rw [get_applyW_const (a := dead ⟨live x, [], j⟩) _ _ hlen
            ((uniq_ids _ _).2 ⟨_, (mapM_mem _ _ pss hp _).2 ⟨j, hjm, _, hpj, List.mem_singleton_self _⟩, rfl⟩)
            (fun y hy hyj => by
              obtain ⟨x'', hx'', -, -, hy'⟩ := hw y (uniq_sub hy)
              rw [hyj, hx] at hx''; cases hx''; rw [hy', hyj])]
          simp [dead, hm.2]
        · rw [get_applyW_not _ _ (fun y hy hyj => by
            obtain ⟨x'', hx'', hl'', hh'', -⟩ := hw y (uniq_sub hy)
            rw [hyj, hx] at hx''; cases hx''; exact hm ⟨hl'', hh''⟩), hs, hx]
          simp only [Option.map_some, Option.some.injEq]
          simp only [not_and] at hm
          cases hlv : live x <;> simp_all
  refine ⟨?_, fun s' out h => ?_⟩
  · unfold setV
    cases hp : (membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit)).mapM
        (planV { byList := false } (engOf l vis ok) (storeOf live l) .del) with
    | none =>
      simp only [Option.isSome_none]
      symm; rw [Bool.eq_false_iff]; intro h
      have := (mapM_isSome _ _).2 (hall.1 h); rw [hp] at this; cases this
    | some pss =>
      have hc := (hres pss hp).1
      simp only [ite_true, hc, Option.isSome_some]
      symm; exact hall.2 ((mapM_isSome _ _).1 (by rw [hp]; rfl))
  · unfold setV at h
    cases hp : (membersV { byList := false } (engOf l vis ok) (storeOf live l) (filterOf l hit)).mapM
        (planV { byList := false } (engOf l vis ok) (storeOf live l) .del) with
    | none => rw [hp] at h; cases h
    | some pss =>
      rw [hp] at h
      simp only [ite_true] at h
      split_ifs at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map, List.getElem?_map]
      exact (hres pss hp).2 j

/-- Control (`hidden_row_handler_refuses`: `byList := false` is load-bearing): row 1 matches and the
handler cannot see it. The handler's set refuses the whole; a set that leaves hidden rows out commits, deletes row 0
and leaves row 1 live (the leave-out design would let a cut commit with a live grant). -/
theorem hidden_row_handler_refuses :
    setV { byList := false } (engOf [1, 2] (fun x => x != 2) (fun _ => true)) (storeOf (fun _ => true) [1, 2])
        (filterOf [1, 2] (fun _ => true)) .del = none ∧
      (setV {} (engOf [1, 2] (fun x => x != 2) (fun _ => true)) (storeOf (fun _ => true) [1, 2])
        (filterOf [1, 2] (fun _ => true)) .del).map (fun p => p.1.map (·.live)) = some [false, true] := by
  decide

/-! ## Witnesses and controls -/

/-- The demo deploy: a record of value 9 is hidden from the caller, the rule refuses a record of value 7, the Hook
refuses one of value 5, a record of value 6 has a cascade past the depth bound; a delete cascades to every record of
value 3 that names it (a `Cascade()` edge); the mask hides nothing; each write has one outbox row, its id. -/
def e0 : Eng ℕ where
  see _ _ r := r.val != 9
  view _ _ r := r
  may _ _ r _ := r.val != 7
  hook _ _ _ r n := if r.val = 5 then none else some n
  casc s i := if (s[i]?.map (·.val)) = some 6 then none
    else some ((List.range s.length).filter fun j => match s[j]? with
      | some r => r.val == 3 && decide (i ∈ r.refs)
      | none => false)
  rows _ x := [x.1]

/-- The filter: a value other than 0 and 3 (a record of value 0 or 3 is never a member). -/
def F0 (r : Rec) : Bool := r.val == 1 || r.val == 2 || r.val == 5 || r.val == 6 || r.val == 7 || r.val == 9

def s0 : St := [⟨true, [], 1⟩, ⟨true, [], 2⟩, ⟨true, [], 0⟩]

/-- Witness (`set_is_each` not vacuous): the delete of records 0 and 1 commits, deletes both, leaves 2, and has the rows
of each per-record delete; a patch of both commits with the same rows. If the rule refuses record 1 (value 7), the Hook
refuses it (5) or its cascade passes the bound (6), the whole is refused, as its per-record write. -/
theorem set_witness :
    members e0 s0 F0 = [0, 1] ∧
    setW e0 s0 F0 .del = some ([⟨false, [], 1⟩, ⟨false, [], 2⟩, ⟨true, [], 0⟩], [0, 1]) ∧
    (one e0 s0 .del 0).map Prod.snd = some [0] ∧ (one e0 s0 .del 1).map Prod.snd = some [1] ∧
    setW e0 s0 F0 (.patch 4) = some ([⟨true, [], 4⟩, ⟨true, [], 4⟩, ⟨true, [], 0⟩], [0, 1]) ∧
    setW e0 [⟨true, [], 1⟩, ⟨true, [], 7⟩] F0 .del = none ∧ one e0 [⟨true, [], 1⟩, ⟨true, [], 7⟩] .del 1 = none ∧
    setW e0 [⟨true, [], 1⟩, ⟨true, [], 5⟩] F0 .del = none ∧ one e0 [⟨true, [], 1⟩, ⟨true, [], 5⟩] .del 1 = none ∧
    setW e0 [⟨true, [], 1⟩, ⟨true, [], 6⟩] F0 .del = none ∧ one e0 [⟨true, [], 1⟩, ⟨true, [], 6⟩] .del 1 = none := by
  decide

theorem set_witness_noInner : NoInner e0 s0 F0 .del ∧ DisjW e0 s0 F0 .del := by
  have hm : members e0 s0 F0 = [0, 1] := by decide
  have h0 : written e0 s0 .del 0 = [0] := by decide
  have h1 : written e0 s0 .del 1 = [1] := by decide
  refine ⟨fun i hi i' hi' x hx j hj hjn r hr hl => ?_, fun i hi i' hi' hii j hj hj' => ?_⟩
  · rw [hm] at hi hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> simp only [h0, h1, List.mem_singleton] at hx hj hjn <;>
      subst hx <;> subst hj <;> simp only [s0, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hr <;> subst hr <;> simp
  · rw [hm] at hi hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> simp_all

/-- Witness (check B after the cascade): record 0 is named by record 2, which its delete cascades to (value 3): the set
commits and deletes 2 with it; named by a live record outside the set and outside the cascade (value 0), the set is
refused (409), as the per-record delete. -/
theorem cascade_witness :
    setW e0 [⟨true, [], 1⟩, ⟨true, [], 2⟩, ⟨true, [0], 3⟩] F0 .del =
      some ([⟨false, [], 1⟩, ⟨false, [], 2⟩, ⟨false, [0], 3⟩], [0, 2, 1]) ∧
    setW e0 [⟨true, [], 1⟩, ⟨true, [], 2⟩, ⟨true, [0], 0⟩] F0 .del = none ∧
    one e0 [⟨true, [], 1⟩, ⟨true, [], 2⟩, ⟨true, [0], 0⟩] .del 0 = none := by
  decide

/-- Witness (`NoInner` is load-bearing; check B is the set's): records 0 and 1 name each other. Each per-record delete
is refused (the other is live and names it), the loop of per-record deletes never deletes either; the set deletes
both in one statement. -/
theorem two_cycle_set_passes :
    one e0 [⟨true, [1], 1⟩, ⟨true, [0], 2⟩] .del 0 = none ∧ one e0 [⟨true, [1], 1⟩, ⟨true, [0], 2⟩] .del 1 = none ∧
    setW e0 [⟨true, [1], 1⟩, ⟨true, [0], 2⟩] F0 .del = some ([⟨false, [1], 1⟩, ⟨false, [0], 2⟩], [0, 1]) := by
  decide

/-- The probe: record 2 names both members, and both members' cascades reach it. -/
def sDup : St := [⟨true, [], 1⟩, ⟨true, [], 2⟩, ⟨true, [0, 1], 3⟩]

/-- Witness and control (`dup_child_one_event`): `NoInner` holds and record 2 is in both members' writes; z0's set
deletes all three with ONE event for record 2; a set that writes each member's writes as they come emits two. -/
theorem dup_child_one_event :
    written e0 sDup .del 0 = [0, 2] ∧ written e0 sDup .del 1 = [1, 2] ∧
    setW e0 sDup F0 .del = some ([⟨false, [], 1⟩, ⟨false, [], 2⟩, ⟨false, [0, 1], 3⟩], [0, 2, 1]) ∧
    (setV { once := false } e0 sDup F0 .del).map Prod.snd = some [0, 2, 1, 2] := by
  decide

theorem dup_child_noInner : NoInner e0 sDup F0 .del := by
  have hm : members e0 sDup F0 = [0, 1] := by decide
  have h0 : written e0 sDup .del 0 = [0, 2] := by decide
  have h1 : written e0 sDup .del 1 = [1, 2] := by decide
  intro i hi i' hi' x hx j hj hjn r hr hl
  rw [hm] at hi hi'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    simp only [h0, h1, List.mem_cons, List.not_mem_nil, or_false] at hx hj hjn <;>
    rcases hj with rfl | rfl
  all_goals (try simp_all)
  all_goals (simp only [sDup, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr; simp)

/-- Control (`filter_only_breaks`): a set write that judges only the filter deletes record 1, which the rule refuses
(value 7) and its per-record delete does not; z0's set write refuses the whole. -/
theorem filter_only_breaks :
    (setV { judge := false } e0 [⟨true, [], 1⟩, ⟨true, [], 7⟩] F0 .del).isSome = true ∧
    one e0 [⟨true, [], 1⟩, ⟨true, [], 7⟩] .del 1 = none ∧ setW e0 [⟨true, [], 1⟩, ⟨true, [], 7⟩] F0 .del = none := by
  decide

/-- Control (`skip_hook_breaks`): a set write that skips the Hook deletes record 1, which the Hook refuses (value 5);
z0's set write refuses the whole. -/
theorem skip_hook_breaks :
    (setV { hook := false } e0 [⟨true, [], 1⟩, ⟨true, [], 5⟩] F0 .del).isSome = true ∧
    one e0 [⟨true, [], 1⟩, ⟨true, [], 5⟩] .del 1 = none ∧ setW e0 [⟨true, [], 1⟩, ⟨true, [], 5⟩] F0 .del = none := by
  decide

/-- Control (`no_rows_breaks`): a set write that drops the outbox rows commits the deletes of records 0 and 1 with no
row, where each per-record delete leaves one. -/
theorem no_rows_breaks :
    (setV { emit := false } e0 s0 F0 .del).map Prod.snd = some [] ∧
    (setW e0 s0 F0 .del).map Prod.snd = some [0, 1] := by
  decide

/-- Control (`hidden_refuses_leaks`): two stores that differ only by a record the caller cannot get (value 9) that
matches the filter. z0's set write answers both alike (it deletes record 0); a set write whose hidden match refuses
the whole commits on one and refuses on the other: the caller learns that a record it cannot get matches its filter. -/
theorem hidden_refuses_leaks :
    (setW e0 [⟨true, [], 1⟩] F0 .del).isSome = true ∧ (setW e0 [⟨true, [], 1⟩, ⟨true, [], 9⟩] F0 .del).isSome = true ∧
    (setV { byList := false } e0 [⟨true, [], 1⟩] F0 .del).isSome = true ∧
    setV { byList := false } e0 [⟨true, [], 1⟩, ⟨true, [], 9⟩] F0 .del = none := by
  decide

/-- The deploy of the masked control: the caller's mask hides the user fields (`val`, a salary). -/
def eM : Eng ℕ := { e0 with view := fun _ _ r => { r with val := 0 } }

/-- The filter "salary above 150". -/
def FM (r : Rec) : Bool := decide (150 < r.val)

/-- Control (`set_filter_raw_breaks`): two stores that differ only in a salary the caller cannot read (200, 100),
on which the caller reads the same. z0's set write (the filter on the masked view) has the same members and the same
answer on both; a set write that filters the raw record patches record 0 in the first and nothing in the second: the
caller learns which salary is above 150. -/
theorem set_filter_raw_breaks :
    readable eM [⟨true, [], 200⟩] 0 = readable eM [⟨true, [], 100⟩] 0 ∧
    members eM [⟨true, [], 200⟩] FM = [] ∧ members eM [⟨true, [], 100⟩] FM = [] ∧
    setW eM [⟨true, [], 200⟩] FM (.patch 1) = some ([⟨true, [], 200⟩], []) ∧
    setW eM [⟨true, [], 100⟩] FM (.patch 1) = some ([⟨true, [], 100⟩], []) ∧
    setV { masked := false } eM [⟨true, [], 200⟩] FM (.patch 1) = some ([⟨true, [], 1⟩], [0]) ∧
    setV { masked := false } eM [⟨true, [], 100⟩] FM (.patch 1) = some ([⟨true, [], 100⟩], []) := by
  decide

/-! ## A private child's cascade: one judgement, one statement

A cascade is judged per row. z0 runs the cascade into a
PRIVATE child (`Private()`: no operation, route or scope; no Hook; policy rows that read the principal and `Outer`,
never a field of the record; no edge names it) as ONE judgement and ONE `UPDATE … SET deleted_at, deleted_by WHERE
<edge> = $id AND deleted_at IS NULL`. `const_set_once` is what makes that the per-row judgement: on such a child the
judgement of every row IS the one judgement (each row's own `one` commits exactly when it holds), and the one statement
leaves the same store and the same outbox rows as the per-row cascade.

Model. The per-row cascade is `setV casV`: its members are the edge's live children (`kids`: the engine reads the edge,
not the caller's list, so a child it cannot get REFUSES, `byList := false` as `handler_set_exact`; the edge column is
read raw, `masked := false`), each judged by `plan` (the get, the Hook, the write rule, its own cascade), check B once.
The one statement is `onceV`: the judgement `j` is a value, read from no record; it is asked only when a live child
exists (`askEmpty := false`; `onceV true` asks it always, the control); the writes are every live child deleted, each
once; no check B; the outbox rows of each write.

Laws.
* `const_set_once`: on a private child (`PrivateKid`: every live child's per-row answer, get, Hook and write rule
  together, is `j`; no cascade below it; no live record other than it names it), the per-row cascade EQUALS the one
  statement (state and outbox rows), each child's own per-record delete commits iff `j`, and the one statement commits
  iff every child's own delete would. Witness `once_witness`; controls `field_rule_once_breaks` (a rule that reads a
  field: the per-row answers differ, and a judgement taken once deletes a refused row), `hook_once_breaks` (a Hook that
  refuses one row), `named_kid_once_breaks` (a record naming a child: the per-row cascade answers 409, the one
  statement leaves a live record naming a deleted one), `judge_empty_breaks` (a judgement asked with no child refuses a
  parent the per-row cascade deletes), `leaf_once_breaks` (a child with a cascade below: the per-row cascade deletes
  the grandchild, the one statement leaves it live), `see_once_breaks` (a get that refuses one child: the per-row
  cascade refuses, the one statement deletes it).
* `privateKid_of_fieldBlind`: `PrivateKid` is DERIVED, not assumed, from what `Private()` makes true (`FieldBlind`: no
  get asked, no Hook, a delete rule that reads the principal and `Outer` only, so it answers one value `g` whatever
  record it is asked about; Go-musts 3 and 4) with no cascade below a child and nothing naming one: then `j` is that
  `g`, the delete rule read with no record. Witness `fieldBlind_eP`.
* The one statement is taken only for a private child: on a child whose rule reads a field or that has a Hook, the
  per-row judgements differ (`field_rule_once_breaks`, `hook_once_breaks`), so every other resource keeps the per-row
  `OpDelete` (Go-must 8).
* What the one statement emits: the rows of its writes, as the per-row cascade (`const_set_once`); with no handler
  covering the private resource (`OutboxRows.rows_of_commit`: a handler with empty `Resources` stops covering it), none.

The world the Go must make true (each a Go test):
1. `Private()` keeps the resource in the catalogue (the permission vocabulary: `Tables.unknown_name_denies` would close
   an unlisted one and make every owner of a row undeletable, 409) and gives it no operation row, no route, no OpenAPI
   path, no MCP tool and no scope (`Scopes.one_op_one_scope` on the routed operations only). Test: the private fixture
   compiles, has no operation and no scope; no route answers its name; the OpenAPI document and the MCP tool list do
   not name it.
2. Assembly refuses a private resource's name in a condition, a flow (a step, a trigger, a read), `?expand=`, an
   approval, `/batch`, a Ref pick and `z0.Exists`, `z0.Any`, `z0.All`. Test: an allow-all policy table, then every
   engine entry walked over the private name: each refused at assembly or with 404, none reads a row.
3. Policy row validation refuses on a private resource any row but `delete`, and any row that reads anything but the
   principal and `Outer`: a field of the record (`record.*`, a field path) and every `Exists`, `Any` or `All`, over ANY
   table. Test: a `get`, a `list`, a field-reading `delete` row and a delete row with `Exists`, `Any` or `All` over
   another table are refused at the write of the row; a principal/`Outer` delete row is accepted. The cascade into a
   private child asks no get of it (the child is the engine's own read, never shown): the per-row answer is the delete
   rule's, one value for every row (`FieldBlind.see`, `FieldBlind.may`; `see_once_breaks`, `field_rule_once_breaks`).
4. A Hook on a private resource is refused at start (`FieldBlind.hook`; `hook_once_breaks`). A `Cascade()` edge or any
   edge targeting a private resource is refused at start (`PrivateKid.unnamed`, `PrivateKid.leaf`;
   `named_kid_once_breaks`, `leaf_once_breaks`). A private resource may declare edges to its parents.
5. The cascade of a parent into a private child, per edge: if a live child exists (`SELECT EXISTS … AND deleted_at
   IS NULL`, or the UPDATE's count in the same transaction before commit), ONE judgement of the child's delete under the
   parent's `Outer`, read with no record; refused: the parent's delete is 409 `referenced` and nothing is written;
   allowed: ONE `UPDATE <child> SET deleted_at = now(), deleted_by = $actor WHERE <edge> = $id AND deleted_at IS NULL`,
   in the parent's transaction, after the parent's own judgement and before its check B.
   With no live child, no judgement is asked (`judge_empty_breaks`). Tests: a parent with 0, 1, 5,000 live children
   commits in one statement each; a refusing child row makes the parent 409 with nothing written; a parent with no
   child commits under a refusing row.
6. The one statement writes no audit row (`contrib/audit`'s `SQL(rs)` skips a resource with no list operation) and no
   outbox row (no handler covers a private resource: a handler with empty `Resources` stops covering it). It bumps no
   `version` of the parent beyond the parent's own delete. Test: 100 module writes and a cascade of 100
   children of a private resource add no row to `audits` or `z0_outbox`.
7. A module's raw SQL on a private table is outside `wrote` (z0vet) and outside `z0.Do`: no event, no version, no
   outbox row per write. `Private()` names no module and no table list: any resource may carry it (which
   identity resources carry it is the module's data: token rows, TOTP, recovery codes, OTP, password). Test (on the core fixture and on identity's token): 100 refreshes add no row to `audits` or `z0_outbox` and do not
   change the parent record's `version`.
8. Every other resource keeps the per-row `OpDelete` cascade (`Reference.cascade_is_chain` C1): the one-statement path
   is taken only for a `Private()` child. Test: a routed child of the same parent is deleted per row, with its audit and
   outbox rows.
9. No restore is ONE core mark, carried by every `Private()` resource and declarable on a
   routed one (identity's session, consent, linked identity, API key, signing key, passkey): the resource has no
   restore operation, so no route, no scope (`Scopes.one_op_one_scope`), no MCP tool, no `/batch` restore and no flow
   step restoring it. It replaces the seven Hooks that refuse `OpRestore` by hand; it is a mark, never a policy row, so
   no admin row can reopen it. A deleted record of a marked resource is then never live again: every command but a
   restore leaves it deleted or erased (`Reference.deleted_stays_deleted`; controls `Tokens.restore_breaks_revocation`,
   `IdentityPredicates.restore_revives`). Test (the walk test of H1): for each marked resource, no restore route, scope
   or tool exists, and under an allow-all policy table every engine entry that could restore it (route, `/batch`, MCP,
   flow, approval) is refused; the seven hand-written refusals are gone (a literal grep).
10. The tables of private resources live in `public` (`migrate.Realm`); a name clash with an app resource fails at
   start (core's duplicate-name refusal). Test: an app declaring a resource named like a module's private one fails at
   start.
11. `z0.Plugin` gains `SQL string`: the module's one SQL file of `CREATE OR REPLACE` (functions and state triggers),
   applied in the migration transaction, ending with a function that returns the file's SHA-256; start refuses on a
   missing function or a mismatch (it replaces identity's 13-flag `probeSQL`, and `contrib/audit` uses
   the same check). The laws that quantify over every writer (`Offboard.raise`, `IdentityPredicates.post_sound`,
   `SigningKeys.inv_step`) hold only while those triggers are in place. Test: a dropped or edited trigger refuses
   start; the fixture's file applies twice with no change.
12. Every raw write that makes a private row live or changes its edge column (an insert; an update of an edge column)
   reads in its own statement that each parent it names is live (`deleted_at IS NULL`, and any liveness the parent's
   resource defines, as `can_act` of a user): it is the engine's check A, so the store keeps `Reference.Inv` and, under
   SERIALIZABLE, the write and the parent's cascade conflict (`Reference.raw_put_preserves`; control
   `Reference.unread_parent_put_breaks`: an insert that does not read the parent, committed after the parent's
   cascade, leaves a live private row naming a deleted parent). A row with no parent edge, or one naming only itself,
   needs no read (`Reference.parentless_put_needs_no_read`). Test, per private table with a parent edge (on the core
   fixture; identity's are P1b 6): the insert and the parent's delete in two transactions, in both orders: after both,
   no live row names a deleted parent, and the insert after the delete is refused.
-/

/-- The cascade's set write over the edge's children: a child the engine cannot get refuses (`byList := false`), the
edge read raw (`masked := false`). -/
def casV : Var := { byList := false, masked := false }

/-- The live records matching the edge filter `F` (the children of the parent the edge names). -/
def kids (s : St) (F : Rec → Bool) : List ℕ :=
  (List.range s.length).filter fun i => match s[i]? with
    | some r => r.live && F r
    | none => false

/-- The one statement: one judgement `j`, read from no record, asked only when a live child exists (`askEmpty =
false`; true: the control, asked always); every live child deleted once; no check B; the rows of each write. -/
def onceV (askEmpty : Bool) (e : Eng M) (j : Bool) (s : St) (F : Rec → Bool) : Option (St × List M) :=
  if (!askEmpty && ((kids s F).filterMap (kid s)).isEmpty) || j then
    some (applyW s ((kids s F).filterMap (kid s)), ((kids s F).filterMap (kid s)).flatMap (e.rows s))
  else none

/-- z0's one statement. -/
def onceW (e : Eng M) (j : Bool) (s : St) (F : Rec → Bool) : Option (St × List M) := onceV false e j s F

/-- A private child on the snapshot: every live child's per-row answer (the get the per-row engine asks, the Hook not
refusing, the write rule on the record deleted) is the one value `j`; no cascade below a child; no live record other
than a child names it. On a private child the engine asks no get (it has no get rows, Go-must 3): its `see` is TRUE
and `j` is the delete rule's answer under `Outer`. -/
structure PrivateKid (e : Eng M) (s : St) (F : Rec → Bool) (j : Bool) : Prop where
  judge : ∀ i ∈ kids s F, ∀ r, s[i]? = some r →
    (e.see s i r && (e.hook s i .del r (dead r)).isSome && e.may s i r (dead r)) = j
  leaf : ∀ i ∈ kids s F, e.casc s i = some []
  unnamed : ∀ i ∈ kids s F, ∀ k r, s[k]? = some r → r.live = true → k ≠ i → i ∉ r.refs

/-- What `Private()` makes true of the engine on the snapshot (P1a Go-musts 3 and 4): no get is asked of a child (`see`
true on every record), no Hook (it answers every delete), and a delete rule that reads the principal and `Outer` only,
so its answer `g` is one value whatever record it is asked about: the rule read with no record. -/
structure FieldBlind (e : Eng M) (s : St) (g : Bool) : Prop where
  see : ∀ i r, e.see s i r = true
  hook : ∀ i r, (e.hook s i .del r (dead r)).isSome = true
  may : ∀ i r, e.may s i r (dead r) = g

/-- `PrivateKid` derived: on a field-blind engine, with no cascade below a child and nothing naming one,
every live child's own answer is the one value `g`. -/
theorem privateKid_of_fieldBlind {e : Eng M} {s : St} {F : Rec → Bool} {g : Bool} (h : FieldBlind e s g)
    (hleaf : ∀ i ∈ kids s F, e.casc s i = some [])
    (hun : ∀ i ∈ kids s F, ∀ k r, s[k]? = some r → r.live = true → k ≠ i → i ∉ r.refs) : PrivateKid e s F g :=
  ⟨fun i _ r _ => by simp [h.see i r, h.hook i r, h.may i r], hleaf, hun⟩

theorem members_casV (e : Eng M) (s : St) (F : Rec → Bool) : membersV casV e s F = kids s F := by
  unfold membersV kids
  apply List.filter_congr
  intro i _
  cases s[i]? <;> simp [casV]

theorem mem_kids {s : St} {F : Rec → Bool} {i : ℕ} :
    i ∈ kids s F ↔ ∃ r, s[i]? = some r ∧ r.live = true ∧ F r = true := by
  unfold kids
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    rw [List.getElem?_eq_getElem hi] at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ⟨_, rfl, h⟩
  · rintro ⟨r, hr, hl, hf⟩
    refine ⟨(List.getElem?_eq_some_iff.1 hr).1, ?_⟩
    rw [hr]; simp [hl, hf]

/-- A child's per-row delete on a private child: its one write when `j`, a refusal otherwise. -/
theorem plan_privateKid {e : Eng M} {s : St} {F : Rec → Bool} {j : Bool} (h : PrivateKid e s F j) {i : ℕ}
    (hi : i ∈ kids s F) {r : Rec} (hr : s[i]? = some r) :
    plan e s .del i = if j then some [(i, r, dead r)] else none := by
  have hl : r.live = true := by
    obtain ⟨r', hr', hl', -⟩ := mem_kids.1 hi; rw [hr] at hr'; cases hr'; exact hl'
  have hj := h.judge i hi r hr
  have hc := h.leaf i hi
  unfold plan planV
  simp only [hr, hl, Bool.not_true, Bool.false_or, Bool.true_and, ite_true, made]
  cases hs : e.see s i r
  · simp only [hs, Bool.false_and] at hj; subst hj; simp
  · simp only [hs, Bool.true_and] at hj ⊢
    cases hh : e.hook s i .del r (dead r) with
    | none => simp only [hh, Option.isSome_none, Bool.false_and] at hj; subst hj; simp
    | some n =>
      simp only [hh, Option.isSome_some, Bool.true_and] at hj
      simp only [final, hc, List.filterMap_nil, Option.map_some]
      subst hj
      cases e.may s i r (dead r) <;> simp

theorem mapM_eq_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_eq_map f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem uniq_of_nodup : ∀ l : List Wr, (l.map (·.1)).Nodup → uniq l = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [uniq_cons, uniq_of_nodup l h.2]
    congr 1
    apply List.filter_eq_self.2
    intro y hy
    have : y.1 ≠ x.1 := fun e => h.1 (e ▸ List.mem_map_of_mem hy)
    simpa using this

theorem kid_fst (s : St) : ∀ l : List ℕ, (l.filterMap (kid s)).map (·.1) = l.filter (fun k => (s[k]?).isSome)
  | [] => rfl
  | k :: l => by
    rw [List.filterMap_cons, List.filter_cons]
    cases hk : s[k]? with
    | none => simp only [kid, hk, Option.map_none, Option.isSome_none]; exact kid_fst s l
    | some rk => simp only [kid, hk, Option.map_some, Option.isSome_some, if_true, List.map_cons]; rw [kid_fst s l]

theorem kid_good {s : St} {l : List ℕ} : ∀ x ∈ l.filterMap (kid s), s[x.1]? = some x.2.1 ∧ x.2.2 = dead x.2.1 ∧ x.1 ∈ l := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := List.mem_filterMap.1 hx
  simp only [kid, Option.map_eq_some_iff] at hx
  obtain ⟨rk, hrk, rfl⟩ := hx
  exact ⟨hrk, rfl, hk⟩

theorem flatten_kid (s : St) : ∀ l : List ℕ,
    (l.map fun i => ((kid s i).map fun x => [x]).getD []).flatten = l.filterMap (kid s)
  | [] => rfl
  | k :: l => by
    rw [List.map_cons, List.flatten_cons, List.filterMap_cons, flatten_kid s l]
    cases kid s k <;> rfl

/-- **const_set_once** ("judged per row"). On a private child (`PrivateKid`: every live
child's own answer to its delete, the get rule, the Hook and the write rule together, is the one value `j`; no cascade
below a child; nothing else names a child), the per-row cascade into the edge's children, each child judged by its own
`plan` and check B, EQUALS the one statement that asks `j` once (when a child exists) and writes every live child
deleted: the same store and the same outbox rows. Each child's own per-record delete commits iff `j`: the one
judgement is every row's judgement. And the one statement commits iff every child's own delete would. -/
theorem const_set_once (e : Eng M) (s : St) (F : Rec → Bool) (j : Bool) (h : PrivateKid e s F j) :
    setV casV e s F .del = onceW e j s F ∧
    (∀ i ∈ kids s F, (one e s .del i).isSome = j) ∧
    ((onceW e j s F).isSome = true ↔ ∀ i ∈ kids s F, (one e s .del i).isSome = true) := by
  set ws := (kids s F).filterMap (kid s) with hws
  have hgood := kid_good (s := s) (l := kids s F)
  have hnd : (ws.map (·.1)).Nodup := by
    rw [hws, kid_fst]; exact (List.nodup_range.filter _).filter _
  have hlen : ∀ i ∈ kids s F, ∃ r, s[i]? = some r := fun i hi => by
    obtain ⟨r, hr, -⟩ := mem_kids.1 hi; exact ⟨r, hr⟩
  have hemp : ws.isEmpty = (kids s F).isEmpty := by
    cases hk : kids s F with
    | nil => simp [hws, hk]
    | cons i l =>
      obtain ⟨r, hr⟩ := hlen i (by rw [hk]; exact List.mem_cons_self ..)
      simp [hws, hk, List.filterMap_cons, kid, hr]
  -- check B of the one statement passes: nothing outside a child names it
  have hcb : checkB (applyW s ws) ws = true := by
    rw [checkB_del (fun x hx => ⟨(hgood x hx).1, (hgood x hx).2.1⟩)]
    intro x hx _ k r hk hl hkn
    have hxk : k ≠ x.1 := fun e => hkn (e ▸ List.mem_map_of_mem hx)
    exact h.unnamed x.1 (hgood x hx).2.2 k r hk hl hxk
  -- each child's own delete
  have hone : ∀ i ∈ kids s F, (one e s .del i).isSome = j := by
    intro i hi
    obtain ⟨r, hr⟩ := hlen i hi
    unfold one
    rw [plan_privateKid h hi hr]
    cases j
    · rfl
    · have hu : uniq [(i, r, dead r)] = [(i, r, dead r)] := rfl
      have hc1 : checkB (applyW s [(i, r, dead r)]) [(i, r, dead r)] = true := by
        rw [checkB_del (fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨hr, rfl⟩)]
        intro x hx _ k rk hk hl hkn
        obtain rfl := List.mem_singleton.1 hx
        exact h.unnamed i hi k rk hk hl (fun e => hkn (by simp [e]))
      simp [hu, hc1]
  have hset : setV casV e s F .del = onceW e j s F := by
    unfold setV onceW onceV
    rw [members_casV]
    cases j
    · by_cases hk : kids s F = []
      · rw [hk]; simp [uniq, checkB, applyW]
      · obtain ⟨i, l, hil⟩ := List.exists_cons_of_ne_nil hk
        have hi : i ∈ kids s F := by rw [hil]; exact List.mem_cons_self ..
        obtain ⟨r, hr⟩ := hlen i hi
        have hp := plan_privateKid h hi hr
        have hne : ((kids s F).filterMap (kid s)).isEmpty = false := by rw [← hws, hemp, hil]; rfl
        have hm : (kids s F).mapM (planV casV e s .del) = none := by
          rw [hil, List.mapM_cons]; change (plan e s .del i).bind _ = none; rw [hp]; rfl
        rw [hm, hne]; rfl
    · have hm : (kids s F).mapM (planV casV e s .del) =
          some ((kids s F).map fun i => ((kid s i).map fun x => [x]).getD []) := by
        apply mapM_eq_map
        intro i hi
        obtain ⟨r, hr⟩ := hlen i hi
        change plan e s .del i = _
        rw [plan_privateKid h hi hr]
        simp [kid, hr]
      rw [hm]
      simp only [flatten_kid, ← hws, uniq_of_nodup ws hnd, ite_true, Bool.or_true]
      simp [casV, hcb]
  refine ⟨hset, hone, ?_⟩
  constructor
  · intro hs i hi
    rw [hone i hi]
    unfold onceW onceV at hs
    cases j
    · rw [← hws, hemp] at hs
      have : kids s F = [] := by
        cases hk : kids s F with
        | nil => rfl
        | cons a l => rw [hk] at hs; simp at hs
      rw [this] at hi; cases hi
    · rfl
  · intro hall
    unfold onceW onceV
    cases hk : kids s F with
    | nil => simp [hk]
    | cons i l =>
      have := hall i (by rw [hk]; exact List.mem_cons_self ..)
      rw [hone i (by rw [hk]; exact List.mem_cons_self ..)] at this
      simp [this]

/-! ### Witnesses and controls of the one statement -/

/-- A private child's engine: no get asked, no Hook, a delete rule answering one value `j`, no cascade below, one
outbox row per write. -/
def eP (j : Bool) : Eng ℕ where
  see _ _ _ := true
  view _ _ r := r
  may _ _ _ _ := j
  hook _ _ _ _ n := some n
  casc _ _ := some []
  rows _ x := [x.1]

/-- Witness (`FieldBlind` satisfiable, both ways): `eP j` is field-blind with `g = j` on every store. -/
theorem fieldBlind_eP (j : Bool) (s : St) : FieldBlind (eP j) s j :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The parent is record 2; records 0 and 1 are its children (they name it), record 3 a child of another parent. -/
def sP : St := [⟨true, [2], 1⟩, ⟨true, [2], 1⟩, ⟨true, [], 0⟩, ⟨true, [4], 1⟩]

/-- The edge filter: the record names the parent 2. -/
def FP (r : Rec) : Bool := decide (2 ∈ r.refs)

theorem privateKid_sP (j : Bool) : PrivateKid (eP j) sP FP j := by
  have hk : kids sP FP = [0, 1] := by decide
  refine privateKid_of_fieldBlind (fieldBlind_eP j sP) (fun _ _ => rfl) (fun i hi k r hk' hl hne => ?_)
  rw [hk] at hi
  have hi' : i = 0 ∨ i = 1 := by simpa using hi
  match k, hk' with
  | 0, hk' => cases hk'; rcases hi' with rfl | rfl <;> simp
  | 1, hk' => cases hk'; rcases hi' with rfl | rfl <;> simp
  | 2, hk' => cases hk'; simp
  | 3, hk' => cases hk'; rcases hi' with rfl | rfl <;> simp
  | k + 4, hk' => cases hk'

/-- Witness (`const_set_once` not vacuous): its hypothesis holds of `sP`; the cascade of parent 2 deletes children 0
and 1 in one statement, with their two outbox rows, and leaves 2 and 3; with the one judgement refusing, the parent is
refused (409), as each child's own delete; a parent with no child commits under a refusing judgement. -/
theorem once_witness :
    kids sP FP = [0, 1] ∧
    onceW (eP true) true sP FP =
      some ([⟨false, [2], 1⟩, ⟨false, [2], 1⟩, ⟨true, [], 0⟩, ⟨true, [4], 1⟩], [0, 1]) ∧
    setV casV (eP true) sP FP .del = onceW (eP true) true sP FP ∧
    onceW (eP false) false sP FP = none ∧ setV casV (eP false) sP FP .del = none ∧
    one (eP false) sP .del 0 = none ∧
    onceW (eP false) false sP (fun r => decide (9 ∈ r.refs)) = some (sP, []) ∧
    setV casV (eP false) sP (fun r => decide (9 ∈ r.refs)) .del = some (sP, []) := by
  decide

/-- A rule that reads a field: the delete of a record of value 7 is refused. -/
def eF : Eng ℕ := { eP true with may := fun _ _ r _ => r.val != 7 }

/-- A Hook that refuses a record of value 7. -/
def eH : Eng ℕ := { eP true with hook := fun _ _ _ r n => if r.val = 7 then none else some n }

/-- Parent 2's children: 0 (value 1) and 1 (value 7). -/
def sF : St := [⟨true, [2], 1⟩, ⟨true, [2], 7⟩, ⟨true, [], 0⟩]

/-- Control (`field_rule_once_breaks`): a rule that reads a field. The children's own answers differ (0 allowed, 1
refused), so no one value is every row's judgement; the per-row cascade refuses the parent; a judgement taken once
(on the first child, or on no record by a rule that answers yes there) deletes child 1, whose own delete is refused. -/
theorem field_rule_once_breaks :
    (one eF sF .del 0).isSome = true ∧ one eF sF .del 1 = none ∧
    setV casV eF sF FP .del = none ∧
    onceW eF true sF FP = some ([⟨false, [2], 1⟩, ⟨false, [2], 7⟩, ⟨true, [], 0⟩], [0, 1]) := by
  decide

/-- Control (`hook_once_breaks`): a Hook that refuses child 1. The per-row cascade refuses the parent; the one
statement deletes child 1. -/
theorem hook_once_breaks :
    (one eH sF .del 0).isSome = true ∧ one eH sF .del 1 = none ∧
    setV casV eH sF FP .del = none ∧ (onceW eH true sF FP).isSome = true := by
  decide

/-- A get that refuses a record of value 7 (a get rule reading a field). -/
def eS : Eng ℕ := { eP true with see := fun _ _ r => r.val != 7 }

/-- Control (`see_once_breaks`, the `see` part of `PrivateKid.judge` and `FieldBlind.see`): a get asked of the
children that refuses child 1. The per-row cascade refuses the parent (the edge's child it cannot get refuses, 409);
the one statement deletes child 1. -/
theorem see_once_breaks :
    (one eS sF .del 0).isSome = true ∧ one eS sF .del 1 = none ∧
    setV casV eS sF FP .del = none ∧ (onceW eS true sF FP).isSome = true := by
  decide

/-- A child with a cascade below it: child 0's delete also deletes record 3. -/
def eC : Eng ℕ := { eP true with casc := fun _ i => if i = 0 then some [3] else some [] }

/-- Control (`leaf_once_breaks`, `PrivateKid.leaf`): child 0 has a cascade below it (record 3, which names nothing, so
`unnamed` still holds). The per-row cascade commits and deletes record 3 with child 0; the one statement leaves record
3 live. -/
theorem leaf_once_breaks :
    (setV casV eC sP FP .del).map (fun p => p.1[3]?.map (·.live)) = some (some false) ∧
    (onceW eC true sP FP).map (fun p => p.1[3]?.map (·.live)) = some (some true) := by
  decide

/-- Control (`named_kid_once_breaks`): record 3 is live and names child 0 (an edge to a private resource). The per-row
cascade refuses the parent (check B, 409); the one statement deletes child 0 and leaves record 3, live, naming it. -/
theorem named_kid_once_breaks :
    setV casV (eP true) [⟨true, [2], 1⟩, ⟨true, [2], 1⟩, ⟨true, [], 0⟩, ⟨true, [0], 5⟩] FP .del = none ∧
    (onceW (eP true) true [⟨true, [2], 1⟩, ⟨true, [2], 1⟩, ⟨true, [], 0⟩, ⟨true, [0], 5⟩] FP).map
      (fun p => (p.1[0]?.map (·.live), p.1[3]?.map (·.live))) = some (some false, some true) := by
  decide

/-- Control (`judge_empty_breaks`): a parent with no live child under a refusing judgement. The per-row cascade judges
nothing and commits; a one statement that asks the judgement with no child refuses the parent (409). -/
theorem judge_empty_breaks :
    (setV casV (eP false) sP (fun r => decide (9 ∈ r.refs)) .del).isSome = true ∧
    onceV true (eP false) false sP (fun r => decide (9 ∈ r.refs)) = none := by
  decide

end Z0laws.SetWrite

import Z0laws.Cond3

/-!
# Mask: the field mask on reads; every read path sees only the masked record

The rule, on a read: the `fields` output of the winning allow rows is what
the caller sees of that record; every other field is ABSENT from the body; every read path reads a masked field as
empty: a filter compares it with empty, a sort orders it as empty, a cursor is built from the masked value, an
`expand` of a masked edge gives nothing (SQL `CASE WHEN <row> THEN col END`).

Model. Records are `Cond3.Rec`. The caller's mask `mk` gives, for a record, `none` when its table refuses it, else the
fields it shows (`vis`); `mk` is ANY function of the record (the laws hold for every table; `tableMask` is the one a
`Cond3` table gives). `maskR vis r` empties every field outside `vis`; `mv mk r` is the masked view, the body of a get.
A store is a list (a record's id is its position). The read paths: `get`; `page` (a list: the records the table admits,
those whose filter `w` is TRUE on the masked record, sorted by field `f` with empty first and ties by id, after the
cursor `cur`, at most `n`; with the next cursor, built from the last item); `expand` (the target of edge field `e`, read
as a get of the target store under ITS table). `page'` takes the record each of filter, sort and cursor reads; z0's
`page` reads the masked record in all three; each control reads the raw record in one.

Laws.
* `mask_noninterference`: two stores that differ only in masked values (`DiffMasked`: same length, and at every id the
  table admits the same and shows the same fields, with the same values) give the same answer to every get, every
  list (any filter, sort, cursor, page size, next cursor included) and every expand (the target stores alike). The
  answers are defined over the views (`views`), so the proof is by construction; its content is the definition, and
  the controls show that the construction is the rule.
* `list_is_get` (under the mask): every item of a page is the get of its id and passes the filter on the masked record;
  every record whose get passes the filter and comes after the cursor is in the page of size `s.length`.
* `mask_admits_list_is_get`: for a `Cond3` table, the records the mask admits are exactly the rows of the SQL "the
  result is allow" (`Cond3.list_is_get`), in order.
Non-vacuity: `mask_witness` (the masked salary is read as empty by get, a masked edge expands to nothing, and two stores
with different salaries are `DiffMasked`).
Controls: `filter_raw_breaks` (a filter on the stored value lists the record in one store and not the other: a probe by
filter learns the salary), `sort_raw_breaks` (the order tells which salary is larger), `cursor_raw_breaks` (the next
cursor carries the salary).

What it does NOT say: which fields a table shows (`Cond3`'s `fields` output; a winning row that sets no `fields` shows
every field: the Go's reading of the table, not modelled); that the mask itself does not depend on the masked values (a
table whose rows read a field they hide tells something of it by what it shows: the table author's choice; the
hypothesis of the law asks the mask to agree); the count and the links of a list; `_controls` (unchanged); writes
(the `fields` output on writes: a write that changes a field outside it is 403, not here).

The world the Go must make true: one mask for every read path; SQL projects `CASE WHEN <the rows that show f> THEN f END`
BEFORE the filter, the sort and the cursor are applied; a filter is judged on the masked record, so a comparison with
an empty field is not TRUE (the record is not listed), and a filter that is TRUE on an empty field (is null, the `_ne`
of a value) lists every record that hides the field; the sort puts empty first (the order `okey`) and breaks ties by
id; the cursor is built from the masked values of the last item; an `expand` resolves the edge from the masked record
and reads the target through its own table; a masked field is absent from the body.
-/

namespace Z0laws.Mask

open Z0laws.Cond3

variable {F R : Type}

/-- Every field outside `vis` read as empty. -/
def maskR (vis : F → Bool) (r : Rec F) : Rec F :=
  ⟨fun f => if vis f then r.v f else none, fun f => if vis f then r.s f else none⟩

/-- The masked view: `none` if the table refuses the record, else the record masked. -/
def mv (mk : Rec F → Option (F → Bool)) (r : Rec F) : Option (Rec F) := (mk r).map (maskR · r)

/-- The views of a store. -/
def views (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) : List (Option (Rec F)) := s.map (mv mk)

/-- A get of id `i`. -/
def get (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (i : ℕ) : Option (Rec F) := (s[i]?).bind (mv mk)

/-- A filter reads no store: its aggregates see none. -/
def nodb : DB F R := fun _ => []
def pass (w : Cond F R) (m : Rec F) : Bool := evC [] nodb m m w == some true

/-- The sort order of a value: empty first, then by value. -/
def okey : Option ℚ → Option ℚ → Bool
  | none, some _ => true
  | some a, some b => decide (a < b)
  | _, _ => false

/-- The order of a sort key (value, id). -/
def klt (a b : Option ℚ × ℕ) : Bool := okey a.1 b.1 || (a.1 == b.1 && decide (a.2 < b.2))

/-- The admitted records with their ids, as masked views. -/
def items (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) : List (ℕ × Rec F) :=
  (List.range s.length).filterMap fun i => (get mk s i).map (i, ·)

/-- A list whose filter, sort and cursor read `rf`, `rs`, `rc` of an item (its id and masked view). -/
def page' (rf rs rc : ℕ → Rec F → Rec F) (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (w : Cond F R) (f : F)
    (cur : Option (Option ℚ × ℕ)) (n : ℕ) : List (ℕ × Rec F) × Option (Option ℚ × ℕ) :=
  let kS : ℕ × Rec F → Option ℚ × ℕ := fun p => ((rs p.1 p.2).v f, p.1)
  let xs := ((items mk s).filter fun p => pass w (rf p.1 p.2) && cur.all fun c => klt c (kS p)).insertionSort
    fun p q => klt (kS q) (kS p) = false
  (xs.take n, (xs.take n).getLast?.map fun p => ((rc p.1 p.2).v f, p.1))

/-- z0's list: filter, sort and cursor read the masked record. -/
def page (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (w : Cond F R) (f : F) (cur : Option (Option ℚ × ℕ))
    (n : ℕ) : List (ℕ × Rec F) × Option (Option ℚ × ℕ) :=
  page' (fun _ m => m) (fun _ m => m) (fun _ m => m) mk s w f cur n

def idOf (q : ℚ) : ℕ := q.floor.toNat

/-- `?expand=e` on record `i`: the edge read from the masked record, the target read as a get under its own table. -/
def expand (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (mkT : Rec F → Option (F → Bool)) (t : List (Rec F))
    (e : F) (i : ℕ) : Option (Rec F) :=
  (get mk s i).bind fun m => (m.v e).bind fun q => get mkT t (idOf q)

/-- Two stores differ only in masked values: same length, and at every id the table admits the same and shows the
same fields, with the same values. -/
def DiffMasked (mk : Rec F → Option (F → Bool)) (s s' : List (Rec F)) : Prop :=
  s.length = s'.length ∧ ∀ (i : ℕ) (r r' : Rec F), s[i]? = some r → s'[i]? = some r' →
    mk r = mk r' ∧ ∀ vis, mk r = some vis → ∀ f, vis f = true → r.v f = r'.v f ∧ r.s f = r'.s f

lemma get_views (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (i : ℕ) :
    get mk s i = ((views mk s)[i]?).join := by
  simp [get, views, List.getElem?_map]
  cases s[i]? <;> rfl

lemma items_views (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) :
    items mk s = (List.range (views mk s).length).filterMap fun i => (((views mk s)[i]?).join).map (i, ·) := by
  simp only [items, get_views]
  simp [views]

theorem views_of_diff (mk : Rec F → Option (F → Bool)) (s s' : List (Rec F)) (h : DiffMasked mk s s') :
    views mk s = views mk s' := by
  obtain ⟨hl, hd⟩ := h
  apply List.ext_getElem?
  intro i
  simp only [views, List.getElem?_map]
  rcases h1 : s[i]? with _ | r <;> rcases h2 : s'[i]? with _ | r'
  · rfl
  · rw [List.getElem?_eq_none_iff] at h1
    have := (List.getElem?_eq_some_iff.1 h2).1; omega
  · rw [List.getElem?_eq_none_iff] at h2
    have := (List.getElem?_eq_some_iff.1 h1).1; omega
  · obtain ⟨hm, hv⟩ := hd i r r' h1 h2
    simp only [Option.map_some, mv, ← hm]
    rcases hk : mk r with _ | vis
    · rfl
    · simp only [Option.map_some, maskR]
      simp only [Option.some.injEq, Rec.mk.injEq]
      constructor <;> funext f <;> by_cases hf : vis f = true
      · simp [hf, (hv vis hk f hf).1]
      · simp [hf]
      · simp [hf, (hv vis hk f hf).2]
      · simp [hf]

/-- Rule: "a get, a list (filter, sort, cursor, page, next cursor) and an expand depend only on the masked records":
two stores that differ only in masked values, and two target stores alike, give the same answers. -/
theorem mask_noninterference (mk mkT : Rec F → Option (F → Bool)) (s s' t t' : List (Rec F))
    (hs : DiffMasked mk s s') (ht : DiffMasked mkT t t') :
    (∀ i, get mk s i = get mk s' i) ∧
    (∀ (w : Cond F R) (f : F) (cur : Option (Option ℚ × ℕ)) (n : ℕ), page mk s w f cur n = page mk s' w f cur n) ∧
    (∀ e i, expand mk s mkT t e i = expand mk s' mkT t' e i) := by
  have vs := views_of_diff mk s s' hs
  have vt := views_of_diff mkT t t' ht
  have g : ∀ i, get mk s i = get mk s' i := fun i => by rw [get_views, get_views, vs]
  have gt : ∀ i, get mkT t i = get mkT t' i := fun i => by rw [get_views, get_views, vt]
  refine ⟨g, fun w f cur n => ?_, fun e i => ?_⟩
  · simp only [page, page', items_views, vs]
  · simp only [expand, g, gt]

/-- Rule (`list_is_get` under the mask): every item of a page is the get of its id and passes the filter on the
masked record; every record whose get passes the filter and comes after the cursor is in the page of size
`s.length`. -/
theorem list_is_get (mk : Rec F → Option (F → Bool)) (s : List (Rec F)) (w : Cond F R) (f : F)
    (cur : Option (Option ℚ × ℕ)) (n : ℕ) :
    (∀ p ∈ (page mk s w f cur n).1, get mk s p.1 = some p.2 ∧ pass w p.2 = true) ∧
    (∀ i m, get mk s i = some m → pass w m = true → (cur.all fun c => klt c (m.v f, i)) = true →
      (i, m) ∈ (page mk s w f cur s.length).1) := by
  have mem_items : ∀ i m, (i, m) ∈ items mk s ↔ get mk s i = some m := by
    intro i m
    simp only [items, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨j, -, m', h, rfl, rfl⟩; exact h
    · intro h
      refine ⟨i, ?_, m, h, rfl, rfl⟩
      by_contra hl
      simp [get, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
  refine ⟨fun p hp => ?_, fun i m hg hw hc => ?_⟩
  · simp only [page, page'] at hp
    have hp' := List.mem_of_mem_take hp
    rw [(List.perm_insertionSort _ _).mem_iff, List.mem_filter] at hp'
    obtain ⟨hi, hpw⟩ := hp'
    simp only [Bool.and_eq_true] at hpw
    exact ⟨(mem_items p.1 p.2).1 hi, hpw.1⟩
  · simp only [page, page']
    have hlen : (((items mk s).filter fun p => pass w p.2 && cur.all fun c => klt c (p.2.v f, p.1)).insertionSort
        fun p q => klt (q.2.v f, q.1) (p.2.v f, p.1) = false).length ≤ s.length := by
      rw [List.length_insertionSort]
      refine le_trans (List.length_filter_le _ _) ?_
      simpa [items] using List.length_filterMap_le _ (List.range s.length)
    rw [List.take_of_length_le hlen, (List.perm_insertionSort _ _).mem_iff, List.mem_filter]
    exact ⟨(mem_items i m).2 hg, by simp [hw, hc]⟩

/-- The mask a `Cond3` table gives: admitted when the table's result is allow; `vis` the fields it shows. -/
def tableMask (t : Table F R) (db : DB F R) (vis : Rec F → F → Bool) (r : Rec F) : Option (F → Bool) :=
  if (judge t db r).map Prod.fst == some allow then some (vis r) else none

/-- Rule: "the records the mask admits are the rows of the SQL `the result is allow`, in order" (`Cond3.list_is_get`). -/
theorem mask_admits_list_is_get (t : Table F R) (db : DB F R) (vis : Rec F → F → Bool) (res : R) :
    (db res).filter (fun r => (tableMask t db vis r).isSome) = sqlRows (tableIs t allow) db (db res) := by
  rw [Cond3.list_is_get]
  congr 1; funext r
  unfold tableMask
  split_ifs with h <;> simp_all

/-! ## Witness and controls: a salary the caller does not see -/

inductive MF | name | salary | boss
  deriving DecidableEq

def emp (n s : ℚ) : Rec MF := ⟨fun | .name => some n | .salary => some s | .boss => some 0, fun _ => none⟩

/-- Every record admitted, only `name` shown. -/
def mk0 : Rec MF → Option (MF → Bool) := fun _ => some fun f => f == .name

def sA : List (Rec MF) := [emp 1 100]
def sB : List (Rec MF) := [emp 1 200]

/-- Non-vacuity: get shows the name and reads the salary as empty; the hidden edge `boss` expands to nothing though it
is stored; `sA` and `sB` hold different salaries and differ only in masked values. -/
theorem mask_witness :
    (get mk0 sA 0).bind (·.v .name) = some 1 ∧ (get mk0 sA 0).bind (·.v .salary) = none ∧
    (sA[0]?).bind (·.v .boss) = some 0 ∧ expand mk0 sA mk0 sA .boss 0 = none ∧
    (sA[0]?).bind (·.v .salary) ≠ (sB[0]?).bind (·.v .salary) ∧ DiffMasked mk0 sA sB := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [sA, sB, emp], rfl, ?_⟩
  intro i r r' h1 h2
  rcases i with _ | i
  · simp only [sA, sB, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    refine ⟨rfl, fun vis hv f hf => ?_⟩
    simp only [mk0, Option.some.injEq] at hv
    subst hv
    cases f <;> simp_all [emp]
  · simp [sA] at h1

/-- The stored record of an item. -/
def raw (s : List (Rec MF)) : ℕ → Rec MF → Rec MF := fun i m => (s[i]?).getD m
def idR : ℕ → Rec MF → Rec MF := fun _ m => m

/-- `salary gt 150`. -/
def rich : Cond MF Unit := .cmp .lt (.lit 150) (.col .salary)

/-- Control (filter): "a filter on the stored value": `salary gt 150` lists the employee in `sB`, not in `sA`; z0's
filter compares the masked (empty) salary and lists it in neither. -/
theorem filter_raw_breaks :
    (page' (raw sA) idR idR mk0 sA rich .salary none 10).1.length = 0 ∧
    (page' (raw sB) idR idR mk0 sB rich .salary none 10).1.length = 1 ∧
    (page mk0 sA rich .salary none 10).1.length = 0 ∧ (page mk0 sB rich .salary none 10).1.length = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

def sC : List (Rec MF) := [emp 1 100, emp 2 200]
def sD : List (Rec MF) := [emp 1 200, emp 2 100]
def anyRow : Cond MF Unit := .all []

/-- Control (sort): "a sort on the stored value": sorted by salary, `sC` lists ids 0 then 1 and `sD` 1 then 0, so the
order tells whose salary is larger; z0 sorts the masked (empty) salaries by id in both. -/
theorem sort_raw_breaks :
    ((page' idR (raw sC) idR mk0 sC anyRow .salary none 10).1.map (·.1)) = [0, 1] ∧
    ((page' idR (raw sD) idR mk0 sD anyRow .salary none 10).1.map (·.1)) = [1, 0] ∧
    ((page mk0 sC anyRow .salary none 10).1.map (·.1)) = [0, 1] ∧
    ((page mk0 sD anyRow .salary none 10).1.map (·.1)) = [0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Control (cursor): "a cursor built from the stored value": the next cursor of a page sorted by salary carries 100 in
`sA` and 200 in `sB`; z0's carries the masked (empty) value in both. -/
theorem cursor_raw_breaks :
    (page' idR idR (raw sA) mk0 sA anyRow .salary none 1).2 = some (some 100, 0) ∧
    (page' idR idR (raw sB) mk0 sB anyRow .salary none 1).2 = some (some 200, 0) ∧
    (page mk0 sA anyRow .salary none 1).2 = some (none, 0) ∧ (page mk0 sB anyRow .salary none 1).2 = some (none, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.Mask

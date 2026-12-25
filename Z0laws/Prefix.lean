import Mathlib.Tactic

/-!
# Prefix: `?f_prefix=p`, a search by the first letters of a text field, under the read rows and the mask (lane B C7)

Source: the hub's `tools/briefs/plan-ui.md` C7 (a picker for a `Ref` field finds a record by the first letters of its
title; `HANDOFF-ui-c3-1.md`: z0 has no such search, `_prefix` is a reserved name with no behaviour); z0's
`docs/policy.md` "The fields a read shows" (a hidden field reads as empty wherever a client names it: a filter on it
matches no record that hides it; a cursor never holds a hidden value); `Z0laws.Mask` (the mask on every read path).

Model. A record is `Row`: its text fields (`t f`: `none` is NULL). The caller's read `mk` gives, for a stored record,
`none` when the caller may not list it (its read rows refuse it, or its scope does not reach the resource: both fold
into `mk`), else the fields it shows (`vis`); `mk` is ANY function of the record. `maskT vis r` empties every field
outside `vis`; `get` is the masked view (a store is a list, a record's id is its position). The list (`page`): the
admitted records as masked views, those the prefix selects (`sel`) and that come after the cursor (`after`), in the
order `kI` (the sort key `key` of the MASKED view, any linear order `K`, then the id: ties broken by id, so the order
is strict), at most `n`, with the next cursor (the order key of the last item). `plain` is the same person's list with
no prefix. The matching is ABSTRACT: `fold : Text → Text` is any function, applied to the prefix and to the value
(case and accent folding is a Go decision); `starts fold p v`: the value is not NULL and `fold p` is a prefix of
`fold v`. A NULL value (also a value hidden by the mask) starts with nothing; an empty string is folded like any value. The prefix filters only when `fold p` is
not empty (`sel`): an empty folded prefix is NO filter (decision, below).

Laws.
* `prefix_exact` ((a) and (b)): a pair `(i, m)` is in the page (size `s.length`, every page is a prefix of it) exactly
  when record `i` is stored, the caller may list it, `m` is its masked view, it comes after the cursor, and (when the
  prefix filters) the caller is shown field `f` of it and its stored value starts with `p` under `fold`.
* `prefix_hidden_none` ((c)): a record that hides `f` from the caller is in no page of a filtering prefix on `f`, and
  `prefix_noninterference`: two stores that differ only in masked values give the same pages (items and next cursor)
  for every prefix, field, sort key, cursor and size; `prefix_all_hidden`: when every record hides `f` the answer is
  the empty page with no cursor, the same answer as a field NULL on every record (a page, not an error).
* `prefix_paging_stable`, over ONE store unchanged between pages: the page is the unfiltered order restricted to the
  matches (no reorder), the list after the next cursor is the matches after the current one minus the page just
  given, and `prefix_walk`: following the next cursors from a cursor, `k` pages give the first `k * n` matches after it
  in order: the store unchanged, no row skipped, none repeated.
* `prefix_paging_write`, with writes between pages (each page a separate request): a record given on a page comes back
  after its cursor only with a strictly greater sort key, and a match not yet given whose masked view is unchanged is
  still ahead of the cursor. Only a record whose masked view changed (it moved past the cursor, or was refused and
  listed again) may be given twice or skipped (`prefix_write_witness`): a UI picker must tolerate a repeated row and
  cannot promise a moved one. This is keyset paging's own limit, the same for the unfiltered list.
* `prefix_empty_all`: an empty folded prefix gives the unfiltered list.
* `prefix_no_extra_rows`: every item of a prefix page is an item of the same person's unfiltered list after the same
  cursor, as the same masked view.
Non-vacuity: `prefix_witness` (a concrete folding, Vietnamese names: `nguyen` finds `Nguyễn`; a hidden field matches
none though its stored value starts with the prefix; the next page continues after the cursor),
`prefix_write_witness` (a write between pages: an unchanged record is given, a moved one repeats or is skipped).
`prefix_noninterference` holds by construction (`page` reads masked views only); the risk it names sits in the SQL,
so its real check is the Go test that changes the hidden value and compares the whole answer byte for byte.
Controls (each a mutant model, shown breaking its law): `raw_filter_breaks` (the filter reads the stored value of a
hidden field: it lists the record, and two stores differing only in the hidden value answer differently),
`no_admit_breaks` (the list ignores the read rows: an item the unfiltered list does not have), `fold_one_side_breaks`
(fold applied to the value only: a match the law requires is missed), `key_cursor_breaks` (the cursor compares the
sort key only, ties not broken by id: the second page skips a match), `empty_nonnull_breaks` (an empty prefix read
as "not NULL": the answer differs from the unfiltered list).

Decision: empty prefix. `?f_prefix=` (or a prefix whose folding is empty) is no filter, not a 400: a picker sends what
was typed, an empty box lists everything, and the answer equals the unfiltered list, which reads no hidden value. The
other reading ("f is not NULL") would add a filter the request did not name (`empty_nonnull_breaks`).

What it does NOT say: which fold Go uses (the owner's question in the handoff); the count and the links of a list;
the byte bound of a page; other filters beside the prefix (each another conjunct of `sel`, `Z0laws.Mask` holds for
them); that the read rows do not read the field they hide (`Z0laws.Mask`'s limit: a row's own condition may select
by a hidden field, the table author's choice).

The world the Go must make true (the Go test list):
1. The prefix reads the MASKED value: SQL `(<rows that show f>) AND fold(f) LIKE $1 || '%' ESCAPE '\'` (equal to
   the masked `CASE WHEN <rows that show f> THEN fold(f) END LIKE ..` under three-valued logic), never the bare
   column; memstore the same.
2. `fold : Text → Text` is a function of the text alone: not of the caller, the record's locale, another field or the
   clock; the same function on both sides (the prefix and the value) and in both stores (`fold_one_side_breaks`).
3. Option D (a stored `<f>_fold` column): it is gated by the SAME show condition as `f` (never the bare column; a
   caller who cannot read `f` never searches its fold), never appears in an answer, a sort, another filter, the
   cursor or OpenAPI, and is rewritten in the SAME transaction by EVERY write of `f`: create, update, patch, replace,
   restore, Hook writes, batch, import and the engine write path of a module; a backfill runs before the filter is
   served. The law's `fold v` is the fold of the CURRENT stored value: a stale column matches a value no longer
   stored, which `prefix_exact` forbids.
4. Escaping, after folding the prefix: `\` first, then `%` and `_`; the `ESCAPE` character stated. Tests: `a%` does not
   find `ab`, `a_` does not find `ab`, `a\` is not an error and finds only values starting `a\`.
5. Collation: the comparison runs under a deterministic byte order (`COLLATE "C"`, or `text_pattern_ops`), so
   `LIKE p || '%'` equals `isPrefixOf` on characters (UTF-8 is prefix-free); a nondeterministic collation changes the
   answer, not only the plan.
6. Normalization: `isPrefixOf` is on code points; the prefix and the value are NFC (the fold normalizes, the same in
   both stores). Test: an NFD prefix (macOS input) finds the NFC value.
7. NULL and hidden never match; "empty" is decided AFTER folding, the same in both stores; an empty folded prefix is
   no filter (`prefix_empty_all`), not a 400.
8. The order is the list's order with the id as the last key; the cursor holds the sort key AND the id of the last
   item, built from masked values (`key_cursor_breaks`); paging is exact only over an unchanged store
   (`prefix_paging_write`: no test may assert more under concurrent writes).
9. A hidden field answers the 200 empty page, the same body as a field NULL everywhere; an undeclared or non-`Filter`
   field stays a 400 (schema-level, the same for every caller).
Not modelled, decided in Go and tested: a byte bound on the prefix (400 above it); `?f_prefix=a&f_prefix=b` and
`?f=x&f_prefix=y` (a conjunct, or 400).
-/

namespace Z0laws.Prefix

/-- A text value, as its characters. -/
abbrev Text := List Char

/-- A record: its text fields (`none` = NULL). -/
structure Row (F : Type) where
  t : F → Option Text

variable {F K : Type} [LinearOrder K]

/-- Every field outside `vis` read as empty. -/
def maskT (vis : F → Bool) (r : Row F) : Row F := ⟨fun f => if vis f then r.t f else none⟩

/-- The masked view: `none` if the caller may not list the record. -/
def mv (mk : Row F → Option (F → Bool)) (r : Row F) : Option (Row F) := (mk r).map (maskT · r)

/-- A get of id `i`. -/
def get (mk : Row F → Option (F → Bool)) (s : List (Row F)) (i : ℕ) : Option (Row F) := (s[i]?).bind (mv mk)

/-- The records the caller may list, with their ids, as masked views. -/
def items (mk : Row F → Option (F → Bool)) (s : List (Row F)) : List (ℕ × Row F) :=
  (List.range s.length).filterMap fun i => (get mk s i).map (i, ·)

/-- The order key of an item: the sort key of its masked view, then its id. -/
def kI (key : Row F → K) (p : ℕ × Row F) : K ×ₗ ℕ := toLex (key p.2, p.1)

/-- The list's order. -/
def ordr (key : Row F → K) (l : List (ℕ × Row F)) : List (ℕ × Row F) :=
  l.insertionSort fun a b => kI key a ≤ kI key b

/-- After the cursor. -/
def after (key : Row F → K) (c : Option (K ×ₗ ℕ)) (p : ℕ × Row F) : Bool := c.all fun c => decide (c < kI key p)

/-- The value starts with the prefix under `fold`; a NULL value (`none`, also a hidden one) starts with nothing. An
empty string `some []` is decided by `fold` like any value: with `fold [] = []` it starts only with a prefix whose
folding is empty, which is no filter (`sel`). -/
def starts (fold : Text → Text) (pre : Text) : Option Text → Bool
  | some v => (fold pre).isPrefixOf (fold v)
  | none => false

/-- The prefix selects: no filter when the folded prefix is empty. -/
def sel (fold : Text → Text) (pre : Text) (f : F) (m : Row F) : Bool := (fold pre).isEmpty || starts fold pre (m.t f)

/-- A list whose filter reads `rf` of an item (z0: the masked view itself). -/
def page' (rf : ℕ → Row F → Row F) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  let xs := ordr key ((items mk s).filter fun p => sel fold pre f (rf p.1 p.2) && after key c p)
  (xs.take n, (xs.take n).getLast?.map (kI key))

/-- z0's `?f_prefix=pre`. -/
def page (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F)
    (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) : List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  page' (fun _ m => m) fold key mk s f pre c n

/-- The same person's list with no prefix. -/
def plain (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  let xs := ordr key ((items mk s).filter (after key c))
  (xs.take n, (xs.take n).getLast?.map (kI key))

/-- The matches after cursor `c`, in the unfiltered list's order. -/
def hits (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F)
    (pre : Text) (c : Option (K ×ₗ ℕ)) : List (ℕ × Row F) :=
  (ordr key (items mk s)).filter fun p => sel fold pre f p.2 && after key c p

/-! ## The order -/

lemma items_ids (mk : Row F → Option (F → Bool)) (s : List (Row F)) :
    (items mk s).Pairwise fun a b => a.1 ≠ b.1 := by
  refine List.Pairwise.filterMap _ (fun a a' h b hb b' hb' => ?_) List.pairwise_lt_range
  simp only [Option.map_eq_some_iff] at hb hb'
  obtain ⟨_, -, rfl⟩ := hb; obtain ⟨_, -, rfl⟩ := hb'
  exact Nat.ne_of_lt h

lemma ordr_perm (key : Row F → K) (l : List (ℕ × Row F)) : (ordr key l).Perm l := List.perm_insertionSort _ _

lemma ordr_strict (key : Row F → K) (l : List (ℕ × Row F)) (hl : l.Pairwise fun a b => a.1 ≠ b.1) :
    (ordr key l).Pairwise fun a b => kI key a < kI key b := by
  have h1 : (ordr key l).Pairwise fun a b => kI key a ≤ kI key b := by
    have : Std.Total fun a b : ℕ × Row F => kI key a ≤ kI key b := ⟨fun a b => le_total _ _⟩
    have : IsTrans (ℕ × Row F) fun a b => kI key a ≤ kI key b := ⟨fun _ _ _ => le_trans⟩
    exact List.pairwise_insertionSort _ l
  have h2 : (ordr key l).Pairwise fun a b => a.1 ≠ b.1 :=
    (ordr_perm key l).symm.pairwise hl fun h => Ne.symm h
  refine (h1.and h2).imp fun ⟨ha, hb⟩ => lt_of_le_of_ne ha fun e => hb ?_
  simpa [kI] using congrArg (fun x => (ofLex x).2) e

/-- Sorting commutes with a filter: the filtered list is the sorted list restricted. -/
lemma ordr_filter (key : Row F → K) (l : List (ℕ × Row F)) (hl : l.Pairwise fun a b => a.1 ≠ b.1)
    (q : ℕ × Row F → Bool) : ordr key (l.filter q) = (ordr key l).filter q :=
  List.Perm.eq_of_pairwise (le := fun a b => kI key a < kI key b) (fun _ _ _ _ h h' => absurd h' (lt_asymm h))
    (ordr_strict key _ (hl.filter q)) ((ordr_strict key l hl).filter q)
    ((ordr_perm key _).trans ((ordr_perm key l).symm.filter q))

/-- In a strictly ordered list, the items after the last of the first `n` are the list without its first `n`. -/
lemma filter_after_last (key : Row F → K) :
    ∀ (L : List (ℕ × Row F)) (n : ℕ) (x : ℕ × Row F), L.Pairwise (fun a b => kI key a < kI key b) →
      (L.take n).getLast? = some x → L.filter (fun p => decide (kI key x < kI key p)) = L.drop n
  | [], n, x, _, hx => by simp at hx
  | a :: L, 0, x, _, hx => by simp at hx
  | a :: L, n + 1, x, hp, hx => by
    rw [List.pairwise_cons] at hp
    rcases ht : L.take n with _ | ⟨b, t⟩
    · rw [List.take_succ_cons, ht] at hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      have hdrop : L.drop n = L := by
        rcases n with _ | n
        · rfl
        · rcases L with _ | ⟨c, L⟩
          · rfl
          · simp at ht
      rw [List.drop_succ_cons, hdrop, List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.2 fun p hp' => by simpa using hp.1 p hp'
    · have hx' : (L.take n).getLast? = some x := by
        rw [List.take_succ_cons, ht] at hx; rw [ht]
        simpa [List.getLast?_cons] using hx
      have hxL : x ∈ L := List.mem_of_mem_take (List.mem_of_getLast? hx')
      rw [List.drop_succ_cons, List.filter_cons_of_neg (by simpa using le_of_lt (hp.1 x hxL))]
      exact filter_after_last key L n x hp.2 hx'

/-! ## The laws -/

lemma mem_items (mk : Row F → Option (F → Bool)) (s : List (Row F)) (i : ℕ) (m : Row F) :
    (i, m) ∈ items mk s ↔ get mk s i = some m := by
  simp only [items, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, -, m', h, rfl, rfl⟩; exact h
  · intro h
    refine ⟨i, ?_, m, h, rfl, rfl⟩
    by_contra hl
    simp [get, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h

lemma page_eq (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F)
    (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page fold key mk s f pre c n =
      ((hits fold key mk s f pre c).take n, ((hits fold key mk s f pre c).take n).getLast?.map (kI key)) := by
  simp only [page, page', hits, ordr_filter key _ (items_ids mk s)]

/-- Rule (a), (b): "a prefix filter returns exactly the rows the person may list whose shown value starts with the
prefix": in the page of size `s.length` (every page is its prefix) exactly the stored records the caller may list, as
their masked views, after the cursor, and, when the prefix filters, whose field `f` the caller is shown and whose
stored value starts with `pre` under `fold`. -/
theorem prefix_exact (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (i : ℕ) (m : Row F) :
    ((i, m) ∈ (page fold key mk s f pre c s.length).1 ↔
      ∃ r vis, s[i]? = some r ∧ mk r = some vis ∧ m = maskT vis r ∧ after key c (i, m) = true ∧
        (fold pre = [] ∨ vis f = true ∧ ∃ v, r.t f = some v ∧ fold pre <+: fold v)) ∧
    ∀ n, (page fold key mk s f pre c n).1 <+: (page fold key mk s f pre c s.length).1 := by
  have hlen : (hits fold key mk s f pre c).length ≤ s.length := by
    refine le_trans (List.length_filter_le _ _) ?_
    rw [(ordr_perm key _).length_eq]
    simpa [items] using List.length_filterMap_le _ (List.range s.length)
  refine ⟨?_, fun n => ?_⟩
  · rw [page_eq, List.take_of_length_le hlen, hits, List.mem_filter, (ordr_perm key _).mem_iff, mem_items]
    simp only [get, Option.bind_eq_some_iff, mv, Option.map_eq_some_iff, Bool.and_eq_true, sel, Bool.or_eq_true,
      List.isEmpty_iff]
    constructor
    · rintro ⟨⟨r, hr, vis, hv, rfl⟩, hs, ha⟩
      refine ⟨r, vis, hr, hv, rfl, ha, ?_⟩
      rcases hs with hs | hs
      · exact Or.inl hs
      · right
        simp only [maskT] at hs
        by_cases hf : vis f = true
        · rcases hrt : r.t f with _ | v
          · simp [hf, hrt, starts] at hs
          · simp only [hf, hrt, ite_true, starts, List.isPrefixOf_iff_prefix] at hs
            exact ⟨hf, v, rfl, hs⟩
        · simp [hf, starts] at hs
    · rintro ⟨r, vis, hr, hv, rfl, ha, hs⟩
      refine ⟨⟨r, hr, vis, hv, rfl⟩, ?_, ha⟩
      rcases hs with hs | ⟨hf, v, hrt, hp⟩
      · exact Or.inl hs
      · right; simp [maskT, hf, hrt, starts, List.isPrefixOf_iff_prefix.2 hp]
  · rw [page_eq, page_eq, List.take_of_length_le hlen]
    exact List.take_prefix _ _

/-- Rule (c): "a prefix on a field the mask hides matches none": a record that hides `f` from the caller is in no page
of a filtering prefix on `f`, whatever its stored value. -/
theorem prefix_hidden_none (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (i : ℕ) (r : Row F) (vis : F → Bool)
    (hr : s[i]? = some r) (hv : mk r = some vis) (hf : vis f = false) (hp : fold pre ≠ []) :
    ∀ c n m, (i, m) ∉ (page fold key mk s f pre c n).1 := by
  intro c n m hm
  obtain ⟨hx, hsub⟩ := prefix_exact fold key mk s f pre c i m
  obtain ⟨r', vis', hr', hv', -, -, hs⟩ := hx.1 ((hsub n).subset hm)
  rw [hr, Option.some.injEq] at hr'; subst hr'
  rw [hv, Option.some.injEq] at hv'; subst hv'
  rcases hs with hs | ⟨hs, -⟩
  · exact hp hs
  · rw [hf] at hs; exact Bool.false_ne_true hs

/-- Two stores differ only in masked values: same length, and at every id the caller may list the same and is shown
the same fields, with the same values. -/
def DiffMasked (mk : Row F → Option (F → Bool)) (s s' : List (Row F)) : Prop :=
  s.length = s'.length ∧ ∀ (i : ℕ) (r r' : Row F), s[i]? = some r → s'[i]? = some r' →
    mk r = mk r' ∧ ∀ vis, mk r = some vis → ∀ f, vis f = true → r.t f = r'.t f

lemma items_of_diff (mk : Row F → Option (F → Bool)) (s s' : List (Row F)) (h : DiffMasked mk s s') :
    items mk s = items mk s' := by
  obtain ⟨hl, hd⟩ := h
  have g : ∀ i, get mk s i = get mk s' i := by
    intro i
    simp only [get]
    rcases h1 : s[i]? with _ | r <;> rcases h2 : s'[i]? with _ | r'
    · rfl
    · rw [List.getElem?_eq_none_iff] at h1
      have := (List.getElem?_eq_some_iff.1 h2).1; omega
    · rw [List.getElem?_eq_none_iff] at h2
      have := (List.getElem?_eq_some_iff.1 h1).1; omega
    · obtain ⟨hm, hv⟩ := hd i r r' h1 h2
      simp only [Option.bind_some, mv, ← hm]
      rcases hk : mk r with _ | vis
      · rfl
      · simp only [Option.map_some, maskT, Option.some.injEq, Row.mk.injEq]
        funext f
        by_cases hf : vis f = true
        · simp [hf, hv vis hk f hf]
        · simp [hf]
  simp only [items, hl, g]

/-- Rule (c), the side channel: two stores that differ only in masked values give the same page (items and next
cursor) for every fold, prefix, field, sort key, cursor and size; a hidden value is never read by the prefix. -/
theorem prefix_noninterference (mk : Row F → Option (F → Bool)) (s s' : List (Row F)) (h : DiffMasked mk s s')
    (fold : Text → Text) (key : Row F → K) (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page fold key mk s f pre c n = page fold key mk s' f pre c n := by
  simp only [page, page', items_of_diff mk s s' h]

/-- Rule (c), the shape: when every record the caller may list hides `f` or holds NULL in it, a filtering prefix on
`f` answers the empty page with no next cursor: one answer for hidden and NULL, a page and never an error. -/
theorem prefix_all_hidden (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (hp : fold pre ≠ [])
    (h : ∀ (i : ℕ) (r : Row F) (vis : F → Bool), s[i]? = some r → mk r = some vis → vis f = false ∨ r.t f = none) :
    ∀ c n, page fold key mk s f pre c n = ([], none) := by
  intro c n
  have hn : hits fold key mk s f pre c = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    rw [hits, List.mem_filter, (ordr_perm key _).mem_iff] at hx
    obtain ⟨hxi, hs⟩ := hx
    rw [← Prod.mk.eta (p := x), mem_items] at hxi
    simp only [get, Option.bind_eq_some_iff, mv, Option.map_eq_some_iff] at hxi
    obtain ⟨r, hr, vis, hv, he⟩ := hxi
    have hxt : x.2.t f = none := by
      rw [← he]; simp only [maskT]
      rcases h x.1 r vis hr hv with h' | h' <;> simp [h']
    simp [sel, hxt, starts, List.isEmpty_iff, hp] at hs
  rw [page_eq, hn]; simp

/-- The items after the last of a page are the matches without that page. -/
lemma hits_next (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F)
    (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) (x : ℕ × Row F)
    (hx : ((hits fold key mk s f pre c).take n).getLast? = some x) :
    hits fold key mk s f pre (some (kI key x)) = (hits fold key mk s f pre c).drop n := by
  have hstrict : (hits fold key mk s f pre c).Pairwise fun a b => kI key a < kI key b :=
    (ordr_strict key _ (items_ids mk s)).filter _
  rw [← filter_after_last key _ n x hstrict hx, hits, hits, List.filter_filter]
  have hxm : x ∈ hits fold key mk s f pre c := List.mem_of_mem_take (List.mem_of_getLast? hx)
  rw [hits, List.mem_filter] at hxm
  have hxc : after key c x = true := by simp only [Bool.and_eq_true] at hxm; exact hxm.2.2
  refine List.filter_congr fun p _ => ?_
  by_cases hlt : kI key x < kI key p
  · have : after key c p = true := by
      rcases c with _ | c0
      · rfl
      · simp only [after, Option.all_some, decide_eq_true_eq] at hxc ⊢; exact hxc.trans hlt
    rw [this]; simp [after, hlt]
  · simp [after, hlt]

/-- Rule `prefix_paging_stable`, over ONE store unchanged between pages: the page is the same person's unfiltered list
after the cursor, in its order, restricted to the matches; the matches after the next cursor are the matches after
this cursor without the page just given (so, the store unchanged, no row is skipped or given twice from one page to
the next). Across a write between pages see `prefix_paging_write`. -/
theorem prefix_paging_stable (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    (page fold key mk s f pre c n).1 =
      ((ordr key ((items mk s).filter (after key c))).filter (sel fold pre f ·.2)).take n ∧
    ∀ c', (page fold key mk s f pre c n).2 = some c' →
      hits fold key mk s f pre (some c') = (hits fold key mk s f pre c).drop n := by
  refine ⟨?_, fun c' hc => ?_⟩
  · rw [page_eq, ordr_filter key _ (items_ids mk s), List.filter_filter, hits]
  · rw [page_eq] at hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact hits_next fold key mk s f pre c n x hx

/-- Following the next cursors: `k` pages of size `n`, from cursor `c`. -/
def walk (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F)
    (pre : Text) (n : ℕ) : ℕ → Option (K ×ₗ ℕ) → List (ℕ × Row F)
  | 0, _ => []
  | k + 1, c => (page fold key mk s f pre c n).1 ++
      match (page fold key mk s f pre c n).2 with
      | none => []
      | some c' => walk fold key mk s f pre n k (some c')

/-- Rule `prefix_paging_stable`, the walk over ONE store unchanged between pages: `k` pages of size `n > 0`, each from
the cursor the last gave, are the first `k * n` matches after the starting cursor, in order; enough pages give every
match after it exactly once. -/
theorem prefix_walk (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (f : F) (pre : Text) (n : ℕ) (hn : 0 < n) :
    (∀ k c, walk fold key mk s f pre n k c = (hits fold key mk s f pre c).take (k * n)) ∧
    ∀ k c, (hits fold key mk s f pre c).length ≤ k →
      walk fold key mk s f pre n k c = hits fold key mk s f pre c := by
  have hw : ∀ k c, walk fold key mk s f pre n k c = (hits fold key mk s f pre c).take (k * n) := by
    intro k
    induction k with
    | zero => intro c; simp [walk]
    | succ k ih =>
      intro c
      simp only [walk, page_eq]
      rcases hx : ((hits fold key mk s f pre c).take n).getLast? with _ | x
      · rw [List.getLast?_eq_none_iff, List.take_eq_nil_iff] at hx
        rcases hx with hx | hx
        · omega
        · simp [hx]
      · simp only [Option.map_some, ih, hits_next fold key mk s f pre c n x hx, ← List.take_add]
        congr 1; ring
  refine ⟨hw, fun k c hk => ?_⟩
  rw [hw, List.take_of_length_le]
  exact hk.trans (Nat.le_mul_of_pos_right k hn)

/-- In a strictly ordered list, every item of the first `n` is at most the last of them. -/
lemma le_last_of_take (key : Row F → K) (L : List (ℕ × Row F)) (hL : L.Pairwise fun a b => kI key a < kI key b)
    (n : ℕ) (x y : ℕ × Row F) (hy : (L.take n).getLast? = some y) (hx : x ∈ L.take n) : kI key x ≤ kI key y := by
  have hT := hL.sublist (List.take_sublist n L)
  rw [← List.dropLast_append_getLast? y hy] at hT hx
  rcases List.mem_append.1 hx with hx | hx
  · exact le_of_lt ((List.pairwise_append.1 hT).2.2 x hx y (List.mem_singleton_self y))
  · rw [List.mem_singleton.1 hx]

/-- Rule `prefix_paging_write`: the pages are separate requests and the store may change between them (`s` before,
`s'` after; the same id names the same record in both, z0's ids being stable). With `c'` the next cursor of a page of
`s`:
(a) never repeated unless moved: a record given on that page comes back on a page of `s'` after `c'` only with a sort
key (of its masked view in `s'`) STRICTLY GREATER than the one it was given with; a record whose masked view is
unchanged is never given twice;
(b) never skipped unless moved: a match of `s` after `c` that the page did not give and whose masked view is the same
in `s'` (so it still matches, with the same order key) is among the matches of `s'` after `c'`, so (`prefix_walk` from
`c'`) a walk on, over a store left unchanged, gives it. Step by step this holds across any number of writes.
Only a record whose masked view changed (its sort key moved past the cursor, or it was refused then listed again)
may be given twice or not at all (`prefix_write_witness`); a UI picker must tolerate both. -/
theorem prefix_paging_write (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s s' : List (Row F)) (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) (c' : K ×ₗ ℕ)
    (hc : (page fold key mk s f pre c n).2 = some c') :
    (∀ x ∈ (page fold key mk s f pre c n).1, ∀ k m', (x.1, m') ∈ (page fold key mk s' f pre (some c') k).1 →
      key x.2 < key m') ∧
    ∀ p ∈ hits fold key mk s f pre c, p ∉ (page fold key mk s f pre c n).1 → p ∈ items mk s' →
      p ∈ hits fold key mk s' f pre (some c') := by
  rw [page_eq] at hc ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hstrict : (hits fold key mk s f pre c).Pairwise fun a b => kI key a < kI key b :=
    (ordr_strict key _ (items_ids mk s)).filter _
  refine ⟨fun x hx k m' hm => ?_, fun p hp hnp hp' => ?_⟩
  · have hxy := le_last_of_take key _ hstrict n x y hy hx
    rw [page_eq] at hm
    have hm' := (List.mem_filter.1 (List.mem_of_mem_take hm)).2
    simp only [Bool.and_eq_true, after, Option.all_some, decide_eq_true_eq] at hm'
    have hlt := lt_of_le_of_lt hxy hm'.2
    simp only [kI, Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with h | ⟨-, h⟩
    · exact h
    · exact absurd h (lt_irrefl _)
  · have hd : p ∈ (hits fold key mk s f pre c).drop n := by
      rw [← List.take_append_drop n (hits fold key mk s f pre c)] at hp
      rcases List.mem_append.1 hp with h | h
      · exact absurd h hnp
      · exact h
    rw [← hits_next fold key mk s f pre c n y hy, hits, List.mem_filter] at hd
    rw [hits, List.mem_filter, (ordr_perm key _).mem_iff]
    exact ⟨hp', hd.2⟩

/-- Rule `prefix_empty_all`: a prefix whose folding is empty is no filter: the answer is the unfiltered list. -/
theorem prefix_empty_all (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (hp : fold pre = []) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page fold key mk s f pre c n = plain key mk s c n := by
  simp [page, page', plain, sel, hp]

/-- Rule `prefix_no_extra_rows`: every item of a prefix page is an item of the same person's unfiltered list after
the same cursor, with the same masked view. -/
theorem prefix_no_extra_rows (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (pre : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    ∀ x ∈ (page fold key mk s f pre c n).1, x ∈ (plain key mk s c s.length).1 := by
  intro x hx
  rw [(prefix_paging_stable fold key mk s f pre c n).1] at hx
  have hx' := (List.mem_filter.1 (List.mem_of_mem_take hx)).1
  have hlen : (ordr key ((items mk s).filter (after key c))).length ≤ s.length := by
    rw [(ordr_perm key _).length_eq]
    refine le_trans (List.length_filter_le _ _) ?_
    simpa [items] using List.length_filterMap_le _ (List.range s.length)
  simp only [plain, List.take_of_length_le hlen]
  exact hx'

/-! ## Witness: Vietnamese names under a concrete folding -/

inductive CF | name | note
  deriving DecidableEq

/-- A concrete folding: a few Vietnamese letters to their base letter, then lower case. -/
def base (c : Char) : Char :=
  if c ∈ ['ễ', 'ê', 'ế', 'ệ', 'ề', 'ể'] then 'e' else if c ∈ ['ô', 'ơ', 'ố', 'ờ'] then 'o'
  else if c ∈ ['ă', 'â', 'ầ', 'ả', 'ạ'] then 'a' else if c = 'Đ' then 'D' else c

def fold0 (t : Text) : Text := t.map fun c => (base c).toLower

def row (name note : String) : Row CF := ⟨fun | .name => some name.toList | .note => some note.toList⟩

/-- Every record listed and only `name` shown, except a record whose note is `secret`: refused. -/
def mkW (r : Row CF) : Option (CF → Bool) := if r.t .note = some "secret".toList then none else some (· == .name)

def s1 : List (Row CF) :=
  [row "Nguyễn Văn An" "a", row "Ngô Bảo" "b", row "Trần Nguyên" "nguyen", row "Nguyễn Thị Ba" "secret"]

/-- Sort by name length (ties by id). -/
def keyL (m : Row CF) : ℕ := ((m.t .name).getD []).length

def ids (p : List (ℕ × Row CF) × Option (ℕ ×ₗ ℕ)) : List ℕ := p.1.map (·.1)

/-- Non-vacuity: `nguyen` finds `Nguyễn Văn An` and not the refused `Nguyễn Thị Ba` nor `Trần Nguyên`; `ng` finds
two, one per page, the second page continuing after the first's cursor; a filter on the hidden `note` with `ngu`
finds none though record 2 stores `nguyen` there; an empty prefix lists what the unfiltered list lists. -/
theorem prefix_witness :
    ids (page fold0 keyL mkW s1 .name "nguyen".toList none 10) = [0] ∧
    ids (page fold0 keyL mkW s1 .name "NG".toList none 1) = [1] ∧
    (page fold0 keyL mkW s1 .name "NG".toList none 1).2 = some (toLex (7, 1)) ∧
    ids (page fold0 keyL mkW s1 .name "NG".toList (some (toLex (7, 1))) 1) = [0] ∧
    (walk fold0 keyL mkW s1 .name "NG".toList 1 3 none).map (·.1) = [1, 0] ∧
    (hits fold0 keyL mkW s1 .name "NG".toList none).map (·.1) = [1, 0] ∧
    (hits fold0 keyL mkW s1 .name "NG".toList none).length = 2 ∧
    (s1[2]?).bind (·.t .note) = some "nguyen".toList ∧
    ids (page fold0 keyL mkW s1 .note "ngu".toList none 10) = [] ∧
    (page fold0 keyL mkW s1 .note "ngu".toList none 10).2 = none ∧
    ids (page fold0 keyL mkW s1 .name [] none 10) = [1, 2, 0] ∧ ids (plain keyL mkW s1 none 10) = [1, 2, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Before a write: `Ngô` (key 3) and `Nguyễn Bá` (key 9). -/
def t1 : List (Row CF) := [row "Ngô" "a", row "Nguyễn Bá" "b"]
/-- Record 0 renamed, its key 3 moves to 17, past the cursor `(3, 0)`; record 1 unchanged. -/
def t2 : List (Row CF) := [row "Ngô Bảo Châu Long" "a", row "Nguyễn Bá" "b"]
/-- Record 1 renamed `Ng`, its key 9 moves to 2, before the cursor `(3, 0)`. -/
def t3 : List (Row CF) := [row "Ngô" "a", row "Ng" "b"]

/-- Non-vacuity and the limits of `prefix_paging_write` (the reviewer's probe): `ng` in pages of one on `t1` gives
record 0, cursor `(3, 0)`. After the write `t2` the next page gives record 1 (unchanged, not skipped) AND record 0
again, with key 17 > 3 (a moved record repeats: (a) cannot say "never repeated"). After the write `t3` the next page
gives nothing: record 1, a match of `t1` after the page, moved before the cursor and is skipped (so (b) needs the
view unchanged). On `t1` itself the next page gives record 1 only. -/
theorem prefix_write_witness :
    ids (page fold0 keyL mkW t1 .name "ng".toList none 1) = [0] ∧
    (page fold0 keyL mkW t1 .name "ng".toList none 1).2 = some (toLex (3, 0)) ∧
    ids (page fold0 keyL mkW t1 .name "ng".toList (some (toLex (3, 0))) 2) = [1] ∧
    (hits fold0 keyL mkW t1 .name "ng".toList none).map (·.1) = [0, 1] ∧
    ids (page fold0 keyL mkW t2 .name "ng".toList (some (toLex (3, 0))) 2) = [1, 0] ∧
    ((page fold0 keyL mkW t2 .name "ng".toList (some (toLex (3, 0))) 2).1.map fun p => keyL p.2) = [9, 17] ∧
    ids (page fold0 keyL mkW t3 .name "ng".toList (some (toLex (3, 0))) 2) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Controls: each mutant model breaks its law -/

/-- A list with any selection `sl` and any "after the cursor" `aft`: the mutants. -/
def pageWith (sl aft : ℕ × Row F → Bool) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (n : ℕ) : List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  let xs := ordr key ((items mk s).filter fun p => sl p && aft p)
  (xs.take n, (xs.take n).getLast?.map (kI key))

/-- The stored record of an item. -/
def raw (s : List (Row CF)) : ℕ → Row CF → Row CF := fun i m => (s[i]?).getD m

/-- `s1` with record 2's hidden note changed: the two differ only in a masked value. -/
def s1' : List (Row CF) :=
  [row "Nguyễn Văn An" "a", row "Ngô Bảo" "b", row "Trần Nguyên" "tran", row "Nguyễn Thị Ba" "secret"]

theorem s1_diff : DiffMasked mkW s1 s1' := by
  have shown : ∀ a b, b ≠ "secret" → mkW (row a b) = some (· == .name) := by
    intro a b hb
    have hn : (row a b).t .note ≠ some "secret".toList := fun h => hb (String.toList_inj.1 (Option.some.inj h))
    unfold mkW
    simp only [hn, ite_false]
  refine ⟨rfl, fun i r r' h1 h2 => ?_⟩
  rcases i with _ | _ | _ | _ | i <;>
    simp only [s1, s1', List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h1 h2
  · subst h1 h2; exact ⟨rfl, fun _ _ _ _ => rfl⟩
  · subst h1 h2; exact ⟨rfl, fun _ _ _ _ => rfl⟩
  · subst h1 h2
    refine ⟨(shown _ _ (by decide)).trans (shown _ _ (by decide)).symm, fun vis hv f hf => ?_⟩
    rw [shown _ _ (by decide), Option.some.injEq] at hv
    subst hv
    cases f
    · rfl
    · simp at hf
  · subst h1 h2; exact ⟨rfl, fun _ _ _ _ => rfl⟩
  · simp at h1

/-- Control (c): "the filter reads the stored value of a hidden field": `note ngu` lists record 2 of `s1` (its hidden
note is `nguyen`) and nothing of `s1'`, so the answer tells the hidden note; z0's answers nothing in both. -/
theorem raw_filter_breaks :
    ids (page' (raw s1) fold0 keyL mkW s1 .note "ngu".toList none 10) = [2] ∧
    ids (page' (raw s1') fold0 keyL mkW s1' .note "ngu".toList none 10) = [] ∧
    ids (page fold0 keyL mkW s1 .note "ngu".toList none 10) = [] ∧
    ids (page fold0 keyL mkW s1' .note "ngu".toList none 10) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Every record listed, the read rows ignored. -/
def mkAll : Row CF → Option (CF → Bool) := fun _ => some (· == .name)

/-- Control (`prefix_no_extra_rows`): "the list ignores the read rows": `nguyen` gives the refused record 3, which the
same person's unfiltered list does not have. -/
theorem no_admit_breaks :
    ids (page fold0 keyL mkAll s1 .name "nguyen".toList none 10) = [0, 3] ∧
    ids (plain keyL mkW s1 none 10) = [1, 2, 0] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Control ((b)): "fold applied to the value only": `Nguy` misses `Nguyễn Văn An`, which the law lists (its folded
value starts with the folded prefix); z0 lists it. -/
theorem fold_one_side_breaks :
    ids (pageWith (fun p => starts id "Nguy".toList ((p.2.t .name).map fold0)) (after keyL none) keyL mkW s1 10) = []
      ∧ fold0 "Nguy".toList <+: fold0 "Nguyễn Văn An".toList ∧
    ids (page fold0 keyL mkW s1 .name "Nguy".toList none 10) = [0] := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [← List.isPrefixOf_iff_prefix]; decide +kernel

/-- One sort key for every record: all ties, ordered by id. -/
def key0 : Row CF → ℕ := fun _ => 0

/-- "After the cursor" on the sort key only, ties not broken by id. -/
def aftK (c : Option (ℕ ×ₗ ℕ)) (p : ℕ × Row CF) : Bool := c.all fun c => decide ((ofLex c).1 < key0 p.2)

/-- Control (`prefix_paging_stable`): "the cursor compares the sort key only": with pages of one, `NG` gives record 0
and the cursor `(0, 0)`; the next page then skips record 1, a match; z0's next page gives it. -/
theorem key_cursor_breaks :
    ids (page fold0 key0 mkW s1 .name "NG".toList none 1) = [0] ∧
    (page fold0 key0 mkW s1 .name "NG".toList none 1).2 = some (toLex (0, 0)) ∧
    ids (pageWith (fun p => sel fold0 "NG".toList .name p.2) (aftK (some (toLex (0, 0)))) key0 mkW s1 1) = [] ∧
    ids (page fold0 key0 mkW s1 .name "NG".toList (some (toLex (0, 0))) 1) = [1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `s1` with a record whose name is NULL. -/
def s2 : List (Row CF) := s1 ++ [⟨fun _ => none⟩]

/-- Control (`prefix_empty_all`): "an empty prefix means not NULL": it drops record 4 (NULL name), which the
unfiltered list has; z0's empty prefix lists what the unfiltered list lists. -/
theorem empty_nonnull_breaks :
    ids (pageWith (fun p => starts fold0 [] (p.2.t .name)) (after keyL none) keyL mkW s2 10) = [1, 2, 0] ∧
    ids (plain keyL mkW s2 none 10) = [4, 1, 2, 0] ∧
    ids (page fold0 keyL mkW s2 .name [] none 10) = [4, 1, 2, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.Prefix

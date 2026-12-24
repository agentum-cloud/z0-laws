import Mathlib.Data.List.DropRight
import Mathlib.Tactic

/-!
# Contains: `?f_contains=q`, a search by any part of a text field, under the read rows and the mask

Source: a picker for a `Ref` field, and the search box of a list, find a record by any part of its title; z0's
`docs/policy.md` "The fields a read shows" (a hidden field reads as empty wherever a client names it: a filter on it
matches no record that hides it; a cursor never holds a hidden value); `Z0laws.Mask` (the mask on every read path).

Model. A record is `Row`: its text fields (`t f`: `none` is NULL). The caller's read `mk` gives, for a stored record,
`none` when the caller may not list it (its read rows refuse it, or its scope does not reach the resource: both fold
into `mk`), else the fields it shows (`vis`); `mk` is ANY function of the record. `maskT vis r` empties every field
outside `vis`; `get` is the masked view (a store is a list, a record's id is its position). The list (`page`): the
admitted records as masked views, those the search selects (`sel`) and that come after the cursor (`after`), in the
order `kI` (the sort key `key` of the MASKED view, any linear order `K`, then the id: ties broken by id, so the order
is strict), at most `n`, with the next cursor (the order key of the last item). `plain` is the same person's list with
no search. The typed text `q` is trimmed (`trim ws`: the characters `ws` at its two ends go, those inside stay; which
characters are white space is any `ws`), then folded: `asked ws fold q`. `fold : Text → Text` is any function, applied
to the typed text and to the value (case and accent folding is a Go decision); `has ws fold q v`: the value is not
NULL and the asked text is ONE run of characters of `fold v`, at any place. A NULL value (also a value hidden by the
mask) holds nothing; an empty string is folded like any value. The search filters only when the asked text is not
empty (`sel`): an empty asked text is NO filter (decision, below).

Laws.
* `contains_exact` ((a) and (b)): a pair `(i, m)` is in the page (size `s.length`, every page is its first part)
  exactly when record `i` is stored, the caller may list it, `m` is its masked view, it comes after the cursor, and
  (when the search filters) the caller is shown field `f` of it and its folded stored value holds the asked text.
* `contains_part`: what a person is told, "any part finds it": a record the caller may list and is shown `f` of is in
  the list for EVERY part of its stored value, IF the fold keeps parts (`KeepsParts`: a part of a text folds to a part
  of the folded text). `contains_exact` alone needs nothing of the fold and does not say this.
* `contains_padded`: white space around the typed text changes nothing. `contains_narrows`: a match of a longer typed
  text is a match of every part of it, so the list only narrows while a person types on (needs `KeepsParts` too).
* `contains_hidden_none` ((c)): a record that hides `f` from the caller is in no page of a filtering search on `f`, and
  `contains_noninterference`: two stores that differ only in masked values give the same pages (items and next cursor)
  for every typed text, field, sort key, cursor and size; `contains_all_hidden`: when every record hides `f` the answer
  is the empty page with no cursor, the same answer as a field NULL on every record (a page, not an error).
* `contains_paging_stable`, over ONE store unchanged between pages: the page is the unfiltered order restricted to the
  matches (no reorder), the list after the next cursor is the matches after the current one minus the page just
  given, and `contains_walk`: following the next cursors from a cursor, `k` pages give the first `k * n` matches after
  it in order: the store unchanged, no row skipped, none repeated.
* `contains_paging_write`, with writes between pages (each page a separate request): a record given on a page comes back
  after its cursor only with a strictly greater sort key, and a match not yet given whose masked view is unchanged is
  still ahead of the cursor. Only a record whose masked view changed (it moved past the cursor, or was refused and
  listed again) may be given twice or skipped (`contains_write_witness`): a UI picker must tolerate a repeated row and
  cannot promise a moved one. This is keyset paging's own limit, the same for the unfiltered list.
* `contains_empty_all`: an empty asked text (nothing typed, white space only, or a text that folds to nothing) gives
  the unfiltered list.
* `contains_no_extra_rows`: every item of a search's page is an item of the same person's unfiltered list after the
  same cursor, as the same masked view.
* The two ways the comparison is computed are the comparison of the model: `contains_like` (`LIKE` with the pattern
  `%` text `%`, the text escaped by `esc`, in a model of `LIKE` written here from PostgreSQL's manual) and
  `contains_bytes` (one run of BYTES in UTF-8, as `strings.Contains` compares).
Non-vacuity: `contains_witness` (a concrete folding, Vietnamese names: `nguyen` finds `Trần Nguyên` and `Nguyễn Văn
An`; words in another order find nothing; a hidden field matches none though its stored value holds the text; each
page continues after the cursor), `fold0_keeps_parts` (that folding keeps parts), `contains_write_witness` (a write
between pages: an unchanged record is given, a moved one repeats or is skipped).
`contains_noninterference` holds by construction (`page` reads masked views only, whatever the comparison); the risk it
names sits in the SQL, so its real check is the Go test that changes the hidden value and compares the whole answer
byte for byte.
Controls (each a mutant model, shown breaking its law): `raw_filter_breaks` (the filter reads the stored value of a
hidden field: it lists the record, and two stores differing only in the hidden value answer differently),
`no_admit_breaks` (the list ignores the read rows: an item the unfiltered list does not have), `fold_one_side_breaks`
(fold applied to the value only: a match the law requires is missed), `first_letters_breaks` (the comparison by the
first letters: a later part is missed), `no_trim_breaks` (a space typed at the end loses the record),
`key_cursor_breaks` (the cursor compares the sort key only, ties not broken by id: the second page skips a match),
`empty_nonnull_breaks` (an empty text read as "not NULL": the answer differs from the unfiltered list),
`like_raw_breaks` (the text put in the pattern unescaped, or escaped in the wrong order). Two controls fail for any
part and NOT for the first letters, so a design that was right for a search by the first letters is not right here for
free: `head_fold_breaks` (a fold that treats the first letter of a text apart) and `code_free_breaks` (bytes compared in
a code where no character begins another, but one may lie inside another).

Decision: empty text. `?f_contains=` (or a text that is empty after the trim and the fold) is no filter, not a 400: a
picker sends what was typed, an empty box lists everything, and the answer equals the unfiltered list, which reads no
hidden value. The other reading ("f is not NULL") would add a filter the request did not name (`empty_nonnull_breaks`).

What it does NOT say: which fold Go uses; the count and the links of a list; the byte bound of a page; other filters
beside the search (each another conjunct of `sel`, `Z0laws.Mask` holds for them); that the read rows do not read the
field they hide (`Z0laws.Mask`'s limit: a row's own condition may select by a hidden field, the table author's choice);
the TIME of an answer, and a timeout: an index on the fold may read a record that holds the text before the show
condition refuses it, so the work done may depend on a hidden value though the answer does not; ranking, words in
another order, spelling mistakes; a part smaller than a character (one jamo of a composed Hangul syllable).

The world the Go must make true (the Go test list):
1. The search reads the MASKED value: SQL `(<rows that show f>) AND <f>_fold LIKE $1 ESCAPE '\'` (equal to the masked
   `CASE WHEN <rows that show f> THEN <f>_fold END LIKE ..` under three-valued logic), never the bare column. Test: the
   hidden value changes, the whole answer stays the same byte for byte; a partly hidden field; a refused row never.
2. The SAME comparison in both places that judge it: PostgreSQL's `LIKE '%' || esc(q) || '%'` (`contains_like`) and
   Go's `strings.Contains(fold(v), q)` (`contains_bytes`), on the same stored fold. Test: the start, the middle and the
   end of a value, a whole value, one letter, two letters of another script, words reversed (nothing), both judges.
3. The typed text is trimmed at both ends, once, BEFORE the fold, and the stored value is not trimmed for the sake of
   the search; inner spaces stay as typed. Test: a space before and after, a tab, U+00A0 and U+3000 give the same body
   as the text alone; only spaces give the unfiltered list. A length bound judges the text as typed or as trimmed, one
   of them, always the same.
4. `fold : Text → Text` is a function of the text alone: not of the caller, the record's locale, another field or the
   clock; the same function on both sides (`fold_one_side_breaks`).
5. The fold KEEPS PARTS (`KeepsParts`), or a record is not found by a part of its value: no rule for the first or the
   last letter of a text or of a word (a title case, a final sigma), no leading article dropped, no trim or join of
   spaces, and no composition across letters after the marks are removed: a composed form (NFC) joins a Hangul syllable
   with the jamo after it, so there a part is lost. The documentation of an app's own fold says so. Test: every part of
   a list of values in several scripts folds to a part of the folded value.
6. The stored fold (`<f>_fold`) is gated by the SAME show condition as `f`, never appears in an answer, a sort, another
   filter, the cursor or OpenAPI, and is rewritten in the SAME transaction by EVERY write of `f`: create, update,
   patch, replace, restore, Hook writes, batch, import and a module's writes; a backfill runs before the filter is
   served. The law's `fold v` is the fold of the CURRENT stored value: a stale column matches a value no longer stored,
   which `contains_exact` forbids.
   The law has ONE `fold` for every row; a stored column has the fold of the day it was written. After a change of the
   fold, or of the Unicode tables behind it, every stored fold is written again before the filter is trusted. Test: a
   column written by the old fold, a page under the new one, the page after the rewrite.
7. Escaping, after the fold, in ONE pass: `\` before each `\`, `%` and `_`, with `ESCAPE '\'` stated
   (`like_raw_breaks`). Test: `a%` does not find `ab`, `a_` does not find `ab`; `%`, `_` and `\` alone find exactly the
   values that hold them; `a\` is not an error.
8. Collation: the comparison runs under a deterministic collation; a nondeterministic one changes the answer, not only
   the plan. Both texts are valid UTF-8 (`contains_bytes`): invalid bytes are refused before the comparison.
9. An index changes the plan and never the answer: a trigram index only proposes rows, each checked again by `LIKE`;
   with no index, with an index that holds no trigram of the text (one or two letters, a `LC_CTYPE` that knows no letter
   of it) the same rows come, slower. Test: the same body with the index and with it disabled or dropped.
10. Normalization: a character is a code point; the typed text and the value are NFC before the fold (the fold
   normalizes). Test: an NFD text (macOS input) finds the NFC value.
11. NULL and hidden never match; "empty" is decided AFTER the trim and the fold; it is no filter (`contains_empty_all`),
   not a 400. The fold of the empty text is empty.
12. The order is the list's order with the id as the last key; the cursor holds the sort key AND the id of the last
   item, built from masked values (`key_cursor_breaks`); paging is exact only over an unchanged store
   (`contains_paging_write`: no test may assert more under concurrent writes). A cursor belongs to its search: another
   asked text with it is refused or starts anew, never a page of a mix.
13. A hidden field answers the 200 empty page, the same body as a field NULL everywhere; an undeclared or non-`Filter`
   field stays a 400 (schema-level, the same for every caller).
Not modelled, decided in Go and tested: a byte bound on the typed text (400 above it); the parameter given twice (400);
`?f=x&f_contains=y` (both hold).
-/

namespace Z0laws.Contains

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

/-- The typed text without the white space at its two ends; the spaces inside stay. -/
def trim (ws : Char → Bool) (q : Text) : Text := (q.dropWhile ws).rdropWhile ws

/-- The text the list looks for: the typed text trimmed, then folded. -/
def asked (ws : Char → Bool) (fold : Text → Text) (q : Text) : Text := fold (trim ws q)

/-- The folded value holds the asked text as one run of characters, at any place; a NULL value (`none`, also a hidden
one) holds nothing. An empty string `some []` is folded like any value. -/
def has (ws : Char → Bool) (fold : Text → Text) (q : Text) : Option Text → Bool
  | some v => decide (asked ws fold q <:+: fold v)
  | none => false

/-- What the search selects: no filter when the asked text is empty. -/
def sel (ws : Char → Bool) (fold : Text → Text) (q : Text) (f : F) (m : Row F) : Bool :=
  (asked ws fold q).isEmpty || has ws fold q (m.t f)

/-- A list whose filter reads `rf` of an item (z0: the masked view itself). -/
def page' (rf : ℕ → Row F → Row F) (ws : Char → Bool) (fold : Text → Text) (key : Row F → K)
    (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  let xs := ordr key ((items mk s).filter fun p => sel ws fold q f (rf p.1 p.2) && after key c p)
  (xs.take n, (xs.take n).getLast?.map (kI key))

/-- z0's `?f_contains=q`. -/
def page (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) : List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  page' (fun _ m => m) ws fold key mk s f q c n

/-- The same person's list with no search. -/
def plain (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F)) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    List (ℕ × Row F) × Option (K ×ₗ ℕ) :=
  let xs := ordr key ((items mk s).filter (after key c))
  (xs.take n, (xs.take n).getLast?.map (kI key))

/-- The matches after cursor `c`, in the unfiltered list's order. -/
def hits (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) : List (ℕ × Row F) :=
  (ordr key (items mk s)).filter fun p => sel ws fold q f p.2 && after key c p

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

lemma page_eq (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page ws fold key mk s f q c n =
      ((hits ws fold key mk s f q c).take n, ((hits ws fold key mk s f q c).take n).getLast?.map (kI key)) := by
  simp only [page, page', hits, ordr_filter key _ (items_ids mk s)]

/-- Rule (a), (b): "a search returns exactly the rows the person may list whose shown value holds the typed text": in
the page of size `s.length` (every page is its first part) exactly the stored records the caller may list, as their
masked views, after the cursor, and, when the search filters, whose field `f` the caller is shown and whose stored
value, folded, holds the trimmed and folded text as one run at any place. -/
theorem contains_exact (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (i : ℕ) (m : Row F) :
    ((i, m) ∈ (page ws fold key mk s f q c s.length).1 ↔
      ∃ r vis, s[i]? = some r ∧ mk r = some vis ∧ m = maskT vis r ∧ after key c (i, m) = true ∧
        (asked ws fold q = [] ∨ vis f = true ∧ ∃ v, r.t f = some v ∧ asked ws fold q <:+: fold v)) ∧
    ∀ n, (page ws fold key mk s f q c n).1 <+: (page ws fold key mk s f q c s.length).1 := by
  have hlen : (hits ws fold key mk s f q c).length ≤ s.length := by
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
          · simp [hf, hrt, has] at hs
          · simp only [hf, hrt, ite_true, has, decide_eq_true_eq] at hs
            exact ⟨hf, v, rfl, hs⟩
        · simp [hf, has] at hs
    · rintro ⟨r, vis, hr, hv, rfl, ha, hs⟩
      refine ⟨⟨r, hr, vis, hv, rfl⟩, ?_, ha⟩
      rcases hs with hs | ⟨hf, v, hrt, hp⟩
      · exact Or.inl hs
      · right; simp [maskT, hf, hrt, has, hp]
  · rw [page_eq, page_eq, List.take_of_length_le hlen]
    exact List.take_prefix _ _

/-- Rule (c): "a search on a field the mask hides matches none": a record that hides `f` from the caller is in no page
of a filtering search on `f`, whatever its stored value. -/
theorem contains_hidden_none (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (i : ℕ) (r : Row F) (vis : F → Bool)
    (hr : s[i]? = some r) (hv : mk r = some vis) (hf : vis f = false) (hp : asked ws fold q ≠ []) :
    ∀ c n m, (i, m) ∉ (page ws fold key mk s f q c n).1 := by
  intro c n m hm
  obtain ⟨hx, hsub⟩ := contains_exact ws fold key mk s f q c i m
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
cursor) for every fold, typed text, field, sort key, cursor and size; a hidden value is never read by the search. The
proof never opens the comparison: a list that reads masked views only has it for any comparison. -/
theorem contains_noninterference (mk : Row F → Option (F → Bool)) (s s' : List (Row F)) (h : DiffMasked mk s s')
    (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page ws fold key mk s f q c n = page ws fold key mk s' f q c n := by
  simp only [page, page', items_of_diff mk s s' h]

/-- Rule (c), the shape: when every record the caller may list hides `f` or holds NULL in it, a filtering search on
`f` answers the empty page with no next cursor: one answer for hidden and NULL, a page and never an error. -/
theorem contains_all_hidden (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (hp : asked ws fold q ≠ [])
    (h : ∀ (i : ℕ) (r : Row F) (vis : F → Bool), s[i]? = some r → mk r = some vis → vis f = false ∨ r.t f = none) :
    ∀ c n, page ws fold key mk s f q c n = ([], none) := by
  intro c n
  have hn : hits ws fold key mk s f q c = [] := by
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
    simp [sel, hxt, has, List.isEmpty_iff, hp] at hs
  rw [page_eq, hn]; simp

/-- The items after the last of a page are the matches without that page. -/
lemma hits_next (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) (x : ℕ × Row F)
    (hx : ((hits ws fold key mk s f q c).take n).getLast? = some x) :
    hits ws fold key mk s f q (some (kI key x)) = (hits ws fold key mk s f q c).drop n := by
  have hstrict : (hits ws fold key mk s f q c).Pairwise fun a b => kI key a < kI key b :=
    (ordr_strict key _ (items_ids mk s)).filter _
  rw [← filter_after_last key _ n x hstrict hx, hits, hits, List.filter_filter]
  have hxm : x ∈ hits ws fold key mk s f q c := List.mem_of_mem_take (List.mem_of_getLast? hx)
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

/-- Rule `contains_paging_stable`, over ONE store unchanged between pages: the page is the same person's unfiltered list
after the cursor, in its order, restricted to the matches; the matches after the next cursor are the matches after
this cursor without the page just given (so, the store unchanged, no row is skipped or given twice from one page to
the next). Across a write between pages see `contains_paging_write`. -/
theorem contains_paging_stable (ws : Char → Bool) (fold : Text → Text) (key : Row F → K)
    (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    (page ws fold key mk s f q c n).1 =
      ((ordr key ((items mk s).filter (after key c))).filter (sel ws fold q f ·.2)).take n ∧
    ∀ c', (page ws fold key mk s f q c n).2 = some c' →
      hits ws fold key mk s f q (some c') = (hits ws fold key mk s f q c).drop n := by
  refine ⟨?_, fun c' hc => ?_⟩
  · rw [page_eq, ordr_filter key _ (items_ids mk s), List.filter_filter, hits]
  · rw [page_eq] at hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact hits_next ws fold key mk s f q c n x hx

/-- Following the next cursors: `k` pages of size `n`, from cursor `c`. -/
def walk (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool)) (s : List (Row F))
    (f : F) (q : Text) (n : ℕ) : ℕ → Option (K ×ₗ ℕ) → List (ℕ × Row F)
  | 0, _ => []
  | k + 1, c => (page ws fold key mk s f q c n).1 ++
      match (page ws fold key mk s f q c n).2 with
      | none => []
      | some c' => walk ws fold key mk s f q n k (some c')

/-- Rule `contains_paging_stable`, the walk over ONE store unchanged between pages: `k` pages of size `n > 0`, each from
the cursor the last gave, are the first `k * n` matches after the starting cursor, in order; enough pages give every
match after it exactly once. -/
theorem contains_walk (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (n : ℕ) (hn : 0 < n) :
    (∀ k c, walk ws fold key mk s f q n k c = (hits ws fold key mk s f q c).take (k * n)) ∧
    ∀ k c, (hits ws fold key mk s f q c).length ≤ k →
      walk ws fold key mk s f q n k c = hits ws fold key mk s f q c := by
  have hw : ∀ k c, walk ws fold key mk s f q n k c = (hits ws fold key mk s f q c).take (k * n) := by
    intro k
    induction k with
    | zero => intro c; simp [walk]
    | succ k ih =>
      intro c
      simp only [walk, page_eq]
      rcases hx : ((hits ws fold key mk s f q c).take n).getLast? with _ | x
      · rw [List.getLast?_eq_none_iff, List.take_eq_nil_iff] at hx
        rcases hx with hx | hx
        · omega
        · simp [hx]
      · simp only [Option.map_some, ih, hits_next ws fold key mk s f q c n x hx, ← List.take_add]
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

/-- Rule `contains_paging_write`: the pages are separate requests and the store may change between them (`s` before,
`s'` after; the same id names the same record in both, z0's ids being stable). With `c'` the next cursor of a page of
`s`:
(a) never repeated unless moved: a record given on that page comes back on a page of `s'` after `c'` only with a sort
key (of its masked view in `s'`) STRICTLY GREATER than the one it was given with; a record whose masked view is
unchanged is never given twice;
(b) never skipped unless moved: a match of `s` after `c` that the page did not give and whose masked view is the same
in `s'` (so it still matches, with the same order key) is among the matches of `s'` after `c'`, so (`contains_walk` from
`c'`) a walk on, over a store left unchanged, gives it. Step by step this holds across any number of writes.
Only a record whose masked view changed (its sort key moved past the cursor, or it was refused then listed again)
may be given twice or not at all (`contains_write_witness`); a UI picker must tolerate both. -/
theorem contains_paging_write (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s s' : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) (c' : K ×ₗ ℕ)
    (hc : (page ws fold key mk s f q c n).2 = some c') :
    (∀ x ∈ (page ws fold key mk s f q c n).1, ∀ k m', (x.1, m') ∈ (page ws fold key mk s' f q (some c') k).1 →
      key x.2 < key m') ∧
    ∀ p ∈ hits ws fold key mk s f q c, p ∉ (page ws fold key mk s f q c n).1 → p ∈ items mk s' →
      p ∈ hits ws fold key mk s' f q (some c') := by
  rw [page_eq] at hc ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hstrict : (hits ws fold key mk s f q c).Pairwise fun a b => kI key a < kI key b :=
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
  · have hd : p ∈ (hits ws fold key mk s f q c).drop n := by
      rw [← List.take_append_drop n (hits ws fold key mk s f q c)] at hp
      rcases List.mem_append.1 hp with h | h
      · exact absurd h hnp
      · exact h
    rw [← hits_next ws fold key mk s f q c n y hy, hits, List.mem_filter] at hd
    rw [hits, List.mem_filter, (ordr_perm key _).mem_iff]
    exact ⟨hp', hd.2⟩

lemma dropWhile_all {α : Type*} (ws : α → Bool) {l : List α} (h : ∀ x ∈ l, ws x = true) : l.dropWhile ws = [] := by
  simpa using List.dropWhile_append_of_pos (l₂ := []) h

/-- Rule `contains_empty_all`: a text with nothing left after the trim and the fold is no filter: the answer is the
unfiltered list. So is a text of white space only, for a fold that keeps the empty text empty. -/
theorem contains_empty_all (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    (asked ws fold q = [] → page ws fold key mk s f q c n = plain key mk s c n) ∧
    (fold [] = [] → (∀ a ∈ q, ws a = true) → page ws fold key mk s f q c n = plain key mk s c n) := by
  have h : asked ws fold q = [] → page ws fold key mk s f q c n = plain key mk s c n := fun hp => by
    simp [page, page', plain, sel, hp]
  refine ⟨h, fun h0 hq => h ?_⟩
  rw [asked, trim, dropWhile_all ws hq, List.rdropWhile_nil, h0]

/-- Rule `contains_no_extra_rows`: every item of a search's page is an item of the same person's unfiltered list after
the same cursor, with the same masked view. -/
theorem contains_no_extra_rows (ws : Char → Bool) (fold : Text → Text) (key : Row F → K)
    (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F) (q : Text) (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    ∀ x ∈ (page ws fold key mk s f q c n).1, x ∈ (plain key mk s c s.length).1 := by
  intro x hx
  rw [(contains_paging_stable ws fold key mk s f q c n).1] at hx
  have hx' := (List.mem_filter.1 (List.mem_of_mem_take hx)).1
  have hlen : (ordr key ((items mk s).filter (after key c))).length ≤ s.length := by
    rw [(ordr_perm key _).length_eq]
    refine le_trans (List.length_filter_le _ _) ?_
    simpa [items] using List.length_filterMap_le _ (List.range s.length)
  simp only [plain, List.take_of_length_le hlen]
  exact hx'

/-! ## Any part, the trim, typing on -/

/-- The fold keeps parts: a part of a text folds to a part of the folded text. A fold made letter by letter has it; one
that reads the place of a letter in the text has not (`head_fold_breaks`). -/
def KeepsParts (fold : Text → Text) : Prop := ∀ a b : Text, a <:+: b → fold a <:+: fold b

/-- A run that begins with a character outside `ws` is still in a text without the `ws` in front of it. -/
lemma infix_dropWhile {α : Type*} (ws : α → Bool) (h : α) (hh : ws h = false) (t : List α) :
    ∀ b : List α, h :: t <:+: b → h :: t <:+: b.dropWhile ws
  | [], hb => by simp at hb
  | x :: b, hb => by
    by_cases hx : ws x = true
    · rw [List.dropWhile_cons_of_pos hx]
      rcases List.infix_cons_iff.1 hb with hp | hi
      · rw [List.cons_prefix_cons] at hp
        rw [hp.1, hx] at hh; exact absurd hh (by simp)
      · exact infix_dropWhile ws h hh t b hi
    · rwa [List.dropWhile_cons_of_neg hx]

lemma dropWhile_mono {α : Type*} (ws : α → Bool) {a b : List α} (h : a <:+: b) :
    a.dropWhile ws <:+: b.dropWhile ws := by
  have h' : a.dropWhile ws <:+: b := (List.dropWhile_suffix ws).isInfix.trans h
  have hd := List.head?_dropWhile_not ws a
  rcases ha : a.dropWhile ws with _ | ⟨x, t⟩
  · exact List.nil_infix
  · rw [ha] at h' hd
    exact infix_dropWhile ws x (by simpa using hd) t b h'

lemma trim_infix (ws : Char → Bool) (q : Text) : trim ws q <:+: q :=
  (List.rdropWhile_prefix ws _).isInfix.trans (List.dropWhile_suffix ws).isInfix

lemma trim_mono (ws : Char → Bool) {a b : Text} (h : a <:+: b) : trim ws a <:+: trim ws b := by
  rw [trim, trim, List.rdropWhile, List.rdropWhile, List.reverse_infix]
  exact dropWhile_mono ws (List.reverse_infix.2 (dropWhile_mono ws h))

/-- Rule: "a search finds a record by any part of its value": for a fold that keeps parts, a record the caller may
list, is shown `f` of, and whose stored value holds the typed text anywhere (start, middle or end) is in the list. -/
theorem contains_part (ws : Char → Bool) (fold : Text → Text) (hk : KeepsParts fold) (key : Row F → K)
    (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F) (q v : Text) (hq : q <:+: v) (i : ℕ) (r : Row F)
    (vis : F → Bool) (hr : s[i]? = some r) (hv : mk r = some vis) (hf : vis f = true) (hrv : r.t f = some v) :
    (i, maskT vis r) ∈ (page ws fold key mk s f q none s.length).1 :=
  (contains_exact ws fold key mk s f q none i _).1.2
    ⟨r, vis, hr, hv, rfl, rfl, Or.inr ⟨hf, v, hrv, hk _ _ ((trim_infix ws q).trans hq)⟩⟩

/-- Rule: "white space around the typed text changes nothing": the same page and next cursor. -/
theorem contains_padded (ws : Char → Bool) (fold : Text → Text) (key : Row F → K) (mk : Row F → Option (F → Bool))
    (s : List (Row F)) (f : F) (a q b : Text) (ha : ∀ x ∈ a, ws x = true) (hb : ∀ x ∈ b, ws x = true)
    (c : Option (K ×ₗ ℕ)) (n : ℕ) :
    page ws fold key mk s f (a ++ q ++ b) c n = page ws fold key mk s f q c n := by
  have ht : trim ws (a ++ q ++ b) = trim ws q := by
    rw [trim, trim, List.append_assoc, List.dropWhile_append_of_pos ha, List.dropWhile_append]
    split_ifs with hq
    · rw [List.isEmpty_iff.1 hq, dropWhile_all ws hb]
    · rw [List.rdropWhile, List.rdropWhile, List.reverse_append,
        List.dropWhile_append_of_pos fun x hx => hb x (List.mem_reverse.1 hx)]
  have ha : asked ws fold (a ++ q ++ b) = asked ws fold q := by rw [asked, ht, asked]
  have hs : has ws fold (a ++ q ++ b) = has ws fold q := by funext v; cases v <;> simp only [has, ha]
  simp only [page, page', sel, hs, ha]

/-- Rule: "while a person types on, the list only narrows": for a fold that keeps parts, a match of a longer typed text
is a match of every part of it, white space at the ends or not. -/
theorem contains_narrows (ws : Char → Bool) (fold : Text → Text) (hk : KeepsParts fold) (key : Row F → K)
    (mk : Row F → Option (F → Bool)) (s : List (Row F)) (f : F) (q q' : Text) (h : q <:+: q')
    (c : Option (K ×ₗ ℕ)) : ∀ x ∈ hits ws fold key mk s f q' c, x ∈ hits ws fold key mk s f q c := by
  intro x hx
  have hi : asked ws fold q <:+: asked ws fold q' := hk _ _ (trim_mono ws h)
  simp only [hits, List.mem_filter, Bool.and_eq_true, sel, Bool.or_eq_true, List.isEmpty_iff] at hx ⊢
  refine ⟨hx.1, ?_, hx.2.2⟩
  rcases hx.2.1 with h0 | h1
  · rw [h0, List.infix_nil] at hi; exact Or.inl hi
  · right
    rcases hv : x.2.t f with _ | v
    · simp [hv, has] at h1
    · simp only [hv, has, decide_eq_true_eq] at h1 ⊢; exact hi.trans h1

/-! ## The pattern of `LIKE` and the bytes of a text -/

/-- PostgreSQL's `LIKE pattern ESCAPE '\'` on characters, under a byte order: `%` is any run, `_` any one character, `\`
makes the next character a letter (at the end of a pattern PostgreSQL gives an error: here, no match). -/
def like : Text → Text → Bool
  | [], v => v.isEmpty
  | '%' :: p, v => v.tails.any (like p)
  | '_' :: p, v => match v with
    | [] => false
    | _ :: v => like p v
  | ['\\'], _ => false
  | '\\' :: c :: p, v => match v with
    | [] => false
    | d :: v => c == d && like p v
  | c :: p, v => match v with
    | [] => false
    | d :: v => c == d && like p v

/-- The text as letters of a pattern: `\` before each `\`, `%` and `_`, in one pass. -/
def esc (q : Text) : Text := q.flatMap fun c => if c = '\\' ∨ c = '%' ∨ c = '_' then ['\\', c] else [c]

lemma like_esc (p : Text) : ∀ q v : Text, like (esc q ++ p) v = true ↔ ∃ w, v = q ++ w ∧ like p w = true
  | [], v => by simp [esc]
  | c :: q, v => by
    rcases v with _ | ⟨d, v⟩
    · by_cases hc : c = '\\' ∨ c = '%' ∨ c = '_'
      · simp [esc, hc, like]
      · have hc' := hc
        simp only [not_or] at hc'
        simp [esc, hc', like]
    · have step : like (esc (c :: q) ++ p) (d :: v) = (c == d && like (esc q ++ p) v) := by
        by_cases hc : c = '\\' ∨ c = '%' ∨ c = '_'
        · simp [esc, hc, like]
        · have hc' := hc
          simp only [not_or] at hc'
          simp [esc, hc', like]
      simp only [step, Bool.and_eq_true, beq_iff_eq, like_esc p q v, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, w, rfl, hw⟩; exact ⟨w, ⟨rfl, rfl⟩, hw⟩
      · rintro ⟨w, ⟨rfl, rfl⟩, hw⟩; exact ⟨rfl, w, rfl, hw⟩

/-- Rule: "the pattern `%` text `%`, the text escaped, is `contains`": a value matches it exactly when the text is one
run of it, whatever `%`, `_` and `\` the text holds. -/
theorem contains_like (q v : Text) : like ('%' :: (esc q ++ ['%'])) v = true ↔ q <:+: v := by
  have any : ∀ w, like ['%'] w = true := fun w => by
    simp only [like, List.any_eq_true, List.mem_tails]; exact ⟨[], List.nil_suffix, rfl⟩
  simp only [like, List.any_eq_true, List.mem_tails, like_esc, any, and_true]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, w, rfl⟩; exact ⟨a, w, by simp⟩
  · rintro ⟨a, w, rfl⟩; exact ⟨q ++ w, ⟨a, by simp⟩, w, rfl⟩

/-- The bytes of a text in UTF-8. -/
def bytes (q : Text) : List UInt8 := q.flatMap String.utf8EncodeChar

/-- A character's bytes are a first byte and then bytes that are no first byte. -/
lemma utf8_shape (c : Char) : ∃ h t, String.utf8EncodeChar c = h :: t ∧ h.IsUTF8FirstByte ∧
    ∀ b ∈ t, ¬ b.IsUTF8FirstByte := by
  have hg := fun i hi => @UInt8.isUTF8FirstByte_getElem_utf8EncodeChar c i hi
  rcases he : String.utf8EncodeChar c with _ | ⟨h, t⟩
  · exact absurd he String.utf8EncodeChar_ne_nil
  · simp only [he] at hg
    refine ⟨h, t, rfl, (hg 0 (by simp)).2 rfl, fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    simpa using (hg (i + 1) (by simpa using hi)).not.2 (by simp)

lemma utf8_free (a b : Char) (x y : List UInt8) (h : String.utf8EncodeChar a ++ x = String.utf8EncodeChar b ++ y) :
    a = b ∧ x = y := by
  have e := congrArg (fun l : List UInt8 => l.toByteArray.utf8DecodeChar? 0) h
  simp only [List.toByteArray_append, ByteArray.utf8DecodeChar?_utf8EncodeChar_append, Option.some.injEq] at e
  subst e
  exact ⟨rfl, List.append_cancel_left h⟩

lemma bytes_prefix : ∀ q v : Text, bytes q <+: bytes v → q <+: v
  | [], v, _ => List.nil_prefix
  | c :: q, [], h => by
    simp [bytes, String.utf8EncodeChar_ne_nil] at h
  | c :: q, d :: v, ⟨s, h⟩ => by
    rw [bytes, bytes, List.flatMap_cons, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := utf8_free _ _ _ _ h
    exact List.cons_prefix_cons.2 ⟨rfl, bytes_prefix q v ⟨s, h'⟩⟩

/-- Rule: "comparing the bytes is comparing the characters": in UTF-8 the bytes of a text hold the bytes of another
exactly when the text holds the other: a match never begins inside a character. -/
theorem contains_bytes (q v : Text) : bytes q <:+: bytes v ↔ q <:+: v := by
  constructor
  · intro h
    rcases q with _ | ⟨c, q⟩
    · exact List.nil_infix
    · obtain ⟨x, t, hx, hl, -⟩ := utf8_shape c
      induction v with
      | nil => simp [bytes, String.utf8EncodeChar_ne_nil] at h
      | cons d v ih =>
        obtain ⟨y, t', hy, -, ht'⟩ := utf8_shape d
        have hv : bytes (d :: v) = y :: (t' ++ bytes v) := by simp [bytes, hy]
        have hq : bytes (c :: q) = x :: (t ++ bytes q) := by simp [bytes, hx]
        rw [hv, List.infix_cons_iff, ← hv] at h
        rcases h with h | h
        · exact (bytes_prefix _ _ h).isInfix
        · refine List.infix_cons (ih ?_)
          rw [hq] at h ⊢
          have h2 := infix_dropWhile (fun b : UInt8 => !decide b.IsUTF8FirstByte) x (by simpa using hl) _ _ h
          rw [List.dropWhile_append_of_pos (by simpa using ht')] at h2
          exact h2.trans (List.dropWhile_suffix _).isInfix
  · rintro ⟨a, b, rfl⟩
    exact ⟨bytes a, bytes b, by simp [bytes]⟩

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

def isSp (c : Char) : Bool := c == ' '

def ids (p : List (ℕ × Row CF) × Option (ℕ ×ₗ ℕ)) : List ℕ := p.1.map (·.1)

/-- `fold0` keeps parts, as any fold made letter by letter: the hypothesis of `contains_part` and `contains_narrows`. -/
theorem fold0_keeps_parts : KeepsParts fold0 := by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨fold0 x, fold0 y, by simp [fold0]⟩

/-- Non-vacuity: `nguyen` finds `Trần Nguyên` (at the end) and `Nguyễn Văn An` (at the start), not the refused `Nguyễn
Thị Ba`; `văn a` finds a middle over two words, the words in another order (`an van`) nothing; `ng` finds three, one
per page, each page continuing after the last cursor; a filter on the hidden `note` with `guy` finds none though
record 2 stores `nguyen` there; an empty text, and one of spaces, lists what the unfiltered list lists. -/
theorem contains_witness :
    ids (page isSp fold0 keyL mkW s1 .name "nguyen".toList none 10) = [2, 0] ∧
    ids (page isSp fold0 keyL mkW s1 .name "văn a".toList none 10) = [0] ∧
    ids (page isSp fold0 keyL mkW s1 .name "an van".toList none 10) = [] ∧
    ids (page isSp fold0 keyL mkW s1 .name "NG".toList none 1) = [1] ∧
    (page isSp fold0 keyL mkW s1 .name "NG".toList none 1).2 = some (toLex (7, 1)) ∧
    ids (page isSp fold0 keyL mkW s1 .name "NG".toList (some (toLex (7, 1))) 1) = [2] ∧
    (walk isSp fold0 keyL mkW s1 .name "NG".toList 1 3 none).map (·.1) = [1, 2, 0] ∧
    (hits isSp fold0 keyL mkW s1 .name "NG".toList none).map (·.1) = [1, 2, 0] ∧
    (s1[2]?).bind (·.t .note) = some "nguyen".toList ∧
    page isSp fold0 keyL mkW s1 .note "guy".toList none 10 = ([], none) ∧
    ids (page isSp fold0 keyL mkW s1 .name [] none 10) = [1, 2, 0] ∧
    ids (page isSp fold0 keyL mkW s1 .name "  ".toList none 10) = [1, 2, 0] ∧
    ids (plain keyL mkW s1 none 10) = [1, 2, 0] := by
  have h : ids (page isSp fold0 keyL mkW s1 .note "guy".toList none 10) = [] ∧
      (page isSp fold0 keyL mkW s1 .note "guy".toList none 10).2 = none := by constructor <;> decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Prod.ext (List.map_eq_nil_iff.1 h.1) h.2, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- Before a write: `Ngô` (key 3) and `Nguyễn Bá` (key 9). -/
def t1 : List (Row CF) := [row "Ngô" "a", row "Nguyễn Bá" "b"]
/-- Record 0 renamed, its key 3 moves to 17, past the cursor `(3, 0)`; record 1 unchanged. -/
def t2 : List (Row CF) := [row "Ngô Bảo Châu Long" "a", row "Nguyễn Bá" "b"]
/-- Record 1 renamed `Ng`, its key 9 moves to 2, before the cursor `(3, 0)`. -/
def t3 : List (Row CF) := [row "Ngô" "a", row "Ng" "b"]

/-- Non-vacuity and the limits of `contains_paging_write`: `ng` in pages of one on `t1` gives
record 0, cursor `(3, 0)`. After the write `t2` the next page gives record 1 (unchanged, not skipped) AND record 0
again, with key 17 > 3 (a moved record repeats: (a) cannot say "never repeated"). After the write `t3` the next page
gives nothing: record 1, a match of `t1` after the page, moved before the cursor and is skipped (so (b) needs the
view unchanged). On `t1` itself the next page gives record 1 only. -/
theorem contains_write_witness :
    ids (page isSp fold0 keyL mkW t1 .name "ng".toList none 1) = [0] ∧
    (page isSp fold0 keyL mkW t1 .name "ng".toList none 1).2 = some (toLex (3, 0)) ∧
    ids (page isSp fold0 keyL mkW t1 .name "ng".toList (some (toLex (3, 0))) 2) = [1] ∧
    (hits isSp fold0 keyL mkW t1 .name "ng".toList none).map (·.1) = [0, 1] ∧
    ids (page isSp fold0 keyL mkW t2 .name "ng".toList (some (toLex (3, 0))) 2) = [1, 0] ∧
    ((page isSp fold0 keyL mkW t2 .name "ng".toList (some (toLex (3, 0))) 2).1.map fun p => keyL p.2) = [9, 17] ∧
    ids (page isSp fold0 keyL mkW t3 .name "ng".toList (some (toLex (3, 0))) 2) = [] := by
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

/-- Control (c): "the filter reads the stored value of a hidden field": `note guy` lists record 2 of `s1` (its hidden
note is `nguyen`) and nothing of `s1'`, so the answer tells the hidden note; z0's answers nothing in both. -/
theorem raw_filter_breaks :
    ids (page' (raw s1) isSp fold0 keyL mkW s1 .note "guy".toList none 10) = [2] ∧
    ids (page' (raw s1') isSp fold0 keyL mkW s1' .note "guy".toList none 10) = [] ∧
    ids (page isSp fold0 keyL mkW s1 .note "guy".toList none 10) = [] ∧
    ids (page isSp fold0 keyL mkW s1' .note "guy".toList none 10) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Every record listed, the read rows ignored. -/
def mkAll : Row CF → Option (CF → Bool) := fun _ => some (· == .name)

/-- Control (`contains_no_extra_rows`): "the list ignores the read rows": `nguyen` gives the refused record 3 too, which
the same person's unfiltered list does not have. -/
theorem no_admit_breaks :
    ids (page isSp fold0 keyL mkAll s1 .name "nguyen".toList none 10) = [2, 0, 3] ∧
    ids (plain keyL mkW s1 none 10) = [1, 2, 0] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Control ((b)): "fold applied to the value only": `Văn` misses `Nguyễn Văn An`, which the law lists (its folded
value holds the folded text); z0 lists it. -/
theorem fold_one_side_breaks :
    ids (pageWith (fun p => has isSp id "Văn".toList ((p.2.t .name).map fold0)) (after keyL none) keyL mkW s1 10) = []
      ∧ fold0 "Văn".toList <:+: fold0 "Nguyễn Văn An".toList ∧
    ids (page isSp fold0 keyL mkW s1 .name "Văn".toList none 10) = [0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Control (`contains_part`): "the comparison is the first letters": `nguyen` misses `Trần Nguyên`, whose shown value
holds it; z0 lists it. -/
theorem first_letters_breaks :
    ids (pageWith (fun p => (p.2.t .name).any fun v => (fold0 "nguyen".toList).isPrefixOf (fold0 v)) (after keyL none)
      keyL mkW s1 10) = [0] ∧
    ids (page isSp fold0 keyL mkW s1 .name "nguyen".toList none 10) = [2, 0] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A fold that reads the place of a letter: `fold0`, then the first letter of the text in upper case. -/
def foldH (t : Text) : Text := match fold0 t with
  | [] => []
  | c :: r => c.toUpper :: r

/-- Control (`contains_part` and `contains_narrows`, their hypothesis): "any one function on both sides is enough" is true of the first letters
and false of a part: `foldH` keeps every first part of a text, so a search by the first letters finds `Nguyễn Văn An` by
`nguyen`, as it should; the same fold loses `van an`, a part of that value, because the typed text begins a text
and the stored one does not. -/
theorem head_fold_breaks :
    (∀ a b : Text, foldH a <+: foldH (a ++ b)) ∧ ¬ KeepsParts foldH ∧
    foldH "nguyen".toList <+: foldH "Nguyễn Văn An".toList ∧
    fold0 "van an".toList <:+: fold0 "Nguyễn Văn An".toList ∧
    ids (page isSp foldH keyL mkW s1 .name "nguyen van an".toList none 10) = [0] ∧
    ids (page isSp foldH keyL mkW s1 .name "van an".toList none 10) = [] ∧
    ids (page isSp fold0 keyL mkW s1 .name "van an".toList none 10) = [0] := by
  refine ⟨fun a b => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases a with _ | ⟨c, a⟩
    · exact List.nil_prefix
    · exact ⟨fold0 b, by simp [foldH, fold0]⟩
  · exact absurd (h "b".toList "ab".toList ⟨"a".toList, [], by decide⟩) (by decide +kernel)
  all_goals decide +kernel

/-- Control (`contains_padded`): "the typed text is not trimmed" (the page with no character
read as white space): `van an` finds record 0, and the space a person types after it loses it; z0 keeps it. -/
theorem no_trim_breaks :
    ids (page (fun _ => false) fold0 keyL mkW s1 .name "van an".toList none 10) = [0] ∧
    ids (page (fun _ => false) fold0 keyL mkW s1 .name "van an ".toList none 10) = [] ∧
    ids (page isSp fold0 keyL mkW s1 .name "van an ".toList none 10) = [0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Control (`contains_like`): "the text goes into the pattern as it is", or escaped in the wrong order (`%` and `_`
first, then `\`): `a_` finds `ab`, which does not hold it, and `5%` misses `5%`; escaped in one pass, neither. -/
theorem like_raw_breaks :
    like "%a_%".toList "ab".toList = true ∧ ¬ "a_".toList <:+: "ab".toList ∧
    like ('%' :: (esc "a_".toList ++ ['%'])) "ab".toList = false ∧
    like "%5\\\\%%".toList "5%".toList = false ∧ like ('%' :: (esc "5%".toList ++ ['%'])) "5%".toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A code of two letters, as two bytes and one byte of an old double-byte code: `true` is `83 41`, `false` is `41`. -/
def dbl (q : List Bool) : List ℕ := q.flatMap fun c => if c then [0x83, 0x41] else [0x41]

/-- Control (`contains_bytes`): "no character's bytes begin another's, so bytes may be compared" is true of the first
letters and false of a part: in the code `dbl` the bytes begin alike exactly when the texts do, and yet the bytes of
one letter lie inside the other letter. UTF-8 needs its marked first bytes for a part. -/
theorem code_free_breaks :
    (∀ q v : List Bool, dbl q <+: dbl v ↔ q <+: v) ∧ dbl [false] <:+: dbl [true] ∧ ¬ [false] <:+: [true] := by
  refine ⟨fun q => ?_, ⟨[0x83], [], by decide⟩, by decide⟩
  induction q with
  | nil => simp [dbl]
  | cons c q ih =>
    rintro (_ | ⟨d, v⟩)
    · cases c <;> simp [dbl]
    · have := ih v
      simp only [dbl] at this
      cases c <;> cases d <;> simp [dbl, List.cons_prefix_cons, this]

/-- One sort key for every record: all ties, ordered by id. -/
def key0 : Row CF → ℕ := fun _ => 0

/-- "After the cursor" on the sort key only, ties not broken by id. -/
def aftK (c : Option (ℕ ×ₗ ℕ)) (p : ℕ × Row CF) : Bool := c.all fun c => decide ((ofLex c).1 < key0 p.2)

/-- Control (`contains_paging_stable`): "the cursor compares the sort key only": with pages of one, `NG` gives record 0
and the cursor `(0, 0)`; the next page then skips record 1, a match; z0's next page gives it. -/
theorem key_cursor_breaks :
    ids (page isSp fold0 key0 mkW s1 .name "NG".toList none 1) = [0] ∧
    (page isSp fold0 key0 mkW s1 .name "NG".toList none 1).2 = some (toLex (0, 0)) ∧
    ids (pageWith (fun p => sel isSp fold0 "NG".toList .name p.2) (aftK (some (toLex (0, 0)))) key0 mkW s1 1) = [] ∧
    ids (page isSp fold0 key0 mkW s1 .name "NG".toList (some (toLex (0, 0))) 1) = [1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `s1` with a record whose name is NULL. -/
def s2 : List (Row CF) := s1 ++ [⟨fun _ => none⟩]

/-- Control (`contains_empty_all`): "an empty text means not NULL": it drops record 4 (NULL name), which the
unfiltered list has; z0's empty text lists what the unfiltered list lists. -/
theorem empty_nonnull_breaks :
    ids (pageWith (fun p => has isSp fold0 [] (p.2.t .name)) (after keyL none) keyL mkW s2 10) = [1, 2, 0] ∧
    ids (plain keyL mkW s2 none 10) = [4, 1, 2, 0] ∧
    ids (page isSp fold0 keyL mkW s2 .name [] none 10) = [4, 1, 2, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.Contains

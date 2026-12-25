import Mathlib.Tactic

/-!
# Path: the ancestors along one parent pointer, as `WITH RECURSIVE … UNION` computes them, bounded by a depth K

Source: `docs/policy-engine-draft.md` §5 of the hub: `{"path": {"resource", "key", "edge", "from"}}` is `from` and every
ancestor along one declared edge; a cycle still stops; an empty `from` gives the empty list. Round table 57, decision 2
(Calvin, 2026-12-05): a walk takes at most K steps (setting `z0.policy.path_depth`, default 64); a node not yet seen
after K steps makes the list not computable; a chain ending exactly at step K is valid; a cycle still stops; a write
that sets a parent is checked against K, the moved subtree included. `down` walks a self edge the other way.

Model. The store of a resource is the finite list `E` of the `(id, parent)` pairs a walk reads (`Cond3.walk`: every
row of a self edge, a soft-deleted one included; the live rows of a join resource, `id` its child edge; a row with an
empty id or parent gives no pair). The query

    WITH RECURSIVE up(id) AS (SELECT s FROM seeds WHERE s IS NOT NULL
      UNION SELECT p.parent FROM store p JOIN up ON p.id = up.id WHERE p.parent IS NOT NULL) SELECT id FROM up

is evaluated as PostgreSQL 18 documents for `UNION` (7.8.2.2): the working table starts as the seeds without
duplicates; each round runs the recursive term on the working table, drops duplicates and every row already in the
result, appends what is left to the result and makes it the next working table; it stops when the working table is
empty. `iter E seeds k` is that state after `k` rounds; `pgPath` reads the result after `|E| + 1` rounds, and
`path_stops` proves the working table is empty by then, so this is the result PostgreSQL returns: the closure.

Depth. `ReachN E seeds n y`: a walk of exactly `n` edges from a seed to `y`; after `k` rounds the result is the rows
within `k` edges and the working table the rows whose shortest walk has exactly `k` edges (`iter_mem`). `pathK E seeds K`
runs `K + 1` rounds: computable (`some`) iff the working table is then empty, that is iff no row's shortest walk has
`K + 1` edges (`pathK_refuses_iff`). The SQL z0 emits is the level query `levelCTE`, one row per level, which extends
each id once (`iter` itself; a `UNION` over `(id, d)` cannot drop an id met at an earlier level):

    WITH RECURSIVE up(f, r, d) AS (
      SELECT a, a, 0 FROM (SELECT coalesce(array_agg(DISTINCT x), '{}') FROM seeds t(x) WHERE x IS NOT NULL) s(a)
      UNION ALL
      SELECT n.f, up.r || n.f, up.d + 1 FROM up CROSS JOIN LATERAL (
        SELECT array_agg(y) FROM (SELECT p.parent FROM store p WHERE p.id = ANY(up.f) AND p.parent IS NOT NULL
                                  EXCEPT SELECT unnest(up.r)) z(y)) n(f)
      WHERE up.d <= K AND n.f IS NOT NULL)
    SELECT r, d FROM up ORDER BY d DESC LIMIT 1   -- members r; computable iff d <= K

modelled as `UNION ALL` rounds (`levelWork`, `levelTerm`: the `EXCEPT` is `exceptNext`, `round`'s new rows); round `k`
is `iter`'s round `k` while the frontier is not empty and `k ≤ K + 1` (`levelWork_iter`). Down: the walk over the
swapped edges, the same query with `parent` and `id` exchanged. A write: `reparent E c p` sets the parent of `c` to `p` (a create is the case where `c` has no row).

Laws: `path_spec` (the result is exactly the reflexive-transitive closure of the seeds along the edge),
`path_stops` (on every store, cycles included, the working table is empty after `|E| + 1` rounds and the state never
changes again), `path_nil` (no seed, no row); `pathK_agrees` (a computable bounded walk is `pgPath`, so `path_spec`),
`pathK_refuses_iff`, `pathK_isSome_iff`, `pathK_big` (K ≥ |E| always computes), `pathK_exact` (a chain of exactly K
steps computes, K + 1 refuses), `pathK_cycle_stops`, `level_stops` (the level query stops after `K + 2` rounds, for every
new frontier), `levelCTE_agrees` (the level query is `pathK`, list and flag), `level_agree` (seeds with the same
members: same flag, same members), `down_reverses` and `down_reverses_K` (`x` is above `r` iff `r` is below `x`), `reparent_keeps_depth` (every
upward walk computable before and `up(p) + 1 + height(c) ≤ K` → every upward walk computable after), `down_of_up` and
`down_within` (then every downward walk computes too: the check keeps every walk, up and down). Witnesses: `cycle_story`,
`reparent_story`. Controls:
`union_all_breaks` (`UNION ALL` never stops on a cycle), `depth_limit_breaks` and `pathK_truncate_breaks` (a truncated
walk taken as a value misses an ancestor), `pathK_rounds_K_breaks` (checking after K rounds refuses a chain of exactly
K), `level_except_breaks` (a frontier not taken `EXCEPT` the result refuses a cycle within K),
`level_flag_round_breaks` (the flag `d < K` refuses a chain of exactly K; K rounds with the flag `d <= K` return a
truncated walk), `down_live_only_breaks` (down over the
live rows while up walks deleted ones loses a descendant), `reparent_parent_only_breaks` (checking `up(p) + 1 ≤ K` alone
accepts a leaf at K + 1), `down_within_breaks` (without the sum, a walk down refuses after the write).

Assumed of PostgreSQL 18, checked by a Go test, not proved: the evaluation above (7.8.2.2), and that the recursive term
joins on equality of ids. Of the level query: `UNION ALL` runs the recursive term on the last round's rows only;
`EXCEPT` is set difference with no duplicate; `array_agg` over no row is NULL (so `n.f IS NOT NULL` stops the walk on an
empty frontier) and the anchor's `coalesce(…, '{}')` makes it never NULL (one anchor row, even with no seed); `= ANY`
and `unnest` read an array as a set, so its order is irrelevant (the laws read members only: `level_agree`); `||`
appends; `ORDER BY d DESC LIMIT 1` takes the row of the greatest level (one row per level). Assumed of the world (`reparent_keeps_depth`): ids are unique in the store (the primary key, a
self edge: `hk`); the two walks of the check read the store before the row changes, inside the same SERIALIZABLE write
as the change; the depth is checked on every write that sets the parent. Join resources (several parents) have no
write-time law: read-time K only.
-/
namespace Z0laws.Path

variable {α : Type} [DecidableEq α]

/-- The recursive term on the working rows `w`: the parent of every stored row whose id is in `w`. -/
def step (E : List (α × α)) (w : List α) : List α := E.filterMap fun e => if e.1 ∈ w then some e.2 else none

/-- One round: the new rows are the parents not already in the result, without duplicates. -/
def round (E : List (α × α)) (s : List α × List α) : List α × List α :=
  let n := ((step E s.2).filter (· ∉ s.1)).dedup
  (s.1 ++ n, n)

/-- The state `(result, working table)` after `k` rounds. -/
def iter (E : List (α × α)) (seeds : List α) : ℕ → List α × List α
  | 0 => (seeds.dedup, seeds.dedup)
  | k + 1 => round E (iter E seeds k)

/-- The rows of the query. -/
def pgPath (E : List (α × α)) (seeds : List α) : List α := (iter E seeds (E.length + 1)).1

/-- `x` has the parent `y` in the store. -/
def Edge (E : List (α × α)) (x y : α) : Prop := (x, y) ∈ E

/-- `y` is a seed or an ancestor of a seed. -/
def Reach (E : List (α × α)) (seeds : List α) (y : α) : Prop :=
  ∃ a ∈ seeds, Relation.ReflTransGen (Edge E) a y

lemma mem_step (E : List (α × α)) (w : List α) (y : α) : y ∈ step E w ↔ ∃ x ∈ w, (x, y) ∈ E := by
  simp only [step, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨x, y'⟩, he, hx, rfl⟩; exact ⟨x, hx, he⟩
  · rintro ⟨x, hx, he⟩; exact ⟨(x, y), he, hx, rfl⟩

lemma mem_round_new (E : List (α × α)) (s : List α × List α) (y : α) :
    y ∈ (round E s).2 ↔ y ∉ s.1 ∧ ∃ x ∈ s.2, (x, y) ∈ E := by
  simp [round, List.mem_dedup, mem_step, and_comm]

lemma mem_round_res (E : List (α × α)) (s : List α × List α) (y : α) :
    y ∈ (round E s).1 ↔ y ∈ s.1 ∨ y ∈ (round E s).2 := by
  simp [round]

/-- The working table is part of the result. -/
lemma work_sub (E : List (α × α)) (seeds : List α) : ∀ k, ∀ x ∈ (iter E seeds k).2, x ∈ (iter E seeds k).1
  | 0, _, h => h
  | _ + 1, x, h => (mem_round_res E _ x).2 (Or.inr h)

lemma res_mono (E : List (α × α)) (seeds : List α) (k : ℕ) (x : α) (h : x ∈ (iter E seeds k).1) :
    x ∈ (iter E seeds (k + 1)).1 := (mem_round_res E _ x).2 (Or.inl h)

lemma seeds_sub (E : List (α × α)) (seeds : List α) (a : α) (ha : a ∈ seeds) : ∀ k, a ∈ (iter E seeds k).1
  | 0 => by simp [iter, ha]
  | k + 1 => res_mono E seeds k a (seeds_sub E seeds a ha k)

/-- Every row of the result is reached from a seed. -/
lemma res_sound (E : List (α × α)) (seeds : List α) : ∀ k, ∀ y ∈ (iter E seeds k).1, Reach E seeds y
  | 0, y, h => ⟨y, by simpa [iter] using h, .refl⟩
  | k + 1, y, h => by
      rcases (mem_round_res E _ y).1 h with h | h
      · exact res_sound E seeds k y h
      · obtain ⟨-, x, hx, he⟩ := (mem_round_new E _ y).1 h
        obtain ⟨a, ha, hr⟩ := res_sound E seeds k x (work_sub E seeds k x hx)
        exact ⟨a, ha, hr.tail he⟩

/-- A row of the result not in the working table has all its parents in the result. -/
lemma done_closed (E : List (α × α)) (seeds : List α) : ∀ k, ∀ x ∈ (iter E seeds k).1,
    x ∈ (iter E seeds k).2 ∨ ∀ y, (x, y) ∈ E → y ∈ (iter E seeds k).1
  | 0, x, h => Or.inl h
  | k + 1, x, h => by
      rcases (mem_round_res E _ x).1 h with hx | hx
      · right; intro y he
        change y ∈ (round E (iter E seeds k)).1
        rw [mem_round_res]
        rcases done_closed E seeds k x hx with hw | hc
        · by_cases hy : y ∈ (iter E seeds k).1
          · exact Or.inl hy
          · exact Or.inr ((mem_round_new E _ y).2 ⟨hy, x, hw, he⟩)
        · exact Or.inl (hc y he)
      · exact Or.inl hx

/-- Once the working table is empty the result holds every ancestor of every seed. -/
lemma res_complete (E : List (α × α)) (seeds : List α) (k : ℕ) (hw : (iter E seeds k).2 = []) (y : α)
    (hy : Reach E seeds y) : y ∈ (iter E seeds k).1 := by
  obtain ⟨a, ha, hr⟩ := hy
  induction hr with
  | refl => exact seeds_sub E seeds a ha k
  | tail _ he ih =>
      rcases done_closed E seeds k _ ih with h | h
      · simp [hw] at h
      · exact h _ he

/-- An empty working table stays empty and the result stays as it is. -/
lemma round_empty (E : List (α × α)) (s : List α × List α) (h : s.2 = []) : round E s = s := by
  obtain ⟨r, w⟩ := s; subst h; simp [round, step]

lemma iter_fixed (E : List (α × α)) (seeds : List α) (k : ℕ) (h : (iter E seeds k).2 = []) :
    ∀ j, k ≤ j → iter E seeds j = iter E seeds k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [iter, ih, round_empty E _ h]

/-- The parents in the store: every row a round can add that is not a seed. -/
def parents (E : List (α × α)) : Finset α := (E.map Prod.snd).toFinset

/-- The measure: how many parents the result already holds. -/
def size (E : List (α × α)) (seeds : List α) (k : ℕ) : ℕ := ((iter E seeds k).1.toFinset ∩ parents E).card

lemma size_grows (E : List (α × α)) (seeds : List α) (k : ℕ) (h : (iter E seeds (k + 1)).2 ≠ []) :
    size E seeds k < size E seeds (k + 1) := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hn, x, -, he⟩ := (mem_round_new E _ y).1 hy
  unfold size
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_inter, List.mem_toFinset, parents, List.mem_map]
      exact ⟨work_sub E seeds _ y hy, (x, y), he, rfl⟩
    · simp only [Finset.mem_inter, List.mem_toFinset, not_and]; exact fun h' => absurd h' hn
  · intro z; simp only [Finset.mem_inter, List.mem_toFinset]
    exact fun ⟨h1, h2⟩ => ⟨res_mono E seeds k z h1, h2⟩

lemma work_nil_succ (E : List (α × α)) (seeds : List α) (k : ℕ) (h : (iter E seeds k).2 = []) :
    (iter E seeds (k + 1)).2 = [] := by
  rw [iter_fixed E seeds k h (k + 1) (by omega), h]

lemma size_or_stop (E : List (α × α)) (seeds : List α) :
    ∀ k, (iter E seeds (k + 1)).2 = [] ∨ k + 1 ≤ size E seeds (k + 1)
  | 0 => by
      by_cases h : (iter E seeds 1).2 = []
      · exact Or.inl h
      · exact Or.inr (by have := size_grows E seeds 0 h; omega)
  | k + 1 => by
      by_cases h : (iter E seeds (k + 2)).2 = []
      · exact Or.inl h
      · right
        rcases size_or_stop E seeds k with h' | h'
        · exact absurd (work_nil_succ E seeds _ h') h
        · have := size_grows E seeds (k + 1) h; omega

/-- **path_stops.** On every store, a cycle included, the working table is empty after `|E| + 1` rounds, and from then
on the state never changes: the query stops, and `pgPath` is its result. -/
theorem path_stops (E : List (α × α)) (seeds : List α) :
    (iter E seeds (E.length + 1)).2 = [] ∧ ∀ j, E.length + 1 ≤ j → iter E seeds j = iter E seeds (E.length + 1) := by
  have hw : (iter E seeds (E.length + 1)).2 = [] := by
    rcases size_or_stop E seeds E.length with h | h
    · exact h
    · have h1 : size E seeds (E.length + 1) ≤ (parents E).card := Finset.card_le_card Finset.inter_subset_right
      have h2 : (parents E).card ≤ E.length := by
        unfold parents; exact (List.toFinset_card_le _).trans (by simp)
      omega
  exact ⟨hw, iter_fixed E seeds _ hw⟩

/-- **path_spec.** The rows of the query are exactly the seeds and every ancestor of a seed along the edge: the
reflexive-transitive closure. -/
theorem path_spec (E : List (α × α)) (seeds : List α) (y : α) : y ∈ pgPath E seeds ↔ Reach E seeds y :=
  ⟨res_sound E seeds _ y, res_complete E seeds _ (path_stops E seeds).1 y⟩

/-- **path_nil.** No seed (an empty `from`): no row. -/
theorem path_nil (E : List (α × α)) : pgPath E ([] : List α) = [] := by
  rcases h : pgPath E ([] : List α) with _ | ⟨y, _⟩
  · rfl
  · obtain ⟨a, ha, -⟩ := (path_spec E [] y).1 (h ▸ List.mem_cons_self ..); cases ha

/-- Seeds with the same members give the same rows. -/
lemma path_congr (E : List (α × α)) (s t : List α) (h : ∀ a, a ∈ s ↔ a ∈ t) (y : α) :
    y ∈ pgPath E s ↔ y ∈ pgPath E t := by
  simp only [path_spec, Reach, h]

/-! ## Witness and controls -/

/-- **cycle_story.** Folder 1 has parent 2 and 2 has parent 1 (a folder moved under its own child), 3 has parent 1:
from 3 the query returns 3, 1, 2 and stops after two rounds. -/
theorem cycle_story :
    pgPath [(1, 2), (2, 1), (3, 1)] [3] = [3, 1, 2] ∧ (iter [(1, 2), (2, 1), (3, 1)] [3] 3).2 = [] := by
  decide

/-- `UNION ALL`: every round's rows become the next working table, nothing is dropped. -/
def iterAll (E : List (α × α)) (seeds : List α) : ℕ → List α
  | 0 => seeds
  | k + 1 => step E (iterAll E seeds k)

/-- **union_all_breaks.** A record that is its own parent: with `UNION ALL` the working table is never empty, the query
never stops. -/
theorem union_all_breaks : ∀ k, iterAll [((1 : ℕ), 1)] [1] k = [1]
  | 0 => rfl
  | k + 1 => by simp [iterAll, union_all_breaks k, step]

/-- **depth_limit_breaks.** 1 under 2 under 3: one round (a depth limit of 1) misses 3, which the closure holds. -/
theorem depth_limit_breaks :
    3 ∉ (iter [((1 : ℕ), 2), (2, 3)] [1] 1).1 ∧ 3 ∈ pgPath [((1 : ℕ), 2), (2, 3)] [1] := by
  decide

/-! ## Depth K (round table 57, decision 2) -/

/-- `y` is reached from a seed by a walk of exactly `n` edges. -/
def ReachN (E : List (α × α)) (seeds : List α) : ℕ → α → Prop
  | 0, y => y ∈ seeds
  | n + 1, y => ∃ x, ReachN E seeds n x ∧ (x, y) ∈ E

/-- After `k` rounds the result holds the rows within `k` edges of a seed, and the working table the rows whose
shortest walk has exactly `k` edges. -/
lemma iter_mem (E : List (α × α)) (seeds : List α) : ∀ k,
    (∀ y, y ∈ (iter E seeds k).1 ↔ ∃ n ≤ k, ReachN E seeds n y) ∧
    (∀ y, y ∈ (iter E seeds k).2 ↔ ReachN E seeds k y ∧ ∀ n < k, ¬ ReachN E seeds n y)
  | 0 => ⟨fun y => by simp [iter, ReachN], fun y => by simp [iter, ReachN]⟩
  | k + 1 => by
      obtain ⟨hr, hw⟩ := iter_mem E seeds k
      have hw' : ∀ y, y ∈ (round E (iter E seeds k)).2 ↔
          ReachN E seeds (k + 1) y ∧ ∀ n < k + 1, ¬ ReachN E seeds n y := by
        intro y
        rw [mem_round_new, hr]
        constructor
        · rintro ⟨hn, x, hx, he⟩
          exact ⟨⟨x, ((hw x).1 hx).1, he⟩, fun n hn' h => hn ⟨n, by omega, h⟩⟩
        · rintro ⟨⟨x, hx, he⟩, hmin⟩
          exact ⟨fun ⟨n, hn, h⟩ => hmin n (by omega) h, x,
            (hw x).2 ⟨hx, fun n hn h => hmin (n + 1) (by omega) ⟨x, h, he⟩⟩, he⟩
      refine ⟨fun y => ?_, hw'⟩
      change y ∈ (round E (iter E seeds k)).1 ↔ _
      rw [mem_round_res, hr, hw']
      constructor
      · rintro (⟨n, hn, h⟩ | ⟨h, -⟩)
        · exact ⟨n, by omega, h⟩
        · exact ⟨k + 1, le_rfl, h⟩
      · rintro ⟨n, hn, h⟩
        by_cases hk : ∃ m ≤ k, ReachN E seeds m y
        · exact Or.inl hk
        · right
          push Not at hk
          obtain rfl : n = k + 1 := by by_contra hne; exact hk n (by omega) h
          exact ⟨h, fun m hm => hk m (by omega)⟩

omit [DecidableEq α] in
/-- Reached along the edge is reached by a walk of some length. -/
lemma reach_iff (E : List (α × α)) (seeds : List α) (y : α) : Reach E seeds y ↔ ∃ n, ReachN E seeds n y := by
  constructor
  · rintro ⟨a, ha, hr⟩
    induction hr with
    | refl => exact ⟨0, ha⟩
    | tail _ he ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, _, h, he⟩
  · rintro ⟨n, h⟩
    induction n generalizing y with
    | zero => exact ⟨y, h, .refl⟩
    | succ n ih =>
        obtain ⟨x, hx, he⟩ := h
        obtain ⟨a, ha, hr⟩ := ih x hx
        exact ⟨a, ha, hr.tail he⟩

/-- The walk bounded by `K`: `K + 1` rounds; computable iff the working table is then empty. -/
def pathK (E : List (α × α)) (seeds : List α) (K : ℕ) : Option (List α) :=
  if (iter E seeds (K + 1)).2 = [] then some (iter E seeds (K + 1)).1 else none

/-- **pathK_agrees.** A computable bounded walk is the query's result, so the closure (`path_spec`). -/
theorem pathK_agrees (E : List (α × α)) (seeds : List α) (K : ℕ) (l : List α) (h : pathK E seeds K = some l) :
    l = pgPath E seeds ∧ ∀ y, y ∈ l ↔ Reach E seeds y := by
  unfold pathK at h
  split_ifs at h with hw
  cases h
  have : iter E seeds (K + 1) = iter E seeds (E.length + 1) := by
    rcases le_total (K + 1) (E.length + 1) with hle | hle
    · exact (iter_fixed E seeds _ hw _ hle).symm
    · exact (path_stops E seeds).2 _ hle
  refine ⟨by rw [this]; rfl, fun y => ?_⟩
  rw [this]; exact path_spec E seeds y

/-- **pathK_refuses_iff.** The bounded walk is not computable iff some row's shortest walk has exactly `K + 1` edges: a
row not yet seen is found at round `K + 1`. -/
theorem pathK_refuses_iff (E : List (α × α)) (seeds : List α) (K : ℕ) :
    pathK E seeds K = none ↔ ∃ y, ReachN E seeds (K + 1) y ∧ ∀ n ≤ K, ¬ ReachN E seeds n y := by
  unfold pathK
  split_ifs with hw
  · simp only [false_iff, not_exists, not_and]
    intro y hy hmin
    have := ((iter_mem E seeds (K + 1)).2 y).2 ⟨hy, fun n hn => hmin n (by omega)⟩
    simp [hw] at this
  · simp only [true_iff]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hw
    obtain ⟨h1, h2⟩ := ((iter_mem E seeds (K + 1)).2 y).1 hy
    exact ⟨y, h1, fun n hn => h2 n (by omega)⟩

/-- **pathK_isSome_iff.** The bounded walk is computable iff every row reached is reached within `K` edges. -/
theorem pathK_isSome_iff (E : List (α × α)) (seeds : List α) (K : ℕ) :
    (pathK E seeds K).isSome ↔ ∀ n y, ReachN E seeds n y → ∃ m ≤ K, ReachN E seeds m y := by
  rw [← Option.ne_none_iff_isSome, Ne, pathK_refuses_iff]
  constructor
  · intro hc n
    induction n with
    | zero => exact fun y h => ⟨0, by omega, h⟩
    | succ n ih =>
        rintro y ⟨x, hx, he⟩
        obtain ⟨m, hm, h⟩ := ih x hx
        by_cases hmK : m + 1 ≤ K
        · exact ⟨m + 1, hmK, x, h, he⟩
        · by_contra hn
          push Not at hn
          obtain rfl : m = K := by omega
          exact hc ⟨y, ⟨x, h, he⟩, fun n hn' h' => hn n hn' h'⟩
  · rintro h ⟨y, hy, hmin⟩
    obtain ⟨m, hm, h'⟩ := h _ y hy
    exact hmin m hm h'

/-- **pathK_big.** With `K ≥ |E|` every walk is computable: the bound only refuses a store deeper than `K`. -/
theorem pathK_big (E : List (α × α)) (seeds : List α) (K : ℕ) (hK : E.length ≤ K) : (pathK E seeds K).isSome := by
  have hw : (iter E seeds (K + 1)).2 = [] := by
    rw [(path_stops E seeds).2 _ (by omega)]; exact (path_stops E seeds).1
  simp [pathK, hw]

/-- The chain `0 → 1 → … → K`: `i` has the parent `i + 1`. -/
def chain (K : ℕ) : List (ℕ × ℕ) := (List.range K).map fun i => (i, i + 1)

lemma reachN_chain (K : ℕ) : ∀ n y, ReachN (chain K) [0] n y ↔ y = n ∧ n ≤ K
  | 0, y => by simp [ReachN]
  | n + 1, y => by
      change (∃ x, ReachN (chain K) [0] n x ∧ (x, y) ∈ chain K) ↔ _
      simp only [reachN_chain K n]
      simp only [chain, List.mem_map, List.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨x, ⟨rfl, -⟩, i, hi, rfl, rfl⟩; omega
      · rintro ⟨rfl, h⟩; exact ⟨n, ⟨rfl, by omega⟩, n, by omega, rfl, rfl⟩

/-- **pathK_exact.** A chain of exactly `K` steps computes and holds its top `K`; a chain of `K + 1` steps refuses. -/
theorem pathK_exact (K : ℕ) :
    (pathK (chain K) [0] K).isSome ∧ (∀ l, pathK (chain K) [0] K = some l → K ∈ l) ∧
      pathK (chain (K + 1)) [0] K = none := by
  refine ⟨(pathK_isSome_iff _ _ _).2 fun n y h => ⟨n, ((reachN_chain K n y).1 h).2, h⟩, fun l hl => ?_, ?_⟩
  · rw [(pathK_agrees _ _ _ l hl).2, reach_iff]
    exact ⟨K, (reachN_chain K K K).2 ⟨rfl, le_rfl⟩⟩
  · rw [pathK_refuses_iff]
    refine ⟨K + 1, (reachN_chain _ _ _).2 ⟨rfl, le_rfl⟩, fun n hn h => ?_⟩
    have := ((reachN_chain _ _ _).1 h).1; omega

/-- **pathK_cycle_stops.** `cycle_story` with `K = 2` computes all three folders; a record its own parent with `K = 0`
computes; and on every store a `K ≥ |E|` computes (`pathK_big`), cycles included. -/
theorem pathK_cycle_stops :
    pathK [(1, 2), (2, 1), (3, 1)] [3] 2 = some [3, 1, 2] ∧ pathK [((1 : ℕ), 1)] [1] 0 = some [1] ∧
      ∀ (E : List (ℕ × ℕ)) seeds K, E.length ≤ K → (pathK E seeds K).isSome :=
  ⟨by decide, by decide, fun E seeds K => pathK_big E seeds K⟩

/-- **pathK_rounds_K_breaks.** Checking the working table after `K` rounds instead of `K + 1` refuses the chain of
exactly `K` steps, which `pathK_exact` computes. -/
theorem pathK_rounds_K_breaks (K : ℕ) : (iter (chain K) [0] K).2 ≠ [] := by
  intro h
  have := ((iter_mem (chain K) [0] K).2 K).2 ⟨(reachN_chain K K K).2 ⟨rfl, le_rfl⟩,
    fun n hn h' => by have := ((reachN_chain K n K).1 h').1; omega⟩
  simp [h] at this

/-- **pathK_truncate_breaks.** The rows within `K` steps taken as the value (no refusal) miss the ancestor `K + 1` of a
chain of `K + 1` steps, which the closure holds. -/
theorem pathK_truncate_breaks (K : ℕ) :
    K + 1 ∉ (iter (chain (K + 1)) [0] K).1 ∧ K + 1 ∈ pgPath (chain (K + 1)) [0] := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, hn, h'⟩ := ((iter_mem _ _ K).1 _).1 h
    have := ((reachN_chain _ _ _).1 h').1; omega
  · rw [path_spec, reach_iff]; exact ⟨K + 1, (reachN_chain _ _ _).2 ⟨rfl, le_rfl⟩⟩

/-! ### The level query: one row per level, the frontier and the result as arrays -/

omit [DecidableEq α] in
/-- Seeds with the same members reach the same rows by walks of the same length. -/
lemma reachN_congr (E : List (α × α)) (s t : List α) (h : ∀ a, a ∈ s ↔ a ∈ t) :
    ∀ n y, ReachN E s n y ↔ ReachN E t n y
  | 0, y => h y
  | n + 1, y => by simp only [ReachN, reachN_congr E s t h n]

/-- A row `(f, r, d)` of the level query: the frontier, the result so far, the level. -/
abbrev Row (α : Type) := List α × List α × ℕ

/-- The new frontier: `SELECT p.<to> FROM store p WHERE p.<edge> = ANY(f) AND p.<to> IS NOT NULL EXCEPT SELECT
unnest(r)`; `EXCEPT` keeps no duplicate. It is `round`'s new rows (`(round E (r, f)).2`). -/
def exceptNext (E : List (α × α)) (f r : List α) : List α := ((step E f).filter (· ∉ r)).dedup

/-- The recursive term on one working row, for a new frontier `next` and a guard `G`: `SELECT n.f, up.r || n.f,
up.d + 1 … WHERE up.d <= G AND n.f IS NOT NULL` (`array_agg` over no row is NULL: an empty frontier gives no row). -/
def levelTerm (next : List α → List α → List α) (G : ℕ) (q : Row α) : List (Row α) :=
  let n := next q.1 q.2.1
  if q.2.2 ≤ G ∧ n ≠ [] then [(n, q.2.1 ++ n, q.2.2 + 1)] else []

/-- The working table after `k` rounds of `UNION ALL` (PostgreSQL 18, 7.8.2.2: each round runs the recursive term on
the working table, nothing is dropped). The anchor is one row: the seeds without duplicates
(`coalesce(array_agg(DISTINCT x), '{}')`) as frontier and result, level 0. -/
def levelWork (next : List α → List α → List α) (G : ℕ) (seeds : List α) : ℕ → List (Row α)
  | 0 => [(seeds.dedup, seeds.dedup, 0)]
  | k + 1 => (levelWork next G seeds k).flatMap (levelTerm next G)

/-- The rows the query returns: the working tables of rounds `0 … G + 1` (none after: `level_stops`). -/
def levelRows (next : List α → List α → List α) (G : ℕ) (seeds : List α) : List (Row α) :=
  (List.range (G + 2)).flatMap (levelWork next G seeds)

/-- The outer select `SELECT r, d FROM up ORDER BY d DESC LIMIT 1`, the result when `d <= B`, else not computable. -/
def levelOut (next : List α → List α → List α) (G B : ℕ) (seeds : List α) : Option (List α) :=
  ((levelRows next G seeds).argmax (·.2.2)).bind fun q => if q.2.2 ≤ B then some q.2.1 else none

/-- The level query as z0 emits it: the frontier `EXCEPT` the result, guard and flag both at `K`. -/
def levelCTE (E : List (α × α)) (seeds : List α) (K : ℕ) : Option (List α) := levelOut (exceptNext E) K K seeds

lemma levelWork_d (next : List α → List α → List α) (G : ℕ) (seeds : List α) :
    ∀ k, ∀ q ∈ levelWork next G seeds k, q.2.2 = k
  | 0, q, h => by simp only [levelWork, List.mem_singleton] at h; subst h; rfl
  | k + 1, q, h => by
      simp only [levelWork, List.mem_flatMap] at h
      obtain ⟨p, hp, hq⟩ := h
      have := levelWork_d next G seeds k p hp
      simp only [levelTerm] at hq
      split_ifs at hq
      · simp only [List.mem_singleton] at hq; subst hq; simp [this]
      · simp at hq

/-- **level_stops.** For every new frontier, the `EXCEPT` dropped included, the working table is empty from round
`G + 2` on: the query stops and `levelRows` is all it returns. -/
theorem level_stops (next : List α → List α → List α) (G : ℕ) (seeds : List α) :
    ∀ j, G + 2 ≤ j → levelWork next G seeds j = [] := by
  intro j hj
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [levelWork, List.flatMap_eq_nil_iff]
  intro q hq
  have := levelWork_d next G seeds j q hq
  simp only [levelTerm]
  rw [ite_eq_right (by omega)]

/-- Round `k` of the level query is round `k` of `iter` (frontier = working table, `r` = result) while the frontier is
not empty and `k ≤ K + 1`. -/
lemma levelWork_iter (E : List (α × α)) (seeds : List α) (K : ℕ) : ∀ k, levelWork (exceptNext E) K seeds k =
    if k = 0 ∨ ((iter E seeds k).2 ≠ [] ∧ k ≤ K + 1) then [((iter E seeds k).2, (iter E seeds k).1, k)] else []
  | 0 => by simp [levelWork, iter]
  | k + 1 => by
      rw [levelWork, levelWork_iter E seeds K k]
      have hn : exceptNext E (iter E seeds k).2 (iter E seeds k).1 = (iter E seeds (k + 1)).2 := rfl
      have hr : (iter E seeds k).1 ++ (iter E seeds (k + 1)).2 = (iter E seeds (k + 1)).1 := rfl
      by_cases hc : k = 0 ∨ ((iter E seeds k).2 ≠ [] ∧ k ≤ K + 1)
      · rw [ite_eq_left hc]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, levelTerm, hn, hr]
        by_cases h1 : (iter E seeds (k + 1)).2 = []
        · simp [h1]
        · by_cases h2 : k ≤ K
          · simp [h1, h2]
          · simp only [h2]; simp; omega
      · rw [ite_eq_right hc, List.flatMap_nil, ite_eq_right]
        push Not at hc
        rintro (h | ⟨h1, h2⟩)
        · omega
        · by_cases hw : (iter E seeds k).2 = []
          · exact h1 (work_nil_succ E seeds k hw)
          · have := hc.2 hw; omega

/-- The top row: level `j ≤ K + 1`, the state of `iter` after `j` rounds, and below `K + 1` the next frontier empty. -/
lemma levelTop_spec (E : List (α × α)) (seeds : List α) (K : ℕ) : ∃ j,
    (levelRows (exceptNext E) K seeds).argmax (·.2.2) = some ((iter E seeds j).2, (iter E seeds j).1, j) ∧
      j ≤ K + 1 ∧ (j = 0 ∨ (iter E seeds j).2 ≠ []) ∧ (j ≤ K → (iter E seeds (j + 1)).2 = []) := by
  have mem : ∀ q, q ∈ levelRows (exceptNext E) K seeds ↔ ∃ j < K + 2,
      (j = 0 ∨ ((iter E seeds j).2 ≠ [] ∧ j ≤ K + 1)) ∧ q = ((iter E seeds j).2, (iter E seeds j).1, j) := by
    intro q
    simp only [levelRows, List.mem_flatMap, List.mem_range, levelWork_iter]
    constructor
    · rintro ⟨j, hj, hq⟩
      split_ifs at hq with hc
      · exact ⟨j, hj, hc, List.mem_singleton.1 hq⟩
      · simp at hq
    · rintro ⟨j, hj, hc, rfl⟩; exact ⟨j, hj, by rw [ite_eq_left hc]; exact List.mem_singleton_self _⟩
  obtain ⟨m, hm⟩ : ∃ m, (levelRows (exceptNext E) K seeds).argmax (·.2.2) = some m := by
    refine Option.ne_none_iff_exists'.1 fun h => ?_
    rw [List.argmax_eq_none] at h
    have := (mem _).2 ⟨0, by omega, Or.inl rfl, rfl⟩
    simp [h] at this
  obtain ⟨j, hj, hc, rfl⟩ := (mem m).1 (List.argmax_mem hm)
  refine ⟨j, hm, by omega, hc.imp_right And.left, fun hjK => ?_⟩
  by_contra hne
  have := List.le_of_mem_argmax ((mem _).2 ⟨j + 1, by omega, Or.inr ⟨hne, by omega⟩, rfl⟩) hm
  simp at this

/-- **levelCTE_agrees.** The level query is `pathK`: the same list when computable, not computable exactly when
`pathK` refuses. -/
theorem levelCTE_agrees (E : List (α × α)) (seeds : List α) (K : ℕ) : levelCTE E seeds K = pathK E seeds K := by
  obtain ⟨j, hm, hj, hc, hs⟩ := levelTop_spec E seeds K
  unfold levelCTE levelOut pathK
  rw [hm, Option.bind_some]
  by_cases hjK : j ≤ K
  · have h1 := hs hjK
    have hfix := iter_fixed E seeds (j + 1) h1 (K + 1) (by omega)
    have h2 : (iter E seeds (j + 1)).1 = (iter E seeds j).1 := by
      change (iter E seeds j).1 ++ (iter E seeds (j + 1)).2 = _; rw [h1, List.append_nil]
    simp only [hjK, ite_true, hfix, h1, h2]
  · obtain rfl : j = K + 1 := by omega
    have : (iter E seeds (K + 1)).2 ≠ [] := hc.resolve_left (by omega)
    simp [this]

/-- **level_agree.** The level query over seeds `s` and `pathK` over seeds `t` with the same members (an array's
order is irrelevant): computable together, and then the same members. -/
theorem level_agree (E : List (α × α)) (s t : List α) (hst : ∀ a, a ∈ s ↔ a ∈ t) (K : ℕ) :
    (levelCTE E s K).isSome = (pathK E t K).isSome ∧
      ∀ l, pathK E t K = some l → ∀ y, y ∈ (levelCTE E s K).getD [] ↔ y ∈ l := by
  rw [levelCTE_agrees]
  have hs : (pathK E s K).isSome = (pathK E t K).isSome := by
    rw [Bool.eq_iff_iff, pathK_isSome_iff, pathK_isSome_iff]; simp only [reachN_congr E s t hst]
  refine ⟨hs, fun l hl y => ?_⟩
  have : (pathK E s K).isSome := by rw [hs, hl]; rfl
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 this
  rw [hl', Option.getD_some, (pathK_agrees E s K l' hl').2, (pathK_agrees E t K l hl).2]
  simp only [Reach, hst]

/-- **level_except_breaks.** A cycle inside `K`: 1 and 2 each other's parent, `K = 2`. The level query computes
`[1, 2]`, as `pathK` does; with the frontier not taken `EXCEPT` the result the frontier never empties, a row reaches
level 3 and the walk is refused. -/
theorem level_except_breaks :
    levelCTE [((1 : ℕ), 2), (2, 1)] [1] 2 = some [1, 2] ∧ pathK [((1 : ℕ), 2), (2, 1)] [1] 2 = some [1, 2] ∧
      levelOut (fun f _ => (step [((1 : ℕ), 2), (2, 1)] f).dedup) 2 2 [1] = none := by
  decide

/-- **level_flag_round_breaks.** The flag read from the wrong round. A chain of exactly 2 steps, `K = 2`: the query
computes `[0, 1, 2]`; reading "computable" as `d < K` refuses it. A chain of 3 steps, `K = 2`: the query refuses, as
`pathK` does; running `K` rounds only (`WHERE up.d < K`) with the flag `d <= K` returns `[0, 1, 2]`, which misses the
ancestor 3. -/
theorem level_flag_round_breaks :
    levelCTE (chain 2) [0] 2 = some [0, 1, 2] ∧ levelOut (exceptNext (chain 2)) 2 1 [0] = none ∧
      levelCTE (chain 3) [0] 2 = none ∧ pathK (chain 3) [0] 2 = none ∧
      levelOut (exceptNext (chain 3)) 1 2 [0] = some [0, 1, 2] := by
  decide

/-! ### Down: the walk over the swapped edges -/

omit [DecidableEq α] in
lemma reachN_single_succ (E : List (α × α)) (a : α) :
    ∀ n b, ReachN E [a] (n + 1) b ↔ ∃ z, (a, z) ∈ E ∧ ReachN E [z] n b
  | 0, b => by simp [ReachN]
  | n + 1, b => by
      change (∃ x, ReachN E [a] (n + 1) x ∧ (x, b) ∈ E) ↔ ∃ z, (a, z) ∈ E ∧ ∃ x, ReachN E [z] n x ∧ (x, b) ∈ E
      simp only [reachN_single_succ E a n]
      constructor
      · rintro ⟨x, ⟨z, hz, hx⟩, he⟩; exact ⟨z, hz, x, hx, he⟩
      · rintro ⟨z, hz, x, hx, he⟩; exact ⟨x, ⟨z, hz, hx⟩, he⟩

omit [DecidableEq α] in
lemma mem_swap (E : List (α × α)) (a b : α) : (a, b) ∈ E.map Prod.swap ↔ (b, a) ∈ E := by
  simp

omit [DecidableEq α] in
/-- A walk of `n` edges from `r` up to `x` is a walk of `n` edges from `x` down to `r`. -/
lemma reachN_swap (E : List (α × α)) : ∀ n (r x : α), ReachN E [r] n x ↔ ReachN (E.map Prod.swap) [x] n r
  | 0, r, x => by simp [ReachN, eq_comm]
  | n + 1, r, x => by
      rw [reachN_single_succ (E.map Prod.swap)]
      change (∃ z, ReachN E [r] n z ∧ (z, x) ∈ E) ↔ _
      simp only [reachN_swap E n r, mem_swap]
      constructor
      · rintro ⟨z, h, he⟩; exact ⟨z, he, h⟩
      · rintro ⟨z, he, h⟩; exact ⟨z, h, he⟩

/-- **down_reverses.** `x` is in the walk up from `r` iff `r` is in the walk down from `x` (the swapped edges). -/
theorem down_reverses (E : List (α × α)) (r x : α) : x ∈ pgPath E [r] ↔ r ∈ pgPath (E.map Prod.swap) [x] := by
  rw [path_spec, path_spec, reach_iff, reach_iff]
  simp only [reachN_swap E _ r x]

/-- **down_reverses_K.** The same for the bounded walks, when both compute. -/
theorem down_reverses_K (E : List (α × α)) (r x : α) (K : ℕ) (l l' : List α) (h : pathK E [r] K = some l)
    (h' : pathK (E.map Prod.swap) [x] K = some l') : x ∈ l ↔ r ∈ l' := by
  rw [(pathK_agrees _ _ _ _ h).1, (pathK_agrees _ _ _ _ h').1]; exact down_reverses E r x

/-- **down_live_only_breaks.** Rows `(id, parent, deleted)`: 1 under 2 under 3, 2 soft-deleted. The walk up from 1 reads
every row and reaches 3; a walk down from 3 over the live rows only does not reach 1. -/
theorem down_live_only_breaks :
    let rows : List (ℕ × ℕ × Bool) := [(1, 2, false), (2, 3, true)]
    3 ∈ pgPath (rows.map fun t => (t.1, t.2.1)) [1] ∧
      1 ∉ pgPath (((rows.filter fun t => !t.2.2).map fun t => (t.1, t.2.1)).map Prod.swap) [3] := by
  decide

/-! ### Depth at write -/

/-- The parent of `x`: its first stored row. -/
def par (E : List (α × α)) (x : α) : Option α := (E.find? (·.1 = x)).map Prod.snd

/-- The `n`th ancestor of `x` along `f`. -/
def nth (f : α → Option α) (x : α) (n : ℕ) : Option α := (fun o => o.bind f)^[n] (some x)

/-- The store after a write that sets the parent of `c` to `p` (a create when `c` has no row). -/
def reparent (E : List (α × α)) (c p : α) : List (α × α) := E.filter (·.1 ≠ c) ++ [(c, p)]

lemma mem_iff_par (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (x y : α) : (x, y) ∈ E ↔ par E x = some y := by
  unfold par
  constructor
  · intro he
    obtain ⟨e, hf⟩ : ∃ e, E.find? (·.1 = x) = some e := Option.ne_none_iff_exists'.1 (fun h => by
      have := List.find?_eq_none.1 h _ he; simp at this)
    have h1 : e.1 = x := by simpa using List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    rw [hf, List.inj_on_of_nodup_map hk h2 he h1]; rfl
  · intro h
    obtain ⟨e, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 : e.1 = x := by simpa using List.find?_some hf
    subst h1; exact List.mem_of_find?_eq_some hf

lemma reachN_nth (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (x : α) :
    ∀ n y, ReachN E [x] n y ↔ nth (par E) x n = some y
  | 0, y => by simp [ReachN, nth, eq_comm]
  | n + 1, y => by
      have : nth (par E) x (n + 1) = (nth (par E) x n).bind (par E) := Function.iterate_succ_apply' _ _ _
      rw [this, Option.bind_eq_some_iff]
      simp only [ReachN, reachN_nth E hk x n, mem_iff_par E hk]

omit [DecidableEq α] in
lemma nth_shift (f : α → Option α) (x z : α) (a b : ℕ) (h : nth f x a = some z) : nth f x (a + b) = nth f z b := by
  unfold nth at *; rw [add_comm, Function.iterate_add_apply, h]

omit [DecidableEq α] in
lemma nth_periodic (f : α → Option α) (c : α) (P : ℕ) (h : nth f c P = some c) : ∀ t, nth f c t = nth f c (t % P) := by
  intro t
  conv_lhs => rw [← Nat.div_add_mod t P]
  generalize t / P = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm (P * q) P, add_assoc, nth_shift f c c P _ h, ih]

/-- Every node above `x` along `f` is within `B` steps. -/
def Within (f : α → Option α) (x : α) (B : ℕ) : Prop := ∀ n y, nth f x n = some y → ∃ m ≤ B, nth f x m = some y

omit [DecidableEq α] in
lemma agree_before (f f' : α → Option α) (c : α) (hff : ∀ z, z ≠ c → f' z = f z) (x : α) :
    ∀ n, (∀ j < n, nth f' x j ≠ some c) → nth f' x n = nth f x n
  | 0, _ => rfl
  | n + 1, h => by
      have ih := agree_before f f' c hff x n (fun j hj => h j (by omega))
      simp only [nth, Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
      cases hz : (fun o => o.bind f)^[n] (some x) with
      | none => rfl
      | some z =>
          have : z ≠ c := fun hzc => h n (by omega) (by simp only [nth, ih, hz, hzc])
          simp [hff z this]

omit [DecidableEq α] in
/-- The least step reaching `y`, bounded by `B` when `Within`. -/
lemma least (f : α → Option α) (x y : α) (n B : ℕ) (h : nth f x n = some y) (hw : Within f x B) :
    ∃ m, m ≤ n ∧ m ≤ B ∧ nth f x m = some y ∧ ∀ j < m, nth f x j ≠ some y := by
  classical
  have hex : ∃ m, nth f x m = some y := ⟨n, h⟩
  obtain ⟨m', hm', h'⟩ := hw n y h
  exact ⟨Nat.find hex, Nat.find_min' hex h, (Nat.find_min' hex h').trans hm', Nat.find_spec hex,
    fun j hj => Nat.find_min hex hj⟩

/-- The model of the write check on a parent function: every walk within `K` before, the walk up from `p` within `U`,
`c` within `H` above every node below it, `U + 1 + H ≤ K` → every walk within `K` after `c`'s parent becomes `p`. -/
lemma reparent_within (f : α → Option α) (c p : α) (U H K : ℕ) (hA : ∀ x, Within f x K) (hU : Within f p U)
    (hH : ∀ x n, nth f x n = some c → ∃ m ≤ H, nth f x m = some c) (hs : U + 1 + H ≤ K) :
    ∀ x, Within (fun z => if z = c then some p else f z) x K := by
  set f' : α → Option α := fun z => if z = c then some p else f z with hf'
  have hff : ∀ z, z ≠ c → f' z = f z := fun z hz => by simp [hf', hz]
  intro x n y h
  by_cases hc : ∃ j < n, nth f' x j = some c
  · classical
    have hex : ∃ j, nth f' x j = some c := ⟨_, hc.choose_spec.2⟩
    set i := Nat.find hex
    have hi : nth f' x i = some c := Nat.find_spec hex
    have hin : i < n := lt_of_le_of_lt (Nat.find_min' hex hc.choose_spec.2) hc.choose_spec.1
    have hbefore : ∀ j < i, nth f' x j ≠ some c := fun j hj => Nat.find_min hex hj
    have hiH : i ≤ H := by
      obtain ⟨m, hm, hmc⟩ := hH x i (by rw [← agree_before f f' c hff x i hbefore]; exact hi)
      by_contra hlt
      exact hbefore m (by omega) (by
        rw [agree_before f f' c hff x m (fun j hj => hbefore j (by omega))]; exact hmc)
    have hp : nth f' x (i + 1) = some p := by rw [nth_shift f' x c i 1 hi]; simp [nth, hf']
    obtain ⟨t, rfl⟩ : ∃ t, n = i + 1 + t := ⟨n - (i + 1), by omega⟩
    have hy : nth f' p t = some y := by rw [← nth_shift f' x p (i + 1) t hp]; exact h
    by_cases hc' : ∃ j < t, nth f' p j = some c
    · have hex' : ∃ j, nth f' p j = some c := ⟨_, hc'.choose_spec.2⟩
      set j := Nat.find hex'
      have hj : nth f' p j = some c := Nat.find_spec hex'
      have hbj : ∀ k < j, nth f' p k ≠ some c := fun k hk => Nat.find_min hex' hk
      have hjU : j ≤ U := by
        obtain ⟨m, hm, hmc⟩ := hU j c (by rw [← agree_before f f' c hff p j hbj]; exact hj)
        by_contra hlt
        exact hbj m (by omega) (by
          rw [agree_before f f' c hff p m (fun k hk => hbj k (by omega))]; exact hmc)
      have hper : nth f' c (j + 1) = some c := by
        rw [add_comm, nth_shift f' c p 1 j (by simp [nth, hf'])]; exact hj
      refine ⟨i + (1 + t) % (j + 1), ?_, ?_⟩
      · have : (1 + t) % (j + 1) < j + 1 := Nat.mod_lt _ (by omega)
        omega
      · rw [nth_shift f' x c i _ hi, ← nth_periodic f' c _ hper, ← nth_shift f' x c i _ hi, ← add_assoc]
        exact h
    · push Not at hc'
      have hfy : nth f p t = some y := by rw [← agree_before f f' c hff p t hc']; exact hy
      obtain ⟨m, hmt, hmU, hm, -⟩ := least f p y t U hfy hU
      refine ⟨i + 1 + m, by omega, ?_⟩
      rw [nth_shift f' x p (i + 1) m hp, agree_before f f' c hff p m (fun k hk => hc' k (by omega))]
      exact hm
  · push Not at hc
    have hfy : nth f x n = some y := by rw [← agree_before f f' c hff x n hc]; exact h
    obtain ⟨m, hmn, hmK, hm, -⟩ := least f x y n K hfy (hA x)
    exact ⟨m, hmK, by rw [agree_before f f' c hff x m (fun k hk => hc k (by omega))]; exact hm⟩

lemma within_iff (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (x : α) (K : ℕ) :
    (pathK E [x] K).isSome ↔ Within (par E) x K := by
  rw [pathK_isSome_iff]; simp only [Within, reachN_nth E hk]

omit [DecidableEq α] in
lemma reachN_seeds (E : List (α × α)) (seeds : List α) : ∀ n y, ReachN E seeds n y ↔ ∃ s ∈ seeds, ReachN E [s] n y
  | 0, y => by simp [ReachN]
  | n + 1, y => by
      simp only [ReachN, reachN_seeds E seeds n]
      constructor
      · rintro ⟨x, ⟨s, hs, hx⟩, he⟩; exact ⟨s, hs, x, hx, he⟩
      · rintro ⟨s, hs, x, hx, he⟩; exact ⟨x, ⟨s, hs, hx⟩, he⟩

lemma par_reparent (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (c p : α) :
    ((reparent E c p).map Prod.fst).Nodup ∧ par (reparent E c p) = fun z => if z = c then some p else par E z := by
  have hk' : ((reparent E c p).map Prod.fst).Nodup := by
    simp only [reparent, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨(List.Sublist.map _ List.filter_sublist).nodup hk, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨e, ⟨-, he⟩, rfl⟩ := ha; subst hb; exact he
  refine ⟨hk', funext fun z => ?_⟩
  apply Option.ext; intro y
  rw [← mem_iff_par _ hk']
  simp only [reparent, List.mem_append, List.mem_filter, List.mem_singleton, Prod.mk.injEq, decide_eq_true_eq]
  split_ifs with hz
  · subst hz; simp [eq_comm]
  · rw [← mem_iff_par E hk]; simp [hz]

/-- **reparent_keeps_depth.** Ids unique (`hk`, a self edge). Every walk of the store computes for `K` before; the write
sets the parent of `c` to `p`; the walk up from `p` computes within `U` rounds and the walk down from `c` within `H`
(both on the store before the write), and `U + 1 + H ≤ K`. Then every upward walk of the store after the write
computes, from any seeds (the downward walks: `down_within`). A cycle the write creates is not refused by this law; the sum is then an upper bound. -/
theorem reparent_keeps_depth (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (c p : α) (U H K : ℕ)
    (hA : ∀ s, (pathK E [s] K).isSome) (hU : (pathK E [p] U).isSome)
    (hH : (pathK (E.map Prod.swap) [c] H).isSome) (hs : U + 1 + H ≤ K) :
    ∀ seeds, (pathK (reparent E c p) seeds K).isSome := by
  obtain ⟨hk', hpar⟩ := par_reparent E hk c p
  have hH' : ∀ x n, nth (par E) x n = some c → ∃ m ≤ H, nth (par E) x m = some c := by
    intro x n h
    rw [← reachN_nth E hk, reachN_swap] at h
    obtain ⟨m, hm, h'⟩ := (pathK_isSome_iff _ _ _).1 hH n x h
    exact ⟨m, hm, by rw [← reachN_nth E hk, reachN_swap]; exact h'⟩
  have hw := reparent_within (par E) c p U H K (fun x => (within_iff E hk x K).1 (hA x))
    ((within_iff E hk p U).1 hU) hH' hs
  intro seeds
  rw [pathK_isSome_iff]
  intro n y h
  obtain ⟨s, hs', h⟩ := (reachN_seeds _ _ n y).1 h
  have := (pathK_isSome_iff _ _ _).1 ((within_iff _ hk' s K).2 (by rw [hpar]; exact hw s)) n y h
  obtain ⟨m, hm, h'⟩ := this
  exact ⟨m, hm, (reachN_seeds _ _ m y).2 ⟨s, hs', h'⟩⟩

/-- **down_of_up.** Every walk up computable for `K` → every walk down (the swapped edges) computable for `K`, from any
seeds: a row `y` reached down from `s` in `n` edges is `s` reached up from `y` (`reachN_swap`), so within `K`. -/
theorem down_of_up (E : List (α × α)) (K : ℕ) (hA : ∀ s, (pathK E [s] K).isSome) :
    ∀ seeds, (pathK (E.map Prod.swap) seeds K).isSome := by
  intro seeds
  rw [pathK_isSome_iff]
  intro n y h
  obtain ⟨s, hs, h⟩ := (reachN_seeds _ _ n y).1 h
  rw [← reachN_swap] at h
  obtain ⟨m, hm, h'⟩ := (pathK_isSome_iff _ _ _).1 (hA y) n s h
  exact ⟨m, hm, (reachN_seeds _ _ m y).2 ⟨s, hs, (reachN_swap E m y s).1 h'⟩⟩

/-- **down_within.** Under the hypotheses of `reparent_keeps_depth`, every walk DOWN of the store after the write
computes for `K` too, from any seeds: with `reparent_keeps_depth`, the write check keeps every walk, up and down. -/
theorem down_within (E : List (α × α)) (hk : (E.map Prod.fst).Nodup) (c p : α) (U H K : ℕ)
    (hA : ∀ s, (pathK E [s] K).isSome) (hU : (pathK E [p] U).isSome)
    (hH : (pathK (E.map Prod.swap) [c] H).isSome) (hs : U + 1 + H ≤ K) :
    ∀ seeds, (pathK ((reparent E c p).map Prod.swap) seeds K).isSome :=
  down_of_up _ K fun s => reparent_keeps_depth E hk c p U H K hA hU hH hs [s]

/-- **down_within_breaks.** Every hypothesis of `down_within` but the sum: 2 under 1, 10 a root, `K = 1`, `U = 0`,
`H = 1`, `0 + 1 + 1 > 1`. The write moves 1 under 10, and the walk down from 10 reaches 2 at depth 2 and refuses. -/
theorem down_within_breaks :
    ([((2 : ℕ), 1)].map Prod.fst).Nodup ∧ (∀ s, (pathK [((2 : ℕ), 1)] [s] 1).isSome) ∧
      (pathK [((2 : ℕ), 1)] [10] 0).isSome ∧ (pathK ([((2 : ℕ), 1)].map Prod.swap) [1] 1).isSome ∧
      ¬ (0 + 1 + 1 ≤ 1) ∧ pathK ((reparent [((2 : ℕ), 1)] 1 10).map Prod.swap) [10] 1 = none :=
  ⟨by decide, fun s => pathK_big _ _ _ (by decide), by decide, by decide, by decide, by decide⟩

/-- **reparent_parent_only_breaks.** 2 under 1, 10 a root, `K = 1`; every walk computes. The write moves 1 under 10.
Checking only `up(10) + 1 ≤ K` (`0 + 1 ≤ 1`) accepts it, yet the walk from the leaf 2 now reaches 10 at depth 2 and
refuses. The height of 1 is not 0 (its walk down needs a round), so the sum check `U + 1 + H ≤ 1` refuses the write. -/
theorem reparent_parent_only_breaks :
    (∀ s, (pathK [((2 : ℕ), 1)] [s] 1).isSome) ∧ (pathK [((2 : ℕ), 1)] [10] 0).isSome ∧
      pathK (reparent [((2 : ℕ), 1)] 1 10) [2] 1 = none ∧ pathK ([((2 : ℕ), 1)].map Prod.swap) [1] 0 = none :=
  ⟨fun s => pathK_big _ _ _ (by decide), by decide, by decide, by decide⟩

/-- **reparent_story.** The hypotheses of `reparent_keeps_depth` hold on a real write: 2 under 1, 10 a root, `K = 2`;
moving 1 under 10 has `U = 0`, `H = 1`, `0 + 1 + 1 ≤ 2`, and after it the walk from 2 computes and reaches 10. -/
theorem reparent_story :
    ([((2 : ℕ), 1)].map Prod.fst).Nodup ∧ (∀ s, (pathK [((2 : ℕ), 1)] [s] 2).isSome) ∧
      (pathK [((2 : ℕ), 1)] [10] 0).isSome ∧ (pathK ([((2 : ℕ), 1)].map Prod.swap) [1] 1).isSome ∧
      pathK (reparent [((2 : ℕ), 1)] 1 10) [2] 2 = some [2, 1, 10] :=
  ⟨by decide, fun s => pathK_big _ _ _ (by decide), by decide, by decide, by decide⟩

end Z0laws.Path

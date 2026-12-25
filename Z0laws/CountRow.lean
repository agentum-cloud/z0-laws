import Z0laws.Cond3

/-!
# CountRow: a deny row `count gte N`, judged in the transaction of the create, keeps at most N rows (story 15.7)

Source: plan-157 §2.1 and §3 (hub `tools/briefs/plan-157.md`): `contrib/identity`'s Go limit `maxKeys = 100` becomes the
deny row `key-limit` on `api_key`, input `count(api_key where actor eq $actor.id)`, `gte 100`; the mint is one create
through the engine in the request's transaction, under SERIALIZABLE (the old dry run and raw `INSERT` go).

Model. One resource of rows, each the actor that owns it (`St` lists the owners of the live rows, one entry per row).
The table is any permission table (`Cond3.perm`) whose one input is `cntIn` (the count of rows of the decided actor)
and whose rows carry the deny row `limitRow N` (`$input.0 gte N`). A create by actor `a` decides the record `newRec a`
(the new row's actor, `$actor.id` bound) and, when the table admits it, inserts the row: judge and insert are ONE step,
as one SERIALIZABLE transaction is a step of some serial order. `revoke i` deletes a row.

Laws.
* `count_row_bounds` (per event): every create the step accepts leaves at most `N` rows of its actor, from ANY state
  (the count it judged was below `N`); and in every state a run reaches from the empty store, every actor holds at most
  `N` rows.
Non-vacuity: `limit_story` (with `N = 2` the first two creates of actor 5 pass, the third is refused, a revoke opens one).
Control: `separate_tx_breaks` (each create judged in a dry run on the same snapshot, the inserts in other transactions:
two concurrent mints at `N - 1` leave `N + 1` rows; z0's step refuses the second).

What it does NOT say: which rows count as live (a revoked or expired key; here a revoke deletes); the 403 body; the
other Go limits of a key (plan-157 §2.2), which stay in Go.

The world the Go must make true: the count input and the insert run in the same SERIALIZABLE transaction (retried on
40001), so concurrent mints serialize, with the count's predicate read conflicting with a concurrent insert; the count
reads every live row of the resource, not the caller's view; `$actor.id` is stamped by core, never read from a body;
the new row's actor is the request's actor.
-/

namespace Z0laws.CountRow

open Z0laws.Cond3

/-- The owners of the live rows. -/
abbrev St := List ℚ

def keyRec (b : ℚ) : Rec Unit := ⟨fun _ => some b, fun _ => none⟩
def dbOf (s : St) : DB Unit Unit := fun _ => s.map keyRec
/-- The record a create by `a` decides: the new row, its actor `a`. -/
def newRec (a : ℚ) : Rec Unit := keyRec a

/-- `count(rows where actor eq $actor.id)`. -/
def cntIn : Inp Unit Unit := .one (.ag .count () () (.cmp .eq (.col ()) (.outer ())))
/-- The deny row `key-limit`: `$input.0 gte N`. -/
def limitRow (N : ℕ) : Cond Unit Unit := .cmp .le (.lit N) (.inp 0)

def admitsB (t : Table Unit Unit) (db : DB Unit Unit) (r : Rec Unit) : Bool :=
  (judge t db r).map Prod.fst == some allow

inductive Ev
  | create (a : ℚ)
  | revoke (i : ℕ)

/-- One transaction: a create judged and inserted together; a revoke. -/
def step (t : Table Unit Unit) (s : St) : Ev → Option St
  | .create a => if admitsB t (dbOf s) (newRec a) then some (s ++ [a]) else none
  | .revoke i => some (s.eraseIdx i)

def run (t : Table Unit Unit) : St → List Ev → Option St
  | s, [] => some s
  | s, e :: es => (step t s e).bind fun s' => run t s' es

/-- The `where` of `cntIn`: the row's actor is the decided actor. -/
def mine : Cond Unit Unit := .cmp .eq (.col ()) (.outer ())

lemma count_eval (s : St) (a : ℚ) :
    evE ([] : Env) (dbOf s) (newRec a) (newRec a) (.ag .count () () mine) = some (some (s.count a : ℚ)) := by
  have hs : ((dbOf s ()).all fun x => (evC ([] : Env) (dbOf s) (newRec a) x mine).isSome) = true := by
    simp [dbOf, mine, evC, evE, keyRec, newRec, cmpV]
  have hf : ((dbOf s ()).filter fun x => evC ([] : Env) (dbOf s) (newRec a) x mine = some true).length = s.count a := by
    simp only [dbOf]
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro b _
    simp only [Function.comp_apply, mine, evC, evE, keyRec, newRec, Option.join_some, cmpV, Cmp.test,
      Option.some.injEq]
    rw [Bool.eq_iff_iff]; simp
  rw [evE, if_pos hs]
  simp [aggV, hf]

lemma limit_eval (N : ℕ) (s : St) (a : ℚ) :
    evC (envOf [cntIn] (dbOf s) (newRec a)) (dbOf s) (newRec a) (newRec a) (limitRow N) =
      some (decide ((N : ℚ) ≤ (s.count a : ℚ))) := by
  simp only [envOf, evIns, evIn, cntIn, List.nil_append]
  rw [show (Ex.ag Ag.count () () (.cmp .eq (.col ()) (.outer ())) : Ex Unit Unit) = .ag .count () () mine from rfl,
    count_eval]
  simp [limitRow, evC, evE, Env.get, Env.getS, Slot.val, cmpV, Cmp.test]

/-- Rule (per event): "a create accepted under a table carrying `key-limit` leaves at most `N` rows of its actor",
from any state; and every state reached from the empty store holds at most `N` rows of each actor. -/
theorem count_row_bounds (N : ℕ) (rows : List (Bool × Cond Unit Unit)) (hq : (false, limitRow N) ∈ rows) :
    (∀ (s s' : St) (a : ℚ), step (perm [cntIn] rows) s (.create a) = some s' → s'.count a ≤ N) ∧
    (∀ (es : List Ev) (s : St), run (perm [cntIn] rows) [] es = some s → ∀ a, s.count a ≤ N) := by
  have one : ∀ (s s' : St) (a : ℚ), step (perm [cntIn] rows) s (.create a) = some s' →
      s' = s ++ [a] ∧ s.count a < N := by
    intro s s' a h
    simp only [step] at h
    by_cases hj : admitsB (perm [cntIn] rows) (dbOf s) (newRec a) = true
    · rw [if_pos hj] at h
      cases h
      simp only [admitsB] at hj
      have ha : admits (perm [cntIn] rows) (dbOf s) (newRec a) := by simpa [admits] using hj
      have := ((decide_spec [cntIn] rows (dbOf s) (newRec a)).1 ha).2 _ hq rfl
      rw [limit_eval] at this
      simp only [Option.some.injEq, decide_eq_false_iff_not, not_le] at this
      exact ⟨rfl, by exact_mod_cast this⟩
    · rw [if_neg hj] at h; cases h
  refine ⟨fun s s' a h => ?_, ?_⟩
  · obtain ⟨rfl, hc⟩ := one s s' a h
    simp [List.count_append]; omega
  · suffices ∀ (es : List Ev) (s s' : St), (∀ a, s.count a ≤ N) → run (perm [cntIn] rows) s es = some s' →
        ∀ a, s'.count a ≤ N from fun es s h => this es [] s (by simp) h
    intro es
    induction es with
    | nil => intro s s' hs h; simp only [run, Option.some.injEq] at h; subst h; exact hs
    | cons e es ih =>
      intro s s' hs h
      simp only [run] at h
      cases hst : step (perm [cntIn] rows) s e with
      | none => simp [hst] at h
      | some s1 =>
        rw [hst, Option.bind_some] at h
        refine ih s1 s' ?_ h
        intro b
        cases e with
        | create a =>
          obtain ⟨rfl, hc⟩ := one s s1 a hst
          by_cases hb : b = a
          · subst hb; simp [List.count_append]; omega
          · simp [List.count_append, List.count_singleton, Ne.symm hb, hs b]
        | revoke i =>
          simp only [step, Option.some.injEq] at hst
          subst hst
          exact le_trans (List.Sublist.count_le _ (List.eraseIdx_sublist s i)) (hs b)

/-! ## Witness and control (`N = 2`, actor 5) -/

/-- The documented table: allow every create, then `key-limit`. -/
def keysT : Table Unit Unit := perm [cntIn] [(true, .all []), (false, limitRow 2)]

/-- Non-vacuity: two creates of actor 5 pass, the third is refused; after a revoke one passes again. -/
theorem limit_story :
    run keysT [] [.create 5, .create 5] = some [5, 5] ∧ run keysT [] [.create 5, .create 5, .create 5] = none ∧
    run keysT [] [.create 5, .create 5, .revoke 0, .create 5] = some [5, 5] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The old mint: a dry run of the table, then an insert in another transaction. -/
def dry (t : Table Unit Unit) (s : St) (a : ℚ) : Bool := admitsB t (dbOf s) (newRec a)
def ins (s : St) (a : ℚ) : St := s ++ [a]

/-- Control: "judged in a dry run, inserted in another transaction": at one key (`N - 1`) two concurrent mints both
pass their dry run on the same snapshot and both insert: three keys. z0's step refuses the second. -/
theorem separate_tx_breaks :
    dry keysT [5] 5 = true ∧ (ins (ins [5] 5) 5).count 5 = 3 ∧
    run keysT [5] [.create 5, .create 5] = none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.CountRow

import Z0laws.Cond3

/-!
# ValueOut: a value table's outputs are terms of its inputs

The rule: "a value-table row's `then` may be a term of the table's inputs, as DMN output entries are"; "an output is
its term on the bound inputs, and an uncomputable one is an error, never the table's default."

Model. Cond3's value table (`Table`, `judge`, `firstD`, `prioD`) already reads a row's output `out` as an expression
over the inputs, with one output. A z0 value table has one to sixteen outputs; a FIRST table may have several, a
PRIORITY table has exactly one, which it ranks (the save check). So: a row of a FIRST table (`MRow`) is its `when` and
one term per output (`outs`, in the outputs' order); its outputs on the bound inputs (`outV`) are every term's value,
or none when one term cannot be computed or is empty (NULL: an output is a value of its type, never NULL). The inputs
are Cond3's (`evIns`: the computed inputs and the caller's, a caller's input a literal). The default stays literals
(`dflt`). FIRST (`firstM`): the first TRUE row gives its outputs; a NULL row before it, or a TRUE row whose outputs
cannot be computed, gives no result; no TRUE row gives the default. PRIORITY is Cond3's `prioD` on its one output.

Laws.
* `first_out_spec`: the table gives `vs` exactly when some row is TRUE, every row before it FALSE, and each of its
  output terms computes to the matching value of `vs` on the bound inputs; or every row is FALSE and the default is
  `vs`. So an output is its term on the bound inputs.
* `uncomputable_output_refuses`: the first TRUE row (every row before it FALSE) with one output term that cannot be
  computed or is empty gives no result, whatever the rows after it and the default: never the default, never a later
  row. `prio_uncomputable_refuses`: under PRIORITY, a TRUE row whose ranked output cannot be computed gives no result.
* `one_output_is_cond3`: on a table with one output per row, the FIRST judge here is Cond3's `judge` (its value), so
  Cond3's laws of FIRST (`first_spec`, `unknown_before_refuses`, `no_match_refuses_value`) are the one-output instance.

Witnesses: `tax_story` (`gross` the computed input `sum(amount)` over the lines, a read of a record: 8000 and 12000
give `(gross - 10000) * 0.2 + 1500` = 3500; 5000 gives the second row's 0; no line: the sum is 0, the second row's 0;
a line with no amount: the sum cannot be computed, the first `when` is NULL, no result), `per_head_story` (two outputs: 300 over 3 heads gives `[100, 300]`; over 0 heads the
division cannot be computed, no result).
D4: witness `null_output_refuses` (`300 - discount` over an empty `discount` gives no result, not the
default `[5]`), control `null_as_zero_breaks` (a judge reading an empty output as 0 answers `[0]`).
Controls: `fallback_default_breaks` (a judge that gives the default when the winner's outputs cannot be computed
answers the default `[0, 0]` where z0 refuses), `skip_row_breaks` (a judge that passes over such a row answers the
next row's `[0, 300]`).

What it does NOT say: the cost of computing an output term (`ValueBounds`: its reads count at save as the row's);
the types of outputs and of caller inputs (time, date, id: checks at save; the model's values are `ℚ`); the built-ins
(`Builtins`: each a node whose failure propagates, as Cond3's arithmetic here).
-/

namespace Z0laws.ValueOut

open Z0laws.Cond3

variable {F R : Type}

/-- A row of a FIRST value table: its `when`, and one term per output, in the outputs' order. -/
structure MRow (F R : Type) where
  when : Cond F R
  outs : List (Ex F R)

/-- A FIRST value table: its inputs, its default (literals for every output, or none), its rows. -/
structure MTable (F R : Type) where
  inputs : List (Inp F R) := []
  dflt : Option (List ℚ) := none
  rows : List (MRow F R)

/-- `mapM` in `Option`, written out. -/
def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => (f a).bind fun b => (mapO f as).map (b :: ·)

theorem mapO_spec {α β : Type} (f : α → Option β) :
    ∀ (as : List α) (bs : List β), mapO f as = some bs ↔ List.Forall₂ (fun a b => f a = some b) as bs
  | [], bs => by cases bs <;> simp [mapO]
  | a :: as, [] => by
      refine iff_of_false ?_ (by rintro ⟨⟩)
      simp only [mapO]
      rcases f a with _ | b <;> rcases mapO f as with _ | l <;> simp
  | a :: as, b :: bs => by
      rw [List.forall₂_cons, ← mapO_spec f as bs]
      simp only [mapO]
      rcases f a with _ | b' <;> simp
      rcases mapO f as with _ | l <;> simp
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem mapO_none {α β : Type} (f : α → Option β) :
    ∀ as : List α, mapO f as = none ↔ ∃ a ∈ as, f a = none
  | [] => by simp [mapO]
  | a :: as => by
      have ih := mapO_none f as
      simp only [mapO, List.mem_cons, exists_eq_or_imp]
      rcases f a with _ | b
      · simp
      · simp only [Option.bind_some, Option.map_eq_none_iff, reduceCtorEq, false_or]; exact ih

/-- A row's outputs on the bound inputs `env`: every term computed and not empty, else none. -/
def outV (env : Env) (db : DB F R) (r : Rec F) (x : MRow F R) : Option (List ℚ) :=
  mapO (fun e => (evE env db r r e).join) x.outs

/-- FIRST over rows judged as (the `when`, the outputs). -/
def firstM {α : Type} (d : Option α) : List (Option Bool × Option α) → Option α
  | [] => d
  | (some false, _) :: xs => firstM d xs
  | (some true, some v) :: _ => some v
  | _ :: _ => none

def rowsEv (env : Env) (db : DB F R) (r : Rec F) (rows : List (MRow F R)) : List (Option Bool × Option (List ℚ)) :=
  rows.map fun x => (evC env db r r x.when, outV env db r x)

/-- The judge of a FIRST value table on record `r` (a value table's anchor): its inputs in order, then its rows. -/
def judgeM (t : MTable F R) (db : DB F R) (r : Rec F) : Option (List ℚ) :=
  firstM t.dflt (rowsEv (evIns db r t.inputs []) db r t.rows)

theorem outV_some (env : Env) (db : DB F R) (r : Rec F) (x : MRow F R) (vs : List ℚ) :
    outV env db r x = some vs ↔ List.Forall₂ (fun e q => evE env db r r e = some (some q)) x.outs vs := by
  rw [outV, mapO_spec]
  have : ∀ e q, (evE env db r r e).join = some q ↔ evE env db r r e = some (some q) := fun e q => by
    rcases evE env db r r e with _ | _ | _ <;> simp
  simp only [this]

/-- **first_out_spec.** The table gives `vs` exactly when some row is TRUE, every row before it is FALSE, and each of
its output terms computes to the matching value of `vs` on the bound inputs; or every row is FALSE and the default is
`vs`. -/
theorem first_out_spec (env : Env) (db : DB F R) (r : Rec F) (d : Option (List ℚ)) (vs : List ℚ) :
    ∀ rows : List (MRow F R), firstM d (rowsEv env db r rows) = some vs ↔
      (∃ pre x post, rows = pre ++ x :: post ∧ (∀ y ∈ pre, evC env db r r y.when = some false) ∧
        evC env db r r x.when = some true ∧ List.Forall₂ (fun e q => evE env db r r e = some (some q)) x.outs vs) ∨
      ((∀ y ∈ rows, evC env db r r y.when = some false) ∧ d = some vs)
  | [] => by
      simp only [rowsEv, List.map_nil, firstM, List.not_mem_nil, false_imp_iff, implies_true, true_and]
      constructor
      · exact Or.inr
      · rintro (⟨pre, x, post, h, -⟩ | h)
        · simp at h
        · exact h
  | x :: rows => by
      have ih := first_out_spec env db r d vs rows
      simp only [rowsEv, List.map_cons] at ih ⊢
      rcases hw : evC env db r r x.when with _ | _ | _
      · simp only [firstM, reduceCtorEq, false_iff, not_or]
        refine ⟨?_, fun h => by simp [hw] at h⟩
        rintro ⟨pre, y, post, h, hp, hy, -⟩
        rcases pre with _ | ⟨z, pre⟩
        · simp at h; rw [← h.1, hw] at hy; simp at hy
        · simp at h; rw [← h.1] at hp; simp [hw] at hp
      · simp only [firstM]
        rw [ih]
        constructor
        · rintro (⟨pre, y, post, h, hp, hy, ho⟩ | ⟨h, hd⟩)
          · refine Or.inl ⟨x :: pre, y, post, by simp [h], ?_, hy, ho⟩
            intro z hz; simp at hz; rcases hz with rfl | hz
            · exact hw
            · exact hp z hz
          · refine Or.inr ⟨?_, hd⟩
            intro z hz; simp at hz; rcases hz with rfl | hz
            · exact hw
            · exact h z hz
        · rintro (⟨pre, y, post, h, hp, hy, ho⟩ | ⟨h, hd⟩)
          · rcases pre with _ | ⟨z, pre⟩
            · simp at h; rw [← h.1, hw] at hy; simp at hy
            · simp at h; obtain ⟨rfl, rfl⟩ := h
              exact Or.inl ⟨pre, y, post, rfl, fun w hw' => hp w (by simp [hw']), hy, ho⟩
          · exact Or.inr ⟨fun z hz => h z (by simp [hz]), hd⟩
      · rcases ho : outV env db r x with _ | ws
        · simp only [firstM, reduceCtorEq, false_iff, not_or]
          refine ⟨?_, fun h => by simp [hw] at h⟩
          rintro ⟨pre, y, post, h, hp, hy, hf⟩
          rcases pre with _ | ⟨z, pre⟩
          · simp at h; rw [← h.1] at hf
            rw [← outV_some] at hf; rw [ho] at hf; simp at hf
          · simp at h; rw [← h.1] at hp; simp [hw] at hp
        · simp only [firstM, Option.some.injEq]
          constructor
          · rintro rfl
            exact Or.inl ⟨[], x, rows, rfl, by simp, hw, (outV_some env db r x _).1 ho⟩
          · rintro (⟨pre, y, post, h, hp, hy, hf⟩ | ⟨h, -⟩)
            · rcases pre with _ | ⟨z, pre⟩
              · simp at h; rw [← h.1] at hf; rw [← outV_some, ho] at hf; simpa using hf
              · simp at h; rw [← h.1] at hp; simp [hw] at hp
            · simp [hw] at h

/-- **uncomputable_output_refuses.** "An output that cannot be computed is an error, never the table's default": the
first TRUE row (every row before it FALSE) with an output term that cannot be computed or is empty gives no result,
whatever the rows after it and the default. -/
theorem uncomputable_output_refuses (env : Env) (db : DB F R) (r : Rec F) (d : Option (List ℚ))
    (pre : List (MRow F R)) (x : MRow F R) (post : List (MRow F R))
    (hp : ∀ y ∈ pre, evC env db r r y.when = some false) (hx : evC env db r r x.when = some true)
    (he : ∃ e ∈ x.outs, (evE env db r r e).join = none) :
    firstM d (rowsEv env db r (pre ++ x :: post)) = none := by
  have ho : outV env db r x = none := (mapO_none _ _).2 he
  induction pre with
  | nil => simp [rowsEv, firstM, hx, ho]
  | cons y pre ih =>
      have hy := hp y (by simp)
      simp only [rowsEv, List.cons_append, List.map_cons, hy, firstM] at ih ⊢
      exact ih fun z hz => hp z (by simp [hz])

/-- The same law for a whole table: its inputs bound, then its rows. -/
theorem table_uncomputable_output_refuses (t : MTable F R) (db : DB F R) (r : Rec F)
    (pre : List (MRow F R)) (x : MRow F R) (post : List (MRow F R)) (hr : t.rows = pre ++ x :: post)
    (hp : ∀ y ∈ pre, evC (evIns db r t.inputs []) db r r y.when = some false)
    (hx : evC (evIns db r t.inputs []) db r r x.when = some true)
    (he : ∃ e ∈ x.outs, (evE (evIns db r t.inputs []) db r r e).join = none) : judgeM t db r = none := by
  rw [judgeM, hr]; exact uncomputable_output_refuses _ _ _ _ pre x post hp hx he

/-- **prio_uncomputable_refuses.** PRIORITY (one ranked output, Cond3's `prioD`): a TRUE row whose output cannot be
computed or is empty gives no result: it could rank above any other. In z0 a PRIORITY output is a literal
from its `values`, never NULL, so no table the Go saves today meets the hypothesis: the law covers a term output there
only if one is allowed later. -/
theorem prio_uncomputable_refuses (order : List ℚ) (d : Option ℚ) (xs : List (Ev F)) (fs : List F)
    (h : (some true, none, fs) ∈ xs) : prioD order d xs = none := by
  unfold prioD
  have hall : ¬ xs.all (·.1 == some false) = true := by
    intro ha; have := List.all_eq_true.1 ha _ h; simp at this
  simp only [hall, Bool.false_eq_true, ite_false]
  rcases best order xs with _ | k
  · rfl
  · have : ¬ xs.all (fun x => x.1 == some false || (rk order x.2.1).any (k ≤ ·)) = true := by
      intro ha; have := List.all_eq_true.1 ha _ h; simp [rk] at this
    simp only [this, Bool.false_eq_true, ite_false]

/-! ## One output: Cond3's FIRST -/

/-- Cond3's FIRST table read as a value table with one output per row (its fields aside). -/
def ofT3 (t : Table F R) : MTable F R :=
  ⟨t.inputs, t.dflt.map ([·]), t.rows.map fun x => ⟨x.when, [x.out]⟩⟩

theorem firstM_firstD (d : Option ℚ) :
    ∀ xs : List (Ev F),
      firstM (d.map ([·])) (xs.map fun x => (x.1, x.2.1.map ([·]))) = (firstD d xs).map fun p => [p.1]
  | [] => by cases d <;> rfl
  | (w, v, fs) :: xs => by
      rcases w with _ | _ | _ <;> rcases v with _ | v <;> simp [firstM, firstD, firstM_firstD d xs]

/-- **one_output_is_cond3.** On a FIRST table with one output per row, this judge is Cond3's `judge`, its value: the
multi-output reading extends Cond3's, whose FIRST laws are its one-output instance. -/
theorem one_output_is_cond3 (t : Table F R) (ht : t.hit = .first) (db : DB F R) (r : Rec F) :
    judgeM (ofT3 t) db r = (judge t db r).map fun p => [p.1] := by
  simp only [judgeM, judge, ht, decideD, ofT3]
  rw [← firstM_firstD]
  congr 1
  simp only [rowsEv, evRows, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, outV, mapO, Prod.mk.injEq, true_and]
  rcases (evE (evIns db r t.inputs []) db r r x.out).join with _ | q <;> rfl

/-! ## Witnesses and controls -/

/-- A line of an order: its amount. -/
def line (a : ℚ) : Rec Unit := ⟨fun _ => some a, fun _ => none⟩
def anchor : Rec Unit := ⟨fun _ => some 1, fun _ => none⟩

/-- The example tax: `gross` is `sum(amount)` over the lines (input 0, a read of records); row 1 `gross > 10000` gives
`(gross - 10000) * 0.2 + 1500`, row 2 `true` gives 0. -/
def tax : MTable Unit Unit :=
  { inputs := [.one (.ag .sum () () (.all []))]
    rows := [⟨.cmp .lt (.lit 10000) (.inp 0),
              [.ar .add (.ar .mul (.ar .sub (.inp 0) (.lit 10000)) (.lit (1 / 5))) (.lit 1500)]⟩,
             ⟨.all [], [.lit 0]⟩] }

/-- **tax_story.** 8000 and 12000: 3500, from the term; 5000: the second row's 0; no line: the sum is 0, the second
row's 0; a line with no amount: the sum cannot be computed, row 1 is NULL, no result. -/
theorem tax_story :
    judgeM tax (fun _ => [line 8000, line 12000]) anchor = some [3500] ∧
      judgeM tax (fun _ => [line 5000]) anchor = some [0] ∧
      judgeM tax (fun _ => []) anchor = some [0] ∧
      judgeM tax (fun _ => [line 8000, ⟨fun _ => none, fun _ => none⟩]) anchor = none := by
  decide +kernel

/-- Two outputs, per head and gross; inputs `gross` (300) and `heads`, the caller's (literals). Row 1 `true` gives
`[gross / heads, gross]`, row 2 `true` gives `[0, gross]`; the default is `[0, 0]`. -/
def perHead (heads : ℚ) : MTable Unit Unit :=
  { inputs := [.one (.lit 300), .one (.lit heads)]
    dflt := some [0, 0]
    rows := [⟨.all [], [.ar .div (.inp 0) (.inp 1), .inp 0]⟩, ⟨.all [], [.lit 0, .inp 0]⟩] }

/-- **per_head_story.** 300 over 3 heads gives `[100, 300]`; over 0 heads the first output cannot be computed and the
table gives no result: not the default `[0, 0]`, not row 2's `[0, 300]`. -/
theorem per_head_story :
    judgeM (perHead 3) (fun _ => []) anchor = some [100, 300] ∧ judgeM (perHead 0) (fun _ => []) anchor = none := by
  decide +kernel

/-- A FIRST that falls back to the default when the winning row's outputs cannot be computed. -/
def firstFB {α : Type} (d : Option α) : List (Option Bool × Option α) → Option α
  | [] => d
  | (some false, _) :: xs => firstFB d xs
  | (some true, some v) :: _ => some v
  | (some true, none) :: _ => d
  | _ :: _ => none

/-- A FIRST that passes over a TRUE row whose outputs cannot be computed. -/
def firstSkip {α : Type} (d : Option α) : List (Option Bool × Option α) → Option α
  | [] => d
  | (some false, _) :: xs => firstSkip d xs
  | (some true, some v) :: _ => some v
  | (some true, none) :: xs => firstSkip d xs
  | _ :: _ => none

/-- **Control** ("an uncomputable output falls back to the default"): over 0 heads it answers `[0, 0]`, where z0 gives
no result. -/
theorem fallback_default_breaks :
    firstFB (perHead 0).dflt (rowsEv (evIns (fun _ => []) anchor (perHead 0).inputs []) (fun _ => []) anchor
      (perHead 0).rows) = some [0, 0] ∧ judgeM (perHead 0) (fun _ => []) anchor = none := by
  decide +kernel

/-- **Control** (a row whose output cannot be computed passed over): over 0 heads it answers row 2's `[0, 300]`. -/
theorem skip_row_breaks :
    firstSkip (perHead 0).dflt (rowsEv (evIns (fun _ => []) anchor (perHead 0).inputs []) (fun _ => []) anchor
      (perHead 0).rows) = some [0, 300] ∧ judgeM (perHead 0) (fun _ => []) anchor = none := by
  decide +kernel

/-- A row whose output is `300 - $input.0`, input 0 the empty field `discount` of the anchor (NULL), default `[5]`. -/
def nullOut : MTable Unit Unit :=
  { inputs := [.one (.col ())], dflt := some [5], rows := [⟨.all [], [.ar .sub (.lit 300) (.inp 0)]⟩] }

/-- The anchor with no `discount`. -/
def bare : Rec Unit := ⟨fun _ => none, fun _ => none⟩

/-- A judge that reads an empty output as 0 (a mutant of `outV`). -/
def outVZ (env : Env) (db : DB F R) (r : Rec F) (x : MRow F R) : Option (List ℚ) :=
  mapO (fun e => (evE env db r r e).map (·.getD 0)) x.outs

def judgeZ (t : MTable F R) (db : DB F R) (r : Rec F) : Option (List ℚ) :=
  firstM t.dflt ((t.rows).map fun x => (evC (evIns db r t.inputs []) db r r x.when, outVZ (evIns db r t.inputs []) db r x))

/-- **null_output_refuses**: an output that computes NULL (the term over an empty field) gives no result, not the
default `[5]`; with a discount of 20 the row gives `[280]`. -/
theorem null_output_refuses :
    judgeM nullOut (fun _ => []) bare = none ∧
      judgeM nullOut (fun _ => []) ⟨fun _ => some 20, fun _ => none⟩ = some [280] := by
  decide +kernel

/-- **Control** (an empty output read as 0): the same table answers `[0]`, where z0 gives no result. -/
theorem null_as_zero_breaks :
    judgeZ nullOut (fun _ => []) bare = some [0] ∧ judgeM nullOut (fun _ => []) bare = none := by
  decide +kernel

end Z0laws.ValueOut

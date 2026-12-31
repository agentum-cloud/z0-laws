import Mathlib.Tactic
import Z0laws.Controls

/-!
# Untouched: whom a change of a permission table cannot touch, and a row that opens nothing

z0 judges a permission table before any record is read, by the facts known of a request (who asks, the kind, an owner or
not, the action); every other test is UNKNOWN. Asked of the table in force and of a later one, for a few people, this is
to give two sentences to a person: "this changes nothing for them", and "this row opens nothing".

Model. A request and its record are ONE map from names to values (`Controls.Rec`): `$actor.id`, `$request.action` and the
other facts are fields of it beside the fields of the record. `known` lists the facts that are known, `Cnd.blind known` is
the judge by them alone (Go's `Plan.fixed`), `Cnd.ev σ r` the judge of the request on the record and the data, and
`Controls.known_sound` joins the two. A fact that is known to be EMPTY is not in `known`: a test of it is UNKNOWN here.
A row is allow or deny, a condition, and the fields that it gives (`none`: no limit). Two rows are one row when these
three are the same, each input that the condition names written out in its place; the key is no part of it.
`word` is the answer for a request that asks for the fields `S`: `[]` is the bare admission, `[f]` says whether `f` is open,
the changed fields say whether a write passes. UNKNOWN of a deny row refuses, as `untold` (`allowed_iff`).

Laws.
* `untouched_sound`: where every row that is in one table alone is FALSE by the known facts, both tables give one `word`,
  for every record, all data and all fields, and the TRUE allow rows give the same fields. The word has three values, so a
  refusal does not turn from "refused" into "cannot be told" either. It rests on `live_same`: the rows that are not FALSE are
  the same rows, so whatever is computed from the SET of them agrees.
* `one_stranger_is_enough`: `$actor.id` tested for equality alone (`EqOnly`), an id that a condition does not name has the
  answer of each other one, for what the known facts decide. `untouched_for_everybody`: the ids that the CHANGED rows name,
  and one other, stand for everybody.
* `idle_sound`: an allow row that is FALSE by the known facts, or stands in a table that refuses by them, or beside
  ANOTHER allow row that is TRUE by them and limits no field, can be taken away: one word, for every record and all
  fields. `idle_for_everybody`: here the ids that ANY row of the table names are asked, and one other: the row alone is
  not enough (`idle_unasked_name_breaks`).

Controls. `unknown_change_touches`, `named_stranger_breaks`, `order_breaks`, `fact_as_name_breaks`,
`defaulted_fact_breaks`, `idle_needs_the_deny`, `idle_unasked_name_breaks`, `limited_cover_breaks`,
`two_idle_rows_break`, `other_row_is_named`. Witnesses: `bob_alone_is_touched`, `closed_row_is_idle`, `covered_row_is_idle`.

What the implementation must do (each a test):
* `known` holds only what is true of every request that the sentence is about. A fact that was not asked (the handler,
  the kind of the token, a visitor, whether the actor is an owner when that cannot be read) is UNKNOWN, never its zero
  value, or each of its values is asked (`defaulted_fact_breaks`);
* `$actor.id` is compared by `eq`, `ne`, `in`, `not_in` alone, with ids, facts, `null` and what is not known; the save
  refuses an order on it. The equality is the judge's own;
* the named ids are read from every condition, on either side of a comparison. Compared with another fact, an id that is
  the value of that fact counts as named (`fact_as_name_breaks`);
* a changed input changes every row that reads it;
* a row is said to be idle by itself: two rows that cover each other cannot both go (`two_idle_rows_break`).

Not claimed. Which row a refusal names (`other_row_is_named`), nor which row it comes nearest to. What is computed from
the rows that are FALSE too: the fields that an audit row keeps no value of are read from the whole table. The mask of an
answer is the word of a `get`: a cell of its own. That a table is within the bounds of its size. A comparison of
`$actor.id` with a field of the record is UNKNOWN by the known facts: it is never the ground of either sentence, and
nothing is said of it. The converse: a person who is not called untouched may be so. The hook, a unique index, the scope
of a token. A visitor, for whom only some allow rows count, has no id: `untouched_sound` and `idle_sound` hold of the rows that
are left for a visitor, the two laws for everybody do not speak of one.
-/

namespace Z0Laws.Untouched

open Z0Laws.Controls

variable {F V : Type} [DecidableEq F]

/-! ## A table -/

structure Row (F V : Type) where
  allow : Bool
  when : Cnd F V
  /-- The fields that an allow row gives; `none` is no limit, and `some []` gives none. -/
  fields : Option (List F) := none

def Row.gives (w : Row F V) (f : F) : Bool := w.fields.all fun l => decide (f ∈ l)

/-- Some row of the side has the value `v`. -/
def hit (T : List (Row F V)) (val : Row F V → Option Bool) (side : Bool) (v : Option Bool) : Bool :=
  T.any fun w => w.allow == side && val w == v

/-- Some TRUE allow row gives the field. -/
def opens (T : List (Row F V)) (val : Row F V → Option Bool) (f : F) : Bool :=
  T.any fun w => w.allow && val w == some true && w.gives f

/-- `untold`: a row that could not be judged refuses. -/
inductive Word | allowed | refused | untold
  deriving DecidableEq

/-- The answer for a request that asks for the fields `S`. -/
def word (T : List (Row F V)) (val : Row F V → Option Bool) (S : List F) : Word :=
  if hit T val false (some true) then .refused
  else if hit T val false none then .untold
  else if hit T val true (some true) then if S.all (opens T val) then .allowed else .refused
  else if hit T val true none then .untold else .refused

/-- The judge of a row by the known facts, and on a record with the data. -/
abbrev Row.blind (known : List (F × V)) (w : Row F V) : Option Bool := w.when.blind known
abbrev Row.ev (σ : Snap F V) (r : Rec F V) (w : Row F V) : Option Bool := w.when.ev σ r

/-- **allowed_iff.** The rule in words: an allow row is TRUE, every deny row is FALSE, and each field asked for is given by a
TRUE allow row. With `S = []` it is `Cond3.decide_spec`. -/
theorem allowed_iff (T : List (Row F V)) (val : Row F V → Option Bool) (S : List F) :
    word T val S = .allowed ↔ (∃ w ∈ T, w.allow = true ∧ val w = some true) ∧
      (∀ d ∈ T, d.allow = false → val d = some false) ∧
      ∀ f ∈ S, ∃ w ∈ T, w.allow = true ∧ val w = some true ∧ w.gives f = true := by
  have hd : (∀ d ∈ T, d.allow = false → val d = some false) ↔
      hit T val false (some true) = false ∧ hit T val false none = false := by
    simp only [hit, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    constructor
    · exact fun h => ⟨fun d hd ha hv => by simp [h d hd ha] at hv, fun d hd ha hv => by simp [h d hd ha] at hv⟩
    · intro ⟨h1, h2⟩ d hd ha
      rcases hv : val d with _ | _ | _
      · exact absurd hv (h2 d hd ha)
      · rfl
      · exact absurd hv (h1 d hd ha)
  have ha : (∃ w ∈ T, w.allow = true ∧ val w = some true) ↔ hit T val true (some true) = true := by
    simp [hit]
  have hf : (∀ f ∈ S, ∃ w ∈ T, w.allow = true ∧ val w = some true ∧ w.gives f = true) ↔ S.all (opens T val) = true := by
    simp [opens, and_assoc]
  rw [hd, ha, hf, word]
  split_ifs <;> simp_all

/-! ## Untouched -/

/-- The rows that are in one of the two tables alone. -/
def Changed (T T' : List (Row F V)) (w : Row F V) : Prop := (w ∈ T ∧ w ∉ T') ∨ (w ∈ T' ∧ w ∉ T)

/-- The request and the record hold the known facts. -/
def Holds (known : List (F × V)) (r : Rec F V) : Prop := ∀ p ∈ known, r p.1 = some p.2

theorem live_same {T T' : List (Row F V)} {known : List (F × V)} {r : Rec F V}
    (h : ∀ w, Changed T T' w → w.blind known = some false) (hr : Holds known r) (σ : Snap F V) (w : Row F V)
    (hw : w.ev σ r ≠ some false) : w ∈ T ↔ w ∈ T' := by
  by_contra hc
  exact hw (known_sound hr σ _ _ (h w (by unfold Changed; tauto)))

omit [DecidableEq F] in
theorem any_same {T T' : List (Row F V)} {p : Row F V → Bool} (h : ∀ w, p w = true → (w ∈ T ↔ w ∈ T')) :
    T.any p = T'.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨w, hw, hp⟩ => ⟨w, (h w hp).1 hw, hp⟩, fun ⟨w, hw, hp⟩ => ⟨w, (h w hp).2 hw, hp⟩⟩

/-- **untouched_sound.** Every row that is in one table alone is FALSE by the known facts. Then on every request that holds
them, whatever the record and the data, both tables give one word for all fields, and their TRUE allow rows give the same
fields (also where a deny row refuses). -/
theorem untouched_sound {T T' : List (Row F V)} {known : List (F × V)}
    (h : ∀ w, Changed T T' w → w.blind known = some false) {r : Rec F V} (hr : Holds known r) (σ : Snap F V) :
    (∀ S, word T (Row.ev σ r) S = word T' (Row.ev σ r) S) ∧ ∀ f, opens T (Row.ev σ r) f = opens T' (Row.ev σ r) f := by
  have hl := live_same h hr σ
  have hh : ∀ side v, v ≠ some false → hit T (Row.ev σ r) side v = hit T' (Row.ev σ r) side v := fun side v hv =>
    any_same fun w hp => hl w (by simp only [Bool.and_eq_true, beq_iff_eq] at hp; rw [hp.2]; exact hv)
  have ho : opens T (Row.ev σ r) = opens T' (Row.ev σ r) := funext fun f =>
    any_same fun w hp => hl w (by simp only [Bool.and_eq_true, beq_iff_eq] at hp; rw [hp.1.2]; decide)
  exact ⟨fun S => by simp only [word, hh _ _ (by decide : some true ≠ some false), hh _ _ (by decide : none ≠ some false), ho],
    congrFun ho⟩

/-! ## One stranger is enough -/

section Stranger
variable [DecidableEq V]

/-- "`x` is one of these": the values `vs`, and what the names `gs` hold (`eq` and `in`; `ne` and `not_in` are its `not`).
An empty `x` is UNKNOWN, and so is no match beside an empty member. -/
def amongT (x : F) (vs : List V) (gs : List F) : Test F V where
  reads := x :: gs
  val := fun _ r => (r x).bind fun a =>
    if a ∈ vs ∨ ∃ g ∈ gs, r g = some a then some true else if ∃ g ∈ gs, r g = none then none else some false

/-- "`x` is not empty" (`ne null`; `eq null` is its `not`). -/
def isSetT (x : F) : Test F V where
  reads := [x]
  val := fun _ r => some (r x).isSome

/-- The condition compares the id `i` for equality alone, and names no id outside `names`. Of each of its tests: it does not
read `i`; or the known facts do not decide it, as it reads other data or a name that is not known (a field of the record);
or it asks whether there is an id; or it is an `amongT`, whose values, and the known values that it compares, are in
`names`. -/
def EqOnly (i : F) (names : List V) (rest : List (F × V)) : Cnd F V → Prop
  | .test t => i ∉ t.reads ∨ t.data = true ∨ (∃ f ∈ t.reads, f ≠ i ∧ f ∉ rest.map Prod.fst) ∨ t = isSetT i ∨
      ∃ x vs gs, t = amongT x vs gs ∧ (∀ v ∈ vs, v ∈ names) ∧ ∀ g ∈ x :: gs, g ≠ i → ∀ v, (g, v) ∈ rest → v ∈ names
  | .and a b | .or a b => EqOnly i names rest a ∧ EqOnly i names rest b
  | .not a => EqOnly i names rest a

omit [DecidableEq V] in
theorem hand_self (i : F) (a : V) (rest : List (F × V)) : hand ((i, a) :: rest) i = some a := by simp [hand]

omit [DecidableEq V] in
theorem hand_other {i f : F} (hf : f ≠ i) (a : V) (rest : List (F × V)) : hand ((i, a) :: rest) f = hand rest f := by
  simp [hand, Ne.symm hf]

omit [DecidableEq V] in
theorem hand_mem {f : F} {v : V} {rest : List (F × V)} (h : hand rest f = some v) : (f, v) ∈ rest := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have : p.1 = f := by simpa using List.find?_some hp
  exact this ▸ List.mem_of_find?_eq_some hp

/-- **one_stranger_is_enough.** Two ids that the condition does not name: the known facts decide it alike for both. Nothing is
said of a test that they leave UNKNOWN: on a record that holds the one id and not the other, its answers may differ. -/
theorem one_stranger_is_enough {i : F} {names : List V} {rest : List (F × V)} {a b : V} (ha : a ∉ names) (hb : b ∉ names) :
    ∀ c : Cnd F V, EqOnly i names rest c → c.blind ((i, a) :: rest) = c.blind ((i, b) :: rest)
  | .not c, h => by simp only [Cnd.blind, one_stranger_is_enough ha hb c h]
  | .and c d, h | .or c d, h => by
    simp only [Cnd.blind, one_stranger_is_enough ha hb c h.1, one_stranger_is_enough ha hb d h.2]
  | .test t, h => by
    have hs : ∀ f, (hand ((i, a) :: rest) f).isSome = (hand ((i, b) :: rest) f).isSome := fun f => by
      by_cases hf : f = i
      · subst hf; simp [hand_self]
      · simp [hand_other hf]
    simp only [Cnd.blind, hs]
    split
    swap
    · rfl
    next hk =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hk
    rcases h with h | h | ⟨f, hf, hfi, hfr⟩ | rfl | ⟨x, vs, gs, rfl, hvs, hgs⟩
    · exact congrArg _ (only_congr fun f hf => by
        have : f ≠ i := fun e => h (e ▸ hf)
        rw [hand_other this, hand_other this])
    · rw [hk.1] at h; cases h
    · have := hk.2 f hf
      rw [hand_other hfi] at this
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
      exact absurd (List.mem_map_of_mem (f := Prod.fst) (hand_mem hv)) hfr
    · simp [isSetT, only, hand_self]
    · -- the value of a name that is not `i` is a named one, so neither `a` nor `b`
      have hn : ∀ {z : V}, z ∉ names → ∀ g ∈ x :: gs, g ≠ i → hand rest g ≠ some z := fun hz g hg hgi e =>
        hz (hgs g hg hgi _ (hand_mem e))
      have key : ∀ z : V, z ∉ names → (amongT x vs gs).val none (only (x :: gs) (hand ((i, z) :: rest))) =
          if x = i then (if i ∈ gs then some true else if ∃ g ∈ gs, g ≠ i ∧ hand rest g = none then none else some false)
          else (hand rest x).bind fun v => if v ∈ vs ∨ ∃ g ∈ gs, g ≠ i ∧ hand rest g = some v then some true
            else if ∃ g ∈ gs, g ≠ i ∧ hand rest g = none then none else some false := by
        intro z hz
        have hin : ∀ g ∈ gs, only (x :: gs) (hand ((i, z) :: rest)) g = hand ((i, z) :: rest) g := fun g hg => by
          simp [only, hg]
        have hx : only (x :: gs) (hand ((i, z) :: rest)) x = hand ((i, z) :: rest) x := by simp [only]
        have hnone : (∃ g ∈ gs, only (x :: gs) (hand ((i, z) :: rest)) g = none) ↔ ∃ g ∈ gs, g ≠ i ∧ hand rest g = none := by
          refine exists_congr fun g => and_congr_right fun hg => ?_
          rw [hin g hg]
          by_cases hgi : g = i
          · subst hgi; simp [hand_self]
          · simp [hand_other hgi, hgi]
        simp only [amongT, hx, hnone]
        by_cases hxi : x = i
        · subst hxi
          have h1 : (z ∈ vs ∨ ∃ g ∈ gs, only (x :: gs) (hand ((x, z) :: rest)) g = some z) ↔ x ∈ gs := by
            constructor
            · rintro (hv | ⟨g, hg, e⟩)
              · exact absurd (hvs z hv) hz
              · rw [hin g hg] at e
                by_cases hgi : g = x
                · exact hgi ▸ hg
                · rw [hand_other hgi] at e
                  exact absurd e (hn hz g (List.mem_cons_of_mem _ hg) hgi)
            · exact fun hg => .inr ⟨x, hg, by rw [hin x hg, hand_self]⟩
          simp only [hand_self, Option.bind_some, h1, ite_true]
        · simp only [hand_other hxi, hxi, ite_false]
          rcases hv : hand rest x with _ | v
          · rfl
          · have h1 : (∃ g ∈ gs, only (x :: gs) (hand ((i, z) :: rest)) g = some v) ↔
                ∃ g ∈ gs, g ≠ i ∧ hand rest g = some v := by
              refine exists_congr fun g => and_congr_right fun hg => ?_
              rw [hin g hg]
              by_cases hgi : g = i
              · subst hgi
                have : z ≠ v := fun e => hn hz x (by simp) hxi (e ▸ hv)
                simp [hand_self, this]
              · simp [hand_other hgi, hgi]
            simp only [Option.bind_some, h1]
      exact (key a ha).trans (key b hb).symm

/-- **untouched_for_everybody.** The ids that the changed rows name, and one other (`z`), are asked with the facts `rest`. When
each changed row is FALSE for each of them, the two tables agree for everybody, on every record, with these facts. An id
that only rows of both tables name is a stranger here. -/
theorem untouched_for_everybody {T T' : List (Row F V)} {i : F} {names : List V} {rest : List (F × V)} {z : V}
    (hn : ∀ w, Changed T T' w → EqOnly i names rest w.when) (hz : z ∉ names)
    (h : ∀ a ∈ z :: names, ∀ w, Changed T T' w → w.blind ((i, a) :: rest) = some false)
    (a : V) {r : Rec F V} (hr : Holds ((i, a) :: rest) r) (σ : Snap F V) :
    (∀ S, word T (Row.ev σ r) S = word T' (Row.ev σ r) S) ∧ ∀ f, opens T (Row.ev σ r) f = opens T' (Row.ev σ r) f := by
  refine untouched_sound (fun w hw => ?_) hr σ
  by_cases ha : a ∈ names
  · exact h a (List.mem_cons_of_mem _ ha) w hw
  · rw [Row.blind, one_stranger_is_enough ha hz _ (hn w hw)]
    exact h z (by simp) w hw

end Stranger

/-! ## A row that opens nothing -/

/-- The table refuses by the known facts, whatever the record: a deny row is TRUE, or every allow row is FALSE. -/
def refusesAll (known : List (F × V)) (T : List (Row F V)) : Bool :=
  (T.any fun d => !d.allow && d.blind known == some true) || T.all fun w => !w.allow || w.blind known == some false

/-- The row `w` opens nothing, by the known facts, beside the other rows of its table: it is FALSE, or the table refuses, or
another allow row that limits no field is TRUE. -/
def idle (known : List (F × V)) (others : List (Row F V)) (w : Row F V) : Bool :=
  w.blind known == some false || refusesAll known (w :: others) ||
    others.any fun c => c.allow && c.fields.isNone && c.blind known == some true

theorem idle_iff {known : List (F × V)} {others : List (Row F V)} {w : Row F V} (hw : w.allow = true) :
    idle known others w = true ↔ w.blind known = some false ∨ (∃ d ∈ others, d.allow = false ∧ d.blind known = some true) ∨
      ∃ c ∈ others, c.allow = true ∧ c.fields = none ∧ c.blind known = some true := by
  simp only [idle, refusesAll, List.any_cons, List.all_cons, hw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, false_or, and_assoc]
  constructor
  · rintro ((h | h | h) | h)
    exacts [.inl h, .inr (.inl h), .inl h.1, .inr (.inr h)]
  · rintro (h | h | h)
    exacts [.inl (.inl h), .inl (.inr (.inl h)), .inr h]

/-- **idle_sound.** An allow row that is idle by the known facts is taken away. On every request that holds them, whatever the
record and the data, the table gives the same word for all fields: the admission, each open field, each write. (Where a deny row
is TRUE nothing is open, and what its TRUE allow rows would give, `opens`, may be less.) -/
theorem idle_sound {pre post : List (Row F V)} {w : Row F V} {known : List (F × V)} (hw : w.allow = true)
    (h : idle known (pre ++ post) w = true) {r : Rec F V} (hr : Holds known r) (σ : Snap F V) (S : List F) :
    word (pre ++ w :: post) (Row.ev σ r) S = word (pre ++ post) (Row.ev σ r) S := by
  have hdeny : ∀ v, hit (pre ++ w :: post) (Row.ev σ r) false v = hit (pre ++ post) (Row.ev σ r) false v := fun v => by
    simp [hit, List.any_append, hw]
  rcases (idle_iff hw).1 h with h | ⟨d, hd, hda, hdt⟩ | ⟨c, hc, hca, hcf, hct⟩
  · have hf : w.ev σ r = some false := known_sound hr σ _ _ h
    have ha : ∀ v, v ≠ some false → hit (pre ++ w :: post) (Row.ev σ r) true v = hit (pre ++ post) (Row.ev σ r) true v :=
      fun v hv => by
        have : (some false == v) = false := by simpa using Ne.symm hv
        simp [hit, List.any_append, hf, this]
    have ho : opens (pre ++ w :: post) (Row.ev σ r) = opens (pre ++ post) (Row.ev σ r) := funext fun f => by
      simp [opens, List.any_append, hf]
    simp only [word, hdeny, ha _ (by decide : some true ≠ some false), ha _ (by decide : none ≠ some false), ho]
  · have : hit (pre ++ post) (Row.ev σ r) false (some true) = true :=
      List.any_eq_true.2 ⟨d, hd, by simp [hda, show d.ev σ r = some true from known_sound hr σ _ _ hdt]⟩
    simp only [word, hdeny, this, ite_true]
  · have hcv : c.ev σ r = some true := known_sound hr σ _ _ hct
    have hc' : c ∈ pre ++ w :: post := by
      simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto
    have hh : ∀ T : List (Row F V), c ∈ T → hit T (Row.ev σ r) true (some true) = true := fun T hT =>
      List.any_eq_true.2 ⟨c, hT, by simp [hca, hcv]⟩
    have ho : ∀ T : List (Row F V), c ∈ T → S.all (opens T (Row.ev σ r)) = true := fun T hT =>
      List.all_eq_true.2 fun f _ => List.any_eq_true.2 ⟨c, hT, by simp [hca, hcv, Row.gives, hcf]⟩
    simp only [word, hdeny, hh _ hc, hh _ hc', ho _ hc, ho _ hc', ite_true]

/-- **idle_for_everybody.** The ids that ANY row of the table names, and one other (`z`), are asked with the facts `rest`. When
the row is idle for each of them, it is so for everybody with these facts: taking it away changes no word. The reason may be
another one for each id. -/
theorem idle_for_everybody [DecidableEq V] {pre post : List (Row F V)} {w : Row F V} {i : F} {names : List V}
    {rest : List (F × V)} {z : V} (hw : w.allow = true) (hn : ∀ x ∈ pre ++ w :: post, EqOnly i names rest x.when)
    (hz : z ∉ names) (h : ∀ a ∈ z :: names, idle ((i, a) :: rest) (pre ++ post) w = true)
    (a : V) {r : Rec F V} (hr : Holds ((i, a) :: rest) r) (σ : Snap F V) (S : List F) :
    word (pre ++ w :: post) (Row.ev σ r) S = word (pre ++ post) (Row.ev σ r) S := by
  by_cases ha : a ∈ names
  · exact idle_sound hw (h a (List.mem_cons_of_mem _ ha)) hr σ S
  · have hb : ∀ x ∈ pre ++ w :: post, x.blind ((i, a) :: rest) = x.blind ((i, z) :: rest) := fun x hx =>
      one_stranger_is_enough ha hz _ (hn x hx)
    have hsub : ∀ x ∈ pre ++ post, x ∈ pre ++ w :: post := fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
    refine idle_sound hw ((idle_iff hw).2 ?_) hr σ S
    rw [hb w (by simp)]
    rcases (idle_iff hw).1 (h z (by simp)) with h | ⟨d, hd, hda, hdt⟩ | ⟨c, hc, hca, hcf, hct⟩
    · exact .inl h
    · exact .inr (.inl ⟨d, hd, hda, (hb d (hsub d hd)).trans hdt⟩)
    · exact .inr (.inr ⟨c, hc, hca, hcf, (hb c (hsub c hc)).trans hct⟩)

/-! ## Witnesses and controls: a bill

Names: who asks (0), the action (1: a get is 1, an approval is 2), an owner or not (2), the handler (3); of the bill the
amount (10) and who made it (11). Bob is 7, Carol 8, Dave 9. -/

def among (x : ℕ) (vs : List ℕ) (gs : List ℕ := []) : Cnd ℕ ℕ := .test (amongT x vs gs)
def upTo (n : ℕ) : Cnd ℕ ℕ := .test { reads := [10], val := fun _ r => (r 10).map fun x => decide (x ≤ n) }
def isOwner : Cnd ℕ ℕ := among 2 [1]
def approves : Cnd ℕ ℕ := among 1 [2]
/-- "They made the bill": a comparison of the id with a field of the record. -/
def own : Cnd ℕ ℕ := among 0 [] [11]
def anId : Cnd ℕ ℕ := .test (isSetT 0)

/-- A bill of the amount that `by_` made, and `who` approves, an owner or not, through the handler or none (0). -/
def ask (who owner amount by_ : ℕ) (handler : ℕ := 0) : Rec ℕ ℕ := fun f =>
  if f = 0 then some who else if f = 1 then some 2 else if f = 2 then some owner else if f = 3 then some handler
  else if f = 10 then some amount else if f = 11 then some by_ else none

/-- The facts that are asked: an approval, by one who is no owner. -/
def facts : List (ℕ × ℕ) := [(1, 2), (2, 0)]

/-- "Bob approves up to 100"; owners do what they like; nobody approves their own; a deny row that reads other data. -/
def bobTo (n : ℕ) : Row ℕ ℕ := ⟨true, .and (among 0 [7]) (.and approves (upTo n)), none⟩
def owners : Row ℕ ℕ := ⟨true, .and anId isOwner, none⟩
def notOwn : Row ℕ ℕ := ⟨false, .and own approves, none⟩
def noOther5 : Row ℕ ℕ := ⟨false, .not other5, none⟩

theorem changed_cons {T : List (Row ℕ ℕ)} {v v' w : Row ℕ ℕ} (h : Changed (v :: T) (v' :: T) w) : w = v ∨ w = v' := by
  simp only [Changed, List.mem_cons] at h; tauto

/-- **bob_alone_is_touched.** Bob's 100 becomes 200. The changed rows name Bob alone. Asked of a get, they are FALSE for him
and for 9, whom nothing names: the tables agree for everybody, on every bill. Asked of an approval by one who is no owner, they are FALSE
for 9: the tables agree for everybody but Bob, the bills that they made included. For Bob the rows are UNKNOWN, and on a bill
of 150 the answers differ. The tables hold a test of each form that `EqOnly` admits. -/
theorem bob_alone_is_touched :
    let T := [bobTo 100, owners, notOwn, noOther5]
    let T' := [bobTo 200, owners, notOwn, noOther5]
    (∀ a r, Holds ((0, a) :: [(1, 1), (2, 0)]) r → ∀ σ S, word T (Row.ev σ r) S = word T' (Row.ev σ r) S) ∧
      (∀ a ≠ 7, ∀ r, Holds ((0, a) :: facts) r → ∀ σ S, word T (Row.ev σ r) S = word T' (Row.ev σ r) S) ∧
      (∀ w ∈ T ++ T', EqOnly 0 [7] facts w.when) ∧
      (bobTo 100).blind ((0, 7) :: facts) = none ∧
      word T (Row.ev σ5 (ask 7 0 150 9)) [] = .refused ∧ word T' (Row.ev σ5 (ask 7 0 150 9)) [] = .allowed := by
  have he : ∀ rest n, EqOnly 0 [7] rest (bobTo n).when := fun _ n =>
    ⟨.inr <| .inr <| .inr <| .inr ⟨0, [7], [], rfl, by simp, by simp⟩, .inl (by simp [amongT]), .inl (by simp)⟩
  refine ⟨fun a r hr σ => (untouched_for_everybody (names := [7]) (z := 9) (fun w hw => ?_) (by decide)
    (fun b hb w hw => ?_) a hr σ).1, fun a ha r hr σ => (untouched_sound (fun w hw => ?_) hr σ).1, ?_, by decide, by decide, by decide⟩
  · rcases changed_cons hw with rfl | rfl <;> exact he _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases changed_cons hw with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
  · have hb : ∀ n, (bobTo n).blind ((0, a) :: facts) = some false := fun n => by
      rw [Row.blind, one_stranger_is_enough (names := [7]) (b := 9) (by simpa using ha) (by decide) _ (he _ n)]
      rfl
    rcases changed_cons hw with rfl | rfl <;> exact hb _
  · intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact he _ _
      | exact ⟨.inr <| .inr <| .inr <| .inl rfl, .inl (by simp [amongT])⟩
      | exact ⟨.inr <| .inr <| .inl ⟨11, by simp [amongT], by decide, by decide⟩, .inl (by simp [amongT])⟩
      | exact .inr (.inl rfl)

/-- **unknown_change_touches.** Control of `untouched_sound`: a changed row that is only UNKNOWN by the known facts. "Up to 100"
becomes "up to 200" for all: on a bill of 50 both allow it, on one of 150 they differ. -/
theorem unknown_change_touches :
    let old : Row ℕ ℕ := ⟨true, upTo 100, none⟩
    let new_ : Row ℕ ℕ := ⟨true, upTo 200, none⟩
    old.blind ((0, 9) :: facts) = none ∧ new_.blind ((0, 9) :: facts) = none ∧
      word [old] (Row.ev σ0 (ask 9 0 50 7)) [] = word [new_] (Row.ev σ0 (ask 9 0 50 7)) [] ∧
      word [old] (Row.ev σ0 (ask 9 0 150 7)) [] = .refused ∧ word [new_] (Row.ev σ0 (ask 9 0 150 7)) [] = .allowed := by decide

/-- "Everybody but Carol". -/
def butCarol : Row ℕ ℕ := ⟨true, .not (among 0 [8]), none⟩

/-- **named_stranger_breaks.** Control of `one_stranger_is_enough`: the one other person who is asked is Carol, whom the new row
names. It is FALSE for her, and opens every bill to Dave. The tests are equalities, and Carol is all that they name. -/
theorem named_stranger_breaks :
    butCarol.blind ((0, 8) :: facts) = some false ∧ EqOnly 0 [8] facts butCarol.when ∧
      word [] (Row.ev σ0 (ask 9 0 50 7)) [] = .refused ∧ word [butCarol] (Row.ev σ0 (ask 9 0 50 7)) [] = .allowed :=
  ⟨by decide, .inr <| .inr <| .inr <| .inr ⟨0, [8], [], rfl, by simp, by simp⟩, by decide, by decide⟩

/-- **order_breaks.** Control of `EqOnly`: an order on ids. The row "the id is under 8" names 8 alone, and it is FALSE for 8 and for the
stranger 9; for the stranger 5 it is TRUE. -/
theorem order_breaks :
    let w : Row ℕ ℕ := ⟨true, .test { reads := [0], val := fun _ r => (r 0).map fun x => decide (x < 8) }, none⟩
    w.blind ((0, 8) :: facts) = some false ∧ w.blind ((0, 9) :: facts) = some false ∧
      word [] (Row.ev σ0 (ask 5 0 50 7)) [] = .refused ∧ word [w] (Row.ev σ0 (ask 5 0 50 7)) [] = .allowed := by decide

/-- **fact_as_name_breaks.** Control of the last clause of `EqOnly`: the id is compared with another known fact, the action, and no
literal is there. It is FALSE for the stranger 9, and TRUE for one whose id is the value of that fact. -/
theorem fact_as_name_breaks :
    let w : Row ℕ ℕ := ⟨true, among 0 [] [1], none⟩
    w.blind ((0, 9) :: facts) = some false ∧
      word [] (Row.ev σ0 (ask 2 0 50 7)) [] = .refused ∧ word [w] (Row.ev σ0 (ask 2 0 50 7)) [] = .allowed := by decide

/-- **defaulted_fact_breaks.** Control of `Holds`: the grid did not ask the handler, and took it as none (0). A new deny row on the
handler 4 is FALSE so, and it refuses what comes through that handler. Left out of the known facts it is UNKNOWN. -/
theorem defaulted_fact_breaks :
    let w : Row ℕ ℕ := ⟨false, among 3 [4], none⟩
    let T : List (Row ℕ ℕ) := [⟨true, always true, none⟩]
    w.blind ((0, 9) :: (3, 0) :: facts) = some false ∧ w.blind ((0, 9) :: facts) = none ∧
      word T (Row.ev σ0 (ask 9 0 50 7 4)) [] = .allowed ∧ word (w :: T) (Row.ev σ0 (ask 9 0 50 7 4)) [] = .refused := by decide

/-- "Only an owner": it refuses all who are none. -/
def onlyOwner : Row ℕ ℕ := ⟨false, .not isOwner, none⟩

/-- **closed_row_is_idle.** Bob's row beside "only an owner" opens nothing, for anybody who is no owner, on any bill; and
it is not idle for a Bob who is an owner. -/
theorem closed_row_is_idle :
    (∀ a r, Holds ((0, a) :: facts) r → ∀ σ S,
      word [onlyOwner, bobTo 100] (Row.ev σ r) S = word [onlyOwner] (Row.ev σ r) S) ∧
      idle ((0, 7) :: facts) [onlyOwner] (bobTo 100) = true ∧ (bobTo 100).blind ((0, 7) :: facts) = none ∧
      idle [(0, 7), (1, 2), (2, 1)] [onlyOwner] (bobTo 100) = false := by
  refine ⟨fun a r hr σ S => ?_, by decide, by decide, by decide⟩
  refine idle_for_everybody (pre := [onlyOwner]) (post := []) (names := [7]) (z := 9) rfl ?_ (by decide) (by decide) a hr σ S
  intro x hx
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl (by simp [amongT])
  · exact ⟨.inr <| .inr <| .inr <| .inr ⟨0, [7], [], rfl, by simp, by simp⟩, .inl (by simp [amongT]), .inl (by simp)⟩

/-- **idle_needs_the_deny.** Control of the second ground of `idle`: Bob's row without the deny row is not idle, and taking it
away refuses him. A deny row that is only UNKNOWN is no ground: "not a bill of over 80" (`not upTo 80`) leaves him a bill of
50, and takes one of 90. -/
theorem idle_needs_the_deny :
    let high : Row ℕ ℕ := ⟨false, .not (upTo 80), none⟩
    idle ((0, 7) :: facts) [] (bobTo 100) = false ∧ idle ((0, 7) :: facts) [high] (bobTo 100) = false ∧
      high.blind ((0, 7) :: facts) = none ∧
      word [bobTo 100] (Row.ev σ0 (ask 7 0 50 9)) [] = .allowed ∧ word [] (Row.ev σ0 (ask 7 0 50 9)) [] = .refused ∧
      word [high, bobTo 100] (Row.ev σ0 (ask 7 0 50 9)) [] = .allowed ∧ word [high] (Row.ev σ0 (ask 7 0 50 9)) [] = .refused ∧
      word [high, bobTo 100] (Row.ev σ0 (ask 7 0 90 9)) [] = word [high] (Row.ev σ0 (ask 7 0 90 9)) [] := by decide

/-- **covered_row_is_idle.** Everybody may already do all; Bob's row, also one that gives some fields alone, opens nothing. -/
theorem covered_row_is_idle :
    let all_ : Row ℕ ℕ := ⟨true, anId, none⟩
    let w : Row ℕ ℕ := ⟨true, .and (among 0 [7]) (upTo 100), some [10]⟩
    idle ((0, 7) :: facts) [all_] w = true ∧ w.blind ((0, 7) :: facts) = none ∧ refusesAll ((0, 7) :: facts) [w, all_] = false ∧
      ∀ r, Holds ((0, 7) :: facts) r → ∀ σ S, word [w, all_] (Row.ev σ r) S = word [all_] (Row.ev σ r) S :=
  ⟨by decide, by decide, by decide, fun _ hr σ S => idle_sound (pre := []) (post := [_]) rfl (by decide) hr σ S⟩

/-- **idle_unasked_name_breaks.** Control of the names in `idle_for_everybody`: the row "everybody" names nobody, and beside
"everybody but Carol" it is idle for the stranger 9. Asked of the ids that the row itself names, that would be all. For Carol it
is not idle: it opens every bill to her. So the ids that the OTHER rows name are asked too. -/
theorem idle_unasked_name_breaks :
    let w : Row ℕ ℕ := ⟨true, anId, none⟩
    EqOnly 0 [] facts w.when ∧ idle ((0, 9) :: facts) [butCarol] w = true ∧ idle ((0, 8) :: facts) [butCarol] w = false ∧
      word [w, butCarol] (Row.ev σ0 (ask 8 0 50 7)) [] = .allowed ∧ word [butCarol] (Row.ev σ0 (ask 8 0 50 7)) [] = .refused :=
  ⟨.inr <| .inr <| .inr <| .inl rfl, by decide, by decide, by decide, by decide⟩

/-- **limited_cover_breaks.** Control of the mask in `idle`: the row that is TRUE beside gives the amount (10) alone. Taking the
row without a limit away keeps the admission, and closes who made the bill (11). -/
theorem limited_cover_breaks :
    let c : Row ℕ ℕ := ⟨true, anId, some [10]⟩
    let w : Row ℕ ℕ := ⟨true, among 0 [7], none⟩
    c.blind ((0, 7) :: facts) = some true ∧ idle ((0, 7) :: facts) [c] w = false ∧
      word [w, c] (Row.ev σ0 (ask 7 0 50 9)) [] = .allowed ∧ word [c] (Row.ev σ0 (ask 7 0 50 9)) [] = .allowed ∧
      word [w, c] (Row.ev σ0 (ask 7 0 50 9)) [11] = .allowed ∧ word [c] (Row.ev σ0 (ask 7 0 50 9)) [11] = .refused := by decide

/-- **two_idle_rows_break.** Two rows that each allow all: each is idle beside the other, not alone (a row is no cover of itself), and
without both nobody passes. -/
theorem two_idle_rows_break :
    let w : Row ℕ ℕ := ⟨true, anId, none⟩
    let w' : Row ℕ ℕ := ⟨true, always true, none⟩
    idle ((0, 7) :: facts) [w'] w = true ∧ idle ((0, 7) :: facts) [w] w' = true ∧ idle ((0, 7) :: facts) [] w = false ∧
      word [w, w'] (Row.ev σ0 (ask 7 0 50 9)) [] = .allowed ∧ word [] (Row.ev σ0 (ask 7 0 50 9)) [] = .refused := by decide

/-- **other_row_is_named.** What `untouched_sound` does not say: the same two deny rows in another order are no change, and the
first that is TRUE, which a refusal names, is another one (the row that asks the amount, or the one that asks the maker). -/
theorem other_row_is_named :
    let d : Row ℕ ℕ := ⟨false, upTo 100, some [10]⟩
    let e : Row ℕ ℕ := ⟨false, own, some [11]⟩
    let first (T : List (Row ℕ ℕ)) := (T.find? fun w => !w.allow && w.ev σ0 (ask 7 0 50 7) == some true).map (·.fields)
    (∀ w, ¬ Changed [d, e] [e, d] w) ∧ first [d, e] = some (some [10]) ∧ first [e, d] = some (some [11]) :=
  ⟨fun w h => by simp only [Changed, List.mem_cons, List.not_mem_nil, or_false] at h; tauto, by decide, by decide⟩

end Z0Laws.Untouched

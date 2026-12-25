import Mathlib.Tactic

/-!
# Json: a validation error of a JSON value points at the position that failed (round table 25, ai.md section 3)

Round table 25 (ai.md section 3): an AI repairs a draft only if each error points at the spot; z0's 400 has
`{JSON Pointer, code}`, but a Hook's error is one string. The seam: a JSON field type whose validation errors carry a
JSON Pointer into the value, and a Hook contract that refuses an error without one.

Model. A JSON value (`J`), a schema (`Sch`: scalars, an array of one schema, a closed object whose listed fields are
all required and whose other keys are refused), a pointer (`Ptr`: the tokens of an RFC 6901 pointer, already
unescaped), `get` (the value at a pointer; the first member of a key) and `schAt` (the schema at a pointer; `none` where
no schema allows anything). `localOk` is the check of a value at its own position, not of what it holds: its kind, and
an object's keys (every field present, no key twice); a position with no schema fails. `check` is the validator: a
kind error at the value, an object error at the object (a field missing or a key twice: its second member is not
checked), an unknown key's error at the member, and the errors of each element and member below.

Law. `json_error_points`: for every schema and value, (a) every error's pointer resolves into the value and the value
there fails its own check, so an error names the position that failed and never a parent that only holds it; (b)
every position that fails its own check has an error AT it, unless no schema covers it (it lies inside a value of the
wrong kind, or under a key the schema lacks), and then an error at a position above it (the value of the wrong kind,
or the member with the unknown key); a root error never stands for a deeper position the schema covers, so every
failing position is reported, not only the first or the top; (c) the validator's errors meet the Hook contract (`contract`: a pointer, that resolves).
Non-vacuity: `draft_errors` (three errors at `/steps/0/call`, `/steps/0/input`, `/steps/0/input/merchnt_id`).
Controls: `root_error_not_exact` (every failure reported at the root: it resolves and meets the contract, but the root
does not fail its own check), `unpointed_error_refused` (an error with no pointer, today's `hook_refused`, and a
pointer outside the value are refused by the contract), `first_error_only_misses` (audit W1: a validator that
returns only the first error meets (a) and (c) and misses `/steps/0/input/merchnt_id`), `top_error_only_misses` (audit
W4: a validator that keeps only the root's errors misses `/b/c`).

What it does NOT say. That `check` is a JSON Schema validator: optional fields, `null`, enums, formats, number
ranges, `additionalProperties`, and the `allowed` member of an error are not modelled; numbers are integers. That an
error is the only one at its position, or that the errors are few. Anything of the pointer's escaping (`~0`, `~1`). Duplicate
keys: the model's `get` takes the FIRST member (as first-match RFC 6901 resolvers do), while Go's `encoding/json` v1
keeps the LAST; without a refusal the validator and the pointer could name different members, so the object refuses
a key twice. That the AI repairs the draft.

The world the Go must make true: the JSON field type's validator returns one `{pointer, code}` per position that fails
its own check, at that position; a key twice is refused at parse (a `json.Decoder.Token` walk in v1, or `jsontext`'s default duplicate-name
rejection in v2); a Hook's field error carries a pointer that resolves in the
value, and an error without one is refused (an internal error, never a 400 with no position).
-/

namespace Z0laws.Json

/-- A JSON value. -/
inductive J
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (vs : List J)
  | obj (ms : List (String × J))

/-- A schema: a scalar type, an array of one schema, or a closed object (each field listed is required, no other key
is allowed). -/
inductive Sch
  | bool
  | num
  | str
  | arr (s : Sch)
  | obj (fs : List (String × Sch))

/-- A JSON Pointer (RFC 6901) as its tokens: a member's key, an array's index. -/
inductive Tok
  | key (k : String)
  | idx (i : Nat)
deriving DecidableEq

abbrev Ptr := List Tok

/-- The value at a pointer (the first member of a key, as RFC 6901 leaves duplicates to the parser). -/
def get : J → Ptr → Option J
  | v, [] => some v
  | .arr vs, .idx i :: p => match vs[i]? with
    | some w => get w p
    | none => none
  | .obj ms, .key k :: p => match ms.lookup k with
    | some w => get w p
    | none => none
  | _, _ :: _ => none

/-- The schema at a pointer (`none`: no schema allows anything there). -/
def schAt : Sch → Ptr → Option Sch
  | s, [] => some s
  | .arr s, .idx _ :: p => schAt s p
  | .obj fs, .key k :: p => match fs.lookup k with
    | some s => schAt s p
    | none => none
  | _, _ :: _ => none

/-- The value has the schema's kind. -/
def kindOk : Sch → J → Bool
  | .bool, .bool _ | .num, .num _ | .str, .str _ | .arr _, .arr _ | .obj _, .obj _ => true
  | _, _ => false

/-- An object's own check: every field of the schema is a key, and no key is twice. -/
def objOk (fs : List (String × Sch)) (ms : List (String × J)) : Bool :=
  fs.all (fun f => (ms.lookup f.1).isSome) && decide (ms.map Prod.fst).Nodup

/-- The check of a value at its own position, not of what it holds: its kind, and an object's keys. A position with
no schema fails. -/
def localOk : Option Sch → J → Bool
  | none, _ => false
  | some (.obj fs), .obj ms => objOk fs ms
  | some s, v => kindOk s v

/-- What failed: the kind, an object's keys (a field missing or a key twice), a key the schema does not have. -/
inductive Code
  | type
  | object
  | unknown
deriving DecidableEq

structure Err where
  ptr : Ptr
  code : Code
deriving DecidableEq

mutual
/-- The validator: the errors of value `v` at pointer `p` against schema `s`. -/
def check : Sch → J → Ptr → List Err
  | .arr s, .arr vs, p => checkArr s vs p 0
  | .obj fs, .obj ms, p => (if objOk fs ms then [] else [⟨p, .object⟩]) ++ checkMems fs ms p []
  | s, v, p => if kindOk s v then [] else [⟨p, .type⟩]

/-- The errors of the elements of an array from index `i`. -/
def checkArr : Sch → List J → Ptr → Nat → List Err
  | _, [], _, _ => []
  | s, v :: vs, p, i => check s v (p ++ [.idx i]) ++ checkArr s vs p (i + 1)

/-- The errors of the members of an object; `seen` are the keys before (a key twice is the object's error, its
second member is not checked). -/
def checkMems : List (String × Sch) → List (String × J) → Ptr → List String → List Err
  | _, [], _, _ => []
  | fs, (k, v) :: ms, p, seen =>
    (if k ∈ seen then [] else match fs.lookup k with
      | some s => check s v (p ++ [.key k])
      | none => [⟨p ++ [.key k], .unknown⟩]) ++ checkMems fs ms p (k :: seen)
end

/-! ## The errors point at a position that failed -/

theorem schAt_obj (fs : List (String × Sch)) (k : String) (q : Ptr) :
    schAt (.obj fs) (.key k :: q) = (fs.lookup k).bind (schAt · q) := by
  simp only [schAt]; cases fs.lookup k <;> rfl

theorem get_obj (ms : List (String × J)) (k : String) (q : Ptr) :
    get (.obj ms) (.key k :: q) = (ms.lookup k).bind (get · q) := by
  simp only [get]; cases ms.lookup k <;> rfl

theorem get_arr (vs : List J) (j : Nat) (q : Ptr) : get (.arr vs) (.idx j :: q) = (vs[j]?).bind (get · q) := by
  simp only [get]; cases vs[j]? <;> rfl

theorem localOk_some {s : Sch} {v : J} (h : ∀ fs ms, ¬ (s = .obj fs ∧ v = .obj ms)) :
    localOk (some s) v = kindOk s v := by
  cases s <;> cases v <;> simp_all [localOk]

/-- An error of the kind at `p`: the value there fails. -/
theorem type_points {s : Sch} {v : J} {p : Ptr} {e : Err} (hk : kindOk s v = false)
    (hl : localOk (some s) v = kindOk s v) (he : e ∈ [Err.mk p .type]) :
    ∃ q, e.ptr = p ++ q ∧ ∃ w, get v q = some w ∧ localOk (schAt s q) w = false := by
  simp only [List.mem_singleton] at he; subst he
  exact ⟨[], by simp, v, rfl, by simp [schAt, hl, hk]⟩

mutual
theorem check_points (s : Sch) (v : J) (p : Ptr) : ∀ e ∈ check s v p,
    ∃ q, e.ptr = p ++ q ∧ ∃ w, get v q = some w ∧ localOk (schAt s q) w = false := by
  intro e he
  cases v with
  | arr vs =>
    cases s with
    | arr s =>
      rw [check] at he
      obtain ⟨j, q, hp, w, hw, w', hw', hl⟩ := arr_points s vs p 0 e he
      exact ⟨.idx j :: q, by simpa using hp, w', by simp [get, hw, hw'], by simpa [schAt] using hl⟩
    | bool => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | num => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | str => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | obj fs => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
  | obj ms =>
    cases s with
    | obj fs =>
      rw [check] at he
      rcases List.mem_append.1 he with h | h
      · split_ifs at h with ho
        · simp at h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨[], by simp, _, rfl, by simp [schAt, localOk, ho]⟩
      · obtain ⟨k, w, q, hp, -, hk, w', hw', hl⟩ := mems_points fs ms p [] e h
        refine ⟨.key k :: q, by simpa using hp, w', by simp [get, hk, hw'], ?_⟩
        rw [schAt_obj]; exact hl
    | bool => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | num => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | str => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
    | arr s => exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
  | null => cases s <;> exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
  | bool b =>
    cases s <;> (try simp [check, kindOk] at he) <;>
      exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
  | num n =>
    cases s <;> (try simp [check, kindOk] at he) <;>
      exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)
  | str t =>
    cases s <;> (try simp [check, kindOk] at he) <;>
      exact type_points rfl (localOk_some (by simp)) (by simpa [check, kindOk] using he)

theorem arr_points (s : Sch) (vs : List J) (p : Ptr) (i : Nat) : ∀ e ∈ checkArr s vs p i,
    ∃ j q, e.ptr = p ++ .idx (i + j) :: q ∧ ∃ w, vs[j]? = some w ∧ ∃ w', get w q = some w' ∧
      localOk (schAt s q) w' = false := by
  intro e he
  cases vs with
  | nil => simp [checkArr] at he
  | cons v vs =>
    rw [checkArr] at he
    rcases List.mem_append.1 he with h | h
    · obtain ⟨q, hp, w', hw', hl⟩ := check_points s v (p ++ [.idx i]) e h
      exact ⟨0, q, by simpa using hp, v, rfl, w', hw', hl⟩
    · obtain ⟨j, q, hp, w, hw, w', hw', hl⟩ := arr_points s vs p (i + 1) e h
      exact ⟨j + 1, q, by rw [hp]; congr 3; omega, w, by simpa using hw, w', hw', hl⟩

theorem mems_points (fs : List (String × Sch)) (ms : List (String × J)) (p : Ptr) (seen : List String) :
    ∀ e ∈ checkMems fs ms p seen, ∃ k w q, e.ptr = p ++ .key k :: q ∧ k ∉ seen ∧ ms.lookup k = some w ∧
      ∃ w', get w q = some w' ∧ localOk ((fs.lookup k).bind (schAt · q)) w' = false := by
  intro e he
  cases ms with
  | nil => simp [checkMems] at he
  | cons m ms =>
    obtain ⟨k, v⟩ := m
    rw [checkMems] at he
    rcases List.mem_append.1 he with h | h
    · split_ifs at h with hs
      · simp at h
      · cases hf : fs.lookup k with
        | none =>
          simp only [hf, List.mem_singleton] at h; subst h
          exact ⟨k, v, [], by simp, hs, by simp [List.lookup], v, rfl, by simp [localOk, hf]⟩
        | some s =>
          simp only [hf] at h
          obtain ⟨q, hp, w', hw', hl⟩ := check_points s v (p ++ [.key k]) e h
          exact ⟨k, v, q, by simpa using hp, hs, by simp [List.lookup], w', hw', by simpa [hf] using hl⟩
    · obtain ⟨k', w, q, hp, hk', hl', w', hw', hl⟩ := mems_points fs ms p (k :: seen) e h
      have hne : k' ≠ k := fun h => hk' (by simp [h])
      refine ⟨k', w, q, hp, fun h => hk' (by simp [h]), ?_, w', hw', hl⟩
      have : (k' == k) = false := by simpa using hne
      simp only [List.lookup, this]; exact hl'
end

/-! ## Every position that fails has an error -/

theorem checkArr_mem (s : Sch) (p : Ptr) : ∀ (vs : List J) (i j : Nat) (u : J), vs[j]? = some u →
    ∀ e ∈ check s u (p ++ [.idx (i + j)]), e ∈ checkArr s vs p i := by
  intro vs
  induction vs with
  | nil => intro i j u h; simp at h
  | cons v vs ih =>
    intro i j u h e he
    rw [checkArr]
    rcases j with _ | j
    · simp at h; subst h; exact List.mem_append_left _ (by simpa using he)
    · exact List.mem_append_right _ (ih (i + 1) j u (by simpa using h) e (by rw [show i + 1 + j = i + (j + 1) by omega]; exact he))

theorem checkMems_mem (fs : List (String × Sch)) (p : Ptr) (k : String) (u : J) :
    ∀ (ms : List (String × J)) (seen : List String), ms.lookup k = some u → k ∉ seen →
      (∀ s, fs.lookup k = some s → ∀ e ∈ check s u (p ++ [.key k]), e ∈ checkMems fs ms p seen) ∧
      (fs.lookup k = none → Err.mk (p ++ [.key k]) .unknown ∈ checkMems fs ms p seen) := by
  intro ms
  induction ms with
  | nil => intro seen h; simp at h
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    intro seen hl hs
    rw [checkMems]
    by_cases hk : k' = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl; subst hl
      refine ⟨fun s hf e he => List.mem_append_left _ ?_, fun hf => List.mem_append_left _ ?_⟩
      · simp only [hs, ↓reduceIte, hf]; exact he
      · simp [hs, hf]
    · have hb : (k == k') = false := by simpa using Ne.symm hk
      simp only [List.lookup, hb] at hl
      have hs' : k ∉ k' :: seen := by simp [Ne.symm hk, hs]
      obtain ⟨h1, h2⟩ := ih (k' :: seen) hl hs'
      exact ⟨fun s hf e he => List.mem_append_right _ (h1 s hf e he), fun hf => List.mem_append_right _ (h2 hf)⟩

theorem check_complete : ∀ (q : Ptr) (s : Sch) (v : J) (p : Ptr) (w : J), get v q = some w →
    localOk (schAt s q) w = false →
    ∃ e ∈ check s v p, ∃ r, e.ptr = p ++ r ∧ (r = q ∨ (r <+: q ∧ schAt s q = none)) := by
  intro q
  induction q with
  | nil =>
    intro s v p w hg hl
    simp only [get, Option.some.injEq] at hg; subst hg
    simp only [schAt] at hl
    refine (?_ : ∃ e ∈ check s v p, e.ptr = p).elim fun e ⟨he, hp⟩ => ⟨e, he, [], by simp [hp], Or.inl rfl⟩
    cases s <;> cases v <;> simp_all [check, localOk, kindOk]
  | cons t q ih =>
    intro s v p w hg hl
    cases t with
    | idx j =>
      cases v with
      | arr vs =>
        rw [get_arr] at hg
        cases hu : vs[j]? with
        | none => simp [hu] at hg
        | some u =>
          simp only [hu, Option.bind_some] at hg
          cases s with
          | arr s =>
            rw [check]
            obtain ⟨e, he, r, hp, hr⟩ := ih s u (p ++ [.idx (0 + j)]) w hg (by simpa [schAt] using hl)
            refine ⟨e, checkArr_mem s p vs 0 j u hu e he, .idx j :: r, by simpa using hp, ?_⟩
            rcases hr with rfl | ⟨hpre, hn⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨List.cons_prefix_cons.2 ⟨rfl, hpre⟩, by simpa [schAt] using hn⟩
          | _ => exact ⟨⟨p, .type⟩, by simp [check, kindOk], [], by simp, Or.inr ⟨List.nil_prefix, by simp [schAt]⟩⟩
      | _ => simp [get] at hg
    | key k =>
      cases v with
      | obj ms =>
        rw [get_obj] at hg
        cases hu : ms.lookup k with
        | none => simp [hu] at hg
        | some u =>
          simp only [hu, Option.bind_some] at hg
          cases s with
          | obj fs =>
            rw [check]
            obtain ⟨h1, h2⟩ := checkMems_mem fs p k u ms [] hu (by simp)
            cases hf : fs.lookup k with
            | none =>
              refine ⟨_, List.mem_append_right _ (h2 hf), [.key k], by simp, ?_⟩
              cases q with
              | nil => exact Or.inl rfl
              | cons _ _ => exact Or.inr ⟨List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, by simp [schAt_obj, hf]⟩
            | some s =>
              obtain ⟨e, he, r, hp, hr⟩ := ih s u (p ++ [.key k]) w hg (by simpa [schAt_obj, hf] using hl)
              refine ⟨e, List.mem_append_right _ (h1 s hf e he), .key k :: r, by simpa using hp, ?_⟩
              rcases hr with rfl | ⟨hpre, hn⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨List.cons_prefix_cons.2 ⟨rfl, hpre⟩, by simpa [schAt_obj, hf] using hn⟩
          | _ => exact ⟨⟨p, .type⟩, by simp [check, kindOk], [], by simp, Or.inr ⟨List.nil_prefix, by simp [schAt]⟩⟩
      | _ => simp [get] at hg

/-! ## The contract of a Hook's errors -/

/-- The contract a Hook's errors must meet to be answered 400 `invalid_record`: every error has a pointer, and the
pointer resolves into the value. -/
def contract (v : J) (errs : List (Option Ptr × Code)) : Bool :=
  errs.all fun e => match e.1 with
    | some p => (get v p).isSome
    | none => false

/-- Rule: "a validation error of a JSON value names the exact position that failed; an error with no position is
refused by the validator contract". For every schema and value: (a) every error's pointer resolves into the value,
and the value there fails its own check (its kind, or an object's keys, or no schema allows it), so the error is at
the position that failed and not at a parent that only holds it; (b) every position that fails its own check makes
an error at it or at a position above it (an error's pointer is a prefix of it: exactly it, except under a member
whose key the schema lacks, whose error is at the member), so every failing position is reported, not only one;
(c) the validator's errors meet the Hook's contract. -/
theorem json_error_points (s : Sch) (v : J) :
    (∀ e ∈ check s v [], ∃ w, get v e.ptr = some w ∧ localOk (schAt s e.ptr) w = false) ∧
    (∀ q w, get v q = some w → localOk (schAt s q) w = false →
      ∃ e ∈ check s v [], e.ptr = q ∨ (e.ptr <+: q ∧ schAt s q = none)) ∧
    contract v ((check s v []).map fun e => (some e.ptr, e.code)) = true := by
  have h1 : ∀ e ∈ check s v [], ∃ w, get v e.ptr = some w ∧ localOk (schAt s e.ptr) w = false := by
    intro e he
    obtain ⟨q, hp, w, hw, hl⟩ := check_points s v [] e he
    simp only [List.nil_append] at hp; subst hp
    exact ⟨w, hw, hl⟩
  refine ⟨h1, fun q w hg hl => ?_, ?_⟩
  · obtain ⟨e, he, r, hp, hr⟩ := check_complete q s v [] w hg hl
    simp only [List.nil_append] at hp; subst hp
    exact ⟨e, he, hr⟩
  simp only [contract, List.all_map, List.all_eq_true, Function.comp]
  intro e he
  obtain ⟨w, hw, _⟩ := h1 e he
  simp [hw]

/-! ## Witness and controls -/

/-- A flow definition's schema, cut down: `steps`, an array of steps, each with a `call` and an `input` that has a
`merchant_id`. -/
def flowSch : Sch := .obj [("steps", .arr (.obj [("call", .str), ("input", .obj [("merchant_id", .str)])]))]

/-- The AI's draft: step 0 names `merchnt_id`, and its `call` is a number. -/
def draft : J :=
  .obj [("steps", .arr [.obj [("call", .num 7), ("input", .obj [("merchnt_id", .str "m1")])]])]

/-- Non-vacuity: the draft's three errors point at `/steps/0/call` (its kind), `/steps/0/input` (a field missing)
and `/steps/0/input/merchnt_id` (a key the schema does not have). -/
theorem draft_errors :
    check flowSch draft [] = [⟨[.key "steps", .idx 0, .key "call"], .type⟩,
      ⟨[.key "steps", .idx 0, .key "input"], .object⟩,
      ⟨[.key "steps", .idx 0, .key "input", .key "merchnt_id"], .unknown⟩] := by
  decide

/-- A validator that reports any failure at the root. -/
def checkRoot (s : Sch) (v : J) : List Err := if check s v [] = [] then [] else [⟨[], .type⟩]

/-- Control: "the error at the top": the root's error resolves and meets the contract, but the root does not fail
its own check, so the error names no position that failed. -/
theorem root_error_not_exact :
    checkRoot flowSch draft = [⟨[], .type⟩] ∧ contract draft [(some [], .type)] = true ∧
    localOk (schAt flowSch []) draft = true := by
  decide

/-- The draft's misspelt key. -/
def badPtr : Ptr := [.key "steps", .idx 0, .key "input", .key "merchnt_id"]

/-- A validator that reports only the first error (audit W1). -/
def checkFirst (s : Sch) (v : J) : List Err := (check s v []).take 1

/-- Control (audit W1): "the first error only": it meets (a) and (c) and reports something, but the draft's position
`/steps/0/input/merchnt_id` fails and no error of it is at that position or above it; z0's validator has one. -/
theorem first_error_only_misses :
    (get draft badPtr).map (localOk (schAt flowSch badPtr)) = some false ∧
    (checkFirst flowSch draft).all (fun e => !e.ptr.isPrefixOf badPtr) = true ∧
    (check flowSch draft []).any (fun e => e.ptr.isPrefixOf badPtr) = true := by
  decide

/-- A validator that, when the root has an error, reports the root's errors only (audit W4). -/
def checkTopOnly (s : Sch) (v : J) : List Err :=
  if (check s v []).any (·.ptr = []) then (check s v []).filter (·.ptr = []) else check s v []

/-- A root that misses field `a`, and a wrong kind at `/b/c`. -/
def sch2 : Sch := .obj [("a", .str), ("b", .obj [("c", .str)])]
def val2 : J := .obj [("b", .obj [("c", .num 1)])]

/-- Control (audit W4): "the top error only": `/b/c` fails and the schema covers it, and the top-only validator's
only error is the root's; z0's validator has an error at `/b/c`. -/
theorem top_error_only_misses :
    (get val2 [.key "b", .key "c"]).map (localOk (schAt sch2 [.key "b", .key "c"])) = some false ∧
    (schAt sch2 [.key "b", .key "c"]).isSome = true ∧ checkTopOnly sch2 val2 = [⟨[], .object⟩] ∧
    check sch2 val2 [] = [⟨[], .object⟩, ⟨[.key "b", .key "c"], .type⟩] := by
  decide

/-- Control: "an error with no position" (a Hook's single string, `hook_refused`) and "a pointer outside the value"
are refused by the contract. -/
theorem unpointed_error_refused :
    contract draft [(none, .type)] = false ∧ contract draft [(some [.key "stepz"], .type)] = false := by
  decide

end Z0laws.Json

import Mathlib.Tactic
import Z0laws.Cond3

/-!
# Intersects: two sets of ids share one, three-valued, with its SQL twin

The design:
one operator `intersects` and one value kind `{"set":[ref, …]}` replace the built-ins `$actor.direct`,
`$actor.writer` and `$actor.writer_via`. "TRUE when the two sets share an id, FALSE when they share none, NULL when
either is NULL or holds a NULL." "Each element is a scalar or a set reference, flattened. One NULL element makes the set
NULL." Emptiness is `NOT (x intersects x)`. The built-in `direct` becomes a documented row: `$actor.present` AND
`NOT ($actor.via intersects $actor.via)` AND `$request.token in ["session","access","key","oauth"]`.

Model. An id is any type with equality (`α`). An element of a set constructor (`El`) is a scalar reference (a value or
NULL) or a set reference (its ids, or NULL); Go's set `mk` flattens the elements and is NULL when one of them is NULL.
`inter` is Go's operator on two sets. SQL: an array (`SArr`) is NULL or a list of elements each a value or NULL; `pgOv`
is PostgreSQL's `&&` (strict on a NULL array; a NULL element overlaps nothing); `bare` is the unguarded constructor
`ARRAY[]::text[] || ARRAY[e₁] || a₂ || …` (`||` with a NULL array returns the other side, so `bare` is never NULL);
`sqlMk` is the twin the compile emits, `CASE WHEN g THEN NULL ELSE bare END`, the guard `g` the OR of `e IS NULL` for a
scalar and `a IS NULL OR array_position(a, NULL) IS NOT NULL` for an array. A Go set reaches SQL as `toS`: a scalar as
itself, a set as an array with no NULL element (a parameter, or `string_to_array(col, E'\x1e')` for a chain field).

Four-eyes. `writers` is `$request.writers` (Go `FactsOf`, eval.go:100-106 and :170): every id of every writer, the
actor and each id of the chain behind it, NULL when there is no writer. The approver's set is
`{"set":[{"ref":"$actor.id"},{"ref":"$actor.via"}]}` (`me`), and the four-eyes deny row is `writers intersects me`.

Laws.
* `intersects_twin`: the SQL twin equals Go on every pair of constructors, NULL included.
* `inter_null_iff` and `null_fires`: the result is NULL exactly when an element (scalar or set) of either side is NULL;
  then a deny row on it fires and an allow row on it is closed.
* `inter_true_iff`, `inter_is_any_has`: TRUE exactly when an id is in both; the same as Cond3's `has` asked for each id.
* `no_laundering`: an id anywhere in a writer's chain (the actor, an agent at the start, in the middle or at the end)
  that is the approver or anywhere in the approver's chain makes the four-eyes row TRUE: the deny fires.
* `empty_is_not_self_intersect`: `NOT (x intersects x)` is TRUE exactly for the known empty set, NULL exactly for NULL.
* `direct_row_is_builtin`: the documented row and the deleted built-in are TRUE on the same requests
  (`direct_true_iff`), so they give the same answer in every place the built-in stands as the shipped rows use it:
  positively in an allow row (`$actor.direct eq true`), under a NOT in a deny row (`$actor.direct ne true`), inside any
  AND, OR and NOT of other atoms that keeps that polarity (`Ctx.pol`). `direct_row_refuses`: no token kind, a run, a
  delegation, a chain, or no actor never pass it.
* The approval rows: a
  chain read inside an aggregate's correlated `where`, `count(R where key eq $k and chain intersects {"set":[$actor.id,
  $actor.via]}) ge 1` as a DENY row, over a stored chain (`writers` of a version, `proposed_via` of a setting) or over
  the set of an approval, `{"set":[created_by, created_via]}`: its maker and the chain behind it (the one-eye row). `agg_chain_twin` and `agg_approval_twin`: the SQL twin (`string_to_array` and `&&`, the
  aggregate behind its `CASE`) equals Go on every rows and every constructor, NULL included. `agg_chain_true_iff`:
  positive exactly when a row of the key has an id in the set, anywhere in its chain. `agg_row_fires` and
  `approval_row_fires`: such a row fires (never FALSE); for an approval the maker counts as well as every agent of its
  chain. `null_chain_closes`: a row of the key with no chain makes the count NULL: the deny fires.
* A stamp and a list of references (`stampIn`: `created_by in {"ref": "$input.people"}`; `refIn`: an edge in a list of
  `created_by`; and `not_in`). A stamp names a record when its text in lower case is an id (`canon`). `stampIn_spec`,
  `refIn_spec`: TRUE, FALSE and NULL. `stamp_in_judge`, `ref_in_judge`: the judge and the SQL that `Cond3` compiles give that
  value, for EVERY way to read a stamp that gives the id where it names one and no record's id where it does not (`Reads`:
  `reads_low`, `reads_of_lower`, `reads_orNil`), so Go and PostgreSQL may read by two functions; in the `where` of a count
  `stamp_count_alike`, and in a table and its list `Cond3.list_is_get`. `names_no_member`, `no_id_in_no_list`,
  `empty_stamp`: who is outside of a list, and an empty stamp. `bare_column_exact_iff`: the column compared as it is, which an
  index serves, is wrong for an id written with a capital and for nothing else. `old_answers_stay`, `only_this_is_new`: what
  the save takes more, and that no answer of before moves.
Non-vacuity: `witness` (TRUE, FALSE and NULL each reached, both sides), `four_eyes_admits_other` (an approver sharing
no id with the writers passes), `direct_row_login` (a direct login passes), `approval_rows_witness` (the four tests of
the approval rows and a quiet case for each).

Controls (each a weaker model that must fail):
* `joined_misses_middle`: a chain kept as ONE joined string misses the agent in the middle: the four-eyes row is FALSE
  where z0's is TRUE.
* `endpoints_miss_middle`: the deleted `$actor.writer` and `$actor.writer_via` (the first and the last id of the
  approver's chain) miss a writer in the middle of it.
* `null_as_empty_opens`: a constructor that reads a NULL element as nothing (Go) admits an approver without an actor
  past the four-eyes row that z0 fires.
* `sql_unguarded_breaks`: the twin without its `CASE` (`ARRAY[NULL] && …` skips the NULL; `ARRAY[…] || NULL` drops
  it) gives FALSE where Go gives NULL.
* `eq_misses_middle`: the settings approval's `proposed_via eq $actor.id` finds no row for a proposer in the middle of
  a stored chain; `by_actor_counts_two`: the same stored approvals read by `created_by` alone or by `created_via`
  alone let one agent count twice (one order each); the row on both refuses both orders.
* `direct_differs_off_polarity`: in a deny row that names it positively, the row and the built-in differ (a request
  with no actor: the built-in is NULL and fires, the row is FALSE): the polarity hypothesis is needed.

* Of a stamp in a list: `bare_column_misses_capitals`; `cast_of_a_stamp_fails` (`created_by::uuid`: one name fails the
  statement); `dropped_stamp_quiets` (the names left out of the list, which is then empty); `ways_round_differ` (an empty
  stamp makes a count not computable, and is not there in a list); `lower_everywhere_changes`. Witnesses `stamp_witness`, `stamp_judge_met`,
  `one_yes_of_the_group`.

What these laws do NOT say: the parsing and save check of `{"set":…}` and `intersects` (a type error is refused at
save); `has`/`lacks` (unchanged, Cond3); that the Go is this model (the Go tests below); who may approve (rows of the
app); that a person approving twice DIRECTLY is refused by the unique key (the row refuses it as well: the maker is in the
set, `approval_rows_witness`); the reject vote and the levels (an `Enum` and an `Int` of the app's
declaration, counted by the same rows).

The world the Go must make true (each a Go test):
* `$request.writers` splits every writer's chain by `ViaSep` (never one joined id) and is NULL, never empty, with no
  writer; `$actor.via` of a present actor is the KNOWN set (empty when direct), of an absent actor NULL.
* Ids are the same text on both sides (one UUID case and format: the model takes one `α` with one equality for Go and
  SQL), and `''` is never an id, in a stored chain or in `$actor.via` (`string_to_array('a\x1e\x1eb')` gives `''`, and
  two `''` would match in an allow row).
* A bare array field (a set leaf compiled without the guarded constructors `sqlMk`) holds no NULL element: the twin
  `intersects_twin` covers it only under `El.toS`'s assumption (`string_to_array(col, E'\x1e')` with no third argument
  satisfies it).
* A NULL element makes the Go set NULL; a closed set (all request facts) is bound by Go and sent as ONE array
  parameter, NULL when Go's set is NULL; a set with a field emits the `CASE` guard above.
* A chain field reads in SQL as `string_to_array(col, E'\x1e')` and in Go as `model.ViaIDs`: NULL to NULL, `''` to the
  empty set, never a NULL element.
* A stamp against ids (each a test): the ids are cast to text (`user_id::text`, which PostgreSQL writes in lower case) and the
  stamp is read by `lower`, never cast to `uuid`; a list of stamps asked first and sent back as `uuid` parameters has the nil
  id in the place of a text that is no id, and keeps that place; every id compared is a record's, so it is not the nil id; an
  id is 8-4-4-4-12 digits (`isId`), and not the other forms that PostgreSQL reads as a `uuid`; `lower` in the locale of the
  database makes `a` to `f` of `A` to `F` and of nothing else; a stamp is read so against ids alone, and as it is
  everywhere else (`$actor.id`, `$actor.via`, a text).
* PostgreSQL 18: `&&` is strict and skips NULL elements; `ARRAY[…] || NULL::text[]` is the left side;
  `array_position(a, NULL)` finds a NULL element (assumed here, read off `pgOv`, `bare`, `SEl.null`).
* A token kind is set by a verifier only, and `As`, `AsHandler`, `AsHandlerFor`, a replayed Principal and a run never
  carry a login kind (`token` none, or `run`).
* Every rewritten use of `$actor.direct` keeps its polarity: `eq true` in an allow row, `ne true` in a deny row.
* A chain field is legal in an aggregate's `where`: the SQL is the same `string_to_array(col, E'\x1e')`, the
  aggregate keeps its `CASE` (a NULL `where` of any row makes the count NULL). A version stores `writers` and keeps
  them on a move (`Writers() true`); an approval stores `created_by` and `created_via`, and the one-eye row counts on
  `{"set":[created_by, created_via]}`; the Go tests: `TestAWriterCannotApproveThroughAnAgent`,
  `TestOneAgentCountsOnceForTwoPeople` (BOTH orders: X for P1 then X for P2; X in its own name, then X for P2),
  `TestWritersAreReadOnAMove`, `TestAMiddleOfChainProposerCannotApprove`. No id is empty or holds U+001E (the twins'
  `dec (enc l) = l` for each stored chain). A STORED CHAIN OF A DIRECT ACTOR IS THE EMPTY TEXT (it reads as `{}`), NEVER
  NULL: a NULL `created_via` or `proposed_via` closes every later approval of that version
  (`approval_rows_witness`, last conjunct), so a direct approval followed by a second approver of the same version is a
  Go test (accepted). A row of the key with no chain refuses (`null_chain_closes`); an approver with no actor id (`me`
  NULL) is refused whenever a row of the key exists, and the row `stale-version` (`Decisions`) refuses an approval of a
  version no row names.
-/

namespace Z0laws.Intersects

open Z0laws.Cond3

/-! ## Go -/

/-- An element of `{"set":[…]}`: a scalar reference (a value or NULL) or a set reference (its ids, or NULL). -/
inductive El (α : Type)
  | one (v : Option α)
  | many (s : Option (List α))

variable {α : Type} [DecidableEq α]

def El.null : El α → Bool
  | .one v => v.isNone
  | .many s => s.isNone

def El.ids : El α → List α
  | .one v => v.toList
  | .many s => s.getD []

/-- Go's set: the elements flattened; one NULL element makes it NULL. -/
def mk (es : List (El α)) : Option (List α) :=
  if es.any El.null then none else some (es.flatMap El.ids)

/-- Go's `intersects`. -/
def inter : Option (List α) → Option (List α) → Option Bool
  | some a, some b => some (a.any fun x => decide (x ∈ b))
  | _, _ => none

def knot (x : Option Bool) : Option Bool := x.map (!·)

/-- A deny row fires when its condition is not FALSE; an allow row admits when it is TRUE. -/
def fires (v : Option Bool) : Prop := v ≠ some false
def admits (v : Option Bool) : Prop := v = some true

/-! ## SQL -/

/-- A SQL `text[]`: NULL, or elements each a value or NULL. -/
abbrev SArr (α : Type) := Option (List (Option α))

/-- PostgreSQL's `a && b`: strict on a NULL array; a NULL element overlaps nothing. -/
def pgOv : SArr α → SArr α → Option Bool
  | some a, some b => some (a.any fun x => match x with
      | some v => decide (some v ∈ b)
      | none => false)
  | _, _ => none

/-- An element of the compiled constructor: a scalar (a parameter or a column) or an array. -/
inductive SEl (α : Type)
  | one (v : Option α)
  | many (s : SArr α)

/-- The guard of one element: `v IS NULL`; `a IS NULL OR array_position(a, NULL) IS NOT NULL`. -/
def SEl.null : SEl α → Bool
  | .one v => v.isNone
  | .many none => true
  | .many (some l) => l.any Option.isNone

def SEl.arr : SEl α → List (Option α)
  | .one v => [v]
  | .many s => s.getD []

/-- `ARRAY[]::text[] || ARRAY[e₁] || a₂ || …`, no guard: `||` with a NULL array returns the other side. -/
def bare (es : List (SEl α)) : SArr α := some (es.flatMap SEl.arr)

/-- The twin: `CASE WHEN g THEN NULL ELSE bare END`. -/
def sqlMk (es : List (SEl α)) : SArr α := if es.any SEl.null then none else bare es

/-- A Go element as SQL reads it: a set has no NULL element. -/
def El.toS : El α → SEl α
  | .one v => .one v
  | .many s => .many (s.map (·.map some))

/-! ## Four-eyes -/

/-- A writer of the record: its actor id (none: "") and the chain behind it. -/
structure W (α : Type) where
  actor : Option α
  via : List α

/-- `$request.writers`: every id of every writer; NULL when none. -/
def writers (ws : List (W α)) : Option (List α) :=
  if ws.flatMap (fun w => w.actor.toList ++ w.via) = [] then none
  else some (ws.flatMap fun w => w.actor.toList ++ w.via)

/-- The approver's `{"set":[{"ref":"$actor.id"},{"ref":"$actor.via"}]}`. -/
def me (id : Option α) (via : Option (List α)) : Option (List α) := mk [.one id, .many via]

/-- The four-eyes deny row: `$request.writers intersects {"set":[$actor.id, $actor.via]}`. -/
def fourEyes (ws : List (W α)) (id : Option α) (via : Option (List α)) : Option Bool :=
  inter (writers ws) (me id via)

/-! ## Lemmas -/

theorem inter_true_iff (a b : List α) : inter (some a) (some b) = some true ↔ ∃ x ∈ a, x ∈ b := by
  simp [inter]

theorem inter_false_iff (a b : List α) : inter (some a) (some b) = some false ↔ ∀ x ∈ a, x ∉ b := by
  simp [inter]

omit [DecidableEq α] in
theorem mk_none_iff (es : List (El α)) : mk es = none ↔ ∃ e ∈ es, e.null = true := by
  unfold mk; split_ifs with h <;> simp_all

omit [DecidableEq α] in
lemma toS_null (e : El α) : e.toS.null = e.null := by
  rcases e with v | (_ | l) <;> simp [El.toS, SEl.null, El.null]

omit [DecidableEq α] in
lemma toS_arr (e : El α) (h : e.null = false) : e.toS.arr = e.ids.map some := by
  rcases e with v | (_ | l)
  · rcases v <;> simp_all [El.toS, SEl.arr, El.ids, El.null]
  · simp [El.null] at h
  · simp [El.toS, SEl.arr, El.ids]

omit [DecidableEq α] in
lemma sqlMk_toS (es : List (El α)) : sqlMk (es.map El.toS) = (mk es).map (·.map some) := by
  unfold sqlMk mk bare
  have hn : (es.map El.toS).any SEl.null = es.any El.null := by
    simp [List.any_map, Function.comp_def, toS_null]
  rw [hn]
  split_ifs with h
  · rfl
  · simp only [Option.map_some, List.flatMap_map, List.map_flatMap, Option.some.injEq]
    apply List.flatMap_congr
    intro e he
    have : e.null = false := by
      by_contra hc; exact h (List.any_eq_true.2 ⟨e, he, by simpa using hc⟩)
    exact toS_arr e this

lemma pgOv_map (a b : Option (List α)) :
    pgOv (a.map (·.map some)) (b.map (·.map some)) = inter a b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [pgOv, inter, Function.comp_def]

omit [DecidableEq α] in
lemma me_some (a : α) (via : List α) : me (some a) (some via) = some (a :: via) := by
  simp [me, mk, El.null, El.ids]

omit [DecidableEq α] in
lemma writers_of_ne (ws : List (W α)) (h : ws.flatMap (fun w => w.actor.toList ++ w.via) ≠ []) :
    writers ws = some (ws.flatMap fun w => w.actor.toList ++ w.via) := by
  simp [writers, h]

/-! ## Laws -/

/-- The SQL twin equals Go on every pair of constructors, NULL included. -/
theorem intersects_twin (es fs : List (El α)) :
    pgOv (sqlMk (es.map El.toS)) (sqlMk (fs.map El.toS)) = inter (mk es) (mk fs) := by
  rw [sqlMk_toS, sqlMk_toS, pgOv_map]

/-- NULL exactly when an element of either side is NULL. -/
theorem inter_null_iff (es fs : List (El α)) :
    inter (mk es) (mk fs) = none ↔ ∃ e ∈ es ++ fs, e.null = true := by
  have hi : inter (mk es) (mk fs) = none ↔ (mk es = none ∨ mk fs = none) := by
    rcases mk es with _ | a <;> rcases mk fs with _ | b <;> simp [inter]
  rw [hi, mk_none_iff, mk_none_iff]
  simp only [List.mem_append]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    exacts [⟨e, Or.inl he, h⟩, ⟨e, Or.inr he, h⟩]
  · rintro ⟨e, he | he, h⟩
    exacts [Or.inl ⟨e, he, h⟩, Or.inr ⟨e, he, h⟩]

/-- A NULL set or element is NULL: a deny row fires, an allow row is closed. -/
theorem null_fires (es fs : List (El α)) (h : ∃ e ∈ es ++ fs, e.null = true) :
    inter (mk es) (mk fs) = none ∧ fires (inter (mk es) (mk fs)) ∧ ¬ admits (inter (mk es) (mk fs)) := by
  have := (inter_null_iff es fs).2 h
  simp [this, fires, admits]

lemma anyK_map {β : Type} (l : List β) (f : β → Bool) : anyK (l.map fun x => some (f x)) = some (l.any f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [anyK, List.map_cons, List.foldr_cons] at *
      rw [ih, List.any_cons]; cases f x <;> cases xs.any f <;> rfl

/-- `intersects` is Cond3's `has` asked for each id of the left side. -/
theorem inter_is_any_has (a b : List ℚ) :
    inter (some a) (some b) = anyK (a.map fun x => hasV (some b) (some x)) := by
  have hb : ∀ x, hasV (some b) (some x) = some (decide (x ∈ b)) := by
    intro x
    simp only [hasV, Option.bind_some, cmpV, Cmp.test]
    rw [anyK_map, Option.some.injEq, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp
  simp only [hb]
  rw [anyK_map]
  rfl

/-- An id anywhere in a writer's chain that is the approver or anywhere in the approver's chain is a writer. -/
theorem no_laundering (ws : List (W α)) (w : W α) (hw : w ∈ ws) (g : α) (hg : g ∈ w.actor.toList ++ w.via)
    (a : α) (via : List α) (hm : g = a ∨ g ∈ via) :
    fourEyes ws (some a) (some via) = some true ∧ fires (fourEyes ws (some a) (some via)) := by
  have hin : g ∈ ws.flatMap (fun w => w.actor.toList ++ w.via) := List.mem_flatMap.2 ⟨w, hw, hg⟩
  have hne : ws.flatMap (fun w => w.actor.toList ++ w.via) ≠ [] := List.ne_nil_of_mem hin
  have : fourEyes ws (some a) (some via) = some true := by
    rw [fourEyes, writers_of_ne ws hne, me_some, inter_true_iff]
    exact ⟨g, hin, by rcases hm with rfl | h <;> simp [*]⟩
  exact ⟨this, by simp [this, fires]⟩

/-- Non-vacuity: an approver sharing no id with the writers passes the four-eyes row. -/
theorem four_eyes_admits_other (ws : List (W α)) (a : α) (via : List α)
    (h : ∀ g ∈ ws.flatMap (fun w => w.actor.toList ++ w.via), g ≠ a ∧ g ∉ via)
    (hne : ws.flatMap (fun w => w.actor.toList ++ w.via) ≠ []) :
    fourEyes ws (some a) (some via) = some false := by
  rw [fourEyes, writers_of_ne ws hne, me_some, inter_false_iff]
  intro g hg hm
  rcases List.mem_cons.1 hm with rfl | hv
  · exact (h g hg).1 rfl
  · exact (h g hg).2 hv

/-- `NOT (x intersects x)` is TRUE exactly for the known empty set, NULL exactly for NULL. -/
theorem empty_is_not_self_intersect (x : Option (List α)) :
    (knot (inter x x) = some true ↔ x = some []) ∧ (knot (inter x x) = none ↔ x = none) := by
  rcases x with _ | (_ | ⟨y, ys⟩) <;> simp [knot, inter]

/-- Control: a present direct actor's `via` bound as NULL (Go's nil slice sent as NULL) instead
of the known empty set. The emptiness test is then NULL, so every direct login's row is closed, where the known empty
set makes it TRUE. -/
theorem nil_via_as_null_closes_login :
    knot (inter (some ([] : List ℕ)) (some [])) = some true ∧ knot (inter (none : Option (List ℕ)) none) = none :=
  ⟨(empty_is_not_self_intersect _).1.2 rfl, (empty_is_not_self_intersect _).2.2 rfl⟩

/-! ## The documented row "direct" -/

/-- The token kinds (`TokenKinds`, judge.go:25). -/
inductive Tok | session | access | key | oauth | delegation | run
  deriving DecidableEq

/-- The kinds of a person's own login (the deleted `loginKinds`). -/
def Tok.login : Tok → Bool
  | .session | .access | .key | .oauth => true
  | .delegation | .run => false

/-- A request's facts: an actor or none, the chain behind it, the token kind (none: no token, a kind outside
`TokenKinds`, or dropped by `As`, `AsHandler`, `AsHandlerFor`). -/
structure Req (α : Type) where
  present : Bool
  via : List α
  token : Option Tok

/-- `$actor.via`: known when there is an actor, NULL otherwise. -/
def viaFact (q : Req α) : Option (List α) := if q.present then some q.via else none

/-- The deleted built-in `$actor.direct` (eval.go:157-158): set only for a present actor. -/
def builtin (q : Req α) : Option Bool :=
  if q.present then some (q.via.isEmpty && q.token.any Tok.login) else none

/-- `$request.token in ["session","access","key","oauth"]` (Cond3 `isIn`): NULL when the token has no kind. -/
def tokIn (t : Option Tok) : Option Bool := t.map Tok.login

/-- The documented row. -/
def directRow (q : Req α) : Option Bool :=
  kAnd (some q.present)
    (kAnd (knot (inter (mk [.many (viaFact q)]) (mk [.many (viaFact q)]))) (tokIn q.token))

theorem direct_true_iff (q : Req α) : directRow q = some true ↔ builtin q = some true := by
  rcases q with ⟨_ | _, _ | ⟨v, vs⟩, _ | t⟩ <;> try rcases t
  all_goals simp [directRow, builtin, viaFact, mk, El.null, El.ids, inter, knot, tokIn, kAnd, Tok.login]

/-- A context the built-in stands in: other atoms are values fixed by the request. -/
inductive Ctx
  | hole
  | lit (b : Option Bool)
  | and (a b : Ctx)
  | or (a b : Ctx)
  | not (a : Ctx)

def Ctx.eval : Ctx → Option Bool → Option Bool
  | .hole, x => x
  | .lit b, _ => b
  | .and a b, x => kAnd (a.eval x) (b.eval x)
  | .or a b, x => kOr (a.eval x) (b.eval x)
  | .not a, x => knot (a.eval x)

/-- Every hole stands under an even (`p = true`) or an odd (`p = false`) number of NOTs. -/
def Ctx.pol : Ctx → Bool → Bool
  | .hole, p => p
  | .lit _, _ => true
  | .and a b, p | .or a b, p => a.pol p && b.pol p
  | .not a, p => a.pol (!p)

lemma knot_true (x : Option Bool) : knot x = some true ↔ x = some false := by
  rcases x with _ | _ | _ <;> simp [knot]

lemma knot_false (x : Option Bool) : knot x = some false ↔ x = some true := by
  rcases x with _ | _ | _ <;> simp [knot]

/-- Two values TRUE on the same requests give the same TRUE at an even depth and the same FALSE at an odd one. -/
lemma ctx_keeps (x y : Option Bool) (hxy : x = some true ↔ y = some true) :
    ∀ (c : Ctx) (p : Bool), c.pol p = true →
      (p = true → (c.eval x = some true ↔ c.eval y = some true)) ∧
      (p = false → (c.eval x = some false ↔ c.eval y = some false)) := by
  intro c
  induction c with
  | hole => intro p hp; simp only [Ctx.pol] at hp; subst hp; simp [Ctx.eval, hxy]
  | lit b => intro p _; simp [Ctx.eval]
  | and a b iha ihb =>
      intro p hp; simp only [Ctx.pol, Bool.and_eq_true] at hp
      have ha := iha p hp.1; have hb := ihb p hp.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Ctx.eval, kAnd_true_iff, ha.1 h, hb.1 h]
      · simp only [Ctx.eval, kAnd_false_iff, ha.2 h, hb.2 h]
  | or a b iha ihb =>
      intro p hp; simp only [Ctx.pol, Bool.and_eq_true] at hp
      have ha := iha p hp.1; have hb := ihb p hp.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Ctx.eval, kOr_true_iff, ha.1 h, hb.1 h]
      · simp only [Ctx.eval, kOr_false_iff, ha.2 h, hb.2 h]
  | not a iha =>
      intro p hp; simp only [Ctx.pol] at hp
      have ha := iha (!p) hp
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h; simp only [Ctx.eval, knot_true]; exact ha.2 rfl
      · subst h; simp only [Ctx.eval, knot_false]; exact ha.1 rfl

/-- The documented row equals the deleted built-in wherever it stands: positively in an allow row, negatively in a
deny row, under any AND, OR and NOT of other atoms that keeps the polarity. -/
theorem direct_row_is_builtin (c : Ctx) (q : Req α) :
    (c.pol true = true → (admits (c.eval (directRow q)) ↔ admits (c.eval (builtin q)))) ∧
    (c.pol false = true → (fires (c.eval (directRow q)) ↔ fires (c.eval (builtin q)))) := by
  have k := ctx_keeps _ _ (direct_true_iff q) c
  exact ⟨fun h => (k true h).1 rfl, fun h => not_congr ((k false h).2 rfl)⟩

/-- No token kind, a run, a delegation, a chain, or no actor never pass the row. -/
theorem direct_row_refuses (q : Req α)
    (h : q.token = none ∨ q.token = some .run ∨ q.token = some .delegation ∨ q.via ≠ [] ∨ q.present = false) :
    ¬ admits (directRow q) := by
  rw [admits, direct_true_iff]
  rcases q with ⟨_ | _, _ | ⟨v, vs⟩, _ | t⟩ <;> try rcases t
  all_goals simp_all [builtin, Tok.login]

/-- Non-vacuity: a direct login passes. -/
theorem direct_row_login (q : Req α) (hp : q.present = true) (hv : q.via = []) (t : Tok) (ht : t.login = true)
    (hq : q.token = some t) : admits (directRow q) := by
  rw [admits, direct_true_iff]; simp [builtin, hp, hv, hq, ht]

/-! ## A chain read inside an aggregate's `where` (the approval rows) -/

section Agg

variable {β : Type}

/-- A stored row counted by an approval row: the key it is counted under (the version or setting an approval names)
and its chain as ids: the `writers` of a version, the `created_via` of an approval, the `proposed_via` of a setting.
NULL: none recorded. -/
structure CRow (α : Type) where
  key : ℕ
  chain : Option (List α)

/-- The `where` of `count(R where key eq $k and chain intersects me)`: Kleene AND of the key test and the set atom. -/
def rowW (k : ℕ) (me : Option (List α)) (r : CRow α) : Option Bool :=
  kAnd (some (decide (r.key = k))) (inter r.chain me)

/-- Go's aggregate (Cond3 `.ag`): a row whose `where` is NULL makes the count uncomputable (NULL); else the rows whose
`where` is TRUE. -/
def goCount (rows : List (CRow α)) (k : ℕ) (me : Option (List α)) : Option ℕ :=
  if rows.all (fun r => (rowW k me r).isSome) then
    some (rows.filter fun r => decide (rowW k me r = some true)).length
  else none

/-- The approval row: DENY when that count is at least 1 (NULL fires, as every NULL does in a deny row). -/
def denyRow (rows : List (CRow α)) (k : ℕ) (me : Option (List α)) : Option Bool :=
  (goCount rows k me).map fun n => decide (1 ≤ n)

/-- A row as stored: the chain column holds ONE text (`β`), the ids joined by U+001E. -/
structure SRow (β : Type) where
  key : ℕ
  col : Option β

/-- The compiled `where`: the column is read as `string_to_array(col, E'\x1e')` (`dec`), compared with PostgreSQL's `&&`. -/
def sqlW (dec : β → List α) (k : ℕ) (me : SArr α) (r : SRow β) : Option Bool :=
  kAnd (some (decide (r.key = k))) (pgOv (r.col.map fun b => (dec b).map some) me)

/-- The compiled aggregate: `CASE WHEN <no row's where is NULL> THEN count(*) FILTER (WHERE …) ELSE NULL END`. -/
def sqlCount (dec : β → List α) (rows : List (SRow β)) (k : ℕ) (me : SArr α) : Option ℕ :=
  if rows.all (fun r => (sqlW dec k me r).isSome) then
    some (rows.filter fun r => decide (sqlW dec k me r = some true)).length
  else none

/-- What the write stores: the chain joined (`enc`). -/
def store (enc : List α → β) (r : CRow α) : SRow β := ⟨r.key, r.chain.map enc⟩

/-- A count over stored rows equals the count over the rows written, when each stored `where` equals the written one:
the shape of `sqlCount` and `goCount`. -/
lemma cnt_congr {γ δ : Type} (f : γ → δ) (w : δ → Option Bool) (w' : γ → Option Bool) (rows : List γ)
    (h : ∀ r ∈ rows, w (f r) = w' r) :
    (if (rows.map f).all (fun r => (w r).isSome) then
        some ((rows.map f).filter fun r => decide (w r = some true)).length else none) =
      (if rows.all (fun r => (w' r).isSome) then
        some (rows.filter fun r => decide (w' r = some true)).length else none) := by
  have h1 : (rows.map f).all (fun r => (w r).isSome) = rows.all (fun r => (w' r).isSome) := by
    rw [List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_def]
    exact ⟨fun H r hr => by simpa [h r hr] using H r hr, fun H r hr => by simpa [h r hr] using H r hr⟩
  have h2 : ((rows.map f).filter fun r => decide (w r = some true)).length =
      (rows.filter fun r => decide (w' r = some true)).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr (fun r hr => by simp [Function.comp_def, h r hr])
  rw [h1, h2]

/-- **agg_chain_twin.** The compiled count equals Go's on every rows and every set constructor, NULL included, as long
as a stored chain reads back as it was written (`dec (enc l) = l` for each chain of `rows`: no id is empty or holds
U+001E; it is asked of the chains stored, not of every list). -/
theorem agg_chain_twin (enc : List α → β) (dec : β → List α) (rows : List (CRow α))
    (hd : ∀ r ∈ rows, ∀ l, r.chain = some l → dec (enc l) = l) (k : ℕ) (es : List (El α)) :
    sqlCount dec (rows.map (store enc)) k (sqlMk (es.map El.toS)) = goCount rows k (mk es) := by
  have hw : ∀ r ∈ rows, sqlW dec k (sqlMk (es.map El.toS)) (store enc r) = rowW k (mk es) r := by
    intro r hr
    have hc : (r.chain.map enc).map (fun b => (dec b).map some) = r.chain.map (·.map some) := by
      rcases h : r.chain with _ | l
      · rfl
      · simp [hd r hr l h]
    simp only [sqlW, store, rowW, sqlMk_toS, hc]
    exact congrArg _ (pgOv_map r.chain (mk es))
  exact cnt_congr (store enc) _ _ rows hw

/-- **agg_chain_true_iff.** When the count is computable it is positive exactly when a row of the key has an id in the
set: an id anywhere in the chain (the first, the middle, the last). -/
theorem agg_chain_true_iff (rows : List (CRow α)) (k : ℕ) (m : List α) (n : ℕ)
    (h : goCount rows k (some m) = some n) :
    0 < n ↔ ∃ r ∈ rows, r.key = k ∧ ∃ c, r.chain = some c ∧ ∃ x ∈ c, x ∈ m := by
  unfold goCount at h
  split_ifs at h with hall
  · cases h
    rw [List.length_pos_iff_exists_mem]
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, hw⟩
      rw [rowW, kAnd_true_iff] at hw
      refine ⟨r, hr, by simpa using hw.1, ?_⟩
      rcases hc : r.chain with _ | c
      · rw [hc] at hw; simp [inter] at hw
      · rw [hc, inter_true_iff] at hw; exact ⟨c, rfl, hw.2⟩
    · rintro ⟨r, hr, hk, c, hc, x, hx, hxm⟩
      refine ⟨r, hr, ?_⟩
      rw [rowW, kAnd_true_iff, hc, inter_true_iff]
      exact ⟨by simpa using hk, x, hx, hxm⟩

/-- **agg_row_fires.** An id of a stored row's chain that is the approver or anywhere in the approver's chain makes
the deny row fire (TRUE when the count is computable, NULL otherwise: never FALSE). -/
theorem agg_row_fires (rows : List (CRow α)) (k : ℕ) (m : List α) (r : CRow α) (hr : r ∈ rows) (hk : r.key = k)
    (c : List α) (hc : r.chain = some c) (x : α) (hx : x ∈ c) (hxm : x ∈ m) :
    fires (denyRow rows k (some m)) := by
  unfold denyRow
  rcases hg : goCount rows k (some m) with _ | n
  · simp [fires]
  · have := (agg_chain_true_iff rows k m n hg).2 ⟨r, hr, hk, c, hc, x, hx, hxm⟩
    simp [fires, show 1 ≤ n from this]

/-- **null_chain_closes.** A row of the key with no chain recorded makes the count uncomputable: the deny row fires and
nothing is approved by reading past it. -/
theorem null_chain_closes (rows : List (CRow α)) (k : ℕ) (me : Option (List α)) (r : CRow α) (hr : r ∈ rows)
    (hk : r.key = k) (hc : r.chain = none) : goCount rows k me = none ∧ fires (denyRow rows k me) := by
  have hn : goCount rows k me = none := by
    unfold goCount
    rw [if_neg]
    simp only [List.all_eq_true, not_forall]
    exact ⟨r, hr, by simp [rowW, hc, hk, inter, kAnd]⟩
  simp [hn, denyRow, fires]

/-- An approval as the one-eye row reads it: `created_by`, the maker, and
`created_via`, the chain of agents behind it (EMPTY TEXT for a direct approval, never NULL), under the key it counts for
(the version). -/
structure ARow (α : Type) where
  key : ℕ
  maker : α
  via : Option (List α)

/-- Its set `{"set":[created_by, created_via]}`: the maker, then the chain; NULL when the chain is NULL (one NULL element
makes the set NULL). -/
def ARow.row (r : ARow α) : CRow α := ⟨r.key, Intersects.mk [.one (some r.maker), .many r.via]⟩

lemma ARow.row_chain (r : ARow α) : r.row.chain = r.via.map (r.maker :: ·) := by
  rcases h : r.via with _ | l <;> simp [ARow.row, Intersects.mk, El.null, El.ids, h]

/-- An approval as stored: the maker is one column, the chain another (`string_to_array` reads it). -/
structure SApp (α β : Type) where
  key : ℕ
  maker : α
  col : Option β

def storeA (enc : List α → β) (r : ARow α) : SApp α β := ⟨r.key, r.maker, r.via.map enc⟩

/-- The compiled `where` of `count(R where key eq $k and {set:[created_by, created_via]} intersects me)`: the row's
own constructor, `CASE WHEN created_via IS NULL THEN NULL ELSE ARRAY[created_by] || string_to_array(created_via) END`,
against `&&`. -/
def sqlWA (dec : β → List α) (k : ℕ) (me : SArr α) (r : SApp α β) : Option Bool :=
  kAnd (some (decide (r.key = k)))
    (pgOv (sqlMk [SEl.one (some r.maker), SEl.many (r.col.map fun b => (dec b).map some)]) me)

def sqlCountA (dec : β → List α) (rows : List (SApp α β)) (k : ℕ) (me : SArr α) : Option ℕ :=
  if rows.all (fun r => (sqlWA dec k me r).isSome) then
    some (rows.filter fun r => decide (sqlWA dec k me r = some true)).length
  else none

/-- **agg_approval_twin.** The compiled count on `{set:[created_by, created_via]}` equals Go's on every approvals and
every constructor of the approver, NULL included (a stored chain reads back as written). -/
theorem agg_approval_twin (enc : List α → β) (dec : β → List α) (rows : List (ARow α))
    (hd : ∀ r ∈ rows, ∀ l, r.via = some l → dec (enc l) = l) (k : ℕ) (es : List (El α)) :
    sqlCountA dec (rows.map (storeA enc)) k (sqlMk (es.map El.toS)) = goCount (rows.map ARow.row) k (mk es) := by
  have hw : ∀ r ∈ rows, sqlWA dec k (sqlMk (es.map El.toS)) (storeA enc r) = rowW k (mk es) r.row := by
    intro r hr
    have hc : (r.via.map enc).map (fun b => (dec b).map some) = r.via.map (·.map some) := by
      rcases h : r.via with _ | l
      · rfl
      · simp [hd r hr l h]
    have hs : sqlMk [SEl.one (some r.maker), SEl.many (r.via.map fun l => l.map some)] =
        (mk [.one (some r.maker), .many r.via]).map (·.map some) :=
      sqlMk_toS [El.one (some r.maker), El.many r.via]
    simp only [sqlWA, storeA, rowW, ARow.row, hc, hs, sqlMk_toS]
    exact congrArg _ (pgOv_map _ (mk es))
  have := cnt_congr (storeA enc) (sqlWA dec k (sqlMk (es.map El.toS))) (fun r => rowW k (mk es) r.row) rows hw
  simpa [sqlCountA, goCount, List.all_map, List.filter_map, Function.comp_def] using this

/-- The maker, or any id of the chain behind it, that is the approver or in the approver's chain makes the deny row fire
(TRUE when the count is computable, NULL otherwise: never FALSE). -/
theorem approval_row_fires (rows : List (CRow α)) (k : ℕ) (m : List α) (r : ARow α) (hr : r.row ∈ rows)
    (hk : r.key = k) (c : List α) (hc : r.via = some c) (x : α) (hx : x = r.maker ∨ x ∈ c) (hxm : x ∈ m) :
    fires (denyRow rows k (some m)) := by
  refine agg_row_fires rows k m r.row hr hk (r.maker :: c) ?_ x ?_ hxm
  · rw [ARow.row_chain, hc]; rfl
  · simpa [or_comm] using hx

end Agg

/-! ## Witnesses -/

theorem witness :
    inter (mk [.one (some 1), .many (some [2, 3])]) (mk [.many (some [3])]) = some true ∧
    inter (mk [.one (some 1), .many (some [2, 3])]) (mk [.many (some [4])]) = some false ∧
    inter (mk [.one (some 1), .one (none : Option ℕ)]) (mk [.many (some [1])]) = none ∧
    pgOv (sqlMk ([.one (some 1), .many (some [2, 3])].map El.toS))
      (sqlMk ([El.many (some [3])].map El.toS)) = some true ∧
    pgOv (sqlMk ([.one (some 1), .one (none : Option ℕ)].map El.toS))
      (sqlMk ([El.many (some [1])].map El.toS)) = none := by
  decide

/-! ## Controls -/

/-- Writers with each chain kept as ONE joined id. -/
def writersJoined (join : List α → α) (ws : List (W α)) : Option (List α) :=
  let l := ws.flatMap fun w => w.actor.toList ++ (if w.via = [] then [] else [join w.via])
  if l = [] then none else some l

/-- A chain joined into one string misses the agent in the middle. -/
theorem joined_misses_middle :
    let ws : List (W String) := [⟨some "P", ["A", "B", "C"]⟩]
    fourEyes ws (some "B") (some []) = some true ∧
    inter (writersJoined (String.intercalate "\x1e") ws) (me (some "B") (some [])) = some false := by
  decide

/-- The deleted `$actor.writer` / `$actor.writer_via` (first and last id of the approver's chain), asked with `has`:
an approver acting through a writer in the middle of its chain passes. -/
def hasO (s : Option (List α)) (a : Option α) : Option Bool :=
  match s, a with
  | some l, some x => some (decide (x ∈ l))
  | _, _ => none

def endpoints (ws : List (W α)) (ids : List α) : Option Bool :=
  kOr (hasO (writers ws) ids.head?) (hasO (writers ws) ids.getLast?)

theorem endpoints_miss_middle :
    let ws : List (W ℕ) := [⟨some 2, []⟩]
    endpoints ws [1, 2, 3] = some false ∧ fourEyes ws (some 1) (some [2, 3]) = some true := by
  decide

/-- Go reading a NULL element as nothing: the set of the present ids. -/
def mkE (es : List (El α)) : Option (List α) := some (es.flatMap El.ids)

theorem null_as_empty_opens :
    let ws : List (W ℕ) := [⟨some 1, []⟩]
    fires (fourEyes ws none none) ∧ ¬ fires (inter (writers ws) (mkE [.one none, .many none])) := by
  simp [fires, fourEyes, writers, me, mk, mkE, El.null, El.ids, inter]

/-- The twin without its `CASE`: `ARRAY[NULL] && …` skips the NULL, `ARRAY[…] || NULL` drops it. -/
theorem sql_unguarded_breaks :
    pgOv (bare ([.one (none : Option ℕ), .one (some 2)].map El.toS)) (bare ([El.many (some [1])].map El.toS))
      = some false ∧
    inter (mk [.one (none : Option ℕ), .one (some 2)]) (mk [.many (some [1])]) = none ∧
    pgOv (bare ([.many (none : Option (List ℕ)), .one (some 2)].map El.toS)) (bare ([El.many (some [1])].map El.toS))
      = some false ∧
    inter (mk [.many (none : Option (List ℕ)), .one (some 2)]) (mk [.many (some [1])]) = none := by
  decide

/-- In a deny row that names it positively, the row and the built-in differ: the polarity is needed. -/
theorem direct_differs_off_polarity :
    let q : Req ℕ := ⟨false, [], none⟩
    Ctx.hole.pol true = true ∧ ¬ fires (Ctx.hole.eval (directRow q)) ∧ fires (Ctx.hole.eval (builtin q)) := by
  simp [Ctx.pol, Ctx.eval, fires, directRow, builtin, kAnd]

/-! ## The approval rows on stored chains -/

/-- An approval of version `k` by `maker` through the agents `via` (`some []`: direct), as the one-eye row reads it. -/
def ap (k : ℕ) (maker : String) (via : Option (List String)) : CRow String := (ARow.mk k maker via).row

/-- Non-vacuity of the rows over stored chains, each of the tests: a proposer in the MIDDLE of a chain
cannot approve and an unrelated approver can; a writer cannot approve through an agent (the approver is the
writer's own id, its chain holds the agent); one agent counts once for two people, in BOTH orders (the agent's first
approval made through a person, or in its own name with an empty chain: H1); two direct people both count, and one
person directly twice does not; a row of another key is no ground, even with no chain; a row of the key with no chain is
NULL, a direct approval stored as an EMPTY chain is not (M4: a direct approval does not close the next one). -/
theorem approval_rows_witness :
    denyRow ([⟨1, some ["A", "B", "C"]⟩] : List (CRow String)) 1 (me (some "B") (some [])) = some true ∧
    denyRow ([⟨1, some ["A", "B", "C"]⟩] : List (CRow String)) 1 (me (some "D") (some [])) = some false ∧
    denyRow ([⟨7, some ["P"]⟩] : List (CRow String)) 7 (me (some "P") (some ["X"])) = some true ∧
    denyRow [ap 5 "P1" (some ["X"])] 5 (me (some "P2") (some ["X"])) = some true ∧
    denyRow [ap 5 "X" (some [])] 5 (me (some "P2") (some ["X"])) = some true ∧
    denyRow [ap 5 "P1" (some [])] 5 (me (some "P2") (some [])) = some false ∧
    denyRow [ap 5 "P1" (some [])] 5 (me (some "P1") (some [])) = some true ∧
    denyRow ([⟨4, none⟩, ⟨7, some ["P"]⟩] : List (CRow String)) 7 (me (some "Q") (some [])) = some false ∧
    denyRow ([⟨7, none⟩] : List (CRow String)) 7 (me (some "Q") (some [])) = none ∧
    denyRow [ap 5 "P1" none] 5 (me (some "P2") (some [])) = none := by
  decide +kernel

/-- The old input of the settings approval, `proposed_via eq $actor.id`: the chain column compared as ONE text. -/
def eqCount (rows : List (SRow String)) (k : ℕ) (a : String) : ℕ :=
  (rows.filter fun r => r.key = k ∧ r.col = some a).length

/-- **eq_misses_middle** (control). The proposed chain A, B, C is stored as one text: the old input finds no
row for B, so B (in the middle of the chain) approves; the chain read refuses B. -/
theorem eq_misses_middle :
    let rows : List (CRow String) := [⟨1, some ["A", "B", "C"]⟩]
    denyRow rows 1 (me (some "B") (some [])) = some true ∧
    eqCount (rows.map (store (String.intercalate "\x1e"))) 1 "B" = 0 := by
  decide

/-- **by_actor_counts_two** (control). One agent X must count once. The first approval is stored in
one of two ways, and the second is X acting for P2 (`me`): X for P1 (maker P1, chain `[X]`), or X in its own name
(maker X, empty chain). The row on `{set:[created_by, created_via]}` refuses the second approval in both orders. Each
rival reads the same stored approvals and lets one order through: `created_by` alone the order X-for-P1, `created_via`
alone the order X-in-its-own-name. -/
theorem by_actor_counts_two :
    let me2 := me (some "P2") (some ["X"])
    -- the row on the maker and the chain: refused, both orders
    denyRow [ap 5 "P1" (some ["X"])] 5 me2 = some true ∧
    denyRow [ap 5 "X" (some [])] 5 me2 = some true ∧
    -- the rival on `created_by` alone: the order X-for-P1 passes (X counts twice)
    denyRow ([⟨5, some ["P1"]⟩] : List (CRow String)) 5 me2 = some false ∧
    -- (the same stored row also refuses under the rival on `created_via` alone, stated once)
    denyRow ([⟨5, some ["X"]⟩] : List (CRow String)) 5 me2 = some true ∧
    -- the rival on `created_via` alone: the order X-in-its-own-name passes (X counts twice)
    denyRow ([⟨5, some []⟩] : List (CRow String)) 5 me2 = some false := by
  decide +kernel


/-! ## A stamp and a list of references

`created_by in {"ref": "$input.people"}`, `people` the `values` of an edge to a user; and the other way round, an edge in a
list of `created_by`. A stamp (`created_by`, `updated_by`) is a text: the id of a person, of a flow, or the name that an
outside issuer gave. An edge is an id. -/

section Stamp

abbrev Txt := List Char

/-- The text of an id as a record holds it and as PostgreSQL writes a `uuid`: 8-4-4-4-12 digits, in lower case. -/
def isId (s : Txt) : Bool :=
  s.length == 36 && s.zipIdx.all fun p =>
    if p.2 ∈ [8, 13, 18, 23] then p.1 == '-' else decide (p.1 ∈ "0123456789abcdef".toList)

def low (s : Txt) : Txt := s.map Char.toLower

/-- The id that a stamp names: the text in lower case when that is an id, else none (Go's `CanonicalID`). -/
def canon (s : Txt) : Option Txt := if isId (low s) then some (low s) else none

/-- The nil id, which no record has. -/
def nilId : Txt := "00000000-0000-0000-0000-000000000000".toList

/-- An id that a record can have. -/
def Real (u : Txt) : Prop := isId u = true ∧ u ≠ nilId

/-- `a in L`, three-valued, for any test `p` of a value with a member. `L = none` is a list that is not computed: NULL. An
empty `a` is FALSE in the empty list and else NULL, as `Cond3.inL_spec` has it for every field. -/
def inBy {β γ : Type} (p : β → γ → Bool) (a : Option β) (L : Option (List γ)) : Option Bool :=
  L.bind fun l => match a with
    | some x => some (l.any (p x))
    | none => if l.isEmpty then some false else none

/-- What `stamp in people` means: the stamp names a member of the list. -/
def stampIn (s : Option Txt) (L : Option (List Txt)) : Option Bool := inBy (fun x u => decide (canon x = some u)) s L

/-- What `edge in stamps` means: a member of the list names the record of the edge. -/
def refIn (u : Option Txt) (S : Option (List Txt)) : Option Bool := inBy (fun u x => decide (canon x = some u)) u S

/-- A way `ρ` to read a stamp before it is compared, as an equal text, with an id: it gives the id where the stamp names it,
and never the id of a record where it does not. -/
def Reads (ρ : Txt → Txt) : Prop := ∀ x u, Real u → (ρ x = u ↔ canon x = some u)

/-- The stamp as Go reads `$actor.id` against an edge: its id, or the nil id. -/
def orNil (x : Txt) : Txt := (canon x).getD nilId

theorem reads_low : Reads low := by
  intro x u hu
  unfold canon
  split_ifs with h
  · simp
  · simp only [reduceCtorEq, iff_false]
    rintro rfl; exact h hu.1

/-- `lower` of PostgreSQL, in any locale: all that is asked of it is that it is Go's where one of the two gives an id (`A` to
`F` become `a` to `f`, and no other letter becomes one of them). -/
theorem reads_of_lower {lower : Txt → Txt} (h : ∀ x, isId (lower x) = true ∨ isId (low x) = true → lower x = low x) :
    Reads lower := by
  intro x u hu
  rw [← reads_low x u hu]
  constructor
  · rintro rfl; exact (h x (.inl hu.1)).symm
  · intro e; rw [h x (.inr (by rw [e]; exact hu.1)), e]

theorem reads_orNil : Reads orNil := by
  intro x u hu
  unfold orNil
  rcases canon x with _ | v
  · exact ⟨fun e => absurd e.symm hu.2, fun e => absurd e (by simp)⟩
  · exact ⟨fun e => congrArg some e, fun e => Option.some.inj e⟩

theorem inBy_congr {β γ : Type} {p q : β → γ → Bool} {a : Option β} {L : Option (List γ)}
    (h : ∀ x, a = some x → ∀ l, L = some l → ∀ y ∈ l, p x y = q x y) : inBy p a L = inBy q a L := by
  rcases L with _ | l
  · rfl
  rcases a with _ | x
  · rfl
  simp only [inBy, Option.bind_some, Option.some.injEq]
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, (h x rfl l rfl y hy) ▸ e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, (h x rfl l rfl y hy).symm ▸ e⟩⟩

/-- Every way to read gives `stampIn`. -/
theorem stampIn_read {ρ : Txt → Txt} (hρ : Reads ρ) (s : Option Txt) {L : Option (List Txt)}
    (hL : ∀ l, L = some l → ∀ u ∈ l, Real u) : inBy (fun x u => decide (ρ x = u)) s L = stampIn s L :=
  inBy_congr fun x _ l hl u hu => by simp [hρ x u (hL l hl u hu)]

/-- And `refIn`, the stamps of the list read so, EACH of them: a text that is no id keeps its place in the list. -/
theorem refIn_read {ρ : Txt → Txt} (hρ : Reads ρ) {u : Option Txt} (hu : ∀ v, u = some v → Real v)
    (S : Option (List Txt)) : inBy (fun u v => decide (u = v)) u (S.map (·.map ρ)) = refIn u S := by
  rcases S with _ | l
  · rfl
  rcases u with _ | v
  · simp [inBy, refIn]
  · simp only [inBy, refIn, Option.map_some, Option.bind_some, List.any_map, Option.some.injEq]
    congr 1; funext x
    simp [← hρ x v (hu v rfl), eq_comm]

/-- **stampIn_spec.** TRUE: the stamp names a member. FALSE: the list is known and it names none, or both are empty. NULL: the
list is not computed, or the stamp is empty and the list is not. `not_in` is the negation. -/
theorem stampIn_spec (s : Option Txt) (L : Option (List Txt)) :
    (stampIn s L = some true ↔ ∃ x l u, s = some x ∧ L = some l ∧ canon x = some u ∧ u ∈ l) ∧
    (stampIn s L = none ↔ L = none ∨ s = none ∧ L ≠ some []) := by
  rcases L with _ | l <;> rcases s with _ | x
  · simp [stampIn, inBy]
  · simp [stampIn, inBy]
  · rcases l with _ | ⟨a, l⟩ <;> simp [stampIn, inBy]
  · refine ⟨?_, by simp [stampIn, inBy]⟩
    simp only [stampIn, inBy, Option.bind_some, Option.some.injEq, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, e⟩; exact ⟨x, l, u, rfl, rfl, e, hu⟩
    · rintro ⟨_, _, u, rfl, rfl, e, hu⟩; exact ⟨u, hu, e⟩

/-- The same of an edge in a list of stamps. -/
theorem refIn_spec (u : Option Txt) (S : Option (List Txt)) :
    (refIn u S = some true ↔ ∃ v l x, u = some v ∧ S = some l ∧ x ∈ l ∧ canon x = some v) ∧
    (refIn u S = none ↔ S = none ∨ u = none ∧ S ≠ some []) := by
  rcases S with _ | l <;> rcases u with _ | v
  · simp [refIn, inBy]
  · simp [refIn, inBy]
  · rcases l with _ | ⟨a, l⟩ <;> simp [refIn, inBy]
  · refine ⟨?_, by simp [refIn, inBy]⟩
    simp only [refIn, inBy, Option.bind_some, Option.some.injEq, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨v, l, x, rfl, rfl, hx, e⟩
    · rintro ⟨_, _, x, rfl, rfl, hx, e⟩; exact ⟨x, hx, e⟩

/-- A stamp that names nobody of a known list, whatever else it is (a person outside it, a flow, a name): `in` is FALSE, and
`not_in` TRUE, so a deny row on `not_in` fires and an allow row on `not_in` admits. -/
theorem names_no_member {x : Txt} {l : List Txt} (h : ∀ u ∈ l, canon x ≠ some u) :
    stampIn (some x) (some l) = some false ∧ fires (knot (stampIn (some x) (some l))) ∧
      admits (knot (stampIn (some x) (some l))) := by
  have : stampIn (some x) (some l) = some false := by
    simp only [stampIn, inBy, Option.bind_some, Option.some.injEq, List.any_eq_false, decide_eq_true_eq]
    exact h
  simp [this, knot, fires, admits]

/-- **no_id_in_no_list.** A stamp that is no id is in no list that is known, and `not_in` every one. -/
theorem no_id_in_no_list {x : Txt} (h : canon x = none) (l : List Txt) :
    stampIn (some x) (some l) = some false ∧ fires (knot (stampIn (some x) (some l))) ∧
      admits (knot (stampIn (some x) (some l))) :=
  names_no_member fun u _ e => by rw [h] at e; cases e

/-- **empty_stamp.** An empty stamp (a handler's own write) is as every empty field is: against people it is unknown, so a deny
row fires on `in` AND on `not_in`, and an allow row admits on neither; against a known list of nobody it is known, and a
deny row on `in` is quiet. -/
theorem empty_stamp (l : List Txt) :
    (l ≠ [] → ∀ v ∈ [stampIn none (some l), knot (stampIn none (some l))], fires v ∧ ¬ admits v) ∧
      stampIn none (some []) = some false ∧ ¬ fires (stampIn none (some [])) := by
  refine ⟨fun h => ?_, rfl, fun h => h rfl⟩
  have : stampIn none (some l) = none := (stampIn_spec none (some l)).2.2 (.inr ⟨rfl, by simpa using h⟩)
  simp [this, knot, fires, admits]

/-! ### The judge and its SQL

`Cond3` compares numbers, so a text is a number here (`code`, any that gives two texts two numbers). The record of the judge holds
the stamp as Go reads it, and the one of SQL as PostgreSQL reads it (`lower(created_by)`), beside the ids as they are
(`user_id::text`). -/

theorem code_exists : ∃ code : Txt → ℚ, Function.Injective code := by
  haveI : Countable Char := (show Function.Injective Char.toNat from fun _ _ h => Char.toNat_inj.1 h).countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Txt
  exact ⟨fun s => (f s : ℚ), fun _ _ h => hf (Nat.cast_injective (R := ℚ) h)⟩

variable {F R : Type} {code : Txt → ℚ}

/-- `Cond3`'s `a in $input.i`, of texts. -/
lemma inL_texts (hc : Function.Injective code) (env : Env) (db : DB F R) (o r : Cond3.Rec F) (f : F) (i : ℕ)
    (a : Option Txt) (L : Option (List Txt)) (ha : r.v f = a.map code) (hL : env.getL i = L.map (·.map code)) :
    evC env db o r (.inL (.col f) i) = inBy (fun x u => decide (x = u)) a L := by
  rw [inL_spec, hL]
  rcases L with _ | l
  · rfl
  rcases a with _ | x
  · rcases l with _ | ⟨b, l⟩ <;> simp only [evE, ha, Option.map_none, Option.map_some, Option.bind_some, Option.join_some, inBy,
      List.map_nil, List.map_cons, List.isEmpty_nil, List.isEmpty_cons, ite_true, reduceCtorEq, ite_false, Bool.false_eq_true]
  · simp only [evE, ha, Option.map_some, Option.bind_some, Option.join_some, inBy, Option.some.injEq]
    refine Bool.eq_iff_iff.2 ?_
    simp only [decide_eq_true_iff, List.any_eq_true, List.mem_map]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, (hc e).symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, by rw [e]⟩⟩

/-- **stamp_in_judge.** `stamp in people` and `not_in`, judged with the stamp read by any `ρ`, and the SQL that `Cond3` compiles
for it, `CASE WHEN <the list can be computed> THEN <the stamp read by ρ> IN (SELECT <the id as a text>) END`: both are `stampIn`,
in all three values. The reads of Go and of PostgreSQL need not be one function: use this once for each. -/
theorem stamp_in_judge (hc : Function.Injective code) {ρ : Txt → Txt} (hρ : Reads ρ) (env : Env) (senv : SEnv F R)
    (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (f : F) (i : ℕ) (s : Option Txt) (L : Option (List Txt))
    (hs : r.v f = (s.map ρ).map code) (hL : env.getL i = L.map (·.map code)) (hr : ∀ l, L = some l → ∀ u ∈ l, Real u) :
    evC env db o r (.inL (.col f) i) = stampIn s L ∧ evC env db o r (.notInL (.col f) i) = knot (stampIn s L) ∧
      sql3 db o r (compile senv (.inL (.col f) i)) = stampIn s L ∧
      sql3 db o r (compile senv (.notInL (.col f) i)) = knot (stampIn s L) := by
  have h1 : evC env db o r (.inL (.col f) i) = stampIn s L := by
    rw [inL_texts hc env db o r f i _ L hs hL, ← stampIn_read hρ s hr]
    rcases L with _ | l
    · rfl
    · rcases s with _ | x <;> rfl
  have h2 : evC env db o r (.notInL (.col f) i) = knot (stampIn s L) := by rw [notInL_spec, h1]; rfl
  exact ⟨h1, h2, (compile_faithful db o env senv hA _ r).trans h1, (compile_faithful db o env senv hA _ r).trans h2⟩

/-- The hypotheses of `stamp_in_judge` (and of `ref_in_judge`, read the other way) are met: the stamp in capitals of a person in the
list, TRUE. -/
theorem stamp_judge_met : ∃ (code : Txt → ℚ) (env : Env) (senv : SEnv Unit Unit) (db : DB Unit Unit) (r : Cond3.Rec Unit)
    (s : Txt) (l : List Txt), Function.Injective code ∧ Agree db r env senv ∧ r.v () = ((some s).map low).map code ∧
      env.getL 0 = (some l).map (·.map code) ∧ (∀ u ∈ l, Real u) ∧ low s ≠ s ∧ stampIn (some s) (some l) = some true := by
  obtain ⟨code, hc⟩ := code_exists
  let s := "6B1A0F0E-0000-4000-8000-00000000000A".toList
  let r : Cond3.Rec Unit := ⟨fun _ => some (code (low s)), fun _ => some [code (low s)]⟩
  have hA := in_agree (fun _ => []) r [] ([] : SEnv Unit Unit) (agree_nil _ r) (.req ())
  refine ⟨code, _, _, _, r, s, [low s], hc, agree_snoc _ r [] [] (agree_nil _ r) _ _ hA, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Real; decide +kernel
  · decide +kernel
  · decide +kernel

/-- **ref_in_judge.** `edge in stamps`, each member of the list read by any `ρ`: `user_id::text IN (SELECT lower(created_by))`, or, for
members that were asked before, `user_id IN ($1, …)` with the ids of `orNil`. -/
theorem ref_in_judge (hc : Function.Injective code) {ρ : Txt → Txt} (hρ : Reads ρ) (env : Env) (senv : SEnv F R)
    (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (f : F) (i : ℕ) (u : Option Txt) (S : Option (List Txt))
    (hu : r.v f = u.map code) (hS : env.getL i = (S.map (·.map ρ)).map (·.map code)) (hr : ∀ v, u = some v → Real v) :
    evC env db o r (.inL (.col f) i) = refIn u S ∧ evC env db o r (.notInL (.col f) i) = knot (refIn u S) ∧
      sql3 db o r (compile senv (.inL (.col f) i)) = refIn u S ∧
      sql3 db o r (compile senv (.notInL (.col f) i)) = knot (refIn u S) := by
  have h1 : evC env db o r (.inL (.col f) i) = refIn u S := by
    rw [inL_texts hc env db o r f i u _ hu hS, refIn_read hρ hr]
  have h2 : evC env db o r (.notInL (.col f) i) = knot (refIn u S) := by rw [notInL_spec, h1]; rfl
  exact ⟨h1, h2, (compile_faithful db o env senv hA _ r).trans h1, (compile_faithful db o env senv hA _ r).trans h2⟩

/-- **stamp_count_alike.** The count of the records whose stamp is in the list, beside any other test (`rest`), is one number, or
not computable, for both reads: a `where` that is NULL on one record makes it NULL (`Cond3.where_unknown_refuses`), and the
stamps that are no ids make none NULL. -/
theorem stamp_count_alike {β : Type} {ρ ρ' : Txt → Txt} (hρ : Reads ρ) (hρ' : Reads ρ') (rows : List β)
    (rest : β → Option Bool) (stamp : β → Option Txt) {L : Option (List Txt)} (hL : ∀ l, L = some l → ∀ u ∈ l, Real u) :
    let count (ρ : Txt → Txt) : Option ℕ :=
      let w := fun r => kAnd (rest r) (inBy (fun x u => decide (ρ x = u)) (stamp r) L)
      if rows.all (fun r => (w r).isSome) then some (rows.filter fun r => decide (w r = some true)).length else none
    count ρ = count ρ' := by
  simp only [stampIn_read hρ _ hL, stampIn_read hρ' _ hL]

/-! ### The column as it is, and an index of it -/

/-- **bare_column_exact_iff.** The column compared as it is, which an index of it serves, is right for a stamp exactly when the
stamp is no id written with a capital. `lower(created_by)` is right for each, and an index of the bare column does not serve it. -/
theorem bare_column_exact_iff (x : Txt) :
    (∀ u, isId u = true → (x = u ↔ canon x = some u)) ↔ (isId (low x) = true → low x = x) := by
  constructor
  · intro h hx
    exact ((h (low x) hx).2 (by simp [canon, hx])).symm
  · intro h u hu
    unfold canon
    split_ifs with hx
    · rw [h hx]; simp
    · simp only [reduceCtorEq, iff_false]
      rintro rfl
      refine hx ?_
      have : low x = x := by
        have h2 : ∀ c ∈ x, c.toLower = c := by
          intro c hc
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
          simp only [isId, Bool.and_eq_true, List.all_eq_true] at hu
          have := hu.2 (x[n], n) (by simp [List.mem_zipIdx_iff_getElem?, hn])
          split_ifs at this with hp
          · have h3 : x[n] = '-' := by simpa using this
            rw [h3]; rfl
          · have hm : x[n] ∈ "0123456789abcdef".toList := by simpa using this
            exact (by decide : ∀ c ∈ "0123456789abcdef".toList, c.toLower = c) _ hm
        exact (List.map_congr_left h2).trans (List.map_id x)
      rw [this]; exact hu

/-! ### Witnesses and controls -/

def ana : Txt := "6b1a0f0e-0000-4000-8000-00000000000a".toList
def bob : Txt := "6b1a0f0e-0000-4000-8000-00000000000b".toList
def anaCapital : Txt := "6B1A0F0E-0000-4000-8000-00000000000A".toList
def outsider : Txt := "auth0|ana".toList

/-- Each value is reached, both ways round, and the reads are not one function. -/
theorem stamp_witness :
    Real ana ∧ Real bob ∧ canon anaCapital = some ana ∧ canon outsider = none ∧ low outsider ≠ orNil outsider ∧
      stampIn (some anaCapital) (some [bob, ana]) = some true ∧ stampIn (some outsider) (some [ana]) = some false ∧
      stampIn none (some [ana]) = none ∧ stampIn (some ana) none = none ∧
      refIn (some ana) (some [outsider, anaCapital]) = some true ∧ refIn (some bob) (some [outsider, ana]) = some false ∧
      refIn none (some [outsider]) = none ∧ refIn (some ana) none = none := by
  unfold Real
  decide +kernel

/-- Control (the column as it is): the deny row "written by one of the blocked" is quiet for a blocked person whose issuer
writes ids in capitals, while the same person, read as `$actor.id` is, is on the list. -/
theorem bare_column_misses_capitals :
    fires (stampIn (some anaCapital) (some [ana])) ∧
      ¬ fires (inBy (fun x u => decide (x = u)) (some anaCapital) (some [ana])) := by
  have h1 : stampIn (some anaCapital) (some [ana]) = some true := by decide +kernel
  have h2 : inBy (fun x u => decide (x = u)) (some anaCapital) (some [ana]) = some false := by decide +kernel
  simp [h1, h2, fires]

/-- Control (the stamp is cast to an id, `created_by::uuid`; `none`: the statement fails). ONE record that a name wrote
fails the read of all. The id is cast to a text. -/
theorem cast_of_a_stamp_fails {ss : List Txt} (h : ∃ x ∈ ss, canon x = none) : ss.mapM canon = none := by
  induction ss with
  | nil => simp at h
  | cons a l ih =>
    rcases ha : canon a with _ | v
    · simp [List.mapM_cons, ha]
    · obtain ⟨x, hx, e⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [ha] at e; cases e
      · simp [List.mapM_cons, ha, ih ⟨x, hx, e⟩]

/-- Control (the stamps that are no ids are left OUT of the list, in place of `orNil`): the list becomes the empty one, and an
empty edge is then FALSE in it where it is unknown: the deny row "the manager is among those who wrote" is quiet for a
record without a manager. -/
theorem dropped_stamp_quiets :
    fires (refIn none (some [outsider])) ∧ ¬ fires (refIn none (some ([outsider].filter fun x => (canon x).isSome))) := by
  have h1 : refIn none (some [outsider]) = none := rfl
  have h2 : refIn none (some ([outsider].filter fun x => (canon x).isSome)) = some false := by decide +kernel
  simp [h1, h2, fires]

/-! #### One yes of the control group -/

inductive SF | id | user | team | run | who
  deriving DecidableEq
inductive SR | members | votes
  deriving DecidableEq

def member (u : ℚ) : Cond3.Rec SF := ⟨fun | .user => some u | .team => some 5 | _ => none, fun _ => none⟩
def yesBy (run : ℚ) (u : Option ℚ) : Cond3.Rec SF := ⟨fun | .id => some 1 | .run => some run | .who => u | _ => none, fun _ => none⟩
def aRun : Cond3.Rec SF := ⟨fun | .id => some 7 | _ => none, fun _ => none⟩
def dbOf (group : List ℚ) (votes : List (Cond3.Rec SF)) : DB SF SR
  | .members => group.map member
  | .votes => votes

/-- `people`: the members of team 5. Deny: the yes votes on this run whose `created_by` is in `people` are fewer than one. -/
def oneYes : Table SF SR :=
  perm [.vals .members .user (.cmp .eq (.col .team) (.lit 5)),
      .one (.ag .count .votes .id (.all [.cmp .eq (.col .run) (.outer .id), .inL (.col .who) 0]))]
    [(true, .all []), (false, .cmp .lt (.inp 1) (.lit 1))]

/-- The same question the other way round. `voters`: `created_by` of the votes on this run. Deny: the members of team 5 whose
user is in `voters` are fewer than one. -/
def oneVoter : Table SF SR :=
  perm [.vals .votes .who (.cmp .eq (.col .run) (.outer .id)),
      .one (.ag .count .members .user (.all [.cmp .eq (.col .team) (.lit 5), .inL (.col .user) 0]))]
    [(true, .all []), (false, .cmp .lt (.inp 1) (.lit 1))]

def passes (T : Table SF SR) (group : List ℚ) (votes : List (Cond3.Rec SF)) : Prop :=
  Cond3.admits T (dbOf group votes) aRun ∧ (sqlRows (tableIs T allow) (dbOf group votes) [aRun]).length = 1

def refuses (T : Table SF SR) (group : List ℚ) (votes : List (Cond3.Rec SF)) : Prop :=
  ¬ Cond3.admits T (dbOf group votes) aRun ∧ (sqlRows (tableIs T allow) (dbOf group votes) [aRun]).length = 0

/-- **one_yes_of_the_group** (witness). 1 and 2 are the group, 3 is a person outside it, 9 a flow, 0 the read of a name that
is no id. A get and a list say the same. One yes of the group passes, whoever else said yes; without one it is refused, and a
group of nobody refuses all. An empty stamp on ANOTHER run changes nothing. -/
theorem one_yes_of_the_group :
    passes oneYes [1, 2] [yesBy 7 (some 3), yesBy 7 (some 9), yesBy 7 (some 0), yesBy 7 (some 2)] ∧
      refuses oneYes [1, 2] [yesBy 7 (some 3), yesBy 7 (some 9), yesBy 7 (some 0), yesBy 8 (some 2)] ∧
      refuses oneYes [] [yesBy 7 (some 2)] ∧ passes oneYes [1, 2] [yesBy 8 none, yesBy 7 (some 2)] ∧
      passes oneVoter [1, 2] [yesBy 7 (some 3), yesBy 7 (some 9), yesBy 7 (some 0), yesBy 7 (some 2)] ∧
      refuses oneVoter [1, 2] [yesBy 7 (some 3), yesBy 7 (some 9), yesBy 7 (some 0), yesBy 8 (some 2)] := by
  unfold passes refuses
  decide +kernel

/-- **ways_round_differ** (control). The two ways round are one question but for an EMPTY stamp. In a `where` it is unknown,
and one such record of the run makes the whole count not computable: refused, though 2 said yes. In a list it is not there
(`Cond3.values_spec`): the yes of 2 counts. -/
theorem ways_round_differ :
    refuses oneYes [1, 2] [yesBy 7 none, yesBy 7 (some 2)] ∧ passes oneVoter [1, 2] [yesBy 7 none, yesBy 7 (some 2)] := by
  unfold passes refuses
  decide +kernel

/-! ### What the save takes -/

/-- What a save knows of a side: the kind of its values, and whether it is `created_by` or `updated_by`. -/
inductive Kd | ref | text | other (n : ℕ)
  deriving DecidableEq

structure Side where
  kd : Kd
  stamp : Bool := false
  deriving DecidableEq

/-- `left in list`, `left not_in list` (`isIn`), or another comparison; `list`: the right side is one list, the value of an input. -/
structure Atm where
  isIn : Bool
  list : Bool
  left : Side
  right : Side
  deriving DecidableEq

/-- The save of before: the two sides have one kind. -/
def Atm.tookBefore (a : Atm) : Bool := decide (a.left.kd = a.right.kd)

/-- What it takes more: `in` and `not_in` of a list input alone, a stamp and references, either way round. -/
def Atm.byId (a : Atm) : Bool :=
  a.isIn && a.list && (a.left.stamp && decide (a.right.kd = .ref) || decide (a.left.kd = .ref) && a.right.stamp)

def Atm.takes (a : Atm) : Bool := a.tookBefore || a.byId

/-- A stamp is a text. -/
def Atm.Ok (a : Atm) : Prop := (a.left.stamp = true → a.left.kd = .text) ∧ (a.right.stamp = true → a.right.kd = .text)

/-- The judge: a stamp is read by `ρ` in the new atoms only; every other comparison is of the texts as they are. -/
def Atm.judge (ρ : Txt → Txt) (a : Atm) (x : Option Txt) (l : Option (List Txt)) : Option Bool :=
  let rd := fun s : Side => if a.byId && s.stamp then ρ else id
  inBy (fun x u => decide (x = u)) (x.map (rd a.left)) (l.map (·.map (rd a.right)))

/-- **old_answers_stay.** What a save took before it takes, and answers as it did, whatever the read is. -/
theorem old_answers_stay {a : Atm} (hk : a.Ok) (h : a.tookBefore = true) (ρ : Txt → Txt) (x : Option Txt)
    (l : Option (List Txt)) : a.takes = true ∧ a.judge ρ x l = inBy (fun x u => decide (x = u)) x l := by
  have hn : a.byId = false := by
    simp only [Atm.tookBefore, decide_eq_true_eq] at h
    rw [← Bool.not_eq_true]
    simp only [Atm.byId, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rintro ⟨-, ⟨hs, hr⟩ | ⟨hl, hs⟩⟩
    · have := hk.1 hs; rw [h, hr] at this; cases this
    · have := hk.2 hs; rw [← h, hl] at this; cases this
  exact ⟨by simp [Atm.takes, h], by simp [Atm.judge, hn]⟩

/-- What is new, all of it: no other text beside a reference, no comparison of two fields, no list written out. -/
theorem only_this_is_new : ∀ (a : Atm), a.takes = true ∧ a.tookBefore = false →
    a.isIn = true ∧ a.list = true ∧ (a.left.stamp = true ∧ a.right.kd = .ref ∨ a.left.kd = .ref ∧ a.right.stamp = true) := by
  rintro a ⟨h, hn⟩
  simpa [Atm.takes, hn, Atm.byId, and_assoc] using h

/-- Control (a stamp read in lower case wherever it stands): `created_by in {"ref": "$actor.via"}`, taken before, with an
agent whose name has a capital: TRUE before, and FALSE with the stamp read so, and the deny row on it is quiet. -/
theorem lower_everywhere_changes :
    let a : Atm := ⟨true, true, ⟨.text, true⟩, ⟨.text, false⟩⟩
    let x := "Agent".toList
    a.tookBefore = true ∧ a.judge low (some x) (some [x]) = some true ∧
      inBy (fun x u => decide (x = u)) (some (low x)) (some [x]) = some false := by
  decide +kernel

end Stamp

end Z0laws.Intersects

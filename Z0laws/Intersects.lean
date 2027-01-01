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
  value, for EVERY way to read a stamp that gives the id where it names one and no id that is compared where it does not
  (`Reads`: `reads_low`, `reads_of_lower`, `reads_orNil`), wherever the stamp or the edge stands; `given_list_same`: a list
  written out in the place of the input answers as it does. With one read for the judge and the SQL a whole table and its list
  are `Cond3.list_is_get`; with two reads, `readings_agree` has a whole condition and the `where` of its inputs (a model of
  its own, `Cn`, and no statement about `Cond3`'s tables). `names_no_member`, `no_id_in_no_list`, `empty_stamp`: who is
  outside of a list, and an empty stamp. `bare_column_exact_iff`: the column compared as it is, which an index of it serves,
  is wrong for an id written with a capital and for nothing else.
* A stamp and ONE reference (`eqId`: `user_id eq {"ref": "$record.created_by"}`, either way round, and `ne`).
  `eq_is_in_one`, `ne_is_not_in_one`: it is the atom above over the list of one, whose member, if it is empty, makes it NULL
  (`eqId_spec`). `eq_in_judge`: the judge and the SQL give that value wherever the two stand, by the texts or by the edge as
  it is beside the turned stamp; `turn_is_orNil`: the turn fails for no text. `count_over_eq`, `count_over_ne`: in the
  `where` of a count, in an `all` with any other conditions. `a_create_is_counted`: on the record that a create leaves, the
  count over `$record.created_by` is the one over `$actor.id`, whoever asks. `no_stamp_no_count`: one record tested with no
  stamp, or an empty edge, leaves no count: a deny row fires, an allow row is closed.
* What the save takes more (`only_this_is_new`, and over the save that took the lists alone `only_one_is_new`), what each
  new atom answers (`new_answers`, `one_answers`), and that a whole condition taken before, its inputs with it, is taken and
  answers as it did (`old_answers_stay`, for any save of before that takes no new atom; `took_before_answers_stay`, for the
  kinds that z0 took, `save_cases`; `lists_answers_stay`, for those and the lists; witnesses `whole_condition_witness`,
  `whole_condition_eq_witness`).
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
  stamp makes a count not computable, and is not there in a list); `lower_everywhere_changes`;
  `nil_id_in_the_judge_lies`. Witnesses `stamp_witness`, `stamp_judge_met`,
  `one_yes_of_the_group`.
* Of a stamp and one reference: `list_misses_a_create` (a list read from the store has no record that is being created: the
  count is 0 and the deny row quiet); `stamp_as_written_misses`; `name_as_null_refuses`; `no_stamp_as_nil_quiets`;
  `empty_one_dropped_quiets`; `nil_edge_lies`; `other_form_lies` (the cast asked for nothing, or `pg_input_is_valid`).
  Witnesses `eq_witness`, `made_by_story`, `create_met`, `ne_counts_the_others`.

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
* A stamp against ids (each a test): the ids are cast to text (`user_id::text`, which PostgreSQL writes in lower case) and
  the stamp is read by `lower`; the judge reads it in lower case too. Beside a column of ids, which then stays as it is for
  its index, the stamp of `eq` and `ne` is turned (`turn`): NULL for none, `lower(s)::uuid` where `lower(s)` has the form
  8-4-4-4-12, else the nil id, in ONE `CASE` that asks that form itself, and not what PostgreSQL would take. A list of
  stamps that was asked before is turned too, each text by Go, and sent back as `uuid` parameters; a stamp becomes a `uuid`
  nowhere else. Both, the turned stamp and that list, have the nil id in the place of a text that is no id, which keeps its
  place; so the column beside either must never hold the nil id (`Real`): it is an edge with a foreign key, or an `id`, and
  no record may be given the nil id as its own. Without that a name would be equal to it (`nil_edge_lies`). An id is
  8-4-4-4-12 digits (`isId`), and not the other forms that PostgreSQL reads as a `uuid`; `lower` in the locale of the
  database makes `a` to `f` of `A` to `F` and of nothing else; a stamp is read so in the new atoms alone, and as it is
  everywhere else (`$actor.id`, `$actor.via`, a text); a list that a caller gives in the place of an input is known to be of
  stamps, or of ids, as that input is.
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

/-- A way `ρ` to read a stamp before it is compared, as an equal text, with the ids of `P`: it gives the id where the stamp names
it, and none of `P` where it does not. -/
def Reads (P : Txt → Prop) (ρ : Txt → Txt) : Prop := ∀ x u, P u → (ρ x = u ↔ canon x = some u)

theorem Reads.mono {P Q : Txt → Prop} {ρ : Txt → Txt} (h : Reads P ρ) (hq : ∀ u, Q u → P u) : Reads Q ρ :=
  fun x u hu => h x u (hq u hu)

/-- The stamp as Go reads `$actor.id` against an edge: its id, or the nil id. Right against the ids of records alone. -/
def orNil (x : Txt) : Txt := (canon x).getD nilId

/-- Lower case is right against EVERY id, the nil id too, which a body or a caller's list may hold. -/
theorem reads_low : Reads (isId · = true) low := by
  intro x u hu
  unfold canon
  split_ifs with h
  · simp
  · simp only [reduceCtorEq, iff_false]
    rintro rfl; exact h hu

/-- `lower` of PostgreSQL, in any locale: all that is asked of it is that it is Go's where one of the two gives an id (`A` to
`F` become `a` to `f`, and no other letter becomes one of them). -/
theorem reads_of_lower {lower : Txt → Txt} (h : ∀ x, isId (lower x) = true ∨ isId (low x) = true → lower x = low x) :
    Reads (isId · = true) lower := by
  intro x u hu
  rw [← reads_low x u hu]
  constructor
  · rintro rfl; exact (h x (.inl hu)).symm
  · intro e; rw [h x (.inr (by rw [e]; exact hu)), e]

theorem reads_orNil : Reads Real orNil := by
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
theorem stampIn_read {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (s : Option Txt) {L : Option (List Txt)}
    (hL : ∀ l, L = some l → ∀ u ∈ l, P u) : inBy (fun x u => decide (ρ x = u)) s L = stampIn s L :=
  inBy_congr fun x _ l hl u hu => by simp [hρ x u (hL l hl u hu)]

/-- And `refIn`, the stamps of the list read so, EACH of them: a text that is no id keeps its place in the list. -/
theorem refIn_read {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) {u : Option Txt} (hu : ∀ v, u = some v → P v)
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

/-- `Cond3`'s `e in $input.i`, of texts. -/
lemma inL_texts (hc : Function.Injective code) (env : Env) (db : DB F R) (o r : Cond3.Rec F) (e : Ex F R) (i : ℕ)
    (a : Option Txt) (L : Option (List Txt)) (ha : (evE env db o r e).join = a.map code)
    (hL : env.getL i = L.map (·.map code)) :
    evC env db o r (.inL e i) = inBy (fun x u => decide (x = u)) a L := by
  rw [inL_spec, hL]
  rcases L with _ | l
  · rfl
  rcases a with _ | x
  · rcases l with _ | ⟨b, l⟩ <;> simp only [ha, Option.map_none, Option.map_some, Option.bind_some, inBy,
      List.map_nil, List.map_cons, List.isEmpty_nil, List.isEmpty_cons, ite_true, reduceCtorEq, ite_false, Bool.false_eq_true]
  · simp only [ha, Option.map_some, Option.bind_some, inBy, Option.some.injEq]
    refine Bool.eq_iff_iff.2 ?_
    simp only [decide_eq_true_iff, List.any_eq_true, List.mem_map]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, (hc e).symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, by rw [e]⟩⟩

/-- The value of an atom in the judge and in the SQL that `Cond3` compiles for it. -/
def Both (env : Env) (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (c : Cond F R) (v : Option Bool) : Prop :=
  evC env db o r c = v ∧ sql3 db o r (compile senv c) = v

/-- **stamp_in_judge.** `stamp in people` and `not_in`, judged with the stamp read by any `ρ`, and the SQL that `Cond3` compiles
for it, `CASE WHEN <the list can be computed> THEN <the stamp read by ρ> IN (SELECT <the id as a text>) END`: both are `stampIn`,
in all three values. `e` is where the stamp stands: a column, a field of the record judged (`outer`), a value of the request.
The reads of Go and of PostgreSQL need not be one function: use this once for each. -/
theorem stamp_in_judge (hc : Function.Injective code) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (env : Env)
    (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (e : Ex F R) (i : ℕ) (s : Option Txt)
    (L : Option (List Txt)) (hs : (evE env db o r e).join = (s.map ρ).map code) (hL : env.getL i = L.map (·.map code))
    (hr : ∀ l, L = some l → ∀ u ∈ l, P u) :
    Both env senv db o r (.inL e i) (stampIn s L) ∧ Both env senv db o r (.notInL e i) (knot (stampIn s L)) := by
  have h1 : evC env db o r (.inL e i) = stampIn s L := by
    rw [inL_texts hc env db o r e i _ L hs hL, ← stampIn_read hρ s hr]
    rcases L with _ | l
    · rfl
    · rcases s with _ | x <;> rfl
  have h2 : evC env db o r (.notInL e i) = knot (stampIn s L) := by rw [notInL_spec, h1]; rfl
  exact ⟨⟨h1, (compile_faithful db o env senv hA _ r).trans h1⟩, h2, (compile_faithful db o env senv hA _ r).trans h2⟩

/-- **ref_in_judge.** `edge in stamps`, each member of the list read by any `ρ`: `user_id::text IN (SELECT lower(created_by))`. -/
theorem ref_in_judge (hc : Function.Injective code) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (env : Env)
    (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (e : Ex F R) (i : ℕ) (u : Option Txt)
    (S : Option (List Txt)) (hu : (evE env db o r e).join = u.map code)
    (hS : env.getL i = (S.map (·.map ρ)).map (·.map code)) (hr : ∀ v, u = some v → P v) :
    Both env senv db o r (.inL e i) (refIn u S) ∧ Both env senv db o r (.notInL e i) (knot (refIn u S)) := by
  have h1 : evC env db o r (.inL e i) = refIn u S := by
    rw [inL_texts hc env db o r e i u _ hu hS, refIn_read hρ hr]
  have h2 : evC env db o r (.notInL e i) = knot (refIn u S) := by rw [notInL_spec, h1]; rfl
  exact ⟨⟨h1, (compile_faithful db o env senv hA _ r).trans h1⟩, h2, (compile_faithful db o env senv hA _ r).trans h2⟩

/-- **given_list_same.** A list WRITTEN OUT in the atom, `e IN ($1, …)`: one that was asked before the statement, or one that a
caller gives in the place of the input. Read as the input is (the stamps by `ρ`, the ids as they are) it answers as the input:
whatever the input's atom is worth, here `v`, the atom of the written list is worth too, for `in` and for `not_in`. -/
theorem given_list_same (env : Env) (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv)
    (e : Ex F R) (i : ℕ) (l : List Txt) (hL : env.getL i = (some l).map (·.map code)) (v : Option Bool)
    (h : Both env senv db o r (.inL e i) v) :
    Both env senv db o r (viaIn e (l.map code)) v ∧ Both env senv db o r (viaNotIn e (l.map code)) (knot v) := by
  have hi : env.getS i = .many (some (l.map code)) := by
    unfold Env.getL at hL
    rcases hs : env.getS i with w | w
    · rw [hs] at hL; simp [Slot.lst] at hL
    · rw [hs] at hL; simp only [Slot.lst, Option.map_some] at hL; rw [hL]
  obtain ⟨h1, h2⟩ := via_slot_agrees env db o r e i _ hi
  have h3 : evC env db o r (viaIn e (l.map code)) = v := h1.symm.trans h.1
  have h4 : evC env db o r (viaNotIn e (l.map code)) = knot v := by rw [← h2, notInL_spec, h.1]; rfl
  exact ⟨⟨h3, (compile_faithful db o env senv hA _ r).trans h3⟩, h4, (compile_faithful db o env senv hA _ r).trans h4⟩

/-- The hypotheses of `stamp_in_judge` (and of `ref_in_judge`, read the other way) are met: the stamp in capitals of a person in the
list, TRUE. -/
theorem stamp_judge_met : ∃ (code : Txt → ℚ) (env : Env) (senv : SEnv Unit Unit) (db : DB Unit Unit) (r : Cond3.Rec Unit)
    (s : Txt) (l : List Txt), Function.Injective code ∧ Agree db r env senv ∧ r.v () = ((some s).map low).map code ∧
      env.getL 0 = (some l).map (·.map code) ∧ (∀ u ∈ l, isId u = true) ∧ low s ≠ s ∧ stampIn (some s) (some l) = some true := by
  obtain ⟨code, hc⟩ := code_exists
  let s := "6B1A0F0E-0000-4000-8000-00000000000A".toList
  let r : Cond3.Rec Unit := ⟨fun _ => some (code (low s)), fun _ => some [code (low s)]⟩
  have hA := in_agree (fun _ => []) r [] ([] : SEnv Unit Unit) (agree_nil _ r) (.req ())
  refine ⟨code, _, _, _, r, s, [low s], hc, agree_snoc _ r [] [] (agree_nil _ r) _ _ hA, rfl, rfl, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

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

/-- Control (`orNil` in the judge, which on a create reads the ids of the body as they were sent): the nil id is then among the
stamps that are no ids. In lower case it is not. -/
theorem nil_id_in_the_judge_lies :
    let read (ρ : Txt → Txt) := inBy (fun u v => decide (u = v)) (some nilId) (some ([outsider].map ρ))
    read orNil = some true ∧ read low = some false ∧ refIn (some nilId) (some [outsider]) = some false := by
  decide +kernel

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

/-! ### `eq` and `ne`: the list of one

`user_id eq {"ref": "$record.created_by"}`, either way round, in a row and in the `where` of a count: "the warnings of the one who made
this invoice". A list for it would be read from the store, where a record that is being created is not yet. -/

/-- `stamp eq edge`, either way round: the stamp names the record of the edge. NULL where one of the two is empty; `ne` is its `knot`. -/
def eqId (s u : Option Txt) : Option Bool := s.bind fun x => u.map fun v => decide (canon x = some v)

/-- **eqId_spec.** NULL: no stamp, or an empty edge. Else TRUE where the stamp names the record of the edge, and a name that is no id is
known to be nobody: `eq` is FALSE, `ne` TRUE. -/
theorem eqId_spec (s u : Option Txt) :
    (eqId s u = some true ↔ ∃ x v, s = some x ∧ u = some v ∧ canon x = some v) ∧ (eqId s u = none ↔ s = none ∨ u = none) ∧
      (∀ x v, s = some x → u = some v → canon x = none → eqId s u = some false ∧ knot (eqId s u) = some true) := by
  rcases s with _ | x <;> rcases u with _ | v <;> simp +contextual [eqId, knot]

/-- **eq_is_in_one.** The atom is `in` over the list of one, either way round. A side that is empty makes a list that is not computed
(`Option.map`), and never the empty one, in which an empty left would be FALSE (`empty_one_dropped_quiets`). -/
theorem eq_is_in_one (s u : Option Txt) : eqId s u = stampIn s (u.map ([·])) ∧ eqId s u = refIn u (s.map ([·])) := by
  rcases s with _ | x <;> rcases u with _ | v <;> simp [eqId, stampIn, refIn, inBy]

/-- **ne_is_not_in_one.** In the judge `eq` and `ne` are `in` and `not_in` of a list written out with that one member, a NULL too, and
`ne` is the negation of `eq`, NULL kept. -/
theorem ne_is_not_in_one {F R : Type} (env : Env) (db : DB F R) (o r : Cond3.Rec F) (a b : Ex F R) :
    evC env db o r (.cmp .eq a b) = evC env db o r (.isIn a [b]) ∧ evC env db o r (.cmp .ne a b) = evC env db o r (.notIn a [b]) ∧
      evC env db o r (.cmp .ne a b) = knot (evC env db o r (.cmp .eq a b)) := by
  simp only [evC, evEs, List.map_cons, List.map_nil, anyK, allK, List.foldr_cons, List.foldr_nil]
  rcases (evE env db o r a).join with _ | x <;> rcases (evE env db o r b).join with _ | y
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases h : x == y <;> simp [cmpV, Cmp.test, bne, h, kOr, kAnd, knot]

/-- The comparison with the stamp read by `ρ`. -/
def eqBy (ρ : Txt → Txt) (s u : Option Txt) : Option Bool := s.bind fun x => u.map fun v => decide (ρ x = v)

theorem eqBy_read {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (s : Option Txt) {u : Option Txt}
    (hu : ∀ v, u = some v → P v) : eqBy ρ s u = eqId s u := by
  rcases s with _ | x <;> rcases u with _ | v <;> simp [eqBy, eqId]
  exact hρ x v (hu v rfl)

/-- **eq_in_judge.** `eq` and `ne`, the two sides in either order, in the judge and in the SQL that `Cond3` compiles: `eqId` and its
negation, in all three values. `a` is where the stamp stands and `b` the edge: a column of the record tested, a field of the record
judged (`outer`), a value of the request. Both forms of the SQL are instances: the texts, `lower(created_by) = user_id::text`
(`reads_of_lower`, against every id), and the edge as it stands beside the turned stamp (`turn_is_orNil`, `reads_orNil`, against the ids
of records). The judge and the SQL need not read by one function: use this once for each. -/
theorem eq_in_judge (hc : Function.Injective code) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (env : Env)
    (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (a b : Ex F R) (s u : Option Txt)
    (hs : (evE env db o r a).join = (s.map ρ).map code) (hu : (evE env db o r b).join = u.map code) (hr : ∀ v, u = some v → P v) :
    (Both env senv db o r (.cmp .eq a b) (eqId s u) ∧ Both env senv db o r (.cmp .eq b a) (eqId s u)) ∧
      Both env senv db o r (.cmp .ne a b) (knot (eqId s u)) ∧ Both env senv db o r (.cmp .ne b a) (knot (eqId s u)) := by
  have h1 : evC env db o r (.cmp .eq a b) = eqId s u := by
    rw [← eqBy_read hρ s hr]
    rcases s with _ | x <;> rcases u with _ | v <;> simp [evC, hs, hu, cmpV, Cmp.test, eqBy, hc.eq_iff, beq_eq_decide]
  have h2 : evC env db o r (.cmp .eq b a) = eqId s u := by
    rw [← h1]; simp only [evC]
    rcases (evE env db o r a).join with _ | x <;> rcases (evE env db o r b).join with _ | y <;>
      simp [cmpV, Cmp.test, Bool.beq_comm]
  have both : ∀ {c v}, evC env db o r c = v → Both env senv db o r c v :=
    fun h => ⟨h, (compile_faithful db o env senv hA _ r).trans h⟩
  exact ⟨⟨both h1, both h2⟩, both ((ne_is_not_in_one env db o r a b).2.2.trans (by rw [h1])),
    both ((ne_is_not_in_one env db o r b a).2.2.trans (by rw [h2]))⟩

/-- The stamp turned into an id, so that an index of the edge serves:
`CASE WHEN s IS NULL THEN NULL WHEN <form of lower(s)> THEN lower(s)::uuid ELSE <the nil id> END`. `cast` is PostgreSQL's cast, `none` for
a text that it takes for no id; the outer `none` of the whole is a statement that fails. -/
def turn (lower : Txt → Txt) (form : Txt → Bool) (cast : Txt → Option Txt) : Option Txt → Option (Option Txt)
  | none => some none
  | some x => if form (lower x) then (cast (lower x)).map some else some (some nilId)

/-- **turn_is_orNil.** With the form 8-4-4-4-12 asked first the statement fails for no text, and the turned stamp is `orNil`, NULL where
there is none. Asked of the cast: an id in lower case is itself. Of `lower`: what `reads_of_lower` asks. -/
theorem turn_is_orNil {lower : Txt → Txt} {cast : Txt → Option Txt}
    (hl : ∀ x, isId (lower x) = true ∨ isId (low x) = true → lower x = low x) (hc : ∀ x, isId x = true → cast x = some x)
    (s : Option Txt) : turn lower isId cast s = some (s.map orNil) := by
  rcases s with _ | x
  · rfl
  by_cases h : isId (low x) = true
  · simp [turn, hl x (.inr h), h, hc _ h, orNil, canon]
  · have h' : isId (lower x) ≠ true := fun e => h (hl x (.inl e) ▸ e)
    simp [turn, h', orNil, canon, h]

/-! #### In a count -/

/-- A count, from what its `where` says of each record: it cannot be computed where one is NULL. -/
def countOf (bs : List (Option Bool)) : Option (Option ℚ) :=
  if bs.all Option.isSome then some (some (bs.countP (· == some true) : ℕ)) else none

theorem countOf_none_iff (bs : List (Option Bool)) : countOf bs = none ↔ none ∈ bs := by
  unfold countOf
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; intro hn; simpa using List.all_eq_true.1 h _ hn
  · simp only [true_iff]; simpa using h

/-- The value of an expression in the judge and in the SQL that `Cond3` compiles for it, which says whether it can be computed too. -/
def BothE (env : Env) (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (e : Ex F R) (v : Option (Option ℚ)) : Prop :=
  evE env db o r e = v ∧ sqlE db o r (compileE divS senv e) = v.join ∧ sql3 db o r (okS divS senv e) = some v.isSome

theorem count_where (env : Env) (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (res : R) (f : F)
    (w : Cond F R) (B : Cond3.Rec F → Option Bool) (h : ∀ x ∈ db res, evC env db o x w = B x) :
    BothE env senv db o r (.ag .count res f w) (countOf ((db res).map B)) := by
  have h1 : evE env db o r (.ag .count res f w) = countOf ((db res).map B) := by
    have ha : ((db res).all fun x => (evC env db o x w).isSome) = ((db res).map B).all Option.isSome := by
      rw [List.all_map]
      exact Bool.eq_iff_iff.2 (by simp only [List.all_eq_true]; exact forall₂_congr fun x hx => by simp [h x hx])
    have hf : ((db res).filter fun x => evC env db o x w = some true).length = ((db res).map B).countP (· == some true) := by
      rw [List.countP_map, ← List.countP_eq_length_filter]
      exact List.countP_congr fun x hx => by simp [h x hx]
    simp only [evE, ha, aggV, List.length_map, hf, countOf]
  exact ⟨h1, (compileE_faithful db o env senv hA _ r).trans (by rw [h1]), (okS_faithful db o env senv hA _ r).trans (by rw [h1])⟩

/-- The answers of a `where` with the new atom in it and any other conditions `cs` beside it. -/
def whereId (env : Env) (db : DB F R) (o : Cond3.Rec F) (cs : List (Cond F R)) (S U : Cond3.Rec F → Option Txt) (x : Cond3.Rec F) :
    Option Bool := kAnd (eqId (S x) (U x)) (evC env db o x (.all cs))

/-- The same with `ne` in its place. -/
def whereNe (env : Env) (db : DB F R) (o : Cond3.Rec F) (cs : List (Cond F R)) (S U : Cond3.Rec F → Option Txt) (x : Cond3.Rec F) :
    Option Bool := kAnd (knot (eqId (S x) (U x))) (evC env db o x (.all cs))

/-- **count_over_eq.** A count whose `where` is an `all` with the atom at its head, in either order, and any others `cs` after it (under
an `any` or a `not`: `count_where` with `eq_in_judge`). `S x` is the stamp and `U x` the edge where
the record `x` is tested: one of `x`, one of the record judged, or both of `x`. -/
theorem count_over_eq (hc : Function.Injective code) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (env : Env)
    (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (res : R) (f : F) (a b : Ex F R)
    (cs : List (Cond F R)) (S U : Cond3.Rec F → Option Txt)
    (hs : ∀ x ∈ db res, (evE env db o x a).join = ((S x).map ρ).map code)
    (hu : ∀ x ∈ db res, (evE env db o x b).join = (U x).map code) (hr : ∀ x ∈ db res, ∀ v, U x = some v → P v) :
    BothE env senv db o r (.ag .count res f (.all (.cmp .eq a b :: cs))) (countOf ((db res).map (whereId env db o cs S U))) ∧
      BothE env senv db o r (.ag .count res f (.all (.cmp .eq b a :: cs))) (countOf ((db res).map (whereId env db o cs S U))) := by
  have h := fun x hx => eq_in_judge hc hρ env senv db o x hA a b (S x) (U x) (hs x hx) (hu x hx) (hr x hx)
  constructor <;> refine count_where env senv db o r hA res f _ _ fun x hx => ?_
  · rw [whereId, ← (h x hx).1.1.1]; rfl
  · rw [whereId, ← (h x hx).1.2.1]; rfl

/-- **count_over_ne.** And with `ne`: "the warnings of anybody but the maker". It is no matter of the count over `eq`
(`ne_counts_the_others`). -/
theorem count_over_ne (hc : Function.Injective code) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (env : Env)
    (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (res : R) (f : F) (a b : Ex F R)
    (cs : List (Cond F R)) (S U : Cond3.Rec F → Option Txt)
    (hs : ∀ x ∈ db res, (evE env db o x a).join = ((S x).map ρ).map code)
    (hu : ∀ x ∈ db res, (evE env db o x b).join = (U x).map code) (hr : ∀ x ∈ db res, ∀ v, U x = some v → P v) :
    BothE env senv db o r (.ag .count res f (.all (.cmp .ne a b :: cs))) (countOf ((db res).map (whereNe env db o cs S U))) ∧
      BothE env senv db o r (.ag .count res f (.all (.cmp .ne b a :: cs))) (countOf ((db res).map (whereNe env db o cs S U))) := by
  have h := fun x hx => eq_in_judge hc hρ env senv db o x hA a b (S x) (U x) (hs x hx) (hu x hx) (hr x hx)
  constructor <;> refine count_where env senv db o r hA res f _ _ fun x hx => ?_
  · rw [whereNe, ← (h x hx).2.1.1]; rfl
  · rw [whereNe, ← (h x hx).2.2.1]; rfl

/-- **no_stamp_no_count.** Of a count over `eq` and of one over `ne`. One record tested with no stamp beside it, its own or that of the
record judged, or with an empty edge, and not ruled out by the other conditions: the count cannot be computed, and no comparison with it
is known. A deny row on it fires and an allow row on it is closed. -/
theorem no_stamp_no_count (env : Env) (senv : SEnv F R) (db : DB F R) (o r : Cond3.Rec F) (hA : Agree db o env senv) (e : Ex F R)
    (res : R) (cs : List (Cond F R)) (S U : Cond3.Rec F → Option Txt)
    (he : BothE env senv db o r e (countOf ((db res).map (whereId env db o cs S U))) ∨
      BothE env senv db o r e (countOf ((db res).map (whereNe env db o cs S U)))) {x : Cond3.Rec F} (hx : x ∈ db res)
    (hn : S x = none ∨ U x = none) (ho : evC env db o x (.all cs) ≠ some false) :
    evE env db o r e = none ∧ ∀ (c : Cmp) (l : Ex F R), ∀ t ∈ [Cond.cmp c l e, Cond.cmp c e l],
      Both env senv db o r t none ∧ fires (sql3 db o r (compile senv t)) ∧ ¬ admits (sql3 db o r (compile senv t)) := by
  have h0 : evE env db o r e = none := by
    have hk : kAnd none (evC env db o x (.all cs)) = none := by
      rcases h : evC env db o x (.all cs) with _ | _ | _
      · rfl
      · exact absurd h ho
      · rfl
    have hq := ((eqId_spec (S x) (U x)).2.1).2 hn
    rcases he with he | he <;> rw [he.1, countOf_none_iff, List.mem_map]
    · exact ⟨x, hx, by rw [whereId, hq, hk]⟩
    · exact ⟨x, hx, by rw [whereNe, hq]; exact hk⟩
  refine ⟨h0, fun c l t ht => ?_⟩
  have hv : evC env db o r t = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp only [evC, h0]; rcases (evE env db o r l).join with _ | _ <;> rfl
    · simp only [evC, h0]; rfl
  have hq := (compile_faithful db o env senv hA t r).trans hv
  exact ⟨⟨hv, hq⟩, by simp [hq, fires], by simp [hq, admits]⟩

/-- The record that a write by `a` leaves: the stamp that it sets, the field `h`, is who asks, whatever the body `b` says. -/
def madeBy [DecidableEq F] (code : Txt → ℚ) (ρ : Txt → Txt) (h : F) (a : Option Txt) (b : Cond3.Rec F) : Cond3.Rec F :=
  ⟨fun f => if f = h then (a.map ρ).map code else b.v f, b.s⟩

/-- A value of the request, put into the condition as a literal or a NULL. -/
def bound (v : Option ℚ) : Ex F R := v.elim .null .lit

/-- **a_create_is_counted.** A create is judged on the record as it will be, which is not in the store. The count over
`edge eq $record.created_by` is then the count over `edge eq $actor.id`, whoever asks: one with an id, a name that is none (both count
nobody's), and nobody (both are NULL beside each record). `$actor.id` may be read by another function `ρ'` (`orNil`). With `ne` the
same, by `count_over_ne`. `h` is any stamp that the write sets to who asks: `updated_by` too, on a create and on the record that an update
LEAVES; of the record that an update finds, where `updated_by` is who wrote last, nothing is said here. -/
theorem a_create_is_counted [DecidableEq F] (hc : Function.Injective code) {P : Txt → Prop} {ρ ρ' : Txt → Txt} (hρ : Reads P ρ)
    (hρ' : Reads P ρ') (env : Env) (senv : SEnv F R) (db : DB F R) (h : F) (a : Option Txt) (b r : Cond3.Rec F)
    (hA : Agree db (madeBy code ρ h a b) env senv) (res : R) (f g : F) (cs : List (Cond F R)) (U : Cond3.Rec F → Option Txt)
    (hu : ∀ x ∈ db res, x.v g = (U x).map code) (hr : ∀ x ∈ db res, ∀ v, U x = some v → P v) :
    let o := madeBy code ρ h a b
    let n := countOf ((db res).map (whereId env db o cs (fun _ => a) U))
    BothE env senv db o r (.ag .count res f (.all (.cmp .eq (.col g) (.outer h) :: cs))) n ∧
      BothE env senv db o r (.ag .count res f (.all (.cmp .eq (.col g) (bound ((a.map ρ').map code)) :: cs))) n := by
  intro o n
  refine ⟨(count_over_eq hc hρ env senv db o r hA res f (.outer h) (.col g) cs _ U (fun x _ => ?_) hu hr).2,
    (count_over_eq hc hρ' env senv db o r hA res f (bound ((a.map ρ').map code)) (.col g) cs _ U (fun x _ => ?_) hu hr).2⟩
  · simp [evE, o, madeBy]
  · rcases a with _ | a <;> simp [bound, evE]

inductive WF | id | user | who
  deriving DecidableEq
inductive WR | warnings | invoices
  deriving DecidableEq

def invoice (i : ℚ) (who : Option ℚ) : Cond3.Rec WF := ⟨fun | .id => some i | .who => who | .user => none, fun _ => none⟩
def warned (us : List (Option ℚ)) (invoices : List (Cond3.Rec WF)) : DB WF WR
  | .warnings => us.map fun u => ⟨fun | .user => u | .id => some 1 | .who => none, fun _ => none⟩
  | .invoices => invoices

/-- Deny: whoever made this invoice has more than 3 warnings. -/
def byMaker : Table WF WR :=
  perm [.one (.ag .count .warnings .id (.all [.cmp .eq (.col .user) (.outer .who)]))]
    [(true, .all []), (false, .cmp .lt (.lit 3) (.inp 0))]

/-- The same by way of a list: `makers` are the `created_by` of the invoices whose id is that of this one. -/
def listIns : List (Inp WF WR) :=
  [.vals .invoices .who (.cmp .eq (.col .id) (.outer .id)), .one (.ag .count .warnings .id (.all [.inL (.col .user) 0]))]
def byList : Table WF WR :=
  perm listIns [(true, .all []), (false, .cmp .lt (.lit 3) (.inp 1))]

def lets (T : Table WF WR) (db : DB WF WR) (r : Cond3.Rec WF) : Prop :=
  Cond3.admits T db r ∧ (sqlRows (tableIs T allow) db [r]).length = 1
def shuts (T : Table WF WR) (db : DB WF WR) (r : Cond3.Rec WF) : Prop :=
  ¬ Cond3.admits T db r ∧ (sqlRows (tableIs T allow) db [r]).length = 0

/-- **made_by_story** (witness). 1 has four warnings and 2 three; 0 is the read of a name that is no id. A get and a list say the same: 1
is refused, 2 and the name pass. An invoice that nobody made is refused where there is a warning, and passes where there is none. One
warning of nobody refuses 2 as well. -/
theorem made_by_story :
    let us := [some 1, some 1, some 2, some 1, some 2, some 1, some 2]
    shuts byMaker (warned us []) (invoice 7 (some 1)) ∧ lets byMaker (warned us []) (invoice 7 (some 2)) ∧
      lets byMaker (warned us []) (invoice 7 (some 0)) ∧ shuts byMaker (warned us []) (invoice 7 none) ∧
      lets byMaker (warned [] []) (invoice 7 none) ∧ shuts byMaker (warned (none :: us) []) (invoice 7 (some 2)) := by
  unfold lets shuts
  decide +kernel

/-- **list_misses_a_create** (control). The list is read from the store. Once the invoice is there the two rows answer alike; while it is
being created the list is empty, the count is 0, and the row that refuses is quiet: 1, with four warnings, makes an invoice. -/
theorem list_misses_a_create :
    let us := [some 1, some 1, some 1, some 1]
    let inv := invoice 7 (some 1)
    shuts byMaker (warned us [inv]) inv ∧ shuts byList (warned us [inv]) inv ∧ shuts byMaker (warned us []) inv ∧
      lets byList (warned us []) inv ∧ (envOf listIns (warned us []) inv).get 1 = some (some 0) := by
  unfold lets shuts
  decide +kernel

/-- The hypotheses of `a_create_is_counted` (and so of `count_over_eq`) are met, with two reads that are not one function: Ana, whose
issuer writes her id in capitals, has two warnings and Bob one, and the invoice that she is making counts 2, as `$actor.id` does. -/
theorem create_met : ∃ code : Txt → ℚ, Function.Injective code ∧
    let db : DB WF WR := warned [some (code ana), some (code bob), some (code ana)] []
    let o := madeBy code low .who (some anaCapital) (invoice 7 none)
    let count := fun e : Ex WF WR => Ex.ag .count .warnings .id (.all [.cmp .eq (.col .user) e])
    BothE [] [] db o o (count (.outer .who)) (some (some 2)) ∧
      BothE [] [] db o o (count (bound (((some anaCapital).map orNil).map code))) (some (some 2)) := by
  obtain ⟨code, hc⟩ := code_exists
  refine ⟨code, hc, ?_⟩
  intro db o count
  have hab : code bob ≠ code ana := fun e => absurd (hc e) (by decide +kernel)
  let U : Cond3.Rec WF → Option Txt := fun x => (x.v .user).map fun q => if q = code ana then ana else bob
  have hn : countOf ((db .warnings).map (whereId [] db o [] (fun _ => some anaCapital) U)) = some (some 2) := by
    have h1 : eqId (some anaCapital) (some ana) = some true := by decide +kernel
    have h2 : eqId (some anaCapital) (some bob) = some false := by decide +kernel
    simp [db, warned, whereId, U, hab, h1, h2, evC, evL, allK, kAnd, countOf]
  have key := a_create_is_counted hc (reads_low.mono (Q := Real) fun _ h => h.1) reads_orNil [] [] db .who (some anaCapital)
    (invoice 7 none) o (agree_nil _ _) .warnings .id .user [] U (by simp [db, warned, U, hab])
    (by simp [db, warned, U, hab, stamp_witness.1, stamp_witness.2.1])
  simp only at key
  rw [show madeBy code low WF.who (some anaCapital) (invoice 7 none) = o from rfl, hn] at key
  exact key

/-! #### Witness and controls of the atom -/

/-- Each value is reached, in every form, and a name is `ne` everybody. -/
theorem eq_witness :
    eqId (some anaCapital) (some ana) = some true ∧ eqId (some bob) (some ana) = some false ∧
      eqId (some outsider) (some ana) = some false ∧ eqId none (some ana) = none ∧ eqId (some ana) none = none ∧
      admits (knot (eqId (some outsider) (some ana))) ∧
      ∀ s ∈ [some anaCapital, some bob, some outsider, none], eqBy low s (some ana) = eqId s (some ana) ∧
        eqBy orNil s (some ana) = eqId s (some ana) := by
  unfold admits
  decide +kernel

/-- Witness: over Bob, Ana, Bob and the stamp of Ana, `eq` counts one and `ne` two; over Bob alone none and one. With no stamp neither can
be counted. -/
theorem ne_counts_the_others :
    let eq (s : Option Txt) (us : List Txt) := countOf (us.map fun u => eqId s (some u))
    let ne (s : Option Txt) (us : List Txt) := countOf (us.map fun u => knot (eqId s (some u)))
    eq (some anaCapital) [bob, ana, bob] = some (some 1) ∧ ne (some anaCapital) [bob, ana, bob] = some (some 2) ∧
      eq (some ana) [bob] = some (some 0) ∧ ne (some ana) [bob] = some (some 1) ∧ eq none [bob] = none ∧ ne none [bob] = none := by
  decide +kernel

/-- Control (the stamp as it is written): a deny row on `eq` is quiet for Ana, whose issuer writes her id in capitals, and she has no
warning counted. -/
theorem stamp_as_written_misses :
    fires (eqId (some anaCapital) (some ana)) ∧ ¬ fires (eqBy id (some anaCapital) (some ana)) ∧
      countOf ([ana].map fun u => eqId (some anaCapital) (some u)) = some (some 1) ∧
      countOf ([ana].map fun u => eqBy id (some anaCapital) (some u)) = some (some 0) := by
  unfold fires
  decide +kernel

/-- Control (a name that is no id is read as NULL, in place of the nil id): `ne` is then unknown and not TRUE, a deny row on `eq` fires
for whoever has a name, and no count beside one can be computed, where it is 0. -/
theorem name_as_null_refuses :
    let read (s : Option Txt) := eqBy id (s.bind canon)
    eqId (some outsider) (some ana) = some false ∧ read (some outsider) (some ana) = none ∧
      (¬ fires (eqId (some outsider) (some ana)) ∧ fires (read (some outsider) (some ana))) ∧
      (admits (knot (eqId (some outsider) (some ana))) ∧ ¬ admits (knot (read (some outsider) (some ana)))) ∧
      countOf ([ana].map fun u => eqId (some outsider) (some u)) = some (some 0) ∧
      countOf ([ana].map fun u => read (some outsider) (some u)) = none := by
  unfold fires admits
  decide +kernel

/-- Control (no stamp is read as the nil id too, `coalesce`): FALSE where it is unknown. The deny row is quiet, and the count is 0. -/
theorem no_stamp_as_nil_quiets :
    let read (s : Option Txt) := eqBy id (some (s.elim nilId orNil))
    (fires (eqId none (some ana)) ∧ ¬ fires (read none (some ana))) ∧
      (¬ admits (knot (eqId none (some ana))) ∧ admits (knot (read none (some ana)))) ∧
      countOf ([ana].map fun u => eqId none (some u)) = none ∧
      countOf ([ana].map fun u => read none (some u)) = some (some 0) := by
  unfold fires admits
  decide +kernel

/-- Control (an edge that holds the nil id, which `Real` forbids): beside the turned stamp a name is equal to it, and is counted. -/
theorem nil_edge_lies :
    eqId (some outsider) (some nilId) = some false ∧ eqBy orNil (some outsider) (some nilId) = some true ∧
      countOf ([nilId].map fun u => eqBy orNil (some outsider) (some u)) = some (some 1) := by
  decide +kernel

/-- Control (the one member is left out where it is empty, as a list of an input leaves it out): the list is then the empty one, and
`in` is FALSE, for an empty edge as for any other. -/
theorem empty_one_dropped_quiets (u : Option Txt) :
    fires (eqId none u) ∧ refIn u (some ((none : Option Txt).toList)) = some false ∧
      ¬ fires (refIn u (some ((none : Option Txt).toList))) := by
  rcases u with _ | u <;> simp [eqId, refIn, inBy, fires]

def braced : Txt := '{' :: ana ++ ['}']

/-- Control (another question before the cast). Asked nothing, a name fails the statement. Asked whether PostgreSQL would take the text
(`pg_input_is_valid(s, 'uuid')`), an id in braces is cast to Ana's: TRUE, where the judge reads no id in it. -/
theorem other_form_lies (lower : Txt → Txt) (cast : Txt → Option Txt) (h1 : lower outsider = outsider) (h2 : lower braced = braced)
    (hn : cast outsider = none) (hb : cast braced = some ana) :
    turn lower (fun _ => true) cast (some outsider) = none ∧
      (turn lower (fun x => (cast x).isSome) cast (some braced)).map (fun t => eqBy id t (some ana)) = some (some true) ∧
      eqId (some braced) (some ana) = some false := by
  refine ⟨by simp [turn, h1, hn], by simp [turn, h2, hb, eqBy], by decide +kernel⟩

/-! ### What the save takes, and what a condition of before answers -/

/-- The kinds of values. `none_`: a side with no kind (a NULL, an empty list written out), which goes with every kind. -/
inductive Kd | ref | text | int | decimal | none_ | other (n : ℕ)
  deriving DecidableEq

/-- What a save knows of a side: a stamp (`created_by`, `updated_by`) and `$actor.id`, which are texts, or its kind alone. -/
inductive Side | stamp | actorId | of (k : Kd)
  deriving DecidableEq

def Side.kd : Side → Kd
  | .stamp | .actorId => .text
  | .of k => k

/-- `in` and `not_in`; `eq` and `ne` (`same`); an order, or any other. -/
inductive Op | isIn | same | other
  deriving DecidableEq

/-- `left op right`; `list`: the right side is one list, the value of an input. -/
structure Atm where
  op : Op
  list : Bool
  left : Side
  right : Side
  deriving DecidableEq

def Kd.numeric : Kd → Bool
  | .int | .decimal => true
  | _ => false

/-- Two kinds that compare: one kind, two numbers, or a side with none. -/
def Kd.fits (a b : Kd) : Bool := decide (a = .none_) || decide (b = .none_) || decide (a = b) || a.numeric && b.numeric

/-- The kinds that the save took before: those that fit, and `$actor.id` beside a reference where the right side is no list input
(`owner_id eq $actor.id`, `owner_id in [$actor.id]`). Its other checks only refuse more. -/
def Atm.tookBefore (a : Atm) : Bool :=
  a.left.kd.fits a.right.kd || decide (a.left.kd = .ref) && decide (a.right = .actorId) && !a.list

/-- `in` and `not_in` of a list input, and `eq` and `ne` of one value. -/
def Atm.inList (a : Atm) : Bool := decide (a.op = .isIn) && a.list
def Atm.ofOne (a : Atm) : Bool := decide (a.op = .same) && !a.list

/-- What it takes more: these two alone, a stamp and references, either way round. -/
def Atm.byId (a : Atm) : Bool :=
  (a.inList || a.ofOne) &&
    (decide (a.left = .stamp) && decide (a.right.kd = .ref) || decide (a.left.kd = .ref) && decide (a.right = .stamp))

/-- The save now, over any save `old` of before. -/
def Atm.takes (old : Atm → Bool) (a : Atm) : Bool := old a || a.byId

/-- The save that took the lists by id, and not yet `eq` and `ne`. -/
def Atm.tookLists (a : Atm) : Bool := a.tookBefore || a.inList && a.byId

theorem new_was_refused {a : Atm} (h : a.byId = true) : a.tookBefore = false := by
  obtain ⟨op, list, l, r⟩ := a
  simp only [Atm.byId, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hs : Side.stamp.kd = .text := rfl
  obtain ⟨-, ⟨rfl, hr⟩ | ⟨hl, rfl⟩⟩ := h
  · simp [Atm.tookBefore, hs, Kd.fits, Kd.numeric, hr]
  · simp [Atm.tookBefore, hs, Kd.fits, Kd.numeric, hl]

/-- What is new, all of it: no other text beside a reference, no order, no list written out. -/
theorem only_this_is_new {old : Atm → Bool} {a : Atm} (h : a.takes old = true) (hn : old a = false) :
    (a.op = .isIn ∧ a.list = true ∨ a.op = .same ∧ a.list = false) ∧
      (a.left = .stamp ∧ a.right.kd = .ref ∨ a.left.kd = .ref ∧ a.right = .stamp) := by
  simpa [Atm.takes, hn, Atm.byId, Atm.inList, Atm.ofOne] using h

/-- **only_one_is_new.** Over the save that took the lists: `eq` and `ne` of one value, a stamp and a reference, either way round. -/
theorem only_one_is_new {a : Atm} (h : a.takes Atm.tookBefore = true) (hn : a.tookLists = false) :
    a.op = .same ∧ a.list = false ∧ (a.left = .stamp ∧ a.right.kd = .ref ∨ a.left.kd = .ref ∧ a.right = .stamp) := by
  simp only [Atm.tookLists, Bool.or_eq_false_iff] at hn
  have hb : a.byId = true := by simpa [Atm.takes, hn.1] using h
  have hi : a.inList = false := by simpa [hb] using hn.2
  obtain ⟨h1, h2⟩ := only_this_is_new h hn.1
  refine ⟨?_, ?_, h2⟩ <;> rcases h1 with ⟨e, l⟩ | ⟨e, l⟩
  · simp [Atm.inList, e, l] at hi
  · exact e
  · simp [Atm.inList, e, l] at hi
  · exact l

/-- The judge of one atom. One of `new` is `in` over the values `x` and `l`, its stamps, and they alone, read by `ρ`; any other has the
answer `was` that it had before, by whatever rule that is. The `l` of an `eq` is the list of its one value (`one_answers`).
(`not_in` and `ne` are the `not` of a condition.) -/
def Atm.judgeBy (new : Atm → Bool) (ρ : Txt → Txt) (a : Atm) (was : Option Bool) (x : Option Txt) (l : Option (List Txt)) :
    Option Bool :=
  let rd := fun s : Side => if s = .stamp then ρ else id
  if new a then inBy (fun x u => decide (x = u)) (x.map (rd a.left)) (l.map (·.map (rd a.right))) else was

abbrev Atm.judge (ρ : Txt → Txt) (a : Atm) (was : Option Bool) (x : Option Txt) (l : Option (List Txt)) : Option Bool :=
  a.judgeBy Atm.byId ρ was x l

/-- **new_answers.** A new atom answers `stampIn` or `refIn`. -/
theorem new_answers {a : Atm} (h : a.byId = true) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (was : Option Bool)
    (x : Option Txt) (l : Option (List Txt)) :
    (a.left = .stamp → (∀ m, l = some m → ∀ u ∈ m, P u) → a.judge ρ was x l = stampIn x l) ∧
      (a.right = .stamp → (∀ v, x = some v → P v) → a.judge ρ was x l = refIn x l) := by
  have hk := h
  simp only [Atm.byId, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
  refine ⟨fun hs hr => ?_, fun hs hv => ?_⟩
  · have hrs : a.right ≠ .stamp := by
      intro e; rcases hk.2 with ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [e] at h1; cases h1
      · rw [hs] at h1; cases h1
    rw [← stampIn_read hρ x hr]
    rcases x with _ | x <;> rcases l with _ | l <;> simp [Atm.judge, Atm.judgeBy, h, hs, hrs, inBy]
  · have hls : a.left ≠ .stamp := by
      intro e; rcases hk.2 with ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [hs] at h1; cases h1
      · rw [e] at h1; cases h1
    rw [← refIn_read hρ hv l]
    rcases x with _ | x <;> rcases l with _ | l <;> simp [Atm.judge, Atm.judgeBy, h, hs, hls, inBy]

/-- And a new `eq` answers `eqId`. -/
theorem one_answers {a : Atm} (h : a.byId = true) {P : Txt → Prop} {ρ : Txt → Txt} (hρ : Reads P ρ) (was : Option Bool)
    (x y : Option Txt) :
    (a.left = .stamp → (∀ v, y = some v → P v) → a.judge ρ was x (y.map ([·])) = eqId x y) ∧
      (a.right = .stamp → (∀ v, x = some v → P v) → a.judge ρ was x (y.map ([·])) = eqId y x) := by
  refine ⟨fun hs hv => ?_, fun hs hv => ?_⟩
  · rw [(new_answers h hρ was x _).1 hs (by rcases y with _ | v <;> simp_all), (eq_is_in_one x y).1]
  · rw [(new_answers h hρ was x _).2 hs hv, (eq_is_in_one y x).2]

/-- A whole condition, judged in a world `E` (the request, the record, the data, and in a `where` the record it tests). `all` and
`any` are folds of `and` and `or`. `input rows w body`: `body` reads an input over records; `rows` gives a world for each record
of the resource, and `body` meets the answers of the `where` `w` on them, from which a count, a sum or a list is made. -/
inductive Cn (E : Type)
  | atm (a : Atm) (was : E → Option Bool) (x : E → Option Txt) (l : E → Option (List Txt))
  | and (a b : Cn E)
  | or (a b : Cn E)
  | not (a : Cn E)
  | input (rows : E → List E) (w : Cn E) (body : (E → List (Option Bool)) → Cn E)

variable {E : Type}

/-- Its value, `atom` the judge of an atom. -/
def Cn.eval (atom : Atm → Option Bool → Option Txt → Option (List Txt) → Option Bool) : Cn E → E → Option Bool
  | .atm a was x l, e => atom a (was e) (x e) (l e)
  | .and a b, e => kAnd (a.eval atom e) (b.eval atom e)
  | .or a b, e => kOr (a.eval atom e) (b.eval atom e)
  | .not a, e => knot (a.eval atom e)
  | .input rows w body, e => (body fun e => (rows e).map (w.eval atom)).eval atom e

/-- As it is judged now, and as it was. -/
def Cn.now (ρ : Txt → Txt) : Cn E → E → Option Bool := Cn.eval (Atm.judge ρ)
def Cn.before : Cn E → E → Option Bool := Cn.eval fun _ was _ _ => was

/-- Every atom of it, in each `where` too, has the property. -/
def Cn.Each (p : Atm → (E → Option Txt) → (E → Option (List Txt)) → Prop) : Cn E → Prop
  | .atm a _ x l => p a x l
  | .and a b | .or a b => a.Each p ∧ b.Each p
  | .not a => a.Each p
  | .input _ w body => w.Each p ∧ ∀ v, (body v).Each p

def Cn.Took (s : Atm → Bool) (c : Cn E) : Prop := c.Each fun a _ _ => s a = true

theorem eval_congr {p : Atm → (E → Option Txt) → (E → Option (List Txt)) → Prop}
    {j j' : Atm → Option Bool → Option Txt → Option (List Txt) → Option Bool}
    (h : ∀ a x l, p a x l → ∀ (e : E) was, j a was (x e) (l e) = j' a was (x e) (l e)) :
    ∀ c : Cn E, c.Each p → c.eval j = c.eval j'
  | .atm a was x l, hc => funext fun e => h a x l hc e (was e)
  | .and a b, hc | .or a b, hc => by
    funext e; simp only [Cn.eval, eval_congr h a hc.1, eval_congr h b hc.2]
  | .not a, hc => by funext e; simp only [Cn.eval, eval_congr h a hc]
  | .input rows w body, hc => by
    funext e; simp only [Cn.eval, eval_congr h w hc.1]; rw [eval_congr h (body _) (hc.2 _)]

theorem each_mono {p q : Atm → (E → Option Txt) → (E → Option (List Txt)) → Prop} (h : ∀ a x l, p a x l → q a x l) :
    ∀ c : Cn E, c.Each p → c.Each q
  | .atm a _ x l, hc => h a x l hc
  | .and a b, hc | .or a b, hc => ⟨each_mono h a hc.1, each_mono h b hc.2⟩
  | .not a, hc => each_mono h a hc
  | .input _ w body, hc => ⟨each_mono h w hc.1, fun v => each_mono h (body v) (hc.2 v)⟩

/-- **old_answers_stay.** A whole condition that a save took before, its inputs with it, is taken now, and has in every world the
answer that it had, whatever the read is. `old` is any save that takes no new atom; `took_before_answers_stay` is z0's. -/
theorem old_answers_stay {old : Atm → Bool} (ho : ∀ a : Atm, a.byId = true → old a = false) (ρ : Txt → Txt) {c : Cn E}
    (h : c.Took old) : c.Took (Atm.takes old) ∧ c.now ρ = c.before := by
  refine ⟨each_mono (fun a _ _ ha => by simp [Atm.takes, ha]) c h, eval_congr (fun a x l ha e was => ?_) c h⟩
  have : a.byId = false := by
    rw [← Bool.not_eq_true]; intro hb; rw [ho a hb] at ha; cases ha
  simp [Atm.judge, Atm.judgeBy, this]

theorem took_before_answers_stay (ρ : Txt → Txt) {c : Cn E} (h : c.Took Atm.tookBefore) :
    c.Took (Atm.takes Atm.tookBefore) ∧ c.now ρ = c.before := old_answers_stay (fun _ => new_was_refused) ρ h

/-- **lists_answers_stay.** And over the save that took the lists: a whole condition that it took is taken now, and answers as it did, its
lists by id among the rest. -/
theorem lists_answers_stay (ρ : Txt → Txt) {c : Cn E} (h : c.Took Atm.tookLists) :
    c.Took (Atm.takes Atm.tookBefore) ∧ c.now ρ = c.eval (Atm.judgeBy (fun a => a.inList && a.byId) ρ) := by
  have key : ∀ a : Atm, a.tookLists = true → a.takes Atm.tookBefore = true ∧ a.byId = (a.inList && a.byId) := by
    intro a ha
    rcases hb : a.byId with _ | _
    · simpa [Atm.tookLists, Atm.takes, hb] using ha
    · simpa [Atm.tookLists, Atm.takes, new_was_refused hb, hb] using ha
  exact ⟨each_mono (fun a _ _ ha => (key a ha).1) c h,
    eval_congr (fun a x l ha e was => by simp only [Atm.judge, Atm.judgeBy, ← (key a ha).2]) c h⟩

/-- What is compared by id is an id of `P`, in every world. -/
def Cn.Ids (P : Txt → Prop) (c : Cn E) : Prop :=
  c.Each fun a x l => a.byId = true → (a.left = .stamp → ∀ e m, l e = some m → ∀ u ∈ m, P u) ∧
    (a.right = .stamp → ∀ e v, x e = some v → P v)

/-- **readings_agree.** Go and PostgreSQL may read a stamp by two functions: a whole condition, its inputs with it, has one
answer. -/
theorem readings_agree {P : Txt → Prop} {ρ ρ' : Txt → Txt} (hρ : Reads P ρ) (hρ' : Reads P ρ') {c : Cn E} (h : c.Ids P) :
    c.now ρ = c.now ρ' := by
  refine eval_congr (fun a x l ha e was => ?_) c h
  by_cases hb : a.byId = true
  · obtain ⟨h1, h2⟩ := ha hb
    have hk := hb
    simp only [Atm.byId, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk.2 with ⟨hs, -⟩ | ⟨-, hs⟩
    · rw [(new_answers hb hρ was _ _).1 hs (h1 hs e), (new_answers hb hρ' was _ _).1 hs (h1 hs e)]
    · rw [(new_answers hb hρ was _ _).2 hs (h2 hs e), (new_answers hb hρ' was _ _).2 hs (h2 hs e)]
  · simp [Atm.judge, Atm.judgeBy, hb]

/-- What the two saves say, by cases: `$actor.id` beside an edge, alone and in a list written out, an int with a decimal and a stamp
in `$actor.via` were taken, and a stamp with a list whose kind nothing says; a stamp in a list of edges written out, and `$actor.id` or
another text with a list input of edges, or the other way round, were not and are not; the four new forms are taken, and no order, and
no `eq` of another text. -/
theorem save_cases :
    let took (a : Atm) := (a.tookBefore, a.takes Atm.tookBefore)
    took ⟨.same, false, .of .ref, .actorId⟩ = (true, true) ∧ took ⟨.isIn, false, .of .ref, .actorId⟩ = (true, true) ∧
      took ⟨.same, false, .of .int, .of .decimal⟩ = (true, true) ∧ took ⟨.isIn, true, .stamp, .of .text⟩ = (true, true) ∧
      took ⟨.isIn, true, .stamp, .of .none_⟩ = (true, true) ∧
      took ⟨.isIn, false, .stamp, .of .ref⟩ = (false, false) ∧
      took ⟨.isIn, true, .actorId, .of .ref⟩ = (false, false) ∧ took ⟨.isIn, true, .of .text, .of .ref⟩ = (false, false) ∧
      took ⟨.isIn, true, .of .ref, .actorId⟩ = (false, false) ∧ took ⟨.isIn, true, .of .ref, .of .text⟩ = (false, false) ∧
      took ⟨.isIn, true, .stamp, .of .ref⟩ = (false, true) ∧ took ⟨.isIn, true, .of .ref, .stamp⟩ = (false, true) ∧
      took ⟨.same, false, .stamp, .of .ref⟩ = (false, true) ∧ took ⟨.same, false, .of .ref, .stamp⟩ = (false, true) ∧
      took ⟨.other, false, .stamp, .of .ref⟩ = (false, false) ∧ took ⟨.other, false, .of .ref, .stamp⟩ = (false, false) ∧
      took ⟨.same, false, .of .text, .of .ref⟩ = (false, false) ∧ took ⟨.same, false, .of .ref, .of .text⟩ = (false, false) ∧
      took ⟨.same, false, .actorId, .of .ref⟩ = (false, false) ∧ took ⟨.same, false, .stamp, .of .text⟩ = (true, true) ∧
      took ⟨.same, false, .stamp, .actorId⟩ = (true, true) := by
  decide

/-- "No record has a stamp in the list": a count of records with its `where` `a`, and the test that it is none, unknown where the
`where` is unknown on one record. A world is the stamps of the records; that of one record is its own. -/
def noneOf (a : Atm) (people : List Txt) : Cn (List (Option Txt)) :=
  .input (fun e => e.map fun s => [s])
    (.atm a (fun e => inBy (fun x u => decide (x = u)) e.head?.join (some people)) (fun e => e.head?.join) fun _ => some people)
    fun v => .atm ⟨.same, false, .of .decimal, .of .decimal⟩
      (fun e => if (v e).all Option.isSome then some (!(v e).any (· == some true)) else none) (fun _ => none) fun _ => none

/-- Witness: the laws of a whole condition hold of a count, and not for want of a new atom. A count over a new atom finds Ana in
capitals, by either read, and one over a list of texts, taken before, does not, as before. -/
theorem whole_condition_witness :
    let new := noneOf ⟨.isIn, true, .stamp, .of .ref⟩ [ana]
    let old := noneOf ⟨.isIn, true, .stamp, .of .text⟩ [ana]
    new.Took (Atm.takes Atm.tookBefore) ∧ ¬ new.Took Atm.tookBefore ∧ new.Ids Real ∧ old.Took Atm.tookBefore ∧
      new.now low [some outsider, some anaCapital] = some false ∧ new.now orNil [some outsider, some anaCapital] = some false ∧
      new.now low [some outsider] = some true ∧ new.now low [none, some ana] = none ∧
      old.now low [some outsider, some anaCapital] = some true ∧ old.before [some outsider, some anaCapital] = some true := by
  refine ⟨⟨rfl, fun _ => rfl⟩, fun h => Bool.false_ne_true h.1, ⟨fun _ => ⟨fun _ _ m hm u hu => ?_, fun h => ?_⟩,
    fun _ h => ?_⟩, ⟨rfl, fun _ => rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · cases hm
    rw [List.mem_singleton.1 hu]
    exact stamp_witness.1
  · cases h
  · exact absurd h (by decide)

/-- The same of a count over `eq`: taken now and not by the save that took the lists, it answers as the count over the list of one, by
either read; and the count over the list answers as it did. -/
theorem whole_condition_eq_witness :
    let one := noneOf ⟨.same, false, .stamp, .of .ref⟩ [ana]
    let list := noneOf ⟨.isIn, true, .stamp, .of .ref⟩ [ana]
    one.Took (Atm.takes Atm.tookBefore) ∧ ¬ one.Took Atm.tookLists ∧ list.Took Atm.tookLists ∧ ¬ list.Took Atm.tookBefore ∧
      (∀ e ∈ [[some outsider, some anaCapital], [some outsider], [none, some ana], [none, some outsider]],
        one.now low e = list.now low e ∧ one.now orNil e = list.now low e) ∧
      one.now low [some outsider, some anaCapital] = some false ∧ one.now low [some outsider] = some true ∧
      one.now low [none, some ana] = none :=
  ⟨⟨rfl, fun _ => rfl⟩, fun h => Bool.false_ne_true h.1, ⟨rfl, fun _ => rfl⟩, fun h => Bool.false_ne_true h.1,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Control (a stamp read in lower case wherever it stands): `created_by in {"ref": "$actor.via"}`, taken before, with an
agent whose name has a capital: TRUE before, and FALSE with the stamp read so, and the deny row on it is quiet. -/
theorem lower_everywhere_changes :
    let a : Atm := ⟨.isIn, true, .stamp, .of .text⟩
    let x := "Agent".toList
    let was := inBy (fun x u => decide (x = u)) (some x) (some [x])
    a.tookBefore = true ∧ was = some true ∧ a.judge low was (some x) (some [x]) = was ∧
      inBy (fun x u => decide (x = u)) (some (low x)) (some [x]) = some false := by
  decide +kernel

end Stamp

end Z0laws.Intersects

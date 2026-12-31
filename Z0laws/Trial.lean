import Mathlib.Tactic
import Z0laws.Untouched
import Z0laws.HookSetEdit

/-!
# Trial: a rule tried as another person tells only what the one who tries it could read

Lan asks what a table says of a request that Bob would make: the table in force, a saved one or a draft. z0 answers with the judge of a
real write, and nothing is written. Bob's id is a fact of the request; the EYES are Lan's.

Model. A condition names a fact of the request, a field of the record in hand, of `$old`, of `$new`, or an input (`Name`); one that reads
other records does it through an input: a term, a read of a list (`Controls.Read`) or a walk, any function of a whole list, the records
marked deleted too (`Source`). A question is the rows for one action with the inputs that they reach, in order, the fields that it is
about and whether the write asks it; the approval asks the same with the votes put in, and a get's rows give the fields that Bob would
see (`Ask`). `answer` is the judge of the record that is left against every question, then of the one that is found (`judged`): the word,
the row that decided, the value of each test (`near` is chosen from them); and once, as a get, the fields (`looked`). The trial is allowed when
each word of `write` is, waits when it is not and each word of `approved` is, else is refused or cannot be told by the first word that is
not `allowed`. `check` is the premise, and takes no world: every fact that is read is declared, and every declared one read; every field
of the stored record that is read is shown by Lan's rows in force, whatever the record; every input is told to Lan. A stored record that
her get does not show answers as one that is not there.

Laws.
* `trial_tells_only_seen`: two worlds that look the same to her (`Looks`) give one answer, all of it. `stop_in_every_world`: whether it is
  computed, and why and where not, is one answer for all worlds. The same in both by the statement: the table that is tried, Lan's rows in
  force, the schema and what she declares. So she must be able to read the table, and a 422 tells her something of the rows in force.
* `whole_list_same`: a list whose rows show every record by no field of it, those marked deleted too, and whose mask hides none of the fields
  `S`: the lists cut to `S` are equal, so any function of them is.
* `trial_is_the_write`: with facts that are those of the real request, the record as it is and the other records as they are, each word,
  row, test and field is what the judge of the write says of that record (the row of the 403: see the theorem); every word is `allowed` exactly when the rows let the write through (`Admits`).
  `edits_of_the_write`: the fields that a question is about are those of `HookSetEdit.p10_reads`.
* `nothing_unsaid`: what is read is declared, and what is declared is read.

Witnesses `told_witness`, `rows_witness`. Controls: of what the write asks `action_changes_no_field`, `no_edit_no_question`,
`hidden_field_changes_by_name`, `left_record_first`, `get_has_no_old`, `judged_as_it_is_too`; of what she could not read `other_eyes_tell`,
`new_is_a_probe`, `kept_field_stops_nobody`, `state_is_read`, `premise_by_data_tells`, `about_bob_is_not_about_her`, `walk_needs_the_whole_list`,
`uncited_votes_are_not_read`, `empty_fact_picks_nobody`; of what she did not say `not_declared_is_not_false`; and `made_up_record_is_not_counted`.
That the writers of a record, read from the store, tell of another's id: `Controls.other_writers_test_names_a_person`; here they are a
fact, declared like any other.

What the implementation must do (each a test):
* the questions, their fields and their order are made by the code of the write, from the stored values and the mask of BOB's get by the
  table that is tried; at least one question is asked;
* the fields that are read are those in every condition of every question and of the inputs that it reaches, `$old` and `$new` too; the state;
  and every field that the write sets. An update sets what the body leaves out too, but not what it keeps (`kept_field_stops_nobody`);
* the mask of the premise is of Lan's get by the rows in force, asked by the facts about her alone; it may leave the get's scope out, as the
  record is asked of that scope afterwards. A field that no answer holds is never shown;
* each get and each list of the premise is asked with the token of the caller, not by the rows alone;
* a list is asked as Lan, a value in the read (`$actor.id`) is Bob's; the ways to be told by decision, for the caller's own records, are off;
* an input that counts the votes on a cited request, with none cited, reads nothing;
* the record that is left is made and checked by the code of the write, and a refusal there speaks of the fields that the write sets alone; an
  error of the store, or a table that cannot be read, is said with no value;
* whether Lan may see Bob's own record is asked before the record is read, and a hidden Bob answers as a missing one;
* one snapshot for the premise, the record and every read.

Not claimed. Who may ask, and that Bob is there: he is an id that she declares. What stands outside the rows, by which a write that was
told "allowed" may be refused: the state, said beside the words; a hook, a constraint, the scope of a token, an action only its handler
may do; a change of the record, the data, the table or the facts since, the instant among them. A record that she makes up is not
among the records that the rules count (`made_up_record_is_not_counted`): the count is without this one. The row that a 403
names where the request alone is refused (by a deny row, or because no allow row that may match it is there or gives a field that
changes): there the effect is the same, and the row need not be. A stronger login that would lift it; a 404 in its place where Bob's get does not show
him the record. That "waits" is true: it rests on the votes put in (`Controls.approvedBy`, `Controls.word_waits`). That a row which the
declared facts rule out need not be asked for what it reads: here it is. The order of a list, the time an answer takes, SQL. A test in a
row that reads other data by itself, not through an input.
-/

namespace Z0Laws.Trial

open Z0Laws.Controls
open Z0Laws.Untouched (Word word hit opens)

/-! ## What is asked -/

/-- What a condition of a table may name: a fact of the request (`$actor.id`, the action, an input of the action), a field of the
record in hand, of `$old`, of `$new`, or an input that is computed from other records. -/
inductive Name (F : Type)
  | fact (k : ℕ)
  | here (f : F)
  | old (f : F)
  | new (f : F)
  | input (j : ℕ)
  deriving DecidableEq

def Name.field {F : Type} : Name F → Option F
  | .here f | .old f | .new f => some f
  | _ => none

variable {F V : Type} [DecidableEq F]

/-- An input. `uses` is all that it names of the request, the record and the inputs before it. A `term` is computed of those alone
(`100 - $input.used`, or a constant put in); the others read the records of `res`. A `list`
is a `Controls.Read` of the live ones: the values in `known` are of facts and literals alone. An equality with a fact that is
EMPTY has no value for `known`, and is no equality less: it is UNKNOWN on every record, so `test` has to say it. A `walk` is any
function of the whole list, the records marked deleted too, by the fields `fields`: a path along an edge. -/
inductive Source (F V : Type)
  | term (out : Rec (Name F) V → Option V)
  | list (known : (ℕ → Option V) → List (F × V)) (present reads cols : List F)
      (test : Rec (Name F) V → Rec F V → Option Bool) (out : Rec (Name F) V → Option (List (Rec F V)) → Option V)
  | walk (fields : List F) (out : Rec (Name F) V → List (Rec F V) → List (Rec F V) → Option V)

structure Input (F V : Type) where
  res : ℕ
  uses : List (Name F) := []
  src : Source F V

/-- One question to the judge: the rows for one action, their inputs, in order, and the facts that the trial itself puts in (`own`:
the action). The second question of an approval has the same rows, the inputs that count votes put in as constants. `edits` are the
fields that a row with a list of fields is held to: of a patch or an update all that a body may write, of the edits beside an action those
but the action's own field and its `Input`, of an action and a create none (`edits_of_the_write`). `asked` says whether the write asks it at
all, by the stored values of the fields that it sets and by those of `edits` that it changes: the edits beside an action only when there
are any; an action that a patch of the status amounts to, only from the status that it leaves. -/
structure Question (F V : Type) where
  rows : List (Untouched.Row (Name F) V)
  inputs : List (Input F V) := []
  own : ℕ → Option (Option V) := fun _ => none
  edits : List F := []
  asked : Rec F V → List F → Bool := fun _ _ => true

/-- On which records a request is judged: a create on the one it leaves; a write on that one, then on the one it finds; a delete, a
restore and an erase on the one they find (`only`); so does a get, which has neither `$old` nor `$new`. A create has no `$old`. -/
inductive Kind | create | write | only | get
  deriving DecidableEq

/-- What the asker declares. A value of `none` is "declared empty", and a name that is not there is not declared. `made` is a record
that she makes up; without it the stored one is asked about. `sets` is `new`: each field that the write sets, also one that an update
sets though the body leaves it out (its default, or empty). A field that the write KEEPS is not in it: a secret, a field that z0 makes and a
guarded one that is hidden from the subject. `state` is the field that the action needs, and the values it may start from.
`look` asks what the subject's get shows, of the fields `shown`; with none, the subject sees every field. -/
structure Ask (F V : Type) where
  kind : Kind := .write
  made : Option (F → Option (Option V)) := none
  sets : List (F × Option V) := []
  state : Option (F × List V) := none
  facts : List (ℕ × Option V) := []
  write : List (Question F V)
  approved : List (Question F V) := []
  look : List (Question F V) := []
  shown : List F := []

/-- The stored record asked about, if there is one that the action finds (a deleted one for a restore, else a live one), the live records of each resource, those marked deleted, and all other data. -/
structure World (F V : Type) where
  stored : Option (Rec F V)
  live : ℕ → List (Rec F V)
  dead : ℕ → List (Rec F V) := fun _ => []
  data : Snap F V := fun _ => none

/-- The rows IN FORCE for the one who asks, her own facts constants of them: the scope of her get and the mask of each field in it
(which may leave that scope out), the scope of each list and the mask of its fields; and the schema: the fields never empty. -/
structure Eyes (F V : Type) where
  get : Scope F V
  mask : F → Scope F V
  list : ℕ → Scope F V
  cols : ℕ → F → Scope F V
  full : ℕ → List F

/-- The two worlds look the same to her: the record, and each list, of the live records and of those marked deleted. -/
def Looks (e : Eyes F V) (w w' : World F V) : Prop :=
  seen e.get e.mask w.data w.stored.toList = seen e.get e.mask w'.data w'.stored.toList ∧
    ∀ s, seen (e.list s) (e.cols s) w.data (w.live s) = seen (e.list s) (e.cols s) w'.data (w'.live s) ∧
      seen (e.list s) (e.cols s) w.data (w.dead s) = seen (e.list s) (e.cols s) w'.data (w'.dead s)

/-- The world keeps the schema. -/
def Fits (e : Eyes F V) (w : World F V) : Prop := ∀ s, Full (e.full s) (w.live s)

/-! ## The judge -/

section Judge
variable [DecidableEq V]

def readOf (known : (ℕ → Option V) → List (F × V)) (present reads cols : List F) (test : Rec (Name F) V → Rec F V → Option Bool)
    (e : Rec (Name F) V) : Read F V :=
  { known := known fun k => e (.fact k), present := present, rest := .test ⟨reads, false, fun _ => test e⟩, cols := cols }

def Input.value (w : World F V) (x : Input F V) (e : Rec (Name F) V) : Option V :=
  match x.src with
  | .term out => out (only x.uses e)
  | .list known present reads cols test out =>
    out (only x.uses e) ((readOf known present reads cols test (only x.uses e)).answer w.data (w.live x.res))
  | .walk fs out => out (only x.uses e) ((w.live x.res).map (only fs)) ((w.dead x.res).map (only fs))

/-- What the rows are judged on: the facts `d`, the record `x` in hand, the one that is found (`r`) and the one that is left (`n`). -/
def start (d : ℕ → Option V) (k : Kind) (r n x : Rec F V) : Rec (Name F) V
  | .fact j => d j
  | .here f => x f
  | .old f => if k = .create ∨ k = .get then none else r f
  | .new f => if k = .only ∨ k = .get then none else n f
  | .input _ => none

/-- The inputs, one after the other. -/
def run (w : World F V) : List (Input F V) → ℕ → Rec (Name F) V → Rec (Name F) V
  | [], _, e => e
  | x :: l, j, e => run w l (j + 1) (Function.update e (.input j) (x.value w e))

/-- The value of each test of a condition: what `near` is chosen from. -/
def leaves {G : Type} [DecidableEq G] (r : Rec G V) : Cnd G V → List (Option Bool)
  | .test t => [t.on (fun _ => none) r]
  | .and a b | .or a b => leaves r a ++ leaves r b
  | .not a => leaves r a

/-- What the judge says of one record: the word, the row that decided (`none`: the default), the value of each test of each row,
and, when it is allowed, the fields that are open. -/
structure Said (F : Type) where
  word : Word
  row : Option ℕ
  near : List (List (Option Bool))
  fields : List F
  deriving DecidableEq

def decider {G : Type} (T : List (Untouched.Row G V)) (val : Untouched.Row G V → Option Bool) : Word → Option ℕ
  | .allowed => T.findIdx? fun w => w.allow && val w == some true
  | .refused => T.findIdx? fun w => !w.allow && val w == some true
  | .untold => (T.findIdx? fun w => !w.allow && val w == none).or (T.findIdx? fun w => w.allow && val w == none)

/-- The values that the rows of the question have on the record `x`, and the judge of them: `S` are the fields that the write changes. -/
def vals (w : World F V) (q : Question F V) (d : ℕ → Option V) (k : Kind) (r n x : Rec F V) :
    Untouched.Row (Name F) V → Option Bool :=
  Untouched.Row.ev (fun _ => none) (run w q.inputs 0 (start d k r n x))

def judge (w : World F V) (q : Question F V) (d : ℕ → Option V) (k : Kind) (S shown : List F) (r n x : Rec F V) : Said F :=
  let val := vals w q d k r n x
  let a := word q.rows val (S.map .here)
  { word := a, row := decider q.rows val a,
    near := q.rows.map fun p => leaves (run w q.inputs 0 (start d k r n x)) p.when,
    fields := if a = .allowed then shown.filter fun f => opens q.rows val (.here f) else [] }

def Kind.on (k : Kind) (r n : Rec F V) : List (Rec F V) :=
  match k with
  | .create => [n]
  | .write => [n, r]
  | .only | .get => [r]

/-- The record that the write leaves. -/
def after (sets : List (F × Option V)) (r : Rec F V) : Rec F V := fun f =>
  match sets.find? fun p => p.1 = f with
  | some p => p.2
  | none => r f

/-- The subject's get hides the field on the record that is found. -/
def Ask.hides (a : Ask F V) (w : World F V) (d : Question F V → ℕ → Option V) (r : Rec F V) (f : F) : Bool :=
  a.look.any fun q => (judge w q (d q) .get [] [f] r (after a.sets r) r).fields.isEmpty

/-- The fields that count as changed, of those that the write sets: by the value; one that the subject cannot see, whatever its value
(`MaskWrite.declassify_any_order`). -/
def Ask.changed (a : Ask F V) (w : World F V) (d : Question F V → ℕ → Option V) (r : Rec F V) : List F :=
  (a.sets.map (·.1)).filter fun f => a.hides w d r f || decide (r f ≠ after a.sets r f)

/-- Those that the question is about. -/
def Ask.edited (a : Ask F V) (w : World F V) (d : Question F V → ℕ → Option V) (r : Rec F V) (q : Question F V) : List F :=
  (a.changed w d r).filter (· ∈ q.edits)

/-- The write asks the question. -/
def Ask.asks (a : Ask F V) (w : World F V) (d : Question F V → ℕ → Option V) (r : Rec F V) (q : Question F V) : Bool :=
  q.asked (only (a.sets.map (·.1)) r) (a.edited w d r q)

/-- First the record that is left, against every question that is asked; then the one that is found. -/
def judged (w : World F V) (a : Ask F V) (d : Question F V → ℕ → Option V) (r : Rec F V) (qs : List (Question F V)) : List (Said F) :=
  (a.kind.on r (after a.sets r)).flatMap fun x => (qs.filter (a.asks w d r)).map fun q =>
    judge w q (d q) a.kind (a.edited w d r q) a.shown r (after a.sets r) x

def looked (w : World F V) (a : Ask F V) (d : Question F V → ℕ → Option V) (r : Rec F V) : List (Said F) :=
  a.look.map fun q => judge w q (d q) .get [] a.shown r (after a.sets r) r

/-! ## The trial -/

/-- Why nothing is computed: a name that is read is not declared, a fact is declared and not read (both 400), or something is read that
she could not read (422). The last says where: the fields of the record that are not shown, and of each question which inputs are told. -/
inductive Stop (F : Type)
  | missing
  | unread
  | untold (fields : List F) (inputs : List (List Bool))
  deriving DecidableEq

inductive Answer (F : Type)
  | stop (s : Stop F)
  | absent
  | told (state : Bool) (write approved look : List (Said F))
  deriving DecidableEq

def Ask.questions (a : Ask F V) : List (Question F V) := a.write ++ a.approved ++ a.look

def Question.reads (q : Question F V) : List (Name F) := q.rows.flatMap (·.when.reads) ++ q.inputs.flatMap (·.uses)

def Ask.declared (a : Ask F V) (q : Question F V) (k : ℕ) : Option (Option V) :=
  (q.own k).or ((a.facts.find? fun p => p.1 = k).map (·.2))

/-- The fields of the record that the trial reads: those in the conditions and the inputs, those that `new` names, the state. -/
def Ask.fields (a : Ask F V) : List F :=
  a.questions.flatMap (fun q => q.reads.filterMap Name.field) ++ a.sets.map (·.1) ++ (a.state.map (·.1)).toList

/-- She could make the read herself, by the rows alone. -/
def Input.told (e : Eyes F V) (d : ℕ → Option V) (x : Input F V) : Bool :=
  match x.src with
  | .term _ => true
  | .list known present reads cols test _ =>
    (readOf known present reads cols test (only x.uses (start d .only (fun _ => none) (fun _ => none) fun _ => none))).told
      (e.full x.res) (e.list x.res) (e.cols x.res)
  | .walk fs _ => (e.list x.res).sees (Cnd.blind []) && fs.all fun f => (e.cols x.res f).sees (Cnd.blind [])

/-- The premise. A function of the table, the rows in force and what is declared: it takes no world. -/
def check (e : Eyes F V) (a : Ask F V) : Option (Stop F) :=
  if (a.questions.all fun q => q.reads.all fun
      | .fact k => (a.declared q k).isSome
      | _ => true) && (a.made.all fun m => a.fields.all fun f => (m f).isSome) then
    if a.facts.all fun p => decide (∃ q ∈ a.questions, .fact p.1 ∈ q.reads ∧ q.own p.1 = none) then
      if (a.made.isSome || a.fields.all fun f => (e.mask f).sees (Cnd.blind [])) &&
          a.questions.all fun q => q.inputs.all (Input.told e fun k => (a.declared q k).join) then none
      else some <| .untold (if a.made.isSome then [] else (a.fields.filter fun f => !(e.mask f).sees (Cnd.blind [])).dedup)
        (a.questions.map fun q => q.inputs.map (Input.told e fun k => (a.declared q k).join))
    else some .unread
  else some .missing

/-- The state lets the action start. -/
def Ask.starts (a : Ask F V) (r : Rec F V) : Bool := a.state.all fun s => decide (∃ v ∈ s.2, r s.1 = some v)

/-- What is said once the premise holds. -/
def answer (w : World F V) (a : Ask F V) (r : Rec F V) : Answer F :=
  let d := fun q k => (a.declared q k).join
  .told (a.starts r) (judged w a d r a.write) (judged w a d r a.approved) (looked w a d r)

def trial (e : Eyes F V) (w : World F V) (a : Ask F V) : Answer F :=
  match check e a with
  | some s => .stop s
  | none => match a.made with
    | some m => answer w a fun f => (m f).join
    | none => match w.stored with
      | some r => if e.get.sees (Cnd.ev w.data r) then answer w a r else .absent
      | none => .absent

end Judge

/-! ## The laws -/

theorem any_on {α : Type} {p p' : α → Bool} : ∀ {T : List α}, (∀ w ∈ T, p w = p' w) →
    T.any p = T.any p' ∧ T.findIdx? p = T.findIdx? p'
  | [], _ => ⟨rfl, rfl⟩
  | w :: T, h => by
    obtain ⟨a, b⟩ := any_on fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [List.any_cons, List.findIdx?_cons, h w List.mem_cons_self, a, b, and_self]

theorem ev_on {G : Type} [DecidableEq G] {r r' : Rec G V} : ∀ c : Cnd G V, (∀ g ∈ c.reads, r g = r' g) →
    c.ev (fun _ => none) r = c.ev (fun _ => none) r' ∧ leaves r c = leaves r' c
  | .test t, h => by simp only [Cnd.ev, leaves, Test.on, only_congr (S := t.reads) h, and_self]
  | .not a, h => by simp only [Cnd.ev, leaves, ev_on a h, and_self]
  | .and a b, h | .or a b, h => by
    simp only [Cnd.reads, List.mem_append] at h
    simp only [Cnd.ev, leaves, ev_on a fun g hg => h g (.inl hg), ev_on b fun g hg => h g (.inr hg), and_self]

section Judge
variable [DecidableEq V]

theorem run_on {w w' : World F V} {d : ℕ → Option V} {P : Name F → Prop} : ∀ (l : List (Input F V)) (j : ℕ) (e e' : Rec (Name F) V),
    (∀ x ∈ l, ∀ n ∈ x.uses, P n) →
    (∀ x ∈ l, ∀ e e' : Rec (Name F) V, (∀ n ∈ x.uses, e n = e' n) → (∀ k, e (.fact k) = d k) → x.value w e = x.value w' e') →
    (∀ k, e (.fact k) = d k) → (∀ n, P n → e n = e' n) → ∀ n, P n → run w l j e n = run w' l j e' n
  | [], _, _, _, _, _, _, h => h
  | x :: l, j, e, e', hu, hv, hd, h => by
    refine run_on l (j + 1) _ _ (fun y hy => hu y (List.mem_cons_of_mem _ hy)) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (fun k => by simp [hd k]) fun n hn => ?_
    rw [hv x List.mem_cons_self e e' (fun n hn => h n (hu x List.mem_cons_self n hn)) hd]
    by_cases hj : n = .input j
    · subst hj; simp
    · simp [hj, h n hn]

omit [DecidableEq V] in
theorem after_on {sets : List (F × Option V)} {r r' : Rec F V} {f : F} (h : r f = r' f) : after sets r f = after sets r' f := by
  simp only [after, h]

/-- All that a trial computes hangs on the names that it reads: two worlds, two records and two requests that agree on them get one
answer. Both laws are this lemma. -/
theorem judge_on {w w' : World F V} {a : Ask F V} {d d' : Question F V → ℕ → Option V} {r r' : Rec F V}
    (hd : ∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → d q k = d' q k) (hf : ∀ f ∈ a.fields, r f = r' f)
    (hv : ∀ q ∈ a.questions, ∀ x ∈ q.inputs, ∀ e e' : Rec (Name F) V, (∀ n ∈ x.uses, e n = e' n) →
      (∀ k, e (.fact k) = d q k) → x.value w e = x.value w' e')
    {q : Question F V} (hq : q ∈ a.questions) (k : Kind) (S shown : List F) {x x' : Rec F V} (hx : ∀ f ∈ a.fields, x f = x' f) :
    judge w q (d q) k S shown r (after a.sets r) x = judge w' q (d' q) k S shown r' (after a.sets r') x' := by
  have hr : ∀ n ∈ q.reads, run w q.inputs 0 (start (d q) k r (after a.sets r) x) n =
      run w' q.inputs 0 (start (d' q) k r' (after a.sets r') x') n := by
    have hF : ∀ n ∈ q.reads, ∀ f, n.field = some f → f ∈ a.fields := fun n hn f hnf => by
      simp only [Ask.fields, List.mem_append, List.mem_flatMap, List.mem_filterMap]
      exact .inl (.inl ⟨q, hq, n, hn, hnf⟩)
    refine run_on (P := (· ∈ q.reads)) (d := d q) q.inputs 0 _ _ (fun y hy n hn => ?_) (hv q (hq)) (fun _ => rfl) fun n hn => ?_
    · exact List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨y, hy, hn⟩))
    · cases n with
      | fact k => exact hd q (hq) k hn
      | here f => exact hx f (hF _ hn f rfl)
      | old f => simp only [start, hf f (hF _ hn f rfl)]
      | new f => simp only [start, after_on (hf f (hF _ hn f rfl))]
      | input j => rfl
  have hw : ∀ p ∈ q.rows, _ := fun p hp => ev_on p.when fun g hg =>
    hr g (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨p, hp, hg⟩)))
  have hval : ∀ p ∈ q.rows, vals w q (d q) k r (after a.sets r) x p = vals w' q (d' q) k r' (after a.sets r') x' p :=
    fun p hp => (hw p hp).1
  have h1 : ∀ g : Untouched.Row (Name F) V → Option Bool → Bool, _ := fun g => any_on (T := q.rows)
    (p := fun p => g p (vals w q (d q) k r (after a.sets r) x p)) (p' := fun p => g p (vals w' q (d' q) k r' (after a.sets r') x' p))
    fun p hp => by rw [hval p hp]
  have hh : ∀ side v, hit q.rows (vals w q (d q) k r (after a.sets r) x) side v = hit q.rows (vals w' q (d' q) k r' (after a.sets r') x') side v :=
    fun side v => (h1 fun p u => p.allow == side && u == v).1
  have ho : opens q.rows (vals w q (d q) k r (after a.sets r) x) = opens q.rows (vals w' q (d' q) k r' (after a.sets r') x') :=
    funext fun f => (h1 fun p u => p.allow && u == some true && p.gives f).1
  have hword : ∀ S, word q.rows (vals w q (d q) k r (after a.sets r) x) S = word q.rows (vals w' q (d' q) k r' (after a.sets r') x') S :=
    fun S => by simp only [Untouched.word, hh, ho]
  have hdec : ∀ u, decider q.rows (vals w q (d q) k r (after a.sets r) x) u = decider q.rows (vals w' q (d' q) k r' (after a.sets r') x') u := by
    have i1 := (h1 fun p u => p.allow && u == some true).2
    have i2 := (h1 fun p u => !p.allow && u == some true).2
    have i3 := (h1 fun p u => !p.allow && u == none).2
    have i4 := (h1 fun p u => p.allow && u == none).2
    rintro (_ | _ | _) <;> simp only [decider, i1, i2, i3, i4]
  simp only [judge, hword, hdec, ho, List.map_congr_left fun p hp => (hw p hp).2]

/-- So does the whole of what it says. -/
theorem judged_on {w w' : World F V} {a : Ask F V} {d d' : Question F V → ℕ → Option V} {r r' : Rec F V}
    (hd : ∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → d q k = d' q k) (hf : ∀ f ∈ a.fields, r f = r' f)
    (hv : ∀ q ∈ a.questions, ∀ x ∈ q.inputs, ∀ e e' : Rec (Name F) V, (∀ n ∈ x.uses, e n = e' n) →
      (∀ k, e (.fact k) = d q k) → x.value w e = x.value w' e') :
    (∀ qs, (∀ q ∈ qs, q ∈ a.questions) → judged w a d r qs = judged w' a d' r' qs) ∧ looked w a d r = looked w' a d' r' := by
  have hl : ∀ q ∈ a.look, q ∈ a.questions := fun q h => by simp [Ask.questions, h]
  have hs : ∀ f ∈ a.sets.map (·.1), r f = r' f := fun f h => hf f (by simp only [Ask.fields, List.mem_append]; exact .inl (.inr h))
  have hh : a.hides w d r = a.hides w' d' r' := funext fun f =>
    (any_on fun q hq => by rw [judge_on hd hf hv (hl q hq) .get [] [f] hf]).1
  have hc : a.changed w d r = a.changed w' d' r' :=
    List.filter_congr fun f h => by rw [hh, after_on (hs f h), hs f h]
  have he : a.edited w d r = a.edited w' d' r' := funext fun q => by rw [Ask.edited, Ask.edited, hc]
  have ha : a.asks w d r = a.asks w' d' r' := funext fun q => by rw [Ask.asks, Ask.asks, he, only_congr hs]
  refine ⟨fun qs hq => ?_, List.map_congr_left fun q h => judge_on hd hf hv (hl q h) .get [] _ hf⟩
  have hj : ∀ (k : Kind) (x x' : Rec F V), (∀ f ∈ a.fields, x f = x' f) →
      ((qs.filter (a.asks w d r)).map fun q => judge w q (d q) k (a.edited w d r q) a.shown r (after a.sets r) x) =
        (qs.filter (a.asks w' d' r')).map fun q => judge w' q (d' q) k (a.edited w' d' r' q) a.shown r' (after a.sets r') x' :=
    fun k x x' hx => by
      rw [ha, he]
      exact List.map_congr_left fun q h => judge_on hd hf hv (hq q (List.mem_filter.1 h).1) _ _ _ hx
  have kr := fun k => hj k r r' hf
  have kn := fun k => hj k (after a.sets r) (after a.sets r') fun f h => after_on (hf f h)
  unfold judged
  generalize a.kind = k
  cases k <;> simp only [Kind.on, List.flatMap_cons, List.flatMap_nil, kr, kn]

omit [DecidableEq F] in
theorem starts_on {a : Ask F V} {r r' : Rec F V} (hf : ∀ f ∈ a.fields, r f = r' f) : a.starts r = a.starts r' := by
  unfold Ask.starts
  cases hs : a.state with
  | none => rfl
  | some s => simp only [Option.all_some, hf s.1 (by simp [Ask.fields, hs])]

omit [DecidableEq V] in
/-- **whole_list_same.** A list whose rows show every record, by no field of it, and whose mask hides none of `S`: two worlds in which it
looks the same have the same records, cut to `S`; so every function of them gives one answer. For a walk it is asked of the live records
and of those marked deleted. -/
theorem whole_list_same {list : Scope F V} {mask : F → Scope F V} {S : List F} (hl : list.sees (Cnd.blind []) = true)
    (hm : ∀ f ∈ S, (mask f).sees (Cnd.blind []) = true) {σ σ' : Snap F V} {l l' : List (Rec F V)}
    (hv : seen list mask σ l = seen list mask σ' l') : l.map (only S) = l'.map (only S) := by
  have key : ∀ (τ : Snap F V) (m : List (Rec F V)), (seen list mask τ m).map (only S) = m.map (only S) := fun τ m => by
    have hs : ∀ {s : Scope F V}, s.sees (Cnd.blind []) = true → ∀ r, s.sees (Cnd.ev τ r) = true := fun h r =>
      sees_known (known := []) (by simp) τ h
    simp only [seen, List.filter_eq_self.2 fun r _ => hs hl r, List.map_map]
    exact List.map_congr_left fun r _ => only_congr fun f hf => by simp [hs (hm f hf) r]
  rw [← key σ l, hv, key σ' l']

omit [DecidableEq V] in
/-- What `check` has asked when it stops nothing. -/
theorem check_none {e : Eyes F V} {a : Ask F V} (h : check e a = none) :
    (∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → (a.declared q k).isSome = true) ∧
      (∀ m, a.made = some m → ∀ f ∈ a.fields, (m f).isSome = true) ∧
      (∀ p ∈ a.facts, ∃ q ∈ a.questions, .fact p.1 ∈ q.reads ∧ q.own p.1 = none) ∧
      (a.made = none → ∀ f ∈ a.fields, (e.mask f).sees (Cnd.blind []) = true) ∧
      ∀ q ∈ a.questions, ∀ x ∈ q.inputs, x.told e (fun k => (a.declared q k).join) = true := by
  unfold check at h
  split at h
  swap
  · cases h
  next h1 =>
  split at h
  swap
  · cases h
  next h2 =>
  split at h
  swap
  · cases h
  next h3 =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h1 h2 h3
  refine ⟨fun q hq k hk => h1.1 q hq _ hk, fun m hm f hf => ?_, h2, fun hm f hf => ?_, h3.2⟩
  · have := h1.2; rw [hm] at this; exact List.all_eq_true.1 this f hf
  · rcases h3.1 with h | h
    · rw [hm] at h; cases h
    · exact h f hf

/-- An input that is told has one value in two worlds that look the same. -/
theorem value_same {e : Eyes F V} {d : ℕ → Option V} {x : Input F V} (h : x.told e d = true) {w w' : World F V} (hw : Fits e w)
    (hw' : Fits e w') (hl : Looks e w w') {v v' : Rec (Name F) V} (hv : ∀ n ∈ x.uses, v n = v' n) (hd : ∀ k, v (.fact k) = d k) :
    x.value w v = x.value w' v' := by
  have ho := only_congr hv
  obtain ⟨res, uses, src⟩ := x
  cases src with
  | term out => simp only [Input.value, ho]
  | walk fs out =>
    simp only [Input.told, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Input.value, ho, whole_list_same h.1 h.2 (hl.2 res).1, whole_list_same h.1 h.2 (hl.2 res).2]
  | list known present reads cols test out =>
    have hk : (fun k => only uses v (.fact k)) =
        fun k => only uses (start d .only (fun _ => none) (fun _ => none) fun _ => none) (.fact k) := funext fun k => by
      simp only [only, hd, start]
    have ht : (readOf known present reads cols test (only uses v)).told (e.full res) (e.list res) (e.cols res) = true := by
      rw [← h]; simp only [Input.told, readOf, hk]; rfl
    simp only [Input.value, ← ho, told_read_same ht (hw res) (hw' res) (hl.2 res).1]

/-- **trial_tells_only_seen.** Two worlds that look the same to the one who asks, one table, one set of rows in force, one declaration: one
answer, its refusals, rows, tests and fields included. -/
theorem trial_tells_only_seen {e : Eyes F V} {w w' : World F V} (hw : Fits e w) (hw' : Fits e w') (hl : Looks e w w')
    (a : Ask F V) : trial e w a = trial e w' a := by
  unfold trial
  cases hc : check e a with
  | some s => rfl
  | none =>
    obtain ⟨-, -, -, hm, hi⟩ := check_none hc
    have key : ∀ r r', (∀ f ∈ a.fields, r f = r' f) → answer w a r = answer w' a r' := fun r r' hf => by
      have hv := fun q hq x hx v v' h1 h2 => value_same (hi q hq x hx) hw hw' hl (v := v) (v' := v') h1 h2
      have hj := judged_on (d := fun q k => (a.declared q k).join) (fun _ _ _ _ => rfl) hf hv
      simp only [answer, starts_on hf, hj.2, hj.1 a.write fun q h => by simp [Ask.questions, h],
        hj.1 a.approved fun q h => by simp [Ask.questions, h]]
    cases hmade : a.made with
    | some m => exact key _ _ fun _ _ => rfl
    | none =>
      have h1 := hl.1
      have one : ∀ (τ : Snap F V) (r : Rec F V), seen e.get e.mask τ [r] = if e.get.sees (Cnd.ev τ r) then
          [fun f => if (e.mask f).sees (Cnd.ev τ r) then r f else none] else [] := fun τ r => by
        simp only [seen, List.filter_cons, List.filter_nil]; split <;> rfl
      rcases hs : w.stored with _ | r <;> rcases hs' : w'.stored with _ | r' <;>
        simp only [hs, hs', Option.toList, one] at h1 ⊢
      · split at h1
        · cases h1
        · next h => simp [h]
      · split at h1
        · cases h1
        · next h => simp [h]
      · split at h1 <;> split at h1
        · next a1 a2 =>
          simp only [a1, a2, ite_true]
          refine key r r' fun f hf => ?_
          have := congrFun (List.cons.inj h1).1 f
          have hs : ∀ (τ : Snap F V) (r : Rec F V), (e.mask f).sees (Cnd.ev τ r) = true := fun τ r =>
            sees_known (known := []) (by simp) τ (hm hmade f hf)
          simpa only [hs, ite_true] using this
        · cases h1
        · cases h1
        · next a1 a2 => simp [a1, a2]

/-- **stop_in_every_world.** Whether anything is computed at all is said by the rows, the table and the declarations: `check` takes no world. -/
theorem stop_in_every_world {e : Eyes F V} {a : Ask F V} {s : Stop F} : (∃ w, trial e w a = .stop s) ↔ ∀ w, trial e w a = .stop s := by
  have key : ∀ w, trial e w a = .stop s ↔ check e a = some s := fun w => by
    unfold trial
    cases check e a with
    | some t => simp
    | none =>
      simp only [reduceCtorEq, iff_false]
      split
      · simp [answer]
      · split
        · split <;> simp [answer]
        · simp
  simp only [key]
  exact ⟨fun ⟨_, h⟩ _ => h, fun h => ⟨⟨none, fun _ => [], fun _ => [], fun _ => none⟩, h ⟨none, fun _ => [], fun _ => [], fun _ => none⟩⟩⟩

/-- A field counts as changed when its value does, or when it is named and hidden from the subject. -/
theorem changed_iff {w : World F V} {a : Ask F V} {d : Question F V → ℕ → Option V} {r : Rec F V} {f : F} :
    f ∈ a.changed w d r ↔ (f ∈ a.sets.map (·.1) ∧ a.hides w d r f = true) ∨ r f ≠ after a.sets r f := by
  have hne : r f ≠ after a.sets r f → f ∈ a.sets.map (·.1) := fun hne => by
    by_contra hn
    refine hne ?_
    have : a.sets.find? (fun p => decide (p.1 = f)) = none := List.find?_eq_none.2 fun p hp => by
      simpa using fun e => hn (List.mem_map.2 ⟨p, hp, e⟩)
    simp [after, this]
  simp only [Ask.changed, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-- **edits_of_the_write.** The fields that a question is about are the changed set of the write (`HookSetEdit.edits`, `p10_reads`), when
`edits` are the declared fields but those that a hook sets, the field of the action `m` and its `Input`, and no field is hidden from the
subject. -/
theorem edits_of_the_write {w : World F V} {a : Ask F V} {d : Question F V → ℕ → Option V} {r : Rec F V} {q : Question F V}
    {s : Z0laws.HookSetEdit.Res F} {m : Z0laws.HookSetEdit.Mv F} (hl : a.look = [])
    (hq : ∀ f, f ∈ q.edits ↔ f ∈ s.fields ∧ s.hookSet f = false ∧ m.field ≠ some f ∧ f ∉ m.input) (f : F) :
    f ∈ a.edited w d r q ↔ f ∈ Z0laws.HookSetEdit.edits s s.hookSet m r (after a.sets r) := by
  have := changed_iff (w := w) (a := a) (d := d) (r := r) (f := f)
  simp only [hl, Ask.hides, List.any_nil, Bool.false_eq_true, and_false, false_or] at this
  rw [Z0laws.HookSetEdit.p10_reads, Ask.edited, List.mem_filter, this, decide_eq_true_eq, hq]
  tauto

/-- The rows let the write through: on each record that it is judged on, for each question that it asks, an allow row is TRUE, every
deny row is FALSE, and each field of the question that it changes, or names though the subject cannot see it, is given by an allow row that
is TRUE. `act` are the facts of the real request, `r` the record it finds, `n` the one it leaves. -/
def Admits (w : World F V) (a : Ask F V) (act : Question F V → ℕ → Option V) (r n : Rec F V) : Prop :=
  ∀ x ∈ a.kind.on r n, ∀ q ∈ a.write, a.asks w act r q = true → ∀ val, val = vals w q (act q) a.kind r n x →
    (∃ p ∈ q.rows, p.allow = true ∧ val p = some true) ∧ (∀ p ∈ q.rows, p.allow = false → val p = some false) ∧
      ∀ f ∈ q.edits, (f ∈ a.sets.map (·.1) ∧ a.hides w act r f = true) ∨ r f ≠ n f →
        ∃ p ∈ q.rows, p.allow = true ∧ val p = some true ∧ p.gives (.here f) = true

/-- **trial_is_the_write.** The trial has computed. The real request has the facts that were declared (`act`), and finds the record `r`: the
stored one, or one that agrees with what she made up, in the SAME world: a record that she makes up is not in the lists that the inputs
read, and the write on it, once it is stored, may count it (`made_up_record_is_not_counted`). Then all that the trial said is what the
judge, record by record, says of that request, and every word is `allowed` exactly when the rows let it through.

Of the refusal that the write itself answers: the effect is this one always; the row is this one only where the request alone is not
refused. It is refused alone by a deny row, or because no allow row that may match it is there or gives a field that changes; the write
then names its row by the stored record, whichever record the first word that is not `allowed` is of. -/
theorem trial_is_the_write {e : Eyes F V} {w : World F V} {a : Ask F V} {st : Bool} {wr ap lk : List (Said F)}
    (ht : trial e w a = .told st wr ap lk) {r : Rec F V}
    (hr : match a.made with
      | some m => ∀ f v, m f = some v → r f = v
      | none => w.stored = some r)
    {act : Question F V → ℕ → Option V} (ha : ∀ q ∈ a.questions, ∀ k v, a.declared q k = some v → act q k = v) :
    st = a.starts r ∧ wr = judged w a act r a.write ∧ ap = judged w a act r a.approved ∧ lk = looked w a act r ∧
      ((∀ s ∈ wr, s.word = .allowed) ↔ Admits w a act r (after a.sets r)) := by
  unfold trial at ht
  cases hc : check e a with
  | some s => simp [hc] at ht
  | none =>
    obtain ⟨hd, hm, -, -, -⟩ := check_none hc
    simp only [hc] at ht
    have hans : ∃ r', (∀ f ∈ a.fields, r' f = r f) ∧ answer w a r' = .told st wr ap lk := by
      cases hmade : a.made with
      | some m =>
        simp only [hmade] at ht hr
        refine ⟨_, fun f hf => ?_, ht⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hm m hmade f hf)
        simp [hv, hr f v hv]
      | none =>
        simp only [hmade] at ht hr
        simp only [hr] at ht
        split at ht
        · exact ⟨r, fun _ _ => rfl, ht⟩
        · cases ht
    obtain ⟨r', hf, ht⟩ := hans
    have hj := judged_on (w := w) (w' := w) (d := fun q k => (a.declared q k).join) (d' := act)
      (fun q hq k hk => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hd q hq k hk)
        simp [hv, ha q hq k v hv]) hf
      (fun q _ x _ v v' h1 _ => by simp only [Input.value, only_congr h1])
    simp only [answer, Answer.told.injEq, starts_on hf, hj.2, hj.1 a.write fun q h => by simp [Ask.questions, h],
      hj.1 a.approved fun q h => by simp [Ask.questions, h]] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    refine ⟨h1.symm, h2.symm, h3.symm, h4.symm, ?_⟩
    rw [← h2]
    have hs : (∀ s ∈ judged w a act r a.write, s.word = .allowed) ↔ ∀ x ∈ a.kind.on r (after a.sets r), ∀ q ∈ a.write,
        a.asks w act r q = true → (judge w q (act q) a.kind (a.edited w act r q) a.shown r (after a.sets r) x).word = .allowed := by
      simp only [judged, List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨fun h x hx q hq hk => h _ ⟨x, hx, q, ⟨hq, hk⟩, rfl⟩, fun h s ⟨x, hx, q, ⟨hq, hk⟩, e⟩ => e ▸ h x hx q hq hk⟩
    rw [hs]
    simp only [Admits, forall_eq]
    refine ⟨fun h x hx q hq hk => ?_, fun h x hx q hq hk => ?_⟩
    · have := (Untouched.allowed_iff _ _ _).1 (h x hx q hq hk)
      exact ⟨this.1, this.2.1, fun f he hc => this.2.2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨changed_iff.2 hc, by simpa using he⟩))⟩
    · refine (Untouched.allowed_iff _ _ _).2 ⟨(h x hx q hq hk).1, (h x hx q hq hk).2.1, fun g hg => ?_⟩
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
      obtain ⟨hc, he⟩ := List.mem_filter.1 hf'
      exact (h x hx q hq hk).2.2 f (by simpa using he) (changed_iff.1 hc)

/-- **nothing_unsaid.** Nothing is taken for granted: where anything is computed, each fact that is read is declared, and so is each field read of a
record that she makes up; and each fact that is declared is read. -/
theorem nothing_unsaid {e : Eyes F V} {w : World F V} {a : Ask F V} (h : ∀ s, trial e w a ≠ .stop s) :
    (∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → (a.declared q k).isSome = true) ∧
      (∀ m, a.made = some m → ∀ f ∈ a.fields, (m f).isSome = true) ∧
      ∀ p ∈ a.facts, ∃ q ∈ a.questions, .fact p.1 ∈ q.reads ∧ q.own p.1 = none := by
  have hc : check e a = none := by
    cases hc : check e a with
    | none => rfl
    | some s => exact absurd (by simp [trial, hc]) (h s)
  exact ⟨(check_none hc).1, (check_none hc).2.1, (check_none hc).2.2.1⟩

end Judge

/-! ## Witnesses and controls

Bob (2) asks; the asker (Lan) sees a bill, its status (1) and who made it (6), and not its amount (8). -/

def is (n : Name ℕ) (vs : List ℕ) : Cnd (Name ℕ) ℕ := .test ⟨[n], false, fun _ r => (r n).map fun x => decide (x ∈ vs)⟩
def upTo (n : Name ℕ) (c : ℕ) : Cnd (Name ℕ) ℕ := .test ⟨[n], false, fun _ r => (r n).map fun x => decide (x ≤ c)⟩
def yes : Cnd (Name ℕ) ℕ := .test ⟨[], false, fun _ _ => some true⟩
def allow (c : Cnd (Name ℕ) ℕ) (fields : Option (List ℕ) := none) : Untouched.Row (Name ℕ) ℕ := ⟨true, c, fields.map (·.map .here), false⟩
def deny (c : Cnd (Name ℕ) ℕ) : Untouched.Row (Name ℕ) ℕ := ⟨false, c, none, false⟩

def words (x : Answer ℕ) : List Word := match x with | .told _ l _ _ => l.map (·.word) | _ => []
def names (x : Answer ℕ) : List (Option ℕ) := match x with | .told _ l _ _ => l.map (·.row) | _ => []

def closed : Scope ℕ ℕ := ⟨always false, always false⟩
def lan : Eyes ℕ ℕ := ⟨open_, maskOf 8 closed, fun _ => open_, fun _ => showAll, fun _ => []⟩
def bill (amount : Option ℕ) : Rec ℕ ℕ := fun f => if f = 8 then amount else if f = 1 then some 1 else if f = 6 then some 3 else none
def withBill (amount : Option ℕ) : World ℕ ℕ := { stored := some (bill amount), live := fun _ => [] }

theorem bills_look (m m' : Option ℕ) : Looks lan (withBill m) (withBill m') := by
  refine ⟨seen_one rfl rfl fun f => ?_, fun _ => ⟨rfl, rfl⟩⟩
  by_cases h : f = 8
  · subst h; rfl
  · simp [lan, maskOf, h, bill, open_sees]

/-- A question with these rows and inputs, about these fields. -/
def quest (rows : List (Untouched.Row (Name ℕ) ℕ)) (inputs : List (Input ℕ ℕ) := []) (edits : List ℕ := []) : Question ℕ ℕ :=
  { rows := rows, inputs := inputs, edits := edits }

/-- How many records a read of a list picked. -/
def howMany (_ : Rec (Name ℕ) ℕ) (l : Option (List (Rec ℕ ℕ))) : Option ℕ := l.map (·.length)
/-- How many records of the list `res` have the value of the fact `k` in the field `f`; with no value it is UNKNOWN on each. -/
def about (res k f : ℕ) : Input ℕ ℕ :=
  ⟨res, [.fact k], .list (fun d => (d k).toList.map (f, ·)) [] [] [] (fun e _ => (e (.fact k)).map fun _ => true) howMany⟩
/-- The memberships of the one who asks, in list 0. -/
def teams : Input ℕ ℕ := about 0 0 0
/-- The members of team 1, those marked deleted too: a function of the whole list, by the field 1. -/
def ever : Input ℕ ℕ := ⟨0, [], .walk [1] fun _ l d => some ((l ++ d).filter fun r => r 1 == some 1).length⟩

/-- **told_witness.** The law is not empty: two worlds that differ in the amount, which is hidden from her, and one answer: Bob, who
is in a team, may move the bill from status 1 to 2, by the first row, and would see its status. The table reads a fact, `$old`, `$new`, a
count of his memberships and a walk. -/
theorem told_witness :
    let q := quest [allow (.and (.and (is (.old 1) [1]) (is (.new 1) [2])) (.not (upTo (.input 0) 0))), deny (upTo (.input 1) 0)] [teams, ever]
    let a : Ask ℕ ℕ := { sets := [(1, some 2)], state := some (1, [1]), facts := [(0, some 2)], write := [q],
                         look := [quest [allow yes (some [1])]], shown := [1, 8] }
    let e := { lan with full := fun _ => [0] }
    let w (m : ℕ) : World ℕ ℕ := { withBill (some m) with live := fun _ => [member 2 1] }
    let one : Said ℕ := ⟨.allowed, some 0, [[some true, some true, some false], [some false]], [1, 8]⟩
    trial e (w 50) a = .told true [one, one] [] [⟨.allowed, some 0, [[some true]], [1]⟩] ∧ trial e (w 500) a = trial e (w 50) a ∧
      w 50 ≠ w 500 := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := congrArg (fun w => w.stored.bind (· 8)) h
  revert this; decide

/-- **rows_witness.** The row that decides: of a refusal the deny row that is TRUE (`some 1`), or none, the default; of "cannot be told" the deny
row that is UNKNOWN before the allow row that is. The bill has no amount. -/
theorem rows_witness :
    let on (rows : List (Untouched.Row (Name ℕ) ℕ)) := trial { lan with mask := showAll } (withBill none) { kind := .only, write := [quest rows] }
    let what rows := (words (on rows), names (on rows))
    what [allow yes, deny (is (.here 1) [1])] = ([.refused], [some 1]) ∧ what [allow (is (.here 1) [2])] = ([.refused], [none]) ∧
      what [allow (upTo (.here 8) 1), allow yes, deny (upTo (.here 8) 1)] = ([.untold], [some 2]) ∧
      what [allow (is (.here 1) [2]), allow (upTo (.here 8) 1)] = ([.untold], [some 1]) := by decide

/-! ### What the write asks -/

/-- She sees every field. -/
def boss : Eyes ℕ ℕ := { lan with mask := showAll }

/-- **action_changes_no_field.** Bob may take the step (status 1 to 2) by a row that lists the amount alone, for it is meant for the patch too. An
action is asked about no field, and so is a create: allowed. Asked about every field that changes, both are refused. -/
theorem action_changes_no_field :
    let a (k : Kind) (edits : List ℕ) : Ask ℕ ℕ := { kind := k, sets := [(1, some 2)], write := [quest [allow yes (some [8])] [] edits] }
    let on (k : Kind) (edits : List ℕ) := words (trial boss (withBill (some 50)) (a k edits))
    on .write [] = [.allowed, .allowed] ∧ on .create [] = [.allowed] ∧
      on .write [1, 8] = [.refused, .refused] ∧ on .create [1, 8] = [.refused] := by decide

/-- **no_edit_no_question.** Bob may take the step and may not patch. He sends the amount with it: where it is the stored one there is no edit, the
patch is not asked, and he is allowed. Asked always, it refuses him. With another amount it is asked, and it refuses. -/
theorem no_edit_no_question :
    let plain : Question ℕ ℕ := { quest [] [] [8] with asked := fun _ S => !S.isEmpty }
    let a (q : Question ℕ ℕ) (amount : ℕ) : Ask ℕ ℕ := { sets := [(1, some 2), (8, some amount)], write := [quest [allow yes], q] }
    let on (q : Question ℕ ℕ) (amount : ℕ) := words (trial boss (withBill (some 50)) (a q amount))
    on plain 50 = [.allowed, .allowed] ∧ on { plain with asked := fun _ _ => true } 50 = [.allowed, .refused, .allowed, .refused] ∧
      on plain 60 = [.allowed, .refused, .allowed, .refused] := by decide

/-- **hidden_field_changes_by_name.** Bob may patch the status alone, and cannot see the amount. He sends the amount that is stored: it counts as
changed, and he is refused, as he is with any other. Compared by value (here: as one who sees it) he is allowed, and learns it. -/
theorem hidden_field_changes_by_name :
    let a (sees : List ℕ) (amount : ℕ) : Ask ℕ ℕ :=
      { sets := [(8, some amount)], write := [quest [allow yes (some [1])] [] [1, 8]], look := [quest [allow yes (some sees)]] }
    let on (sees : List ℕ) (amount : ℕ) := words (trial boss (withBill (some 50)) (a sees amount))
    on [1] 50 = [.refused, .refused] ∧ on [1] 60 = [.refused, .refused] ∧ on [1, 8] 50 = [.allowed, .allowed] := by decide

/-- **left_record_first.** Two questions, a step and an edit beside it. The step is refused on the record that is found (row 1), the edit on the
one that is left (row 2). The first refusal is the one of the record that is left; question by question it would be the other. -/
theorem left_record_first :
    let step := quest [allow yes, deny (is (.here 1) [1])]
    let plain := quest [allow yes, allow yes, deny (is (.here 8) [60])] [] [8]
    let r := bill (some 50)
    let a : Ask ℕ ℕ := { sets := [(1, some 2), (8, some 60)], write := [step, plain] }
    let x := trial boss (withBill (some 50)) a
    (words x).zip (names x) = [(.allowed, some 0), (.refused, some 2), (.refused, some 1), (.allowed, some 0)] ∧
      (a.write.flatMap fun q => (judged (withBill (some 50)) a (fun _ _ => none) r [q]).map fun s => (s.word, s.row)) =
        [(.allowed, some 0), (.refused, some 1), (.refused, some 2), (.allowed, some 0)] := by decide

/-- **get_has_no_old.** A deny row that forgets to say for which action: "`$old.status` is 2". A get has no `$old`: the row is UNKNOWN, and Bob
sees nothing. Judged as the write is, the trial would show him the status. The same of `$new`, and of `$old` for a create. -/
theorem get_has_no_old :
    let frozen := quest [allow yes, deny (is (.old 1) [2])]
    let coming := quest [allow (is (.new 1) [2])]
    let d (_ : ℕ) : Option ℕ := none
    let r := bill none
    let n := after [(1, some 2)] r
    let on (q : Question ℕ ℕ) (k : Kind) := (judge (withBill none) q d k [] [1] r n r).fields
    (match trial boss (withBill none) { sets := [(1, some 2)], write := [quest [allow yes]], look := [frozen, coming], shown := [1] } with
      | .told _ _ _ l => l.map fun s => (s.word, s.fields)
      | _ => []) = [(.untold, []), (.untold, [])] ∧ on frozen .write = [1] ∧ on coming .write = [1] ∧
      words (trial boss (withBill none) { kind := .create, sets := [(1, some 2)], write := [frozen] }) = [.untold] := by decide

/-! ### What she could not read -/

/-- **other_eyes_tell.** The premise asked of other eyes than hers and by other rows than those in force: of Bob, who sees the amount, or by the
mask of the draft that is tried, which shows it. She learns whether it is over 100. -/
theorem other_eyes_tell :
    let a : Ask ℕ ℕ := { write := [quest [allow (upTo (.here 8) 100)]] }
    Looks lan (withBill (some 50)) (withBill (some 500)) ∧
      trial boss (withBill (some 50)) a ≠ trial boss (withBill (some 500)) a ∧ check lan a = some (.untold [8] [[]]) :=
  ⟨bills_look _ _, by decide, by decide⟩

/-- **new_is_a_probe.** Bob may change the status alone, and no condition reads the amount. With 80 as the new amount he is allowed where it is
80, and refused where it is 79. An update that sets the amount though the body leaves it out (here: to nothing) tells the same of
one that is empty. Without the fields of `sets` the premise holds in both. -/
theorem new_is_a_probe :
    let a (v : Option ℕ) : Ask ℕ ℕ := { sets := [(8, v)], write := [quest [allow yes (some [1])] [] [1, 8]] }
    let tells (v m m' : Option ℕ) : Prop := Looks lan (withBill m) (withBill m') ∧ check lan { a v with sets := [] } = none ∧
      answer (withBill m) (a v) (bill m) ≠ answer (withBill m') (a v) (bill m') ∧ check lan (a v) = some (.untold [8] [[]])
    tells (some 80) (some 80) (some 79) ∧ tells none none (some 5) :=
  ⟨⟨bills_look _ _, by decide, by decide, by decide⟩, bills_look _ _, by decide, by decide, by decide⟩

/-- **kept_field_stops_nobody.** An owner sees every field but a secret (9). An update that leaves the secret out KEEPS it, so it is not among the
fields that are set, and she is told. Counted as emptied, it would stop every update that she tries. -/
theorem kept_field_stops_nobody :
    let owner := { lan with mask := maskOf 9 closed }
    let a (sets : List (ℕ × Option ℕ)) : Ask ℕ ℕ := { sets := sets, write := [quest [allow yes] [] [1, 8, 9]] }
    words (trial owner (withBill (some 50)) (a [(1, some 2), (8, none)])) = [.allowed, .allowed] ∧
      check owner (a [(1, some 2), (8, none), (9, none)]) = some (.untold [9] [[]]) := by decide

/-- **state_is_read.** The action starts from the value 1 of a field that is hidden from her: "it does not take this step" says that it is not 1. -/
theorem state_is_read :
    let a : Ask ℕ ℕ := { state := some (8, [1]), write := [quest [allow yes]] }
    Looks lan (withBill (some 1)) (withBill (some 2)) ∧ check lan { a with state := none } = none ∧
      answer (withBill (some 1)) a (bill (some 1)) ≠ answer (withBill (some 2)) a (bill (some 2)) ∧
      check lan a = some (.untold [8] [[]]) :=
  ⟨bills_look _ _, by decide, by decide, by decide⟩

/-- **premise_by_data_tells.** A field is shown to her while it is empty. Asked of the record, the premise holds where it is, and not where it is
hidden: that nothing is computed says that there is a value. By the rows it holds in neither. -/
theorem premise_by_data_tells :
    let e := { lan with mask := maskOf 8 ⟨isNull 8, always false⟩ }
    let a : Ask ℕ ℕ := { write := [quest [allow (upTo (.here 8) 100)]] }
    Looks e (withBill none) (withBill (some 5)) ∧ (e.mask 8).sees (Cnd.ev σ0 (bill none)) = true ∧
      (e.mask 8).sees (Cnd.ev σ0 (bill (some 5))) = false ∧ check e a = some (.untold [8] [[]]) := by
  refine ⟨⟨seen_one rfl rfl fun f => ?_, fun _ => ⟨rfl, rfl⟩⟩, by decide, by decide, by decide⟩
  by_cases h : f = 8
  · subst h; decide
  · simp [maskOf, h, bill, open_sees]

/-- **about_bob_is_not_about_her.** A count of one's own memberships may be told by decision, as it is about the one who asks
(`own_read_of_own_records`: its two premises hold here). Tried as Bob it is about Bob: her list hides a membership of his that is
under review (4), and the count has it. -/
theorem about_bob_is_not_about_her :
    let e := { lan with list := fun _ => ⟨always true, .not (isNull 4)⟩, full := fun _ => required }
    let a : Ask ℕ ℕ := { facts := [(0, some 2)], write := [quest [allow yes, deny (upTo (.input 0) 0)] [teams]] }
    let w (l : List (Rec ℕ ℕ)) : World ℕ ℕ := { withBill none with live := fun _ => l }
    let R : Read ℕ ℕ := { known := [(0, 2)], rest := always true }
    R.firm required = true ∧ R.rest.plain = true ∧ Fits e (w []) ∧ Fits e (w [member 2 1 (some 1)]) ∧
      Looks e (w []) (w [member 2 1 (some 1)]) ∧
      answer (w []) a (bill none) ≠ answer (w [member 2 1 (some 1)]) a (bill none) ∧ check e a = some (.untold [] [[false]]) :=
  ⟨by decide, by decide, fun _ => (by decide : Full required []), fun _ => (by decide : Full required [member 2 1 (some 1)]),
    ⟨rfl, fun _ => ⟨seen_eq ⟨rfl, rfl⟩, rfl⟩⟩, by decide, by decide⟩

/-- **uncited_votes_are_not_read.** "Refused with no approval cited (the fact 3), or with none that agrees." She cites none and may not list the
approvals (list 1): the count of the votes stops the trial, though the row is TRUE whatever it is. With that input put in as one that
reads nothing and has no value, it is told: refused, and allowed once a vote is there, so it waits for one. -/
theorem uncited_votes_are_not_read :
    let e := { lan with list := fun s => if s = 1 then closed else open_ }
    let put (n : Option ℕ) : Input ℕ ℕ := ⟨1, [], .term fun _ => n⟩
    let none_ : Cnd (Name ℕ) ℕ := .test ⟨[.fact 3], false, fun _ r => some (r (.fact 3)).isNone⟩
    let q (x : Input ℕ ℕ) := quest [allow yes, deny (.or none_ (upTo (.input 0) 0))] [x]
    let a (x : Input ℕ ℕ) : Ask ℕ ℕ := { facts := [(3, none)], write := [q x],
                                         approved := [{ q (put (some 9)) with own := fun k => if k = 3 then some (some 0) else none }] }
    check e (a (about 1 3 9)) = some (.untold [] [[false], [true]]) ∧
      (match trial e (withBill none) (a (put none)) with
        | .told _ l m _ => (l.map (·.word), m.map (·.word))
        | _ => ([], [])) = ([.refused, .refused], [.allowed, .allowed]) := by decide

/-- **empty_fact_picks_nobody.** A visitor has no id. "Their memberships" are UNKNOWN on every record, and the count has no value. With the test
dropped, for there is no value to compare with, it is everybody's. -/
theorem empty_fact_picks_nobody :
    let w : World ℕ ℕ := { withBill none with live := fun _ => [member 7 1, member 8 1] }
    let dropped : Input ℕ ℕ := ⟨0, [.fact 0], .list (fun d => (d 0).toList.map (0, ·)) [] [] [] (fun _ _ => some true) howMany⟩
    teams.value w (fun _ => none) = none ∧ dropped.value w (fun _ => none) = some 2 := by decide

/-- **walk_needs_the_whole_list.** Controls of `whole_list_same`: a walk through a record marked deleted, where her two lists of the LIVE
records are the same and those marked deleted are not; and one by a field that the list hides from her. -/
theorem walk_needs_the_whole_list :
    let a : Ask ℕ ℕ := { write := [quest [allow (upTo (.input 0) 0)] [ever]] }
    let gone : World ℕ ℕ := { withBill none with dead := fun _ => [member 2 1] }
    let team (t : ℕ) : World ℕ ℕ := { withBill none with live := fun _ => [member 2 t] }
    let e := { lan with cols := fun _ => maskOf 1 closed }
    ((∀ s, seen (lan.list s) (lan.cols s) σ0 ((withBill none).live s) = seen (lan.list s) (lan.cols s) σ0 (gone.live s)) ∧
      check lan a = none ∧ trial lan (withBill none) a ≠ trial lan gone a ∧ ¬ Looks lan (withBill none) gone) ∧
      Looks e (team 1) (team 5) ∧ answer (team 1) a (bill none) ≠ answer (team 5) a (bill none) ∧
      check e a = some (.untold [] [[false]]) := by
  refine ⟨⟨fun _ => rfl, by decide, by decide, fun h => ?_⟩, ⟨rfl, fun _ => ⟨seen_one rfl rfl fun f => ?_, rfl⟩⟩, by decide, by decide⟩
  · have := congrArg List.length (h.2 0).2
    revert this; decide
  · by_cases h : f = 1
    · subst h; rfl
    · simp [maskOf, h, member, open_sees]

/-! ### What she did not say -/

/-- **not_declared_is_not_false.** "Only an owner" (the fact 2). She says nothing of it: 400. Taken for "no owner" the trial refuses Bob, who
is one, and the write lets him through. The same of a field of a record that she makes up: a bill with no amount said, taken for one that has
none. A fact that no row reads (5), or that the trial puts in itself (2, `own`), is 400 too: she would think that hers counts. -/
theorem not_declared_is_not_false :
    let q := quest [allow yes, deny (.not (is (.fact 2) [1]))]
    let a (facts : List (ℕ × Option ℕ)) : Ask ℕ ℕ := { facts := facts, write := [q] }
    let b (amount : Option (Option ℕ)) : Ask ℕ ℕ :=
      { made := some fun f => if f = 8 then amount else some none, write := [quest [allow (upTo (.here 8) 100)]] }
    let w := withBill none
    check lan (a []) = some .missing ∧ words (trial lan w (a [(2, some 0)])) = [.refused, .refused] ∧
      words (trial lan w (a [(2, some 1)])) = [.allowed, .allowed] ∧ check lan (a [(2, some 1), (5, some 1)]) = some .unread ∧
      check lan { a [(2, some 0)] with write := [{ q with own := fun _ => some (some 1) }] } = some .unread ∧
      check lan (b none) = some .missing ∧ words (trial lan w (b (some none))) = [.untold, .untold] ∧
      words (trial lan w (b (some (some 50)))) = [.allowed, .allowed] := by decide

/-- **judged_as_it_is_too.** Bob may write bills of up to 100. A bill of 500 that he makes 50: the record that he leaves is in the set, the one
that he finds is not. Judged on the first alone, as a create is, the trial says "allowed", and the write is refused. -/
theorem judged_as_it_is_too :
    let a (k : Kind) : Ask ℕ ℕ := { kind := k, made := some fun f => some (bill (some 500) f), sets := [(8, some 50)],
                                    write := [quest [allow (upTo (.here 8) 100)]] }
    words (trial lan (withBill none) (a .write)) = [.allowed, .refused] ∧ words (trial lan (withBill none) (a .create)) = [.allowed] := by decide

/-- **made_up_record_is_not_counted.** "At most two bills of one maker" (6), and Bob has two. She makes up his third: the count is of the records that
are there, so the trial allows it. Stored, the bill is among those counted, and the write is refused. -/
theorem made_up_record_is_not_counted :
    let bobs : Rec ℕ ℕ := fun f => if f = 6 then some 2 else none
    let e := { lan with full := fun _ => [6] }
    let a (made : Bool) : Ask ℕ ℕ := { made := if made then some fun f => some (bobs f) else none, facts := [(0, some 2)],
                                       write := [quest [allow (upTo (.input 0) 2)] [about 0 0 6]] }
    words (trial e { withBill none with live := fun _ => [bobs, bobs] } (a true)) = [.allowed, .allowed] ∧
      words (trial e { withBill none with stored := some bobs, live := fun _ => [bobs, bobs, bobs] } (a false)) = [.refused, .refused] := by decide

end Z0Laws.Trial

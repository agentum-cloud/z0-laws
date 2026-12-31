import Mathlib.Tactic
import Z0laws.Untouched

/-!
# Trial: a rule tried as another person tells only what the one who tries it could read

Lan asks what a table says of a request that Bob would make: the table in force, a saved one or a draft. z0 answers with the judge of a
real write, and nothing is written. Bob's id is a fact of the request; the EYES are Lan's.

Model. A condition names a fact of the request, a field of the record in hand, of `$old`, of `$new`, or an input (`Name`); one that reads
other records does it through an input. An input is a term, a read of a list (`Controls.Read`) or a walk, any function of a whole list,
the records marked deleted too (`Source`). A question is the rows for one action with the inputs that they reach, in order; a write may ask
several, the approval asks them again with the votes put in, and a get's rows give the fields that Bob would see (`Ask`). `answer` is the
judge on each record that a write is judged on (`Kind.on`): the word, the row that decided, the value of each test (`near` is chosen
from them), the fields. The trial is allowed when each word of `write` is, waits when it is not and each word of `approved` is, else is
refused or cannot be told by the first word that is not `allowed`. `check` is the premise, and takes no world: every fact that is read is
declared, and every declared one read; every field of the stored record that is read is shown by Lan's rows in force, whatever the record;
every input is told to Lan. A stored record that her get does not show answers as one that is not there.

Laws.
* `trial_tells_only_seen`: two worlds that look the same to her (`Looks`) give one answer, all of it. `stop_in_every_world`: whether it is
  computed, and why not, is one answer for all worlds.
* `whole_list_same`: a list whose rows show every record by no field of it, those marked deleted too, and whose mask hides none of the fields
  `S`: the lists cut to `S` are equal, so any function of them is.
* `trial_is_the_write`: with facts that are those of the real request, and the record as it is, each word, row, test and field is what the
  judge of the write says; every word is `allowed` exactly when the rows let the write through (`Admits`), on the record that it leaves
  AND on the one that it finds.
* `nothing_unsaid`: what is read is declared, and what is declared is read.

Witness `told_witness`. Controls: `other_eyes_tell`, `new_is_a_probe`, `state_is_read`, `premise_by_data_tells`,
`about_bob_is_not_about_her`, `walk_needs_the_whole_list`, `uncited_votes_are_not_read`, `not_declared_is_not_false`,
`judged_as_it_is_too`. That the writers of a record, read from the store, tell of another's id: `Controls.other_writers_test_names_a_person`;
here they are a fact, declared like any other.

What the implementation must do (each a test):
* the fields that are read are those in every condition of every question and of the inputs that it reaches, `$old` and `$new` too; the state;
  and every field that the write sets. An update sets ALL that it may write: what the body leaves out, it empties;
* the mask is of Lan's get by the rows in force, asked by the facts about her alone; it may leave the get's scope out, as the record is asked
  of that scope afterwards. A field that no answer holds is never shown;
* a list is asked as Lan, a value in the read (`$actor.id`) is Bob's; the ways to be told by decision, for the caller's own records, are off;
* an input that counts the votes on a cited request, with none cited, reads nothing;
* the inputs are all that the rows reach; the trial's facts, record and `new` are made by the code of the write (defaults, generated fields).

Not claimed. Who may ask; what stands outside the rows, by which a write that was told "allowed" may be refused: the state, said beside the
words; a hook, a constraint, the scope of a token, an action only its handler may do; a change of the record, the data, the table or the facts
since. The order of a list, the time an answer takes, SQL. A test in a row that reads other data by itself, not through an input.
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
is a `Controls.Read` of the live ones: the values in `known` are of facts and literals alone. A `walk` is any function of
the whole list, the records marked deleted too, by the fields `fields`: a path along an edge. -/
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
the action). The second question of an approval has the same rows, the inputs that count votes put in as constants. -/
structure Question (F V : Type) where
  rows : List (Untouched.Row (Name F) V)
  inputs : List (Input F V) := []
  own : ℕ → Option (Option V) := fun _ => none

/-- On which records a request is judged: a create on the one it leaves; a write on that one, then on the one it finds; a delete and a
get on the one they find. -/
inductive Kind | create | write | only
  deriving DecidableEq

/-- What the asker declares. A value of `none` is "declared empty", and a name that is not there is not declared. `made` is a record
that she makes up; without it the stored one is asked about. `sets` is `new`: each field that the write sets, also one that
an update EMPTIES because the body leaves it out. `state` is the field that the action needs, and the values it may start from.
`look` asks what a get shows, of the fields `shown`. -/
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

/-- The stored record asked about, if there is one, the live records of each resource, those marked deleted, and all other data. -/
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
  | .old f => r f
  | .new f => if k = .only then none else n f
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
and the fields that are open. -/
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
    fields := shown.filter fun f => opens q.rows val (.here f) }

def Kind.on (k : Kind) (r n : Rec F V) : List (Rec F V) :=
  match k with
  | .create => [n]
  | .write => [n, r]
  | .only => [r]

/-- The record that the write leaves. -/
def after (sets : List (F × Option V)) (r : Rec F V) : Rec F V := fun f =>
  match sets.find? fun p => p.1 = f with
  | some p => p.2
  | none => r f

/-- The fields named in `new` that it changes. -/
def changed (sets : List (F × Option V)) (r : Rec F V) : List F :=
  (sets.map (·.1)).filter fun f => decide (r f ≠ after sets r f)

def judged (w : World F V) (a : Ask F V) (d : Question F V → ℕ → Option V) (S : List F) (r : Rec F V)
    (qs : List (Question F V)) : List (Said F) :=
  qs.flatMap fun q => (a.kind.on r (after a.sets r)).map (judge w q (d q) a.kind S a.shown r (after a.sets r))

/-! ## The trial -/

/-- Why nothing is computed: a name that is read is not declared, a fact is declared and not read (both 400), or something is read that
she could not read (422). -/
inductive Stop | missing | unread | untold
  deriving DecidableEq

inductive Answer (F : Type)
  | stop (s : Stop)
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
def check (e : Eyes F V) (a : Ask F V) : Option Stop :=
  if (a.questions.all fun q => q.reads.all fun
      | .fact k => (a.declared q k).isSome
      | _ => true) && (a.made.all fun m => a.fields.all fun f => (m f).isSome) then
    if a.facts.all fun p => decide (∃ q ∈ a.questions, .fact p.1 ∈ q.reads) then
      if (a.made.isSome || a.fields.all fun f => (e.mask f).sees (Cnd.blind [])) &&
          a.questions.all fun q => q.inputs.all (Input.told e fun k => (a.declared q k).join) then none
      else some .untold
    else some .unread
  else some .missing

/-- The state lets the action start. -/
def Ask.starts (a : Ask F V) (r : Rec F V) : Bool := a.state.all fun s => decide (∃ v ∈ s.2, r s.1 = some v)

/-- What is said once the premise holds. -/
def answer (w : World F V) (a : Ask F V) (r : Rec F V) : Answer F :=
  let d := fun q k => (a.declared q k).join
  .told (a.starts r) (judged w a d (changed a.sets r) r a.write) (judged w a d (changed a.sets r) r a.approved)
    (judged w a d [] r a.look)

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

theorem changed_on {sets : List (F × Option V)} {r r' : Rec F V} (h : ∀ f ∈ sets.map (·.1), r f = r' f) :
    changed sets r = changed sets r' :=
  List.filter_congr fun f hf => by rw [after_on (h f hf), h f hf]

/-- All that a trial computes hangs on the names that it reads: two worlds, two records and two requests that agree on them get one
answer. Both laws are this lemma. -/
theorem judged_on {w w' : World F V} {a : Ask F V} {d d' : Question F V → ℕ → Option V} {r r' : Rec F V} {S : List F}
    (hd : ∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → d q k = d' q k) (hf : ∀ f ∈ a.fields, r f = r' f)
    (hv : ∀ q ∈ a.questions, ∀ x ∈ q.inputs, ∀ e e' : Rec (Name F) V, (∀ n ∈ x.uses, e n = e' n) →
      (∀ k, e (.fact k) = d q k) → x.value w e = x.value w' e')
    {qs : List (Question F V)} (hq : ∀ q ∈ qs, q ∈ a.questions) : judged w a d S r qs = judged w' a d' S r' qs := by
  have key : ∀ q ∈ qs, ∀ x x' : Rec F V, (∀ f ∈ a.fields, x f = x' f) →
      judge w q (d q) a.kind S a.shown r (after a.sets r) x = judge w' q (d' q) a.kind S a.shown r' (after a.sets r') x' := by
    intro q hqs x x' hx
    have hr : ∀ n ∈ q.reads, run w q.inputs 0 (start (d q) a.kind r (after a.sets r) x) n =
        run w' q.inputs 0 (start (d' q) a.kind r' (after a.sets r') x') n := by
      have hF : ∀ n ∈ q.reads, ∀ f, n.field = some f → f ∈ a.fields := fun n hn f hnf => by
        simp only [Ask.fields, List.mem_append, List.mem_flatMap, List.mem_filterMap]
        exact .inl (.inl ⟨q, hq q hqs, n, hn, hnf⟩)
      refine run_on (P := (· ∈ q.reads)) (d := d q) q.inputs 0 _ _ (fun y hy n hn => ?_) (hv q (hq q hqs)) (fun _ => rfl) fun n hn => ?_
      · exact List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨y, hy, hn⟩))
      · cases n with
        | fact k => exact hd q (hq q hqs) k hn
        | here f => exact hx f (hF _ hn f rfl)
        | old f => exact hf f (hF _ hn f rfl)
        | new f => simp only [start, after_on (hf f (hF _ hn f rfl))]
        | input j => rfl
    have hw : ∀ p ∈ q.rows, _ := fun p hp => ev_on p.when fun g hg =>
      hr g (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨p, hp, hg⟩)))
    have hval : ∀ p ∈ q.rows, vals w q (d q) a.kind r (after a.sets r) x p = vals w' q (d' q) a.kind r' (after a.sets r') x' p :=
      fun p hp => (hw p hp).1
    have h1 : ∀ g : Untouched.Row (Name F) V → Option Bool → Bool, _ := fun g => any_on (T := q.rows)
      (p := fun p => g p (vals w q (d q) a.kind r (after a.sets r) x p)) (p' := fun p => g p (vals w' q (d' q) a.kind r' (after a.sets r') x' p))
      fun p hp => by rw [hval p hp]
    have hh : ∀ side v, hit q.rows (vals w q (d q) a.kind r (after a.sets r) x) side v = hit q.rows (vals w' q (d' q) a.kind r' (after a.sets r') x') side v :=
      fun side v => (h1 fun p u => p.allow == side && u == v).1
    have ho : opens q.rows (vals w q (d q) a.kind r (after a.sets r) x) = opens q.rows (vals w' q (d' q) a.kind r' (after a.sets r') x') :=
      funext fun f => (h1 fun p u => p.allow && u == some true && p.gives f).1
    have hword : ∀ S, word q.rows (vals w q (d q) a.kind r (after a.sets r) x) S = word q.rows (vals w' q (d' q) a.kind r' (after a.sets r') x') S :=
      fun S => by simp only [Untouched.word, hh, ho]
    have hdec : ∀ u, decider q.rows (vals w q (d q) a.kind r (after a.sets r) x) u = decider q.rows (vals w' q (d' q) a.kind r' (after a.sets r') x') u := by
      have i1 := (h1 fun p u => p.allow && u == some true).2
      have i2 := (h1 fun p u => !p.allow && u == some true).2
      have i3 := (h1 fun p u => !p.allow && u == none).2
      have i4 := (h1 fun p u => p.allow && u == none).2
      rintro (_ | _ | _) <;> simp only [decider, i1, i2, i3, i4]
    simp only [judge, hword, hdec, ho, List.map_congr_left fun p hp => (hw p hp).2]
  refine List.flatMap_congr fun q hqs => ?_
  have kr := key q hqs r r' hf
  have kn := key q hqs _ _ fun f hf' => after_on (sets := a.sets) (hf f hf')
  cases hk : a.kind <;> simp only [hk] at kr kn <;> simp only [Kind.on, List.map_cons, List.map_nil, kr, kn]

omit [DecidableEq F] in
theorem starts_on {a : Ask F V} {r r' : Rec F V} (hf : ∀ f ∈ a.fields, r f = r' f) : a.starts r = a.starts r' := by
  unfold Ask.starts
  cases hs : a.state with
  | none => rfl
  | some s => simp only [Option.all_some, hf s.1 (by simp [Ask.fields, hs])]

theorem sets_on {a : Ask F V} {r r' : Rec F V} (hf : ∀ f ∈ a.fields, r f = r' f) : changed a.sets r = changed a.sets r' :=
  changed_on fun f h => hf f (by simp only [Ask.fields, List.mem_append]; exact .inl (.inr h))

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
      (∀ p ∈ a.facts, ∃ q ∈ a.questions, .fact p.1 ∈ q.reads) ∧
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
      have hj := fun S qs hq => judged_on (S := S) (qs := qs) (d := fun q k => (a.declared q k).join) (fun _ _ _ _ => rfl) hf hv hq
      simp only [answer, starts_on hf, sets_on hf,
        hj _ a.write fun q h => by simp [Ask.questions, h], hj _ a.approved fun q h => by simp [Ask.questions, h],
        hj _ a.look fun q h => by simp [Ask.questions, h]]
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
theorem stop_in_every_world {e : Eyes F V} {a : Ask F V} {s : Stop} : (∃ w, trial e w a = .stop s) ↔ ∀ w, trial e w a = .stop s := by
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

/-- The rows let the write through: for each question that it asks, on each record that it is judged on, an allow row is TRUE, every deny
row is FALSE, and each field that it changes is given by an allow row that is TRUE. `act` are the facts of the real request, `r` the
record it finds, `n` the one it leaves. -/
def Admits (w : World F V) (a : Ask F V) (act : Question F V → ℕ → Option V) (r n : Rec F V) : Prop :=
  ∀ q ∈ a.write, ∀ x ∈ a.kind.on r n, ∀ val, val = vals w q (act q) a.kind r n x →
    (∃ p ∈ q.rows, p.allow = true ∧ val p = some true) ∧ (∀ p ∈ q.rows, p.allow = false → val p = some false) ∧
      ∀ f, r f ≠ n f → ∃ p ∈ q.rows, p.allow = true ∧ val p = some true ∧ p.gives (.here f) = true

/-- **trial_is_the_write.** The trial has computed. The real request has the facts that were declared (`act`), and finds the record `r`: the
stored one, or one that agrees with what she made up. Then all that the trial said is what the judge says of that request, and every
word is `allowed` exactly when the rows let it through. -/
theorem trial_is_the_write {e : Eyes F V} {w : World F V} {a : Ask F V} {st : Bool} {wr ap lk : List (Said F)}
    (ht : trial e w a = .told st wr ap lk) {r : Rec F V}
    (hr : match a.made with
      | some m => ∀ f v, m f = some v → r f = v
      | none => w.stored = some r)
    {act : Question F V → ℕ → Option V} (ha : ∀ q ∈ a.questions, ∀ k v, a.declared q k = some v → act q k = v) :
    st = a.starts r ∧ wr = judged w a act (changed a.sets r) r a.write ∧ ap = judged w a act (changed a.sets r) r a.approved ∧
      lk = judged w a act [] r a.look ∧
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
    have hj := fun S qs hq => judged_on (w := w) (w' := w) (S := S) (qs := qs) (d := fun q k => (a.declared q k).join) (d' := act)
      (fun q hq k hk => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hd q hq k hk)
        simp [hv, ha q hq k v hv]) hf
      (fun q _ x _ v v' h1 _ => by simp only [Input.value, only_congr h1]) hq
    simp only [answer, Answer.told.injEq, starts_on hf, sets_on hf,
      hj _ a.write fun q h => by simp [Ask.questions, h], hj _ a.approved fun q h => by simp [Ask.questions, h],
      hj _ a.look fun q h => by simp [Ask.questions, h]] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    refine ⟨h1.symm, h2.symm, h3.symm, h4.symm, ?_⟩
    have hch : ∀ f, f ∈ changed a.sets r ↔ r f ≠ after a.sets r f := fun f => by
      simp only [changed, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      intro hne
      by_contra hn
      refine hne ?_
      have : a.sets.find? (fun p => decide (p.1 = f)) = none := List.find?_eq_none.2 fun p hp => by
        simpa using fun e => hn (List.mem_map.2 ⟨p, hp, e⟩)
      simp [after, this]
    rw [← h2]
    simp only [judged, List.mem_flatMap, List.mem_map, forall_exists_index, and_imp, Admits, forall_eq]
    refine ⟨fun h q hq x hx => ?_, fun h s q hq x hx hs => ?_⟩
    · have := (Untouched.allowed_iff _ _ _).1 (h _ q hq x hx rfl)
      exact ⟨this.1, this.2.1, fun f hne => this.2.2 _ (List.mem_map_of_mem ((hch f).2 hne))⟩
    · subst hs
      refine (Untouched.allowed_iff _ _ _).2 ⟨(h q hq x hx).1, (h q hq x hx).2.1, fun g hg => ?_⟩
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
      exact (h q hq x hx).2.2 f ((hch f).1 hf')

/-- **nothing_unsaid.** Nothing is taken for granted: where anything is computed, each fact that is read is declared, and so is each field read of a
record that she makes up; and each fact that is declared is read. -/
theorem nothing_unsaid {e : Eyes F V} {w : World F V} {a : Ask F V} (h : ∀ s, trial e w a ≠ .stop s) :
    (∀ q ∈ a.questions, ∀ k, .fact k ∈ q.reads → (a.declared q k).isSome = true) ∧
      (∀ m, a.made = some m → ∀ f ∈ a.fields, (m f).isSome = true) ∧
      ∀ p ∈ a.facts, ∃ q ∈ a.questions, .fact p.1 ∈ q.reads := by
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

def closed : Scope ℕ ℕ := ⟨always false, always false⟩
def lan : Eyes ℕ ℕ := ⟨open_, maskOf 8 closed, fun _ => open_, fun _ => showAll, fun _ => []⟩
def bill (amount : Option ℕ) : Rec ℕ ℕ := fun f => if f = 8 then amount else if f = 1 then some 1 else if f = 6 then some 3 else none
def withBill (amount : Option ℕ) : World ℕ ℕ := { stored := some (bill amount), live := fun _ => [] }

theorem bills_look (m m' : Option ℕ) : Looks lan (withBill m) (withBill m') := by
  refine ⟨seen_one rfl rfl fun f => ?_, fun _ => ⟨rfl, rfl⟩⟩
  by_cases h : f = 8
  · subst h; rfl
  · simp [lan, maskOf, h, bill, open_sees]

/-- How many records a read of a list picked. -/
def howMany (_ : Rec (Name ℕ) ℕ) (l : Option (List (Rec ℕ ℕ))) : Option ℕ := l.map (·.length)
/-- The memberships of the one who asks, in list 0. -/
def teams : Input ℕ ℕ := ⟨0, [.fact 0], .list (fun d => (d 0).toList.map (0, ·)) [] [] [] (fun _ _ => some true) howMany⟩
/-- The members of team 1, those marked deleted too: a function of the whole list, by the field 1. -/
def ever : Input ℕ ℕ := ⟨0, [], .walk [1] fun _ l d => some ((l ++ d).filter fun r => r 1 == some 1).length⟩

/-- **told_witness.** The law is not empty: two worlds that differ in the amount, which is hidden from her, and one answer: Bob, who
is in a team, may move the bill to status 2, by the first row, and would see its status. The table reads a fact, the status, a count of his
memberships and a walk. -/
theorem told_witness :
    let q : Question ℕ ℕ := ⟨[allow (.and (is (.old 1) [1]) (.not (upTo (.input 0) 0))), deny (upTo (.input 1) 0)], [teams, ever], fun _ => none⟩
    let a : Ask ℕ ℕ := { sets := [(1, some 2)], state := some (1, [1]), facts := [(0, some 2)], write := [q],
                         look := [⟨[allow yes (some [1])], [], fun _ => none⟩], shown := [1, 8] }
    let e := { lan with full := fun _ => [0] }
    let w (m : ℕ) : World ℕ ℕ := { withBill (some m) with live := fun _ => [member 2 1] }
    let said (row : Option ℕ) near fields : Said ℕ := ⟨.allowed, row, near, fields⟩
    let one := said (some 0) [[some true, some false], [some false]] [1, 8]
    let see := said (some 0) [[some true]] [1]
    trial e (w 50) a = .told true [one, one] [] [see, see] ∧ trial e (w 500) a = trial e (w 50) a ∧ w 50 ≠ w 500 := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := congrArg (fun w => w.stored.bind (· 8)) h
  revert this; decide

/-- **other_eyes_tell.** The premise asked of other eyes than hers and by other rows than those in force: of Bob, who sees the amount, or by the
mask of the draft that is tried, which shows it. She learns whether it is over 100. -/
theorem other_eyes_tell :
    let a : Ask ℕ ℕ := { write := [⟨[allow (upTo (.here 8) 100)], [], fun _ => none⟩] }
    let other := { lan with mask := showAll }
    Looks lan (withBill (some 50)) (withBill (some 500)) ∧
      trial other (withBill (some 50)) a ≠ trial other (withBill (some 500)) a ∧ check lan a = some .untold :=
  ⟨bills_look _ _, by decide, by decide⟩

/-- **new_is_a_probe.** Bob may change the status alone, and no condition reads the amount. With 80 as the new amount he is allowed where it is
80, and refused where it is 79. An update that leaves the amount OUT empties it, and tells the same of an amount that is
empty: the fields that it does not name are read as well. Without the fields of `sets` the premise holds in both. -/
theorem new_is_a_probe :
    let a (v : Option ℕ) : Ask ℕ ℕ := { sets := [(8, v)], write := [⟨[allow yes (some [1])], [], fun _ => none⟩] }
    let tells (v m m' : Option ℕ) : Prop := Looks lan (withBill m) (withBill m') ∧ check lan { a v with sets := [] } = none ∧
      answer (withBill m) (a v) (bill m) ≠ answer (withBill m') (a v) (bill m') ∧ check lan (a v) = some .untold
    tells (some 80) (some 80) (some 79) ∧ tells none none (some 5) :=
  ⟨⟨bills_look _ _, by decide, by decide, by decide⟩, bills_look _ _, by decide, by decide, by decide⟩

/-- **state_is_read.** The action starts from the value 1 of a field that is hidden from her: "it does not take this step" says that it is not 1. -/
theorem state_is_read :
    let a : Ask ℕ ℕ := { state := some (8, [1]), write := [⟨[allow yes], [], fun _ => none⟩] }
    Looks lan (withBill (some 1)) (withBill (some 2)) ∧ check lan { a with state := none } = none ∧
      answer (withBill (some 1)) a (bill (some 1)) ≠ answer (withBill (some 2)) a (bill (some 2)) ∧ check lan a = some .untold :=
  ⟨bills_look _ _, by decide, by decide, by decide⟩

/-- **premise_by_data_tells.** A field is shown to her while it is empty. Asked of the record, the premise holds where it is, and not where it is
hidden: that nothing is computed says that there is a value. By the rows it holds in neither. -/
theorem premise_by_data_tells :
    let e := { lan with mask := maskOf 8 ⟨isNull 8, always false⟩ }
    let a : Ask ℕ ℕ := { write := [⟨[allow (upTo (.here 8) 100)], [], fun _ => none⟩] }
    Looks e (withBill none) (withBill (some 5)) ∧ (e.mask 8).sees (Cnd.ev σ0 (bill none)) = true ∧
      (e.mask 8).sees (Cnd.ev σ0 (bill (some 5))) = false ∧ check e a = some .untold := by
  refine ⟨⟨seen_one rfl rfl fun f => ?_, fun _ => ⟨rfl, rfl⟩⟩, by decide, by decide, by decide⟩
  by_cases h : f = 8
  · subst h; decide
  · simp [maskOf, h, bill, open_sees]

/-- **about_bob_is_not_about_her.** A count of one's own memberships may be told by decision, as it is about the one who asks
(`own_read_of_own_records`: its two premises hold here). Tried as Bob it is about Bob: her list hides a membership of his that is
under review (4), and the count has it. -/
theorem about_bob_is_not_about_her :
    let e := { lan with list := fun _ => ⟨always true, .not (isNull 4)⟩, full := fun _ => required }
    let a : Ask ℕ ℕ := { facts := [(0, some 2)], write := [⟨[allow yes, deny (upTo (.input 0) 0)], [teams], fun _ => none⟩] }
    let w (l : List (Rec ℕ ℕ)) : World ℕ ℕ := { withBill none with live := fun _ => l }
    let R : Read ℕ ℕ := { known := [(0, 2)], rest := always true }
    R.firm required = true ∧ R.rest.plain = true ∧ Fits e (w []) ∧ Fits e (w [member 2 1 (some 1)]) ∧
      Looks e (w []) (w [member 2 1 (some 1)]) ∧
      answer (w []) a (bill none) ≠ answer (w [member 2 1 (some 1)]) a (bill none) ∧ check e a = some .untold :=
  ⟨by decide, by decide, fun _ => (by decide : Full required []), fun _ => (by decide : Full required [member 2 1 (some 1)]),
    ⟨rfl, fun _ => ⟨seen_eq ⟨rfl, rfl⟩, rfl⟩⟩, by decide, by decide⟩

/-- **uncited_votes_are_not_read.** "Refused with no approval cited (the fact 3), or with none that agrees." She cites none and may not list the
approvals (list 1): the count of the votes stops the trial, though the row is TRUE whatever it is. With that input put in as one that
reads nothing and has no value, it is told: refused, and allowed once a vote is there, so it waits for one. -/
theorem uncited_votes_are_not_read :
    let e := { lan with list := fun s => if s = 1 then closed else open_ }
    let votes : Input ℕ ℕ := ⟨1, [.fact 3], .list (fun d => (d 3).toList.map (9, ·)) [] [] [] (fun _ _ => some true) howMany⟩
    let put (n : Option ℕ) : Input ℕ ℕ := ⟨1, [], .term fun _ => n⟩
    let none_ : Cnd (Name ℕ) ℕ := .test ⟨[.fact 3], false, fun _ r => some (r (.fact 3)).isNone⟩
    let q (x : Input ℕ ℕ) own : Question ℕ ℕ := ⟨[allow yes, deny (.or none_ (upTo (.input 0) 0))], [x], own⟩
    let a (x : Input ℕ ℕ) : Ask ℕ ℕ := { facts := [(3, none)], write := [q x fun _ => none],
                                         approved := [q (put (some 9)) fun k => if k = 3 then some (some 0) else none] }
    let words (x : Answer ℕ) : List Word × List Word := match x with | .told _ l m _ => (l.map (·.word), m.map (·.word)) | _ => ([], [])
    check e (a votes) = some .untold ∧
      words (trial e (withBill none) (a (put none))) = ([.refused, .refused], [.allowed, .allowed]) := by decide

/-- **walk_needs_the_whole_list.** Controls of `whole_list_same`: a walk through a record marked deleted, where her two lists of the LIVE
records are the same and those marked deleted are not; and one by a field that the list hides from her. -/
theorem walk_needs_the_whole_list :
    let a : Ask ℕ ℕ := { write := [⟨[allow (upTo (.input 0) 0)], [ever], fun _ => none⟩] }
    let gone : World ℕ ℕ := { withBill none with dead := fun _ => [member 2 1] }
    let team (t : ℕ) : World ℕ ℕ := { withBill none with live := fun _ => [member 2 t] }
    let e := { lan with cols := fun _ => maskOf 1 closed }
    ((∀ s, seen (lan.list s) (lan.cols s) σ0 ((withBill none).live s) = seen (lan.list s) (lan.cols s) σ0 (gone.live s)) ∧
      check lan a = none ∧ trial lan (withBill none) a ≠ trial lan gone a ∧ ¬ Looks lan (withBill none) gone) ∧
      Looks e (team 1) (team 5) ∧ answer (team 1) a (bill none) ≠ answer (team 5) a (bill none) ∧ check e a = some .untold := by
  refine ⟨⟨fun _ => rfl, by decide, by decide, fun h => ?_⟩, ⟨rfl, fun _ => ⟨seen_one rfl rfl fun f => ?_, rfl⟩⟩, by decide, by decide⟩
  · have := congrArg List.length (h.2 0).2
    revert this; decide
  · by_cases h : f = 1
    · subst h; rfl
    · simp [maskOf, h, member, open_sees]

/-- **not_declared_is_not_false.** "Only an owner" (the fact 2). She says nothing of it: 400. Taken for "no owner" the trial refuses Bob, who
is one, and the write lets him through. The same of a field of a record that she makes up: a bill with no amount said, taken for one that has
none. A fact that no row reads (5) is 400 too: she would think that it counts. -/
theorem not_declared_is_not_false :
    let a (facts : List (ℕ × Option ℕ)) : Ask ℕ ℕ := { facts := facts, write := [⟨[allow yes, deny (.not (is (.fact 2) [1]))], [], fun _ => none⟩] }
    let b (amount : Option (Option ℕ)) : Ask ℕ ℕ :=
      { made := some fun f => if f = 8 then amount else some none, write := [⟨[allow (upTo (.here 8) 100)], [], fun _ => none⟩] }
    let words (x : Answer ℕ) : List Word := match x with | .told _ l _ _ => l.map (·.word) | _ => []
    let w := withBill none
    check lan (a []) = some .missing ∧ words (trial lan w (a [(2, some 0)])) = [.refused, .refused] ∧
      words (trial lan w (a [(2, some 1)])) = [.allowed, .allowed] ∧ check lan (a [(2, some 1), (5, some 1)]) = some .unread ∧
      check lan (b none) = some .missing ∧ words (trial lan w (b (some none))) = [.untold, .untold] ∧
      words (trial lan w (b (some (some 50)))) = [.allowed, .allowed] := by decide

/-- **judged_as_it_is_too.** Bob may write bills of up to 100. A bill of 500 that he makes 50: the record that he leaves is in the set, the one
that he finds is not. Judged on the first alone, as a create is, the trial says "allowed", and the write is refused. -/
theorem judged_as_it_is_too :
    let a (k : Kind) : Ask ℕ ℕ := { kind := k, made := some fun f => some (bill (some 500) f), sets := [(8, some 50)],
                                    write := [⟨[allow (upTo (.here 8) 100)], [], fun _ => none⟩] }
    let words (x : Answer ℕ) : List Word := match x with | .told _ l _ _ => l.map (·.word) | _ => []
    words (trial lan (withBill none) (a .write)) = [.allowed, .refused] ∧ words (trial lan (withBill none) (a .create)) = [.allowed] := by decide

end Z0Laws.Trial

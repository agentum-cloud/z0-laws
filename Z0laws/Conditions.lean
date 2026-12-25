import Z0laws.Compile
import Mathlib.Data.List.ReduceOption

/-!
# Conditions as data: binding the references of a flow condition, `Exists` refused in a flow, the switch (story L89)

A flow (and later a grant's row) holds a condition as DATA: z0's own scope tree written as JSON, whose value positions
may be references to values of the run (`$trigger.f`, `$steps.name.f`, `$actor.f`, `$input.f`, `{"now": "-72h"}`)
(round table 28, synthesis item 3; docs/epics/09-v0.4.0.md, "Lean stories first" and "Grants readiness" item 3).
Before it is judged, `bind` turns every reference into the constant at its path, at the one instant of the evaluation
(`Request.At`); the bound condition is then an ordinary condition, judged by the one Go check and the one SQL compiler.

Model. Values `V`: an integer (`int`), an instant (`inst`) or a string (`str`); a decimal is modelled as the integer of
its smallest unit (so comparing is exact); a string as a `ℕ` (its identity: equality only); NULL is `none`. The kinds
`Ty` are `int`, `inst`, `str`: the model tells an amount from an instant, so `amount > now-72h` is refused; the Go has
more kinds (World). A record maps a field to `Option V`. `Term`: a constant, a reference `ref p` to a path, or `now d`
(the instant `At + d`, of kind `inst`). `RCond` (the condition as written): Compile's atoms `eq` and `isIn` plus `cmp`
(`lt le gt ge`, on two integers or two instants), `all`, `any`, and `ex res fld c` (`Exists`: some record of resource
`res` whose field `fld` is the judged record's id holds `c`). There is no `Not` and no arithmetic, by construction of
the type (why no `Not`: Compile's `not_breaks_faithful`). `Env`: for each path its slot (declared kind, Secret or not,
whether its step RAN, value), the instant `At`, the declared kind of each field and whether it is a Secret field
(`fsec`). `bind m env c`: replaces every reference by its value at `At`; fails (`none`, a run error) on an unknown
path, a reference to a step that did not run, a kind mismatch (of a constant, of a reference's declared kind or value
against the field, a `cmp` on a field that is neither integer nor instant), a Secret path, a Secret field tested (or an
`ex` joining through one), and, in mode `flow`, on any `ex`. `evalR st env c rec`: the meaning, references read lazily
(each looked up from `env` when its atom is judged; `st` is the store `ex` reads). `checkB`: the Go check of a bound
condition (Compile's `check` extended by `cmp` and `ex`). `compileX`/`sqlX`: its SQL, which reuses Compile's
`compile` and `sql3` for the atoms `eq` and `isIn` (values encoded injectively into Compile's `ℕ`), Compile's
`kand`/`kor` for AND/OR, and adds only the `cmp` atom. A switch (`Switch RCond T`) is bound as a whole by
`bindSwitch` (all cases or none) before `pick` judges its cases.

Model choices the brief did not state: `All`/`Any` are binary (z0.All of n is the right fold; an empty All/Any is not
modelled: the Go refuses it); a reference to a NULL value from a step that RAN binds to the empty `In` of its field
(false for every record, as SQL's `f = NULL` is never TRUE), and a NULL member of an `In` list is dropped (`x IN (1,
NULL)` is TRUE exactly when `x = 1`), while a reference to a step that did NOT run is refused (lead's ruling, fail
closed: a FALSE case would fall through to the default); one field typing `ftype`/`fsec` serves every resource (it
matters only for `ex` in scope mode); a field holding a value of another kind than its column is judged FALSE by `cmp`
on both sides (PostgreSQL's typed columns make it unreachable); a NULL value passes every kind check; paths are
abstract numbers (their source plays no part in the laws); reference values are scalars (no list value: an `In` member
is one reference to one scalar).

Laws.
* `bind_preserves`: if `bind m env c = some c'`, then for every store and record `checkB st c' rec = evalR st env c rec`
  (`c'` holds no reference by its type `BCond`). It is the substitution lemma, little content of its own: it is the
  bridge 9.11's Go test relies on (bind then check equals the lazy meaning) and the premise of the other laws.
* `bind_once_now`: binding `c` equals binding `c` with every `now d` replaced by the instant `At + d`: every `now` of
  one bound condition is read at the one instant `At`. True by the definition of `bindT` (one `env.At`); the content
  is in the control `lazy_now_splits_window`.
* `bound_faithful`: a condition bound in flow mode has an SQL form (`compileX` is defined on it: no `ex`), and the rows
  SQL keeps are exactly the records the Go check accepts. Reuses `sql3_compile`, `kand_true`, `kor_true`; the new part
  is the `cmp` atom (NULL is UNKNOWN in SQL, FALSE in the check).
* `flow_cond_reads_only_env`: in flow mode, a condition that binds has a meaning that depends on the environment and
  the judged record only: any two stores give the same answer. Its content is the refusal of `ex` (control
  `exists_in_flow_leaks`), made static by `exists_refused_at_publish`: a condition holding an `Exists` anywhere fails
  to bind in a flow for EVERY environment, so the validator refuses it at publish. It says nothing of what the
  environment holds: that every slot is filled through the Rule is a World item.
* `secret_never_steers`: two (environment, record) pairs equal except in the VALUES at Secret paths and in the Secret
  FIELDS of the record bind every condition to the same result (the same bound condition, or both fail), and a bound
  condition answers the same on the two records. Controls `secret_ref_steers`, `secret_field_steers`.
* `switch_one_way`: a switch is refused as a whole exactly when one of its cases fails to bind (before any case is
  judged: an error in case 2 is never hidden by case 1 holding); a switch that binds and that the validator accepts (a
  default, at most 16 cases) picks exactly one target: the first case that holds, else the default. The validator's
  refusal is the definition of `valid`; the bound 16 has no semantic content here. Controls `no_default_stalls`,
  `all_matches_two_ways`, `skipped_step_takes_default`.
* `type_checked`: a reference whose declared kind or value is not of the field's kind fails to bind, in `eq`, `cmp` and
  `In` (and so the whole condition: `bind_fails_all`/`_any` propagate it). `not_run_refused`: the same for a reference
  to a step that did not run. Controls `untyped_ref_silently_false`, `skipped_step_takes_default`.

Non-vacuity: `ex_binds` (the brief's "amount over 500 and region the actor's region" binds in flow mode, and the bound
condition accepts one record and refuses another, on the Go check, the lazy meaning and SQL), `ex_window` (a `now`
window binds to instants and is judged), `ex_secret_same` (environments differing in a Secret value and records
differing in a Secret field: a condition binds to the same constant and answers the same), `ex_switch` (a valid switch
binds, one record per way; a switch with a refused case is refused), `ex_type_refused` (a string limit and
`amount > now-72h` refused), `ex_null_ran_false`.

Controls (each a theorem that the bad design breaks a law): `exists_in_flow_leaks` (`ex` allowed in a flow: scope-mode
binding binds it, and two stores that differ in one record give different answers on the same record),
`lazy_now_splits_window` (`now` read per atom at a wall clock that advances: for EVERY single instant there is a record
of `created > now-72h AND created <= now` on which the lazy answer differs from the answer at that instant),
`secret_ref_steers` (a binder that lets a Secret path through: two environments differing only in the Secret's value
answer differently on one record), `secret_field_steers` (a binder that lets a condition test a Secret field: two
records differing only in that field take different branches), `skipped_step_takes_default` (a binder that reads a
step that did not run as NULL: the review case is FALSE and an amount of 10⁶ takes the auto-approve default),
`no_default_stalls` (no default: no successor), `all_matches_two_ways` (hit policy "every case that holds": two
targets), `untyped_ref_silently_false` (a binder without the kind check binds `amount < $input.limit` with a JSON string
"500", and z0's own check answers FALSE for an amount of 100: a wrong branch with no error), `lazy_switch_hides_error`
(a binder that binds one case at a time and stops at the first that holds: an error in case 2 shows only for the
records case 1 does not take).

What it does NOT say. The JSON codec and its error paths (tested in Go); decimal parsing and rounding (a decimal is an
integer here); the order of evaluation (the meaning is order-free, the bound condition is a value); anything of
grants' use of conditions beyond the shared language; `Exists` in scope mode, where the Rule defines it (`ex` is only
given a meaning here so that the flow-mode refusal has something to refuse); who the principal is, which records it may
read, and what the environment holds (the laws take the environment as given; the store is the database); that a
Secret is not leaked by other channels (an error message, a log, the step outputs); string ordering and collation
(strings are compared for equality only); a run that waits (one evaluation, one `At`); list values, caps, empty
`All`/`Any` (World).

The world the Go must make true.
* One evaluator: the bound condition is a `z0.Cond` judged by the existing Go check and the SQL compiler, never a
  second evaluator (the laws bridge `evalR` to `checkB`, and `checkB` to SQL, nothing else).
* References are resolved to constants BEFORE evaluation, all at the one instant `At` of the request or transaction
  that evaluates the condition (after a wait, the resume's `At`, not the run's creation), and a SERIALIZABLE retry of
  that transaction reuses the same `At`; they stand for whole values only (no path into a constant, no arithmetic).
  `now` offsets are fixed durations (h, m, s), no calendar units.
* A bound condition is never cached across evaluations (it carries one `At` and the values of one run); it is bound
  again for every evaluation, from the environment read in the same transaction as the judgement.
* Every environment slot is filled only with values the run's principal may read: the trigger record is re-read
  through the Rule as the principal (an event may come from another principal's write), `$actor.f` holds only the
  principal's own readable fields, `$steps` outputs pass the Rule (Secret.lean `outputs_independent_of_secrets`),
  `$input` comes from the activator. A reference's value is never parsed as a condition: an object or array value is
  refused.
* `bind` refuses (an error of the run, which stops and escalates to a person, never a FALSE branch): an unknown path; a
  reference to a step that did not run (skipped, disabled, failed under `on_error: continue`); a kind mismatch
  (declared kind and the decoded value's kind, checked on every run, since a step's output or a type may change
  between releases and a rolling deploy runs both); a Secret path or a Secret field tested (flags read from the current
  declaration, not a cached one); `Exists` in a flow condition (refused at publish); `Not`; any operator outside `Eq In
  Gt Ge Lt Le Any All`; an empty `All`/`Any`; a reference whose value is a list.
* The Go kind check tells every kind apart: decimal of a scale, integer, instant, date, bool, uuid, enum, string; a
  reference with more fraction digits than the field's scale is refused, never rounded.
* A reference to NULL from a step that ran binds to a condition that is FALSE (never Go's zero value), and a NULL in an
  `In` list matches nothing; a declared field absent from a record is NULL; an undeclared path is refused at publish.
* Decimals are compared exactly (no `float64` on the way: JSON numbers are read as decimals; `1.0` and `1.00` are one
  value); instants are compared as instants (time zones normalized).
* Strings: `Eq`/`In` compare bytes exactly on both sides, with a deterministic collation in PostgreSQL (no citext, no
  nondeterministic ICU) and no Unicode normalization on one side only.
* Caps: the length of an `In` list, the node count and the depth are bounded (under the SQL parameter limit).
* A JSON object with duplicate keys is refused in every condition node, and a node with two operator keys is refused.
* A switch is bound as a whole before any case is judged, has a required default and at most 16 cases, first match
  wins (cases in their declared order). Docs, Calvin's call: put the permissive way in an explicit case, never in the
  default.
* A flow reads another resource only through a `get` or `list` node run under the Rule as the run's principal, and
  conditions on that node's output.
* Errors point at the JSON path of the faulty member (L83 `json_error_points`).
-/

namespace Z0laws.Conditions

open Z0laws.Compile (Fld kand kor kand_true kor_true sql3 sql3_compile compile)

/-! ## Values, records, terms -/

inductive V
  | int (z : ℤ)
  | inst (t : ℤ)
  | str (s : ℕ)
  deriving DecidableEq

inductive Ty
  | int
  | inst
  | str
  deriving DecidableEq

def V.ty : V → Ty
  | .int _ => .int
  | .inst _ => .inst
  | .str _ => .str

abbrev Rec := Fld → Option V
abbrev Res := ℕ
/-- The database: the records of each resource. -/
abbrev Store := Res → List Rec
abbrev Path := ℕ

/-- What the environment holds at a path: its declared type, whether it is Secret, whether its step ran (always true
for the trigger, the actor and the input; false for a step skipped, disabled, or failed under `on_error: continue`),
its value. -/
structure Slot where
  ty : Ty
  secret : Bool
  ran : Bool
  val : Option V

/-- The environment of one evaluation: the slots of the trigger, the steps, the actor and the input; the instant `At`
(`Request.At`); the declared type of each field. -/
structure Env where
  slot : Path → Option Slot
  At : ℤ
  ftype : Fld → Ty
  fsec : Fld → Bool

inductive Op
  | lt | le | gt | ge
  deriving DecidableEq

def Op.eval : Op → ℤ → ℤ → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

inductive Term
  | const (v : V)
  | ref (p : Path)
  | now (d : ℤ)

/-- The condition as written: no `Not`, no arithmetic. -/
inductive RCond
  | eq (f : Fld) (t : Term)
  | isIn (f : Fld) (ts : List Term)
  | cmp (o : Op) (f : Fld) (t : Term)
  | all (p q : RCond)
  | any (p q : RCond)
  | ex (res : Res) (fld : Fld) (c : RCond)

/-- A bound condition: constants only. -/
inductive BCond
  | eq (f : Fld) (v : V)
  | isIn (f : Fld) (vs : List V)
  | cmp (o : Op) (f : Fld) (v : V)
  | all (p q : BCond)
  | any (p q : BCond)
  | ex (res : Res) (fld : Fld) (c : BCond)
  deriving DecidableEq

/-- The id field. -/
def idF : Fld := 0

/-! ## The meaning (lazy) and the Go check (bound) -/

/-- A term read lazily from the environment; an unknown path reads as NULL. -/
def look (env : Env) : Term → Option V
  | .const v => some v
  | .ref p => (env.slot p).bind Slot.val
  | .now d => some (.inst (env.At + d))

/-- A comparison: two integers or two instants; NULL or mixed kinds are FALSE. -/
def cmpV (o : Op) : Option V → Option V → Bool
  | some (.int a), some (.int b) => o.eval a b
  | some (.inst a), some (.inst b) => o.eval a b
  | _, _ => false

/-- `s` is joined to `r` through `fld`: `s.fld` is `r`'s id (not NULL). -/
def joins (fld : Fld) (r s : Rec) : Bool := decide (s fld ≠ none ∧ s fld = r idF)

def evalR (st : Store) (env : Env) : RCond → Rec → Bool
  | .eq f t, r => match look env t with
    | some v => decide (r f = some v)
    | none => false
  | .isIn f ts, r => match r f with
    | some x => decide (some x ∈ ts.map (look env))
    | none => false
  | .cmp o f t, r => cmpV o (r f) (look env t)
  | .all p q, r => evalR st env p r && evalR st env q r
  | .any p q, r => evalR st env p r || evalR st env q r
  | .ex res fld c, r => (st res).any fun s => joins fld r s && evalR st env c s

def checkB (st : Store) : BCond → Rec → Bool
  | .eq f v, r => decide (r f = some v)
  | .isIn f vs, r => match r f with
    | some x => decide (x ∈ vs)
    | none => false
  | .cmp o f v, r => cmpV o (r f) (some v)
  | .all p q, r => checkB st p r && checkB st q r
  | .any p q, r => checkB st p r || checkB st q r
  | .ex res fld c, r => (st res).any fun s => joins fld r s && checkB st c s

/-! ## Binding -/

inductive Mode
  | flow
  | scope
  deriving DecidableEq

/-- The binder's checks; z0's `bind` has both on. The controls turn one off. -/
structure Cfg where
  refuseSecret : Bool := true
  refuseSecretField : Bool := true
  refuseNotRun : Bool := true
  typeCheck : Bool := true

/-- A field the binder lets a condition test: not a Secret field. -/
def fieldOk (c : Cfg) (env : Env) (f : Fld) : Bool := !(c.refuseSecretField && env.fsec f)

def tyOk (c : Cfg) (ty : Ty) : Option V → Bool
  | none => true
  | some v => !c.typeCheck || decide (v.ty = ty)

/-- A term bound for a field of type `ty`: `some ov` (the value, NULL included) or `none` (refused). -/
def bindT (c : Cfg) (env : Env) (ty : Ty) : Term → Option (Option V)
  | .const v => if tyOk c ty (some v) then some (some v) else none
  | .ref p => match env.slot p with
    | none => none
    | some s =>
      if c.refuseSecret && s.secret then none
      else if c.refuseNotRun && !s.ran then none
      else if (!c.typeCheck || decide (s.ty = ty)) && tyOk c ty s.val then some s.val else none
  | .now d => if tyOk c ty (some (.inst (env.At + d))) then some (some (.inst (env.At + d))) else none

def bindL (c : Cfg) (env : Env) (ty : Ty) : List Term → Option (List (Option V))
  | [] => some []
  | t :: ts => match bindT c env ty t, bindL c env ty ts with
    | some a, some b => some (a :: b)
    | _, _ => none

/-- An atom on a bound value; a NULL value binds to the empty `In` (FALSE for every record). -/
def atomOf (f : Fld) (k : V → BCond) : Option V → BCond
  | some v => k v
  | none => .isIn f []

def bindG (c : Cfg) (m : Mode) (env : Env) : RCond → Option BCond
  | .eq f t => if fieldOk c env f then (bindT c env (env.ftype f) t).map (atomOf f (.eq f)) else none
  | .isIn f ts =>
    if fieldOk c env f then (bindL c env (env.ftype f) ts).map fun ovs => .isIn f ovs.reduceOption else none
  | .cmp o f t =>
    if fieldOk c env f && (!c.typeCheck || decide (env.ftype f = .int) || decide (env.ftype f = .inst)) then
      (bindT c env (env.ftype f) t).map (atomOf f (.cmp o f))
    else none
  | .all p q => match bindG c m env p, bindG c m env q with
    | some a, some b => some (.all a b)
    | _, _ => none
  | .any p q => match bindG c m env p, bindG c m env q with
    | some a, some b => some (.any a b)
    | _, _ => none
  | .ex res fld k =>
    if m = .flow then none
    else if fieldOk c env fld && fieldOk c env idF then (bindG c m env k).map (.ex res fld) else none

/-- z0's binder. -/
def bind (m : Mode) (env : Env) : RCond → Option BCond := bindG {} m env

/-! ## Law 1: bind preserves the meaning -/

theorem bindT_look {c : Cfg} {env : Env} {ty : Ty} {t : Term} {ov : Option V}
    (h : bindT c env ty t = some ov) : look env t = ov := by
  cases t with
  | const v => simp only [bindT] at h; split_ifs at h; cases h; rfl
  | now d => simp only [bindT] at h; split_ifs at h; cases h; rfl
  | ref p =>
    simp only [bindT] at h
    cases hs : env.slot p with
    | none => simp [hs] at h
    | some s => simp only [hs] at h; split_ifs at h; cases h; simp [look, hs]

set_option linter.flexible false in
theorem bindL_look {c : Cfg} {env : Env} {ty : Ty} :
    ∀ {ts : List Term} {ovs : List (Option V)}, bindL c env ty ts = some ovs → ts.map (look env) = ovs
  | [], ovs, h => by simp [bindL] at h; simp [h]
  | t :: ts, ovs, h => by
    simp only [bindL] at h
    cases ha : bindT c env ty t <;> cases hb : bindL c env ty ts <;> simp [ha, hb] at h
    subst h
    simp [bindT_look ha, bindL_look hb]

set_option linter.flexible false in
theorem bindG_preserves (cfg : Cfg) (m : Mode) (env : Env) :
    ∀ (c : RCond) (c' : BCond), bindG cfg m env c = some c' → ∀ st r, checkB st c' r = evalR st env c r := by
  intro c
  induction c with
  | eq f t =>
    intro c' h st r
    simp only [bindG] at h
    split_ifs at h
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov =>
      simp [ht] at h; subst h
      have hl := bindT_look ht
      cases ov with
      | some v => simp [atomOf, checkB, evalR, hl]
      | none => cases hr : r f <;> simp [atomOf, checkB, evalR, hl, hr]
  | isIn f ts =>
    intro c' h st r
    simp only [bindG] at h
    split_ifs at h
    cases hl : bindL cfg env (env.ftype f) ts with
    | none => simp [hl] at h
    | some ovs =>
      simp [hl] at h; subst h
      cases hr : r f <;> simp [checkB, evalR, hr, bindL_look hl, List.reduceOption_mem_iff]
  | cmp o f t =>
    intro c' h st r
    simp only [bindG] at h
    split_ifs at h
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov =>
      simp [ht] at h; subst h
      have hl := bindT_look ht
      cases ov with
      | some v => simp [atomOf, checkB, evalR, hl]
      | none => cases hr : r f <;> simp [atomOf, checkB, evalR, hl, hr, cmpV]
  | all p q ihp ihq =>
    intro c' h st r
    simp only [bindG] at h
    cases hp : bindG cfg m env p <;> cases hq : bindG cfg m env q <;> simp [hp, hq] at h
    subst h
    simp [checkB, evalR, ihp _ hp, ihq _ hq]
  | any p q ihp ihq =>
    intro c' h st r
    simp only [bindG] at h
    cases hp : bindG cfg m env p <;> cases hq : bindG cfg m env q <;> simp [hp, hq] at h
    subst h
    simp [checkB, evalR, ihp _ hp, ihq _ hq]
  | ex res fld k ih =>
    intro c' h st r
    simp only [bindG] at h
    split_ifs at h with hm hf
    cases hk : bindG cfg m env k with
    | none => simp [hk] at h
    | some k' =>
      simp [hk] at h; subst h
      simp [checkB, evalR, ih _ hk]

/-- Law 1 (`bind_preserves`): "turning the references into constants before evaluating changes nothing but the
references". -/
theorem bind_preserves (m : Mode) (env : Env) (c : RCond) (c' : BCond) (h : bind m env c = some c') :
    ∀ st r, checkB st c' r = evalR st env c r :=
  bindG_preserves {} m env c c' h

/-! ## Law 2: one instant -/

def freezeT (t : ℤ) : Term → Term
  | .now d => .const (.inst (t + d))
  | x => x

def freeze (t : ℤ) : RCond → RCond
  | .eq f x => .eq f (freezeT t x)
  | .isIn f xs => .isIn f (xs.map (freezeT t))
  | .cmp o f x => .cmp o f (freezeT t x)
  | .all p q => .all (freeze t p) (freeze t q)
  | .any p q => .any (freeze t p) (freeze t q)
  | .ex res fld k => .ex res fld (freeze t k)

theorem bindT_freeze (cfg : Cfg) (env : Env) (ty : Ty) (t : Term) :
    bindT cfg env ty (freezeT env.At t) = bindT cfg env ty t := by
  cases t <;> rfl

theorem bindL_freeze (cfg : Cfg) (env : Env) (ty : Ty) :
    ∀ ts : List Term, bindL cfg env ty (ts.map (freezeT env.At)) = bindL cfg env ty ts
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, bindL, bindT_freeze, bindL_freeze cfg env ty ts]

theorem bindG_freeze (cfg : Cfg) (m : Mode) (env : Env) (c : RCond) :
    bindG cfg m env (freeze env.At c) = bindG cfg m env c := by
  induction c with
  | eq f t => simp only [freeze, bindG, bindT_freeze]
  | isIn f ts => simp only [freeze, bindG, bindL_freeze]
  | cmp o f t => simp only [freeze, bindG, bindT_freeze]
  | all p q ihp ihq => simp only [freeze, bindG, ihp, ihq]
  | any p q ihp ihq => simp only [freeze, bindG, ihp, ihq]
  | ex res fld k ih => simp only [freeze, bindG, ih]

/-- Law 2 (`bind_once_now`): "every `now` reference of one bound condition is resolved at the same instant `At`". -/
theorem bind_once_now (m : Mode) (env : Env) (c : RCond) : bind m env c = bind m env (freeze env.At c) :=
  (bindG_freeze {} m env c).symm

/-! ## Law 3: the bound flow condition is in the fragment SQL agrees on -/

/-- An injective encoding into Compile's values. -/
def encZ (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem encZ_inj {a b : ℤ} (h : encZ a = encZ b) : a = b := by
  simp only [encZ] at h; split_ifs at h <;> omega

def enc : V → ℕ
  | .int z => 3 * encZ z
  | .inst t => 3 * encZ t + 1
  | .str s => 3 * s + 2

theorem enc_inj : Function.Injective enc := by
  intro a b h
  cases a <;> cases b <;> simp only [enc] at h <;> first | omega | (congr 1; omega) | (congr 1; exact encZ_inj (by omega))

def encRec (r : Rec) : Compile.Rec := fun f => (r f).map enc

/-- SQL of a bound condition: Compile's expressions for `eq` and `In`, a comparison atom, Kleene AND and OR. -/
inductive SX
  | base (e : Compile.SExpr)
  | cmp (o : Op) (f : Fld) (v : V)
  | and (a b : SX)
  | or (a b : SX)

def sqlX : SX → Rec → Option Bool
  | .base e, r => sql3 e (encRec r)
  | .cmp o f v, r => match r f with
    | none => none
    | some x => some (cmpV o (some x) (some v))
  | .and a b, r => kand (sqlX a r) (sqlX b r)
  | .or a b, r => kor (sqlX a r) (sqlX b r)

/-- The SQL of a bound condition; none for `ex` (not in the fragment). -/
def compileX : BCond → Option SX
  | .eq f v => some (.base (compile (.eq f (enc v))))
  | .isIn f vs => some (.base (compile (.isIn f (vs.map enc))))
  | .cmp o f v => some (.cmp o f v)
  | .all p q => match compileX p, compileX q with
    | some a, some b => some (.and a b)
    | _, _ => none
  | .any p q => match compileX p, compileX q with
    | some a, some b => some (.or a b)
    | _, _ => none
  | .ex .. => none

set_option linter.flexible false in
theorem sqlX_true : ∀ (c : BCond) (e : SX), compileX c = some e →
    ∀ st r, (sqlX e r = some true ↔ checkB st c r = true) := by
  intro c
  induction c with
  | eq f v =>
    intro e h st r; simp [compileX] at h; subst h
    rw [sqlX, sql3_compile]
    cases hr : r f <;> simp [Compile.check, checkB, encRec, hr, enc_inj.eq_iff]
  | isIn f vs =>
    intro e h st r; simp [compileX] at h; subst h
    rw [sqlX, sql3_compile]
    cases hr : r f <;> simp [Compile.check, checkB, encRec, hr, enc_inj.eq_iff]
  | cmp o f v =>
    intro e h st r; simp [compileX] at h; subst h
    cases hr : r f <;> simp [sqlX, checkB, hr, cmpV]
  | all p q ihp ihq =>
    intro e h st r
    simp only [compileX] at h
    cases hp : compileX p <;> cases hq : compileX q <;> simp [hp, hq] at h
    subst h
    simp [sqlX, kand_true, checkB, ihp _ hp st r, ihq _ hq st r]
  | any p q ihp ihq =>
    intro e h st r
    simp only [compileX] at h
    cases hp : compileX p <;> cases hq : compileX q <;> simp [hp, hq] at h
    subst h
    simp [sqlX, kor_true, checkB, ihp _ hp st r, ihq _ hq st r]
  | ex res fld k _ => intro e h; simp [compileX] at h

set_option linter.flexible false in
theorem flow_compiles (cfg : Cfg) (env : Env) :
    ∀ (c : RCond) (c' : BCond), bindG cfg .flow env c = some c' → (compileX c').isSome := by
  intro c
  induction c with
  | eq f t =>
    intro c' h
    simp only [bindG] at h
    split_ifs at h
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov => simp [ht] at h; subst h; cases ov <;> simp [atomOf, compileX]
  | isIn f ts =>
    intro c' h
    simp only [bindG] at h
    split_ifs at h
    cases hl : bindL cfg env (env.ftype f) ts with
    | none => simp [hl] at h
    | some ovs => simp [hl] at h; subst h; simp [compileX]
  | cmp o f t =>
    intro c' h
    simp only [bindG] at h
    split_ifs at h
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov => simp [ht] at h; subst h; cases ov <;> simp [atomOf, compileX]
  | all p q ihp ihq =>
    intro c' h
    simp only [bindG] at h
    cases hp : bindG cfg .flow env p <;> cases hq : bindG cfg .flow env q <;> simp [hp, hq] at h
    subst h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ihp _ hp)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ihq _ hq)
    simp [compileX, ha, hb]
  | any p q ihp ihq =>
    intro c' h
    simp only [bindG] at h
    cases hp : bindG cfg .flow env p <;> cases hq : bindG cfg .flow env q <;> simp [hp, hq] at h
    subst h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (ihp _ hp)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ihq _ hq)
    simp [compileX, ha, hb]
  | ex res fld k _ => intro c' h; simp [bindG] at h

/-- Law 3 (`bound_faithful`): "a condition bound in flow mode lies in the fragment of `compile_faithful` (with `Cmp`):
the Go check and SQL agree on it". -/
theorem bound_faithful (env : Env) (c : RCond) (c' : BCond) (h : bind .flow env c = some c') :
    ∃ e, compileX c' = some e ∧
      ∀ st (rows : List Rec), rows.filter (fun r => decide (sqlX e r = some true)) = rows.filter (checkB st c') := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (flow_compiles {} env c c' h)
  refine ⟨e, he, fun st rows => List.filter_congr fun r _ => ?_⟩
  by_cases hc : checkB st c' r = true
  · simp [hc, (sqlX_true c' e he st r).2 hc]
  · have : ¬ sqlX e r = some true := fun h' => hc ((sqlX_true c' e he st r).1 h')
    simp [hc, this]

/-! ## Law 4: a flow condition reads only the environment -/

theorem bindG_flow_store (cfg : Cfg) (env : Env) :
    ∀ (c : RCond) (c' : BCond), bindG cfg .flow env c = some c' →
      ∀ (st₁ st₂ : Store) r, evalR st₁ env c r = evalR st₂ env c r := by
  intro c
  induction c with
  | eq f t => intro _ _ _ _ _; rfl
  | isIn f ts => intro _ _ _ _ _; rfl
  | cmp o f t => intro _ _ _ _ _; rfl
  | all p q ihp ihq =>
    intro c' h st₁ st₂ r
    simp only [bindG] at h
    cases hp : bindG cfg .flow env p <;> cases hq : bindG cfg .flow env q <;> simp [hp, hq] at h
    simp [evalR, ihp _ hp st₁ st₂ r, ihq _ hq st₁ st₂ r]
  | any p q ihp ihq =>
    intro c' h st₁ st₂ r
    simp only [bindG] at h
    cases hp : bindG cfg .flow env p <;> cases hq : bindG cfg .flow env q <;> simp [hp, hq] at h
    simp [evalR, ihp _ hp st₁ st₂ r, ihq _ hq st₁ st₂ r]
  | ex res fld k _ => intro c' h; simp [bindG] at h

/-- Law 4 (`flow_cond_reads_only_env`): "in flow mode, a bound condition's value on the trigger record depends only on
the environment: two stores give the same answer". -/
theorem flow_cond_reads_only_env (env : Env) (c : RCond) (c' : BCond) (h : bind .flow env c = some c')
    (st₁ st₂ : Store) (r : Rec) : checkB st₁ c' r = checkB st₂ c' r := by
  rw [bind_preserves _ _ _ _ h, bind_preserves _ _ _ _ h]
  exact bindG_flow_store {} env c c' h st₁ st₂ r

/-! ## Law 5: a Secret never steers -/

/-- Two slots that agree except in the value of a Secret. -/
def slotRel : Option Slot → Option Slot → Prop
  | none, none => True
  | some a, some b => a.ty = b.ty ∧ a.secret = b.secret ∧ a.ran = b.ran ∧ (a.secret = false → a.val = b.val)
  | _, _ => False

/-- Two environments equal except in the values at Secret paths. -/
structure SameBut (e₁ e₂ : Env) : Prop where
  at_eq : e₁.At = e₂.At
  ftype_eq : e₁.ftype = e₂.ftype
  fsec_eq : e₁.fsec = e₂.fsec
  slots : ∀ p, slotRel (e₁.slot p) (e₂.slot p)

theorem bindT_same {cfg : Cfg} (hc : cfg.refuseSecret = true) {e₁ e₂ : Env} (h : SameBut e₁ e₂) (ty : Ty)
    (t : Term) : bindT cfg e₁ ty t = bindT cfg e₂ ty t := by
  cases t with
  | const v => rfl
  | now d => simp only [bindT, h.at_eq]
  | ref p =>
    have hs := h.slots p
    simp only [bindT]
    rcases ha : e₁.slot p with _ | ⟨ta, sa, ra, va⟩ <;> rcases hb : e₂.slot p with _ | ⟨tb, sb, rb, vb⟩ <;>
      simp only [ha, hb, slotRel] at hs ⊢
    all_goals (obtain ⟨rfl, rfl, rfl, hv⟩ := hs; cases sa <;> simp_all)

theorem bindL_same {cfg : Cfg} (hc : cfg.refuseSecret = true) {e₁ e₂ : Env} (h : SameBut e₁ e₂) (ty : Ty) :
    ∀ ts : List Term, bindL cfg e₁ ty ts = bindL cfg e₂ ty ts
  | [] => rfl
  | t :: ts => by simp only [bindL, bindT_same hc h ty t, bindL_same hc h ty ts]

theorem bindG_same {cfg : Cfg} (hc : cfg.refuseSecret = true) (m : Mode) {e₁ e₂ : Env} (h : SameBut e₁ e₂)
    (c : RCond) : bindG cfg m e₁ c = bindG cfg m e₂ c := by
  induction c with
  | eq f t => simp [bindG, fieldOk, h.ftype_eq, h.fsec_eq, bindT_same hc h]
  | isIn f ts => simp [bindG, fieldOk, h.ftype_eq, h.fsec_eq, bindL_same hc h]
  | cmp o f t => simp [bindG, fieldOk, h.ftype_eq, h.fsec_eq, bindT_same hc h]
  | all p q ihp ihq => simp only [bindG, ihp, ihq]
  | any p q ihp ihq => simp only [bindG, ihp, ihq]
  | ex res fld k ih => simp [bindG, fieldOk, h.fsec_eq, ih]

set_option linter.flexible false in
/-- A bound condition reads no Secret field of the judged record. -/
theorem bindG_rec_same {cfg : Cfg} (hc : cfg.refuseSecretField = true) (m : Mode) (env : Env) {r₁ r₂ : Rec}
    (hr : ∀ f, env.fsec f = false → r₁ f = r₂ f) :
    ∀ (c : RCond) (c' : BCond), bindG cfg m env c = some c' → ∀ st, checkB st c' r₁ = checkB st c' r₂ := by
  have fok : ∀ f, fieldOk cfg env f = true → r₁ f = r₂ f := fun f hf => hr f (by simpa [fieldOk, hc] using hf)
  intro c
  induction c with
  | eq f t =>
    intro c' h st
    simp only [bindG] at h
    split_ifs at h with hf
    have e := fok f hf
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov => simp [ht] at h; subst h; cases ov <;> simp [atomOf, checkB, e]
  | isIn f ts =>
    intro c' h st
    simp only [bindG] at h
    split_ifs at h with hf
    have e := fok f hf
    cases hl : bindL cfg env (env.ftype f) ts with
    | none => simp [hl] at h
    | some ovs => simp [hl] at h; subst h; simp [checkB, e]
  | cmp o f t =>
    intro c' h st
    simp only [bindG] at h
    split_ifs at h with hf
    have e := fok f (by simp only [Bool.and_eq_true] at hf; exact hf.1)
    cases ht : bindT cfg env (env.ftype f) t with
    | none => simp [ht] at h
    | some ov => simp [ht] at h; subst h; cases ov <;> simp [atomOf, checkB, e]
  | all p q ihp ihq =>
    intro c' h st
    simp only [bindG] at h
    cases hp : bindG cfg m env p <;> cases hq : bindG cfg m env q <;> simp [hp, hq] at h
    subst h
    simp [checkB, ihp _ hp st, ihq _ hq st]
  | any p q ihp ihq =>
    intro c' h st
    simp only [bindG] at h
    cases hp : bindG cfg m env p <;> cases hq : bindG cfg m env q <;> simp [hp, hq] at h
    subst h
    simp [checkB, ihp _ hp st, ihq _ hq st]
  | ex res fld k _ =>
    intro c' h st
    simp only [bindG] at h
    split_ifs at h with hm hf
    simp only [Bool.and_eq_true] at hf
    have e := fok idF hf.2
    cases hk : bindG cfg m env k with
    | none => simp [hk] at h
    | some k' => simp [hk] at h; subst h; simp [checkB, joins, e]

/-- Law 5 (`secret_never_steers`): "a condition that binds never depends on a Secret value": two (environment,
record) pairs equal except in the values at Secret paths and in the Secret fields of the record bind to the same
result, and a bound condition answers the same on the two records. -/
theorem secret_never_steers (m : Mode) (e₁ e₂ : Env) (h : SameBut e₁ e₂) (r₁ r₂ : Rec)
    (hr : ∀ f, e₁.fsec f = false → r₁ f = r₂ f) (c : RCond) :
    bind m e₁ c = bind m e₂ c ∧ ∀ c', bind m e₁ c = some c' → ∀ st, checkB st c' r₁ = checkB st c' r₂ :=
  ⟨bindG_same rfl m h c, fun c' hc st => bindG_rec_same rfl m e₁ hr c c' hc st⟩

/-! ## Law 6: the switch, bound as a whole -/

structure Switch (C T : Type) where
  cases : List (C × T)
  dflt : Option T

def valid {C T : Type} (s : Switch C T) : Bool := s.dflt.isSome && decide (s.cases.length ≤ 16)

/-- First match wins, else the default. -/
def pick {T : Type} (st : Store) (s : Switch BCond T) (r : Rec) : Option T :=
  match s.cases.find? (fun ct => checkB st ct.1 r) with
  | some ct => some ct.2
  | none => s.dflt

/-- The successors a run takes. -/
def next {T : Type} (st : Store) (s : Switch BCond T) (r : Rec) : List T := (pick st s r).toList

def bindCases {T : Type} (cfg : Cfg) (m : Mode) (env : Env) : List (RCond × T) → Option (List (BCond × T))
  | [] => some []
  | ct :: cs => match bindG cfg m env ct.1, bindCases cfg m env cs with
    | some a, some b => some ((a, ct.2) :: b)
    | _, _ => none

/-- The whole switch is bound before any case is judged: all or nothing. -/
def bindSwitchG {T : Type} (cfg : Cfg) (env : Env) (s : Switch RCond T) : Option (Switch BCond T) :=
  (bindCases cfg .flow env s.cases).map fun cs => ⟨cs, s.dflt⟩

def bindSwitch {T : Type} (env : Env) (s : Switch RCond T) : Option (Switch BCond T) := bindSwitchG {} env s

set_option linter.flexible false in
theorem bindCases_none_iff {T : Type} (cfg : Cfg) (m : Mode) (env : Env) :
    ∀ cs : List (RCond × T), bindCases cfg m env cs = none ↔ ∃ ct ∈ cs, bindG cfg m env ct.1 = none
  | [] => by simp [bindCases]
  | ct :: cs => by
    have ih := bindCases_none_iff cfg m env cs
    simp only [bindCases]
    cases h1 : bindG cfg m env ct.1 <;> cases h2 : bindCases cfg m env cs <;> (try simp_all); exact ih

set_option linter.flexible false in
theorem bindCases_length {T : Type} (cfg : Cfg) (m : Mode) (env : Env) :
    ∀ (cs : List (RCond × T)) cs', bindCases cfg m env cs = some cs' → cs'.length = cs.length
  | [], cs', h => by simp [bindCases] at h; simp [← h]
  | ct :: cs, cs', h => by
    simp only [bindCases] at h
    cases h1 : bindG cfg m env ct.1 <;> cases h2 : bindCases cfg m env cs <;> simp [h1, h2] at h
    subst h
    simp [bindCases_length cfg m env cs _ h2]

set_option linter.flexible false in
theorem pick_one_way {T : Type} (st : Store) (s : Switch BCond T) (r : Rec) (hv : valid s = true) :
    ∃ t, next st s r = [t] ∧
      (s.cases.filter (fun ct => checkB st ct.1 r) = [] → some t = s.dflt) ∧
      (∀ ct rest, s.cases.filter (fun ct => checkB st ct.1 r) = ct :: rest → t = ct.2) := by
  have hd : s.dflt.isSome := by simp [valid] at hv; exact hv.1
  have hf : (s.cases.filter (fun ct => checkB st ct.1 r)).head? = s.cases.find? (fun ct => checkB st ct.1 r) :=
    List.head?_filter
  cases hfind : s.cases.find? (fun ct => checkB st ct.1 r) with
  | some ct =>
    refine ⟨ct.2, by simp [next, pick, hfind], fun h0 => ?_, fun ct' rest h1 => ?_⟩
    · rw [h0, hfind] at hf; simp at hf
    · rw [h1, hfind] at hf; simp at hf; rw [hf]
  | none =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hd
    refine ⟨t, by simp [next, pick, hfind, ht], fun _ => ht.symm, fun ct' rest h1 => ?_⟩
    rw [h1, hfind] at hf; simp at hf

set_option linter.flexible false in
/-- Law 6 (`switch_one_way`): "a switch with a default picks exactly one target, the first case that holds, else the
default; the validator refuses a switch without a default or with more than 16 cases". The switch is bound as a
whole: it is refused (a run error) exactly when one of its cases is refused, before any case is judged; a switch that
binds and that the validator accepts takes exactly one way. The `valid` iff is the definition of `valid`. -/
theorem switch_one_way {T : Type} (env : Env) (st : Store) (s : Switch RCond T) (r : Rec) :
    (bindSwitch env s = none ↔ ∃ ct ∈ s.cases, bind .flow env ct.1 = none) ∧
    (∀ s', bindSwitch env s = some s' → valid s = true → ∃ t, next st s' r = [t] ∧
      (s'.cases.filter (fun ct => checkB st ct.1 r) = [] → some t = s.dflt) ∧
      (∀ ct rest, s'.cases.filter (fun ct => checkB st ct.1 r) = ct :: rest → t = ct.2)) ∧
    (valid s = true ↔ s.dflt.isSome ∧ s.cases.length ≤ 16) := by
  refine ⟨?_, fun s' hs hv => ?_, by simp [valid]⟩
  · simp only [bindSwitch, bindSwitchG, Option.map_eq_none_iff]; exact bindCases_none_iff {} .flow env s.cases
  · simp only [bindSwitch, bindSwitchG] at hs
    cases hc : bindCases {} .flow env s.cases with
    | none => simp [hc] at hs
    | some cs =>
      simp [hc] at hs; subst hs
      have hl := bindCases_length {} .flow env s.cases cs hc
      exact pick_one_way st _ r (by simpa [valid, hl] using hv)

/-! ## Law 7: type checked; a step that did not run; Exists refused at publish -/

theorem bindL_fail {cfg : Cfg} {env : Env} {ty : Ty} {t : Term} (ht : bindT cfg env ty t = none) :
    ∀ ts : List Term, t ∈ ts → bindL cfg env ty ts = none
  | [], h => by simp at h
  | u :: us, h => by
    simp only [bindL]
    rcases List.mem_cons.1 h with rfl | h'
    · simp [ht]
    · simp [bindL_fail ht us h']

/-- A refused reference refuses its atom, in `eq`, `cmp` and `In`. -/
theorem atoms_refused (m : Mode) (env : Env) (f : Fld) (p : Path)
    (ht : bindT {} env (env.ftype f) (.ref p) = none) :
    bind m env (.eq f (.ref p)) = none ∧
    (∀ o, bind m env (.cmp o f (.ref p)) = none) ∧
    (∀ ts, Term.ref p ∈ ts → bind m env (.isIn f ts) = none) := by
  refine ⟨?_, fun o => ?_, fun ts hm' => ?_⟩
  · simp only [bind, bindG]; split_ifs <;> simp [ht]
  · simp only [bind, bindG]; split_ifs <;> simp [ht]
  · simp only [bind, bindG]; split_ifs <;> simp [bindL_fail ht ts hm']

set_option linter.flexible false in
theorem bindT_ref_mismatch (env : Env) (ty : Ty) (p : Path) (s : Slot) (hs : env.slot p = some s)
    (hm : s.ty ≠ ty ∨ ∃ v, s.val = some v ∧ v.ty ≠ ty) : bindT {} env ty (.ref p) = none := by
  simp only [bindT, hs]
  split_ifs with h1 h2 h3 <;> try rfl
  exfalso
  rcases hm with hm | ⟨v, hv, hm⟩
  · simp at h3; exact hm h3.1
  · simp [hv, tyOk] at h3; exact hm h3.2

/-- Law 7 (`type_checked`): "a reference whose value does not have the declared type of the field it is compared with
fails to bind" (in `eq`, `cmp` and `In`; kinds are int, instant, string). -/
theorem type_checked (m : Mode) (env : Env) (f : Fld) (p : Path) (s : Slot) (hs : env.slot p = some s)
    (hm : s.ty ≠ env.ftype f ∨ ∃ v, s.val = some v ∧ v.ty ≠ env.ftype f) :
    bind m env (.eq f (.ref p)) = none ∧
    (∀ o, bind m env (.cmp o f (.ref p)) = none) ∧
    (∀ ts, Term.ref p ∈ ts → bind m env (.isIn f ts) = none) :=
  atoms_refused m env f p (bindT_ref_mismatch env _ p s hs hm)

/-- A reference to a step that did not run (skipped, disabled, failed under `on_error: continue`) fails to bind: the
run errors, it never reads NULL (a NULL from a step that RAN binds, and is FALSE: `ex_null_ran_false`). -/
theorem not_run_refused (m : Mode) (env : Env) (f : Fld) (p : Path) (s : Slot) (hs : env.slot p = some s)
    (hr : s.ran = false) :
    bind m env (.eq f (.ref p)) = none ∧
    (∀ o, bind m env (.cmp o f (.ref p)) = none) ∧
    (∀ ts, Term.ref p ∈ ts → bind m env (.isIn f ts) = none) :=
  atoms_refused m env f p (by simp [bindT, hs, hr])

theorem bind_fails_all (m : Mode) (env : Env) (p q : RCond) (h : bind m env p = none ∨ bind m env q = none) :
    bind m env (.all p q) = none := by
  simp only [bind, bindG] at h ⊢
  rcases h with h | h
  · rw [h]
  · rw [h]; cases bindG {} m env p <;> rfl

theorem bind_fails_any (m : Mode) (env : Env) (p q : RCond) (h : bind m env p = none ∨ bind m env q = none) :
    bind m env (.any p q) = none := by
  simp only [bind, bindG] at h ⊢
  rcases h with h | h
  · rw [h]
  · rw [h]; cases bindG {} m env p <;> rfl

/-- The condition holds an `Exists` somewhere. -/
def hasEx : RCond → Bool
  | .all p q | .any p q => hasEx p || hasEx q
  | .ex .. => true
  | _ => false

/-- `Exists` is refused in a flow for EVERY environment: the validator refuses it at publish, before any run. -/
theorem exists_refused_at_publish (cfg : Cfg) (c : RCond) (h : hasEx c = true) (env : Env) :
    bindG cfg .flow env c = none := by
  induction c with
  | eq | isIn | cmp => simp [hasEx] at h
  | all p q ihp ihq | any p q ihp ihq =>
    simp only [hasEx, Bool.or_eq_true] at h
    simp only [bindG]
    rcases h with h | h
    · rw [ihp h]
    · rw [ihq h]; cases bindG cfg .flow env p <;> rfl
  | ex => simp [bindG]

/-! ## Witnesses (fields: 0 id, 1 amount, 2 region, 3 created (an instant), 6 a Secret field; paths: 0
`$trigger.amount`, 1 `$actor.region`, 2 `$input.apiKey` (Secret), 3 `$input.limit` (declared int, holding the JSON
string "500"), 4 `$steps.check.limit` (the step did not run), 7 `$steps.score.limit` (the step ran, NULL)) -/

def ftype0 : Fld → Ty := fun f => if f = 2 then .str else if f = 3 then .inst else .int

def env0 (k : ℕ) : Env where
  slot := fun p => match p with
    | 0 => some ⟨.int, false, true, some (.int 900)⟩
    | 1 => some ⟨.str, false, true, some (.str 7)⟩
    | 2 => some ⟨.str, true, true, some (.str k)⟩
    | 3 => some ⟨.int, false, true, some (.str 500)⟩
    | 4 => some ⟨.int, false, false, none⟩
    | 7 => some ⟨.int, false, true, none⟩
    | _ => none
  At := 1000
  ftype := ftype0
  fsec := fun f => f = 6

def mkRec (id amount region created : Option V) : Rec := fun f => match f with
  | 0 => id
  | 1 => amount
  | 2 => region
  | 3 => created
  | _ => none

def noStore : Store := fun _ => []

/-- "The trigger's amount is over 500 and the record's region is the actor's region". -/
def cAmountRegion : RCond := .all (.cmp .gt 1 (.const (.int 500))) (.eq 2 (.ref 1))

/-- Non-vacuity of laws 1, 3, 4: it binds in flow mode; the bound condition accepts a record of the actor's region
over 500, refuses one of another region, on the Go check, the lazy meaning and SQL alike. -/
theorem ex_binds :
    bind .flow (env0 0) cAmountRegion = some (.all (.cmp .gt 1 (.int 500)) (.eq 2 (.str 7))) ∧
    checkB noStore (.all (.cmp .gt 1 (.int 500)) (.eq 2 (.str 7)))
      (mkRec (some (.int 1)) (some (.int 900)) (some (.str 7)) none) = true ∧
    evalR noStore (env0 0) cAmountRegion (mkRec (some (.int 1)) (some (.int 900)) (some (.str 7)) none) = true ∧
    evalR noStore (env0 0) cAmountRegion (mkRec (some (.int 1)) (some (.int 900)) (some (.str 8)) none) = false ∧
    compileX (.all (.cmp .gt 1 (.int 500)) (.eq 2 (.str 7))) =
      some (.and (.cmp .gt 1 (.int 500)) (.base (compile (.eq 2 (enc (.str 7)))))) ∧
    sqlX (.and (.cmp .gt 1 (.int 500)) (.base (compile (.eq 2 (enc (.str 7))))))
      (mkRec (some (.int 1)) (some (.int 900)) (some (.str 7)) none) = some true ∧
    sqlX (.and (.cmp .gt 1 (.int 500)) (.base (compile (.eq 2 (enc (.str 7))))))
      (mkRec (some (.int 1)) (some (.int 900)) (some (.str 8)) none) = some false := by
  refine ⟨rfl, by decide, by decide, by decide, rfl, by decide, by decide⟩

/-- The window "created in the last 72 hours" as written in the brief: `created > now-72 AND created <= now`. -/
def cWindow : RCond := .all (.cmp .gt 3 (.now (-72))) (.cmp .le 3 (.now 0))

/-- Non-vacuity of law 2: the window binds to instants at `At = 1000` and accepts a record created at 990. -/
theorem ex_window :
    bind .flow (env0 0) cWindow = some (.all (.cmp .gt 3 (.inst 928)) (.cmp .le 3 (.inst 1000))) ∧
    evalR noStore (env0 0) cWindow (mkRec none none none (some (.inst 990))) = true := by
  refine ⟨rfl, by decide⟩

/-- Non-vacuity of law 5: environments differing in the Secret's value, and records differing in the Secret field 6,
bind a condition reading the actor's region to the same constant, which answers the same on both records; one reading
the Secret path, or testing the Secret field, fails. -/
theorem ex_secret_same :
    SameBut (env0 1) (env0 2) ∧
    bind .flow (env0 1) (.eq 2 (.ref 1)) = some (.eq 2 (.str 7)) ∧
    bind .flow (env0 2) (.eq 2 (.ref 1)) = some (.eq 2 (.str 7)) ∧
    checkB noStore (.eq 2 (.str 7)) (fun f => if f = 6 then some (.int 1) else some (.str 7)) =
      checkB noStore (.eq 2 (.str 7)) (fun f => if f = 6 then some (.int 2) else some (.str 7)) ∧
    bind .flow (env0 1) (.eq 2 (.ref 2)) = none ∧
    bind .flow (env0 1) (.eq 6 (.const (.int 1))) = none := by
  refine ⟨⟨rfl, rfl, rfl, fun p => ?_⟩, rfl, rfl, by decide, rfl, rfl⟩
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [env0, slotRel]
  | _ + 8 => simp [env0, slotRel]

/-- Non-vacuity of law 7: `amount < $input.limit` with the limit holding a string is refused, as is an amount
compared with an instant (`amount > now-72h`); with the trigger's amount (an integer) it binds. -/
theorem ex_type_refused :
    bind .flow (env0 0) (.cmp .lt 1 (.ref 3)) = none ∧
    bind .flow (env0 0) (.cmp .gt 1 (.now (-72))) = none ∧
    bind .flow (env0 0) (.cmp .lt 1 (.ref 0)) = some (.cmp .lt 1 (.int 900)) := ⟨rfl, rfl, rfl⟩

/-- A NULL from a step that ran binds, to a condition FALSE for every record (here an amount of 10⁶). -/
theorem ex_null_ran_false :
    bind .flow (env0 0) (.cmp .gt 1 (.ref 7)) = some (.isIn 1 []) ∧
    checkB noStore (.isIn 1 []) (mkRec none (some (.int 1000000)) none none) = false := ⟨rfl, by decide⟩

def swBig : Switch RCond ℕ := ⟨[(.cmp .gt 1 (.const (.int 500)), 1)], some 0⟩

/-- Non-vacuity of law 6: a valid switch binds, and sends 900 to the case and 100 to the default; a switch with a
refused case is refused as a whole. -/
theorem ex_switch :
    valid swBig = true ∧
    bindSwitch (env0 0) swBig = some ⟨[(.cmp .gt 1 (.int 500), 1)], some 0⟩ ∧
    next noStore (⟨[(.cmp .gt 1 (.int 500), 1)], some 0⟩ : Switch BCond ℕ)
      (mkRec none (some (.int 900)) none none) = [1] ∧
    next noStore (⟨[(.cmp .gt 1 (.int 500), 1)], some 0⟩ : Switch BCond ℕ)
      (mkRec none (some (.int 100)) none none) = [0] ∧
    bindSwitch (env0 0) (⟨[(.cmp .gt 1 (.const (.int 500)), 1), (.cmp .gt 1 (.ref 4), 2)], some 0⟩ :
      Switch RCond ℕ) = none := by
  refine ⟨rfl, rfl, by decide, by decide, rfl⟩

/-! ## Controls -/

/-- "Is there an order of id 1 with region 7": a condition with `Exists`. -/
def cExists : RCond := .ex 9 5 (.eq 2 (.const (.str 7)))

/-- One order of resource 9, of region 7, whose field 5 points at the record of id 1. -/
def order1 : Rec := fun f => if f = 5 then some (.int 1) else if f = 2 then some (.str 7) else none

def oneOrder : Store := fun res => if res = 9 then [order1] else []

/-- Control (`Exists` refused in a flow): scope-mode binding binds an `Exists`; two stores that differ in one record
(an order the principal may not read) give different answers on the same trigger record, so a flow branching on it
would reveal the record. Flow mode refuses it (`flow_cond_reads_only_env` then holds). -/
theorem exists_in_flow_leaks :
    bind .flow (env0 0) cExists = none ∧
    ∃ c', bind .scope (env0 0) cExists = some c' ∧
      checkB noStore c' (mkRec (some (.int 1)) none none none) = false ∧
      checkB oneOrder c' (mkRec (some (.int 1)) none none none) = true := by
  refine ⟨rfl, _, rfl, by decide, by decide⟩

/-- `now` read per atom at a wall clock `clk` that ticks at each read: atom `i` sees `clk i`. -/
def evalWall (st : Store) (env : Env) (clk : ℕ → ℤ) : ℕ → RCond → Rec → Bool × ℕ
  | i, .all p q, r =>
    let a := evalWall st env clk i p r
    let b := evalWall st env clk a.2 q r
    (a.1 && b.1, b.2)
  | i, .any p q, r =>
    let a := evalWall st env clk i p r
    let b := evalWall st env clk a.2 q r
    (a.1 || b.1, b.2)
  | i, c, r => (evalR st { env with At := clk i } c r, i + 1)

/-- Control (one instant): with `now` read per atom from a clock that advances (`t₁`, then `t₁ + 1`), for EVERY single
instant `A` there is a record of the window `created > now-72 AND created <= now` on which the lazy answer differs
from the answer at `A`: the window is no 72-unit window at all (it is 73 wide). -/
theorem lazy_now_splits_window (st : Store) (env : Env) (t₁ A : ℤ) :
    ∃ x : ℤ, (evalWall st env (fun i => t₁ + i) 0 cWindow (mkRec none none none (some (.inst x)))).1 ≠
      evalR st { env with At := A } cWindow (mkRec none none none (some (.inst x))) := by
  have key : ∀ x : ℤ,
      (evalWall st env (fun i => t₁ + i) 0 cWindow (mkRec none none none (some (.inst x)))).1 =
        (decide (x > t₁ + 0 + -72) && decide (x ≤ t₁ + 1 + 0)) ∧
      evalR st { env with At := A } cWindow (mkRec none none none (some (.inst x))) =
        (decide (x > A + -72) && decide (x ≤ A + 0)) := by
    intro x
    constructor <;> rfl
  by_cases h1 : A ≤ t₁
  · refine ⟨t₁ + 1, ?_⟩
    rw [(key _).1, (key _).2, ne_eq, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · by_cases h2 : A = t₁ + 1
    · refine ⟨t₁ - 71, ?_⟩
      rw [(key _).1, (key _).2, ne_eq, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · refine ⟨A, ?_⟩
      rw [(key _).1, (key _).2, ne_eq, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- A binder that lets a Secret path through. -/
def cfgLeak : Cfg := { refuseSecret := false }

/-- Control (no Secret reference): the leaking binder binds `region = $input.apiKey` in two environments that differ
only in the Secret's value, and the bound conditions answer differently on one record: the branch taken reveals
whether the Secret is 1. -/
theorem secret_ref_steers :
    SameBut (env0 1) (env0 2) ∧
    bindG cfgLeak .flow (env0 1) (.eq 2 (.ref 2)) = some (.eq 2 (.str 1)) ∧
    bindG cfgLeak .flow (env0 2) (.eq 2 (.ref 2)) = some (.eq 2 (.str 2)) ∧
    checkB noStore (.eq 2 (.str 1)) (mkRec none none (some (.str 1)) none) = true ∧
    checkB noStore (.eq 2 (.str 2)) (mkRec none none (some (.str 1)) none) = false :=
  ⟨ex_secret_same.1, rfl, rfl, by decide, by decide⟩

/-- A binder that lets a condition test a Secret field. -/
def cfgField : Cfg := { refuseSecretField := false }

/-- Control (no Secret field): the binder without the field check binds `field6 = 1` (field 6 is Secret), and two
records that differ only in that field take different branches: a bit of the Secret. `bind` refuses it. -/
theorem secret_field_steers :
    bind .flow (env0 0) (.eq 6 (.const (.int 1))) = none ∧
    bindG cfgField .flow (env0 0) (.eq 6 (.const (.int 1))) = some (.eq 6 (.int 1)) ∧
    (∀ f, (env0 0).fsec f = false →
      (fun f => if f = 6 then some (V.int 1) else none : Rec) f = (fun f => if f = 6 then some (V.int 2) else none : Rec) f) ∧
    checkB noStore (.eq 6 (.int 1)) (fun f => if f = 6 then some (.int 1) else none) = true ∧
    checkB noStore (.eq 6 (.int 1)) (fun f => if f = 6 then some (.int 2) else none) = false := by
  refine ⟨rfl, rfl, fun f hf => ?_, by decide, by decide⟩
  simp [env0] at hf; simp [hf]

/-- A binder that reads a step that did not run as NULL. -/
def cfgNull : Cfg := { refuseNotRun := false }

/-- "If the amount is over the manual-review limit, review by hand (1); else approve automatically (0)". -/
def swReview : Switch RCond ℕ := ⟨[(.cmp .gt 1 (.ref 4), 1)], some 0⟩

/-- Control (a step that did not run is an error): the review step was skipped; a binder that reads it as NULL binds
the switch, the case is FALSE, and an amount of 10⁶ is approved automatically by the default. `bindSwitch` refuses the
switch: the run errors and escalates. -/
theorem skipped_step_takes_default :
    bindSwitch (env0 0) swReview = none ∧
    bindSwitchG cfgNull (env0 0) swReview = some ⟨[(.isIn 1 [], 1)], some 0⟩ ∧
    next noStore (⟨[(.isIn 1 [], 1)], some 0⟩ : Switch BCond ℕ) (mkRec none (some (.int 1000000)) none none) = [0] :=
  ⟨rfl, rfl, by decide⟩

/-- Control (required default): a switch without a default picks no target for an amount of 100: the run has no
successor; the validator refuses it. -/
theorem no_default_stalls :
    let s : Switch BCond ℕ := ⟨[(.cmp .gt 1 (.int 500), 1)], none⟩
    valid s = false ∧ next noStore s (mkRec none (some (.int 100)) none none) = [] := by
  refine ⟨rfl, by decide⟩

/-- The hit policy "every case that holds". -/
def nextAll {T : Type} (st : Store) (s : Switch BCond T) (r : Rec) : List T :=
  (s.cases.filter fun ct => checkB st ct.1 r).map Prod.snd

/-- Control (first match): with "every case that holds", an amount of 900 over the cases `> 500` and `> 100` takes
two ways; first match takes one. -/
theorem all_matches_two_ways :
    let s : Switch BCond ℕ := ⟨[(.cmp .gt 1 (.int 500), 1), (.cmp .gt 1 (.int 100), 2)], some 0⟩
    nextAll noStore s (mkRec none (some (.int 900)) none none) = [1, 2] ∧
    next noStore s (mkRec none (some (.int 900)) none none) = [1] := by
  refine ⟨by decide, by decide⟩

/-- A binder without the type check. -/
def cfgUntyped : Cfg := { typeCheck := false }

/-- Control (type check): `amount < $input.limit`, the limit holding the JSON string "500": `bind` refuses it; a binder
without the type check binds it, and z0's own check then answers FALSE for an amount of 100, which is below 500: a
wrong branch, silently, with no error. -/
theorem untyped_ref_silently_false :
    bind .flow (env0 0) (.cmp .lt 1 (.ref 3)) = none ∧
    bindG cfgUntyped .flow (env0 0) (.cmp .lt 1 (.ref 3)) = some (.cmp .lt 1 (.str 500)) ∧
    checkB noStore (.cmp .lt 1 (.str 500)) (mkRec none (some (.int 100)) none none) = false ∧
    (100 : ℤ) < 500 := by
  refine ⟨rfl, rfl, by decide, by decide⟩

/-- A lazy binder: it binds and judges one case at a time and stops at the first that holds (`none`: a run error). -/
def lazyNext {T : Type} (st : Store) (env : Env) (dflt : Option T) (r : Rec) : List (RCond × T) → Option (Option T)
  | [] => some dflt
  | (c, t) :: rest => match bind .flow env c with
    | none => none
    | some b => if checkB st b r then some (some t) else lazyNext st env dflt r rest

/-- "Over 50, take way 1; over the amount of the review step (which was skipped), take way 2; else way 0". -/
def swLazy : Switch RCond ℕ := ⟨[(.cmp .gt 1 (.const (.int 50)), 1), (.cmp .gt 1 (.ref 4), 2)], some 0⟩

/-- Control (a switch is bound as a whole, not one case at a time): the second case reads a step that did not run. A
binder that binds a case only when it reaches it never sees the error for an amount of 100, which case 1 takes: the
run goes on, and the same switch errors for an amount of 10 (the cases are not judged in the same way for every
record). `bindSwitch` refuses the switch for every record, before any case is judged. -/
theorem lazy_switch_hides_error :
    bindSwitch (env0 0) swLazy = none ∧
    lazyNext noStore (env0 0) swLazy.dflt (mkRec none (some (.int 100)) none none) swLazy.cases = some (some 1) ∧
    lazyNext noStore (env0 0) swLazy.dflt (mkRec none (some (.int 10)) none none) swLazy.cases = none :=
  ⟨rfl, by decide, by decide⟩

end Z0laws.Conditions

import Z0laws.Public

/-!
# Audience: a visitor is admitted only by an allow row that opts in (story 18.49, round table 85, owner decision 3)

Owner decision 3 (Calvin, 2026-12-10, D6 (b)): "A visitor is let in only by opting in, through a typed field on the
allow row. The meaning is the same for get and list. The scan of row expressions goes." The field is the row member
`"anonymous": true` (Calvin, 2026-12-10): a Bool, false when absent, on allow rows only. This file restates `Public`'s
L1 (the visitor's trace) and L2 (what a visitor's get and list depend on) on that field. Before 18.49 the Go admitted a
visitor by an allow row whose condition TEXT mentioned `$request.anonymous` (`readsVisitor`, a syntactic scan); the
plain model D6 (a) would judge a visitor like anyone, as `$actor.present` false, so every bare allow row on a read
would open it to the world (adversary B8).

Model. A row is three-valued, as the Go's `sortRows`: an allow row matches when its condition is true, a deny row fires
when it is not false. A condition (`Cond`) is a small expression: atoms on the record, `$request.anonymous` (`anon`),
`$actor.present` (`present`), and, or, not, Kleene-valued (`kand`, `kor`). A row covers some operations (`on`) and
carries the Bool member `anonymous` (read on allow rows only). `forWhoBy` is the one filter of the rows a request
sees: for the visitor, every deny row and only the allow rows with `anonymous = true`; for a principal, every row (the
member opts the visitor in and takes nobody out). `judge` is the get: the loop over the rows on one record. `compile`
is the list: the rows folded into ONE condition, `(any allow) AND NOT (any deny)`, as the SQL scope is, and `listOf`
keeps the records on which it is true. `tableRule` is the table of each resource as `Public.handle`'s Rule.

Laws.
* `visitor_needs_anonymous_row`: a visitor admitted to `op` on a record has an allow row with `anonymous = true`
  covering `op` whose condition is true on it, and every deny row covering `op` is false on it.
* `no_anonymous_row_admits_no_visitor`: a table with no allow row marked `anonymous: true` admits the visitor to
  nothing, get or list, WHATEVER its conditions are: a row that tests `$request.anonymous` included. Controls:
  `plain_model_opens` (D6 (a): a bare allow row admits the visitor) and `scan_admits_without_field` (the old scan: a
  row naming `$request.anonymous` without the member admits the visitor).
* `no_anonymous_row_read_401` (review M1): through `Public.handle`, a visitor's get or list of a resource whose table
  has no such row answers 401, embeds nothing and runs no store (the table is asked, nothing else).
* `list_is_get` (same meaning for get and list): the compiled list scope keeps exactly the records the per-record judge
  admits, for every requester. Control: `list_without_filter_disagrees` (a list compiled from the rows without the
  member's filter lists a record the get refuses).
* `visitor_store_follows_anonymous_row` (L1 on the field): every Rule a visitor's request asks and every store it runs
  is a read, and every store run on a resource `r'` for `o` follows an allow row of `r'`'s table marked
  `anonymous: true`, covering `o`, true on the state. It is `Public.visitor_touches_only_public` with `tableRule`.
* `unmarked_rows_invisible` (L2 on the field, the table side): adding allow rows without the member changes neither a
  visitor's get nor its list: a row written for signed-in callers never opens anything to everyone. Controls: the
  plain model and the scan both break it (`plain_model_opens`, `scan_admits_without_field` add one such row to the
  empty table). The store side of L2 is `Public.get_noninterference` and `list_noninterference` (any actor, the visitor
  one of them), with the visitor's scope that of `forWhoBy`.
Non-vacuity: `field_admits_visitor` (the member admits the visitor on get and list, a principal reads more),
`visitor_reads_with_field` (through `Public.handle`).

What these laws do NOT say: writes (a visitor's write answers 401 before any table: `Public.gate_before_rule`,
unchanged); which rows a principal sees (the member does not restrict them: a lead decision, open to change without
touching the visitor laws); patch field lists; aggregates read from the store; the parsing of the member.

The world the Go must make true:
* `anonymous` is a typed Bool member of the allow row, false when absent, stored and read as data; the visitor filter
  reads that member only, never the condition's text (`readsVisitor` and the parse in `forRequest` go);
* the get (`Table.Eval`, `forRequest`) and the list (`compile.go`, the visitor's set of allow rows) use the same filter;
* a visitor's get or list that no marked row admits answers 401 and runs no store, as today;
* every deny row applies to the visitor; a deny row carrying `anonymous` is refused at save (it would read as a
  narrowing the judge does not make);
* `$request.anonymous` stays a fact a row may test (it narrows a marked row), never an opt-in by itself;
* the list's SQL scope is Kleene: a deny row that cannot be judged on a record (a NULL field) drops the record from
  the visitor's list, as from the get, never through `COALESCE(deny, false)` or a NOT that swallows NULL
  (`two_valued_list_breaks`).
-/

namespace Z0laws.Audience

open Z0laws.Anonymous Z0laws.Public

/-! ## The model -/

def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- A row's condition on a record of type `ρ`. -/
inductive Cond (ρ : Type)
  | atom (p : ρ → Option Bool)
  | anon
  | present
  | and (a b : Cond ρ)
  | or (a b : Cond ρ)
  | not (a : Cond ρ)

variable {ρ : Type}

def Cond.eval : Cond ρ → Who → ρ → Option Bool
  | .atom p, _, x => p x
  | .anon, w, _ => some (decide (w = .visitor))
  | .present, w, _ => some (decide (w ≠ .visitor))
  | .and a b, w, x => kand (a.eval w x) (b.eval w x)
  | .or a b, w, x => kor (a.eval w x) (b.eval w x)
  | .not a, w, x => (a.eval w x).map (!·)

/-- The text scan of before 18.49: the condition names `$request.anonymous`. -/
def Cond.names : Cond ρ → Bool
  | .anon => true
  | .atom _ | .present => false
  | .and a b | .or a b => a.names || b.names
  | .not a => a.names

structure Row (ρ : Type) where
  allow : Bool
  on : Op → Bool
  /-- The member `"anonymous": true`; false when absent. -/
  anonymous : Bool
  cond : Cond ρ

/-- Which allow rows a visitor sees; deny rows are always kept. z0: the typed member. -/
def byField (r : Row ρ) : Bool := r.anonymous

/-- The rows a request of `w` sees, with `keep` the visitor's opt-in. -/
def forWhoBy (keep : Row ρ → Bool) (w : Who) (rows : List (Row ρ)) : List (Row ρ) :=
  if w = .visitor then rows.filter (fun r => !r.allow || keep r) else rows

def rowsBy (keep : Row ρ → Bool) (rows : List (Row ρ)) (w : Who) (op : Op) : List (Row ρ) :=
  (forWhoBy keep w rows).filter (·.on op)

/-- The get: the loop over the rows on one record (the Go's `sortRows`). -/
def judgeBy (keep : Row ρ → Bool) (rows : List (Row ρ)) (w : Who) (op : Op) (x : ρ) : Bool :=
  (rowsBy keep rows w op).any (fun r => r.allow && r.cond.eval w x == some true) &&
  (rowsBy keep rows w op).all (fun r => r.allow || r.cond.eval w x == some false)

/-- `any` of conditions, as one condition. -/
def anyC : List (Cond ρ) → Cond ρ
  | [] => .atom fun _ => some false
  | c :: cs => .or c (anyC cs)

/-- The list's scope: the rows folded into one condition, `(any allow) AND NOT (any deny)`. -/
def compileBy (keep : Row ρ → Bool) (rows : List (Row ρ)) (w : Who) (op : Op) : Cond ρ :=
  .and (anyC (((rowsBy keep rows w op).filter (·.allow)).map (·.cond)))
       (.not (anyC (((rowsBy keep rows w op).filter (!·.allow)).map (·.cond))))

def listBy (keep : Row ρ → Bool) (rows : List (Row ρ)) (w : Who) (xs : List ρ) : List ρ :=
  xs.filter fun x => (compileBy keep rows w .list).eval w x == some true

/-- z0 after 18.49. -/
abbrev judge := judgeBy (ρ := ρ) byField
abbrev listOf := listBy (ρ := ρ) byField

/-- The table of each resource as `Public.handle`'s Rule; a condition reads the state `σ`. -/
def tableRule {σ : Type} (tabs : Res → List (Row σ)) : Who → Res → Op → σ → Bool :=
  fun w r o s => judge (tabs r) w o s

/-! ## Lemmas -/

lemma forWho_visitor (keep : Row ρ → Bool) (rows : List (Row ρ)) :
    forWhoBy keep .visitor rows = rows.filter (fun r => !r.allow || keep r) := by simp [forWhoBy]

lemma kor_true : ∀ a b : Option Bool, kor a b = some true ↔ a = some true ∨ b = some true := by decide
lemma kor_false : ∀ a b : Option Bool, kor a b = some false ↔ a = some false ∧ b = some false := by decide
lemma kand_not_true : ∀ a d : Option Bool,
    kand a (d.map (!·)) = some true ↔ a = some true ∧ d = some false := by decide

lemma any_true (cs : List (Cond ρ)) (w : Who) (x : ρ) :
    (anyC cs).eval w x = some true ↔ ∃ c ∈ cs, c.eval w x = some true := by
  induction cs with
  | nil => simp [anyC, Cond.eval]
  | cons c cs ih => simp [anyC, Cond.eval, kor_true, ih]

lemma any_false (cs : List (Cond ρ)) (w : Who) (x : ρ) :
    (anyC cs).eval w x = some false ↔ ∀ c ∈ cs, c.eval w x = some false := by
  induction cs with
  | nil => simp [anyC, Cond.eval]
  | cons c cs ih => simp [anyC, Cond.eval, kor_false, ih]

lemma compile_true (keep : Row ρ → Bool) (rows : List (Row ρ)) (w : Who) (x : ρ) :
    ((compileBy keep rows w .list).eval w x == some true) = judgeBy keep rows w .list x := by
  rw [Bool.eq_iff_iff]
  simp only [compileBy, Cond.eval, beq_iff_eq, kand_not_true, any_true, any_false, judgeBy, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c, ⟨r, ⟨hr, ha⟩, rfl⟩, hc⟩, hd⟩
    refine ⟨⟨r, hr, by simp [ha, hc]⟩, fun r' hr' => ?_⟩
    cases h : r'.allow
    · simpa using hd _ ⟨r', ⟨hr', by simp [h]⟩, rfl⟩
    · simp
  · rintro ⟨⟨r, hr, hm⟩, hd⟩
    refine ⟨⟨_, ⟨r, ⟨hr, hm.1⟩, rfl⟩, hm.2⟩, ?_⟩
    rintro c ⟨r', ⟨hr', ha⟩, rfl⟩
    have := hd r' hr'
    simp only [Bool.not_eq_true'] at ha
    simpa [ha] using this

/-! ## Laws -/

/-- Rule: "the meaning is the same for get and list": the compiled list scope keeps exactly the records the
per-record judge admits, for any requester. -/
theorem list_is_get (rows : List (Row ρ)) (w : Who) (xs : List ρ) :
    listOf rows w xs = xs.filter (judge rows w .list) := by
  unfold listOf listBy judge
  exact List.filter_congr fun x _ => compile_true byField rows w x

/-- Rule: "the meaning is the same for get and list", as the name of `list_is_get` promises: when every row covers
the get exactly when it covers the list, the compiled list keeps exactly the records the get admits. A row covering
one of them only makes the two differ, which is legitimate. -/
theorem list_is_judge_get (rows : List (Row ρ)) (w : Who) (xs : List ρ)
    (h : ∀ r ∈ rows, r.on .get = r.on .list) : listOf rows w xs = xs.filter (judge rows w .get) := by
  rw [list_is_get]
  have hr : rowsBy byField rows w .list = rowsBy byField rows w .get := by
    unfold rowsBy
    refine List.filter_congr fun r hr => ?_
    have : r ∈ rows := by
      unfold forWhoBy at hr
      split_ifs at hr
      · exact (List.mem_filter.1 hr).1
      · exact hr
    rw [h r this]
  congr 1; funext x; simp only [judge, judgeBy, hr]

/-- Rule: "a visitor is let in only by opting in": a visitor admitted to `op` on `x` has an allow row marked
`anonymous: true`, covering `op`, true on `x`; and every deny row covering `op` is false on `x`. -/
theorem visitor_needs_anonymous_row (rows : List (Row ρ)) (op : Op) (x : ρ)
    (h : judge rows .visitor op x = true) :
    (∃ r ∈ rows, r.allow = true ∧ r.anonymous = true ∧ r.on op = true ∧
      r.cond.eval .visitor x = some true) ∧
    (∀ r ∈ rows, r.allow = false → r.on op = true → r.cond.eval .visitor x = some false) := by
  simp only [judge, judgeBy, rowsBy, forWho_visitor, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true, List.mem_filter, beq_iff_eq] at h
  obtain ⟨⟨r, ⟨⟨hr, hk⟩, ho⟩, ha, hc⟩, hd⟩ := h
  refine ⟨⟨r, hr, ha, by simpa [byField, ha] using hk, ho, hc⟩, fun r' hr' ha' ho' => ?_⟩
  simpa [ha'] using hd r' ⟨⟨hr', by simp [ha']⟩, ho'⟩

/-- Rule: "an allow row without `anonymous: true` admits no visitor", whatever its condition, one that tests
`$request.anonymous` included: on get and on list. -/
theorem no_anonymous_row_admits_no_visitor (rows : List (Row ρ))
    (h : ∀ r ∈ rows, r.allow = true → r.anonymous = false) (op : Op) (x : ρ) (xs : List ρ) :
    judge rows .visitor op x = false ∧ listOf rows .visitor xs = [] := by
  have hj : ∀ op x, judge rows .visitor op x = false := by
    intro op x
    by_contra hc
    obtain ⟨⟨r, hr, ha, hv, -⟩, -⟩ := visitor_needs_anonymous_row rows op x (by simpa using hc)
    simp [h r hr ha] at hv
  refine ⟨hj op x, ?_⟩
  rw [list_is_get]
  simp [hj]

/-- Rule (review M1): "a visitor's get or list of a resource whose table has no `anonymous: true` row answers 401
and runs no store": the answer is 401, nothing embedded, and the trace is the table asked, nothing else. -/
theorem no_anonymous_row_read_401 {σ : Type} (app : App) (ha : app.anon = true) (tabs : Res → List (Row σ))
    (exec : Res → Op → σ → Nat) (s : σ) (r : Res) (op : Op) (hop : op.isRead = true) (xs : List Res)
    (h : ∀ row ∈ tabs r, row.allow = true → row.anonymous = false) :
    handle app (tableRule tabs) exec s none r op xs = ⟨401, [], [.rule r op]⟩ := by
  have hj : tableRule tabs .visitor r op s = false := (no_anonymous_row_admits_no_visitor (tabs r) h op s []).1
  simp [handle, gate, ha, open_, hop, hj]

/-- Rule (L1 on the field, per event of the trace): every Rule a visitor's request asks and every store it runs is a
read; every store run on `r'` for `o` follows an allow row of `r'`'s table marked `anonymous: true`, covering `o`,
true on the state. -/
theorem visitor_store_follows_anonymous_row {σ : Type} (app : App) (tabs : Res → List (Row σ))
    (exec : Res → Op → σ → Nat) (s : σ) (r : Res) (op : Op) (xs : List Res) :
    ∀ τ ∈ (handle app (tableRule tabs) exec s none r op xs).trace,
      τ.op.isRead = true ∧ ∀ r' o, τ = .store r' o →
        ∃ row ∈ tabs r', row.allow = true ∧ row.anonymous = true ∧ row.on o = true ∧
          row.cond.eval .visitor s = some true := by
  intro τ hτ
  obtain ⟨hread, hst⟩ := visitor_touches_only_public app (tableRule tabs) exec s r op xs τ hτ
  exact ⟨hread, fun r' o he => (visitor_needs_anonymous_row (tabs r') o s (hst r' o he)).1⟩

/-- Rule (L2 on the field, the table side): "a row written for signed-in callers never opens anything to everyone":
allow rows without `anonymous: true`, added to a table, change neither a visitor's get nor its list. -/
theorem unmarked_rows_invisible (rows extra : List (Row ρ))
    (h : ∀ r ∈ extra, r.allow = true ∧ r.anonymous = false) (op : Op) (x : ρ) (xs : List ρ) :
    judge (rows ++ extra) .visitor op x = judge rows .visitor op x ∧
    listOf (rows ++ extra) .visitor xs = listOf rows .visitor xs := by
  have hf : forWhoBy byField .visitor (rows ++ extra) = forWhoBy byField .visitor rows := by
    have he : extra.filter (fun r => !r.allow || byField r) = [] :=
      List.filter_eq_nil_iff.mpr fun r hr => by simp [(h r hr).1, byField, (h r hr).2]
    rw [forWho_visitor, forWho_visitor, List.filter_append, he, List.append_nil]
  have hj : ∀ op x, judge (rows ++ extra) .visitor op x = judge rows .visitor op x := by
    intro op x; simp only [judge, judgeBy, rowsBy, hf]
  refine ⟨hj op x, ?_⟩
  rw [list_is_get, list_is_get]
  exact List.filter_congr fun x _ => hj .list x

/-! ## Witnesses and controls -/

def readOp (o : Op) : Bool := o = .get ∨ o = .list

/-- Posts (records `Nat`, odd = published): visitors read published posts (the member), principals read all. -/
def posts : List (Row Nat) :=
  [⟨true, readOp, true, .atom fun x => some (x % 2 = 1)⟩, ⟨true, readOp, false, .present⟩]

/-- Non-vacuity: the member admits the visitor on get and list; a principal reads the draft too. -/
theorem field_admits_visitor :
    judge posts .visitor .get 1 = true ∧ judge posts .visitor .get 2 = false ∧
    listOf posts .visitor [1, 2, 3] = [1, 3] ∧ judge posts (.principal "ann") .get 2 = true ∧
    listOf posts (.principal "ann") [1, 2] = [1, 2] := by decide

/-- Non-vacuity through `Public.handle`: posts (1) open to the visitor by the member, authors (2) by no row. -/
theorem visitor_reads_with_field :
    handle blog (tableRule fun r => if r = 1 then [⟨true, readOp, true, .atom fun _ => some true⟩] else
      [⟨true, readOp, false, .atom fun _ => some true⟩]) ex () none 1 .get [2] =
      ⟨201, [], [.rule 1 .get, .store 1 .get, .rule 2 .get]⟩ := by decide

/-- A bare allow row on the reads (no member, a condition true for anyone). -/
def bare : Row Nat := ⟨true, readOp, false, .atom fun _ => some true⟩

/-- Control (D6 (a), the plain model): judged like anyone, the visitor is admitted by a bare row, and adding it to a
table changes the visitor's get and list; z0 admits nothing. -/
theorem plain_model_opens :
    judgeBy (fun _ => true) [bare] .visitor .get 0 = true ∧
    listBy (fun _ => true) [bare] .visitor [0] = [0] ∧
    judgeBy (fun _ => true) [bare] .visitor .get 0 ≠ judgeBy (fun _ => true) [] .visitor .get 0 ∧
    judge [bare] .visitor .get 0 = false ∧ listOf [bare] .visitor [0] = [] := by decide

/-- A row that tests `$request.anonymous` without the member. -/
def namesOnly : Row Nat := ⟨true, readOp, false, .anon⟩

/-- Control (the scan of before 18.49): a row whose expression names the visitor, without the member, admits it; z0
admits nothing. -/
theorem scan_admits_without_field :
    judgeBy (fun r => r.cond.names) [namesOnly] .visitor .get 0 = true ∧
    listBy (fun r => r.cond.names) [namesOnly] .visitor [0] = [0] ∧
    judge [namesOnly] .visitor .get 0 = false ∧ listOf [namesOnly] .visitor [0] = [] := by decide

/-- Control (get and list disagree): a list compiled from the rows without the member's filter lists, for the
visitor, a record the get refuses. -/
theorem list_without_filter_disagrees :
    listBy (fun _ => true) [bare] .visitor [0] = [0] ∧ judge [bare] .visitor .get 0 = false ∧
    judge [bare] .visitor .list 0 = false := by decide

/-- A two-valued reading of a condition: a value that cannot be judged reads as false (`COALESCE(c, false)`), so a
`NOT` over it is TRUE. -/
def Cond.eval2 : Cond ρ → Who → ρ → Bool
  | .atom p, _, x => p x == some true
  | .anon, w, _ => decide (w = .visitor)
  | .present, w, _ => decide (w ≠ .visitor)
  | .and a b, w, x => a.eval2 w x && b.eval2 w x
  | .or a b, w, x => a.eval2 w x || b.eval2 w x
  | .not a, w, x => !(a.eval2 w x)

/-- Control (review of 18.49, L2: the Kleene NOT of `compileBy` carries weight): a marked allow row that is true and
a deny row that cannot be judged. The get refuses the record and z0's list drops it; a two-valued compile reads the
unknown deny as false, its NOT as true, and lists it. -/
theorem two_valued_list_breaks :
    let rows : List (Row Unit) := [⟨true, fun _ => true, true, .atom fun _ => some true⟩,
      ⟨false, fun _ => true, false, .atom fun _ => none⟩]
    judge rows .visitor .list () = false ∧ listOf rows .visitor [()] = [] ∧
      [()].filter (fun x => (compileBy byField rows .visitor .list).eval2 .visitor x) = [()] := by decide

end Z0laws.Audience

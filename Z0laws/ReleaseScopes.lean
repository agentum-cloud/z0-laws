import Z0laws.ScopeCheck

/-!
# ReleaseScopes: a release shuts nobody out, and widens nothing that was narrowed

The rule. A person's own login that is whole (nobody asked for fewer scopes) is judged by the permission tables alone,
whatever release answers. Everything else is held to the list its row stores: a login that was narrowed, a token of a
client or of a service, a key. The row says that it is whole, by a mark written in the statement that writes its list.
A refresh of a login that asks for fewer scopes than its token has is refused.

Before this rule a login was taken for whole when its stored list equalled the list of the module today. So a release
that adds an action shut out who was signed in, until the next refresh (`today_shuts_out`), and a login that was narrowed
was taken for whole after a release whose list happened to equal the narrow one (`today_widens_by_a_release`), or at its
next refresh, which gives the whole list again (`today_widens_at_the_next_refresh`).

Model. `N` is the scope names, `Op` the operations. A release that judges (`Release`) is the module's list, the names z0
derives and what each operation needs; the tables (`tbl`) are a parameter beside it. A row (`Row`) is an access token, a
refresh token or a key: its family, whether it was issued to a client (a service's token is one, and a delegated token),
the list it stores, and the mark `whole`, where NULL is `false`. `said` is not stored and nothing reads it: it is what a
person said about this one token, `none` when nobody asked for fewer, else the list asked for, consented to or chosen.
There is no event "release": every request names the code (`Code`: `before` this change or `after` it) and the list of
the release that answers it, and every judgement names its own `Release`. So releases follow each other in any order, take
scopes away and bring them back, and two of them answer side by side. `before` is the last release before this change; the
earlier ones gave a login the list of the token it presented, not the list of the day. The laws that ask nothing of
`before` hold of them as they are, and a token they narrowed has a list that is not empty and no mark, so
`unmarked_is_held` is about it.
Events (`Ev`): a sign-in; a refresh, with or without a list (`now` is what a client and its grant hold at that instant); a
consent, or the issue to a service (`issue`); the mint of a key. Rows are only added (`keeps`).
The end of a token is not modelled: here a spent, ended or expired one may be used. What bounds a token (laws 2, 3 and 5,
and `narrowed_makes_no_wider_key`) holds with fewer uses too. What says that a request is answered, or refused with
nothing changed (`sign_in_is_whole`, `refresh_is_whole`, `fewer_list_refused`, `mint_exactly_within`,
`whole_mints_the_list_of_its_day`), is of a token that is live, whose session the tables still allow. A refresh token that is
spent comes first: presented again it ends its family, whatever list is asked for (`Tokens.reuse_revokes`).
`step` is the design; `stepD` is the same with one part changed, for the controls. The decision is `ScopeCheck.answer`.

Laws.
1. `login_judged_by_rules`: an access token of a login that this code issues, at a sign-in or a refresh, is judged by the
   tables alone, by every release, whatever happens after it. `sign_in_is_whole`, `refresh_is_whole`: such a token is
   issued, at each sign-in and at each refresh that names no list or the token's own.
2. `fewer_list_refused`: a refresh of a login that names any other list changes nothing. `no_narrowed_login`: so no token
   of a login that a run of this code alone issues was ever narrowed, and no later refresh has one to widen.
   `only_a_refresh_token_refreshes`: a narrowed access token does not refresh itself.
   `narrowed_stays_inside`: a token that was narrowed, by whichever code, passes only what needs names of the list asked
   for, by every release, for ever. So does a key and a client's token (`said` is the list chosen or consented to).
3. `bounded_never_gains`: for a client's token, a service's or a key an allow means exactly that the tables allow and the
   row's list holds every name needed, by every release. `consent_bounds_family`: every token of the family of a consent,
   through every refresh, stays inside the list consented to.
4. `mint_exactly_within`: a login makes a key exactly when the key's list is within the list its own row stores (beside
   what the mint asks for otherwise: a live token, an audience within its own, no name of the module's own keys).
   `only_a_login_mints`: nothing else makes one. `whole_mints_the_list_of_its_day`: for a whole login that is the list of
   the release that issued the token, not today's; a refresh brings today's. `narrowed_makes_no_wider_key`: the key of a
   narrowed login stays inside what was asked for.
5. `unmarked_is_held`: a row with a list and no mark, whoever wrote it, is held to its list. `unmarked_keeps_its_list`: it
   loses nothing its list names. Its next refresh is whole (`refresh_is_whole` asks nothing of the old row).
   `empty_was_never_narrowed`: a login's row with an empty list was never narrowed, so to read it as whole is safe.
Witnesses: `life` (every kind of event, and the hypotheses of the laws), `side_by_side`, `upgrade_cost`.
Limits, proved.
- `old_refresh_is_whole`: what the older code narrows, before the upgrade or while both answer, is one access token. The
  refresh token beside it always kept the whole list, and no row says that a list was asked for: it gives a whole login.
- `fixed_list_shut_out`: a program that sends one fixed list at every refresh is refused from the second refresh after a
  release that adds a name, and one narrowed before the upgrade that sends its narrow list back, at its first.
- `unmarked_shows_its_list`: an unmarked login hands core the names of its row, and a whole one hands none, as before. Two
  gates read the names of every token, checked or not. A plugin's own route, one that overrides no action, asks for its
  scope: an unmarked login whose list holds the name passes it until its next refresh, and a login that this code issues
  never does. A table that reads `$request.scopes` is asked with those names, so for as long it may answer an unmarked
  login otherwise than a whole one. Before, a person could have such names by asking for them at a refresh; that is now
  a list like any other, and refused (`fewer_list_refused`). What no table judges is for keys and clients; what people
  do is an action of a resource, which the tables judge.
Controls, each one part left out: `today_shuts_out`, `today_widens_by_a_release`, `today_widens_at_the_next_refresh` (the
comparison); `refusal_alone_opens_old_rows` (no mark, or a mark that says "narrowed"); `mark_without_refusal_widens`;
`own_list_refused_shuts_out` (the list asked for compared with the list of today); `empty_list_of_a_client_opens`,
`empty_list_of_a_key_opens` (the reading does not ask whose row it is); `ceiling_of_today_widens` (the bound of a key).

What the implementation must make true.
- The mark is a column of the token's row that may be NULL and has no default. The one statement that inserts the access
  token of a login writes it beside the list; the statement that inserts a client's token does not name it. NULL reads as
  "not whole".
- Whole is: an access token, of no client, that is marked or whose list is empty. Never a comparison with today's list.
- A whole login is handed to core with no name and no check; every other token with the list of its row, and the check.
- No statement changes the list or the mark of a row that exists.
- The refresh of a login compares the list asked for with the list of the presented refresh token, as sets, in the
  transaction that spends that token, AFTER the token was found live and its session was allowed; a refusal rolls the use
  back, so the token still works. A spent token never gets as far.
- The refresh token of a login always stores the whole list of its release. So did every release before.
- The bound of a key is the list of the minter's row, read in the transaction of the mint (the trigger). It never reads
  the mark, and never today's list.

What it does NOT say. A plugin's own route, and which names a table reads, are not in the model
(`unmarked_shows_its_list` is of what a token carries). The names of OpenID's `/userinfo` that a client's token with
`openid` gets beside its list are of two fixed routes, and are not in the module's list. Audiences, the end of tokens,
who may sign in or mint, and the kinds of principals are other laws (`Tokens`, `Audience`, `IdentityPredicates`,
`Kinds`). A name that is taken out and given later to something else is the same name: a key that holds it, holds it. What
the older code does with rows this code wrote, while both run, is what it always did.
-/

namespace Z0laws.ReleaseScopes

open ScopeCheck (Principal Ans answer tableAlone)

/-- What a release brings to a judgement: the module's list, the names z0 derives, the names an operation needs. -/
structure Release (N Op : Type) where
  list : List N
  derived : N → Bool
  need : Op → List N

/-- The code that answers a request: that before this change, or this one. -/
inductive Code
  | before
  | after
  deriving DecidableEq, Repr

inductive Kind
  | access
  | refresh
  | key
  deriving DecidableEq, Repr

structure Row (N : Type) where
  fam : Nat
  kind : Kind
  /-- Issued to a client: an application, an AI, a service. -/
  client : Bool
  scopes : List N
  /-- The mark; NULL is `false`. -/
  whole : Bool
  /-- Not stored, and read by nothing: what a person said about this token. -/
  said : Option (List N)
  deriving DecidableEq, Repr

inductive Ev (N : Type)
  | signIn (v : Code) (list : List N)
  | refresh (v : Code) (list : List N) (i : Nat) (ask now : List N)
  | issue (c : List N)
  | mint (list : List N) (i : Nat) (l : List N)
  deriving DecidableEq, Repr

/-- The code of an event; a consent and a mint are the same in both. -/
def Ev.code {N : Type} : Ev N → Code
  | .signIn v _ => v
  | .refresh v _ _ _ _ => v
  | _ => .after

variable {N Op : Type} [DecidableEq N]

/-- Every name of `a` is in `b`. -/
def within (a b : List N) : Bool := a.all (fun n => decide (n ∈ b))

/-- The same names, whatever the order and the repeats. -/
def same (a b : List N) : Bool := within a b && within b a

lemma within_iff {a b : List N} : within a b = true ↔ ∀ n ∈ a, n ∈ b := by simp [within]

/-- The two rows of an issue. -/
def pair (f : Nat) (client : Bool) (acc full : List N) (whole : Bool) (sa sr : Option (List N)) : List (Row N) :=
  [⟨f, .access, client, acc, whole, sa⟩, ⟨f, .refresh, client, full, false, sr⟩]

/-- The parts of the design that a control changes. -/
structure Design where
  /-- A refresh of a login that asks for fewer scopes is refused; else it is answered as before, and marked. -/
  refuse : Bool := true
  /-- The list asked for is compared with the list of the presented token; else with the list of today. -/
  own : Bool := true
  /-- The bound of a key is the list of the minter's row; else the list of today. -/
  ceil : Bool := true

/-- One event: the rows after it, and whether it was answered. -/
def stepD (d : Design) (s : List (Row N)) : Ev N → List (Row N) × Bool
  | .signIn v l => (s ++ pair s.length false l l (decide (v = .after)) none none, true)
  | .refresh v l i ask now =>
    match s[i]? with
    | none => (s, false)
    | some p =>
      if p.kind ≠ .refresh then (s, false)
      else if p.client then
        let full := p.scopes.filter (fun n => decide (n ∈ now))
        if within ask full then
          (s ++ pair p.fam true (if ask = [] then full else ask) full false (if ask = [] then p.said else some ask) p.said,
            true)
        else (s, false)
      else match v with
        | .before =>
          if within ask l then
            (s ++ pair p.fam false (if ask = [] then l else ask) l false
              (if ask = [] ∨ same ask l = true then none else some ask) none, true)
          else (s, false)
        | .after =>
          if ask = [] ∨ same ask (if d.own then p.scopes else l) = true then (s ++ pair p.fam false l l true none none, true)
          else if d.refuse then (s, false)
          else if within ask l then (s ++ pair p.fam false ask l true (some ask) none, true)
          else (s, false)
  | .issue c => (s ++ pair s.length true c c false (some c) (some c), true)
  | .mint l i k =>
    match s[i]? with
    | none => (s, false)
    | some m =>
      if m.kind = .access ∧ m.client = false ∧ within k (if d.ceil then m.scopes else l) = true then
        (s ++ [⟨s.length, .key, false, k, false, some k⟩], true)
      else (s, false)

/-- The design. -/
def step (s : List (Row N)) (e : Ev N) : List (Row N) × Bool := stepD {} s e

def runD (d : Design) (s : List (Row N)) (es : List (Ev N)) : List (Row N) := es.foldl (fun s e => (stepD d s e).1) s

def run (s : List (Row N)) (es : List (Ev N)) : List (Row N) := es.foldl (fun s e => (step s e).1) s

/-! ## The reading of a row -/

/-- An access token of a person's own login. -/
def Row.login (z : Row N) : Bool := decide (z.kind = .access) && !z.client

/-- **Whole**: an access token of a login that is marked, or whose list is empty. -/
def isWhole (z : Row N) : Bool := z.login && (z.whole || decide (z.scopes = []))

/-- The reading before this change: the stored list is empty, or it is the list of today. -/
def wholeToday (list : List N) (z : Row N) : Bool := z.login && (decide (z.scopes = []) || same z.scopes list)

/-- What the verifier hands to core: a whole login carries no names and is not checked, the rest carries its list and is. -/
def present (w : Bool) (z : Row N) : Principal N := if w then ⟨[], false⟩ else ⟨z.scopes, true⟩

/-- The decision on a request with the token `z`, answered by the release `r`, for a reading `w`. -/
def judgeBy (w : Row N → Bool) (r : Release N Op) (tbl : Op → Bool) (z : Row N) (op : Op) : Ans N :=
  answer r.derived tbl r.need (some (present (w z) z)) op

def judge (r : Release N Op) (tbl : Op → Bool) (z : Row N) (op : Op) : Ans N := judgeBy isWhole r tbl z op

def judgeToday (r : Release N Op) (tbl : Op → Bool) (z : Row N) (op : Op) : Ans N := judgeBy (wholeToday r.list) r tbl z op

/-! ## Rows are only added -/

theorem stepD_grows (d : Design) (s : List (Row N)) (e : Ev N) : ∃ t, (stepD d s e).1 = s ++ t := by
  cases e <;> simp only [stepD] <;> (repeat' split) <;>
    first
    | exact ⟨_, rfl⟩
    | exact ⟨[], (List.append_nil _).symm⟩

theorem run_grows (s : List (Row N)) (es : List (Ev N)) : ∃ t, run s es = s ++ t := by
  induction es generalizing s with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons e es ih =>
    obtain ⟨t, ht⟩ := stepD_grows {} s e
    obtain ⟨u, hu⟩ := ih (step s e).1
    refine ⟨t ++ u, ?_⟩
    change run (step s e).1 es = _
    rw [hu, step, ht, List.append_assoc]

/-- **keeps.** A row that exists stays as it is, whatever happens after it. -/
theorem keeps {s : List (Row N)} {i : Nat} {z : Row N} (h : s[i]? = some z) (es : List (Ev N)) :
    (run s es)[i]? = some z := by
  obtain ⟨t, ht⟩ := run_grows s es
  rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

lemma run_concat (s : List (Row N)) (es : List (Ev N)) (e : Ev N) : run s (es ++ [e]) = (step (run s es) e).1 := by
  simp [run]

/-- A property that every event keeps, holds of every row of a run. -/
lemma run_all {P : Row N → Prop} (hP : ∀ s e, (∀ z ∈ s, P z) → ∀ z ∈ (step s e).1, P z) {s : List (Row N)}
    (hs : ∀ z ∈ s, P z) (es : List (Ev N)) : ∀ z ∈ run s es, P z := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (hP s e hs)

/-! ## The two judgements -/

lemma judge_whole (r : Release N Op) (tbl : Op → Bool) {z : Row N} (h : isWhole z = true) (op : Op) :
    judge r tbl z op = tableAlone tbl op := by
  unfold judge judgeBy
  rw [h]
  exact ScopeCheck.uncatalogued_token_table_alone _ _ _ _ (by simp [present]) rfl op

lemma judge_held (r : Release N Op) (tbl : Op → Bool) {z : Row N} (h : isWhole z = false) (op : Op) :
    judge r tbl z op = .allow ↔ tbl op = true ∧ ∀ n ∈ r.need op, n ∈ z.scopes := by
  unfold judge judgeBy
  rw [h]
  by_cases ht : tbl op = true
  · rw [ScopeCheck.issued_token_always_checked _ _ _ _ _ rfl ht]
    simp [present, ht]
  · simp [answer, ScopeCheck.judgeBy, ht]

/-! ## 1. A whole login is judged by the tables alone -/

/-- What an event of this code adds for a login is marked, and nobody narrowed it. -/
lemma after_adds {s : List (Row N)} {e : Ev N} (he : e.code = .after) {i : Nat} {z : Row N} (hi : s.length ≤ i)
    (hz : (step s e).1[i]? = some z) (hc : z.client = false) (hk : z.kind ≠ .key) :
    z.said = none ∧ (z.kind = .access → z.whole = true) := by
  have key : ∀ t : List (Row N), (s ++ t)[i]? = some z → z ∈ t := by
    intro t h
    rw [List.getElem?_append_right hi] at h
    exact List.mem_of_getElem? h
  have none' : s[i]? = some z → False := by
    intro h
    exact absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)
  cases e with
  | signIn v l =>
    simp only [Ev.code] at he
    subst he
    have := key _ hz
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp
  | refresh v l j ask now =>
    simp only [Ev.code] at he
    subst he
    simp only [step, stepD] at hz
    (repeat' split at hz) <;> first
      | exact (none' hz).elim
      | (have := key _ hz
         simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at this
         rcases this with rfl | rfl <;> simp_all)
  | issue c =>
    have := key _ hz
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp at hc
  | mint l j k =>
    simp only [step, stepD] at hz
    (repeat' split at hz) <;> first
      | exact (none' hz).elim
      | (have := key _ hz
         simp only [List.mem_cons, List.not_mem_nil, or_false] at this
         subst this
         simp at hk)

/-- **login_judged_by_rules.** An access token of a login that this code adds to any store, by any event, is judged by
the tables alone, for every operation and by every release, and is still there, as it was, after any later events of
either code. -/
theorem login_judged_by_rules {s : List (Row N)} {e : Ev N} (he : e.code = .after) {i : Nat} {z : Row N}
    (hi : s.length ≤ i) (hz : (step s e).1[i]? = some z) (hl : z.login = true) (es : List (Ev N)) :
    (run (step s e).1 es)[i]? = some z ∧
      ∀ (r : Release N Op) (tbl : Op → Bool) (op : Op), judge r tbl z op = tableAlone tbl op := by
  refine ⟨keeps hz es, fun r tbl op => judge_whole r tbl ?_ op⟩
  simp only [Row.login, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  have := (after_adds he hi hz hl.2 (by simp [hl.1])).2 hl.1
  simp [isWhole, Row.login, hl.1, hl.2, this]

/-- **sign_in_is_whole.** A sign-in answered by this code issues a token that the tables alone judge, by every release. -/
theorem sign_in_is_whole (s : List (Row N)) (l : List N) :
    ∃ z, (step s (.signIn .after l)).1[s.length]? = some z ∧ z.scopes = l ∧
      ∀ (r : Release N Op) (tbl : Op → Bool) (op : Op), judge r tbl z op = tableAlone tbl op := by
  refine ⟨⟨s.length, .access, false, l, true, none⟩, by simp [step, stepD, pair], rfl, fun r tbl op => ?_⟩
  exact judge_whole r tbl (by simp [isWhole, Row.login]) op

/-- **refresh_is_whole.** A refresh of a login that names no list, or the list its refresh token has, is answered by this
code with a token that holds the list of today and that the tables alone judge, by every release. Nothing is asked of
the row that is presented but that it is a refresh token of a login: whichever code wrote it. -/
theorem refresh_is_whole {s : List (Row N)} {i : Nat} {p : Row N} (hp : s[i]? = some p) (hk : p.kind = .refresh)
    (hc : p.client = false) (l now : List N) {ask : List N} (ha : ask = [] ∨ same ask p.scopes = true) :
    (step s (.refresh .after l i ask now)).2 = true ∧
      ∃ z, (step s (.refresh .after l i ask now)).1[s.length]? = some z ∧ z.scopes = l ∧ z.fam = p.fam ∧
        ∀ (r : Release N Op) (tbl : Op → Bool) (op : Op), judge r tbl z op = tableAlone tbl op := by
  have hs : step s (.refresh .after l i ask now) = (s ++ pair p.fam false l l true none none, true) := by
    simp [step, stepD, hp, hk, hc, ha]
  rw [hs]
  refine ⟨rfl, ⟨p.fam, .access, false, l, true, none⟩, by simp [pair], rfl, rfl, fun r tbl op => ?_⟩
  exact judge_whole r tbl (by simp [isWhole, Row.login]) op

/-! ## 2. What was narrowed stays narrow -/

/-- **fewer_list_refused.** A refresh of a login that names a list other than the one its refresh token has is not
answered, and changes nothing. -/
theorem fewer_list_refused {s : List (Row N)} {i : Nat} {p : Row N} (hp : s[i]? = some p) (hk : p.kind = .refresh)
    (hc : p.client = false) (l now : List N) {ask : List N} (h0 : ask ≠ []) (ha : same ask p.scopes = false) :
    step s (.refresh .after l i ask now) = (s, false) := by
  simp [step, stepD, hp, hk, hc, h0, ha]

/-- **only_a_refresh_token_refreshes.** An access token, a narrowed one too, and a key are refused at a refresh, by both
codes, and nothing changes. -/
theorem only_a_refresh_token_refreshes {s : List (Row N)} {i : Nat} {p : Row N} (hp : s[i]? = some p)
    (hk : p.kind ≠ .refresh) (v : Code) (l ask now : List N) : step s (.refresh v l i ask now) = (s, false) := by
  simp [step, stepD, hp, hk]

/-- **no_narrowed_login.** Over any run of this code, from any store: no token of a login that the run adds was narrowed.
So a refresh, however many follow, has no narrowed login to widen. -/
theorem no_narrowed_login (s : List (Row N)) (es : List (Ev N)) (h : ∀ e ∈ es, e.code = .after) {i : Nat} {z : Row N}
    (hi : s.length ≤ i) (hz : (run s es)[i]? = some z) (hc : z.client = false) (hk : z.kind ≠ .key) :
    z.said = none := by
  induction es using List.reverseRecOn with
  | nil => exact absurd (List.getElem?_eq_some_iff.1 hz).1 (by simp only [run, List.foldl_nil]; omega)
  | append_singleton es e ih =>
    rw [run_concat] at hz
    by_cases hlt : i < (run s es).length
    · obtain ⟨t, ht⟩ := stepD_grows {} (run s es) e
      rw [step, ht, List.getElem?_append_left hlt] at hz
      exact ih (fun e' he' => h e' (by simp [he'])) hz
    · exact (after_adds (h e (by simp)) (by omega) hz hc hk).1

/-- What every row that was bounded by somebody's word satisfies: no mark, a list within that word, and for a login a
list that is not empty. -/
def Bound (z : Row N) : Prop :=
  ∀ l, z.said = some l → z.whole = false ∧ (∀ n ∈ z.scopes, n ∈ l) ∧ (z.client = false → z.kind ≠ .key → z.scopes ≠ [])

lemma bound_step (s : List (Row N)) (e : Ev N) (hs : ∀ z ∈ s, Bound z) : ∀ z ∈ (step s e).1, Bound z := by
  cases e with
  | signIn v l =>
    intro z hz
    simp only [step, stepD, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact hs z hz
    all_goals (intro l h; simp at h)
  | refresh v l i ask now =>
    simp only [step, stepD]
    split
    · exact hs
    · rename_i p hp
      have hb := hs p (List.mem_of_getElem? hp)
      split
      · exact hs
      · split
        · -- a client's family
          split
          · rename_i hw
            intro z hz
            rw [within_iff] at hw
            simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | rfl | rfl
            · exact hs z hz
            · intro c hc
              refine ⟨rfl, fun n hn => ?_, fun h => by simp at h⟩
              by_cases h0 : ask = []
              · simp only [h0, ite_true] at hc hn
                exact (hb c hc).2.1 n (List.mem_filter.1 hn).1
              · simp only [h0, ite_false] at hc hn
                cases hc; exact hn
            · intro c hc
              exact ⟨rfl, fun n hn => (hb c hc).2.1 n (List.mem_filter.1 hn).1, fun h => by simp at h⟩
          · exact hs
        · cases v with
          | before =>
            simp only
            split
            · intro z hz
              simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hz | rfl | rfl
              · exact hs z hz
              · intro c hc
                by_cases h0 : ask = []
                · simp [h0] at hc
                · by_cases h1 : same ask l = true
                  · simp [h1] at hc
                  · simp only [h0, h1, false_or, ite_false] at hc ⊢
                    cases hc
                    exact ⟨trivial, fun n hn => hn, fun _ _ => h0⟩
              · intro c hc; simp at hc
            · exact hs
          | after =>
            simp only [ite_true]
            split
            · intro z hz
              simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hz | rfl | rfl
              · exact hs z hz
              all_goals (intro c hc; simp at hc)
            · exact hs
  | issue c =>
    intro z hz
    simp only [step, stepD, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact hs z hz
    all_goals (intro l h; cases h; exact ⟨rfl, fun n hn => hn, fun h => by simp at h⟩)
  | mint l i k =>
    simp only [step, stepD, ite_true]
    split
    · exact hs
    · split
      · intro z hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | rfl
        · exact hs z hz
        · intro c h; cases h; exact ⟨rfl, fun n hn => hn, fun _ h => by simp at h⟩
      · exact hs

/-- Every row of every history, of both codes in any mixture, is within what was said of it. -/
theorem bound_run (es : List (Ev N)) : ∀ z ∈ run ([] : List (Row N)) es, Bound z :=
  run_all bound_step (by simp) es

omit [DecidableEq N] in
lemma bound_held {z : Row N} (hb : Bound z) {l : List N} (hl : z.said = some l) : isWhole z = false := by
  obtain ⟨hw, -, hne⟩ := hb l hl
  by_cases hlog : z.login = true
  · simp only [Row.login, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlog
    simp [isWhole, hw, hne hlog.2 (by simp [hlog.1])]
  · simp [isWhole, hlog]

/-- **narrowed_stays_inside.** A token of which somebody said `l` (a login narrowed to `l` by a refresh; a client's token
or a key, with the list consented to or chosen), in any history of both codes: whatever happens after, the row is as it
was, and every release that judges it allows only what the tables allow and what needs names of `l` alone. The list of
that release plays no part: also not when it equals `l`. -/
theorem narrowed_stays_inside (es : List (Ev N)) {i : Nat} {z : Row N} (hz : (run [] es)[i]? = some z) {l : List N}
    (hl : z.said = some l) (es' : List (Ev N)) :
    (run (run [] es) es')[i]? = some z ∧
      ∀ (r : Release N Op) (tbl : Op → Bool) (op : Op), judge r tbl z op = .allow →
        tbl op = true ∧ ∀ n ∈ r.need op, n ∈ l := by
  have hb := bound_run es z (List.mem_of_getElem? hz)
  refine ⟨keeps hz es', fun r tbl op h => ?_⟩
  obtain ⟨ht, hn⟩ := (judge_held r tbl (bound_held hb hl) op).1 h
  exact ⟨ht, fun n h' => (hb l hl).2.1 n (hn n h')⟩

/-! ## 3. A client, a service and a key gain nothing -/

/-- **bounded_never_gains.** For any row at all of a client, a service or a key, whatever its mark says and whether or not
its list is empty: by every release, an allow means that the tables allow and that the stored list holds every name
needed. -/
theorem bounded_never_gains {z : Row N} (h : z.client = true ∨ z.kind = .key) (r : Release N Op) (tbl : Op → Bool)
    (op : Op) : judge r tbl z op = .allow ↔ tbl op = true ∧ ∀ n ∈ r.need op, n ∈ z.scopes :=
  judge_held r tbl (by rcases h with h | h <;> simp [isWhole, Row.login, h]) op

lemma fam_step (s : List (Row N)) (e : Ev N) (f : Nat) (hf : f < s.length) (P : Row N → Prop)
    (hP : ∀ p, P p → p.client = true ∧ ∀ (k : Kind) (l : List N) (o : Option (List N)), (∀ n ∈ l, n ∈ p.scopes) →
      P ⟨p.fam, k, true, l, false, o⟩)
    (hs : ∀ z ∈ s, z.fam = f → P z) : ∀ z ∈ (step s e).1, z.fam = f → P z := by
  cases e with
  | signIn v l =>
    intro z hz he
    simp only [step, stepD, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact hs z hz he
    all_goals (simp only at he; omega)
  | issue c =>
    intro z hz he
    simp only [step, stepD, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | rfl | rfl
    · exact hs z hz he
    all_goals (simp only at he; omega)
  | mint l i k =>
    simp only [step, stepD, ite_true]
    split
    · exact hs
    · split
      · intro z hz he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | rfl
        · exact hs z hz he
        · simp only at he; omega
      · exact hs
  | refresh v l i ask now =>
    simp only [step, stepD]
    split
    · exact hs
    · rename_i p hp
      have hp' := List.mem_of_getElem? hp
      split
      · exact hs
      · split
        · split
          · rename_i hw
            rw [within_iff] at hw
            intro z hz he
            simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | rfl | rfl
            · exact hs z hz he
            · refine (hP p (hs p hp' he)).2 _ _ _ fun n hn => ?_
              by_cases h0 : ask = []
              · simp only [h0, ite_true] at hn
                exact (List.mem_filter.1 hn).1
              · simp only [h0, ite_false] at hn
                exact (List.mem_filter.1 (hw n hn)).1
            · exact (hP p (hs p hp' he)).2 _ _ _ fun n hn => (List.mem_filter.1 hn).1
          · exact hs
        · rename_i hcl
          have no : p.fam = f → False := fun he => hcl (hP p (hs p hp' he)).1
          cases v with
          | before =>
            simp only
            split
            · intro z hz he
              simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hz | rfl | rfl
              · exact hs z hz he
              all_goals exact (no he).elim
            · exact hs
          | after =>
            simp only [ite_true]
            split
            · intro z hz he
              simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with hz | rfl | rfl
              · exact hs z hz he
              all_goals exact (no he).elim
            · exact hs

/-- A family is numbered below the count of the rows, so the next number is fresh. -/
theorem fam_lt (es : List (Ev N)) : ∀ z ∈ run ([] : List (Row N)) es, z.fam < (run ([] : List (Row N)) es).length := by
  induction es using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton es e ih =>
    rw [run_concat]
    generalize run ([] : List (Row N)) es = s at ih
    have old : ∀ t : List (Row N), ∀ z ∈ s, z.fam < (s ++ t).length := fun t z hz => by
      have := ih z hz; rw [List.length_append]; omega
    cases e <;> simp only [step, stepD] <;> (repeat' split) <;> first
      | exact ih
      | (intro z hz
         simp only [pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
         rcases hz with hz | rfl | rfl
         · exact old _ z hz
         all_goals first
           | (simp [pair]; done)
           | (have := ih _ (List.mem_of_getElem? ‹s[_]? = some _›)
              simp only [pair, List.length_append, List.length_cons, List.length_nil]
              omega))

/-- **consent_bounds_family.** After any history a person consents to the list `c` (or a service is given it). Every token
of that family, through every refresh and by every release of either code that answers one, is a client's and holds names
of `c` alone; and what any release allows it needs names of `c` alone. -/
theorem consent_bounds_family (es : List (Ev N)) (c : List N) (es' : List (Ev N)) {z : Row N}
    (hz : z ∈ run (step (run [] es) (.issue c)).1 es') (hf : z.fam = (run ([] : List (Row N)) es).length) :
    z.client = true ∧ (∀ n ∈ z.scopes, n ∈ c) ∧
      ∀ (r : Release N Op) (tbl : Op → Bool) (op : Op), judge r tbl z op = .allow →
        tbl op = true ∧ ∀ n ∈ r.need op, n ∈ c := by
  have hlt := fam_lt es
  generalize run ([] : List (Row N)) es = s at hz hf hlt
  have key : ∀ (es' : List (Ev N)) (t : List (Row N)), s.length < t.length →
      (∀ w ∈ t, w.fam = s.length → w.client = true ∧ ∀ n ∈ w.scopes, n ∈ c) →
      ∀ w ∈ run t es', w.fam = s.length → w.client = true ∧ ∀ n ∈ w.scopes, n ∈ c := by
    intro es'
    induction es' with
    | nil => exact fun t _ ht => ht
    | cons e es' ih =>
      intro t hl ht
      refine ih (step t e).1 ?_ (fam_step t e _ hl (fun w => w.client = true ∧ ∀ n ∈ w.scopes, n ∈ c)
        (fun p hp => ⟨hp.1, fun k l o h => ⟨rfl, fun n hn => hp.2 n (h n hn)⟩⟩) ht)
      obtain ⟨u, hu⟩ := stepD_grows {} t e
      rw [step, hu, List.length_append]; omega
  have h := key es' (step s (.issue c)).1 (by simp [step, stepD, pair]) (by
    intro w hw he
    simp only [step, stepD, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl
    · exact absurd (hlt w hw) (by omega)
    all_goals exact ⟨rfl, fun n hn => hn⟩) z hz hf
  refine ⟨h.1, h.2, fun r tbl op ha => ?_⟩
  obtain ⟨ht, hn⟩ := (bounded_never_gains (Or.inl h.1) r tbl op).1 ha
  exact ⟨ht, fun n hn' => h.2 n (hn n hn')⟩

/-! ## 4. The key a login makes -/

/-- **mint_exactly_within.** With an access token of a login, a key is made exactly when its list is within the list the
row stores, whatever the mark says and whatever release answers; the key holds the list that was chosen. -/
theorem mint_exactly_within {s : List (Row N)} {i : Nat} {m : Row N} (hm : s[i]? = some m) (hl : m.login = true)
    (l k : List N) :
    ((step s (.mint l i k)).2 = true ↔ ∀ n ∈ k, n ∈ m.scopes) ∧
      ((step s (.mint l i k)).2 = true →
        (step s (.mint l i k)).1 = s ++ [⟨s.length, .key, false, k, false, some k⟩]) := by
  simp only [Row.login, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  by_cases hw : ∀ n ∈ k, n ∈ m.scopes
  · have hw' := within_iff.2 hw
    exact ⟨⟨fun _ => hw, fun _ => by simp [step, stepD, hm, hl.1, hl.2, hw']⟩, fun _ => by simp [step, stepD, hm, hl.1, hl.2, hw']⟩
  · have hw' : within k m.scopes = false := by rw [← Bool.not_eq_true, within_iff]; exact hw
    simp [step, stepD, hm, hl.1, hl.2, hw', hw]

/-- **only_a_login_mints.** A client's token, a service's, a key and a refresh token make no key. -/
theorem only_a_login_mints {s : List (Row N)} {i : Nat} {m : Row N} (hm : s[i]? = some m) (hl : m.login = false)
    (l k : List N) : step s (.mint l i k) = (s, false) := by
  have : ¬(m.kind = .access ∧ m.client = false) := by
    rintro ⟨h1, h2⟩; simp [Row.login, h1, h2] at hl
  simp only [step, stepD, hm]
  rw [ite_eq_right (fun hh => this ⟨hh.1, hh.2.1⟩)]

/-- **whole_mints_the_list_of_its_day.** A login signs in while a release serves the list `l`. After any events, with that
token and whatever list `today` a later release serves, it makes exactly the keys within `l`: a scope a release has added
since is in no key until the login is refreshed (`refresh_is_whole`: the new row stores the list of today). -/
theorem whole_mints_the_list_of_its_day (s : List (Row N)) (v : Code) (l today k : List N) (es : List (Ev N)) :
    (step (run (step s (.signIn v l)).1 es) (.mint today s.length k)).2 = true ↔ ∀ n ∈ k, n ∈ l := by
  have h : (step s (.signIn v l)).1[s.length]? = some ⟨s.length, .access, false, l, decide (v = .after), none⟩ := by
    simp [step, stepD, pair]
  exact (mint_exactly_within (keeps h es) (by simp [Row.login]) today k).1

/-- **narrowed_makes_no_wider_key.** In any history of both codes: a key made with a token that was narrowed to `c` holds
names of `c` alone. -/
theorem narrowed_makes_no_wider_key (es : List (Ev N)) {i : Nat} {m : Row N} (hm : (run [] es)[i]? = some m)
    {c : List N} (hc : m.said = some c) (l k : List N) (h : (step (run [] es) (.mint l i k)).2 = true) :
    ∀ n ∈ k, n ∈ c := by
  have hb := bound_run es m (List.mem_of_getElem? hm)
  have hl : m.login = true := by
    by_contra hn
    have : ¬(m.kind = .access ∧ m.client = false) := by simpa [Row.login] using hn
    simp only [step, stepD, hm] at h
    rw [ite_eq_right (fun hh => this ⟨hh.1, hh.2.1⟩)] at h
    simp at h
  exact fun n hn => (hb c hc).2.1 n ((mint_exactly_within hm hl l k).1.1 h n hn)

/-! ## 5. The rows that were there before -/

/-- **unmarked_is_held.** Any row with a list and no mark, whoever wrote it and whatever it means: by every release, an
allow means that the tables allow and that the list holds every name needed. -/
theorem unmarked_is_held {z : Row N} (hw : z.whole = false) (hne : z.scopes ≠ []) (r : Release N Op) (tbl : Op → Bool)
    (op : Op) : judge r tbl z op = .allow ↔ tbl op = true ∧ ∀ n ∈ r.need op, n ∈ z.scopes :=
  judge_held r tbl (by simp [isWhole, hw, hne]) op

/-- **unmarked_keeps_its_list.** What such a row costs its person is only what its list does not name: every operation
whose names are in the list is judged by the tables alone. -/
theorem unmarked_keeps_its_list {z : Row N} (r : Release N Op) (tbl : Op → Bool) (op : Op)
    (h : ∀ n ∈ r.need op, n ∈ z.scopes) : judge r tbl z op = tableAlone tbl op := by
  cases hw : isWhole z
  · by_cases ht : tbl op = true
    · rw [(judge_held r tbl hw op).2 ⟨ht, h⟩, tableAlone, ite_eq_left ht]
    · simp [judge, judgeBy, answer, ScopeCheck.judgeBy, tableAlone, ht]
  · exact judge_whole r tbl hw op

/-- **empty_was_never_narrowed.** In any history of both codes, nobody asked for fewer scopes of a login's token whose list
is empty: to ask for no name is to name no list. -/
theorem empty_was_never_narrowed (es : List (Ev N)) {z : Row N} (hz : z ∈ run ([] : List (Row N)) es)
    (hl : z.login = true) (h0 : z.scopes = []) : z.said = none := by
  simp only [Row.login, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  cases hs : z.said with
  | none => rfl
  | some l => exact absurd h0 ((bound_run es z hz l hs).2.2 hl.2 (by simp [hl.1]))

/-! ## Witnesses and controls. A name is a number, and the operation `n` needs the name `n`. -/

/-- A release with the list `l`; every name is one that z0 derives. -/
def rel (l : List Nat) : Release Nat Nat := ⟨l, fun _ => true, fun o => [o]⟩

/-- Tables that allow the person everything. -/
def yes : Nat → Bool := fun _ => true

/-- The judgement of the row `i` of a store (`none`: there is no such row). -/
def at' (j : Row Nat → Nat → Ans Nat) (s : List (Row Nat)) (i op : Nat) : Option (Ans Nat) := (s[i]?).map (fun z => j z op)

/-- A login of the older code, narrowed to the name 1 by a refresh: rows 0 and 1 the sign-in, 2 the narrowed access token,
3 the refresh token beside it. -/
def oldNarrowed : List (Ev Nat) := [.signIn .before [1, 2], .refresh .before [1, 2] 1 [1] []]

/-- Witness: each kind of event, with what the laws ask of it. Lan signs in under the list [1] (rows 0, 1); a release adds
2, and her token of before it passes 2 by the tables alone, and is denied where they deny. A client is consented 1 and 2
(rows 2, 3), asks for 1 at a refresh (4, 5), and is held: the next refresh gives 1 and 2 again (6, 7), and never 3. Lan's
token makes a key of 1 (8) and none of 2; refreshed (9, 10), with the list [1] her token has, she makes one of 2 (11). -/
theorem life :
    let s := run [] [.signIn .after [1], .issue [1, 2], .refresh .after [1, 2, 3] 3 [1] [1, 2, 3],
      .refresh .after [1, 2, 3] 5 [] [1, 2, 3], .mint [1, 2] 0 [1], .refresh .after [1, 2] 1 [1] [], .mint [1, 2] 9 [2]]
    s.length = 12 ∧
    at' (judge (rel [1, 2]) yes) s 0 2 = some .allow ∧
    at' (judge (rel [1, 2]) (fun _ => false)) s 0 2 = some .deny ∧
    (s[4]?).map Row.said = some (some [1]) ∧
    at' (judge (rel [1, 2, 3]) yes) s 4 1 = some .allow ∧
    at' (judge (rel [1, 2, 3]) yes) s 4 2 = some (.insufficient [2]) ∧
    at' (judge (rel [1, 2, 3]) yes) s 6 2 = some .allow ∧
    at' (judge (rel [1, 2, 3]) yes) s 6 3 = some (.insufficient [3]) ∧
    (step s (.mint [1, 2] 0 [2])).2 = false ∧
    at' (judge (rel [1, 2]) yes) s 11 2 = some .allow ∧
    at' (judge (rel [1, 2]) yes) s 11 1 = some (.insufficient [1]) := by decide

/-- Control (the comparison, the fault): Lan signed in before a release added 2. By the comparison she is refused it; by the
mark she is not. -/
theorem today_shuts_out :
    at' (judgeToday (rel [1, 2]) yes) (run [] [.signIn .before [1]]) 0 2 = some (.insufficient [2]) ∧
    at' (judge (rel [1, 2]) yes) (run [] [.signIn .after [1]]) 0 2 = some .allow := by decide

/-- Control (the comparison): a login narrowed to 1 is held to it, until a release whose list is [1]. Then it is taken for
whole, and passes 3, a name of the application that is not in the module's list. Read by the mark it stays narrow. -/
theorem today_widens_by_a_release :
    let s := run [] oldNarrowed
    (s[2]?).map Row.said = some (some [1]) ∧
    at' (judgeToday (rel [1, 2]) yes) s 2 3 = some (.insufficient [3]) ∧
    at' (judgeToday (rel [1]) yes) s 2 3 = some .allow ∧
    at' (judge (rel [1]) yes) s 2 3 = some (.insufficient [3]) := by decide

/-- Control (the refresh of before): who narrowed a login has the whole of it back at the next refresh. This code does not
narrow it: the refresh is refused, the store is as it was, and the refresh token still works. -/
theorem today_widens_at_the_next_refresh :
    let s := run [] (oldNarrowed ++ [.refresh .before [1, 2] 3 [] []])
    at' (judgeToday (rel [1, 2]) yes) s 2 2 = some (.insufficient [2]) ∧
    at' (judgeToday (rel [1, 2]) yes) s 4 2 = some .allow ∧
    step (run [] [.signIn .after [1, 2]]) (.refresh .after [1, 2] 1 [1] []) = (run [] [.signIn .after [1, 2]], false) ∧
    (step (run [] [.signIn .after [1, 2]]) (.refresh .after [1, 2] 1 [] [])).2 = true := by decide

/-- Limit: the older code narrows one access token, and the refresh token beside it holds the whole list. So a refresh that
this code answers gives a whole login, as the older one did; the narrowed access token stays narrow. That is so for a
login narrowed before the upgrade, and for a login of this code that the older one narrows while both answer. -/
theorem old_refresh_is_whole :
    let s := run [] (oldNarrowed ++ [.refresh .after [1, 2] 3 [] []])
    at' (judge (rel [1, 2]) yes) s 2 2 = some (.insufficient [2]) ∧
    at' (judge (rel [1, 2]) yes) s 4 2 = some .allow ∧
    (let t := run [] [.signIn .after [1, 2], .refresh .before [1, 2] 1 [1] [], .refresh .after [1, 2] 3 [] []]
     (t[2]?).map Row.said = some (some [1]) ∧
     at' (judge (rel [1, 2]) yes) t 2 2 = some (.insufficient [2]) ∧
     at' (judge (rel [1, 2]) yes) t 4 2 = some .allow) := by decide

/-- Limit: a program that sends one fixed list at every refresh is shut out by a release that adds a name. The first
refresh after it is answered, and its new refresh token holds the new list; from then on the old list is fewer, by whatever
release answers. So is the list a program was narrowed to before the upgrade, when it sends that back. The same program is
answered when it names no list. -/
theorem fixed_list_shut_out :
    let s := run [] [.signIn .after [1], .refresh .after [1, 2] 1 [1] []]
    s.length = 4 ∧ (∀ l, step s (.refresh .after l 3 [1] []) = (s, false)) ∧
    (∀ l, step (run [] oldNarrowed) (.refresh .after l 3 [1] []) = (run [] oldNarrowed, false)) ∧
    (step s (.refresh .after [1, 2] 3 [] [])).2 = true := by
  refine ⟨by decide, fun l => ?_, fun l => ?_, by decide⟩ <;>
    exact fewer_list_refused (p := ⟨0, .refresh, false, [1, 2], false, none⟩) (by decide) rfl rfl l [] (by decide)
      (by decide)

/-- Control (the refusal and no mark; or a mark that says "narrowed", which no older row carries): to take every login for
whole opens a token that was narrowed before the upgrade. -/
theorem refusal_alone_opens_old_rows :
    let s := run [] oldNarrowed
    at' (judgeBy Row.login (rel [1, 2]) yes) s 2 2 = some .allow ∧
    at' (judge (rel [1, 2]) yes) s 2 2 = some (.insufficient [2]) := by decide

/-- Control (the mark written at every issue, and no refusal): the token narrowed to 1 is marked whole, and passes 2. -/
theorem mark_without_refusal_widens :
    let es : List (Ev Nat) := [.signIn .after [1, 2], .refresh .after [1, 2] 1 [1] []]
    ((runD { refuse := false } [] es)[2]?).map Row.said = some (some [1]) ∧
    at' (judge (rel [1, 2]) yes) (runD { refuse := false } [] es) 2 2 = some .allow ∧
    (run [] es)[2]? = none := by decide

/-- Control (the list asked for compared with the list of today): a program that sends back the list of its last answer is
refused after a release, at each refresh. Compared with the list of its own token it is answered, and meets the new
action. -/
theorem own_list_refused_shuts_out :
    let s := run [] [.signIn .after [1]]
    (stepD { own := false } s (.refresh .after [1, 2] 1 [1] [])).2 = false ∧
    (step s (.refresh .after [1, 2] 1 [1] [])).2 = true ∧
    at' (judge (rel [1, 2]) yes) (step s (.refresh .after [1, 2] 1 [1] [])).1 2 2 = some .allow := by decide

/-- Control (whole read without asking whose token it is): a client that lost every scope of its consent has an empty list,
and would pass everything. -/
theorem empty_list_of_a_client_opens :
    let s := run [] [.issue [1], .refresh .after [1, 2] 1 [] []]
    (s[2]?).map Row.scopes = some [] ∧
    at' (judgeBy (fun z => decide (z.kind = .access) && (z.whole || decide (z.scopes = []))) (rel [1, 2]) yes) s 2 2 =
      some .allow ∧
    at' (judge (rel [1, 2]) yes) s 2 2 = some (.insufficient [2]) := by decide

/-- Control (whole read without asking for an access token): a key with an empty list would pass everything. -/
theorem empty_list_of_a_key_opens :
    let s := run [] [.signIn .after [1], .mint [1] 0 []]
    at' (judgeBy (fun z => !z.client && (z.whole || decide (z.scopes = []))) (rel [1]) yes) s 2 1 = some .allow ∧
    at' (judge (rel [1]) yes) s 2 1 = some (.insufficient [1]) := by decide

/-- Control (the bound of a key read from the list of today): a login narrowed to 1 makes a key of 2. -/
theorem ceiling_of_today_widens :
    let s := run [] oldNarrowed
    (stepD { ceil := false } s (.mint [1, 2] 2 [2])).2 = true ∧
    (step s (.mint [1, 2] 2 [2])).2 = false ∧
    (step s (.mint [1, 2] 2 [1])).2 = true := by decide

/-- Witness (the cost of the upgrade): Lan signed in before the upgrade, whose release adds 2. Her token still passes 1, not
yet 2, as before the change; the refresh she would make anyway gives 2. An older login with an empty list stays whole. -/
theorem upgrade_cost :
    let s := run [] [.signIn .before [1], .refresh .after [1, 2] 1 [] [], .signIn .before []]
    at' (judge (rel [1, 2]) yes) s 0 1 = some .allow ∧
    at' (judge (rel [1, 2]) yes) s 0 2 = some (.insufficient [2]) ∧
    at' (judge (rel [1, 2]) yes) s 2 2 = some .allow ∧
    at' (judge (rel [1, 2]) yes) s 4 2 = some .allow := by decide

/-- Witness (both codes answer during a deploy): a login of this code that the older one refreshes has no mark on its new
token, which is held to its list; the token of before stays whole, and the next refresh of this code is whole again. -/
theorem side_by_side :
    let s := run [] [.signIn .after [1], .refresh .before [1] 1 [] [], .refresh .after [1, 2] 3 [] []]
    at' (judge (rel [1, 2]) yes) s 0 2 = some .allow ∧
    at' (judge (rel [1, 2]) yes) s 2 2 = some (.insufficient [2]) ∧
    at' (judge (rel [1, 2]) yes) s 4 2 = some .allow := by decide

/-- Limit (the upgrade): an unmarked login hands core the names of its row, as an old one always did after a release. So
what reads those names from every token (a plugin's own route, a table on `$request.scopes`) judges it by them until its
next refresh. A whole login hands none. -/
theorem unmarked_shows_its_list :
    let s := run [] [.signIn .before [1, 2], .refresh .after [1, 2] 1 [] []]
    let seen := fun (i : Nat) => (s[i]?).map (fun z => (present (isWhole z) z).scopes)
    seen 0 = some [1, 2] ∧ seen 2 = some [] := by decide

end Z0laws.ReleaseScopes

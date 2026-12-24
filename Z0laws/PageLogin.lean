import Mathlib.Tactic
import Z0laws.Pages
import Z0laws.IdentityPredicates
import Z0laws.Logout
import Z0laws.Session

/-!
# PageLogin: a login begun by a page, with no OAuth client

> A browser that opens a page with no session is sent to the login with the address it asked, signs in, and lands on that
> address. A return address is a path under the prefix of the pages, judged again when it is used. The login replaces the
> session the request came with. A session that ended, ran out, or is refused by the rows of `session` opens nothing.

Model. No second model of the pages or of the sessions: `Pages.handleS` with identity's two verifiers over one store, and
the store is read from the rows of `IdentityPredicates` (`St`: users with their marks, `token` rows, records). Added:
1. The return address. `browse` is what a browser does with a `Location` on the login page (the WHATWG URL parser with an
   `https` base at the root of the host): leading and trailing controls and spaces cut, every tab, LF and CR dropped, a
   scheme or two slashes leave the site (`away`), a backslash is a slash, the dot segments (`.`, `..`, with `%2e` for a
   dot) are walked, and what is left is the path it asks (`here`). `dec` is the server's percent decoding, whose result
   core judges (`under`, `cleanP`). `retOk` is the guard, on the text of the address: printable ASCII without a
   backslash, a first `/`, and a path whose decoded form is clean and under the prefix. `land` is the address of the
   303 after the login: the return posted by the last form when `retOk` lets it, else the prefix.
2. `store`: identity's tokens at an instant, for `Pages.idVerify` and `Pages.idSession`. A cookie names the row of its
   digest (`dg`); the row is a credential while `live`; a browser row is a person's with no scope and the audience of
   the API, and must also be `asked`: the table of `session` was asked for it less than `gap` ago, or allows it now, with
   the methods of the login, the age of the login, and no client.
3. `arun`: a run of `IdentityPredicates` whose browser logins and touches commit only when the table of `session` allows
   the person then (`permits`): the login with age 0, the touch with the age of the login. `used_at` is so the instant of
   the last ask that allowed. The methods of a row are `am`, by its id, written once at its insert.

Laws.
- `return_lands_under_prefix`: a return the guard accepts makes the browser ask a path of this site, the very path of the
  text, that core's decoding puts under the prefix, clean.
- `used_return_judged`: whatever the forms of the login carried, a login lands under the prefix.
- `page_call_needs_live`: a request under the prefix with no `Authorization` that reaches a page came with a cookie
  naming a browser row that is live at that instant (not ended, before its absolute end, used within the idle limit read
  now, its user can act, above the user's cut), and it runs as that row's user, a person of token kind `browser`, with no
  scope, for the audience of the API.
- `ended_session_next_call`: after the end of a session (its own sign-out, the delete of its record, an end of the other
  sessions, `end_sessions`, a disable, a factor reset, the delete of the user) and anything later, its cookie is no
  credential: 303 to the login for a page, 401 for a call, at every instant and under every idle limit.
- `end_others_keeps_caller`: ending the user's other sessions leaves the caller's page session the credential it was.
- `login_time_never_moves`: no use, no end and no other login changes the login time of a session.
- `page_login_replaces`: after a page login that came with an old session, the old cookie is no credential for good, and
  the new row's login is of that instant: `fresh` is counted from it. A session that is too old for an operation is so
  never made young by use: only a new login meets the operation's `max_age`.
- `page_call_was_asked`, `table_cuts_page_session`: a session that opens a page was allowed by the rows of `session`, at
  its own age and methods, less than `gap` before; so from `gap` after a table that refuses it is in force, its cookie is
  no credential, whatever used it meanwhile.
- `ask_told_apart`: an ask that allows opens the page; one that refuses and a table that decides nothing are "not signed
  in"; an ask that fails (the database, a deadline) is 503, never an admission and never "not signed in".
Controls: `one_slash_rule_leaves`, `parsed_path_rule_leaves` (the path an address parser gives, its host set aside),
`return_guard_clauses` (each clause dropped alone leaves the prefix), `start_only_return_leaves`, `touch_unasked_outlives` (a touch that asks nothing keeps a refused session alive),
`failed_ask_let_through_opens`, `end_others_witness` (its last conjunct: the caller's family not kept). Witnesses:
`return_witness`, `page_login_witness`, `two_tabs_witness`.

Laws that hold it already, not restated. The first redirect: `Pages.no_credential_login`, `login_return_under_prefix`,
`login_is_public`. No operation is replayed: the 303 is a GET and `Pages.get_never_writes`. The kind and the token kind:
`Pages.identity_browser_only_by_cookie`, `cookie_takes_only_sessions`, `account_ok_origin`. No scope is no check, the
tables of the resources alone judge: `ScopeCheck.uncatalogued_token_table_alone` with no name and no flag. Each login asks
the table of `session`: `Session.every_issue_asked`; a login that a challenge asked for is allowed:
`StepUp.challenge_lifts`. The idle limit and the use at READ COMMITTED: `IdentityPredicates.browser_sites_agree`,
`touch_rc_check_sound`. A sign-out at READ COMMITTED: `SessionAsk.rc_ends_keep_cut`.

What the Go must satisfy.
- [ ] One function says a return address is right, and every 303 to one calls it on the value it sends, the value of the
  last form included (`land`); a value it refuses lands on the prefix, written escaped (`used_return_judged` takes a
  prefix that passes its own guard: a prefix with a letter beyond ASCII does so only escaped). The 303 sets the header
  `Location` to the value as it is: `http.Redirect` cleans the text before the `?`, the fragment included.
- [ ] It refuses a byte outside `0x21` to `0x7e` or a backslash anywhere in the text, the query included, wants a first
  `/`, cuts the TEXT at its first `?` or `#`, percent-decodes what is before it (`url.PathUnescape`, an error refuses) and
  judges that with core's own `under` and `cleanPage`. Never the `Path` of a parsed address: `//evil.example/app` parses to
  the path `/app` and another host (`parsed_path_rule_leaves`), `//@/app` to `/app` and an empty host.
- [ ] The session verifier reads the cookie's row by `session_live` with the idle limit of the setting (a NULL limit
  reads every browser row as dead), kind `browser` only, and gives the user, kind person, no scope and no check of
  scopes, the audience of the API, and the claims `token_kind` `session` (the word a table reads for the browser of a
  person; the row's own kind stays `browser`), `token_id` (the id of the row, never its digest), `sid`, `auth_time`, `amr` of the row.
- [ ] Every write of `used_at` of a browser row, by the pages of identity too, asks the table of `session` first with the
  row's kind, methods and `auth_time` and no `client_id`, and writes nothing unless the answer is allow. A refused or
  undecided ask ends nothing: identity's own pages go on by their own ask, and the session verifier answers "not signed
  in". The verifier admits a row last used less than `gap` ago with no ask, else only after that ask.
- [ ] A failure of that ask, or of the touch after it, is an error of the verifier that does not wrap `ErrInvalidToken`
  (503): never an admission, never "not signed in" (`ask_told_apart`). A touch that finds the row dead writes nothing and is
  "not signed in".
- [ ] A login made at a page writes `used_at`, `auth_time` as its `now()` and ends the row of the request's cookie in the
  transaction that inserts the new row; a refused login writes neither (the transaction's rollback, no law here).
- [ ] `end_other_sessions` and `change_password` from a page keep the family of the row of the cookie, and no other.
- [ ] A user's disable, delete, mark and factor reset end the user's rows in their transaction (as they do).

Not modelled. The forged login: the double submit of the CSRF cookie and the refusal of another origin's POST, which bind
the browser that posts to the browser the form was given to. A call in flight: a request is admitted at one instant; one
admitted before a session's end may commit after it, as a bearer's may, and is bounded by the request's deadline alone; a
credential write reads its login again in its own transaction (`Passkey.cred_write_check`). An ask and the touch it allows
are two transactions of one request: `gap` is counted from the touch, a moment later, so a table that commits between the
two is met one request later than `gap`. A login the table refuses: `pageLogin` is two events, and that both roll back
together is the transaction's, stated by no law here (`page_login_replaces` takes a login that commits). The instants of a run
need not be in order (`now()` is a transaction's start): `page_call_was_asked` wants only that none is after the request. The clock of the
marks (`made`) is `IdentityPredicates`'. The escaping of a return into the query of the login's address and back; the
query and the fragment, which do not choose the page; the percent encoding a browser adds to a path (the decoding undoes
it); a scheme equal to the page's own with no slashes, counted as `away`. Two cookies of one digest. The passkey, the
second step and the enrolment are the `login` of the store: their own rules are `Mfa`'s and `Passkey`'s.
-/

namespace Z0laws.PageLogin

open Z0laws.Pages Z0laws.IdentityPredicates Z0laws.Pipeline

/-! ## The return address -/

abbrev Str := List Char

/-- `s` cut at every character `p` picks: one more piece than there are cuts. -/
def cut (p : Char → Bool) : Str → List Str
  | [] => [[]]
  | c :: r => if p c then [] :: cut p r else
    match cut p r with
    | [] => [[c]]
    | h :: t => (c :: h) :: t

def slash (c : Char) : Bool := c == '/'

/-! ### The browser -/

/-- A slash of an `https` address: `\` is one. -/
def bslash (c : Char) : Bool := c == '/' || c == '\\'

/-- Where the path of an address ends. -/
def stop (c : Char) : Bool := c == '?' || c == '#'

def c0 (c : Char) : Bool := decide (c.toNat ≤ 0x20)
def tabNl (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r'

/-- What the parser drops first: the controls and spaces of both ends, then every tab, LF and CR. -/
def scrub (s : Str) : Str := ((s.dropWhile c0).reverse.dropWhile c0).reverse.filter fun c => !tabNl c

def schemeCh (c : Char) : Bool := c.isAlphanum || c == '+' || c == '-' || c == '.'

/-- A letter, then letters, digits, `+`, `-`, `.`, then `:`. -/
def hasScheme : Str → Bool
  | [] => false
  | c :: r => c.isAlpha && (r.dropWhile schemeCh).head? == some ':'

def dots1 : List Str := [['.'], "%2e".toList, "%2E".toList]
def dot1 (x : Str) : Bool := dots1.contains x
def dot2 (x : Str) : Bool := (dots1.flatMap fun a => dots1.map fun b => a ++ b).contains x

/-- The path state: the segments so far, last first, and those to come. -/
def walk : List Str → List Str → List Str
  | acc, [] => acc
  | acc, [x] => if dot2 x then [] :: acc.tail else if dot1 x then [] :: acc else x :: acc
  | acc, x :: y :: l => if dot2 x then walk acc.tail (y :: l) else if dot1 x then walk acc (y :: l) else walk (x :: acc) (y :: l)

def join (l : List Str) : Str := l.flatMap fun x => '/' :: x

/-- The path of a relative address against the root of the host. -/
def pathOf (r : Str) : Str := join (walk [] (cut bslash (r.takeWhile fun c => !stop c))).reverse

/-- Where a `Location` takes the browser: off the site, or to a path of it. -/
inductive Lands where
  | away
  | here (p : Str)
deriving DecidableEq

/-- The browser at `https://<host>/login` follows `Location: s`. -/
def browse (s : Str) : Lands :=
  let t := scrub s
  if hasScheme t then .away else
  match t with
  | [] => .here "/login".toList
  | a :: r =>
    if bslash a then
      match r with
      | [] => .here ['/']
      | b :: _ => if bslash b then .away else .here (pathOf r)
    else if stop a then .here "/login".toList else .here (pathOf t)

/-! ### The server -/

def hexv (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- The percent decoding of a path; `none` is an address that does not parse. -/
def dec : Str → Option Str
  | [] => some []
  | [c] => if c = '%' then none else some [c]
  | [c, a] => if c = '%' then none else (dec [a]).map (c :: ·)
  | c :: a :: b :: r =>
    if c = '%' then
      match hexv a, hexv b, dec r with
      | some x, some y, some d => some (Char.ofNat (16 * x + y) :: d)
      | _, _, _ => none
    else (dec (a :: b :: r)).map (c :: ·)

def segOk (x : Str) : Bool := x != [] && x != ['.'] && x != ['.', '.']

/-- Every segment but the last is right, the last is right or empty (one slash at the end). -/
def segsOk : List Str → Bool
  | [] => true
  | [x] => x == [] || segOk x
  | x :: y :: l => segOk x && segsOk (y :: l)

/-- `cleanPage`: a decoded path that `path.Clean` leaves as it is, but for one slash at its end. -/
def cleanP : Str → Bool
  | [] => false
  | c :: r => c == '/' && segsOk (cut slash r)

/-- The guard with its clauses as switches: `retOk` has them all, a control drops one. -/
def judge (chars first clean : Bool) (pre : Path) (s : Str) : Bool :=
  (!chars || s.all fun c => decide (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e) && c != '\\') &&
  (!first || s.head? == some '/') &&
  match dec (s.takeWhile fun c => !stop c) with
  | some d => under pre (String.ofList d) && (!clean || cleanP d)
  | none => false

/-- The guard of a return address. -/
def retOk (pre : Path) (s : Str) : Bool := judge true true true pre s

/-- Where the 303 after a login goes: the value of the last form, judged now, else the prefix. -/
def land (pre : Path) (posted : Str) : Str := if retOk pre posted then posted else pre.toList

/-- The browser asks a page under the prefix: a path of this site that core decodes to a clean path under it. -/
def LandsUnder (pre : Path) (s : Str) : Prop :=
  ∃ p d, browse s = .here p ∧ dec p = some d ∧ under pre (String.ofList d) = true ∧ cleanP d = true

/-! ### Lemmas -/

theorem cut_ne (p : Char → Bool) (s : Str) : cut p s ≠ [] := by
  cases s with
  | nil => simp [cut]
  | cons c r =>
    unfold cut; split_ifs
    · simp
    · split <;> simp

theorem cut_append (p : Char → Bool) (c : Char) (hc : p c = true) (y : Str) :
    ∀ x : Str, cut p (x ++ c :: y) = cut p x ++ cut p y
  | [] => by simp [cut, hc]
  | a :: x => by
    have ih := cut_append p c hc y x
    simp only [List.cons_append, cut, ih]
    split_ifs
    · simp
    · cases h : cut p x with
      | nil => exact absurd h (cut_ne p x)
      | cons h t => simp

theorem cut_whole (p : Char → Bool) : ∀ x : Str, (∀ c ∈ x, p c = false) → cut p x = [x]
  | [], _ => rfl
  | a :: x, h => by
    have ih := cut_whole p x fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [cut, h a (by simp), ih]

/-- A text is one piece, or a piece, a cut and the rest. -/
theorem split_first (p : Char → Bool) : ∀ s : Str, (∀ c ∈ s, p c = false) ∨
    ∃ x c y, s = x ++ c :: y ∧ p c = true ∧ ∀ d ∈ x, p d = false
  | [] => .inl (by simp)
  | a :: s => by
    by_cases ha : p a = true
    · exact .inr ⟨[], a, s, rfl, ha, by simp⟩
    · rcases split_first p s with h | ⟨x, c, y, rfl, hc, hx⟩
      · exact .inl (by simpa [ha] using h)
      · exact .inr ⟨a :: x, c, y, rfl, hc, by simpa [ha] using hx⟩

theorem segsOk_append {l m : List Str} (hm : m ≠ []) (h : segsOk (l ++ m) = true) :
    (∀ x ∈ l, segOk x = true) ∧ segsOk m = true := by
  induction l with
  | nil => exact ⟨by simp, h⟩
  | cons a l ih =>
    have hne : l ++ m ≠ [] := by simp [hm]
    obtain ⟨b, r, hb⟩ := List.exists_cons_of_ne_nil hne
    rw [List.cons_append, hb, segsOk, Bool.and_eq_true, ← hb] at h
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨by simpa [h.1] using h1, h2⟩

theorem hexv_slash : hexv '/' = none := by decide

/-- An escape never spans a slash of the text. -/
theorem dec_slash (y : Str) : ∀ (n : ℕ) (x : Str) (d : Str), x.length ≤ n → dec (x ++ '/' :: y) = some d →
    ∃ dx dy, dec x = some dx ∧ dec y = some dy ∧ d = dx ++ '/' :: dy
  | _, [], d, _, h => by
    have : dec ('/' :: y) = (dec y).map ('/' :: ·) := by
      rcases y with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [dec]
    rw [List.nil_append, this, Option.map_eq_some_iff] at h
    obtain ⟨dy, hy, rfl⟩ := h
    exact ⟨[], dy, rfl, hy, rfl⟩
  | 0, _ :: _, _, hn, _ => by simp at hn
  | n + 1, c :: x, d, hn, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hn
    by_cases hc : c = '%'
    · subst hc
      rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩
      · rcases y with _ | ⟨b, r⟩ <;> simp [dec, hexv_slash] at h
      · simp only [List.cons_append, List.nil_append, dec, ↓reduceIte, hexv_slash] at h
        cases hexv a <;> simp at h
      · simp only [List.cons_append, dec, ↓reduceIte] at h
        split at h
        · rename_i u v e hu hv he
          simp only [List.length_cons] at hn
          obtain ⟨dx, dy, h1, h2, h3⟩ := dec_slash y n x e (by omega) he
          simp only [Option.some.injEq] at h
          exact ⟨Char.ofNat (16 * u + v) :: dx, dy, by simp [dec, hu, hv, h1], h2, by simp [← h, h3]⟩
        · simp at h
    · have step : ∀ l : Str, dec (c :: l) = (dec l).map (c :: ·) := by
        intro l; rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [dec, hc]
      rw [List.cons_append, step, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨dx, dy, h1, h2, h3⟩ := dec_slash y n x e hn he
      exact ⟨c :: dx, dy, by simp [step, h1], h2, by simp [h3]⟩

/-- A dot segment of the browser decodes to a dot segment of the server. -/
theorem not_dot {x d : Str} (h : dec x = some d) (hs : ∀ z ∈ cut slash d, z ≠ ['.'] ∧ z ≠ ['.', '.']) :
    dot1 x = false ∧ dot2 x = false := by
  constructor
  · by_contra hd
    simp only [Bool.not_eq_false, dot1, dots1, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    all_goals
      have : d = ['.'] := by simpa using (h.symm.trans (by decide : _ = some ['.']))
      subst this
      exact (hs ['.'] (by decide)).1 rfl
  · by_contra hd
    simp only [Bool.not_eq_false, dot2, dots1, List.contains_iff_mem, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl | rfl) | (rfl | rfl | rfl) | rfl | rfl | rfl
    all_goals
      have : d = ['.', '.'] := by simpa using (h.symm.trans (by decide : _ = some ['.', '.']))
      subst this
      exact (hs ['.', '.'] (by decide)).2 rfl

/-- A text whose decoded segments are clean is walked as it is. -/
theorem walk_clean : ∀ (n : ℕ) (s d : Str) (acc : List Str), s.length ≤ n → (∀ c ∈ s, c ≠ '\\') → dec s = some d →
    segsOk (cut slash d) = true → walk acc (cut bslash s) = (cut bslash s).reverse ++ acc := by
  intro n
  induction n with
  | zero =>
    intro s d acc hn _ _ _
    obtain rfl : s = [] := by simpa using hn
    simp [cut, walk, dot1, dot2, dots1]
  | succ n ih =>
    intro s d acc hn hb hd hs
    have good : ∀ z, segOk z = true → z ≠ ['.'] ∧ z ≠ ['.', '.'] := by
      intro z hz; simp only [segOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hz; exact ⟨hz.1.2, hz.2⟩
    rcases split_first bslash s with h | ⟨x, c, y, rfl, hc, hx⟩
    · rw [cut_whole _ _ h]
      have hall : ∀ z ∈ cut slash d, z ≠ ['.'] ∧ z ≠ ['.', '.'] := by
        obtain ⟨l, z, hz⟩ : ∃ l z, cut slash d = l ++ [z] :=
          ⟨_, _, (List.dropLast_append_getLast (cut_ne slash d)).symm⟩
        rw [hz] at hs ⊢
        obtain ⟨h1, h2⟩ := segsOk_append (by simp) hs
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact good w (h1 w hw)
        · obtain rfl := List.mem_singleton.1 hw
          simp only [segsOk, Bool.or_eq_true, beq_iff_eq] at h2
          rcases h2 with rfl | h2
          · simp
          · exact good _ h2
      obtain ⟨h1, h2⟩ := not_dot hd hall
      simp [walk, h1, h2]
    · have hc' : c = '/' := by
        simp only [bslash, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.resolve_right (hb c (by simp))
      subst hc'
      obtain ⟨dx, dy, h1, h2, rfl⟩ := dec_slash y _ x d le_rfl hd
      rw [cut_append slash '/' rfl] at hs
      obtain ⟨g1, g2⟩ := segsOk_append (cut_ne _ _) hs
      obtain ⟨e1, e2⟩ := not_dot h1 fun z hz => good z (g1 z hz)
      rw [cut_append bslash '/' rfl, cut_whole _ _ hx]
      obtain ⟨u, v, hu⟩ := List.exists_cons_of_ne_nil (cut_ne bslash y)
      have := ih y dy (x :: acc) (by simp at hn; omega) (fun c hc => hb c (by simp [hc])) h2 g2
      rw [hu] at this ⊢
      simp only [List.singleton_append, walk, e2, Bool.false_eq_true, ↓reduceIte, e1, this]
      simp

theorem join_cut : ∀ s : Str, (∀ c ∈ s, c ≠ '\\') → join (cut bslash s) = '/' :: s
  | [], _ => rfl
  | c :: s, h => by
    have ih := join_cut s fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hc := h c (by simp)
    unfold cut
    split_ifs with hb
    · obtain rfl : c = '/' := by simpa [bslash, hc] using hb
      simpa [join] using ih
    · cases hcut : cut bslash s with
      | nil => exact absurd hcut (cut_ne _ _)
      | cons u v => rw [hcut] at ih; simpa [join] using ih

theorem scrub_id {s : Str} (h : ∀ c ∈ s, 0x21 ≤ c.toNat) : scrub s = s := by
  have h1 : ∀ l : Str, (∀ c ∈ l, 0x21 ≤ c.toNat) → l.dropWhile c0 = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons a l => exact List.dropWhile_cons_of_neg (by have := hl a (by simp); simp [c0]; omega)
  unfold scrub
  rw [h1 s h, h1 _ (by simpa using h), List.reverse_reverse, List.filter_eq_self]
  intro c hc
  have := h c hc
  simp only [tabNl, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (rintro rfl; revert this; decide)

/-! ### The laws -/

/-- Rule: "a return address that passes the guard takes the browser to a page of this site under the prefix, the very
path of the address, never to another host": the browser asks the text up to its `?` or `#`, unchanged, and core's
decoding of it is a clean path under the prefix. -/
theorem return_lands_under_prefix {pre : Path} {s : Str} (h : retOk pre s = true)
    (hs : pre.toList.head? = some '/') (hpre : pre ≠ "/") :
    LandsUnder pre s ∧ browse s = .here (s.takeWhile fun c => !stop c) := by
  simp only [retOk, judge, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq, beq_iff_eq] at h
  obtain ⟨⟨hch, hfirst⟩, hd⟩ := h
  split at hd
  swap
  · simp at hd
  rename_i d hdec
  simp only [Bool.and_eq_true] at hd
  suffices hb : browse s = .here (s.takeWhile fun c => !stop c) from ⟨⟨_, d, hb, hdec, hd.1, hd.2⟩, hb⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = '/' :: r := by
    cases s with
    | nil => simp at hfirst
    | cons a r => simp only [List.head?_cons, Option.some.injEq] at hfirst; exact ⟨r, by rw [hfirst]⟩
  have htw : ('/' :: r).takeWhile (fun c => !stop c) = '/' :: r.takeWhile fun c => !stop c := by simp [stop]
  rw [htw] at hdec ⊢
  have hmem : ∀ c ∈ r.takeWhile (fun c => !stop c), c ≠ '\\' := fun c hc =>
    (hch c (List.mem_cons_of_mem _ (List.takeWhile_subset _ hc))).2
  obtain ⟨dx, dr, h1, h2, rfl⟩ := dec_slash (r.takeWhile fun c => !stop c) 0 [] d (by simp) hdec
  obtain rfl : dx = [] := by simpa [dec] using h1.symm
  simp only [List.nil_append, cleanP, beq_self_eq_true, Bool.true_and] at hd
  unfold browse
  simp only [scrub_id fun c hc => (hch c hc).1.1]
  have hns : hasScheme ('/' :: r) = false := by simp [hasScheme]
  simp only [hns, Bool.false_eq_true, ↓reduceIte, show bslash '/' = true from rfl]
  cases r with
  | nil =>
    exfalso
    obtain rfl : dr = [] := by simpa [dec] using h2.symm
    rcases (under_iff _ _).1 hd.1 with h | h
    · exact hpre (by simpa using h.symm)
    · have h := h.length_le
      simp only [String.toList_ofList, List.length_append, List.length_cons, List.length_nil] at h
      rw [show pre.toList = [] from List.length_eq_zero_iff.1 (by omega)] at hs
      simp at hs
  | cons b r =>
    have hb : bslash b = false := by
      by_contra hb
      obtain rfl : b = '/' := by simpa [bslash, (hch b (by simp)).2] using hb
      rw [show ('/' :: r).takeWhile (fun c => !stop c) = [] ++ '/' :: r.takeWhile fun c => !stop c by simp [stop]] at h2
      obtain ⟨a1, a2, k1, k2, rfl⟩ := dec_slash _ 0 [] dr (by simp) h2
      obtain rfl : a1 = [] := by simpa [dec] using k1.symm
      have := hd.2
      rw [cut_append slash '/' rfl] at this
      have := (segsOk_append (cut_ne _ _) this).1 [] (by simp [cut])
      simp [segOk] at this
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Lands.here.injEq]
    rw [pathOf, walk_clean _ _ dr [] le_rfl hmem h2 hd.2, List.append_nil, List.reverse_reverse, join_cut _ hmem]

/-- Rule: "the return is judged when it is used": whatever value the last form of the login posted, one the start never
saw included, the browser lands on a page under the prefix. -/
theorem used_return_judged {pre : Path} (hpre : retOk pre pre.toList = true) (hne : pre ≠ "/") (posted : Str) :
    LandsUnder pre (land pre posted) := by
  have hs : pre.toList.head? = some '/' := by
    simp only [retOk, judge, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hpre; exact hpre.1.2
  unfold land; split_ifs with h
  · exact (return_lands_under_prefix h hs hne).1
  · exact (return_lands_under_prefix hpre hs hne).1

/-! ### Witnesses and controls -/

/-- Witnesses: what core sends (a path, with a query) and an escaped name are accepted and asked as they are; the prefix
`/app` passes its own guard. Refused: another host in each of its spellings, a path outside the prefix, a dot segment
plain, encoded or half encoded, an escaped slash that makes one, a control character, an address that does not decode. -/
theorem return_witness :
    retOk "/app" "/app".toList = true ∧ browse "/app".toList = .here "/app".toList ∧
    (∀ s ∈ ["/app/invoices", "/app/invoices?status=open&q=%2F%2Fx", "/app/", "/app/t%C3%BAi/7#lines"],
      retOk "/app" s.toList = true) ∧
    browse "/app/invoices?status=open".toList = .here "/app/invoices".toList ∧
    (∀ s ∈ ["", "//evil.example", "//evil.example/app", "//@/app", "//app/app", "/\\evil.example", "\\\\evil.example",
        "https://evil.example/app/", "javascript:alert(1)",
        "/orders", "/apple", "/app/../orders", "/app/%2e%2E/orders", "/app/.%2e/orders", "/app/x%2f..%2f..%2forders",
        "/app//evil.example", "/app/\nx", "/app/%zz", "%2fapp/x", " /app", "/app/x?q=\\", "/app/x?q=ú"],
      retOk "/app" s.toList = false) ∧
    browse "javascript:alert(1)".toList = .away ∧ browse "https://evil.example/app".toList = .away ∧
    browse "/app/%2E%2E/orders".toList = .here "/orders".toList ∧ browse "/app/%2E/x".toList = .here "/app/x".toList := by
  decide

/-- Control: "one slash, not two" as the whole guard: a backslash is a slash to the browser and the login leaves the
site; so does a tab between the slashes. -/
theorem one_slash_rule_leaves :
    let rule : Str → Bool := fun s => s.head? == some '/' && !("//".toList.isPrefixOf s)
    rule "/\\evil.example/app".toList = true ∧ browse "/\\evil.example/app".toList = .away ∧
    rule "/\t/evil.example/app".toList = true ∧ browse "/\t/evil.example/app".toList = .away := by decide

/-- The path an address parser gives: after two slashes, what follows the host. -/
def parsedPath : Str → Str
  | '/' :: '/' :: r => r.dropWhile (· != '/')
  | s => s

/-- Control: the guard with every clause kept (the characters, the first slash, clean, under the prefix), but judging the
path of the PARSED address in place of the text: another host with a path under the prefix passes, and the browser goes
there straight after the password. On an address with one slash the two read the same path. -/
theorem parsed_path_rule_leaves :
    let rule : Str → Bool := fun s => (s.all fun c => decide (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e) && c != '\\') &&
      s.head? == some '/' && (match dec ((parsedPath s).takeWhile fun c => !stop c) with
        | some d => under "/app" (String.ofList d) && cleanP d
        | none => false)
    (∀ s ∈ ["//evil.example/app", "//evil.example/app/x?y=1", "//@/app"], rule s.toList = true ∧ browse s.toList = .away) ∧
    rule "//evil.example".toList = false ∧ rule "/app/x?y=1".toList = true ∧ rule "/app/../orders".toList = false := by
  decide

/-- Controls: each clause of the guard, dropped alone, lets an address leave the prefix, on this very site: the
characters (a backslash and a tab hide a dot segment from the server's reading), the first slash (`%2f` decodes to one,
the browser does not read it as one, and the server is asked `//app/x`), the clean path. -/
theorem return_guard_clauses :
    (judge false true true "/app" "/app/x\\..\\..\\orders".toList = true ∧
      browse "/app/x\\..\\..\\orders".toList = .here "/orders".toList) ∧
    (judge false true true "/app" "/app/.\t./orders".toList = true ∧
      browse "/app/.\t./orders".toList = .here "/orders".toList) ∧
    (judge true false true "/app" "%2fapp/x".toList = true ∧ browse "%2fapp/x".toList = .here "/%2fapp/x".toList ∧
      dec "/%2fapp/x".toList = some "//app/x".toList ∧ under "/app" "//app/x" = false) ∧
    (judge true true false "/app" "/app/%2e%2e/orders".toList = true ∧
      browse "/app/%2e%2e/orders".toList = .here "/orders".toList) := by decide

/-- Control: a login that judges the return at its start and sends what the last form posted. -/
def landStartOnly (pre : Path) (start posted : Str) : Str := if retOk pre start then posted else pre.toList

theorem start_only_return_leaves :
    browse (landStartOnly "/app" "/app/x".toList "//evil.example".toList) = .away ∧
    browse (land "/app" "//evil.example".toList) = .here "/app".toList := by decide

/-! ## The session behind the cookie -/

/-- The person the table of `session` is asked about at `t` for the row `x`: its user, its methods, the age of its
login; no client. -/
def person (am : ℕ → List Mfa.Amr) (x : Tk) (t : ℕ) : Session.SP := ⟨some x.user, .person, some (am x.id), some (t - x.auth)⟩

/-- What the world gives identity's verifiers: the names of the users, the API's address, the digest of a cookie as the
id of its row, the methods of a row, the table of `session`, and how long an ask holds. -/
structure World where
  name : ℕ → Actor
  api : String
  dg : Token → ℕ
  am : ℕ → List Mfa.Amr
  tbl : Session.Tbl
  gap : ℕ

/-- The table was asked for the row less than `gap` ago, or allows it now. -/
def asked (w : World) (now : ℕ) (x : Tk) : Bool :=
  decide (now < x.used + w.gap) || w.tbl now (person w.am x now) == some true

/-- What a row is to a verifier. -/
def rowClaim (w : World) (now idle : ℕ) (s : St) (x : Tk) : Option (Principal × Claim) :=
  if live now idle (s.users x.user) x then
    match x.kind with
    | .browser => if asked w now x then some (⟨w.name x.user, [], [w.api]⟩, ⟨.person, .browser⟩) else none
    | .access => some (⟨w.name x.user, [], [w.api]⟩, ⟨.person, .login⟩)
    | .refresh => none
  else none

/-- Identity's store at `now`, the idle limit read then. -/
def store (w : World) (now idle : ℕ) (s : St) : Store := fun k => (s.toks.find? (·.id == w.dg k)).bind (rowClaim w now idle s)

/-- A request at `now`, with identity's two verifiers. -/
def ask (sc : SConf) (w : World) (now idle : ℕ) (s : St) (r : Req) : J :=
  (handleS sc (idVerify (store w now idle s)) (idSession (store w now idle s)) r).j

/-- A request under the prefix that has the cookie `k` and no `Authorization` header, and may carry it. -/
structure PageReq (sc : SConf) (r : Req) (k : Token) : Prop where
  priv : r.path ∉ sc.c.publicPaths
  under : under sc.pre r.path = true
  noAuth : authValues r.p = []
  fetch : fetchOk r = true
  cookie : sessionCookie sc r = some k

theorem store_some {w : World} {now idle : ℕ} {s : St} {k : Token} {p : Principal} {cl : Claim}
    (h : store w now idle s k = some (p, cl)) (hb : cl.tk = .browser) :
    ∃ x ∈ s.toks, x.id = w.dg k ∧ x.kind = .browser ∧ live now idle (s.users x.user) x = true ∧ asked w now x = true ∧
      p = ⟨w.name x.user, [], [w.api]⟩ ∧ cl = ⟨.person, .browser⟩ := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.1 h
  have hid := List.find?_some hx
  simp only [beq_iff_eq] at hid
  unfold rowClaim at hr
  cases hl : live now idle (s.users x.user) x
  · simp [hl] at hr
  rw [ite_eq_left hl] at hr
  cases hk : x.kind <;> rw [hk] at hr <;> simp only at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2] at hb; simp at hb
  · simp at hr
  · cases ha : asked w now x
    · simp [ha] at hr
    simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨x, find_mem hx, hid, hk, hl, ha, hr.1.symm, hr.2.symm⟩

/-- A cookie whose row is no live browser session the table allows is no credential. -/
theorem dead_no_cred {sc : SConf} {w : World} {now idle : ℕ} {s : St} {r : Req} {k : Token} (hr : PageReq sc r k)
    (h : ∀ x ∈ s.toks, x.id = w.dg k → x.kind = .browser → live now idle (s.users x.user) x = true →
      asked w now x = true → False) : ask sc w now idle s r = noCred r := by
  refine cookie_takes_only_sessions hr.priv hr.under hr.noAuth hr.fetch hr.cookie ?_
  rcases hs : store w now idle s k with _ | ⟨p, cl⟩
  · exact .inl rfl
  · refine .inr ⟨p, cl, rfl, fun hb => ?_⟩
    obtain ⟨x, hx, h1, h2, h3, h4, -⟩ := store_some hs hb
    exact h x hx h1 h2 h3 h4

/-- Rule: "a request under the prefix with no `Authorization` that reaches a page came with a cookie whose row is a live
browser session at that instant, and runs as its user: a person, of token kind `browser`, with no scope". -/
theorem page_call_needs_live {sc : SConf} {w : World} {now idle : ℕ} {s : St} {r : Req} {ctx : Ctx} {tg : Target}
    (hc : confOk sc = true) (hp : r.path ∉ sc.c.publicPaths) (hu : Pages.under sc.pre r.path = true) (ha : authValues r.p = [])
    (h : ask sc w now idle s r = .reached ctx tg) :
    ∃ k x, sessionCookie sc r = some k ∧ x ∈ s.toks ∧ x.id = w.dg k ∧ x.kind = .browser ∧
      (x.revoked = false ∧ now < x.exp ∧ now < x.used + idle ∧ canAct (s.users x.user) = true ∧
        above .S (s.users x.user) x.made = true) ∧ asked w now x = true ∧
      ctx.principal = some ⟨w.name x.user, [], [w.api]⟩ ∧ ctx.actor = w.name x.user ∧
      ctx.claim = some ⟨.person, .browser⟩ := by
  rcases handleS_reached h with ⟨hp', -⟩ | ⟨-, hu', -⟩ | ⟨-, ⟨t, p, hb, -⟩, -⟩ | ⟨-, -, -, k, p, hk, -, hadm, rfl, -⟩
  · exact absurd hp' hp
  · simp_all
  · rw [ha] at hb; simp [parseHeader] at hb
  · obtain ⟨-, cl, hst, hcb⟩ := idSession_browser _ k p (admission_ok hadm)
    obtain ⟨x, hx, h1, h2, h3, h4, rfl, rfl⟩ := store_some hst hcb
    obtain ⟨l1, l2, l3, l4, l5⟩ := live_iff.1 h3
    have hs : (idSession (store w now idle s) k).2 = ⟨.person, .browser⟩ := by simp [idSession, hst]
    refine ⟨k, x, hk, hx, h1, h2, ⟨l1, l2, l3 h2, l4, l5⟩, h4, rfl, rfl, ?_⟩
    simp [into, hs, confOk_not_mcp hc hu, narrow, Kind.rank]

/-! ### The rows of a run -/

theorem id_unique {s : St} (hn : (s.toks.map (·.id)).Nodup) {x y : Tk} (hx : x ∈ s.toks) (hy : y ∈ s.toks)
    (h : x.id = y.id) : x = y := List.inj_on_of_nodup_map hn hx hy h

theorem ids_step (g : Cfg) {s : St} (hn : (s.toks.map (·.id)).Nodup) (te : ℕ × Ev) :
    ((step g s te).toks.map (·.id)).Nodup := by
  unfold step; rw [post_toks]; exact ids_act g hn te.1 te.2

theorem ids_run (g : Cfg) : ∀ (es : List (ℕ × Ev)) {s : St}, (s.toks.map (·.id)).Nodup →
    ((run g s es).toks.map (·.id)).Nodup
  | [], _, hn => hn
  | e :: es, _, hn => ids_run g es (ids_step g hn e)

/-- Where a row of the next state comes from: a row of this one, whose use alone may have moved, by its own touch; or a
login or a rotation, whose id no row had. -/
theorem row_origin (g : Cfg) (s : St) (t : ℕ) (e : Ev) {x' : Tk} (hx' : x' ∈ (act g s t e).toks) :
    (∃ x ∈ s.toks, x'.id = x.id ∧ x'.kind = x.kind ∧ x'.user = x.user ∧ x'.fam = x.fam ∧ x'.auth = x.auth ∧
      (x'.used = x.used ∨ e = .touch x.id ∧ x'.used = t)) ∨
    (idFree s x'.id = true ∧ (x'.kind = .browser → ∃ f τ e', e = .login .browser x'.user f x'.id τ e' ∧ x'.auth = t ∧
      x'.used = t)) := by
  have rev : ∀ (p : Tk → Bool) (s' : St), s'.toks = s.toks → x' ∈ (revokeIf p s').toks →
      ∃ x ∈ s.toks, x'.id = x.id ∧ x'.kind = x.kind ∧ x'.user = x.user ∧ x'.fam = x.fam ∧ x'.auth = x.auth ∧
        (x'.used = x.used ∨ e = .touch x.id ∧ x'.used = t) := by
    intro p s' hs h
    obtain ⟨y, hy, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem h
    · exact ⟨y, hs ▸ hy, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
    · exact ⟨y, hs ▸ hy, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  have same : x' ∈ s.toks → ∃ x ∈ s.toks, x'.id = x.id ∧ x'.kind = x.kind ∧ x'.user = x.user ∧ x'.fam = x.fam ∧
      x'.auth = x.auth ∧ (x'.used = x.used ∨ e = .touch x.id ∧ x'.used = t) :=
    fun h => ⟨x', h, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  cases e with
  | login k a f i τ e' =>
    simp only [act] at hx'
    split_ifs at hx' with hok
    · rcases List.mem_append.1 hx' with h | h
      · exact .inl (same h)
      · obtain rfl := List.mem_singleton.1 h
        refine .inr ⟨(Bool.and_eq_true _ _ ▸ hok).2, fun hk => ?_⟩
        obtain rfl : k = .browser := hk
        exact ⟨f, τ, e', rfl, rfl, rfl⟩
    · exact .inl (same hx')
  | rotate j i τ e' =>
    simp only [act] at hx'
    split at hx'
    · split_ifs at hx' with hok
      · rcases List.mem_append.1 hx' with h | h
        · exact .inl (rev _ s rfl h)
        · obtain rfl := List.mem_singleton.1 h
          exact .inr ⟨(Bool.and_eq_true _ _ ▸ hok).2, fun hk => by simp at hk⟩
      · exact .inl (same hx')
    · exact .inl (same hx')
  | touch j =>
    simp only [act] at hx'
    split at hx'
    · split_ifs at hx'
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
        refine .inl ⟨y, hy, ?_⟩
        unfold touchTok
        by_cases hj : y.id = j
        · subst hj; simp
        · simp [hj]
      · exact .inl (same hx')
    · exact .inl (same hx')
  | revoke f => exact .inl (rev _ s rfl hx')
  | mark a d => exact .inl (rev _ (setUser s a _) rfl hx')
  | enable a => exact .inl (same hx')
  | udel a => exact .inl (rev _ (setUser s a _) rfl hx')
  | settleLater => exact .inl (same hx')
  | prune idle => exact .inl (rev _ s rfl hx')
  | recDel f => exact .inl (rev _ s rfl hx')
  | cascade p => exact .inl (rev _ s rfl hx')

/-- A row of a state is in the next one under its id, ended if it was. -/
theorem row_stays (g : Cfg) (s : St) (te : ℕ × Ev) {x : Tk} (hx : x ∈ s.toks) :
    ∃ x' ∈ (step g s te).toks, x'.id = x.id ∧ (x.revoked = true → x'.revoked = true) := by
  obtain ⟨hlen, hk⟩ := later_step g s te
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < (step g s te).toks.length := lt_of_lt_of_le hi hlen
  obtain ⟨h1, -, -, h2, -⟩ := hk i hi hi'
  exact ⟨_, List.getElem_mem hi', h1, h2⟩

/-- Rule: "a use, an end or another login never moves the login time of a session" (nor its kind, user or family; an
ended one stays ended): the age an operation asks about grows from the login, however often the session is used. -/
theorem login_time_never_moves (g : Cfg) : ∀ (es : List (ℕ × Ev)) {s : St}, (s.toks.map (·.id)).Nodup → ∀ {x y : Tk},
    x ∈ s.toks → y ∈ (run g s es).toks → y.id = x.id →
    y.auth = x.auth ∧ y.kind = x.kind ∧ y.user = x.user ∧ y.fam = x.fam ∧ (x.revoked = true → y.revoked = true)
  | [], _, hn, x, y, hx, hy, h => by
    obtain rfl := id_unique hn hy hx h
    exact ⟨rfl, rfl, rfl, rfl, id⟩
  | te :: es, s, hn, x, y, hx, hy, h => by
    obtain ⟨x1, hx1, h1, hr1⟩ := row_stays g s te hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := login_time_never_moves g es (ids_step g hn te) hx1 hy (h.trans h1.symm)
    have ho := hx1
    unfold step at ho; rw [post_toks] at ho
    rcases row_origin g s te.1 te.2 ho with ⟨x0, hx0, b1, b2, b3, b4, b5, -⟩ | ⟨hf, -⟩
    · obtain rfl := id_unique hn hx0 hx (b1.symm.trans h1)
      exact ⟨a1.trans b5, a2.trans b2, a3.trans b3, a4.trans b4, fun hr => a5 (hr1 hr)⟩
    · simp only [idFree, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hf
      exact absurd h1.symm (hf x hx)

/-! ### The end of a session -/

/-- The events that end the session of row `x`: a sign-out or any revoke of its family, the delete of its record, an end
of the user's rows that picks it (the other sessions of a caller, a password change), and what ends every session of its
user: `end_sessions`, a factor reset, a disable (`mark`), the delete of the user. -/
def Ends (x : Tk) : Ev → Prop
  | .revoke f => f = x.fam
  | .recDel f => f = x.fam
  | .cascade p => p x = true
  | .mark a _ => a = x.user
  | .udel a => a = x.user
  | _ => False

theorem ends_revokes (g : Cfg) {s : St} (hn : (s.toks.map (·.id)).Nodup) (t : ℕ) {e : Ev} {x : Tk} (hx : x ∈ s.toks)
    (he : Ends x e) : ∀ y ∈ (step g s (t, e)).toks, y.id = x.id → y.revoked = true := by
  intro y hy hid
  have rev : ∀ (p : Tk → Bool) (s' : St), s'.toks = s.toks → p x = true → y ∈ (revokeIf p s').toks → y.revoked = true := by
    intro p s' hs hp h
    obtain ⟨z, hz, ⟨h1, rfl⟩ | ⟨-, rfl⟩⟩ := revokeIf_mem h
    · obtain rfl := id_unique hn (hs ▸ hz) hx hid
      simp [hp] at h1
    · rfl
  cases e with
  | revoke f => unfold step at hy; rw [post_toks] at hy; exact rev _ s rfl (by simpa using he.symm) hy
  | recDel f =>
    unfold step at hy; rw [post_toks, act_recDel] at hy
    exact rev _ s rfl (by simpa using he.symm) hy
  | cascade p => unfold step at hy; rw [post_toks, act_cascade] at hy; exact rev _ s rfl he hy
  | mark a d =>
    refine Logout.mark_revokes_all g s t a d y hy ?_
    have ho := hy
    unfold step at ho; rw [post_toks] at ho
    rcases row_origin g s t _ ho with ⟨x0, hx0, b1, -, b3, -⟩ | ⟨hf, -⟩
    · obtain rfl := id_unique hn hx0 hx (b1.symm.trans hid)
      exact b3.trans he.symm
    · simp only [idFree, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hf
      exact absurd hid.symm (hf x hx)
  | udel a =>
    unfold step at hy; rw [post_toks] at hy
    exact rev _ (setUser s a _) rfl (by simp [show a = x.user from he]) hy
  | login | rotate | touch | enable | settleLater | prune => exact he.elim

/-- Rule: "ending a session ends the next call": from any state whose row ids are a key, after an event that ends the
session of the cookie and ANY later events, at every instant and under every idle limit, a request under the prefix with
that cookie is one with no credential: 303 to the login for a page, 401 for a call. -/
theorem ended_session_next_call (g : Cfg) {s : St} (hn : (s.toks.map (·.id)).Nodup) {sc : SConf} {w : World} {r : Req}
    {k : Token} (hr : PageReq sc r k) {x : Tk} (hx : x ∈ s.toks) (hk : x.id = w.dg k) (t : ℕ) {e : Ev} (he : Ends x e)
    (es : List (ℕ × Ev)) (now idle : ℕ) :
    ask sc w now idle (run g s ((t, e) :: es)) r = noCred r := by
  refine dead_no_cred hr fun y hy hid _ hl _ => ?_
  obtain ⟨x1, hx1, h1, -⟩ := row_stays g s (t, e) hx
  have h2 := ends_revokes g hn t hx he x1 hx1 h1
  have h3 := (login_time_never_moves g es (ids_step g hn (t, e)) hx1 hy (hid.trans (hk.symm.trans h1.symm))).2.2.2.2 h2
  rw [(live_iff.1 hl).1] at h3
  simp at h3

/-- Rule: "a person who ends their other sessions, or changes their password, from a page stays signed in there": the
one statement that ends the rows of user `a` in every family but the caller's leaves the caller's cookie the credential
it was, at every instant. The other cookies of `a`: `ended_session_next_call`. -/
theorem end_others_keeps_caller (g : Cfg) (s : St) (t a : ℕ) {w : World} {k : Token} {x : Tk}
    (hx : s.toks.find? (·.id == w.dg k) = some x) (now idle : ℕ) :
    store w now idle (step g s (t, .cascade fun y => y.user == a && y.fam != x.fam)) k = store w now idle s k := by
  have ht : (step g s (t, .cascade fun y => y.user == a && y.fam != x.fam)).toks =
      (revokeIf (fun y => y.user == a && y.fam != x.fam) s).toks := by unfold step; rw [post_toks, act_cascade]
  have hu : (step g s (t, .cascade fun y => y.user == a && y.fam != x.fam)).users = s.users := by
    unfold step; rw [post_users, act_cascade]; rfl
  unfold store
  rw [ht, hx]
  have : (revokeIf (fun y => y.user == a && y.fam != x.fam) s).toks.find? (·.id == w.dg k) = some x := by
    simp only [revokeIf, List.find?_map]
    have hf : ((·.id == w.dg k) ∘ fun y : Tk => if (y.user == a && y.fam != x.fam) = true then { y with revoked := true } else y) =
        (·.id == w.dg k) := by funext y; simp only [Function.comp_apply]; split_ifs <;> rfl
    rw [hf, hx]; simp
  rw [this]
  simp [rowClaim, hu]

/-! ### The login that replaces -/

/-- The rows of a page login of user `a`: the session of the request's cookie, family `f0`, ended, and a new browser row
`i` of the new family `f`: the two writes of one transaction that commits at `t`, as two events. -/
def pageLogin (t f0 a f i τ e : ℕ) : List (ℕ × Ev) := [(t, .revoke f0), (t, .login .browser a f i τ e)]

/-- Rule: "a login at a page replaces the session of the request, and gives a login of now": after it and ANY later
events, at every instant, the old cookie is no credential; and the new row, whatever used it, is the user's browser row
with the login time `t`, so it is `fresh` for an operation that asks a login of at most `m` seconds exactly while it is
live and `now ≤ t + m`. `hc`: the login commits (its user can act, its family is new). -/
theorem page_login_replaces (g : Cfg) {s : St} (hn : (s.toks.map (·.id)).Nodup) {sc : SConf} {w : World} {r : Req}
    {k : Token} (hr : PageReq sc r k) {x : Tk} (hx : x ∈ s.toks) (hk : x.id = w.dg k) {t a f i τ e : ℕ}
    (hc : loginOk g (step g s (t, .revoke x.fam)) a f τ = true) (hi : idFree s i = true) (es : List (ℕ × Ev))
    (now idle : ℕ) :
    ask sc w now idle (run g s (pageLogin t x.fam a f i τ e ++ es)) r = noCred r ∧
    (∃ y ∈ (run g s (pageLogin t x.fam a f i τ e ++ es)).toks, y.id = i) ∧
    ∀ y ∈ (run g s (pageLogin t x.fam a f i τ e ++ es)).toks, y.id = i →
      y.kind = .browser ∧ y.user = a ∧ y.auth = t ∧
        ∀ m u, fresh now m idle u y = (live now idle u y && decide (now ≤ t + m)) := by
  have hn1 := ids_step g hn (t, .revoke x.fam)
  have hids : ((step g s (t, .revoke x.fam)).toks.map (·.id)) = s.toks.map (·.id) := by
    unfold step; rw [post_toks]; exact revokeIf_ids _ _
  have hi1 : idFree (step g s (t, .revoke x.fam)) i = true := by
    have : ∀ q : St, idFree q i = !((q.toks.map (·.id)).any (· == i)) := by intro q; simp [idFree, List.any_map, Function.comp_def]
    rw [this, hids, ← this]; exact hi
  have hnew : newTok g t .browser a f i τ e ∈ (run g s (pageLogin t x.fam a f i τ e)).toks := by
    simp only [pageLogin, run, List.foldl_cons, List.foldl_nil]
    rw [step, post_toks]
    simp [act, hc, hi1]
  have hrun : run g s (pageLogin t x.fam a f i τ e ++ es) = run g (run g s (pageLogin t x.fam a f i τ e)) es := by
    simp [run, List.foldl_append]
  have hn2 := ids_run g (pageLogin t x.fam a f i τ e) hn
  refine ⟨ended_session_next_call g hn hr hx hk t (e := .revoke x.fam) rfl _ now idle, ?_, fun y hy hid => ?_⟩
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hnew
    obtain ⟨hlen, hlat⟩ := later_run g es (run g s (pageLogin t x.fam a f i τ e))
    rw [hrun]
    exact ⟨_, List.getElem_mem (lt_of_lt_of_le hj hlen), by rw [(hlat j hj _).1, hje]; rfl⟩
  · rw [hrun] at hy
    obtain ⟨h1, h2, h3, -⟩ := login_time_never_moves g es hn2 hnew hy hid
    exact ⟨h2, h3, h1, fun m u => by simp [fresh, show y.auth = t from h1]⟩

/-! ### The rows of `session`, asked at each login and each use -/

/-- The event may commit at `t`: a browser login is allowed at age 0, a touch at the age of its row's login. -/
def permits (w : World) (s : St) (t : ℕ) : Ev → Bool
  | .login .browser a _ i _ _ => w.tbl t ⟨some a, .person, some (w.am i), some 0⟩ == some true
  | .touch j => (s.toks.find? (·.id == j)).any fun x => w.tbl t (person w.am x t) == some true
  | _ => true

/-- A step whose browser logins and touches the table of `session` allowed; a refused one writes nothing. -/
def astep (g : Cfg) (w : World) (s : St) (te : ℕ × Ev) : St := if permits w s te.1 te.2 then step g s te else s

def arun (g : Cfg) (w : World) (s : St) (es : List (ℕ × Ev)) : St := es.foldl (astep g w) s

/-- A run that asks is a run: every law of a run holds for it. -/
theorem arun_is_run (g : Cfg) (w : World) : ∀ (es : List (ℕ × Ev)) (s : St), ∃ es', arun g w s es = run g s es' ∧ es' ⊆ es
  | [], s => ⟨[], rfl, by simp⟩
  | te :: es, s => by
    obtain ⟨es', h, hs⟩ := arun_is_run g w es (astep g w s te)
    unfold astep at h
    split_ifs at h with hp
    · exact ⟨te :: es', by simpa [arun, run, astep, hp] using h, List.cons_subset.2 ⟨by simp, fun _ hc => .tail _ (hs hc)⟩⟩
    · exact ⟨es', by simpa [arun, run, astep, hp] using h, fun _ hc => .tail _ (hs hc)⟩

/-- Every browser row was allowed by the table at its last use, with the age of its login then; no use is after `T`. -/
def AskInv (w : World) (T : ℕ) (s : St) : Prop :=
  (s.toks.map (·.id)).Nodup ∧ ∀ x ∈ s.toks, x.kind = .browser → w.tbl x.used (person w.am x x.used) = some true ∧ x.used ≤ T

theorem askInv_step {g : Cfg} {w : World} {T : ℕ} {s : St} (h : AskInv w T s) {te : ℕ × Ev} (hT : te.1 ≤ T) :
    AskInv w T (astep g w s te) := by
  unfold astep; split_ifs with hp
  swap
  · exact h
  refine ⟨ids_step g h.1 te, fun x' hx' hb => ?_⟩
  unfold step at hx'; rw [post_toks] at hx'
  rcases row_origin g s te.1 te.2 hx' with ⟨x, hx, b1, b2, b3, -, b5, hu | ⟨he, hu⟩⟩ | ⟨-, hf⟩
  · have := h.2 x hx (b2 ▸ hb)
    simpa [person, b1, b3, b5, hu] using this
  · rw [he, permits, Option.any_eq_true] at hp
    obtain ⟨y, hy, ha⟩ := hp
    have hid := List.find?_some hy
    simp only [beq_iff_eq] at hid
    obtain rfl := id_unique h.1 (find_mem hy) hx hid
    rw [hu]
    exact ⟨by simpa [person, b1, b3, b5] using ha, hT⟩
  · obtain ⟨f, τ, e', he, h1, h2⟩ := hf hb
    rw [he] at hp
    rw [h2]
    exact ⟨by simpa [permits, person, h1] using hp, hT⟩

theorem askInv_run {g : Cfg} {w : World} {T : ℕ} : ∀ (es : List (ℕ × Ev)) {s : St}, AskInv w T s → (∀ te ∈ es, te.1 ≤ T) →
    AskInv w T (arun g w s es)
  | [], _, h, _ => h
  | te :: es, _, h, hT => askInv_run es (askInv_step h (hT te (by simp))) fun x hx => hT x (List.mem_cons_of_mem _ hx)

/-- Rule: "a session that opens a page was allowed by the rows of `session`, as the person it is, with its own methods and
the age its login had, at an instant at most `gap` before the request": in every state reached from no row, by events none
of which is after the request. -/
theorem page_call_was_asked {g : Cfg} {w : World} (users : ℕ → U) (es : List (ℕ × Ev)) {sc : SConf} {now idle : ℕ}
    (hT : ∀ te ∈ es, te.1 ≤ now) {r : Req} {ctx : Ctx} {tg : Target} (hc : confOk sc = true)
    (hp : r.path ∉ sc.c.publicPaths) (hu : Pages.under sc.pre r.path = true) (ha : authValues r.p = [])
    (h : ask sc w now idle (arun g w ⟨users, [], []⟩ es) r = .reached ctx tg) :
    ∃ k x, sessionCookie sc r = some k ∧ x ∈ (arun g w ⟨users, [], []⟩ es).toks ∧ x.id = w.dg k ∧
      ctx.actor = w.name x.user ∧ ∃ t, t ≤ now ∧ now ≤ t + w.gap ∧ w.tbl t (person w.am x t) = some true := by
  obtain ⟨k, x, hk, hx, hid, hb, -, hq, -, hact, -⟩ := page_call_needs_live hc hp hu ha h
  have hinv := (askInv_run (g := g) (w := w) (T := now) es (s := ⟨users, [], []⟩) ⟨by simp, by simp⟩ hT).2 x hx hb
  refine ⟨k, x, hk, hx, hid, hact, ?_⟩
  simp only [asked, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  rcases hq with hq | hq
  · exact ⟨x.used, hinv.2, hq.le, hinv.1⟩
  · exact ⟨now, le_rfl, by omega, hq⟩

/-- Rule: "a session made before a table that refuses it is cut `gap` after that table is in force": if from `t0` on the
table allows no person with the methods `m`, at any age, then from `t0 + gap` on the cookie of a session with those
methods is no credential, whatever used it meanwhile. `touch_unasked_outlives` is an instance (`t0` 20, `gap` 3). -/
theorem table_cuts_page_session {g : Cfg} {w : World} (users : ℕ → U) (es : List (ℕ × Ev)) {sc : SConf} {now idle t0 : ℕ}
    (hT : ∀ te ∈ es, te.1 ≤ now) {r : Req} {k : Token} (hr : PageReq sc r k) {m : List Mfa.Amr} (hm : w.am (w.dg k) = m)
    (hcut : ∀ t, t0 ≤ t → ∀ u age, w.tbl t ⟨some u, .person, some m, some age⟩ ≠ some true) (hnow : t0 + w.gap ≤ now) :
    ask sc w now idle (arun g w ⟨users, [], []⟩ es) r = noCred r := by
  refine dead_no_cred hr fun x hx hid hb _ hq => ?_
  have hinv := (askInv_run (g := g) (w := w) (T := now) es (s := ⟨users, [], []⟩) ⟨by simp, by simp⟩ hT).2 x hx hb
  have hno : ∀ t, t0 ≤ t → w.tbl t (person w.am x t) ≠ some true := by
    intro t ht; rw [person, hid, hm]; exact hcut t ht _ _
  simp only [asked, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  rcases hq with hq | hq
  · exact hno _ (by omega) hinv.1
  · exact hno _ (by omega) hq

/-- What an ask gives: an answer of the table, or a failure. -/
inductive AskOut | answer (a : Option Bool) | failed
deriving DecidableEq

/-- The session verifier after an ask for the principal `p`; `through` is the control that lets a failure through. -/
def verdict (through : Bool) (p : Principal) : AskOut → Answer × Claim
  | .answer (some true) => (.accept p, ⟨.person, .browser⟩)
  | .answer _ => (.refuse, ⟨.person, .browser⟩)
  | .failed => (if through then .accept p else .fail, ⟨.person, .browser⟩)

/-- Rule: "a refusal of the rows and a table that decides nothing are not signed in: 303 for a page, 401 for a call; an ask
that could not be made is 503 for both, whatever the request; only an answer that allows opens the page". -/
theorem ask_told_apart {sc : SConf} {r : Req} {k : Token} (hr : PageReq sc r k) (v : V) {p : Principal}
    (hp : p.actor ≠ anonymous) (ha : audMatches p.audience (audienceFor sc.c r.path) = true) :
    let out := fun o => (handleS sc v (fun _ => verdict false p o) r).j
    (∃ ctx, out (.answer (some true)) = .reached ctx (.page (roOf r)) ∧ ctx.principal = some p) ∧
    out (.answer (some false)) = noCred r ∧ out (.answer none) = noCred r ∧ out .failed = .stopped 503 none := by
  have h : ∀ sv : V, (handleS sc v sv r).j = viaCookie sc.c sv r k := by
    intro sv
    simp [handleS, handleSWith, hr.priv, hr.under, pageJ, hr.noAuth, cookieJ, hr.cookie, hr.fetch]
  refine ⟨⟨into (r.path = "/mcp") p ⟨.person, .browser⟩, ?_, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp [h, viaCookie, verdict, admission, hp, ha]

/-! ### Witnesses and controls -/

/-- User 1 is Lan. The cookie `s1` names row 1 and `s2` row 2; both logins are by password. The rows of `session` allow
any person before 20 and want a second factor from 20 on. An ask holds for 3. -/
def w0 : World where
  name := fun u => if u = 1 then "lan" else "bob"
  api := "https://api.example.com"
  dg := fun k => if k = "s1".toList then 1 else if k = "s2".toList then 2 else 0
  am := fun _ => [.pwd]
  tbl := fun t p => if t < 20 then some true else some (decide (Mfa.Amr.mfa ∈ p.amr.getD []))
  gap := 3

def cookie (v : String) : String × String := ("Cookie", "__Host-z0_session=" ++ v)
def call (v : String) : Req := req "POST" "/app/api/orders" [cookie v, sameOrigin]
def page (v : String) : Req := req "GET" "/app/orders" [cookie v, crossSite, nav, doc]

/-- Lan's login at a page at 10: row 1, family 7. The idle limit is 5, the absolute one 100 (`g0`). -/
def lan10 : List (ℕ × Ev) := [(10, .login .browser 1 7 1 10 0)]

/-- Witness: the cookie of a page login opens the API and the pages as Lan, a person; not after the idle limit, the
absolute one, a sign-out, a disable, the end of the other sessions of another of her logins; a second login at 12 that
came with `s1` leaves `s2` alone in force, with the login time 12. The hypotheses of the laws hold here. -/
theorem page_login_witness :
    PageReq zc (call "s1") "s1".toList ∧ PageReq zc (page "s1") "s1".toList ∧
    ask zc w0 11 5 (arun g0 w0 s0 lan10) (call "s1") = .reached lanCtx (.page false) ∧
    ask zc w0 11 5 (arun g0 w0 s0 lan10) (page "s1") = .reached lanCtx (.page true) ∧
    ask zc w0 15 5 (arun g0 w0 s0 lan10) (call "s1") = .stopped 401 none ∧
    ask zc w0 15 5 (arun g0 w0 s0 lan10) (page "s1") = .login "/app/orders" ∧
    ask zc { w0 with gap := 999 } 110 999 (arun g0 w0 s0 lan10) (call "s1") = .stopped 401 none ∧
    ask zc w0 12 5 (arun g0 w0 s0 (lan10 ++ [(11, .revoke 7)])) (call "s1") = .stopped 401 none ∧
    ask zc w0 12 5 (arun g0 w0 s0 (lan10 ++ [(11, .mark 1 true)])) (page "s1") = .login "/app/orders" ∧
    loginOk g0 (step g0 (arun g0 w0 s0 lan10) (12, .revoke 7)) 1 8 12 = true ∧
    ask zc w0 13 5 (arun g0 w0 s0 (lan10 ++ pageLogin 12 7 1 8 2 12 0)) (call "s1") = .stopped 401 none ∧
    ask zc w0 13 5 (arun g0 w0 s0 (lan10 ++ pageLogin 12 7 1 8 2 12 0)) (call "s2") = .reached lanCtx (.page false) ∧
    (arun g0 w0 s0 (lan10 ++ pageLogin 12 7 1 8 2 12 0)).toks.map (·.auth) = [10, 12] := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Uses of Lan's session at every second instant from 12 on. -/
def uses : List (ℕ × Ev) := lan10 ++ [(12, .touch 1), (14, .touch 1), (16, .touch 1), (18, .touch 1), (20, .touch 1),
  (22, .touch 1), (24, .touch 1), (26, .touch 1)]

/-- Control: a use that asks nothing (`run`: the touch reads that the session is live and no more). The rows of
`session` want a second factor from 20 on; at 27 the password session still opens a page and the API, and so for as long
as somebody uses it; with the ask (`arun`) its last use is the one of 18 and it is cut at 23 at the latest, though it is
live then (within the idle limit). -/
theorem touch_unasked_outlives :
    ask zc w0 27 5 (run g0 s0 uses) (call "s1") = .reached lanCtx (.page false) ∧
    (arun g0 w0 s0 uses).toks.map (·.used) = [18] ∧
    ask zc w0 20 5 (arun g0 w0 s0 uses) (call "s1") = .reached lanCtx (.page false) ∧
    (arun g0 w0 s0 uses).toks.map (live 22 5 {}) = [true] ∧
    ask zc w0 22 5 (arun g0 w0 s0 uses) (call "s1") = .stopped 401 none := by decide

/-- Control: a verifier that lets a failed ask through (the failed touch of a session that was read live, logged and
passed) opens the page as Lan with no answer of the table at all. The hypotheses of `ask_told_apart` hold here. -/
theorem failed_ask_let_through_opens :
    (handleS zc v0 (fun _ => verdict true lan .failed) (call "s1")).j = .reached lanCtx (.page false) ∧
    (handleS zc v0 (fun _ => verdict false lan .failed) (call "s1")).j = .stopped 503 none ∧
    (handleS zc v0 (fun _ => verdict false lan .failed) (page "s1")).j = .stopped 503 none ∧
    lan.actor ≠ anonymous ∧ audMatches lan.audience (audienceFor zc.c (call "s1").path) = true := by decide

/-- Witness: two login forms sent with the same old cookie (two tabs) both make a session. The browser keeps the cookie of
the last answer; the other row stays live, held by nobody, until its idle limit. -/
theorem two_tabs_witness :
    let s := arun g0 w0 s0 (lan10 ++ pageLogin 12 7 1 8 2 12 0 ++ pageLogin 13 7 1 9 3 13 0)
    s.toks.map (live 14 5 (s.users 1)) = [false, true, true] ∧ s.toks.map (live 18 5 (s.users 1)) = [false, false, false] := by
  decide

/-- Control: ending the other sessions by the user alone (the caller's family not kept) signs the caller out of the page
they asked it from; kept, the cookie stays the credential it was and the other one ends. -/
theorem end_others_witness :
    let s := arun g0 w0 s0 (lan10 ++ [(11, .login .browser 1 8 2 11 0)])
    let kept := step g0 s (12, .cascade fun y => y.user == 1 && y.fam != 7)
    let all := step g0 s (12, .cascade fun y => y.user == 1)
    ask zc w0 12 5 kept (call "s1") = .reached lanCtx (.page false) ∧ ask zc w0 12 5 kept (call "s2") = .stopped 401 none ∧
    ask zc w0 12 5 all (call "s1") = .stopped 401 none := by decide

end Z0laws.PageLogin

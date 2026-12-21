import Mathlib.Tactic

/-!
# ScopeCheck: when z0 checks a token's scopes by itself

The rule: scopes are checked automatically; z0 `docs/policy.md` §"Scopes" (the rule replaces its "a key
with only `notes:read` can delete").

> z0 checks a token's scopes by itself whenever the token carries at least one scope name that z0 derives
> (`<plural>:<op>` or `:<action>`). Such a token was issued for this API, so `notes:read` must never delete. A token
> whose scopes are all protocol scopes (an outside IdP's `openid`, `profile`) is checked when its verifier sets
> `CheckScopes`: the oidc verifier sets it on every token except one issued to the app's login client (`OidcScope`), and that one is judged by the table alone.

Everything else stays: the check runs after the table and only when it allowed; no scope implies another; a protocol
scope (a name z0 does not derive) counts for nothing; the check only refuses and never grants; a request with no
Principal is not checked.

Model. A scope name is a value of any type `N` with decidable equality; `derived n` says z0 derives it: a name
`z0.Scopes(schema.All)` lists. That one list holds the names z0 derives (`<plural>:<op>`, `<plural>:<action>`, a read
row core declares) and the names a schema declares with its `Scopes()` method. A `Principal` carries its scope list and
`CheckScopes`; a request with no Principal is `none`.
For an operation `op` the table answers `tbl op` (the rows, a row reading `$request.scopes` included, are the table's
own and outside this model: it is held fixed) and `need op` lists the exact names the operation needs (one, or the
action's and `patch` for a PATCH that makes an action and edits a field outside its Input: `Scopes.needs`). `checked` is the trigger, decided in this ONE place; `judgeBy`
is the decision with a given trigger (the controls swap the trigger only); `answer` is z0's.

Laws.
* `derived_name_refuses` (a): a token carrying a derived name is refused any op whose exact names it lacks: never
  allowed, and `insufficient` naming what it lacks when the table allowed.
* `checked_exact`: a checked token the table allowed passes iff it holds every needed name by equality (no
  implication: Scopes' `exact_scope`).
* `uncatalogued_token_table_alone` (b): a token of protocol scopes only, without `CheckScopes`, gets the table's
  answer, for every op; `no_principal_unchecked`: so does a request with no Principal.
* `check_never_widens` (c): the ops allowed under the check are a subset of those the table allows, and a table's
  denial stays a denial (never turned into `insufficient`: the check runs only after an allow).
* `uncatalogued_name_keeps_checked` (d): adding an uncatalogued name anywhere in a token never changes whether it is
  checked; `uncatalogued_name_keeps_answer`: nor the answer of any op, when every needed name is derived.
* `migration_keeps_check` (the scope migration; restated on the issuer-flag route): (1) a token
  that carries `CheckScopes` (every token z0's issuer and key mint) stays checked under ANY change of the trigger set,
  and (2) a change from `old` to `new` keeps checked every token WITHOUT the flag that the old set checked iff `new`
  keeps every old name: that is the hole left open, kept for later. A flagless token is, for the oidc
  verifier, only its login client's token (`OidcScope`); a hand-written verifier's, a
  `WithClaims` mapper's, `z0.Do`/`As` and a module principal are flagless as before. `issued_token_always_checked`: a
  token with the flag, under any trigger set, passes an op the table allows iff it holds what the op needs now.
  `old_token_still_checked`: the condition of
  (2) met by `afterMigration cat old` (the catalogue's names and every name derived before); a reference, not the Go
  route (no retired-name list: compatibility code).
* `drop_name_moves_only_flagless`: a catalogue that drops names (an `Only` action that no client can reach leaves it)
  changes an answer only for a token without `CheckScopes` that holds a dropped name and no kept one, and only toward
  the table's answer (it widens): every other token is checked under both sets or under neither, and `checked_exact`
  holds under the new set as under the old. Such a token is the hole of `migration_keeps_check` (2), shown by
  `dropped_name_opens`: the oidc verifier's only flagless token is its login client's (`OidcScope`); a hand-written
  verifier's flagless token holding an unreachable action's name alone is that hole, kept for later.
Witness: `go_cases` (the Go test list, one conjunct each), `issued_cases`. Controls: `flag_only_breaks` (a trigger on
`CheckScopes` alone lets a `notes:read` token delete), `any_scope_breaks` (a trigger on any non-empty list refuses
every op to a login client's token that sends only `openid`), `dropped_name_opens` (a trigger read from the new
catalogue alone lets a flagless token holding only a dropped name delete; the split refuses an old `notes:read` token
a list).

What the Go must make true (the tests):
- [ ] the derived set is exactly `z0.Scopes(schema.All)`: the names the schemas derive and the names a schema declares
  (`Scopes() []string`), fixed at start (no option adds a name); `openid`, `profile` and any name outside
  it are protocol scopes;
- [ ] ONE function decides the trigger from `Principal.CheckScopes` and `Principal.Scopes` only (no verifier type,
  audience or token kind);
- [ ] the check runs after the table and only when it allowed: a denial is `403 forbidden`, a lack is
  `403 insufficient_scope` naming every missing name; names are compared by equality;
- [ ] a request with no Principal is not checked; a person's own login session (browser or login pair) carries no
  `Principal.Scopes` (Offboard's `princ`), so it is not checked;
- [ ] Go tests: `notes:read` cannot delete under a table that allows the person (403 `insufficient_scope`,
  `notes:delete`); `openid profile` alone without `CheckScopes` (a login client's token) is judged by the
  table (allowed by an allowing table, 403 `forbidden` by a denying one); `openid notes:read` is checked (delete
  refused, read allowed); `CheckScopes` with only protocol scopes
  refuses (`notes:read` named); a request with no token is not checked; a token with only a name a schema
  declares is checked; the old test of policy.md "a key with only `notes:read` can delete" is turned.
- [ ] the trigger's set is the catalogue's names (`z0.Scopes`, derived from Catalogue), with no list
  of retired names; z0's own issuer and key mint set `CheckScopes` on every token they mint, so a z0-issued token is
  always checked (`migration_keeps_check` (1)). Go tests: a z0-issued token holding only a name the schema no longer
  derives (`sessions:revoke`) is checked and refused a delete under an allowing table (`insufficient_scope`,
  `notes:delete`); a `notes:read` token is refused a list (`insufficient_scope`, `notes:list`) and still reads; a
  PATCH with an action and another edit names `notes:patch`; a z0-issued token holding only `openid` is refused every
  operation (a product consequence).
- [ ] the catalogue may drop a name nothing reaches (an `Only` action with no override route): every operation's
  need is unchanged, a request of that action is still refused before the check (the table, `check_never_widens`),
  and a handler's Do of it (`AsHandler`, no Principal) is not checked (`no_principal_unchecked`). A Do of
  `AsHandlerFor(h, p)` with a checked `p` outside an override route still needs the dropped name and gets the answer it
  got before (`drop_name_moves_only_flagless`). A flagless token whose only derived name is the dropped one moves
  to the table alone (it widens): the hole kept for later below. Test: a z0-issued token holding the dropped
  name alone is refused a delete under an allowing table (`issued_token_always_checked`);
- [ ] kept for later: a flagless token holding only a name a schema change dropped is judged by the table alone
  (`migration_keeps_check` (2)). For the oidc verifier that is only its login client's token (`OidcScope`: every
  other token of it carries `CheckScopes`); a hand-written verifier's or a `WithClaims` mapper's flagless token as
  before.

Not modelled: the table's rows (a row may read `$request.scopes`, checked or not), the Hook's own
`InsufficientScope` (ScopeRefusal), the cap of 32 names in one challenge (ScopeRefusal), visibility (a refused write
on a record the actor cannot get is a 404: ScopeRefusal).
-/

namespace Z0laws.ScopeCheck

/-- The scopes part of a `z0.Principal`. -/
structure Principal (N : Type) where
  scopes : List N
  checkScopes : Bool

/-- The decision: allowed, a denial (`403 forbidden`), or a lack of scopes (`403 insufficient_scope`, the names). -/
inductive Ans (N : Type)
  | allow
  | deny
  | insufficient (missing : List N)
  deriving DecidableEq, Repr

variable {N Op : Type} [DecidableEq N]

/-- **The trigger** (the ONE place): `CheckScopes`, or at least one name z0 derives. -/
def checked (derived : N → Bool) (p : Principal N) : Bool := p.checkScopes || p.scopes.any derived

/-- The needed names the token does not hold, by equality. -/
def missing (p : Principal N) (need : List N) : List N := need.filter (fun n => decide (n ∉ p.scopes))

/-- The scope check with a trigger: passes when not triggered, or when nothing needed is missing. -/
def passes (trig : Principal N → Bool) (p : Principal N) (need : List N) : Bool :=
  !trig p || (missing p need).isEmpty

/-- The decision with a given trigger: the table first; only an allow meets the check. -/
def judgeBy (trig : Principal N → Bool) (tbl : Op → Bool) (need : Op → List N) (pr : Option (Principal N))
    (op : Op) : Ans N :=
  if tbl op = true then
    match pr with
    | none => .allow
    | some p => if passes trig p (need op) then .allow else .insufficient (missing p (need op))
  else .deny

/-- z0's decision. -/
def answer (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (pr : Option (Principal N)) (op : Op) :
    Ans N :=
  judgeBy (checked derived) tbl need pr op

/-- The table's answer alone. -/
def tableAlone (tbl : Op → Bool) (op : Op) : Ans N := if tbl op = true then .allow else .deny

lemma missing_nil {p : Principal N} {need : List N} : missing p need = [] ↔ ∀ n ∈ need, n ∈ p.scopes := by
  simp [missing, List.filter_eq_nil_iff]

lemma passes_iff {trig : Principal N → Bool} {p : Principal N} {need : List N} :
    passes trig p need = true ↔ (trig p = true → ∀ n ∈ need, n ∈ p.scopes) := by
  rw [← missing_nil]
  cases h : trig p <;> simp [passes, h, List.isEmpty_iff]

omit [DecidableEq N] in
lemma checked_of_derived {derived : N → Bool} {p : Principal N} (hd : ∃ n ∈ p.scopes, derived n = true) :
    checked derived p = true := by
  obtain ⟨n, hn, hdn⟩ := hd
  simp only [checked, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨n, hn, hdn⟩

/-- **(a) derived_name_refuses.** A token carrying a derived name is refused any op whose exact names it lacks: never
allowed, and `insufficient` naming what it lacks when the table allowed. -/
theorem derived_name_refuses (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (p : Principal N) (op : Op)
    (hd : ∃ n ∈ p.scopes, derived n = true) (hl : ∃ n ∈ need op, n ∉ p.scopes) :
    answer derived tbl need (some p) op ≠ .allow ∧
    (tbl op = true → answer derived tbl need (some p) op = .insufficient (missing p (need op))) := by
  have hc := checked_of_derived hd
  have hp : passes (checked derived) p (need op) = false := by
    cases h : passes (checked derived) p (need op)
    · rfl
    · obtain ⟨n, hn, hnp⟩ := hl
      exact absurd ((passes_iff.1 h) hc n hn) hnp
  by_cases ht : tbl op = true
  · simp [answer, judgeBy, ht, hp]
  · simp [answer, judgeBy, ht]

/-- **checked_exact.** A checked token the table allowed passes iff it holds every needed name, by equality. -/
theorem checked_exact (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (p : Principal N) (op : Op)
    (hc : checked derived p = true) (ht : tbl op = true) :
    answer derived tbl need (some p) op = .allow ↔ ∀ n ∈ need op, n ∈ p.scopes := by
  have hi : passes (checked derived) p (need op) = true ↔ ∀ n ∈ need op, n ∈ p.scopes := by
    rw [passes_iff]
    simp [hc]
  rw [← hi]
  cases h : passes (checked derived) p (need op) <;> simp [answer, judgeBy, ht, h]

/-- **(b) uncatalogued_token_table_alone.** A token of protocol scopes only, without `CheckScopes`, is judged by the
table alone, for every op. -/
theorem uncatalogued_token_table_alone (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N)
    (p : Principal N) (hf : ∀ n ∈ p.scopes, derived n = false) (hcs : p.checkScopes = false) (op : Op) :
    answer derived tbl need (some p) op = tableAlone tbl op := by
  have hc : checked derived p = false := by
    simp only [checked, hcs, Bool.false_or, List.any_eq_false]
    intro n hn
    simp [hf n hn]
  have hp : passes (checked derived) p (need op) = true := by simp [passes, hc]
  by_cases ht : tbl op = true <;> simp [answer, judgeBy, tableAlone, ht, hp]

/-- **no_principal_unchecked.** A request with no Principal is judged by the table alone. -/
theorem no_principal_unchecked (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (op : Op) :
    answer derived tbl need none op = tableAlone tbl op := by
  by_cases ht : tbl op = true <;> simp [answer, judgeBy, tableAlone, ht]

/-- **(c) check_never_widens.** The ops allowed under the check are a subset of those the table allows, and a table's
denial stays a denial: the check only refuses, after an allow. -/
theorem check_never_widens (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N) (pr : Option (Principal N)) :
    {op | answer derived tbl need pr op = .allow} ⊆ {op | tableAlone tbl op = (.allow : Ans N)} ∧
    ∀ op, tbl op = false → answer derived tbl need pr op = .deny := by
  refine ⟨fun op h => ?_, fun op h => by simp [answer, judgeBy, h]⟩
  simp only [Set.mem_ofPred_eq] at h ⊢
  by_cases ht : tbl op = true
  · simp [tableAlone, ht]
  · simp [answer, judgeBy, ht] at h

omit [DecidableEq N] in
/-- **(d) uncatalogued_name_keeps_checked.** Adding an uncatalogued name anywhere in a token never changes whether it is
checked. -/
theorem uncatalogued_name_keeps_checked (derived : N → Bool) (p : Principal N) (l₁ l₂ : List N) (n : N)
    (hn : derived n = false) (hp : p.scopes = l₁ ++ l₂) :
    checked derived { p with scopes := l₁ ++ n :: l₂ } = checked derived p := by
  simp [checked, hp, List.any_append, hn]

/-- **uncatalogued_name_keeps_answer.** When every needed name is derived, adding an uncatalogued name changes the
answer of no op (the table held fixed). -/
theorem uncatalogued_name_keeps_answer (derived : N → Bool) (tbl : Op → Bool) (need : Op → List N)
    (p : Principal N) (l₁ l₂ : List N) (n : N) (hn : derived n = false) (hp : p.scopes = l₁ ++ l₂)
    (hneed : ∀ op, ∀ m ∈ need op, derived m = true) (op : Op) :
    answer derived tbl need (some { p with scopes := l₁ ++ n :: l₂ }) op = answer derived tbl need (some p) op := by
  have hm : missing { p with scopes := l₁ ++ n :: l₂ } (need op) = missing p (need op) := by
    unfold missing
    apply List.filter_congr
    intro m hm
    have hmn : m ≠ n := by
      rintro rfl
      rw [hneed op m hm] at hn
      cases hn
    simp [hp, hmn]
  have hc := uncatalogued_name_keeps_checked derived p l₁ l₂ n hn hp
  have hpa : passes (checked derived) { p with scopes := l₁ ++ n :: l₂ } (need op) =
      passes (checked derived) p (need op) := by
    unfold passes
    rw [hm, hc]
  simp only [answer, judgeBy, hpa, hm]

/-! ## A migration of the scope names -/

omit [DecidableEq N] in
/-- **migration_keeps_check** (restated on the issuer-flag route). (1) A token that carries
`CheckScopes` (every token z0's issuer and key mint) is checked under every trigger set, before and after any
migration. (2) For tokens without the flag (for the oidc verifier only its login client's, `OidcScope`), a change
of the trigger set from `old` to `new` keeps checked every one that was checked before iff `new` keeps every name of
`old`: a dropped name turns the check off for such a token that holds it and no other derived name (it is
then judged by the table alone,
`uncatalogued_token_table_alone`). -/
theorem migration_keeps_check (old new : N → Bool) :
    (∀ p : Principal N, p.checkScopes = true → checked old p = true ∧ checked new p = true) ∧
    ((∀ p : Principal N, p.checkScopes = false → checked old p = true → checked new p = true) ↔
      ∀ n, old n = true → new n = true) := by
  refine ⟨fun p hf => by simp [checked, hf], ⟨fun h n hn => ?_, fun h p _ hp => ?_⟩⟩
  · simpa [checked] using h ⟨[n], false⟩ rfl (by simp [checked, hn])
  · simp only [checked, Bool.or_eq_true, List.any_eq_true] at hp ⊢
    rcases hp with hp | ⟨n, hn, hd⟩
    · exact Or.inl hp
    · exact Or.inr ⟨n, hn, h n hd⟩

/-- **issued_token_always_checked**. A token that carries `CheckScopes` (z0-issued), under any trigger
set `trig` (any migration of the catalogue, any name dropped), passes an op the table allows iff it holds every name
the op needs now: it is never judged by the table alone. -/
theorem issued_token_always_checked (trig : N → Bool) (tbl : Op → Bool) (need : Op → List N) (p : Principal N)
    (op : Op) (hf : p.checkScopes = true) (ht : tbl op = true) :
    answer trig tbl need (some p) op = .allow ↔ ∀ n ∈ need op, n ∈ p.scopes :=
  checked_exact trig tbl need p op ((migration_keeps_check trig trig).1 p hf).1 ht

/-- The trigger set after a migration: the names Catalogue derives now (`cat`), and every name z0 derived before
(`retired`), kept as names that turn the check on and that no operation needs. -/
def afterMigration (cat retired : N → Bool) : N → Bool := fun n => cat n || retired n

/-- **old_token_still_checked** (the condition of `migration_keeps_check` (2) met; a reference, not the Go route). With the trigger set `afterMigration cat old`, a token checked before the migration is checked after it,
flag or not, and under a table that allows an op it passes iff it holds every name the op needs now. -/
theorem old_token_still_checked (old cat : N → Bool) (tbl : Op → Bool) (need : Op → List N) (p : Principal N)
    (op : Op) (hc : checked old p = true) (ht : tbl op = true) :
    checked (afterMigration cat old) p = true ∧
      (answer (afterMigration cat old) tbl need (some p) op = .allow ↔ ∀ n ∈ need op, n ∈ p.scopes) := by
  have hc' : checked (afterMigration cat old) p = true := by
    cases hf : p.checkScopes
    · exact (migration_keeps_check old (afterMigration cat old)).2.2 (fun n hn => by simp [afterMigration, hn]) p hf hc
    · exact ((migration_keeps_check old (afterMigration cat old)).1 p hf).2
  exact ⟨hc', checked_exact _ tbl need p op hc' ht⟩

/-- **drop_name_moves_only_flagless.** A catalogue that drops names (`new` keeps a part of `old`; an action no client
can reach leaves it) changes the answer of a request only for a token without `CheckScopes` that holds an old name and
no new one: every other token is checked under both sets or under neither, and gets one answer. The change goes one
way: such a token was checked and is judged by the table alone, so it can only widen (a lack of scopes becomes what the
table allows). -/
theorem drop_name_moves_only_flagless (old new : N → Bool) (hsub : ∀ n, new n = true → old n = true)
    (tbl : Op → Bool) (need : Op → List N) (p : Principal N) (op : Op)
    (hne : answer new tbl need (some p) op ≠ answer old tbl need (some p) op) :
    p.checkScopes = false ∧ (∃ n ∈ p.scopes, old n = true) ∧ ∀ n ∈ p.scopes, new n = false := by
  have hcne : checked new p ≠ checked old p := by
    intro he; apply hne; simp only [answer, judgeBy, passes, he]; rfl
  have mono : checked new p = true → checked old p = true := by
    simp only [checked, Bool.or_eq_true, List.any_eq_true]
    rintro (h | ⟨n, hn, hd⟩)
    · exact .inl h
    · exact .inr ⟨n, hn, hsub n hd⟩
  have hold : checked old p = true := by
    by_contra h
    rw [Bool.not_eq_true] at h
    have hn : checked new p = false := by
      cases hn : checked new p
      · rfl
      · exact absurd (mono hn) (by simp [h])
    exact hcne (hn.trans h.symm)
  have hnew : checked new p = false := by
    cases h : checked new p
    · rfl
    · exact absurd (h.trans hold.symm) hcne
  simp only [checked, Bool.or_eq_false_iff, List.any_eq_false] at hnew
  refine ⟨hnew.1, ?_, fun n hn => by simpa using hnew.2 n hn⟩
  simpa [checked, hnew.1, List.any_eq_true] using hold

/-! ## The Go test list as witnesses, and the controls (the `notes` resource with the action `publish`) -/

/-- Scope names: what `z0.Scopes` derives for `notes`, one a schema declares (`billing:audit`),
and two of an outside IdP. -/
inductive Nm
  | notesRead | notesList | notesCreate | notesUpdate | notesPatch | notesDelete | notesRestore | notesPublish
  | billingAudit
  /-- A name z0 derived before a migration and no operation names after it (the audit's `sessions:*`). -/
  | sessionsRevoke
  | openid | profile
  deriving DecidableEq, Repr

def derivedN : Nm → Bool
  | .openid | .profile => false
  | _ => true

inductive NOp
  | read | list | create | update | patch | delete | restore | publish
  /-- A PATCH that makes the `publish` edge and edits another field (G2: the plain `patch` is asked with it). -/
  | publishEdit
  deriving DecidableEq, Repr

def needN : NOp → List Nm
  | .read => [.notesRead]
  | .list => [.notesList]
  | .create => [.notesCreate]
  | .update => [.notesUpdate]
  | .patch => [.notesPatch]
  | .delete => [.notesDelete]
  | .restore => [.notesRestore]
  | .publish => [.notesPublish]
  | .publishEdit => [.notesPublish, .notesPatch]

/-- A table that allows the person every op, and one that allows none. -/
def allowAll : NOp → Bool := fun _ => true
def denyAll : NOp → Bool := fun _ => false

def tok (l : List Nm) (cs : Bool := false) : Principal Nm := ⟨l, cs⟩

/-- Witness (the Go test list, each conjunct one test; non-vacuity of (a), (b), (d) and `checked_exact`):
1. `notes:read` cannot delete under a table that allows the person (`insufficient`, `notes:delete`), and reads;
   under a denying table its delete is a plain denial;
2. `openid profile` alone without `CheckScopes` (a login client's token) is judged by the table: allowed by
   `allowAll`, denied by `denyAll`;
3. `openid notes:read` is checked: delete refused, read allowed;
4. `CheckScopes` with only protocol scopes refuses (`notes:read` named);
5. a request with no token is not checked;
6. a token with only `billing:audit`, a name a schema declares, is checked;
7. one challenge names every missing name: `notes:publish` alone and a PATCH with another edit lacks `notes:patch`
   (G2: the plain `patch`, no longer `update`); holding both, it passes. -/
theorem go_cases :
    answer derivedN allowAll needN (some (tok [.notesRead])) .delete = .insufficient [.notesDelete] ∧
      answer derivedN allowAll needN (some (tok [.notesRead])) .read = .allow ∧
      answer derivedN denyAll needN (some (tok [.notesRead])) .delete = .deny ∧
    answer derivedN allowAll needN (some (tok [.openid, .profile])) .delete = .allow ∧
      answer derivedN denyAll needN (some (tok [.openid, .profile])) .read = .deny ∧
    checked derivedN (tok [.openid, .notesRead]) = true ∧
      answer derivedN allowAll needN (some (tok [.openid, .notesRead])) .delete = .insufficient [.notesDelete] ∧
      answer derivedN allowAll needN (some (tok [.openid, .notesRead])) .read = .allow ∧
    answer derivedN allowAll needN (some (tok [.openid] true)) .read = .insufficient [.notesRead] ∧
    answer derivedN allowAll needN none .delete = .allow ∧
    answer derivedN allowAll needN (some (tok [.billingAudit])) .read = .insufficient [.notesRead] ∧
    answer derivedN allowAll needN (some (tok [.notesPublish])) .publish = .allow ∧
      answer derivedN allowAll needN (some (tok [.notesPublish])) .publishEdit = .insufficient [.notesPatch] ∧
      answer derivedN allowAll needN (some (tok [.notesRead])) .publishEdit =
        .insufficient [.notesPublish, .notesPatch] ∧
      answer derivedN allowAll needN (some (tok [.notesPublish, .notesPatch])) .publishEdit = .allow := by
  decide

/-- Control (the old trigger): "checked only when `CheckScopes` is set" lets a `notes:read` token delete under a
table that allows the person; z0 refuses it. -/
theorem flag_only_breaks :
    judgeBy (fun p : Principal Nm => p.checkScopes) allowAll needN (some (tok [.notesRead])) .delete = .allow ∧
    answer derivedN allowAll needN (some (tok [.notesRead])) .delete = .insufficient [.notesDelete] := by
  decide

/-- Control (a trigger on any non-empty list): it refuses every op to a login client's token (`OidcScope`) that
sends only `openid`, under a table that allows the person; z0 allows every one (the table alone). -/
theorem any_scope_breaks :
    ∀ op, judgeBy (fun p : Principal Nm => p.checkScopes || !p.scopes.isEmpty) allowAll needN
        (some (tok [.openid])) op ≠ .allow ∧
      answer derivedN allowAll needN (some (tok [.openid])) op = .allow := by
  intro op
  cases op <;> decide

/-- The trigger set after a migration that drops `sessions:revoke` (a name of no operation), read from the catalogue
alone. -/
def catNew : Nm → Bool
  | .openid | .profile | .sessionsRevoke => false
  | _ => true

/-- The needs before G2: `list` asked `read`, `patch` asked `update`. -/
def needOld : NOp → List Nm
  | .list => [.notesRead]
  | .patch => [.notesUpdate]
  | .publishEdit => [.notesPublish, .notesUpdate]
  | op => needN op

/-- Control (the scope migration): "a trigger read from the new catalogue alone turns the check off for a token
issued before the migration". A token holding only `sessions:revoke` was checked and refused a delete; with the
trigger set `catNew` it deletes under a table that allows the person (the table alone); with `afterMigration catNew
derivedN` it is still refused. Non-vacuity of `old_token_still_checked`: a `notes:read` token that listed under the old
needs is refused a list after the split (`notes:list` named) and still reads. -/
theorem dropped_name_opens :
    answer derivedN allowAll needN (some (tok [.sessionsRevoke])) .delete = .insufficient [.notesDelete] ∧
    answer catNew allowAll needN (some (tok [.sessionsRevoke])) .delete = .allow ∧
    answer (afterMigration catNew derivedN) allowAll needN (some (tok [.sessionsRevoke])) .delete =
      .insufficient [.notesDelete] ∧
    answer derivedN allowAll needOld (some (tok [.notesRead])) .list = .allow ∧
    answer (afterMigration catNew derivedN) allowAll needN (some (tok [.notesRead])) .list =
      .insufficient [.notesList] ∧
    answer (afterMigration catNew derivedN) allowAll needN (some (tok [.notesRead])) .read = .allow := by
  decide

/-- Witness of `drop_name_moves_only_flagless`: its hypotheses hold (`catNew` keeps a part of `derivedN`, and a
flagless token holding only the dropped `sessions:revoke` gets another answer), and its conclusion is met by that token;
a z0-issued one (`CheckScopes`) gets one answer under both sets. -/
theorem drop_witness :
    (∀ n, catNew n = true → derivedN n = true) ∧
    answer catNew allowAll needN (some (tok [.sessionsRevoke])) .delete ≠
      answer derivedN allowAll needN (some (tok [.sessionsRevoke])) .delete ∧
    answer catNew allowAll needN (some (tok [.sessionsRevoke] true)) .delete =
      answer derivedN allowAll needN (some (tok [.sessionsRevoke] true)) .delete := by
  refine ⟨fun n => ?_, by decide, by decide⟩
  cases n <;> decide

/-- Witness of `migration_keeps_check` (1) and `issued_token_always_checked` (the issuer-flag route, the Go tests): under the
new catalogue's trigger set alone (`catNew`, no retired-name list), a z0-issued token (`CheckScopes`) holding only the
dropped `sessions:revoke` is refused a delete (`notes:delete` named) where the same token without the flag deletes
(the hole kept for later); a z0-issued token holding only `openid` is refused every op (the product consequence). -/
theorem issued_cases :
    answer catNew allowAll needN (some (tok [.sessionsRevoke] true)) .delete = .insufficient [.notesDelete] ∧
    answer catNew allowAll needN (some (tok [.sessionsRevoke])) .delete = .allow ∧
    ∀ op, answer catNew allowAll needN (some (tok [.openid] true)) op ≠ .allow := by
  refine ⟨by decide, by decide, fun op => ?_⟩
  cases op <;> decide

end Z0laws.ScopeCheck

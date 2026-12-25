import Z0laws.Scopes

/-!
# Grants: one value, one intersection, checked at every use (round table 22)

Authority is one value (a condition on records, per operation) and has one operation, the intersection (the meet).
Every derivation, a key, a delegation, an agent, an approval for a period, is the intersection of what the issuer
holds and what was asked, checked when issued AND at every use, with no root exception (docs/round-table-22/
synthesis.md, "What all five agree on" 2; v1.md finding 1; threats.md finding 2; algebra.md sections 2, 3, 8).

Model. A grant row (`Row`) has a subject, its operations, its condition on records, a window `[start, stop)`, an
optional parent grant, a status (`pending` is a request, `granted`, `ended`) and a version. A store is the list of
rows, a grant's id is its index. `opOk rd` is the grant model's "any operation granted implies read" (`rd` is the
read operation; the witnesses use `Scopes.Verb`, `.read` and `.move "approve"`): a rule of THIS model of grants
(round table 22), not of z0's scope check, which is the exact name since story 15.7 (`Scopes.exact_scope`). `own t row` is the row's own part at instant `t`:
granted, inside its window, the operation and the condition. `effF n s t g` is the effective authority of grant `g`
at instant `t`: its own part AND its parent's effective authority, evaluated in the store as it is at the request,
through at most `n` links (z0 caps the delegation depth: a deeper chain gives nothing, which only narrows; ids are UUID v4, so
a parent's id says nothing of its age, and a cycle of links gives nothing because the cap ends it). A grant with no parent is a root:
the app's bootstrap constant, never made by `issue`. `holdsOver ids a` is what actor `a` holds through the grants
`ids` (the rows the Rule read): the OR of their effective authorities. `allow` is the decision of a request: the
token's scope for the operation AND every ceiling of that operation AND some grant (algebra.md section 1).

Laws.
* `derive_le` (`attenuation_never_widens`): in every store, at every instant, a grant with a parent gives only
  what it asked (its own part) and only what its parent gives at that instant, hence only what the parent's subject
  holds then; at issue, `issue` refuses unless the parent is the issuer's own grant, granted and live at the instant,
  and the child asks no operation the parent lacks and ends no later; it never makes a root. The first part is the
  law (it holds in any store, so a parent narrowed, moved or revoked after the issue narrows the child at once);
  the issue check is the error message (algebra.md section 2).
* `effective_le_parent` with `delegated_le_parent_now`: the effective value is its own intersected with its
  parent's, evaluated at the request instant, by equation (`eff_succ`); so a delegate's authority, now, is within
  the delegator's, now.
* `ends_with_parent`: a child gives something at `t` only while its parent is granted and inside its window at `t`;
  revoking a grant (status `ended`) ends every descendant at once, through any chain.
* `ceiling_only_narrows`: a ceiling on operation `o` narrows `o` and leaves every other operation, the implied read
  included, exactly as it was (a ceiling matches ITS OWN operation only). It holds by construction (`ceil` filters
  the ceilings by their operation); it is kept because `ceiling_leaks_into_read` shows the construction is the
  ruling: the obvious alternative, a ceiling following the implied read, fails.
* `scope_monotone`: reading more grant rows never gives less; a truncated read (the Reader's 200 rows) gives a
  subset of the full read. It rests on grants being positive (an OR) and on ceilings being code, never rows.
* `approve_yields_preview`: an approval bound to the versions of the rows the preview read (the request row and the
  approver's chain) creates exactly the grant that was previewed, whatever was written in between; an approval
  whose rows moved is refused. `Reach` is any sequence of writes, each bumping the version of the row it writes, and
  of appends.

Controls: `root_issue_widens` (v1's root branch: a holder of `grant.create` with no approve grants approve),
`copy_outlives_parent` (the child copied at mint: after the parent narrows, the child still approves the record the
parent no longer may; the threats seat's counter-model, and `Tokens.Bounded` with a mutable grant),
`copy_outlives_end` (a copied child with no end outlives a parent that ended), `ceiling_leaks_into_read` (a ceiling
on `approve` matched through the implied read hides the record from the requester it approved: the prototype's
finding), `deny_rows_open_when_cut` (a deny row past the read limit: the truncated read allows what the full one
refuses), `unbound_approval_differs` (an approval not bound to the approver's row: the approver's grant narrowed
after the preview, and the effect differs from it), `preview_without_parent_shows_more` (a preview that forgets the
approver's grant as the parent shows more than the approval gives). Non-vacuity: `delegate_approves`,
`issue_ok_witness`, `bound_approval_witness`, `approval_under_newer_grant`.

What these laws do NOT say: anything about the decision before or after the request instant (the instant is
`Request.At`, one per request, the same across retries: fit.md 3d); that a revocation reaches a request already
past its check (a user disabled mid-request still commits: a documentation line, threats.md section 7); anything
about NOT or deny rows (positive only: `Compile`); anything about groups, eligibility, exceptions, break-glass or
budgets (out, synthesis.md 5); who may revoke or approve (the approve move's Rule: `Approval`; `approve` here does not check that the approver holds `pid`); that the issue check at mint matches the use check (it is stricter
only on operations and the end; the condition is not compared, the use check intersects it); that `allow` is
z0's Go (the Go returns a filter, `Compile` pins its SQL); that the store has no cycle (a cycle gives nothing: the
depth cap ends it).

The world the Go must make true: `parent`, `subject` and `ops` of a grant row are Immutable; the effective value
is evaluated at every request from the rows as they are then, never copied into a key or a token; the grants read
by a Rule are only `granted` rows; ceilings are code ANDed into every Policy, never rows; the depth of a chain is
capped; every write of a grant row bumps its version (the approval sets it to the old one plus one) and an approval
carries the versions it previewed; only the bootstrap writes a grant with no parent (every other grant is made by
`issue` or an approval, both of which set a parent).
-/

namespace Z0laws.Grants

abbrev Time := Nat
abbrev Actor := Nat

inductive Status
  | pending | granted | ended
deriving DecidableEq

structure Row (Op R : Type) where
  subject : Actor
  ops : List Op
  cond : R → Bool
  start : Time
  stop : Time
  parent : Option Nat
  status : Status
  ver : Nat

abbrev Store (Op R : Type) := List (Row Op R)

variable {Op R : Type} [DecidableEq Op] (rd : Op)

/-- "Any scope implies read". -/
def opOk (op : Op) (ops : List Op) : Bool := decide (op ∈ ops) || (decide (op = rd) && !ops.isEmpty)

/-- The row's own part at instant `t`. -/
def own (t : Time) (row : Row Op R) (op : Op) (r : R) : Bool :=
  decide (row.status = .granted) && decide (row.start ≤ t) && decide (t < row.stop) && opOk rd op row.ops &&
    row.cond r

/-- The effective authority of grant `g` at instant `t`, through at most `n` links. -/
def effF : Nat → Store Op R → Time → Nat → Op → R → Bool
  | 0, _, _, _ => fun _ _ => false
  | n + 1, s, t, g => match s[g]? with
    | none => fun _ _ => false
    | some row => fun op r => own rd t row op r && match row.parent with
      | none => true
      | some p => effF n s t p op r

/-- What actor `a` holds through the grant rows `ids`. -/
def holdsOver (n : Nat) (s : Store Op R) (t : Time) (a : Actor) (ids : List Nat) (op : Op) (r : R) : Bool :=
  ids.any fun g => decide ((s[g]?.map Row.subject) = some a) && effF rd n s t g op r

/-- A ceiling: an operation and the condition it imposes on that operation. -/
def ceil (cs : List (Op × (R → Bool))) (op : Op) (r : R) : Bool := cs.all fun c => !decide (c.1 = op) || c.2 r

/-- The decision: the token's scope AND every ceiling of the operation AND some grant. -/
def allow (n : Nat) (s : Store Op R) (t : Time) (tok : Op → Bool) (cs : List (Op × (R → Bool))) (a : Actor)
    (ids : List Nat) (op : Op) (r : R) : Bool :=
  tok op && ceil cs op r && holdsOver rd n s t a ids op r

/-- The issue of a child of grant `pid` by `issuer` at `t`: checked, appended with `pid` as parent. -/
def issue (s : Store Op R) (t : Time) (issuer : Actor) (pid : Nat) (child : Row Op R) : Option (Store Op R) :=
  match s[pid]? with
  | none => none
  | some p =>
    if p.subject = issuer ∧ p.status = .granted ∧ p.start ≤ t ∧ t < p.stop ∧ (∀ o ∈ child.ops, o ∈ p.ops) ∧
        child.stop ≤ p.stop then
      some (s ++ [{ child with parent := some pid, status := .granted }])
    else none

theorem effF_succ (n : Nat) (s : Store Op R) (t : Time) (g : Nat) (row : Row Op R) (h : s[g]? = some row)
    (op : Op) (r : R) : effF rd (n + 1) s t g op r = (own rd t row op r && match row.parent with
      | none => true
      | some p => effF rd n s t p op r) := by
  simp [effF, h]

/-- More links never give less. -/
theorem effF_mono (n : Nat) (s : Store Op R) (t : Time) (g : Nat) (op : Op) (r : R) :
    effF rd n s t g op r = true → effF rd (n + 1) s t g op r = true := by
  induction n generalizing g with
  | zero => simp [effF]
  | succ n ih =>
    intro h
    cases hg : s[g]? with
    | none => simp [effF, hg] at h
    | some row =>
      rw [effF_succ rd _ s t g row hg] at h ⊢
      cases hp : row.parent with
      | none => simpa [hp] using h
      | some p =>
        simp only [hp, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih p h.2⟩

/-- Rule: "a grant's effective value is its own intersected with its parent's, evaluated at the request instant":
the equation, and its consequence that a child gives only what its parent gives, now. -/
theorem effective_le_parent (n : Nat) (s : Store Op R) (t : Time) (g p : Nat) (row : Row Op R)
    (hg : s[g]? = some row) (hp : row.parent = some p) (op : Op) (r : R) :
    (effF rd (n + 1) s t g op r = (own rd t row op r && effF rd n s t p op r)) ∧
    (effF rd (n + 1) s t g op r = true → own rd t row op r = true ∧ effF rd (n + 1) s t p op r = true) := by
  have he := effF_succ rd n s t g row hg op r
  simp only [hp] at he
  refine ⟨he, fun h => ?_⟩
  rw [he] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, effF_mono rd n s t p op r h.2⟩

/-- Rule: "a delegate's authority, now, is within the delegator's, now": what `a` holds through a child of the
grant `p` of `b` is held by `b` through `p`, in the same store at the same instant. -/
theorem delegated_le_parent_now (n : Nat) (s : Store Op R) (t : Time) (g p : Nat) (row prow : Row Op R)
    (b : Actor) (hg : s[g]? = some row) (hp : row.parent = some p) (hpr : s[p]? = some prow)
    (hb : prow.subject = b) (op : Op) (r : R) :
    effF rd (n + 1) s t g op r = true → holdsOver rd (n + 1) s t b [p] op r = true := by
  intro h
  have := ((effective_le_parent rd n s t g p row hg hp op r).2 h).2
  simp [holdsOver, hpr, hb, this]

/-- Rule: "every derivation is the intersection of what the issuer holds and what was asked, checked at issue AND
at every use; no root exception". Use: in ANY store (after any narrowing, move or revocation of the parent) and at
ANY instant, a child of the issuer's grant `pid` gives only its own part and only what the issuer holds through
`pid` then. Issue: `issue` refuses unless `pid` is the issuer's, granted and live at the instant, and covers the
asked operations and end; what it makes has `pid` as parent (never a root). -/
theorem derive_le (n : Nat) :
    (∀ (s : Store Op R) (t : Time) (g pid : Nat) (row prow : Row Op R) (issuer : Actor),
      s[g]? = some row → row.parent = some pid → s[pid]? = some prow → prow.subject = issuer →
      ∀ op r, effF rd (n + 1) s t g op r = true →
        own rd t row op r = true ∧ holdsOver rd (n + 1) s t issuer [pid] op r = true) ∧
    (∀ (s s' : Store Op R) (t : Time) (issuer : Actor) (pid : Nat) (child : Row Op R),
      issue s t issuer pid child = some s' →
      ∃ p, s[pid]? = some p ∧ p.subject = issuer ∧ p.status = .granted ∧ p.start ≤ t ∧ t < p.stop ∧
        (∀ o ∈ child.ops, o ∈ p.ops) ∧ child.stop ≤ p.stop ∧ pid < s.length ∧
        s'[s.length]? = some { child with parent := some pid, status := .granted }) := by
  refine ⟨fun s t g pid row prow issuer hg hp hpr hb op r h =>
    ⟨((effective_le_parent rd n s t g pid row hg hp op r).2 h).1,
      delegated_le_parent_now rd n s t g pid row prow issuer hg hp hpr hb op r h⟩, ?_⟩
  intro s s' t issuer pid child h
  unfold issue at h
  cases hp : s[pid]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      cases h
      refine ⟨p, rfl, h1, h2, h3, h4, h5, h6, ?_, by simp⟩
      exact (List.getElem?_eq_some_iff.1 hp).1
    · cases h

/-- A grant `g` descends from `p`: `p` is its parent, or the parent of one of its ancestors. -/
inductive Desc (s : Store Op R) : Nat → Nat → Prop
  | child {g p : Nat} {row : Row Op R} : s[g]? = some row → row.parent = some p → Desc s g p
  | step {g q p : Nat} {row : Row Op R} : s[g]? = some row → row.parent = some q → Desc s q p → Desc s g p

/-- The revocation of grant `p`. -/
def revoke (s : Store Op R) (p : Nat) : Store Op R :=
  match s[p]? with
  | none => s
  | some row => s.set p { row with status := .ended }

theorem revoked_gives_nothing (s : Store Op R) (p : Nat) (n : Nat) (t : Time) (op : Op) (r : R)
    (hp : p < s.length) : effF rd n (revoke s p) t p op r = false := by
  cases n with
  | zero => simp [effF]
  | succ n =>
    have hs : (revoke s p)[p]? = some { s[p] with status := .ended } := by
      simp [revoke, hp]
    rw [effF_succ rd n _ t p _ hs]
    simp [own]

/-- Rule: "a child ends no later than its parent; revoking a parent ends every child at once": a child gives
something at `t` only while its parent is granted and inside its window at `t`; after `revoke s p`, every
descendant of `p` gives nothing, at every instant, through any chain. -/
theorem ends_with_parent (n : Nat) :
    (∀ (s : Store Op R) (t : Time) (g p : Nat) (row prow : Row Op R), s[g]? = some row →
      row.parent = some p → s[p]? = some prow → ∀ op r, effF rd (n + 2) s t g op r = true →
        prow.status = .granted ∧ prow.start ≤ t ∧ t < prow.stop) ∧
    (∀ (s : Store Op R) (p : Nat), p < s.length → ∀ g, Desc (revoke s p) g p →
      ∀ m t op r, effF rd m (revoke s p) t g op r = false) := by
  refine ⟨fun s t g p row prow hg hp hpr op r h => ?_, fun s p hpl g hd => ?_⟩
  · have h2 := ((effective_le_parent rd (n + 1) s t g p row hg hp op r).2 h).2
    rw [effF_succ rd _ s t p prow hpr] at h2
    simp only [own, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1.1.1, h2.1.1.1.1.2, h2.1.1.1.2⟩
  · have key : ∀ g q, Desc (revoke s p) g q → q = p → ∀ m t op r, effF rd m (revoke s p) t g op r = false := by
      intro g q hd
      induction hd with
      | @child g' q' row' hg hq =>
        intro hqp m t op r
        subst hqp
        cases m with
        | zero => simp [effF]
        | succ m =>
          rw [effF_succ rd m _ t g' row' hg]
          simp [hq, revoked_gives_nothing rd s q' m t op r hpl]
      | @step g' q' p' row' hg hq _ ih =>
        intro hqp m t op r
        cases m with
        | zero => simp [effF]
        | succ m =>
          rw [effF_succ rd m _ t g' row' hg]
          simp [hq, ih hqp m t op r]
    exact key g p hd rfl

/-- Rule: "a ceiling matches its own operation only": a ceiling on `o` narrows `o` and leaves every other
operation (the implied read included) exactly as it was. -/
theorem ceiling_only_narrows (n : Nat) (s : Store Op R) (t : Time) (tok : Op → Bool) (cs : List (Op × (R → Bool)))
    (c : Op × (R → Bool)) (a : Actor) (ids : List Nat) (r : R) :
    (allow rd n s t tok (c :: cs) a ids c.1 r = true → allow rd n s t tok cs a ids c.1 r = true) ∧
    (∀ op, op ≠ c.1 → allow rd n s t tok (c :: cs) a ids op r = allow rd n s t tok cs a ids op r) := by
  refine ⟨fun h => ?_, fun op hop => ?_⟩
  · simp only [allow, ceil, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩
  · have : decide (c.1 = op) = false := by simp [Ne.symm hop]
    simp [allow, ceil, this]

/-- Rule: "reading more grant rows never gives less: a truncated read is within the full read". -/
theorem scope_monotone (n : Nat) (s : Store Op R) (t : Time) (a : Actor) (ids ids' : List Nat)
    (hsub : ∀ g ∈ ids, g ∈ ids') (tok : Op → Bool) (cs : List (Op × (R → Bool))) (op : Op) (r : R) :
    (holdsOver rd n s t a ids op r = true → holdsOver rd n s t a ids' op r = true) ∧
    (allow rd n s t tok cs a ids op r = true → allow rd n s t tok cs a ids' op r = true) ∧
    (∀ k, holdsOver rd n s t a (ids.take k) op r = true → holdsOver rd n s t a ids op r = true) := by
  have mono : ∀ xs ys : List Nat, (∀ g ∈ xs, g ∈ ys) →
      holdsOver rd n s t a xs op r = true → holdsOver rd n s t a ys op r = true := by
    intro xs ys hs h
    simp only [holdsOver, List.any_eq_true] at h ⊢
    obtain ⟨g, hg, hx⟩ := h
    exact ⟨g, hs g hg, hx⟩
  refine ⟨mono ids ids' hsub, fun h => ?_, fun k => mono _ _ fun g hg => List.mem_of_mem_take hg⟩
  simp only [allow, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, mono ids ids' hsub h.2⟩

/-! ## Approval: the effect equals the preview, bound to the versions read -/

/-- The approved form of a request row: granted, under the approver's grant `pid`, its version bumped. -/
def approved (row : Row Op R) (pid : Nat) : Row Op R :=
  { row with status := .granted, parent := some pid, ver := row.ver + 1 }

/-- What the approval of request `g` under `pid` would give, computed on `s`. -/
def preview (n : Nat) (s : Store Op R) (t : Time) (g pid : Nat) (op : Op) (r : R) : Bool :=
  match s[g]? with
  | none => false
  | some row => effF rd n (s.set g (approved row pid)) t g op r

/-- The rows `effF n s t g` reads. -/
def chain : Nat → Store Op R → Nat → List Nat
  | 0, _, _ => []
  | n + 1, s, g => g :: match s[g]? with
    | some row => match row.parent with
      | some p => chain n s p
      | none => []
    | none => []

/-- The versions (or the absence) of the rows the preview read. -/
def seen (n : Nat) (s : Store Op R) (g pid : Nat) : List (Nat × Option Nat) :=
  match s[g]? with
  | none => []
  | some row => (chain n (s.set g (approved row pid)) g).map fun i => (i, (s[i]?).map Row.ver)

/-- The approval of request `g` under `pid`, bound to `vs` (its If-Match): refused if a row moved. -/
def approve (s : Store Op R) (g pid : Nat) (vs : List (Nat × Option Nat)) : Option (Store Op R) :=
  if vs.all (fun iv => decide ((s[iv.1]?).map Row.ver = iv.2)) then
    match s[g]? with
    | some row => if row.status = .pending then some (s.set g (approved row pid)) else none
    | none => none
  else none

/-- One write: a row written with a larger version, or a row appended. -/
inductive Step : Store Op R → Store Op R → Prop
  | write {s : Store Op R} {i : Nat} {x y : Row Op R} : s[i]? = some x → x.ver < y.ver → Step s (s.set i y)
  | append {s : Store Op R} (y : Row Op R) : Step s (s ++ [y])

inductive Reach : Store Op R → Store Op R → Prop
  | refl (s : Store Op R) : Reach s s
  | tail {s s' s'' : Store Op R} : Reach s s' → Step s' s'' → Reach s s''

omit [DecidableEq Op] in
theorem step_ver {s s' : Store Op R} (h : Step s s') (i : Nat) (x : Row Op R) (hx : s[i]? = some x) :
    ∃ y, s'[i]? = some y ∧ x.ver ≤ y.ver ∧ (y.ver = x.ver → y = x) := by
  cases h with
  | @write j x1 y1 hw hlt =>
    by_cases hij : j = i
    · subst hij
      rw [hx] at hw; cases hw
      refine ⟨y1, ?_, by omega, fun h => by omega⟩
      simp [(List.getElem?_eq_some_iff.1 hx).1]
    · exact ⟨x, by simp [hij, hx], le_rfl, fun _ => rfl⟩
  | append z =>
    refine ⟨x, ?_, le_rfl, fun _ => rfl⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx]

omit [DecidableEq Op] in
/-- A row's version never falls, and an equal version means the row was not written. -/
theorem reach_ver {s s' : Store Op R} (h : Reach s s') (i : Nat) (x : Row Op R) (hx : s[i]? = some x) :
    ∃ y, s'[i]? = some y ∧ x.ver ≤ y.ver ∧ (y.ver = x.ver → y = x) := by
  induction h with
  | refl => exact ⟨x, hx, le_rfl, fun _ => rfl⟩
  | tail _ hst ih =>
    obtain ⟨y, hy, hle, heq⟩ := ih
    obtain ⟨z, hz, hle', heq'⟩ := step_ver hst i y hy
    refine ⟨z, hz, le_trans hle hle', fun h => ?_⟩
    have hyx : y.ver = x.ver := by omega
    rw [heq' (by omega), heq hyx]

/-- `effF n s t g` reads only the rows of its chain. -/
theorem effF_local (n : Nat) (s s' : Store Op R) (g : Nat) (h : ∀ i ∈ chain n s g, s'[i]? = s[i]?) (t : Time)
    (op : Op) (r : R) : effF rd n s' t g op r = effF rd n s t g op r := by
  induction n generalizing g with
  | zero => simp [effF]
  | succ n ih =>
    have hg : s'[g]? = s[g]? := h g (by simp [chain])
    cases hs : s[g]? with
    | none => simp [effF, hs, hg]
    | some row =>
      rw [effF_succ rd n s' t g row (hg.trans hs), effF_succ rd n s t g row hs]
      cases hp : row.parent with
      | none => rfl
      | some p =>
        have : ∀ i ∈ chain n s p, s'[i]? = s[i]? := fun i hi => h i (by simp [chain, hs, hp, hi])
        simp only [ih p this]

/-- Rule: "the approval creates exactly the grant that was previewed: bound to the version". From the store `s` of
the preview, through any writes (`Reach s s'`), an approval that carries the versions the preview read (`seen`)
succeeds only if none of those rows moved, and the grant it creates gives, at every instant, exactly the preview. -/
theorem approve_yields_preview (n : Nat) (s s' s'' : Store Op R) (g pid : Nat) (row : Row Op R)
    (hg : s[g]? = some row) (hr : Reach s s') (ha : approve s' g pid (seen n s g pid) = some s'')
    (t : Time) (op : Op) (r : R) : effF rd n s'' t g op r = preview rd n s t g pid op r := by
  unfold approve at ha
  split at ha
  · rename_i hall
    have key : ∀ i ∈ chain n (s.set g (approved row pid)) g, s'[i]? = s[i]? := by
      intro i hi
      have hm : (i, (s[i]?).map Row.ver) ∈ seen n s g pid := by
        simp only [seen, hg, List.mem_map]
        exact ⟨i, hi, rfl⟩
      have hv := List.all_eq_true.1 hall _ hm
      simp only [decide_eq_true_eq] at hv
      cases hx : s[i]? with
      | none => rw [hx] at hv; simpa using hv
      | some x =>
        obtain ⟨y, hy, _, heq⟩ := reach_ver hr i x hx
        rw [hy, hx] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        rw [hy, heq hv]
    cases n with
    | zero => simp [effF, preview, hg]
    | succ n =>
      have hgs : s'[g]? = some row := (key g (by simp [chain])).trans hg
      simp only [hgs] at ha
      split at ha
      · cases ha
        simp only [preview, hg]
        apply effF_local
        intro i hi
        have hl : g < s.length := (List.getElem?_eq_some_iff.1 hg).1
        have hl' : g < s'.length := (List.getElem?_eq_some_iff.1 hgs).1
        by_cases hig : g = i
        · subst hig; simp [hl, hl']
        · simp [hig, key i hi]
      · cases ha
  · cases ha

/-! ## Witnesses and controls (operations of `Scopes.Verb`; a record is its amount, or its creator) -/

open Z0laws.Scopes (Verb)

def apv : Verb := .move "approve"

def alice : Row Verb Nat := ⟨1, [apv], fun r => decide (r ≤ 1000), 0, 100, none, .granted, 0⟩
def bobC : Row Verb Nat := ⟨2, [apv], fun r => decide (r ≤ 500), 0, 50, some 0, .granted, 0⟩
def st1 : Store Verb Nat := [alice, bobC]

/-- Non-vacuity: Bob, Alice's delegate, approves 300 at 10; not 600 (his own limit), not 300 at 60 (his end). -/
theorem delegate_approves :
    holdsOver .read 3 st1 10 2 [1] apv 300 = true ∧ holdsOver .read 3 st1 10 2 [1] apv 600 = false ∧
    holdsOver .read 3 st1 60 2 [1] apv 300 = false ∧ holdsOver .read 3 st1 10 2 [1] .read 300 = true := by
  decide

/-- Non-vacuity of the issue check: Alice issues Bob's child at 10, and it gives. -/
theorem issue_ok_witness :
    ∃ s', issue [alice] 10 1 0 bobC = some s' ∧ holdsOver .read 3 s' 10 2 [1] apv 300 = true :=
  ⟨_, rfl, by decide⟩

/-- v1's root branch: a holder of the `grant` operation makes a root grant of anything. -/
def issueRoot (s : Store Verb Nat) (t : Time) (issuer : Actor) (ids : List Nat) (child : Row Verb Nat) :
    Option (Store Verb Nat) :=
  if holdsOver .read 3 s t issuer ids (.move "grant") 0 then some (s ++ [{ child with parent := none }]) else none

def lan : Row Verb Nat := ⟨1, [.move "grant"], fun _ => true, 0, 100, none, .granted, 0⟩
def bobR : Row Verb Nat := ⟨2, [apv], fun _ => true, 0, 100, none, .granted, 0⟩

/-- Control (no root exception): "Lan, who holds `grant` and not `approve`, makes Bob an approver through v1's root
branch; z0's `issue` refuses, and even a stored child of Lan's grant gives nothing for approve". -/
theorem root_issue_widens :
    (∃ s', issueRoot [lan] 10 1 [0] bobR = some s' ∧ holdsOver .read 3 s' 10 2 [1] apv 300 = true ∧
      holdsOver .read 3 s' 10 1 [0] apv 300 = false) ∧
    issue [lan] 10 1 0 bobR = none ∧
    holdsOver .read 3 [lan, { bobR with parent := some 0 }] 10 2 [1] apv 300 = false :=
  ⟨⟨_, rfl, by decide⟩, by decide, by decide⟩

/-- The check at mint only: the child is stored as a root with the parent's condition copied in. -/
def mintCopy (s : Store Verb Nat) (pid : Nat) (child : Row Verb Nat) : Store Verb Nat :=
  match s[pid]? with
  | none => s
  | some p => s ++ [{ child with cond := fun r => child.cond r && p.cond r, parent := none }]

def aliceNarrow : Row Verb Nat := { alice with cond := fun r => decide (r ≤ 100), ver := 1 }

/-- Control (checked at every use): "minted as a copy, Bob's child still approves 300 after Alice is narrowed to 100;
evaluated at use (z0), it does not". -/
theorem copy_outlives_parent :
    holdsOver .read 3 ((mintCopy [alice] 0 bobC).set 0 aliceNarrow) 10 2 [1] apv 300 = true ∧
    holdsOver .read 3 ((mintCopy [alice] 0 bobC).set 0 aliceNarrow) 10 1 [0] apv 300 = false ∧
    holdsOver .read 3 (st1.set 0 aliceNarrow) 10 2 [1] apv 300 = false := by
  decide

def bobLong : Row Verb Nat := { bobC with stop := 1000 }

/-- Control (ends with the parent): "a copied key with no end outlives Alice's grant, ended at 100; evaluated at use,
it ends with her". -/
theorem copy_outlives_end :
    holdsOver .read 3 (mintCopy [alice] 0 bobLong) 200 2 [1] apv 300 = true ∧
    holdsOver .read 3 [alice, bobLong] 200 2 [1] apv 300 = false := by
  decide

/-- A ceiling matched through the implied read: it applies to its op and to every read. -/
def ceilLeak (cs : List (Verb × (Nat → Bool))) (op : Verb) (r : Nat) : Bool :=
  cs.all fun c => !(decide (c.1 = op) || decide (op = .read)) || c.2 r

def bobApproved : Row Verb Nat := ⟨2, [apv], fun _ => true, 0, 100, none, .granted, 0⟩
/-- "Never approve your own order": a record is its creator. -/
def notOwn : List (Verb × (Nat → Bool)) := [(apv, fun r => decide (r ≠ 2))]

/-- Control (a ceiling matches its own op): "with the ceiling on approve leaking into the implied read, Bob cannot
read his own order 2 after his request was approved; z0's ceiling leaves the read and still refuses the approve". -/
theorem ceiling_leaks_into_read :
    (ceilLeak notOwn .read 2 && holdsOver .read 3 [bobApproved] 10 2 [0] .read 2) = false ∧
    allow .read 3 [bobApproved] 10 (fun _ => true) notOwn 2 [0] .read 2 = true ∧
    allow .read 3 [bobApproved] 10 (fun _ => true) notOwn 2 [0] apv 2 = false := by
  decide

/-- A read with deny rows: some positive row and no deny row. -/
def readDeny (rows : List (Bool × (Nat → Bool))) (r : Nat) : Bool :=
  rows.any (fun x => x.1 && x.2 r) && !rows.any (fun x => !x.1 && x.2 r)

/-- Control (positive only): "a deny row past the read limit: the read cut at one row allows record 7, the full read
refuses it". -/
theorem deny_rows_open_when_cut :
    readDeny ([(true, fun _ => true), (false, fun r => decide (r = 7))].take 1) 7 = true ∧
    readDeny [(true, fun _ => true), (false, fun r => decide (r = 7))] 7 = false := by
  decide

def bobReq : Row Verb Nat := ⟨2, [apv], fun _ => true, 0, 50, none, .pending, 0⟩
def st2 : Store Verb Nat := [alice, bobReq]
def st2n : Store Verb Nat := st2.set 0 aliceNarrow

/-- Non-vacuity of `approve_yields_preview`: the bound approval succeeds and gives the preview (800 at 10). -/
theorem bound_approval_witness :
    ∃ s'', approve st2 1 0 (seen 3 st2 1 0) = some s'' ∧ effF .read 3 s'' 10 1 apv 800 = true ∧
      preview .read 3 st2 10 1 0 apv 800 = true :=
  ⟨_, rfl, by decide, by decide⟩

/-- Non-vacuity with ids in no order: Bob's request is row 0, Alice's grant row 1 (made after he asked); the bound
approval gives 300 at 10 and bumps the request's version. -/
theorem approval_under_newer_grant :
    ∃ s'', approve [bobReq, alice] 0 1 (seen 3 [bobReq, alice] 0 1) = some s'' ∧
      effF .read 3 s'' 10 0 apv 300 = true ∧ (s''[0]?.map Row.ver) = some 1 :=
  ⟨_, rfl, by decide, by decide⟩

/-- An approval with no binding. -/
def approveU (s : Store Verb Nat) (g pid : Nat) : Option (Store Verb Nat) :=
  match s[g]? with
  | some row => if row.status = .pending then some (s.set g (approved row pid)) else none
  | none => none

/-- Control (bound to the version): "Alice is narrowed to 100 after the preview; the unbound approval passes and
gives less than the preview showed (800); the bound one is refused". -/
theorem unbound_approval_differs :
    Reach st2 st2n ∧ preview .read 3 st2 10 1 0 apv 800 = true ∧
    (∃ s'', approveU st2n 1 0 = some s'' ∧ effF .read 3 s'' 10 1 apv 800 = false) ∧
    approve st2n 1 0 (seen 3 st2 1 0) = none :=
  ⟨.tail (.refl _) (.write (x := alice) rfl (by decide)), by decide, ⟨_, rfl, by decide⟩, by decide⟩

/-- Control (the approver's grant is the parent): "a preview that forgets Alice's grant shows Bob approving 2000; the
approval gives no such thing". -/
theorem preview_without_parent_shows_more :
    effF .read 3 (st2.set 1 { bobReq with status := .granted }) 10 1 apv 2000 = true ∧
    (∃ s'', approve st2 1 0 (seen 3 st2 1 0) = some s'' ∧ effF .read 3 s'' 10 1 apv 2000 = false) :=
  ⟨by decide, ⟨_, rfl, by decide⟩⟩

end Z0laws.Grants

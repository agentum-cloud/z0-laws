import Std

/-!
# Decisions at a browser boundary

One request per consent machine. Steps are committed transactions, serialized by
the database. An aborted transaction has no step. The clock is sampled at the
conditional decision, not at network delivery. The request binds its resource,
client and requested scopes. A grant stamp includes id, scopes and kind.
A display digest is assumed collision-free here. The ordinary credential,
scope and permission checks of CredTx and OAuthSpec remain prerequisites.

One key machine per idempotency key within the replay window. Terms identify
the exact submitted fields or the pending record and version. The server
constructs its one internal request from these fields. Validation, approval
and ownership of the pending row belong to the existing API. The model
starts at a successful direct verification and assumes no credential leaves
the bridge. It models no browser compromise or network delivery guarantee.
-/
namespace Review

structure View where
  actor : Nat
  session : Nat
  clientStamp : Nat
  grant : Option Nat
  deriving DecidableEq

inductive Answer where
  | deny
  | allow (grant : Nat)
  deriving DecidableEq

structure Request where
  current : View
  expires : Nat
  winner : Option Answer
  deriving DecidableEq

def decideAt (r : Request) (seen : View) (now : Nat) (a : Answer) : Request :=
  if r.winner = none ∧ now < r.expires ∧ seen = r.current then
    match a with
    | .deny => { r with winner := some .deny }
    | .allow g => { r with winner := some a, current.grant := some g }
  else r

/-- Any number of competing submissions after a decision have no effect. -/
theorem decided (r : Request) (h : r.winner ≠ none) (xs : List (View × Nat × Answer)) :
    xs.foldl (fun s x => decideAt s x.1 x.2.1 x.2.2) r = r := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, decideAt, h, false_and, ↓reduceIte] at ih ⊢; exact ih

/-- A changed grant requires the displayed snapshot and a winning, timely allow. -/
theorem change (r : Request) (v : View) (t : Nat) (a : Answer)
    (h : (decideAt r v t a).current.grant ≠ r.current.grant) :
    r.winner = none ∧ t < r.expires ∧ v = r.current ∧
    ∃ g, a = .allow g ∧ (decideAt r v t a).winner = some (.allow g) := by
  unfold decideAt at *
  split at h
  · next ok =>
      cases a with
      | deny => exact (h rfl).elim
      | allow g => exact ⟨ok.1, ok.2.1, ok.2.2, g, rfl, by simp [ok]⟩
  · exact (h rfl).elim

theorem stale (r : Request) (v : View) (t : Nat) (a : Answer) (h : v ≠ r.current) :
    decideAt r v t a = r := by simp [decideAt, h]

theorem denial (r : Request) (v : View) (t : Nat) :
    (decideAt r v t .deny).current = r.current := by
  unfold decideAt
  split <;> rfl

private def req (g : Option Nat) : Request := ⟨⟨1, 2, 3, g⟩, 10, none⟩
private def submit (r : Request) := decideAt r r.current 9
private def splitWrite (r : Request) (g : Nat) := { r with current.grant := some g }

/-- Both commit orders, a new grant, a disconnect, expiry and the split-write control. -/
theorem consentExamples :
    (submit (req none) (.allow 4)).current.grant = some 4 ∧
    (submit (submit (req (some 4)) (.allow 5)) .deny).winner = some (.allow 5) ∧
    (submit (submit (req (some 4)) .deny) (.allow 5)).current.grant = some 4 ∧
    decideAt (req none) (req (some 4)).current 9 (.allow 5) = req none ∧
    decideAt (req (some 4)) (req (some 4)).current 10 (.allow 5) = req (some 4) ∧
    (submit (submit (req (some 4)) .deny) (.allow 5)).winner = some .deny ∧
    (submit (submit (req (some 4)) (.allow 5)) .deny).current.grant = some 5 ∧
    decideAt (req none) ⟨2,2,3,none⟩ 9 .deny = req none ∧
    decideAt (req none) ⟨1,2,4,none⟩ 9 (.allow 5) = req none ∧
    (splitWrite (submit (req (some 4)) .deny) 5).current.grant ≠ some 4 := by decide

structure Ticket where
  person : Nat
  session : Nat
  operation : Nat
  deriving DecidableEq

/-- Assuming no refresh credential, even interrupted cleanup is bounded by
the smaller of the configured life and one minute from authentication. -/
def alive (ttl age : Nat) (cleaned : Bool) := !cleaned && decide (age < min ttl 60)

structure Check where
  ttl : Nat
  age : Nat
  cleaned : Bool
  cookie : Option Ticket
  direct : Nat
  allowed : Bool
  approved : Bool
  deriving DecidableEq

/-- Record a dispatch before attempting delivery. A lost reply consumes the disclosure. -/
def dispatch (shown : Ticket) (c : Check) (used delivered : Bool) : Bool × Option Nat :=
  if alive c.ttl c.age c.cleaned && !used && c.allowed && c.approved && c.cookie == some shown && c.direct == shown.person then
    (true, if delivered then some c.direct else none)
  else (used, none)

theorem recipient (shown : Ticket) (c : Check) (used delivered : Bool) (p : Nat)
    (h : (dispatch shown c used delivered).2 = some p) :
    c.cookie = some shown ∧ c.direct = shown.person ∧ p = shown.person ∧
    c.allowed ∧ c.approved ∧ used = false ∧ delivered ∧ (dispatch shown c used delivered).1 = true := by
  simp only [dispatch, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  split at h
  · next ok =>
      split at h
      · next got =>
          exact ⟨ok.1.2, ok.2, (Option.some.inj h).symm.trans ok.2, ok.1.1.1.2, ok.1.1.2,
            ok.1.1.1.1.2, got, by
              simp only [dispatch, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
              rw [ite_cond_eq_true _ _ (eq_true ok)]⟩
      · contradiction
  · contradiction

theorem noRepeat (s : Ticket) (c : Check) (d : Bool) :
    dispatch s c true d = (true, none) := by simp [dispatch]

theorem bounded (ttl age : Nat) (cleaned : Bool) (h : alive ttl age cleaned) :
    age < 60 ∧ age < ttl ∧ cleaned = false := by
  simp [alive] at h
  exact ⟨Nat.lt_of_lt_of_le h.2 (Nat.min_le_right ..), Nat.lt_of_lt_of_le h.2 (Nat.min_le_left ..), h.1⟩

private def key : Ticket := ⟨1, 2, 3⟩
private def valid : Check := ⟨300, 59, false, some key, 1, true, true⟩

/-- Losing the reply does not release the idempotency key. -/
theorem spent (s : Ticket) (c : Check) (used delivered : Bool)
    (h : (dispatch s c used delivered).1 = true) (xs : List (Ticket × Check × Bool)) :
    xs.foldl (fun state x => dispatch x.1 x.2.1 state.1 x.2.2)
      ((dispatch s c used delivered).1, (none : Option Nat)) = (true, none) := by
  rw [h]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, noRepeat]; exact ih

theorem accepted (s : Ticket) (c : Check) (d : Bool)
    (ok : (dispatch s c false d).1 = true) :
    c.age < 60 ∧ c.age < c.ttl ∧ c.cleaned = false ∧
    (dispatch s c false (!d)).1 = true := by
  unfold dispatch at *
  split at ok
  · next cond =>
    have live : alive c.ttl c.age c.cleaned := by
      simp only [Bool.and_eq_true] at cond
      exact cond.1.1.1.1.1
    obtain ⟨a,b,k⟩ := bounded _ _ _ live
    exact ⟨a,b,k,by simp only [cond, ↓reduceIte]⟩
  · contradiction

theorem keyExamples :
    dispatch key valid false true = (true, some 1) ∧
    dispatch key valid false false = (true, none) ∧
    dispatch key { valid with direct := 2 } false true = (false, none) ∧
    dispatch key { valid with cookie := none } false true = (false, none) ∧
    dispatch { key with operation := 4 } valid false true = (false, none) ∧
    dispatch { key with session := 3 } valid false true = (false, none) ∧
    dispatch key { valid with allowed := false } false true = (false, none) ∧
    dispatch key { valid with approved := false } false true = (false, none) ∧
    dispatch key { valid with age := 60 } false true = (false, none) ∧
    dispatch key { valid with ttl := 59 } false true = (false, none) ∧
    dispatch key { valid with cleaned := true } false true = (false, none) ∧
    alive 300 59 false ∧ ¬alive 300 59 true ∧ ¬alive 300 60 false ∧
    (60 < (300 : Nat)) := by decide

/-- A caller that forgets consumption on a lost response could disclose again. -/
theorem lost (d : Bool) :
    (dispatch key valid (dispatch key valid false d).1 true).2 = none ∧
    (dispatch key valid false true).2 ≠ none := by cases d <;> decide

/-- At the admission read, all replicas consult the same committed override.
Polling and log retention are implementation obligations outside this model. -/
def observe (override : Option Bool) (canRead canReport : Bool) (events : List Nat) :=
  (if canRead then override else none, override.getD true, if canReport then some events else none)

theorem hidden (events : List Nat) :
    (observe (some false) false false events).1 = (observe none true false events).1 ∧
    (observe (some false) false true events).2.1 ≠ (observe none true true events).2.1 ∧
    (observe (some false) false true events).2.2 = some events ∧
    (observe (some false) true false events).1 = some false ∧
    (observe (some false) true false events).2.2 = none := by simp [observe]

inductive Event where
  | pause
  | call
  | resume

def step (s : Bool × Nat) : Event → Bool × Nat
  | .pause => (false, s.2)
  | .resume => (true, s.2)
  | .call => (s.1, if s.1 then s.2 + 1 else s.2)

/-- Count admissions in commit order. Only a resume can permit another call. -/
theorem paused (xs : List Event) (n : Nat) (h : Event.resume ∉ xs) :
    xs.foldl step (false, n) = (false, n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp at h
    cases x with
    | call | pause => exact ih h.2
    | resume => exact (h.1 rfl).elim

theorem admission (setting : Option Bool) (see report : Bool) (log : List Nat) (n : Nat) :
    (step ((observe setting see report log).2.1, n) .call).2 =
      if setting = some false then n else n+1 := by
  cases setting with
  | none => rfl
  | some b => cases b <;> rfl

theorem inFlight :
    [Event.call, .pause, .call].foldl step (true, 0) = (false, 1) ∧
    [Event.pause, .call, .resume, .call].foldl step (true, 0) = (true, 1) ∧
    (observe (some false) false true []).1.getD true ≠ (observe (some false) false true []).2.1 := by decide

end Review

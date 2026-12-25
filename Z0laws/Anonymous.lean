import Mathlib.Tactic

/-!
# Anonymous: a bad token is never a visitor (round table 20, law L4)

With `WithAnonymous()` a request with NO Authorization header reaches the Rules as a visitor (a marker a Rule can see,
not the bare actor `""`); a request WITH a token goes to the Verifier, which answers a principal, a refusal (401), or
that it cannot judge (its store is down: 503). docs/round-table-20/threats.md, L4: "a token that is refused or cannot be
judged answers 401 or 503. Guards against a fallback to `""`".

Model. `gate` is the authentication step before the Rules: the header (none, or a token), the app's switch, and the
Verifier's verdict on the token. It answers `rule who` (the request goes on to the Rules as `who`) or a status.

Law. `bad_token_is_never_a_visitor`: a request reaches the Rules as the visitor only when it has no Authorization
header and the app turned anonymous reads on; a token the Verifier refuses answers 401, one it cannot judge 503, and
neither ever reaches a Rule. Non-vacuity: `visitor_reached` (no header, switch on). It restates `gate`: the value is
in the controls, the two gates a Go handler is tempted to write: `fallback_gate_makes_visitor` (a refused token
treated as no token) and `error_gate_makes_visitor` (a Verifier error treated as no token).

What it does NOT say: what the Rule lets a visitor do (L2, read non-interference, is not here); anything about an empty
or malformed header (the Go must treat `Authorization:` present but empty as a token, refused: a test); L1 (the gate of
a visitor's write, `Public`) and L3 (cache separation); anything of a Verifier that answers `ok ""`: that request
reaches the Rules as the principal `""`, apart from the visitor only because the marker is distinct.
The world the Go must make true: the visitor marker is distinct from every principal's actor; the middleware decides
"no header" from the header's absence, not from the Verifier's answer.
-/

namespace Z0laws.Anonymous

/-- Who reaches the Rules. -/
inductive Who
  | visitor
  | principal (actor : String)
deriving DecidableEq

/-- The Verifier's verdict on a token. -/
inductive Verdict
  | ok (actor : String)
  | refused
  | unavailable
deriving DecidableEq

inductive Out
  | rule (w : Who)
  | status (code : Nat)
deriving DecidableEq

/-- z0's authentication step. -/
def gate (anon : Bool) (verify : String → Verdict) : Option String → Out
  | none => if anon then .rule .visitor else .status 401
  | some t => match verify t with
    | .ok a => .rule (.principal a)
    | .refused => .status 401
    | .unavailable => .status 503

/-- Rule: "a request with an invalid token never reaches a Rule as the visitor": the visitor is reached only with no
header and the switch on; a refused token answers 401, an unjudged one 503. -/
theorem bad_token_is_never_a_visitor (anon : Bool) (verify : String → Verdict) (h : Option String) :
    (gate anon verify h = .rule .visitor → h = none ∧ anon = true) ∧
    (∀ t, h = some t → verify t = .refused → gate anon verify h = .status 401) ∧
    (∀ t, h = some t → verify t = .unavailable → gate anon verify h = .status 503) := by
  refine ⟨fun hg => ?_, fun t ht hv => by simp [ht, gate, hv], fun t ht hv => by simp [ht, gate, hv]⟩
  cases h with
  | none => cases anon <;> simp_all [gate]
  | some t => cases hv : verify t <;> simp [gate, hv] at hg

/-- Non-vacuity: no header, switch on, the visitor reaches the Rules. -/
theorem visitor_reached : gate true (fun _ => .refused) none = .rule .visitor := rfl

/-- Control: "a gate that treats a refused token as no token makes it a visitor". -/
def fallbackGate (anon : Bool) (verify : String → Verdict) : Option String → Out
  | some t => if verify t = .refused then gate anon verify none else gate anon verify (some t)
  | none => gate anon verify none

theorem fallback_gate_makes_visitor :
    fallbackGate true (fun _ => .refused) (some "z0at_bad") = .rule .visitor ∧
    gate true (fun _ => .refused) (some "z0at_bad") = .status 401 := by
  decide

/-- Control: "a gate that treats a Verifier error as no token makes the request a visitor while the store is down". -/
def errorGate (anon : Bool) (verify : String → Verdict) : Option String → Out
  | some t => if verify t = .unavailable then gate anon verify none else gate anon verify (some t)
  | none => gate anon verify none

theorem error_gate_makes_visitor :
    errorGate true (fun _ => .unavailable) (some "z0at_x") = .rule .visitor ∧
    gate true (fun _ => .unavailable) (some "z0at_x") = .status 503 := by
  decide

end Z0laws.Anonymous

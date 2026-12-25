import Z0laws.Policy

/-!
# ScopeRefusal: a refusal that names the token scopes it lacks

A rule may refuse with a typed reason, `z0.InsufficientScope(scopes...)`: the token lacks the scopes named (in
`Policy`, the answer `insufficient scopes`). It is a refusal like a denial: the engine answers exactly what it answers
for a denial at the same point, so every law of `Policy` holds of it unchanged. The reason only shapes the 403: z0 adds
`WWW-Authenticate: Bearer error="insufficient_scope", scope="<scopes>", resource_metadata="..."`, so that an MCP client
can ask for more scope (MCP's step-up on a 403 `insufficient_scope`). It never allows anything.

The challenge is shown only on a Forbidden, after the remap: on a row the actor cannot get the answer is the absent
id's NotFound and carries no reason; otherwise a rule that asks for scopes on some records only would tell an
invisible record from an absent one (`scope_reason_unhidden`, the engine that answers the challenge before the remap).

`answer` is the write's answer with its HTTP shape (`Resp`): the status of `pstep` (the engine `Guards.all`), and on a
Forbidden the scopes the rule asked for at the one point a write asks it (`reason`: `Old` read raw, `New` the hook's
record), or none.

Laws: `scope_refusal_is_a_refusal` (the flavour read as a denial changes no status of a write, a get or a list, and
writes nothing), `scope_refusal_hides_on_invisible` (as `invisible_is_absent`, now with the reason, and for every rule
never a Forbidden, so never a challenge, on a row the actor cannot get), `scope_refusal_on_visible_is_forbidden_with_reason`
(the one place the reason shows), `closed_has_no_reason` (no rule: Forbidden without a
reason), `rule_error_has_no_reason` (a denial or an error: Forbidden without a reason, as before),
`get_refusal_uniform` (a get or list rule that asks for scopes answers the one Forbidden for every id and state, so its
reason leaks nothing), `missing_read_scope_hides_writes` (a token that lacks the read scope too: every write of an
existing record answers NotFound without a reason; only a create shows the challenge; the docs must say it). Controls:
`scope_reason_unhidden`, `scope_reason_unhidden_one_record` (a rule that asks for scopes on one record only). Witness:
`scope_refusal_seen`.

The Hook's 403 (9.18, L96): a Hook may answer `InsufficientScope` too (`HookS`, `answerH`): the write's reason is the
hook's, else the rule's; the hook's refusal is remapped as every refusal: `hook_scope_refusal_hides_on_invisible` (as
`scope_refusal_hides_on_invisible`, for every hook). Witness and control: `hook_scope_reason_unhidden` (the hook's
challenge shown before the remap tells the hidden order from an absent id). Not modelled: a hook's 403 on a delete or a
restore (they run no hook here).

What the Go must match (not in the model; each a test):
* a get or list rule is asked BEFORE the row is looked up: under a get rule that asks for scopes an absent id answers
  the 403 with the challenge, never a 404 (`get_refusal_uniform`);
* the challenge is built only from the typed error, only on the final 403, after the remap; a hidden id answers 404,
  byte-identical to an absent id, with no `WWW-Authenticate`;
* batch: when an item is refused the whole batch rolls back, and the batch answers that item's 403 with that item's
  challenge header and code;
* MCP: the in-process hop returns the 403 to the tool, not to the HTTP client; the step-up reaches the agent through
  the problem body: a 403 problem of a visible record refused for scopes has `code: "insufficient_scope"` and a `scope`
  member (the scopes, space separated) in the document the tool returns; the REST path carries the HTTP header; lifting
  the challenge onto the HTTP response of `/mcp` itself is later (it needs SDK support);
* `InsufficientScope()` with no scopes is refused at the call: a plain 403 `forbidden`, no panic;
* the header never appears on a hook's 422, a 400 from check A, a refusal of `Reference`, a new record outside the
  scope, nor on an expand's omitted target;
* stdio has no token: a scope helper denies when there is no principal;
* a Hook's `InsufficientScope` goes through the same remap: on a row the actor cannot get it answers the 404 of an
  absent id, with no challenge; on a visible row the 403 with the hook's scopes.

Not modelled: the header's text and the metadata URL; the token's scopes (the rule reads them from the context, and
what it asks for is the user's); how scopes are compared; a scope hierarchy; stdio (no token and no HTTP header: the user's rule must
deny there); the reason on a refused get or list (`Policy`'s `get` keeps one Forbidden; `get_refusal_uniform` shows
it is the same for every id); the idempotent replay (it asks the rule as a get).
-/

namespace Z0Laws.ScopeRefusal

open Z0Laws.Reference Z0Laws.Policy

/-- A write's answer with its HTTP shape: a Forbidden carries the scopes of an `insufficient_scope` challenge, or
none (a plain 403). -/
inductive Resp | ok (s : St) | notFound | forbidden (scopes : Option (List String)) | refused | invalid

/-- The scopes the rule asked for where a write asks it (with `Old` read raw and the hook's record as `New`); none
without a rule, when the hook refused, or when the rule answered anything else. -/
def reason (c : Conf) (a : Actor) (s : St) (w : W) : Option (List String) :=
  match c.pol, w.hooked c a s with
  | some rule, some w' => match rule a w.op (w.old s) w'.new with
    | .insufficient sc => some sc
    | _ => none
  | _, _ => none

/-- The HTTP shape of an engine answer: the reason `x` goes on a Forbidden only. -/
def shape (x : Option (List String)) : WR → Resp
  | .ok s => .ok s | .notFound => .notFound | .forbidden => .forbidden x | .refused => .refused | .invalid => .invalid

/-- z0's answer: the engine's status after the remap, and the challenge only on a Forbidden. -/
noncomputable def answer (c : Conf) (a : Actor) (s : St) (w : W) : Resp := shape (reason c a s w) (pstep Guards.all c a s w)

/-- The control: an engine that answers the challenge as soon as the rule asks for scopes, before the remap (an absent
id still answers NotFound: no rule is asked). -/
noncomputable def answerEarly (c : Conf) (a : Actor) (s : St) (w : W) : Resp :=
  match reason c a s w with
  | some sc => if w.targeted = true ∧ w.old s = none then .notFound else .forbidden (some sc)
  | none => answer c a s w

/-- The answer with the reason dropped. -/
def Resp.strip : Resp → Resp
  | .forbidden _ => .forbidden none
  | x => x

/-- A rule's answer with the typed refusal read as a denial. -/
def _root_.Z0Laws.Policy.Answer.plain : Answer → Answer
  | .insufficient _ => .deny
  | x => x

/-- The configuration whose rule answers a denial wherever the rule of `c` asks for scopes. -/
def _root_.Z0Laws.Policy.Conf.plain (c : Conf) : Conf := { c with pol := c.pol.map fun rule a op o n => (rule a op o n).plain }

lemma scopeOf_plain (g : Guards) (c : Conf) (a : Actor) (op : Op) (o n : Option Rec) :
    scopeOf g c.plain a op o n = scopeOf g c a op o n := by
  rcases c with ⟨pol, hook, valid⟩
  cases pol with
  | none => rfl
  | some rule => simp only [scopeOf, Conf.plain, Option.map_some]; cases rule a op o n <;> rfl

lemma seen_plain (g : Guards) (c : Conf) (a : Actor) (s : St) : seen g c.plain a s = seen g c a s := by
  funext i; simp only [seen, scopeOf_plain]

lemma hooked_plain (w : W) (c : Conf) (a : Actor) (s : St) : w.hooked c.plain a s = w.hooked c a s := rfl

lemma reason_plain (c : Conf) (a : Actor) (s : St) (w : W) : reason c.plain a s w = none := by
  rcases c with ⟨pol, hook, valid⟩
  cases pol with
  | none => rfl
  | some rule =>
    simp only [reason, Conf.plain, Option.map_some, hooked_plain]
    cases w.hooked _ a s with
    | none => rfl
    | some w' => simp only; cases rule a _ _ _ <;> rfl

lemma shape_strip (x : Option (List String)) (r : WR) : (shape x r).strip = shape none r := by
  cases r <;> rfl

lemma shape_notFound {x : Option (List String)} {r : WR} : shape x r = .notFound ↔ r = .notFound := by
  cases r <;> simp [shape]

lemma shape_forbidden {x y : Option (List String)} {r : WR} : shape x r = .forbidden y ↔ r = .forbidden ∧ x = y := by
  cases r <;> simp [shape]

lemma shape_ok {x : Option (List String)} {r : WR} {s' : St} : shape x r = .ok s' ↔ r = .ok s' := by
  cases r <;> simp [shape]

lemma reason_some {c : Conf} {a : Actor} {s : St} {w : W} {sc : List String} (h : reason c a s w = some sc) :
    ∃ rule w', c.pol = some rule ∧ w.hooked c a s = some w' ∧ rule a w.op (w.old s) w'.new = .insufficient sc := by
  unfold reason at h
  split at h
  · rename_i rule w' hp hw
    split at h
    · cases h; exact ⟨rule, w', hp, hw, by assumption⟩
    · cases h
  · cases h

/-- Where the rule is refused (any answer with no scope) at the point a write asks it, the write answers what a
refusal answers: NotFound for an absent id, else the remap's NotFound or Forbidden. -/
lemma pstep_of_refused {c : Conf} {a : Actor} {s : St} {w w' : W} (hw : w.hooked c a s = some w')
    (hn : scopeOf Guards.all c a w.op (w.old s) w'.new = none) :
    pstep Guards.all c a s w = if w.targeted = true ∧ w.old s = none then .notFound else refusal Guards.all c a s w := by
  split_ifs with h0
  · simp [pstep, h0]
  obtain ⟨refs, rfl⟩ := W.hooked_some hw
  rw [pstep_core h0 hw, Guards.all_afterHook, if_pos rfl]
  simp only [core, W.withRefs_op, W.withRefs_old, hn, refusal, W.withRefs_targeted, W.withRefs_id]

lemma scopeOf_insufficient {c : Conf} {a : Actor} {rule : Rule} {op : Op} {o n : Option Rec} {sc : List String}
    (hp : c.pol = some rule) (hr : rule a op o n = .insufficient sc) : scopeOf Guards.all c a op o n = none := by
  simp [scopeOf, hp, hr]

lemma pstep_plain {g : Guards} {c : Conf} {a : Actor} {s : St} {w : W} :
    pstep g c.plain a s w = pstep g c a s w := by
  unfold pstep; rw [hooked_plain]
  cases w.hooked c a s with
  | none => simp only [refusal, seen_plain]
  | some w' =>
    simp only [core, refusal, scopeOf_plain]
    rw [seen_plain]

/-- Rule: "a refusal for missing scopes is a refusal: wherever the rule answers insufficient-scope the engine answers
exactly what it answers for a plain deny at the same point". Reading every typed refusal of a rule as a denial
(`Conf.plain`) changes no write's answer, no get and no list; the HTTP answers differ only by the reason of a Forbidden;
and a write where the rule asks for scopes writes nothing. The laws of `Policy` (`list_iff_get`, `write_within_scope`,
`policy_only_restricts`, `invisible_is_absent`, ...) are stated for every `Conf`, so they hold unchanged for a rule
that answers insufficient-scope. -/
theorem scope_refusal_is_a_refusal (g : Guards) (c : Conf) (a : Actor) :
    (∀ s w, pstep g c.plain a s w = pstep g c a s w) ∧
    (∀ s incl i, get c.plain a s incl i = get c a s incl i) ∧
    (∀ s incl, list c.plain a s incl = list c a s incl) ∧
    (∀ s w, answer c.plain a s w = (answer c a s w).strip) ∧
    (∀ s w sc s', reason c a s w = some sc → pstep Guards.all c a s w ≠ .ok s') := by
  refine ⟨fun s w => pstep_plain, fun s incl i => by simp only [Policy.get, scopeOf_plain],
    fun s incl => by simp only [list, scopeOf_plain], fun s w => ?_, fun s w sc s' h => ?_⟩
  · simp only [answer, reason_plain, shape_strip, pstep_plain]
  · obtain ⟨rule, w', hp, hw, hr⟩ := reason_some h
    have hw' := hw
    obtain ⟨refs, rfl⟩ := W.hooked_some hw'
    rw [pstep_of_refused hw (by simpa using scopeOf_insufficient hp hr)]
    split_ifs
    · simp
    · exact refusal_ne_ok

/-- `answer` is Forbidden with a reason `x` exactly when the engine answers Forbidden and the rule's reason is `x`. -/
lemma answer_forbidden {c : Conf} {a : Actor} {s : St} {w : W} {x : Option (List String)} :
    answer c a s w = .forbidden x ↔ pstep Guards.all c a s w = .forbidden ∧ reason c a s w = x := shape_forbidden

lemma reason_congr {c : Conf} {a : Actor} {s t : St} {w : W} (h : w.old s = w.old t) :
    reason c a s w = reason c a t w := by simp only [reason, W.hooked_congr h, h]

/-- When the actor sees the same in two states and the target is visible (or there is none), `Old` is the same. -/
lemma old_eq_of_seen {c : Conf} {a : Actor} {s t : St} {w : W}
    (hseen : seen Guards.all c a s = seen Guards.all c a t)
    (hinv : ¬ (w.targeted = true ∧ seen Guards.all c a s w.id = none)) : w.old s = w.old t := by
  by_cases ht : w.targeted = true
  · rcases hs : seen Guards.all c a s w.id with _ | r
    · exact absurd ⟨ht, hs⟩ hinv
    · exact W.old_congr ((seen_some hs).trans (seen_some (hseen ▸ hs)).symm)
  · simp [W.old, ht]

/-- Rule: "for a record the actor cannot get the answer is the same NotFound as for an absent id, for every rule,
including one that answers insufficient-scope: the typed reason is never shown on an invisible row". First, as
`invisible_is_absent`: two states that agree on what the actor can get, under a rule that lets the actor write only
what it can get (`WritesSeen`), give a write the same NotFound and the same Forbidden with the same reason. Second,
for every rule and hook: a replace, patch, delete or restore of a row the actor cannot get is never a Forbidden, so it
never carries a challenge, and the absent id answers NotFound. -/
theorem scope_refusal_hides_on_invisible {c : Conf} {a : Actor} {s t : St} :
    (∀ w, seen Guards.all c a s = seen Guards.all c a t → WritesSeen c a w.op →
      (answer c a s w = .notFound ↔ answer c a t w = .notFound) ∧
      ∀ x, (answer c a s w = .forbidden x ↔ answer c a t w = .forbidden x)) ∧
    (∀ w, w.targeted = true → seen Guards.all c a s w.id = none →
      (∀ x, answer c a s w ≠ .forbidden x) ∧ answer c a (Function.update s w.id none) w = .notFound) := by
  refine ⟨fun w hseen hws => ?_, fun w ht hv => ?_⟩
  · obtain ⟨hnf, hfb⟩ := (invisible_is_absent (c := c) (a := a) (s := s) (t := t)).2 w hseen hws
    refine ⟨by simp only [answer, shape_notFound, hnf], fun x => ?_⟩
    simp only [answer_forbidden]
    constructor
    · rintro ⟨hf, hr⟩
      exact ⟨hfb.1 hf, (reason_congr (old_eq_of_seen hseen fun h => pstep_forbidden hf ⟨Guards.all_hide, h⟩)).symm.trans hr⟩
    · rintro ⟨hf, hr⟩
      have hf' := hfb.2 hf
      exact ⟨hf', (reason_congr (old_eq_of_seen hseen fun h => pstep_forbidden hf' ⟨Guards.all_hide, h.1, hseen ▸ h.2⟩)).trans hr⟩
  · obtain ⟨hnf, -, habs⟩ := invisible_status_any_rule ht hv
    exact ⟨fun x h => hnf (answer_forbidden.1 h).1, by simp only [answer, habs, shape]⟩

/-- Rule: "on a visible record the answer is Forbidden carrying the reason": a write whose hook passed, whose rule asks
for the scopes `sc` with the row found raw as `Old` and the hook's record as `New`, and whose target the actor can get
and the write finds (or a create), answers Forbidden with `sc`. -/
theorem scope_refusal_on_visible_is_forbidden_with_reason {c : Conf} {a : Actor} {s : St} {w w' : W} {rule : Rule}
    {sc : List String} (hp : c.pol = some rule) (hw : w.hooked c a s = some w')
    (hr : rule a w.op (w.old s) w'.new = .insufficient sc)
    (hv : w.targeted = true → w.old s ≠ none ∧ seen Guards.all c a s w.id ≠ none) :
    answer c a s w = .forbidden (some sc) := by
  have hreason : reason c a s w = some sc := by simp [reason, hp, hw, hr]
  rw [answer_forbidden, pstep_of_refused hw (scopeOf_insufficient hp hr)]
  refine ⟨?_, hreason⟩
  by_cases ht : w.targeted = true
  · simp [ht, (hv ht).1, refusal, (hv ht).2]
  · simp [ht, refusal]

/-- Rule: "closed by default: a resource with no rule is Forbidden without a scope reason (no
rule asked it)" (an empty policy too, round table 36). A create answers Forbidden with no reason (or the hook's 422); a replace, patch, delete or restore
NotFound (`deny_by_default`). -/
theorem closed_has_no_reason {c : Conf} {a : Actor} (hpol : c.pol = none) :
    (∀ s w, w.targeted = false → answer c a s w = .forbidden none ∨ answer c a s w = .invalid) ∧
    (∀ s w, w.targeted = true → answer c a s w = .notFound) := by
  have hd := deny_by_default (c := c) (a := a) (.inl hpol)
  have hr : ∀ s w, reason c a s w = none := fun s w => by simp [reason, hpol]
  refine ⟨fun s w ht => ?_, fun s w ht => by simp [answer, hd.2.2.2 s w ht, shape]⟩
  rcases hd.2.2.1 s w ht with h | h <;> simp [answer, h, hr, shape]

/-- Rule: "a rule error that is not a typed refusal is Forbidden without a reason, as before": a denial or an error
at the point a write asks the rule, on a target the actor can get and the write finds (or a create), answers Forbidden
with no reason. -/
theorem rule_error_has_no_reason {c : Conf} {a : Actor} {s : St} {w w' : W} {rule : Rule}
    (hp : c.pol = some rule) (hw : w.hooked c a s = some w')
    (hr : rule a w.op (w.old s) w'.new = .error ∨ rule a w.op (w.old s) w'.new = .deny)
    (hv : w.targeted = true → w.old s ≠ none ∧ seen Guards.all c a s w.id ≠ none) :
    answer c a s w = .forbidden none := by
  have hn : scopeOf Guards.all c a w.op (w.old s) w'.new = none := by rcases hr with h | h <;> simp [scopeOf, hp, h]
  have hreason : reason c a s w = none := by rcases hr with h | h <;> simp [reason, hp, hw, h]
  rw [answer_forbidden, pstep_of_refused hw hn]
  refine ⟨?_, hreason⟩
  by_cases ht : w.targeted = true
  · simp [ht, (hv ht).1, refusal, (hv ht).2]
  · simp [ht, refusal]

/-- Rule: "a get or list rule that asks for scopes answers the same 403 for every id, absent ones included, so a reason
there leaks nothing": the rule of a get or a list sees no record (`none`, `none`), so whenever it asks for scopes a get
of any id in any state answers Forbidden and a list is refused. The Go must ask the get rule before it looks the row
up, so an absent id answers this 403 with its challenge, never a 404. -/
theorem get_refusal_uniform {c : Conf} {a : Actor} {rule : Rule} {sc : List String} {incl : Bool}
    (hp : c.pol = some rule) :
    (rule a (.get incl) none none = .insufficient sc → ∀ s i, get c a s incl i = .forbidden) ∧
    (rule a (.list incl) none none = .insufficient sc → ∀ s, list c a s incl = none) :=
  ⟨fun hr s i => by simp [Policy.get, scopeOf, hp, hr], fun hr s => by simp [list, scopeOf, hp, hr]⟩

/-! ## Concrete traces on `sOC` (order `1` naming customer `2`) and `sC` (no `1`) -/

/-- A rule whose get scope hides record `1` and that asks for the scope `orders:write` on every write. -/
def polS : Conf := { pol := some fun _ op _ _ => match op with
  | .get _ => .scope hide1
  | _ => .insufficient ["orders:write"] }

/-- Witness of the laws: under `polS` a delete of the visible customer `2` answers Forbidden with the challenge
(`orders:write`); read as a denial (`Conf.plain`) it answers the plain Forbidden; a delete of the invisible order `1`
answers NotFound, as the absent `1` of `sC` does. The hypotheses of `scope_refusal_hides_on_invisible` hold of `sOC`
and `sC`: the actor sees the same in both, and `polS` lets it write only what it can get. -/
theorem scope_refusal_seen :
    (∀ op, WritesSeen polS 0 op) ∧ seen Guards.all polS 0 sOC = seen Guards.all polS 0 sC ∧
    answer polS 0 sOC (.delete 2) = .forbidden (some ["orders:write"]) ∧
    answer polS.plain 0 sOC (.delete 2) = .forbidden none ∧
    seen Guards.all polS 0 sOC 1 = none ∧ sOC 1 ≠ none ∧
    answer polS 0 sOC (.delete 1) = .notFound ∧ answer polS 0 sC (.delete 1) = .notFound := by
  refine ⟨fun op o n p i r h hp _ => ?_, funext fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases op <;> simp [scopeOf, polS] at h ⊢; subst h; exact hp
  · by_cases h1 : i = 1
    · subst h1; simp [seen, sOC, sC, empty, scopeOf, polS, hide1]
    · simp [seen, sOC, Function.update_of_ne h1]
  all_goals
    simp [answer, reason, shape, pstep, core, W.hooked, noHook, W.old, refusal, W.sees, seen, polS, Conf.plain, Answer.plain,
      hide1, scopeOf, W.op, W.targeted, W.id, W.new, Guards.all, sOC, sC, empty]

/-- Control: "show the challenge before the remap, and a rule that asks for scopes tells an invisible record from an
absent id". With `answerEarly` a delete of the invisible order `1` of `sOC` answers Forbidden with `orders:write`, and
of the absent `1` of `sC` NotFound: the challenge tells that `1` exists. `answer` (after the remap) answers NotFound in
both. -/
theorem scope_reason_unhidden :
    answerEarly polS 0 sOC (.delete 1) = .forbidden (some ["orders:write"]) ∧
    answerEarly polS 0 sC (.delete 1) = .notFound ∧
    answer polS 0 sOC (.delete 1) = answer polS 0 sC (.delete 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [answerEarly, answer, reason, shape, pstep, core, W.hooked, noHook, W.old, refusal, W.sees, seen, polS,
      hide1, scopeOf, W.op, W.targeted, W.id, W.new, Guards.all, sOC, sC, empty]

/-- A rule that reads `Old` and asks for scopes only on the record naming `2`. -/
def polK : Conf := { pol := some fun _ op o _ => match op with
  | .get _ => .scope hide1
  | _ => if o.map (·.refs) = some [2] then .insufficient ["orders:write"] else .scope fun _ _ => True }

/-- Control: "a rule that asks for scopes on one record only, with the challenge shown before the remap, tells that
record from an absent id". Under `polK` the hidden order `1` of `sOC` (naming `2`) and the absent `1` of `sC` answer
NotFound; `answerEarly` answers Forbidden with `orders:write` for the hidden one. -/
theorem scope_reason_unhidden_one_record :
    answer polK 0 sOC (.delete 1) = .notFound ∧ answer polK 0 sC (.delete 1) = .notFound ∧
    answerEarly polK 0 sOC (.delete 1) = .forbidden (some ["orders:write"]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [answerEarly, answer, reason, shape, pstep, core, W.hooked, noHook, W.old, refusal, W.sees, seen, polK,
      hide1, scopeOf, W.op, W.targeted, W.id, W.new, Guards.all, sOC, sC, empty]

/-- A rule that asks for `orders:read` on a get and `orders:write` on every write: a token with neither. -/
def polR : Conf := { pol := some fun _ op _ _ => match op with
  | .get _ => .insufficient ["orders:read"]
  | _ => .insufficient ["orders:write"] }

/-- Rule: "a write on an existing record when the token also lacks the read scope answers 404 without a reason":
under `polR` the actor can get nothing, so a delete of the existing customer `2` answers NotFound with no challenge;
only a create, which has no target to hide, shows the challenge. -/
theorem missing_read_scope_hides_writes :
    sC 2 ≠ none ∧ answer polR 0 sC (.delete 2) = .notFound ∧
    answer polR 0 sC (.create 5 []) = .forbidden (some ["orders:write"]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [answer, reason, shape, pstep, core, W.hooked, noHook, W.old, refusal, W.sees, seen, polR, W.withRefs,
      scopeOf, W.op, W.targeted, W.id, W.new, Guards.all, sC, empty]

/-! ## The Hook's 403 (9.18; L96 `hook_scope_refusal_hides_on_invisible`) -/

/-- A hook's answer since 9.18: the record to write, a refusal (422), or the token scopes it lacks (the 403 with the
`insufficient_scope` challenge). -/
inductive HAns | ok (r : Rec) | invalid | insufficient (sc : List String)

/-- A hook that may answer `InsufficientScope`. -/
abbrev HookS := Actor → Op → Option Rec → Rec → HAns

/-- The hook as `Policy`'s engine sees it: either refusal of the hook is a refusal. -/
def _root_.Z0Laws.Policy.Conf.withHookS (c : Conf) (h : HookS) : Conf :=
  { c with hook := fun a op o n => match h a op o n with
    | .ok r => .ok r
    | _ => .error .invalid }

/-- The scopes the hook asked for, on a write that built a record (with `Old` read raw); none otherwise. -/
def hookReason (h : HookS) (a : Actor) (s : St) (w : W) : Option (List String) :=
  match w.new with
  | some n => match h a w.op (w.old s) n with
    | .insufficient sc => some sc
    | _ => none
  | none => none

/-- z0's answer with such a hook: a target with no row answers NotFound; a hook's scope refusal is a Forbidden carrying
its scopes, remapped as every refusal (the Rule's visibility: NotFound on a row the actor cannot get); any other write
is `answer` (the Rule's reason, if any). The reason of a write is the hook's, else the rule's. -/
noncomputable def answerH (c : Conf) (h : HookS) (a : Actor) (s : St) (w : W) : Resp :=
  match hookReason h a s w with
  | some sc => if w.targeted = true ∧ w.old s = none then .notFound
      else shape (some sc) (refusal Guards.all (c.withHookS h) a s w)
  | none => answer (c.withHookS h) a s w

/-- The control: the hook's challenge answered before the remap. -/
noncomputable def answerHEarly (c : Conf) (h : HookS) (a : Actor) (s : St) (w : W) : Resp :=
  match hookReason h a s w with
  | some sc => if w.targeted = true ∧ w.old s = none then .notFound else .forbidden (some sc)
  | none => answer (c.withHookS h) a s w

lemma seen_withHookS (g : Guards) (c : Conf) (h : HookS) (a : Actor) (s : St) :
    seen g (c.withHookS h) a s = seen g c a s := rfl

lemma answerH_invisible {c : Conf} {h : HookS} {a : Actor} {s : St} {w : W} (ht : w.targeted = true)
    (hv : seen Guards.all c a s w.id = none) (hws : WritesSeen c a w.op) : answerH c h a s w = .notFound := by
  unfold answerH
  rcases hookReason h a s w with _ | sc
  · simp only [answer, invisible_target_ws (c := c.withHookS h) ht hv hws, shape]
  · simp only; split_ifs
    · rfl
    · simp [refusal, Guards.all_hide, ht, seen_withHookS, hv, shape]

/-- Rule: "a Hook may refuse with `InsufficientScope`; the Rule's visibility applies to its 403 as to the Rule's own":
first, two states that agree on what the actor can get, under a rule that lets it write only what it can get, give a
write the same NotFound and the same Forbidden with the same reason, whatever the hook answers; second, for every rule
and hook, a write of a row the actor cannot get is never a Forbidden (so never a challenge, the hook's included), and
the absent id answers NotFound. -/
theorem hook_scope_refusal_hides_on_invisible {c : Conf} {h : HookS} {a : Actor} {s t : St} :
    (∀ w, seen Guards.all c a s = seen Guards.all c a t → WritesSeen c a w.op →
      (answerH c h a s w = .notFound ↔ answerH c h a t w = .notFound) ∧
      ∀ x, (answerH c h a s w = .forbidden x ↔ answerH c h a t w = .forbidden x)) ∧
    (∀ w, w.targeted = true → seen Guards.all c a s w.id = none →
      (∀ x, answerH c h a s w ≠ .forbidden x) ∧ answerH c h a (Function.update s w.id none) w = .notFound) := by
  refine ⟨fun w hseen hws => ?_, fun w ht hv => ⟨fun x hx => ?_, ?_⟩⟩
  · by_cases hB : w.targeted = true ∧ seen Guards.all c a s w.id = none
    · have hBt : seen Guards.all c a t w.id = none := hseen ▸ hB.2
      rw [answerH_invisible hB.1 hB.2 hws, answerH_invisible hB.1 hBt hws]
      exact ⟨Iff.rfl, fun x => Iff.rfl⟩
    · have ho : w.old s = w.old t := old_eq_of_seen (c := c) hseen hB
      have hr : hookReason h a s w = hookReason h a t w := by simp only [hookReason, ho]
      have hf : refusal Guards.all (c.withHookS h) a s w = refusal Guards.all (c.withHookS h) a t w := by
        unfold refusal; rw [seen_withHookS, seen_withHookS, hseen]
      unfold answerH
      rw [hr]
      rcases hookReason h a t w with _ | sc
      · exact (scope_refusal_hides_on_invisible (c := c.withHookS h)).1 w hseen hws
      · simp [ho, hf]
  · unfold answerH at hx
    rcases hrs : hookReason h a s w with _ | sc <;> rw [hrs] at hx
    · exact ((scope_refusal_hides_on_invisible (c := c.withHookS h) (t := t)).2 w ht hv).1 x hx
    · simp only at hx; split_ifs at hx
      simp [refusal, Guards.all_hide, ht, seen_withHookS, hv, shape] at hx
  · have hold : w.old (Function.update s w.id none) = none := by simp [W.old, ht]
    unfold answerH
    rcases hookReason h a (Function.update s w.id none) w with _ | sc
    · simp [answer, pstep, ht, hold, shape]
    · simp [ht, hold]

/-- A rule whose get scope hides record `1` and that allows every write. -/
def polH : Conf := { pol := some fun _ op _ _ => match op with
  | .get _ => .scope hide1
  | _ => .scope fun _ _ => True }

/-- A hook that asks for the scope `orders:write` on every record. -/
def hkS : HookS := fun _ _ _ _ => .insufficient ["orders:write"]

/-- Witness: a replace of the visible customer `2` answers Forbidden with the hook's challenge. Control: "the hook's
challenge shown before the remap tells an invisible record from an absent one": with `answerHEarly` a replace of the
hidden order `1` of `sOC` answers Forbidden with `orders:write`, of the absent `1` of `sC` NotFound; `answerH` answers
NotFound in both. -/
theorem hook_scope_reason_unhidden :
    answerH polH hkS 0 sOC (.replace 2 []) = .forbidden (some ["orders:write"]) ∧
    answerHEarly polH hkS 0 sOC (.replace 1 [2]) = .forbidden (some ["orders:write"]) ∧
    answerHEarly polH hkS 0 sC (.replace 1 [2]) = .notFound ∧
    answerH polH hkS 0 sOC (.replace 1 [2]) = .notFound ∧ answerH polH hkS 0 sC (.replace 1 [2]) = .notFound := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [answerH, answerHEarly, hookReason, hkS, answer, reason, shape, pstep, core, W.hooked, W.old, refusal, W.sees,
      seen, polH, hide1, scopeOf, W.op, W.targeted, W.id, W.new, Guards.all, sOC, sC, empty, Conf.withHookS]

/-! ## One challenge (L116, MCP-AUTH index-38)

A write may ask several times: a move plus another edit asks the rule for the move and for the plain edit, and the
built-in token check (`CheckScopes`) needs a scope for each. An engine that names the first failure only sends the
client through one step-up per missing scope. z0 asks the rule for every ask first (a denial stays a denial), then
refuses once with the union: every scope a rule asked for, then every built-in scope the token lacks.

`Ask`: what one ask of a write is (the rule, read against the token's scopes, and the built-in scopes it needs).
`oneChallenge m`: z0's answer, `m` the cap (`model.MaxScopes`). `InsufficientScope()` with no scopes is a plain denial
(`isDeny`). A union longer than `m` is a plain denial, never truncated: a truncated challenge would send the client
through a second step-up.

Laws: `challenge_covers_builtin` (the token extended by the challenge passes the built-in check of every ask),
`one_challenge_suffices` (and, under rules that keep their word, `Honest`, the retry with that token is accepted),
`denial_wins` (a denying ask is a denial whatever the others lack: never a challenge), `over_cap_denied` (a union
longer than the cap is a denial, not a shorter challenge). Witness: `one_challenge_seen` (the move-plus-edit challenge
names both scopes; a rule's scope and a built-in need come in one challenge, every rule's scopes before every built-in
need, across asks; the empty `InsufficientScope()` is a denial; over the cap is a denial). `admin_or_empty_honest`: a
rule answering `InsufficientScope()` is `Honest`. Control: `first_failure_incremental` (the engine that names the first
failure only: its retry is challenged again, for two built-in needs and for a rule's scope before a built-in need).

What the Go must match: the challenge is deduplicated (here `List.dedup`, which keeps the last of equal scopes; the
Go keeps the first, and the witnesses have no duplicate), every rule's `InsufficientScope` scopes in ask order, then
every ask's lacking built-in scopes in ask order; longer than `model.MaxScopes` it is a plain 403, never truncated;
every rule of the write is asked before any token check; `Honest` is the user's rule's contract (it asks for what it
then accepts, and more scope never turns an allow into a refusal), a docs line, not a check z0 can make. Not modelled:
the remap (above: the challenge shows only on a visible row's Forbidden), the header's text, how a scope is compared.
-/

namespace Challenge

/-- A rule's answer to one ask, read against the token's scopes. -/
inductive RuleAns | allow | deny | insufficient (sc : List String)
  deriving DecidableEq

/-- One ask of a write: the rule (a function of the token's scopes) and the built-in scopes it needs. -/
structure Ask where
  rule : List String → RuleAns
  need : List String

/-- A denial, or `InsufficientScope()` with no scopes (refused at the call: a plain 403). -/
def isDeny : RuleAns → Bool
  | .deny => true
  | .insufficient [] => true
  | _ => false

/-- The scopes a rule's answer asks for. -/
def ruleScopes : RuleAns → List String
  | .insufficient sc => sc
  | _ => []

/-- The built-in scopes an ask needs that the token `t` lacks. -/
def missing (t : List String) (a : Ask) : List String := a.need.filter (· ∉ t)

/-- The built-in check of an ask passes for the token `t`. -/
def passes (t : List String) (a : Ask) : Prop := ∀ x ∈ a.need, x ∈ t

/-- The one challenge: every scope a rule asked for, then every built-in scope lacking, over all asks, without
duplicates. -/
def challengeOf (t : List String) (asks : List Ask) : List String :=
  (asks.flatMap (fun a => ruleScopes (a.rule t)) ++ asks.flatMap (missing t)).dedup

inductive Out | ok | denied | challenge (sc : List String)
  deriving DecidableEq

/-- z0's answer to a write of the asks `asks` by a token with scopes `t`, the challenge capped at `m` scopes. -/
def oneChallenge (m : Nat) (t : List String) (asks : List Ask) : Out :=
  if asks.any fun a => isDeny (a.rule t) then .denied
  else if m < (challengeOf t asks).length then .denied
  else match challengeOf t asks with
    | [] => .ok
    | sc => .challenge sc

/-- The engine of the control: each ask in order, the rule first, then the first built-in scope lacking. -/
def firstFailure (t : List String) : List Ask → Out
  | [] => .ok
  | a :: as =>
    if isDeny (a.rule t) then .denied
    else match a.rule t, missing t a with
      | .insufficient sc, _ => .challenge sc
      | _, x :: _ => .challenge [x]
      | _, [] => firstFailure t as

/-- A rule that keeps its word: more scope never turns an allow into anything else, and a token holding the scopes it
asked for (a non-empty `InsufficientScope`; the empty one is a denial) is allowed. -/
def Honest (r : List String → RuleAns) : Prop :=
  ∀ t t' : List String, (∀ x ∈ t, x ∈ t') →
    (r t = .allow → r t' = .allow) ∧
      ∀ sc, sc ≠ [] → r t = .insufficient sc → (∀ x ∈ sc, x ∈ t') → r t' = .allow

lemma oneChallenge_challenge {m : Nat} {t : List String} {asks : List Ask} {sc : List String}
    (h : oneChallenge m t asks = .challenge sc) :
    (∀ a ∈ asks, isDeny (a.rule t) = false) ∧ challengeOf t asks = sc := by
  unfold oneChallenge at h
  split_ifs at h with hd hm
  · simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hd
    refine ⟨hd, ?_⟩
    split at h
    · cases h
    · cases h; rfl

lemma mem_challengeOf {t : List String} {asks : List Ask} {a : Ask} (ha : a ∈ asks) {x : String}
    (hx : x ∈ ruleScopes (a.rule t) ∨ x ∈ missing t a) : x ∈ challengeOf t asks := by
  simp only [challengeOf, List.mem_dedup, List.mem_append, List.mem_flatMap]
  rcases hx with hx | hx
  · exact Or.inl ⟨a, ha, hx⟩
  · exact Or.inr ⟨a, ha, hx⟩

/-- Law: the token extended by the one challenge passes the built-in check of every ask of the write. -/
theorem challenge_covers_builtin {m : Nat} {t : List String} {asks : List Ask} {sc : List String}
    (h : oneChallenge m t asks = .challenge sc) : ∀ a ∈ asks, passes (t ++ sc) a := by
  obtain ⟨-, hc⟩ := oneChallenge_challenge h
  intro a ha x hx
  by_cases hxt : x ∈ t
  · exact List.mem_append_left _ hxt
  · refine List.mem_append_right _ (hc ▸ mem_challengeOf ha (Or.inr ?_))
    simp [missing, hx, hxt]

/-- Rule (index-38): "one challenge names every scope the write needs": when z0 answers a write with the challenge
`sc`, the token extended by `sc` passes the built-in check of every ask, and, when every rule of the write keeps its
word, the same write by that token is accepted: one step-up suffices. -/
theorem one_challenge_suffices {m : Nat} {t : List String} {asks : List Ask} {sc : List String}
    (hon : ∀ a ∈ asks, Honest a.rule) (h : oneChallenge m t asks = .challenge sc) :
    (∀ a ∈ asks, passes (t ++ sc) a) ∧ oneChallenge m (t ++ sc) asks = .ok := by
  have hp := challenge_covers_builtin h
  obtain ⟨hnd, hc⟩ := oneChallenge_challenge h
  have hsub : ∀ x ∈ t, x ∈ t ++ sc := fun x hx => List.mem_append_left _ hx
  have hallow : ∀ a ∈ asks, a.rule (t ++ sc) = .allow := by
    intro a ha
    have hd := hnd a ha
    rcases hr : a.rule t with _ | _ | sc'
    · exact ((hon a ha) t _ hsub).1 hr
    · simp [hr, isDeny] at hd
    · have hne : sc' ≠ [] := by rintro rfl; simp [hr, isDeny] at hd
      refine ((hon a ha) t _ hsub).2 sc' hne hr fun x hx =>
        List.mem_append_right _ (hc ▸ mem_challengeOf ha (Or.inl ?_))
      simp [hr, ruleScopes, hx]
  have hnil : challengeOf (t ++ sc) asks = [] := by
    simp only [challengeOf, List.dedup_eq_nil, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨fun a ha => by simp [hallow a ha, ruleScopes], fun a ha => ?_⟩
    simp only [missing, List.filter_eq_nil_iff, decide_eq_true_eq, not_not]
    exact hp a ha
  have hnd' : ¬ (asks.any fun a => isDeny (a.rule (t ++ sc))) = true := by
    simp only [List.any_eq_true, not_exists, not_and]
    intro a ha; simp [hallow a ha, isDeny]
  exact ⟨hp, by simp [oneChallenge, hnd', hnil]⟩

/-- Law: "a denial stays a denial": an ask whose rule denies makes the write a denial, whatever the other asks lack. -/
theorem denial_wins {m : Nat} {t : List String} {asks : List Ask} {a : Ask} (ha : a ∈ asks)
    (hd : isDeny (a.rule t) = true) : oneChallenge m t asks = .denied := by
  have : (asks.any fun a => isDeny (a.rule t)) = true := List.any_eq_true.2 ⟨a, ha, hd⟩
  simp [oneChallenge, this]

/-- Law: "never truncated": a union longer than the cap is a plain denial, never a shorter challenge (which would
make the retry be challenged again). -/
theorem over_cap_denied {m : Nat} {t : List String} {asks : List Ask} (hm : m < (challengeOf t asks).length) :
    oneChallenge m t asks = .denied := by
  unfold oneChallenge; split_ifs <;> rfl

/-- A rule that asks for the scope `x`: allowed with it, else `InsufficientScope(x)`. -/
def needs (x : String) (t : List String) : RuleAns := if x ∈ t then .allow else .insufficient [x]

lemma needs_honest (x : String) : Honest (needs x) := by
  intro t t' hs
  refine ⟨fun h => ?_, fun sc _ h hsc => ?_⟩
  · unfold needs at h ⊢; split_ifs at h with hx; simp [hs x hx]
  · unfold needs at h ⊢; split_ifs at h with hx; cases h; simp [hsc x (by simp)]

lemma allow_honest : Honest fun _ => .allow := fun _ _ _ => ⟨fun _ => rfl, fun _ _ h => by cases h⟩

/-- "admin, else `InsufficientScope()`" (a plain denial without the scope) keeps its word. -/
theorem admin_or_empty_honest : Honest fun t => if "admin" ∈ t then .allow else .insufficient [] := by
  intro t t' hs
  refine ⟨fun h => ?_, fun sc hne h _ => ?_⟩
  · beta_reduce at h ⊢; split_ifs at h with hx; simp [hs _ hx]
  · beta_reduce at h; split_ifs at h; cases h; exact absurd rfl hne

/-- The move `pay` (built-in scope `orders:pay`) and the plain edit (built-in scope `orders:update`) of one PATCH, the
rule allowing both. -/
def movePlusEdit : List Ask := [⟨fun _ => .allow, ["orders:pay"]⟩, ⟨fun _ => .allow, ["orders:update"]⟩]

/-- Witness (cap 8): a token with neither scope gets ONE challenge naming both, and the retry with them is accepted; a
rule's `InsufficientScope("x:y")` plus a built-in need is one challenge with both, the rule's first; over two asks
the second ask's rule scope `r` still comes before the first ask's built-in need `a`; a rule's denial is a denial
(not the challenge of the other ask); `InsufficientScope()` with no scopes is a denial; the move-plus-edit union under
a cap of 1 is a denial, not the challenge `orders:pay`. -/
theorem one_challenge_seen :
    oneChallenge 8 [] movePlusEdit = .challenge ["orders:pay", "orders:update"] ∧
    oneChallenge 8 ["orders:pay", "orders:update"] movePlusEdit = .ok ∧
    oneChallenge 8 [] [⟨needs "x:y", ["orders:update"]⟩] = .challenge ["x:y", "orders:update"] ∧
    oneChallenge 8 ["x:y", "orders:update"] [⟨needs "x:y", ["orders:update"]⟩] = .ok ∧
    oneChallenge 8 [] [⟨fun _ => .allow, ["a"]⟩, ⟨needs "r", []⟩] = .challenge ["r", "a"] ∧
    oneChallenge 8 [] [⟨fun _ => .allow, ["orders:pay"]⟩, ⟨fun _ => .deny, []⟩] = .denied ∧
    oneChallenge 8 [] [⟨fun _ => .insufficient [], []⟩] = .denied ∧
    oneChallenge 1 [] movePlusEdit = .denied := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Control: "the engine that names the first failure only" fails `one_challenge_suffices`: on the move plus edit,
honest rules, it challenges `orders:pay` alone, and the retry with that scope is challenged again for `orders:update`;
and a rule's `InsufficientScope("x:y")` is answered before the built-in check, so the retry with `x:y` is challenged
again for `orders:update`. -/
theorem first_failure_incremental :
    (∀ a ∈ movePlusEdit, Honest a.rule) ∧
    firstFailure [] movePlusEdit = .challenge ["orders:pay"] ∧
    firstFailure ([] ++ ["orders:pay"]) movePlusEdit = .challenge ["orders:update"] ∧
    ¬ (∀ sc, firstFailure [] movePlusEdit = .challenge sc → firstFailure ([] ++ sc) movePlusEdit = .ok) ∧
    firstFailure [] [⟨needs "x:y", ["orders:update"]⟩] = .challenge ["x:y"] ∧
    firstFailure ([] ++ ["x:y"]) [⟨needs "x:y", ["orders:update"]⟩] = .challenge ["orders:update"] := by
  refine ⟨by simp [movePlusEdit, allow_honest], by decide, by decide, fun h => ?_, by decide, by decide⟩
  have := h ["orders:pay"] (by decide)
  revert this; decide

end Challenge

end Z0Laws.ScopeRefusal

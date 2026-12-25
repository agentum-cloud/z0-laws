import Z0laws.Grants
import Z0laws.Approval
import Z0laws.Kinds

/-!
# Flow: the laws of `contrib/flow`, a definition run by an interpreter over rows (round table 25)

Round table 98: a version is immutable (`Decisions.immutable_resource_constant`), so the digest a confirmation binds is
redundant with the version id; the laws below stay true (`.retire` reads "the pointer leaves v").

A flow is DATA, an immutable JSON definition, run by an interpreter that is a reconciler over rows: each step is one
transaction on the step row, nothing is replayed (docs/round-table-25/synthesis.md; dsl.md 3, engine.md 2-3, ai.md
1-7; round-table-24/synthesis.md). Nodes: `call` (a control of a resource), `wait`, and `agent` (a model step, as in
n8n, that chooses its tool at run time from a static allow-list), with `after`, `if`, `retry` and `timeout` on any
node; `each` (a bounded fan-out) is modelled because the validator's rule names it. Calvin's rulings of 2026-11-30:
an AI may activate a flow (a user may ask it to) and may be a step of one; activation is an ordinary move; and
(docs/deferred.md, "Principal kinds", which replaces round table 25 on activation) the AI may draft, validate,
simulate and REQUEST activation, a high-impact version is activated only with a confirmation by a PERSON (`Kinds`)
bound to the version and its digest, an internal-only flow may be activated by an agent within its person's rights.

Model. A definition (`Def`) is a list of nodes; a node's id is its index. A node has a kind (`call` of a target, a
literal (resource, control) or a path into the run's data; `wait` with a timeout; `agent` with its allow-list of tools,
each marked high-impact or not), the nodes it comes `after`, the maximum of its retry (an agent's call budget) and the
bound of its fan-out (`none`: written without a maximum). `valid` is the validator: every `after` points to an earlier
node (no cycle: the validator's topological numbering), retry and fan-out have a maximum under 10 and 100, a wait has
a timeout, a call's target is a literal. A run (`St`) holds one entry per node: running after `k` activations, done,
skipped, failed. `step` is one transaction: an activation of a ready node (the run has not ended, the node is running,
every node it comes after is done or skipped) with the world's outcome (`ok`, `err`: a failed call, a tick of a wait
with nothing, or an agent's turn that called a tool and goes on, `skip`: its `if` was false); an `err` under the node's
cap (tries or timeout, times fan-out) retries, at the cap the node fails, and a failed node ends the run. Activation
reuses `Approval`'s lifecycle (draft, submitted, approved = active) with a request per event. What a run may do is
`FlowAuthority` (L118): each flow is its own account, judged by the policy rows that name it; activation grants nothing.

Laws.
* `run_terminates`: every run of a valid definition takes at most `budget d` steps (the sum of the caps; an agent's
  tool loop is its call budget), whatever the outcomes; a run that has not ended always has a node ready.
* `targets_in_allowlist`: in a valid definition, every call of every run, under any data at every step (any model
  output included), is in the definition's allow-list (`allow`: its literal call targets and its agents' tools), and
  every agent call of a tool the CATALOGUE marks high-impact (`hi`, set by the module that declares the control, never
  by the flow) was made with a person's confirmation on the step row.
* `run_pins_version`: after any events (edits making new versions, starts, steps of any run), a run keeps its
  version, that version's definition is unchanged, and the run's state is its start stepped by its own steps on that
  definition only. A start pins the latest version.
* `high_impact_needs_bound_confirmation`: with the risk ceiling on, a version that ends active was activated by a
  request holding `flows:activate`, and, if the version is high-impact (`Ver.high`: COMPUTED, some control of its
  allow-list, literal calls included, is high-impact in the catalogue), presenting a confirmation given by a principal
  of kind person (`Kinds.Kind.person`) for exactly its id and definition digest; a low-impact version may be activated
  by an AI on its scope with no confirmation. This person's confirmation is the person-only row of the shipped templates (`Kinds.approve_needs_person`, an instance),
  not a block on a kind (round table 35, L96): an AI activates and publishes alone at low impact, and nowhere else does a
  kind decide. The risk ceiling is a ROW of the policy document (L96b, round table 36): a change of it is a change of
  the document, judged by the meta rows in force BEFORE it (`Kinds.judged_by_predecessor`); whether its writer may
  confirm it alone is the data of those meta rows (`risk_ceiling_off_activates_high` shows what the row, once off,
  opens).
* `ceiling_change_is_rule_change` (L96, L96b): on the machine `CS` (the engine's state, the ceiling row 0 of the
  document in force, and activations reading it), from a document with the ceiling on that passes the lock-out check,
  a high-impact version activated without a bound confirmation implies an applied change that turned the ceiling off,
  satisfying `Kinds.AppOk` under the document before it. Witness `ceiling_change_witness`; data choices
  `ceiling_off_by_its_writer` (refused under separation in the meta rows, accepted under a company of one's) and
  `ceiling_off_by_two_ais` (refused under policy-admin, where a widening is confirmed by a person's `approve`;
  accepted by a document whose meta rows let `activate` confirm it). `CS` abstracts the confirmation to a flag; its
  binding is the two laws above.
* `confirmation_binds_digest`: with the risk ceiling on, a confirmation for another version id or digest, or given by
  an agent or a service, is refused for a high-impact version (a confirmation for version 3 never activates version 4;
  an AI never confirms its own request).
* `no_self_activation`: with the separation-of-duties ceiling on, under the `oversight` Rule of `Kinds` (the
  default), an activating principal that wrote the version (actor or chain, strict sense) is the person whose agents
  alone wrote it (`Kinds.solo_oversight`, reused through `arun_zrule`): the AI that drafted never activates its own
  draft; the person it acts for may.
* `suspend_stops_steps`: over COMMIT order, with each step reading the version row `FOR SHARE`: once a suspend has
  committed (it waits while a step holds the lock), no step commits until an activation, whatever steps read before.
* `step_exactly_once_effect`: over any interleaving of the actions of any number of deliveries of one step (each may
  stop anywhere), whatever the LLM answers: the business write commits at most once, with the stored answer; a stored
  answer never changes; every provider call carries the key (run, step); the LLM calls paid are at most the
  deliveries that read the step row before an answer was stored.
Non-vacuity: `scenA_runs`, `scenA_calls` (and an agent that searches, then pays with a confirmation),
`pinned_witness`, `activation_witness` (the AI activates a low-impact version on its scope; Bob a high-impact one with its bound
confirmation), `person_activates_agent_draft` (both ceilings on: Ana activates the versions her AI drafted; with the
writers recorded strictly, refused), `active_commits`, `crash_pays_documented_duplicate` ("3 requests for 2 keys").
Controls: `unbounded_runs_forever` (a retry or fan-out without a maximum, a wait without a timeout, an agent without a
call budget: refused by the validator, and the same interpreter runs past any bound), `cycle_stuck`,
`target_from_data` (a path target: an LLM answer names `users.create`), `agent_choice_outside_list` (an interpreter
that calls the model's choice as it is: `users.create`, and the payment unconfirmed), `edit_mid_run_changes_run`,
`unbound_confirmation_activates_other_version`, `agent_confirmation_refused` (a confirmation the AI gave itself, bound to the version, accepted by a rule
that does not read the kind), `author_marked_tool_pays` (audit W5: the tool's impact marked by the author), `author_declared_low_activates`
(audit W6: a paying flow declared low by its author), `risk_ceiling_off_activates_high` (the switch; and a request without the scope), `self_activation_ceiling_off`
(the switch), `fresh_login_is_not_a_person` (audit W2, the control of the OLD law "a fresh login is a person", kept:
Bob's MCP client, from an OAuth consent 5 ticks earlier, activates a high-impact flow under that rule; the kind, set
by the issuer, is what tells: `Kinds.kind_narrowing_only`), `stale_status_commits`
(a plain SERIALIZABLE read: the step read `active`, the suspend committed, the step committed after it, with no 40001,
as measured on PostgreSQL 18 by audit L83), `commit_without_if_match_twice`, `key_per_delivery_calls_twice`,
`answer_not_reused_pays_again`.

What these laws do NOT say. That a run ends in a good state (it may fail), or within a time: `budget` counts steps.
That the validator is z0's Go (the cycle rule is modelled as the topological numbering). Anything of `each` beyond its
bound (its items are one counter), of an `if`'s expression, of a sub-flow or of parallel branches. That a
wait-on-record's resource is a literal (a wait has no target here). Which controls are high-impact: the catalogue `hi` is a parameter (every law holds for every catalogue); the
module that declares a control sets it (pay, delete, send outside). A literal high-impact call needs no step
confirmation: the version's confirmation at activation covers it (`Ver.high` counts literal calls). A step's
confirmation is one bit bound in the world to (run, step, tool), NOT to the call's input: a person who confirms "pay
merchant X 10" does not confirm the amount the agent then chooses; the Go must bind the digest of the call's input
too, as activation binds the definition's digest. `Ver.digest` is a number given, not the SHA-256 of the definition,
and a confirmation's single use is not modelled (`Tokens` models the OTP's). `actRule` reads the scope as a `Bool`. The writers of a version are recorded by `Kinds.nv` (the `oversight` Rule): another Rule (`strict`) is
`arunR .strict`, with which Ana cannot activate her AI's draft. That the agent chose well: only that it chose from the list. The catalogue changing under a waiting run.
Who may author (`Grants`). WHO holds a token: `amr` and MFA do not tell it (`amr` says how a login was made, and an
OAuth client's token carries the same); the kind is the issuer's claim (`Kinds`), true of the token, not of the hand
that holds it; the person behind a confirmation is whoever receives the OTP or holds the WebAuthn authenticator, so a
confirmation proves a person only if the AI holds neither (`Tokens`: single use, bounded guesses). The suspended state
and reactivation (the lifecycle is `Approval`'s). That a suspend commits at all (steps that keep the share lock can
delay it). That a provider deduplicates by key, or that the LLM's answer is right. At least once.

The world the Go must make true: the validator refuses exactly what `valid` refuses, at save and at activation; a
step's target is read from the definition, never from data; an agent's choice is checked against the node's
allow-list before the call, and a high-impact tool is called only with a person's confirmation for that (run, step,
tool, digest of the call's input) on the step row; a version's definition is Immutable and a run row holds its version id; every
control's declaration carries the catalogue flag `hi`, read by the validator and by the activate move, and the
version's impact is computed from it; the activate move needs `flows:activate` and passes `actRule` in one transaction (the decision runs `z0/lifecycle`'s `floorCheck`, and the risk and writer ceilings are
read in that transaction; a change of either ceiling is a change of an approval rule, judged by the meta rows before it), and with the
risk ceiling on, for a high-impact version, a confirmation issued for
that version id and the SHA-256 of its definition to a principal whose token's kind is person, single use; with the writer ceiling on it refuses every writer of
the version and their chains except the person `solo_of` names (`Kinds`, world lines); every step's transaction reads the version row `SELECT ... FOR SHARE` (inside
SERIALIZABLE, a row lock on a known row: CLAUDE.md), so a suspend's UPDATE waits for it; the step row is unique on
(run, step), every write of it bumps its version, the commit and the answer's store carry `if_match`, the LLM's answer
is stored before it is used, the provider's key is derived from (run, step) only, never from `Event.ID`.
-/

namespace Z0laws.Flow

/-! ## The definition and the validator -/

/-- A step's target: a literal resource and control, or a path into the run's data (an earlier output, an LLM's
answer included). The validator refuses a path. -/
inductive Target
  | lit (res ctl : Nat)
  | ref (path : Nat)
deriving DecidableEq

/-- A node: a `call` of a target, a `wait` with its timeout in ticks (`none`: written without a timeout), or an
`agent` step: a model that chooses, at each activation, one tool (resource, control) from the STATIC allow-list
written in the definition; its `tries` is its call budget. Whether a tool is high-impact is not the definition's: it is
the catalogue's (`hi`). -/
inductive Kind
  | call (t : Target)
  | wait (timeout : Option Nat)
  | agent (tools : List (Nat × Nat))
deriving DecidableEq

/-- A node of a definition: its kind, the nodes it comes `after` (by index), the maximum of its `retry` (`some 1` is
a node with no retry; `none` a retry written without `max`) and the bound of its fan-out (`some 1` is no fan-out;
`none` an `each` written without `max`). -/
structure Node where
  kind : Kind
  after : List Nat
  tries : Option Nat
  each : Option Nat
deriving DecidableEq

/-- A definition: its nodes, a node's id is its index. -/
abbrev Def := List Node

/-- The ceilings of the validator (dsl.md section 3: 10 tries, 100 items). -/
def maxTries : Nat := 10
def maxEach : Nat := 100

/-- The validator's check of node `i`: it comes after earlier nodes only (no cycle), its retry and its fan-out have a
maximum under the ceiling, a wait has a timeout, and a call's target is a literal. -/
def Node.ok (i : Nat) (n : Node) : Bool :=
  n.after.all (· < i) &&
  (match n.tries with | some k => decide (1 ≤ k ∧ k ≤ maxTries) | none => false) &&
  (match n.each with | some k => decide (1 ≤ k ∧ k ≤ maxEach) | none => false) &&
  (match n.kind with
    | .call (.lit _ _) => true
    | .call (.ref _) => false
    | .wait (some t) => decide (1 ≤ t)
    | .wait none => false
    | .agent _ => true)

/-- The validator: every node passes its check. -/
def valid (d : Def) : Bool := (List.range d.length).all fun i => match d[i]? with
  | some n => n.ok i
  | none => false

theorem valid_node {d : Def} (hv : valid d = true) {i : Nat} {n : Node} (h : d[i]? = some n) : n.ok i = true := by
  have hi : i < d.length := (List.getElem?_eq_some_iff.1 h).1
  have := List.all_eq_true.1 hv i (List.mem_range.2 hi)
  simpa [h] using this

/-- The activations a node may take: its tries (or its timeout's ticks, for a wait) times its fan-out; `none` is no
limit. -/
def cap (n : Node) : Option Nat :=
  match n.each, n.kind with
  | some e, .wait t => t.map (· * e)
  | some e, .call _ => n.tries.map (· * e)
  | some e, .agent _ => n.tries.map (· * e)
  | none, _ => none

theorem cap_pos {i : Nat} {n : Node} (h : n.ok i = true) : ∃ c, cap n = some c ∧ 1 ≤ c := by
  rcases n with ⟨kind, after, tries, each⟩
  simp only [Node.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, ht⟩, he⟩, hk⟩ := h
  rcases each with _ | e <;> simp at he
  rcases kind with t | t | tools
  · rcases tries with _ | k <;> simp at ht
    exact ⟨k * e, by simp [cap], by simpa using Nat.mul_le_mul ht.1 he.1⟩
  · rcases t with _ | t <;> simp at hk
    exact ⟨t * e, by simp [cap], by simpa using Nat.mul_le_mul hk he.1⟩
  · rcases tries with _ | k <;> simp at ht
    exact ⟨k * e, by simp [cap], by simpa using Nat.mul_le_mul ht.1 he.1⟩

/-! ## A run: the interpreter as a reconciler over the step rows -/

/-- The state of a node in a run: `run k` after `k` activations, `done`, `skip` (its `if` was false), `fail`. -/
inductive NS
  | run (k : Nat)
  | done
  | skip
  | fail
deriving DecidableEq

/-- A run's state: one entry per node. -/
abbrev St := List NS

def init (d : Def) : St := d.map fun _ => .run 0

def NS.fin : NS → Bool
  | .run _ => false
  | _ => true

def NS.good : NS → Bool
  | .done | .skip => true
  | _ => false

/-- A run has ended: a node failed (the run fails), or every node is finished. -/
def ended (s : St) : Bool := decide (NS.fail ∈ s) || s.all NS.fin

/-- The outcome of one activation, chosen by the world: the call or the awaited record came (`ok`), it did not or it
failed (`err`: a failed call, or a tick of a wait with nothing), or the node's `if` was false (`skip`). -/
inductive Out
  | ok
  | err
  | skip
deriving DecidableEq

/-- Node `i` may be activated: the run has not ended, the node is not finished, every node it comes after is done
or skipped. -/
def ready (d : Def) (s : St) (i : Nat) : Bool :=
  !ended s && (match s[i]? with | some (NS.run _) => true | _ => false) &&
  (match d[i]? with
    | some n => n.after.all fun j => s[j]?.map NS.good == some true
    | none => false)

/-- One more failed activation after `k`: retried while under the cap, else the node fails. -/
def bump (c : Option Nat) (k : Nat) : NS :=
  match c with
  | some c => if k + 1 < c then .run (k + 1) else .fail
  | none => .run (k + 1)

/-- The entry of node `i` after an activation with outcome `o`, after `k` activations. -/
def after1 (n : Node) (k : Nat) : Out → NS
  | .ok => .done
  | .skip => .skip
  | .err => bump (cap n) k

/-- One step of the interpreter (one transaction of the step row): an activation of node `i` with outcome `o`;
`none` when the node is not ready. -/
def step (d : Def) (s : St) : Nat × Out → Option St
  | (i, o) =>
    if ready d s i then
      match s[i]?, d[i]? with
      | some (NS.run k), some n => some (s.set i (after1 n k o))
      | _, _ => none
    else none

/-- A run: the steps in order, refused as a whole when one is refused. -/
def runs (d : Def) : St → List (Nat × Out) → Option St
  | s, [] => some s
  | s, e :: es => (step d s e).bind fun s' => runs d s' es

/-- The bound of a definition: the sum of its nodes' caps. -/
noncomputable def budget (d : Def) : Nat := ∑ i ∈ Finset.range d.length, ((d[i]?).bind cap).getD 0

/-- The activations an entry has left under a cap. -/
def leftOf : Option NS → Option Nat → Nat
  | some (NS.run k), some c => c - k
  | _, _ => 0

/-- The activations node `i` has left. -/
def left (d : Def) (s : St) (i : Nat) : Nat := leftOf s[i]? ((d[i]?).bind cap)

theorem after1_lt {n : Node} {k c : Nat} (hc : cap n = some c) (hk : k < c) (o : Out) :
    leftOf (some (after1 n k o)) (some c) < leftOf (some (NS.run k)) (some c) ∧
    ∀ k', after1 n k o = NS.run k' → k' < c := by
  cases o <;> simp only [after1, bump, hc, leftOf]
  · exact ⟨by omega, fun _ h => by cases h⟩
  · split_ifs with h
    · exact ⟨by simp only; omega, fun _ h' => by cases h'; exact h⟩
    · exact ⟨by simp only; omega, fun _ h' => by cases h'⟩
  · exact ⟨by omega, fun _ h => by cases h⟩

noncomputable def pot (d : Def) (s : St) : Nat := ∑ i ∈ Finset.range d.length, left d s i

/-- The run invariant: one entry per node, and a node still running has activations left. -/
def Inv (d : Def) (s : St) : Prop :=
  s.length = d.length ∧ ∀ (i k c : Nat), s[i]? = some (NS.run k) → (d[i]?).bind cap = some c → k < c

theorem inv_init {d : Def} (hv : valid d = true) : Inv d (init d) := by
  refine ⟨by simp [init], fun i k c hs hc => ?_⟩
  simp only [init, List.getElem?_map] at hs
  cases hd : d[i]? with
  | none => simp [hd] at hs
  | some n =>
    simp [hd] at hs hc
    obtain ⟨c', hc', h1⟩ := cap_pos (valid_node hv hd)
    rw [hc'] at hc; cases hc; omega

theorem pot_init (d : Def) : pot d (init d) = budget d := by
  unfold pot budget
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < d.length := Finset.mem_range.1 hi
  simp only [left, leftOf, init, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
  cases (some d[i]).bind cap <;> simp

theorem step_inv {d : Def} (hv : valid d = true) {s s' : St} {e : Nat × Out} (hi : Inv d s)
    (h : step d s e = some s') : Inv d s' ∧ pot d s' < pot d s := by
  obtain ⟨i, o⟩ := e
  simp only [step] at h
  split at h
  · split at h
    · rename_i k n hs hn
      cases h
      have hlen : i < s.length := (List.getElem?_eq_some_iff.1 hs).1
      obtain ⟨c, hc, _⟩ := cap_pos (valid_node hv hn)
      have hk : k < c := hi.2 i k c hs (by simp [hn, hc])
      have hdc : (d[i]?).bind cap = some c := by simp [hn, hc]
      have key := after1_lt hc hk o
      refine ⟨⟨by simp [hi.1], fun j k' c' hj hc' => ?_⟩, ?_⟩
      · rw [List.getElem?_set] at hj
        split_ifs at hj with hij
        · subst hij
          simp only [Option.some.injEq] at hj
          rw [hdc] at hc'; cases hc'
          exact key.2 k' hj
        · exact hi.2 j k' c' hj hc'
      · unfold pot
        apply Finset.sum_lt_sum
        · intro j _
          unfold left
          rw [List.getElem?_set]
          split_ifs with hij
          · subst hij
            simp only [hs, hdc]
            exact key.1.le
          · exact le_refl _
        · refine ⟨i, Finset.mem_range.2 (hi.1 ▸ hlen), ?_⟩
          unfold left
          rw [List.getElem?_set]
          simp only [hs, hdc, hlen, ↓reduceIte]
          exact key.1
    · cases h
  · cases h

theorem runs_bound {d : Def} (hv : valid d = true) : ∀ (es : List (Nat × Out)) (s s' : St), Inv d s → runs d s es = some s' →
    Inv d s' ∧ es.length + pot d s' ≤ pot d s := by
  intro es
  induction es with
  | nil => intro s s' hi h; cases h; exact ⟨hi, by simp⟩
  | cons e es ih =>
    intro s s' hi h
    simp only [runs] at h
    cases hs : step d s e with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨hi1, hlt⟩ := step_inv hv hi hs
      obtain ⟨hi', hle⟩ := ih s1 s' hi1 h
      exact ⟨hi', by simp; omega⟩

open Classical in
/-- Progress: a valid definition's run that has not ended has a node ready, whatever the outcome. -/
theorem progress {d : Def} (hv : valid d = true) {s : St} (hlen : s.length = d.length) (hne : ended s = false) :
    ∃ i, ∀ o, step d s (i, o) ≠ none := by
  simp only [ended, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false] at hne
  obtain ⟨hnf, x, hx, hxf⟩ := hne
  have hex : ∃ i, i < s.length ∧ ∃ k, s[i]? = some (NS.run k) := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    cases hxi : s[i] with
    | run k => exact ⟨i, hi, k, by simp [hi, hxi]⟩
    | _ => simp [hxi, NS.fin] at hxf
  obtain ⟨i, ⟨hi, k, hk⟩, hmin⟩ : ∃ i, (i < s.length ∧ ∃ k, s[i]? = some (NS.run k)) ∧
      ∀ j < i, ¬ (j < s.length ∧ ∃ k, s[j]? = some (NS.run k)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hd : i < d.length := hlen ▸ hi
  obtain ⟨n, hn⟩ : ∃ n, d[i]? = some n := ⟨d[i], List.getElem?_eq_getElem hd⟩
  have hok := valid_node hv hn
  have haft : ∀ j ∈ n.after, j < i := by
    simp only [Node.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1
  refine ⟨i, fun o => ?_⟩
  have hend : ended s = false := by
    simp only [ended, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false]
    exact ⟨hnf, x, hx, hxf⟩
  have hready : ready d s i = true := by
    simp only [ready, hend, hk, hn, Bool.not_false, Bool.true_and, List.all_eq_true]
    intro j hj
    · have hji := haft j hj
      have hjl : j < s.length := by omega
      have hnot := hmin j hji
      cases hsj : s[j] with
      | run k' => exact absurd ⟨hjl, k', by simp [hjl, hsj]⟩ hnot
      | fail => exact absurd (hsj ▸ List.getElem_mem hjl) hnf
      | done => simp [hjl, hsj, NS.good]
      | skip => simp [hjl, hsj, NS.good]
  simp [step, hready, hk, hn]

/-- Rule: "every run of a definition accepted by the validator ends: no cycles, a retry has a maximum, a fan-out is
bounded, a wait has a timeout". Every run of a valid definition takes at most `budget d` steps (the sum of its
nodes' tries times fan-out, and of its waits' timeouts), whatever the outcomes the world gives; and a run that has
not ended always has a node ready, whatever the outcome, so it is never stuck: a run that can go no further has
ended. -/
theorem run_terminates {d : Def} (hv : valid d = true) :
    (∀ (es : List (Nat × Out)) (s : St), runs d (init d) es = some s → es.length ≤ budget d) ∧
    (∀ (es : List (Nat × Out)) (s : St), runs d (init d) es = some s → ended s = false →
      ∃ i, ∀ o, step d s (i, o) ≠ none) := by
  refine ⟨fun es s h => ?_, fun es s h hne => ?_⟩
  · have := (runs_bound hv es _ s (inv_init hv) h).2
    rw [pot_init] at this; omega
  · exact progress hv (runs_bound hv es _ s (inv_init hv) h).1.1 hne

/-! ### Witness and controls of `run_terminates` -/

/-- Scenario A: create the invoice (resource 1, control 1), send it with up to three tries, then wait 14 ticks for
the payment record. -/
def scenA : Def :=
  [⟨.call (.lit 1 1), [], some 1, some 1⟩, ⟨.call (.lit 1 2), [0], some 3, some 1⟩, ⟨.wait (some 14), [1], some 1, some 1⟩]

/-- Non-vacuity: scenario A is valid, its bound is 18, and a run with a failed send and an empty tick ends with every
node done; a run whose send fails three times ends failed, and nothing more is ready. -/
theorem scenA_runs :
    valid scenA = true ∧ budget scenA = 18 ∧
    runs scenA (init scenA) [(0, .ok), (1, .err), (1, .ok), (2, .err), (2, .ok)] = some [.done, .done, .done] ∧
    ended [.done, .done, .done] = true ∧
    runs scenA (init scenA) [(0, .ok), (1, .err), (1, .err), (1, .err)] = some [.done, .fail, .run 0] ∧
    ended [.done, .fail, .run 0] = true ∧ (List.range 3).all (fun i => !ready scenA [.done, .fail, .run 0] i) = true := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [budget, scenA, Finset.sum_range_succ, cap]

/-- A node with no cap and nothing before it runs for ever on errors. -/
theorem uncapped_runs (n : Node) (hc : cap n = none) (ha : n.after = []) :
    ∀ N k, runs [n] [NS.run k] (List.replicate N (0, .err)) = some [NS.run (k + N)] := by
  intro N
  induction N with
  | zero => intro k; rfl
  | succ N ih =>
    intro k
    have : step [n] [NS.run k] (0, .err) = some [NS.run (k + 1)] := by
      simp [step, ready, ended, NS.fin, ha, after1, bump, hc]
    simp only [List.replicate_succ, runs, this, Option.bind_some, ih]
    congr 3; omega

/-- The three unbounded nodes the validator refuses: a retry with no `max`, a fan-out with no `max`, a wait with no
timeout. -/
def noMax : Node := ⟨.call (.lit 1 1), [], none, some 1⟩
def noEachMax : Node := ⟨.call (.lit 1 1), [], some 3, none⟩
def noTimeout : Node := ⟨.wait none, [], some 1, some 1⟩
/-- An agent step with no call budget: an unbounded tool loop. -/
def noBudget : Node := ⟨.agent [(1, 1)], [], none, some 1⟩

/-- Control: "a retry without a maximum, a fan-out without a bound, a wait without a timeout, an agent's tool loop
without a call budget": each is refused by the validator, and the same interpreter runs it longer than any bound. -/
theorem unbounded_runs_forever :
    valid [noMax] = false ∧ valid [noEachMax] = false ∧ valid [noTimeout] = false ∧ valid [noBudget] = false ∧
    ∀ B, ∀ n ∈ [noMax, noEachMax, noTimeout, noBudget], ∃ es s, runs [n] (init [n]) es = some s ∧ B < es.length ∧
      ended s = false := by
  refine ⟨by decide, by decide, by decide, by decide, fun B n hn =>
    ⟨List.replicate (B + 1) (0, .err), [NS.run (0 + (B + 1))], ?_, by simp, by simp [ended, NS.fin]⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> exact uncapped_runs _ (by rfl) rfl _ 0

/-- Two nodes, each after the other. -/
def cyc : Def := [⟨.call (.lit 1 1), [1], some 1, some 1⟩, ⟨.call (.lit 1 2), [0], some 1, some 1⟩]

/-- Control: "a cycle": refused by the validator, and its run is stuck at the start: not ended, and no node is ever
ready, so it never ends. -/
theorem cycle_stuck : valid cyc = false ∧ ended (init cyc) = false ∧ ∀ i o, step cyc (init cyc) (i, o) = none := by
  refine ⟨by decide, by decide, fun i o => ?_⟩
  rcases i with _ | _ | i
  · simp [step, ready, cyc, init, ended, NS.fin, NS.good]
  · simp [step, ready, cyc, init, ended, NS.fin, NS.good]
  · simp [step, ready, cyc, init]

/-! ## `targets_in_allowlist` -/

/-- The definition's allow-list: the literal targets of its calls and the tools listed by its agent steps (what its
grant asks). A finite list, written in the definition. -/
def allow (d : Def) : List (Nat × Nat) :=
  d.flatMap fun n => match n.kind with
    | .call (.lit r c) => [(r, c)]
    | .agent tools => tools
    | _ => []

/-- The tool `ch` is in the agent's list. -/
def inTools (ch : Nat × Nat) (tools : List (Nat × Nat)) : Bool := decide (ch ∈ tools)

/-- The catalogue's flag of a control: high-impact (it can pay, delete, send outside). The module that declares the
control sets it; a flow never does. A parameter: every law holds for every catalogue. -/
abbrev Catalogue := Nat × Nat → Bool

/-- The call an activation of node `n` makes, under the run's data `D` (a path's value; an agent's choice is `D 0`,
the model's output) and `cf` (a person's confirmation of this call is on the step row). `chk`: the interpreter keeps
an agent's choice to its allow-list and asks a confirmation for a high-impact tool (z0); without it the model's
choice is called as it is. -/
def callOf (hi : Catalogue) (chk : Bool) (D : Nat → Nat × Nat) (cf : Bool) (n : Node) : Option (Nat × Nat) :=
  match n.kind with
  | .call (.lit r c) => some (r, c)
  | .call (.ref p) => some (D p)
  | .wait _ => none
  | .agent tools =>
    if !chk || (inTools (D 0) tools && (!hi (D 0) || cf)) then some (D 0) else none

/-- The call is an agent's call of a high-impact tool (a literal high-impact call is covered by the version's
confirmation at activation: `Ver.high`). -/
def highAt (hi : Catalogue) (n : Node) (c : Nat × Nat) : Bool :=
  match n.kind with
  | .agent _ => hi c
  | _ => false

/-- An event of a run: the node, the outcome, the data, a person's confirmation on the step row. -/
abbrev Ev := Nat × Out × (Nat → Nat × Nat) × Bool

/-- The calls a run makes, each with its confirmation and whether it is an agent's high-impact call: each accepted
activation that is not a skip makes its node's call; the run stops at a refused step. -/
def callsRun (hi : Catalogue) (chk : Bool) (d : Def) : St → List Ev → List ((Nat × Nat) × Bool × Bool)
  | _, [] => []
  | s, (i, o, D, cf) :: es => match step d s (i, o) with
    | none => []
    | some s' => (if o = .skip then [] else
        ((d[i]?).bind fun n => (callOf hi chk D cf n).map fun c => (c, cf, highAt hi n c)).toList) ++ callsRun hi chk d s' es

theorem inTools_mem {ch : Nat × Nat} {tools : List (Nat × Nat)} (h : inTools ch tools = true) : ch ∈ tools :=
  of_decide_eq_true h

/-- Rule: "an agent step may choose its tool at run time, but only from a static allow-list of controls in the
definition; nothing an LLM or any run-time value produces names a control outside it; a high-impact tool needs a
person's confirmation". In a valid definition, every call of every run, under any data at every step (any model
output included), is a member of the definition's allow-list, and every agent call of a tool the catalogue marks
high-impact was made with a confirmation on the step row. (A call node's target is a literal; the call budget is the
agent's `tries`, so `run_terminates` covers its tool loop.) -/
theorem targets_in_allowlist (hi : Catalogue) {d : Def} (hv : valid d = true) :
    ∀ (es : List Ev) (s : St) x, x ∈ callsRun hi true d s es → x.1 ∈ allow d ∧ (x.2.2 = true → x.2.1 = true) := by
  intro es
  induction es with
  | nil => intro s x h; simp [callsRun] at h
  | cons e es ih =>
    obtain ⟨i, o, D, cf⟩ := e
    intro s x h
    simp only [callsRun] at h
    split at h
    · simp at h
    · rename_i s' _
      rcases List.mem_append.1 h with h | h
      · split_ifs at h
        · simp at h
        · cases hn : d[i]? with
          | none => simp [hn] at h
          | some n =>
            simp only [hn, Option.bind_some, Option.mem_toList, Option.map_eq_some_iff] at h
            obtain ⟨c, hc, rfl⟩ := h
            have hok := valid_node hv hn
            have hmem : n ∈ d := List.mem_of_getElem? hn
            rcases n with ⟨kind, after, tries, each⟩
            rcases kind with (⟨r, ct⟩ | p) | t | tools
            · simp only [callOf, Option.some.injEq] at hc; subst hc
              exact ⟨List.mem_flatMap.2 ⟨_, hmem, by simp⟩, by simp [highAt]⟩
            · simp [Node.ok] at hok
            · simp [callOf] at hc
            · simp only [callOf, Bool.not_true, Bool.false_or] at hc
              split_ifs at hc with hk
              · cases hc
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
                refine ⟨List.mem_flatMap.2 ⟨_, hmem, inTools_mem hk.1⟩, fun hh => ?_⟩
                simp only [highAt] at hh
                rcases hk.2 with h1 | h1
                · rw [h1] at hh; cases hh
                · exact h1
      · exact ih s' x h

/-- A definition whose call names its target by a path into the data. -/
def byRef : Def := [⟨.call (.ref 0), [], some 1, some 1⟩]

/-- An agent step that may search merchants (resource 2, control 1) or pay (resource 3, control 1, high-impact),
with a budget of 4 calls. -/
def agentFlow : Def := [⟨.agent [(2, 1), (3, 1)], [], some 4, some 1⟩]

/-- The catalogue of the examples: paying (resource 3, control 1) is high-impact. -/
def cat : Catalogue := fun c => decide (c = (3, 1))

/-- Control: "a target resolved from data": the validator refuses it, and the interpreter, given an LLM answer that
names `users.create` (resource 9, control 9), calls it, though the allow-list is empty. -/
theorem target_from_data :
    valid byRef = false ∧ allow byRef = [] ∧
      (callsRun cat true byRef (init byRef) [(0, .ok, fun _ => (9, 9), false)]).map Prod.fst = [(9, 9)] := by
  refine ⟨by decide, by decide, ?_⟩
  simp [callsRun, step, ready, byRef, init, ended, NS.fin, callOf]

/-- Control: "a model-chosen control outside the list" and "a high-impact tool unconfirmed": an interpreter that calls
the agent's choice as it is calls `users.create` and the unconfirmed payment; z0's calls neither. -/
theorem agent_choice_outside_list :
    (callsRun cat false agentFlow (init agentFlow)
      [(0, .err, fun _ => (9, 9), false), (0, .err, fun _ => (3, 1), false)]).map Prod.fst = [(9, 9), (3, 1)] ∧
    (callsRun cat true agentFlow (init agentFlow)
      [(0, .err, fun _ => (9, 9), false), (0, .err, fun _ => (3, 1), false)]) = [] := by
  decide

/-- Control (audit W5): "the author marks the tool": with the high-impact flag taken from the definition's author (here
every tool marked low, as an AI drafting may write), the agent pays with no confirmation; with the catalogue's flag
(z0), the unconfirmed payment is not called. -/
theorem author_marked_tool_pays :
    callsRun (fun _ => false) true agentFlow (init agentFlow) [(0, .ok, fun _ => (3, 1), false)] =
      [((3, 1), false, false)] ∧
    callsRun cat true agentFlow (init agentFlow) [(0, .ok, fun _ => (3, 1), false)] = [] := by
  decide

/-- Non-vacuity: scenario A's run calls its two literal targets, under data that names another; the agent searches,
then pays with a person's confirmation. -/
theorem scenA_calls :
    (callsRun cat true scenA (init scenA)
      [(0, .ok, fun _ => (9, 9), false), (1, .ok, fun _ => (9, 9), false), (2, .ok, fun _ => (9, 9), false)]).map
      Prod.fst = [(1, 1), (1, 2)] ∧ allow scenA = [(1, 1), (1, 2)] ∧ valid agentFlow = true ∧
    callsRun cat true agentFlow (init agentFlow) [(0, .err, fun _ => (2, 1), false), (0, .ok, fun _ => (3, 1), true)] =
      [((2, 1), false, false), ((3, 1), true, true)] := by
  decide

/-! ## `run_pins_version` -/

/-- The flow's rows: its versions (a version's id is its index), the runs (each pinned to a version, with its state)
and the next run id. -/
structure Sys where
  vers : List Def
  runs : Nat → Option (Nat × St)
  next : Nat

/-- An edit of the flow (it makes a version), the start of a run, a step of run `r`. -/
inductive SEv
  | edit (d : Def)
  | start
  | step (r : Nat) (e : Nat × Out)

/-- The engine's two choices the controls vary: what an edit does to the versions, and which definition a step of a
run pinned to version `v` executes. -/
structure Eng where
  edit : List Def → Def → List Def
  pick : List Def → Nat → Option Def

/-- z0's engine: an edit appends a version (versions are immutable), a step executes its run's pinned version. -/
def zEng : Eng := ⟨fun vs d => vs ++ [d], fun vs v => vs[v]?⟩

/-- A run's step on its definition; a refused step changes nothing (the redelivery finds it refused). -/
def stepOr (d : Def) (st : St) (e : Nat × Out) : St := (step d st e).getD st

/-- One event; a start pins the latest version. -/
def sstep (g : Eng) (S : Sys) : SEv → Sys
  | .edit d => { S with vers := g.edit S.vers d }
  | .start => match S.vers.getLast? with
    | some d => { S with runs := Function.update S.runs S.next (some (S.vers.length - 1, init d)), next := S.next + 1 }
    | none => S
  | .step r e => match S.runs r with
    | some (v, st) => match g.pick S.vers v with
      | some d => { S with runs := Function.update S.runs r (some (v, stepOr d st e)) }
      | none => S
    | none => S

/-- The steps of run `r` among the events. -/
def stepsOf (r : Nat) : List SEv → List (Nat × Out)
  | [] => []
  | .step r' e :: E => if r' = r then e :: stepsOf r E else stepsOf r E
  | _ :: E => stepsOf r E

/-- Rule: "a run executes the version it started with: a new version never changes a running run". After any events
(edits making new versions, starts of other runs, steps of any run), a run pinned to version `v` keeps `v`, the
definition of `v` is unchanged, and the run's state is its state at the start stepped by its own steps on that
definition, and on nothing else. -/
theorem run_pins_version : ∀ (E : List SEv) (S : Sys) (r v : Nat) (st : St) (d : Def),
    (∀ k, S.next ≤ k → S.runs k = none) → S.runs r = some (v, st) → S.vers[v]? = some d →
    let S' := E.foldl (sstep zEng) S
    (∀ k, S'.next ≤ k → S'.runs k = none) ∧ S'.vers[v]? = some d ∧
      S'.runs r = some (v, (stepsOf r E).foldl (stepOr d) st) := by
  intro E
  induction E with
  | nil => intro S r v st d hn hr hd; exact ⟨hn, hd, by simpa [stepsOf] using hr⟩
  | cons x E ih =>
    intro S r v st d hn hr hd
    have hrn : r < S.next := by
      by_contra h; rw [hn r (by omega)] at hr; cases hr
    simp only [List.foldl_cons]
    cases x with
    | edit d' =>
      have hd' : (S.vers ++ [d'])[v]? = some d := by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1]; exact hd
      have := ih { S with vers := S.vers ++ [d'] } r v st d hn hr hd'
      simpa [sstep, zEng, stepsOf] using this
    | start =>
      cases hl : S.vers.getLast? with
      | none =>
        have hs : sstep zEng S .start = S := by simp [sstep, hl]
        rw [hs]; simpa [stepsOf] using ih S r v st d hn hr hd
      | some dl =>
        have hs : sstep zEng S .start =
            ⟨S.vers, Function.update S.runs S.next (some (S.vers.length - 1, init dl)), S.next + 1⟩ := by
          simp [sstep, hl]
        rw [hs]
        have := ih ⟨S.vers, Function.update S.runs S.next (some (S.vers.length - 1, init dl)), S.next + 1⟩ r v st d
          (fun k hk => by
            simp only at hk ⊢; rw [Function.update_of_ne (by omega)]; exact hn k (by omega))
          (by simp only; rw [Function.update_of_ne (by omega)]; exact hr) hd
        simpa [stepsOf] using this
    | step r' e =>
      by_cases hrr : r' = r
      · subst hrr
        have hs : sstep zEng S (.step r' e) =
            ⟨S.vers, Function.update S.runs r' (some (v, stepOr d st e)), S.next⟩ := by
          simp [sstep, zEng, hr, hd]
        rw [hs]
        have := ih ⟨S.vers, Function.update S.runs r' (some (v, stepOr d st e)), S.next⟩ r' v (stepOr d st e) d
          (fun k hk => by simp only at hk ⊢; rw [Function.update_of_ne (by omega)]; exact hn k hk) (by simp) hd
        simpa [stepsOf] using this
      · obtain ⟨S1, hs1, hn1, hr1, hv1⟩ : ∃ S1, sstep zEng S (.step r' e) = S1 ∧
            (∀ k, S1.next ≤ k → S1.runs k = none) ∧ S1.runs r = some (v, st) ∧ S1.vers = S.vers := by
          cases hr' : S.runs r' with
          | none => exact ⟨S, by simp [sstep, hr'], hn, hr, rfl⟩
          | some p =>
            obtain ⟨v', st'⟩ := p
            have hrn' : r' < S.next := by
              by_contra h; rw [hn r' (by omega)] at hr'; cases hr'
            cases hp : S.vers[v']? with
            | none => exact ⟨S, by simp [sstep, zEng, hr', hp], hn, hr, rfl⟩
            | some d' =>
              refine ⟨⟨S.vers, Function.update S.runs r' (some (v', stepOr d' st' e)), S.next⟩,
                by simp [sstep, zEng, hr', hp], fun k hk => ?_, ?_, rfl⟩
              · simp only at hk ⊢; rw [Function.update_of_ne (by omega)]; exact hn k hk
              · simp only; rw [Function.update_of_ne (Ne.symm hrr)]; exact hr
        rw [hs1]
        have := ih S1 r v st d hn1 hr1 (hv1 ▸ hd)
        simpa [stepsOf, hrr] using this

/-- The empty flow with one version of one call, no retry. -/
def one : Def := [⟨.call (.lit 1 1), [], some 1, some 1⟩]
/-- The same call with three tries. -/
def three : Def := [⟨.call (.lit 1 1), [], some 3, some 1⟩]

def S0 : Sys := ⟨[one], fun _ => none, 0⟩

/-- Start a run on `one`, edit the flow to `three`, then the run's call fails once. -/
def midEdit : List SEv := [.start, .edit three, .step 0 (0, .err)]

/-- Non-vacuity: z0 runs version 0 (`one`): the failed call fails the run; the new version is stored beside it. -/
theorem pinned_witness :
    ((midEdit.foldl (sstep zEng) S0).runs 0).map Prod.snd = some [NS.fail] ∧
    (midEdit.foldl (sstep zEng) S0).vers = [one, three] := by
  decide

/-- An engine whose step executes the latest version. -/
def latestEng : Eng := ⟨fun vs d => vs ++ [d], fun vs _ => vs.getLast?⟩

/-- An engine whose edit changes the version in place. -/
def inPlaceEng : Eng := ⟨fun vs d => vs.dropLast ++ [d], fun vs v => vs[v]?⟩

/-- Control: "the definition edited mid-run": an engine that executes the latest version, or one that edits in
place, retries the call the pinned version fails. -/
theorem edit_mid_run_changes_run :
    ((midEdit.foldl (sstep latestEng) S0).runs 0).map Prod.snd = some [NS.run 1] ∧
    ((midEdit.foldl (sstep inPlaceEng) S0).runs 0).map Prod.snd = some [NS.run 1] := by
  decide

/-! ## Activation: `high_impact_needs_bound_confirmation`, `confirmation_binds_digest`, `no_self_activation` -/

/-- The version being activated: its id, the digest of its definition (a number given here; the Go's is the SHA-256 of
the definition), and its definition. -/
structure Ver where
  id : Nat
  digest : Nat
  defn : Def

/-- The version's blast radius, COMPUTED from its definition and the catalogue: high when any control it can call
(its literal calls and its agents' tools, `allow`) is high-impact. The author never chooses it. -/
def Ver.high (hi : Catalogue) (V : Ver) : Bool := (allow V.defn).any hi

/-- The kind of the token of a request (used by the old rule's control only). -/
inductive TKind
  | access
  | key
deriving DecidableEq

/-- What an activate request carries: whether the activator holds the scope `flows:activate` (a `Bool`), a person's
confirmation it presents (the version id and definition digest it was issued for, and the kind of the token of the principal who
gave it: an OTP or an approval with that purpose, `Tokens`, `Kinds`), the `Kinds.Cred` of its token (the principal's
kind and the person an agent's token names, read for how a write of the version is recorded), and, for the old rule's
control only, the token's `TKind`, login instant and the request instant. Two kind notions on purpose: `TKind` is the
token's prefix (an access token or a key, what the OLD rule read), `Kinds.Kind` the principal's kind the issuer set; an
access token may be a person's or an MCP client's (an agent), so neither determines the other. -/
structure Req where
  scope : Bool
  conf : Option (Nat × Nat × Kinds.Kind)
  kind : TKind
  authAt : Option Nat
  now : Nat
  cred : Kinds.Cred
deriving DecidableEq

/-- z0's activate rule: the scope; with the risk ceiling on (`risk`), a high-impact version needs a confirmation bound
to its id and its definition's digest, given by a PERSON (`Kinds.Kind.person`); with the separation-of-duties ceiling on (`sod`), no actor of the activating
principal (itself and its chain) wrote the version (`Approval.zrule`). Both ceilings are switches. -/
def actRule (hi : Catalogue) (V : Ver) (risk sod : Bool) (c : Req) (s : Approval.St) (p : Approval.Principal) :
    Bool :=
  c.scope && ((!risk || !V.high hi || decide (c.conf = some (V.id, V.digest, .person))) && (!sod || Approval.zrule s p))

/-- The lifecycle of a version (`Approval`'s draft, submitted, approved: `approve` is the activation), each event
with its request, each write recorded as `Kinds.tr r` records it; `rule c` decides an activation with request `c`. -/
def arunR (r : Kinds.Rec) (rule : Req → Approval.St → Approval.Principal → Bool) :
    Approval.St → List (Approval.Event × Req) → Option Approval.St
  | s, [] => some s
  | s, (e, c) :: es => (Approval.step Approval.z0 (rule c) s (Kinds.tr r (e, c.cred))).bind fun s' => arunR r rule s' es

/-- The events with their tokens' credentials. -/
def creds (es : List (Approval.Event × Req)) : List (Approval.Event × Kinds.Cred) := es.map fun x => (x.1, x.2.cred)

/-- The lifecycle under the `oversight` Rule of `Kinds` (the default of `contrib/grants`): the writers recorded per
write when agents instructed by one person alone wrote the version (`Kinds.nv`), strictly otherwise. -/
def arun (rule : Req → Approval.St → Approval.Principal → Bool) (s : Approval.St) (es : List (Approval.Event × Req)) :
    Option Approval.St :=
  arunR (Kinds.nv (creds es)) rule s es

theorem step_approvedBy {rule : Approval.St → Approval.Principal → Bool} {s s' : Approval.St} {e : Approval.Event}
    {p : Approval.Principal} (h : Approval.step Approval.z0 rule s e = some s') (hp : s'.approvedBy = some p) :
    s.approvedBy = some p ∨ (e = .approve p ∧ rule s p = true) := by
  cases e <;> simp only [Approval.step] at h <;> split at h <;> cases h <;> simp_all

/-- Whatever a rule requires of the activating request, an activation in a run was made by an event of the run
whose request meets it. -/
theorem activated_byR (r : Kinds.Rec) (rule : Req → Approval.St → Approval.Principal → Bool) (P : Req → Prop)
    (hP : ∀ c s p, rule c s p = true → P c) :
    ∀ (es : List (Approval.Event × Req)) (s s' : Approval.St) (p : Approval.Principal),
      arunR r rule s es = some s' → s'.approvedBy = some p →
      s.approvedBy = some p ∨ ∃ c, (Approval.Event.approve p, c) ∈ es ∧ P c := by
  intro es
  induction es with
  | nil => intro s s' p h hp; cases h; exact Or.inl hp
  | cons x es ih =>
    obtain ⟨e, c⟩ := x
    intro s s' p h hp
    simp only [arunR] at h
    cases hs : Approval.step Approval.z0 (rule c) s (Kinds.tr r (e, c.cred)) with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      rcases ih s1 s' p h hp with h1 | ⟨c', hm, hf⟩
      · rcases step_approvedBy hs h1 with h0 | ⟨he, hr⟩
        · exact Or.inl h0
        · have he' : e = .approve p := Kinds.tr_approve (x := (e, c.cred)) he
          exact Or.inr ⟨c, by simp [he'], hP c s p hr⟩
      · exact Or.inr ⟨c', by simp [hm], hf⟩

theorem activated_by (rule : Req → Approval.St → Approval.Principal → Bool) (P : Req → Prop)
    (hP : ∀ c s p, rule c s p = true → P c) :
    ∀ (es : List (Approval.Event × Req)) (s s' : Approval.St) (p : Approval.Principal),
      arun rule s es = some s' → s'.approvedBy = some p →
      s.approvedBy = some p ∨ ∃ c, (Approval.Event.approve p, c) ∈ es ∧ P c :=
  fun es s s' p => activated_byR _ rule P hP es s s' p

/-- From the empty lifecycle, a run none of whose requests meets what the rule requires never activates. -/
theorem never_activated (rule : Req → Approval.St → Approval.Principal → Bool) (P : Req → Prop)
    (hP : ∀ c s p, rule c s p = true → P c) (es : List (Approval.Event × Req)) (s' : Approval.St)
    (hn : ∀ x ∈ es, ¬ P x.2) (h : arun rule Approval.st0 es = some s') : s'.approvedBy = none := by
  cases hp : s'.approvedBy with
  | none => rfl
  | some p =>
    rcases activated_by rule P hP es _ s' p h hp with h0 | ⟨c, hm, hc⟩
    · simp [Approval.st0] at h0
    · exact absurd hc (hn _ hm)

/-- Rule: "activation is a move guarded by the scope `flows:activate`; with the risk ceiling on, a high-impact flow's
activation needs a confirmation by a person (kind) bound to the version and the digest of its definition; a
low-impact flow may be activated by the AI under its scope with no confirmation". Under z0's rule with the risk ceiling
on (the separation-of-duties ceiling on or off), a version that ends active was activated by a request that held the
scope and, when the version is high-impact, presented a confirmation given by a person for exactly that version id and
that digest; a run with no such request never activates a high-impact version. -/
theorem high_impact_needs_bound_confirmation (hi : Catalogue) (V : Ver) (sod : Bool) :
    (∀ (es : List (Approval.Event × Req)) (s s' : Approval.St) (p : Approval.Principal),
      arun (actRule hi V true sod) s es = some s' → s'.approvedBy = some p →
      s.approvedBy = some p ∨ ∃ c, (Approval.Event.approve p, c) ∈ es ∧ c.scope = true ∧
        (V.high hi = true → c.conf = some (V.id, V.digest, .person))) ∧
    (∀ (es : List (Approval.Event × Req)) (s' : Approval.St), V.high hi = true →
      (∀ x ∈ es, x.2.conf ≠ some (V.id, V.digest, .person)) →
      arun (actRule hi V true sod) Approval.st0 es = some s' → s'.approvedBy = none) := by
  have hP : ∀ c s p, actRule hi V true sod c s p = true →
      c.scope = true ∧ (V.high hi = true → c.conf = some (V.id, V.digest, .person)) := fun c s p h => by
    simp only [actRule, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    refine ⟨h.1, fun hh => ?_⟩
    rcases h.2.1 with h1 | h1
    · rw [hh] at h1; cases h1
    · exact h1
  refine ⟨activated_by _ _ hP, fun es s' hh hn h => never_activated _ _ hP es s' (fun x hx hc => ?_) h⟩
  exact hn x hx (hc.2 hh)

/-- Rule: "a confirmation for version 3 never activates version 4, and only a person confirms". With the risk ceiling
on, a request whose confirmation was issued for another version id or another definition digest, or given by a
principal that is not a person (an agent, a service), is refused for a high-impact version, whatever its scope and
whoever presents it. -/
theorem confirmation_binds_digest (hi : Catalogue) (V : Ver) (sod : Bool) (hh : V.high hi = true) (c : Req) (i dg : Nat)
    (k : Kinds.Kind) (hc : c.conf = some (i, dg, k)) (hne : (i, dg, k) ≠ (V.id, V.digest, .person)) (s : Approval.St) (p : Approval.Principal) :
    actRule hi V true sod c s p = false := by
  simp only [actRule, hh, hc, Bool.not_true, Bool.false_or, Option.some.injEq]
  simp [hne]

theorem arunR_zrule (hi : Catalogue) (V : Ver) (risk : Bool) (r : Kinds.Rec) :
    ∀ (es : List (Approval.Event × Req)) (s s' : Approval.St),
    arunR r (actRule hi V risk true) s es = some s' →
      Approval.run Approval.z0 Approval.zrule s ((creds es).map (Kinds.tr r)) = some s' := by
  intro es
  induction es with
  | nil => intro s s' h; cases h; rfl
  | cons x es ih =>
    obtain ⟨e, c⟩ := x
    intro s s' h
    simp only [arunR] at h
    cases hs : Approval.step Approval.z0 (actRule hi V risk true c) s (Kinds.tr r (e, c.cred)) with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      have hz : Approval.step Approval.z0 Approval.zrule s (Kinds.tr r (e, c.cred)) = some s1 := by
        revert hs
        generalize Kinds.tr r (e, c.cred) = e'
        intro hs
        cases e' <;> simp only [Approval.step] at hs ⊢ <;> try exact hs
        split at hs
        · rename_i hc
          simp only [actRule, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
          simp [hc.1, hc.2.2.2]; exact Option.some.inj hs
        · cases hs
      simp only [creds, List.map_cons, Approval.run, hz]
      exact ih s1 s' h

/-- The activation lifecycle, with the writer ceiling on, is `Approval`'s engine and approve rule on the events
`Kinds.nv` records. -/
theorem arun_zrule (hi : Catalogue) (V : Ver) (risk : Bool) (es : List (Approval.Event × Req)) (s s' : Approval.St)
    (h : arun (actRule hi V risk true) s es = some s') :
    Approval.run Approval.z0 Approval.zrule s ((creds es).map (Kinds.tr (Kinds.nv (creds es)))) = some s' :=
  arunR_zrule hi V risk _ es s s' h

/-- Rule: "self-activation is refused when the separation-of-duties ceiling is on; the person confirms what her AI
drafted" (`Kinds.solo_oversight`). With it on, if `p` activated the version and some actor `x` of `p` wrote it in
the strict sense (an actor or chain of a create, edit, line write or submit), then `x` is the person the create's
token names and every write was an agent's write instructed by `x`. So the AI that drafted (actor 7, a writer) never
activates it; Ana may activate her AI's draft. The exemption follows the PERSON, not the hand: Bob acting for Ana may
activate it, and Ana's second AI (its chain headed by Ana) may activate her first AI's low-impact draft with both
ceilings on; a high-impact version still needs a confirmation by a person (`high_impact_needs_bound_confirmation`).
Both are consistent with `Kinds.solo_oversight`. -/
theorem no_self_activation (hi : Catalogue) (V : Ver) (risk : Bool) (es : List (Approval.Event × Req)) (s : Approval.St)
    (p : Approval.Principal) (h : arun (actRule hi V risk true) Approval.st0 es = some s) (hp : s.approvedBy = some p) :
    ∀ x ∈ p.ids, x ∈ Approval.idsOf (es.map Prod.fst) →
      Kinds.createHead (creds es) = some x ∧ Kinds.solo x (creds es) = true := by
  have hm : es.map Prod.fst = (creds es).map (Kinds.tr .strict) := by
    simp [creds, Function.comp_def, Kinds.tr_strict]
  rw [hm]
  exact Kinds.nv_no_strict_writer _ s p (arun_zrule hi V risk es _ s h) hp

/-- Version 3 (digest 33) and version 4 (digest 44) of a flow that pays (high under `cat`); version 5 (digest 55)
only searches (low). -/
def payDef : Def := [⟨.call (.lit 3 1), [], some 1, some 1⟩]
def searchDef : Def := [⟨.call (.lit 2 1), [], some 1, some 1⟩]
def v3 : Ver := ⟨3, 33, payDef⟩
def v4 : Ver := ⟨4, 44, payDef⟩
def v5 : Ver := ⟨5, 55, searchDef⟩

/-- Ana's AI (actor 7, acting for Ana, 1) with the scope; Bob (2) with the scope and a confirmation for version 3. -/
def aiReq : Req := ⟨true, none, .key, none, 100, Kinds.byAgentOf 1⟩
def bobConf3 : Req := ⟨true, some (3, 33, .person), .access, some 95, 100, Kinds.byPerson⟩
def noScope : Req := ⟨false, none, .access, some 95, 100, Kinds.byPerson⟩
def ai : Approval.Principal := ⟨7, [1]⟩

/-- Ana's AI drafts and submits a flow. -/
def drafted : List (Approval.Event × Req) := [(.create ai, aiReq), (.submit ai, aiReq)]

/-- Non-vacuity: Ana's AI activates the low-impact version 5 on its scope with no confirmation (the risk ceiling on,
the writer ceiling off); Bob activates the high-impact version 3 with the confirmation for version 3, both ceilings
on. -/
theorem activation_witness :
    (arun (actRule cat v5 true false) Approval.st0 (drafted ++ [(.approve ai, aiReq)])).map Approval.St.approvedBy =
      some (some ai) ∧
    (arun (actRule cat v3 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 2), bobConf3)])).map
      Approval.St.approvedBy = some (some (Approval.P 2)) := by
  decide

/-- Control (`confirmation_binds_digest`): "a confirmation not bound to the version": a rule that asks only that some
confirmation is presented lets Bob's confirmation for version 3 activate version 4; z0's refuses. -/
theorem unbound_confirmation_activates_other_version :
    (arun (fun c _ _ => c.scope && c.conf.isSome) Approval.st0
      (drafted ++ [(.approve (Approval.P 2), bobConf3)])).isSome = true ∧
    arun (actRule cat v4 true false) Approval.st0 (drafted ++ [(.approve (Approval.P 2), bobConf3)]) = none := by
  decide

/-- Control (`Kinds`, only a person confirms): "a confirmation by the AI": Ana's AI presents a confirmation bound to
version 3 and its digest that it gave itself (its token's kind is agent); a rule that does not read the kind
activates the high-impact version; z0's refuses. -/
theorem agent_confirmation_refused :
    (arun (fun c _ _ => c.scope && decide ((c.conf.map fun x => (x.1, x.2.1)) = some (3, 33))) Approval.st0
      (drafted ++ [(.approve ai, { aiReq with conf := some (3, 33, .agent) })])).isSome = true ∧
    arun (actRule cat v3 true false) Approval.st0
      (drafted ++ [(.approve ai, { aiReq with conf := some (3, 33, .agent) })]) = none := by
  decide

/-- Control: "the risk ceiling off" (the switch): Ana's AI activates the high-impact version 3 with no confirmation;
on, it is refused. And "no scope": a request without `flows:activate` is refused. -/
theorem risk_ceiling_off_activates_high :
    (arun (actRule cat v3 false false) Approval.st0 (drafted ++ [(.approve ai, aiReq)])).isSome = true ∧
    arun (actRule cat v3 true false) Approval.st0 (drafted ++ [(.approve ai, aiReq)]) = none ∧
    arun (actRule cat v5 true false) Approval.st0 (drafted ++ [(.approve (Approval.P 2), noScope)]) = none := by
  decide

/-- Control: "the separation-of-duties ceiling off" (the switch): Ana's AI, which wrote the draft, activates it; on,
it is refused (the AI itself is a recorded writer). -/
theorem self_activation_ceiling_off :
    (arun (actRule cat v5 true false) Approval.st0 (drafted ++ [(.approve ai, aiReq)])).isSome = true ∧
    arun (actRule cat v5 true true) Approval.st0 (drafted ++ [(.approve ai, aiReq)]) = none := by
  decide

/-- Ana (actor 1, a person) with the scope and her person confirmation for version 3. -/
def anaReq : Req := ⟨true, some (3, 33, .person), .access, some 95, 100, Kinds.byPerson⟩

/-- Non-vacuity (Calvin 2026-11-30: the person confirms what her AI drafted): with both ceilings on, Ana activates
the low-impact version 5 and the high-impact version 3 her AI drafted; with the writers recorded strictly (Ana in her
AI's chain) both are refused. -/
theorem person_activates_agent_draft :
    (arun (actRule cat v5 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 1), anaReq)])).map
      Approval.St.approvedBy = some (some (Approval.P 1)) ∧
    (arun (actRule cat v3 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 1), anaReq)])).map
      Approval.St.approvedBy = some (some (Approval.P 1)) ∧
    arunR .strict (actRule cat v5 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 1), anaReq)]) = none ∧
    arunR .strict (actRule cat v3 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 1), anaReq)]) = none := by
  decide

/-- Control (audit W6): "the author declares the version low": a flow that pays by a literal call, its impact taken
from the author's declaration (low), is activated by Ana's AI on its scope with the risk ceiling on and no
confirmation; computed from the catalogue (z0), it is high and refused. -/
theorem author_declared_low_activates :
    (arun (actRule (fun _ => false) v3 true false) Approval.st0 (drafted ++ [(.approve ai, aiReq)])).isSome = true ∧
    v3.high cat = true ∧ arun (actRule cat v3 true false) Approval.st0 (drafted ++ [(.approve ai, aiReq)]) = none := by
  decide

/-- A fresh login: an access token whose login is at most `W` before the request (the OLD rule). -/
def fresh (W : Nat) (c : Req) : Bool :=
  decide (c.kind = .access) && match c.authAt with
    | some a => decide (a ≤ c.now ∧ c.now ≤ a + W)
    | none => false

/-- Bob's MCP client: an OAuth access token from Bob's consent at 95, with no confirmation. -/
def bobMcp : Req := ⟨true, none, .access, some 95, 100, Kinds.byAgentOf 2⟩

/-- Control of the OLD law (audit W2): "a fresh login is a person": the old rule (a fresh login, the writer ceiling
on) lets Bob's MCP client, from his consent 5 ticks earlier, activate the high-impact version 3; the token says how
and when a login was made, never who holds it. z0's rule asks a confirmation bound to version 3. -/
theorem fresh_login_is_not_a_person :
    (arun (fun c s p => fresh 10 c && Approval.zrule s p) Approval.st0
      (drafted ++ [(.approve (Approval.P 2), bobMcp)])).isSome = true ∧
    arun (actRule cat v3 true true) Approval.st0 (drafted ++ [(.approve (Approval.P 2), bobMcp)]) = none := by
  decide

/-! ## `suspend_stops_steps` -/

/-- The events of a version and its runs' steps, in COMMIT order (the order in which PostgreSQL commits them, which
under SERIALIZABLE need not be the order of their reads): a suspend's commit (or its attempt, which waits while a step
holds a share lock on the version row), an activation, a step's read of the version status at the start of its
transaction, and the step's commit. -/
inductive VEv
  | suspend
  | activate
  | read (r : Nat)
  | commit (r : Nat)

/-- The version's status, the status each open step read, the steps holding a share lock on the version row, the
committed steps. -/
structure VS where
  active : Bool
  seen : Nat → Bool
  locks : Finset Nat
  commits : List Nat

/-- `share`: the step reads the version row `FOR SHARE` (z0), so the suspend's UPDATE waits until every step holding
the lock has committed; without it (the plain SERIALIZABLE read) the suspend commits at once, and a step that read
`active` before it still commits after it: one rw-antidependency is no cycle, so SSI raises no 40001 (measured on
PostgreSQL 18, audit L83). A step commits when the status it read was active. -/
def vstep (share : Bool) (s : VS) : VEv → VS
  | .suspend => if share ∧ s.locks.Nonempty then s else { s with active := false }
  | .activate => { s with active := true }
  | .read r => { s with seen := Function.update s.seen r s.active,
                        locks := if share then insert r s.locks else s.locks }
  | .commit r => if s.seen r then
      { s with commits := r :: s.commits, seen := Function.update s.seen r false, locks := s.locks.erase r }
    else { s with locks := s.locks.erase r }

def vrun (share : Bool) (s : VS) (E : List VEv) : VS := E.foldl (vstep share) s

def vs0 : VS := ⟨true, fun _ => false, ∅, []⟩

/-- With the share lock: a step that read `active` and has not committed holds the lock; while suspended, no open step
read `active`. -/
structure VInv (s : VS) : Prop where
  lock : ∀ r, s.seen r = true → r ∈ s.locks
  off : s.active = false → ∀ r, s.seen r = false

theorem vinv_step {s : VS} (h : VInv s) (x : VEv) : VInv (vstep true s x) := by
  cases x with
  | suspend =>
    simp only [vstep, true_and]
    split_ifs with hl
    · exact h
    · rw [Finset.not_nonempty_iff_eq_empty] at hl
      refine ⟨h.lock, fun _ r => ?_⟩
      by_contra hr; simp only [Bool.not_eq_false] at hr
      have := h.lock r hr; rw [hl] at this; simp at this
  | activate => exact ⟨h.lock, fun ha => by simp [vstep] at ha⟩
  | read r' =>
    refine ⟨fun r hr => ?_, fun ha r => ?_⟩
    · simp only [vstep, ↓reduceIte] at hr ⊢
      by_cases hrr : r = r'
      · subst hrr; simp
      · rw [Function.update_of_ne hrr] at hr; exact Finset.mem_insert_of_mem (h.lock r hr)
    · simp only [vstep] at ha ⊢
      by_cases hrr : r = r'
      · subst hrr; simp [ha]
      · rw [Function.update_of_ne hrr]; exact h.off ha r
  | commit r' =>
    simp only [vstep]
    split_ifs with hs
    · refine ⟨fun r hr => ?_, fun ha r => ?_⟩
      · by_cases hrr : r = r'
        · subst hrr; simp at hr
        · simp only [Function.update_of_ne hrr] at hr; exact Finset.mem_erase.2 ⟨hrr, h.lock r hr⟩
      · by_cases hrr : r = r'
        · subst hrr; simp
        · simp only [Function.update_of_ne hrr]; exact h.off ha r
    · refine ⟨fun r hr => ?_, h.off⟩
      by_cases hrr : r = r'
      · subst hrr; exact absurd hr (by simpa using hs)
      · exact Finset.mem_erase.2 ⟨hrr, h.lock r hr⟩

theorem vinv_run : ∀ (E : List VEv) (s : VS), VInv s → VInv (vrun true s E) := by
  intro E
  induction E with
  | nil => intro s h; exact h
  | cons x E ih => intro s h; exact ih _ (vinv_step h x)

/-- Suspended with no step holding an `active` read: nothing commits until an activation. -/
theorem vrun_suspended : ∀ (E : List VEv) (s : VS), (∀ x ∈ E, ¬ x = .activate) → s.active = false →
    (∀ r, s.seen r = false) → (vrun true s E).commits = s.commits := by
  intro E
  induction E with
  | nil => intro s _ _ _; rfl
  | cons x E ih =>
    intro s hE ha hs
    have hE' : ∀ y ∈ E, ¬ y = .activate := fun y hy => hE y (by simp [hy])
    simp only [vrun, List.foldl_cons] at ih ⊢
    cases x with
    | activate => exact absurd rfl (hE _ (by simp))
    | suspend =>
      have := ih (vstep true s .suspend) hE' (by simp only [vstep]; split_ifs <;> simp [ha]) (by
        intro r; simp only [vstep]; split_ifs <;> exact hs r)
      rw [this]; simp only [vstep]; split_ifs <;> rfl
    | read r' =>
      have := ih (vstep true s (.read r')) hE' (by simp [vstep, ha]) (by
        intro r; simp only [vstep, ha]; by_cases h : r = r'
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hs r)
      rw [this]; simp [vstep]
    | commit r' =>
      have hc : vstep true s (.commit r') = { s with locks := s.locks.erase r' } := by simp [vstep, hs r']
      rw [hc]; exact ih _ hE' ha hs

/-- Rule: "after a suspend commits, no step of the run commits", over commit order. Every step reads the version row
`FOR SHARE` in its transaction. In every commit order of events from the start, once a suspend has committed (it waited
for every step that held the lock), no step commits until an activation, whatever steps had read before it. -/
theorem suspend_stops_steps (E1 E2 : List VEv) (h2 : ∀ x ∈ E2, ¬ x = .activate)
    (hs : (vstep true (vrun true vs0 E1) .suspend).active = false) :
    (vrun true vs0 (E1 ++ .suspend :: E2)).commits = (vrun true vs0 E1).commits := by
  have hi : VInv (vstep true (vrun true vs0 E1) .suspend) :=
    vinv_step (vinv_run E1 vs0 ⟨fun r h => by simp [vs0] at h, fun h => by simp [vs0] at h⟩) .suspend
  have := vrun_suspended E2 _ h2 hs (hi.off hs)
  have hc : (vstep true (vrun true vs0 E1) .suspend).commits = (vrun true vs0 E1).commits := by
    simp only [vstep]; split_ifs <;> rfl
  rw [← hc, ← this]
  simp [vrun, List.foldl_append]

/-- Non-vacuity: an active version's step commits; a suspend waits for a step that holds the lock, and the step
that reads after the suspend commits nothing. -/
theorem active_commits :
    (vrun true vs0 [.read 0, .commit 0]).commits = [0] ∧
    (vrun true vs0 [.read 0, .suspend]).active = true ∧
    (vrun true vs0 [.read 0, .commit 0, .suspend, .read 1, .commit 1]).commits = [0] := by
  decide

/-- Control (the audit's measurement, plain SERIALIZABLE read): the step reads `active`, the suspend commits, the step
commits after it; with `FOR SHARE` the suspend waits, the step commits first, and the suspend after it. -/
theorem stale_status_commits :
    let E : List VEv := [.read 0, .suspend, .commit 0]
    (vrun false vs0 E).commits = [0] ∧ (vrun false vs0 E).active = false ∧
    (vrun true vs0 E).active = true ∧ (vrun true vs0 (E ++ [.suspend])).active = false := by
  decide

/-! ## `step_exactly_once_effect` -/

/-- The step row of one (run, step): its version, the stored LLM answer, done. -/
structure SRow where
  ver : Nat
  ans : Option Nat
  done : Bool
deriving DecidableEq

/-- One delivery of the step (a first one, a redelivery after a crash or a lease's end, a delivery of another
message that wakes the same step): the row as it read it, the answer it holds. A delivery that crashes stops taking
actions. -/
structure Loc where
  snap : Option (Nat × Option Nat × Bool)
  got : Option Nat

/-- The world: the step row, the deliveries, the answers used by committed business writes, the LLM calls paid, the
keys sent to the provider; ghosts: the deliveries that read the row before an answer was stored, and those that
paid. -/
structure XW where
  row : SRow
  loc : Nat → Loc
  effects : List Nat
  paid : Nat
  prov : List (Nat × Nat)
  early : Finset Nat
  payers : Finset Nat

/-- A delivery's actions: read the step row; call the LLM (its answer `x` is the world's); store the answer (a
transaction, `if_match` on the row); call the provider with a key; commit the business write and the step's `done`
(a transaction, `if_match` on the row). -/
inductive XA
  | read (a : Nat)
  | llm (a x : Nat)
  | store (a : Nat)
  | call (a : Nat)
  | commit (a : Nat)

/-- The engine's choices the controls vary: the commit's `if_match`, the reuse of a stored answer, the provider key
of a delivery. -/
structure XEng where
  ifMatch : Bool
  reuse : Bool
  key : Nat → Nat × Nat

/-- z0: `if_match` on the commit, a stored answer reused, the key (run, step) whatever the delivery. -/
def xz0 : XEng := ⟨true, true, fun _ => (0, 0)⟩

def xw0 : XW := ⟨⟨0, none, false⟩, fun _ => ⟨none, none⟩, [], 0, [], ∅, ∅⟩

def pay (w : XW) (a x : Nat) : XW :=
  { w with loc := Function.update w.loc a ⟨(w.loc a).snap, some x⟩, paid := w.paid + 1, payers := insert a w.payers }

def xstep (g : XEng) (w : XW) : XA → XW
  | .read a =>
    if (w.loc a).snap = none then
      { w with loc := Function.update w.loc a ⟨some (w.row.ver, w.row.ans, w.row.done), none⟩,
               early := if w.row.ans = none ∧ w.row.done = false then insert a w.early else w.early }
    else w
  | .llm a x =>
    if (w.loc a).got = none then
      match (w.loc a).snap with
      | some (_, none, false) => pay w a x
      | some (_, some y, false) =>
        if g.reuse then { w with loc := Function.update w.loc a ⟨(w.loc a).snap, some y⟩ } else pay w a x
      | _ => w
    else w
  | .store a =>
    match (w.loc a).snap, (w.loc a).got with
    | some (v, none, false), some x =>
      if w.row.ver = v then
        { w with row := ⟨v + 1, some x, false⟩, loc := Function.update w.loc a ⟨some (v + 1, some x, false), some x⟩ }
      else w
    | _, _ => w
  | .call a =>
    match (w.loc a).snap with
    | some (_, some _, false) => { w with prov := g.key a :: w.prov }
    | _ => w
  | .commit a =>
    match (w.loc a).snap with
    | some (v, some x, false) =>
      if !g.ifMatch || (decide (w.row.ver = v) && !w.row.done) then
        { w with effects := x :: w.effects, row := ⟨w.row.ver + 1, some x, true⟩ }
      else w
    | _ => w

/-- The invariant of z0's step. -/
structure XInv (w : XW) : Prop where
  snap : ∀ a v an dn, (w.loc a).snap = some (v, an, dn) →
    v ≤ w.row.ver ∧ (v = w.row.ver → w.row.ans = an ∧ w.row.done = dn)
  undone : w.row.done = false → w.effects = []
  once : w.row.done = true → ∃ y, w.row.ans = some y ∧ w.effects = [y]
  payEarly : w.payers ⊆ w.early
  paid : w.paid = w.payers.card
  payGot : ∀ a ∈ w.payers, (w.loc a).got ≠ none
  mayPay : ∀ a v, (w.loc a).snap = some (v, none, false) → a ∈ w.early
  noSnap : ∀ a, (w.loc a).snap = none → (w.loc a).got = none
  prov : ∀ k ∈ w.prov, k = (0, 0)

theorem xinv0 : XInv xw0 where
  snap := by simp [xw0]
  undone := by simp [xw0]
  once := by simp [xw0]
  payEarly := by simp [xw0]
  paid := by simp [xw0]
  payGot := by simp [xw0]
  mayPay := by simp [xw0]
  noSnap := by simp [xw0]
  prov := by simp [xw0]

/-- A change of delivery `a`'s local state only, keeping its snapshot, and the ghosts. -/
theorem xinv_got {w : XW} (hi : XInv w) {a y : Nat} (hs : (w.loc a).snap ≠ none) :
    XInv { w with loc := Function.update w.loc a ⟨(w.loc a).snap, some y⟩ } where
  snap b v an dn h := by
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self] at h; exact hi.snap _ _ _ _ h
    · simp only [Function.update_of_ne hb] at h ⊢; exact hi.snap b v an dn h
  undone := hi.undone
  once := hi.once
  payEarly := hi.payEarly
  paid := hi.paid
  payGot b hb := by
    by_cases hba : b = a
    · subst hba; simp
    · simp only [Function.update_of_ne hba]; exact hi.payGot b hb
  mayPay b v h := by
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self] at h; exact hi.mayPay _ _ h
    · simp only [Function.update_of_ne hb] at h ⊢; exact hi.mayPay b v h
  noSnap b h := by
    by_cases hb : b = a
    · subst hb; simp only [Function.update_self] at h; exact absurd h hs
    · simp only [Function.update_of_ne hb] at h ⊢; exact hi.noSnap b h
  prov := hi.prov

theorem xinv_pay {w : XW} (hi : XInv w) {a x v : Nat} (hs : (w.loc a).snap = some (v, none, false))
    (hg : (w.loc a).got = none) : XInv (pay w a x) := by
  have hg' := xinv_got (a := a) (y := x) hi (by simp [hs])
  have ha : a ∉ w.payers := fun h => hi.payGot a h hg
  exact { hg' with
    payEarly := Finset.insert_subset (hi.mayPay a v hs) hi.payEarly
    paid := by simp [pay, Finset.card_insert_of_notMem ha, hi.paid]
    payGot := fun b hb => by
      simp only [pay, Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · simp [pay]
      · exact hg'.payGot b hb }

theorem xinv_step {w : XW} (hi : XInv w) (x : XA) : XInv (xstep xz0 w x) := by
  cases x with
  | read a =>
    by_cases hn : (w.loc a).snap = none
    · simp only [xstep, hn, ↓reduceIte]
      exact {
        snap := fun b v an dn h => by
          by_cases hb : b = a
          · subst hb; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.snap b v an dn h
        undone := hi.undone
        once := hi.once
        payEarly := by
          split_ifs
          · exact hi.payEarly.trans (Finset.subset_insert _ _)
          · exact hi.payEarly
        paid := hi.paid
        payGot := fun b hb => by
          by_cases hba : b = a
          · subst hba; exact absurd (hi.noSnap b hn) (hi.payGot b hb)
          · simp only [Function.update_of_ne hba]; exact hi.payGot b hb
        mayPay := fun b v h => by
          by_cases hb : b = a
          · subst hb; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, h1, h2⟩ := h
            simp [← h1, ← h2]
          · simp only [Function.update_of_ne hb] at h ⊢
            split_ifs
            · exact Finset.mem_insert_of_mem (hi.mayPay b v h)
            · exact hi.mayPay b v h
        noSnap := fun b h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.noSnap b h
        prov := hi.prov }
    · simp only [xstep, hn, ↓reduceIte]; exact hi
  | llm a x =>
    by_cases hg : (w.loc a).got = none
    · rcases hs : (w.loc a).snap with _ | ⟨v, _ | y, _ | _⟩
      · simp only [xstep, hg, hs, ↓reduceIte]; exact hi
      · simp only [xstep, hg, hs, ↓reduceIte]; exact xinv_pay hi hs hg
      · simp only [xstep, hg, hs, ↓reduceIte]; exact hi
      · simp only [xstep, hg, hs, ↓reduceIte, xz0]; rw [← hs]; exact xinv_got hi (by simp [hs])
      · simp only [xstep, hg, hs, ↓reduceIte]; exact hi
    · simp only [xstep, hg, ↓reduceIte]; exact hi
  | store a =>
    rcases hs : (w.loc a).snap with _ | ⟨v, _ | y, _ | _⟩ <;>
      rcases hg : (w.loc a).got with _ | x <;> simp only [xstep, hs, hg] <;> try exact hi
    by_cases hv : w.row.ver = v
    · simp only [hv, ↓reduceIte]
      subst hv
      obtain ⟨hans, hdone⟩ := (hi.snap a _ _ _ hs).2 rfl
      exact {
        snap := fun b v' an dn h => by
          by_cases hb : b = a
          · subst hb; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨le_refl _, fun _ => ⟨rfl, rfl⟩⟩
          · simp only [Function.update_of_ne hb] at h ⊢
            have := (hi.snap b v' an dn h).1
            exact ⟨by omega, fun he => by omega⟩
        undone := fun _ => hi.undone hdone
        once := fun h => by simp at h
        payEarly := hi.payEarly
        paid := hi.paid
        payGot := fun b hb => by
          by_cases hba : b = a
          · subst hba; simp
          · simp only [Function.update_of_ne hba]; exact hi.payGot b hb
        mayPay := fun b v' h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.mayPay b v' h
        noSnap := fun b h => by
          by_cases hb : b = a
          · subst hb; simp at h
          · simp only [Function.update_of_ne hb] at h ⊢; exact hi.noSnap b h
        prov := hi.prov }
    · simp only [hv, ↓reduceIte]; exact hi
  | call a =>
    rcases hs : (w.loc a).snap with _ | ⟨v, _ | y, _ | _⟩ <;> simp only [xstep, hs] <;> try exact hi
    exact { hi with
      prov := fun k hk => by
        simp only [xz0, List.mem_cons] at hk; rcases hk with rfl | hk
        · rfl
        · exact hi.prov k hk }
  | commit a =>
    rcases hs : (w.loc a).snap with _ | ⟨v, _ | x, _ | _⟩ <;> simp only [xstep, hs] <;> try exact hi
    by_cases hc : w.row.ver = v ∧ w.row.done = false
    · obtain ⟨hv, hd⟩ := hc
      simp only [xz0, hv, hd, Bool.not_true, Bool.false_or, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
      subst hv
      obtain ⟨hans, _⟩ := (hi.snap a _ _ _ hs).2 rfl
      exact {
        snap := fun b v' an dn h => by
          have := (hi.snap b v' an dn h).1
          exact ⟨by simp only; omega, fun he => by simp only at he; omega⟩
        undone := fun h => by simp at h
        once := fun _ => ⟨x, rfl, by simp [hi.undone hd]⟩
        payEarly := hi.payEarly
        paid := hi.paid
        payGot := hi.payGot
        mayPay := hi.mayPay
        noSnap := hi.noSnap
        prov := hi.prov }
    · have : (!xz0.ifMatch || (decide (w.row.ver = v) && !w.row.done)) = false := by
        simp only [xz0, Bool.not_true, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          Bool.not_eq_false']
        by_cases hv : w.row.ver = v
        · right; cases h : w.row.done
          · exact absurd ⟨hv, h⟩ hc
          · rfl
        · left; exact hv
      simp only [this]; exact hi

theorem xinv_run : ∀ (acts : List XA) (w : XW), XInv w → XInv (acts.foldl (xstep xz0) w) := by
  intro acts
  induction acts with
  | nil => intro w h; exact h
  | cons x acts ih => intro w h; exact ih _ (xinv_step h x)

theorem xstep_keeps_ans {w : XW} (hi : XInv w) {y : Nat} (hy : w.row.ans = some y) (x : XA) :
    (xstep xz0 w x).row.ans = some y := by
  cases x with
  | read a => simp only [xstep]; split_ifs <;> exact hy
  | llm a x =>
    by_cases hg : (w.loc a).got = none
    · rcases hs : (w.loc a).snap with _ | ⟨v, _ | y', _ | _⟩ <;> simp [xstep, pay, hy, xz0, hs, hg]
    · simp only [xstep, hg, ↓reduceIte]; exact hy
  | store a =>
    rcases hs : (w.loc a).snap with _ | ⟨v, _ | y', _ | _⟩ <;>
      rcases hg : (w.loc a).got with _ | x <;> simp only [xstep, hs, hg] <;> try exact hy
    split_ifs with hv
    · subst hv; have := ((hi.snap a _ _ _ hs).2 rfl).1; rw [hy] at this; cases this
    · exact hy
  | call a => rcases hs : (w.loc a).snap with _ | ⟨v, _ | y', _ | _⟩ <;> simp [xstep, hy, hs]
  | commit a =>
    rcases hs : (w.loc a).snap with _ | ⟨v, _ | x, _ | _⟩ <;> simp only [xstep, hs] <;> try exact hy
    split_ifs with hc
    · simp only [xz0, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      have := ((hi.snap a _ _ _ hs).2 hc.1.symm).1; rw [hy] at this; cases this; rfl
    · exact hy

theorem keeps_ans_run {y : Nat} : ∀ (more : List XA) (w : XW), XInv w → w.row.ans = some y →
    (more.foldl (xstep xz0) w).row.ans = some y := by
  intro more
  induction more with
  | nil => intro w _ hy; exact hy
  | cons x more ih => intro w hi hy; exact ih _ (xinv_step hi x) (xstep_keeps_ans hi hy x)

/-- Rule: "a step commits at most once whatever the number of deliveries, crashes and retries; the outside call is
keyed by (run, step); the LLM answer stored before use means a redelivery pays at most the documented duplicate".
After any interleaving of the actions of any number of deliveries (each may stop anywhere: a crash), whatever answers
the LLM gives: the business write committed at most once, with the stored answer; the stored answer, once stored,
never changes; every provider call carried the one key (run, step); and the LLM calls paid are at most the deliveries
that read the step row before an answer was stored (each such delivery pays at most once; a delivery that reads after
the store pays nothing). -/
theorem step_exactly_once_effect (acts : List XA) :
    let w := acts.foldl (xstep xz0) xw0
    w.effects.length ≤ 1 ∧ (∀ x ∈ w.effects, w.row.ans = some x) ∧ (∀ k ∈ w.prov, k = (0, 0)) ∧
    w.paid ≤ w.early.card ∧
    ∀ (more : List XA) (y : Nat), w.row.ans = some y → ((acts ++ more).foldl (xstep xz0) xw0).row.ans = some y := by
  intro w
  have hi : XInv w := xinv_run acts xw0 xinv0
  refine ⟨?_, ?_, hi.prov, ?_, fun more y hy => ?_⟩
  · cases hd : w.row.done
    · simp [hi.undone hd]
    · obtain ⟨y, _, he⟩ := hi.once hd; simp [he]
  · intro x hx
    cases hd : w.row.done
    · simp [hi.undone hd] at hx
    · obtain ⟨y, hy, he⟩ := hi.once hd; simp [he] at hx; subst hx; exact hy
  · rw [hi.paid]; exact Finset.card_le_card hi.payEarly
  · rw [List.foldl_append]; exact keeps_ans_run more w hi hy

/-- Delivery 0 calls the LLM and crashes before the store; delivery 1 calls it again, stores, calls the provider,
commits; delivery 2 comes after the store. -/
def crashAfterLLM : List XA :=
  [.read 0, .llm 0 7, .read 1, .llm 1 8, .store 1, .call 1, .commit 1, .read 2, .llm 2 9, .call 2, .commit 2]

/-- Non-vacuity: "3 requests for 2 keys": the crash costs one more LLM call (2 paid, the documented duplicate), the
late delivery pays nothing, the write is made once with the stored answer 8, the provider sees one key. -/
theorem crash_pays_documented_duplicate :
    let w := crashAfterLLM.foldl (xstep xz0) xw0
    w.paid = 2 ∧ w.early.card = 2 ∧ w.effects = [8] ∧ w.row.ans = some 8 ∧ w.prov.dedup = [(0, 0)] := by
  decide

/-- Two deliveries that both read before anything is stored, and both commit. -/
def twoCommit : List XA := [.read 0, .read 1, .llm 0 7, .llm 1 8, .store 0, .commit 0, .commit 1]

/-- Control: "a commit without `if_match`": the second delivery commits too, twice in all, once with an answer that was
never stored. -/
theorem commit_without_if_match_twice :
    (twoCommit.foldl (xstep ⟨false, true, fun _ => (0, 0)⟩) xw0).effects.length = 1 ∧
    (([XA.read 1, .read 0, .llm 0 7, .store 0, .commit 0, .commit 0].foldl (xstep ⟨false, true, fun _ => (0, 0)⟩)
      xw0).effects = [7, 7]) ∧
    (([XA.read 1, .read 0, .llm 0 7, .store 0, .commit 0, .commit 0].foldl (xstep xz0) xw0).effects = [7]) := by
  decide

/-- Delivery 0 stores its answer, calls the provider and crashes before the commit; delivery 1 (another message woke
the step) calls the provider too. -/
def twoCall : List XA := [.read 0, .llm 0 7, .store 0, .call 0, .read 1, .call 1]

/-- Control: "the provider keyed by the delivery (its message), not by (run, step)": two deliveries send two keys,
so the provider makes the effect twice. -/
theorem key_per_delivery_calls_twice :
    ((twoCall.foldl (xstep ⟨true, true, fun a => (a, 0)⟩) xw0).prov.dedup.length = 2) ∧
    ((twoCall.foldl (xstep xz0) xw0).prov.dedup.length = 1) := by
  decide

/-- Delivery 0 stores its answer and crashes; delivery 1 reads after the store and asks the LLM. -/
def afterStore : List XA := [.read 0, .llm 0 7, .store 0, .read 1, .llm 1 9]

/-- Control: "the stored answer not reused": the delivery that comes after the store pays again: two calls for one
delivery that read before the store; z0 pays one. -/
theorem answer_not_reused_pays_again :
    let w := afterStore.foldl (xstep ⟨true, false, fun _ => (0, 0)⟩) xw0
    let z := afterStore.foldl (xstep xz0) xw0
    w.paid = 2 ∧ w.early.card = 1 ∧ z.paid = 1 ∧ z.early.card = 1 := by
  decide

/-! ## `ceiling_change_is_rule_change` (L96, L96b): the risk ceiling is a row of the document -/

/-- The activations under the engine: the engine state of `Kinds` (the document in force, whose row 0 is the risk
ceiling) and the log of activations accepted, each with whether the version is high impact and whether it presented
a person's confirmation bound to its id and digest (`high_impact_needs_bound_confirmation`,
`confirmation_binds_digest`). -/
structure CS where
  fs : Kinds.FS
  acts : List (Bool × Bool)

inductive CEv
  /-- A seed, a proposal or a decision on the document (a change of the ceiling included). -/
  | rule (e : Kinds.FEv)
  /-- An activation by any principal its Rule allows, an AI included: a version `high` or not, with a bound
  confirmation `conf` or not. -/
  | activate (high conf : Bool)

/-- The risk ceiling of a document: its row 0. -/
def ceil (D : Kinds.Doc) : Bool := D.rows.headD false

/-- One event: a change of the document goes through the engine (`Kinds.fstep`); an activation reads the ceiling in
force (in the decision's transaction): with it on, a high-impact version needs the confirmation; a low-impact one
never; with no document in force, refused (closed). -/
def cstep (g : Kinds.FEng) (own : Kinds.Module → Kinds.Move → Kinds.FS → Bool) (s : CS) : CEv → Option CS
  | .rule e => (Kinds.fstep g own s.fs e).map fun f => { s with fs := f }
  | .activate high conf => match s.fs.head with
    | none => none
    | some D => if !(ceil D && high) || conf then some { s with acts := s.acts ++ [(high, conf)] } else none

def crun (g : Kinds.FEng) (own : Kinds.Module → Kinds.Move → Kinds.FS → Bool) : CS → List CEv → Option CS
  | s, [] => some s
  | s, e :: es => (cstep g own s e).bind fun s' => crun g own s' es

/-- A step of the engine keeps the head, finds no head (a seed), or completes a change: the head becomes its result
and the applied log holds it with the document it replaced. -/
theorem fstep_head {own : Kinds.Module → Kinds.Move → Kinds.FS → Bool} {s s' : Kinds.FS} {e : Kinds.FEv}
    (h : Kinds.fstep Kinds.fz0 own s e = some s') :
    s'.head = s.head ∨ s.head = none ∨
      ∃ D c, s.head = some D ∧ (D, c) ∈ s'.applied ∧ s'.head = some (c.result D) := by
  cases e with
  | seed D =>
    simp only [Kinds.fstep, Kinds.fz0, Bool.not_true, Bool.false_or] at h
    split_ifs at h with hh; cases h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
    exact .inr (.inl hh.1)
  | propose m p r mt =>
    simp only [Kinds.fstep] at h
    cases hh : s.head with
    | none => simp [hh] at h
    | some D => simp only [hh] at h; split_ifs at h; cases h; exact .inl rfl
  | dec d =>
    simp only [Kinds.fstep] at h
    cases hh : s.head with
    | none => simp [hh] at h
    | some D =>
    cases hp : s.pend with
    | none => simp [hh, hp] at h
    | some c =>
      simp only [hh, hp, Kinds.fz0, ite_true, Bool.not_true, Bool.false_or] at h
      split_ifs at h <;> cases h
      all_goals first
        | exact .inl rfl
        | exact .inr (.inr ⟨D, _, rfl, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
  | withdraw p =>
    simp only [Kinds.fstep] at h
    cases hp : s.pend with
    | none => simp [hp] at h
    | some c => simp only [hp] at h; split_ifs at h; cases h; exact .inl rfl

/-- A step of the engine never drops an applied change. -/
theorem fstep_applied {g : Kinds.FEng} {own : Kinds.Module → Kinds.Move → Kinds.FS → Bool} {s s' : Kinds.FS}
    {e : Kinds.FEv} (h : Kinds.fstep g own s e = some s') : ∀ x ∈ s.applied, x ∈ s'.applied := by
  intro x hx
  cases e with
  | seed D => simp only [Kinds.fstep] at h; split_ifs at h; cases h; exact hx
  | propose m p r mt =>
    simp only [Kinds.fstep] at h
    cases hh : s.head with
    | none => simp [hh] at h
    | some D => simp only [hh] at h; split_ifs at h; cases h; exact hx
  | dec d =>
    simp only [Kinds.fstep] at h
    cases hh : s.head with
    | none => simp [hh] at h
    | some D =>
    cases hp : s.pend with
    | none => simp [hh, hp] at h
    | some c => simp only [hh, hp] at h; split_ifs at h <;> cases h <;> simp [hx]
  | withdraw p =>
    simp only [Kinds.fstep] at h
    cases hp : s.pend with
    | none => simp [hp] at h
    | some c => simp only [hp] at h; split_ifs at h; cases h; exact hx

/-- The engine's invariant holds, a document is in force, and if the ceiling is off now, or a high-impact version
was activated without a confirmation, an applied change turned it off. -/
def CInv (pop : Kinds.Pop) (s : CS) : Prop :=
  Kinds.FInv pop s.fs ∧ s.fs.head ≠ none ∧
  (∀ D, s.fs.head = some D → ceil D = false →
    ∃ x ∈ s.fs.applied, ceil x.1 = true ∧ ceil (x.2.result x.1) = false) ∧
  (∀ a ∈ s.acts, a.1 = true → a.2 = false →
    ∃ x ∈ s.fs.applied, ceil x.1 = true ∧ ceil (x.2.result x.1) = false)

theorem cinv_step {pop : Kinds.Pop} {own : Kinds.Module → Kinds.Move → Kinds.FS → Bool} {s s' : CS} {e : CEv}
    (h : CInv pop s) (hs : cstep Kinds.fz0 own s e = some s') : CInv pop s' := by
  obtain ⟨hf, hne, hr, ha⟩ := h
  cases e with
  | rule e =>
    simp only [cstep, Option.map_eq_some_iff] at hs
    obtain ⟨f, hfs, rfl⟩ := hs
    have mono := fstep_applied hfs
    rcases fstep_head hfs with h1 | h1 | ⟨D, c, hD, hm, h3⟩
    · refine ⟨Kinds.finv_step hf hfs, by simpa [h1] using hne, fun D' hD' hk => ?_,
        fun a hm h1 h2 => ?_⟩
      · obtain ⟨x, hx, hx'⟩ := hr D' (h1 ▸ hD') hk; exact ⟨x, mono x hx, hx'⟩
      · obtain ⟨x, hx, hx'⟩ := ha a hm h1 h2; exact ⟨x, mono x hx, hx'⟩
    · exact absurd h1 hne
    · refine ⟨Kinds.finv_step hf hfs, by simp [h3], fun D' hD' hk => ?_, fun a hm h1 h2 => ?_⟩
      · rw [h3, Option.some.injEq] at hD'; subst hD'
        cases hc : ceil D
        · obtain ⟨x, hx, hx'⟩ := hr D hD hc; exact ⟨x, mono x hx, hx'⟩
        · exact ⟨(D, c), hm, hc, hk⟩
      · obtain ⟨x, hx, hx'⟩ := ha a hm h1 h2; exact ⟨x, mono x hx, hx'⟩
  | activate high conf =>
    simp only [cstep] at hs
    cases hh : s.fs.head with
    | none => simp [hh] at hs
    | some D =>
      simp only [hh] at hs; split_ifs at hs with hc; cases hs
      refine ⟨hf, hne, hr, fun a hm h1 h2 => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact ha a hm h1 h2
      · simp only [List.mem_singleton] at hm; subst hm
        simp only at h1 h2; subst h1 h2
        exact hr D hh (by simpa using hc)

theorem cinv_run {pop : Kinds.Pop} {own : Kinds.Module → Kinds.Move → Kinds.FS → Bool} :
    ∀ (es : List CEv) (s s' : CS), CInv pop s → crun Kinds.fz0 own s es = some s' → CInv pop s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [crun] at hr
    cases hs : cstep Kinds.fz0 own s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (cinv_step h hs) hr

/-- A start: the document `D` in force (seeded), nothing pending, nothing logged. -/
def cs0 (pop : Kinds.Pop) (D : Kinds.Doc) : CS := ⟨⟨pop, some D, none, [], []⟩, []⟩

/-- Rule: "changing the risk ceiling is a change of the document: a ceiling turned off takes effect only through a
completed change judged by the meta rows before it; no kind is blocked". From a document in force with the ceiling
on (passing the lock-out check), for every module's own checks, if a high-impact version was activated without a
person's bound confirmation, a completed change turned the ceiling off, and it satisfies `Kinds.AppOk` under the
document in force before it (`Kinds.judged_by_predecessor`). Who may confirm it (a person only, apart from its
writer) is the data of those meta rows: under policy-admin, `approve` by a person (`ceiling_off_by_two_ais`). -/
theorem ceiling_change_is_rule_change (own : Kinds.Module → Kinds.Move → Kinds.FS → Bool) (pop : Kinds.Pop)
    (D : Kinds.Doc) (hsat : D.mr.sat Kinds.fz0 pop = true) (hc : ceil D = true) (es : List CEv) (s : CS)
    (h : crun Kinds.fz0 own (cs0 pop D) es = some s) :
    ∀ a ∈ s.acts, a.1 = true → a.2 = false →
      ∃ x ∈ s.fs.applied, ceil x.1 = true ∧ ceil (x.2.result x.1) = false ∧ Kinds.AppOk pop x := by
  have h0 : CInv pop (cs0 pop D) :=
    ⟨⟨rfl, by simp [cs0], by simp [cs0], fun D' hD' => by
      simp only [cs0, Option.some.injEq] at hD'; subst hD'; exact hsat, fun h => by simp [cs0] at h, by simp [cs0]⟩,
     by simp [cs0], fun D' hD' hk => by simp only [cs0, Option.some.injEq] at hD'; subst hD'; simp [hc] at hk,
     by simp [cs0]⟩
  have hi := cinv_run es _ s h0 h
  intro a hm h1 h2
  obtain ⟨x, hx, hx1, hx2⟩ := hi.2.2.2 a hm h1 h2
  exact ⟨x, hx, hx1, hx2, hi.1.2.2.1 x hx⟩

/-- Persons 1 and 2, AI 7. -/
def ceilPop : Kinds.Pop := [(Kinds.pa 1, .person), (Kinds.pa 2, .person), (Kinds.pa 7, .agent)]

/-- A document with the ceiling `risk` under policy-admin (`widen` 1, `meta` 1, separation `sep`). -/
def oneD (risk sep : Bool) : Kinds.Doc := ⟨[risk], Kinds.admin 1 1 sep⟩

/-- Non-vacuity: with the ceiling on, an AI activates a low-impact version alone; a high-impact one without the
confirmation is refused; under separation, person 1 proposes the ceiling off, person 2 approves, then the
high-impact version activates with no confirmation. -/
theorem ceiling_change_witness :
    (crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true true)) [.activate false false]).isSome = true ∧
    crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true true)) [.activate true false] = none ∧
    (crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true true)) [.rule (.propose .flow (Kinds.pa 1) [false] none),
      .rule (.dec (Kinds.dP .flow .approve 2)), .activate true false]).map (fun s => s.acts) =
      some [(true, false)] := by
  decide

/-- The writer turning the ceiling off ALONE is a data choice (round table 36): under separation in the meta rows,
writer 1's own approve is refused, so the activation is refused; under a company of one's meta rows (no separation)
it is accepted. -/
theorem ceiling_off_by_its_writer :
    crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true true)) [.rule (.propose .flow (Kinds.pa 1) [false] none),
      .rule (.dec (Kinds.dP .flow .approve 1)), .activate true false] = none ∧
    (crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true false)) [.rule (.propose .flow (Kinds.pa 1) [false] none),
      .rule (.dec (Kinds.dP .flow .approve 1)), .activate true false]).map (fun s => s.acts) =
      some [(true, false)] := by
  decide

/-- "Two AIs turn the ceiling off" (the L96 audit's counterexample) is refused under policy-admin (a widening is
confirmed by `approve` only, and `approve` by a person): AI 7 proposes it off, its `activate` is refused, the
ceiling stays on. A document whose meta rows let `activate` confirm a widening is a legal data choice: accepted. -/
theorem ceiling_off_by_two_ais :
    crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop (oneD true false)) [.rule (.propose .policy (Kinds.pa 7) [false] none),
      .rule (.dec (Kinds.dA .policy .activate 7)), .activate true false] = none ∧
    (crun Kinds.fz0 Kinds.allOwn (cs0 ceilPop ⟨[true], { Kinds.admin 1 1 false with moves := fun _ mv => mv != .reject }⟩)
      [.rule (.propose .policy (Kinds.pa 7) [false] none), .rule (.dec (Kinds.dA .policy .activate 7)),
        .activate true false]).map (fun s => s.acts) = some [(true, false)] := by
  decide

end Z0laws.Flow

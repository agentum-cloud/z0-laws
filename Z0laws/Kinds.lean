import Z0laws.Grants
import Z0laws.Approval
import Z0laws.Intersects

/-!
# Kinds: a principal is a person, an AI agent, a machine service, unknown, or the system

A principal has a KIND, a claim set by the issuer that can only narrow (a login
session is a person; a key is minted by a person with a declared kind, agent or service, never person; an MCP client's
OAuth token is an agent; a flow run is a service on behalf of a person). Two more kinds:
`unknown`, a token nothing classified (an old key, a verifier that sets none, a claim of `system`), and `system`, the
engine itself (a handler's write-back, stdio without `Z0_ACTOR`), never issued to a token. `unknown` and `system`
never decide (engine). Who may approve, how many, whether apart from the writer, is DATA: the meta rows of the policy
document ("approve stays person-only" is the DEFAULT ROW of the shipped templates,
changed only as a loosening judged by the meta rows before it), evaluated by ONE check (`floorCheck`). That the approver differs from the requester and from every writer is the SWITCHABLE
separation-of-duties ceiling (a Rule with or without it; a company of one person turns it off). An
agent holds nothing standing: it acts within its person's grant, under the ceilings, with none of its person's
exceptions. Earlier statements reused (not their machinery): `requester_not_approver`, `agent_never_approves`,
`agent_bounded`, `agent_ignores_person_exceptions` (`Spec/AccessGuard.lean`, `Spec/Access.lean`, no longer
in the build).

Model.
* Tokens (`Tok`: kind, parent, how it was issued, actor, and `of`, the person whose session consented to or minted
  it). `tstep` issues one token: `login a` (a person, no parent), `consent i c` (an MCP client's OAuth token under
  person session `i`: an agent, `of` that person), `mint i k c` (a key under token `i` declaring kind `k`: only under a
  person's token, never declared person, `of` the minter), `refresh i` (a copy), `delegate i k c` (the meet of the
  asked kind and the parent's, `of` inherited), `run i c` (a flow run under `i`: a service, `of` no one).
  `Kind.rank` orders person 3, agent 2, service 1, unknown (and system, never issued) 0; that agent is above service is the model's choice (a flow an agent
  activates runs as a service), not a rule of z0; the laws use only "nothing below person reaches person" and "a kind never
  rises". `TEng` names the issuer's checks (`minter`, `declared`, `meet`, `nosys`); each control drops one;
  `minter` and `declared` are the rows of the shipped `z0/keys` template, `meet` and `nosys` engine.
* Decisions on one record (`Approval`'s lifecycle, each event with the `Cred` of its request's token: its kind and
  `of`). `kstep` first applies the deny rows `pc` of the policy document (DATA: `personOnly acts` is the shipped
  `z0/person-only` template at its parameter `actions`, `pz0` its default on approve and reject), then runs `Approval.step` with the approve rule `sodRule sod`: with the ceiling (`sod`) it is `Approval.zrule` (no actor
  of the approver is a recorded writer), without it every approval passes. A write is recorded through `tr r`:
  `strict` records the writer's actor and chain (`Approval.Principal.ids`); `perWrite` leaves out of an agent's write
  the person its TOKEN names (`instr`: `of`, and only when that person heads the principal's chain). A Rule's `Mode`:
  `strict`; `oversight` (the default) records `perWrite` only on a record every write of which (create, edit, line,
  submit, since creation, rejects included) is an agent's write instructed by one person `h` (`solo`, `nv`), else
  `strict`; the controls' `perWrite` (per write, whoever else wrote) and `byHead` (the OLD variant: an agent-kind
  write without its chain head, whoever the token names).
* Decisions on grants (`Grants`): `allowK` is `Grants.allow` where a ceiling may be lifted by an exception
  `(actor, operation)` only for a PERSON's request (v2 has no exceptions yet, the list models the
  module that may add them; with none it is `Grants.allow`).

Laws.
* `system_never_issued`: in every store z0's issuer reaches, no token is of kind `system` (a request for it is issued
  as `unknown`).
* The ENGINE, parametric in the document: `floor_in_shared_check` (every
  accepted decision satisfies `DecOk` under the meta rows in force: `floorCheck` restated, RECORD); `judged_by_predecessor`
  (every completed change, its meta rows included, was confirmed as the meta rows of the document BEFORE it ask:
  count per class, allowed actors, moves, person-only moves by persons, apart by ids where asked; never `unknown` or
  `system`); `no_lockout_at_activate` (the seed and every activation leave meta rows that pass the lock-out check,
  counted by kind); `seed_only_when_empty` (amended by the owner declaration, L3: `declare_once`, `declare_acts`,
  `declare_first_boot`, `replay_changes_nothing`, `declared_inv`, `declare_no_lockout`, `api_keeps_history`; controls
  `old_declaration_restores`, `restart_keeps_api_edit`, `recreated_account_acts`, `removed_confirmation_counts`,
  `absent_owner_refused`; the hand-over: `shipped_judge_ignores_state`, `handover_ignores_edits`, controls `live_table_blocks`, `shipped_denial_refuses`, `closed_table_existing_user`);
  `empty_head_closed`; `every_change_reachable` (from ANY document in force,
  a change pending or not: its writer may always withdraw it, an engine mechanism, not a meta row; every rows and
  every meta rows that pass the lock-out check are reached by a run z0 accepts) and its instance
  `every_switch_reversible` (every row on can be turned off); `expand_deterministic` (TRUE BY CONSTRUCTION: a World
  item).
* INSTANCES over the shipped templates (who may approve, how many, whether apart, is DATA; each holds
  at every parameter of its template and has a control where the row is dropped): `approve_needs_person`
  (`z0/person-only`, every `actions`), `four_eyes_no_self_approval` (`z0/four-eyes`, every mode),
  `person_mints_person_key` and `service_mints_agent_key` (`z0/keys`), `writer_floor_on_ordinary` and
  `team_template_floor` (`z0/policy-admin`, every `widen`, `meta`, `separate`). (`Settings.high_impact_needs_person`
  was dropped: a setting change is approved by counted records, `SettingsApproval`.)
* `unknown_stays_unknown`: every descendant of an `unknown` token is `unknown` (`unknown` ranks below service).
* `kind_narrowing_only`: in every token store z0's issuer reaches, along every chain of derivations (mint, refresh,
  delegation, consent, flow run) a kind never rises, so a descendant of an agent or service token is never a person.
* `person_token_origin` (AMENDED): a person-kind token is a login, a refresh or delegation
  of a person-kind token, or the redemption of a code under a person-kind session by a client whose ceiling, read in
  the issuing transaction, is person; never a mint (a key is never a person), a consent or a flow run;
  `person_token_origin_no_code` is the old statement for a token not issued by a code; `code_kinds_witness`,
  control `code_ignoring_session_makes_person`.
* `agent_names_its_person`: a token whose row names a person `a` descends from a person-kind token of actor `a`.
* Whose vote it is, where a count tests `created_by in people` (`countedVotes`, `Tok.stamp`). `counted_vote_is_a_members`: with
  the kind left out a counted vote bears the name of one of the people, and may be their agent's. `counted_own_vote_is_a_persons`:
  with `created_kind eq person` beside it, it was given with a person's token that descends from no other kind.
  `flow_vote_is_nobodys`: a run's vote is in neither count. `persons_outside_wrote`: an allow row "no member wrote it" with
  `created_kind eq person` beside it. Witness and control `agent_votes_for_its_person`; controls `flow_hides_who_started_it`
  (without the kind such a row admits what a flow of theirs wrote, and with `ne service` what a standing agent of theirs
  wrote), `delegated_person_votes_for_her` (a person's token delegated to another person bears the first one's name).
* `approve_needs_person`: under the person-only rows at every `actions`, for every mode and WITH OR WITHOUT the
  separation ceiling, in every accepted run every decision `actions` names was made with a person's token; an agent
  never approves, a service counts as no approver, where the row names approve.
* `separation_is_switchable`: for each mode, "the approver is no writer the mode RECORDS (under `strict`: every
  writer, delegation chains included)" holds over every accepted run EXACTLY WHEN the ceiling is in the Rule (an iff):
  on, it is `Approval.no_self_approval`; off, `sole_person_approves_own` is accepted. No exception: two Rules.
* `solo_oversight` (`agent_draft_oversight` with its witnesses): with the ceiling on, under `oversight`, an approver
  who is a writer in the STRICT sense is the person `x` the create's token names, and every write was an agent's write
  instructed by `x`: the only writer who may approve is the person whose agents alone wrote the record. The DEFAULT of
  `contrib/grants` is `oversight`, by the rule ("the person who instructed the AI is not
  blocked by their own agent's draft"), narrowed by an audit; `strict` is the other Rule.
* `agent_bounded`: an agent's decision (kind not person) at instant `t`, through grants each a child of a grant of its
  person, allows only what its person's own decision through that parent, at the same instant, under the same
  ceilings, with NO exception, allows. It is over the dropped grants design; z0's statement is
  `Delegation.via_le_direct` (see the law's docstring).
Non-vacuity: `system_claim_is_unknown`, `unknown_delegates_unknown`, `floor_witness`, `solo_template_reversible`,
`person_only_witness` (every `actions`), `expand_witness`
`kinds_witness`, `delegated_agent_names_no_person`, `approval_witness`, `sole_person_approves_own`,
`agent_draft_confirmed`, `agent_allowed_witness`.
Controls: `freeze_without_withdraw` (`withdraw` dropped: the audit's freeze), `phantom_writer` (`writerKind`
dropped), `lockout_counts_unknown` (`closed` dropped in the count), `lockout_counts_principals` (`actors` dropped),
`lockout_ignores_who` (`who` dropped), `propose_guards` (a proposer not present, a second proposal), `publish_counts`
(non-vacuity of `publish`), `copied_kind_mints_system` (`nosys` dropped), `unknown_and_system_decide_without_person_check`,
`downgrade_under_new_value` (`old` dropped: a meta change judged under its own value), `module_skips_floor` (`uses`
dropped: an AI outside `who` rejects), `unknown_system_confirm` (`closed` dropped), `writer_by_actor_only` (`ids`
dropped: Ana confirms what her agent proposed), `cross_module_confirm` (`sameMod` dropped), `lockout_alone` (`sat`
dropped: Ana puts separation into her meta rows alone and can never turn a row off), `lockout_not_by_kind` (`byKind`
dropped: her AI counted as a second approver), `seed_overwrites` (`once` dropped), the `meet` half of
`unknown_delegates_unknown`; the second halves of `person_mints_person_key` (`declared` dropped) and
`service_mints_agent_key` (`minter` dropped), `trusted_delegate_makes_person` (`meet` dropped);
`agent_approves_without_person_check` (the person-only row dropped), `person_only_reject_only` (`approve` left out of
`actions`), the second half of `writer_floor_on_ordinary` (four-eyes on the ordinary class), `team_without_person_row`
(policy-admin's person row dropped), `sole_person_approves_own` (the four-eyes row dropped),
`service_rejects_without_person_check`; `instructor_who_edits_is_writer` (every mode refuses); `oversight_edit_door`
(the audit's door: Carol creates, Ana's agent edits, Carol submits, Ana approves: `perWrite` and `byHead` accept,
`oversight` refuses); `delegate_narrowed_to_agent` (Bob, a person acting for Ana, narrows his token to agent and
writes: `byHead` accepts, `oversight` refuses); `chain_order_door` (a chain written root first: `byHead` drops Ana);
`exception_through_person`. The safe-side over-refusal: Ana's agent drafts, Carol submits, Ana approves: refused
(`agent_draft_confirmed`).

What these laws do NOT say. How the issuer establishes a kind (the token's claim is trusted as issued: that it reaches
the request unchanged is `Tokens.kind_separation` and the digest); that the `Cred` of an event is the kind and `of` of
the token that authenticated it: `kstep` takes it per event as a free value, nothing ties it to a `Tok` that `trun`
issued (a world line); who holds a token (`Flow`: a kind is what the issuer set, never who holds it: a person may hand
a service key to an AI); the order between agent and service; anything of a service's writes beyond recording its
whole chain; a person's confirmation of a flow (`Flow.high_impact_needs_bound_confirmation`) and agents' external
effects, approve-once, budget and suspend (`Agents`); groups, eligibility, "a second eligible approver exists" (v1's
`sole`): here the ceiling is a choice of Rule, never computed from the data; the reject's rule beyond the kind.
Activating an internal-only flow is a move an agent may make, not an approval (`Flow.activation_witness`). The engine
model: one pending change at a time; each module's own checks are a free function; rows are switches (on only
restricts) and the class of a change is computed from them; the principals present are fixed in a run (a removal or a
kind change is a World item: the lock-out check reruns there); which move belongs to which module is not modelled;
what an AI may do beyond the rows (its authority a subset of its delegator's) is `Grants.derive_le`, cited. `who`
reads the actor only. The shipped templates' rows are instances (`admin` is policy-admin's meta rows; `z0/team` ships
no meta rows of its own: a team's document includes policy-admin, so `team_template_floor` is stated over `admin`).
`every_change_reachable` assumes every module's own check passing (`allOwn`) and principals with distinct actors
(World: one row per actor; the lock-out check itself counts distinct actors). RECORD: `need`
counts distinct actors and "apart" is compared with the writer only, so a person and her own AI count as two: under
meta rows that drop the person-only row and ask 2, one person with her AI completes the change (reaching those rows
needs a loosening judged by the rows before it); confirmers pairwise apart is not modelled. Under the default
template the AI is not counted and its approve is refused; Ana's AI becomes her second approver only after she drops
the person-only row (a loosening `check` reports); "two humans whatever the data" would be a new engine rule
(confirmers pairwise apart), left as a product decision. Reachability assumes the writer withdraws or the others
decide: one writer can hold the single pending slot (a stall, not a lock-out), and only the writer can release it.
RECORD: with a fixed
population the lock-out check at activation repeats the one at the proposal; it bites at a removal (World). The
lock-out check sees neither the deny rows nor which moves a module accepts (World). Template expansion is modelled for policy-admin's meta rows only (`expand`); the person-only
template's `on-behalf` row (the proposed atom `delegated`) is not modelled. The instances say what the DEFAULT rows
give; a document may loosen them (a legal data choice, judged by the meta rows before it, `judged_by_predecessor`).

The world the Go must make true: a token row stores its kind and its person (`of`), set only by the issuer: a login
session is `person`, a key's kind is declared at mint (agent or service) by a request authenticated as a person and
names that person, an OAuth token issued to an MCP client by `consent` is `agent` and names the consenting person, a token issued by
the redemption of a code is the meet of the session's kind and the client's ceiling read in the issuing transaction
and names the session's person (`OAuth`), a refresh
copies both, a delegation's kind is at most its parent's and keeps its parent's person, a flow run's principal is
`service`; no token is ever issued `KindSystem` (a mint, a delegation or an OIDC claim asking `system` gets `unknown`:
oidc maps `system` to unknown); an old key or a verifier that sets no kind gives `KindUnknown`; a handler's write-back
and stdio without `Z0_ACTOR` carry `KindSystem`, never the empty actor of "no sign-in"; the Verifier puts the row's kind and person in the Principal (the event's `Cred`); the principal of a
consented or minted token has the chain `[its person] ++ that person's chain`; a delegation's principal carries the
delegating principal's actor and chain (so a delegated agent token's chain starts with the agent, and the person its
inherited `of` names never heads it); ONE evaluation of the meta rows (`floorCheck`) decides every decision move of
every module (settings `confirm` AND `reject`, policy `activate`, flow `publish`): it refuses `unknown` and `system`
for every move, refuses a decision of another module than the change's, and applies the meta rows read in the
decision's transaction BEFORE the change (who, the count per class, the moves that confirm a class, the moves kept to
persons, apart by ids: actor and chain, as `Approval.zrule`); the class of a change (ordinary, narrows, widens, meta)
is computed by the server from the document, never taken from the request, and whatever it cannot read as a narrowing
is a widening (fail closed); the lock-out check runs at `check`, at activation, at the seed, and at every removal or
kind change of a counted principal (a removal that fails it is refused, or goes through the operator path of 9.48;
a removal clears that principal's pending change: a removed principal's pending change is gone),
and passes only when EVERY class of change can complete: some principal present of a kind that may decide (never
`unknown` or `system`) can write it and enough DISTINCT allowed actors present, of a kind that may decide and confirm
it (a person for a person-only move), apart from that writer where asked, can confirm it; it refuses a document some
class of which can never complete even when one meta change would repair it (a deliberate safe choice: the check is
local and testable); only a principal of a kind that may decide proposes; the writer of a pending change may always
withdraw it, whatever the meta rows say; the deny rows never gate the decision moves the meta rows list, and a module
accepts every move its meta rows list; the seed writes only on an empty head; an empty or
unreadable head is closed; template expansion reads only the provenance it records (template, version,
parameters), never a file, a clock or the database; the shipped templates' default rows give person-only approve
(`z0/person-only`), the approver apart from the writers under `z0/four-eyes`, keys minted only under a person's token
and never declared person (`z0/keys`), a person to confirm a high-impact setting (`z0/settings-approval`); the issuer runs a
flow under an unknown token as `unknown`, never `service`; a write by an agent records `created_by` = the person its token names and
`via` = the agent (`Tok.stamp`), a run's write its flow's own id, and a standing agent's its own, which no person has; no person's
token is delegated to another person (`delegated_person_votes_for_her`); the root keeps the `writers` set
(actor and whole chain of every write) and a column `solo_of`, set
to the person by an agent's create instructed by that person and cleared by any other write, in the UPDATE that
appends to `writers`; with the ceiling on, the approve rule refuses an approver in `writers` unless it is `solo_of`
and the agents' recorded writes (without that person) do not name it; an agent's grant is a child of its person's
grant (`Grants.issue`), never a root; an exception, if a module adds them, is read only for a person's request.
-/

namespace Z0laws.Kinds

/-- The kind of a principal. -/
inductive Kind
  | person
  | agent
  | service
  /-- A token nothing classified: an old key, a verifier that sets no kind, or a claim of `system` (mapped). -/
  | unknown
  /-- The engine itself: a handler's write-back, stdio without `Z0_ACTOR`. Never issued to a token. -/
  | system
deriving DecidableEq

/-- person 3, agent 2, service 1, unknown and system 0 (`unknown` strictly below every classified kind: a token
nothing classified never delegates to, nor runs as, a kind with more authority; `system` is never issued). -/
def Kind.rank : Kind → Nat
  | .person => 3
  | .agent => 2
  | .service => 1
  | .unknown | .system => 0

theorem rank_lt_person {k : Kind} : k.rank < 3 ↔ k ≠ .person := by cases k <;> simp [Kind.rank]

/-- The narrower of two kinds. -/
def meet (a b : Kind) : Kind := if a.rank ≤ b.rank then a else b

theorem meet_le (a b : Kind) : (meet a b).rank ≤ b.rank := by unfold meet; split_ifs <;> omega

/-! ## `kind_narrowing_only`, `person_token_origin`, `agent_names_its_person` -/

/-- How a token was issued. -/
inductive How
  | login
  | consent
  | mint
  | refresh
  | delegate
  | run
  /-- A token issued by the redemption of an authorization code (`OAuth`): the client's ceiling read in the issuing
  transaction is recorded, as the law reads it. -/
  | code (ceil : Kind)
deriving DecidableEq

/-- A token row: its kind, the token it was derived from, how, its actor, and `of`: the person whose session
consented to or minted it (the agent's or key's person, inherited by a refresh or a delegation). -/
structure Tok where
  kind : Kind
  parent : Option Nat
  how : How
  actor : Nat
  of : Option Nat
deriving DecidableEq

abbrev TS := List Tok

/-- The issuer's events; a token's id is its index; `c` is the new token's actor. -/
inductive TEv
  | login (a : Nat)
  | consent (i c : Nat)
  | mint (i : Nat) (k : Kind) (c : Nat)
  | refresh (i : Nat)
  | delegate (i : Nat) (k : Kind) (c : Nat)
  | run (i c : Nat)
  /-- The redemption of a code issued under session token `i` to client `c` whose ceiling, read in the issuing
  transaction, is `ceil` (the amendment of `person_token_origin`). -/
  | code (i c : Nat) (ceil : Kind)

/-- The issuer's four checks, each dropped by a control: a mint needs a person's token (`minter`), a mint never
declares person (`declared`) (these two are the rows of the shipped `z0/keys` template, data, on in `tz0`;
`person_mints_person_key` and `service_mints_agent_key` are the instances), a delegation's kind is the meet with its parent's (`meet`), a requested `system` is read
as `unknown` (`nosys`: a token never claims the engine's kind). -/
structure TEng where
  minter : Bool
  declared : Bool
  meet : Bool
  nosys : Bool := true

def tz0 : TEng := ⟨true, true, true, true⟩

/-- The kind a request asks for, as the issuer reads it: `system` is never granted (`unknown` instead). -/
def claim (g : TEng) (k : Kind) : Kind := if g.nosys && k == .system then .unknown else k

/-- One issue. -/
def tstep (g : TEng) (s : TS) : TEv → Option TS
  | .login a => some (s ++ [⟨.person, none, .login, a, none⟩])
  | .consent i c => (s[i]?).bind fun t =>
      if t.kind = .person then some (s ++ [⟨.agent, some i, .consent, c, some t.actor⟩]) else none
  | .mint i k c => (s[i]?).bind fun t =>
      if (!g.minter || decide (t.kind = .person)) && (!g.declared || decide (k ≠ .person)) then
        some (s ++ [⟨claim g k, some i, .mint, c, some t.actor⟩]) else none
  | .refresh i => (s[i]?).map fun t => s ++ [{ t with parent := some i, how := .refresh }]
  | .delegate i k c => (s[i]?).map fun t =>
      s ++ [⟨if g.meet then meet (claim g k) t.kind else claim g k, some i, .delegate, c, t.of⟩]
  | .run i c => (s[i]?).map fun t => s ++ [⟨if g.meet then meet .service t.kind else .service, some i, .run, c, none⟩]
  | .code i c ceil => (s[i]?).map fun t =>
      s ++ [⟨if g.meet then meet (claim g ceil) t.kind else claim g ceil, some i, .code ceil, c,
        if t.kind = .person then some t.actor else t.of⟩]

def trun (g : TEng) : TS → List TEv → Option TS
  | s, [] => some s
  | s, e :: es => (tstep g s e).bind fun s' => trun g s' es

/-- `j` is `i` or an ancestor of `i`. -/
inductive Anc (s : TS) : Nat → Nat → Prop
  | refl (i : Nat) : Anc s i i
  | up {i j k : Nat} {t : Tok} : s[i]? = some t → t.parent = some j → Anc s j k → Anc s i k

theorem get_append {s : TS} {i : Nat} {t : Tok} (x : Tok) (h : s[i]? = some t) : (s ++ [x])[i]? = some t := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem get_last (s : TS) (x : Tok) : (s ++ [x])[s.length]? = some x := by simp

theorem anc_append {s : TS} (x : Tok) {i j : Nat} (h : Anc s i j) : Anc (s ++ [x]) i j := by
  induction h with
  | refl i => exact .refl i
  | up hi hp _ ih => exact .up (get_append x hi) hp ih

/-- What every token of a reachable store satisfies. -/
def TokOk (s : TS) (i : Nat) (t : Tok) : Prop :=
  (∀ j, t.parent = some j → ∃ u : Tok, s[j]? = some u ∧ t.kind.rank ≤ u.kind.rank) ∧
  (t.kind = .person → (t.how = .login ∧ t.parent = none) ∨
    ((t.how = .refresh ∨ t.how = .delegate) ∧ ∃ j, ∃ u : Tok, t.parent = some j ∧ s[j]? = some u ∧ u.kind = .person) ∨
    (t.how = .code .person ∧ ∃ j, ∃ u : Tok, t.parent = some j ∧ s[j]? = some u ∧ u.kind = .person)) ∧
  (∀ a, t.of = some a → ∃ j, ∃ u : Tok, Anc s i j ∧ s[j]? = some u ∧ u.kind = .person ∧ u.actor = a)

def TInv (s : TS) : Prop := ∀ (i : Nat) (t : Tok), s[i]? = some t → TokOk s i t

theorem tokOk_append {s : TS} {i : Nat} {t : Tok} (x : Tok) (h : TokOk s i t) : TokOk (s ++ [x]) i t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, fun hk => ?_, fun a ha => ?_⟩
  · obtain ⟨u, hu, hr⟩ := h1 j hj; exact ⟨u, get_append x hu, hr⟩
  · rcases h2 hk with h | ⟨hw, j, u, hj, hu, hk'⟩ | ⟨hw, j, u, hj, hu, hk'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hw, j, u, hj, get_append x hu, hk'⟩)
    · exact Or.inr (Or.inr ⟨hw, j, u, hj, get_append x hu, hk'⟩)
  · obtain ⟨j, u, ha', hu, hk, hac⟩ := h3 a ha; exact ⟨j, u, anc_append x ha', get_append x hu, hk, hac⟩

theorem tinv_append {s : TS} (h : TInv s) (x : Tok) (hx : TokOk (s ++ [x]) s.length x) : TInv (s ++ [x]) := by
  intro i t hi
  rcases Nat.lt_or_ge i s.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi; exact tokOk_append x (h i t hi)
  · rw [List.getElem?_append_right hl] at hi
    have hi0 : i - s.length = 0 := by
      cases hh : i - s.length with
      | zero => rfl
      | succ n => rw [hh] at hi; simp at hi
    have : i = s.length := by omega
    subst this
    rw [hi0] at hi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hx

theorem meet_person {a b : Kind} (h : meet a b = .person) : b = .person := by
  unfold meet at h; split_ifs at h with hr
  · subst h; cases b <;> simp_all [Kind.rank]
  · exact h

theorem meet_person_left {a b : Kind} (h : meet a b = .person) : a = .person := by
  unfold meet at h; split_ifs at h with hr
  · exact h
  · subst h; cases a <;> simp_all [Kind.rank]

theorem tinv_step {s s' : TS} (h : TInv s) (e : TEv) (hs : tstep tz0 s e = some s') : TInv s' := by
  cases e with
  | login a =>
    cases hs
    exact tinv_append h _ ⟨by simp, fun _ => Or.inl ⟨rfl, rfl⟩, by simp⟩
  | consent i c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.bind_some] at hs; split_ifs at hs with hk; cases hs
      refine tinv_append h _ ⟨fun j hj => ?_, by simp, fun a ha => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj; exact ⟨t, get_append _ hi, by simp [hk, Kind.rank]⟩
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨i, t, .up (get_last _ _) rfl (.refl i), get_append _ hi, hk, rfl⟩
  | mint i k c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.bind_some, tz0, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hs
      split_ifs at hs with hk; cases hs
      refine tinv_append h _ ⟨fun j hj => ?_, fun hp => by cases k <;> simp_all [claim, tz0], fun a ha => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj
        refine ⟨t, get_append _ hi, ?_⟩; rw [hk.1]; cases k <;> simp [Kind.rank, claim, tz0]
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨i, t, .up (get_last _ _) rfl (.refl i), get_append _ hi, hk.1, rfl⟩
  | refresh i =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      obtain ⟨-, -, h3⟩ := h i t hi
      refine tinv_append h _ ⟨fun j hj => ?_, fun hk => ?_, fun a ha => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj; exact ⟨t, get_append _ hi, le_rfl⟩
      · exact Or.inr (Or.inl ⟨Or.inl rfl, i, t, rfl, get_append _ hi, hk⟩)
      · obtain ⟨j, u, ha', hu, hk, hac⟩ := h3 a ha
        exact ⟨j, u, .up (get_last _ _) rfl (anc_append _ ha'), get_append _ hu, hk, hac⟩
  | delegate i k c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq, tz0, ite_true] at hs; subst hs
      obtain ⟨-, -, h3⟩ := h i t hi
      refine tinv_append h _ ⟨fun j hj => ?_, fun hk => ?_, fun a ha => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj; exact ⟨t, get_append _ hi, meet_le _ t.kind⟩
      · exact Or.inr (Or.inl ⟨Or.inr rfl, i, t, rfl, get_append _ hi, meet_person hk⟩)
      · obtain ⟨j, u, ha', hu, hk, hac⟩ := h3 a ha
        exact ⟨j, u, .up (get_last _ _) rfl (anc_append _ ha'), get_append _ hu, hk, hac⟩
  | run i c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq, tz0, ite_true] at hs; subst hs
      refine tinv_append h _ ⟨fun j hj => ?_, fun hk => ?_, by simp⟩
      · simp only [Option.some.injEq] at hj; subst hj; exact ⟨t, get_append _ hi, meet_le _ t.kind⟩
      · have := meet_person hk; cases ht : t.kind <;> simp_all [meet, Kind.rank]
  | code i c ceil =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq, tz0, ite_true] at hs; subst hs
      obtain ⟨-, -, h3⟩ := h i t hi
      refine tinv_append h _ ⟨fun j hj => ?_, fun hk => ?_, fun a ha => ?_⟩
      · simp only [Option.some.injEq] at hj; subst hj; exact ⟨t, get_append _ hi, meet_le _ t.kind⟩
      · have hl := meet_person_left hk
        have hc : ceil = .person := by cases ceil <;> simp_all [claim]
        subst hc
        exact Or.inr (Or.inr ⟨rfl, i, t, rfl, get_append _ hi, meet_person hk⟩)
      · by_cases hp : t.kind = .person
        · simp only [hp, ite_true, Option.some.injEq] at ha; subst ha
          exact ⟨i, t, .up (get_last _ _) rfl (.refl i), get_append _ hi, hp, rfl⟩
        · simp only [hp, ite_false] at ha
          obtain ⟨j, u, ha', hu, hk, hac⟩ := h3 a ha
          exact ⟨j, u, .up (get_last _ _) rfl (anc_append _ ha'), get_append _ hu, hk, hac⟩

theorem tinv_run : ∀ (es : List TEv) (s s' : TS), TInv s → trun tz0 s es = some s' → TInv s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [trun] at hr
    cases hs : tstep tz0 s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (tinv_step h e hs) hr

theorem tinv_reach {es : List TEv} {s : TS} (h : trun tz0 [] es = some s) : TInv s :=
  tinv_run es [] s (fun _ _ h => by simp at h) h

theorem anc_rank {s : TS} (h : TInv s) {i j : Nat} (ha : Anc s i j) :
    ∀ ti tj, s[i]? = some ti → s[j]? = some tj → ti.kind.rank ≤ tj.kind.rank := by
  induction ha with
  | refl i => intro ti tj h1 h2; rw [h1] at h2; cases h2; exact le_rfl
  | up hi hp _ ih =>
    intro ti tj h1 h2
    rw [hi] at h1; cases h1
    obtain ⟨u, hu, hr⟩ := (h _ _ hi).1 _ hp
    exact hr.trans (ih u tj hu h2)

/-- Rule: "a kind is a claim set by the issuer and can only narrow: an agent or service token never becomes a person
through refresh, mint, delegation or a flow". In every store z0's issuer reaches from the empty one, along every chain
of derivations a token's kind is at most its ancestor's, so a token with an ancestor that is not a person is not a
person. -/
theorem kind_narrowing_only (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (i j : Nat) (ti tj : Tok)
    (ha : Anc s i j) (hi : s[i]? = some ti) (hj : s[j]? = some tj) :
    ti.kind.rank ≤ tj.kind.rank ∧ (tj.kind ≠ .person → ti.kind ≠ .person) := by
  have hr := anc_rank (tinv_reach h) ha ti tj hi hj
  exact ⟨hr, fun hn => rank_lt_person.1 (lt_of_le_of_lt hr (rank_lt_person.2 hn))⟩

/-- Rule: "a login session is a person; a key is never a person; an MCP client's token is an agent", AMENDED
so that the app's own front end can log in by the code flow: in every store z0's issuer reaches,
a person-kind token is (a) a login (no parent), (b) a refresh or a delegation of a person-kind token, or (c) a token
issued by the redemption of a code, under a person-kind session, to a client whose ceiling READ IN THE ISSUING
TRANSACTION is person (`How.code .person`); never a mint, a consent or a flow run. Why: without (c) the customer's own
web front end, logging in through `/authorize`, would get an AI's token and be refused by the person-only rows. That a
client's ceiling is person is DATA, set by a create judged by a policy row (`OAuth.ceiling_judged`): no hardcoded
rule. The old statement is the case of a store with no `code` event (`person_token_origin_no_code`). -/
theorem person_token_origin (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (i : Nat) (t : Tok)
    (hi : s[i]? = some t) (hk : t.kind = .person) :
    (t.how = .login ∧ t.parent = none) ∨
      ((t.how = .refresh ∨ t.how = .delegate) ∧ ∃ j, ∃ u : Tok, t.parent = some j ∧ s[j]? = some u ∧ u.kind = .person) ∨
      (t.how = .code .person ∧ ∃ j, ∃ u : Tok, t.parent = some j ∧ s[j]? = some u ∧ u.kind = .person) :=
  (tinv_reach h i t hi).2.1 hk

/-- Every consequence of the statement before the amendment: a person-kind token not issued by a code is a login, or a
refresh or delegation of a person-kind token. -/
theorem person_token_origin_no_code (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (i : Nat) (t : Tok)
    (hi : s[i]? = some t) (hk : t.kind = .person) (hc : ∀ k, t.how ≠ .code k) :
    (t.how = .login ∧ t.parent = none) ∨
      ((t.how = .refresh ∨ t.how = .delegate) ∧ ∃ j, ∃ u : Tok, t.parent = some j ∧ s[j]? = some u ∧ u.kind = .person) :=
  match person_token_origin es s h i t hi hk with
  | .inl x => .inl x
  | .inr (.inl x) => .inr x
  | .inr (.inr x) => absurd x.1 (hc _)

/-- Non-vacuity of the amendment: Ana (1) logs in (0); the app's own front end (client 7, ceiling person) redeems a
code under her session: a person (1, `of` Ana); ChatGPT (client 8, ceiling agent): an agent (2); a code under her
MCP client's agent token (4) to a client of ceiling person: an agent (5): the meet never rises above the session. -/
theorem code_kinds_witness :
    (trun tz0 [] [.login 1, .code 0 7 .person, .code 0 8 .agent, .consent 0 9, .code 3 10 .person]).map
      (List.map fun t => (t.kind, t.of)) =
      some [(.person, none), (.person, some 1), (.agent, some 1), (.agent, some 1), (.agent, some 1)] := by
  decide

/-- Control (`meet` dropped on a code): "the issuer takes the client's ceiling alone": a code under an agent token to
a client of ceiling person issues a person token whose parent is an agent (the amended `person_token_origin` fails);
z0 gives the meet, an agent. -/
theorem code_ignoring_session_makes_person :
    (trun ⟨true, true, false, true⟩ [] [.login 1, .consent 0 9, .code 1 10 .person]).map (List.map Tok.kind) =
      some [.person, .agent, .person] ∧
    (trun tz0 [] [.login 1, .consent 0 9, .code 1 10 .person]).map (List.map Tok.kind) =
      some [.person, .agent, .agent] := by
  decide

/-- Rule: "a record an agent makes has the person as `created_by`": the person is taken from the token row. In every
store z0's issuer reaches, a token whose row names a person `a` (`of`) descends from a person-kind token of actor `a`
(the session that consented or minted it). A person's delegation, even narrowed to kind agent, names nobody new: it
inherits its parent's `of` (`delegated_agent_names_no_person`). -/
theorem agent_names_its_person (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (i : Nat) (t : Tok)
    (hi : s[i]? = some t) (a : Nat) (ha : t.of = some a) :
    ∃ j, ∃ u : Tok, Anc s i j ∧ s[j]? = some u ∧ u.kind = .person ∧ u.actor = a :=
  (tinv_reach h i t hi).2.2 a ha

/-- Non-vacuity: Ana (actor 1) logs in (0); her MCP client (7) consents (1, agent, of Ana); she mints an agent key (2)
and a service key (3); the client refreshes (4), delegates asking person (5, agent), runs a flow (6, service, of no
one); her session delegates asking person (7, person). -/
theorem kinds_witness :
    (trun tz0 [] [.login 1, .consent 0 7, .mint 0 .agent 8, .mint 0 .service 9, .refresh 1, .delegate 1 .person 10,
      .run 1 11, .delegate 0 .person 2]).map (List.map fun t => (t.kind, t.of)) =
      some [(.person, none), (.agent, some 1), (.agent, some 1), (.service, some 1), (.agent, some 1),
        (.agent, some 1), (.service, none), (.person, none)] := by
  decide

/-! ### Whose vote it is: a stamp counted in a list of people -/

/-- What `created_by` holds of a write made with this token: the person the token names, else its own actor. -/
def Tok.stamp (t : Tok) : Nat := t.of.getD t.actor

/-- The votes (each the token it was given with) that a count keeps: `created_by in people`, and beside it, with `own`,
`created_kind eq person`. -/
def countedVotes (own : Bool) (people : List Nat) (vs : List Tok) : List Tok :=
  vs.filter fun t => Intersects.inBy (fun x u => decide (x = u)) (some t.stamp) (some people) == some true &&
    (!own || t.kind == .person)

theorem mem_countedVotes {own : Bool} {people : List Nat} {vs : List Tok} {t : Tok} :
    t ∈ countedVotes own people vs ↔ t ∈ vs ∧ t.stamp ∈ people ∧ (own = true → t.kind = .person) := by
  cases own <;> simp [countedVotes, Intersects.inBy, List.mem_filter]

/-- **counted_vote_is_a_members.** What a counted vote says, with the kind left out: it bears the name of one of the people, and
was given by them or by a token (an agent's, a key's) that descends from a session of theirs. Not that they gave it. -/
theorem counted_vote_is_a_members (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (people : List Nat) (t : Tok)
    (ht : t ∈ countedVotes false people s) :
    ∃ a ∈ people, t.stamp = a ∧ (t.of = none ∧ t.actor = a ∨
      t.of = some a ∧ ∃ i j, ∃ u : Tok, s[i]? = some t ∧ Anc s i j ∧ s[j]? = some u ∧ u.kind = .person ∧ u.actor = a) := by
  obtain ⟨hs, hp, -⟩ := mem_countedVotes.1 ht
  refine ⟨_, hp, rfl, ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  rcases ho : t.of with _ | a
  · exact .inl ⟨rfl, by simp [Tok.stamp, ho]⟩
  · have : t.stamp = a := by simp [Tok.stamp, ho]
    obtain ⟨j, u, h1, h2, h3, h4⟩ := agent_names_its_person es s h i t hi a ho
    exact .inr ⟨by rw [this], i, j, u, hi, h1, h2, h3, by rw [this]; exact h4⟩

/-- **counted_own_vote_is_a_persons.** With `created_kind eq person` beside it: each counted vote bears the name of one of the
people and was given with a PERSON'S TOKEN, and no token that it descends from is an agent's, a service's or unknown. That it is
that person's own token is an assumption (`delegated_person_votes_for_her`). -/
theorem counted_own_vote_is_a_persons (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (people : List Nat) (t : Tok)
    (ht : t ∈ countedVotes true people s) :
    t.stamp ∈ people ∧ t.kind = .person ∧
      ∀ (i j : Nat) (u : Tok), s[i]? = some t → Anc s i j → s[j]? = some u → u.kind = .person := by
  obtain ⟨-, hp, hk⟩ := mem_countedVotes.1 ht
  refine ⟨hp, hk rfl, fun i j u hi ha hj => ?_⟩
  by_contra hn
  exact (kind_narrowing_only es s h i j t u ha hi hj).2 hn (hk rfl)

/-- **flow_vote_is_nobodys.** A flow's run writes under the flow's own id `c`, whoever's session it runs under: where no person of
the list has that id its vote is in neither count, and `not_in` the list is TRUE of it. -/
theorem flow_vote_is_nobodys (s s' : TS) (i c : Nat) (hs : tstep tz0 s (.run i c) = some s') (people : List Nat)
    (hc : c ∉ people) : ∃ t, s' = s ++ [t] ∧ t.stamp = c ∧ (∀ own, countedVotes own people [t] = []) ∧
      Intersects.knot (Intersects.inBy (fun x u => decide (x = u)) (some t.stamp) (some people)) = some true := by
  simp only [tstep, Option.map_eq_some_iff] at hs
  obtain ⟨u, -, rfl⟩ := hs
  refine ⟨_, rfl, rfl, fun own => ?_, ?_⟩
  swap
  · simp only [Intersects.knot, Intersects.inBy, Tok.stamp, Option.getD_none, Option.bind_some, Option.map_some,
      Option.some.injEq, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    exact fun x hx e => hc (of_decide_eq_true e ▸ hx)
  rw [List.eq_nil_iff_forall_not_mem]
  intro t ht
  obtain ⟨h1, h2, -⟩ := mem_countedVotes.1 ht
  rw [List.mem_singleton.1 h1] at h2
  exact hc h2

/-- `created_by not_in people`, of a write made with this token. -/
def notByThem (people : List Nat) (t : Tok) : Option Bool :=
  Intersects.knot (Intersects.inBy (fun x u => decide (x = u)) (some t.stamp) (some people))

/-- **persons_outside_wrote.** An allow row "no member wrote it", `created_by not_in people`, with `created_kind eq person` beside
it: what it admits was written with a person's token under a name that is not on the list, and by no agent, service or run,
nor by a token that descends from one. -/
theorem persons_outside_wrote (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (people : List Nat) (i : Nat) (t : Tok)
    (hi : s[i]? = some t) (hn : notByThem people t = some true) (hk : t.kind = .person) :
    t.stamp ∉ people ∧ t.how ≠ .run ∧ ∀ (j : Nat) (u : Tok), Anc s i j → s[j]? = some u → u.kind = .person := by
  refine ⟨?_, fun e => ?_, fun j u ha hj => ?_⟩
  · simp only [notByThem, Intersects.knot, Intersects.inBy, Option.bind_some, Option.map_some, Option.some.injEq,
      Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hn
    exact fun hm => hn _ hm rfl
  · rcases person_token_origin es s h i t hi hk with ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩ <;> rw [e] at h1 <;> cases h1
  · by_contra hc
    exact (kind_narrowing_only es s h i j t u ha hi hj).2 hc hk

/-- Ana's session (0), her agent (1), a flow (11) run under her session (2), Bob's session (3), his agent (4), and a standing agent
(12) that Ana set to work (5): it acts under its own id, and names no person. -/
def voters : List TEv := [.login 1, .consent 0 7, .run 0 11, .login 2, .consent 3 8, .delegate 0 .agent 12]

/-- Witness, and the control that leaves the kind out. The group is Ana (1). Of six votes, hers and her agent's bear her name; with
the kind, hers alone. "At least one yes of the group" where ONLY her agent said yes: met without the kind, though no person
said yes, and not met with it. The vote of the flow that she started, and of the standing agent, is in neither. -/
theorem agent_votes_for_its_person :
    (trun tz0 [] voters).map (fun s => ((countedVotes false [1] s).map Tok.kind, (countedVotes true [1] s).map Tok.kind)) =
        some ([.person, .agent], [.person]) ∧
      (trun tz0 [] voters).map (fun s => ((countedVotes false [1] ((s.drop 1).take 1)).length,
        (countedVotes true [1] ((s.drop 1).take 1)).length)) = some (1, 0) ∧
      (trun tz0 [] voters).map (fun s => ((countedVotes false [1] ((s.drop 2).take 1)).length,
        (countedVotes false [1] (s.drop 5)).length)) = some (0, 0) := by
  decide

/-- Controls ("no member of the group wrote it", `created_by not_in people`, in an allow row): Ana is the group. What her agent
wrote bears her name and is refused. What the flow that she started wrote is admitted, and she could approve it: the stamp of a
run does not say who started it. `created_kind ne service` beside it keeps the run out and still admits what her standing
agent wrote. `created_kind eq person` admits what Bob wrote, and nothing else (`persons_outside_wrote`). -/
theorem flow_hides_who_started_it :
    let row (beside : Kind → Bool) (t : Tok) := notByThem [1] t == some true && beside t.kind
    (trun tz0 [] voters).map (fun s => s.map (row fun _ => true)) = some [false, false, true, true, true, true] ∧
      (trun tz0 [] voters).map (fun s => s.map (row (· != .service))) = some [false, false, false, true, true, true] ∧
      (trun tz0 [] voters).map (fun s => s.map (row (· == .person))) = some [false, false, false, true, false, false] := by
  decide

/-- Control (the assumption of "her own vote"): Ana's front end (a code, 1) holds a person's token that names her; delegated as a
person's to Bob (2), it votes under her name with the kind person. An issuer that delegates no person's token to another
person has no such vote. -/
theorem delegated_person_votes_for_her :
    (trun tz0 [] [.login 1, .code 0 7 .person, .delegate 1 .person 2]).map (fun s =>
      (countedVotes true [1] (s.drop 2)).map fun t => (t.actor, t.stamp, t.kind)) = some [(2, 1, .person)] := by
  decide

/-- Non-vacuity: Bob (2) delegates his person session to a token he narrows to kind agent: an agent that names no
person, so its writes are never an instructed draft (`instr`). -/
theorem delegated_agent_names_no_person :
    (trun tz0 [] [.login 2, .delegate 0 .agent 2]).map (List.map fun t => (t.kind, t.of)) =
      some [(.person, none), (.agent, none)] := by
  decide

/-- Rule (an INSTANCE over the shipped `z0/keys` template: its `declared` row, on in `tz0`; the template has no
parameter that reaches it): "a key is never a person": under the keys rows, a mint declaring `person` is refused under
every token of every store. Non-vacuity: `kinds_witness` (Ana mints an agent and a service key). Control: the row
dropped, Ana mints a person key, a token of kind person made by a mint (`person_token_origin` fails). -/
theorem person_mints_person_key :
    (∀ (s : TS) (i c : Nat), tstep tz0 s (.mint i .person c) = none) ∧
    (trun ⟨true, false, true, true⟩ [] [.login 1, .mint 0 .person 8]).map (List.map fun t => (t.kind, t.how)) =
      some [(.person, .login), (.person, .mint)] := by
  refine ⟨fun s i c => ?_, by decide⟩
  simp only [tstep, tz0]
  cases s[i]? <;> simp

/-- Rule (an INSTANCE over the `z0/keys` template: its `minter` row, on in `tz0`): "only a person's token mints a
key, so a key never rises above its minter": under the keys rows, a mint under a token that is not a person's is
refused, whatever kind it declares. Non-vacuity: `kinds_witness`. Control: the row dropped, Ana's service key mints
an agent key, above its parent (`kind_narrowing_only` fails). -/
theorem service_mints_agent_key :
    (∀ (s : TS) (i : Nat) (t : Tok) (k : Kind) (c : Nat), s[i]? = some t → t.kind ≠ .person →
      tstep tz0 s (.mint i k c) = none) ∧
    (trun ⟨false, true, true, true⟩ [] [.login 1, .mint 0 .service 9, .mint 1 .agent 8]).map (List.map Tok.kind) =
      some [.person, .service, .agent] := by
  refine ⟨fun s i t k c hi ht => ?_, by decide⟩
  simp [tstep, tz0, hi, ht]

/-- Control (`meet`): "the issuer takes the asked kind of a delegation": the agent's delegation asking person is a
person; z0 gives the meet, an agent. -/
theorem trusted_delegate_makes_person :
    (trun ⟨true, true, false, true⟩ [] [.login 1, .consent 0 7, .delegate 1 .person 7]).map (List.map Tok.kind) =
      some [.person, .agent, .person] ∧
    (trun tz0 [] [.login 1, .consent 0 7, .delegate 1 .person 7]).map (List.map Tok.kind) =
      some [.person, .agent, .agent] := by
  decide

theorem claim_ne_system (k : Kind) : claim tz0 k ≠ .system := by cases k <;> decide

theorem meet_ne_system {a b : Kind} (ha : a ≠ .system) (hb : b ≠ .system) : meet a b ≠ .system := by
  unfold meet; split_ifs <;> assumption

/-- No token of the store is of kind `system`. -/
def NoSys (s : TS) : Prop := ∀ t ∈ s, t.kind ≠ .system

theorem nosys_step {s s' : TS} (h : NoSys s) (e : TEv) (hs : tstep tz0 s e = some s') : NoSys s' := by
  suffices ∃ x : Tok, s' = s ++ [x] ∧ x.kind ≠ .system by
    obtain ⟨x, rfl, hx⟩ := this
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h t ht
    · simp only [List.mem_singleton] at ht; subst ht; exact hx
  cases e with
  | login a => cases hs; exact ⟨_, rfl, by simp⟩
  | consent i c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t => simp only [hi, Option.bind_some] at hs; split_ifs at hs; cases hs; exact ⟨_, rfl, by simp⟩
  | mint i k c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t => simp only [hi, Option.bind_some] at hs; split_ifs at hs; cases hs; exact ⟨_, rfl, claim_ne_system k⟩
  | refresh i =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      exact ⟨_, rfl, h t (List.mem_of_getElem? hi)⟩
  | delegate i k c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      exact ⟨_, rfl, by simpa [tz0] using meet_ne_system (claim_ne_system k) (h t (List.mem_of_getElem? hi))⟩
  | run i c =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      exact ⟨_, rfl, by simpa [tz0] using meet_ne_system (by decide) (h t (List.mem_of_getElem? hi))⟩
  | code i c ceil =>
    simp only [tstep] at hs
    cases hi : s[i]? with
    | none => simp [hi] at hs
    | some t =>
      simp only [hi, Option.map_some, Option.some.injEq] at hs; subst hs
      exact ⟨_, rfl, by simpa [tz0] using meet_ne_system (claim_ne_system ceil) (h t (List.mem_of_getElem? hi))⟩

theorem nosys_run : ∀ (es : List TEv) (s s' : TS), NoSys s → trun tz0 s es = some s' → NoSys s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [trun] at hr
    cases hs : tstep tz0 s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (nosys_step h e hs) hr

/-- Rule: "`system` is the engine itself (a handler's write-back, stdio without `Z0_ACTOR`), never issued to a token; a
token that asks for it is `unknown`". In every store z0's issuer reaches from the empty one, no token is of kind
`system`, whatever kinds the mints and delegations asked for. -/
theorem system_never_issued (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (t : Tok) (ht : t ∈ s) :
    t.kind ≠ .system :=
  nosys_run es [] s (fun _ h => by simp at h) h t ht

/-- Non-vacuity: Ana's session mints a key asking `system` and delegates asking `system`: both are issued, as
`unknown`; `kind_narrowing_only` holds of them (rank 0 under a person). -/
theorem system_claim_is_unknown :
    (trun tz0 [] [.login 1, .mint 0 .system 8, .delegate 0 .system 9]).map (List.map Tok.kind) =
      some [.person, .unknown, .unknown] := by
  decide

/-- Rule: "a token nothing classified stays unclassified": in every store z0's issuer reaches, every descendant of an
`unknown` token (a refresh, a mint, a delegation, a flow run) is `unknown`: it never becomes a service, an agent or a
person. -/
theorem unknown_stays_unknown (es : List TEv) (s : TS) (h : trun tz0 [] es = some s) (i j : Nat) (ti tj : Tok)
    (ha : Anc s i j) (hi : s[i]? = some ti) (hj : s[j]? = some tj) (hu : tj.kind = .unknown) : ti.kind = .unknown := by
  have hr := anc_rank (tinv_reach h) ha ti tj hi hj
  have hns := system_never_issued es s h ti (List.mem_of_getElem? hi)
  rw [hu] at hr
  cases hk : ti.kind <;> simp_all [Kind.rank]

/-- Non-vacuity: Ana's key asked `system` (issued `unknown`) delegates asking `service` and runs a flow: both
`unknown`. Control (`meet` dropped): the same delegation is a `service`. -/
theorem unknown_delegates_unknown :
    (trun tz0 [] [.login 1, .mint 0 .system 8, .delegate 1 .service 9, .run 1 10]).map (List.map Tok.kind) =
      some [.person, .unknown, .unknown, .unknown] ∧
    (trun ⟨true, true, false, true⟩ [] [.login 1, .mint 0 .system 8, .delegate 1 .service 9]).map (List.map Tok.kind) =
      some [.person, .unknown, .service] := by
  decide

/-- Control (`nosys`): "the issuer copies the requested kind": Ana's session mints a key of kind `system`
(`system_never_issued` fails). -/
theorem copied_kind_mints_system :
    (trun ⟨true, true, true, false⟩ [] [.login 1, .mint 0 .system 8]).map (List.map Tok.kind) =
      some [.person, .system] := by
  decide

/-! ## `approve_needs_person`, `separation_is_switchable`, `agent_draft_oversight` -/

open Approval (Actor Principal Event St st0 idsOf)

/-- What a request's token says of its principal: the kind, and for an agent the person its row names (`Tok.of`). -/
structure Cred where
  kind : Kind
  of : Option Actor
deriving DecidableEq

def byPerson : Cred := ⟨.person, none⟩
def byAgentOf (h : Actor) : Cred := ⟨.agent, some h⟩

/-- The person an agent's write may leave out of the writers: the person the token names, and only when that person
heads the principal's chain. -/
def instr (c : Cred) (p : Principal) : Option Actor :=
  if c.kind = .agent ∧ c.of.isSome ∧ p.chain.head? = c.of then c.of else none

/-- How a write is recorded: `strict` (actor and chain), `perWrite` (an agent's write without its instructing
person), `byHead` (the OLD variant: an agent-kind write without the head of its chain, whoever the token names). -/
inductive Rec
  | strict
  | perWrite
  | byHead
deriving DecidableEq

def recP (r : Rec) (c : Cred) (p : Principal) : Principal :=
  match r with
  | .strict => p
  | .perWrite => if (instr c p).isSome then ⟨p.actor, p.chain.tail⟩ else p
  | .byHead => if c.kind = .agent then ⟨p.actor, p.chain.drop 1⟩ else p

theorem recP_strict (c : Cred) (p : Principal) : recP .strict c p = p := rfl

/-- The `Approval` event a credentialed event is, the write's principal as recorded. -/
def tr (r : Rec) : Event × Cred → Event
  | (.create p, c) => .create (recP r c p)
  | (.edit p, c) => .edit (recP r c p)
  | (.line p, c) => .line (recP r c p)
  | (.submit p, c) => .submit (recP r c p)
  | (.reject p, _) => .reject p
  | (.approve p, _) => .approve p

theorem tr_strict (x : Event × Cred) : tr .strict x = x.1 := by
  obtain ⟨e, c⟩ := x; cases e <;> rfl

/-- The person a write leaves out under `perWrite`, if any (`none` for a non-write). -/
def instrW : Event × Cred → Option Actor
  | (.create p, c) | (.edit p, c) | (.line p, c) | (.submit p, c) => instr c p
  | _ => none

def isWrite : Event → Bool
  | .create _ | .edit _ | .line _ | .submit _ => true
  | _ => false

/-- Every write of the record is an agent's write instructed by `h`. -/
def solo (h : Actor) (xs : List (Event × Cred)) : Bool := xs.all fun x => !isWrite x.1 || decide (instrW x = some h)

/-- The person who instructed the first write (the create, in an accepted run). -/
def createHead (xs : List (Event × Cred)) : Option Actor := (xs.find? fun x => isWrite x.1).bind instrW

/-- The `oversight` rule's recording: `perWrite` on a record that agents instructed by one person alone wrote,
`strict` otherwise. In Go: a column `solo_of` on the root, set to the person by an agent's create and cleared by any
other write, in the UPDATE that appends to `writers`. -/
def nv (xs : List (Event × Cred)) : Rec :=
  match createHead xs with
  | some h => if solo h xs then .perWrite else .strict
  | none => .strict

/-- A Rule's separation: `strict`, `oversight` (the default of `contrib/grants`), and the two old variants the
controls run. -/
inductive Mode
  | strict
  | oversight
  | perWrite
  | byHead
deriving DecidableEq

def Mode.recOf (m : Mode) (xs : List (Event × Cred)) : Rec :=
  match m with
  | .strict => .strict
  | .oversight => nv xs
  | .perWrite => .perWrite
  | .byHead => .byHead

/-- An approve or a reject. -/
def decides : Event → Bool
  | .reject _ | .approve _ => true
  | _ => false

/-- The approve rule: with the separation ceiling (`sod`), no actor of the approver is a recorded writer. -/
def sodRule (sod : Bool) (s : St) (p : Principal) : Bool := !sod || Approval.zrule s p

/-- A decision action a policy row names. -/
inductive DAct
  | approve
  | reject
deriving DecidableEq

/-- The decision action of an event, if it is one. -/
def dact : Event → Option DAct
  | .approve _ => some .approve
  | .reject _ => some .reject
  | _ => none

/-- A deny row of the policy document on the record's decisions (data): it refuses the action `act` to every kind
`kinds` holds. -/
structure PRow where
  act : DAct
  kinds : Kind → Bool

def PRow.denies (w : PRow) (x : Event × Cred) : Bool := dact x.1 == some w.act && w.kinds x.2.kind

/-- The shipped `z0/person-only` template expanded at its parameter `actions`: the row
`not-person`, one deny row per action for every kind but person. (Its `on-behalf` row reads the proposed atom
`delegated`, not modelled.) -/
def personOnly (acts : List DAct) : List PRow := acts.map fun a => ⟨a, fun k => k != .person⟩

/-- Its default here: the two decisions of a record. -/
def pz0 : List PRow := personOnly [.approve, .reject]

/-- One event: the deny rows `pc` of the document (data) refuse a decision they name, then `Approval.step`. -/
def kstep (pc : List PRow) (r : Rec) (sod : Bool) (s : St) (x : Event × Cred) : Option St :=
  if pc.any (·.denies x) then none
  else Approval.step Approval.z0 (sodRule sod) s (tr r x)

def krunR (pc : List PRow) (r : Rec) (sod : Bool) : St → List (Event × Cred) → Option St
  | s, [] => some s
  | s, x :: xs => (kstep pc r sod s x).bind fun s' => krunR pc r sod s' xs

/-- A run of a record from its creation under the Rule `m`. -/
def krun (pc : List PRow) (m : Mode) (sod : Bool) (xs : List (Event × Cred)) : Option St :=
  krunR pc (m.recOf xs) sod st0 xs

theorem krun_denies (pc : List PRow) (r : Rec) (sod : Bool) : ∀ (xs : List (Event × Cred)) (s s' : St),
    krunR pc r sod s xs = some s' → ∀ x ∈ xs, ∀ w ∈ pc, w.denies x = false := by
  intro xs
  induction xs with
  | nil => intro _ _ _ x hx; simp at hx
  | cons y xs ih =>
    intro s s' h x hx w hw
    simp only [krunR] at h
    cases hs : kstep pc r sod s y with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [kstep] at hs
        split_ifs at hs with hd
        simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hd
        exact hd w hw
      · exact ih s1 s' h x hx w hw

/-- Under the person-only rows at actions `acts`, an event whose decision `acts` names was a person's. -/
theorem krun_decides (acts : List DAct) (r : Rec) (sod : Bool) (xs : List (Event × Cred)) (s s' : St)
    (h : krunR (personOnly acts) r sod s xs = some s') :
    ∀ x ∈ xs, ∀ a ∈ acts, dact x.1 = some a → x.2.kind = .person := by
  intro x hx a ha hd
  have := krun_denies _ r sod xs s s' h x hx ⟨a, fun k => k != .person⟩ (List.mem_map.2 ⟨a, ha, rfl⟩)
  simp only [PRow.denies, hd, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at this
  exact this

/-- Rows that deny no kind of the run's events are no rows. -/
theorem krun_rows_free (pc : List PRow) (r : Rec) (sod : Bool) : ∀ (xs : List (Event × Cred)) (s : St),
    (∀ x ∈ xs, ∀ w ∈ pc, w.denies x = false) → krunR pc r sod s xs = krunR [] r sod s xs := by
  intro xs
  induction xs with
  | nil => intro s _; rfl
  | cons y xs ih =>
    intro s hk
    have hy : pc.any (·.denies y) = false := by
      simp only [List.any_eq_false]; intro w hw; simp [hk y (by simp) w hw]
    simp only [krunR, kstep, hy, List.any_nil, Bool.false_eq_true, ite_false]
    simp only [ih _ (fun x hx => hk x (by simp [hx]))]

theorem tr_approve {r : Rec} {x : Event × Cred} {p : Principal} (h : tr r x = .approve p) : x.1 = .approve p := by
  obtain ⟨e, k⟩ := x
  cases e <;> simp_all [tr]

theorem step_approvedBy {rule : St → Principal → Bool} {s s' : St} {e : Event} {p : Principal}
    (h : Approval.step Approval.z0 rule s e = some s') (hp : s'.approvedBy = some p) :
    s.approvedBy = some p ∨ e = .approve p := by
  cases e <;> simp only [Approval.step] at h <;> split at h <;> cases h <;> simp_all

theorem krun_approvedBy (pc : List PRow) (r : Rec) (sod : Bool) :
    ∀ (xs : List (Event × Cred)) (s s' : St) (p : Principal),
    krunR pc r sod s xs = some s' → s'.approvedBy = some p →
      s.approvedBy = some p ∨ ∃ c, (Event.approve p, c) ∈ xs := by
  intro xs
  induction xs with
  | nil => intro s s' p h hp; cases h; exact Or.inl hp
  | cons y xs ih =>
    intro s s' p h hp
    simp only [krunR] at h
    cases hs : kstep pc r sod s y with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      rcases ih s1 s' p h hp with h1 | ⟨k, hk⟩
      · simp only [kstep] at hs; split_ifs at hs
        rcases step_approvedBy hs h1 with h0 | he
        · exact Or.inl h0
        · exact Or.inr ⟨y.2, by rw [← tr_approve he]; simp⟩
      · exact Or.inr ⟨k, by simp [hk]⟩

/-- Rule (an INSTANCE over the shipped `z0/person-only` template, "approve stays person-only" is its
default row, data a loosening may change): "only a person approves or rejects; an agent never approves; a service
counts as no approver". For EVERY value of the template's parameter `actions`, every Rule (each mode, the separation
ceiling on OR off), in every run accepted under the template's rows: every event whose decision `actions` names was
made with a person's token, and when `actions` names `approve`, a record that ends approved was approved by an event
made with a person's token. Witness `person_only_witness`; controls `agent_approves_without_person_check` (the row
dropped) and `person_only_reject_only` (`approve` left out of `actions`). -/
theorem approve_needs_person (acts : List DAct) (m : Mode) (sod : Bool) (xs : List (Event × Cred)) (s : St)
    (h : krun (personOnly acts) m sod xs = some s) :
    (∀ x ∈ xs, ∀ a ∈ acts, dact x.1 = some a → x.2.kind = .person) ∧
    (DAct.approve ∈ acts → ∀ p, s.approvedBy = some p → ∃ c : Cred, c.kind = .person ∧ (Event.approve p, c) ∈ xs) := by
  refine ⟨krun_decides acts (m.recOf xs) sod xs st0 s h, fun ha p hp => ?_⟩
  rcases krun_approvedBy (personOnly acts) (m.recOf xs) sod xs st0 s p h hp with h0 | ⟨k, hk⟩
  · simp [st0] at h0
  · exact ⟨k, krun_decides acts (m.recOf xs) sod xs st0 s h _ hk _ ha rfl, hk⟩

/-- Non-vacuity of `approve_needs_person` at EVERY parameter: under the person-only rows at any `actions`, every
mode and either value of the switch off, Ana creates, submits and approves her record: accepted, approved by Ana. -/
theorem person_only_witness (acts : List DAct) (m : Mode) :
    (krun (personOnly acts) m false [(.create ⟨1, []⟩, byPerson), (.submit ⟨1, []⟩, byPerson),
      (.approve ⟨1, []⟩, byPerson)]).map St.approvedBy = some (some ⟨1, []⟩) := by
  unfold krun
  rw [krun_rows_free]
  · cases m <;> decide
  · intro x hx w hw
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [PRow.denies, byPerson]

/-- Control (a parameter): the person-only template with `actions` = reject only: an agent's approve is accepted. -/
theorem person_only_reject_only :
    (krun (personOnly [.reject]) .strict false [(.create ⟨2, []⟩, byPerson), (.submit ⟨2, []⟩, byPerson),
      (.approve ⟨7, [1]⟩, byAgentOf 1)]).map St.approvedBy = some (some ⟨7, [1]⟩) ∧
    krun pz0 .strict false [(.create ⟨2, []⟩, byPerson), (.submit ⟨2, []⟩, byPerson),
      (.approve ⟨7, [1]⟩, byAgentOf 1)] = none := by
  decide

theorem krun_zrule (r : Rec) : ∀ (xs : List (Event × Cred)) (s s' : St),
    krunR pz0 r true s xs = some s' → Approval.run Approval.z0 Approval.zrule s (xs.map (tr r)) = some s' := by
  have hr : sodRule true = Approval.zrule := by funext s p; simp [sodRule]
  intro xs
  induction xs with
  | nil => intro s s' h; cases h; rfl
  | cons y xs ih =>
    intro s s' h
    simp only [krunR] at h
    cases hs : kstep pz0 r true s y with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      simp only [kstep, hr] at hs; split_ifs at hs
      simp only [List.map_cons, Approval.run, hs]
      exact ih s1 s' h

/-- "The approver is no RECORDED writer of the record since its creation, under the Rule's recording", over every
run the Rule accepts. Under `strict` the recorded writers are every writer, actor and chain; under `oversight` see
`solo_oversight` for what it leaves out. -/
def Sep (m : Mode) (sod : Bool) : Prop :=
  ∀ (xs : List (Event × Cred)) (s : St) (p : Principal), krun pz0 m sod xs = some s → s.approvedBy = some p →
    ∀ x ∈ p.ids, x ∉ idsOf (xs.map (tr (m.recOf xs)))

/-- Ana (actor 1), a person alone. -/
def ana : Principal := ⟨1, []⟩

/-- Ana creates, submits and approves her own record. -/
def soleRun : List (Event × Cred) := [(.create ana, byPerson), (.submit ana, byPerson), (.approve ana, byPerson)]

/-- Non-vacuity of the switch: "a company of one person turns the ceiling off": without it, Ana, the only person,
approves what she created and submitted; with it, refused. Every mode. -/
theorem sole_person_approves_own (m : Mode) :
    (krun pz0 m false soleRun).map St.approvedBy = some (some ana) ∧ krun pz0 m true soleRun = none := by
  cases m <;> decide

/-- Rule: "that the approver differs from the requester and from every writer is the switchable separation-of-duties
ceiling: it holds exactly when the ceiling is in the Rule". For each mode, "the approver is no writer the mode
records" holds over every accepted run if and only if the ceiling is on: on, it is `Approval.no_self_approval`; off,
Ana alone approves her own record. Under `strict` the recorded writers are all writers, delegation chains included;
under `oversight` an agent's write instructed by the person its token names leaves that person out, on a record
agents of that one person alone wrote (`solo_oversight`). -/
theorem separation_is_switchable (m : Mode) (sod : Bool) : Sep m sod ↔ sod = true := by
  constructor
  · intro h
    by_contra hs
    simp only [Bool.not_eq_true] at hs; subst hs
    have hr := (sole_person_approves_own m).1
    cases hk : krun pz0 m false soleRun with
    | none => simp [hk] at hr
    | some s =>
      simp only [hk, Option.map_some, Option.some.injEq] at hr
      exact h soleRun s ana hk hr 1 (by simp [ana, Principal.ids]) (by cases m <;> decide)
  · rintro rfl xs s p h hp
    exact Approval.no_self_approval.1 _ s p (krun_zrule _ xs st0 s h) hp

/-- Rule (an INSTANCE over the shipped `z0/four-eyes` template, whose row is the separation ceiling `sod`): under
four-eyes, for every mode (the template's parameter here), over every run accepted under the person-only rows, no
approver is a writer the mode records (`Approval.no_self_approval` is the evaluation of the row). Non-vacuity:
`approval_witness`; control `sole_person_approves_own` (the row dropped: Ana approves her own record). -/
theorem four_eyes_no_self_approval (m : Mode) : Sep m true := (separation_is_switchable m true).2 rfl

theorem ids_strict_sub (h : Actor) : ∀ xs : List (Event × Cred), solo h xs = true →
    ∀ y ∈ idsOf (xs.map (tr .strict)), y = h ∨ y ∈ idsOf (xs.map (tr .perWrite)) := by
  intro xs
  induction xs with
  | nil => intro _ y hy; simp [idsOf] at hy
  | cons x xs ih =>
    intro hs y hy
    simp only [solo, List.all_cons, Bool.and_eq_true] at hs
    have ih' := ih hs.2
    obtain ⟨e, c⟩ := x
    cases e with
    | approve p => simp only [List.map_cons, tr, idsOf] at hy ⊢; exact ih' y hy
    | reject p => simp only [List.map_cons, tr, idsOf] at hy ⊢; exact ih' y hy
    | create p | edit p | line p | submit p =>
      have hs1 : instr c p = some h := by
        have := hs.1; simp only [isWrite, instrW, Bool.not_true, Bool.false_or] at this; exact of_decide_eq_true this
      have hhead : p.chain.head? = some h := by
        unfold instr at hs1; split_ifs at hs1 with hc
        · rw [hc.2.2]; exact hs1
      have hpw : recP .perWrite c p = ⟨p.actor, p.chain.tail⟩ := by simp [recP, hs1]
      obtain ⟨a, ch⟩ := p
      cases ch with
      | nil => simp at hhead
      | cons c0 cs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        have := ih' y
        simp only [List.map_cons, tr, recP_strict, idsOf, Principal.ids] at hy ⊢
        rw [hpw]
        simp only [List.tail_cons, List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
        tauto

/-- The core of `solo_oversight`, for any run of `Approval`'s engine and approve rule on the events `nv` records. -/
theorem nv_no_strict_writer (xs : List (Event × Cred)) (s : St) (p : Principal)
    (h : Approval.run Approval.z0 Approval.zrule st0 (xs.map (tr (nv xs))) = some s) (hp : s.approvedBy = some p) :
    ∀ x ∈ p.ids, x ∈ idsOf (xs.map (tr .strict)) → createHead xs = some x ∧ solo x xs = true := by
  intro x hx hm
  have hsep := fun r (hr : Approval.run Approval.z0 Approval.zrule st0 (xs.map (tr r)) = some s) =>
    Approval.no_self_approval.1 _ s p hr hp x hx
  unfold nv at h
  cases hc : createHead xs with
  | none => simp only [hc] at h; exact absurd hm (hsep .strict h)
  | some hd =>
    simp only [hc] at h
    by_cases hs : solo hd xs = true
    · simp only [hs, ite_true] at h
      rcases ids_strict_sub hd xs hs x hm with rfl | h2
      · exact ⟨rfl, hs⟩
      · exact absurd h2 (hsep .perWrite h)
    · simp only [hs, Bool.false_eq_true, ite_false] at h; exact absurd hm (hsep .strict h)

/-- Rule: "a record an agent makes has the person as `created_by` and the agent as `via`, kept apart, so that the
person who instructed the AI is not blocked by their own agent's draft; a person who edited it is a writer". With the
ceiling on, under `oversight`, if `p` approved and some actor `x` of `p` is a writer in the STRICT sense (actor and
whole chain, delegations included), then `x` is the person the create's token names and every write of the record was
an agent's write whose token names `x` and whose chain `x` heads. The only writer who may approve is the person whose
agents alone wrote the record. The exemption follows the PERSON, not the hand: Bob acting for Ana (his chain holds
Ana) may approve Ana's agent's draft, as Ana may. -/
theorem solo_oversight (xs : List (Event × Cred)) (s : St) (p : Principal)
    (h : krun pz0 .oversight true xs = some s) (hp : s.approvedBy = some p) :
    ∀ x ∈ p.ids, x ∈ idsOf (xs.map (tr .strict)) → createHead xs = some x ∧ solo x xs = true :=
  nv_no_strict_writer xs s p (krun_zrule _ xs st0 s h) hp

/-- Ana's AI (actor 7, acting for Ana), Carol (3), Bob acting for Ana by delegation (2). -/
def anaAI : Principal := ⟨7, [1]⟩
def carol : Principal := ⟨3, []⟩
def bobForAna : Principal := ⟨2, [1]⟩

/-- Ana's agent drafts and submits; Ana confirms. -/
def draftRun : List (Event × Cred) :=
  [(.create anaAI, byAgentOf 1), (.submit anaAI, byAgentOf 1), (.approve ana, byPerson)]

/-- The edit door: Carol creates, Ana's agent edits, Carol submits, Ana approves. -/
def editDoor : List (Event × Cred) :=
  [(.create carol, byPerson), (.edit anaAI, byAgentOf 1), (.submit carol, byPerson), (.approve ana, byPerson)]

/-- For an Immutable version the record is never edited: `draftRun` without the edit is the case "an
agent created S, its person confirms". Non-vacuity and the over-refusal: under `oversight` with the ceiling on, Ana confirms her agent's draft
(accepted; `strict` refuses); Carol's order approved by Ana (accepted); Ana's agent drafts, Carol submits, Ana approves:
refused (two persons wrote: the safe side). -/
theorem agent_draft_confirmed :
    (krun pz0 .oversight true draftRun).map St.approvedBy = some (some ana) ∧
    krun pz0 .strict true draftRun = none ∧
    (krun pz0 .oversight true [(.create carol, byPerson), (.submit carol, byPerson), (.approve ana, byPerson)]).map
      St.approvedBy = some (some ana) ∧
    krun pz0 .oversight true [(.create anaAI, byAgentOf 1), (.submit carol, byPerson), (.approve ana, byPerson)] = none := by
  decide

/-- Control: "a person who edited is a writer": Ana's agent drafts, Ana edits, the agent submits, Ana confirms:
refused under every mode. -/
theorem instructor_who_edits_is_writer (m : Mode) :
    krun pz0 m true [(.create anaAI, byAgentOf 1), (.edit ana, byPerson), (.submit anaAI, byAgentOf 1),
      (.approve ana, byPerson)] = none := by
  cases m <;> decide

/-- Control (the OLD per-write variant): "an edit routed through one's own agent": accepted
under `perWrite` (and `byHead`), refused under `oversight` and `strict`. -/
theorem oversight_edit_door :
    (krun pz0 .perWrite true editDoor).map St.approvedBy = some (some ana) ∧
    (krun pz0 .byHead true editDoor).map St.approvedBy = some (some ana) ∧
    krun pz0 .oversight true editDoor = none ∧ krun pz0 .strict true editDoor = none := by
  decide

/-- Control (the person from the chain head, not the token): Bob, a person acting for Ana by
delegation, narrows his token to kind agent (`delegated_agent_names_no_person`: it names no one) and writes; Ana
approves. Accepted when the dropped person is the chain head (`byHead`); refused when it is the person the token names
(`perWrite`, `oversight`). -/
theorem delegate_narrowed_to_agent :
    let xs : List (Event × Cred) :=
      [(.create bobForAna, ⟨.agent, none⟩), (.submit bobForAna, ⟨.agent, none⟩), (.approve ana, byPerson)]
    (krun pz0 .byHead true xs).map St.approvedBy = some (some ana) ∧
    krun pz0 .perWrite true xs = none ∧ krun pz0 .oversight true xs = none := by
  decide

/-- Control (the chain order): Bob's AI (7), whose token names Bob (2), where Bob acts for
Ana, with the chain written root first `[1, 2]`, drafts alone; Ana approves. Accepted when the chain head is dropped
(`byHead` drops Ana); refused when the token's person must head the chain (`perWrite`, `oversight`). -/
theorem chain_order_door :
    let xs : List (Event × Cred) :=
      [(.create ⟨7, [1, 2]⟩, byAgentOf 2), (.submit ⟨7, [1, 2]⟩, byAgentOf 2), (.approve ana, byPerson)]
    (krun pz0 .byHead true xs).map St.approvedBy = some (some ana) ∧
    krun pz0 .perWrite true xs = none ∧ krun pz0 .oversight true xs = none := by
  decide

/-- Rule (`agent_draft_oversight`, the default of `contrib/grants`): `solo_oversight`, with the rule's witness
(Ana confirms her agent's draft), the person who edited refused, and the three doors closed. -/
theorem agent_draft_oversight :
    (∀ (xs : List (Event × Cred)) (s : St) (p : Principal), krun pz0 .oversight true xs = some s →
      s.approvedBy = some p → ∀ x ∈ p.ids, x ∈ idsOf (xs.map (tr .strict)) →
        createHead xs = some x ∧ solo x xs = true) ∧
    (krun pz0 .oversight true draftRun).map St.approvedBy = some (some ana) ∧
    krun pz0 .oversight true [(.create anaAI, byAgentOf 1), (.edit ana, byPerson), (.submit anaAI, byAgentOf 1),
      (.approve ana, byPerson)] = none ∧
    krun pz0 .oversight true editDoor = none :=
  ⟨solo_oversight, agent_draft_confirmed.1, instructor_who_edits_is_writer .oversight, oversight_edit_door.2.2.1⟩

/-- Non-vacuity: Carol creates and submits, Ana approves, with the ceiling on, every mode. -/
theorem approval_witness (m : Mode) :
    (krun pz0 m true [(.create carol, byPerson), (.submit carol, byPerson), (.approve ana, byPerson)]).map
      St.approvedBy = some (some ana) := by
  cases m <;> decide

/-- Control: the person-only row dropped (`krun []`), a legal data choice: Carol's record is approved by Ana's agent;
under the default rows (`pz0`) refused. -/
theorem agent_approves_without_person_check :
    (krun [] .oversight true [(.create carol, byPerson), (.submit carol, byPerson), (.approve anaAI, byAgentOf 1)]).map
      St.approvedBy = some (some anaAI) ∧
    krun pz0 .oversight true [(.create carol, byPerson), (.submit carol, byPerson), (.approve anaAI, byAgentOf 1)]
      = none := by
  decide

/-- Control: the person-only row dropped: a token nothing classified (`unknown`) approves and the engine (`system`) rejects; z0
refuses both (fail closed: an unknown kind never decides). -/
theorem unknown_and_system_decide_without_person_check :
    (krun [] .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.approve ⟨9, []⟩, ⟨.unknown, none⟩)]).isSome
      = true ∧
    krun pz0 .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.approve ⟨9, []⟩, ⟨.unknown, none⟩)]
      = none ∧
    (krun [] .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.reject ⟨9, []⟩, ⟨.system, none⟩)]).isSome
      = true ∧
    krun pz0 .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.reject ⟨9, []⟩, ⟨.system, none⟩)]
      = none := by
  decide

/-- Control: the person-only row dropped: a service rejects; under `pz0` refused. -/
theorem service_rejects_without_person_check :
    (krun [] .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.reject ⟨9, []⟩, ⟨.service, none⟩)]).isSome
      = true ∧
    krun pz0 .strict false [(.create carol, byPerson), (.submit carol, byPerson), (.reject ⟨9, []⟩, ⟨.service, none⟩)]
      = none := by
  decide

/-! ## `agent_bounded` -/

variable {Op R : Type} [DecidableEq Op] (rd : Op)

/-- The decision with exceptions: a ceiling of `op` is lifted for `a` by an exception `(a, op)` only if the request's
kind is person. -/
def allowK (n : Nat) (s : Grants.Store Op R) (t : Grants.Time) (tok : Op → Bool) (cs : List (Op × (R → Bool)))
    (ex : List (Grants.Actor × Op)) (k : Kind) (a : Grants.Actor) (ids : List Nat) (op : Op) (r : R) : Bool :=
  tok op && (Grants.ceil cs op r || (decide (k = .person) && decide ((a, op) ∈ ex))) &&
    Grants.holdsOver rd n s t a ids op r

/-- Rule: "an AI agent holds nothing standing: its authority at the request instant is at most its person's, under the
ceilings, with none of its person's exceptions". If the agent's request (kind not person) is allowed through grants
each of which is a child of a grant of its person `b`, then some such parent `pid` makes the person's own decision, at
the same instant, under the same token scope and ceilings, and with NO exception, allow it.
Over the DROPPED grants design: `Grants.Store` models `contrib/grants`, which z0 dropped (grants are not Go
concepts, `OAuth.lean`: a consent is not a `Grants` child), and no Go `Law:` line cites it.
z0's statement of "an agent never exceeds its person", over the decision tables, is `Delegation.via_le_direct`
(under a table antitone in the delegation facts: the owner's data) and `Delegation.via_eq_meet`
(a blind table: P's rows ∧ A's scopes). -/
theorem agent_bounded (n : Nat) (s : Grants.Store Op R) (t : Grants.Time) (tok : Op → Bool) (cs : List (Op × (R → Bool)))
    (ex : List (Grants.Actor × Op)) (k : Kind) (hk : k ≠ .person) (a b : Grants.Actor) (ids : List Nat)
    (hch : ∀ g ∈ ids, ∀ row, s[g]? = some row → row.subject = a →
      ∃ pid prow, row.parent = some pid ∧ s[pid]? = some prow ∧ prow.subject = b)
    (op : Op) (r : R) (h : allowK rd (n + 1) s t tok cs ex k a ids op r = true) :
    ∃ pid, allowK rd (n + 1) s t tok cs [] .person b [pid] op r = true := by
  simp only [allowK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hk, false_and, or_false] at h
  obtain ⟨⟨htok, hc⟩, hh⟩ := h
  simp only [Grants.holdsOver, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨g, hg, hsub, he⟩ := hh
  cases hrow : s[g]? with
  | none => simp [hrow] at hsub
  | some row =>
    simp only [hrow, Option.map_some, Option.some.injEq] at hsub
    obtain ⟨pid, prow, hp, hpr, hb⟩ := hch g hg row hrow hsub
    have := (Grants.derive_le rd n).1 s t g pid row prow b hrow hp hpr hb op r he
    exact ⟨pid, by simp [allowK, htok, hc, this.2]⟩

/-- Ana's grant (actor 1) of operation (1, 1) on every record, and her agent's (actor 7), its child. -/
def anaG : Grants.Row (Nat × Nat) Nat := ⟨1, [(1, 1)], fun _ => true, 0, 100, none, .granted, 0⟩
def aiG : Grants.Row (Nat × Nat) Nat := ⟨7, [(1, 1)], fun _ => true, 0, 100, some 0, .granted, 0⟩
def gs : Grants.Store (Nat × Nat) Nat := [anaG, aiG]
/-- A ceiling on (1, 1): records up to 10. Ana holds an exception to it. -/
def cap10 : List ((Nat × Nat) × (Nat → Bool)) := [((1, 1), fun r => decide (r ≤ 10))]
def anaEx : List (Grants.Actor × (Nat × Nat)) := [(1, (1, 1))]

/-- Non-vacuity: Ana's agent is allowed record 5 at 10; Ana, by her exception, record 50. -/
theorem agent_allowed_witness :
    allowK (0, 0) 3 gs 10 (fun _ => true) cap10 anaEx .agent 7 [1] (1, 1) 5 = true ∧
    allowK (0, 0) 3 gs 10 (fun _ => true) cap10 anaEx .person 1 [0] (1, 1) 50 = true := by
  decide

/-- The decision that applies the exceptions of the person the agent acts for (v1's `agent_ignores_person_exceptions`
refuses it). -/
def allowOnBehalf (n : Nat) (s : Grants.Store (Nat × Nat) Nat) (t : Grants.Time) (cs : List ((Nat × Nat) × (Nat → Bool)))
    (ex : List (Grants.Actor × (Nat × Nat))) (person a : Grants.Actor) (ids : List Nat) (op : Nat × Nat) (r : Nat) : Bool :=
  (Grants.ceil cs op r || decide ((person, op) ∈ ex)) && Grants.holdsOver (0, 0) n s t a ids op r

/-- Control: "the agent uses its person's exception": Ana's agent is allowed record 50 past the ceiling; z0 refuses. -/
theorem exception_through_person :
    allowOnBehalf 3 gs 10 cap10 anaEx 1 7 [1] (1, 1) 50 = true ∧
    allowK (0, 0) 3 gs 10 (fun _ => true) cap10 anaEx .agent 7 [1] (1, 1) 50 = false := by
  decide

/-! ## The engine: `judged_by_predecessor`, `no_lockout_at_activate`, `every_change_reachable` (policy is data, the engine is code) -/

/-- The modules whose decision moves exist today or are planned on the shared lifecycle. -/
inductive Module
  | settings
  | policy
  | flow
deriving DecidableEq

/-- The decision moves: `approve` (settings `confirm`, a version's approval), `reject`, `activate` (policy), `publish`
(flow). -/
inductive Move
  | approve
  | reject
  | activate
  | publish
deriving DecidableEq

/-- `unknown` and `system` never decide, by any move (engine: a kind records what a channel can prove; fail closed).
Which kinds may make which move beyond that is DATA (`MetaRules.person`). -/
def Kind.mayDecide : Kind → Bool
  | .unknown | .system => false
  | _ => true

/-- A change's class, computed by the ENGINE from what the change does to the document in force, never taken from the
request: nothing (`ordinary`: a flow draft, a settings value, a version with the same rows), rows turned on only
(`narrows`), rows otherwise (`widens`: whatever the engine cannot read as a narrowing counts as a loosening, fail
closed), or the meta rows (`meta`, whatever else it changes; who may decide is a meta row). -/
inductive Cls
  | ordinary
  | narrows
  | widens
  | metaRows
deriving DecidableEq

def allCls : List Cls := [.ordinary, .narrows, .widens, .metaRows]

/-- The rows of a document as switches: `true` a row in force that only restricts (a deny row, two-person
confirmation on settings, the risk ceiling). -/
abbrev Rows := List Bool

/-- `n` only turns rows of `o` on: as many rows, none turned off. -/
def narrowsTo (o n : Rows) : Bool := o.length == n.length && (o.zip n).all fun x => !x.1 || x.2

/-- The META ROWS of a policy document: DATA, changed like any row. Who may decide (`who`: `none` everyone, `some l`
the actors of `l`); for each class of change, how many confirmations it needs (`need`), whether every confirmer is
apart from its writer (`sep`, the four-eyes row), and which moves confirm it (`moves`); the moves only a person makes
(`person`, the person-only row). The earlier `FEng` flags `alone`, `ruleOnly`, `loosenOnly` (now `sep` per class),
`approveOnly` (now `moves`), `whoFixed` (now: a change of `who` is a `meta` change) and the person half of `closed`
(now `person`) are these fields. -/
structure MetaRules where
  who : Option (List Nat)
  need : Cls → Nat
  sep : Cls → Bool
  moves : Cls → Move → Bool
  person : Move → Bool

/-- A policy document: its rows and its meta rows. -/
structure Doc where
  rows : Rows
  mr : MetaRules

/-- The meta rows allow the actor `a` to decide. -/
def MetaRules.allows (M : MetaRules) (a : Nat) : Bool :=
  match M.who with
  | none => true
  | some l => decide (a ∈ l)

/-- A decision request: the module, the move, the principal (actor and chain) and the kind of its token. -/
structure Dec where
  mod : Module
  mv : Move
  by_ : Principal
  kind : Kind

/-- A pending change: its module, its writer, the rows it proposes, the meta rows it proposes (`none`: unchanged),
and the confirmations so far, each with its principal, kind and move. -/
structure Change where
  mod : Module
  writer : Principal
  rows : Rows
  mr : Option MetaRules
  conf : List (Principal × Kind × Move)

/-- The class of `c` against the document `D` in force (engine). -/
def Change.cls (c : Change) (D : Doc) : Cls :=
  if c.mr.isSome then .metaRows else if c.rows = D.rows then .ordinary else if narrowsTo D.rows c.rows then .narrows
  else .widens

/-- The document after `c` completes. -/
def Change.result (c : Change) (D : Doc) : Doc := ⟨c.rows, c.mr.getD D.mr⟩

/-- The principals present, each with the kind of its token (World: one row per actor; `every_change_reachable`
assumes it, the lock-out check counts distinct actors regardless). -/
abbrev Pop := List (Principal × Kind)

/-- The principals present; the head (the document in force, `none` when nothing was seeded); the pending change; two
ghost logs the engine never reads: every accepted decision with the document in force and the change it acted on, and
every completed change with the document in force BEFORE it. -/
structure FS where
  pop : Pop
  head : Option Doc
  pend : Option Change
  decs : List (Dec × Doc × Change)
  applied : List (Doc × Change)

/-- An empty start: no head. -/
def fsE (pop : Pop) : FS := ⟨pop, none, none, [], []⟩

inductive FEv
  /-- `z0 init`'s seed, the expansion of `policy/seed.json`. -/
  | seed (D : Doc)
  | propose (m : Module) (p : Principal) (rows : Rows) (mr : Option MetaRules)
  | dec (d : Dec)
  /-- The writer of the pending change withdraws it (engine: the proposer-withdraw of the Go). -/
  | withdraw (p : Principal)

/-- No id of `a`, actor or chain, is an id of `p` (`Approval.zrule`'s comparison). -/
def apart (a p : Principal) : Bool := a.ids.all fun x => decide (x ∉ p.ids)

/-- The ENGINE's variants, each dropped by a control: `uses m` (module `m` calls the check), `old` (a change judged
under the meta rows in force before it, not its own), `closed` (`unknown` and `system` never decide), `ids` (apart
compared by ids, not actor numbers), `sameMod` (only the change's module decides it), `sat` (the lock-out check at
the seed, the proposal and the activation), `byKind` (the lock-out check counts each principal by its kind), `once`
(the seed writes only on an empty head), `writerKind` (a writer, in a proposal and in the lock-out check, is of a kind
that may decide: never `unknown` or `system`), `who` (the lock-out check counts only actors the meta rows allow),
`actors` (the lock-out check counts distinct ACTORS, as the confirmations are), `withdraw` (the writer of a pending
change may always withdraw it, whatever the meta rows say). z0: all on. -/
structure FEng where
  uses : Module → Bool
  old : Bool
  closed : Bool
  ids : Bool
  sameMod : Bool
  sat : Bool
  byKind : Bool
  once : Bool
  writerKind : Bool := true
  who : Bool := true
  actors : Bool := true
  withdraw : Bool := true

def fz0 : FEng := ⟨fun _ => true, true, true, true, true, true, true, true, true, true, true, true⟩

/-- `a` is apart from the writer `w`: by ids in z0, by actor numbers when `ids` is dropped. -/
def apartG (g : FEng) (a w : Principal) : Bool := if g.ids then apart a w else a.actor != w.actor

/-- A principal of kind `k` can confirm a change of class `c` under `M` by some move. -/
def MetaRules.canConfirm (M : MetaRules) (c : Cls) (k : Kind) : Bool :=
  [Move.approve, .activate, .publish].any fun mv => M.moves c mv && (!M.person mv || k == .person)

/-- The principals present who can confirm a change of class `c` written by `w`: allowed (when `who`), of a kind that
may decide (when `closed`) and that can confirm it (when `byKind`), apart from `w` under the four-eyes row. -/
def elig (g : FEng) (M : MetaRules) (c : Cls) (w : Principal) (pop : Pop) : Pop :=
  pop.filter fun x => (!g.who || M.allows x.1.actor) && (!g.closed || x.2.mayDecide) &&
    (!g.byKind || M.canConfirm c x.2) && (!M.sep c || apart x.1 w)

/-- How many confirmers `elig` gives: distinct actors (when `actors`), as `floorCheck` counts confirmations. -/
def eligN (g : FEng) (M : MetaRules) (c : Cls) (w : Principal) (pop : Pop) : Nat :=
  if g.actors then ((elig g M c w pop).map (·.1.actor)).dedup.length else (elig g M c w pop).length

/-- The LOCK-OUT CHECK (replaces the earlier `Rules.sat` and its `needCap`): for EVERY class, some principal present of a
kind that may decide can write a change that enough distinct actors present, counted by kind, can confirm (at least
one: fail closed). -/
def MetaRules.sat (g : FEng) (M : MetaRules) (pop : Pop) : Bool :=
  allCls.all fun c => pop.any fun w => (!g.writerKind || w.2.mayDecide) && decide (max 1 (M.need c) ≤ eligN g M c w.1 pop)

/-- The ONE check (the evaluation of the meta rows `M` for a change of class `k`): a kind that may decide; the
change's module; an actor `M` allows (a reject too); a move `M` keeps to persons by a person; and for a confirming
move: a move `M` lets confirm the class, an actor not yet counted, and under the four-eyes row a principal apart from
the writer. -/
def floorCheck (g : FEng) (M : MetaRules) (k : Cls) (c : Change) (d : Dec) : Bool :=
  (!g.closed || d.kind.mayDecide) && (!g.sameMod || d.mod == c.mod) && M.allows d.by_.actor &&
  (!M.person d.mv || d.kind == .person) &&
  (d.mv == .reject || (M.moves k d.mv && c.conf.all (fun x => x.1.actor != d.by_.actor) &&
    (!M.sep k || apartG g d.by_ c.writer)))

/-- One event. The seed writes the head when it is empty and passes the lock-out check. With no head everything
else is refused (closed). A principal present proposes a change when none is pending, its meta rows passing the
lock-out check. A decision by a principal present acts on the pending change: `own` is each module's own check (any
function); the check reads the meta rows in force (`old`); a reject drops the change; any other move counts a
confirmation and, when the count `need` is reached, activates the result if its meta rows pass the lock-out check. -/
def fstep (g : FEng) (own : Module → Move → FS → Bool) (s : FS) : FEv → Option FS
  | .seed D => if (!g.once || s.head.isNone) && (!g.sat || D.mr.sat g s.pop) then some { s with head := some D }
    else none
  | .propose m p r mt => match s.head with
    | none => none
    | some _ =>
      if s.pend.isNone && decide (p ∈ (s.pop.filter fun x => !g.writerKind || x.2.mayDecide).map (·.1)) &&
          (!g.sat || mt.all fun M => M.sat g s.pop) then
        some { s with pend := some ⟨m, p, r, mt, []⟩ } else none
  | .dec d => match s.head, s.pend with
    | some D, some c =>
      if own d.mod d.mv s && decide ((d.by_, d.kind) ∈ s.pop) &&
          (!g.uses d.mod || floorCheck g (if g.old then D.mr else (c.result D).mr) (c.cls D) c d) then
        if d.mv == .reject then some { s with pend := none, decs := s.decs ++ [(d, D, c)] }
        else if (if g.old then D.mr else (c.result D).mr).need (c.cls D) ≤ c.conf.length + 1 then
          if !g.sat || (c.result D).mr.sat g s.pop then
            some { s with head := some (c.result D), pend := none, decs := s.decs ++ [(d, D, c)],
                          applied := s.applied ++ [(D, { c with conf := c.conf ++ [(d.by_, d.kind, d.mv)] })] }
          else none
        else some { s with pend := some { c with conf := c.conf ++ [(d.by_, d.kind, d.mv)] },
                           decs := s.decs ++ [(d, D, c)] }
      else none
    | _, _ => none
  | .withdraw p => match s.pend with
    | some c => if g.withdraw && decide (p = c.writer) then some { s with pend := none } else none
    | none => none

def frun (g : FEng) (own : Module → Move → FS → Bool) : FS → List FEv → Option FS
  | s, [] => some s
  | s, e :: es => (fstep g own s e).bind fun s' => frun g own s' es

/-- What an accepted decision satisfies, stated apart from `floorCheck`, under the meta rows of the document in
force and on the change it acted on: neither `unknown` nor `system`; the change's module; an allowed actor; a move
the rows keep to persons by a person; a confirming move one the rows let confirm the class, and under the four-eyes
row no id shared with the writer. -/
def DecOk (x : Dec × Doc × Change) : Prop :=
  x.1.kind ≠ .unknown ∧ x.1.kind ≠ .system ∧ x.1.mod = x.2.2.mod ∧ x.2.1.mr.allows x.1.by_.actor = true ∧
  (x.2.1.mr.person x.1.mv = true → x.1.kind = .person) ∧
  (x.1.mv ≠ .reject → x.2.1.mr.moves (x.2.2.cls x.2.1) x.1.mv = true ∧
    (x.2.1.mr.sep (x.2.2.cls x.2.1) = true → ∀ i ∈ x.1.by_.ids, i ∉ x.2.2.writer.ids))

/-- A confirmation `y` (principal, kind, move) of `c`, class `k`, under the meta rows `M`. -/
def EntOk (M : MetaRules) (k : Cls) (c : Change) (y : Principal × Kind × Move) : Prop :=
  M.allows y.1.actor = true ∧ y.2.1 ≠ .unknown ∧ y.2.1 ≠ .system ∧ M.moves k y.2.2 = true ∧
  (M.person y.2.2 = true → y.2.1 = .person) ∧ (M.sep k = true → ∀ i ∈ y.1.ids, i ∉ c.writer.ids)

/-- What a completed change satisfies under the document `D` in force BEFORE it: distinct confirming actors, as many
as `D`'s meta rows need for its class, each `EntOk` under those rows, and a result whose meta rows pass the lock-out
check over the principals present. -/
def AppOk (pop : Pop) (x : Doc × Change) : Prop :=
  (x.2.conf.map (·.1.actor)).Nodup ∧ x.1.mr.need (x.2.cls x.1) ≤ x.2.conf.length ∧
  (∀ y ∈ x.2.conf, EntOk x.1.mr (x.2.cls x.1) x.2 y) ∧ (x.2.result x.1).mr.sat fz0 pop = true

def FInv (pop : Pop) (s : FS) : Prop :=
  s.pop = pop ∧ (∀ x ∈ s.decs, DecOk x) ∧ (∀ x ∈ s.applied, AppOk pop x) ∧
  (∀ D, s.head = some D → D.mr.sat fz0 pop = true) ∧ (s.head = none → s.pend = none) ∧
  ∀ D c, s.head = some D → s.pend = some c → (c.conf.map (·.1.actor)).Nodup ∧
    (∀ y ∈ c.conf, EntOk D.mr (c.cls D) c y) ∧ (∀ M, c.mr = some M → M.sat fz0 pop = true)

theorem apart_ids {a p : Principal} (h : apart a p = true) : ∀ i ∈ a.ids, i ∉ p.ids := by
  simpa [apart] using h

theorem floorCheck_spec {M : MetaRules} {k : Cls} {c : Change} {d : Dec} (h : floorCheck fz0 M k c d = true) :
    d.kind ≠ .unknown ∧ d.kind ≠ .system ∧ d.mod = c.mod ∧ M.allows d.by_.actor = true ∧
    (M.person d.mv = true → d.kind = .person) ∧
    (d.mv ≠ .reject → M.moves k d.mv = true ∧ (∀ y ∈ c.conf, y.1.actor ≠ d.by_.actor) ∧
      (M.sep k = true → ∀ i ∈ d.by_.ids, i ∉ c.writer.ids)) := by
  obtain ⟨m, mv, p, kd⟩ := d
  simp only [floorCheck, fz0, apartG, ite_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hk, hm⟩, hw⟩, hp⟩, hr⟩ := h
  refine ⟨by cases kd <;> simp_all [Kind.mayDecide], by cases kd <;> simp_all [Kind.mayDecide], hm, hw,
    fun h1 => by rcases hp with hp | hp <;> simp_all, fun hnr => ?_⟩
  rcases hr with hr | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd hr hnr
  · refine ⟨h1, h2, fun hs => ?_⟩
    rcases h3 with h3 | h3
    · simp_all
    · exact apart_ids h3

theorem finv_step {pop : Pop} {own : Module → Move → FS → Bool} {s s' : FS} {e : FEv} (h : FInv pop s)
    (hs : fstep fz0 own s e = some s') : FInv pop s' := by
  obtain ⟨hpop, hd, ha, hsat, hemp, hp⟩ := h
  cases e with
  | seed D =>
    simp only [fstep, fz0, Bool.not_true, Bool.false_or] at hs
    split_ifs at hs with hh; cases hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
    refine ⟨hpop, hd, ha, fun D' hD' => ?_, fun h => by simp at h, fun D' c _ hc => by simp [hemp hh.1] at hc⟩
    simp only [Option.some.injEq] at hD'; subst hD'; rw [← hpop]; exact hh.2
  | propose m p r mt =>
    simp only [fstep] at hs
    cases hh : s.head with
    | none => simp [hh] at hs
    | some D =>
      simp only [hh, fz0, Bool.not_true, Bool.false_or] at hs
      split_ifs at hs with hc; cases hs
      simp only [Bool.and_eq_true, Option.all_eq_true] at hc
      refine ⟨hpop, hd, ha, fun D' hD' => hsat D' (hh.trans hD'), fun h => by simp [hh] at h, fun D' c _ hc' => ?_⟩
      simp only [Option.some.injEq] at hc'; subst hc'
      refine ⟨by simp, by simp, fun M hM => ?_⟩
      rw [← hpop]; exact hc.2 M hM
  | dec d =>
    simp only [fstep] at hs
    cases hh : s.head with
    | none => simp [hh] at hs
    | some D =>
    cases hpe : s.pend with
    | none => simp [hh, hpe] at hs
    | some c =>
      obtain ⟨hn, hc, hcs⟩ := hp D c hh hpe
      simp only [hh, hpe, fz0, ite_true, Bool.not_true, Bool.false_or] at hs
      split_ifs at hs with hk hr hcp hst
      all_goals cases hs
      all_goals
        have hk' := floorCheck_spec (Bool.and_eq_true_iff.1 hk).2
        have hdec : ∀ x ∈ s.decs ++ [(d, D, c)], DecOk x := by
          intro x hx; rcases List.mem_append.1 hx with hx | hx
          · exact hd x hx
          · simp only [List.mem_singleton] at hx; subst hx
            exact ⟨hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2.1, hk'.2.2.2.2.1,
              fun hnr => ⟨(hk'.2.2.2.2.2 hnr).1, (hk'.2.2.2.2.2 hnr).2.2⟩⟩
        have hnew : d.mv ≠ .reject → ((c.conf ++ [(d.by_, d.kind, d.mv)]).map (·.1.actor)).Nodup ∧
            ∀ y ∈ c.conf ++ [(d.by_, d.kind, d.mv)], EntOk D.mr (c.cls D) c y := fun hnr => by
          obtain ⟨hk1, hk2, -, hk4, hk5, hk6⟩ := hk'
          obtain ⟨hm, hdis, hsp⟩ := hk6 hnr
          refine ⟨?_, fun y hy => ?_⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hn, by simp, fun a ha' b hb => ?_⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha'
            exact hdis x hx
          · rcases List.mem_append.1 hy with hy | hy
            · exact hc y hy
            · simp only [List.mem_singleton] at hy; subst hy; exact ⟨hk4, hk1, hk2, hm, hk5, hsp⟩
      · exact ⟨hpop, hdec, ha, fun D' hD' => hsat D' (hh.trans hD'), fun h => by simp at h,
          fun D' c' _ hc' => by simp at hc'⟩
      · have hnr : d.mv ≠ .reject := by simpa using hr
        obtain ⟨hnd, hent⟩ := hnew hnr
        refine ⟨hpop, hdec, fun x hx => ?_, fun D' hD' => ?_, fun h => by simp at h,
          fun D' c' _ hc' => by simp at hc'⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact ha x hx
          · simp only [List.mem_singleton] at hx; subst hx
            exact ⟨hnd, by simp only [List.length_append, List.length_singleton]; exact hcp, hent,
              by rw [← hpop]; exact hst⟩
        · simp only [Option.some.injEq] at hD'; subst hD'; rw [← hpop]; exact hst
      · have hnr : d.mv ≠ .reject := by simpa using hr
        obtain ⟨hnd, hent⟩ := hnew hnr
        exact ⟨hpop, hdec, ha, fun D' hD' => hsat D' (hh.trans hD'), fun h => by simp at h, fun D' c' hD' hc' => by
          simp only [Option.some.injEq, hh] at hD' hc'; subst hD' hc'; exact ⟨hnd, hent, hcs⟩⟩
  | withdraw p =>
    simp only [fstep] at hs
    cases hpe : s.pend with
    | none => simp [hpe] at hs
    | some c =>
      simp only [hpe] at hs; split_ifs at hs; cases hs
      exact ⟨hpop, hd, ha, hsat, fun _ => rfl, fun D' c' _ hc' => by simp at hc'⟩

theorem finv_run {pop : Pop} {own : Module → Move → FS → Bool} :
    ∀ (es : List FEv) (s s' : FS), FInv pop s → frun fz0 own s es = some s' → FInv pop s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [frun] at hr
    cases hs : fstep fz0 own s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (finv_step h hs) hr

theorem finv_fsE (pop : Pop) : FInv pop (fsE pop) :=
  ⟨rfl, by simp [fsE], by simp [fsE], by simp [fsE], fun _ => rfl, by simp [fsE]⟩

/-- Rule: "ONE check evaluates the meta rows for every decision move of every module". For every module's own checks
and every population, every decision z0 accepts satisfies `DecOk` under the meta rows of the document in force at
its instant. RECORD: `DecOk` is `floorCheck` read as a Prop and `own` can only refuse, so this restates
the check; "one enforcement point" is a property of the Go's call graph. -/
theorem floor_in_shared_check (own : Module → Move → FS → Bool) (pop : Pop) (es : List FEv) (s : FS)
    (h : frun fz0 own (fsE pop) es = some s) : ∀ x ∈ s.decs, DecOk x :=
  (finv_run es _ s (finv_fsE pop) h).2.1

/-- Rule: "a change is judged by the meta rows before it; otherwise a version would authorise itself". For every module's own checks and every population, every change z0 completed, meta rows included,
was confirmed by distinct actors, as many as the meta rows of the document in force BEFORE it need for its class,
each allowed by those rows, never `unknown` or `system`, by a move those rows let confirm the class, a person where
those rows keep the move to persons, apart (by ids) from its writer where those rows ask it; and its result passes
the lock-out check. WHO may approve, how many, whether apart, is the data of those rows: the shipped templates'
values are instances (window 2). -/
theorem judged_by_predecessor (own : Module → Move → FS → Bool) (pop : Pop) (es : List FEv) (s : FS)
    (h : frun fz0 own (fsE pop) es = some s) : ∀ x ∈ s.applied, AppOk pop x :=
  (finv_run es _ s (finv_fsE pop) h).2.2.1

/-- Rule: "the lock-out check runs at check, activate and seed, counted by kind" (extended to the seed). In every
run z0 accepts, the meta rows in force (seeded or activated) pass the lock-out check over the principals present: for
EVERY class some principal present of a kind that may decide can write a change that enough distinct allowed actors
present, counted by kind, can confirm. That this leaves no trap is `every_change_reachable`. -/
theorem no_lockout_at_activate (own : Module → Move → FS → Bool) (pop : Pop) (es : List FEv) (s : FS)
    (h : frun fz0 own (fsE pop) es = some s) (D : Doc) (hD : s.head = some D) : D.mr.sat fz0 pop = true :=
  (finv_run es _ s (finv_fsE pop) h).2.2.2.1 D hD

/-- Rule: "the seed runs only on an empty head". A seed z0 accepts found no head. AMENDED: at
z0's start the seed is the owner declaration, which acts once per owner set and may replace a head
(`declare_once`); on an empty store a declaration IS this `seed` (`declare_first_boot`), so this law holds at
z0's first boot. World: the seed's writes in the Go are `versionlife`'s create and activation of each
table, marked as core's step by the declaration alone (`SeedDirect`); rows do not judge them, and the Hook's check, the
Needs and the queued steps run as for an API activation. The model's `.seed D` is that put-in-force, not an `activate`. -/
theorem seed_only_when_empty (own : Module → Move → FS → Bool) (s s' : FS) (D : Doc)
    (h : fstep fz0 own s (.seed D) = some s') : s.head = none ∧ s'.head = some D := by
  simp only [fstep, fz0, Bool.not_true, Bool.false_or] at h
  split_ifs at h with hh; cases h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  exact ⟨hh.1, rfl⟩

/-- Rule: "an empty head is closed". With no document in force every proposal and every decision is refused. -/
theorem empty_head_closed (own : Module → Move → FS → Bool) (s : FS) (hs : s.head = none) :
    (∀ m p r mt, fstep fz0 own s (.propose m p r mt) = none) ∧ ∀ d, fstep fz0 own s (.dec d) = none := by
  refine ⟨fun m p r mt => ?_, fun d => ?_⟩ <;> simp [fstep, hs]

/-- The meta rows of the shipped `z0/policy-admin` template at its parameters: everyone may
decide; `narrows:0`, `widens:widen`, `meta:metaN`; with `separate`, four-eyes on every change of the document; a
change of the document confirmed by `approve` only (an ordinary version by any move but reject); `approve` kept to
persons (the included `z0/person-only` row). -/
def admin (widen metaN : Nat) (separate : Bool) : MetaRules where
  who := none
  need := fun | .ordinary => 0 | .narrows => 0 | .widens => widen | .metaRows => metaN
  sep := fun | .ordinary => false | _ => separate
  moves := fun | .ordinary => (· != .reject) | _ => (· == .approve)
  person := (· == .approve)

theorem run_to_result (s : FS) (D : Doc) (c : Change) (hD : s.head = some D) (hc : s.pend = some c)
    (mv : Principal × Kind → Move) (L : Pop) (hL : L ≠ [])
    (hok : ∀ x ∈ L, x ∈ s.pop ∧ mv x ≠ .reject ∧ x.2.mayDecide = true ∧ D.mr.allows x.1.actor = true ∧
      (!D.mr.person (mv x) || x.2 == .person) = true ∧ D.mr.moves (c.cls D) (mv x) = true ∧
      (!D.mr.sep (c.cls D) || apart x.1 c.writer) = true)
    (hnd : (L.map (·.1.actor)).Nodup) (hdis : ∀ x ∈ L, ∀ y ∈ c.conf, y.1.actor ≠ x.1.actor)
    (hlen : c.conf.length + L.length = max 1 (D.mr.need (c.cls D)))
    (hsat : (c.result D).mr.sat fz0 s.pop = true) :
    (frun fz0 (fun _ _ _ => true) s (L.map fun x => .dec ⟨c.mod, mv x, x.1, x.2⟩)).map (·.head) =
      some (some (c.result D)) := by
  induction L generalizing s c with
  | nil => exact absurd rfl hL
  | cons x L ih =>
    obtain ⟨hx1, hmv, hx2, hx3, hx4, hx5, hx6⟩ := hok x (List.mem_cons_self ..)
    have hall : c.conf.all (fun y => y.1.actor != x.1.actor) = true := by
      simpa [List.all_eq_true] using fun y hy => hdis x (List.mem_cons_self ..) y hy
    have hfc : floorCheck fz0 D.mr (c.cls D) c ⟨c.mod, mv x, x.1, x.2⟩ = true := by
      simp [floorCheck, fz0, apartG, hx2, hx3, hx4, hx5, hx6, hall]
    have f1 : fz0.old = true := rfl
    have f2 : fz0.uses c.mod = true := rfl
    have f3 : fz0.sat = true := rfl
    cases L with
    | nil =>
      have hn : D.mr.need (c.cls D) ≤ c.conf.length + 1 := by simp at hlen; omega
      simp [frun, fstep, hD, hc, hx1, hfc, hmv, hn, hsat, f1, f2, f3]
    | cons x' L' =>
      have hn : ¬ D.mr.need (c.cls D) ≤ c.conf.length + 1 := by simp at hlen; omega
      have hstep : fstep fz0 (fun _ _ _ => true) s (.dec ⟨c.mod, mv x, x.1, x.2⟩) =
          some { s with pend := some { c with conf := c.conf ++ [(x.1, x.2, mv x)] },
                        decs := s.decs ++ [(⟨c.mod, mv x, x.1, x.2⟩, D, c)] } := by
        simp [fstep, hD, hc, hx1, hfc, hmv, hn, f1, f2, f3]
      rw [List.map_cons, frun, hstep, Option.bind_some]
      refine ih _ { c with conf := c.conf ++ [(x.1, x.2, mv x)] } hD rfl (by simp)
        (fun y hy => hok y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.1 hnd).2 (fun y hy z hz => ?_)
        (by have hcl : ({ c with conf := c.conf ++ [(x.1, x.2, mv x)] } : Change).cls D = c.cls D := rfl
            rw [hcl]; simp at hlen ⊢; omega) hsat
      rcases List.mem_append.1 hz with hz | hz
      · exact hdis y (List.mem_cons_of_mem _ hy) z hz
      · simp only [List.mem_singleton] at hz; subst hz
        intro he; exact (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨y, hy, he.symm⟩)

/-- The move a principal of kind `k` confirms a change of class `c` with under `M`. -/
def MetaRules.pick (M : MetaRules) (c : Cls) (k : Kind) : Move :=
  if M.moves c .approve && (!M.person .approve || k == .person) then .approve
  else if M.moves c .activate && (!M.person .activate || k == .person) then .activate else .publish

theorem pick_spec {M : MetaRules} {c : Cls} {k : Kind} (h : M.canConfirm c k = true) :
    M.pick c k ≠ .reject ∧ M.moves c (M.pick c k) = true ∧ (!M.person (M.pick c k) || k == .person) = true := by
  simp only [MetaRules.canConfirm, List.any_cons, List.any_nil, Bool.or_false] at h
  unfold MetaRules.pick
  split_ifs with h1 h2
  · simp_all
  · simp_all
  · simp only [Bool.and_eq_true, not_and, Bool.not_eq_true] at h1 h2
    refine ⟨by decide, ?_⟩
    cases hm1 : M.moves c .approve <;> cases hm2 : M.moves c .activate <;> cases hm3 : M.moves c .publish <;>
      cases hp : M.person .publish <;> simp_all

theorem frun_append (g : FEng) (own : Module → Move → FS → Bool) :
    ∀ (a b : List FEv) (s : FS), frun g own s (a ++ b) = (frun g own s a).bind fun t => frun g own t b := by
  intro a
  induction a with
  | nil => intro b s; rfl
  | cons e a ih =>
    intro b s
    simp only [List.cons_append, frun]
    cases fstep g own s e <;> simp [ih]

theorem opt_all_of {mt : Option MetaRules} {P : MetaRules → Bool} (h : ∀ M, mt = some M → P M = true) :
    mt.all P = true := by cases mt <;> simp_all

theorem opt_getD_of {mt : Option MetaRules} {P : MetaRules → Bool} {d : MetaRules} (h : ∀ M, mt = some M → P M = true)
    (hd : P d = true) : P (mt.getD d) = true := by cases mt <;> simp_all

/-- A pending change can always be cleared: its writer withdraws it. -/
theorem clear_pending (own : Module → Move → FS → Bool) (s : FS) :
    ∃ pre, frun fz0 own s pre = some { s with pend := none } := by
  cases hp : s.pend with
  | none => exact ⟨[], by obtain ⟨_, _, _, _, _⟩ := s; simp_all [frun]⟩
  | some c => exact ⟨[.withdraw c.writer], by simp [frun, fstep, hp, fz0]⟩

/-- Rule: "no document that passes the lock-out check is a trap: from it, every change can be made". In every run z0 accepts from an empty head, over principals with distinct actors and every module's own
checks passing, whatever document `D` is in force (ANY meta rows: they passed the lock-out check) and whether or not
a change is pending (its writer withdraws it first): for EVERY rows and EVERY meta rows that pass the lock-out check
(or the same meta rows), some continuation z0 accepts ends with exactly that document. The class of the change is
whatever the engine computes; the writer and the confirmers are the ones the lock-out check counted, each confirming
by a move the rows in force allow. -/
theorem every_change_reachable (pop : Pop) (hpop : (pop.map (·.1.actor)).Nodup) (es : List FEv) (s : FS)
    (h : frun fz0 (fun _ _ _ => true) (fsE pop) es = some s) (D : Doc) (hD : s.head = some D)
    (rows : Rows) (mt : Option MetaRules) (hmt : ∀ M, mt = some M → M.sat fz0 pop = true) :
    ∃ es', (frun fz0 (fun _ _ _ => true) s es').map (·.head) = some (some ⟨rows, mt.getD D.mr⟩) := by
  obtain ⟨hpop', -, -, hsat, -, -⟩ := finv_run es _ s (finv_fsE pop) h
  obtain ⟨pre, hpre⟩ := clear_pending (fun _ _ _ => true) s
  set s0 : FS := { s with pend := none } with hs0
  let k : Cls := (⟨.policy, ⟨0, []⟩, rows, mt, []⟩ : Change).cls D
  have hs := List.all_eq_true.1 (hsat D hD) k (by cases k <;> simp [allCls])
  obtain ⟨w, hw, hwl⟩ := List.any_eq_true.1 hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwl
  obtain ⟨hwk, hwl⟩ := hwl
  have hwk : w.2.mayDecide = true := by simpa [fz0] using hwk
  let c : Change := ⟨.policy, w.1, rows, mt, []⟩
  have hck : c.cls D = k := rfl
  set E := elig fz0 D.mr k w.1 pop
  have hEsub : E.Sublist pop := List.filter_sublist
  have hEnd : (E.map (·.1.actor)).Nodup := (hEsub.map _).nodup hpop
  have hE : max 1 (D.mr.need k) ≤ E.length := by
    have : eligN fz0 D.mr k w.1 pop = E.length := by
      simp only [eligN, if_pos (show fz0.actors = true from rfl)]; rw [List.Nodup.dedup hEnd, List.length_map]
    rw [← this]; exact hwl
  set n := max 1 (D.mr.need k)
  have hn1 : 1 ≤ n := le_max_left _ _
  refine ⟨pre ++ .propose .policy w.1 rows mt :: (E.take n).map fun x => .dec ⟨c.mod, D.mr.pick k x.2, x.1, x.2⟩, ?_⟩
  rw [frun_append, hpre, Option.bind_some]
  have hprop : fstep fz0 (fun _ _ _ => true) s0 (.propose .policy w.1 rows mt) = some { s0 with pend := some c } := by
    have hm : w.1 ∈ (s.pop.filter fun x => !fz0.writerKind || x.2.mayDecide).map (·.1) := by
      rw [hpop']; exact List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, by simp [fz0, hwk]⟩, rfl⟩
    have hm2 : (mt.all fun M => M.sat fz0 s.pop) = true := opt_all_of fun M hM => by rw [hpop']; exact hmt M hM
    simp only [fstep, hs0, hD]
    split_ifs with hc
    · rfl
    · exfalso; apply hc
      simp only [Option.isNone_none, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hm, by rw [show fz0.sat = true from rfl]; simpa using hm2⟩
  rw [frun, hprop, Option.bind_some]
  have hres : c.result D = ⟨rows, mt.getD D.mr⟩ := rfl
  rw [← hres]
  have hnE : n ≤ E.length := hE
  refine run_to_result { s0 with pend := some c } D c hD rfl (fun x => D.mr.pick k x.2) _ ?_ (fun x hx => ?_) ?_
    (by simp [c]) ?_ ?_
  · intro he; have := congrArg List.length he
    simp only [List.length_take, List.length_nil, Nat.min_eq_left hnE] at this; omega
  · have hx' := List.mem_of_mem_take hx
    simp only [E, elig, List.mem_filter, fz0, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hx'
    obtain ⟨hp1, ⟨⟨ha, hkd⟩, hcc⟩, hsp⟩ := hx'
    obtain ⟨q1, q2, q3⟩ := pick_spec hcc
    refine ⟨by simp only [s0, hpop']; exact hp1, q1, hkd, ha, q3, by rw [hck]; exact q2, by rw [hck]; exact hsp⟩
  · exact ((List.take_sublist _ _).map _).nodup hEnd
  · show ([] : List (Principal × Kind × Move)).length + (E.take n).length = max 1 (D.mr.need (c.cls D))
    rw [hck, List.length_take, Nat.min_eq_left hnE, List.length_nil, Nat.zero_add]
  · rw [hres]; show (mt.getD D.mr).sat fz0 s.pop = true
    rw [hpop']; exact opt_getD_of hmt (hsat D hD)

/-- Rule: "every switch is reversible: every row a person could turn on can be turned off by a decision the rows in
force allow" (a company of one turns two-person confirmation on and must be able to turn it off). An
instance of `every_change_reachable`, now under ANY document in force that passed the lock-out check (no longer only
policy-admin's), with or without a pending change: some continuation z0 accepts ends with the same meta rows and row
`i` off. -/
theorem every_switch_reversible (pop : Pop) (hpop : (pop.map (·.1.actor)).Nodup) (es : List FEv) (s : FS)
    (h : frun fz0 (fun _ _ _ => true) (fsE pop) es = some s) (D : Doc) (hD : s.head = some D) (i : Nat) :
    ∃ es', (frun fz0 (fun _ _ _ => true) s es').map (·.head) = some (some ⟨D.rows.set i false, D.mr⟩) :=
  every_change_reachable pop hpop es s h D hD _ none (fun _ h => by cases h)

/-! ### The company of one and the controls of the engine -/

def allOwn : Module → Move → FS → Bool := fun _ _ _ => true

def pa (n : Nat) : Principal := ⟨n, []⟩
def dP (m : Module) (mv : Move) (a : Nat) : Dec := ⟨m, mv, pa a, .person⟩
def dA (m : Module) (mv : Move) (a : Nat) : Dec := ⟨m, mv, pa a, .agent⟩

/-- Ana alone. -/
def soloPop : Pop := [(pa 1, .person)]

/-- Ana's seed: policy-admin at its defaults (`widen` 1, `meta` 1, no separation); row 0 is two-person
confirmation on settings, off. -/
def soloSeed : Doc := ⟨[false], admin 1 1 false⟩

/-- Witness of `every_switch_reversible`: Ana seeds, turns two-person confirmation on for
settings and approves it alone (a narrowing), then turns it off and approves that alone (a widening, one approval,
no separation in her meta rows). Her seed with separation in the meta rows is refused by the lock-out check ("add a
second person first"); with Bob present it is accepted. -/
theorem solo_template_reversible :
    (frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .propose .settings (pa 1) [true] none,
      .dec (dP .settings .approve 1)]).map (fun s => s.head.map (·.rows)) = some (some [true]) ∧
    (frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .propose .settings (pa 1) [true] none,
      .dec (dP .settings .approve 1), .propose .settings (pa 1) [false] none,
      .dec (dP .settings .approve 1)]).map (fun s => s.head.map (·.rows)) = some (some [false]) ∧
    frun fz0 allOwn (fsE soloPop) [.seed ⟨[false], admin 1 1 true⟩] = none ∧
    (frun fz0 allOwn (fsE [(pa 1, .person), (pa 2, .person)]) [.seed ⟨[false], admin 1 1 true⟩]).isSome = true := by
  decide

/-- Control (`sat` dropped): "no lock-out check": Ana, alone under her seed with row 0 on, puts separation into the
meta rows and approves it alone (a meta change, one approval, no separation in the rows BEFORE it): applied; then her
proposal to turn row 0 off can never be confirmed (she is its writer and the only person): her approve is refused.
z0 refuses the meta proposal. -/
theorem lockout_alone :
    (frun { fz0 with sat := false } allOwn (fsE soloPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 1 1 true)), .dec (dP .policy .approve 1)]).map
      (fun s => s.applied.length) = some 1 ∧
    frun { fz0 with sat := false } allOwn (fsE soloPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 1 1 true)), .dec (dP .policy .approve 1),
      .propose .policy (pa 1) [false] none, .dec (dP .policy .approve 1)] = none ∧
    frun fz0 allOwn (fsE soloPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 1 1 true))] = none := by
  decide

/-- Ana and her AI (actor 7, chain [1], kind agent). -/
def anaAIPop : Pop := [(pa 1, .person), (⟨7, [1]⟩, .agent)]

/-- Control (`byKind` dropped): "the lock-out check counts principals, not persons": Ana raises `widen` to 2 (her AI
counted as a second approver) and approves it alone (a meta change): applied; then her proposal to turn row 0 off
gets her approve and her AI's approve is refused (`approve` is person-only): a widening can never complete. z0 refuses
the meta proposal. -/
theorem lockout_not_by_kind :
    (frun { fz0 with byKind := false } allOwn (fsE anaAIPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 2 1 false)), .dec (dP .policy .approve 1)]).map
      (fun s => s.applied.length) = some 1 ∧
    frun { fz0 with byKind := false } allOwn (fsE anaAIPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 2 1 false)), .dec (dP .policy .approve 1),
      .propose .policy (pa 1) [false] none, .dec (dP .policy .approve 1),
      .dec ⟨.policy, .approve, ⟨7, [1]⟩, .agent⟩] = none ∧
    frun fz0 allOwn (fsE anaAIPop) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [true] (some (admin 2 1 false))] = none := by
  decide

/-- Control (`once` dropped): "the seed overwrites a head": a second seed replaces Ana's document; z0 refuses it. -/
theorem seed_overwrites :
    (frun { fz0 with once := false } allOwn (fsE soloPop) [.seed soloSeed, .seed ⟨[true], admin 1 1 false⟩]).map
      (fun s => s.head.map (·.rows)) = some (some [true]) ∧
    frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .seed ⟨[true], admin 1 1 false⟩] = none := by
  decide

/-- Three persons. -/
def threeP : Pop := [(pa 1, .person), (pa 2, .person), (pa 3, .person)]

/-- Control (`old` dropped): "a change judged under its own new value": under meta rows needing two apart approvals
for a meta change, writer 1 lowers that to one, and person 2 alone applies it (z0 keeps it pending); writer 1 drops
separation and approves it alone (z0 refuses: the rows before keep the writer out). -/
theorem downgrade_under_new_value :
    (frun { fz0 with old := false } allOwn (fsE threeP) [.seed ⟨[], admin 1 2 true⟩,
      .propose .policy (pa 1) [] (some (admin 1 1 true)), .dec (dP .policy .approve 2)]).map
      (fun s => s.applied.length) = some 1 ∧
    (frun fz0 allOwn (fsE threeP) [.seed ⟨[], admin 1 2 true⟩,
      .propose .policy (pa 1) [] (some (admin 1 1 true)), .dec (dP .policy .approve 2)]).map
      (fun s => s.applied.length) = some 0 ∧
    (frun { fz0 with old := false } allOwn (fsE threeP) [.seed ⟨[], admin 1 1 true⟩,
      .propose .policy (pa 1) [] (some (admin 1 1 false)), .dec (dP .policy .approve 1)]).map
      (fun s => s.applied.length) = some 1 ∧
    frun fz0 allOwn (fsE threeP) [.seed ⟨[], admin 1 1 true⟩,
      .propose .policy (pa 1) [] (some (admin 1 1 false)), .dec (dP .policy .approve 1)] = none := by
  decide

/-- Persons 1 and 2, AI 7 (no chain). -/
def teamAI : Pop := [(pa 1, .person), (pa 2, .person), (pa 7, .agent)]

/-- Control (`uses settings` dropped): "a module skips the check": under meta rows allowing actors 1 and 2 only, AI 7
rejects a pending settings change; z0 refuses it. A reject by allowed person 2 is accepted. -/
theorem module_skips_floor :
    (frun { fz0 with uses := fun m => m != .settings } allOwn (fsE teamAI)
      [.seed ⟨[true], { admin 1 1 false with who := some [1, 2] }⟩, .propose .settings (pa 1) [false] none,
        .dec (dA .settings .reject 7)]).map (fun s => s.pend.isNone) = some true ∧
    frun fz0 allOwn (fsE teamAI) [.seed ⟨[true], { admin 1 1 false with who := some [1, 2] }⟩,
      .propose .settings (pa 1) [false] none, .dec (dA .settings .reject 7)] = none ∧
    (frun fz0 allOwn (fsE teamAI) [.seed ⟨[true], { admin 1 1 false with who := some [1, 2] }⟩,
      .propose .settings (pa 1) [false] none, .dec (dP .settings .reject 2)]).map (fun s => s.pend.isNone) =
      some true := by
  decide

/-- Person 1, an `unknown` token 9, the engine 8. -/
def oddPop : Pop := [(pa 1, .person), (pa 9, .unknown), (pa 8, .system)]

/-- Control (`closed` dropped): "`unknown` and `system` decide": an `unknown` token activates and the engine
publishes an ordinary version; z0 refuses both; person 1 activates it. -/
theorem unknown_system_confirm :
    (frun { fz0 with closed := false } allOwn (fsE oddPop) [.seed ⟨[], admin 1 1 false⟩,
      .propose .policy (pa 1) [] none, .dec ⟨.policy, .activate, pa 9, .unknown⟩]).map
      (fun s => s.applied.length) = some 1 ∧
    frun fz0 allOwn (fsE oddPop) [.seed ⟨[], admin 1 1 false⟩,
      .propose .policy (pa 1) [] none, .dec ⟨.policy, .activate, pa 9, .unknown⟩] = none ∧
    (frun { fz0 with closed := false } allOwn (fsE oddPop) [.seed ⟨[], admin 1 1 false⟩,
      .propose .flow (pa 1) [] none, .dec ⟨.flow, .publish, pa 8, .system⟩]).map
      (fun s => s.applied.length) = some 1 ∧
    frun fz0 allOwn (fsE oddPop) [.seed ⟨[], admin 1 1 false⟩,
      .propose .flow (pa 1) [] none, .dec ⟨.flow, .publish, pa 8, .system⟩] = none ∧
    (frun fz0 allOwn (fsE oddPop) [.seed ⟨[], admin 1 1 false⟩,
      .propose .policy (pa 1) [] none, .dec (dP .policy .activate 1)]).map
      (fun s => s.applied.length) = some 1 := by
  decide

/-- Ana, her AI (7, chain [1]), Bob. -/
def anaAIBob : Pop := [(pa 1, .person), (⟨7, [1]⟩, .agent), (pa 2, .person)]

/-- Control (`ids` dropped): "apart compared by actor number": under separation, Ana's AI proposes row 0 off and Ana
approves alone: applied; z0 refuses (Ana is an id of the writer); Bob's approve applies it. -/
theorem writer_by_actor_only :
    (frun { fz0 with ids := false } allOwn (fsE anaAIBob) [.seed ⟨[true], admin 1 1 true⟩,
      .propose .policy ⟨7, [1]⟩ [false] none, .dec (dP .policy .approve 1)]).map
      (fun s => s.head.map (·.rows)) = some (some [false]) ∧
    frun fz0 allOwn (fsE anaAIBob) [.seed ⟨[true], admin 1 1 true⟩,
      .propose .policy ⟨7, [1]⟩ [false] none, .dec (dP .policy .approve 1)] = none ∧
    (frun fz0 allOwn (fsE anaAIBob) [.seed ⟨[true], admin 1 1 true⟩,
      .propose .policy ⟨7, [1]⟩ [false] none, .dec (dP .policy .approve 2)]).map
      (fun s => s.head.map (·.rows)) = some (some [false]) := by
  decide

/-- Control (`sameMod` dropped): "a policy approve confirms a settings change"; z0 refuses. -/
theorem cross_module_confirm :
    (frun { fz0 with sameMod := false } allOwn (fsE threeP) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .settings (pa 1) [false] none, .dec (dP .policy .approve 2)]).map
      (fun s => s.head.map (·.rows)) = some (some [false]) ∧
    frun fz0 allOwn (fsE threeP) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .settings (pa 1) [false] none, .dec (dP .policy .approve 2)] = none := by
  decide

/-- Non-vacuity of `judged_by_predecessor` with a separating document: under policy-admin `widen` 2 with separation,
writer 1 turns row 0 off; person 2 approves (pending), person 3 approves: applied. An ordinary version: AI 7 activates
it (no person needed for an ordinary change; its own `need` 0). -/
theorem floor_witness :
    (frun fz0 allOwn (fsE (threeP ++ [(pa 7, .agent)])) [.seed ⟨[true], admin 2 1 true⟩,
      .propose .policy (pa 1) [false] none, .dec (dP .policy .approve 2)]).map
      (fun s => s.applied.length) = some 0 ∧
    (frun fz0 allOwn (fsE (threeP ++ [(pa 7, .agent)])) [.seed ⟨[true], admin 2 1 true⟩,
      .propose .policy (pa 1) [false] none, .dec (dP .policy .approve 2), .dec (dP .policy .approve 3)]).map
      (fun s => s.head.map (·.rows)) = some (some [false]) ∧
    (frun fz0 allOwn (fsE (threeP ++ [(pa 7, .agent)])) [.seed ⟨[true], admin 2 1 true⟩,
      .propose .policy (pa 7) [true] none, .dec (dA .policy .activate 7)]).map
      (fun s => s.applied.length) = some 1 := by
  decide

/-! ### Controls of the lock-out check and of withdraw -/

/-- The audit's freeze: `who` is AI 7 only, reject kept to persons, four-eyes on. -/
def frozenM : MetaRules := { admin 1 1 true with who := some [7], person := (· == .reject) }

/-- Ana and her AI 7 (no chain). -/
def apPop : Pop := [(pa 1, .person), (pa 7, .agent)]

/-- Ana activates `frozenM` alone from her seed; AI 7 proposes row 0 off. -/
def frozenPath : List FEv := [.seed ⟨[true], admin 1 1 false⟩, .propose .policy (pa 1) [true] (some frozenM),
  .dec (dP .policy .approve 1), .propose .policy (pa 7) [false] none]

/-- Control (`withdraw` dropped): "a pending change only a decision clears": after `frozenPath` every decision (every
move, principal, module) and every withdraw is refused, and no proposal can follow: frozen for good. z0: Ana may not
withdraw what AI 7 wrote, AI 7 withdraws it, Ana proposes row 0 off and AI 7 approves: applied. -/
theorem freeze_without_withdraw :
    (∀ mv ∈ [Move.approve, .reject, .activate, .publish], ∀ x ∈ apPop, ∀ m ∈ [Module.policy, .settings, .flow],
      frun { fz0 with withdraw := false } allOwn (fsE apPop) (frozenPath ++ [.dec ⟨m, mv, x.1, x.2⟩]) = none) ∧
    (∀ x ∈ apPop, frun { fz0 with withdraw := false } allOwn (fsE apPop) (frozenPath ++ [.withdraw x.1]) = none) ∧
    frun fz0 allOwn (fsE apPop) (frozenPath ++ [.withdraw (pa 1)]) = none ∧
    (frun fz0 allOwn (fsE apPop) (frozenPath ++ [.withdraw (pa 7), .propose .policy (pa 1) [false] none,
      .dec (dA .policy .approve 7)])).map (fun s => s.head.map (·.rows)) = some (some [false]) := by
  decide

/-- Ana and an `unknown` token 9. -/
def anaUnk : Pop := [(pa 1, .person), (pa 9, .unknown)]

/-- Control (`writerKind` dropped): "a phantom writer": with Ana and an `unknown` token, separation for one person
passes the lock-out check (Ana is apart from the phantom writer 9) and the token proposes; z0 refuses both. -/
theorem phantom_writer :
    (frun { fz0 with writerKind := false } allOwn (fsE anaUnk) [.seed ⟨[false], admin 1 1 true⟩]).isSome = true ∧
    frun fz0 allOwn (fsE anaUnk) [.seed ⟨[false], admin 1 1 true⟩] = none ∧
    (frun { fz0 with writerKind := false } allOwn (fsE anaUnk) [.seed soloSeed, .propose .policy (pa 9) [true] none]).isSome
      = true ∧
    frun fz0 allOwn (fsE anaUnk) [.seed soloSeed, .propose .policy (pa 9) [true] none] = none := by
  decide

/-- Control (`closed` dropped in the count): "unknown counted as a confirmer": four-eyes with approve open to every
kind, Ana and an `unknown` token: the token counts as the second confirmer and the seed passes; z0 refuses it. -/
theorem lockout_counts_unknown :
    (frun { fz0 with closed := false } allOwn (fsE anaUnk)
      [.seed ⟨[false], { admin 1 1 true with person := fun _ => false }⟩]).isSome = true ∧
    frun fz0 allOwn (fsE anaUnk) [.seed ⟨[false], { admin 1 1 true with person := fun _ => false }⟩] = none := by
  decide

/-- Ana and one AI (actor 7) acting under two persons' chains. -/
def twoChains : Pop := [(pa 1, .person), (⟨7, [1]⟩, .agent), (⟨7, [2]⟩, .agent)]

/-- Control (`actors` dropped): "the count is per principal": a widening needing 3 confirmations, approve open to
every kind: AI 7 counts twice, the seed passes, and a widening never completes (its second approve is refused: actor 7
again). z0 counts two actors and refuses the seed. -/
theorem lockout_counts_principals :
    (frun { fz0 with actors := false } allOwn (fsE twoChains)
      [.seed ⟨[true], { admin 3 1 false with person := fun _ => false }⟩]).isSome = true ∧
    frun { fz0 with actors := false } allOwn (fsE twoChains)
      [.seed ⟨[true], { admin 3 1 false with person := fun _ => false }⟩, .propose .policy (pa 1) [false] none,
        .dec (dP .policy .approve 1), .dec ⟨.policy, .approve, ⟨7, [1]⟩, .agent⟩,
        .dec ⟨.policy, .approve, ⟨7, [2]⟩, .agent⟩] = none ∧
    frun fz0 allOwn (fsE twoChains) [.seed ⟨[true], { admin 3 1 false with person := fun _ => false }⟩] = none := by
  decide

/-- Control (`who` dropped): "`who` ignored by the count": meta rows allowing only actor 5, absent: the seed passes,
then Ana's approve of her own change is refused (not allowed): nothing ever completes. z0 refuses the seed. -/
theorem lockout_ignores_who :
    (frun { fz0 with who := false } allOwn (fsE soloPop) [.seed ⟨[true], { admin 1 1 false with who := some [5] }⟩]).isSome
      = true ∧
    frun { fz0 with who := false } allOwn (fsE soloPop) [.seed ⟨[true], { admin 1 1 false with who := some [5] }⟩,
      .propose .policy (pa 1) [false] none, .dec (dP .policy .approve 1)] = none ∧
    frun fz0 allOwn (fsE soloPop) [.seed ⟨[true], { admin 1 1 false with who := some [5] }⟩] = none := by
  decide

def pubM : MetaRules := { admin 1 1 false with moves := fun _ => (· == .publish), person := fun _ => false }

/-- Non-vacuity of `publish` in the count: meta rows where only `publish` confirms: Ana seeds them and publishes her
own flow change alone. -/
theorem publish_counts :
    (frun fz0 allOwn (fsE soloPop) [.seed ⟨[true], pubM⟩, .propose .flow (pa 1) [false] none,
      .dec (dP .flow .publish 1)]).map
      (fun s => s.applied.length) = some 1 := by
  decide

/-- Controls of `propose`: a principal not present cannot propose, nor can anyone while a change is pending. -/
theorem propose_guards :
    frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .propose .policy (pa 5) [true] none] = none ∧
    frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .propose .settings (pa 1) [true] none,
      .propose .settings (pa 1) [true] none] = none ∧
    (frun fz0 allOwn (fsE soloPop) [.seed soloSeed, .propose .settings (pa 1) [true] none]).isSome = true := by
  decide

/-! ### Instances over the shipped templates -/

/-- Rule (an INSTANCE over `z0/policy-admin`, every parameter): "no writer floor on an ordinary change": under
policy-admin's meta rows at any `widen`, `meta` and `separate`, the writer of an ordinary change (a flow draft, a
settings value, a version with the same rows), of any kind that may decide (an AI included), completes it alone by
`activate`. Control (a data choice): the same rows with four-eyes on the ordinary class refuse the writer. The run
witness is `floor_witness` (AI 7 activates its own ordinary version). -/
theorem writer_floor_on_ordinary (widen metaN : Nat) (separate : Bool) (c : Change) (k : Kind)
    (hk : k.mayDecide = true) (hc : c.conf = []) :
    floorCheck fz0 (admin widen metaN separate) .ordinary c ⟨c.mod, .activate, c.writer, k⟩ = true ∧
    floorCheck fz0 { admin widen metaN separate with sep := fun _ => true } .ordinary c
      ⟨c.mod, .activate, c.writer, k⟩ = false := by
  constructor
  · simp [floorCheck, fz0, admin, MetaRules.allows, hc, hk]
  · simp [floorCheck, fz0, admin, MetaRules.allows, hc, hk, apartG, apart, Approval.Principal.ids]

/-- Rule (an INSTANCE of `judged_by_predecessor` over `z0/policy-admin`, every parameter; `AppOk` with the
values of the template): every change of the rows or the meta rows z0 completed under policy-admin's meta rows at
`widen`, `meta`, `separate` was confirmed by as many confirmations as the parameter of its class asks, each an
`approve` by a person, apart (by ids) from its writer when `separate`. Non-vacuity: `floor_witness` (`widen` 2,
separate: two persons apart from the writer). Control: `team_without_person_row` (the person-only row dropped from
the meta rows, a legal data choice: an AI approves a widening). -/
theorem team_template_floor (own : Module → Move → FS → Bool) (pop : Pop) (es : List FEv) (s : FS)
    (h : frun fz0 own (fsE pop) es = some s) (widen metaN : Nat) (separate : Bool) (D : Doc) (c : Change)
    (hx : (D, c) ∈ s.applied) (hD : D.mr = admin widen metaN separate) (hk : c.cls D ≠ .ordinary) :
    (admin widen metaN separate).need (c.cls D) ≤ c.conf.length ∧
    ∀ y ∈ c.conf, y.2.2 = .approve ∧ y.2.1 = .person ∧ (separate = true → ∀ i ∈ y.1.ids, i ∉ c.writer.ids) := by
  obtain ⟨-, hn, he, -⟩ := judged_by_predecessor own pop es s h _ hx
  simp only [hD] at hn he
  refine ⟨hn, fun y hy => ?_⟩
  obtain ⟨-, -, -, hm, hp, hs⟩ := he y hy
  have hmv : y.2.2 = .approve := by
    cases hc : c.cls D <;> simp_all [admin]
  refine ⟨hmv, hp (by simp [admin, hmv]), fun hsep => hs ?_⟩
  cases hc : c.cls D <;> simp_all [admin]

/-- Control of `team_template_floor`: policy-admin's meta rows with the person-only row dropped (`person` off), a
legal data choice judged by the rows before it: AI 7 approves person 1's widening alone: applied; under the template's
default rows its approve is refused. -/
theorem team_without_person_row :
    (frun fz0 allOwn (fsE teamAI) [.seed ⟨[true], { admin 1 1 false with person := fun _ => false }⟩,
      .propose .policy (pa 1) [false] none, .dec (dA .policy .approve 7)]).map (fun s => s.applied.length) = some 1 ∧
    frun fz0 allOwn (fsE teamAI) [.seed ⟨[true], admin 1 1 false⟩,
      .propose .policy (pa 1) [false] none, .dec (dA .policy .approve 7)] = none := by
  decide

/-- Where a version's meta rows came from (the provenance a version records): the template, its
version and its parameters (policy-admin's `widen`, `meta`, `separate`). -/
structure Prov where
  tmpl : String
  ver : Nat
  params : Nat × Nat × Bool
deriving DecidableEq

/-- Template expansion of the meta rows: a pure function of the provenance; an unknown template or version expands to
nothing (fail closed). -/
def expand : Prov → Option MetaRules
  | ⟨"z0/policy-admin", 1, (w, m, sep)⟩ => some (admin w m sep)
  | _ => none

/-- Rule: "expansion is deterministic: same template, same version, same parameters, same document". TRUE BY CONSTRUCTION (`rfl` after the equality): `expand` is a Lean function. What it pins is the World
item: the Go expansion reads nothing but the provenance it records (no file, no clock, no database), so re-expanding a
stored version's provenance gives its rows. Non-vacuity and fail closed: `expand_witness`. -/
theorem expand_deterministic (p q : Prov) (h : p.tmpl = q.tmpl ∧ p.ver = q.ver ∧ p.params = q.params) :
    expand p = expand q := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨a', b', c'⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

theorem expand_witness :
    (expand ⟨"z0/policy-admin", 1, (1, 1, false)⟩).isSome ∧ expand ⟨"z0/policy-admin", 2, (1, 1, false)⟩ = none ∧
    expand ⟨"z0/unknown", 1, (1, 1, false)⟩ = none := by
  decide

/-! ## The owner declaration

AMENDS `seed_only_when_empty`. There is no operator: the deploy declares the owner set `A`, a set of ADDRESSES
(`Z0_OWNER`, `init --owner`; an email with `contrib/identity`, an actor id without it),
and `z0_owner` keeps every set ever declared, in order (the HISTORY), keyed by the declared addresses, never by the
ids they resolve to. A step `declare A I` (`I`: the ids the start resolves `A` to, any list:
an account deleted and re-created resolves to a new id) acts once: when `A` is not in the history it puts in force the
document naming `I` (`seedFor I`, any function: the seven tables naming the owners), drops the pending change and
appends `A`; when `A` is in the history it changes nothing, whatever `I` is (`INSERT … ON CONFLICT (owners) DO
NOTHING`, no counter, before any resolution). Every other event is an API event and goes through the engine
(`fstep`); none writes the history and none seeds.

Laws: `declare_once` (the amended seed law: exactly what a declaration does), `declare_acts` (its positive half: a new
set whose document passes the lock-out check does act), `declare_first_boot` (on an empty store a declaration is the
engine's `seed`, so `seed_only_when_empty` keeps its first-boot content), `replay_changes_nothing` (any earlier
declaration, replayed after any run under ANY resolution), `declared_inv` and `declare_no_lockout` (the engine's laws,
the lock-out check included, hold over runs with declarations), `api_keeps_history` (TRUE BY CONSTRUCTION: a World
item). Controls: `old_declaration_restores` (`once` dropped: a removed owner comes back), `restart_keeps_api_edit`
(`once` dropped: a restart overwrites the owners' API edit), `recreated_account_acts` (`byAddr` dropped, the history
keyed by resolved ids: a removed owner's re-created account makes an old declaration act), `removed_confirmation_counts`
(`drop` dropped: a removed owner's approval completes a change after the new set is in force), `absent_owner_refused`
(the lock-out clause: a set whose owner is not present is refused and writes no history).

The resolve's create of a new owner's `user` is judged by the identity module's own platform
table of `user`, never by the live one the departing owner can edit (`Judge`: the shipped document and what admits a
create; `DEng.shipped`). A declaration carries `N`, the addresses whose user the resolve CREATES (none when every
address already has a user): the create is judged only when `N` is not empty, as in the Go (an existing user is no
create). Laws: `shipped_judge_ignores_state` (a definition fact: under z0 the judging document is the shipped one),
`handover_ignores_edits` (the real content: whether a declaration is accepted depends on the history and the
population only, never on the head or the pending change, so no API edit can block it). Controls: `live_table_blocks`
(`shipped` dropped: one API edit of the live table refuses the hand-over, and the judged document then depends on the
state), `shipped_denial_refuses` (the live table admits, the shipped one denies: refused, so the judge is not "either
table"), `closed_table_existing_user` (a closed shipped table refuses a create and accepts a hand-over to an existing
user). `declare_acts` and `declare_first_boot` gain the hypothesis that nothing is created or the shipped table admits
the create. The live table stays and the new owner repairs it (recovery by control of the deploy).

The world the Go must make true (each a test):
D1. `z0_owner.owners` holds the DECLARED address set in ONE form (each address normalized as identity compares it,
    sorted, no duplicate) under a UNIQUE index, never the resolved ids; the start inserts with `ON CONFLICT (owners)
    DO NOTHING` and acts only when it inserted: the model's set equality is list equality. Tests: a restart with the
    same owners in another order or case writes nothing; a removed owner's account deleted and re-created, then an
    old replica's start with that owner, writes nothing. The normalization is part of the stored form (a change of it
    would arm every old set again): a test pins the stored form of a mixed-case address.
D2. Control reads history first. For a new set, business finds or creates the people and commits.
    Hold their rows FOR UPDATE in id order on business at READ COMMITTED, with an idle limit above the
    start budget. Refuse a disabled account, a non-person or an unverified account with any credential.
    Control declares at SERIALIZABLE, inserting z0_owner first, with the versions and lock-out check.
    Ask again on the held connection just before control commits. On loss roll back and retry from history,
    likewise on 40001. Release the locks after commit. If the held connection dies after the second
    check but before control commits, a credential added in that interval goes unseen.
    Race two starts and require one row and one set of versions.
    A refusal leaves no new z0_owner row. It may leave an unverified person without credentials.
    Test a recreated account with a password even if an earlier declaration named the same address.
D3. A set in the history writes nothing at all: no version, no event, no user (no resolution runs); the head, the
    pending change, the decisions stay (`declare_once`, `s' = s`). An old replica's start logs a warning only. Test:
    restarts before and after the owner verifies; then an old replica with the removed owner (no write, no user, the
    new owners keep management).
D4. A declaration that acts CANCELS every open `approval_request` in one statement (`ApprovalRequest.declare_voids_requests`): no approval given under the old owners counts again. Versions are
    immutable records (`Decisions.immutable_resource_constant`), so there is no draft to discard. Test: owner A
    approves a request to activate a version; the deploy declares B; the request is cancelled and its run refused. The
    old residual (`retired_approval_survives`) is closed: a request binds the parent's revision, which every activation
    bumps (`ApprovalRequest.retired_approval_refused`).
D5. The tables a declaration puts in force pass the same lock-out check an activation runs, counted by kind over the
    principals present AFTER the resolution: a user the start created (unverified, no credential) counts as a person
    (`declare_no_lockout`; `absent_owner_refused` is the model's refusal of an owner not present). A failure refuses
    the start; the check is never skipped, and a first boot of a new address passes it.
D6. Nothing but the start writes `z0_owner` or seeds: it is no declared resource, no route, Hook, Do or grant writes
    it, and `Init`, `Force`, `SeedVersion`, `policy force-activate`, `settings force` are gone (`api_keeps_history`;
    `.api (.seed _)` is refused). Test: no resource answers for `z0_owner`; the deleted commands are absent.
D7. A replay keeps the owners' API edits in force (`restart_keeps_api_edit`). Test: the owner activates a version
    through the API; a restart with the same owners leaves it in force.
D8. The hand-over (`declare_acts`): a new set puts in force, at its commit, new versions of the seven tables naming
    the owners (`decision_approval` is the app's declaration, not core's, so core's are decision,
    decision_version and the five flow resources), and only those; the old owner keeps the account and loses
    management at the commit. Tests: `Z0_OWNER=bob@` after ann: the seven tables name Bob; Ann's management write is 403 and her account works;
    Bob verifies and manages.
D9. A hand-over keeps the other tables in force. See `FirstRules.handover_moves_core_only` and
    `nothing_moves`. Test with an edited table and a deliberately closed resource. The platform supplies the
    first tables of its own resources only. Check the draft, activation, Needs, pointer, retirement and outbox
    in the same transaction. A failed activation must leave no version or history entry.
D10. Identity supplies `userTable()` through its seed and platform Rules. Only the trusted identity resolver
    creates an owner account here. Check the handler and the identity-writes-user row, reject a substitute
    resolver, and try a live deny and an application table. Neither changes the declaration. An ordinary sign-up
    still sees the live deny. With the platform row closed, refuse a create but accept an existing account.
    Read history first. A repeated declaration needs no lookup. On a fresh set commit the people on
    business, hold and ask twice as in D2 (`Hold.checked_twice`). The editable table here is the head.

Every table put in force by the declaration uses a draft and its activation, each on a fresh SeedDirect handle
    (a handle writes a record once). The declaration alone marks them as core's step (`model.WithStep` and the
    declaration's request as the outer one); no app path, Hook, Do or grant makes the mark (`IsStep` is the one reader,
    as for a queued step). The version Hook's check runs on them (warnings are stamped as on an API save), the Needs run
    inside the activation (D5's lock-out check), and the queued retire and pointer steps run; a seed whose Need is unmet
    is refused with the whole start. Their outbox events are the API's list (create and activate of the version,
    the retire and the pointer patches), none written by hand. `Spec.Check` is not unchanged for a step: it takes the
    request and skips the flow-reference resolution (`resolveFlowRefs`) for a step (test `TestSeedNamesNoFlow`, red
    without the skip). Tests: a seed that warns carries `warnings`; a seed that
    leaves a Need unmet is refused at its activation and writes no control row; the seed's events equal an API activation's;
    no exported path reaches `SeedDirect` or the step key.
A set in history never resolves, even after a change of judge (`replay_changes_nothing`).
Test a live allow against a shipped deny and a live deny against a shipped allow.
The model omits version events, the settings pin, init --owner and the actor-id owner.

### Through v0.10 only

The application supplied WithSeed tables. Only a first install seeded them. A hand-over left them
and API tables alone. The application's WithSeed table of user judged a create. Without that table
only an existing account could receive the hand-over. -/

/-- The declaration's variants, each dropped by a control: `once` (a set in the history changes nothing), `drop` (a
declaration that acts drops the pending change), `byAddr` (the history is keyed by the declared addresses, not by the
resolved ids), `shipped` (the resolve's create is judged by the platform's table, never the live one). z0:
all on. -/
structure DEng where
  once : Bool
  drop : Bool
  byAddr : Bool
  shipped : Bool

def dz0 : DEng := ⟨true, true, true, true⟩

/-- What judges the resolve's create of a new owner's user: `ship` is the platform's table of `user` (through v0.10 the application's `WithSeed` table)
(a constant of the build; any document), `adm D N` says whether the document `D` admits the creates of the addresses
`N` (any function; the Go reads the table's rows and its record-field denies, by address). -/
structure Judge where
  ship : Doc
  adm : Doc → List Nat → Bool

/-- The key a declaration of the addresses `A` resolved to the ids `I` is recorded and compared under. -/
def DEng.key (g : DEng) (A I : List Nat) : List Nat := if g.byAddr then A else I

/-- The engine's state and the history: every owner set declared, in order (the `z0_owner` rows). -/
structure DS where
  fs : FS
  hist : List (List Nat)

/-- The document the create is judged by. Under `shipped` (z0) it is the shipped table whatever the history; without it
the live `user` table, the head, which an API event may have set (before any head exists the seed is in force, so the
live table is the shipped one). -/
def DEng.judged (g : DEng) (jd : Judge) (s : DS) : Doc := if g.shipped then jd.ship else s.fs.head.getD jd.ship

def dsE (pop : Pop) : DS := ⟨fsE pop, []⟩

inductive DEv
  /-- The start's declaration of the address set `A`, which the start resolves to the ids `I`, creating the users of
  the addresses `N` (none when each address already has a user; any list). -/
  | declare (A I N : List Nat)
  /-- An API event: a proposal, a decision, a withdrawal. A `seed` is refused: only the start seeds. -/
  | api (e : FEv)

/-- One event. `seedFor` is any function: the document naming the owners' ids. A declaration whose key is in the
history (under `once`) answers the state unchanged, before any resolution; otherwise it is refused when it creates
users (`N` not empty) that `g.judged` (the shipped table under z0) does not allow, or the document fails the lock-out
check, and else puts the document in force, drops the pending change (under `drop`) and appends the key. -/
def dstep (g : DEng) (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (s : DS) : DEv → Option DS
  | .declare A I N =>
    if g.once && decide (g.key A I ∈ s.hist) then some s
    else if (N = [] ∨ jd.adm (g.judged jd s) N = true) ∧ (seedFor I).mr.sat fz0 s.fs.pop = true then
      some ⟨{ s.fs with head := some (seedFor I), pend := if g.drop then none else s.fs.pend }, s.hist ++ [g.key A I]⟩
    else none
  | .api e => match e with
    | .seed _ => none
    | e => (fstep fz0 own s.fs e).map fun f => ⟨f, s.hist⟩

def drun (g : DEng) (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) : DS → List DEv → Option DS
  | s, [] => some s
  | s, e :: es => (dstep g own seedFor jd s e).bind fun s' => drun g own seedFor jd s' es

def DInv (pop : Pop) (s : DS) : Prop := FInv pop s.fs ∧ s.hist.Nodup

theorem dstep_inv {pop : Pop} {own : Module → Move → FS → Bool} {seedFor : List Nat → Doc} {jd : Judge} {s s' : DS} {e : DEv}
    (h : DInv pop s) (hs : dstep dz0 own seedFor jd s e = some s') :
    DInv pop s' ∧ (∀ T ∈ s.hist, T ∈ s'.hist) ∧ ∀ A I N, e = .declare A I N → A ∈ s'.hist := by
  obtain ⟨hf, hn⟩ := h
  cases e with
  | declare A I N =>
    simp only [dstep, dz0, DEng.key, Bool.true_and, decide_eq_true_eq, ite_true] at hs
    split_ifs at hs with h1 h2
    · cases hs; exact ⟨⟨hf, hn⟩, fun _ h => h, fun A' I' N' hS => by cases hS; exact h1⟩
    · cases hs
      obtain ⟨hpop, hd, ha, -, -, -⟩ := hf
      refine ⟨⟨⟨hpop, hd, ha, fun D hD => ?_, fun _ => rfl, fun _ _ _ hc => by simp at hc⟩, ?_⟩,
        fun T hT => List.mem_append_left _ hT, fun A' I' N' hS => by cases hS; simp⟩
      · simp only [Option.some.injEq] at hD; subst hD; rw [← hpop]; exact h2.2
      · exact List.nodup_append.2 ⟨hn, List.nodup_singleton _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun he => h1 (he ▸ ha)⟩
  | api e =>
    cases e with
    | seed D => simp [dstep] at hs
    | propose m p r mt =>
      simp only [dstep, Option.map_eq_some_iff] at hs; obtain ⟨f, hf', rfl⟩ := hs
      exact ⟨⟨finv_step hf hf', hn⟩, fun _ h => h, fun _ _ _ h => by cases h⟩
    | dec d =>
      simp only [dstep, Option.map_eq_some_iff] at hs; obtain ⟨f, hf', rfl⟩ := hs
      exact ⟨⟨finv_step hf hf', hn⟩, fun _ h => h, fun _ _ _ h => by cases h⟩
    | withdraw p =>
      simp only [dstep, Option.map_eq_some_iff] at hs; obtain ⟨f, hf', rfl⟩ := hs
      exact ⟨⟨finv_step hf hf', hn⟩, fun _ h => h, fun _ _ _ h => by cases h⟩

theorem drun_inv {pop : Pop} {own : Module → Move → FS → Bool} {seedFor : List Nat → Doc} {jd : Judge} :
    ∀ (es : List DEv) (s s' : DS), DInv pop s → drun dz0 own seedFor jd s es = some s' →
      DInv pop s' ∧ (∀ T ∈ s.hist, T ∈ s'.hist) ∧ ∀ A I N, DEv.declare A I N ∈ es → A ∈ s'.hist := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact ⟨h, fun _ h => h, by simp⟩
  | cons e es ih =>
    intro s s' h hr
    simp only [drun] at hr
    cases hs : dstep dz0 own seedFor jd s e with
    | none => simp [hs] at hr
    | some s1 =>
      simp only [hs, Option.bind_some] at hr
      obtain ⟨h1, hp1, hd1⟩ := dstep_inv h hs
      obtain ⟨h2, hp2, hd2⟩ := ih s1 s' h1 hr
      refine ⟨h2, fun T hT => hp2 T (hp1 T hT), fun A I N hS => ?_⟩
      rcases List.mem_cons.1 hS with hS | hS
      · exact hp2 A (hd1 A I N hS.symm)
      · exact hd2 A I N hS

/-- Rule (AMENDS `seed_only_when_empty`): "a declared owner set acts once". A declaration z0 accepts either found its
address set in the history and changed nothing, whatever the ids, or found it absent and then wrote exactly this:
the document naming the resolved ids as the head, no pending change, the ADDRESS set appended to the history; the
population, the decisions and the completed changes stay. -/
theorem declare_once (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (s s' : DS) (A I N : List Nat)
    (h : dstep dz0 own seedFor jd s (.declare A I N) = some s') :
    (A ∈ s.hist ∧ s' = s) ∨
      (A ∉ s.hist ∧ s'.hist = s.hist ++ [A] ∧ s'.fs = { s.fs with head := some (seedFor I), pend := none }) := by
  simp only [dstep, dz0, DEng.key, Bool.true_and, decide_eq_true_eq, ite_true] at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr ⟨h1, rfl, rfl⟩

/-- Rule: "a new owner set takes over" (the positive half of `declare_once`). A declaration of an address set not
in the history, that creates no user or whose creates the shipped table admits (`handover_ignores_edits` adds why the
live table never enters) and whose document passes the lock-out check over the principals present, IS accepted: the
document naming the resolved ids is in force, no change is pending, the address set is appended. With a closed shipped
table the hypothesis is `N = []`: a hand-over to existing users. -/
theorem declare_acts (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (s : DS) (A I N : List Nat)
    (hA : A ∉ s.hist) (hj : N = [] ∨ jd.adm jd.ship N = true) (hs : (seedFor I).mr.sat fz0 s.fs.pop = true) :
    dstep dz0 own seedFor jd s (.declare A I N) =
      some ⟨{ s.fs with head := some (seedFor I), pend := none }, s.hist ++ [A]⟩ := by
  simp [dstep, dz0, DEng.key, DEng.judged, hA, hj, hs]

/-- Bridge to `seed_only_when_empty`: on an empty store a declaration is exactly the engine's `seed` of the document
naming the resolved ids, with the address set as the first history row. So the old law's content (the first head is
written only on an empty head, and only when it passes the lock-out check) holds at z0's first boot when the start
creates no user or the shipped table admits the creates. -/
theorem declare_first_boot (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (pop : Pop)
    (A I N : List Nat) (hj : N = [] ∨ jd.adm jd.ship N = true) :
    dstep dz0 own seedFor jd (dsE pop) (.declare A I N) =
      (fstep fz0 own (fsE pop) (.seed (seedFor I))).map fun f => ⟨f, [A]⟩ := by
  by_cases h : (seedFor I).mr.sat fz0 pop = true <;> simp [dstep, dz0, DEng.key, DEng.judged, dsE, fsE, fstep, fz0, hj, h]

/-- Rule: "a redeploy that hands back to a past owner is ignored; a restart changes nothing". After ANY run z0
accepts from an empty store, replaying ANY declaration of that run, its addresses resolved to ANY ids (an account
deleted and re-created), answers the state unchanged: no head, no pending change, no history written. -/
theorem replay_changes_nothing (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (pop : Pop)
    (es : List DEv) (s : DS) (h : drun dz0 own seedFor jd (dsE pop) es = some s) (A I N : List Nat)
    (hS : DEv.declare A I N ∈ es) (I' N' : List Nat) : dstep dz0 own seedFor jd s (.declare A I' N') = some s := by
  have hm := (drun_inv es _ s ⟨finv_fsE pop, List.nodup_nil⟩ h).2.2 A I N hS
  simp [dstep, dz0, DEng.key, hm]

/-- The engine's laws hold over runs with declarations: every accepted decision satisfies `DecOk`
(`floor_in_shared_check`), every completed change `AppOk` (`judged_by_predecessor`), every head passes the lock-out
check; and the history has no set twice (the UNIQUE index). -/
theorem declared_inv (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (pop : Pop) (es : List DEv)
    (s : DS) (h : drun dz0 own seedFor jd (dsE pop) es = some s) : FInv pop s.fs ∧ s.hist.Nodup :=
  (drun_inv es _ s ⟨finv_fsE pop, List.nodup_nil⟩ h).1

/-- Rule: "the head a declaration writes passes the lock-out check" (`no_lockout_at_activate` over runs with
declarations): in every run z0 accepts, the document in force, declared or activated, passes it. -/
theorem declare_no_lockout (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (pop : Pop) (es : List DEv)
    (s : DS) (h : drun dz0 own seedFor jd (dsE pop) es = some s) (D : Doc) (hD : s.fs.head = some D) :
    D.mr.sat fz0 pop = true :=
  (declared_inv own seedFor jd pop es s h).1.2.2.2.1 D hD

/-- Rule: "no API event changes the history". TRUE BY CONSTRUCTION: an API event is an engine event and the engine has
no history; what it pins is World item D6 (only the start writes `z0_owner`, nothing but the start seeds). -/
theorem api_keeps_history (g : DEng) (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (s s' : DS)
    (e : FEv) (h : dstep g own seedFor jd s (.api e) = some s') : s'.hist = s.hist ∧ ∀ D, e ≠ .seed D := by
  cases e with
  | seed D => simp [dstep] at h
  | propose m p r mt =>
    simp only [dstep, Option.map_eq_some_iff] at h; obtain ⟨f, -, rfl⟩ := h; exact ⟨rfl, fun _ h => by cases h⟩
  | dec d =>
    simp only [dstep, Option.map_eq_some_iff] at h; obtain ⟨f, -, rfl⟩ := h; exact ⟨rfl, fun _ h => by cases h⟩
  | withdraw p =>
    simp only [dstep, Option.map_eq_some_iff] at h; obtain ⟨f, -, rfl⟩ := h; exact ⟨rfl, fun _ h => by cases h⟩

/-- The document naming the owner set `S`: row 0 on, policy-admin with `widen` `w`, `meta` 1, no separation, only the
actors of `S` decide. -/
def ownedBy (w : Nat) (S : List Nat) : Doc := ⟨[true], { admin w 1 false with who := some S }⟩

/-- A judge that admits every create (the controls below that are not about the create). -/
def jall : Judge := ⟨ownedBy 1 [], fun _ _ => true⟩

/-- The projection of identity's user table on an owner create by its own handler.
Row zero is identity-writes-user. The caller fixes the handler before applying this judge. -/
def platformUser : Judge := ⟨ownedBy 1 [], fun d _ => d.rows == [true]⟩

def twoP : Pop := [(pa 1, .person), (pa 2, .person)]

/-- Control (`once` dropped): "an old declaration restores a removed owner". Ana (1) is declared, then Bob (2): Ana
no longer decides. Replaying Ana's declaration (an old replica, or a hand-back by deploy): z0 changes nothing, Bob
keeps management and the history stays `[[1], [2]]`; without `once` Ana decides again. -/
theorem old_declaration_restores :
    (drun dz0 allOwn (ownedBy 1) jall (dsE twoP) [.declare [1] [1] [], .declare [2] [2] []]).map
      (fun s => s.fs.head.map (·.mr.allows 1)) = some (some false) ∧
    (drun dz0 allOwn (ownedBy 1) jall (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [], .declare [1] [1] []]).map
      (fun s => (s.fs.head.map (·.mr.allows 1), s.fs.head.map (·.mr.allows 2), s.hist)) =
      some (some false, some true, [[1], [2]]) ∧
    (drun { dz0 with once := false } allOwn (ownedBy 1) jall (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [], .declare [1] [1] []]).map
      (fun s => (s.fs.head.map (·.mr.allows 1), s.fs.head.map (·.mr.allows 2))) = some (some true, some false) := by
  decide

/-- Control (`once` dropped): "a restart overwrites the owners' API edit". Ana is declared, turns row 0 off through
the API (a widening she approves), and the start runs again with Ana: z0 keeps her edit; without `once` the
declaration puts row 0 back on. -/
theorem restart_keeps_api_edit :
    (drun dz0 allOwn (ownedBy 1) jall (dsE twoP) [.declare [1] [1] [], .api (.propose .policy (pa 1) [false] none),
      .api (.dec (dP .policy .approve 1)), .declare [1] [1] []]).map
      (fun s => s.fs.head.map (·.rows)) = some (some [false]) ∧
    (drun { dz0 with once := false } allOwn (ownedBy 1) jall (dsE twoP) [.declare [1] [1] [],
      .api (.propose .policy (pa 1) [false] none), .api (.dec (dP .policy .approve 1)), .declare [1] [1] []]).map
      (fun s => s.fs.head.map (·.rows)) = some (some [true]) := by
  decide

/-- Control (`byAddr` dropped, the history keyed by the resolved ids): "a re-created account makes an old declaration
act". Ana's address 10 resolves to id 1, Bob's address 20 to id 2; Ana's account is deleted and re-created (id 3),
and an old replica declares 10 again. z0 finds 10 in the history and changes nothing: Bob keeps management, the
re-created account has none, the history is `[[10], [20]]`. Keyed by ids, `[3]` is new: the old declaration acts and
gives management to the re-created account. (The other controls declare actor ids, so address and id agree.) -/
theorem recreated_account_acts :
    (drun dz0 allOwn (ownedBy 1) jall (dsE threeP) [.declare [10] [1] [], .declare [20] [2] [], .declare [10] [3] []]).map
      (fun s => (s.fs.head.map (·.mr.allows 3), s.fs.head.map (·.mr.allows 2), s.hist)) =
      some (some false, some true, [[10], [20]]) ∧
    (drun { dz0 with byAddr := false } allOwn (ownedBy 1) jall (dsE threeP)
      [.declare [10] [1] [], .declare [20] [2] [], .declare [10] [3] []]).map
      (fun s => (s.fs.head.map (·.mr.allows 3), s.fs.head.map (·.mr.allows 2), s.hist)) =
      some (some true, some false, [[1], [2], [3]]) := by
  decide

/-- Control (`drop` dropped): "a removed owner's approval counts after the new set". Owners 1 and 2, two approvals
for a widening: 1 writes one and approves it; the deploy declares 2 and 3; 2 approves. z0 dropped the change at the
declaration, so 2's approval is refused; without `drop` the change completes on 1's approval, with 1 no longer an
owner. -/
theorem removed_confirmation_counts :
    (drun dz0 allOwn (ownedBy 2) jall (dsE threeP) [.declare [1, 2] [1, 2] [], .api (.propose .policy (pa 1) [false] none),
      .api (.dec (dP .policy .approve 1)), .declare [2, 3] [2, 3] []]).map (fun s => s.fs.pend.isNone) = some true ∧
    drun dz0 allOwn (ownedBy 2) jall (dsE threeP) [.declare [1, 2] [1, 2] [], .api (.propose .policy (pa 1) [false] none),
      .api (.dec (dP .policy .approve 1)), .declare [2, 3] [2, 3] [], .api (.dec (dP .policy .approve 2))] = none ∧
    (drun { dz0 with drop := false } allOwn (ownedBy 2) jall (dsE threeP) [.declare [1, 2] [1, 2] [],
      .api (.propose .policy (pa 1) [false] none), .api (.dec (dP .policy .approve 1)), .declare [2, 3] [2, 3] [],
      .api (.dec (dP .policy .approve 2))]).map
      (fun s => (s.fs.head.map (·.rows), s.fs.head.map (·.mr.allows 1),
        s.fs.applied.map fun x => x.2.conf.map (·.1.actor))) = some (some [false], some false, [[1, 2]]) := by
  decide

/-- Control of the lock-out clause: a set naming owner 5, who is not present, gives a document no one present
can confirm under: z0 refuses the declaration, so no history row is written (the same set naming a present owner is
accepted). In the Go the start creates the user BEFORE the check, so a new address is present. -/
theorem absent_owner_refused :
    dstep dz0 allOwn (ownedBy 1) jall (dsE twoP) (.declare [5] [5] []) = none ∧
    ((dstep dz0 allOwn (ownedBy 1) jall (dsE twoP) (.declare [5] [1] [])).map (·.hist)) = some [[5]] := by
  decide

/-- A DEFINITION FACT, not a law about the engine: under z0 the document the create is judged by is `jd.ship`, whatever
the state. Its content is carried by `handover_ignores_edits` (what depends on it) and the control `live_table_blocks`
(without `shipped` the judged document does depend on the state). -/
theorem shipped_judge_ignores_state (jd : Judge) (s s' : DS) : dz0.judged jd s = dz0.judged jd s' := by
  simp [DEng.judged, dz0]

/-- Rule: "a hand-over is judged by the shipped table, never the live one; no API edit can block it". Whether
z0 accepts a declaration depends on the history and on who is present, and on nothing else of the state: two states
with the same history and population, whatever their heads (any document an owner activated) and pending changes,
accept or refuse the same declaration. So the departing owner's edit of the live `user` table cannot change the answer.
Its hypotheses do not mention the head or the pending change, and the control `live_table_blocks` falsifies it
(`shipped` dropped, same history and population, different heads, different answers). -/
theorem handover_ignores_edits (own : Module → Move → FS → Bool) (seedFor : List Nat → Doc) (jd : Judge) (s s' : DS)
    (hh : s.hist = s'.hist) (hp : s.fs.pop = s'.fs.pop) (A I N : List Nat) :
    (dstep dz0 own seedFor jd s (.declare A I N)).isSome = (dstep dz0 own seedFor jd s' (.declare A I N)).isSome := by
  simp only [dstep, dz0, DEng.key, DEng.judged, hh, hp, Bool.true_and, ite_true, decide_eq_true_eq]
  split_ifs <;> simp

/-- The control's judge: the shipped table has row 0 on, and a document admits the creates when its row 0 is on. -/
def jrow : Judge := ⟨ownedBy 1 [1], fun D _ => D.rows == [true]⟩

/-- Control (`shipped` dropped): "the live table blocks the hand-over". Ana (1) is declared, then edits the live table
through the API (she approves turning row 0 off, so the live `user` table no longer admits the create; the model's
live table is the head). The deploy declares Bob (2), creating his user. Both variants accept the edit prefix
(so the refusal below comes from the declaration) and, before the edit, Bob's hand-over. After the edit z0, judging by
the shipped table, accepts it and Ann loses management; judged by the live table it is refused and the departing owner
keeps management (Ana decides, Bob does not). Last, the judged document of the live variant depends on the state (the
head), the one of z0 does not (`shipped_judge_ignores_state`). -/
theorem live_table_blocks :
    let edit : List DEv := [.declare [1] [1] [], .api (.propose .policy (pa 1) [false] none),
      .api (.dec (dP .policy .approve 1))]
    let live : DEng := { dz0 with shipped := false }
    ((drun dz0 allOwn (ownedBy 1) jrow (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [2]]).isSome = true ∧
     (drun live allOwn (ownedBy 1) jrow (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [2]]).isSome = true) ∧
    (drun live allOwn (ownedBy 1) jrow (dsE twoP) edit).map
      (fun s => (s.fs.head.map (·.rows), s.fs.head.map (·.mr.allows 1), s.fs.head.map (·.mr.allows 2))) =
      some (some [false], some true, some false) ∧
    (drun dz0 allOwn (ownedBy 1) jrow (dsE twoP) (edit ++ [.declare [2] [2] [2]])).map
      (fun s => (s.fs.head.map (·.mr.allows 2), s.fs.head.map (·.mr.allows 1))) = some (some true, some false) ∧
    drun live allOwn (ownedBy 1) jrow (dsE twoP) (edit ++ [.declare [2] [2] [2]]) = none ∧
    (live.judged jrow (dsE twoP)).rows = [true] ∧
    (live.judged jrow ⟨{ fsE twoP with head := some ⟨[false], (ownedBy 1 [1]).mr⟩ }, []⟩).rows = [false] := by
  decide

/-- Control (the judge reads the shipped table ONLY, not "either table"): the shipped table denies the create while
the live one, the head Ana declared, admits it. A declaration that creates Bob's user is refused under z0 (no history
row), and accepted when judged by the live table; one that creates nothing is accepted whatever the shipped table says.
The reverse direction of `live_table_blocks`. -/
theorem shipped_denial_refuses :
    let jrev : Judge := ⟨{ ownedBy 1 [1] with rows := [false] }, fun D _ => D.rows == [true]⟩
    let live : DEng := { dz0 with shipped := false }
    drun dz0 allOwn (ownedBy 1) jrev (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [2]] = none ∧
    (drun live allOwn (ownedBy 1) jrev (dsE twoP) [.declare [1] [1] [], .declare [2] [2] [2]]).isSome = true ∧
    (drun dz0 allOwn (ownedBy 1) jrev (dsE twoP) [.declare [1] [1] [], .declare [2] [2] []]).map (·.hist) =
      some [[1], [2]] := by
  decide

/-- Control (the create is judged only when the resolve creates a user): a shipped table that admits nothing
refuses a hand-over that creates Bob's user (`N = [5]`, a new address) and accepts one to a user who already exists
(`N = []`), also after a first declaration. Judged on every declaration (an earlier version) the existing-user
hand-over was refused too. -/
theorem closed_table_existing_user :
    let jnone : Judge := ⟨ownedBy 1 [1], fun _ _ => false⟩
    (dstep dz0 allOwn (ownedBy 1) jnone (dsE twoP) (.declare [1] [1] [])).isSome = true ∧
    (drun dz0 allOwn (ownedBy 1) jnone (dsE twoP) [.declare [1] [1] [], .declare [2] [2] []]).map (·.hist) =
      some [[1], [2]] ∧
    dstep dz0 allOwn (ownedBy 1) jnone (dsE twoP) (.declare [1] [1] [5]) = none := by
  decide

namespace Hold

/-- People by resolved id. The declaration's population is the one after resolution.
The business commit precedes both observations. A separate credential may commit
between them. A lost connection fails the second observation. -/
structure Account where
  person : Bool := true
  disabled : Bool := false
  verified : Bool := false
  credential : Bool := false
deriving DecidableEq

abbrev People := Nat → Option Account

def eligible (p : People) (i : Nat) : Bool :=
  (p i).any fun u => u.person && !u.disabled && (u.verified || !u.credential)

def findOrMake (p : People) (ids : List Nat) : People :=
  fun i => if i ∈ ids then some ((p i).getD {}) else p i

structure Outcome where
  people : People
  control : Option DS

/-- The two reads are on the held business transaction. The intervening
change models a separate commit, including after loss of the hold. -/
def bootstrap (again : Bool) (s : DS) (addresses : List Nat) (resolve : Nat → Nat)
    (p : People)
    (between : People → People) (alive : Bool) (judge := platformUser) : Outcome :=
  if addresses ∈ s.hist then ⟨p, some s⟩ else
  let ids := addresses.map resolve
  let made := addresses.filter fun a => (p (resolve a)).isNone
  if !made.isEmpty && !judge.adm judge.ship made then ⟨p, none⟩ else
  let held := findOrMake p ids
  if !ids.all (eligible held) then ⟨held, none⟩ else
  let declaration := dstep dz0 allOwn (ownedBy 1) judge s (.declare addresses ids made)
  let now := between held
  ⟨now, if again && !(alive && ids.all (eligible now)) then none else declaration⟩

/-- TRUE BY CONSTRUCTION in bootstrap. The second check observes the connection only at that instant. -/
theorem checked_twice (s : DS) (a : List Nat) (resolve : Nat → Nat) (p : People) (between : People → People)
    (alive : Bool) (fresh : a ∉ s.hist)
    (ok : (bootstrap true s a resolve p between alive).control.isSome = true) :
    let ids := a.map resolve
    alive = true ∧ ids.all (eligible (findOrMake p ids)) = true ∧
      ids.all (eligible (between (findOrMake p ids))) = true := by
  simp only [bootstrap, fresh, ite_false] at ok
  split_ifs at ok <;> simp_all

def addCredential (p : People) : People :=
  Function.update p 1 ((p 1).map fun u => { u with credential := true })

/-- The shipped judge sees the new address, the hold sees the resolved id.
An existing person calls for no create. -/
theorem judged_address :
    let attempt := fun p allowed => bootstrap true (dsE twoP) [9] (fun _ => 1)
      p id true { platformUser with adm := fun _ made => made == [allowed] }
    (attempt (fun _ => none) 9).control.map (·.hist) = some [[9]] ∧
    (attempt (fun _ => none) 9).people 1 = some {} ∧
    (attempt (fun _ => none) 1).control.isSome = false ∧
    (attempt (fun _ => none) 1).people 1 = none ∧
    (attempt (fun _ => some {}) 1).control.isSome = true := by decide

theorem intervening_credential :
    let attempt := fun again change alive =>
      bootstrap again (dsE twoP) [9] (fun _ => 1) (fun _ => none) change alive
    (attempt true id true).control.map (·.hist) = some [[9]] ∧
    (attempt true id false).control.isSome = false ∧
    (bootstrap true (dsE twoP) [9] (fun _ => 1) (fun _ => some { disabled := true }) id true).control.isSome = false ∧
    (bootstrap true (dsE twoP) [9] (fun _ => 1) (fun _ => some { person := false }) id true).control.isSome = false ∧
    (bootstrap true (dsE twoP) [9] (fun _ => 1) (fun _ => some { credential := true }) id true).control.isSome = false ∧
    (bootstrap true (dsE twoP) [9] (fun _ => 1)
      (fun _ => some { verified := true, credential := true }) id true).control.map (·.hist) = some [[9]] ∧
    (attempt true id false).people 1 = some {} ∧
    (attempt true addCredential true).people 1 = some { credential := true } ∧
    (attempt true addCredential true).control.isSome = false ∧
    (attempt false addCredential true).control.map (·.hist) = some [[9]] ∧
    (bootstrap true { dsE twoP with hist := [[9]] } [9] (fun _ => 1) (fun _ => none)
      addCredential false).people 1 = none := by decide

end Hold

end Z0laws.Kinds

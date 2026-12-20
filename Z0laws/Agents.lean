import Z0laws.Flow

/-!
# Agents: external effects, approve-once, budget and suspend

The rules: every external effect of an AI agent (a mail, a payment) needs its person's
approve-once, even under a period grant; people and agents meet the same preview and the same three answers (approve
once, approve for a period, decline); an agent has an action budget and a suspend that refuses its next command. The
Earlier statements reused (not their machinery; their files `Spec/*.lean` are no
longer in the build): `agent_external_needs_person_once` (`Spec/AccessGuard.lean`), `once_consumed`, `once_binds_preview`
(`Spec/AccessOnce.lean`), `agent_budget_bounds_actions`, `suspend_is_immediate` (`Spec/AccessAgent.lean`).

Model.
* Approve-once (`OS`). A command is a control (resource, control), a record and the digest of its input. An
  approve-once (`Once`) is given by a principal of some kind for one command at one version of its record. An
  execution (`Ex`) is made with a token of some kind, says whether a live period grant allows the command (the
  `Grants` decision, a `Bool`) and may present an approve-once. `ostep` runs it, in one SERIALIZABLE transaction: with
  an approve-once, only if it is unused, given by a person, for exactly this command and the record's version now (it
  is then used); without, only under the period grant and, for an AGENT's command of a control the catalogue marks
  high-impact (`Flow.Catalogue`, `hi`), never. An execution that writes its record bumps its version and is logged with the version
  it ran at; an `edit` of a record bumps its version. `OEng` names the four checks the controls drop.
* Budget and suspend (`AS`): `Flow`'s model of a row read `FOR SHARE` (`Flow.VS`, `Flow.vstep true`), read for the
  agent's row instead of the version's: each agent command is a transaction that reads the agent row (`read r`) and
  commits (`commit r`); `suspend` updates the row (it waits while a command holds the share lock); `activate` is the
  resume. The row also holds the budget: a commit commits only if the command read the agent active (Flow's rule) AND
  the budget is positive at the commit (`UPDATE ... SET budget = budget - 1 WHERE budget > 0`), and then spends one;
  a refused commit releases the lock. `refill q` sets the budget to `q` (a new period). `atCommit` is false in the
  control: the budget is the one the command saw when it read.

Laws.
* `agent_effects_need_person_once`: in every run z0 accepts, every logged execution by an agent of a high-impact
  control, period grant or not, presented an approve-once given by a PERSON for exactly its command (control, record,
  input digest) and the version it ran at.
* `once_consumed`: the approve-onces used by the log are pairwise distinct, and a used one authorizes no further
  execution.
* `once_binds_preview`: every execution that presented an approve-once ran exactly the command and version it was
  given for.
* `agent_budget_bounds_actions`: from a refill to `q`, whatever the interleaving of reads, commits and suspends, at
  most `q` commands of the agent commit before the next refill.
* `suspend_is_immediate`: composed with `Flow.suspend_stops_steps`'s invariant: once a suspend has committed, no
  command of the agent commits until a resume, budget or not, whatever commands had read before it.
`agent_effects_need_person_once`, `agent_budget_bounds_actions` and `suspend_is_immediate` are laws of this model (a
catalogue flag `hi`, an agent row read `FOR SHARE`), which z0's Go does not have: in z0 each is the owner's rows (the
`needs-approval` deny row, a count row, a deny row on the agent's status), and each docstring names the law that holds
of the Go.
Non-vacuity: `once_witness` (Ana's agent pays with Ana's approve-once; Ana pays under her period grant; the agent
searches under the grant), `budget_witness` (two commands on a budget of two), `suspend_witness`.
Controls: `period_grant_pays` (no agent clause: the agent pays under the period grant), `once_reused_pays_twice`
(the used-mark alone dropped: a payment that references its record without writing it is paid twice with one once),
`once_after_edit_pays` (not bound: the record changed after the preview; and another input digest),
`agent_once_by_agent` (an approve-once given by an agent), `budget_read_at_start_overspends` (two commands that both
read a budget of one both commit); the lock's control is `Flow.stale_status_commits` (the same row read, a plain
SERIALIZABLE read lets a command that read `active` commit after the suspend).

What these laws do NOT say. Which controls are external: the catalogue `hi` is a parameter, set by the module that
declares the control (`Flow`). A service's high-impact commands: a flow's are `Flow`'s confirmations; a script key's
need only its grant (the rule names agents only): a kind is a claim about the token, not the hand, so a person who
mints a SERVICE key and hands it to their AI lets the AI pay with no approve-once (a world line: a key given to an AI
is minted as an agent key). That the approver of an approve-once is the agent's OWN person (any person's once is
accepted here) or holds the right (`Grants`; `Kinds.approve_needs_person` for the kind). That approve-once ids are unique (two onces with
one id: the law then names one of them). The preview's content beyond (command, record version), the decline and its
deadline, the "approve for a period" answer (a `Grants` child). How the budget is priced per command (one unit here),
a budget's floor below zero, who may refill or resume (a person: `Kinds`); that a suspend commits at all (a command
that keeps the share lock delays it).

The world the Go must make true: an agent's command of a control whose catalogue flag is high-impact is refused
without an approve-once, whatever its grants; an approve-once row holds the approver (a person), the command, the
SHA-256 of its input and the record's version, and is used in the command's transaction by `UPDATE ... SET used_at =
now() WHERE id = $1 AND used_at IS NULL` with the command, the digest and the version compared; every write of a
record bumps its version.

The budget and the suspend are DATA, not a mechanism of core or identity (count rows and a field; an
app writes them as an example), so no Go code carries the agent row, its `FOR SHARE` read or its budget `UPDATE`.
An app that builds them as data meets the laws when every agent command reads the agent row `FOR SHARE`
and spends its budget at commit by a conditional `UPDATE ... WHERE budget > 0` on that row (inside SERIALIZABLE, a
row lock on a known row; two such commands of one agent conflict and one retries on 40001 or 40P01), and a
suspend is an `UPDATE` of the agent row. The identity module's instance: an agent is a key (`kindAgent`, its `Via`
the key's id, `tokens.go`); its one suspend is the key's delete, and `Tokens.key_delete_kills` is the law that makes
it immediate (no token of the key verifies after the delete, whatever ran before); it has no budget.
-/

namespace Z0laws.Agents

open Kinds (Kind)

/-! ## Approve-once -/

/-- A command: a control (resource, control), the record, the digest of its input, whether it writes the record (a
mail or an outbound call that references a record writes none). -/
structure Cmd where
  ctl : Nat × Nat
  rid : Nat
  dig : Nat
  writes : Bool
deriving DecidableEq

/-- An approve-once: its id, the kind of its approver, the command and the record version it was given for. -/
structure Once where
  id : Nat
  by_ : Kind
  cmd : Cmd
  ver : Nat
deriving DecidableEq

/-- An execution: the kind of its token, its command, whether a period grant allows it now, its approve-once. -/
structure Ex where
  kind : Kind
  cmd : Cmd
  period : Bool
  ap : Option Nat
deriving DecidableEq

inductive OEv
  | exec (x : Ex)
  | edit (rid : Nat)

/-- The approve-onces used, the records' versions, the log of executions with the version each ran at. -/
structure OS where
  used : List Nat
  ver : Nat → Nat
  log : List (Ex × Nat)

def os0 : OS := ⟨[], fun _ => 0, []⟩

/-- The checks: an agent's high-impact command needs an approve-once; an approve-once is unused; it is bound to the
command and the version; its approver is a person. -/
structure OEng where
  agentClause : Bool
  checkUsed : Bool
  bind : Bool
  checkBy : Bool

def z0 : OEng := ⟨true, true, true, true⟩

def onceOk (g : OEng) (os : List Once) (s : OS) (x : Ex) (i : Nat) : Bool :=
  (!g.checkUsed || decide (i ∉ s.used)) &&
    os.any fun o => decide (o.id = i) && (!g.checkBy || decide (o.by_ = .person)) &&
      (!g.bind || decide (o.cmd = x.cmd ∧ o.ver = s.ver x.cmd.rid))

def oauth (g : OEng) (hi : Flow.Catalogue) (os : List Once) (s : OS) (x : Ex) : Bool :=
  match x.ap with
  | some i => onceOk g os s x i
  | none => x.period && !(g.agentClause && decide (x.kind = .agent) && hi x.cmd.ctl)

def bump (ver : Nat → Nat) (rid : Nat) : Nat → Nat := fun j => if j = rid then ver j + 1 else ver j

def ostep (g : OEng) (hi : Flow.Catalogue) (os : List Once) (s : OS) : OEv → Option OS
  | .exec x => if oauth g hi os s x then
      some ⟨s.used ++ x.ap.toList, if x.cmd.writes then bump s.ver x.cmd.rid else s.ver,
        s.log ++ [(x, s.ver x.cmd.rid)]⟩ else none
  | .edit rid => some { s with ver := bump s.ver rid }

def orun (g : OEng) (hi : Flow.Catalogue) (os : List Once) : OS → List OEv → Option OS
  | s, [] => some s
  | s, e :: es => (ostep g hi os s e).bind fun s' => orun g hi os s' es

/-- The approve-onces the log used. -/
def apsOf (log : List (Ex × Nat)) : List Nat := log.filterMap fun e => e.1.ap

/-- The invariant: the used list is the log's approve-onces, without repeats; each logged execution with an
approve-once ran its command at its version, given by a person; each without one ran under the period grant and was not
an agent's high-impact command. -/
structure OInv (hi : Flow.Catalogue) (os : List Once) (s : OS) : Prop where
  used : s.used = apsOf s.log
  nodup : s.used.Nodup
  bound : ∀ e ∈ s.log, ∀ i, e.1.ap = some i → ∃ o ∈ os, o.id = i ∧ o.by_ = .person ∧ o.cmd = e.1.cmd ∧ o.ver = e.2
  free : ∀ e ∈ s.log, e.1.ap = none → e.1.period = true ∧ ¬ (e.1.kind = .agent ∧ hi e.1.cmd.ctl = true)

theorem oinv_step {hi : Flow.Catalogue} {os : List Once} {s s' : OS} (h : OInv hi os s) (e : OEv)
    (hs : ostep z0 hi os s e = some s') : OInv hi os s' := by
  cases e with
  | edit rid => cases hs; exact ⟨h.used, h.nodup, h.bound, h.free⟩
  | exec x =>
    simp only [ostep] at hs
    by_cases ha : oauth z0 hi os s x = true
    swap
    · rw [if_neg ha] at hs; cases hs
    rw [if_pos ha] at hs; cases hs
    cases hx : x.ap with
    | none =>
      simp only [oauth, hx, z0, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at ha
      refine ⟨by simp [apsOf, h.used, hx], by simpa [hx] using h.nodup, fun e he i hi' => ?_, fun e he hn => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact h.bound e he i hi'
        · simp only [List.mem_singleton] at he; subst he; simp [hx] at hi'
      · rcases List.mem_append.1 he with he | he
        · exact h.free e he hn
        · simp only [List.mem_singleton] at he; subst he
          refine ⟨ha.1, fun ⟨hk, hh⟩ => ?_⟩
          have := ha.2; simp_all
    | some i =>
      simp only [oauth, hx, onceOk, z0, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true] at ha
      obtain ⟨hu, o, ho, ⟨hid, hby⟩, hc, hv⟩ := ha
      refine ⟨by simp [apsOf, h.used, hx], ?_, fun e he j hj => ?_, fun e he hn => ?_⟩
      · simp only [Option.toList_some]
        exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton i, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun hab => hu (hab ▸ ha)⟩
      · rcases List.mem_append.1 he with he | he
        · exact h.bound e he j hj
        · simp only [List.mem_singleton] at he; subst he
          simp only [hx, Option.some.injEq] at hj; subst hj
          exact ⟨o, ho, hid, hby, hc, hv⟩
      · rcases List.mem_append.1 he with he | he
        · exact h.free e he hn
        · simp only [List.mem_singleton] at he; subst he; simp [hx] at hn

theorem oinv_run {hi : Flow.Catalogue} {os : List Once} : ∀ (es : List OEv) (s s' : OS), OInv hi os s →
    orun z0 hi os s es = some s' → OInv hi os s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [orun] at hr
    cases hs : ostep z0 hi os s e with
    | none => simp [hs] at hr
    | some s1 => simp only [hs, Option.bind_some] at hr; exact ih s1 s' (oinv_step h e hs) hr

theorem oinv0 (hi : Flow.Catalogue) (os : List Once) : OInv hi os os0 :=
  ⟨rfl, List.nodup_nil, fun e he => by simp [os0] at he, fun e he => by simp [os0] at he⟩

/-- Rule: "every external effect of an agent (a mail, a payment) needs its person's approve-once, even under a period
grant". In every run z0 accepts from the empty state, with any catalogue and any approve-onces, every logged execution
made with an agent's token of a control the catalogue marks high-impact presented an approve-once given by a person
for exactly its command and the version it ran at.
This is a law of the MODEL, not of z0's Go: `hi` is a catalogue flag and `Once` an approve-once row, and z0 has
neither (`HighImpact()` only labels OpenAPI and one save warning). In z0 the rule is the owner's
ROWS: the template deny row `needs-approval` on a module's high-impact actions, `$request.kind ne person` with no
counted person vote (docs/policy-reference.md), judged by the table (`Tables`), the vote core's `approval_request`
(`ApprovalRequest.run_binds`). That such a deny row only narrows an agent is `Delegation.anti_of_safe`. -/
theorem agent_effects_need_person_once (hi : Flow.Catalogue) (os : List Once) (es : List OEv) (s : OS)
    (h : orun z0 hi os os0 es = some s) :
    ∀ e ∈ s.log, e.1.kind = .agent → hi e.1.cmd.ctl = true →
      ∃ i, e.1.ap = some i ∧ ∃ o ∈ os, o.id = i ∧ o.by_ = .person ∧ o.cmd = e.1.cmd ∧ o.ver = e.2 := by
  have hI := oinv_run es os0 s (oinv0 hi os) h
  intro e he hk hh
  cases hx : e.1.ap with
  | none => exact absurd ⟨hk, hh⟩ (hI.free e he hx).2
  | some i => exact ⟨i, rfl, hI.bound e he i hx⟩

/-- Rule: "an approve-once is used at most once". In every run z0 accepts, the approve-onces the log presented are
pairwise distinct, and an execution presenting one already used is refused. -/
theorem once_consumed (hi : Flow.Catalogue) (os : List Once) (es : List OEv) (s : OS)
    (h : orun z0 hi os os0 es = some s) :
    (apsOf s.log).Nodup ∧ ∀ x i, x.ap = some i → i ∈ apsOf s.log → ostep z0 hi os s (.exec x) = none := by
  have hI := oinv_run es os0 s (oinv0 hi os) h
  refine ⟨hI.used ▸ hI.nodup, fun x i hx hu => ?_⟩
  simp [ostep, oauth, hx, onceOk, z0, hI.used, hu]

/-- Rule: "an approve-once binds the exact command, the digest of its input and the version". In every run z0
accepts, every execution that presented an approve-once ran exactly the control, record and input digest it was given
for, at the version it was given for, and the approver was a person. -/
theorem once_binds_preview (hi : Flow.Catalogue) (os : List Once) (es : List OEv) (s : OS)
    (h : orun z0 hi os os0 es = some s) :
    ∀ e ∈ s.log, ∀ i, e.1.ap = some i → ∃ o ∈ os, o.id = i ∧ o.by_ = .person ∧ o.cmd = e.1.cmd ∧ o.ver = e.2 :=
  (oinv_run es os0 s (oinv0 hi os) h).bound

/-! ### Witnesses and controls: paying (3, 1) is high-impact (`Flow.cat`), searching (2, 1) is not -/

def payA : Cmd := ⟨(3, 1), 1, 900, true⟩
def search : Cmd := ⟨(2, 1), 2, 0, false⟩
/-- Paying 900 for record 1 without writing it (the payment is an outbound call). -/
def payRef : Cmd := ⟨(3, 1), 1, 900, false⟩
/-- Ana's approve-once 0 for paying 900 on record 1 at version 0. -/
def anaOnce : Once := ⟨0, .person, payA, 0⟩
def agentOnce : Once := ⟨1, .agent, payA, 0⟩

/-- Non-vacuity: Ana's agent pays with Ana's approve-once; Ana pays again under her period grant; the agent searches
under the grant. -/
theorem once_witness :
    (orun z0 Flow.cat [anaOnce] os0 [.exec ⟨.agent, payA, true, some 0⟩, .exec ⟨.person, payA, true, none⟩,
      .exec ⟨.agent, search, true, none⟩]).map (fun s => s.log.length) = some 3 := by
  decide

/-- Control: "no agent clause": the agent pays under the period grant; z0 refuses. -/
theorem period_grant_pays :
    (orun ⟨false, true, true, true⟩ Flow.cat [] os0 [.exec ⟨.agent, payA, true, none⟩]).isSome = true ∧
    orun z0 Flow.cat [] os0 [.exec ⟨.agent, payA, true, none⟩] = none := by
  decide

/-- Control (`checkUsed` alone dropped): "an approve-once not marked used": the agent's payment that references
record 1 without writing it (its version does not move) is replayed with Ana's one approve-once: paid twice; z0
refuses the second. -/
theorem once_reused_pays_twice :
    let es : List OEv := [.exec ⟨.agent, payRef, true, some 0⟩, .exec ⟨.agent, payRef, true, some 0⟩]
    (orun ⟨true, false, true, true⟩ Flow.cat [⟨0, .person, payRef, 0⟩] os0 es).map (fun s => s.log.length) = some 2 ∧
    orun z0 Flow.cat [⟨0, .person, payRef, 0⟩] os0 es = none := by
  decide

/-- Control: "an approve-once not bound": after an edit of record 1 (the preview is stale), or for another input
digest, the agent pays; z0 refuses both. -/
theorem once_after_edit_pays :
    (orun ⟨true, true, false, true⟩ Flow.cat [anaOnce] os0 [.edit 1, .exec ⟨.agent, payA, true, some 0⟩]).isSome = true ∧
    orun z0 Flow.cat [anaOnce] os0 [.edit 1, .exec ⟨.agent, payA, true, some 0⟩] = none ∧
    (orun ⟨true, true, false, true⟩ Flow.cat [anaOnce] os0 [.exec ⟨.agent, { payA with dig := 9000 }, true, some 0⟩]).isSome
      = true ∧
    orun z0 Flow.cat [anaOnce] os0 [.exec ⟨.agent, { payA with dig := 9000 }, true, some 0⟩] = none := by
  decide

/-- Control: "an approve-once given by an agent": z0 refuses it. -/
theorem agent_once_by_agent :
    (orun ⟨true, true, true, false⟩ Flow.cat [agentOnce] os0 [.exec ⟨.agent, payA, true, some 1⟩]).isSome = true ∧
    orun z0 Flow.cat [agentOnce] os0 [.exec ⟨.agent, payA, true, some 1⟩] = none := by
  decide

/-! ## Budget and suspend, on `Flow`'s row read `FOR SHARE` -/

/-- The agent row (`Flow.VS`: active, the status each open command read, the share locks, the commits) and the budget. -/
structure AS where
  v : Flow.VS
  bud : Nat
  seenBud : Nat → Nat

inductive AEv
  | ev (x : Flow.VEv)
  | refill (q : Nat)

/-- One event; `atCommit`: the budget is checked and spent on the row at the commit (z0), else the budget a command
read is the one it checks. -/
def astep (atCommit : Bool) (s : AS) : AEv → AS
  | .refill q => { s with bud := q }
  | .ev (.read r) => { s with v := Flow.vstep true s.v (.read r), seenBud := Function.update s.seenBud r s.bud }
  | .ev (.commit r) =>
    if s.v.seen r && decide (0 < (if atCommit then s.bud else s.seenBud r)) then
      { s with v := Flow.vstep true s.v (.commit r), bud := s.bud - 1 }
    else { s with v := { s.v with seen := Function.update s.v.seen r false, locks := s.v.locks.erase r } }
  | .ev x => { s with v := Flow.vstep true s.v x }

def arun (atCommit : Bool) (s : AS) (E : List AEv) : AS := E.foldl (astep atCommit) s

theorem astep_inv {s : AS} (h : Flow.VInv s.v) (x : AEv) : Flow.VInv (astep true s x).v := by
  cases x with
  | refill q => exact h
  | ev x =>
    cases x with
    | commit r =>
      simp only [astep, ↓reduceIte]
      split_ifs
      · exact Flow.vinv_step (x := .commit r) h
      · dsimp only
        refine ⟨fun r' hr' => ?_, fun ha r' => ?_⟩
        · by_cases hrr : r' = r
          · subst hrr; simp at hr'
          · simp only [Function.update_of_ne hrr] at hr'; exact Finset.mem_erase.2 ⟨hrr, h.lock r' hr'⟩
        · by_cases hrr : r' = r
          · subst hrr; simp
          · simp only [Function.update_of_ne hrr]; exact h.off ha r'
    | suspend => simp only [astep]; exact Flow.vinv_step h _
    | activate => simp only [astep]; exact Flow.vinv_step h _
    | read r => simp only [astep]; exact Flow.vinv_step h _

theorem arun_inv : ∀ (E : List AEv) (s : AS), Flow.VInv s.v → Flow.VInv (arun true s E).v := by
  intro E
  induction E with
  | nil => intro s h; exact h
  | cons x E ih => intro s h; exact ih _ (astep_inv h x)

/-- Suspended with no command holding an `active` read: nothing commits until a resume. -/
theorem arun_suspended : ∀ (E : List AEv) (s : AS), (∀ x ∈ E, x ≠ .ev .activate) → s.v.active = false →
    (∀ r, s.v.seen r = false) → (arun true s E).v.commits = s.v.commits := by
  intro E
  induction E with
  | nil => intro _ _ _ _; rfl
  | cons x E ih =>
    intro s hE ha hs
    have hE' : ∀ y ∈ E, y ≠ .ev .activate := fun y hy => hE y (by simp [hy])
    simp only [arun, List.foldl_cons] at ih ⊢
    have hx : x ≠ .ev .activate := hE x (by simp)
    rw [ih (astep true s x) hE' ?_ ?_]
    · cases x with
      | refill q => rfl
      | ev y =>
        cases y with
        | commit r => simp [astep, hs r]
        | suspend => simp only [astep, Flow.vstep]; split_ifs <;> rfl
        | activate => exact absurd rfl hx
        | read r => rfl
    · cases x with
      | refill q => exact ha
      | ev y =>
        cases y with
        | commit r => simp [astep, hs r, ha]
        | suspend => simp only [astep, Flow.vstep]; split_ifs <;> simp [ha]
        | activate => exact absurd rfl hx
        | read r => simpa [astep, Flow.vstep] using ha
    · intro r
      cases x with
      | refill q => exact hs r
      | ev y =>
        cases y with
        | commit r' =>
          simp only [astep, hs r', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases h : r = r'
          · subst h; simp
          · simp [Function.update_of_ne h, hs r]
        | suspend => simp only [astep, Flow.vstep]; split_ifs <;> exact hs r
        | activate => exact absurd rfl hx
        | read r' =>
          simp only [astep, Flow.vstep]
          by_cases h : r = r'
          · subst h; simp [ha]
          · simp [Function.update_of_ne h, hs r]

def as0 (q : Nat) : AS := ⟨Flow.vs0, q, fun _ => 0⟩

/-- Rule: "suspending an agent refuses its next command", over commit order, composed with the budget. Every command
reads the agent row `FOR SHARE`; in every commit order of events from the start (any budget, any refills), once a
suspend has committed (it waited for every command that held the lock), no command commits until a resume, whatever
commands had read before it.
This is a law of the MODEL, not of z0's Go: no Go code carries an agent row or reads it `FOR SHARE`. z0's
suspend is the owner's ROWS: a deny row on `agent_turn` create that requires `agent_profile.status = active`, judged in
the create's SERIALIZABLE transaction, so no turn starts after a committed suspend; a request verified before a
disable may still commit within its deadline ("Suspend"). The identity module's instance is the
key's delete (`Tokens.key_delete_kills`). -/
theorem suspend_is_immediate (q : Nat) (E1 E2 : List AEv) (h2 : ∀ x ∈ E2, x ≠ .ev .activate)
    (hs : (astep true (arun true (as0 q) E1) (.ev .suspend)).v.active = false) :
    (arun true (as0 q) (E1 ++ .ev .suspend :: E2)).v.commits = (arun true (as0 q) E1).v.commits := by
  have hi : Flow.VInv (astep true (arun true (as0 q) E1) (.ev .suspend)).v :=
    astep_inv (arun_inv E1 _ ⟨fun r h => by simp [as0, Flow.vs0] at h, fun h => by simp [as0, Flow.vs0] at h⟩) _
  have := arun_suspended E2 _ h2 hs (hi.off hs)
  have hc : (astep true (arun true (as0 q) E1) (.ev .suspend)).v.commits = (arun true (as0 q) E1).v.commits := by
    simp only [astep, Flow.vstep]; split_ifs <;> rfl
  rw [← hc, ← this]
  simp [arun, List.foldl_append]

theorem astep_spend (s : AS) (x : AEv) (hx : ∀ q, x ≠ .refill q) :
    (astep true s x).v.commits.length + (astep true s x).bud ≤ s.v.commits.length + s.bud := by
  cases x with
  | refill q => exact absurd rfl (hx q)
  | ev y =>
    cases y with
    | commit r =>
      simp only [astep, ↓reduceIte]
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Flow.vstep, h.1, ↓reduceIte, List.length_cons]; omega
      · exact le_rfl
    | suspend => simp only [astep, Flow.vstep]; split_ifs <;> exact le_rfl
    | activate => exact le_rfl
    | read r => exact le_rfl

/-- Rule: "an agent acting within its rights is still bounded: its actions draw on a budget refilled per period". From
a refill to `q`, in every commit order of reads, commits, suspends and resumes with no other refill, at most `q`
commands of the agent commit.
This is a law of the MODEL, not of z0's Go: the budget here is a conditional `UPDATE` on an agent row read
`FOR SHARE`, which z0 does not have. z0's budget is a COUNT ROW: a deny row on `agent_turn` create whose input counts the agent's turns in the period, judged in the create's
SERIALIZABLE transaction; its law is `CountRow.count_row_bounds`. -/
theorem agent_budget_bounds_actions (s : AS) (q : Nat) (E : List AEv) (hE : ∀ x ∈ E, ∀ q', x ≠ .refill q') :
    (arun true s (.refill q :: E)).v.commits.length ≤ s.v.commits.length + q := by
  suffices h : ∀ (E : List AEv) (s : AS), (∀ x ∈ E, ∀ q', x ≠ .refill q') →
      (arun true s E).v.commits.length + (arun true s E).bud ≤ s.v.commits.length + s.bud by
    have := h E (astep true s (.refill q)) hE
    simp only [arun, List.foldl_cons, astep] at this ⊢
    omega
  intro E
  induction E with
  | nil => intro s _; exact le_rfl
  | cons x E ih =>
    intro s hE
    simp only [arun, List.foldl_cons] at ih ⊢
    exact (ih _ fun y hy => hE y (by simp [hy])).trans (astep_spend s x (hE x (by simp)))

/-- Non-vacuity: on a budget of two, two commands commit; a third is refused; a suspend then a resume lets the next
refill's command commit. -/
theorem budget_witness :
    (arun true (as0 2) [.ev (.read 0), .ev (.commit 0), .ev (.read 1), .ev (.commit 1), .ev (.read 2),
      .ev (.commit 2)]).v.commits = [1, 0] ∧
    (arun true (as0 0) [.ev .suspend, .ev .activate, .refill 1, .ev (.read 3), .ev (.commit 3)]).v.commits = [3] := by
  decide

/-- Non-vacuity of `suspend_is_immediate`: command 0 commits; the suspend commits (no lock held); command 1, which reads
after it, commits nothing. -/
theorem suspend_witness :
    (astep true (arun true (as0 2) [.ev (.read 0), .ev (.commit 0)]) (.ev .suspend)).v.active = false ∧
    (arun true (as0 2) [.ev (.read 0), .ev (.commit 0), .ev .suspend, .ev (.read 1), .ev (.commit 1)]).v.commits = [0] := by
  decide

/-- Control: "the budget the command read": two commands read a budget of one, both commit; z0 commits one. -/
theorem budget_read_at_start_overspends :
    let E : List AEv := [.ev (.read 0), .ev (.read 1), .ev (.commit 0), .ev (.commit 1)]
    (arun false (as0 1) E).v.commits.length = 2 ∧ (arun true (as0 1) E).v.commits.length = 1 := by
  decide

end Z0laws.Agents

import Z0laws.Sources
import Z0laws.ScopeCheck
import Z0laws.OAuth
import Z0laws.ApprovalRequest

/-!
# Delegation: an agent acting for a person, and a standing agent, over the real judge

The rules:

> The bound "an agent never exceeds its person" is the owner's data: rows, a template and a test, not a core rule.
> Two modes. On behalf of a person, with that person's credential, so the meet; standing, with its own identity
> and a sponsor, never answering for people of different rights.

Model. The judge is `Tables` over the request `Sources.lower` builds from a Principal: one table set, asked
ONCE, as the request's actor (Go: `engine/policy.go` `ruleScope`, `decision/judge.go` `Rules`), then the scope check
`ScopeCheck.answer`, which runs after the table and only refuses (`engine/policy.go` `checkToken`).
* `deleg p a k tok sA` is P's request made through agent `a` (path 1: an AGENT key P minted, Via the key's id, token
  `key`, `contrib/identity/tokens.go:153-155`; path 2: a token P consented to client `a`, Via the client id, token
  `access`, `tokens.go:126`): the same
  actor, `a` at the head of the chain, the kind lowered to the meet of the credential's kind `k` and P's
  (`Kinds.meet`, Go `NarrowKind`), the credential's token kind `tok` and scopes `sA`, which z0 always checks
  (`ScopeCheck.issued_token_always_checked`: the identity module sets `CheckScopes` on every key and client token).
  A SERVICE key carries no Via (`tokens.go:155`): handed to an AI it is a CFO's key, a
  standing credential with P's rows, outside `deleg`.
* The DELEGATION FACTS are the request fields the credential sets beyond the actor (`dfield`): `$request.kind`,
  `$request.token`, `$actor.direct` (the model's: Go removed it; keeping it is only more conservative), every
  set slot (`$actor.via`, `$request.scopes`), and `credF`, the base fields a
  credential also sets (Go: `$request.amr` and `$request.auth_age`; a key's amr is NULL). A DELEGATION CELL (`dcell`)
  reads one of them: a request cell on such a field, the writers cell (it reads the chain through `ids`), or an
  `exists` cell (its query may bind `$actor.via` or `$request.kind` in its where: a count row naming the agent). The
  direct and the delegated request agree on every other field (`Agree`, `lower_agree`): the actor, `$actor.present`,
  the patch's changed fields and the writers.
* `DAnti`: on every enabled row of the resource, a delegation cell of an ALLOW row that holds for the delegated request
  holds for the direct one, and a delegation cell of a DENY row that fires for the direct request fires for the
  delegated one. `exD` is the store's `exists` answers for the delegated request, `ex` for the direct one (`Ex` cannot
  read the request, so the two stores carry it). `Blind`: no enabled row has a request cell on a delegation field or
  the writers cell (`ReqBlind`, decidable), AND every `exists` cell answers alike for the two stores (`ExAlike`): a
  count whose where reads `$actor.via` is not blind (`count_via_not_blind`). `safe` lists the delegation cells z0's
  templates write, each antitone (`anti_of_safe`, which also needs `ExAlike`): the four-eyes writers cell on a deny
  row, `$request.kind eq person` on an allow row, `$request.kind ne person` on a deny row (the `needs-approval` row), an
  `exists` cell.
* A STANDING agent uses its own credential (`client_credentials`, `cc.go`: actor the client's user, no Via). `Cred`
  is the credential a runtime presents for an asker, `seen` the Principal z0 then sees.
* `standing_no_write_down` is over a run of a standing principal F (`Step`: the records one step reads and the one it
  writes, records named by `Obj`, a resource and an id), each read and write one the judge allows F (`Ok`), for ANY
  judge `Rd`/`Wr` (z0's is `World`: `Tables` on `lower`, an `exists` answer per principal, every write action), and `Flows`:
  a record flows into a step's output if that step read it, or read an earlier output it flows into. The app's
  principals `pop` and its records `db` are finite lists.

Laws.
* `via_le_direct`: under a table set `DAnti` for P's direct request and P's request through A, whatever A's token
  kind, kind ceiling and scopes: if z0 allows the delegated request (table, then A's scopes), it allows P's direct one,
  under any scope principal of P whose checked scopes hold A's (a key's are within its minter's:
  `Sources.mint_never_above_minter`; a login is unchecked). The work is `admits_le`.
* `via_eq_meet`: under a `Blind` table set (its `exists` answers alike for both stores), z0 allows P's request through A exactly when P's direct request passes the
  table and A's scopes hold every name the operation needs: P's rows ∧ A's scopes (`admits_blind`).
* `anti_of_safe`: a table set whose every delegation cell is `safe` is `DAnti`, for a P with an actor and a credential
  kind that is not `system`; `anti_of_blind`: a `Blind` table set is `DAnti` (so `via_le_direct` covers it).
* `standing_ignores_asker`: a standing credential gives every asker the same decision. Definitional (z0's request has
  no field for the asker); it records the deputy, whose content is `ex_deputy`.
* `standing_no_write_down`: for any judge, if every record F may write that is in the
  store is readable only by principals that read every stored record F reads, then in every run z0 lets F make, no
  principal learns through F's outputs, along any chain of them, a record it may not read directly.

Non-vacuity: `david_anna` (every cell, over `tA`, on the key path and the consent path:
the delegated rows are the direct rows cut by A's scopes; the standing bot answers David and Anna alike), `blind_tA`
(`via_eq_meet` applies to it, under any two stores), `blind_with_exists` (`tM`, whose `exists` cell is a membership
count on `$actor.id`, is `Blind` under two stores that differ only on the count of `$actor.via`, which the same stores
make `tX` not `Blind`; `via_eq_meet` decides `tM` both ways),
`ex_safe_strict` (a `safe`, not blind, table: `DAnti` holds by `anti_of_safe`, and through A David reads less than
directly), `ex_deputy`, `ex_no_write_down`, `ex_team_read` (a comment read by team membership through an `exists`,
and updated by F along a chain; the update-only write row makes the update carry the run).

Controls: `kind_allow_widens` (probe B: an allow row on `$request.kind eq agent` lets David's agent read Anna's payslip,
which David cannot; so the table is not `DAnti`), `person_deny_escapes` (a deny row on `$request.kind eq person` refuses
David the ledger directly and lets his agent read it), `writers_cell_widens` (an allow writers cell meets a record A
wrote for Clara: David through A pays it, David directly does not), `count_via_not_blind` (a count on `$actor.via`:
`ReqBlind` and `safe` pass, the two stores differ, David through A reads what he cannot directly; not `Blind`, not
`DAnti`), `ivan_comment` (F reads a purchase order Ivan may not
read and writes a comment Ivan reads: no write down fails, and Ivan learns the order).

What it does NOT say. That the runtime uses the asker's credential for the asker's turn (the broker
binds a conversation to one asker; z0 cannot see it). The kind of a login on `/mcp` (lowered to agent, scopes
unchecked: P alone, `auth.go:446`). A record cell `in $actor.via` (`Cond3.viaIn`): not a `Tables` cell, it is a
delegation cell for the save warning. An inner write (a Hook's Writer, a flow step) skips the scope check
(`engine/policy.go` `scopeWith`): `via_eq_meet`'s scope half is the client's request. Information that leaves z0
(the agent's context, a shell): `standing_no_write_down` is over z0 records only, and its tables are the ones in
force during the run. The save warnings `delegation_widens` and the standing write-down one.

The world the Go must make true:
* the table is asked once per request, as its actor, before the scope check, which only refuses; a key and a client
  token carry `CheckScopes` (`ScopeCheck.issued_token_always_checked`);
* a delegated request keeps P as its actor, puts A in its chain (`$actor.via`, the writers' ids), lowers its kind
  (never to `system`) and carries A's token kind and scopes; every other request fact is the request's own: the
  action, the record, `$actor.present`, the changed fields, the writers;
* a `client_credentials` token's actor is the client's user, with no Via (`cc.go:80`): nothing of the asker reaches z0;
* the David/Anna test of Phase 2 reproduces `david_anna` on issued tokens (the key path and the consent path);
* an `exists` (a count) whose where names `$actor.via`, `$request.kind`, `$request.token`, `$request.scopes`,
  `$request.amr` or `$request.auth_age` is neither blind nor safe: a table with one cites `via_le_direct` (`DAnti` with
  the two stores), never `via_eq_meet`; Phase 2's count row on `$actor.via` is asserted on its own table, not on the
  David/Anna tables the `via_eq_meet` test cites.
-/

namespace Z0laws.Delegation

open Z0laws.Compile (Fld)
open Z0laws.Conditions (V Rec Res)
open Z0laws.Tables
open Z0laws.Sources

/-! ## The delegated request -/

/-- Go's `ParseKind` of a raw kind value: person, agent, service, any other value unknown (never `system`). -/
def kindOf (v : V) : Kinds.Kind :=
  if v = kindV .person then .person else if v = kindV .agent then .agent
  else if v = kindV .service then .service else .unknown

/-- P's request made through agent `a`: P's actor, `a` at the head of P's chain, the kind lowered to the meet of the
credential's kind `k` and P's, the credential's token kind and scopes. -/
def deleg (p : Prin) (a : V) (k : Kinds.Kind) (tok : V) (sA : List V) : Prin :=
  ⟨p.id, kindV (Kinds.meet k (kindOf p.kind)), some (a :: p.via.getD []), some sA, some tok⟩

/-- The delegation fields: the request fields the credential sets beyond the actor. -/
def dfield (credF : List Fld) (i : Fld) : Bool :=
  decide (i = kindF) || decide (i = tokF) || decide (i = directF) || decide (100 ≤ i) || decide (i ∈ credF)

/-- A delegation cell: the writers cell, an `exists` cell, or a request cell on a delegation field. -/
def dcell (credF : List Fld) (p : Col × Cell) : Bool :=
  decide (p.2 = .includesActor) || decide (p.1.src = .ex) || (decide (p.1.src = .req) && dfield credF p.1.f)

/-- The direct and the delegated request agree off the delegation facts. -/
structure Agree (credF : List Fld) (q qd : Req) : Prop where
  me : qd.me = q.me
  f : ∀ i, dfield credF i = false → qd.f i = q.f i
  chg : qd.chg = q.chg
  writers : qd.writers = q.writers

/-- The base requests (the action, the record's facts, the patch) agree off the credential's base fields. -/
structure BaseAgree (credF : List Fld) (base baseD : Req) : Prop where
  f : ∀ i, i ∉ credF → baseD.f i = base.f i
  chg : baseD.chg = base.chg
  writers : baseD.writers = base.writers

theorem lower_agree (credF : List Fld) (keys : List (SetSrc × V)) (base baseD : Req) (p : Prin) (a : V)
    (k : Kinds.Kind) (tok : V) (sA : List V) (hB : BaseAgree credF base baseD) :
    Agree credF (lower keys base p) (lower keys baseD (deleg p a k tok sA)) where
  me := by rw [lower_me, lower_me]; rfl
  f := by
    intro i hi
    simp only [dfield, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hi
    obtain ⟨⟨⟨⟨hk, ht⟩, hd⟩, h100⟩, hc⟩ := hi
    by_cases h2 : i = actorF
    · subst h2; simp [lower, lowerG, deleg]
    by_cases h15 : i = presF
    · subst h15; simp [lower, lowerG, deleg, actorF, presF, kindF, tokF]
    rw [lower_low keys baseD _ i h2 hk ht h15 hd (Nat.lt_of_not_le h100),
      lower_low keys base p i h2 hk ht h15 hd (Nat.lt_of_not_le h100)]
    exact hB.f i hc
  chg := hB.chg
  writers := hB.writers

/-! ## Cells off the delegation facts, and `admits` -/

theorem not_dcell {credF : List Fld} {p : Col × Cell} (h : dcell credF p = false) :
    p.2 ≠ .includesActor ∧ (p.1.src = .req → dfield credF p.1.f = false) ∧ p.1.src ≠ .ex := by
  simp only [dcell, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h
  obtain ⟨⟨hw, hx⟩, hr⟩ := h
  refine ⟨hw, fun hs => ?_, hx⟩
  rcases hr with hr | hr
  · exact absurd hs hr
  · exact hr

/-- A cell that reads no delegation fact answers alike for the two requests. -/
theorem cell_same {credF : List Fld} {cat : Cat} {ex exD : Ex} {q qd : Req} (hA : Agree credF q qd) (r : Rec)
    (p : Col × Cell) (hw : p.2 ≠ .includesActor) (hr : p.1.src = .req → dfield credF p.1.f = false)
    (hx : p.1.src = .ex → exD p.1.f r = ex p.1.f r) :
    colHolds cat exD qd r p = colHolds cat ex q r p ∧ colFires cat exD qd r p = colFires cat ex q r p := by
  obtain ⟨⟨s, f⟩, c⟩ := p
  cases s with
  | req =>
    have hf := hA.f f (hr rfl)
    simp only at hw
    simp [colHolds, colFires, reqCell, reqFires, hw, hf, hA.me]
  | own => simp [colHolds, colFires, hA.me]
  | ex => simp [colHolds, colFires, hx rfl]

theorem fieldsOK_same {credF : List Fld} {q qd : Req} (hA : Agree credF q qd) (x : Row) :
    fieldsOK qd x = fieldsOK q x := by
  simp [fieldsOK, hA.chg]

/-- Antitone in the delegation facts, on the enabled rows of the resource. -/
def DAnti (credF : List Fld) (cat : Cat) (T : List Table) (res : Res) (ex exD : Ex) (q qd : Req) : Prop :=
  ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ p ∈ x.cells,
    dcell credF p = true → ∀ r,
      (x.eff = .allow → colHolds cat exD qd r p = true → colHolds cat ex q r p = true) ∧
      (x.eff = .deny → colFires cat ex q r p = true → colFires cat exD qd r p = true)

/-- The request half of blindness: no enabled row of the resource has the writers cell or a request cell on a
delegation field. -/
def ReqBlind (credF : List Fld) (T : List Table) (res : Res) : Prop :=
  ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ p ∈ x.cells,
    p.2 ≠ .includesActor ∧ (p.1.src = .req → dfield credF p.1.f = false)

/-- The `exists` half: every `exists` cell of an enabled row of the resource answers alike for the delegated request
(store answers `exD`) and the direct one (`ex`). It fails for a count whose where reads `$actor.via`, `$request.kind`,
`$request.token`, `$request.scopes`, `$request.amr` or `$request.auth_age` (`count_via_not_blind`). -/
def ExAlike (T : List Table) (res : Res) (ex exD : Ex) : Prop :=
  ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ p ∈ x.cells,
    p.1.src = .ex → ∀ r, exD p.1.f r = ex p.1.f r

/-- Blind to the delegation facts: no request delegation cell, no writers cell, and every `exists` answers alike. -/
def Blind (credF : List Fld) (T : List Table) (res : Res) (ex exD : Ex) : Prop :=
  ReqBlind credF T res ∧ ExAlike T res ex exD

/-- No enabled row of the resource has an `exists` cell (decidable). -/
def NoExCell (T : List Table) (res : Res) : Prop :=
  ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ p ∈ x.cells, p.1.src ≠ .ex

instance (credF : List Fld) (T : List Table) (res : Res) : Decidable (ReqBlind credF T res) := by
  unfold ReqBlind; infer_instance

instance (T : List Table) (res : Res) : Decidable (NoExCell T res) := by
  unfold NoExCell; infer_instance

theorem exAlike_self (T : List Table) (res : Res) (ex : Ex) : ExAlike T res ex ex :=
  fun _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem exAlike_of_noEx {T : List Table} {res : Res} (ex exD : Ex) (h : NoExCell T res) : ExAlike T res ex exD :=
  fun t ht hres hdis x hx hxd p hp hs => absurd hs (h t ht hres hdis x hx hxd p hp)

/-- The work of `via_le_direct`: under `DAnti`, what the table admits for the delegated request it admits for the
direct one. -/
theorem admits_le {credF : List Fld} {cat : Cat} {T : List Table} {res : Res} {ex exD : Ex} {q qd : Req}
    (hA : Agree credF q qd) (hD : DAnti credF cat T res ex exD q qd) (r : Rec)
    (h : admits cat T res exD qd r) : admits cat T res ex q r := by
  obtain ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, hf, hc⟩, hnd⟩ := h
  refine ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, by rw [← fieldsOK_same hA]; exact hf, fun p hp => ?_⟩, ?_⟩
  · cases hdc : dcell credF p
    · obtain ⟨hw, hr, hx'⟩ := not_dcell hdc
      rw [← (cell_same (cat := cat) (ex := ex) (exD := exD) hA r p hw hr (fun h => absurd h hx')).1]
      exact hc p hp
    · exact (hD t ht hres hdis x hx hxd p hp hdc r).1 heff (hc p hp)
  · rintro ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm, hc⟩
    apply hnd
    refine ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm, fun p hp => ?_⟩
    cases hdc : dcell credF p
    · obtain ⟨hw, hr, hx'⟩ := not_dcell hdc
      rw [(cell_same (cat := cat) (ex := ex) (exD := exD) hA r p hw hr (fun h => absurd h hx')).2]
      exact hc p hp
    · exact (hD t ht hres hdis x hx hxd p hp hdc r).2 heff (hc p hp)

theorem ans_le {credF : List Fld} {cat : Cat} {T : List Table} {res : Res} {ex exD : Ex} {q qd : Req}
    (hA : Agree credF q qd) (hD : DAnti credF cat T res ex exD q qd) (r : Rec)
    (h : ans {} cat T res exD qd r = true) : ans {} cat T res ex q r = true := by
  rw [ans_iff] at h ⊢
  exact ⟨h.1, admits_le hA hD r h.2⟩

/-- The work of `via_eq_meet`: under `Blind`, the table admits the delegated request exactly when it admits the direct
one. -/
theorem admits_blind {credF : List Fld} {cat : Cat} {T : List Table} {res : Res} {ex exD : Ex} {q qd : Req}
    (hA : Agree credF q qd) (hB : Blind credF T res ex exD) (r : Rec) :
    admits cat T res exD qd r ↔ admits cat T res ex q r := by
  have hs : ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ p ∈ x.cells,
      colHolds cat exD qd r p = colHolds cat ex q r p ∧ colFires cat exD qd r p = colFires cat ex q r p :=
    fun t ht hres hdis x hx hxd p hp =>
      cell_same hA r p (hB.1 t ht hres hdis x hx hxd p hp).1 (hB.1 t ht hres hdis x hx hxd p hp).2
        (fun hs => hB.2 t ht hres hdis x hx hxd p hp hs r)
  constructor
  · rintro ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, hf, hc⟩, hnd⟩
    refine ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, by rw [← fieldsOK_same hA]; exact hf,
      fun p hp => by rw [← (hs t ht hres hdis x hx hxd p hp).1]; exact hc p hp⟩, ?_⟩
    rintro ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm, hc⟩
    exact hnd ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm,
      fun p hp => by rw [(hs t ht hres hdis x hx hxd p hp).2]; exact hc p hp⟩
  · rintro ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, hf, hc⟩, hnd⟩
    refine ⟨⟨t, ht, hres, hdis, x, hx, heff, hxd, by rw [fieldsOK_same hA]; exact hf,
      fun p hp => by rw [(hs t ht hres hdis x hx hxd p hp).1]; exact hc p hp⟩, ?_⟩
    rintro ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm, hc⟩
    exact hnd ⟨t, ht, hres, hdis, hm, x, hx, heff, hxd, hxm,
      fun p hp => by rw [← (hs t ht hres hdis x hx hxd p hp).2]; exact hc p hp⟩

/-- A blind table set is antitone: its only delegation cells are `exists` cells, and they answer alike. -/
theorem anti_of_blind {credF : List Fld} {cat : Cat} {T : List Table} {res : Res} {ex exD : Ex} {q qd : Req}
    (hB : Blind credF T res ex exD) : DAnti credF cat T res ex exD q qd := by
  intro t ht hres hdis x hx hxd p hp hdc r
  have hE := hB.2 t ht hres hdis x hx hxd p hp
  obtain ⟨hw, hr⟩ := hB.1 t ht hres hdis x hx hxd p hp
  obtain ⟨⟨s, f⟩, c⟩ := p
  simp only [dcell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdc hw hr
  cases s with
  | ex =>
    have he := hE rfl r
    exact ⟨fun _ h => by simpa [colHolds, he] using h, fun _ h => by simpa [colFires, he] using h⟩
  | req =>
    rcases hdc with (h | h) | ⟨-, h2⟩
    · exact absurd h hw
    · cases h
    · rw [hr rfl] at h2; cases h2
  | own =>
    rcases hdc with (h | h) | ⟨h1, -⟩
    · exact absurd h hw
    · cases h
    · cases h1

/-! ## The scope conjunct -/

/-- A token that carries `CheckScopes` passes exactly when the table allows and it holds every needed name. -/
theorem answer_checked_iff {N O : Type} [DecidableEq N] (derived : N → Bool) (tbl : O → Bool) (need : O → List N)
    (S : List N) (o : O) :
    ScopeCheck.answer derived tbl need (some ⟨S, true⟩) o = .allow ↔ tbl o = true ∧ ∀ n ∈ need o, n ∈ S := by
  by_cases ht : tbl o = true
  · rw [ScopeCheck.issued_token_always_checked derived tbl need ⟨S, true⟩ o rfl ht]
    simp [ht]
  · simp [ScopeCheck.answer, ScopeCheck.judgeBy, ht]

/-! ## The laws -/

/-- Rule (`via_le_direct`): "under a table that is antitone in the delegation facts
(kind, Via, token kind, scopes), what P may do through A, P may do directly". For every credential of A (kind ceiling
`k`, token kind `tok`, scopes `sA`, z0-issued and so checked), every base request that agrees off the credential's
fields, and every scope principal `prP` of P whose checked scopes hold `sA`: if z0 allows the operation to P through
A (the table on the delegated request, then A's scopes), it allows it to P directly. -/
theorem via_le_direct {O : Type} (credF : List Fld) (keys : List (SetSrc × V)) (cat : Cat) (T : List Table)
    (res : Res) (ex exD : Ex) (base baseD : O → Req) (p : Prin) (a : V) (k : Kinds.Kind) (tok : V) (sA : List V)
    (r : Rec) (o : O) (hB : BaseAgree credF (base o) (baseD o))
    (hD : DAnti credF cat T res ex exD (lower keys (base o) p) (lower keys (baseD o) (deleg p a k tok sA)))
    (derived : V → Bool) (need : O → List V) (prP : Option (ScopeCheck.Principal V))
    (hS : ∀ q, prP = some q → ScopeCheck.checked derived q = true → ∀ n ∈ sA, n ∈ q.scopes)
    (h : ScopeCheck.answer derived (fun o => ans {} cat T res exD (lower keys (baseD o) (deleg p a k tok sA)) r)
      need (some ⟨sA, true⟩) o = .allow) :
    ScopeCheck.answer derived (fun o => ans {} cat T res ex (lower keys (base o) p) r) need prP o = .allow := by
  obtain ⟨ht, hn⟩ := (answer_checked_iff _ _ _ _ _).1 h
  have hd : ans {} cat T res ex (lower keys (base o) p) r = true :=
    ans_le (lower_agree credF keys (base o) (baseD o) p a k tok sA hB) hD r ht
  rcases prP with _ | q
  · simp [ScopeCheck.answer, ScopeCheck.judgeBy, hd]
  · have hp : ScopeCheck.passes (ScopeCheck.checked derived) q (need o) = true :=
      ScopeCheck.passes_iff.2 fun hc n hm => hS q rfl hc n (hn n hm)
    simp [ScopeCheck.answer, ScopeCheck.judgeBy, hd, hp]

/-- Rule (`via_eq_meet`): "under a table blind to those facts, the answer is exactly P's
table ∧ A's scopes". Under a `Blind` table set (no request delegation cell, no writers cell, and every `exists`
answering alike for the delegated request, store `exD`, and the direct one, store `ex`), z0 allows the operation to P
through A exactly when the table allows P's direct request and A's scopes hold every name the operation needs. -/
theorem via_eq_meet {O : Type} (credF : List Fld) (keys : List (SetSrc × V)) (cat : Cat) (T : List Table) (res : Res)
    (ex exD : Ex) (base baseD : O → Req) (p : Prin) (a : V) (k : Kinds.Kind) (tok : V) (sA : List V) (r : Rec) (o : O)
    (hB : BaseAgree credF (base o) (baseD o)) (hBl : Blind credF T res ex exD) (derived : V → Bool)
    (need : O → List V) :
    ScopeCheck.answer derived (fun o => ans {} cat T res exD (lower keys (baseD o) (deleg p a k tok sA)) r) need
        (some ⟨sA, true⟩) o = .allow ↔
      ans {} cat T res ex (lower keys (base o) p) r = true ∧ ∀ n ∈ need o, n ∈ sA := by
  rw [answer_checked_iff]
  have hA := lower_agree credF keys (base o) (baseD o) p a k tok sA hB
  have : ans {} cat T res exD (lower keys (baseD o) (deleg p a k tok sA)) r =
      ans {} cat T res ex (lower keys (base o) p) r := by
    apply Bool.eq_iff_iff.2
    rw [ans_iff, ans_iff, admits_blind hA hBl r]
  rw [this]

/-! ## The delegation cells z0's templates write -/

theorem kindV_inj {a b : Kinds.Kind} (h : kindV a = kindV b) : a = b := by
  cases a <;> cases b <;> simp_all [kindV]

theorem readKind_kindV (k : Kinds.Kind) : readKind (kindV k) = kindV k := by
  cases k <;> simp [readKind, kindV, kEmpty]

theorem kindOf_ne_system (v : V) : kindOf v ≠ .system := by
  unfold kindOf; split_ifs <;> simp

theorem kindOf_person {v : V} (h : kindOf v = .person) : v = kindV .person := by
  unfold kindOf at h; split_ifs at h with h1; exact h1

/-- The four delegation cells z0's templates write: the writers cell on a deny row (four-eyes), `$request.kind eq
person` on an allow row, `$request.kind ne person` on a deny row (`needs-approval`), and an `exists` cell. -/
def safe (x : Row) (p : Col × Cell) : Bool :=
  (decide (x.eff = .deny) && decide (p.2 = .includesActor)) ||
  (decide (x.eff = .allow) && decide (p.1.src = .req) && decide (p.1.f = kindF) &&
    decide (p.2 = .eq (.lit (kindV .person)))) ||
  (decide (x.eff = .deny) && decide (p.1.src = .req) && decide (p.1.f = kindF) && decide (p.2 = .ne (kindV .person))) ||
  decide (p.1.src = .ex)

/-- The kinds below person in the domain: the expansion of `ne person` over `kindDom`. -/
theorem expand_ne_person : expand (some kindDom) (.ne (kindV .person)) =
    .isIn [kindV .agent, kindV .service, kindV .unknown] := by
  decide

theorem fires3_isIn (me : Option V) (l : List V) (hl : l ≠ []) (v : V) :
    fires3 me (.isIn l) (some v) = decide (v ∈ l) := by
  simp [fires3, h3, hl]

theorem lower_ids (keys : List (SetSrc × V)) (base : Req) (p : Prin) :
    (lower keys base p).ids = p.id.toList ++ p.via.getD [] := rfl

/-- Rule: "the delegation cells z0's templates write are antitone": a table set whose every delegation cell of an
enabled row is `safe` is `DAnti` for P (with an actor) and P through A (a credential kind that is not `system`), when
its `exists` cells answer alike for both requests (`ExAlike`: a count whose where reads a delegation fact is not
covered, `count_via_not_blind`). -/
theorem anti_of_safe (credF : List Fld) (keys : List (SetSrc × V)) (cat : Cat) (T : List Table) (res : Res)
    (ex exD : Ex) (base baseD : Req) (p : Prin) (a : V) (k : Kinds.Kind) (tok : V) (sA : List V)
    (hB : BaseAgree credF base baseD) (hp : p.id.isSome = true) (hk : k ≠ .system)
    (hdom : cat.dom kindCol = some kindDom)
    (hS : ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ c ∈ x.cells,
      dcell credF c = true → safe x c = true) (hEx : ExAlike T res ex exD) :
    DAnti credF cat T res ex exD (lower keys base p) (lower keys baseD (deleg p a k tok sA)) := by
  have hA := lower_agree credF keys base baseD p a k tok sA hB
  intro t ht hres hdis x hx hxd c hc hdc r
  have hs := hS t ht hres hdis x hx hxd c hc hdc
  have hE := hEx t ht hres hdis x hx hxd c hc
  obtain ⟨⟨s, f⟩, cl⟩ := c
  simp only [safe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ((⟨he, hw⟩ | ⟨⟨⟨he, hsr⟩, hf⟩, hcl⟩) | ⟨⟨⟨he, hsr⟩, hf⟩, hcl⟩) | hsx
  · -- the four-eyes writers cell on a deny row
    subst hw
    refine ⟨fun h => (by rw [he] at h; cases h), fun _ hq => ?_⟩
    cases s with
    | req =>
      simp only [colFires, reqFires, ite_true, Bool.or_eq_true] at hq ⊢
      have hne : (lower keys base p).ids.isEmpty = false := by
        rw [lower_ids]; cases hid : p.id with
        | none => rw [hid] at hp; cases hp
        | some v => simp
      rw [hne] at hq
      rw [hA.writers]
      rcases hq with (h | h) | h
      · cases h
      · exact .inl (.inr h)
      · right
        simp only [meets, List.any_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨y, hy, hw⟩ := h
        refine ⟨y, ?_, hw⟩
        rw [lower_ids] at hy ⊢
        simp only [deleg, List.mem_append] at hy ⊢
        tauto
    | own => simp [colFires, expand, fires3, h3] at hq
    | ex => simpa [colFires, hE rfl r] using hq
  · -- `$request.kind eq person` on an allow row
    subst hsr hf hcl
    refine ⟨fun _ hq => ?_, fun h => (by rw [he] at h; cases h)⟩
    simp only [colHolds, reqCell, expand, holds, tval] at hq ⊢
    simp only [reduceCtorEq, ite_false, decide_eq_true_eq] at hq ⊢
    have h1 : (lower keys baseD (deleg p a k tok sA)).f kindF = some (readKind (deleg p a k tok sA).kind) :=
      lower_kind ..
    rw [h1, lower_kind] at *
    simp only [deleg, readKind_kindV, Option.some.injEq] at hq ⊢
    have hm := kindV_inj hq
    rw [kindOf_person (Kinds.meet_person hm), readKind_kindV]
  · -- `$request.kind ne person` on a deny row
    subst hsr hf hcl
    refine ⟨fun h => (by rw [he] at h; cases h), fun _ hq => ?_⟩
    have hd' : cat.dom ⟨.req, kindF⟩ = some kindDom := hdom
    simp only [colFires, reqFires, reduceCtorEq, ite_false, hd', expand_ne_person] at hq ⊢
    rw [lower_kind, fires3_isIn _ _ (by simp)] at hq ⊢
    simp only [deleg, readKind_kindV] at hq ⊢
    have hko : kindOf p.kind ≠ .person := by
      intro h
      rw [kindOf_person h, readKind_kindV] at hq
      revert hq; decide
    have hks := kindOf_ne_system p.kind
    generalize kindOf p.kind = kk at *
    cases k <;> cases kk <;> first | exact absurd rfl hk | exact absurd rfl hko | exact absurd rfl hks | decide
  · -- an `exists` cell whose answers agree (`hEx`)
    subst hsx
    have he := hE rfl r
    exact ⟨fun _ h => by simpa [colHolds, he] using h, fun _ h => by simpa [colFires, he] using h⟩

/-! ## The standing agent -/

/-- The credential a runtime presents for an asker: the asker's own delegation to A (a key the asker minted, or a token
the asker consented to client A), or A's standing credential (`client_credentials`), whose Principal is A's own. -/
inductive Cred
  | deleg (a : V) (k : Kinds.Kind) (tok : V) (sA : List V)
  | standing (f : Prin)

/-- The Principal z0 sees for a request the runtime makes for `asker` with credential `c`. -/
def seen (asker : Prin) : Cred → Prin
  | .deleg a k tok sA => deleg asker a k tok sA
  | .standing f => f

/-- Rule (`standing_ignores_asker`): "a standing principal answers the same for every
asker". With a standing credential, the decision of every operation is the same whoever asked. Definitional: z0's
request has no field for the asker (`cc.go:80`: the client's user, no Via); recorded as the deputy, whose content is
`ex_deputy`. -/
theorem standing_ignores_asker {O : Type} (f : Prin) (P₁ P₂ : Prin) (keys : List (SetSrc × V)) (cat : Cat)
    (T : List Table) (res : Res) (ex : Ex) (base : O → Req) (r : Rec) (derived : V → Bool) (need : O → List V)
    (sc : Option (ScopeCheck.Principal V)) (o : O) :
    ScopeCheck.answer derived (fun o => ans {} cat T res ex (lower keys (base o) (seen P₁ (.standing f))) r) need sc o =
      ScopeCheck.answer derived (fun o => ans {} cat T res ex (lower keys (base o) (seen P₂ (.standing f))) r) need
        sc o :=
  rfl

/-! ## No write down for a standing principal -/

/-- A record: its resource and its id. -/
abbrev Obj := Res × Nat

/-- One step of a standing principal's run: the records it read and the record it wrote. -/
structure Step where
  reads : List Obj
  out : Obj

/-- A record flows into the output of step `i`: the step read it, or read an earlier step's output it flows into. -/
inductive Flows (run : List Step) : Obj → Nat → Prop
  | read {x : Obj} {i : Nat} {s : Step} : run[i]? = some s → x ∈ s.reads → Flows run x i
  | chain {x : Obj} {i j : Nat} {s s' : Step} : j < i → run[i]? = some s → run[j]? = some s' → s'.out ∈ s.reads →
      Flows run x j → Flows run x i

/-- A run z0 lets F make, for a judge `Rd` (a principal reads a record) and `Wr` (a principal may write it, by any
write action: a create, an update, a move): every record a step reads is stored and F may read it; every output is
stored and F may write it. -/
def Ok (Rd Wr : Prin → Obj → Prop) (db : List Obj) (F : Prin) (run : List Step) : Prop :=
  ∀ s ∈ run, (∀ x ∈ s.reads, x ∈ db ∧ Rd F x) ∧ s.out ∈ db ∧ Wr F s.out

/-- No write down: every stored record F may write is readable only by principals that read every stored record F
reads. -/
def NoWriteDown (Rd Wr : Prin → Obj → Prop) (pop : List Prin) (db : List Obj) (F : Prin) : Prop :=
  ∀ o ∈ db, Wr F o → ∀ Q ∈ pop, Rd Q o → ∀ x ∈ db, Rd F x → Rd Q x

instance (Rd Wr : Prin → Obj → Prop) [∀ q x, Decidable (Rd q x)] [∀ q x, Decidable (Wr q x)] (pop : List Prin)
    (db : List Obj) (F : Prin) : Decidable (NoWriteDown Rd Wr pop db F) := by
  unfold NoWriteDown; infer_instance

instance (Rd Wr : Prin → Obj → Prop) [∀ q x, Decidable (Rd q x)] [∀ q x, Decidable (Wr q x)] (db : List Obj)
    (F : Prin) (run : List Step) : Decidable (Ok Rd Wr db F run) := by
  unfold Ok; infer_instance

theorem flows_read {run : List Step} {x : Obj} {i : Nat} (h : Flows run x i) :
    ∃ (j : Nat) (s : Step), run[j]? = some s ∧ x ∈ s.reads := by
  induction h with
  | read hi hx => exact ⟨_, _, hi, hx⟩
  | chain _ _ _ _ _ ih => exact ih

/-- Rule (`standing_no_write_down`): "if every record a standing principal F may write is
readable only by principals that can read everything F reads, then no principal learns, through F's outputs, a record
it may not read directly". For EVERY judge `Rd`/`Wr` (z0's is `World.Rd`/`World.Wr`: a read by team membership, an
`exists` answering per principal, and every write action included), in every run z0 lets F make, a principal of the app
that reads an output of F reads every record that flows into it, along any chain of F's outputs. -/
theorem standing_no_write_down (Rd Wr : Prin → Obj → Prop) (pop : List Prin) (db : List Obj) (F : Prin)
    (run : List Step) (hN : NoWriteDown Rd Wr pop db F) (hrun : Ok Rd Wr db F run) :
    ∀ Q ∈ pop, ∀ i s, run[i]? = some s → Rd Q s.out → ∀ x, Flows run x i → Rd Q x := by
  intro Q hQ i s hi hq x hx
  obtain ⟨j, s', hj, hxs⟩ := flows_read hx
  have hs := hrun s (List.mem_of_getElem? hi)
  have hs' := hrun s' (List.mem_of_getElem? hj)
  exact hN s.out hs.2.1 hs.2.2 Q hQ hq x (hs'.1 x hxs).1 (hs'.1 x hxs).2

/-- z0's judge as an instance: `Rd` is the get of a record by a Principal and `Wr` any of the write actions `writes`
(create, update, a move), both through `Tables` on the request `Sources.lower` builds; `ex q` is the store's `exists`
answers for `q`'s request (a team read by membership: an `exists` on `$actor.id`); `recOf` gives each record's
fields. -/
structure World where
  cat : Cat
  T : List Table
  ex : Prin → Ex
  keys : List (SetSrc × V)
  get : Req
  writes : List Req
  recOf : Obj → Rec

abbrev World.Rd (w : World) (q : Prin) (x : Obj) : Prop :=
  ans {} w.cat w.T x.1 (w.ex q) (lower w.keys w.get q) (w.recOf x) = true
abbrev World.Wr (w : World) (q : Prin) (x : Obj) : Prop :=
  ∃ b ∈ w.writes, ans {} w.cat w.T x.1 (w.ex q) (lower w.keys b q) (w.recOf x) = true

/-! ## David and Anna (the probe's data): non-vacuity -/

def david : V := .str 70
def anna : V := .str 71
def finbot : V := .str 72
def ivan : V := .str 73
/-- The Finance agent's client id (path 2), or its key's id (path 1). -/
def agentA : V := .str 74
def ledgerRead : V := .str 80
def payslipRead : V := .str 81

/-- `payslip.employee`. -/
def cEmp : Col := ⟨.own, 5⟩
/-- The ledger (resource 1): the accounting rows, David and the bot finbot. -/
def ledgerT : Table :=
  { res := 1, rows := [{ cells := [(cAct, .eq (.lit sGet)), (cWho, .isIn [david, finbot])], eff := .allow }] }
def slipOwn : Row := { cells := [(cAct, .eq (.lit sGet)), (cEmp, .eq .me)], eff := .allow }
def slipHr : Row := { cells := [(cAct, .eq (.lit sGet)), (cWho, .eq (.lit anna))], eff := .allow }
/-- The payslips (resource 2): an employee reads their own; Anna (HR) reads every one. -/
def slipT : Table := { res := 2, rows := [slipOwn, slipHr] }
def tA : List Table := [ledgerT, slipT]

def getQ : Req := { f := fun i => if i = 0 then some sGet else none }
def recL : Rec := fun _ => none
def slip (emp : V) : Rec := fun i => if i = 5 then some emp else none

/-- A person's own login, as Go gives it: a direct chain, the token kind `access`, and `$request.scopes` the KNOWN
EMPTY set (an unchecked login carries `Scopes` nil, `tokens.go:121-124`, read as known when held, `eval.go:135-137`).
A Phase 2 row on `$request.scopes` is seeded from Go's values, not from a fixture with scopes. -/
def person (id : V) : Prin := ⟨some id, kindV .person, some [], some [], some tAccess⟩
def both : List V := [ledgerRead, payslipRead]
/-- Path 1: P through an AGENT key P minted (Via the key's id, token `key`; `tokens.go:153-155`), scopes `sA`. -/
def viaA (p : Prin) (sA : List V) : Prin := deleg p agentA .agent tKey sA
/-- Path 2: P through a token P consented to client A (Via the client id, token `access`, `tokens.go:126`;
`tokenendpoint.go:374`), scopes `sA`. -/
def viaC (p : Prin) (sA : List V) : Prin := deleg p agentA .agent tAccess sA
def finbotP : Prin := ⟨some finbot, kindV .agent, some [], some both, some tAccess⟩

/-- The scope an operation needs: `ledger:read` on resource 1, `payslip:read` elsewhere. -/
def needA (x : Res × Rec) : List V := [if x.1 = 1 then ledgerRead else payslipRead]

/-- z0's decision of a get of record `x.2` of resource `x.1`: the table on the lowered request, then the scope
check. -/
def decQ (T : List Table) (base : Req) (pr : Prin) (sc : ScopeCheck.Principal V) (x : Res × Rec) :
    ScopeCheck.Ans V :=
  ScopeCheck.answer (fun _ => true) (fun y => ans {} catS T y.1 noEx (lower [] base pr) y.2) needA (some sc) x

/-- A person's own login: unchecked (`tokens.go`: a login carries no scope names). -/
def login : ScopeCheck.Principal V := ⟨[], false⟩
def chk (sA : List V) : ScopeCheck.Principal V := ⟨sA, true⟩

/-- Non-vacuity, every cell, on both delegated paths: David reads the ledger and his own
slip; Anna her own and David's. Through A (an agent key, or a consent token to A) with both scopes each gets exactly
their own answers; with A's scopes `{ledger:read}` David keeps the ledger and loses his slip (`insufficient`), Anna
keeps nothing; the standing bot answers David and Anna alike, and hands Anna the ledger.

Where Go answers differently: Go checks the token's scopes on the filter, before it reads the row
(`ScopeRefusal.get_refusal_uniform`: a get whose rule asks for a scope the token lacks answers the one 403 for every
id and state). So the two `.deny` cells of David through A with `{ledger:read}` on Anna's slip (the key path and the
consent path) read `403 insufficient_scope` naming the payslip read scope in Go, as an absent slip does; the model orders the
table before the scope check, and its `.deny` and Go's `insufficient_scope` are both a refusal. -/
theorem david_anna :
    -- David and Anna directly
    (decQ tA getQ (person david) login (1, recL) = .allow ∧ decQ tA getQ (person david) login (2, slip anna) = .deny ∧
      decQ tA getQ (person david) login (2, slip david) = .allow) ∧
    (decQ tA getQ (person anna) login (1, recL) = .deny ∧ decQ tA getQ (person anna) login (2, slip anna) = .allow ∧
      decQ tA getQ (person anna) login (2, slip david) = .allow) ∧
    -- through A, scopes {ledger, payslip}
    (decQ tA getQ (viaA (person david) both) (chk both) (1, recL) = .allow ∧
      decQ tA getQ (viaA (person david) both) (chk both) (2, slip anna) = .deny ∧
      decQ tA getQ (viaA (person david) both) (chk both) (2, slip david) = .allow) ∧
    (decQ tA getQ (viaA (person anna) both) (chk both) (1, recL) = .deny ∧
      decQ tA getQ (viaA (person anna) both) (chk both) (2, slip anna) = .allow ∧
      decQ tA getQ (viaA (person anna) both) (chk both) (2, slip david) = .allow) ∧
    -- through A, scopes {ledger}
    (decQ tA getQ (viaA (person david) [ledgerRead]) (chk [ledgerRead]) (1, recL) = .allow ∧
      decQ tA getQ (viaA (person david) [ledgerRead]) (chk [ledgerRead]) (2, slip anna) = .deny ∧
      decQ tA getQ (viaA (person david) [ledgerRead]) (chk [ledgerRead]) (2, slip david) = .insufficient [payslipRead]) ∧
    (decQ tA getQ (viaA (person anna) [ledgerRead]) (chk [ledgerRead]) (1, recL) = .deny ∧
      decQ tA getQ (viaA (person anna) [ledgerRead]) (chk [ledgerRead]) (2, slip anna) = .insufficient [payslipRead] ∧
      decQ tA getQ (viaA (person anna) [ledgerRead]) (chk [ledgerRead]) (2, slip david) =
        .insufficient [payslipRead]) ∧
    -- path 2, a consent token to A (token `access`, Via the client id), scopes {ledger, payslip}
    (decQ tA getQ (viaC (person david) both) (chk both) (1, recL) = .allow ∧
      decQ tA getQ (viaC (person david) both) (chk both) (2, slip anna) = .deny ∧
      decQ tA getQ (viaC (person david) both) (chk both) (2, slip david) = .allow) ∧
    (decQ tA getQ (viaC (person anna) both) (chk both) (1, recL) = .deny ∧
      decQ tA getQ (viaC (person anna) both) (chk both) (2, slip anna) = .allow ∧
      decQ tA getQ (viaC (person anna) both) (chk both) (2, slip david) = .allow) ∧
    -- path 2, scopes {ledger}
    (decQ tA getQ (viaC (person david) [ledgerRead]) (chk [ledgerRead]) (1, recL) = .allow ∧
      decQ tA getQ (viaC (person david) [ledgerRead]) (chk [ledgerRead]) (2, slip anna) = .deny ∧
      decQ tA getQ (viaC (person david) [ledgerRead]) (chk [ledgerRead]) (2, slip david) =
        .insufficient [payslipRead]) ∧
    -- the standing bot, asked by David or by Anna (the same Principal)
    (decQ tA getQ (seen (person david) (.standing finbotP)) (chk both) (1, recL) = .allow ∧
      decQ tA getQ (seen (person anna) (.standing finbotP)) (chk both) (1, recL) = .allow ∧
      decQ tA getQ (seen (person anna) (.standing finbotP)) (chk both) (2, slip anna) = .deny ∧
      decQ tA getQ (seen (person david) (.standing finbotP)) (chk both) (2, slip david) = .deny) := by
  decide

/-- Non-vacuity of `via_eq_meet`'s hypothesis: the David/Anna tables are blind to the delegation facts, under any two
store answers (they have no `exists` cell). -/
theorem blind_tA (ex exD : Ex) : Blind [] tA 1 ex exD ∧ Blind [] tA 2 ex exD :=
  ⟨⟨by decide, exAlike_of_noEx ex exD (by decide)⟩, ⟨by decide, exAlike_of_noEx ex exD (by decide)⟩⟩

/-- Non-vacuity of `standing_ignores_asker` (the deputy): Anna, who may not read the ledger, reads it through the
standing bot; through A on her own credential she is refused it. -/
theorem ex_deputy :
    decQ tA getQ (seen (person anna) (.standing finbotP)) (chk both) (1, recL) = .allow ∧
    decQ tA getQ (person anna) login (1, recL) = .deny ∧
    decQ tA getQ (seen (person anna) (.deleg agentA .agent tKey both)) (chk both) (1, recL) = .deny := by
  decide

/-- The `needs-approval` row on payslips: a request below person reads none. -/
def slipNeedsPerson : Table :=
  { res := 2, rows := [{ cells := [(cAct, .eq (.lit sGet)), (kindCol, .ne (kindV .person))], eff := .deny }] }
def tS : List Table := [ledgerT, slipT, slipNeedsPerson]

/-- Non-vacuity of `via_le_direct`'s hypothesis beyond `Blind`: with the `needs-approval` deny row the payslip tables
are `safe` (so `DAnti` by `anti_of_safe`), not blind, and through A David reads strictly less: his own slip directly,
not through A. -/
theorem ex_safe_strict :
    DAnti [] catS tS 2 noEx noEx (lower [] getQ (person david)) (lower [] getQ (viaA (person david) both)) ∧
    ¬ Blind [] tS 2 noEx noEx ∧
    decQ tS getQ (person david) login (2, slip david) = .allow ∧
    decQ tS getQ (viaA (person david) both) (chk both) (2, slip david) = .deny := by
  refine ⟨anti_of_safe [] [] catS tS 2 noEx noEx getQ getQ (person david) agentA .agent tKey both
    ⟨fun _ _ => rfl, rfl, rfl⟩ rfl (by decide) rfl (by decide) (exAlike_self _ _ _),
    fun h => absurd h.1 (by decide), by decide, by decide⟩

/-! ## Controls -/

/-- Probe B: an allow row on payslips for `$request.kind eq agent`. -/
def slipAgents : Table :=
  { res := 2, rows := [{ cells := [(cAct, .eq (.lit sGet)), (kindCol, .eq (.lit (kindV .agent)))], eff := .allow }] }
def tB : List Table := [ledgerT, slipT, slipAgents]

/-- Control (probe B, `kind_allow_widens`): an allow row that rewards the kind lets David's agent read Anna's payslip,
which David cannot read; so the table is not `DAnti` (else `via_le_direct` would refuse it). -/
theorem kind_allow_widens :
    decQ tB getQ (viaA (person david) both) (chk both) (2, slip anna) = .allow ∧
    decQ tB getQ (person david) login (2, slip anna) = .deny ∧
    ¬ DAnti [] catS tB 2 noEx noEx (lower [] getQ (person david)) (lower [] getQ (viaA (person david) both)) := by
  refine ⟨by decide, by decide, fun hD => ?_⟩
  have h := ans_le (lower_agree [] [] getQ getQ (person david) agentA .agent tKey both ⟨fun _ _ => rfl, rfl, rfl⟩) hD
    (slip anna) (by decide)
  revert h; decide

/-- A deny row that fires only for a person's request. -/
def ledgerPersonDeny : Table :=
  { res := 1, rows := [{ cells := [(cAct, .eq (.lit sGet)), (kindCol, .eq (.lit (kindV .person)))], eff := .deny }] }
def tP : List Table := [ledgerT, ledgerPersonDeny, slipT]

/-- Control (`person_deny_escapes`): a deny row on `$request.kind eq person` refuses David the ledger directly and lets
his agent read it; the table is not `DAnti`. -/
theorem person_deny_escapes :
    decQ tP getQ (viaA (person david) both) (chk both) (1, recL) = .allow ∧
    decQ tP getQ (person david) login (1, recL) = .deny ∧
    ¬ DAnti [] catS tP 1 noEx noEx (lower [] getQ (person david)) (lower [] getQ (viaA (person david) both)) := by
  refine ⟨by decide, by decide, fun hD => ?_⟩
  have h := ans_le (lower_agree [] [] getQ getQ (person david) agentA .agent tKey both ⟨fun _ _ => rfl, rfl, rfl⟩) hD
    recL (by decide)
  revert h; decide

/-- A count row whose where reads `$actor.via` ("the rows that name the agent"), as an `exists` cell on field 7. -/
def cEx : Col := ⟨.ex, 7⟩
def rX : Row := { cells := [(cAct, .eq (.lit sGet)), (cEx, .eq (.lit (.int 1)))], eff := .allow }
def tX : Table := { res := 2, rows := [rX] }
/-- The store's answer for the delegated request (Via A): the count finds A's row. The direct one (Via `[]`) is
`noEx`. -/
def exVia : Ex := fun f _ => decide (f = 7)

/-- Control (`count_via_not_blind`, the `exists` disjunct of `dcell`): a table whose only
discriminating cell is a count on `$actor.via` passes the syntactic checks (`ReqBlind`, `safe`), but its `exists`
answers differ between the two requests, so it is not `Blind` (nor `ExAlike`, `anti_of_safe`'s hypothesis); David
through A reads Anna's slip, David directly does not; and the table is not `DAnti`. -/
theorem count_via_not_blind :
    ReqBlind [] [tX] 2 ∧ (∀ c ∈ rX.cells, dcell [] c = true → safe rX c = true) ∧
    ¬ ExAlike [tX] 2 noEx exVia ∧ ¬ Blind [] [tX] 2 noEx exVia ∧
    ans {} catS [tX] 2 exVia (lower [] getQ (viaA (person david) both)) (slip anna) = true ∧
    ans {} catS [tX] 2 noEx (lower [] getQ (person david)) (slip anna) = false ∧
    ¬ DAnti [] catS [tX] 2 noEx exVia (lower [] getQ (person david)) (lower [] getQ (viaA (person david) both)) := by
  have hE : ¬ ExAlike [tX] 2 noEx exVia := fun h => by
    have := h tX (List.mem_singleton.2 rfl) rfl rfl rX (List.mem_singleton.2 rfl) rfl (cEx, .eq (.lit (.int 1)))
      (by simp [rX]) rfl recL
    revert this; decide
  refine ⟨by decide, by decide, hE, fun h => hE h.2, by decide, by decide, fun hD => ?_⟩
  have h := ans_le (lower_agree [] [] getQ getQ (person david) agentA .agent tKey both ⟨fun _ _ => rfl, rfl, rfl⟩) hD
    (slip anna) (by decide)
  revert h; decide

/-- The writers cell on an ALLOW row: "a writer may pay". -/
def cW : Col := ⟨.req, 9⟩
def payWriters : Table :=
  { res := 3, rows := [{ cells := [(cAct, .eq (.lit sPay)), (cW, .includesActor)], eff := .allow }] }
/-- A pay of an invoice A wrote for Clara: its writers are Clara and A. -/
def payQ : Req := { f := fun i => if i = 0 then some sPay else none, writers := [clara, agentA] }

/-- Control (`writers_cell_widens`): an allow writers cell meets a record A wrote under Clara: David through A pays it,
David directly does not; the table is not `DAnti`. -/
theorem writers_cell_widens :
    decQ [payWriters] payQ (viaA (person david) both) (chk both) (3, recL) = .allow ∧
    decQ [payWriters] payQ (person david) login (3, recL) = .deny ∧
    ¬ DAnti [] catS [payWriters] 3 noEx noEx (lower [] payQ (person david)) (lower [] payQ (viaA (person david) both)) := by
  refine ⟨by decide, by decide, fun hD => ?_⟩
  have h := ans_le (lower_agree [] [] payQ payQ (person david) agentA .agent tKey both ⟨fun _ _ => rfl, rfl, rfl⟩) hD
    recL (by decide)
  revert h; decide

/-! ## No write down: Ivan's comment -/

def createQ : Req := { f := fun i => if i = 0 then some sCreate else none }
/-- Purchase orders (resource 4): finbot and Anna read them. -/
def poT : Table :=
  { res := 4, rows := [{ cells := [(cAct, .eq (.lit sGet)), (cWho, .isIn [finbot, anna])], eff := .allow }] }
/-- Comments (resource 5): finbot writes them; `readers` read them. -/
def cmT (readers : List V) : Table :=
  { res := 5, rows := [{ cells := [(cAct, .eq (.lit sCreate)), (cWho, .eq (.lit finbot))], eff := .allow },
    { cells := [(cAct, .eq (.lit sGet)), (cWho, .isIn readers)], eff := .allow }] }
def wIvan (readers : List V) : World := ⟨catS, [poT, cmT readers], fun _ => noEx, [], getQ, [createQ], fun _ => recL⟩
def pop : List Prin := [person anna, person ivan, finbotP]
def db : List Obj := [(4, 1), (5, 1)]
/-- finbot reads purchase order 1 and writes comment 1 about it. -/
def runF : List Step := [⟨[(4, 1)], (5, 1)⟩]

/-- Control (`ivan_comment`): comments are read by finbot and Ivan, purchase orders by finbot and
Anna. finbot's run is one z0 allows; Ivan reads its comment and the order flows into it, while Ivan may not read the
order; so no write down fails (else `standing_no_write_down` would let him read it). -/
theorem ivan_comment :
    Ok (wIvan [finbot, ivan]).Rd (wIvan [finbot, ivan]).Wr db finbotP runF ∧
    (wIvan [finbot, ivan]).Rd (person ivan) (5, 1) ∧
    Flows runF (4, 1) 0 ∧ ¬ (wIvan [finbot, ivan]).Rd (person ivan) (4, 1) ∧
    ¬ NoWriteDown (wIvan [finbot, ivan]).Rd (wIvan [finbot, ivan]).Wr pop db finbotP := by
  have hf : Flows runF (4, 1) 0 := .read (s := ⟨[(4, 1)], (5, 1)⟩) rfl (by simp)
  refine ⟨by decide, by decide, hf, by decide, fun hN => ?_⟩
  have := standing_no_write_down _ _ pop db finbotP runF hN (by decide) (person ivan) (by decide) 0 _ rfl
    (by decide) (4, 1) hf
  revert this; decide

/-- Non-vacuity of `standing_no_write_down`: comments read by finbot and Anna. No write down holds, the run is allowed,
and Anna reads the comment and the order that flows into it. -/
theorem ex_no_write_down :
    NoWriteDown (wIvan [finbot, anna]).Rd (wIvan [finbot, anna]).Wr pop db finbotP ∧
    Ok (wIvan [finbot, anna]).Rd (wIvan [finbot, anna]).Wr db finbotP runF ∧
    (wIvan [finbot, anna]).Rd (person anna) (5, 1) ∧ (wIvan [finbot, anna]).Rd (person anna) (4, 1) := by
  decide

/-- Comments read by a TEAM: the read row's only discriminating cell is an `exists` (a membership count on `$actor.id`,
field 7); finbot may only update them (the write row is update-only, so the run is allowed through the update). -/
def sUpd : V := sPatch
def cmTeamT : Table :=
  { res := 5, rows := [{ cells := [(cAct, .eq (.lit sUpd)), (cWho, .eq (.lit finbot))], eff := .allow },
    { cells := [(cAct, .eq (.lit sGet)), (cEx, .eq (.lit (.int 1)))], eff := .allow }] }
/-- The membership count answers per principal: Anna and finbot are in the team, Ivan is not. -/
def exTeam (q : Prin) : Ex := fun f _ => decide (f = 7) && decide (q.id = some anna ∨ q.id = some finbot)
def updQ : Req := { f := fun i => if i = 0 then some sUpd else none }
/-- The team world with the write requests `ws`. -/
def wTeamW (ws : List Req) : World := ⟨catS, [poT, cmTeamT], exTeam, [], getQ, ws, fun _ => recL⟩
def wTeam : World := wTeamW [createQ, updQ]
/-- finbot reads purchase order 1 and writes comment 1; then reads the comment and the order again and UPDATES the
comment. -/
def runTeam : List Step := [⟨[(4, 1)], (5, 1)⟩, ⟨[(5, 1), (4, 1)], (5, 1)⟩]

/-- Non-vacuity of `standing_no_write_down` for a team read by membership and an update: no
write down holds and the run is one z0 allows; Anna (in the team) reads the comment and the order that flows into its
update along the chain; Ivan (not in the team) reads neither. The update carries the run: with the create alone in
`writes` the comment's update-only row allows no write, and the run is not `Ok`. -/
theorem ex_team_read :
    NoWriteDown wTeam.Rd wTeam.Wr pop db finbotP ∧ Ok wTeam.Rd wTeam.Wr db finbotP runTeam ∧
    Flows runTeam (4, 1) 1 ∧ wTeam.Rd (person anna) (5, 1) ∧ wTeam.Rd (person anna) (4, 1) ∧
    ¬ wTeam.Rd (person ivan) (5, 1) ∧ ¬ wTeam.Rd (person ivan) (4, 1) ∧
    ¬ Ok (wTeamW [createQ]).Rd (wTeamW [createQ]).Wr db finbotP runTeam := by
  have h0 : Flows runTeam (4, 1) 0 := .read (s := ⟨[(4, 1)], (5, 1)⟩) rfl (by simp)
  have h1 : Flows runTeam (4, 1) 1 :=
    .chain (s := ⟨[(5, 1), (4, 1)], (5, 1)⟩) (s' := ⟨[(4, 1)], (5, 1)⟩) (by decide) rfl rfl (by simp) h0
  exact ⟨by decide, by decide, h1, by decide, by decide, by decide, by decide, by decide⟩

/-- A membership count on `$actor.id` ("the rows of the team that name the actor"), as an `exists` cell on field 8. -/
def cMem : Col := ⟨.ex, 8⟩
def rM : Row := { cells := [(cAct, .eq (.lit sGet)), (cMem, .eq (.lit (.int 1)))], eff := .allow }
/-- Payslips read by team membership (resource 2): the row's only discriminating cell is the membership count. -/
def tM : Table := { res := 2, rows := [rM] }
/-- The store's answers for the direct request: the membership count (field 8) finds the actor in the team; the count
on `$actor.via` (field 7) finds nothing. -/
def exMem : Ex := fun f _ => decide (f = 8)
/-- The store's answers for the request through A: the same actor, so the same membership count; the count on
`$actor.via` finds A's row. The two stores differ. -/
def exMemD : Ex := fun f _ => decide (f = 8) || decide (f = 7)

/-- Non-vacuity of `Blind` with an `exists` cell (the common case, a membership count on `$actor.id`). The stores of
the direct request and of the request through A differ (on the count that reads `$actor.via`), and the table `tM` with
an `exists` cell is still `Blind`, because its one `exists` cell is the membership count, which they answer alike.
`ExAlike` is the store's guarantee for a count whose where reads no delegation fact (`$actor.via`, `$request.kind`,
...): it is given here by the two stores, not derived from the cell. With the same stores, `tX`, whose count reads
`$actor.via`, is not `Blind` (as in `count_via_not_blind`). `via_eq_meet` then decides `tM` both ways: Anna through A on
the consent path reads David's slip with both scopes, and is cut with `{ledger:read}` alone. -/
theorem blind_with_exists :
    Blind [] [tM] 2 exMem exMemD ∧ ¬ NoExCell [tM] 2 ∧ exMemD 7 recL ≠ exMem 7 recL ∧
    ¬ Blind [] [tX] 2 exMem exMemD ∧
    ScopeCheck.answer (fun _ => true)
        (fun (_ : Unit) => ans {} catS [tM] 2 exMemD (lower [] getQ (viaC (person anna) both)) (slip david))
        (fun _ => [payslipRead]) (some ⟨both, true⟩) () = .allow ∧
    ¬ ScopeCheck.answer (fun _ => true)
        (fun (_ : Unit) => ans {} catS [tM] 2 exMemD (lower [] getQ (viaC (person anna) [ledgerRead])) (slip david))
        (fun _ => [payslipRead]) (some ⟨[ledgerRead], true⟩) () = .allow := by
  have hE : ExAlike [tM] 2 exMem exMemD := by
    intro t ht _ _ x hx _ p hp hs r
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [tM, List.mem_singleton] at hx
    subst hx
    simp only [rM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [cAct] at hs
    · simp [cMem, exMem, exMemD]
  have hB : Blind [] [tM] 2 exMem exMemD := ⟨by decide, hE⟩
  refine ⟨hB, by decide, by decide, fun h => ?_, ?_, fun h => ?_⟩
  · have := h.2 tX (List.mem_singleton.2 rfl) rfl rfl rX (List.mem_singleton.2 rfl) rfl (cEx, .eq (.lit (.int 1)))
      (by simp [rX]) rfl recL
    revert this; decide
  · exact (via_eq_meet [] [] catS [tM] 2 _ _ (fun _ => getQ) (fun _ => getQ) (person anna) agentA .agent tAccess both
      (slip david) () ⟨fun _ _ => rfl, rfl, rfl⟩ hB (fun _ => true) (fun _ => [payslipRead])).2 ⟨by decide, by decide⟩
  · have := ((via_eq_meet [] [] catS [tM] 2 _ _ (fun _ => getQ) (fun _ => getQ) (person anna) agentA .agent tAccess
      [ledgerRead] (slip david) () ⟨fun _ _ => rfl, rfl, rfl⟩ hB (fun _ => true) (fun _ => [payslipRead])).1 h).2
    exact absurd (this payslipRead (by simp)) (by decide)

/-! ## Stock policy cells

The shared allow condition in own, read-own, read and together tests either
person or agent. The owner allow uses neither kind. As in `anti_of_safe`,
counts must agree and the other delegation cells must be safe. -/

def eitherKind : Col × Cell := (kindCol, .isIn [kindV .person, kindV .agent])

def stockCell (x : Row) (c : Col × Cell) : Bool :=
  safe x c || decide (x.eff = .allow ∧ c.1.src = .req ∧ c.1.f = kindF ∧ c.2 = eitherKind.2)

/-- Stock conditions for a direct person establish the premise of `via_le_direct`. -/
theorem anti_of_stock (credF : List Fld) (keys : List (SetSrc × V)) (cat : Cat) (T : List Table) (res : Res)
    (ex exD : Ex) (base baseD : Req) (u a tok : V) (sA : List V)
    (hB : BaseAgree credF base baseD) (hdom : cat.dom kindCol = some kindDom)
    (hS : ∀ t ∈ T, t.res = res → t.disabled = false → ∀ x ∈ t.rows, x.disabled = false → ∀ c ∈ x.cells,
      dcell credF c = true → stockCell x c = true) (hEx : ExAlike T res ex exD) :
    DAnti credF cat T res ex exD (lower keys base (person u))
      (lower keys baseD (deleg (person u) a .agent tok sA)) := by
  intro t ht hr ht' x hx hx' c hc hd r
  have hs := hS t ht hr ht' x hx hx' c hc hd
  simp only [stockCell, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | ⟨ha, hsrc, hf, hcl⟩
  · let row := { x with cells := [c] }
    let tab : Table := { res := res, rows := [row] }
    have agree := hEx t ht hr ht' x hx hx' c hc
    have one := anti_of_safe credF keys cat [tab] res ex exD base baseD (person u) a .agent tok sA
      hB rfl (by decide) hdom
      (by
        intro t' ht'' _ _ x' hx'' _ c' hc' _
        obtain rfl := List.mem_singleton.mp ht''
        obtain rfl := List.mem_singleton.mp hx''
        obtain rfl := List.mem_singleton.mp hc'
        exact hs)
      (by
        intro t' ht'' _ _ x' hx'' _ c' hc'
        obtain rfl := List.mem_singleton.mp ht''
        obtain rfl := List.mem_singleton.mp hx''
        obtain rfl := List.mem_singleton.mp hc'
        exact agree)
    exact one tab (by simp) rfl rfl row (by simp [tab]) hx' c (by simp [row]) hd r
  · rcases c with ⟨⟨src, f⟩, cl⟩
    change src = .req at hsrc
    change f = kindF at hf
    change cl = _ at hcl
    subst src f cl
    refine ⟨fun _ _ => ?_, fun he => by simp [ha] at he⟩
    simp only [eitherKind, colHolds, reqCell, expand, reduceCtorEq, ite_false, lower_kind]
    rfl

def bothKinds : List Table := [{ res := 2, rows := [{ cells := [eitherKind], eff := .allow }] }]

theorem stock_witness :
    DAnti [] catS bothKinds 2 noEx noEx (lower [] getQ (person david))
      (lower [] getQ (viaA (person david) both)) ∧
    decQ bothKinds getQ (person david) login (2, slip anna) = .allow ∧
    decQ bothKinds getQ (viaA (person david) both) (chk both) (2, slip anna) = .allow ∧
    decQ bothKinds getQ (viaA (person david) []) (chk []) (2, slip anna) = .insufficient [payslipRead] := by
  refine ⟨anti_of_stock [] [] catS bothKinds 2 noEx noEx getQ getQ david agentA tKey both
    ⟨fun _ _ => rfl, rfl, rfl⟩ rfl (by decide) (exAlike_self _ _ _), by decide, by decide, by decide⟩

/-- The five base presets on a resource with all seven ordinary actions.
Optional list, parent and step conditions use the separate cell test above.
The action numbers 90, 91 and 92 stand for update, delete and restore. -/
inductive Preset | owners | own | readOwn | read | together
deriving DecidableEq

def preset (p : Preset) : List Table :=
  let reads := [sGet, sList]
  let edits := [sCreate, .str 90, sPatch]
  let writes := edits ++ [.str 91, .str 92]
  let ownerRow : Row := { cells := [(ownerCol, .eq (.lit (bv true)))], eff := .allow }
  let allRows := fun actions => ({ cells := [eitherKind, (cAct, .isIn actions)], eff := .allow } : Row)
  let ownRows := fun actions => ({ cells := [eitherKind, (cAct, .isIn actions), (cBy, .eq .me)], eff := .allow } : Row)
  let rows := match p with
    | .owners => []
    | .own => [ownRows (reads ++ writes)]
    | .readOwn => [allRows reads, ownRows writes]
    | .read => [allRows reads]
    | .together => [allRows (reads ++ edits)]
  [{ res := 2, rows := ownerRow :: rows }]

/-- For each base preset the checked agent's allowance implies the same
direct allowance on the same record with the same owner and action facts. -/
theorem preset_containment (p : Preset) (base : Req) (u a tok : V) (scopes : List V) (r : Rec)
    (h : decQ (preset p) base (deleg (person u) a .agent tok scopes) (chk scopes) (2, r) = .allow) :
    decQ (preset p) base (person u) login (2, r) = .allow := by
  have same : BaseAgree [] base base := ⟨fun _ _ => rfl, rfl, rfl⟩
  have anti := anti_of_stock [] [] catS (preset p) 2 noEx noEx base base u a tok scopes same rfl
    (by cases p <;> decide) (exAlike_self _ _ _)
  exact via_le_direct [] [] catS (preset p) 2 noEx noEx (fun _ => base) (fun _ => base)
    (person u) a .agent tok scopes r (2, r) same anti (fun _ => true) needA (some login)
    (by intro q hq; cases hq; intro checked; cases checked) h

def allowedBy (base : Req) (creator : V) : List Preset :=
  [Preset.owners, .own, .readOwn, .read, .together].filter fun p =>
    decide (decQ (preset p) base (viaA (person david) both) (chk both)
      (2, fun f => if f = 3 then some creator else none) = .allow)

theorem preset_witness :
    let patch : Req := { f := fun i => if i = 0 then some sPatch else none }
    allowedBy (factOn (some (bv true)) getQ) anna = [.owners, .own, .readOwn, .read, .together] ∧
    allowedBy (factOn (some (bv false)) getQ) anna = [.readOwn, .read, .together] ∧
    allowedBy (factOn (some (bv false)) getQ) david = [.own, .readOwn, .read, .together] ∧
    allowedBy (factOn (some (bv false)) patch) david = [.own, .readOwn, .together] ∧
    allowedBy (factOn (some (bv false)) patch) anna = [.together] := by
  decide

namespace Connection

open Tokens OAuth

/-- Revoking one grant leaves a token of an independent family verifiable
with exactly its old row, at the same instant and audience. -/
theorem independent (E : Env) (s : OSt) (t now : Time) (gid : Nat) (tok : Token) (aud : Aud)
    (r : Tokens.Row) (h : verify E.H s.tok now tok aud = some r) (other : r.family ∉ famsOf s gid) :
    verify E.H (ostep E s t (.unconsent gid)).1.tok now tok aud = some r := by
  have read : lookup s.tok (E.H tok) = some r := by
    unfold verify at h
    split at h <;> try contradiction
    all_goals split at h <;> try contradiction
    all_goals split at h <;> cases h
    all_goals assumption
  simp only [ostep, ostepW]
  split
  · have unchanged : lookup (revokeFams s.tok (famsOf s gid) t) (E.H tok) = some r := by
      unfold lookup revokeFams
      rw [List.find?_map]
      have eq : (fun z : Tokens.Row => decide (z.digest = E.H tok)) ∘ revokeIn (famsOf s gid) t =
          fun z => decide (z.digest = E.H tok) := by
        funext z
        simp [revokeIn]
        split <;> rfl
      rw [eq, show s.tok.rows.find? _ = some r from read]
      simp [revokeIn, other]
    change verify E.H (revokeFams s.tok (famsOf s gid) t) now tok aud = some r
    unfold verify at h ⊢
    rw [unchanged]
    rw [read] at h
    exact h
  · exact h

/-- Read the actor, Via, kind and grant of an authenticated request. -/
structure Access where
  actor : Tokens.Actor
  via : Nat
  kind : Kinds.Kind
  grant : Nat
  deriving DecidableEq

def access (s : OSt) (tok : Token) (a : Aud) : Option Access := do
  let r ← verify E0.H s.tok 10 tok a
  guard (1 ∈ r.scopes)
  let m ← s.issued.find? fun m => m.fam == r.family
  return ⟨r.actor, m.via, m.kind, m.grant⟩

def renewed : OSt := (ostep E0 s1 5 (.base (.refresh gR ['p'] ['q']))).1
def revoked : OSt := (ostep E0 s1 5 (.unconsent 1)).1
def reconnect (s : OSt) (client : Nat) : OSt :=
  orun E0 s [(6, .consent oA alice 2 client [1]), (7, .authorize (areq 2 client 2 ['d'])),
    (8, .redeem { rreq client ['d'] ['v'] with ba := ['p'], br := ['q'] })]
def second : Token := pre .access ++ ['p']

/-- Compare the identity columns of an existing request, then exercise the
approval engine on the same operation, revision and input. The fixture maps
the login to account 1 and its client to 7. -/
def resume (before after : Option Access) : Nat :=
  match before, after with
  | some x, some y =>
    if x.actor = y.actor ∧ x.kind = y.kind then
      ApprovalRequest.runs ApprovalRequest.z0 [
        .request ⟨1, [x.via]⟩ 2 1 500 100, .vote (ApprovalRequest.pp 1) 0 true,
        .run ⟨1, [y.via]⟩ 2 1 500 (some 0) false]
    else 0
  | _, _ => 0

/-- Approval is of an actor, client and kind. Refresh and new consent
preserve these three. A different client or kind fails the match. -/
theorem consent_control :
    let old := access s1 gA 7
    let refresh := access renewed second 7
    let again := access (reconnect revoked 7) second 7
    old = some ⟨userActor alice, 7, .agent, 1⟩ ∧ refresh = old ∧
    access s1 gA 8 = none ∧ access revoked gA 7 = none ∧
    access (reconnect revoked 7) gA 7 = none ∧
    again = some ⟨userActor alice, 7, .agent, 2⟩ ∧
    resume old refresh = 1 ∧ resume old (access revoked gA 7) = 0 ∧ resume old again = 1 ∧
    resume old (some ⟨userActor alice, 8, .agent, 2⟩) = 0 ∧
    resume old (some ⟨userActor alice, 7, .person, 2⟩) = 0 := by
  decide

theorem two_grants :
    let both := reconnect (ostep E0 s1 5 (.register oA { gpt with id := 8 })).1 8
    let one := (ostep E0 both 9 (.unconsent 1)).1
    access both gA 7 ≠ none ∧ access one gA 7 = none ∧
    access both second 7 = some ⟨userActor alice, 8, .agent, 2⟩ ∧
    access one second 7 = access both second 7 := by
  decide

end Connection

/-- Two votes under the same person or the same client count only once.
The same policy and request pass with both distinct. -/
theorem vote_overlap :
    let pair := fun (u via : Nat) => ApprovalRequest.runs ApprovalRequest.z0 [
      .policy 1, .request (ApprovalRequest.pp 3) 2 1 500 100, .vote ⟨1, [7]⟩ 0 true,
      .vote ⟨u, [via]⟩ 0 true, .run (ApprovalRequest.pp 3) 2 1 500 (some 0) false]
    pair 1 8 = 0 ∧ pair 2 7 = 0 ∧ pair 2 8 = 1 := by
  decide

end Z0laws.Delegation

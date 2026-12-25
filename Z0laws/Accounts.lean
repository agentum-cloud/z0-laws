import Z0laws.FlowAuthority
import Z0laws.Offboard
import Z0laws.Unique
import Z0laws.Audit

/-!
# Accounts: no id stands for two sorts of actor (story 18.G5-0, round table 97 decision 5); one account, one ID, and
# the sign-in modes (sections Link and Doors below: stories G5, G5a, round table 97 decisions 1 to 4)

The rule (RT97 §4 step 1, Calvin approved the fix 2026-12-12): "a flow, and everything whose id can stand as an actor,
never takes an id the sender chose". The hole it closes: a create may carry the client's UUID v4 id (z0 docs/schema.md,
`PrepareCreate`), and the primary key is per table, so whoever may create and activate a flow could give it a known
user's id; a run acts as `Principal{Actor: flowID, Kind: service}` (`runPrincipal`), so the run then matches every row on
`$actor.id` of that user and its writes are stamped with the user's id.

Model.
1. Resources are any type `R`; the marker `m : R → Bool` is the schema marker "this resource's record id can stand as
   `Actor` or in `Via`" (data, not a closed list). The laws hold for every marker. The instance `marked` over `Res` is
   z0's today: `user` and `flow` (`Actor`), `apiKey` (`Via` of an agent's key); every other resource, `oauth_client`
   included (its record id is in no Principal), is `data n`.
2. The store `St R` is every record ever created, `(resource, id)`; nothing leaves it (soft delete; 18.29's erase keeps
   a tombstone row).
3. A create `⟨r, body, d⟩` on `r`: `body` the id an outside caller chose, if any (REST, MCP, `/batch`, a flow step, a
   Hook's inner write); `d` the id drawn for it. `step m strict`: a body id on a marked resource is refused when `strict`
   (z0 after G5-0: 400 `invalid_id`); otherwise a body id is kept when the table `r` has no record with it (the old
   rule: per-table primary key); with no body id the record takes `d`. A module's own handler that names the id itself
   (identity draws a new user's id before the create) is a create with no body whose `d` is that module's draw.
4. World (W1): every draw, core's or a module's own, is a UUID v4 never equal to an id already used, in any table
   (`Reach`'s premise `d ∉ ids s`; odds of a collision about 2⁻¹²²). It does not bound the outside caller's body ids.

Laws.
* `actor_tags_disjoint`: for every marker, in every reachable store, two records of marked resources sharing an id are
  of the same resource: the encoding of the coproduct of the marked resources into bare ids is injective. Through
  `disj_step`, at the `create` event.
* `run_never_holds_users_own_rows`: the consequence on the judge (`FlowAuthority`): with two distinct marked resources,
  flows and users, a run of a stored flow acts with an actor that is no stored user's id, and a permission table every
  allow row of which carries `$actor.id eq u` for a stored user `u` refuses every step of it
  (`FlowAuthority.step_holds_nothing`).
* `run_never_owns_users_records`: a step of that run on a record whose owner field (`created_by`) is `u`, judged by a
  table every allow row of which carries `$record.k eq $actor.id` (own-record rows), is refused.

Non-vacuity: `strict_store_reachable` (the three marked resources and a data record holding a user's id: the law is
about marked resources only), `user_row_refuses_flow` and `flow_cannot_own_users_record` (each an instance of its law
in `sW`; the flow's own row, and its own record, still let it pay). Controls: `old_rule_flow_as_user` (the old rule
reaches a flow holding a user's id; its run pays under the user's row and on the user's record, and acts as the user),
`strict_refuses_body_id`, `stale_draw_breaks` (W1 dropped: a draw equal to a user's id breaks the law under the strict
rule too), `unmarked_flow_breaks` (a marker that misses `flow` reaches the same broken store: the marker's
completeness is a Go fact).

What it does NOT say. Nothing about an unmarked resource: a data record may hold a user's id (`strict_store_reachable`);
a row that reads `$record.id` on a data resource is outside the law. Nothing about whether the marker is complete
(`unmarked_flow_breaks`). Nothing about the actors an outside IdP names (`oidc` prefix and `sub`: RT97 G5(a)). A hard
delete that frees an id is not modelled: W1 is over every id ever used, so it is safe only while draws are fresh over
all time (true of UUID v4).

The world the Go must make true (each a test):
* (G1) A create of a marked resource (`flow`, `user`, `api_key`) whose id comes from an outside caller is 400 with the
  fault `/id` `invalid_id` and stores nothing, by every path: REST, MCP, `POST /batch`, a flow step's or a Hook's queued
  Create, `Tx.CreateIfAbsent` and `CreateIfAbsentOn`, any id included (a fresh one, a user's, a flow's). The check sees
  the id as it reaches the insert, so a Hook that sets `rec["id"]` on a marked create is refused too.
* (G2) Only the resource's own module handler may set the id (identity's new user, users.go `newID` passed in
  `rec["id"]` to `CreateIfAbsentOn`), and that id is a fresh UUID v4 from crypto/rand, never request input; core's own
  draw is the same. Sign-up stays 201.
* (G3) A create of an unmarked resource with a chosen id is unchanged (201; one already used in that table is 409).
* (G4) A flow made without an id: a row `$actor.id eq <flow id>` admits its run, a row `$actor.id eq <user id>` refuses
  it, and its writes stamp the flow's id, never the user's.
* (G5) The marker is complete: every resource whose record id is written into `Principal.Actor` or `Principal.Via`
  carries it (a review item for every new writer of either field).
* (W2) A `Via` taken from a field, not a record id (an OAuth client's `client_id` at the token endpoint), is never a
  lower-case UUID v4 (API clients get `randomID(24)`, CIMD a URL) or comes from developer configuration (static
  clients).
-/

namespace Z0laws.Accounts

open Z0laws.Conditions (V Rec)
open Z0laws.Tables
open Z0laws.Sources
open Z0laws.FlowAuthority

section Marker

variable {R : Type} [DecidableEq R]

/-- Every record ever created, `(resource, id)`. -/
abbrev St (R : Type) := List (R × ℕ)

def ids (s : St R) : List ℕ := s.map (·.2)

/-- A create on `r`: the id an outside caller chose (`body`), and the id drawn for it (`d`, core's or the resource's
own module's). -/
structure Create (R : Type) where
  r : R
  body : Option ℕ
  d : ℕ

/-- One create, under the marker `m`. `strict` (z0 after G5-0): a body id on a marked resource is refused. A body id
is otherwise kept when the table `r` has none like it (the old rule); with no body id the record takes the draw. -/
def step (m : R → Bool) (strict : Bool) (s : St R) (c : Create R) : Option (St R) :=
  match c.body with
  | some b => if strict && m c.r then none else if (c.r, b) ∈ s then none else some (s ++ [(c.r, b)])
  | none => if (c.r, c.d) ∈ s then none else some (s ++ [(c.r, c.d)])

/-- The reachable stores, from the empty one; (W1) each create's draw is an id never used. -/
inductive Reach (m : R → Bool) (strict : Bool) : St R → Prop
  | nil : Reach m strict []
  | create {s s' : St R} (c : Create R) : Reach m strict s → c.d ∉ ids s → step m strict s c = some s' →
      Reach m strict s'

/-- Two records of marked resources with one id are of one resource. -/
def Disj (m : R → Bool) (s : St R) : Prop :=
  ∀ r₁ r₂ x, (r₁, x) ∈ s → (r₂, x) ∈ s → m r₁ = true → m r₂ = true → r₁ = r₂

omit [DecidableEq R] in
theorem mem_ids {s : St R} {r : R} {x : ℕ} (h : (r, x) ∈ s) : x ∈ ids s :=
  List.mem_map.2 ⟨_, h, rfl⟩

/-- The `create` event keeps `Disj` under the strict rule and a fresh draw. -/
theorem disj_step (m : R → Bool) (s s' : St R) (c : Create R) (hd : Disj m s) (hf : c.d ∉ ids s)
    (h : step m true s c = some s') : Disj m s' := by
  unfold step at h
  -- the record the create adds: an unmarked one, or one whose id is fresh
  obtain ⟨x, rfl, hx⟩ : ∃ x, s' = s ++ [(c.r, x)] ∧ (m c.r = false ∨ x ∉ ids s) := by
    rcases hb : c.body with _ | b <;> rw [hb] at h <;> simp only at h
    · split at h
      · cases h
      · exact ⟨c.d, (Option.some.inj h).symm, Or.inr hf⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i ha _
          refine ⟨b, (Option.some.inj h).symm, Or.inl ?_⟩
          simpa using ha
  intro r₁ r₂ y h₁ h₂ a₁ a₂
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with h₁ | ⟨e₁, f₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, f₂⟩
  · exact hd _ _ _ h₁ h₂ a₁ a₂
  · subst e₂ f₂
    rcases hx with hx | hx
    · rw [hx] at a₂; cases a₂
    · exact absurd (mem_ids h₁) hx
  · subst e₁ f₁
    rcases hx with hx | hx
    · rw [hx] at a₁; cases a₁
    · exact absurd (mem_ids h₂) hx
  · rw [e₁, e₂]

/-- Rule (RT97 decision 5): "no id stands for two sorts of actor": for every marker `m` (the schema marker "this
resource's id can stand as an actor"), in every store the strict rule reaches, two records of marked resources sharing
an id are of the same resource. -/
theorem actor_tags_disjoint (m : R → Bool) {s : St R} (hs : Reach m true s) : Disj m s := by
  induction hs with
  | nil => intro _ _ _ h; cases h
  | create c _ hf hc ih => exact disj_step m _ _ c ih hf hc

/-- A stored id of the marked resource `fl` is no stored id of the marked resource `us ≠ fl`. -/
theorem ne_of_marked {m : R → Bool} {s : St R} (hs : Reach m true s) {fl us : R} (hfu : fl ≠ us)
    (hmf : m fl = true) (hmu : m us = true) {f u : ℕ} (hf : (fl, f) ∈ s) (hu : (us, u) ∈ s) : f ≠ u :=
  fun h => hfu (actor_tags_disjoint m hs _ _ _ hf (h ▸ hu) hmf hmu)

end Marker

/-- `$actor.id eq u` is a conjunct a run of flow `F ≠ u` never meets. -/
theorem exclC_actor (F u : V) (h : F ≠ u) : exclC F (eqReq actorF u) = true := by
  simp [exclC, eqReq, enc_inj.ne (Ne.symm h)]

/-- Rule (the judge): "a flow never acts as a user": for any marker under which flows `fl` and users `us` are two
marked resources, a stored flow `f` and a stored user `u` of a store the strict rule reaches, the run's actor (the id Go
stamps as `created_by`) is not `u` (the starter, who may be `u`, stays in the chain), and a step of a version of `f`,
judged by a permission table every allow row of which is an `all` carrying `$actor.id eq u`, is refused. -/
theorem run_never_holds_users_own_rows {R : Type} [DecidableEq R] {m : R → Bool} {s : St R} (hs : Reach m true s)
    {fl us : R} (hfu : fl ≠ us) (hmf : m fl = true) (hmu : m us = true) {f u : ℕ} (hf : (fl, f) ∈ s)
    (hu : (us, u) ∈ s) (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) (v : FVer)
    (hv : w.vers[i]? = some v) (hfid : v.fid = .str f) (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC))
    (ht : w.tabs x.c.1 = some (Cond3.perm ins rows))
    (hrows : ∀ a ∈ rows, a.1 = true → ∃ cs, a.2 = .all cs ∧ eqReq actorF (.str u) ∈ cs) :
    (lowerRun keys x.q v.fid r ch).me ≠ some (.str u) ∧ stepOKg sz0 keys w i r ch x = false := by
  have hV : v.fid ≠ .str u := by rw [hfid]; simpa using ne_of_marked hs hfu hmf hmu hf hu
  refine ⟨?_, step_holds_nothing keys w i r ch x v hv ins rows ht ?_⟩
  · rw [(run_never_a_person v.fid r ch keys x.q).2.2.2.1]; simpa using hV
  · refine List.all_eq_true.2 fun a ha => ?_
    rcases hb : a.1
    · simp
    · obtain ⟨cs, hc, hm⟩ := hrows a ha hb
      simp only [Bool.not_true, Bool.false_or, rowExcl, hc, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨_, hm, exclC_actor _ _ hV⟩

/-- `$record.k eq $actor.id`: the own-record conjunct (`k` the record's `created_by`, or any field naming its
owner). -/
def ownEq (k : ℕ) : PC := .cmp .eq (.col (.own k)) (.col (.req actorF))

theorem ownEq_false (env : Cond3.Env) (db : PDB) (rd : Rec) (keys : List (SetSrc × V)) (base : Req) (F r : V)
    (ch : List V) (k : ℕ) (u : V) (hk : rd k = some u) (h : F ≠ u) :
    Cond3.evC env db (runRec true keys base F r ch rd) (runRec true keys base F r ch rd) (ownEq k) = some false := by
  have hA := (run_fields true keys base F r ch).1
  simp [ownEq, Cond3.evC, Cond3.evE, Cond3.cmpV, Cond3.Cmp.test, bindQ, hA, hk, enc_inj.ne (Ne.symm h)]

/-- Rule (the judge, own records): "a flow never owns a user's records": for any marker under which flows `fl` and
users `us` are two marked resources, a stored flow `f` and a stored user `u` of a store the strict rule reaches, a step
of a version of `f` on a record whose field `k` is `u` (the user created it), judged by a permission table every allow
row of which is an `all` carrying `$record.k eq $actor.id`, is refused. -/
theorem run_never_owns_users_records {R : Type} [DecidableEq R] {m : R → Bool} {s : St R} (hs : Reach m true s)
    {fl us : R} (hfu : fl ≠ us) (hmf : m fl = true) (hmu : m us = true) {f u : ℕ} (hf : (fl, f) ∈ s)
    (hu : (us, u) ∈ s) (keys : List (SetSrc × V)) (w : W) (i : Nat) (r : V) (ch : List V) (x : Call) (v : FVer)
    (hv : w.vers[i]? = some v) (hfid : v.fid = .str f) (k : ℕ) (hk : x.rd k = some (.str u))
    (ins : List (Cond3.Inp AF ℕ)) (rows : List (Bool × PC)) (ht : w.tabs x.c.1 = some (Cond3.perm ins rows))
    (hrows : ∀ a ∈ rows, a.1 = true → ∃ cs, a.2 = .all cs ∧ ownEq k ∈ cs) :
    stepOKg sz0 keys w i r ch x = false := by
  have hV : v.fid ≠ .str u := by rw [hfid]; simpa using ne_of_marked hs hfu hmf hmu hf hu
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨t, ht', ha⟩ := ((step_judged_once keys w i r ch x).2.2 v hv).1 h
  rw [ht] at ht'; cases ht'
  refine Cond3.no_match_refuses ins rows w.db _ (fun a ha' he hT => ?_) ha
  obtain ⟨cs, hc, hm⟩ := hrows a ha' he
  rw [hc] at hT
  have hF : ∀ env, Cond3.evC env w.db (runRec true keys x.q v.fid r ch x.rd)
      (runRec true keys x.q v.fid r ch x.rd) (.all cs) = some false := fun env => by
    simp only [Cond3.evC, Cond3.evL_eq, Cond3.allK_false_iff, List.mem_map]
    exact ⟨_, hm, ownEq_false env w.db x.rd keys x.q v.fid r ch k _ hk hV⟩
  exact absurd (hT.symm.trans (hF _)) (by simp)

/-! ## z0's marker today, witnesses and controls -/

/-- The resources of the instance: the three whose record id stands in a Principal today, and any other (`oauth_client`
is one of these: its record id is in no Principal). -/
inductive Res
  | user
  | flow
  | apiKey
  | data (n : ℕ)
  deriving DecidableEq, Repr

/-- z0's marker today (gopls references of `Principal.Actor` and `Via`, z0-wave4 bf36c5aa): `user` and `flow` are
`Actor`, `api_key` is the `Via` of an agent's key. -/
def marked : Res → Bool
  | .data _ => false
  | _ => true

/-- Ana's id (`FlowAuthority.ana = .str 30`) and the flow's (`fF = .str 96`). -/
def sW : St Res := [(.user, 30), (.flow, 96), (.apiKey, 3), (.data 0, 30)]

/-- Witness: "the strict rule reaches a store with a user, a flow, an agent key and a data record that holds the
user's id (chosen in its body)". -/
theorem strict_store_reachable : Reach marked true sW :=
  have h1 : Reach marked true [(.user, 30)] := .create ⟨.user, none, 30⟩ .nil (by decide) (by decide)
  have h2 : Reach marked true [(.user, 30), (.flow, 96)] := .create ⟨.flow, none, 96⟩ h1 (by decide) (by decide)
  have h3 : Reach marked true [(.user, 30), (.flow, 96), (.apiKey, 3)] :=
    .create ⟨.apiKey, none, 3⟩ h2 (by decide) (by decide)
  .create ⟨.data 0, some 30, 5⟩ h3 (by decide) (by decide)

/-- `[(user, 30), (flow, 30)]` breaks `Disj marked`. -/
theorem not_disj_shared : ¬ Disj marked [(.user, 30), (.flow, 30)] := fun h =>
  absurd (h .user .flow 30 (by simp) (by simp) rfl rfl) (by decide)

/-- The state after a table `t` on every resource and a publish of flow `fF`. -/
def wT (t : PT) : W := ⟨[⟨fF, nm, anaP, fun _ => some t⟩], fun _ => some t, fun _ => [], []⟩

/-- Witness (`run_never_holds_users_own_rows`, an instance in `sW`): "flow `fF`'s run under Ana's row `$actor.id eq
ana` is refused, and acts as `fF`; under the flow's own row it pays (the table does not refuse everything); the same
through `wrun`". -/
theorem user_row_refuses_flow :
    stepOKg sz0 [] (wT (tOn ana)) 0 run1 [] xPay = false ∧ stepOKg sz0 [] (wT (tOn fF)) 0 run1 [] xPay = true ∧
    payRun sz0 (tOn ana) [] = some [false] ∧ payRun sz0 (tOn fF) [] = some [true] := by
  refine ⟨(run_never_holds_users_own_rows strict_store_reachable (fl := .flow) (us := .user) (f := 96) (u := 30)
    (by decide) rfl rfl (by decide) (by decide) [] (wT (tOn ana)) 0 run1 [] xPay _ rfl rfl [] _ rfl ?_).2,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro a ha _
  simp only [tOn, List.mem_singleton] at ha
  subst ha
  exact ⟨_, rfl, .tail _ (.head _)⟩

/-- A pay call on a record whose field 5 (`created_by`) is `cb`; the table: pay on one's own record. -/
def xOwn (cb : V) : Call := ⟨(1, 1), rqP, fun j => if j = 5 then some cb else none⟩
def tOwn : PT := Cond3.perm [] [(true, .all [eqReq 0 sPay, ownEq 5])]

/-- Witness (`run_never_owns_users_records`, an instance in `sW`): "flow `fF`'s run on a record Ana created, under
'pay on one's own record', is refused; on a record the flow created it pays". -/
theorem flow_cannot_own_users_record :
    stepOKg sz0 [] (wT tOwn) 0 run1 [] (xOwn ana) = false ∧ stepOKg sz0 [] (wT tOwn) 0 run1 [] (xOwn fF) = true := by
  refine ⟨run_never_owns_users_records strict_store_reachable (fl := .flow) (us := .user) (f := 96) (u := 30)
    (by decide) rfl rfl (by decide) (by decide) [] (wT tOwn) 0 run1 [] (xOwn ana) _ rfl rfl 5 rfl [] _ rfl ?_,
    by decide +kernel⟩
  intro a ha _
  simp only [tOwn, List.mem_singleton] at ha
  subst ha
  exact ⟨_, rfl, .tail _ (.head _)⟩

/-- The old rule's run: a flow made with Ana's id, published and started. -/
def asAnaRun (t : PT) : Option (List Bool) :=
  (wrun sz0 [] w0 [seed t, .publish anaP ana nm, .step 0 run1 [] xPay]).map (·.log)

/-- Control (the hole): "under the old rule a flow created with Ana's id is reached, the store breaks `Disj`, the
flow's run pays under Ana's row, pays on a record Ana created under 'own record', and acts as Ana". -/
theorem old_rule_flow_as_user :
    Reach marked false [(.user, 30), (.flow, 30)] ∧ ¬ Disj marked [(.user, 30), (.flow, 30)] ∧
    asAnaRun (tOn ana) = some [true] ∧
    stepOKg sz0 [] { wT tOwn with vers := [⟨ana, nm, anaP, fun _ => some tOwn⟩] } 0 run1 [] (xOwn ana) = true ∧
    (lowerRun [] xPay.q ana run1 []).me = some ana := by
  have h1 : Reach marked false [(.user, 30)] := .create ⟨.user, none, 30⟩ .nil (by decide) (by decide)
  exact ⟨.create ⟨.flow, some 30, 7⟩ h1 (by decide) (by decide), not_disj_shared, by decide +kernel,
    by decide +kernel, (run_never_a_person ana run1 [] [] xPay.q).2.2.2.1⟩

/-- Control: "the strict rule refuses the same create (400 `invalid_id`), on each of the three marked resources, and
keeps a chosen id on an unmarked one". -/
theorem strict_refuses_body_id :
    step marked true [(.user, 30)] ⟨.flow, some 30, 7⟩ = none ∧ step marked true [] ⟨.user, some 30, 7⟩ = none ∧
    step marked true [] ⟨.apiKey, some 30, 7⟩ = none ∧
    step marked true [] ⟨.data 0, some 30, 7⟩ = some [(.data 0, 30)] := by
  decide

/-- Control (W1): "a draw equal to Ana's id breaks the law under the strict rule too: freshness is load-bearing". -/
theorem stale_draw_breaks :
    step marked true [(.user, 30)] ⟨.flow, none, 30⟩ = some [(.user, 30), (.flow, 30)] ∧
    ¬ Disj marked [(.user, 30), (.flow, 30)] :=
  ⟨by decide, not_disj_shared⟩

/-- A marker that misses `flow`. -/
def noFlow : Res → Bool
  | .flow => false
  | r => marked r

/-- Control (G5, the marker's completeness): "with `flow` unmarked the strict rule reaches a flow holding Ana's id,
which breaks `Disj` over the resources that do stand as actors". -/
theorem unmarked_flow_breaks :
    Reach noFlow true [(.user, 30), (.flow, 30)] ∧ ¬ Disj marked [(.user, 30), (.flow, 30)] :=
  have h1 : Reach noFlow true [(.user, 30)] := .create ⟨.user, none, 30⟩ .nil (by decide) (by decide)
  ⟨.create ⟨.flow, some 30, 7⟩ h1 (by decide) (by decide), not_disj_shared⟩

/-! ## Link: one account, one ID (story G5, round table 97 decisions 1 to 4, plan-w5-g5 §2)

The rule (RT97, Calvin 2026-12-12): "a person has one id; a sign-in through another provider resolves, through a link
table `(issuer, subject) ↦ account`, to that id; a link needs both proofs in one event, an address match never suffices;
a link is a credential, ended by a reset and refused while the account is disabled; an unlinked sign-in is refused, no
account is made by a sign-in".

Model.
1. `link_functional` is stated on `Unique` (the live rows of `login_identities`, fields issuer 0, subject 1, user 2, the
   tuple `[0, 1]`): every command (create, update, patch, delete, restore) in one serial order.
2. The link store `LSt`: the live login families of persons (`fams`, the `sid` family and its user), the challenges
   (`chals`: an `identity.otp` row of purpose `link` bound to a family, a sign-up challenge holding the proof the sign-up
   stored, an invitation token), the links, and every account ever made or seen (`accts`; ids are never reused). `lstep`
   is one SERIALIZABLE transaction (`LCfg.checkAud`, `byEmail`, `newOnly` off: the broken designs). A sign-up or an
   invitation makes a NEW account: it is refused when it names one in `accts`. A proof `LProof` is a token whose
   signature the wrapped verifier checked (W-L2): issuer, subject, nonce, audience. The guard "pair not linked" of
   `link` is the index of `link_functional` (a race: 23505, one retry, 409); `verify` and `accept` over a linked pair
   answer as for a free one and write no link.
3. `linked` is `Linked`'s statement, Go's join: the link of exactly `(iss, sub)`; its own row (`linkRow`: in `Offboard`
   the `Aux` row of id `src` is a grant of the link's user) live (`authAux`: not deleted, made above `cutK` of that user,
   that user enabled); the token's `iat` above that user's `sessions_valid_after`. A password change or reset is
   `Offboard.credReset` (`credentials_changed_at` raised by the floor trigger), a factor reset `factorReset`.
4. `keyed_writes_keep_history` is stated on `Audit`: writes on the keys `K` (the link rows, the user, its cascade
   children) leave the rest as it was; that an unlink or a cascade writes only there is L8 and, on the reference model,
   `Reference.cascade_is_chain`'s frame conjunct.

Laws.
* `link_functional`: two live rows with one `(issuer, subject)` are one row (so one user). Control `no_index_two_users`.
* `link_needs_both`: every link of a reachable store came from one committed event holding, in its pre-state, an unused
  challenge of the link's user and a proof of the link's pair with this API's audience: a `link` from a live family of
  the user with the challenge's nonce, a `verify` of the sign-up challenge that stored the proof, or an `accept` of the
  user's invitation. Witnesses `link_witness`, `door_links_witness`; controls `email_link_takes_over`,
  `forwarded_proof_takes_over`, `accept_by_address_takes_over`.
* `link_pair_unique`: a reachable link store holds at most one link per pair (the link `linked` finds is the only one).
* `door_names_new_account`: a sign-up or an invitation that commits names an account never seen: no family, challenge or
  link of it. Control `signup_existing_takes_over` (the address holder's click links an attacker's IdP to her account).
* `actor_of_account`: the Principal of a linked sign-in is `⟨account, kind, via⟩`, the account the user of a link of
  exactly its pair; in a reachable store two sign-ins that reach one account each hold a link of their exact pair to it,
  each made by an event holding both proofs. Controls `prefix_shares_without_link`, `prefix_not_injective`,
  `bare_sub_acts_as_user` (the old `prefix ++ sub`).
* `unlinked_never_acts`: no link of the exact pair, no actor; an actor is always the user of such a link; after an
  unlink none. Witness `linked_witness`; control `auto_create_breaks`.
* `link_is_grant_aux`, on `linked`: no sign-in acts as a disabled account; links at or below their cut act as nobody
  over a run that widens none of their rows; at the commit of a factor reset or a password reset of `a` every link of
  `a` is dead for good (enables included; the trojan's link dies at the victim's mailed reset); a disable then an enable
  before any reset gives a sign-in issued after the disable its answer back. Controls `unbridged_row_breaks` (the row
  read without its user: a disabled Ana acts), `Offboard.grant_widen_witness` (`NoWiden` is load-bearing where the cut
  does not delete; in z0's design the reset deletes the link in its own transaction, `Offboard.cut_ends_all`).
* `keyed_writes_keep_history`: a frame lemma (no control of its own): the records outside `K` (with their
  `created_by`) keep their values, and the audit rows of before (with their actors) are kept, a prefix.

What it does NOT say. Who may link (the rows: `$request.auth_age`, the kinds); StepUp's age (`fams` is "live and fresh");
expiry of challenges; the skew between the IdP's `iat` clock and the database's `sessions_valid_after` (a Go test).

The world the Go must make true (each a PostgreSQL or Go test):
* (L1) the unique index on live `(issuer, subject)`; two concurrent links of one pair: 201 and 409; exact match.
* (L2) the create of a `login_identity` is refused but from identity's handler; the link override, in one SERIALIZABLE
  Do as the person: the caller's family live (`sid`, StepUp 600), the challenge of purpose `link`, of that family, of
  the caller, unused, marked used in the same transaction; the proof's `nonce` equal to it and its `aud` holding
  `Config.Resource` (refused: another login's nonce, a replayed nonce, a wrong `aud`).
* (L3) the IdP sign-up stores `(link_issuer, link_subject)` on the challenge only after the `aud` check; the verify
  creates the link in the code's Do; the accept checks `aud` and links in the token's Do; a linked pair: the same 202.
  An IdP sign-up always makes a new account: an address already in use gets the same 202 and no challenge naming the
  existing account (test). An accept with a proof links only the user its own Do created (`CreateIfAbsentOn` made it);
  for an existing user it links nothing and answers the same.
* (L4) no path links by address, and no door picks the account by the proof's address (test: an address match alone
  links nothing).
* (L5) `Linked`: one statement, one join on the link's own row: exact pair; that row's user live and enabled; `iat`
  above that user's `sessions_valid_after`; the row's `created_at` above that user's `cutK`; no link is
  `ErrInvalidToken`; `Actor` is the user's id; `Kind`, `Via`, `CheckScopes` kept. Test: an IdP `iat` a few seconds
  ahead of the database clock (the skew is not modelled).
* (L6) `issued_max(user)` includes `login_identities.created_at` (the floor), and a password change or reset raises
  `credentials_changed_at` by the same trigger (`credReset`), so a reset ends a link a leading clock made. Tests: a
  link dies at its user's password reset and at its user's factor reset.
* (L7) a link is never updated or restored (`Immutable`, the Hook refuses a restore): `NoWiden`.
* (L8) an unlink is the engine's delete (judged, audited); the user's delete cascades its links; no edge or FK on
  `created_by`, writers or the audit's actor.
* (W-L1) a nonce is drawn by crypto/rand and shown once to the caller's session; (W-L2) the wrapped verifier checks the
  IdP's signature, so a proof of `(iss, sub)` comes from that identity's holder; (W-L3) the sign-up code and the
  invitation token (the account proofs of `verify` and `accept`) are drawn by crypto/rand and delivered only to the
  address, never in an answer.
-/

section Link

/-- Fields of `login_identities` in `Unique`: issuer 0, subject 1, user 2. Rule (RT97 law 1): "`(issuer, subject) ↦
user` is a function in every reachable store, races included": two live rows of one non-NULL pair are one row. -/
theorem link_functional {s : Z0Laws.Unique.St} (hs : Z0Laws.Unique.Reach Z0Laws.Unique.Checks.all [[0, 1]] s)
    {a b : ℕ} {ra rb : Z0Laws.Unique.Rec} (ha : s a = some ra) (hb : s b = some rb) (hla : ra.live = true)
    (hlb : rb.live = true) (h0 : ra.vals 0 ≠ none) (h1 : ra.vals 1 ≠ none) (hi : ra.vals 0 = rb.vals 0)
    (hj : ra.vals 1 = rb.vals 1) : a = b ∧ ra.vals 2 = rb.vals 2 := by
  have hab : a = b := by
    by_contra hne
    refine Z0Laws.Unique.reachable_inv hs [0, 1] (by simp) a b ra rb hne ha hb hla hlb ⟨?_, ?_⟩
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> assumption
    · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> assumption
  subst hab; rw [ha] at hb; cases hb; exact ⟨rfl, rfl⟩

/-- Ana's row and Mallory's: one pair `(100, 42)`, two users. -/
def vAna : ℕ → Option ℕ := fun f => if f = 0 then some 100 else if f = 1 then some 42 else if f = 2 then some 1 else none
def vMal : ℕ → Option ℕ := fun f => if f = 0 then some 100 else if f = 1 then some 42 else if f = 2 then some 2 else none

/-- Control (L1): "without the index two live rows of one pair name two users": the store `link_functional` excludes is
reached when the tuple is not declared. -/
theorem no_index_two_users :
    ∃ s, Z0Laws.Unique.Reach Z0Laws.Unique.Checks.all [] s ∧ s 1 = some ⟨true, vAna⟩ ∧ s 2 = some ⟨true, vMal⟩ ∧
      vAna 2 ≠ vMal 2 := by
  refine ⟨_, .step (.create 2 vMal) (.step (.create 1 vAna) .empty), ?_, ?_, by decide⟩ <;>
    simp [Z0Laws.Unique.step, Z0Laws.Unique.commit, Z0Laws.Unique.Free, Z0Laws.Unique.write, Z0Laws.Unique.empty]

open Z0laws.Tokens (Actor Time)
open Z0laws.Offboard (OCfg OSt OEv Aux authAux cutK orun ostep AllGc)

/-- A proof from the outside IdP (its signature checked): issuer, subject, nonce, audience, and the address it asserts
(read only by the broken design `byEmail`). -/
structure LProof where
  iss : ℕ
  sub : ℕ
  nonce : Option ℕ
  aud : ℕ
  email : ℕ
  deriving DecidableEq, Repr

/-- What a challenge proves of its account: a `start_link` nonce, the mailed code of the challenge that made the
account, a pending invitation's token. -/
inductive LPurp | link | signup | invite
  deriving DecidableEq, Repr

/-- A challenge: its id (the nonce, the code, the token), purpose, account, the login family it is bound to (`link`), the
proof the sign-up stored, and whether it was used. -/
structure LChal where
  id : ℕ
  purp : LPurp
  user : Actor
  fam : ℕ
  prf : Option LProof
  used : Bool
  deriving DecidableEq, Repr

/-- A link: the pair, the account, the challenge it consumed (also its `Aux` id in `Offboard`). -/
structure LLink where
  iss : ℕ
  sub : ℕ
  user : Actor
  src : ℕ
  deriving DecidableEq, Repr

/-- The store: live login families, challenges, links, and every account ever made or seen (`accts`: an account id is
never reused, so a deleted one stays). -/
structure LSt where
  fams : List (ℕ × Actor)
  chals : List LChal
  links : List LLink
  accts : List Actor
  deriving DecidableEq, Repr

inductive LEv
  /-- A person's own login (password, passkey) opens family `f`. -/
  | login (f : ℕ) (u : Actor)
  /-- The family ends (logout, `end_sessions`, or too old for the StepUp). -/
  | logout (f : ℕ)
  /-- `POST /users/{id}/start_link` from family `f`: nonce `n`. -/
  | start (f n : ℕ)
  /-- `POST /login_identities` from family `f` with proof `p`. -/
  | link (f : ℕ) (p : LProof)
  /-- The IdP sign-up door (G5a P2): a new account `u`, its mailed code `n`, the proof stored on the challenge. -/
  | signup (u : Actor) (n : ℕ) (p : LProof)
  /-- The mailed code `n` presented. -/
  | verify (n : ℕ)
  /-- An invitation for a new account `u`, token `n`. -/
  | invite (u : Actor) (n : ℕ)
  /-- The invitation `n` accepted with proof `p`. -/
  | accept (n : ℕ) (p : LProof)
  /-- `DELETE /login_identities/{id}`. -/
  | unlink (i j : ℕ)
  /-- The user's delete: the cascade ends its links and sessions. -/
  | drop (u : Actor)
  /-- The broken design: a link by a matching address. -/
  | emailLink (u : Actor) (p : LProof)
  deriving DecidableEq, Repr

/-- The deploy: this API's audience (`Config.Resource`), and the broken designs (`checkAud` off; `byEmail`: a link by
address, and an accept that picks the account by the proof's address; `newOnly` off: a door may name an existing
account). -/
structure LCfg where
  api : ℕ
  checkAud : Bool := true
  byEmail : Bool := false
  mail : List (Actor × ℕ) := []
  newOnly : Bool := true

def famUser (s : LSt) (f : ℕ) : Option Actor := (s.fams.find? (fun p => decide (p.1 = f))).map (·.2)
def chalOf (s : LSt) (n : ℕ) : Option LChal := s.chals.find? (fun c => decide (c.id = n))
def useChal (s : LSt) (n : ℕ) : List LChal := s.chals.map (fun c => if c.id = n then { c with used := true } else c)
def paired (s : LSt) (i j : ℕ) : Bool := s.links.any (fun l => decide (l.iss = i ∧ l.sub = j))
def audOk (g : LCfg) (p : LProof) : Bool := !g.checkAud || decide (p.aud = g.api)
/-- A door's link: none when the pair is linked (the same answer, nothing written). -/
def addLink (s : LSt) (p : LProof) (u : Actor) (n : ℕ) : List LLink :=
  if paired s p.iss p.sub then s.links else s.links ++ [⟨p.iss, p.sub, u, n⟩]
/-- The account an accept links: the invitation's (the broken `byEmail`: the account of the proof's address). -/
def acctOf (g : LCfg) (c : LChal) (p : LProof) : Actor :=
  if g.byEmail then ((g.mail.find? (fun m => decide (m.2 = p.email))).map (·.1)).getD c.user else c.user

/-- One committed transaction; `none` is a refusal (nothing written). -/
def lstep (g : LCfg) (s : LSt) : LEv → Option LSt
  | .login f u => if (famUser s f).isNone then some { s with fams := s.fams ++ [(f, u)], accts := s.accts.insert u }
      else none
  | .logout f => some { s with fams := s.fams.filter (fun p => decide (p.1 ≠ f)) }
  | .start f n => match famUser s f, chalOf s n with
    | some u, none => some { s with chals := s.chals ++ [⟨n, .link, u, f, none, false⟩] }
    | _, _ => none
  | .link f p => match famUser s f, p.nonce with
    | some u, some n => match chalOf s n with
      | some c =>
        if c.purp = .link ∧ c.fam = f ∧ c.user = u ∧ c.used = false ∧ audOk g p = true ∧ paired s p.iss p.sub = false
        then some { s with chals := useChal s n, links := s.links ++ [⟨p.iss, p.sub, u, n⟩] } else none
      | none => none
    | _, _ => none
  | .signup u n p => if (chalOf s n).isNone ∧ audOk g p = true ∧ (g.newOnly = true → u ∉ s.accts)
      then some { s with chals := s.chals ++ [⟨n, .signup, u, 0, some p, false⟩], accts := s.accts.insert u } else none
  | .verify n => match chalOf s n with
    | some c => if c.purp = .signup ∧ c.used = false then
        some { s with chals := useChal s n, links := match c.prf with
          | some p => addLink s p c.user n
          | none => s.links }
      else none
    | none => none
  | .invite u n => if (chalOf s n).isNone ∧ (g.newOnly = true → u ∉ s.accts)
      then some { s with chals := s.chals ++ [⟨n, .invite, u, 0, none, false⟩], accts := s.accts.insert u } else none
  | .accept n p => match chalOf s n with
    | some c => if c.purp = .invite ∧ c.used = false ∧ audOk g p = true
        then some { s with chals := useChal s n, links := addLink s p (acctOf g c p) n } else none
    | none => none
  | .unlink i j => some { s with links := s.links.filter (fun l => !decide (l.iss = i ∧ l.sub = j)) }
  | .drop u => some { s with links := s.links.filter (fun l => decide (l.user ≠ u)),
                             fams := s.fams.filter (fun p => decide (p.2 ≠ u)) }
  | .emailLink u p => if g.byEmail = true ∧ (u, p.email) ∈ g.mail ∧ audOk g p = true ∧ paired s p.iss p.sub = false
      then some { s with links := s.links ++ [⟨p.iss, p.sub, u, 0⟩] } else none

/-- The committed events, each with the state it ran on, from the empty store. -/
inductive LReach (g : LCfg) : List (LSt × LEv) → LSt → Prop
  | nil : LReach g [] ⟨[], [], [], []⟩
  | step {tr : List (LSt × LEv)} {s s' : LSt} (e : LEv) : LReach g tr s → lstep g s e = some s' →
      LReach g (tr ++ [(s, e)]) s'

/-- Event `e` on state `s0` holds both proofs of link `l`: an unused challenge of `l`'s account (the account proof) and
a proof of `l`'s pair with this API's audience bound to it (the identity proof). -/
def Both (g : LCfg) (s0 : LSt) (e : LEv) (l : LLink) : Prop :=
  ∃ c ∈ s0.chals, c.id = l.src ∧ c.used = false ∧ c.user = l.user ∧
    ∃ p : LProof, p.iss = l.iss ∧ p.sub = l.sub ∧ p.aud = g.api ∧
      ((e = .link c.fam p ∧ c.purp = .link ∧ p.nonce = some c.id ∧ (c.fam, l.user) ∈ s0.fams) ∨
       (e = .verify c.id ∧ c.purp = .signup ∧ c.prf = some p) ∨
       (e = .accept c.id p ∧ c.purp = .invite))

def LInv (g : LCfg) (tr : List (LSt × LEv)) (s : LSt) : Prop :=
  (∀ l ∈ s.links, ∃ x ∈ tr, Both g x.1 x.2 l) ∧ ∀ c ∈ s.chals, ∀ p, c.prf = some p → p.aud = g.api

theorem chal_mem {s : LSt} {n : ℕ} {c : LChal} (h : chalOf s n = some c) : c ∈ s.chals ∧ c.id = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem famUser_mem {s : LSt} {f : ℕ} {u : Actor} (h : famUser s f = some u) : (f, u) ∈ s.fams := by
  unfold famUser at h
  cases hx : s.fams.find? (fun p => decide (p.1 = f)) with
  | none => simp [hx] at h
  | some q =>
    obtain ⟨a, b⟩ := q
    simp only [hx, Option.map_some, Option.some.injEq] at h
    subst h
    have ha : a = f := by simpa using List.find?_some hx
    subst ha
    exact List.mem_of_find?_eq_some hx

theorem useChal_prf {s : LSt} {n : ℕ} {c : LChal} (h : c ∈ useChal s n) : ∃ c0 ∈ s.chals, c.prf = c0.prf := by
  obtain ⟨c0, h0, rfl⟩ := List.mem_map.1 h
  exact ⟨c0, h0, by split <;> rfl⟩

theorem audOk_true {g : LCfg} (hg : g.checkAud = true) {p : LProof} (h : audOk g p = true) : p.aud = g.api := by
  simpa [audOk, hg] using h

theorem lstep_inv {g : LCfg} (hg : g.checkAud = true) (hb : g.byEmail = false) {tr : List (LSt × LEv)} {s s' : LSt}
    {e : LEv} (hi : LInv g tr s) (h : lstep g s e = some s') : LInv g (tr ++ [(s, e)]) s' := by
  obtain ⟨hl, hc⟩ := hi
  have old : ∀ l ∈ s.links, ∃ x ∈ tr ++ [(s, e)], Both g x.1 x.2 l := fun l h' => by
    obtain ⟨x, hx, hB⟩ := hl l h'
    exact ⟨x, List.mem_append_left _ hx, hB⟩
  have now : ∀ l, Both g s e l → ∃ x ∈ tr ++ [(s, e)], Both g x.1 x.2 l := fun l hB =>
    ⟨(s, e), List.mem_append_right _ (List.mem_singleton_self _), hB⟩
  have hus : ∀ n, ∀ c ∈ useChal s n, ∀ p, c.prf = some p → p.aud = g.api := fun n c h' p hp => by
    obtain ⟨c0, h0, he⟩ := useChal_prf h'
    exact hc c0 h0 p (he ▸ hp)
  have hadd : ∀ p u n, Both g s e ⟨p.iss, p.sub, u, n⟩ →
      ∀ l ∈ addLink s p u n, ∃ x ∈ tr ++ [(s, e)], Both g x.1 x.2 l := by
    intro p u n hB l hl'
    unfold addLink at hl'
    split at hl'
    · exact old l hl'
    · rcases List.mem_append.1 hl' with h' | h'
      · exact old l h'
      · rw [List.mem_singleton.1 h']; exact now _ hB
  cases e with
  | login f u => simp only [lstep] at h; split_ifs at h; cases h; exact ⟨old, hc⟩
  | logout f => simp only [lstep] at h; cases h; exact ⟨old, hc⟩
  | start f n =>
    cases hu : famUser s f with
    | none => simp [lstep, hu] at h
    | some u =>
      cases hcn : chalOf s n with
      | some c => simp [lstep, hu, hcn] at h
      | none =>
        simp only [lstep, hu, hcn] at h; cases h
        refine ⟨old, fun c hc' q hq => ?_⟩
        rcases List.mem_append.1 hc' with h' | h'
        · exact hc c h' q hq
        · rw [List.mem_singleton.1 h'] at hq; cases hq
  | link f p =>
    cases hu : famUser s f with
    | none => simp [lstep, hu] at h
    | some u =>
      cases hn : p.nonce with
      | none => simp [lstep, hu, hn] at h
      | some n =>
        cases hcn : chalOf s n with
        | none => simp [lstep, hu, hn, hcn] at h
        | some c =>
          simp only [lstep, hu, hn, hcn] at h
          split_ifs at h with hcond
          cases h
          obtain ⟨hp, hf, hcu, hused, ha, -⟩ := hcond
          obtain ⟨hcm, hcid⟩ := chal_mem hcn
          refine ⟨fun l hl' => ?_, hus n⟩
          rcases List.mem_append.1 hl' with h' | h'
          · exact old l h'
          · rw [List.mem_singleton.1 h']
            refine now _ ⟨c, hcm, hcid, hused, hcu, p, rfl, rfl, audOk_true hg ha, .inl ⟨?_, hp, ?_, ?_⟩⟩
            · rw [hf]
            · rw [hn, hcid]
            · rw [hf]; exact famUser_mem hu
  | signup u n p =>
    simp only [lstep] at h; split_ifs at h with hcond; cases h
    refine ⟨old, fun c hc' q hq => ?_⟩
    rcases List.mem_append.1 hc' with h' | h'
    · exact hc c h' q hq
    · rw [List.mem_singleton.1 h'] at hq; cases hq; exact audOk_true hg hcond.2.1
  | verify n =>
    cases hcn : chalOf s n with
    | none => simp [lstep, hcn] at h
    | some c =>
      simp only [lstep, hcn] at h; split_ifs at h with hcond; cases h
      obtain ⟨hcm, hcid⟩ := chal_mem hcn
      refine ⟨fun l hl' => ?_, hus n⟩
      cases hp : c.prf with
      | none => simp only [hp] at hl'; exact old l hl'
      | some p =>
        simp only [hp] at hl'
        exact hadd p c.user n ⟨c, hcm, hcid, hcond.2, rfl, p, rfl, rfl, hc c hcm p hp,
          .inr (.inl ⟨by rw [hcid], hcond.1, hp⟩)⟩ l hl'
  | invite u n =>
    simp only [lstep] at h; split_ifs at h; cases h
    refine ⟨old, fun c hc' q hq => ?_⟩
    rcases List.mem_append.1 hc' with h' | h'
    · exact hc c h' q hq
    · rw [List.mem_singleton.1 h'] at hq; cases hq
  | accept n p =>
    cases hcn : chalOf s n with
    | none => simp [lstep, hcn] at h
    | some c =>
      simp only [lstep, hcn] at h; split_ifs at h with hcond; cases h
      obtain ⟨hcm, hcid⟩ := chal_mem hcn
      rw [show acctOf g c p = c.user by simp [acctOf, hb]]
      exact ⟨hadd p c.user n ⟨c, hcm, hcid, hcond.2.1, rfl, p, rfl, rfl, audOk_true hg hcond.2.2,
        .inr (.inr ⟨by rw [hcid], hcond.1⟩)⟩, hus n⟩
  | unlink i j => simp only [lstep] at h; cases h; exact ⟨fun l hl' => old l (List.mem_of_mem_filter hl'), hc⟩
  | drop u => simp only [lstep] at h; cases h; exact ⟨fun l hl' => old l (List.mem_of_mem_filter hl'), hc⟩
  | emailLink u p => simp [lstep, hb] at h

theorem lreach_inv {g : LCfg} (hg : g.checkAud = true) (hb : g.byEmail = false) {tr : List (LSt × LEv)} {s : LSt}
    (hs : LReach g tr s) : LInv g tr s := by
  induction hs with
  | nil => exact ⟨fun l h => by simp at h, fun c h => by simp at h⟩
  | step e _ h ih => exact lstep_inv hg hb ih h

/-- Rule (RT97 law 2, H2): "a link needs both proofs in one event; an address match never suffices": in every store
z0's rules reach, every link `l` came from one committed event `x.2` that, on its pre-state `x.1`, held an unused
challenge of `l`'s account and a proof of `l`'s pair with this API's audience: a `link` from a live family of that
account carrying the challenge's nonce, a `verify` of the sign-up challenge that stored the proof, or an `accept` of
that account's invitation. -/
theorem link_needs_both {g : LCfg} (hg : g.checkAud = true) (hb : g.byEmail = false) {tr : List (LSt × LEv)}
    {s : LSt} (hs : LReach g tr s) : ∀ l ∈ s.links, ∃ x ∈ tr, Both g x.1 x.2 l :=
  (lreach_inv hg hb hs).1

/-- Every family, challenge and link names a known account; no two links share a pair. -/
def LOk (s : LSt) : Prop :=
  (∀ q ∈ s.fams, q.2 ∈ s.accts) ∧ (∀ c ∈ s.chals, c.user ∈ s.accts) ∧ (∀ l ∈ s.links, l.user ∈ s.accts) ∧
  s.links.Pairwise (fun a b => ¬ (a.iss = b.iss ∧ a.sub = b.sub))

theorem useChal_user {s : LSt} {n : ℕ} {c : LChal} (h : c ∈ useChal s n) : ∃ c0 ∈ s.chals, c.user = c0.user := by
  obtain ⟨c0, h0, rfl⟩ := List.mem_map.1 h
  exact ⟨c0, h0, by split <;> rfl⟩

theorem addLink_ok {s : LSt} {A : List Actor} (p : LProof) {u : Actor} (n : ℕ) (hl : ∀ l ∈ s.links, l.user ∈ A)
    (hu : u ∈ A) (hP : s.links.Pairwise (fun a b => ¬ (a.iss = b.iss ∧ a.sub = b.sub))) :
    (∀ l ∈ addLink s p u n, l.user ∈ A) ∧
      (addLink s p u n).Pairwise (fun a b => ¬ (a.iss = b.iss ∧ a.sub = b.sub)) := by
  unfold addLink
  split
  · exact ⟨hl, hP⟩
  · rename_i hp
    simp only [paired, List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at hp
    refine ⟨fun l h' => ?_, List.pairwise_append.2 ⟨hP, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.1 h' with h' | h'
      · exact hl l h'
      · rw [List.mem_singleton.1 h']; exact hu
    · rw [List.mem_singleton.1 hb]; exact fun h => hp a ha h.1 h.2

theorem lstep_ok {g : LCfg} (hb : g.byEmail = false) {s s' : LSt} {e : LEv} (hi : LOk s) (h : lstep g s e = some s') :
    LOk s' := by
  obtain ⟨hf, hc, hl, hP⟩ := hi
  have ins : ∀ (u : Actor) (A : List Actor) (v : Actor), v ∈ A → v ∈ A.insert u := fun u A v hv =>
    List.mem_insert_of_mem hv
  cases e with
  | login f u =>
    simp only [lstep] at h; split_ifs at h; cases h
    refine ⟨fun q hq => ?_, fun c h' => ins _ _ _ (hc c h'), fun l h' => ins _ _ _ (hl l h'), hP⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact ins _ _ _ (hf q hq)
    · rw [List.mem_singleton.1 hq]; exact List.mem_insert_self
  | logout f => simp only [lstep] at h; cases h; exact ⟨fun q hq => hf q (List.mem_of_mem_filter hq), hc, hl, hP⟩
  | start f n =>
    cases hu : famUser s f with
    | none => simp [lstep, hu] at h
    | some u =>
      cases hcn : chalOf s n with
      | some c => simp [lstep, hu, hcn] at h
      | none =>
        simp only [lstep, hu, hcn] at h; cases h
        refine ⟨hf, fun c h' => ?_, hl, hP⟩
        rcases List.mem_append.1 h' with h' | h'
        · exact hc c h'
        · rw [List.mem_singleton.1 h']; exact hf (f, u) (famUser_mem hu)
  | link f p =>
    cases hu : famUser s f with
    | none => simp [lstep, hu] at h
    | some u =>
      cases hn : p.nonce with
      | none => simp [lstep, hu, hn] at h
      | some n =>
        cases hcn : chalOf s n with
        | none => simp [lstep, hu, hn, hcn] at h
        | some c =>
          simp only [lstep, hu, hn, hcn] at h
          split_ifs at h with hcond
          cases h
          have hfree : paired s p.iss p.sub = false := hcond.2.2.2.2.2
          have hadd : s.links ++ [⟨p.iss, p.sub, u, n⟩] = addLink s p u n := by simp [addLink, hfree]
          refine ⟨hf, fun c' h' => ?_, ?_⟩
          · obtain ⟨c0, h0, he⟩ := useChal_user h'; rw [he]; exact hc c0 h0
          · rw [hadd]; exact addLink_ok p n hl (hf (f, u) (famUser_mem hu)) hP
  | signup u n p =>
    simp only [lstep] at h; split_ifs at h; cases h
    refine ⟨fun q hq => ins _ _ _ (hf q hq), fun c h' => ?_, fun l h' => ins _ _ _ (hl l h'), hP⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact ins _ _ _ (hc c h')
    · rw [List.mem_singleton.1 h']; exact List.mem_insert_self
  | verify n =>
    cases hcn : chalOf s n with
    | none => simp [lstep, hcn] at h
    | some c =>
      simp only [lstep, hcn] at h; split_ifs at h; cases h
      have huc : ∀ c' ∈ useChal s n, c'.user ∈ s.accts := fun c' h' => by
        obtain ⟨c0, h0, he⟩ := useChal_user h'; rw [he]; exact hc c0 h0
      cases hp : c.prf with
      | none => exact ⟨hf, huc, hl, hP⟩
      | some p =>
        obtain ⟨k1, k2⟩ := addLink_ok p n hl (hc c (chal_mem hcn).1) hP
        exact ⟨hf, huc, k1, k2⟩
  | invite u n =>
    simp only [lstep] at h; split_ifs at h; cases h
    refine ⟨fun q hq => ins _ _ _ (hf q hq), fun c h' => ?_, fun l h' => ins _ _ _ (hl l h'), hP⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact ins _ _ _ (hc c h')
    · rw [List.mem_singleton.1 h']; exact List.mem_insert_self
  | accept n p =>
    cases hcn : chalOf s n with
    | none => simp [lstep, hcn] at h
    | some c =>
      simp only [lstep, hcn] at h; split_ifs at h; cases h
      rw [show acctOf g c p = c.user by simp [acctOf, hb]]
      obtain ⟨k1, k2⟩ := addLink_ok p n hl (hc c (chal_mem hcn).1) hP
      exact ⟨hf, fun c' h' => by obtain ⟨c0, h0, he⟩ := useChal_user h'; rw [he]; exact hc c0 h0, k1, k2⟩
  | unlink i j =>
    simp only [lstep] at h; cases h
    exact ⟨hf, hc, fun l h' => hl l (List.mem_of_mem_filter h'), hP.filter _⟩
  | drop u =>
    simp only [lstep] at h; cases h
    exact ⟨fun q hq => hf q (List.mem_of_mem_filter hq), hc, fun l h' => hl l (List.mem_of_mem_filter h'),
      hP.filter _⟩
  | emailLink u p => simp [lstep, hb] at h

theorem lreach_ok {g : LCfg} (hb : g.byEmail = false) {tr : List (LSt × LEv)} {s : LSt} (hs : LReach g tr s) :
    LOk s := by
  induction hs with
  | nil => exact ⟨fun q h => by simp at h, fun c h => by simp at h, fun l h => by simp at h, List.Pairwise.nil⟩
  | step e _ h ih => exact lstep_ok hb ih h

theorem pair_eq : ∀ {L : List LLink}, L.Pairwise (fun a b => ¬ (a.iss = b.iss ∧ a.sub = b.sub)) →
    ∀ a ∈ L, ∀ b ∈ L, a.iss = b.iss → a.sub = b.sub → a = b
  | [], _, a, ha, _, _, _, _ => by cases ha
  | x :: xs, hP, a, ha, b, hb, h1, h2 => by
    rw [List.pairwise_cons] at hP
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd ⟨h1, h2⟩ (hP.1 b hb')
    · exact absurd ⟨h1.symm, h2.symm⟩ (hP.1 a ha')
    · exact pair_eq hP.2 a ha' b hb' h1 h2

/-- Rule (RT97 law 1, on the link store; L2 of the review): "a reachable store holds at most one link per pair", so the
link `linked` finds is the only one. -/
theorem link_pair_unique {g : LCfg} (hb : g.byEmail = false) {tr : List (LSt × LEv)} {s : LSt}
    (hs : LReach g tr s) : ∀ l1 ∈ s.links, ∀ l2 ∈ s.links, l1.iss = l2.iss → l1.sub = l2.sub → l1 = l2 :=
  pair_eq (lreach_ok hb hs).2.2.2

/-- Rule (M3 of the review; Calvin 2026-12-12, "email equality never links"): "a door names only a new account": a
sign-up or an invitation that commits names an account the store has never seen, so no family, challenge or link of
it exists, and the link it may make goes to an account the IdP proof's holder made. -/
theorem door_names_new_account {g : LCfg} (hn : g.newOnly = true) (hb : g.byEmail = false)
    {tr : List (LSt × LEv)} {s s' : LSt} (hs : LReach g tr s) {u : Actor} {n : ℕ} {p : LProof} {e : LEv}
    (he : e = .signup u n p ∨ e = .invite u n) (h : lstep g s e = some s') :
    u ∉ s.accts ∧ (∀ q ∈ s.fams, q.2 ≠ u) ∧ (∀ c ∈ s.chals, c.user ≠ u) ∧ (∀ l ∈ s.links, l.user ≠ u) := by
  have hu : u ∉ s.accts := by
    rcases he with rfl | rfl
    · simp only [lstep] at h; split_ifs at h with hc; exact hc.2.2 hn
    · simp only [lstep] at h; split_ifs at h with hc; exact hc.2 hn
  obtain ⟨hf, hc, hl, -⟩ := lreach_ok hb hs
  exact ⟨hu, fun q hq e => hu (e ▸ hf q hq), fun c h' e => hu (e ▸ hc c h'), fun l h' e => hu (e ▸ hl l h')⟩

/-! ### Witnesses and controls of the link -/

def g7 : LCfg := { api := 7 }
/-- Ana (`Offboard.A`) and Mallory. -/
def mal : Actor := ['m']
def pA : LProof := ⟨100, 42, some 10, 7, 0⟩
def L0 : LSt := ⟨[], [], [], []⟩
def L1 : LSt := ⟨[(1, Offboard.A)], [], [], [Offboard.A]⟩
def L2 : LSt := ⟨[(1, Offboard.A)], [⟨10, .link, Offboard.A, 1, none, false⟩], [], [Offboard.A]⟩
def L3 : LSt :=
  ⟨[(1, Offboard.A)], [⟨10, .link, Offboard.A, 1, none, true⟩], [⟨100, 42, Offboard.A, 10⟩], [Offboard.A]⟩

/-- Witness (`link_needs_both`, the `link` door): "Ana logs in, starts a link, and links Google's `(100, 42)` with a
proof carrying her nonce and this API's audience"; refused: the nonce replayed, Mallory's login presenting Ana's nonce,
a wrong audience, the pair already linked (Mallory's own nonce), a link by address. -/
theorem link_witness :
    LReach g7 [(L0, .login 1 Offboard.A), (L1, .start 1 10), (L2, .link 1 pA)] L3 ∧
    lstep g7 L3 (.link 1 ⟨100, 43, some 10, 7, 0⟩) = none ∧
    lstep g7 ⟨[(1, Offboard.A), (2, mal)], L2.chals, [], [Offboard.A, mal]⟩ (.link 2 ⟨100, 43, some 10, 7, 0⟩) =
      none ∧
    lstep g7 L2 (.link 1 ⟨100, 42, some 10, 9, 0⟩) = none ∧
    lstep g7 ⟨[(1, Offboard.A), (2, mal)], L3.chals ++ [⟨11, .link, mal, 2, none, false⟩], L3.links,
      [Offboard.A, mal]⟩
      (.link 2 ⟨100, 42, some 11, 7, 0⟩) = none ∧
    lstep g7 L0 (.emailLink Offboard.A ⟨100, 42, none, 7, 0⟩) = none := by
  have h1 : LReach g7 [(L0, .login 1 Offboard.A)] L1 := .step (tr := []) _ .nil (by decide)
  have h2 : LReach g7 [(L0, .login 1 Offboard.A), (L1, .start 1 10)] L2 := .step _ h1 (by decide)
  exact ⟨.step _ h2 (by decide), by decide, by decide, by decide, by decide, by decide⟩

/-- Witness (`link_needs_both`, the two IdP doors): "a sign-up with a Google proof links at the mailed code; an
invitation accepted with a proof links; a sign-up proof with a wrong audience is refused; a sign-up or an invitation
naming an account that exists (Ana, logged in) is refused". -/
theorem door_links_witness :
    lstep g7 L0 (.signup Offboard.A 20 ⟨100, 42, none, 7, 0⟩) =
      some ⟨[], [⟨20, .signup, Offboard.A, 0, some ⟨100, 42, none, 7, 0⟩, false⟩], [], [Offboard.A]⟩ ∧
    lstep g7 ⟨[], [⟨20, .signup, Offboard.A, 0, some ⟨100, 42, none, 7, 0⟩, false⟩], [], [Offboard.A]⟩ (.verify 20) =
      some ⟨[], [⟨20, .signup, Offboard.A, 0, some ⟨100, 42, none, 7, 0⟩, true⟩], [⟨100, 42, Offboard.A, 20⟩],
        [Offboard.A]⟩ ∧
    lstep g7 ⟨[], [⟨30, .invite, mal, 0, none, false⟩], [], [mal]⟩ (.accept 30 ⟨100, 43, none, 7, 0⟩) =
      some ⟨[], [⟨30, .invite, mal, 0, none, true⟩], [⟨100, 43, mal, 30⟩], [mal]⟩ ∧
    lstep g7 L0 (.signup Offboard.A 20 ⟨100, 42, none, 9, 0⟩) = none ∧
    lstep g7 L1 (.signup Offboard.A 20 ⟨100, 666, none, 7, 0⟩) = none ∧ lstep g7 L1 (.invite Offboard.A 30) = none := by
  decide

def gE : LCfg := { api := 7, byEmail := true, mail := [(Offboard.A, 5)] }
/-- Mallory's Google account `(100, 666)`, asserting Ana's address 5. -/
def pE : LProof := ⟨100, 666, none, 7, 5⟩

/-- Control (H2, the address): "with a link by address, Mallory's Google account carrying Ana's address is linked to
Ana's account by one event holding no account proof". -/
theorem email_link_takes_over :
    LReach gE [(L0, .emailLink Offboard.A pE)] ⟨[], [], [⟨100, 666, Offboard.A, 0⟩], []⟩ ∧
    ¬ ∃ x ∈ [(L0, LEv.emailLink Offboard.A pE)], Both gE x.1 x.2 ⟨100, 666, Offboard.A, 0⟩ := by
  refine ⟨.step (tr := []) _ .nil (by decide), ?_⟩
  rintro ⟨x, hx, c, hc, -⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; simp [L0] at hc

def gF : LCfg := { api := 7, checkAud := false }
/-- Ana's Google identity `(100, 42)`, its token issued to another app (audience 9) that set Mallory's nonce 20. -/
def pF : LProof := ⟨100, 42, some 20, 9, 0⟩
def F1 : LSt := ⟨[(2, mal)], [], [], [mal]⟩
def F2 : LSt := ⟨[(2, mal)], [⟨20, .link, mal, 2, none, false⟩], [], [mal]⟩
def F3 : LSt := ⟨[(2, mal)], [⟨20, .link, mal, 2, none, true⟩], [⟨100, 42, mal, 20⟩], [mal]⟩

/-- Control (H2, the audience): "without the audience check, a proof of Ana's identity forwarded by another app with
Mallory's nonce links Ana's Google to Mallory's account (her later sign-ins act as Mallory); z0's rule refuses it, and
the link has no event holding both proofs". -/
theorem forwarded_proof_takes_over :
    LReach gF [(L0, .login 2 mal), (F1, .start 2 20), (F2, .link 2 pF)] F3 ∧ lstep g7 F2 (.link 2 pF) = none ∧
    ¬ ∃ x ∈ [(L0, LEv.login 2 mal), (F1, .start 2 20), (F2, .link 2 pF)], Both gF x.1 x.2 ⟨100, 42, mal, 20⟩ := by
  have h1 : LReach gF [(L0, .login 2 mal)] F1 := .step (tr := []) _ .nil (by decide)
  have h2 : LReach gF [(L0, .login 2 mal), (F1, .start 2 20)] F2 := .step _ h1 (by decide)
  refine ⟨.step _ h2 (by decide), by decide, ?_⟩
  rintro ⟨x, hx, c, -, -, -, -, p, -, -, hpa, hd⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rcases hd with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;>
    first | cases he | (injection he with _ h2; subst h2; exact absurd hpa (by decide))

def gN : LCfg := { api := 7, newOnly := false }
/-- Mallory's Google account `(100, 666)`, audience this API. -/
def pM : LProof := ⟨100, 666, none, 7, 0⟩
def N2 : LSt := ⟨[(1, Offboard.A)], [⟨20, .signup, Offboard.A, 0, some pM, false⟩], [], [Offboard.A]⟩
def N3 : LSt := ⟨[(1, Offboard.A)], [⟨20, .signup, Offboard.A, 0, some pM, true⟩], [⟨100, 666, Offboard.A, 20⟩],
  [Offboard.A]⟩

/-- Control (M3, `door_names_new_account`): "if a sign-up may name an existing account, Mallory signs up as Ana (she is
logged in) with his own Google proof; the code goes to Ana's mailbox, and her click links Mallory's Google to her
account; `link_needs_both` holds of that link (the mailed code is the only account proof), so the guard is the door's,
and z0 refuses the sign-up". -/
theorem signup_existing_takes_over :
    LReach gN [(L0, .login 1 Offboard.A), (L1, .signup Offboard.A 20 pM), (N2, .verify 20)] N3 ∧
    (∃ x ∈ [(L0, LEv.login 1 Offboard.A), (L1, .signup Offboard.A 20 pM), (N2, .verify 20)],
      Both gN x.1 x.2 ⟨100, 666, Offboard.A, 20⟩) ∧
    lstep g7 L1 (.signup Offboard.A 20 pM) = none := by
  have h1 : LReach gN [(L0, .login 1 Offboard.A)] L1 := .step (tr := []) _ .nil (by decide)
  have h2 : LReach gN [(L0, .login 1 Offboard.A), (L1, .signup Offboard.A 20 pM)] N2 := .step _ h1 (by decide)
  have h3 : LReach gN [(L0, .login 1 Offboard.A), (L1, .signup Offboard.A 20 pM), (N2, .verify 20)] N3 :=
    .step _ h2 (by decide)
  exact ⟨h3, link_needs_both (g := gN) rfl rfl h3 _ (by simp [N3]), by decide⟩

def E1 : LSt := ⟨[], [⟨30, .invite, mal, 0, none, false⟩], [], [mal]⟩
def E2 : LSt := ⟨[], [⟨30, .invite, mal, 0, none, true⟩], [⟨100, 666, Offboard.A, 30⟩], [mal]⟩

/-- Control (L4, a door matching by address): "if the accept picks the account by the proof's address, Mallory accepts
his own invitation with his Google proof asserting Ana's address and links it to Ana's account; no event held a
challenge of Ana's". -/
theorem accept_by_address_takes_over :
    LReach gE [(L0, .invite mal 30), (E1, .accept 30 pE)] E2 ∧
    ¬ ∃ x ∈ [(L0, LEv.invite mal 30), (E1, .accept 30 pE)], Both gE x.1 x.2 ⟨100, 666, Offboard.A, 30⟩ := by
  have h1 : LReach gE [(L0, .invite mal 30)] E1 := .step (tr := []) _ .nil (by decide)
  refine ⟨.step _ h1 (by decide), ?_⟩
  rintro ⟨x, hx, c, hc, -, -, hu, -⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp [L0] at hc
  · simp only [E1, List.mem_singleton] at hc; subst hc; exact absurd hu (by decide)

/-! ### `Linked`: the actor of a sign-in -/

/-- The link's own row (Go's join: the `login_identities` row carries its user, its `created_at` and its deleted
mark): in `Offboard` the `Aux` row of id `l.src` is a grant of the link's user. -/
def linkRow (o : OSt) (l : LLink) : Bool :=
  match o.aux.find? (fun x => decide (x.id = l.src)) with
  | some x => decide (x.user = l.user ∧ x.kind = .grant)
  | none => false

/-- `Linked`'s statement: the link of exactly `(i, j)`; its own row live (`linkRow`, then `authAux`: not deleted,
above `cutK` of the link's user, that user enabled) and the token's `iat` above the user's `sessions_valid_after`; the
actor is the link's account. -/
def linked (go : OCfg) (o : OSt) (s : LSt) (i j : ℕ) (iat : Time) : Option Actor :=
  match s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) with
  | some l => if linkRow o l && authAux go o l.src && decide (o.sva l.user < iat) then some l.user else none
  | none => none

/-- A sign-in the wrapped verifier accepted: its pair, `iat`, and the credential's `Kind` and `Via`. -/
structure Signin where
  iss : ℕ
  sub : ℕ
  iat : Time
  kind : ℕ
  via : List ℕ

/-- The Principal: `Actor`, `Kind`, `Via`. A person's own login (password, passkey) gives `⟨u, kind, via⟩` for account
`u`: the same constructor. -/
structure Princ where
  actor : Actor
  kind : ℕ
  via : List ℕ
  deriving DecidableEq, Repr

def linkedP (go : OCfg) (o : OSt) (s : LSt) (x : Signin) : Option Princ :=
  (linked go o s x.iss x.sub x.iat).map (fun a => ⟨a, x.kind, x.via⟩)

theorem linked_some {go : OCfg} {o : OSt} {s : LSt} {i j : ℕ} {iat : Time} {a : Actor}
    (h : linked go o s i j iat = some a) :
    ∃ l ∈ s.links, l.iss = i ∧ l.sub = j ∧ l.user = a ∧ linkRow o l = true ∧ authAux go o l.src = true ∧
      o.sva a < iat := by
  unfold linked at h
  cases hf : s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) with
  | none => rw [hf] at h; cases h
  | some l =>
    simp only [hf] at h
    split_ifs at h with hc
    cases h
    have hp : l.iss = i ∧ l.sub = j := by simpa using List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨l, List.mem_of_find?_eq_some hf, hp.1, hp.2, rfl, hc.1.1, hc.1.2, hc.2⟩

/-- Rule (RT97 law 3): "authority and trace depend on a sign-in only through its account, and one account is reached
from two sign-ins only through two links, each made with both proofs": the Principal of a linked sign-in is
`⟨account, kind, via⟩` (the constructor of a person's own login), the account the user of a link of exactly its pair;
in a reachable store, two sign-ins that `Linked` resolves to one account `a` each hold a link of exactly their pair to
`a`, and each such link came from one event holding an unused challenge of `a` and a proof of that pair
(`link_needs_both`). The old `prefix ++ sub` gives one actor to two pairs with no link at all
(`prefix_shares_without_link`). -/
theorem actor_of_account {g : LCfg} (hg : g.checkAud = true) (hb : g.byEmail = false) {tr : List (LSt × LEv)}
    {s : LSt} (hs : LReach g tr s) {go : OCfg} {o : OSt} (x y : Signin) :
    (∀ p, linkedP go o s x = some p →
      p = ⟨p.actor, x.kind, x.via⟩ ∧ ∃ l ∈ s.links, l.iss = x.iss ∧ l.sub = x.sub ∧ l.user = p.actor) ∧
    (∀ a, linked go o s x.iss x.sub x.iat = some a → linked go o s y.iss y.sub y.iat = some a →
      ∀ z ∈ [x, y], ∃ l ∈ s.links, l.iss = z.iss ∧ l.sub = z.sub ∧ l.user = a ∧ ∃ e ∈ tr, Both g e.1 e.2 l) := by
  refine ⟨fun p hp => ?_, fun a hx hy z hz => ?_⟩
  · unfold linkedP at hp
    cases hl : linked go o s x.iss x.sub x.iat with
    | none => simp [hl] at hp
    | some a =>
      simp only [hl, Option.map_some, Option.some.injEq] at hp
      subst hp
      obtain ⟨l, hm, h1, h2, h3, -⟩ := linked_some hl
      exact ⟨rfl, l, hm, h1, h2, h3⟩
  · have hz' : linked go o s z.iss z.sub z.iat = some a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨l, hm, h1, h2, h3, -⟩ := linked_some hz'
    exact ⟨l, hm, h1, h2, h3, link_needs_both hg hb hs l hm⟩

/-- The old encoding: `prefix(iss) ++ sub` (`oidc.WithActorPrefix`, the first issuer bare). -/
def oldActor (pre : ℕ → Actor) (iss : ℕ) (sub : Actor) : Actor := pre iss ++ sub
def preG : ℕ → Actor
  | 2 => ['g', ':']
  | _ => []

/-- Control (RT97 law 3, H3): "the prefix encoding is not injective: issuer 1 (bare) with subject `g:42` and issuer 2
(prefix `g:`) with subject `42` are one actor, so two people share one row of rights". -/
theorem prefix_not_injective :
    oldActor preG 1 ['g', ':', '4', '2'] = oldActor preG 2 ['4', '2'] ∧
    ((1 : ℕ), ['g', ':', '4', '2']) ≠ ((2 : ℕ), ['4', '2']) := by
  decide

/-- Control (H3): "under the old encoding a bare issuer's subject equal to Ana's id acts as Ana" (an IdP administrator
sets it). -/
theorem bare_sub_acts_as_user : oldActor preG 1 Offboard.A = Offboard.A := rfl

/-- Control (`actor_of_account`'s second conjunct, M2 of the review): "under the old encoding two sign-ins of two pairs
get one actor in a reachable store with no link and no event at all, so no link of either pair, and no event holding
both proofs, stands behind the shared actor". -/
theorem prefix_shares_without_link :
    LReach g7 [] L0 ∧ oldActor preG 1 ['g', ':', '4', '2'] = oldActor preG 2 ['4', '2'] ∧
    ((1 : ℕ), ['g', ':', '4', '2']) ≠ ((2 : ℕ), ['4', '2']) ∧ L0.links = [] :=
  ⟨.nil, prefix_not_injective.1, prefix_not_injective.2, rfl⟩

/-- Rule (RT97 law 4, H3): "no live link, no act; no sign-in names or creates an account by itself": with no link of
exactly `(i, j)` `Linked` answers none (`ErrInvalidToken`); an actor it answers is the user of a live link of exactly
that pair (an IdP subject equal to a user's or a flow's id acts as them only through a link to them); after an unlink
of the pair it answers none. `linked` reads the stores and writes nothing. -/
theorem unlinked_never_acts (go : OCfg) (o : OSt) (s : LSt) (i j : ℕ) (iat : Time) :
    ((∀ l ∈ s.links, ¬ (l.iss = i ∧ l.sub = j)) → linked go o s i j iat = none) ∧
    (∀ a, linked go o s i j iat = some a →
      ∃ l ∈ s.links, l.iss = i ∧ l.sub = j ∧ l.user = a ∧ linkRow o l = true ∧ authAux go o l.src = true ∧
        o.sva a < iat) ∧
    (∀ g s', lstep g s (.unlink i j) = some s' → linked go o s' i j iat = none) := by
  have none_of : ∀ s : LSt, (∀ l ∈ s.links, ¬ (l.iss = i ∧ l.sub = j)) → linked go o s i j iat = none := by
    intro s hn
    have : s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) = none :=
      List.find?_eq_none.2 (fun l hl => by simpa using hn l hl)
    unfold linked; rw [this]
  refine ⟨none_of s, fun a h => linked_some h, fun g s' h => ?_⟩
  simp only [lstep, Option.some.injEq] at h
  subst h
  exact none_of _ (fun l hl hp => by have := (List.mem_filter.1 hl).2; simp [hp.1, hp.2] at this)

/-- The design `unlinked_never_acts` excludes: a sign-in with no link makes an account (`fresh`) and acts. -/
def linkedJIT (go : OCfg) (o : OSt) (s : LSt) (fresh : Actor) (i j : ℕ) (iat : Time) : Option Actor :=
  (linked go o s i j iat).elim (some fresh) some

/-- The Offboard store with the link row of `L3` (`Aux` id 10, kind `grant`, made at 2). -/
def oL : OSt := orun Offboard.g0 Offboard.o0 [(2, .issue .grant Offboard.A 10 2)]

/-- Witness (`unlinked_never_acts`, `link_is_grant_aux`): "Ana's linked pair acts as Ana; the pair with another subject
or another issuer does not; while she is disabled it does not; after an enable a fresh token does and one issued before
the disable does not; after a factor reset and an enable it does not; after a password reset (the trojan: someone
linked his IdP to the account of Ana's address, and Ana takes it back by the mailed reset) it does not, and a link made
after the reset does". Control (`auto_create_breaks`): "a sign-in with no link that makes an account acts". -/
theorem linked_witness :
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .credReset Offboard.A)]) L3 100 42 9 = none ∧
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .credReset Offboard.A), (5, .issue .grant Offboard.A 11 5)])
      { L3 with links := [⟨100, 42, Offboard.A, 11⟩] } 100 42 9 = some Offboard.A ∧
    linked Offboard.g0 oL L3 100 42 5 = some Offboard.A ∧ linked Offboard.g0 oL L3 100 43 5 = none ∧
    linked Offboard.g0 oL L3 101 42 5 = none ∧
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .disable Offboard.A)]) L3 100 42 9 = none ∧
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .disable Offboard.A), (4, .enable Offboard.A)]) L3 100 42 9 =
      some Offboard.A ∧
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .disable Offboard.A), (4, .enable Offboard.A)]) L3 100 42 2 = none ∧
    linked Offboard.g0 (orun Offboard.g0 oL [(3, .factorReset Offboard.A), (4, .enable Offboard.A)]) L3 100 42 9 =
      none := by
  decide

theorem auto_create_breaks :
    linked Offboard.g0 oL L3 100 43 5 = none ∧ linkedJIT Offboard.g0 oL L3 mal 100 43 5 = some mal := by
  decide

/-- The statement before the review (H1): the row of id `l.src` read without its user. -/
def linkedNoRow (go : OCfg) (o : OSt) (s : LSt) (i j : ℕ) (iat : Time) : Option Actor :=
  match s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) with
  | some l => if authAux go o l.src && decide (o.sva l.user < iat) then some l.user else none
  | none => none

/-- The Offboard store where row 10 is Mallory's grant, not Ana's link row. -/
def oM : OSt := orun Offboard.g0 Offboard.o0 [(2, .issue .grant mal 10 2)]

/-- Control (H1 of the review, `link_is_grant_aux`'s first conjunct): "reading the row of the link's id without its user,
a disabled Ana still acts through her link when row 10 is Mallory's grant; `linked` reads the link's own row and
refuses". -/
theorem unbridged_row_breaks :
    Offboard.A ∈ (orun Offboard.g0 oM [(3, .disable Offboard.A)]).dis ∧
    linkedNoRow Offboard.g0 (orun Offboard.g0 oM [(3, .disable Offboard.A)]) L3 100 42 9 = some Offboard.A ∧
    linked Offboard.g0 (orun Offboard.g0 oM [(3, .disable Offboard.A)]) L3 100 42 9 = none := by
  decide

/-! ### The link is a credential (`Offboard`) -/

/-- `es` widens no row of id `i` (no consent over it): a link is immutable, a second link of a pair is a new row or a
409 (Go-must L7). -/
def NoWiden (i : Nat) (es : List (Time × OEv)) : Prop := ∀ te ∈ es, ∀ a τ, te.2 ≠ .issue .grant a i τ

/-- The row of id `i` keeps `x`'s user, kind and instant. -/
def KeepRow (s : OSt) (i : Nat) (x : Aux) : Prop :=
  ∃ y, s.aux.find? (fun x => decide (x.id = i)) = some y ∧ y.user = x.user ∧ y.kind = x.kind ∧ y.made = x.made

/-- A store whose `Aux` rows are each a row of before kept or deleted in place keeps every `KeepRow`. -/
theorem keep_of_map {s S : OSt} {i : Nat} {x : Aux} (h : KeepRow s i x)
    (hm : ∃ f : Aux → Aux, (∀ x, (f x).id = x.id ∧ (f x).user = x.user ∧ (f x).kind = x.kind ∧ (f x).made = x.made) ∧
      S.aux = s.aux.map f) : KeepRow S i x := by
  obtain ⟨y, hy, h1, h2, h3⟩ := h
  obtain ⟨f, hf, he⟩ := hm
  refine ⟨f y, ?_, (hf y).2.1.trans h1, (hf y).2.2.1.trans h2, (hf y).2.2.2.trans h3⟩
  rw [he, Offboard.find_id_map f (fun z => (hf z).1) i, hy]; rfl

theorem keep_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) {i : Nat} {x : Aux}
    (he : ∀ a τ, e ≠ .issue .grant a i τ) (h : KeepRow s i x) : KeepRow (ostep g s t e) i x := by
  obtain ⟨y, hy, h1, h2, h3⟩ := h
  have hyi : y.id = i := by simpa using List.find?_some hy
  cases e with
  | issue k b j τ =>
    simp only [ostep]
    split
    · exact ⟨y, hy, h1, h2, h3⟩
    · split
      · exact ⟨y, Offboard.find_append_some _ _ hy, h1, h2, h3⟩
      · split
        · rename_i hc
          have hji : j ≠ i := by
            rintro rfl; exact he b τ (by rw [hc.1])
          have hw : Offboard.widen j τ y = y := by simp [Offboard.widen, hyi, Ne.symm hji]
          refine ⟨y, ?_, h1, h2, h3⟩
          rw [Offboard.find_id_map _ (fun z => (Offboard.akeeps_widen j τ z).1) i, hy, Option.map_some, hw]
        · exact ⟨y, hy, h1, h2, h3⟩
  | gc b =>
    refine ⟨Offboard.gcAux g s b y, ?_, ?_⟩
    · show (s.aux.map (Offboard.gcAux g s b)).find? _ = _
      rw [Offboard.find_id_map _ (fun z => (Offboard.akeeps_gcAux g s b z).1) i, hy]; rfl
    · unfold Offboard.gcAux; split <;> exact ⟨h1, h2, h3⟩
  | tok e o τ =>
    refine ⟨y, ?_, h1, h2, h3⟩; simp only [ostep]
    split
    · split
      · exact hy
      · exact hy
    · exact hy
  | confirm b τ => refine ⟨y, ?_, h1, h2, h3⟩; simp only [ostep]; split <;> exact hy
  | disable b => exact ⟨y, hy, h1, h2, h3⟩
  | enable b => exact ⟨y, hy, h1, h2, h3⟩
  | endSessions b => exact ⟨y, hy, h1, h2, h3⟩
  | factorReset b => exact keep_of_map ⟨y, hy, h1, h2, h3⟩ (Offboard.cutAux g s t _ ⟨b, .inl rfl⟩)
  | credReset b => exact keep_of_map ⟨y, hy, h1, h2, h3⟩ (Offboard.cutAux g s t _ ⟨b, .inr (.inl rfl)⟩)
  | prune b => exact keep_of_map ⟨y, hy, h1, h2, h3⟩ (Offboard.cutAux g s t _ ⟨b, .inr (.inr rfl)⟩)
  | mfaDelete b => exact ⟨y, hy, h1, h2, h3⟩

theorem keep_run (g : OCfg) {i : Nat} {x : Aux} :
    ∀ (s : OSt) (es : List (Time × OEv)), NoWiden i es → KeepRow s i x → KeepRow (orun g s es) i x
  | _, [], _, h => h
  | s, (t, e) :: es, hw, h =>
    keep_run g (ostep g s t e) es (fun te hte => hw te (List.mem_cons_of_mem _ hte))
      (keep_step g s t e (hw (t, e) (List.mem_cons_self ..)) h)

/-- A link made at or below its cut `cutK` is never live again, over any run that widens no row of its id. -/
theorem link_cut_stays {g : OCfg} (hm : g.readMark = true) {s1 : OSt} {i : Nat} {x : Aux}
    (hx : s1.aux.find? (fun x => decide (x.id = i)) = some x) (hk : x.kind = .grant) (hcut : x.made ≤ cutK s1 x.user)
    (es : List (Time × OEv)) (hw : NoWiden i es) : authAux g (orun g s1 es) i = false := by
  obtain ⟨y, hy, hu, hyk, hmd⟩ := keep_run g s1 es hw ⟨x, hx, rfl, rfl, rfl⟩
  have hc : Offboard.auxCut (orun g s1 es) y = cutK (orun g s1 es) x.user := by
    simp [Offboard.auxCut, hyk, hk, hu]
  have hn : ¬ Offboard.auxCut (orun g s1 es) y < y.made := by
    rw [hc, hmd]; exact not_lt.2 (le_trans hcut (Offboard.orun_cuts g x.user s1 es).2.1)
  unfold authAux; rw [hy]
  simp [hm, hn]

/-- A reset (of the factor or of the password) raises `cutK` of its user above every row the user held before it (the
floor). -/
theorem reset_cut {g : OCfg} (hf : g.floor = true) (o : OSt) (t : Time) (a : Actor) {m : OEv}
    (hm : Offboard.CutCommits g o t a m) {x : Aux} (hx : x ∈ o.aux) (hxa : x.user = a) :
    x.made ≤ cutK (ostep g o t m) a := by
  obtain ⟨S, he, -, -, -, -, -, -, hlt⟩ := Offboard.cutCommits_eq hm
  rw [he]
  exact le_of_lt (lt_of_le_of_lt (Offboard.aux_le_issued hx hxa) (hlt hf))

/-- No grant row of id `i`. -/
def Gone (s : OSt) (i : Nat) : Prop := ∀ y, s.aux.find? (fun x => decide (x.id = i)) = some y → y.kind ≠ .grant

theorem gone_step (g : OCfg) (s : OSt) (t : Time) (e : OEv) {i : Nat} (he : ∀ a τ, e ≠ .issue .grant a i τ)
    (h : Gone s i) : Gone (ostep g s t e) i := by
  intro y hy
  cases hx : s.aux.find? (fun x => decide (x.id = i)) with
  | some x =>
    obtain ⟨z, hz, -, hk, -⟩ := Offboard.aux_step g s t e (i := i) (x := x) ⟨x, hx, rfl, rfl, fun _ => rfl⟩
    have e : y = z := Option.some.inj (hy.symm.trans hz)
    subst e; rw [hk]; exact h x hx
  | none =>
    cases e
    case issue k b j τ =>
      simp only [ostep] at hy
      split at hy
      · rw [hx] at hy; cases hy
      · split at hy
        · simp only [List.find?_append, hx, Option.none_or] at hy
          by_cases hji : j = i
          · subst hji
            simp at hy
            subst hy
            intro hk; simp only at hk; subst hk; exact he b τ rfl
          · simp [hji] at hy
        · split at hy
          · rw [Offboard.find_id_map _ (fun z => (Offboard.akeeps_widen j τ z).1), hx] at hy; simp at hy
          · rw [hx] at hy; cases hy
    case tok e' o τ =>
      have hs : (ostep g s t (.tok e' o τ)).aux = s.aux := by
        simp only [ostep]; split
        · split <;> rfl
        · rfl
      rw [hs, hx] at hy; cases hy
    case confirm b τ =>
      have hs : (ostep g s t (.confirm b τ)).aux = s.aux := by simp only [ostep]; split <;> rfl
      rw [hs, hx] at hy; cases hy
    case gc b =>
      change (s.aux.map (Offboard.gcAux g s b)).find? _ = _ at hy
      rw [Offboard.find_id_map _ (fun z => (Offboard.akeeps_gcAux g s b z).1), hx] at hy; simp at hy
    case factorReset b =>
      obtain ⟨f, hf, he⟩ := Offboard.cutAux g s t _ ⟨b, .inl rfl⟩
      rw [he, Offboard.find_id_map f (fun z => (hf z).1), hx] at hy; cases hy
    case credReset b =>
      obtain ⟨f, hf, he⟩ := Offboard.cutAux g s t _ ⟨b, .inr (.inl rfl)⟩
      rw [he, Offboard.find_id_map f (fun z => (hf z).1), hx] at hy; cases hy
    case prune b =>
      obtain ⟨f, hf, he⟩ := Offboard.cutAux g s t _ ⟨b, .inr (.inr rfl)⟩
      rw [he, Offboard.find_id_map f (fun z => (hf z).1), hx] at hy; cases hy
    all_goals (change s.aux.find? _ = _ at hy; rw [hx] at hy; cases hy)

theorem gone_run (g : OCfg) {i : Nat} :
    ∀ (s : OSt) (es : List (Time × OEv)), NoWiden i es → Gone s i → Gone (orun g s es) i
  | _, [], _, h => h
  | s, (t, e) :: es, hw, h =>
    gone_run g (ostep g s t e) es (fun te hte => hw te (List.mem_cons_of_mem _ hte))
      (gone_step g s t e (hw (t, e) (List.mem_cons_self ..)) h)

theorem linkRow_true {o : OSt} {l : LLink} (h : linkRow o l = true) :
    ∃ x, o.aux.find? (fun x => decide (x.id = l.src)) = some x ∧ x.user = l.user ∧ x.kind = .grant := by
  unfold linkRow at h
  split at h
  · rename_i x hx; simp only [decide_eq_true_eq] at h; exact ⟨x, hx, h.1, h.2⟩
  · cases h

theorem linkRow_of {o : OSt} {l : LLink} {x : Aux} (hx : o.aux.find? (fun x => decide (x.id = l.src)) = some x)
    (hu : x.user = l.user) (hk : x.kind = .grant) : linkRow o l = true := by
  unfold linkRow; rw [hx]; simp [hu, hk]

/-- Forward through any run: the link's own row stays a grant of its user (rows keep their user and kind). -/
theorem linkRow_fwd (g : OCfg) {S : OSt} {l : LLink} (es : List (Time × OEv)) (h : linkRow S l = true) :
    linkRow (orun g S es) l = true := by
  obtain ⟨x, hx, hu, hk⟩ := linkRow_true h
  obtain ⟨z, hz, hzu, hzk, -⟩ := Offboard.orun_track g S es (i := l.src) (x := x) ⟨x, hx, rfl, rfl, fun _ => rfl⟩
  exact linkRow_of hz (hzu.trans hu) (hzk.trans hk)

/-- Back through a run that widens no row of its id: a link's own row after it was a grant of the link's user before. -/
theorem linkRow_back (g : OCfg) {S : OSt} {l : LLink} {es : List (Time × OEv)} (hw : NoWiden l.src es)
    (h : linkRow (orun g S es) l = true) :
    ∃ x, S.aux.find? (fun x => decide (x.id = l.src)) = some x ∧ x.user = l.user ∧ x.kind = .grant := by
  obtain ⟨y, hy, hyu, hyk⟩ := linkRow_true h
  cases hx : S.aux.find? (fun x => decide (x.id = l.src)) with
  | none =>
    have hg : Gone S l.src := fun z hz => by rw [hx] at hz; cases hz
    exact absurd hyk (gone_run g S es hw hg y hy)
  | some x =>
    obtain ⟨z, hz, hzu, hzk, -⟩ := Offboard.orun_track g S es (i := l.src) (x := x) ⟨x, hx, rfl, rfl, fun _ => rfl⟩
    have e : y = z := Option.some.inj (hy.symm.trans hz)
    subst e
    exact ⟨x, rfl, hzu.symm.trans hyu, hzk.symm.trans hyk⟩

theorem linked_none_of {go : OCfg} {o : OSt} {s : LSt} {i j : ℕ} {iat : Time}
    (h : ∀ l ∈ s.links, l.iss = i → l.sub = j → linkRow o l = true → authAux go o l.src = false) :
    linked go o s i j iat = none := by
  cases hl : linked go o s i j iat with
  | none => rfl
  | some a =>
    obtain ⟨l, hm, h1, h2, -, hr, ha, -⟩ := linked_some hl
    rw [h l hm h1 h2 hr] at ha; cases ha

theorem orun_sva (g : OCfg) (a : Actor) : ∀ (s : OSt) (es : List (Time × OEv)), s.sva a ≤ (orun g s es).sva a
  | _, [] => le_refl _
  | s, (t, e) :: es => le_trans (Offboard.sva_step g s t a e) (orun_sva g a (ostep g s t e) es)

/-- Rule (RT97 decision 3, H1, law 5): "a link is a credential of the grant kind, ended by a reset and refused while the
account is disabled", stated on `Linked` and the link's own row: no sign-in acts as a disabled account; a pair whose
links were each at or below their cut acts as nobody over a run that widens none of their rows; at the commit of a
factor reset or a password reset of `a` (`Offboard.CutCommits`: its delete commits; a refused one writes nothing), every link of `a` is dead over any run that widens none of their rows (enables
and later disables included), so an attacker's link to the victim's account dies at the victim's reset (the trojan:
the victim's mailed password reset is `credReset`); a disable, collections, an enable and collections, with no reset,
give every sign-in of a pair of `a` issued after the disable the answer it had before. Controls:
`unbridged_row_breaks` (the row read without its user), `Offboard.grant_widen_witness` (where the cut does not delete,
a widen revives a row: `NoWiden` is load-bearing; z0's reset deletes the link in its own transaction,
`Offboard.cut_ends_all`). -/
theorem link_is_grant_aux {g : OCfg} (hm : g.readMark = true) (hf : g.floor = true) (hu : g.gcByUser = false)
    (s : LSt) (i j : ℕ) (iat : Time) :
    (∀ (o : OSt) a, a ∈ o.dis → linked g o s i j iat ≠ some a) ∧
    (∀ (s1 : OSt) es, (∀ l ∈ s.links, l.iss = i → l.sub = j → NoWiden l.src es ∧
        ∀ x, s1.aux.find? (fun x => decide (x.id = l.src)) = some x → x.made ≤ cutK s1 x.user) →
      linked g (orun g s1 es) s i j iat = none) ∧
    (∀ (o : OSt) t a (m : OEv) es, Offboard.CutCommits g o t a m →
      (∀ l ∈ s.links, l.user = a → NoWiden l.src es) → linked g (orun g (ostep g o t m) es) s i j iat ≠ some a) ∧
    (∀ (o : OSt) a t t2 gs1 gs2, a ∉ o.dis → AllGc gs1 → AllGc gs2 →
      (∀ l ∈ s.links, l.iss = i → l.sub = j → l.user = a) →
      (orun g o ((t, .disable a) :: gs1 ++ (t2, .enable a) :: gs2)).sva a < iat →
      linked g (orun g o ((t, .disable a) :: gs1 ++ (t2, .enable a) :: gs2)) s i j iat = linked g o s i j iat) := by
  refine ⟨fun o a hd hl => ?_, fun s1 es h => ?_, fun o t a m es hmk hw hl => ?_,
    fun o a t t2 gs1 gs2 ha h1 h2 hla hiat => ?_⟩
  · obtain ⟨l, -, -, -, hua, hr, ha, -⟩ := linked_some hl
    obtain ⟨x, hx, hxu, -⟩ := linkRow_true hr
    exact (Offboard.disabled_refuses (g := g) hd).2 l.src x hx ha (hxu.trans hua)
  · refine linked_none_of (fun l hm' h1 h2 hr => ?_)
    obtain ⟨hw, hc⟩ := h l hm' h1 h2
    obtain ⟨x, hx, -, hk⟩ := linkRow_back g hw hr
    exact link_cut_stays hm hx hk (hc x hx) es hw
  · obtain ⟨l, hm', -, -, hua, hr, ha, -⟩ := linked_some hl
    have hw' := hw l hm' hua
    obtain ⟨x, hx, hxu, hk⟩ := linkRow_back g hw' hr
    obtain ⟨f, hfk, he⟩ := Offboard.cutAux g o t m (by
      rcases hmk with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨a, .inl rfl⟩, ⟨a, .inr (.inl rfl)⟩])
    obtain ⟨x0, hx0, hfx⟩ := List.mem_map.1 (by rw [← he]; exact List.mem_of_find?_eq_some hx)
    have hu0 : x0.user = a := by rw [← (hfk x0).2.1, hfx, hxu, hua]
    have hcut : x.made ≤ cutK (ostep g o t m) x.user := by
      rw [← hfx, (hfk x0).2.2.2, (hfk x0).2.1, hu0]; exact reset_cut hf o t a hmk hx0 hu0
    rw [link_cut_stays hm hx hk hcut es hw'] at ha; cases ha
  · have hw : ∀ k, NoWiden k ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2) := by
      intro k te hte b τ he
      simp only [List.mem_append, List.mem_cons] at hte
      rcases hte with (rfl | hte) | (rfl | hte)
      · cases he
      · obtain ⟨c, hc⟩ := h1 te hte; rw [hc] at he; cases he
      · cases he
      · obtain ⟨c, hc⟩ := h2 te hte; rw [hc] at he; cases he
    have hsva := orun_sva g a o ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2)
    have hkeys := Offboard.keys_refused_until_enable (g := g) hm hu ha t t2 [] gs1 gs2 (by simp) h1 h2
    unfold linked
    cases hf' : s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) with
    | none => rfl
    | some l =>
      have hp : l.iss = i ∧ l.sub = j := by simpa using List.find?_some hf'
      have hlu : l.user = a := hla l (List.mem_of_find?_eq_some hf') hp.1 hp.2
      dsimp only
      by_cases hr : linkRow o l = true
      · obtain ⟨x, hx, hxu, hk⟩ := linkRow_true hr
        have e4 : decide ((orun g o ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2)).sva l.user < iat) = true :=
          decide_eq_true (hlu ▸ hiat)
        have e5 : decide (o.sva l.user < iat) = true := decide_eq_true (hlu ▸ lt_of_le_of_lt hsva hiat)
        rw [hr, linkRow_fwd g ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2) hr,
          hkeys.2.2.2 l.src x hx (hxu.trans hlu) hk, e4, e5]
      · have hr' : linkRow (orun g o ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2)) l = false := by
          cases h' : linkRow (orun g o ((t, OEv.disable a) :: gs1 ++ (t2, .enable a) :: gs2)) l
          · rfl
          · obtain ⟨x, hx, hxu, hk⟩ := linkRow_back g (hw l.src) h'
            exact absurd (linkRow_of hx hxu hk) hr
        simp only [Bool.not_eq_true] at hr
        rw [hr, hr']; rfl

/-! ### History -/

/-- Rule (RT97 law 6, decision 6), its audit half (`keyed_writes_keep_history`): "writes confined to the keys `K` leave
every record outside `K` (its `created_by` with it) as it was, and keep every audit row of before (its actor with it) as
a prefix". That an unlink or a cascade writes only on `K` (the link rows, the user, its cascade children; `created_by`,
writers and the audit actor no edge) is Go-must L8; on the reference model it is `Reference.cascade_is_chain`'s frame
conjunct (a cascade changes only the parent and records whose edge is declared `Cascade()`, each only its deleted mark,
its references kept). A frame lemma: no control of its own. -/
theorem keyed_writes_keep_history {V : Type} (aud : ℕ → Bool) (K : Z0laws.Audit.Key → Prop) :
    ∀ (ws : List (Z0laws.Audit.Wr V × Bool)) (db : Z0laws.Audit.Db V), (∀ p ∈ ws, K p.1.key) →
      (∀ k, ¬ K k → (Z0laws.Audit.runW aud db ws).recs k = db.recs k) ∧
      ∃ ex, (Z0laws.Audit.runW aud db ws).rows = db.rows ++ ex := by
  intro ws
  induction ws with
  | nil => intro db _; exact ⟨fun _ _ => rfl, [], by simp [Z0laws.Audit.runW]⟩
  | cons p ws ih =>
    intro db hK
    obtain ⟨ih1, -⟩ := ih (Z0laws.Audit.tx aud db p.1 p.2) (fun q hq => hK q (List.mem_cons_of_mem _ hq))
    refine ⟨fun k hk => ?_, Z0laws.Audit.rows_only_grow aud (p :: ws) db⟩
    have hne : k ≠ p.1.key := fun h => hk (h ▸ hK p (List.mem_cons_self ..))
    change (Z0laws.Audit.runW aud (Z0laws.Audit.tx aud db p.1 p.2) ws).recs k = _
    rw [ih1 k hk]
    unfold Z0laws.Audit.tx; split
    · exact Function.update_of_ne hne _ _
    · rfl

end Link

/-! ## Doors: the sign-in modes per OAuth client (story G5a, Calvin 2026-12-12, plan-w5-g5 §2 item 7 and §8)

The rule (Calvin, 2026-12-12): "the admin chooses, per OAuth client, `closed`, `invitation` or `open`; no default and no
mapping by purpose in code; a client created with no mode is 400; a client a registration (RFC 7591) or CIMD made has no
mode until an admin chooses one, and admits no door until then".

Model. Clients and their stored mode (`none`: no choice made); an account made through a client and a door (`accept`:
an invitation accepted; `signup`: a self sign-up, by address or by an IdP proof). `dstep` is one transaction: `create`
(an admin's API create or a static spec: a mode required), `register` (RFC 7591 or CIMD: stores none), `patch` (an
admin's), `make` (the door reads the client's stored mode in the same transaction). `DCfg` holds the broken designs:
`global` (a deploy switch, `identity.signup.open`, admits a sign-up whatever the client's mode), `regPicks` (the
registration stores the mode its body asks) and `dflt` (a create with no mode stores a default).

The bridge to Link: no theorem joins `DSt` and `LSt`. D3 is the joint rule: the Link's `signup` and `accept` events
run only inside a `make` this model admits (the door reads the mode in the same transaction as it writes the challenge
or the link).

Laws. `doors_of_mode` (`closed ↦ ∅`, `invitation ↦ {accept}`, `open ↦ {accept, signup}`, no mode `↦ ∅`; monotone);
`account_through_admitted_door` (every account came through a client whose stored mode then admitted its door, a mode an
admin's create or patch wrote; a client with no mode admits none; every stored mode an admin wrote). Witness
`doors_witness`. Controls `global_switch_bypasses`, `picked_mode_breaks`, `default_mode_breaks`.

The world the Go must make true:
* (D1) `oauth_clients.signup` nullable, no default; an API or static create without it: 400 `/signup` `required`; a
  static spec without it fails `New`.
* (D2) a registration or CIMD client stores NULL whatever its body says.
* (D3) the sign-up door reads the client's mode in its transaction and admits only `open`; the accept admits
  `invitation` or `open`; NULL or `closed`: the same 404 `no_such_path` and 401 `invalid_invitation` as today.
* (D4) with the provider, `identity.signup.open` is not declared and `New` refuses `SignupOpen` with an `Issuer`.
* (D5) only an admin's create or patch writes `signup` (the body or the spec; no code path writes it).
-/

section Doors

open Z0laws.Tokens (Actor)

inductive SignupMode | closed | invitation | «open»
  deriving DecidableEq, Repr

inductive Door | accept | signup
  deriving DecidableEq, Repr

def doors : Option SignupMode → List Door
  | some .closed => []
  | some .invitation => [.accept]
  | some .«open» => [.accept, .signup]
  | none => []

def modeRank : SignupMode → ℕ
  | .closed => 0
  | .invitation => 1
  | .«open» => 2

/-- Rule (G5a): "`closed` admits no door, `invitation` the accept, `open` both, no mode none; a wider mode admits every
door a narrower one does". -/
theorem doors_of_mode :
    doors (some .closed) = [] ∧ doors (some .invitation) = [.accept] ∧ doors (some .«open») = [.accept, .signup] ∧
    doors none = [] ∧ ∀ m m' : SignupMode, modeRank m ≤ modeRank m' → ∀ d ∈ doors (some m), d ∈ doors (some m') := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro m m' h d hd
  cases m <;> cases m' <;> cases d <;> simp_all [doors, modeRank]

structure DSt where
  modes : List (ℕ × Option SignupMode)
  accts : List (Actor × ℕ × Door)
  deriving DecidableEq, Repr

inductive DEv
  | create (c : ℕ) (m : Option SignupMode)
  | register (c : ℕ) (m : Option SignupMode)
  | patch (c : ℕ) (m : SignupMode)
  | make (u : Actor) (c : ℕ) (d : Door)
  deriving DecidableEq, Repr

structure DCfg where
  regPicks : Bool := false
  global : Bool := false
  /-- The broken design: a create with no mode stores this default. -/
  dflt : Option SignupMode := none

def modeOf (s : DSt) (c : ℕ) : Option (Option SignupMode) :=
  (s.modes.find? (fun p => decide (p.1 = c))).map (·.2)

def dstep (g : DCfg) (s : DSt) : DEv → Option DSt
  | .create c m => if (modeOf s c).isNone ∧ (m.or g.dflt).isSome
      then some { s with modes := s.modes ++ [(c, m.or g.dflt)] } else none
  | .register c m => if (modeOf s c).isNone
      then some { s with modes := s.modes ++ [(c, if g.regPicks then m else none)] } else none
  | .patch c m => if (modeOf s c).isSome
      then some { s with modes := s.modes.map (fun p => if p.1 = c then (c, some m) else p) } else none
  | .make u c d => match modeOf s c with
    | some mo => if d ∈ doors mo ∨ (g.global = true ∧ d = .signup)
        then some { s with accts := s.accts ++ [(u, c, d)] } else none
    | none => none

inductive DReach (g : DCfg) : List (DSt × DEv) → DSt → Prop
  | nil : DReach g [] ⟨[], []⟩
  | step {tr : List (DSt × DEv)} {s s' : DSt} (e : DEv) : DReach g tr s → dstep g s e = some s' →
      DReach g (tr ++ [(s, e)]) s'

/-- An admin's create or patch wrote mode `m` on client `c`. -/
def AdminSet (tr : List (DSt × DEv)) (c : ℕ) (m : SignupMode) : Prop :=
  ∃ x ∈ tr, x.2 = .create c (some m) ∨ x.2 = .patch c m

def DInv (tr : List (DSt × DEv)) (s : DSt) : Prop :=
  (∀ a ∈ s.accts, ∃ x ∈ tr, x.2 = .make a.1 a.2.1 a.2.2 ∧
    ∃ m, modeOf x.1 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m) ∧ AdminSet tr a.2.1 m) ∧
  ∀ p ∈ s.modes, ∀ m, p.2 = some m → AdminSet tr p.1 m

theorem modeOf_mem {s : DSt} {c : ℕ} {mo : Option SignupMode} (h : modeOf s c = some mo) : (c, mo) ∈ s.modes := by
  unfold modeOf at h
  cases hx : s.modes.find? (fun p => decide (p.1 = c)) with
  | none => simp [hx] at h
  | some q =>
    obtain ⟨a, b⟩ := q
    simp only [hx, Option.map_some, Option.some.injEq] at h
    subst h
    have ha : a = c := by simpa using List.find?_some hx
    subst ha
    exact List.mem_of_find?_eq_some hx

theorem adminSet_mono {tr : List (DSt × DEv)} {c : ℕ} {m : SignupMode} (x : DSt × DEv) (h : AdminSet tr c m) :
    AdminSet (tr ++ [x]) c m := by
  obtain ⟨y, hy, he⟩ := h; exact ⟨y, List.mem_append_left _ hy, he⟩

theorem dstep_inv {g : DCfg} (hr : g.regPicks = false) (hgl : g.global = false) (hd : g.dflt = none)
    {tr : List (DSt × DEv)} {s s' : DSt}
    {e : DEv} (hi : DInv tr s) (h : dstep g s e = some s') : DInv (tr ++ [(s, e)]) s' := by
  obtain ⟨ha, hm⟩ := hi
  have oldA : ∀ a ∈ s.accts, ∃ x ∈ tr ++ [(s, e)], x.2 = .make a.1 a.2.1 a.2.2 ∧
      ∃ m, modeOf x.1 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m) ∧ AdminSet (tr ++ [(s, e)]) a.2.1 m := by
    intro a h'
    obtain ⟨x, hx, he, m, h1, h2, h3⟩ := ha a h'
    exact ⟨x, List.mem_append_left _ hx, he, m, h1, h2, adminSet_mono _ h3⟩
  have oldM : ∀ p ∈ s.modes, ∀ m, p.2 = some m → AdminSet (tr ++ [(s, e)]) p.1 m :=
    fun p h' m hp => adminSet_mono _ (hm p h' m hp)
  have self : ∀ c m, (e = .create c (some m) ∨ e = .patch c m) → AdminSet (tr ++ [(s, e)]) c m :=
    fun c m he => ⟨(s, e), List.mem_append_right _ (List.mem_singleton_self _), he⟩
  cases e with
  | create c m =>
    simp only [dstep] at h; split_ifs at h; cases h
    refine ⟨oldA, fun p h' m' hp => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact oldM p h' m' hp
    · rw [List.mem_singleton.1 h'] at hp ⊢; simp only [hd, Option.or_none] at hp; subst hp
      exact self c m' (.inl rfl)
  | register c m =>
    simp only [dstep, hr, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h; cases h
    refine ⟨oldA, fun p h' m' hp => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact oldM p h' m' hp
    · rw [List.mem_singleton.1 h'] at hp; simp at hp
  | patch c m =>
    simp only [dstep] at h; split_ifs at h; cases h
    refine ⟨oldA, fun p h' m' hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h'
    by_cases hqc : q.1 = c
    · rw [if_pos hqc] at hp ⊢
      have e : m = m' := by simpa using hp
      subst e; exact self c m (.inr rfl)
    · rw [if_neg hqc] at hp ⊢; exact oldM q hq m' hp
  | make u c d =>
    cases hmo : modeOf s c with
    | none => simp [dstep, hmo] at h
    | some mo =>
      simp only [dstep, hmo] at h; split_ifs at h with hd; cases h
      refine ⟨fun a h' => ?_, oldM⟩
      rcases List.mem_append.1 h' with h' | h'
      · exact oldA a h'
      · rw [List.mem_singleton.1 h']
        cases mo with
        | none => simp [doors, hgl] at hd
        | some m =>
          have hd' : d ∈ doors (some m) := by simpa [hgl] using hd
          exact ⟨(s, .make u c d), List.mem_append_right _ (List.mem_singleton_self _), rfl, m, hmo, hd',
            adminSet_mono _ (hm (c, some m) (modeOf_mem hmo) m rfl)⟩

/-- Rule (G5a): "every account a door made came through a client whose stored mode then admitted that door, a mode an
admin's create or patch wrote; a client with no mode admits no door; every stored mode is one an admin's create or patch
wrote (no default, no registration's pick)". -/
theorem account_through_admitted_door {g : DCfg} (hr : g.regPicks = false) (hgl : g.global = false)
    (hd : g.dflt = none) {tr : List (DSt × DEv)} {s : DSt} (hs : DReach g tr s) :
    (∀ a ∈ s.accts, ∃ x ∈ tr, x.2 = .make a.1 a.2.1 a.2.2 ∧
      ∃ m, modeOf x.1 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m) ∧ AdminSet tr a.2.1 m) ∧
    (∀ c, modeOf s c = some none → ∀ u d, dstep g s (.make u c d) = none) ∧
    ∀ p ∈ s.modes, ∀ m, p.2 = some m → AdminSet tr p.1 m := by
  have hi : DInv tr s := by
    induction hs with
    | nil => exact ⟨fun a h => by simp at h, fun p h => by simp at h⟩
    | step e _ h ih => exact dstep_inv hr hgl hd ih h
  refine ⟨hi.1, fun c hc u d => ?_, hi.2⟩
  simp [dstep, hc, doors, hgl]

/-- Witness (`doors_of_mode`, `account_through_admitted_door`): "client 1 in `invitation` refuses a sign-up and admits an
accept; client 2 `closed` refuses both; client 3 `open` admits both; a create with no mode is refused (400); a
registration asking `open` stores none and admits nothing until an admin's patch". -/
theorem doors_witness :
    let s : DSt := ⟨[(1, some .invitation), (2, some .closed), (3, some .«open»), (4, none)], []⟩
    dstep {} s (.make ['u'] 1 .signup) = none ∧ (dstep {} s (.make ['u'] 1 .accept)).isSome ∧
    dstep {} s (.make ['u'] 2 .signup) = none ∧ dstep {} s (.make ['u'] 2 .accept) = none ∧
    (dstep {} s (.make ['u'] 3 .signup)).isSome ∧ (dstep {} s (.make ['u'] 3 .accept)).isSome ∧
    dstep {} s (.create 5 none) = none ∧
    dstep {} ⟨[], []⟩ (.register 4 (some .«open»)) = some ⟨[(4, none)], []⟩ ∧
    dstep {} s (.make ['u'] 4 .signup) = none ∧ dstep {} s (.make ['u'] 4 .accept) = none ∧
    (dstep {} s (.patch 4 .«open»)).bind (fun s' => dstep {} s' (.make ['u'] 4 .signup)) ≠ none := by
  decide

/-- Control (D4): "with a deploy-wide switch, a sign-up is made through a client the admin set `closed`". -/
theorem global_switch_bypasses :
    DReach { global := true } [(⟨[], []⟩, .create 1 (some .closed)), (⟨[(1, some .closed)], []⟩, .make ['u'] 1 .signup)]
      ⟨[(1, some .closed)], [(['u'], 1, .signup)]⟩ ∧ Door.signup ∉ doors (some .closed) := by
  have h1 : DReach { global := true } [(⟨[], []⟩, .create 1 (some .closed))] ⟨[(1, some .closed)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  exact ⟨.step _ h1 (by decide), by decide⟩

/-- Control (D2): "if a registration stores the mode its body asks, an account is made through a client whose mode no
admin wrote". -/
theorem picked_mode_breaks :
    DReach { regPicks := true } [(⟨[], []⟩, .register 1 (some .«open»)),
      (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)] ⟨[(1, some .«open»)], [(['u'], 1, .signup)]⟩ ∧
    ∀ m, ¬ AdminSet [(⟨[], []⟩, .register 1 (some .«open»)), (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)] 1 m := by
  have h1 : DReach { regPicks := true } [(⟨[], []⟩, .register 1 (some .«open»))] ⟨[(1, some .«open»)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  refine ⟨.step _ h1 (by decide), fun m ⟨x, hx, he⟩ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rcases he with he | he <;> cases he

/-- Control (D1, L5 of the review): "if a create with no mode stores a default (here `closed`), a client holds a mode no
admin wrote" (with an `open` default a door would open on it). -/
theorem default_mode_breaks :
    DReach { dflt := some .closed } [(⟨[], []⟩, .create 1 none)] ⟨[(1, some .closed)], []⟩ ∧
    ∀ m, ¬ AdminSet [(⟨[], []⟩, .create 1 none)] 1 m := by
  refine ⟨.step (tr := []) _ .nil (by decide), fun m ⟨x, hx, he⟩ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; rcases he with he | he <;> cases he

end Doors

end Z0laws.Accounts

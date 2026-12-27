import Z0laws.FlowAuthority
import Z0laws.Offboard
import Z0laws.Unique
import Z0laws.Audit
import Z0laws.Otp

/-!
# Accounts: no id stands for two sorts of actor; one account, one ID, and
# the sign-in modes (sections Link and Doors below); the account's
# kind and the last live owner (sections Kind and Reset)

The rule: "a flow, and everything whose id can stand as an actor,
never takes an id the sender chose". The hole it closes: a create may carry the client's UUID v4 id (z0 docs/schema.md,
`PrepareCreate`), and the primary key is per table, so whoever may create and activate a flow could give it a known
user's id; a run acts as `Principal{Actor: flowID, Kind: service}` (`runPrincipal`), so the run then matches every row on
`$actor.id` of that user and its writes are stamped with the user's id.

Model.
1. Resources are any type `R`; the marker `m : R → Bool` is the schema marker "this resource's record id can stand as
   `Actor` or in `Via`" (data, not a closed list). The laws hold for every marker. The instance `marked` over `Res` is
   z0's today: `user` and `flow` (`Actor`), `apiKey` (`Via` of an agent's key); every other resource, `oauth_client`
   included (its record id is in no Principal), is `data n`.
2. The store `St R` is every record ever created, `(resource, id)`; nothing leaves it (soft delete; the erase keeps
   a tombstone row).
3. A create `⟨r, body, d⟩` on `r`: `body` the id an outside caller chose, if any (REST, MCP, `/batch`, a flow step, a
   Hook's inner write); `d` the id drawn for it. `step m strict`: a body id on a marked resource is refused when `strict`
   (z0: 400 `invalid_id`); otherwise a body id is kept when the table `r` has no record with it (the old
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
(`unmarked_flow_breaks`). Nothing about the actors an outside IdP names (`oidc` prefix and `sub`). A hard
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

/-- One create, under the marker `m`. `strict` (z0): a body id on a marked resource is refused. A body id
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

/-- Rule: "no id stands for two sorts of actor": for every marker `m` (the schema marker "this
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

/-! ## Link: one account, one ID

The rule: "a person has one id; a sign-in through another provider resolves, through a link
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
  `credentials_changed_at` above it and above `OLD` (`credentialsStamp`, `greatest(z0.At, issued_max, OLD) + 1µs`;
  `credReset`), so a reset ends a link a leading clock made. Tests: a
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

/-- Fields of `login_identities` in `Unique`: issuer 0, subject 1, user 2. Rule: "`(issuer, subject) ↦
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
  /-- The IdP sign-up door: a new account `u`, its mailed code `n`, the proof stored on the challenge. -/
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

/-- Rule: "a link needs both proofs in one event; an address match never suffices": in every store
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

/-- Rule (on the link store): "a reachable store holds at most one link per pair", so the
link `linked` finds is the only one. -/
theorem link_pair_unique {g : LCfg} (hb : g.byEmail = false) {tr : List (LSt × LEv)} {s : LSt}
    (hs : LReach g tr s) : ∀ l1 ∈ s.links, ∀ l2 ∈ s.links, l1.iss = l2.iss → l1.sub = l2.sub → l1 = l2 :=
  pair_eq (lreach_ok hb hs).2.2.2

/-- Rule ("email equality never links"): "a door names only a new account": a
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

/-- Control (the address): "with a link by address, Mallory's Google account carrying Ana's address is linked to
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

/-- Control (the audience): "without the audience check, a proof of Ana's identity forwarded by another app with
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

/-- Control (`door_names_new_account`): "if a sign-up may name an existing account, Mallory signs up as Ana (she is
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

/-- Rule: "authority and trace depend on a sign-in only through its account, and one account is reached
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

/-- Control: "the prefix encoding is not injective: issuer 1 (bare) with subject `g:42` and issuer 2
(prefix `g:`) with subject `42` are one actor, so two people share one row of rights". -/
theorem prefix_not_injective :
    oldActor preG 1 ['g', ':', '4', '2'] = oldActor preG 2 ['4', '2'] ∧
    ((1 : ℕ), ['g', ':', '4', '2']) ≠ ((2 : ℕ), ['4', '2']) := by
  decide

/-- Control: "under the old encoding a bare issuer's subject equal to Ana's id acts as Ana" (an IdP administrator
sets it). -/
theorem bare_sub_acts_as_user : oldActor preG 1 Offboard.A = Offboard.A := rfl

/-- Control (`actor_of_account`'s second conjunct): "under the old encoding two sign-ins of two pairs
get one actor in a reachable store with no link and no event at all, so no link of either pair, and no event holding
both proofs, stands behind the shared actor". -/
theorem prefix_shares_without_link :
    LReach g7 [] L0 ∧ oldActor preG 1 ['g', ':', '4', '2'] = oldActor preG 2 ['4', '2'] ∧
    ((1 : ℕ), ['g', ':', '4', '2']) ≠ ((2 : ℕ), ['4', '2']) ∧ L0.links = [] :=
  ⟨.nil, prefix_not_injective.1, prefix_not_injective.2, rfl⟩

/-- Rule: "no live link, no act; no sign-in names or creates an account by itself": with no link of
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

/-- The earlier statement: the row of id `l.src` read without its user. -/
def linkedNoRow (go : OCfg) (o : OSt) (s : LSt) (i j : ℕ) (iat : Time) : Option Actor :=
  match s.links.find? (fun l => decide (l.iss = i ∧ l.sub = j)) with
  | some l => if authAux go o l.src && decide (o.sva l.user < iat) then some l.user else none
  | none => none

/-- The Offboard store where row 10 is Mallory's grant, not Ana's link row. -/
def oM : OSt := orun Offboard.g0 Offboard.o0 [(2, .issue .grant mal 10 2)]

/-- Control (`link_is_grant_aux`'s first conjunct): "reading the row of the link's id without its user,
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

/-- Rule: "a link is a credential of the grant kind, ended by a reset and refused while the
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

/-- Rule, its audit half (`keyed_writes_keep_history`): "writes confined to the keys `K` leave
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

/-! ## Doors: the sign-in modes per OAuth client

The rule: "the admin chooses, per OAuth client, `closed`, `invitation` or `open`; a client that an admin or a deploy
makes without a mode is `invitation`; a client a registration (RFC 7591) or CIMD made has no mode until an admin chooses
one, and admits no door until then; a mode that is cleared admits none; no door opens on a client that is there without
somebody's word; `open` is never a default, a parameter or a registrant's wish".

The guarantee is stated on doors, not on modes: a door that is open was opened by somebody's word or, the accept alone,
by a create that names no mode, and that door admits only somebody a person invited.

Model. Clients and their stored mode (`none`: no choice made; `invitation` is the stored value `invitation_only`); an
account made through a client and a door (`accept`: an invitation accepted; `signup`: a self sign-up, by address or by
an IdP proof). `dstep` is one transaction: `create` (an admin's API create or a deploy's seed record; with no mode it
stores `DCfg.dflt`), `register` (RFC 7591 or CIMD: stores none), `patch` (an admin's that names the mode, `none` clears
it; a replace that names a mode is one too), `replace` (a replace that leaves the mode out or says null; the model lets
it store any mode that admits no door the client's mode did not, z0 stores none, which shuts every door), `make` (the
door reads the client's stored mode in the same transaction). `DCfg` holds the broken designs: `global` (a deploy
switch, `identity.signup.open`, admits a sign-up whatever the client's mode), `regPicks` (a registration is stored as a
create is: the mode its body asks, or the default), `dflt` (another default than `invitation`) and `putDflt` (a replace
that leaves the mode out stores the default).

The bridge to Link: no theorem joins `DSt` and `LSt`. D3 is the joint rule: the Link's `signup` and `accept` events
run only inside a `make` this model admits (the door reads the mode in the same transaction as it writes the challenge
or the link).

Laws. `doors_of_mode` (`closed ↦ ∅`, `invitation ↦ {accept}`, `open ↦ {accept, signup}`, no mode `↦ ∅`; monotone);
`default_is_by_invitation` (a create with no mode is admitted, its client admits the accept and no sign-up, and no other
client's mode moves); `account_through_admitted_door` (every account came through a client whose stored mode then
admitted its door, a door opened before; a client with no mode admits none; every door a stored mode admits was opened,
`Opened`); `open_is_a_word` (a client stored `open` was created or patched `open` by name); `no_word_no_door` (over any
run with no patch that gives a client a mode, the client admits no door but those it admitted at the start: a registered and
a closed client stay shut; a door may shut); `last_word` (the same after a patch, against the mode it wrote: a cleared
client admits nothing until a patch gives it a mode). Witness `doors_witness`. Controls `global_switch_bypasses`,
`picked_mode_breaks`, `open_default_breaks`, `replace_default_breaks`.

What it does NOT say. Who may create or patch a client, and with which mode: that is the rows (D7). That a person who
accepts was invited by somebody who may: `Invite` and the rows.

The verify of a sign-up (`VSt`, `vstep`). A sign-up through a client makes its account unverified and records the
client (`users.signup_client_id`, `VUser.door`); its verify (the code that proves the address, the sign-up's own or one
sent again) reads that door and the client's stored mode in its transaction and admits only a mode that admits the
sign-up now. An account made another way (an admin, the owner, a sign-up with no client while the provider was off)
has no door and its verify asks none: the rules in force when it was made admitted it. `self_has_door`: from a store
where a row has a door exactly when a sign-up through a client made it (an empty store: no rows from before the
column), every reachable store keeps that. `verify_reads_door`: from such a store, every row a sign-up through a client
made that is verified was so in the store, or was verified by a step that read its own door and found a client whose
mode then admitted the sign-up. `verify_admits`: the verify admits exactly an unverified row whose door, if any,
admits now. Witness `door_verify_witness` (a client patched `closed` between the sign-up and the verify refuses it; an
admin-made account verifies with no door). Control `door_lost_skips` (a store without the door fact: a sign-up
through a client now closed, its door lost, verifies).

The world the Go must make true:
* (D1) `oauth_clients.signup_mode` nullable, no default of the column: a client stored with none before the default came
  keeps none. An API create or a seed record that leaves it out, or says null, stores `invitation`; a value that is no
  mode is refused.
* (D2) a registration stores NULL whatever its body says or leaves out: the default is not for it. A CIMD client has no
  row, so no mode.
* (D3) the sign-up door reads the client's mode in its transaction and admits only `open`; the accept admits
  `invitation` or `open`; NULL or `closed`: the same 404 `no_such_path` and 401 `invalid_invitation` as today.
* (D4) with the provider, `identity.signup.open` is not declared and `New` refuses `SignupOpen` with an `Issuer`.
* (D5) only an admin's create, patch or replace, or a seed record, writes `signup_mode`. The default is a create's
  alone: neither a patch nor a replace takes it. A patch to null stores NULL, and a patch that does not name the mode
  leaves it as it is, NULL too. A replace (PUT) that leaves the mode out or says null stores NULL, whatever was there:
  the client then admits nobody until a patch or a replace names a mode, and a sign-up that waits for its code is
  refused at its verify. The model asks less (no door opens): that it is NULL the Go test alone holds. Tests: a PUT
  without the mode and a PUT with null, over each mode and over NULL, store NULL; a PUT that names a mode stores it; a
  patch of the name of a client leaves its mode, NULL too.
* (D6) every sign-up through a client writes that client on its user row (`users.signup_client_id`) in its create; the
  column is immutable and no other path writes it (an admin's or the owner's create, a sign-up with no client: NULL); a
  verify of an account with a `signup_client_id` (the sign-up's own code or one sent again) reads the client's
  `signup_mode` in the verify's transaction and admits only `open`, else 401 `invalid_code` with nothing kept; NULL asks
  no client. Tests: each sign-up path through a client stores `signup_client_id`; a client patched `closed` between the
  sign-up and the verify: refused; an admin-made unverified account: its verify is admitted.
* (D7) the rows judge a create with the default in it: a row that lets somebody make `closed` clients only refuses a
  create that leaves the mode out.
* (D8) a client that was deleted never comes back, and its `client_id` is given to no other: no restore, ids drawn at
  random at a create and at a registration, a seed record made at the first install only. The model has no delete, so a
  client is there for ever; an id that came back through a create with no mode would open a door on it with no word.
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

/-- Rule: "`closed` admits no door, `invitation` the accept, `open` both, no mode none; a wider mode admits every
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
  /-- A write that names the mode; `none` clears it. -/
  | patch (c : ℕ) (m : Option SignupMode)
  /-- A replace that leaves the mode out or says null, and stores `r`. -/
  | replace (c : ℕ) (r : Option SignupMode)
  | make (u : Actor) (c : ℕ) (d : Door)
  deriving DecidableEq, Repr

structure DCfg where
  regPicks : Bool := false
  global : Bool := false
  /-- What a create with no mode stores. -/
  dflt : SignupMode := .invitation
  putDflt : Bool := false

def modeOf (s : DSt) (c : ℕ) : Option (Option SignupMode) :=
  (s.modes.find? (fun p => decide (p.1 = c))).map (·.2)

def addMode (s : DSt) (c : ℕ) (m : Option SignupMode) : DSt := { s with modes := s.modes ++ [(c, m)] }

def setMode (s : DSt) (c : ℕ) (m : Option SignupMode) : DSt :=
  { s with modes := s.modes.map (fun p => if p.1 = c then (c, m) else p) }

def dstep (g : DCfg) (s : DSt) : DEv → Option DSt
  | .create c m => if (modeOf s c).isNone then some (addMode s c (some (m.getD g.dflt))) else none
  | .register c m => if (modeOf s c).isNone
      then some (addMode s c (if g.regPicks then some (m.getD g.dflt) else none)) else none
  | .patch c m => if (modeOf s c).isSome then some (setMode s c m) else none
  | .replace c r => match modeOf s c with
    | some mo => if (∀ d ∈ doors r, d ∈ doors mo) ∨ (g.putDflt = true ∧ r = some g.dflt)
        then some (setMode s c r) else none
    | none => none
  | .make u c d => match modeOf s c with
    | some mo => if d ∈ doors mo ∨ (g.global = true ∧ d = .signup)
        then some { s with accts := s.accts ++ [(u, c, d)] } else none
    | none => none

inductive DReach (g : DCfg) : List (DSt × DEv) → DSt → Prop
  | nil : DReach g [] ⟨[], []⟩
  | step {tr : List (DSt × DEv)} {s s' : DSt} (e : DEv) : DReach g tr s → dstep g s e = some s' →
      DReach g (tr ++ [(s, e)]) s'

/-- The event `e` opens the door `d` of client `c`: a create or a patch that names a mode which admits `d`, or, for the
accept alone, a create (an admin's or a deploy's, never a registration) that names none. -/
def Opens (e : DEv) (c : ℕ) (d : Door) : Prop :=
  (∃ m, (e = .create c (some m) ∨ e = .patch c (some m)) ∧ d ∈ doors (some m)) ∨ (e = .create c none ∧ d = .accept)

def Opened (tr : List (DSt × DEv)) (c : ℕ) (d : Door) : Prop := ∃ x ∈ tr, Opens x.2 c d

def DInv (tr : List (DSt × DEv)) (s : DSt) : Prop :=
  (∀ a ∈ s.accts, ∃ pre s0 post, tr = pre ++ (s0, .make a.1 a.2.1 a.2.2) :: post ∧
    (∃ m, modeOf s0 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m)) ∧ Opened pre a.2.1 a.2.2) ∧
  ∀ p ∈ s.modes, ∀ d ∈ doors p.2, Opened tr p.1 d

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

theorem modeOf_add (s : DSt) (c : ℕ) (m : Option SignupMode) (c' : ℕ) :
    modeOf (addMode s c m) c' = (modeOf s c').or (if c = c' then some m else none) := by
  unfold modeOf addMode
  rw [List.find?_append]
  cases s.modes.find? (fun p => decide (p.1 = c')) <;> by_cases h : c = c' <;> simp [h]

theorem modeOf_set (s : DSt) (c : ℕ) (m : Option SignupMode) (c' : ℕ) :
    modeOf (setMode s c m) c' = if c' = c then (modeOf s c').map (fun _ => m) else modeOf s c' := by
  obtain ⟨L, A⟩ := s
  unfold modeOf setMode
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.find?_cons] at ih ⊢
    by_cases h : p.1 = c <;> by_cases h' : c' = c <;> by_cases h'' : p.1 = c' <;> simp_all

theorem opened_mono {tr : List (DSt × DEv)} {c : ℕ} {d : Door} (x : DSt × DEv) (h : Opened tr c d) :
    Opened (tr ++ [x]) c d := by
  obtain ⟨y, hy, he⟩ := h; exact ⟨y, List.mem_append_left _ hy, he⟩

theorem dstep_inv {g : DCfg} (hr : g.regPicks = false) (hgl : g.global = false) (hd : g.dflt = .invitation)
    (hp : g.putDflt = false) {tr : List (DSt × DEv)} {s s' : DSt} {e : DEv} (hi : DInv tr s)
    (h : dstep g s e = some s') : DInv (tr ++ [(s, e)]) s' := by
  obtain ⟨ha, hm⟩ := hi
  have oldA : ∀ a ∈ s.accts, ∃ pre s0 post, tr ++ [(s, e)] = pre ++ (s0, .make a.1 a.2.1 a.2.2) :: post ∧
      (∃ m, modeOf s0 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m)) ∧ Opened pre a.2.1 a.2.2 := by
    intro a h'
    obtain ⟨pre, s0, post, rfl, h1⟩ := ha a h'
    exact ⟨pre, s0, post ++ [(s, e)], by simp, h1⟩
  have oldM : ∀ p ∈ s.modes, ∀ d ∈ doors p.2, Opened (tr ++ [(s, e)]) p.1 d :=
    fun p h' d hd => opened_mono _ (hm p h' d hd)
  have self : ∀ c d, Opens e c d → Opened (tr ++ [(s, e)]) c d :=
    fun c d he => ⟨(s, e), List.mem_append_right _ (List.mem_singleton_self _), he⟩
  -- a write of one client's mode keeps the invariant when every door of the new mode was opened
  have add : ∀ c m, (∀ d ∈ doors m, Opened (tr ++ [(s, e)]) c d) → DInv (tr ++ [(s, e)]) (addMode s c m) := by
    refine fun c m hn => ⟨oldA, fun p h' => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact oldM p h'
    · rw [List.mem_singleton.1 h']; exact hn
  have set : ∀ c m, (∀ d ∈ doors m, Opened (tr ++ [(s, e)]) c d) → DInv (tr ++ [(s, e)]) (setMode s c m) := by
    refine fun c m hn => ⟨oldA, fun p h' => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h'
    split_ifs
    · exact hn
    · exact oldM q hq
  cases e with
  | create c m =>
    simp only [dstep] at h; split_ifs at h; cases h
    refine add _ _ fun d hdm => self c d ?_
    cases m with
    | none => exact .inr ⟨rfl, by simpa [hd, doors] using hdm⟩
    | some m => exact .inl ⟨m, .inl rfl, hdm⟩
  | register c m =>
    simp only [dstep, hr, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h; cases h
    exact add _ _ fun d hdm => by simp [doors] at hdm
  | patch c m =>
    simp only [dstep] at h; split_ifs at h; cases h
    refine set _ _ fun d hdm => self c d ?_
    cases m with
    | none => simp [doors] at hdm
    | some m => exact .inl ⟨m, .inr rfl, hdm⟩
  | replace c r =>
    cases hmo : modeOf s c with
    | none => simp [dstep, hmo] at h
    | some mo =>
      simp only [dstep, hmo] at h; split_ifs at h with hw; cases h
      have hw' : ∀ d ∈ doors r, d ∈ doors mo := by simpa [hp] using hw
      exact set _ _ fun d hdm => oldM (c, mo) (modeOf_mem hmo) d (hw' d hdm)
  | make u c d =>
    cases hmo : modeOf s c with
    | none => simp [dstep, hmo] at h
    | some mo =>
      simp only [dstep, hmo] at h; split_ifs at h with hdo; cases h
      have hd' : d ∈ doors mo := by simpa [hgl] using hdo
      refine ⟨fun a h' => ?_, oldM⟩
      rcases List.mem_append.1 h' with h' | h'
      · exact oldA a h'
      · rw [List.mem_singleton.1 h']
        cases mo with
        | none => simp [doors] at hd'
        | some m => exact ⟨tr, s, [], rfl, ⟨m, hmo, hd'⟩, hm (c, some m) (modeOf_mem hmo) d hd'⟩

/-- Rule: "a client that an admin or a deploy makes without a mode is by invitation": such a create of a new client is
admitted, an accept goes through the client and a sign-up does not, and the mode of every other client is what it
was. -/
theorem default_is_by_invitation {g : DCfg} (hgl : g.global = false) (hd : g.dflt = .invitation) {s : DSt} {c : ℕ}
    (hc : modeOf s c = none) :
    ∃ s', dstep g s (.create c none) = some s' ∧ modeOf s' c = some (some .invitation) ∧
      (∀ u, (dstep g s' (.make u c .accept)).isSome = true ∧ dstep g s' (.make u c .signup) = none) ∧
      ∀ c' ≠ c, modeOf s' c' = modeOf s c' := by
  have hm : modeOf (addMode s c (some .invitation)) c = some (some .invitation) := by simp [modeOf_add, hc]
  refine ⟨addMode s c (some .invitation), by simp [dstep, hc, hd], hm, fun u => ?_, fun c' h => ?_⟩
  · simp [dstep, hm, doors, hgl]
  · simp [modeOf_add, h.symm]

/-- Rule: "every account a door made came through a client whose stored mode then admitted that door, a door somebody
had opened before; a client with no mode admits no door; every door a stored mode admits was opened by an admin's or a
deploy's word, or, the accept alone, by their create that said nothing". -/
theorem account_through_admitted_door {g : DCfg} (hr : g.regPicks = false) (hgl : g.global = false)
    (hd : g.dflt = .invitation) (hp : g.putDflt = false) {tr : List (DSt × DEv)} {s : DSt} (hs : DReach g tr s) :
    (∀ a ∈ s.accts, ∃ pre s0 post, tr = pre ++ (s0, .make a.1 a.2.1 a.2.2) :: post ∧
      (∃ m, modeOf s0 a.2.1 = some (some m) ∧ a.2.2 ∈ doors (some m)) ∧ Opened pre a.2.1 a.2.2) ∧
    (∀ c, modeOf s c = some none → ∀ u d, dstep g s (.make u c d) = none) ∧
    ∀ p ∈ s.modes, ∀ d ∈ doors p.2, Opened tr p.1 d := by
  have hi : DInv tr s := by
    induction hs with
    | nil => exact ⟨fun a h => by simp at h, fun p h => by simp at h⟩
    | step e _ h ih => exact dstep_inv hr hgl hd hp ih h
  refine ⟨hi.1, fun c hc u d => ?_, hi.2⟩
  simp [dstep, hc, doors, hgl]

/-- Rule: "`open` never by a default, a parameter or a registrant": a client stored `open` was created or patched `open`
by name. -/
theorem open_is_a_word {g : DCfg} (hr : g.regPicks = false) (hd : g.dflt = .invitation) {tr : List (DSt × DEv)}
    {s : DSt} (hs : DReach g tr s) {c : ℕ} (hc : modeOf s c = some (some .«open»)) :
    ∃ x ∈ tr, x.2 = .create c (some .«open») ∨ x.2 = .patch c (some .«open») := by
  induction hs with
  | nil => simp [modeOf] at hc
  | @step tr s s' e _ h ih =>
    have old : modeOf s c = some (some .«open») →
        ∃ x ∈ tr ++ [(s, e)], x.2 = .create c (some .«open») ∨ x.2 = .patch c (some .«open») := fun h' => by
      obtain ⟨x, hx, he⟩ := ih h'; exact ⟨x, List.mem_append_left _ hx, he⟩
    have self : (e = .create c (some .«open») ∨ e = .patch c (some .«open»)) →
        ∃ x ∈ tr ++ [(s, e)], x.2 = .create c (some .«open») ∨ x.2 = .patch c (some .«open») :=
      fun he => ⟨(s, e), List.mem_append_right _ (List.mem_singleton_self _), he⟩
    cases e with
    | create c' m =>
      simp only [dstep] at h; split_ifs at h; cases h
      rw [modeOf_add] at hc
      cases hmo : modeOf s c with
      | some mo => exact old (by simpa [hmo] using hc)
      | none =>
        rw [hmo, Option.none_or] at hc; split_ifs at hc with h'
        subst h'
        cases m with
        | none => simp [hd] at hc
        | some m => exact self (.inl (by simpa using hc))
    | register c' m =>
      simp only [dstep, hr, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h; cases h
      rw [modeOf_add] at hc
      cases hmo : modeOf s c with
      | some mo => exact old (by simpa [hmo] using hc)
      | none => rw [hmo, Option.none_or] at hc; split_ifs at hc; cases hc
    | patch c' m =>
      simp only [dstep] at h; split_ifs at h; cases h
      rw [modeOf_set] at hc
      split_ifs at hc with h'
      · subst h'
        obtain ⟨_, -, hm⟩ := Option.map_eq_some_iff.1 hc
        exact self (.inr (by rw [hm]))
      · exact old hc
    | replace c' r =>
      cases hmo : modeOf s c' with
      | none => simp [dstep, hmo] at h
      | some mo =>
        simp only [dstep, hmo] at h; split_ifs at h with hw; cases h
        rw [modeOf_set] at hc
        split_ifs at hc with h'
        · subst h'
          obtain ⟨_, -, hm⟩ := Option.map_eq_some_iff.1 hc
          subst hm
          rcases hw with hw | ⟨-, hw⟩
          · refine old (hmo.trans ?_)
            have := hw .signup (by simp [doors])
            rcases mo with _ | _ | _ | _ <;> simp_all [doors]
          · simp [hd] at hw
        · exact old hc
    | make u c' d =>
      simp only [dstep] at h; split at h
      · split_ifs at h; cases h; exact old hc
      · cases h

/-- Rule: "no door opens on a client that is there without somebody's word": from any store, over any run with no patch
that gives client `c` a mode, `c` admits no door but those it admitted at the start. With `none` at the start (registered) or
`closed`: none at all. A door may shut (a clear, a replace that leaves the mode out). Here a replace that names a mode
is a patch. -/
theorem no_word_no_door {g : DCfg} (hp : g.putDflt = false) {c : ℕ} :
    ∀ (es : List DEv) (s s' : DSt) (mo : Option SignupMode), modeOf s c = some mo → (∀ m, .patch c (some m) ∉ es) →
      es.foldlM (dstep g) s = some s' → ∃ mo', modeOf s' c = some mo' ∧ ∀ d ∈ doors mo', d ∈ doors mo := by
  intro es
  induction es with
  | nil => intro s s' mo hc _ h; cases h; exact ⟨mo, hc, fun _ h => h⟩
  | cons e es ih =>
    intro s s' mo hc hn h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    have hn' : ∀ m, .patch c (some m) ∉ es := fun m hm => hn m (List.mem_cons_of_mem _ hm)
    -- one step
    have one : ∃ m1, modeOf t c = some m1 ∧ ∀ d ∈ doors m1, d ∈ doors mo := by
      cases e with
      | create c' m =>
        simp only [dstep] at ht; split_ifs at ht; cases ht
        exact ⟨mo, by simp [modeOf_add, hc], fun _ h => h⟩
      | register c' m =>
        simp only [dstep] at ht; split_ifs at ht <;> cases ht <;>
          exact ⟨mo, by simp [modeOf_add, hc], fun _ h => h⟩
      | patch c' m =>
        simp only [dstep] at ht; split_ifs at ht; cases ht
        by_cases h' : c = c'
        · subst h'
          cases m with
          | none => exact ⟨none, by simp [modeOf_set, hc], fun d h => by simp [doors] at h⟩
          | some m => exact absurd (List.mem_cons_self ..) (hn m)
        · exact ⟨mo, by simp [modeOf_set, hc, h'], fun _ h => h⟩
      | replace c' r =>
        cases hmo : modeOf s c' with
        | none => simp [dstep, hmo] at ht
        | some m =>
          simp only [dstep, hmo] at ht; split_ifs at ht with hw; cases ht
          by_cases h' : c = c'
          · subst h'
            rw [hc] at hmo; cases hmo
            exact ⟨r, by simp [modeOf_set, hc], by simpa [hp] using hw⟩
          · exact ⟨mo, by simp [modeOf_set, hc, h'], fun _ h => h⟩
      | make u c' d =>
        simp only [dstep] at ht; split at ht
        · split_ifs at ht; cases ht; exact ⟨mo, hc, fun _ h => h⟩
        · cases ht
    obtain ⟨m1, h1, h2⟩ := one
    obtain ⟨m2, h3, h4⟩ := ih t s' m1 h1 hn' h
    exact ⟨m2, h3, fun d hd => h2 d (h4 d hd)⟩

/-- Rule: "the last word holds": after a patch of client `c` to `m` (`none` clears it), over any run with no patch that
gives `c` a mode, `c` admits no door that `m` does not. Cleared or `closed`: none at all. -/
theorem last_word {g : DCfg} (hp : g.putDflt = false) {c : ℕ} {m : Option SignupMode} {s t s' : DSt} {es : List DEv}
    (h : dstep g s (.patch c m) = some t) (hn : ∀ m, .patch c (some m) ∉ es) (hr : es.foldlM (dstep g) t = some s') :
    ∃ mo', modeOf s' c = some mo' ∧ ∀ d ∈ doors mo', d ∈ doors m := by
  refine no_word_no_door hp es t s' m ?_ hn hr
  simp only [dstep] at h; split_ifs at h with hc; cases h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hc
  simp [modeOf_set, hx]

/-- Witness (`doors_of_mode`, `account_through_admitted_door`, `default_is_by_invitation`, `no_word_no_door`,
`last_word`): "client 1 in `invitation` refuses a sign-up and admits an accept; client 2 `closed` refuses both; client
3 `open` admits both; a create with no mode stores `invitation`; a registration asking `open` stores none and admits
nothing until an admin's patch; client 1 cleared admits nothing, a replace that leaves the mode out keeps it so, and an
admin's patch opens it again; such a replace cannot open client 2, and it shuts both doors of client 3". -/
theorem doors_witness :
    let s : DSt := ⟨[(1, some .invitation), (2, some .closed), (3, some .«open»), (4, none)], []⟩
    dstep {} s (.make ['u'] 1 .signup) = none ∧ (dstep {} s (.make ['u'] 1 .accept)).isSome ∧
    dstep {} s (.make ['u'] 2 .signup) = none ∧ dstep {} s (.make ['u'] 2 .accept) = none ∧
    (dstep {} s (.make ['u'] 3 .signup)).isSome ∧ (dstep {} s (.make ['u'] 3 .accept)).isSome ∧
    dstep {} ⟨[], []⟩ (.create 5 none) = some ⟨[(5, some .invitation)], []⟩ ∧
    dstep {} ⟨[], []⟩ (.register 4 (some .«open»)) = some ⟨[(4, none)], []⟩ ∧
    dstep {} s (.make ['u'] 4 .signup) = none ∧ dstep {} s (.make ['u'] 4 .accept) = none ∧
    (dstep {} s (.patch 4 (some .«open»))).bind (fun s' => dstep {} s' (.make ['u'] 4 .signup)) ≠ none ∧
    [.patch 1 none, .make ['u'] 1 .accept].foldlM (dstep {}) s = none ∧
    ([.patch 1 none, .replace 1 none].foldlM (dstep {}) s).isSome ∧
    [.patch 1 none, .replace 1 none, .make ['u'] 1 .accept].foldlM (dstep {}) s = none ∧
    dstep {} s (.replace 2 (some .invitation)) = none ∧
    ([.patch 1 none, .patch 1 (some .invitation), .make ['u'] 1 .accept].foldlM (dstep {}) s).isSome ∧
    (dstep {} s (.replace 3 none)).isSome ∧
    [.replace 3 none, .make ['u'] 3 .signup].foldlM (dstep {}) s = none ∧
    [.replace 3 none, .make ['u'] 3 .accept].foldlM (dstep {}) s = none := by
  decide

/-- Control (D4): "with a deploy-wide switch, a sign-up is made through a client the admin set `closed`". -/
theorem global_switch_bypasses :
    DReach { global := true } [(⟨[], []⟩, .create 1 (some .closed)), (⟨[(1, some .closed)], []⟩, .make ['u'] 1 .signup)]
      ⟨[(1, some .closed)], [(['u'], 1, .signup)]⟩ ∧ Door.signup ∉ doors (some .closed) := by
  have h1 : DReach { global := true } [(⟨[], []⟩, .create 1 (some .closed))] ⟨[(1, some .closed)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  exact ⟨.step _ h1 (by decide), by decide⟩

/-- Control (D2): "if a registration is stored as a create is, a sign-up is made through a client that asked `open` for
itself, and an accept through one that said nothing and took the default; nobody opened either door". -/
theorem picked_mode_breaks :
    (DReach { regPicks := true } [(⟨[], []⟩, .register 1 (some .«open»)),
      (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)] ⟨[(1, some .«open»)], [(['u'], 1, .signup)]⟩ ∧
    ¬ Opened [(⟨[], []⟩, .register 1 (some .«open»)), (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)] 1 .signup) ∧
    DReach { regPicks := true } [(⟨[], []⟩, .register 1 none),
      (⟨[(1, some .invitation)], []⟩, .make ['u'] 1 .accept)] ⟨[(1, some .invitation)], [(['u'], 1, .accept)]⟩ ∧
    ¬ Opened [(⟨[], []⟩, .register 1 none), (⟨[(1, some .invitation)], []⟩, .make ['u'] 1 .accept)] 1 .accept := by
  have h1 : DReach { regPicks := true } [(⟨[], []⟩, .register 1 (some .«open»))] ⟨[(1, some .«open»)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  have h2 : DReach { regPicks := true } [(⟨[], []⟩, .register 1 none)] ⟨[(1, some .invitation)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  exact ⟨⟨.step _ h1 (by decide), by simp [Opened, Opens]⟩, .step _ h2 (by decide), by simp [Opened, Opens]⟩

/-- Control (D1): "with a default of `open`, an admin's create that says nothing of the mode lets a stranger make an
account for themselves, and nobody opened that door". -/
theorem open_default_breaks :
    DReach { dflt := .«open» } [(⟨[], []⟩, .create 1 none), (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)]
      ⟨[(1, some .«open»)], [(['u'], 1, .signup)]⟩ ∧
    ¬ Opened [(⟨[], []⟩, .create 1 none), (⟨[(1, some .«open»)], []⟩, .make ['u'] 1 .signup)] 1 .signup := by
  have h1 : DReach { dflt := .«open» } [(⟨[], []⟩, .create 1 none)] ⟨[(1, some .«open»)], []⟩ :=
    .step (tr := []) _ .nil (by decide)
  exact ⟨.step _ h1 (by decide), by simp [Opened, Opens]⟩

/-- Control (D5; `no_word_no_door`, `last_word`): "if a replace that leaves the mode out takes the default as a create
does, a client an admin made `closed` admits an accept after a write that never spoke of the mode, and so does one
whose mode was cleared". The first run breaks `account_through_admitted_door` too (nobody opened the accept); in the
second the create opened it, and the clear is the last word. -/
theorem replace_default_breaks :
    ([.create 1 (some .closed), .replace 1 (some .invitation), .make ['u'] 1 .accept].foldlM
      (dstep { putDflt := true }) ⟨[], []⟩) = some ⟨[(1, some .invitation)], [(['u'], 1, .accept)]⟩ ∧
    ([.create 1 none, .patch 1 none, .replace 1 (some .invitation), .make ['u'] 1 .accept].foldlM
      (dstep { putDflt := true }) ⟨[], []⟩) = some ⟨[(1, some .invitation)], [(['u'], 1, .accept)]⟩ ∧
    [.create 1 (some .closed), .replace 1 (some .invitation)].foldlM (dstep {}) ⟨[], []⟩ = none := by
  decide

/-! ### The verify of a sign-up: the door read again -/

/-- A user row as the verify reads it: its id, the client its sign-up came through (`users.signup_client_id`; `none`:
none recorded), whether a sign-up through a client made it (`viaClient`: a fact of the model, not a column;
`self_has_door` makes it the column being set), whether its address is verified. -/
structure VUser where
  id : Actor
  door : Option ℕ
  viaClient : Bool
  verified : Bool
  deriving DecidableEq, Repr

structure VSt where
  d : DSt
  users : List VUser
  deriving DecidableEq, Repr

inductive VEv
  /-- A step of the doors; a `make` through `signup` also writes the new account's row, unverified, with its door. -/
  | door (e : DEv)
  /-- An account made another way, unverified, with no door: an admin's or the owner's create, or a sign-up with no
  client (the provider off), which the rules in force when it was made admitted. -/
  | create (u : Actor)
  /-- A right code that proves the address of the account `u` (the sign-up's own code or one sent again). -/
  | verify (u : Actor)
  deriving DecidableEq, Repr

/-- The door's answer at a verify, as the Go reads it: no door, no question; a door, the client's stored mode, read
now, admits the sign-up. -/
def doorOk (d : DSt) (x : VUser) : Bool :=
  match x.door with
  | some c => match modeOf d c with
    | some mo => decide (Door.signup ∈ doors mo)
    | none => false
  | none => true

/-- One transaction. A verify reads the account's row and, when it has a door, the client's mode. -/
def vstep (s : VSt) : VEv → Option VSt
  | .door e => (dstep {} s.d e).map fun d' => ⟨d', match e with
      | .make u c .signup => s.users ++ [⟨u, some c, true, false⟩]
      | _ => s.users⟩
  | .create u => some { s with users := s.users ++ [⟨u, none, false, false⟩] }
  | .verify u => match s.users.find? (fun y => decide (y.id = u)) with
    | some x => if x.verified = false ∧ doorOk s.d x = true then
        some { s with users := s.users.map (fun y => if y = x then { y with verified := true } else y) }
      else none
    | none => none

/-- The runs from the store `s0`. -/
inductive VReach (s0 : VSt) : List (VSt × VEv) → VSt → Prop
  | nil : VReach s0 [] s0
  | step {tr : List (VSt × VEv)} {s s' : VSt} (e : VEv) : VReach s0 tr s → vstep s e = some s' →
      VReach s0 (tr ++ [(s, e)]) s'

/-- The door fact of a store: a row has a door exactly when a sign-up through a client made it. -/
def DoorInv (s : VSt) : Prop := ∀ x ∈ s.users, x.viaClient = true ↔ x.door.isSome = true

instance (s : VSt) : Decidable (DoorInv s) := by unfold DoorInv; infer_instance

/-- Rule: "every sign-up through a client writes its door, and no other path writes one": from a store with the door
fact (an empty one: no rows from before the column), every reachable store has it. -/
theorem self_has_door {s0 s : VSt} {tr : List (VSt × VEv)} (h0 : DoorInv s0) (hs : VReach s0 tr s) : DoorInv s := by
  induction hs with
  | nil => exact h0
  | @step tr s s' e _ h ih =>
    intro x hx
    cases e with
    | door e =>
      simp only [vstep, Option.map_eq_some_iff] at h
      obtain ⟨d', -, rfl⟩ := h
      split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact ih x hx
        · rw [List.mem_singleton.1 hx]; simp
      · exact ih x hx
    | create u =>
      simp only [vstep, Option.some.injEq] at h
      subst h
      rcases List.mem_append.1 hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton.1 hx]; simp
    | verify u =>
      simp only [vstep] at h
      cases hf : s.users.find? (fun y => decide (y.id = u)) with
      | none => simp [hf] at h
      | some y =>
        simp only [hf] at h
        split_ifs at h
        cases h
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx
        have := ih y' hy'
        split_ifs <;> simpa using this

/-- A verify of `x` in the trace read `x`'s own door: its state held `x` unverified, and the door named a client
whose stored mode then admitted the sign-up. -/
def ReadDoor (tr : List (VSt × VEv)) (x : VUser) : Prop :=
  ∃ p ∈ tr, p.2 = .verify x.id ∧ { x with verified := false } ∈ p.1.users ∧
    ∃ c, x.door = some c ∧ ∃ m, modeOf p.1.d c = some (some m) ∧ Door.signup ∈ doors (some m)

theorem readDoor_mono {tr : List (VSt × VEv)} {x : VUser} (q : VSt × VEv) (h : ReadDoor tr x) :
    ReadDoor (tr ++ [q]) x := by
  obtain ⟨p, hp, h1⟩ := h; exact ⟨p, List.mem_append_left _ hp, h1⟩

/-- Rule: "a verify of an account a sign-up through a client made asks that client's mode again": along every run
from a store with the door fact, every such row that is verified was so in the store, or was verified by a step that
read its own door and found a client whose stored mode then admitted the sign-up. -/
theorem verify_reads_door {s0 s : VSt} {tr : List (VSt × VEv)} (h0 : DoorInv s0) (hs : VReach s0 tr s) :
    ∀ x ∈ s.users, x.viaClient = true → x.verified = true → x ∈ s0.users ∨ ReadDoor tr x := by
  induction hs with
  | nil => exact fun x hx _ _ => .inl hx
  | @step tr s s' e hr h ih =>
    intro x hx hself hver
    have old : x ∈ s.users → x ∈ s0.users ∨ ReadDoor (tr ++ [(s, e)]) x := fun h' =>
      (ih x h' hself hver).imp id (readDoor_mono _)
    cases e with
    | door e =>
      simp only [vstep, Option.map_eq_some_iff] at h
      obtain ⟨d', -, rfl⟩ := h
      split at hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact old hx
        · rw [List.mem_singleton.1 hx] at hver; cases hver
      · exact old hx
    | create u =>
      simp only [vstep, Option.some.injEq] at h
      subst h
      rcases List.mem_append.1 hx with hx | hx
      · exact old hx
      · rw [List.mem_singleton.1 hx] at hver; cases hver
    | verify u =>
      simp only [vstep] at h
      cases hf : s.users.find? (fun y => decide (y.id = u)) with
      | none => simp [hf] at h
      | some y =>
        simp only [hf] at h
        split_ifs at h with hc
        cases h
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx
        by_cases hyy : y' = y
        · subst hyy
          simp only [ite_true] at hself hver ⊢
          right
          have hid : y'.id = u := by simpa using List.find?_some hf
          have hmem := List.mem_of_find?_eq_some hf
          have hy0 : ({ ({ y' with verified := true } : VUser) with verified := false } : VUser) = y' := by
            cases y'; simp_all
          refine ⟨(s, .verify u), List.mem_append_right _ (List.mem_singleton_self _), by simp [hid], by
            rw [hy0]; exact hmem, ?_⟩
          have hsome : y'.door.isSome = true := (self_has_door h0 hr y' hmem).1 (by simpa using hself)
          have hd : doorOk s.d y' = true := hc.2
          unfold doorOk at hd
          split at hd
          · rename_i c hc'
            split at hd
            · rename_i mo hmo
              cases mo with
              | none => simp [doors] at hd
              | some m => exact ⟨c, by simp [hc'], m, hmo, by simpa using hd⟩
            · cases hd
          · rename_i hc'; simp [hc'] at hsome
        · exact old (by simpa [hyy] using hy')

/-- Rule: "a verify admits exactly an unverified account whose door, if it has one, admits the sign-up now", both
halves: the row the verify finds by its id is verified when it is unverified and its door answers yes (no door: an
account made another way, which asks none), and the verify is refused otherwise. An invited account is made verified
(the accept proves the address) and never verifies; the model has no invitation row. -/
theorem verify_admits (s : VSt) (u : Actor) (x : VUser) (hf : s.users.find? (fun y => decide (y.id = u)) = some x) :
    ((vstep s (.verify u)).isSome = true ↔ x.verified = false ∧ doorOk s.d x = true) ∧
      ∀ s', vstep s (.verify u) = some s' → { x with verified := true } ∈ s'.users := by
  refine ⟨?_, fun s' h => ?_⟩
  · simp only [vstep, hf]
    split_ifs with hc <;> simp [hc]
  · simp only [vstep, hf] at h
    split_ifs at h
    cases h
    exact List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hf, by simp⟩

/-- Witness: client 1 `open`, client 2 `closed`; an admin-made account `b` (no door), a store with the door fact. A
sign-up `u` through client 1 records door 1 and verifies; after an admin's patch of client 1 to `closed` its verify is
refused; `b` verifies with no door; an account `c` made another way verifies with no door. -/
theorem door_verify_witness :
    let s0 : VSt := ⟨⟨[(1, some .«open»), (2, some .closed)], []⟩, [⟨['b'], none, false, false⟩]⟩
    let s1 := vstep s0 (.door (.make ['u'] 1 .signup))
    DoorInv s0 ∧ (s1.map (·.users.getLast?)) = some (some ⟨['u'], some 1, true, false⟩) ∧
      (s1.bind (vstep · (.verify ['u']))).isSome ∧
      ((s1.bind (vstep · (.door (.patch 1 (some .closed))))).bind (vstep · (.verify ['u']))) = none ∧
      (vstep s0 (.verify ['b'])).isSome ∧ ((vstep s0 (.create ['c'])).bind (vstep · (.verify ['c']))).isSome := by
  decide

/-- Control (a store without the door fact): a row a sign-up through client 2 made, with no door (what a migration
that adds the column with no backfill leaves), and client 2 `closed` now. Its verify commits with no door read. The
store hypothesis of `verify_reads_door` is the one that rules it out. -/
theorem door_lost_skips :
    let s0 : VSt := ⟨⟨[(2, some .closed)], []⟩, [⟨['n'], none, true, false⟩]⟩
    let s1 : VSt := ⟨⟨[(2, some .closed)], []⟩, [⟨['n'], none, true, true⟩]⟩
    ¬ DoorInv s0 ∧ VReach s0 [(s0, .verify ['n'])] s1 ∧ ⟨['n'], none, true, true⟩ ∈ s1.users ∧
      (⟨['n'], none, true, true⟩ : VUser) ∉ s0.users ∧ ¬ ReadDoor [(s0, .verify ['n'])] ⟨['n'], none, true, true⟩ := by
  refine ⟨by decide, .step (tr := []) _ .nil (by decide), by decide, by decide, ?_⟩
  rintro ⟨_, _, _, _, c, hc, _⟩
  cases hc

end Doors

/-! ## Kind: an account's kind is a fact; the last live owner

The rules: "whether a user is
a person is identity's own fact, set at create and never changed, never a row; who may create a non-person user is a
row; a non-person cannot set or reset a password, enrol a passkey or a factor, accept an invitation, link an outside
IdP, or log in as a person; `oauth_client.actor_id` names a non-person only" ("no id stands for two sorts of
actor"); "no action disables or deletes the last live owner".
The start refuses a non-person owner
and the law counts live, enabled PERSON owners; an owner key that names no user never counts as live; the kind
is read at EVERY issue, through one predicate the paths share, and the law holds from any store. The holes they
close: a reset to a standing agent's address gave it a password and a person login; a row
allowing `disable` could disable every owner ("nothing stops a person who disables or deletes the only
administrator's account").

Model. Accounts (`Acct`: id, address, kind, live, enabled), the person credentials and logins issued (`creds`: the
holder and the path; a refresh, a code redeemed, a second step and a link's sign-in are issues too), the machine
clients' actors (`clients`), the owner set in force as the ids the last declaration that acted resolved (`owners`,
what the seven tables name; a member with no live account is a key the start kept as given), its addresses (`oaddrs`),
whether a declaration has acted (`declared`) and whether the one in force named a live account when it acted
(`anchored`). An event is one transaction: `judge` what it reads and decides on
its snapshot, `eff` what it writes; `arun` runs the committed ones in their serial order. Every event carries the answer
of the rows (`row`, any value). The person paths are one event over `PPath`, each judged by ONE predicate (`isPerson`,
the Go's shared SQL predicate). `KCfg` holds the weakened designs, each dropped by a control; z0 is `kz0`. A
declaration is one that acts (`Kinds.declare_once`); the start's check of a member is `memberOk` (every live account it
names is enabled, Kinds D2, and a person, G-O5).

Laws.
* `kind_is_fact`: along every run z0 accepts, from any store, every account keeps its kind (a `patch` naming the kind
  is refused whatever the row; no other event writes it).
* `login_subject_person` (from ANY store, one made before the kind existed included): every credential or login a run issues is
  held by a person account, and every client it makes acts as a non-person; `creds_all_persons`, the corollary from the
  empty store. It complements `Kinds.person_token_origin` (a) (a login token is of kind person; here its subject is a
  person account), with no theorem joining the two models.
* `one_user_never_both` (from the empty store): a machine client's actor is a non-person and holds no person
  credential.
* `snapshot_pair_keeps_kinds`, `never_both_judged`: the kind parts hold for any events judged on ONE snapshot (the
  column is never written), so a client's create racing a password set needs no isolation beyond a committed read.
* `last_live_owner` (from the empty store; `owner_run` from any store where `OwnInv` holds): in the serial order, whatever
  the rows say, once a declaration that named a live account has acted (`anchored`), some owner is a live, enabled
  person. `kept_only_owners`, the other case: a declaration that named only kept keys (which never count) leaves a
  non-empty set naming no live account while it is in force.
Witnesses: `kinds_witness`, `last_owner_refused`, `handover_works` (a hand-over, then the old owner disabled and
deleted; an owner disabled and enabled counts again), `kept_owner_never_counts`. Controls: `ungated_path_breaks` (for
EVERY path, its check alone dropped), `writable_kind_breaks`, `ungated_client_breaks`, `derived_kind_race` (refused serially in both orders, broken on one snapshot), `no_guard_strands`, `snapshot_disables_strand`
(two disables on one snapshot; serially refused), `handover_disable_race` (a declaration of Bob and Bob's disable on one
snapshot; serially refused in both orders), `by_address_strands` (the owner set read by address: Ann moves, Mallory
takes her old address, Ann's disable passes), `nonperson_owner_strands`, `ext_counts_strands`,
`empty_declaration_breaks`, `deleted_owner_breaks` (the only owner's delete), `create_owner_id_breaks` (a
create taking a kept key's id), `snapshot_creates_one_id` (the primary key's job).

What it does NOT say. That `PPath` lists every path that issues a person credential or login (a World item: G-K3). The
rows' content (any value). The 409 of a user delete while a client acts as them, and the cascade of the user's records
(`SetWrite`). Concurrency beyond the serial order for the owner refusal: the law holds for the committed transactions in
a serial order, and the two controls show that snapshot isolation or READ COMMITTED alone break it, so the Go runs them
SERIALIZABLE (G-O3). From a store made before the kind existed, `login_subject_person` says only that no run ADDS a credential to a non-person or
a client to a person. No bridge to `Reset` beyond its `M` (the ids whose kind is not person, a parameter of a run:
constant along it by `kind_is_fact`; the two models' ids are of different types).

The world the Go must make true (the Go test list):
* (G-K1) `users` has the kind (person or not) NOT NULL, written once by identity's create; an `Immutable` member, so a
  write naming it is 400 `immutable` by every route (REST, MCP, `/batch`, a flow step, a Hook's inner write, a `z0.Do`),
  whatever the rows. User ids are unique (the primary key: two creates of one id on one snapshot both pass every check,
  `snapshot_creates_one_id`, and the key refuses the second) and drawn fresh (W1: never an id already used, owner keys
  included, the model's `u ∉ owners`); `email_key` is unique among live users (`addrUsed`). Test: an owner's PATCH of the
  kind under an allowing row; a Hook and a flow step that set it.
* (G-K2) Who may create a non-person is a row: the create is judged by the `user` table with the kind in the record;
  a sign-up, an invitation's accept and the owner's resolve create persons only. Test: a row that refuses the
  non-person create (403) and one that admits it (201); every Standing helper of `examples/erp` makes a non-person.
* (G-K3) The kind is read at EVERY issue, by ONE SQL predicate next to `identity.can_act` (for example
  `identity.can_login(u)` = `can_act(u)` and `kind = 'person'`) in the statement that finds the user, in the issuing
  transaction: the session ask when its kind is person (`askSession` and its callers `newBrowser`, `pairWriter`,
  `enrolStep`, `rotate` (a refresh), `issueCode`, `codeGrant` (the code exchange)), the password login, the OTP start
  (verify, reset: a non-person's address answered as unknown) and the code success (the challenge's user), the Linked
  sign-in (`selLinked`), and every credential maker: `change_password`, `POST /password`, the reset's new password,
  the invitation's accept, `begin_passkey`/`add_passkey` and the passkey login, `enrol_factor`/`confirm_factor`,
  `regenerate_recovery`, `/login/mfa/enrol` and its confirm, `mfa_enrol_submit`, `start_link`/`link`. `clientGrant` is a
  machine's own and reads no such predicate. No migration clean-up (no deployment). A new such path is a review item.
  Test: one refusal per path, from a store where the non-person already holds a password, a family, a challenge and a
  link (made before the check).
* (G-K4) The reset (section Reset): a non-person's address is answered as an unknown address: the same status, body and
  statements, the challenge bound to no user, the same mail as for an unknown address (test only: the outbox row
  compared byte for byte; the model shows the person view after the run is equal, `same_answers_same_view`). Test: the
  answers of a start and a code for a non-person's address and for an address no account has, compared byte for byte.
* (G-K5) `oauth_client.actor_id` names a live non-person: the client's create reads the actor's kind in its
  transaction, whatever the rows; the actor never changes (today's rule). Test: a person actor refused; a non-person
  admitted.
* (G-K6) The kind checks run at any isolation that reads committed rows (READ COMMITTED included): the column is never
  written after the create (`snapshot_pair_keeps_kinds`). Test: a client's create and a password set for one user,
  concurrent, in both orders: never both.
* (G-O1) The owner set the refusal reads is the ids the last declaration that acted resolved (the ids its seven tables
  name), kept with that declaration (`z0_owner` holds the addresses only today: it gains the ids, or an equivalent the
  start writes in its transaction), never resolved again by address (`by_address_strands`). Test: the owner changes
  address, a new account takes the old one, the owner's disable is refused.
* (G-O2) A `disable` and a delete of a member are refused, whatever the rows (an allowing row included), when no
  other member is a live (not deleted), enabled account; a member key that names no user (`keptOwner`, an outside
  verifier's actor) never counts (`ext_counts_strands`); `enable` is never refused by it. Every route: core's
  `disable` action and core's delete of `user` have no `Only`, so the refusal sits in the `User` Hook (which today
  returns nil for `OpDelete`), and covers REST, MCP, `/batch`, a flow step, a Hook's inner write, a `z0.Do`, the erase
  and any cascade delete of a user. Test: the only owner's disable and delete under allowing rows; two owners:
  one disabled, then the other refused; Ann and a kept key: Ann's disable refused.
* (G-O3) Isolation (chosen per transaction): the disable or delete reads the owner set (`z0_owner`) and the
  members' rows in its own transaction at SERIALIZABLE, retried on 40001; the start stays SERIALIZABLE (Kinds D2).
  Anomalies ruled out: the write skew of two disables (`snapshot_disables_strand`) and the hand-over racing the new
  owner's disable (`handover_disable_race`: the declaration's `z0_owner` insert is a phantom for the disable's read, so
  a row lock on the old owners' rows does not rule it out). Tests: two concurrent disables of the two owners, exactly
  one commits; a declaration of Bob racing Bob's disable, exactly one commits.
* (G-O4) A hand-over still works (`handover_works`): after a new set acts, the old owner may be disabled and deleted;
  the start keeps refusing a disabled member, and a declaration names at least one member (`empty_declaration_breaks`).
  `docs/identity.md`'s line "nothing stops a person who disables or deletes the only administrator's account" goes.
* (G-O5) The start refuses a member whose account is a non-person, whatever the rows, with no `z0_owner` row
  written (`nonperson_owner_strands`). Test: `Z0_OWNER` naming a standing agent's address alone, and with a person:
  refused, no row.
-/

section Kind

/-- An account's kind: a person, or not (an AI agent's, a machine's or a service's account: identity does
not split them; the principal kinds are `Kinds.Kind`). -/
inductive AK | person | other
  deriving DecidableEq, Repr

/-- The paths that make or use a person's factor: a person login (a password, an email code, a passkey, a
second step, a refresh of a person family), a password set or change, a reset, a passkey enrolment, a second factor's
enrolment, an invitation's accept, an outside provider's link. -/
inductive PPath | login | password | reset | passkey | factor | accept | link
  deriving DecidableEq, Repr

/-- An account (`users`): its id, its address, its kind, live (not deleted) and enabled (`disabled_at` null). -/
structure Acct where
  id : ℕ
  addr : ℕ
  kind : AK
  live : Bool
  on : Bool
  deriving DecidableEq, Repr

/-- The store: the accounts; the person credentials made, each with its holder and the path that made it (a password,
a login family, a passkey, a factor, an accepted invitation, a link); the actors of the machine clients
(`oauth_client.actor_id`); the owner set in force as the ids the last declaration that acted resolved (what the seven
tables name; a member that is no live account is a key the start kept as given, `keptOwner`), its addresses,
whether a declaration has acted, and whether the one in force named a live account when it acted (`anchored`). -/
structure KS where
  accts : List Acct
  creds : List (ℕ × PPath)
  clients : List ℕ
  owners : List ℕ
  oaddrs : List ℕ
  declared : Bool
  anchored : Bool
  deriving DecidableEq, Repr

def kE : KS := ⟨[], [], [], [], [], false, false⟩

/-- The events, each one transaction. `row` is the answer of the rows (any value: every law holds whatever the rows
say). `create`: identity's create of a user of kind `k` (who may create a non-person is the row). `person`: a person
path for `u`. `client`: the create of a machine client acting as `u`. `patch`: a write naming the kind, by any route
(the API, a row, a Hook, a flow step). `readdr`: the account's proved change of address. `disable`, `enable`,
`delete`: the administrator's actions. `declare A I`: a declaration that acts (`Kinds.declare_once`: a set new to the
history) of the addresses `A` resolved to the ids `I`; a replay changes nothing (`Kinds.replay_changes_nothing`) and is
no event here. -/
inductive KEv
  | create (u a : ℕ) (k : AK) (row : Bool)
  | person (p : PPath) (u : ℕ) (row : Bool)
  | client (u : ℕ) (row : Bool)
  | patch (u : ℕ) (k : AK) (row : Bool)
  | readdr (u a : ℕ)
  | disable (u : ℕ) (row : Bool)
  | enable (u : ℕ) (row : Bool)
  | delete (u : ℕ) (row : Bool)
  | declare (A I : List ℕ)
  deriving DecidableEq, Repr

/-- The design and its weakenings (each dropped by a control). `gate p`: the path `p` refuses a non-person.
`clientGate`: a machine client's actor must be a non-person. `fixed`: no write changes the kind. `derived`: the kind is
not a column but derived from the edge (a user is a non-person when a client names it).
`lastOwner`: the last-owner refusal. `byAddr`: the owner set read by the declared addresses, not by the resolved ids.
`ownerPerson`: the start refuses a member that is a live non-person (G-O5). `extLive`: a member that is no live account
(a kept key) counts as live. `nonEmpty`: a declaration names at least one member. `freshOwner`: a create never takes an
owner key's id (W1). z0: `kz0`. -/
structure KCfg where
  gate : PPath → Bool := fun _ => true
  clientGate : Bool := true
  fixed : Bool := true
  derived : Bool := false
  lastOwner : Bool := true
  byAddr : Bool := false
  ownerPerson : Bool := true
  extLive : Bool := false
  nonEmpty : Bool := true
  freshOwner : Bool := true

def kz0 : KCfg := {}

def acct (s : KS) (u : ℕ) : Option Acct := s.accts.find? fun a => decide (a.id = u)

def kindOf (s : KS) (u : ℕ) : Option AK := (acct s u).map (·.kind)

/-- `u` is live and enabled. -/
def liveOn (s : KS) (u : ℕ) : Bool := s.accts.any fun a => decide (a.id = u) && a.live && a.on

/-- `u` is a live account (of any kind, enabled or not). -/
def hasLive (s : KS) (u : ℕ) : Bool := s.accts.any fun a => decide (a.id = u) && a.live

/-- `u` is a live, enabled person account. -/
def livePerson (s : KS) (u : ℕ) : Bool :=
  s.accts.any fun a => decide (a.id = u) && a.live && a.on && decide (a.kind = .person)

/-- The start's check of a member (Kinds D2, G-O5): every live account with that id is enabled and a person; a member
with no live account is kept as given. -/
def memberOk (g : KCfg) (s : KS) (v : ℕ) : Bool :=
  s.accts.all fun a => !(decide (a.id = v) && a.live) || (a.on && (!g.ownerPerson || decide (a.kind = .person)))

def addrUsed (s : KS) (a : ℕ) : Bool := s.accts.any fun x => decide (x.addr = a) && x.live

def setA (s : KS) (u : ℕ) (f : Acct → Acct) : KS :=
  { s with accts := s.accts.map fun a => if a.id = u then f a else a }

/-- The owner set a disable or a delete reads: the resolved ids (z0), or the live accounts at the declared addresses
(`byAddr`). -/
def ownSet (g : KCfg) (s : KS) : List ℕ :=
  if g.byAddr then (s.accts.filter fun a => a.live && decide (a.addr ∈ s.oaddrs)).map (·.id) else s.owners

/-- The last-owner refusal: `u` is no owner, or another owner is a live, enabled account (a kept key never counts,
G-O2; `extLive` counts it). -/
def ownerOk (g : KCfg) (s : KS) (u : ℕ) : Bool :=
  !g.lastOwner || !decide (u ∈ ownSet g s) ||
    (ownSet g s).any fun v => decide (v ≠ u) && (liveOn s v || (g.extLive && !hasLive s v))

/-- "`u` is a person" as a path reads it: the column (z0), or no client naming `u` (`derived`). -/
def isPerson (g : KCfg) (s : KS) (u : ℕ) : Bool :=
  if g.derived then (acct s u).isSome && !decide (u ∈ s.clients) else decide (kindOf s u = some .person)

/-- "`u` is not a person" as a client's create reads it: the column (z0), or no person credential of `u`
(`derived`). -/
def isOther (g : KCfg) (s : KS) (u : ℕ) : Bool :=
  if g.derived then (acct s u).isSome && !s.creds.any (fun c => decide (c.1 = u)) else decide (kindOf s u = some .other)

/-- What an event's transaction reads and decides (on its snapshot `s`). -/
def judge (g : KCfg) (s : KS) : KEv → Bool
  | .create u a _ row => row && (acct s u).isNone && !(g.freshOwner && decide (u ∈ s.owners)) && !addrUsed s a
  | .person p u row => row && (!g.gate p || isPerson g s u)
  | .client u row => row && (!g.clientGate || isOther g s u)
  | .patch _ _ row => row && !g.fixed
  | .readdr u a => (acct s u).isSome && !addrUsed s a
  | .disable u row => row && ownerOk g s u
  | .enable _ row => row
  | .delete u row => row && ownerOk g s u
  | .declare _ I => (!g.nonEmpty || !I.isEmpty) && I.all (memberOk g s)

/-- What an event's transaction writes. -/
def eff (s : KS) : KEv → KS
  | .create u a k _ => { s with accts := s.accts ++ [⟨u, a, k, true, true⟩] }
  | .person p u _ => { s with creds := s.creds ++ [(u, p)] }
  | .client u _ => { s with clients := s.clients ++ [u] }
  | .patch u k _ => setA s u fun x => { x with kind := k }
  | .readdr u a => setA s u fun x => { x with addr := a }
  | .disable u _ => setA s u fun x => { x with on := false }
  | .enable u _ => setA s u fun x => { x with on := true }
  | .delete u _ => setA s u fun x => { x with live := false }
  | .declare A I => { s with owners := I, oaddrs := A, declared := true, anchored := I.any (hasLive s) }

/-- One committed transaction in the serial order: refused, it writes nothing. -/
def astep (g : KCfg) (s : KS) (e : KEv) : Option KS := if judge g s e then some (eff s e) else none

def arun (g : KCfg) : KS → List KEv → Option KS
  | s, [] => some s
  | s, e :: es => (astep g s e).bind fun s' => arun g s' es

/-! ### Kinds of accounts across writes -/

theorem kindOf_setA (s : KS) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id)
    (hk : ∀ a, (f a).kind = a.kind) (v : ℕ) : kindOf (setA s u f) v = kindOf s v := by
  simp only [kindOf, acct, setA, List.find?_map]
  have : ((fun a => decide (a.id = v)) ∘ fun a => if a.id = u then f a else a) = fun a => decide (a.id = v) := by
    funext a; simp only [Function.comp]; split_ifs <;> simp [hid]
  rw [this, Option.map_map]
  congr 1
  funext a; simp only [Function.comp]; split_ifs <;> simp [hk]

theorem kindOf_create (s : KS) (u a : ℕ) (k : AK) (v : ℕ) (h : kindOf s v ≠ none) :
    kindOf { s with accts := s.accts ++ [⟨u, a, k, true, true⟩] } v = kindOf s v := by
  simp only [kindOf, acct, List.find?_append] at h ⊢
  cases hf : s.accts.find? (fun a => decide (a.id = v)) with
  | none => simp [hf] at h
  | some x => simp

theorem liveOn_setA_ne (s : KS) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id) {v : ℕ} (hv : v ≠ u) :
    liveOn (setA s u f) v = liveOn s v := by
  simp only [liveOn, setA, List.any_map]
  congr 1
  have hv' : u ≠ v := Ne.symm hv
  funext a; simp only [Function.comp]; split_ifs with h <;> simp [hid, h, hv']

theorem liveOn_setA_mono (s : KS) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id)
    (hl : ∀ a, a.live = true → a.on = true → (f a).live = true ∧ (f a).on = true) {v : ℕ} (h : liveOn s v = true) :
    liveOn (setA s u f) v = true := by
  simp only [liveOn, setA, List.any_map, List.any_eq_true, Function.comp, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  obtain ⟨a, ha, ⟨hi, hl'⟩, ho⟩ := h
  refine ⟨a, ha, ?_⟩
  split_ifs
  · exact ⟨⟨by rw [hid]; exact hi, (hl a hl' ho).1⟩, (hl a hl' ho).2⟩
  · exact ⟨⟨hi, hl'⟩, ho⟩

theorem liveOn_create (s : KS) (u a : ℕ) (k : AK) {v : ℕ} (h : liveOn s v = true) :
    liveOn { s with accts := s.accts ++ [⟨u, a, k, true, true⟩] } v = true := by
  simp only [liveOn] at h ⊢
  simp [List.any_append, h]

/-! ### The invariant -/

/-- What every reachable store holds about the owners: every live account an owner key names is a person; and once a
declaration has acted, either it named a live account (`anchored`) and some owner is a live, enabled person, or it
named none and the set still names no live account (only keys the start kept). -/
def OwnInv (s : KS) : Prop :=
  (∀ v ∈ s.owners, ∀ a ∈ s.accts, a.id = v → a.live = true → a.kind = .person) ∧
    (s.declared = true → (s.anchored = true ∧ ∃ v ∈ s.owners, livePerson s v = true) ∨
      (s.anchored = false ∧ s.owners ≠ [] ∧ ∀ v ∈ s.owners, ∀ a ∈ s.accts, a.id = v → a.live = false))

/-- The kind parts: every person credential's holder is a person (`login_subject_person`), every machine client's
actor a non-person; a snapshot race keeps them too (`snapshot_pair_keeps_kinds`). -/
def KindInv (s : KS) : Prop :=
  (∀ c ∈ s.creds, kindOf s c.1 = some .person) ∧ (∀ u ∈ s.clients, kindOf s u = some .other)

/-- An event that names no kind (every event but `patch`) keeps the kind of every existing account. -/
theorem eff_kind (s : KS) (e : KEv) (hp : ∀ u k r, e ≠ .patch u k r) (v : ℕ) (hv : kindOf s v ≠ none) :
    kindOf (eff s e) v = kindOf s v := by
  cases e with
  | create u a k row => exact kindOf_create s u a k v hv
  | person p u row => rfl
  | client u row => rfl
  | patch u k row => exact absurd rfl (hp u k row)
  | readdr u a => apply kindOf_setA <;> intros <;> rfl
  | disable u row => apply kindOf_setA <;> intros <;> rfl
  | enable u row => apply kindOf_setA <;> intros <;> rfl
  | delete u row => apply kindOf_setA <;> intros <;> rfl
  | declare A I => rfl

/-- z0 accepts no `patch` (the kind is `Immutable`, whatever the row). -/
theorem judge_no_patch {s : KS} {e : KEv} (he : judge kz0 s e = true) : ∀ u k r, e ≠ .patch u k r := by
  rintro u k r rfl; simp [judge, kz0] at he

theorem keep_kind {s : KS} {e : KEv} (he : judge kz0 s e = true) {v : ℕ} {k : AK} (h : kindOf s v = some k) :
    kindOf (eff s e) v = some k := by
  rw [eff_kind s e (judge_no_patch he) v (by simp [h]), h]

theorem creds_eff {t : KS} {e : KEv} {c : ℕ × PPath} (h : c ∈ (eff t e).creds) :
    c ∈ t.creds ∨ ∃ p u r, e = .person p u r ∧ c = (u, p) := by
  cases e with
  | person p u r =>
    simp only [eff, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p, u, r, rfl, h⟩
  | _ => exact Or.inl (by simpa [eff, setA] using h)

theorem clients_eff {t : KS} {e : KEv} {u : ℕ} (h : u ∈ (eff t e).clients) :
    u ∈ t.clients ∨ ∃ r, e = .client u r := by
  cases e with
  | client v r =>
    simp only [eff, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨r, rfl⟩
  | _ => exact Or.inl (by simpa [eff, setA] using h)

theorem judge_person {s : KS} {p : PPath} {u : ℕ} {r : Bool} (h : judge kz0 s (.person p u r) = true) :
    kindOf s u = some .person := by
  simp only [judge, kz0, isPerson, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.false_eq_true, ite_false,
    decide_eq_true_eq] at h
  exact h.2

theorem judge_client {s : KS} {u : ℕ} {r : Bool} (h : judge kz0 s (.client u r) = true) :
    kindOf s u = some .other := by
  simp only [judge, kz0, isOther, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.false_eq_true, ite_false,
    decide_eq_true_eq] at h
  exact h.2

/-- The kind parts, for the events of a list each judged on ONE snapshot `s` and written in order (one event: the
serial step; two: two transactions on one snapshot). -/
theorem kindInv_effs {s : KS} (hs : KindInv s) : ∀ (es : List KEv), (∀ e ∈ es, judge kz0 s e = true) →
    KindInv (es.foldl eff s) ∧ ∀ v k, kindOf s v = some k → kindOf (es.foldl eff s) v = some k := by
  -- every credential and client of the result comes from `s` or from an event judged on `s`
  suffices H : ∀ (es : List KEv), (∀ e ∈ es, judge kz0 s e = true) → ∀ t : KS,
      (∀ c ∈ t.creds, kindOf s c.1 = some .person) → (∀ u ∈ t.clients, kindOf s u = some .other) →
      (∀ v k, kindOf s v = some k → kindOf t v = some k) →
      (∀ c ∈ (es.foldl eff t).creds, kindOf s c.1 = some .person) ∧
        (∀ u ∈ (es.foldl eff t).clients, kindOf s u = some .other) ∧
        ∀ v k, kindOf s v = some k → kindOf (es.foldl eff t) v = some k by
    intro es hes
    obtain ⟨h1, h2, h3⟩ := H es hes s hs.1 hs.2 (fun _ _ h => h)
    exact ⟨⟨fun c hc => h3 _ _ (h1 c hc), fun u hu => h3 _ _ (h2 u hu)⟩, h3⟩
  intro es
  induction es with
  | nil => intro _ t h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons e es ih =>
    intro hes t h1 h2 h3
    have he := hes e (List.mem_cons_self ..)
    refine ih (fun e' h' => hes e' (List.mem_cons_of_mem _ h')) (eff t e) (fun c hc => ?_) (fun u hu => ?_)
      (fun v k h => ?_)
    · rcases creds_eff hc with hc | ⟨p, u, r, rfl, rfl⟩
      · exact h1 c hc
      · exact judge_person he
    · rcases clients_eff hu with hu | ⟨r, rfl⟩
      · exact h2 u hu
      · exact judge_client he
    · have ht := h3 v k h
      rw [eff_kind t e (judge_no_patch he) v (by simp [ht]), ht]

theorem kindInv_eff {s : KS} (hs : KindInv s) (e : KEv) (he : judge kz0 s e = true) : KindInv (eff s e) :=
  (kindInv_effs hs [e] (by simpa using he)).1

theorem mem_setA {s : KS} {u : ℕ} {f : Acct → Acct} {a : Acct} (h : a ∈ (setA s u f).accts) :
    ∃ a0 ∈ s.accts, a = if a0.id = u then f a0 else a0 := by
  simp only [setA, List.mem_map] at h
  obtain ⟨a0, h0, rfl⟩ := h
  exact ⟨a0, h0, rfl⟩

theorem livePerson_setA_ne (s : KS) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id) {v : ℕ} (hv : v ≠ u) :
    livePerson (setA s u f) v = livePerson s v := by
  simp only [livePerson, setA, List.any_map]
  congr 1
  have hv' : u ≠ v := Ne.symm hv
  funext a; simp only [Function.comp]; split_ifs with h <;> simp [hid, h, hv']

theorem livePerson_setA_mono (s : KS) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id)
    (hk : ∀ a, (f a).kind = a.kind) (hl : ∀ a, a.live = true → a.on = true → (f a).live = true ∧ (f a).on = true)
    {v : ℕ} (h : livePerson s v = true) : livePerson (setA s u f) v = true := by
  simp only [livePerson, setA, List.any_map, List.any_eq_true, Function.comp, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  obtain ⟨a, ha, ⟨⟨hi, hl'⟩, ho⟩, hp⟩ := h
  refine ⟨a, ha, ?_⟩
  split_ifs
  · exact ⟨⟨⟨by rw [hid]; exact hi, (hl a hl' ho).1⟩, (hl a hl' ho).2⟩, by rw [hk]; exact hp⟩
  · exact ⟨⟨⟨hi, hl'⟩, ho⟩, hp⟩

theorem livePerson_create (s : KS) (u a : ℕ) (k : AK) {v : ℕ} (h : livePerson s v = true) :
    livePerson { s with accts := s.accts ++ [⟨u, a, k, true, true⟩] } v = true := by
  simp only [livePerson] at h ⊢
  simp [List.any_append, h]

/-- A write of the account `u` that keeps its id and kind and never brings it back to life keeps `OwnInv`'s first
part and the "no live account" case; with `hl` (live and enabled stay so) also a live person owner. -/
theorem own_setA {s : KS} (hs : OwnInv s) (u : ℕ) (f : Acct → Acct) (hid : ∀ a, (f a).id = a.id)
    (hk : ∀ a, (f a).kind = a.kind) (hlv : ∀ a, (f a).live = true → a.live = true)
    (hw : s.declared = true → (s.anchored = true ∧ ∃ v ∈ s.owners, livePerson (setA s u f) v = true) ∨
      (s.anchored = false ∧ s.owners ≠ [] ∧ ∀ v ∈ s.owners, ∀ a ∈ s.accts, a.id = v → a.live = false)) :
    OwnInv (setA s u f) := by
  obtain ⟨hm, -⟩ := hs
  have back : ∀ a ∈ (setA s u f).accts, ∃ a0 ∈ s.accts, a.id = a0.id ∧ a.kind = a0.kind ∧
      (a.live = true → a0.live = true) := by
    intro a ha
    obtain ⟨a0, h0, rfl⟩ := mem_setA ha
    refine ⟨a0, h0, ?_⟩
    split_ifs
    · exact ⟨hid a0, hk a0, hlv a0⟩
    · exact ⟨rfl, rfl, id⟩
  refine ⟨fun v hv a ha hi hl => ?_, fun hd => ?_⟩
  · obtain ⟨a0, h0, e1, e2, e3⟩ := back a ha
    rw [e2]; exact hm v hv a0 h0 (e1 ▸ hi) (e3 hl)
  · rcases hw hd with h | ⟨han, hne, hn⟩
    · exact Or.inl h
    · refine Or.inr ⟨han, hne, fun v hv a ha hi => ?_⟩
      obtain ⟨a0, h0, e1, -, e3⟩ := back a ha
      cases hl : a.live
      · rfl
      · exact absurd (e3 hl) (by rw [hn v hv a0 h0 (e1 ▸ hi)]; simp)

/-- Every z0 event keeps `OwnInv`. -/
theorem owner_eff {s : KS} (hs : OwnInv s) (e : KEv) (he : judge kz0 s e = true) : OwnInv (eff s e) := by
  obtain ⟨hm, hd⟩ := hs
  -- a live, enabled owner account is a person
  have lp : ∀ v ∈ s.owners, liveOn s v = true → livePerson s v = true := by
    intro v hv h
    simp only [liveOn, livePerson, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨a, ha, ⟨hi, hl⟩, ho⟩ := h
    exact ⟨a, ha, ⟨⟨⟨hi, hl⟩, ho⟩, hm v hv a ha hi hl⟩⟩
  -- a disable or a delete of `u` that passes the refusal
  have cut : ∀ (f : Acct → Acct) (u : ℕ), (∀ a, (f a).id = a.id) → (∀ a, (f a).kind = a.kind) →
      (∀ a, (f a).live = true → a.live = true) → ownerOk kz0 s u = true → OwnInv (setA s u f) := by
    intro f u hid hk hlv ho
    refine own_setA ⟨hm, hd⟩ u f hid hk hlv fun hdd => ?_
    rcases hd hdd with ⟨han, w, hw, hwl⟩ | h
    · refine Or.inl ⟨han, ?_⟩
      simp only [ownerOk, kz0, ownSet, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.false_and, Bool.or_false] at ho
      rcases ho with hu | ⟨v, hv, hvu, hvl⟩
      · exact ⟨w, hw, by rw [livePerson_setA_ne s u f hid (fun h => hu (h ▸ hw))]; exact hwl⟩
      · exact ⟨v, hv, by rw [livePerson_setA_ne s u f hid hvu]; exact lp v hv hvl⟩
    · exact Or.inr h
  have mono : ∀ (f : Acct → Acct) (u : ℕ), (∀ a, (f a).id = a.id) → (∀ a, (f a).kind = a.kind) →
      (∀ a, (f a).live = true → a.live = true) →
      (∀ a, a.live = true → a.on = true → (f a).live = true ∧ (f a).on = true) → OwnInv (setA s u f) := by
    intro f u hid hk hlv hl
    refine own_setA ⟨hm, hd⟩ u f hid hk hlv fun hdd => ?_
    rcases hd hdd with ⟨han, w, hw, hwl⟩ | h
    · exact Or.inl ⟨han, w, hw, livePerson_setA_mono s u f hid hk hl hwl⟩
    · exact Or.inr h
  cases e with
  | create u a k row =>
    simp only [judge, kz0, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at he
    have hu : u ∉ s.owners := he.1.2
    refine ⟨fun v hv b hb hi hl => ?_, fun hdd => ?_⟩
    · simp only [eff, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hm v hv b hb hi hl
      · exact absurd (show u ∈ s.owners from (show u = v from hi) ▸ hv) hu
    · rcases hd hdd with ⟨han, w, hw, hwl⟩ | ⟨han, hne, hn⟩
      · exact Or.inl ⟨han, w, hw, livePerson_create s u a k hwl⟩
      · refine Or.inr ⟨han, hne, fun v hv b hb hi => ?_⟩
        simp only [eff, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hn v hv b hb hi
        · exact absurd (show u ∈ s.owners from (show u = v from hi) ▸ hv) hu
  | person p u row => exact ⟨hm, hd⟩
  | client u row => exact ⟨hm, hd⟩
  | patch u k row => simp [judge, kz0] at he
  | readdr u a => exact mono _ u (fun _ => rfl) (fun _ => rfl) (fun _ => id) (fun _ h1 h2 => ⟨h1, h2⟩)
  | disable u row =>
    simp only [judge, Bool.and_eq_true] at he
    exact cut _ u (fun _ => rfl) (fun _ => rfl) (fun _ => id) he.2
  | enable u row => exact mono _ u (fun _ => rfl) (fun _ => rfl) (fun _ => id) (fun _ h1 _ => ⟨h1, rfl⟩)
  | delete u row =>
    simp only [judge, Bool.and_eq_true] at he
    exact cut _ u (fun _ => rfl) (fun _ => rfl) (fun _ h => by simp at h) he.2
  | declare A I =>
    simp only [judge, kz0, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at he
    obtain ⟨hne, hall⟩ := he
    -- every live account a member names is enabled and a person
    have hmem : ∀ v ∈ I, ∀ a ∈ s.accts, a.id = v → a.live = true → a.on = true ∧ a.kind = .person := by
      intro v hv a ha hi hl
      have := hall v hv
      simp only [memberOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
      rcases this a ha with (h | h) | h
      · exact absurd hi h
      · rw [hl] at h; cases h
      · exact h
    refine ⟨fun v hv a ha hi hl => (hmem v hv a ha hi hl).2, fun _ => ?_⟩
    by_cases hx : ∃ v ∈ I, ∃ a ∈ s.accts, a.id = v ∧ a.live = true
    · obtain ⟨v, hv, a, ha, hi, hl⟩ := hx
      obtain ⟨ho, hk⟩ := hmem v hv a ha hi hl
      refine Or.inl ⟨?_, v, hv, ?_⟩
      · simp only [eff, hasLive, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨v, hv, a, ha, hi, hl⟩
      · simp only [eff, livePerson, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨a, ha, ⟨⟨⟨hi, hl⟩, ho⟩, hk⟩⟩
    · push Not at hx
      refine Or.inr ⟨?_, hne, fun v hv a ha hi => ?_⟩
      · simp only [eff]
        rw [Bool.eq_false_iff]
        intro h
        simp only [hasLive, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨v, hv, a, ha, hi, hl⟩ := h
        exact hx v hv a ha hi hl
      cases hl : a.live
      · rfl
      · exact absurd hl (hx v hv a ha hi)

/-- What every store z0 reaches from the empty one holds. -/
def KInv (s : KS) : Prop := KindInv s ∧ OwnInv s

theorem kinv_eff {s : KS} (hs : KInv s) (e : KEv) (he : judge kz0 s e = true) : KInv (eff s e) :=
  ⟨kindInv_eff hs.1 e he, owner_eff hs.2 e he⟩

theorem kinv_run : ∀ (es : List KEv) (s s' : KS), KInv s → arun kz0 s es = some s' → KInv s' := by
  intro es
  induction es with
  | nil => intro s s' h hr; cases hr; exact h
  | cons e es ih =>
    intro s s' h hr
    simp only [arun, astep] at hr
    split_ifs at hr with he
    · exact ih _ _ (kinv_eff h e he) (by simpa using hr)
    · simp at hr

theorem kinv_kE : KInv kE := ⟨⟨by simp [kE], by simp [kE]⟩, by simp [kE], by simp [kE]⟩

theorem kind_run : ∀ (es : List KEv) (s s' : KS), arun kz0 s es = some s' → ∀ u k, kindOf s u = some k →
    kindOf s' u = some k := by
  intro es
  induction es with
  | nil => intro s s' hr u k h; cases hr; exact h
  | cons e es ih =>
    intro s s' hr u k h
    simp only [arun, astep] at hr
    split_ifs at hr with he
    · exact ih _ _ (by simpa using hr) u k (keep_kind he h)
    · simp at hr

theorem creds_eff_eq (t : KS) (e : KEv) : ∃ d, (eff t e).creds = t.creds ++ d ∧
    ∀ c ∈ d, ∃ p u r, e = .person p u r ∧ c = (u, p) := by
  cases e with
  | person p u r => exact ⟨[(u, p)], rfl, by simp⟩
  | _ => exact ⟨[], by simp [eff, setA], by simp⟩

theorem clients_eff_eq (t : KS) (e : KEv) : ∃ d, (eff t e).clients = t.clients ++ d ∧
    ∀ u ∈ d, ∃ r, e = .client u r := by
  cases e with
  | client u r => exact ⟨[u], rfl, by simp⟩
  | _ => exact ⟨[], by simp [eff, setA], by simp⟩

/-- Every credential a run adds is a person's, and every client it adds acts as a non-person, from ANY store. -/
theorem run_issued : ∀ (es : List KEv) (s s' : KS), arun kz0 s es = some s' →
    (∃ nc, s'.creds = s.creds ++ nc ∧ ∀ c ∈ nc, kindOf s' c.1 = some .person) ∧
    (∃ nl, s'.clients = s.clients ++ nl ∧ ∀ u ∈ nl, kindOf s' u = some .other) := by
  intro es
  induction es with
  | nil => intro s s' hr; cases hr; exact ⟨⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  | cons e es ih =>
    intro s s' hr
    simp only [arun, astep] at hr
    split_ifs at hr with he
    · obtain ⟨⟨nc, hc, hcp⟩, ⟨nl, hl, hlo⟩⟩ := ih _ _ (by simpa using hr)
      obtain ⟨d, hd, hdp⟩ := creds_eff_eq s e
      obtain ⟨d', hd', hdp'⟩ := clients_eff_eq s e
      -- the kinds the event read on `s` are the kinds of `s'`
      have fwd : ∀ v k, kindOf (eff s e) v = some k → kindOf s' v = some k :=
        fun v k h => kind_run es _ _ (by simpa using hr) v k h
      refine ⟨⟨d ++ nc, by rw [hc, hd, List.append_assoc], fun c hc' => ?_⟩,
        ⟨d' ++ nl, by rw [hl, hd', List.append_assoc], fun u hu => ?_⟩⟩
      · rcases List.mem_append.1 hc' with h | h
        · obtain ⟨p, u, r, rfl, rfl⟩ := hdp c h
          exact fwd _ _ (keep_kind he (judge_person he))
        · exact hcp c h
      · rcases List.mem_append.1 hu with h | h
        · obtain ⟨r, rfl⟩ := hdp' u h
          exact fwd _ _ (keep_kind he (judge_client he))
        · exact hlo u h
    · simp at hr

/-! ### The laws -/

/-- Rule: "the kind is a fact": set at the create and never changed. Along every run z0 accepts, from
any store, an account's kind in the final store is the one it had: no write through the API, a row, a Hook or a flow
(`patch`, refused whatever the row says), no action, no declaration changes it. -/
theorem kind_is_fact (es : List KEv) (s s' : KS) (h : arun kz0 s es = some s') (u : ℕ) (k : AK)
    (hk : kindOf s u = some k) : kindOf s' u = some k :=
  kind_run es s s' h u k hk

/-- Rule (`login_subject_person`; the kind is read at every issue): "every person path
refuses a non-person". Along every run z0 accepts, from ANY store (one made before the kind existed, where a non-person may hold a
password or a family, included), whatever the rows say, every person credential or login the run issues (a password,
a login family or its refresh, a passkey, a second factor, an accepted invitation, a link or its sign-in) is held by a
person account, and every machine client it makes acts as a non-person. -/
theorem login_subject_person (es : List KEv) (s s' : KS) (h : arun kz0 s es = some s') :
    ∃ nc, s'.creds = s.creds ++ nc ∧ ∀ c ∈ nc, kindOf s' c.1 = some .person :=
  (run_issued es s s' h).1

/-- From the empty store (the corollary): every person credential is held by a person account. -/
theorem creds_all_persons (es : List KEv) (s : KS) (h : arun kz0 kE es = some s) :
    ∀ c ∈ s.creds, kindOf s c.1 = some .person :=
  (kinv_run es kE s kinv_kE h).1.1

/-- Rule: "one user is never both": in every store z0 reaches, a machine client's actor is a non-person,
and no account is both a machine client's actor and the holder of a person credential. -/
theorem one_user_never_both (es : List KEv) (s : KS) (h : arun kz0 kE es = some s) :
    (∀ u ∈ s.clients, kindOf s u = some .other) ∧ ∀ u ∈ s.clients, ∀ p, (u, p) ∉ s.creds := by
  have hi := (kinv_run es kE s kinv_kE h).1
  refine ⟨hi.2, fun u hu p hc => ?_⟩
  have h1 := hi.1 _ hc
  rw [hi.2 u hu] at h1
  cases h1

/-- Rule: "no race makes one user both": the kind is a column no transaction writes, so two transactions on
ONE snapshot (snapshot isolation: neither sees the other; a client's create and a person path write different rows,
so both commit) keep the kind parts of the invariant, and so does any number of them: the kind checks need no
isolation beyond a snapshot. For ANY store where they hold and ANY z0 events each judged on that snapshot. -/
theorem snapshot_pair_keeps_kinds {s : KS} (hs : KindInv s) (e₁ e₂ : KEv) (h₁ : judge kz0 s e₁ = true)
    (h₂ : judge kz0 s e₂ = true) : KindInv (eff (eff s e₁) e₂) :=
  (kindInv_effs hs [e₁, e₂] (by simp [h₁, h₂])).1

/-- Rule (the corollary for the race): "a client's create and a person path never both pass for one user": on
ANY snapshot, whatever the rows say, z0 judges at most one of them true. -/
theorem never_both_judged (s : KS) (u : ℕ) (p : PPath) (r₁ r₂ : Bool) :
    ¬ (judge kz0 s (.client u r₁) = true ∧ judge kz0 s (.person p u r₂) = true) := by
  rintro ⟨h₁, h₂⟩
  have := (judge_person h₂).symm.trans (judge_client h₁)
  cases this

/-- Rule: "the last live owner
is never disabled or deleted". In every store z0 reaches from the empty one, in the serial order of the committed
transactions, whatever the rows say: once a declaration that named a live account has acted (`anchored`), some
account of the owner set in force (the ids it resolved) is a live, enabled PERSON. -/
theorem last_live_owner (es : List KEv) (s : KS) (h : arun kz0 kE es = some s) (hd : s.declared = true)
    (ha : s.anchored = true) : ∃ v ∈ s.owners, livePerson s v = true := by
  rcases (kinv_run es kE s kinv_kE h).2.2 hd with ⟨-, h1⟩ | ⟨h2, -⟩
  · exact h1
  · rw [ha] at h2; cases h2

/-- The other case: a declaration that named no live account (only keys the start kept as given) leaves a
non-empty set that names no live account as long as it is in force: no create takes an owner key's id (W1). -/
theorem kept_only_owners (es : List KEv) (s : KS) (h : arun kz0 kE es = some s) (hd : s.declared = true)
    (ha : s.anchored = false) :
    s.owners ≠ [] ∧ ∀ v ∈ s.owners, ∀ a ∈ s.accts, a.id = v → a.live = false := by
  rcases (kinv_run es kE s kinv_kE h).2.2 hd with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [ha] at h1; cases h1
  · exact h2

/-- The owner law from ANY store where it holds: every run z0 accepts keeps it. -/
theorem owner_run (es : List KEv) (s s' : KS) (hs : OwnInv s) (h : arun kz0 s es = some s') : OwnInv s' := by
  induction es generalizing s with
  | nil => cases h; exact hs
  | cons e es ih =>
    simp only [arun, astep] at h
    split_ifs at h with he
    · exact ih _ (owner_eff hs e he) (by simpa using h)
    · simp at h

/-! ### Witnesses and controls -/

/-- Ann (1, a person at address 10), a machine (2, at 20), Ann's password and login, a client acting as the machine. -/
def kRun : List KEv :=
  [.create 1 10 .person true, .create 2 20 .other true, .person .password 1 true, .person .login 1 true,
    .client 2 true]

/-- Witness (`login_subject_person`, `one_user_never_both`): the run is accepted: a person holds credentials and a
non-person acts for a client; the machine's person paths, a client acting as Ann, and a patch of either kind (any row)
are refused. -/
theorem kinds_witness :
    (arun kz0 kE kRun).map (fun s => (s.creds, s.clients)) = some ([(1, .password), (1, .login)], [2]) ∧
    (∀ p, arun kz0 kE (kRun ++ [.person p 2 true]) = none) ∧ arun kz0 kE (kRun ++ [.client 1 true]) = none ∧
    arun kz0 kE (kRun ++ [.patch 2 .person true]) = none ∧ arun kz0 kE (kRun ++ [.patch 1 .other true]) = none := by
  refine ⟨by decide, fun p => ?_, by decide, by decide, by decide⟩
  cases p <;> decide

/-- Control (each path's gate dropped): "a path that does not read the kind gives a non-person a person credential":
for EVERY person path `p`, with only `p`'s check dropped, the machine gets `p`'s credential. z0 refuses. -/
theorem ungated_path_breaks (p : PPath) :
    (arun { kz0 with gate := fun q => decide (q ≠ p) } kE [.create 2 20 .other true, .person p 2 true]).map
      (fun s => (decide ((2, p) ∈ s.creds), kindOf s 2)) = some (true, some .other) ∧
    arun kz0 kE [.create 2 20 .other true, .person p 2 true] = none := by
  cases p <;> decide

/-- Control (`fixed` dropped): "a writable kind lets one user be both": Ann (a person) sets a password, a write
patches her kind to non-person, and a client is made acting as her: she holds a password and is a client's actor.
z0 refuses the patch. -/
theorem writable_kind_breaks :
    let es : List KEv := [.create 1 10 .person true, .person .password 1 true, .patch 1 .other true, .client 1 true]
    (arun { kz0 with fixed := false } kE es).map (fun s => (decide (1 ∈ s.clients), decide ((1, .password) ∈ s.creds))) =
      some (true, true) ∧ arun kz0 kE es = none := by
  decide

/-- Control (`clientGate` dropped): "a client may act as a person": Ann's password, then a client acting as her. -/
theorem ungated_client_breaks :
    let es : List KEv := [.create 1 10 .person true, .person .password 1 true, .client 1 true]
    (arun { kz0 with clientGate := false } kE es).map
      (fun s => (decide (1 ∈ s.clients), decide ((1, .password) ∈ s.creds))) = some (true, true) ∧
    arun kz0 kE es = none := by
  decide

/-- The store after the create of account 1 (any kind: the derived design ignores it). -/
def kOne : KS := eff kE (.create 1 10 .other true)

/-- Control (`derived`, the kind derived from the client edge): "a write skew makes one user
both". Serially the design refuses the second of a client's create and a password set in either order; on ONE
snapshot both checks pass (the client's create reads no password, the password set reads no client), they write
different rows, so snapshot isolation commits both, and account 1 is both. The immutable column has no such race
(`never_both_judged`, `snapshot_pair_keeps_kinds`). -/
theorem derived_kind_race :
    let g : KCfg := { kz0 with derived := true }
    judge g kOne (.client 1 true) = true ∧ judge g kOne (.person .password 1 true) = true ∧
    (let m := eff (eff kOne (.client 1 true)) (.person .password 1 true)
     decide (1 ∈ m.clients) && decide ((1, .password) ∈ m.creds)) = true ∧
    arun g kOne [.client 1 true, .person .password 1 true] = none ∧
    arun g kOne [.person .password 1 true, .client 1 true] = none := by
  decide

/-- Ann (1) is the declared owner (address 10). -/
def oA : List KEv := [.create 1 10 .person true, .declare [10] [1]]

/-- Ann (1) and Bob (2) are the declared owners. -/
def oAB : List KEv := [.create 1 10 .person true, .create 2 20 .person true, .declare [10, 20] [1, 2]]

/-- Witness (`last_live_owner`): "the last live owner is refused, whatever the rows say": Ann alone: her disable and
her delete are refused under an allowing row; Ann and Bob: Bob's disable commits, then Ann's is refused. -/
theorem last_owner_refused :
    (arun kz0 kE oA).isSome ∧ arun kz0 kE (oA ++ [.disable 1 true]) = none ∧
    arun kz0 kE (oA ++ [.delete 1 true]) = none ∧ (arun kz0 kE (oAB ++ [.disable 2 true])).isSome ∧
    arun kz0 kE (oAB ++ [.disable 2 true, .disable 1 true]) = none ∧
    arun kz0 kE (oAB ++ [.delete 2 true, .delete 1 true]) = none := by
  decide

/-- Witness: "a hand-over still works": Ann is declared; Bob (2, address 20) is made and declared; Ann is then
disabled and deleted; Bob is the live owner. And an owner disabled and enabled again counts again. -/
theorem handover_works :
    (arun kz0 kE (oA ++ [.create 2 20 .person true, .declare [20] [2], .disable 1 true, .delete 1 true])).map
      (fun s => (s.owners, liveOn s 2, liveOn s 1)) = some ([2], true, false) ∧
    (arun kz0 kE (oAB ++ [.disable 2 true, .enable 2 true, .disable 1 true])).map
      (fun s => (liveOn s 2, liveOn s 1)) = some (true, false) := by
  decide

/-- Control (`lastOwner` dropped): "nothing stops the disable of the only owner": Ann's own
row-allowed disable leaves no live owner. -/
theorem no_guard_strands :
    (arun { kz0 with lastOwner := false } kE (oA ++ [.disable 1 true])).map
      (fun s => (s.owners, liveOn s 1)) = some ([1], false) := by
  decide

/-- The store where Ann and Bob are the owners. -/
def sAB : KS := eff (eff (eff kE (.create 1 10 .person true)) (.create 2 20 .person true)) (.declare [10, 20] [1, 2])

/-- Control (isolation, the write skew): "two disables on one snapshot leave no owner". Ann's disable and Bob's
disable each read the other live and pass the refusal; they write different rows, so snapshot isolation (and READ
COMMITTED) commits both, and no owner is live. In the serial order the second is refused. So the refusal needs the two
transactions serial: SERIALIZABLE (the cycle of the two reads and writes is the dangerous structure SSI aborts). -/
theorem snapshot_disables_strand :
    judge kz0 sAB (.disable 1 true) = true ∧ judge kz0 sAB (.disable 2 true) = true ∧
    (let m := eff (eff sAB (.disable 1 true)) (.disable 2 true)
     m.owners.any (livePerson m)) = false ∧
    arun kz0 sAB [.disable 1 true, .disable 2 true] = none ∧ arun kz0 sAB [.delete 1 true, .disable 2 true] = none := by
  decide

/-- Ann is the owner and Bob (2, address 20) a live account. -/
def sA2 : KS := eff (eff (eff kE (.create 1 10 .person true)) (.declare [10] [1])) (.create 2 20 .person true)

/-- Control (isolation, the hand-over): "a hand-over racing a disable of the new owner leaves no owner". The start
declares Bob and reads him enabled; Bob's disable reads the owner set before it (Ann) and passes. On one snapshot both
commit: Bob is the owner and disabled. Serially either order refuses the second (the start refuses a disabled member;
the disable of the last owner is refused). A row lock on the old owners' rows does not cover it (the declaration
inserts a `z0_owner` row: a phantom for the disable's read). -/
theorem handover_disable_race :
    judge kz0 sA2 (.declare [20] [2]) = true ∧ judge kz0 sA2 (.disable 2 true) = true ∧
    (let m := eff (eff sA2 (.declare [20] [2])) (.disable 2 true)
     (m.owners, m.owners.any (livePerson m), m.owners.all (fun v => !hasLive m v))) = ([2], false, false) ∧
    arun kz0 sA2 [.declare [20] [2], .disable 2 true] = none ∧
    arun kz0 sA2 [.disable 2 true, .declare [20] [2]] = none := by
  decide

/-- Control (`byAddr`): "the owner set read by address strands the owner": Ann (1) is declared at address 10, moves to
address 11, and Mallory signs up with the freed address 10. Read by address, the owner set is Mallory, so Ann's disable
passes, and the owner the tables name (Ann) is not live. z0 reads the resolved ids and refuses. -/
theorem by_address_strands :
    let es : List KEv := oA ++ [.readdr 1 11, .create 3 10 .person true, .disable 1 true]
    (arun { kz0 with byAddr := true } kE es).map (fun s => (s.owners, liveOn s 1)) = some ([1], false) ∧
    arun kz0 kE es = none := by
  decide

/-- The law's cases, as values: the declaration in force named a live account; a live, enabled person owner; the set
names no live account. -/
def lawCases (s : KS) : Bool × Bool × Bool :=
  (s.anchored, s.owners.any (livePerson s), s.owners.all fun v => !hasLive s v)

/-- Control (`ownerPerson` dropped): "a non-person owner strands the owners": Ann (a person) and a machine are
declared; Ann's disable passes because the machine is live; the only live owner never signs in as a person
(`login_subject_person`). z0's start refuses the machine as a member. -/
theorem nonperson_owner_strands :
    let es : List KEv := [.create 1 10 .person true, .create 2 20 .other true, .declare [10, 20] [1, 2], .disable 1 true]
    (arun { kz0 with ownerPerson := false } kE es).map lawCases = some (true, false, false) ∧ arun kz0 kE es = none ∧
    arun kz0 kE [.create 2 20 .other true, .declare [20] [2]] = none := by
  decide

/-- Witness: "a key the start kept as given is admitted and never counts": Ann (1) and an outside verifier's actor
(5, no account) are declared; Ann's disable and delete are refused. -/
theorem kept_owner_never_counts :
    (arun kz0 kE [.create 1 10 .person true, .declare [10, 99] [1, 5]]).map lawCases = some (true, true, false) ∧
    arun kz0 kE [.create 1 10 .person true, .declare [10, 99] [1, 5], .disable 1 true] = none ∧
    arun kz0 kE [.create 1 10 .person true, .declare [10, 99] [1, 5], .delete 1 true] = none := by
  decide

/-- Control (`extLive`): "a kept key counted as live strands the owners": with it counted, Ann's disable passes and
only a key identity cannot judge is left. -/
theorem ext_counts_strands :
    (arun { kz0 with extLive := true } kE [.create 1 10 .person true, .declare [10, 99] [1, 5], .disable 1 true]).map
      lawCases = some (true, false, false) := by
  decide

/-- Control (`nonEmpty` dropped): "an empty declaration hands over to no one": it acts, names no live account and
leaves no owner (`kept_only_owners` fails: the set is empty). -/
theorem empty_declaration_breaks :
    (arun { kz0 with nonEmpty := false } kE [.create 1 10 .person true, .declare [10] [1], .declare [] []]).map
      (fun s => (s.declared, s.anchored, s.owners.isEmpty)) = some (true, false, true) ∧
    arun kz0 kE [.create 1 10 .person true, .declare [10] [1], .declare [] []] = none := by
  decide

/-- Control (F7 (1), the primary key): "two creates of one id on one snapshot both pass the check": the `users`
primary key refuses the second at commit; the model's `kindOf` reads the first row. -/
theorem snapshot_creates_one_id :
    judge kz0 kE (.create 1 10 .person true) = true ∧ judge kz0 kE (.create 1 20 .other true) = true := by
  decide

/-- Control (D1, `lastOwner` dropped): "a deleted only owner leaves the law false": Ann alone, declared (anchored);
her delete passes and no owner is a live person. z0 refuses the delete. -/
theorem deleted_owner_breaks :
    (arun { kz0 with lastOwner := false } kE (oA ++ [.delete 1 true])).map
      (fun s => (s.declared, lawCases s)) = some (true, true, false, true) ∧
    arun kz0 kE (oA ++ [.delete 1 true]) = none := by
  decide

/-- Control (D2, `freshOwner` dropped): "a create that takes an owner key's id strands the owners": Ann and the kept key
5 are declared; a machine is made with the id 5; Ann's disable passes (the machine is live), and no owner is a live
person. z0 refuses the create. -/
theorem create_owner_id_breaks :
    let es : List KEv := [.create 1 10 .person true, .declare [10, 99] [1, 5], .create 5 20 .other true, .disable 1 true]
    (arun { kz0 with freshOwner := false } kE es).map lawCases = some (true, false, false) ∧ arun kz0 kE es = none := by
  decide

end Kind

/-! ## Reset: a non-person's address is answered as an unknown one (on `Otp`)

The rule: "a reset answers a non-person exactly as it answers an unknown address", from any store (a non-person may
hold a challenge made before the kind existed). Model: `Otp`'s requests of a sign-in by
address (`REv`: an OTP start, a code, a password login), each run on the person view (`hideM`: the records of the ids
`M`, the non-persons, and the challenges bound to them left out: every statement that finds the user or the challenge's
user reads the kind), the non-persons' records and challenges written back unchanged (`backM`). `M = []` is `Otp` as it
is (the controls).

Laws. `same_answers_same_view` and its instance `machine_answers_as_unknown`: two stores with the same person view
(a store holding a non-person's account and its challenges, and the same store without them) answer EVERY sequence of
these requests with the same answers (status, body and the statements run) and end with the same person view
(challenges, tokens, `auth_time`, password serial). `machines_untouched`: after any run the non-persons' records
(address, verified, password) and challenges are those of the start: no reset writes a non-person's password.
`success_on_person` (from any store): a code success acts (`Otp.otp_bound`) on a person, and a password login that
answers 200 found a person. Controls: `ungated_reset_logs_in_machine` (with the
lookup blind to the kind, the reset's code answers 200 and the agent holds a password, while an unknown address
answers 401; z0 answers both stores alike and writes no password), `pre193_challenge_refused` (an agent's open
reset challenge made before the kind existed; without the kind on the code's user it answers 200 and sets a password; z0 answers
401, as the empty store).

What it does NOT say. The sign-up (a non-person's address is taken: `Otp.same_answer_whether_or_not_exists` gives the
same 202, and the stores differ as they do for any taken address); `POST /password` and `POST /email` (G-K3); the mail
itself (G-K4, a test; the model shows the person views equal); the tokens beyond the person view (Tokens' store, through
`onWin`). `Session.reset_*` ("the reset reuses `Session.reset_*`") are NOT instanced here: `Session` runs on
`Mfa`'s store, not `Otp`'s, and no theorem joins them; that a non-person never reaches a reset is `success_on_person`
and `machines_untouched`.
-/

section Reset

/-- A challenge bound to no user or to a person (not to an id of `M`). -/
def pc (M : List Tokens.Uuid) (c : Otp.Chal) : Bool := c.user.all fun u => decide (u ∉ M)

theorem pc_iff {M : List Tokens.Uuid} {c : Otp.Chal} : pc M c = true ↔ ∀ u, c.user = some u → u ∉ M := by
  unfold pc; cases c.user <;> simp

/-- The person view of identity's store: the records of the non-persons (`M`: the ids whose kind is not person) and the
challenges bound to them left out (the kind is read at every issue, so a challenge a
non-person held before the kind existed is never judged). -/
def hideM (M : List Tokens.Uuid) (s : Otp.S) : Otp.S :=
  { s with users := s.users.filter (fun x => decide (x.id ∉ M)), chals := s.chals.filter (pc M) }

/-- A store computed on the person view, with the non-persons' records and challenges of `s` put back as they were. -/
def backM (M : List Tokens.Uuid) (s r : Otp.S) : Otp.S :=
  { r with users := r.users ++ s.users.filter (fun x => decide (x.id ∈ M)),
           chals := r.chals ++ s.chals.filter fun c => !pc M c }

/-- The requests of a sign-in by address: an OTP start (verify or reset), a code (`POST /otp/verify`, a reset's new
password), a password login. -/
inductive REv
  | start (e : Otp.Email) (p : Tokens.Purpose) (cid code : List Char)
  | code (cid code : List Char) (e : Otp.Email) (p : Tokens.Purpose) (np : Option Otp.Pw) (ba br : Tokens.Token)
  | login (e : Otp.Email) (p : Otp.Pw) (ba br : Tokens.Token)

def REv.ev : REv → Otp.Ev
  | .start e p cid cd => .start e p cid cd
  | .code cid cd e p np ba br => .code cid cd e p np ba br none
  | .login e p ba br => .login e p ba br

/-- z0: each of these requests is `Otp`'s, run on the person view (every statement that finds the user or the
challenge's user reads `kind = 'person'`), the non-persons' records and challenges written back unchanged. -/
def stepR (M : List Tokens.Uuid) (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (e : REv) : Otp.S × Otp.Ans :=
  let r := Otp.stepM k (hideM M s) t e.ev
  (backM M s r.1, r.2)

def runR (M : List Tokens.Uuid) (k : Otp.Cfg) : Otp.S → List (Tokens.Time × REv) → Otp.S
  | s, [] => s
  | s, (t, e) :: es => runR M k (stepR M k s t e).1 es

def outsR (M : List Tokens.Uuid) (k : Otp.Cfg) : Otp.S → List (Tokens.Time × REv) → List Otp.Ans
  | _, [] => []
  | s, (t, e) :: es => (stepR M k s t e).2 :: outsR M k (stepR M k s t e).1 es

/-- These requests write no user and delete none: the ids of the users are the same after. -/
theorem stepM_ids (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (e : REv) :
    (Otp.stepM k s t e.ev).1.users.map (·.id) = s.users.map (·.id) := by
  cases e with
  | start e p cid code =>
    simp only [REv.ev, Otp.stepM, Otp.doStart]; split_ifs <;> rfl
  | code cid code e p np ba br =>
    have hw : ∀ (s1 : Otp.S) u p e sg np ba br,
        (Otp.onWin k s1 t u p e sg np ba br).users.map (·.id) = s1.users.map (·.id) := by
      intro s1 u p e sg np ba br
      rw [Otp.onWin_users]
      simp only [Otp.setUser, List.map_map]
      congr 1; funext x; simp only [Function.comp]; split_ifs <;> simp [Otp.winUser_id]
    simp only [REv.ev, Otp.stepM, Otp.doCode]
    repeat' split
    all_goals simp [hw]
  | login e p ba br =>
    simp only [REv.ev, Otp.stepM, Otp.doLogin]
    split
    · split
      · split_ifs <;> rfl
      · rfl
    · rfl

/-- A store with no non-person in it: no user of `M`, no challenge bound to one. -/
def PView (M : List Tokens.Uuid) (h : Otp.S) : Prop := (∀ x ∈ h.users, x.id ∉ M) ∧ ∀ c ∈ h.chals, pc M c = true

theorem view_hide (M : List Tokens.Uuid) (s : Otp.S) : PView M (hideM M s) := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · simp only [hideM, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
  · simp only [hideM, List.mem_filter] at hc; exact hc.2

theorem hide_back (M : List Tokens.Uuid) (s r : Otp.S) (hr : PView M r) : hideM M (backM M s r) = r := by
  simp only [hideM, backM, List.filter_append, List.filter_filter]
  have h1 : r.users.filter (fun x => decide (x.id ∉ M)) = r.users :=
    List.filter_eq_self.2 fun x hx => by simpa using hr.1 x hx
  have h2 : s.users.filter (fun x => decide (x.id ∉ M) && decide (x.id ∈ M)) = [] :=
    List.filter_eq_nil_iff.2 fun x _ => by by_cases h : x.id ∈ M <;> simp [h]
  have h3 : r.chals.filter (pc M) = r.chals := List.filter_eq_self.2 fun c hc => hr.2 c hc
  have h4 : s.chals.filter (fun c => pc M c && !pc M c) = [] :=
    List.filter_eq_nil_iff.2 fun c _ => by cases pc M c <;> simp
  rw [h1, h2, h3, h4, List.append_nil, List.append_nil]

/-- A request run on a store with no non-person leaves none. -/
theorem view_step (M : List Tokens.Uuid) (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (e : REv) (hv : PView M s) :
    PView M (Otp.stepM k s t e.ev).1 := by
  refine ⟨fun x hx => ?_, fun c hc => pc_iff.2 fun u hu => ?_⟩
  · have hm : x.id ∈ s.users.map (·.id) := by rw [← stepM_ids k s t e]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact he ▸ hv.1 y hy
  have h : ∀ c ∈ s.chals, ∀ u, c.user = some u → u ∉ M := fun c hc => pc_iff.1 (hv.2 c hc)
  cases e with
  | start e p cid code =>
    simp only [REv.ev, Otp.stepM, Otp.doStart] at hc
    by_cases hp : p = .verify ∨ p = .reset
    · simp only [hp, ↓reduceIte] at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact h c hc u hu
      · simp only [Otp.newChal, Option.map_eq_some_iff] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        exact hv.1 y (List.mem_of_find?_eq_some hy)
    · simp only [hp, ↓reduceIte] at hc
      exact h c (by simpa using hc) u hu
  | code cid code e p np ba br =>
    simp only [REv.ev, Otp.stepM, Otp.doCode] at hc
    -- the judge rewrites rows only, a success keeps or drops challenges
    have hj : ∀ c ∈ (Otp.judgeAll k.G (Otp.judgeable k s) s.chals t cid code e p).1,
        ∃ c0 ∈ s.chals, c.user = c0.user := by
      intro c hc
      simp only [Otp.judgeAll, List.mem_map] at hc
      obtain ⟨c0, h0, rfl⟩ := hc
      exact ⟨c0, h0, by split_ifs <;> rfl⟩
    have hd : ∀ (s1 : Otp.S) v p e sg np ba br c, c ∈ (Otp.onWin k s1 t v p e sg np ba br).chals → c ∈ s1.chals := by
      intro s1 v p e sg np ba br c hc
      rw [Otp.onWin_chals] at hc
      split_ifs at hc
      · simp only [Otp.dropOpen] at hc
        split_ifs at hc
        · exact hc
        · exact (List.mem_filter.1 hc).1
      · exact hc
    have back : ∀ c ∈ (Otp.judgeAll k.G (Otp.judgeable k s) s.chals t cid code e p).1,
        ∀ u, c.user = some u → u ∉ M := fun c hc u hu => by
      obtain ⟨c0, h0, he⟩ := hj c hc
      exact h c0 h0 u (he ▸ hu)
    repeat' split at hc
    all_goals first
      | exact h c (by simpa using hc) u hu
      | exact back c (by simpa using hc) u hu
      | exact back c (hd _ _ _ _ _ _ _ _ c (by simpa using hc)) u hu
  | login e p ba br =>
    simp only [REv.ev, Otp.stepM, Otp.doLogin] at hc
    split at hc
    · split at hc
      · split_ifs at hc
        · exact h c (by simpa [Otp.issue] using hc) u hu
        · exact h c (by simpa using hc) u hu
      · exact h c (by simpa using hc) u hu
    · exact h c (by simpa using hc) u hu

theorem view_stepR (M : List Tokens.Uuid) (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (e : REv) :
    PView M (Otp.stepM k (hideM M s) t e.ev).1 :=
  view_step M k _ t e (view_hide M s)

theorem hide_stepR (M : List Tokens.Uuid) (k : Otp.Cfg) (s : Otp.S) (t : Tokens.Time) (e : REv) :
    hideM M (stepR M k s t e).1 = (Otp.stepM k (hideM M s) t e.ev).1 :=
  hide_back M s _ (view_stepR M k s t e)

/-- Rule: "a reset answers a non-person exactly as it answers an unknown address". Any two stores
whose person views are equal answer EVERY sequence of OTP starts (verify, reset), codes and password logins with the
same answers (status, body and the statements run), and end with equal person views (challenges, tokens, `auth_time`,
password serial): a mail made from a stored challenge is the same too. -/
theorem same_answers_same_view (M : List Tokens.Uuid) (k : Otp.Cfg) :
    ∀ (evs : List (Tokens.Time × REv)) (s s' : Otp.S), hideM M s = hideM M s' →
      outsR M k s evs = outsR M k s' evs ∧ hideM M (runR M k s evs) = hideM M (runR M k s' evs) := by
  intro evs
  induction evs with
  | nil => intro s s' h; exact ⟨rfl, h⟩
  | cons te es ih =>
    obtain ⟨t, e⟩ := te
    intro s s' h
    have h' : hideM M (stepR M k s t e).1 = hideM M (stepR M k s' t e).1 := by
      rw [hide_stepR, hide_stepR, h]
    obtain ⟨ho, hr⟩ := ih _ _ h'
    refine ⟨?_, hr⟩
    simp only [outsR]
    rw [ho]
    simp only [stepR, h]

/-- Rule (the instance): the store `s` holding a non-person `x` (its id in `M`) answers every such sequence as the
same store without `x`'s record and the challenges bound to `x`: `x`'s address is answered as one no account has, from
ANY store (a challenge `x` held before the kind existed included). -/
theorem machine_answers_as_unknown (M : List Tokens.Uuid) (k : Otp.Cfg) (s : Otp.S) (x : Otp.User) (hx : x.id ∈ M)
    (evs : List (Tokens.Time × REv)) :
    outsR M k s evs = outsR M k { s with users := s.users.filter (fun y => decide (y.id ≠ x.id)),
                                         chals := s.chals.filter fun c => decide (c.user ≠ some x.id) } evs := by
  refine (same_answers_same_view M k evs _ _ ?_).1
  simp only [hideM, List.filter_filter]
  congr 2
  · funext y
    by_cases h : y.id ∈ M
    · simp [h]
    · have : y.id ≠ x.id := fun e => h (e ▸ hx)
      simp [h, this]
  · funext c
    by_cases h : pc M c = true
    · have : c.user ≠ some x.id := fun e => (pc_iff.1 h) x.id e hx
      simp [h, this]
    · simp [h]

/-- Rule: "no such request writes a non-person's account or its challenges": after any run, from any store, the
non-persons' records (address, verified, password) and the challenges bound to them are exactly those of the start. A
reset never sets a non-person's password. -/
theorem machines_untouched (M : List Tokens.Uuid) (k : Otp.Cfg) :
    ∀ (evs : List (Tokens.Time × REv)) (s : Otp.S),
      (runR M k s evs).users.filter (fun x => decide (x.id ∈ M)) = s.users.filter (fun x => decide (x.id ∈ M)) ∧
      (runR M k s evs).chals.filter (fun c => !pc M c) = s.chals.filter fun c => !pc M c := by
  intro evs
  induction evs with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons te es ih =>
    obtain ⟨t, e⟩ := te
    intro s
    simp only [runR]
    rw [(ih _).1, (ih _).2]
    have hv := view_stepR M k s t e
    simp only [stepR, backM, List.filter_append, List.filter_filter, Bool.and_self]
    have h1 : (Otp.stepM k (hideM M s) t e.ev).1.users.filter (fun x => decide (x.id ∈ M)) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simpa using hv.1 x hx
    have h2 : (Otp.stepM k (hideM M s) t e.ev).1.chals.filter (fun c => !pc M c) = [] :=
      List.filter_eq_nil_iff.2 fun c hc => by simp [hv.2 c hc]
    rw [h1, h2, List.nil_append, List.nil_append]
    exact ⟨rfl, rfl⟩

/-- Rule (`login_subject_person` on `Otp`, from ANY store): "a code success and a password login act on a
person only": a code request that succeeds (`Otp.otp_bound`) acts on the user `u` of a challenge of the store, `u` not
in `M`; a password login that answers 200 found a person. -/
theorem success_on_person (M : List Tokens.Uuid) (k : Otp.Cfg) (hk : k.G = Tokens.guess) (hb : k.byEmail = false)
    (hbc : k.byCaller = false) (s : Otp.S) (t : Tokens.Time) :
    (∀ cid code e p np ba br, Otp.Won (stepR M k s t (.code cid code e p np ba br)).2 →
      ∃ c ∈ s.chals, ∃ u, c.user = some u ∧ u ∉ M ∧
        (stepR M k s t (.code cid code e p np ba br)).1 =
          backM M s (Otp.onWin k { hideM M s with
            chals := (Otp.judgeAll k.G (Otp.judgeable k (hideM M s)) (hideM M s).chals t cid code e p).1 } t u p e
              c.signup (np.getD []) ba br)) ∧
    (∀ e p ba br, (stepR M k s t (.login e p ba br)).2.status = 200 →
      ∃ x ∈ s.users, x.id ∉ M ∧ x.email = e) := by
  refine ⟨fun cid code e p np ba br hw => ?_, fun e p ba br hl => ?_⟩
  · obtain ⟨c, hcm, u, hu, -, -, -, -, -, -, -, -, heq⟩ := Otp.otp_bound hk hb hbc hw
    simp only [hideM, List.mem_filter] at hcm
    refine ⟨c, hcm.1, u, hu, pc_iff.1 hcm.2 u hu, ?_⟩
    simp only [stepR, REv.ev]
    rw [heq]
  · simp only [stepR, REv.ev, Otp.stepM, Otp.doLogin] at hl
    split at hl
    · rename_i x hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [hideM, List.mem_filter, decide_eq_true_eq] at hm
      exact ⟨x, hm.1, hm.2, by simpa using he⟩
    · split at hl <;> simp [Otp.badLogin] at hl

/-! ### The probe: a reset to a non-person -/

/-- A standing agent's account: a non-person at address `g`, verified, no password. -/
def bot : Tokens.Uuid := ⟨List.replicate 32 4, rfl⟩
def botU : Otp.User := ⟨bot, ['g'], true, none⟩
def sBot : Otp.S := { Otp.s0 with users := [botU] }

/-- A reset of `g`: the start at 0, the code `k` with the new password `n` at 1. -/
def botReset : List (Tokens.Time × REv) :=
  [(0, .start ['g'] .reset ['c'] ['k']), (1, .code ['c'] ['k'] ['g'] .reset (some ['n']) ['a'] ['b'])]

/-- Control (the person lookup without the kind): "a reset to a non-person's
address gives it a password and a person login, and tells the requester the address is an account". Otp's steps as
they are (`M` empty: every user is in the view): the reset's code answers 200 and the agent holds a password; the same
two requests to an address no account has answer 401. z0 (`M = [bot]`) answers 401 on both stores and writes no
password. -/
theorem ungated_reset_logs_in_machine :
    (outsR [] Otp.k0 sBot botReset).map (·.status) = [202, 200] ∧
    ((runR [] Otp.k0 sBot botReset).users.map (·.pw.isSome)) = [true] ∧
    (outsR [] Otp.k0 Otp.s0 botReset).map (·.status) = [202, 401] ∧
    outsR [bot] Otp.k0 sBot botReset = outsR [bot] Otp.k0 Otp.s0 botReset ∧
    ((runR [bot] Otp.k0 sBot botReset).users.map (·.pw.isSome)) = [false] := by
  decide

/-- The migration case: the agent holds an open reset challenge made before the kind existed. -/
def sBotC : Otp.S := { sBot with chals := [Otp.newChal Otp.k0 0 ['c'] ['k'] ['g'] .reset (some bot) false none] }

/-- Control (from a store made before the kind existed): "a challenge a non-person already holds still logs it in when the
code's user is not read for its kind": Otp's steps as they are answer the code 200 and give the agent a password; z0
answers it as the empty store does (401) and writes nothing of the agent. -/
theorem pre193_challenge_refused :
    let ev : List (Tokens.Time × REv) := [(1, .code ['c'] ['k'] ['g'] .reset (some ['n']) ['a'] ['b'])]
    (outsR [] Otp.k0 sBotC ev).map (·.status) = [200] ∧
    ((runR [] Otp.k0 sBotC ev).users.map (·.pw.isSome)) = [true] ∧
    outsR [bot] Otp.k0 sBotC ev = outsR [bot] Otp.k0 Otp.s0 ev ∧ (outsR [bot] Otp.k0 Otp.s0 ev).map (·.status) = [401] ∧
    ((runR [bot] Otp.k0 sBotC ev).users.map (·.pw.isSome)) = [false] := by
  decide

end Reset

end Z0laws.Accounts

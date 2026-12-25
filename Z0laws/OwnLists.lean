import Z0laws.Policy

/-!
# OwnLists: the person's own lists and ends (Epic 18, story 18.36; round table 89 rows A2 and math Q5)

Source: `docs/epics/18-architecture.md` row 18.36 (the audit's F1 and F3; Calvin 2026-12-10: `/apps` goes, clients use
core's `/oauth_grants` listed through the engine as the person, with the client's name; one `endSession(who, id,
fresh)`), `docs/round-table-89/synthesis.md` row A2 (the Go-must: the joined client name is public or in the person's
get scope), `docs/round-table-89/math.md` Q5 (a person's list is `sel(user eq $actor.id)`; the flag: the joined client
name must be public or in the person's get scope, or the join leaks).

Model. This is `Policy`, not a parallel model: a resource's state is `Reference.St`, its policy a `Policy.Conf`. A row
of the person's own resource (an `oauth_grants` row, a session row) has an owner, the `user` column, a function of the
row's id (`own`: written once at creation and never changed, a Go-must below). `ownConf own fresh` is the resource's
policy for a person: the get and the list answer the scope `user eq $actor.id` (the same scope, so `Policy.list_iff_get`
applies), the delete answers the same scope when the request is fresh (`$request.auth_age` inside the window of
`endSession`'s `fresh`) and a refusal when it is not, and no other operation is open to a person (a create, replace,
patch or restore is the module's: `ModuleWrite`). A grant references its client (`refs = [client id]`); the client's name
is a column of the client row, read by the join `joinName`: the name of the client the person's `get` of the clients
resource returns, `none` otherwise. The clients resource has ANY policy `cc` (its own rows, a public read, a team).

Laws.
* `person_list_exact`: the person's list is exactly the live rows (all rows with `includeDeleted`) whose owner is the
  person, and is exactly the set of rows the person's get returns (`Policy.list_iff_get`).
* `others_invisible`: a row of another person is not in the list and its get answers NotFound, as an absent id.
* `join_iff` (the Go-must of row A2): the joined name is shown if and only if the client is in the person's get scope of
  the clients resource, and then it is the client's own name; `join_public`: a client whose get scope admits every
  actor (public) shows its name to every person while it is live; `join_invisible_is_absent`: two client states the
  person's scope cannot tell apart give the same join, so the join answers nothing a get does not; `item_name_scoped`:
  the name of a listed grant is the name of the client it references and that the person may get.
* `end_only_own`: a delete the engine commits as a person on a fresh request ends a live row whose owner is the person
  and changes no other row; `end_other_notFound`: a delete of an id whose recorded owner is not the person (`own i ≠ a`:
  another person's row, or an id absent from the state that no one of this person owns) answers NotFound, whatever
  freshness (nothing tells such a row from an absent one); `end_stale_refused`: a
  request that is not fresh ends nothing.
Controls (the laws are not vacuous): `raw_list_leaks` (a list that does not filter on the owner, the raw SQL after
`Allowed(list)`, returns another person's grant in the same state where the engine's list does not), `raw_join_leaks`
(a raw join shows the name of a client outside the person's get scope in the same state where `joinName` shows none),
`loose_end_hits_other` (a delete scope that forgets `user eq $actor.id` commits and changes another person's row).
Non-vacuity: `public_join_witness` (a public client shows its name to every person), `own_witness` (the person's list holds their row and not the other's; their own delete commits, another's
is NotFound and changes nothing; a stale request ends nothing; a client in scope shows its name).

What it does NOT say: who creates the row or sets `user` (the consent flow, `OAuth`); that a grant's end revokes the
tokens of its family in the same commit and writes one outbox row (`IdentityWrites`); the page and the account screen
(a view of the same engine calls); the ordering and paging of a list (`Policy.list_iff_get` is a set statement; a page
is a prefix of it, `Mask.list_is_get`); that `fresh` is computed correctly (it is a request fact, `StepUp`);
what a session or grant row's other columns reveal (the whole row passes the same scope).

The world the Go must make true (the Go test list):
1. `/oauth_grants` and the sessions resource declare the rule `user eq $actor.id` for get, list and (fresh) delete, the
   same scope for get and list (`list_iff_get`); no other operation is open to a person; the page and the API call the
   engine as the person, never raw SQL after an `Allowed(list)`.
2. `user` is written at creation from the consenting or logging-in person and is Immutable (a patch or replace never
   moves a row to another person).
3. The client name is joined inside the same SERIALIZABLE transaction as the list, by the engine's get of
   `oauth_clients` as the same person (or one list of the clients resource, `list_iff_get`), never by a SQL join; a
   client outside the person's get scope shows no name (the client id may still be shown, a grant row already carries
   it); a deleted client shows no name (the join's get is without includeDeleted).
4. `endSession(who, id, fresh)` is the engine's delete as `who`; a stale request is refused before any write; a row of
   another person (`own i ≠ a`) answers 404 exactly as an absent id (same body, same status). The Go test pins three
   cases: stale own row -> 403, stale other's row -> 404, absent id -> 404.
5. An end writes the one row (state `ended`), the outbox row and the token revocation of that row's family only, in
   one commit (`IdentityWrites`): no other person's row changes.
-/

namespace Z0Laws.OwnLists

open Z0Laws.Reference Z0Laws.Policy

/-- The person's own rule: get and list see the rows whose owner is the person; the delete sees the same rows when the
request is fresh and is refused when not; nothing else is open. -/
def ownRule (own : Id → Actor) (fresh : Bool) : Rule := fun a op _ _ =>
  match op with
  | .get _ | .list _ => .scope fun i _ => own i = a
  | .delete => if fresh = true then .scope fun i _ => own i = a else .deny
  | _ => .deny

/-- The configuration of a person's own resource: its rule, no hook, every record valid. -/
def ownConf (own : Id → Actor) (fresh : Bool) : Conf := { pol := some (ownRule own fresh) }

/-- Rule: "a person's list is exactly the grants the person may get". The list holds the live rows the person owns (all
of them with `includeDeleted`), and it is the set of rows the person's get returns. -/
theorem person_list_exact (own : Id → Actor) (fresh : Bool) (a : Actor) (s : St) (incl : Bool) :
    list (ownConf own fresh) a s incl =
      some {i | ∃ r, s i = some r ∧ own i = a ∧ (r.live = true ∨ incl = true)} ∧
    list (ownConf own fresh) a s incl = some {i | ∃ r, get (ownConf own fresh) a s incl i = .found r} := by
  refine ⟨?_, list_iff_get (p := fun i _ => own i = a) rfl rfl⟩
  simp only [list, scopeOf, ownConf, ownRule, Option.map_some, Option.some.injEq]
  ext i
  simp only [view, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hl⟩
    rcases hs : s i with _ | r'
    · simp [hs] at hr
    · simp only [hs, Option.bind_some] at hr
      split_ifs at hr with h
      cases hr; exact ⟨_, rfl, h, hl⟩
  · rintro ⟨r, hs, ho, hl⟩
    exact ⟨r, by simp [hs, ho], hl⟩

/-- Rule: "a row of another person is not in the list and is NotFound to a get". -/
theorem others_invisible (own : Id → Actor) (fresh : Bool) (a : Actor) (s : St) (incl : Bool) (i : Id)
    (h : own i ≠ a) :
    get (ownConf own fresh) a s incl i = .notFound ∧
    ∀ L, list (ownConf own fresh) a s incl = some L → i ∉ L := by
  refine ⟨?_, fun L hL hi => ?_⟩
  · simp [Policy.get, scopeOf, ownConf, ownRule, view, h]
  · rw [(person_list_exact own fresh a s incl).1] at hL
    cases hL
    obtain ⟨r, -, ho, -⟩ := hi
    exact h ho

/-! ## The joined client name -/

open Classical in
/-- The name a person's list shows for the client `cid`: the client's name when the person's get of the clients resource
(any policy `cc`) returns the client, nothing otherwise. `nm` is the name column, written with the row. -/
noncomputable def joinName (cc : Conf) (nm : Id → String) (a : Actor) (sC : St) (cid : Id) : Option String :=
  match get cc a sC false cid with
  | .found _ => some (nm cid)
  | _ => none

/-- Rule (row A2's Go-must): "the joined client name is public or in the person's get scope". It is shown if and only if
the client is in the person's get scope, and then it is the client's name. This is the definition of `joinName`,
unfolded (the definition is the Go spec), not a separate guarantee: the content of row A2 is in
`join_invisible_is_absent`, `join_public` and `raw_join_leaks`. -/
theorem join_iff (cc : Conf) (nm : Id → String) (a : Actor) (sC : St) (cid : Id) (n : String) :
    joinName cc nm a sC cid = some n ↔ (∃ r, get cc a sC false cid = .found r) ∧ n = nm cid := by
  unfold joinName
  cases h : get cc a sC false cid with
  | found r => simp [eq_comm]
  | notFound => simp
  | forbidden => simp

/-- Rule: "a public client shows its name to every person": a clients rule whose get scope admits every record to every
actor shows the name of every live client; a client that is not live (or absent) shows none. -/
theorem join_public (cc : Conf) (nm : Id → String) (hp : ∀ a, scopeOf Guards.all cc a (.get false) none none =
      some fun _ _ => True) (a : Actor) (sC : St) (cid : Id) :
    joinName cc nm a sC cid = some (nm cid) ↔ Live sC cid := by
  rw [join_iff]
  simp only [and_true, Live]
  constructor
  · rintro ⟨r, h⟩
    have := get_found h
    refine ⟨r, this, ?_⟩
    simp only [Policy.get, hp a, view_true] at h
    rw [this] at h
    by_contra hn
    simp [hn] at h
  · rintro ⟨r, hs, hl⟩
    exact ⟨r, by simp [Policy.get, hp a, view_true, hs, hl]⟩

/-- Rule: "the join answers nothing a get does not": two client states that the person's get scope cannot tell apart
give the same join. -/
theorem join_invisible_is_absent (cc : Conf) (nm : Id → String) (a : Actor) (pg : Scope) (sC sC' : St)
    (hg : scopeOf Guards.all cc a (.get false) none none = some pg) (hv : view pg sC = view pg sC') (cid : Id) :
    joinName cc nm a sC cid = joinName cc nm a sC' cid := by
  have := (invisible_is_absent (c := cc) (a := a) (s := sC) (t := sC')).1 false pg cid hg hv
  simp only [joinName, this]

/-- The client a grant references: the first of its `refs`. -/
def clientOf (r : Rec) : Option Id := r.refs.head?

/-- The client name a listed grant shows. -/
noncomputable def itemName (cc : Conf) (nm : Id → String) (a : Actor) (sG sC : St) (i : Id) : Option String :=
  (sG i).bind fun r => (clientOf r).bind (joinName cc nm a sC)

/-- Rule: "the name of a listed grant is the name of the client it references, and only when the person may get that
client". -/
theorem item_name_scoped (cc : Conf) (nm : Id → String) (a : Actor) (sG sC : St) (i : Id) (n : String)
    (h : itemName cc nm a sG sC i = some n) :
    ∃ r cid c, sG i = some r ∧ clientOf r = some cid ∧ get cc a sC false cid = .found c ∧ n = nm cid := by
  unfold itemName at h
  rcases hs : sG i with _ | r
  · simp [hs] at h
  · rcases hc : clientOf r with _ | cid
    · simp [hs, hc] at h
    · simp only [hs, hc, Option.bind_some] at h
      obtain ⟨⟨c, hc'⟩, hn⟩ := (join_iff cc nm a sC cid n).1 h
      exact ⟨r, cid, c, rfl, hc, hc', hn⟩

/-! ## Ending -/

/-- Rule: "a delete of an id whose recorded owner is not the person answers NotFound" (the case `own i ≠ a`: another
person's row, whether live, ended or absent): whatever freshness, nothing tells it from an absent id, and nothing is
written. An id the person owns is not covered here (a stale one is `end_stale_refused`; absent, no row to end). -/
theorem end_other_notFound (own : Id → Actor) (fresh : Bool) (a : Actor) (s : St) (i : Id) (h : own i ≠ a) :
    pstep Guards.all (ownConf own fresh) a s (.delete i) = .notFound := by
  have hold : (W.delete i).old s = (s i).filter (fun r => r.live) := by simp [W.old, W.targeted, W.id]; rfl
  have hh : (W.delete i).hooked (ownConf own fresh) a s = some (.delete i) := W.hooked_noHook rfl rfl
  have hseen : seen Guards.all (ownConf own fresh) a s i = none := by
    cases hs : s i <;> simp [seen, hs, scopeOf, ownConf, ownRule, h]
  simp only [ownConf] at hseen
  by_cases h0 : (s i).filter (fun r => r.live) = none
  · simp [pstep, W.targeted, hold, h0]
  · have hex : ∃ r, s i = some r ∧ r.live = true := by
      cases hs : s i with
      | none => simp [hs] at h0
      | some r => cases hl : r.live <;> simp [hs, hl] at h0 ⊢
    rw [pstep_core (by simp [hold, h0]) hh]
    classical
    unfold core
    cases fresh <;> simp [scopeOf, ownConf, ownRule, W.op, refusal, hseen, W.targeted, W.id, hold, h, hex,
      Guards.all_hide, Guards.all_target, Guards.all_newRec, Guards.all_afterHook, W.new]

/-- Rule: "a request that is not fresh ends nothing". -/
theorem end_stale_refused (own : Id → Actor) (a : Actor) (s s' : St) (i : Id) :
    pstep Guards.all (ownConf own false) a s (.delete i) ≠ .ok s' := by
  intro h
  obtain ⟨w', hw, hc⟩ := pstep_ok h
  have hw1 : w' = .delete i := by obtain ⟨refs, rfl⟩ := W.hooked_some hw; rfl
  subst hw1
  unfold core at hc
  simp only [scopeOf, ownConf, ownRule, W.op, Bool.false_eq_true, ↓reduceIte] at hc
  exact refusal_ne_ok hc

/-- Rule: "ending a session or a grant by the person affects only their own". A delete the engine commits as a person
changes a row whose owner is the person (live before, ended after) and no other row. -/
theorem end_only_own (own : Id → Actor) (a : Actor) (s s' : St) (i : Id)
    (h : pstep Guards.all (ownConf own true) a s (.delete i) = .ok s') :
    own i = a ∧ (∃ r, s i = some r ∧ r.live = true ∧ s' i = some ⟨false, r.refs⟩) ∧ ∀ j, j ≠ i → s' j = s j := by
  have ho : own i = a := by
    by_contra hne
    have := end_other_notFound own true a s i hne
    rw [this] at h; cases h
  obtain ⟨w', hw, hstep | ⟨-, hr⟩⟩ := policy_only_restricts h
  · have hw2 : w' = .delete i := by
      obtain ⟨refs, rfl⟩ := W.hooked_some hw; rfl
    subst hw2
    refine ⟨ho, ?_, fun j hj => step_other hstep hj⟩
    simp only [W.cmd, step] at hstep
    rcases hs : s i with _ | r
    · simp [hs] at hstep
    · simp only [hs] at hstep
      split_ifs at hstep with hl
      cases hstep
      exact ⟨r, rfl, hl.1, by simp⟩
  · simp [W.restoresLive] at hr

/-! ## Non-vacuity and controls -/

/-- Grants 1 and 3 are person 10's, grant 2 is person 11's; clients 5 (a developer's, `99`) and 6 (owned by `10`);
grant 1 references client 5, grants 2 and 3 reference client 6. One state, one global id space as in `Reference`. -/
def ownG : Id → Actor := fun i => if i = 1 ∨ i = 3 then 10 else if i = 2 then 11 else 99
def ownC : Id → Actor := fun i => if i = 6 then 10 else 99
def nmC : Id → String := fun i => if i = 5 then "five" else "six"
def S : St := fun i =>
  if i = 1 then some ⟨true, [5]⟩ else if i = 2 then some ⟨true, [6]⟩ else if i = 3 then some ⟨true, [6]⟩
  else if i = 5 ∨ i = 6 then some ⟨true, []⟩ else none

lemma S1 : S 1 = some ⟨true, [5]⟩ := by simp [S]
lemma S2 : S 2 = some ⟨true, [6]⟩ := by simp [S]
lemma cb1 : CheckB S 1 := by
  intro j r hr hl hj; simp only [S] at hr; split_ifs at hr <;> cases hr <;> simp_all
lemma cb2 : CheckB S 2 := by
  intro j r hr hl hj; simp only [S] at hr; split_ifs at hr <;> cases hr <;> simp_all

/-- Control (the list): "the raw SQL after `Allowed(list)`": an unfiltered list holds another person's grant in the same
state where the engine's list does not. -/
def rawList (s : St) : Set Id := {i | ∃ r, s i = some r ∧ r.live = true}

theorem raw_list_leaks : 2 ∈ rawList S ∧ ∀ L, list (ownConf ownG true) 10 S false = some L → 2 ∉ L :=
  ⟨⟨⟨true, [6]⟩, by simp [S], rfl⟩, fun L hL => (others_invisible ownG true 10 S false 2 (by simp [ownG])).2 L hL⟩

/-- Control (the join): "a join that does not go through get": a raw join shows the name of a client the person may not
get, in the state where `joinName` shows none. -/
def rawName (nm : Id → String) (sC : St) (cid : Id) : Option String := (sC cid).map fun _ => nm cid

theorem raw_join_leaks :
    rawName nmC S 5 = some (nmC 5) ∧ joinName (ownConf ownC true) nmC 10 S 5 = none := by
  refine ⟨by simp [rawName, S], ?_⟩
  have := (others_invisible ownC true 10 S false 5 (by simp [ownC])).1
  simp [joinName, this]

/-- `S` with client 5 removed: person 10's get scope cannot tell it from `S`. -/
noncomputable def S0 : St := Function.update S 5 none

/-- Control and witness for `join_invisible_is_absent` (review of 18.36, L3), with two DIFFERENT client states: `S`
and `S0` look the same through person 10's get scope; `joinName` agrees on them, the raw join does not. -/
theorem join_invisible_witness :
    view (fun i _ => ownC i = 10) S = view (fun i _ => ownC i = 10) S0 ∧ S ≠ S0 ∧
    joinName (ownConf ownC true) nmC 10 S 5 = joinName (ownConf ownC true) nmC 10 S0 5 ∧
    rawName nmC S 5 ≠ rawName nmC S0 5 := by
  refine ⟨?_, fun h => ?_, ?_, by simp [rawName, S, S0]⟩
  · funext i; by_cases h : i = 5
    · subst h; simp [view, S0, ownC]
    · simp [view, S0, Function.update_of_ne h]
  · have := congrFun h 5; simp [S, S0] at this
  · simp [joinName, Z0Laws.Policy.get, scopeOf, ownConf, ownRule, view, S, S0, ownC]

/-- A delete scope that forgets `user eq $actor.id`. -/
def looseConf : Conf := { pol := some fun _ op _ _ => match op with | .delete => .scope fun _ _ => True | _ => .deny }

/-- Control (the end): "a delete scope without the owner": person 10 ends person 11's grant 2, committed, and row 2
changes, though its owner is not 10. -/
theorem loose_end_hits_other :
    ∃ s', pstep Guards.all looseConf 10 S (.delete 2) = .ok s' ∧ ownG 2 ≠ 10 ∧ s' 2 ≠ S 2 := by
  refine ⟨Function.update S 2 (some ⟨false, [6]⟩), ?_, by simp [ownG], by simp [S]⟩
  simp [pstep, core, W.hooked, W.targeted, W.old, W.id, W.sees, W.refs, looseConf, scopeOf, W.op,
    W.new, W.cmd, W.restoresLive, step, Guards.all, Checks.all, S2, cb2, CheckA, lift]

/-- Non-vacuity: "the person's list holds their own grants and not another's; their own delete commits and changes that
row only; another's is NotFound; a stale request ends nothing; a client in the person's scope shows its name, one outside
it none". -/
theorem own_witness :
    list (ownConf ownG true) 10 S false = some {1, 3} ∧
    pstep Guards.all (ownConf ownG true) 10 S (.delete 1) = .ok (Function.update S 1 (some ⟨false, [5]⟩)) ∧
    pstep Guards.all (ownConf ownG true) 10 S (.delete 2) = .notFound ∧
    pstep Guards.all (ownConf ownG false) 10 S (.delete 1) = .forbidden ∧
    joinName (ownConf ownC true) nmC 10 S 6 = some (nmC 6) ∧ joinName (ownConf ownC true) nmC 10 S 5 = none := by
  refine ⟨?_, ?_, end_other_notFound ownG true 10 S 2 (by simp [ownG]), ?_, ?_, ?_⟩
  · rw [(person_list_exact ownG true 10 S false).1]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, S, ownG]
    split_ifs <;> simp_all
  · simp [pstep, core, W.hooked, W.targeted, W.old, W.id, W.refs, ownConf, ownRule, scopeOf, W.op, W.new, W.cmd,
      W.restoresLive, step, Guards.all, S1, cb1, CheckA, lift, W.sees, ownG]
  · simp [pstep, core, W.hooked, W.targeted, W.old, W.id, ownConf, ownRule, scopeOf, W.op, W.new,
      refusal, seen, Guards.all, S1, ownG, W.sees]
  · refine (join_iff _ _ _ _ _ _).2 ⟨⟨⟨true, []⟩, ?_⟩, rfl⟩
    simp [Policy.get, ownConf, ownRule, scopeOf, view, ownC, S]
  · exact raw_join_leaks.2

/-- A clients rule whose get scope admits every record to every actor (a public read). -/
def pubConf : Conf := { pol := some fun _ op _ _ => match op with | .get _ => .scope fun _ _ => True | _ => .deny }

/-- Non-vacuity of `join_public`: every person, whoever they are, reads the name of the public client 5 through the
join, and the hypothesis of the theorem holds for `pubConf`. -/
theorem public_join_witness (a : Actor) : joinName pubConf nmC a S 5 = some (nmC 5) :=
  (join_public pubConf nmC (fun a => by simp [scopeOf, pubConf]) a S 5).2 ⟨⟨true, []⟩, by simp [S], rfl⟩

end Z0Laws.OwnLists

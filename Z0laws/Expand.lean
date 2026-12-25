import Z0laws.Policy

/-!
# Expand: one hop of to-one edges, each target through its own get scope

`GET /orders/{id}?expand=customer` and `GET /orders?expand=customer`: the document of each record the read returns
gets, for each named to-one edge, the target record embedded under `_embedded.<edge>`. One hop (no path, no
recursion). The target is read with the TARGET resource's own get scope: one ask of its rule as a get with
`includeDeleted` false (Go `canGet`, the scope of check A), deleted records not included. A target the actor cannot
get, a deleted target and an absent one are all left out the same way (no member; the link stays, it is part of the
source record). The primary answer (status, each source record) is the answer without expand: expand only adds
members. A source record the read would not return is not expanded: the read answers as without expand. A target whose
rule refuses (no rule while a policy exists, a denial, an error, a panic: `scopeOf` and Go `canGet` make each a
refusal) is left out like a denied one, and the Go logs the error; it is row-independent, so it tells nothing about
the row. A database error while the rule reads is an error of the whole request (5xx, retried): not modelled.

Model. An `Edge` carries its name, the id it names in a source record (`fk`, `none` for a null field), the target
resource's configuration and rows: in z0 the target is another resource with its own rule, so each edge carries its
own `Conf` and `St` (ids are UUID v4, one id space). The laws hold for every `Conf`. A null edge (`fk` is `none`) embeds nothing; two edges onto one target embed it twice, in
edge order. A deleted source record read with `includeDeleted` true is expanded too; its targets are still live ones. `target` is NOT `get` of the target: it is one ask of the target's
rule (`targetScope`) and a test of the named row (in the scope and live), as the Go reads one scope and filters the
rows; `embedded_subset_readable` proves that what it embeds is what a get of the target returns. `docOf` builds the
document; `getX` and `listX` are `get` and `list` of `Policy` with the document in place of the record. `Doc` allows
any depth; expand builds depth 1 (`expand_one_hop`).

Laws: `embedded_subset_readable`, `expand_agrees_on_readable`, `expand_hides_like_absent`, `expand_only_adds`,
`expand_one_hop`, `expand_cycle_stops`; the leak of the apps seat, `expand_moved_customer`. Controls:
`expand_with_source_scope` (the source's scope, or the target's LIST scope), `expand_unchecked` (no test).

Obligations of the Go (tests, not proofs): the target read is one `IN` query per edge per page (`id_in` of the distinct
target ids, AND the target's get scope, deleted rows excluded); the model reads per record, so the Go must give, for
each source record, the same target as `target`: a test with a hidden, a deleted, an absent and a visible target in one
page. The scope is asked once per edge with `Op get`, `includeDeleted` false, no `Old` or `New` (`canGet`), never the
source's scope and never the list scope (`expand_with_source_scope`). The source and the targets are read in one
transaction (the model reads one state). The status and each row's record are those without expand
(`expand_only_adds`, which proves the set of rows of a list and their records, up to where the page is cut).

Not modelled: the byte cap of a page (the 8 MiB cut and MCP's 40,000 characters). The embedded targets COUNT in the
cut, so a page with expand is a PREFIX of the page without it (fewer source rows when the embedded bytes are large) and
its cursor continues from its last source row; the cut is the Go's; the limit of 4 edges and of 200 ids; the
batching of the target read (above); the order of the members and of the edges; duplicate edge names (the Go refuses
them with the request); the HTTP encoding and the 400 of a bad `expand` (a path, an unknown or to-many edge); the page
and the cursor themselves (`list` of `Policy` is the set of ids, here with their records); a `to-many` expand (LATER);
the representation (hypermedia only: `_embedded`); the links and controls of the embedded copy (the Go draws it as an
item of its own resource's list, so it CARRIES ITS CONTROLS: its `_links` and the `_controls` of that record for the
actor, with no `_embedded` of its own); the idempotent replay (a replay re-evaluates nothing about expand: expand is a GET, and a GET has no key); a
rule that reads the database (as in `Policy`); nested lists (a list behind a parent gate: the same law).
-/

namespace Z0Laws.Expand

open Z0Laws.Reference Z0Laws.Policy

/-- A to-one edge of the source resource, named in `?expand=`: its name, the id it names in a source record (`none`
when the field is null), the target resource's configuration and rows. -/
structure Edge where
  name : ℕ
  fk : Rec → Option Id
  conf : Conf
  st : St

/-- A document: a record and its members `_embedded.<name>`, each a document. The type allows any depth. -/
inductive Doc | mk (r : Rec) (emb : List (ℕ × Doc))

/-- The record of a document. -/
def Doc.record : Doc → Rec | .mk r _ => r

/-- The members `_embedded` of a document. -/
def Doc.emb : Doc → List (ℕ × Doc) | .mk _ e => e

open Classical in
/-- The target of `e` in the source record `r`, read with the scope `q` (`none`: the rule refused: closed, denied or errored): the row `r` names,
if it is in the scope and live. -/
noncomputable def targetBy (q : Option Scope) (e : Edge) (r : Rec) : Option Rec :=
  match q with
  | none => none
  | some p => (e.fk r).bind fun t => (e.st t).bind fun x => if p t x ∧ x.live = true then some x else none

/-- The scope a target is read with: one ask of the TARGET's rule, as a get with `includeDeleted` false and no `Old`
or `New` (Go `canGet`). -/
def targetScope (e : Edge) (a : Actor) : Option Scope := scopeOf Guards.all e.conf a (.get false) none none

/-- The target z0 embeds. -/
noncomputable def target (e : Edge) (a : Actor) (r : Rec) : Option Rec := targetBy (targetScope e a) e r

/-- The document of the source record `r` with the edges `es`: `r` and one member per edge whose target is embedded,
each a document with no member. -/
noncomputable def docOf (es : List Edge) (a : Actor) (r : Rec) : Doc :=
  .mk r (es.filterMap fun e => (target e a r).map fun x => (e.name, .mk x []))

/-- The answer of a get with expand. -/
inductive ExpR | found (d : Doc) | notFound | forbidden

/-- A get of `i` with the edges `es`: the lookup of `Policy.get`, the document in place of the record. -/
noncomputable def getX (c : Conf) (a : Actor) (s : St) (incl : Bool) (i : Id) (es : List Edge) : ExpR :=
  match scopeOf Guards.all c a (.get incl) none none with
  | none => .forbidden
  | some p => match view p s i with
    | some r => if r.live = true ∨ incl = true then .found (docOf es a r) else .notFound
    | none => .notFound

/-- A list with the edges `es`: for each id of the list its document, `none` off the list; `none` for a refusal. -/
noncomputable def listX (c : Conf) (a : Actor) (s : St) (incl : Bool) (es : List Edge) : Option (Id → Option Doc) :=
  (scopeOf Guards.all c a (.list incl) none none).map fun p i =>
    (view p s i).bind fun r => if r.live = true ∨ incl = true then some (docOf es a r) else none

/-- The answer with the members `_embedded` removed. -/
def ExpR.strip : ExpR → GetR
  | .found d => .found d.record
  | .notFound => .notFound
  | .forbidden => .forbidden

lemma target_eq_some {e : Edge} {a : Actor} {r x : Rec} :
    target e a r = some x ↔
      ∃ p t, targetScope e a = some p ∧ e.fk r = some t ∧ e.st t = some x ∧ p t x ∧ x.live = true := by
  unfold target targetBy
  rcases hq : targetScope e a with _ | p
  · simp
  rcases hf : e.fk r with _ | t
  · simp
  rcases hs : e.st t with _ | y
  · simp [hs]
  simp only [hs, Option.bind_some]
  split_ifs with h
  · simp only [Option.some.injEq]; constructor
    · rintro rfl; exact ⟨p, t, rfl, rfl, hs, h⟩
    · rintro ⟨_, _, ⟨⟩, ⟨⟩, h1, _⟩; rw [hs] at h1; exact Option.some.inj h1
  · simp only [false_iff]
    rintro ⟨_, _, ⟨⟩, ⟨⟩, h1, h'⟩; rw [hs] at h1; cases h1; exact h h'

lemma mem_emb {es : List Edge} {a : Actor} {r : Rec} {n : ℕ} {d : Doc} :
    (n, d) ∈ (docOf es a r).emb ↔ ∃ e ∈ es, ∃ x, target e a r = some x ∧ e.name = n ∧ Doc.mk x [] = d := by
  simp [docOf, Doc.emb, List.mem_filterMap]

/-- Rule: "every embedded target is a live record that satisfies the target resource's get scope for this actor:
nothing is embedded that a get of the target would refuse (for every rule)". A member `(n, d)` of the document comes
from an edge `e` of the request named `n`; `d` is the row `x` the source record names, with no member; `x` is live,
in the scope the target's rule gives for a get, a get of it by this actor answers it, and it is a row the actor can
get (`seen`, the read of check A). -/
theorem embedded_subset_readable {es : List Edge} {a : Actor} {r : Rec} {n : ℕ} {d : Doc}
    (h : (n, d) ∈ (docOf es a r).emb) :
    ∃ e ∈ es, e.name = n ∧ ∃ t x, e.fk r = some t ∧ d = .mk x [] ∧ e.st t = some x ∧ x.live = true ∧
      (∃ p, targetScope e a = some p ∧ p t x) ∧ Policy.get e.conf a e.st false t = .found x ∧
      seen Guards.all e.conf a e.st t = some x := by
  obtain ⟨e, he, x, hx, hn, rfl⟩ := mem_emb.1 h
  obtain ⟨p, t, hp, hf, hs, hpx, hl⟩ := target_eq_some.1 hx
  have hg : Policy.get e.conf a e.st false t = .found x := by
    simp only [targetScope] at hp; simp [Policy.get, hp, view, hs, hpx, hl]
  refine ⟨e, he, hn, t, x, hf, rfl, hs, hl, ⟨p, hp, hpx⟩, hg, ?_⟩
  exact seen_iff_get.2 (by simpa [hl] using hg)

/-- Rule: "two states of the targets that agree on the records the actor can get give the same documents". If, for
each edge, the rows `f e` and `e.st` agree on the live rows in the target's get scope (nothing to agree on when the
target's rule refuses the get), the documents are equal, and so are the whole answers of a get and of a list. -/
theorem expand_agrees_on_readable {es : List Edge} {a : Actor} (f : Edge → St)
    (h : ∀ e ∈ es, ∀ p, targetScope e a = some p → ∀ t x,
      (e.st t = some x ∧ p t x ∧ x.live = true) ↔ (f e t = some x ∧ p t x ∧ x.live = true)) :
    (∀ r, docOf es a r = docOf (es.map fun e => { e with st := f e }) a r) ∧
    (∀ c s incl i, getX c a s incl i es = getX c a s incl i (es.map fun e => { e with st := f e })) ∧
    (∀ c s incl, listX c a s incl es = listX c a s incl (es.map fun e => { e with st := f e })) := by
  have hd : ∀ r, docOf es a r = docOf (es.map fun e => { e with st := f e }) a r := by
    intro r
    simp only [docOf, List.filterMap_map, Doc.mk.injEq, true_and]
    refine List.filterMap_congr fun e he => ?_
    simp only [Function.comp]
    have : target e a r = target { e with st := f e } a r := by
      apply Option.ext; intro x
      rw [target_eq_some, target_eq_some]
      simp only [targetScope] at h ⊢
      constructor
      · rintro ⟨p, t, hp, hf, hs, hpx, hl⟩; exact ⟨p, t, hp, hf, ((h e he p hp t x).1 ⟨hs, hpx, hl⟩).1, hpx, hl⟩
      · rintro ⟨p, t, hp, hf, hs, hpx, hl⟩; exact ⟨p, t, hp, hf, ((h e he p hp t x).2 ⟨hs, hpx, hl⟩).1, hpx, hl⟩
    rw [this]
  exact ⟨hd, fun c s incl i => by simp only [getX, hd], fun c s incl => by simp only [listX, hd]⟩

/-- Rule: "for a target outside the actor's get scope, a deleted target and an absent target the embedded member is
the same (left out): the answer cannot tell them apart, for every rule". If the row `t` of each target is deleted,
outside the get scope of its rule, or absent (for a refused get every row is outside), then the answers of a get and
of a list with expand are those with the row `t` absent from the TARGET rows (not from the source rows: this matters
for a self-edge). Unlike `invisible_is_absent`, no `WritesSeen` is
needed: a read writes nothing. -/
theorem expand_hides_like_absent {es : List Edge} {a : Actor} {t : Id}
    (h : ∀ e ∈ es, ∀ x, e.st t = some x → x.live = false ∨ ∀ p, targetScope e a = some p → ¬ p t x) :
    let es' := es.map fun e => { e with st := Function.update e.st t none }
    (∀ r, docOf es a r = docOf es' a r) ∧ (∀ c s incl i, getX c a s incl i es = getX c a s incl i es') ∧
    (∀ c s incl, listX c a s incl es = listX c a s incl es') := by
  refine expand_agrees_on_readable _ fun e he p hp u x => ?_
  by_cases hu : u = t
  · subst hu
    simp only [Function.update_self, reduceCtorEq, false_and, iff_false]
    rintro ⟨hs, hpx, hl⟩
    rcases h e he x hs with h1 | h1
    · simp_all
    · exact h1 p hp hpx
  · simp [Function.update_of_ne hu]

open Classical in
/-- Rule: "removing the `_embedded` members from the answer with expand gives exactly the answer without expand", so a
client that ignores `_embedded` sees today's behaviour, and expand cannot make a refused read succeed nor a successful
one fail. For a get, the stripped answer is `Policy.get`'s (found with the same record, NotFound, Forbidden); for a
list, the ids and their records are `Policy.list`'s (a refusal stays a refusal), for every rule and every edges. -/
theorem expand_only_adds {c : Conf} {a : Actor} {s : St} {incl : Bool} {es : List Edge} :
    (∀ i, (getX c a s incl i es).strip = Policy.get c a s incl i) ∧
    (listX c a s incl es).map (fun m i => (m i).map Doc.record) =
      (list c a s incl).map (fun S i => if i ∈ S then s i else none) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold getX Policy.get
    rcases scopeOf Guards.all c a (.get incl) none none with _ | p
    · rfl
    · dsimp only
      rcases view p s i with _ | r
      · rfl
      · dsimp only; split_ifs <;> rfl
  · unfold listX list
    cases scopeOf Guards.all c a (.list incl) none none with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq]
      funext i
      rcases hv : view p s i with _ | r
      · simp [hv]
      · have hs := view_some hv
        by_cases hl : r.live = true ∨ incl = true
        · simp [hv, hl, hs, docOf, Doc.record]
        · simp only [Option.bind_some, hl, ite_false, Option.map_none, Set.mem_ofPred_eq, hv, Option.some.injEq,
            exists_eq_left']

/-- Rule: "the embedded target is not itself expanded (no member `_embedded` inside it): the structure has depth 1
by construction". Every member of a document has no member, whatever the edges, the rules and the rows; so a record
that names itself, or two records that name each other, give one copy each and cannot loop (`expand_cycle_stops`). -/
theorem expand_one_hop {es : List Edge} {a : Actor} {r : Rec} {n : ℕ} {d : Doc} (h : (n, d) ∈ (docOf es a r).emb) :
    d.emb = [] := by
  obtain ⟨_, _, _, _, _, rfl⟩ := mem_emb.1 h; rfl

/-! ## Witnesses and controls -/

/-- The rule of the apps seat: actor `a` gets the records whose first ref is its company `a` (alice `1` in acme `1`,
bob `2` in beta `2`). -/
def polCo : Conf := { pol := some fun a _ _ _ => .scope fun _ r => r.refs.head? = some a }

/-- The orders: order `10` of acme names customer `20` (refs: company, customer). -/
noncomputable def sOrd : St := Function.update empty 10 (some ⟨true, [1, 20]⟩)

/-- The customers before the move (`20` in acme), after it (`20` in beta), and deleted. -/
noncomputable def sCus0 : St := Function.update empty 20 (some ⟨true, [1]⟩)
noncomputable def sCus : St := Function.update empty 20 (some ⟨true, [2]⟩)
noncomputable def sCusDel : St := Function.update empty 20 (some ⟨false, [1]⟩)

/-- The edge `customer` (name `0`) of an order: its second ref, into the customers `st` under `polCo`. -/
def custE (st : St) : Edge := { name := 0, fk := fun r => r.refs[1]?, conf := polCo, st := st }

/-- The order `10`. -/
def ord : Rec := ⟨true, [1, 20]⟩

/-- Rule: "alice reads an order of her company whose customer was moved to another company: the order is 200, the
customer link stays, the embedded member is absent" (apps seat, finding 2). Before the move her document embeds the
customer (non-vacuity of `embedded_subset_readable`); after it the get of the order is found, the record still names
`20` (the link), the document has no member; a get of the customer by alice answers NotFound and by bob the customer:
the record exists, and the document is the one where it is absent (`sCusDel` deleted, `empty` absent give the same). -/
theorem expand_moved_customer :
    getX polCo 1 sOrd false 10 [custE sCus0] = .found (.mk ord [(0, .mk ⟨true, [1]⟩ [])]) ∧
    getX polCo 1 sOrd false 10 [custE sCus] = .found (.mk ord []) ∧
    (custE sCus).fk ord = some 20 ∧
    Policy.get polCo 1 sCus false 20 = .notFound ∧ Policy.get polCo 2 sCus false 20 = .found ⟨true, [2]⟩ ∧
    getX polCo 1 sOrd false 10 [custE sCusDel] = .found (.mk ord []) ∧
    getX polCo 1 sOrd false 10 [custE empty] = .found (.mk ord []) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [getX, Policy.get, docOf, target, targetBy, targetScope, custE, polCo, scopeOf, view, sOrd, sCus0, sCus,
      sCusDel, empty, ord, Guards.all, Function.update]

/-- Self and two cycles: `1` names itself; `1` and `2` name each other (refs `[t]`), under the open rule `pol8`. -/
noncomputable def sSelf : St := Function.update empty 1 (some ⟨true, [1]⟩)
noncomputable def sTwo : St := Function.update (Function.update empty 1 (some ⟨true, [2]⟩)) 2 (some ⟨true, [1]⟩)
def selfE (st : St) : Edge := { name := 0, fk := fun r => r.refs.head?, conf := pol8, st := st }

/-- Rule: "cycles (a record that names itself, a 2-cycle) cannot loop". The source and the target resource are the
same rows: the record `1` that names itself embeds one copy of itself, with no member; in the 2-cycle the document of
`1` embeds `2`, with no member (which would embed `1` again). -/
theorem expand_cycle_stops :
    getX pol8 0 sSelf false 1 [selfE sSelf] = .found (.mk ⟨true, [1]⟩ [(0, .mk ⟨true, [1]⟩ [])]) ∧
    getX pol8 0 sTwo false 1 [selfE sTwo] = .found (.mk ⟨true, [2]⟩ [(0, .mk ⟨true, [1]⟩ [])]) := by
  refine ⟨?_, ?_⟩ <;>
    simp [getX, docOf, target, targetBy, targetScope, selfE, pol8, scopeOf, view, sSelf, sTwo, empty, Guards.all,
      Function.update]

/-- A rule whose get scope is `polCo`'s and whose list scope shows every record. -/
def polGL : Conf := { pol := some fun a op _ _ => match op with
  | .list _ => .scope fun _ _ => True
  | _ => .scope fun _ r => r.refs.head? = some a }

/-- Control: "the target is tested with the SOURCE resource's scope, or with the list scope of a rule that treats get
and list differently, then it embeds a target the actor cannot get". The orders are open (`pol8`); with their scope
the moved customer `20` is embedded for alice, though a get of it answers NotFound; the real model leaves it out. With
the customers under `polGL`, its list scope embeds `20`, its get answers NotFound, the real model leaves it out. -/
theorem expand_with_source_scope :
    targetBy (scopeOf Guards.all pol8 1 (.get false) none none) (custE sCus) ord = some ⟨true, [2]⟩ ∧
    Policy.get polCo 1 sCus false 20 = .notFound ∧ target (custE sCus) 1 ord = none ∧
    targetBy (scopeOf Guards.all polGL 1 (.list false) none none) { custE sCus with conf := polGL } ord =
      some ⟨true, [2]⟩ ∧
    Policy.get polGL 1 sCus false 20 = .notFound ∧ target { custE sCus with conf := polGL } 1 ord = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Policy.get, target, targetBy, targetScope, custE, polCo, polGL, pol8, scopeOf, view, sCus, empty, ord, Guards.all,
      Function.update]

/-- The read with no test at all: the row the source record names. -/
def targetUnchecked (e : Edge) (r : Rec) : Option Rec := (e.fk r).bind e.st

/-- Control: "no test at all, then expand embeds a target of another team". The unchecked read embeds the customer of
beta for alice, and a deleted customer; the real model leaves both out. -/
theorem expand_unchecked :
    targetUnchecked (custE sCus) ord = some ⟨true, [2]⟩ ∧ target (custE sCus) 1 ord = none ∧
    targetUnchecked (custE sCusDel) ord = some ⟨false, [1]⟩ ∧ target (custE sCusDel) 1 ord = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [targetUnchecked, target, targetBy, targetScope, custE, polCo, scopeOf, sCus, sCusDel, empty, ord,
      Guards.all, Function.update]

/-- Non-vacuity of `expand_hides_like_absent`: its hypothesis holds of `t = 20` for the edge into the moved customer
(outside alice's scope), the deleted one and the absent one, and its conclusion is not empty: the documents are equal
to the one without the row, which has no member. -/
example : (∀ st ∈ [sCus, sCusDel, empty], ∀ x, (custE st).st 20 = some x →
      x.live = false ∨ ∀ p, targetScope (custE st) 1 = some p → ¬ p 20 x) ∧
    docOf [custE (Function.update sCus 20 none)] 1 ord = .mk ord [] := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
      simp_all [custE, targetScope, polCo, scopeOf, sCus, sCusDel, empty, Guards.all, Function.update] <;>
      (try subst hx) <;> simp
  · simp [docOf, target, targetBy, targetScope, custE, polCo, scopeOf, empty, ord, Guards.all, Function.update]

end Z0Laws.Expand

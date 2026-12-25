import Mathlib.Tactic
import Z0laws.Cond3

/-!
# Decisions: the permission tables kept as records, versions immutable, the pointer on the parent (story 15.5, round table 98)

Source: `docs/policy-engine-draft.md` §2, §6, §8 of the hub (round table 54 #1, round table 56 #4, #9, A9); round table
98 (`docs/round-table-98/synthesis.md`, fixes F1 to F4; math I1, I2, I4). A table is judged by `Cond3.judge`; permission
tables are `Cond3.perm` (PRIORITY over `[deny, allow]`, default deny).

Model (one model for `decision`/`decision_version` and `flow`/`flow_version`: `versionlife.ParentHook` is shared).
Versions (`St.vers`, by id; resource `Immutable()`): the parent (an Immutable edge), the creator (stamped), the content
(`body`; `tbl` parses it) and `live` (`deleted_at` null). Parents (`St.decs`): the revision `rev` (the ETag, bumped by
every write), the pointer `act` (`active_version_id`, an Immutable edge, the Input of `activate` alone) and an ordinary
field. Parent `0` is the decision of resource `decision`: the table of its version in force (`inForce`) judges
`activate`. The log of accepted activations (`St.log`: parent, the revision the If-Match named, version) is a ghost.
Events, each one SERIALIZABLE transaction (`run`: the serial order; a refused event refuses the trace): `newDec` (create
a parent, a pointer in the body or none: F1's Hook checks it too), `create` (a version of a stored parent, fresh id; not
judged here, so the laws hold for any creator), `write` (every other write of a version: PUT, PATCH, `/batch`, MCP
update, `Tx.Patch`, the Writer, restore; `Resource.Changes` refuses them all), `delete` (a version; refused while a parent
points at it: z0's edge check `referenced`, 409), `patch` (an ordinary field of a parent; a body naming the pointer is 400 `immutable`),
`activate d v e p` (`POST /decisions/{d}/activate {active_version_id: v}`, If-Match `e`: the revision is `e`, `v` is a
live version OF `d` (F1), not null and not the one in force (F3), the catalogue check `cat`, judged by the table in force
for `decision`, action `activate`, on the parent `d` with the request bound into it; one write: rev + 1, pointer `v`).

Laws.
- `immutable_resource_constant` (I1): after any trace, a stored version keeps its parent, creator and content; only
  `live` may change.
- `active_is_section` (I2): after any trace, every pointer names a LIVE version OF ITS OWN parent. `create_pointer_refused`:
  a parent created naming a version is refused (no version of a new parent can exist). `activate_refuses_wrong_version`:
  null, the version in force, another parent's version, a deleted one.
- `one_activation_per_revision` (I4): after any trace, the accepted activations are injective in (parent, If-Match
  revision), each below the parent's revision.
- `activate_judged_by_active`: every accepted `activate` of `v` on `d` was allowed by the table in force for `decision`
  in the state before the step, that version is not `v`, and the answer does not depend on `v`'s content.
- `stale_reference_closes`: `activate` refuses a version naming a field or resource the catalogue lacks; at start, after
  a deploy drops fields or resources, the judgment of a version in force is the one on its own schema, or none.
Non-vacuity: `activate_story` (create, activate, a second version, roll back by activating the old one; each refusal).
Controls: `self_judge_breaks` (judged by the candidate), `write_skew_breaks_section` (`activate ∥ delete V` under snapshot
isolation), `other_parent_breaks` (no same-parent check, F1), `pointer_patch_breaks` (a PATCH writes the pointer, F2),
`if_match_breaks` (no revision check), `writer_changes_breaks` (a path without `Changes`), `missing_as_null_breaks`.

What it does NOT say: who may create or delete a version (not judged here: the laws hold for anyone); approvals (they
are `ApprovalRequest`: four eyes binds the parent's revision and the `authors` stamp, the requester and V's creator,
not D's writers, who only moved the pointer; `activation_binds_snapshot`, `pointer_movers_vote`);
the delete and restore of a parent; `Needs` (`Kinds.no_lockout_at_activate`) and the flow stamps `activated_at` and
`trigger_type` (one write with the pointer); the history (`Audit`); `z0.Do` and the Writer without If-Match (serial, each
judged by the table in force, outside `one_activation_per_revision`).

The world the Go must make true (the Go test list; PostgreSQL acceptance cases of round table 98 in brackets):
1. `decision_versions` and `flow_versions` are `Immutable()`: PATCH, PUT, `/batch` patch, MCP update, `Tx.Patch`, the
   Writer and restore are refused and the row is unchanged [1]; the parent edge is Immutable; ids are never reused (UUID
   v4, soft delete, an erase leaves a tombstone).
2. The pointer is written only by `activate`: a PATCH or PUT naming it is 400 `immutable` [1]; a create naming any
   version is 4xx [2]; activate with another parent's version is 4xx [2]; with null or the version in force, refused
   [3]. `ParentHook` reads V in the transaction and requires `V.<parent>_id = rec.id`, V live; `judge.go`'s parent check
   stays as a second line.
3. activate requires If-Match (REST and MCP); two concurrent activates with one If-Match: exactly one 200 [4].
4. `activate ∥ delete V`: never a pointer to a deleted V [4]. Both reads are SQL in their SERIALIZABLE transaction: the
   activate reads V's row live (`deleted_at`), the delete reads the parents pointing at V through z0's edge checks
   (`referenced`, `unknown_reference`, `z0/docs/schema.md`), never a PostgreSQL FK (a z0 delete is soft: no FK fires);
   delete of the version in force or one a live run names is 409, any other 204 [5].
5. activate is judged by `decision`'s (or `flow`'s) table in force read in its own transaction, never by V's content;
   `Check(V)` (the catalogue) runs at activate.
6. The flow readers read the parent's pointer, never a version's status [6]: a manual start (`internal/flow/start.go`)
   whose `flow_version_id` is not the flow's pointer is 400 `not_active`; a trigger matched only by a version not in
   force makes no run (`flow_driver.go` `matchTriggers`, `trigger_type` copied to `flows` at activate); after V1 is
   activated over V2, only V1 fires and V2's schedule row ends (`flow_schedule.go`, the tag carries flow and version);
   due-instant runs read the pointer (`internal/flow/hooks.go`).
-/

namespace Z0laws.Decisions

open Z0laws.Cond3

/-! ## The catalogue: a table that names only what the schema has judges as on the schema it was written for -/

section Catalogue

variable {F R : Type}

mutual
/-- Every field and resource the expression names is in the catalogue. -/
def exIn (k : F → Bool) (kr : R → Bool) : Ex F R → Bool
  | .lit _ | .null | .inp _ => true
  | .col f | .outer f => k f
  | .ar _ a b => exIn k kr a && exIn k kr b
  | .ag _ r f w => kr r && k f && condIn k kr w
def exsIn (k : F → Bool) (kr : R → Bool) : List (Ex F R) → Bool
  | [] => true
  | e :: es => exIn k kr e && exsIn k kr es
def condIn (k : F → Bool) (kr : R → Bool) : Cond F R → Bool
  | .cmp _ a b => exIn k kr a && exIn k kr b
  | .isNull a | .notNull a | .inL a _ | .notInL a _ => exIn k kr a
  | .isIn a bs | .notIn a bs => exIn k kr a && exsIn k kr bs
  | .has f a | .lacks f a => k f && exIn k kr a
  | .all cs | .any cs => condsIn k kr cs
def condsIn (k : F → Bool) (kr : R → Bool) : List (Cond F R) → Bool
  | [] => true
  | c :: cs => condIn k kr c && condsIn k kr cs
end

def inpIn (k : F → Bool) (kr : R → Bool) : Inp F R → Bool
  | .one e => exIn k kr e
  | .vals r f w => kr r && k f && condIn k kr w
  | .pathE r idf par dl _ _ e => kr r && k idf && k par && dl.all k && exIn k kr e
  | .pathL r idf par dl _ _ _ => kr r && k idf && k par && dl.all k
  | .req f => k f

/-- The kernel's check at `activate` and at start: every input, row, output and `fields` names only what the catalogue
has. -/
def tableIn (k : F → Bool) (kr : R → Bool) (t : Table F R) : Bool :=
  t.inputs.all (inpIn k kr) && t.rows.all fun x => condIn k kr x.when && exIn k kr x.out && x.fields.all k

/-- A record after a deploy that keeps only the fields `k`: a dropped field reads as NULL. -/
def dropR (k : F → Bool) (x : Rec F) : Rec F :=
  ⟨fun f => if k f then x.v f else none, fun f => if k f then x.s f else none⟩

/-- The store after the deploy: a dropped resource has no row. -/
def dropDB (k : F → Bool) (kr : R → Bool) (db : DB F R) : DB F R :=
  fun r => if kr r then (db r).map (dropR k) else []

lemma aggV_drop (k : F → Bool) (g : Ag) (f : F) (hf : k f = true) (l : List (Rec F)) :
    aggV g f (l.map fun y => (dropR k y).v) = aggV g f (l.map Rec.v) := by
  simp [aggV, List.filterMap_map, Function.comp_def, dropR, hf]

variable (k : F → Bool) (kr : R → Bool) (db : DB F R) (o : Rec F)

mutual
theorem evE_drop (env : Env) :
    ∀ (e : Ex F R) (x : Rec F), exIn k kr e = true →
      evE env (dropDB k kr db) (dropR k o) (dropR k x) e = evE env db o x e
  | .lit _, _, _ | .null, _, _ | .inp _, _, _ => rfl
  | .col f, _, h | .outer f, _, h => by simp_all [exIn, evE, dropR]
  | .ar op a b, x, h => by
      simp only [exIn, Bool.and_eq_true] at h
      simp only [evE, evE_drop env a x h.1, evE_drop env b x h.2]
  | .ag g res f w, x, h => by
      simp only [exIn, Bool.and_eq_true] at h
      obtain ⟨⟨hr, hf⟩, hw⟩ := h
      have hc : ∀ y, evC env (dropDB k kr db) (dropR k o) (dropR k y) w = evC env db o y w :=
        fun y => cond_drop env w y hw
      simp only [evE, dropDB, hr, ite_true, List.all_map, Function.comp_def, hc, List.filter_map, List.map_map]
      split
      · exact aggV_drop k g f hf _
      · rfl
theorem evEs_drop (env : Env) :
    ∀ (bs : List (Ex F R)) (x : Rec F), exsIn k kr bs = true →
      evEs env (dropDB k kr db) (dropR k o) (dropR k x) bs = evEs env db o x bs
  | [], _, _ => rfl
  | b :: bs, x, h => by
      simp only [exsIn, Bool.and_eq_true] at h
      simp only [evEs, evE_drop env b x h.1, evEs_drop env bs x h.2]
theorem cond_drop (env : Env) :
    ∀ (c : Cond F R) (x : Rec F), condIn k kr c = true →
      evC env (dropDB k kr db) (dropR k o) (dropR k x) c = evC env db o x c
  | .cmp c a b, x, h => by
      simp only [condIn, Bool.and_eq_true] at h
      simp only [evC, evE_drop env a x h.1, evE_drop env b x h.2]
  | .isNull a, x, h | .notNull a, x, h | .inL a _, x, h | .notInL a _, x, h => by
      simp only [condIn] at h; simp only [evC, evE_drop env a x h]
  | .isIn a bs, x, h | .notIn a bs, x, h => by
      simp only [condIn, Bool.and_eq_true] at h
      simp only [evC, evE_drop env a x h.1, evEs_drop env bs x h.2]
  | .has f a, x, h | .lacks f a, x, h => by
      simp only [condIn, Bool.and_eq_true] at h
      simp only [evC]; rw [evE_drop env a x h.2]; simp [dropR, h.1]
  | .all cs, x, h | .any cs, x, h => by
      simp only [condIn] at h; simp only [evC, condL_drop env cs x h]
theorem condL_drop (env : Env) :
    ∀ (cs : List (Cond F R)) (x : Rec F), condsIn k kr cs = true →
      evL env (dropDB k kr db) (dropR k o) (dropR k x) cs = evL env db o x cs
  | [], _, _ => rfl
  | c :: cs, x, h => by
      simp only [condsIn, Bool.and_eq_true] at h
      simp only [evL, cond_drop env c x h.1, condL_drop env cs x h.2]
end

lemma walk_drop (l : List (Rec F)) (dl : Option F) (hd : dl.all k = true) :
    walk (l.map (dropR k)) dl = (walk l dl).map (dropR k) := by
  cases dl with
  | none => rfl
  | some d =>
    simp only [Option.all_some] at hd
    simp [walk, List.filter_map, Function.comp_def, dropR, hd]

lemma edges_drop (l : List (Rec F)) (idf par : F) (hi : k idf = true) (hp : k par = true) :
    edges (l.map (dropR k)) idf par = edges l idf par := by
  simp [edges, List.filterMap_map, Function.comp_def, dropR, hi, hp]

theorem evIn_drop (env : Env) (i : Inp F R) (h : inpIn k kr i = true) :
    evIn (dropDB k kr db) (dropR k o) env i = evIn db o env i := by
  cases i with
  | one e => simp only [inpIn] at h; simp only [evIn, evE_drop k kr db o env e o h]
  | vals res f w =>
    simp only [inpIn, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hf⟩, hw⟩ := h
    have hc : ∀ y, evC env (dropDB k kr db) (dropR k o) (dropR k y) w = evC env db o y w :=
      fun y => cond_drop k kr db o env w y hw
    simp only [evIn, dropDB, hr, ite_true, List.all_map, Function.comp_def, hc, List.filter_map,
      List.filterMap_map]
    simp [dropR, hf]
  | pathE res idf par dl dn K e =>
    simp only [inpIn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hr, hi⟩, hp⟩, hd⟩, he⟩ := h
    simp only [evIn, pathEdges, dropDB, hr, ite_true, walk_drop k _ dl hd, edges_drop k _ idf par hi hp,
      evE_drop k kr db o env e o he]
  | pathL res idf par dl dn K j =>
    simp only [inpIn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hr, hi⟩, hp⟩, hd⟩ := h
    simp only [evIn, pathEdges, dropDB, hr, ite_true, walk_drop k _ dl hd, edges_drop k _ idf par hi hp]
  | req f => simp only [inpIn] at h; simp [evIn, dropR, h]

theorem evIns_drop : ∀ (ins : List (Inp F R)) (env : Env), ins.all (inpIn k kr) = true →
    evIns (dropDB k kr db) (dropR k o) ins env = evIns db o ins env
  | [], _, _ => rfl
  | i :: is, env, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [evIns, evIn_drop k kr db o env i h.1, evIns_drop is _ h.2]

/-- The judge at start: an active version that names what the catalogue lacks closes its resource (no result). -/
def startJudge (t : Table F R) (db : DB F R) (r : Rec F) : Option (ℚ × List F) :=
  if tableIn k kr t then judge t db r else none

/-- **start_after_drop.** After a deploy that keeps the fields `k` and the resources `kr`, the judge at start gives
the judgment on the schema the table was written for, or no result. -/
theorem start_after_drop (t : Table F R) (r : Rec F) :
    startJudge k kr t (dropDB k kr db) (dropR k r) = if tableIn k kr t then judge t db r else none := by
  unfold startJudge
  split
  · rename_i ht
    simp only [tableIn, Bool.and_eq_true, List.all_eq_true] at ht
    unfold judge evRows
    rw [evIns_drop k kr db r t.inputs [] (List.all_eq_true.2 ht.1)]
    congr 1
    apply List.map_congr_left
    intro x hx
    have := ht.2 x hx
    rw [cond_drop k kr db r _ x.when r this.1.1, evE_drop k kr db r _ x.out r this.1.2]
  · rfl

end Catalogue

/-! ## The engine: immutable versions, the pointer on the parent (round table 98) -/

/-- Fields: of a version row (`id`, `dec`, `cby`) and of the parent decided (`id`, `rev`), the input `ver` (the version
named) and the bound request (`act`, `actor`). -/
inductive DF | id | dec | cby | rev | ver | act | actor
  deriving DecidableEq
inductive DR | versions
  deriving DecidableEq

abbrev Actor := ℕ
abbrev VId := ℕ
/-- A content: the table JSON; `tbl c` is its parsed table. -/
abbrev C := ℕ

/-- A version: its parent (an Immutable edge), its creator (stamped), its content, live (`deleted_at` null). -/
structure Ver where
  dec : ℕ
  creator : Actor
  body : C
  live : Bool

/-- A parent: its revision (the ETag), its pointer `active_version_id`, an ordinary field. -/
structure Dec where
  rev : ℕ
  act : Option VId
  title : ℕ

/-- An accepted activation (a ghost): the parent, the revision its If-Match named, the version. -/
structure Acted where
  d : ℕ
  rev : ℕ
  v : VId
  deriving DecidableEq

structure St where
  vers : VId → Option Ver
  decs : ℕ → Option Dec
  /-- The ids of the stored versions and parents (the rows: a function cannot be listed). -/
  ids : List VId
  dids : List ℕ
  log : List Acted

inductive Act
  | newDec (d : ℕ) (ptr : Option VId)
  | create (v : VId) (d : ℕ) (p : Actor) (c : C)
  | write (v : VId) (c : C)
  | delete (v : VId)
  | patch (d : ℕ) (t : ℕ) (ptr : Option VId)
  | activate (d : ℕ) (ov : Option VId) (e : ℕ) (p : Actor)

def actActivate : ℚ := 2

/-- A live version as a row of resource `versions` (its content is no field). -/
def verRec (j : VId) (y : Ver) : Rec DF :=
  ⟨fun | .id => some (j : ℚ) | .dec => some (y.dec : ℚ) | .cby => some (y.creator : ℚ) | _ => none, fun _ => none⟩

def vrows (s : St) : List (Rec DF) :=
  s.ids.filterMap fun j => (s.vers j).bind fun y => if y.live then some (verRec j y) else none

def dbOf (s : St) : DB DF DR := fun _ => vrows s

/-- The parent `d` as the record decided, with the input and the request bound into it. -/
def recOf (d : ℕ) (D : Dec) (v : VId) (p : Actor) : Rec DF :=
  ⟨fun | .id => some (d : ℚ) | .rev => some (D.rev : ℚ) | .ver => some (v : ℚ) | .act => some actActivate
       | .actor => some (p : ℚ) | _ => none, fun _ => none⟩

def allows (t : Table DF DR) (s : St) (d : ℕ) (D : Dec) (v : VId) (p : Actor) : Bool :=
  decide ((judge t (dbOf s) (recOf d D v p)).map Prod.fst = some allow)

def upd {α : Type} (f : ℕ → α) (i : ℕ) (a : α) : ℕ → α := fun j => if j = i then a else f j

/-- The version in force of parent `0`, the decision of resource `decision`. -/
def inForce (s : St) : Option Ver := ((s.decs 0).bind Dec.act).bind s.vers

/-- The choices the controls vary. -/
structure Eng where
  selfJudge : Bool
  immut : Bool
  sameParent : Bool
  ifMatch : Bool
  ptrPatch : Bool

def z0 : Eng := ⟨false, true, true, true, false⟩

def step (g : Eng) (tbl : C → Table DF DR) (cat : Table DF DR → Bool) (s : St) : Act → Option St
  | .newDec d ptr => match s.decs d with
    | some _ => none
    | none =>
      if (ptr.all fun v => !g.sameParent || (s.vers v).any fun y => y.dec == d && y.live) then
        some { s with decs := upd s.decs d (some ⟨0, ptr, 0⟩), dids := d :: s.dids }
      else none
  | .create v d p c => match s.vers v, s.decs d with
    | none, some _ => some { s with vers := upd s.vers v (some ⟨d, p, c, true⟩), ids := v :: s.ids }
    | _, _ => none
  | .write v c => match s.vers v with
    | some y => if g.immut then none else some { s with vers := upd s.vers v (some { y with body := c }) }
    | none => none
  | .delete v => match s.vers v with
    | some y =>
      if y.live && s.dids.all (fun d => (s.decs d).all fun D => D.act != some v) then
        some { s with vers := upd s.vers v (some { y with live := false }) }
      else none
    | none => none
  | .patch d t ptr => match s.decs d with
    | some D =>
      if ptr.isNone then some { s with decs := upd s.decs d (some { D with rev := D.rev + 1, title := t }) }
      else if g.ptrPatch then
        some { s with decs := upd s.decs d (some { D with rev := D.rev + 1, title := t, act := ptr }) }
      else none
    | none => none
  | .activate d ov e p => match s.decs d, ov with
    | some D, some v => match s.vers v, inForce s with
      | some x, some j =>
        if (!g.ifMatch || D.rev == e) && x.live && (!g.sameParent || x.dec == d) && D.act != some v &&
            cat (tbl x.body) && allows (if g.selfJudge then tbl x.body else tbl j.body) s d D v p then
          some { s with decs := upd s.decs d (some { D with rev := D.rev + 1, act := some v }),
                        log := s.log ++ [⟨d, e, v⟩] }
        else none
      | _, _ => none
    | _, _ => none

def run (g : Eng) (tbl : C → Table DF DR) (cat : Table DF DR → Bool) : St → List Act → Option St
  | s, [] => some s
  | s, e :: es => match step g tbl cat s e with
    | none => none
    | some s' => run g tbl cat s' es

lemma allK_some2 (a b : Bool) : allK [some a, some b] = some (a && b) := by cases a <;> cases b <;> rfl
lemma allK_some3 (a b c : Bool) : allK [some a, some b, some c] = some (a && b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma upd_same {α : Type} (f : ℕ → α) (i : ℕ) (a : α) : upd f i a i = a := by simp [upd]
lemma upd_other {α : Type} (f : ℕ → α) (i j : ℕ) (a : α) (h : j ≠ i) : upd f i a j = f j := by simp [upd, h]

/-! ## The steps of z0's engine -/

variable {tbl : C → Table DF DR} {cat : Table DF DR → Bool} {s s' : St}

lemma z0_newDec {d : ℕ} {ptr : Option VId} (h : step z0 tbl cat s (.newDec d ptr) = some s') :
    s.decs d = none ∧ (ptr.all fun v => (s.vers v).any fun y => y.dec == d && y.live) = true ∧
      s' = { s with decs := upd s.decs d (some ⟨0, ptr, 0⟩), dids := d :: s.dids } := by
  simp only [step] at h
  rcases hD : s.decs d with _ | D <;> simp only [hD, reduceCtorEq] at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, by simpa [z0] using hc, rfl⟩
  · cases h

lemma z0_create {v d p c} (h : step z0 tbl cat s (.create v d p c) = some s') :
    s.vers v = none ∧ (∃ D, s.decs d = some D) ∧
      s' = { s with vers := upd s.vers v (some ⟨d, p, c, true⟩), ids := v :: s.ids } := by
  simp only [step] at h
  rcases hv : s.vers v with _ | y <;> rcases hD : s.decs d with _ | D <;> simp only [hv, hD, reduceCtorEq] at h
  cases h; exact ⟨rfl, ⟨D, rfl⟩, rfl⟩

lemma z0_write {v c} : step z0 tbl cat s (.write v c) = none := by
  simp only [step]
  rcases s.vers v with _ | y <;> rfl

lemma z0_delete {v} (h : step z0 tbl cat s (.delete v) = some s') :
    ∃ y, s.vers v = some y ∧ y.live = true ∧
      (s.dids.all fun d => (s.decs d).all fun D => D.act != some v) = true ∧
      s' = { s with vers := upd s.vers v (some { y with live := false }) } := by
  simp only [step] at h
  rcases hv : s.vers v with _ | y <;> simp only [hv, reduceCtorEq] at h
  split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true] at hc; exact ⟨y, rfl, hc.1, hc.2, rfl⟩
  · cases h

lemma z0_patch {d t ptr} (h : step z0 tbl cat s (.patch d t ptr) = some s') :
    ptr = none ∧ ∃ D, s.decs d = some D ∧
      s' = { s with decs := upd s.decs d (some { D with rev := D.rev + 1, title := t }) } := by
  simp only [step] at h
  rcases hD : s.decs d with _ | D <;> simp only [hD, reduceCtorEq] at h
  rcases ptr with _ | w
  · simp only [Option.isNone_none, ite_true, Option.some.injEq] at h; exact ⟨rfl, D, rfl, h.symm⟩
  · simp [z0] at h

lemma z0_activate {d ov e p} (h : step z0 tbl cat s (.activate d ov e p) = some s') :
    ∃ D v x j, s.decs d = some D ∧ ov = some v ∧ s.vers v = some x ∧ inForce s = some j ∧ D.rev = e ∧
      x.live = true ∧ x.dec = d ∧ D.act ≠ some v ∧ cat (tbl x.body) = true ∧
      allows (tbl j.body) s d D v p = true ∧
      s' = { s with decs := upd s.decs d (some { D with rev := D.rev + 1, act := some v }),
                    log := s.log ++ [⟨d, e, v⟩] } := by
  simp only [step] at h
  rcases hD : s.decs d with _ | D <;> rcases ov with _ | v <;> simp only [hD, reduceCtorEq] at h
  rcases hx : s.vers v with _ | x <;> rcases hj : inForce s with _ | j <;> simp only [hx, hj, reduceCtorEq] at h
  simp only [z0, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    exact ⟨D, v, x, j, by first | rfl | assumption, rfl, by first | rfl | assumption, by first | rfl | assumption, h1, h2, h3, h4, h5, h6, rfl⟩
  · cases h

/-! ## The invariant -/

/-- What every reachable state keeps: every pointer names a live version of its own parent (a section); every version's
parent is stored; every parent is listed; every accepted activation is below its parent's revision, and no two share
(parent, revision). -/
structure Inv (s : St) : Prop where
  sec : ∀ d D a, s.decs d = some D → D.act = some a → ∃ y, s.vers a = some y ∧ y.dec = d ∧ y.live = true
  par : ∀ v y, s.vers v = some y → ∃ D, s.decs y.dec = some D
  dids : ∀ d D, s.decs d = some D → d ∈ s.dids
  logrev : ∀ e ∈ s.log, ∃ D, s.decs e.d = some D ∧ e.rev < D.rev
  lognd : (s.log.map fun e => (e.d, e.rev)).Nodup

theorem inv_step (hi : Inv s) (e : Act) (h : step z0 tbl cat s e = some s') : Inv s' := by
  cases e with
  | newDec d ptr =>
    obtain ⟨hD, hc, rfl⟩ := z0_newDec h
    refine ⟨fun d' D' a h1 h2 => ?_, fun v y hy => ?_, fun d' D' h1 => ?_, fun x hx => ?_, hi.lognd⟩
    · by_cases hd : d' = d
      · subst hd
        simp only [upd_same, Option.some.injEq] at h1; subst h1
        simp only at h2; subst h2
        rcases hy : s.vers a with _ | y
        · simp [hy] at hc
        · simp [hy] at hc; exact ⟨y, rfl, hc.1, hc.2⟩
      · simp only [upd_other _ _ _ _ hd] at h1; exact hi.sec d' D' a h1 h2
    · obtain ⟨D, hD'⟩ := hi.par v y hy
      by_cases hd : y.dec = d
      · rw [hd, hD] at hD'; cases hD'
      · exact ⟨D, by simp only [upd_other _ _ _ _ hd]; exact hD'⟩
    · by_cases hd : d' = d
      · subst hd; exact List.mem_cons_self
      · simp only [upd_other _ _ _ _ hd] at h1
        exact List.mem_cons_of_mem _ (hi.dids d' D' h1)
    · obtain ⟨D, h1, h2⟩ := hi.logrev x hx
      have hxd : x.d ≠ d := fun e => by rw [e, hD] at h1; cases h1
      exact ⟨D, by simp only [upd_other _ _ _ _ hxd]; exact h1, h2⟩
  | create v d p c =>
    obtain ⟨hv, ⟨D0, hD0⟩, rfl⟩ := z0_create h
    refine ⟨fun d' D' a h1 h2 => ?_, fun v' y hy => ?_, hi.dids, hi.logrev, hi.lognd⟩
    · obtain ⟨y, hy, h3, h4⟩ := hi.sec d' D' a h1 h2
      have hav : a ≠ v := fun e => by rw [e, hv] at hy; cases hy
      exact ⟨y, by simp only [upd_other _ _ _ _ hav]; exact hy, h3, h4⟩
    · by_cases hv' : v' = v
      · subst hv'
        simp only [upd_same, Option.some.injEq] at hy; subst hy; exact ⟨D0, hD0⟩
      · simp only [upd_other _ _ _ _ hv'] at hy; exact hi.par v' y hy
  | write v c => rw [z0_write] at h; cases h
  | delete v =>
    obtain ⟨y, hy, -, hall, rfl⟩ := z0_delete h
    refine ⟨fun d' D' a h1 h2 => ?_, fun v' y' hy' => ?_, hi.dids, hi.logrev, hi.lognd⟩
    · have h1' : s.decs d' = some D' := h1
      obtain ⟨y2, hy2, h3, h4⟩ := hi.sec d' D' a h1' h2
      have hav : a ≠ v := by
        rintro rfl
        have := List.all_eq_true.1 hall d' (hi.dids d' D' h1')
        simp [h1', h2] at this
      exact ⟨y2, by simp only [upd_other _ _ _ _ hav]; exact hy2, h3, h4⟩
    · by_cases hv' : v' = v
      · subst hv'
        simp only [upd_same, Option.some.injEq] at hy'; subst hy'; exact hi.par _ y hy
      · simp only [upd_other _ _ _ _ hv'] at hy'; exact hi.par v' y' hy'
  | patch d t ptr =>
    obtain ⟨-, D, hD, rfl⟩ := z0_patch h
    refine ⟨fun d' D' a h1 h2 => ?_, fun v y hy => ?_, fun d' D' h1 => ?_, fun x hx => ?_, hi.lognd⟩
    · by_cases hd : d' = d
      · subst hd
        simp only [upd_same, Option.some.injEq] at h1; subst h1; exact hi.sec d' D a hD h2
      · simp only [upd_other _ _ _ _ hd] at h1; exact hi.sec d' D' a h1 h2
    · obtain ⟨D1, h1⟩ := hi.par v y hy
      by_cases hd : y.dec = d
      · exact ⟨{ D with rev := D.rev + 1, title := t }, by simp only [hd, upd_same]⟩
      · exact ⟨D1, by simp only [upd_other _ _ _ _ hd]; exact h1⟩
    · by_cases hd : d' = d
      · subst hd; exact hi.dids d' D hD
      · simp only [upd_other _ _ _ _ hd] at h1; exact hi.dids d' D' h1
    · obtain ⟨D1, h1, h2⟩ := hi.logrev x hx
      by_cases hd : x.d = d
      · rw [hd, hD] at h1; cases h1
        exact ⟨{ D with rev := D.rev + 1, title := t }, by simp only [hd, upd_same],
          by change x.rev < D.rev + 1; omega⟩
      · exact ⟨D1, by simp only [upd_other _ _ _ _ hd]; exact h1, h2⟩
  | activate d ov e p =>
    obtain ⟨D, v, x, j, hD, rfl, hx, -, he, hl, hd, -, -, -, rfl⟩ := z0_activate h
    refine ⟨fun d' D' a h1 h2 => ?_, fun v' y hy => ?_, fun d' D' h1 => ?_, fun z hz => ?_, ?_⟩
    · by_cases hdd : d' = d
      · subst hdd
        simp only [upd_same, Option.some.injEq] at h1; subst h1
        simp only [Option.some.injEq] at h2; subst h2; exact ⟨x, hx, hd, hl⟩
      · simp only [upd_other _ _ _ _ hdd] at h1; exact hi.sec d' D' a h1 h2
    · obtain ⟨D1, h1⟩ := hi.par v' y hy
      by_cases hdd : y.dec = d
      · exact ⟨{ D with rev := D.rev + 1, act := some v }, by simp only [hdd, upd_same]⟩
      · exact ⟨D1, by simp only [upd_other _ _ _ _ hdd]; exact h1⟩
    · by_cases hdd : d' = d
      · subst hdd; exact hi.dids d' D hD
      · simp only [upd_other _ _ _ _ hdd] at h1; exact hi.dids d' D' h1
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨D1, h1, h2⟩ := hi.logrev z hz
        by_cases hdd : z.d = d
        · rw [hdd, hD] at h1; cases h1
          exact ⟨{ D with rev := D.rev + 1, act := some v }, by simp only [hdd, upd_same],
            by change z.rev < D.rev + 1; omega⟩
        · exact ⟨D1, by simp only [upd_other _ _ _ _ hdd]; exact h1, h2⟩
      · rw [List.mem_singleton] at hz; subst hz
        exact ⟨{ D with rev := D.rev + 1, act := some v }, by simp only [upd_same],
          by change e < D.rev + 1; omega⟩
    · dsimp only
      rw [List.map_append]
      refine List.Nodup.append hi.lognd (List.nodup_singleton _) ?_
      intro q hq hq'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'; subst hq'
      obtain ⟨z, hz, hze⟩ := List.mem_map.1 hq
      obtain ⟨D1, h1, h2⟩ := hi.logrev z hz
      simp only [Prod.mk.injEq] at hze
      rw [hze.1, hD] at h1; cases h1; omega

theorem inv_run : ∀ (es : List Act) (s s' : St), Inv s → run z0 tbl cat s es = some s' → Inv s'
  | [], s, s', hi, h => by simp only [run, Option.some.injEq] at h; subst h; exact hi
  | e :: es, s, s', hi, h => by
    simp only [run] at h
    cases hs : step z0 tbl cat s e with
    | none => simp [hs] at h
    | some s1 => simp only [hs] at h; exact inv_run es s1 s' (inv_step hi e hs) h

/-! ## Law I1: a version never changes (`immutable_resource_constant`) -/

/-- Every stored version is still stored, with the same parent, creator and content. Only `body` has a control
(`writer_changes_breaks`): `dec` and `creator` are constant by the model's structure, since no event of any engine,
the weak one included, writes them. -/
def Same (s s' : St) : Prop :=
  ∀ v y, s.vers v = some y → ∃ y', s'.vers v = some y' ∧ y'.dec = y.dec ∧ y'.creator = y.creator ∧ y'.body = y.body

theorem same_step (e : Act) (h : step z0 tbl cat s e = some s') : Same s s' := by
  intro v y hy
  cases e with
  | newDec d ptr => obtain ⟨-, -, rfl⟩ := z0_newDec h; exact ⟨y, hy, rfl, rfl, rfl⟩
  | create w d p c =>
    obtain ⟨hw, -, rfl⟩ := z0_create h
    have hvw : v ≠ w := fun e => by rw [e, hw] at hy; cases hy
    exact ⟨y, by simp only [upd_other _ _ _ _ hvw]; exact hy, rfl, rfl, rfl⟩
  | write w c => rw [z0_write] at h; cases h
  | delete w =>
    obtain ⟨y0, hy0, -, -, rfl⟩ := z0_delete h
    by_cases hvw : v = w
    · subst hvw
      have hyy : y0 = y := Option.some.inj (hy0.symm.trans hy)
      subst hyy
      exact ⟨{ y0 with live := false }, by simp only [upd_same], rfl, rfl, rfl⟩
    · exact ⟨y, by simp only [upd_other _ _ _ _ hvw]; exact hy, rfl, rfl, rfl⟩
  | patch d t ptr => obtain ⟨-, D, -, rfl⟩ := z0_patch h; exact ⟨y, hy, rfl, rfl, rfl⟩
  | activate d ov e p =>
    obtain ⟨D, w, x, j, -, -, -, -, -, -, -, -, -, -, rfl⟩ := z0_activate h; exact ⟨y, hy, rfl, rfl, rfl⟩

/-- Rule (I1): "a record of an `Immutable()` resource never changes after its create; only `deleted_at` may": after any
trace of z0's engine (every write path: PUT, PATCH, `/batch`, MCP, `Tx.Patch`, the Writer, restore, activate of the
parent, a delete), every version stored before is stored, with the same parent, creator and content. -/
theorem immutable_resource_constant : ∀ (es : List Act) (s s' : St), run z0 tbl cat s es = some s' → Same s s'
  | [], s, s', h => by
    simp only [run, Option.some.injEq] at h; subst h; exact fun v y hy => ⟨y, hy, rfl, rfl, rfl⟩
  | e :: es, s, s', h => by
    simp only [run] at h
    cases hs : step z0 tbl cat s e with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      intro v y hy
      obtain ⟨y1, h1, a1, b1, c1⟩ := same_step e hs v y hy
      obtain ⟨y2, h2, a2, b2, c2⟩ := immutable_resource_constant es s1 s' h v y1 h1
      exact ⟨y2, h2, a2.trans a1, b2.trans b1, c2.trans c1⟩

/-! ## Law I2: the pointer is a section (`active_is_section`) -/

/-- Rule (I2, F1): "the pointer names only a live version of its own parent": after any trace from a state that keeps
`Inv` (`seed_inv`), every parent's pointer names a stored, live version whose parent is that parent. -/
theorem active_is_section {s0 s : St} (h0 : Inv s0) (es : List Act) (hr : run z0 tbl cat s0 es = some s) :
    ∀ d D a, s.decs d = some D → D.act = some a → ∃ y, s.vers a = some y ∧ y.dec = d ∧ y.live = true :=
  (inv_run es s0 s h0 hr).sec

/-- Rule (F1): "a create naming a version is refused": no version of a parent not yet stored exists, so the Hook's
same-parent check refuses any pointer at create. -/
theorem create_pointer_refused (hi : Inv s) {d v : ℕ} (hd : s.decs d = none) :
    step z0 tbl cat s (.newDec d (some v)) = none := by
  cases h : step z0 tbl cat s (.newDec d (some v)) with
  | none => rfl
  | some s' =>
    obtain ⟨-, hc, -⟩ := z0_newDec h
    rcases hy : s.vers v with _ | y
    · simp [hy] at hc
    · simp [hy] at hc
      obtain ⟨D, hD⟩ := hi.par v y hy
      rw [hc.1, hd] at hD; cases hD

/-- Rule (F1, F3): activate refuses null, the version in force, a version of another parent, and a deleted one. -/
theorem activate_refuses_wrong_version {d e p : ℕ} :
    step z0 tbl cat s (.activate d none e p) = none ∧
    (∀ D v, s.decs d = some D → D.act = some v → step z0 tbl cat s (.activate d (some v) e p) = none) ∧
    (∀ v x, s.vers v = some x → (x.dec ≠ d ∨ x.live = false) →
      step z0 tbl cat s (.activate d (some v) e p) = none) := by
  refine ⟨?_, fun D v hD ha => ?_, fun v x hx hb => ?_⟩
  · cases h : step z0 tbl cat s (.activate d none e p) with
    | none => rfl
    | some s' => obtain ⟨_, _, _, _, _, hv, _⟩ := z0_activate h; cases hv
  · cases h : step z0 tbl cat s (.activate d (some v) e p) with
    | none => rfl
    | some s' =>
      obtain ⟨D', v', _, _, hD', hv, -, -, -, -, -, hna, -⟩ := z0_activate h
      cases hv; rw [hD] at hD'; cases hD'; exact absurd ha hna
  · cases h : step z0 tbl cat s (.activate d (some v) e p) with
    | none => rfl
    | some s' =>
      obtain ⟨_, v', x', _, -, hv, hx', -, -, hl, hd, -⟩ := z0_activate h
      cases hv; rw [hx] at hx'; cases hx'
      rcases hb with hb | hb
      · exact absurd hd hb
      · rw [hb] at hl; cases hl

/-- Rule (F4 of the delete): "the version in force is not deleted (z0's edge check `referenced`, 409)". -/
theorem delete_in_force_refused (hi : Inv s) {d : ℕ} {D : Dec} {v : VId} (hD : s.decs d = some D)
    (ha : D.act = some v) : step z0 tbl cat s (.delete v) = none := by
  cases h : step z0 tbl cat s (.delete v) with
  | none => rfl
  | some s' =>
    obtain ⟨-, -, -, hall, -⟩ := z0_delete h
    have := List.all_eq_true.1 hall d (hi.dids d D hD)
    simp [hD, ha] at this

/-! ## Law I4: one activation per revision -/

/-- Rule (I4): "two activates on one expected revision do not both succeed": after any trace from a state that keeps
`Inv`, the accepted activations are injective in (parent, If-Match revision), and each named a revision below the
parent's present one. Each accepted activate requires the parent's revision to equal its If-Match and raises it;
SERIALIZABLE gives the serial order (`run`); `if_match_breaks` is the control. -/
theorem one_activation_per_revision {s0 s : St} (h0 : Inv s0) (es : List Act) (hr : run z0 tbl cat s0 es = some s) :
    (s.log.map fun e => (e.d, e.rev)).Nodup ∧ ∀ e ∈ s.log, ∃ D, s.decs e.d = some D ∧ e.rev < D.rev :=
  ⟨(inv_run es s0 s h0 hr).lognd, (inv_run es s0 s h0 hr).logrev⟩

/-! ## Law: `activate` is judged by the table in force, never by the candidate (round table 56 #9) -/

/-- A version's content is no row field: replacing it leaves the rows as they were. -/
lemma dbOf_body (s : St) (v : VId) (x : Ver) (hx : s.vers v = some x) (c : C) :
    dbOf { s with vers := upd s.vers v (some { x with body := c }) } = dbOf s := by
  funext r
  show vrows _ = vrows s
  unfold vrows
  apply List.filterMap_congr
  intro j _
  by_cases hj : j = v
  · subst hj; simp [upd_same, hx, verRec]
  · simp [upd_other _ _ _ _ hj]

/-- Rule: "every accepted `activate` of version v on parent d was allowed by the table in force for `decision` in the
state before the step, v is not that version, and v's content does not change the answer" (any content that passes the
catalogue is activated too). -/
theorem activate_judged_by_active (hi : Inv s) {d : ℕ} {v : VId} {e : ℕ} {p : Actor}
    (h : step z0 tbl cat s (.activate d (some v) e p) = some s') :
    ∃ M a j D x, s.decs 0 = some M ∧ M.act = some a ∧ s.vers a = some j ∧ s.decs d = some D ∧
      s.vers v = some x ∧ a ≠ v ∧ allows (tbl j.body) s d D v p = true ∧
      ∀ c, cat (tbl c) = true →
        step z0 tbl cat { s with vers := upd s.vers v (some { x with body := c }) } (.activate d (some v) e p) ≠ none := by
  obtain ⟨D, v', x, j, hD, hv, hx, hj, he, hl, hd, hna, -, hal, -⟩ := z0_activate h
  cases hv
  obtain ⟨a, hMa, hja⟩ := Option.bind_eq_some_iff.1 hj
  obtain ⟨M, hM, ha⟩ := Option.bind_eq_some_iff.1 hMa
  have hav : a ≠ v := by
    rintro rfl
    by_cases hd0 : d = 0
    · subst hd0; rw [hD] at hM; cases hM; exact hna ha
    · obtain ⟨y, hy, hy0, -⟩ := hi.sec 0 M a hM ha
      rw [hx] at hy; cases hy; exact hd0 (hd.symm.trans hy0)
  refine ⟨M, a, j, D, x, hM, ha, hja, hD, hx, hav, hal, fun c hc => ?_⟩
  have hal' : allows (tbl j.body) { s with vers := upd s.vers v (some { x with body := c }) } d D v p = true := by
    unfold allows; rw [dbOf_body s v x hx c]; exact hal
  have hj' : inForce { s with vers := upd s.vers v (some { x with body := c }) } = some j := by
    simp only [inForce, hM, ha, Option.bind_some, upd_other _ _ _ _ hav]; exact hja
  have hb : (D.act != some v) = true := by simpa using hna
  have hdd : (x.dec == d) = true := by simpa using hd
  have hee : (D.rev == e) = true := by simpa using he
  simp only [step, hD]
  rw [hj']
  simp only [upd_same, z0, Bool.false_eq_true, ↓reduceIte]
  rw [hal']
  simp [upd_same, hee, hl, hdd, hb, hc]

/-! ## Law: a stale reference closes (round table 56 #4, A9) -/

/-- Rule: "a version naming a field or resource the catalogue lacks is refused at `activate`; at start such a version
in force closes its resource": the engine refuses the `activate` of a table the catalogue check fails, whatever the
judge; and after a deploy that keeps only the fields `k` and the resources `kr` (a dropped field reads as NULL, a
dropped resource has no row), the judgment at start of a table is its judgment on the schema it was written for, or
no result. Never a third answer: a dropped field never reads as a value the author did not write. -/
theorem stale_reference_closes :
    (∀ (g : Eng) (tbl : C → Table DF DR) (k : DF → Bool) (kr : DR → Bool) (s : St) (d : ℕ) (v : VId) (e : ℕ)
      (p : Actor) (x : Ver), s.vers v = some x → tableIn k kr (tbl x.body) = false →
        step g tbl (tableIn k kr) s (.activate d (some v) e p) = none) ∧
    (∀ {F R : Type} (k : F → Bool) (kr : R → Bool) (t : Table F R) (db : DB F R) (r : Rec F),
      startJudge k kr t (dropDB k kr db) (dropR k r) = if tableIn k kr t then judge t db r else none) := by
  refine ⟨fun g tbl k kr s d v e p x hx hf => ?_, fun k kr t db r => start_after_drop k kr db t r⟩
  simp only [step]
  rcases s.decs d with _ | D
  · rfl
  · simp only [hx]
    rcases inForce s with _ | j
    · rfl
    · simp [hf]

/-! ## Witnesses (Alice 1, Bob 2, Carol 3; Alice and Carol are the owners) and controls -/

/-- An allow row: the owners may activate. -/
def owners : Cond DF DR := .all [.isIn (.col .actor) [.lit 1, .lit 3], .cmp .eq (.col .act) (.lit actActivate)]

/-- The witness table of `decision` (not the shipped seed): the owners activate. -/
def ownersT : Table DF DR := perm [] [(true, owners)]

/-- A table that allows everything. -/
def allowAll : Table DF DR := perm [] [(true, .all [])]

/-- Content 9 is `allowAll`; every other content is `ownersT`. -/
def tblS (c : C) : Table DF DR := if c = 9 then allowAll else ownersT

def anyCat (_ : Table DF DR) : Bool := true

/-- Parent 0 (`decision`), revision 1, version 0 (content 0, `ownersT`) in force. -/
def seed : St :=
  ⟨fun j => if j = 0 then some ⟨0, 0, 0, true⟩ else none, fun d => if d = 0 then some ⟨1, some 0, 0⟩ else none,
    [0], [0], []⟩

theorem seed_inv : Inv seed := by
  refine ⟨fun d D a h1 h2 => ?_, fun v y hy => ?_, fun d D h1 => ?_, by simp [seed], by simp [seed]⟩
  · simp only [seed] at h1; split at h1
    · rename_i hd; subst hd; cases h1; simp only [Option.some.injEq] at h2; subst h2; exact ⟨_, rfl, rfl, rfl⟩
    · cases h1
  · simp only [seed] at hy; split at hy
    · cases hy; exact ⟨_, rfl⟩
    · cases hy
  · simp only [seed] at h1; split at h1
    · rename_i hd; subst hd; simp [seed]
    · cases h1

/-- The pointer of parent `d`. -/
def ptr (d : ℕ) (o : Option St) : Option (Option VId) := o.map fun s => (s.decs d).bind Dec.act

/-- Carol creates decision 1 and its version 5, and activates it at revision 0. -/
def es1 : List Act := [.newDec 1 none, .create 5 1 3 7, .activate 1 (some 5) 0 3]

/-- Non-vacuity and the acceptance cases (round table 98 PostgreSQL cases 1 to 5): activate; a second version
activated; the rollback is the activation of the old version by Alice; an ordinary PATCH; the delete of a version not
in force. Refused: a stale If-Match, the version in force again, null, Bob (no row), another parent's version, a
pointer at create, a PATCH naming the pointer, a write of a version, the delete of the version in force, a deleted
version. -/
theorem activate_story :
    ptr 1 (run z0 tblS anyCat seed es1) = some (some 5) ∧
    ptr 1 (run z0 tblS anyCat seed (es1 ++ [.create 6 1 3 8, .activate 1 (some 6) 1 3])) = some (some 6) ∧
    ptr 1 (run z0 tblS anyCat seed (es1 ++ [.create 6 1 3 8, .activate 1 (some 6) 1 3, .activate 1 (some 5) 2 1])) =
      some (some 5) ∧
    (run z0 tblS anyCat seed (es1 ++ [.patch 1 4 none, .create 6 1 3 8, .delete 6])).isSome = true ∧
    run z0 tblS anyCat seed (es1 ++ [.create 6 1 3 8, .activate 1 (some 6) 0 3]) = none ∧
    run z0 tblS anyCat seed (es1 ++ [.activate 1 (some 5) 1 3]) = none ∧
    run z0 tblS anyCat seed (es1 ++ [.activate 1 none 1 3]) = none ∧
    run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .activate 1 (some 5) 0 2] = none ∧
    run z0 tblS anyCat seed [.newDec 1 none, .newDec 2 none, .create 7 2 3 7, .activate 1 (some 7) 0 3] = none ∧
    run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .newDec 2 (some 5)] = none ∧
    run z0 tblS anyCat seed (es1 ++ [.patch 1 4 (some 5)]) = none ∧
    run z0 tblS anyCat seed (es1 ++ [.write 5 8]) = none ∧
    run z0 tblS anyCat seed (es1 ++ [.delete 5]) = none ∧
    run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .delete 5, .activate 1 (some 5) 0 3] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A state that breaks the section: parent `d`'s pointer names `a`, which is not a live version of `d`. -/
lemma not_inv {s : St} {d a : ℕ} (h : (s.decs d).bind Dec.act = some a)
    (hb : (s.vers a).map (fun y => y.dec == d && y.live) ≠ some true) : ¬ Inv s := by
  intro hi
  obtain ⟨D, hD, ha⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, hd, hl⟩ := hi.sec d D a hD ha
  exact hb (by simp [hy, hd, hl])

/-- **self_judge_breaks.** Judging `activate` by the candidate: Bob's version of `decision` that allows everything
activates itself, while the table in force lets only the owners activate. -/
theorem self_judge_breaks :
    ptr 0 (run { z0 with selfJudge := true } tblS anyCat seed [.create 9 0 2 9, .activate 0 (some 9) 1 2]) =
      some (some 9) ∧
    run z0 tblS anyCat seed [.create 9 0 2 9, .activate 0 (some 9) 1 2] = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The state of the write-skew control: decision 1 with version 5 in force and version 6 stored. -/
def sK : St := (run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .activate 1 (some 5) 0 3, .create 6 1 3 8]).getD seed

/-- `activate 1 6` and `delete 6`, each run on `sK`, their writes merged (snapshot isolation without conflict
detection). -/
def skewed : St :=
  let s1 := (step z0 tblS anyCat sK (.activate 1 (some 6) 1 3)).getD sK
  { s1 with vers := upd s1.vers 6 ((s1.vers 6).map fun y => { y with live := false }) }

/-- **write_skew_breaks_section** (control; template `Reference.write_skew_breaks_inv`). On `sK` (a reachable state),
`activate 1 6` reads 6 live and `delete 6` reads no pointer at 6: each is accepted alone, and their writes together
leave decision 1 pointing at a deleted version. In either serial order the second is refused. For PostgreSQL's SSI to
see the conflict both reads are SQL in the transaction: the activate reads V's row (`deleted_at`), the delete is
refused by z0's edge check `referenced`, which reads the parents pointing at V in its transaction (a soft delete: no
PostgreSQL FK fires). -/
theorem write_skew_breaks_section :
    Inv sK ∧
    (step z0 tblS anyCat sK (.activate 1 (some 6) 1 3)).isSome = true ∧
    (step z0 tblS anyCat sK (.delete 6)).isSome = true ∧
    ¬ Inv skewed ∧
    ((step z0 tblS anyCat sK (.activate 1 (some 6) 1 3)).bind fun s1 => step z0 tblS anyCat s1 (.delete 6)) = none ∧
    ((step z0 tblS anyCat sK (.delete 6)).bind fun s2 => step z0 tblS anyCat s2 (.activate 1 (some 6) 1 3)) = none := by
  have hr : run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .activate 1 (some 5) 0 3, .create 6 1 3 8] =
      some sK := by
    unfold sK
    cases h : run z0 tblS anyCat seed [.newDec 1 none, .create 5 1 3 7, .activate 1 (some 5) 0 3, .create 6 1 3 8]
    · exact absurd h (by decide +kernel)
    · rfl
  refine ⟨inv_run _ _ _ seed_inv hr, by decide +kernel, by decide +kernel,
    not_inv (d := 1) (a := 6) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **other_parent_breaks** (F1). Without the same-parent check, decision 1 is activated with decision 2's version 7,
and decision 3 is created pointing at it: the pointer leaves its parent. -/
theorem other_parent_breaks :
    let g := { z0 with sameParent := false }
    (run g tblS anyCat seed [.newDec 1 none, .newDec 2 none, .create 7 2 3 7, .activate 1 (some 7) 0 3]).isSome = true ∧
    ¬ Inv ((run g tblS anyCat seed [.newDec 1 none, .newDec 2 none, .create 7 2 3 7, .activate 1 (some 7) 0 3]).getD seed) ∧
    (run g tblS anyCat seed [.newDec 2 none, .create 7 2 3 7, .newDec 3 (some 7)]).isSome = true ∧
    ¬ Inv ((run g tblS anyCat seed [.newDec 2 none, .create 7 2 3 7, .newDec 3 (some 7)]).getD seed) := by
  refine ⟨by decide +kernel, not_inv (d := 1) (a := 7) (by decide +kernel) (by decide +kernel), by decide +kernel,
    not_inv (d := 3) (a := 7) (by decide +kernel) (by decide +kernel)⟩

/-- **pointer_patch_breaks** (F2). If a PATCH could write the pointer (an Input that is not Immutable), decision 1 would
point at decision 2's version with no activate, no check and no judgment. -/
theorem pointer_patch_breaks :
    let g := { z0 with ptrPatch := true }
    (run g tblS anyCat seed [.newDec 1 none, .newDec 2 none, .create 7 2 3 7, .patch 1 4 (some 7)]).isSome = true ∧
    ¬ Inv ((run g tblS anyCat seed [.newDec 1 none, .newDec 2 none, .create 7 2 3 7, .patch 1 4 (some 7)]).getD seed) := by
  refine ⟨by decide +kernel, not_inv (d := 1) (a := 7) (by decide +kernel) (by decide +kernel)⟩

/-- **if_match_breaks** (I4). Without the revision check, two activates carrying the same If-Match 0 both succeed (in
either order): the log holds (1, 0) twice. z0 refuses the second. -/
theorem if_match_breaks :
    (run { z0 with ifMatch := false } tblS anyCat seed (es1 ++ [.create 6 1 3 8, .activate 1 (some 6) 0 3])).map
      (fun s => s.log.map fun e => (e.d, e.rev)) = some [(1, 0), (1, 0)] ∧
    run z0 tblS anyCat seed (es1 ++ [.create 6 1 3 8, .activate 1 (some 6) 0 3]) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **writer_changes_breaks** (I1). A write path that skips `Resource.Changes` rewrites the content of the version in
force (7 to 8) with no activate: what is in force is no longer what was activated (or approved). -/
theorem writer_changes_breaks :
    (run { z0 with immut := false } tblS anyCat seed (es1 ++ [.write 5 8])).map
      (fun s => ((s.decs 1).bind Dec.act, (s.vers 5).map Ver.body, s.log.length)) = some (some 5, some 8, 1) ∧
    run z0 tblS anyCat seed (es1 ++ [.write 5 8]) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

inductive SF | frozen | amount
  deriving DecidableEq

/-- `deny` when `frozen_at ne null`. -/
def frozenT : Table SF Unit := perm [] [(true, .all []), (false, .notNull (.col .frozen))]

def frozenRec : Rec SF := ⟨fun | .frozen => some 1 | .amount => some 5, fun _ => none⟩

def keepAmount (f : SF) : Bool := f == .amount

/-- **missing_as_null_breaks.** A deploy drops `frozen_at`: judging without the check reads it as NULL and lifts the
deny; the judge at start closes the resource instead. -/
theorem missing_as_null_breaks :
    judge frozenT (fun _ => []) frozenRec = some (deny, []) ∧
    judge frozenT (dropDB keepAmount (fun _ => true) fun _ => []) (dropR keepAmount frozenRec) = some (allow, []) ∧
    startJudge keepAmount (fun _ => true) frozenT (dropDB keepAmount (fun _ => true) fun _ => [])
      (dropR keepAmount frozenRec) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Z0laws.Decisions

import Z0laws.OAuth
import Z0laws.SetWrite

/-!
# IdentityWrites: identity's writes through the engine (G1 L2, tools/briefs/plan-g1.md "L2")

Three laws the phases C3, M1, M2 and M5 rest on, on top of ModuleWrite (one Do, the module's mark, F7) and OAuth
(`unconsent`, `grant_revoke_kills`).

Model.
* `CreateIfAbsent` (C3, G5): one resource with a unique key, its rows `(key, id)` and its outbox rows. The call judges
  the record (the rows and the Hook: a Bool on the request and the record, `ok`), then runs ONE statement, the CTE
  `WITH ins AS (INSERT … ON CONFLICT (key) DO NOTHING RETURNING id) SELECT id, true FROM ins UNION ALL SELECT id, false
  FROM t WHERE key = $1 AND NOT EXISTS (SELECT 1 FROM ins)` (class `insert`: it answers the new id and `made = true`
  for a free key, the existing id and `made = false` for a taken key; the outer SELECT reads the statement's snapshot,
  so it never sees the row `ins` made), then the outbox statement `INSERT … SELECT … WHERE` the insert returned a row,
  run in both branches. So a taken key returns `some i` (its existing id) with the same four statement classes as a
  free key. `CCfg` holds two weakened designs: `selectFirst` (SELECT the key, INSERT only when free) and
  `outboxIfMade` (the outbox statement only when a row was made). `seen` is what leaves the module: the statement
  classes run and whether the call was refused; `made` and the id go to `fn` only.
* The grant revoke (P1, M1): `engineDel` is the engine's delete of a grant as P1 wires it: the judge (`allow`, the
  rows on the grant row), the soft delete of the row (`revokeG`: `deleted_at`, and so `revoked_at`), and the BEFORE
  UPDATE trigger `oauth_grants_deleted` (migration 20261218000002) on the row going from live to ended, which revokes
  the tokens of every family hung on it, in the same transaction. `fires = false` is the control: no trigger on the
  column the engine's delete sets.
* The client delete (M2, lead ruling 3): the client's soft delete, judged (`allowC`), whose Hook ends each live grant
  of the client through the Writer: each an `engineDel` judged by the grant rows with `Outer` = the client delete
  (ModuleWrite F7: in the module's Do, by the module's row for `oauth_grants` delete). `withWriter = false` is the
  control (today's delete Hook gets no Writer, and M2 drops the trigger that ended the grants).

Laws.
* `create_if_absent_uniform`: a taken and a free key issue the same statements, the outbox statement included, and
  answer the same refusal; only `fn` learns `made`; a taken key writes nothing (no row, no outbox row), a free key one
  row and one outbox row. Controls `select_first_counts`, `outbox_if_made_counts`, `ok_reads_store_leaks` (record 1:
  a judge that reads the table by the key answers differently for a taken key).
* `revoke_via_engine_refines_unconsent`: a committed `engineDel` of grant `gid` leaves exactly OAuth's `unconsent gid`
  step, it commits for every live grant the rows let in, and so `grant_revoke_kills` holds after it and any later
  events. Witness `engine_revoke_witness`; control `trigger_off_keeps_token`.
* `client_delete_ends_grants`: a committed client delete ends every grant of the client that was live (each revoked,
  after any later events), no token of any of them verifies after it and any later events (a restore of the client
  included: it writes no grant), and no family is ever hung on them again. Witness `client_delete_witness` (Alice's
  own session survives; a grant row refused fails the client delete whole); control `no_writer_keeps_grants`.

True by construction: `seen` of `cia` reads only the statement list and the refusal, which the definition builds
from `ok` alone; the content is in the two controls (the designs a Go author would write first). `engineDel` is
defined from the trigger's WHEN and body; its refinement is the proof that the soft delete plus that trigger is the
`unconsent` step, and the control shows the trigger is what carries it.

Records.
1. `ok` does not read the store: the module's rows on the resource's create (`$request.handler eq z0_identity`) read
   the request and the new record, never the table by its key; a row that runs an `exists` over the table on the key
   would answer differently for a taken key (Go-must 3; control `ok_reads_store_leaks`).
2. The trigger's second clause (a token with `grant_id` NULL of the same person and client, cc.go) is not modelled:
   OAuth hangs every family on a grant. That clause revokes a superset, so the laws and the witnesses (Alice's
   session has another client_id) are unaffected.
3. The client's own row (its `deleted_at`) is not in OAuth's state: a client delete here is its grants' ends; the
   client's row is ModuleWrite's write. A client restore writes no grant (the grant Hook refuses a restore), so it is
   one of the "later events" of `client_delete_ends_grants`, with no event of OAuth's. Hence "no NEW grant on a
   deleted client" is NOT proved here: OAuth's consent has no client row to check (Go-must 6).
4. A grant already ended (`revoked`) is not live to the engine here (the engine answers not-found): withdraw is the
   engine delete itself after P1, so an ended grant with `deleted_at` NULL comes only from a path P1 retires. The
   trigger fires on `deleted_at` NULL → set, the model on `revoked` live → ended: a grant with `revoked_at` set and
   `deleted_at` NULL is found by the engine and its tokens revoked again, which is harmless.
5. CreateIfAbsent under SERIALIZABLE: a conflict with a concurrent UNCOMMITTED insert of the same key waits, then ends
   in 40001 (or 23505 retried) and the whole transaction reruns; on the rerun the key is taken in the snapshot. The
   equal statement count of `create_if_absent_uniform` is per attempt; the number of attempts is outside the law.
6. `liveOf` is the delete's snapshot, the list the Hook gets: `client_delete_ends_grants` quantifies over it, so a
   short list keeps the law true (Go-must 5 makes the Go list whole). A consent that makes a grant on the same client
   concurrently with the delete is outside the law (Go-must 6).
7. After M2 the SQL `identity.client_deleted` still revokes the client's tokens; the control `no_writer_keeps_grants`
   ("the token verifies") is a model control, not a Go test.

The world the Go must make true (C3, P1, M1, M2, M5 tests).
1. CreateIfAbsent runs the same statements for a taken and a free key: the judge, the Hook, ONE statement of the CTE
   form above (`WITH ins AS (INSERT … ON CONFLICT DO NOTHING RETURNING id) SELECT id, true FROM ins UNION ALL SELECT
   id, false FROM t WHERE key = $1 AND NOT EXISTS (SELECT 1 FROM ins)`), one outbox `INSERT … SELECT … WHERE` the
   insert returned a row (a pgx tracer counts them, as PadWrote's test); a taken key returns its existing id, leaves
   no row and no outbox row; `made` reaches fn only. `ON CONFLICT DO UPDATE` is forbidden (it writes a row version,
   fires UPDATE triggers and locks the row, so a taken key would not leave the store unchanged), and so is a separate
   SELECT on the taken key only (one statement more). The counts are per attempt (record 5).
2. CreateIfAbsent's Hook queues no inner write (an inner write on a free key only would change the counts): a Hook that
   asks one is refused.
3. The rows the app writes for the module on a CreateIfAbsent resource read no record of that table (doc).
4. A grant's engine delete (DELETE /apps/{id}, /account/revoke, RevokeGrant, CIMD change) revokes every token of the
   grant in the same commit (trigger `oauth_grants_deleted` on `deleted_at`), and the outbox row is written there.
5. A client delete ends each live grant of the client as an inner write (Writer in the delete's Hook, judged with
   Outer; in the module's Do by the module's row for `oauth_grants` delete): one outbox row per grant, its tokens
   revoked, in one commit; a refused grant delete fails the client delete whole, loudly; a client restore brings no
   grant and no token back. The Hook lists EVERY grant of the client with `deleted_at` NULL (record 6): rows that
   would hide one from the module either fail the client delete loudly, or the listing is not filtered by them; a test
   writes a read row hiding one grant and shows the delete fails or ends that grant too.
6. The consent path (a new grant) and the token paths (authorize, token, refresh) read the client row live, in their
   own SERIALIZABLE transaction, so SSI aborts one of a consent and a concurrent client delete; a two-transaction test
   (consent and client delete interleaved) ends with no live grant and no live token on the deleted client.
-/

namespace Z0laws.IdentityWrites

open Z0laws.OAuth
open Z0laws.Tokens hiding Kind Event step run st0 Weak

/-! ## CreateIfAbsent (G5) -/

/-- The statement classes. -/
inductive Stmt | judge | hook | select | insert | outbox
  deriving DecidableEq, Repr

/-- One resource with a unique key: its rows `(key, id)` and its outbox rows (the id written). -/
structure CSt where
  rows : List (Nat × Nat)
  out : List Nat
  deriving DecidableEq

/-- The design; every `false` is z0. -/
structure CCfg where
  /-- control: SELECT the key first, INSERT only when it is free -/
  selectFirst : Bool := false
  /-- control: the outbox statement only when a row was made -/
  outboxIfMade : Bool := false

/-- What a call returns: the store, the statements run, `made`, the id (none: refused). -/
structure CRes where
  st : CSt
  stmts : List Stmt
  made : Bool
  id : Option Nat
  deriving DecidableEq

def takenId (s : CSt) (k : Nat) : Option Nat := (s.rows.find? fun r => decide (r.1 = k)).map (·.2)

/-- `tx.CreateIfAbsent(resource, rec)` with key `k` and the new id `n`; `ok` is the judge and the Hook on the record.
In z0 the `insert` class is the one CTE statement of the header: it answers the existing id `some i` on a taken key. -/
def cia (g : CCfg) (ok : Bool) (s : CSt) (k n : Nat) : CRes :=
  if ok then
    match takenId s k with
    | some i => ⟨s, [.judge, .hook] ++ (if g.selectFirst then [.select] else [.insert]) ++
        (if g.outboxIfMade then [] else [.outbox]), false, some i⟩
    | none => ⟨⟨s.rows ++ [(k, n)], s.out ++ [n]⟩,
        [.judge, .hook] ++ (if g.selectFirst then [.select, .insert] else [.insert]) ++ [.outbox], true, some n⟩
  else ⟨s, [.judge], false, none⟩

/-- What leaves the module: the statements run and whether the call was refused. -/
def seen (r : CRes) : List Stmt × Bool := (r.stmts, r.id.isSome)

/-- Rule (G5): "a taken and a free key issue the same statements, the outbox statement included; only the module
learns `made`". On ANY two stores, one with the key taken and one with it free, the call runs the same statements and
answers the same refusal; on a taken key it writes nothing (no row, no outbox row) and `made` is false; on a free key it
writes the row and one outbox row and `made` is true. -/
theorem create_if_absent_uniform (ok : Bool) (s₁ s₂ : CSt) (k n : Nat) :
    seen (cia {} ok s₁ k n) = seen (cia {} ok s₂ k n) ∧
    (ok = true → (takenId s₁ k).isSome = true →
      (cia {} ok s₁ k n).st = s₁ ∧ (cia {} ok s₁ k n).made = false) ∧
    (ok = true → takenId s₁ k = none →
      (cia {} ok s₁ k n).st = ⟨s₁.rows ++ [(k, n)], s₁.out ++ [n]⟩ ∧ (cia {} ok s₁ k n).made = true) := by
  refine ⟨?_, fun hok ht => ?_, fun hok ht => ?_⟩
  · unfold seen cia
    cases ok
    · rfl
    · simp only [if_true]
      cases takenId s₁ k <;> cases takenId s₂ k <;> rfl
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ht
    simp [cia, hok, hi]
  · simp [cia, hok, ht]

/-- Key 1 taken (id 5), key 2 free. -/
def cs : CSt := ⟨[(1, 5)], []⟩

/-- Witness and control (`selectFirst`): SELECT then INSERT runs one statement more for a free key; z0 runs the same
four for both, and makes the row and its outbox row for the free key only. -/
theorem select_first_counts :
    (seen (cia { selectFirst := true } true cs 1 9)).1.length = 4 ∧
    (seen (cia { selectFirst := true } true cs 2 9)).1.length = 5 ∧
    seen (cia {} true cs 1 9) = seen (cia {} true cs 2 9) ∧
    (cia {} true cs 1 9).st = cs ∧ (cia {} true cs 2 9).st = ⟨[(1, 5), (2, 9)], [9]⟩ := by
  decide

/-- Control (`outboxIfMade`): the outbox statement only when a row was made: the taken key runs one statement less. -/
theorem outbox_if_made_counts :
    seen (cia { outboxIfMade := true } true cs 1 9) ≠ seen (cia { outboxIfMade := true } true cs 2 9) := by
  decide

/-- Control (record 1, Go-must 3): a judge that reads the table by the key (a row with an `exists` on the key, here
`ok = (takenId s k).isNone`) refuses the taken key and lets the free key in, so what leaves the module differs. -/
theorem ok_reads_store_leaks :
    seen (cia {} (takenId cs 1).isNone cs 1 9) ≠ seen (cia {} (takenId cs 2).isNone cs 2 9) := by
  decide

/-! ## The grant revoke through the engine (P1, M1) -/

/-- The trigger `oauth_grants_deleted` on one row: when the row goes from live to ended, the tokens of every family
hung on it are revoked (`fires = false`: no trigger on the column the engine's delete sets). -/
def trigRow (fires : Bool) (old new : Consent) (s : OSt) (t : Time) : OSt :=
  if fires = true ∧ old.revoked = false ∧ new.revoked = true then revokeO s (famsOf s new.id) t else s

/-- The engine's delete of grant `gid`: the judge (`allow`, the rows on the grant row), the soft delete of the row,
the trigger, one transaction. An unknown or ended grant is not found. -/
def engineDel (fires : Bool) (allow : Consent → Bool) (s : OSt) (t : Time) (gid : Nat) : Option OSt :=
  match grantOf s gid with
  | some g =>
    if g.revoked = false ∧ allow g = true then
      some (trigRow fires g (revokeG gid g) { s with grants := s.grants.map (revokeG gid) } t)
    else none
  | none => none

/-- Rule: "the engine delete of a grant plus the token trigger is OAuth's `unconsent` step, so `grant_revoke_kills`
holds": a committed engine delete of `gid` leaves exactly the state of `unconsent gid`; it commits for every live grant
the rows let in; and after it and ANY later events no token hung on `gid` verifies and no family is hung on it again. -/
theorem revoke_via_engine_refines_unconsent (E : Env) (s : OSt) (allow : Consent → Bool) (t : Time) (gid : Nat) :
    (∀ s', engineDel true allow s t gid = some s' → s' = (ostep E s t (.unconsent gid)).1) ∧
    (∀ g, grantOf s gid = some g → g.revoked = false → allow g = true →
      engineDel true allow s t gid = some (ostep E s t (.unconsent gid)).1) ∧
    (OInv E s → ∀ s', engineDel true allow s t gid = some s' → ∀ es : List (Time × Ev),
      (∀ t' tok a r, verify E.H (orun E s' es).tok t' tok a = some r → r.family ∉ famsOf (orun E s' es) gid) ∧
      famsOf (orun E s' es) gid = famsOf s gid) := by
  have key : ∀ g, grantOf s gid = some g → g.revoked = false →
      trigRow true g (revokeG gid g) { s with grants := s.grants.map (revokeG gid) } t =
        (ostep E s t (.unconsent gid)).1 := by
    intro g hg hr
    have hid := (grantOf_some hg).2
    show _ = (ostepW {} E s t (.unconsent gid)).1
    simp only [ostepW, hg, trigRow, revokeG, hid, hr, if_true, true_and]
    simp [revokeO, famsOf]
  have refine1 : ∀ s', engineDel true allow s t gid = some s' → s' = (ostep E s t (.unconsent gid)).1 := by
    intro s' h
    unfold engineDel at h
    split at h
    · rename_i g hg
      split_ifs at h with hc
      · cases h; exact key g hg hc.1
    · cases h
  refine ⟨refine1, fun g hg hr ha => ?_, fun hs s' h es => ?_⟩
  · simp only [engineDel, hg, hr, ha, and_self, if_true, key g hg hr]
  · have h' := refine1 s' h
    subst h'
    obtain ⟨g, hg⟩ : ∃ g, grantOf s gid = some g := by
      unfold engineDel at h; split at h
      · rename_i g hg; exact ⟨g, hg⟩
      · cases h
    exact grant_revoke_kills hs hg es

/-- Witness (P1): ChatGPT's token on grant 1 (`s1`) is dead after the engine delete of grant 1, which IS the
`unconsent` step; Alice's own session survives; rows that refuse the grant row refuse the delete. -/
theorem engine_revoke_witness :
    (engineDel true (fun _ => true) s1 6 1).map (fun s => verify id s.tok 7 gA 7) = some none ∧
    (engineDel true (fun _ => true) s1 6 1).map (fun s => (verify id s.tok 7 oA 7).isSome) = some true ∧
    engineDel true (fun _ => true) s1 6 1 = some (ostep E0 s1 6 (.unconsent 1)).1 ∧
    engineDel true (fun _ => false) s1 6 1 = none := by
  decide

/-- Control (the trigger): with no trigger on the column the engine's delete sets, the grant row ends and ChatGPT's
token still verifies: the soft delete alone is not `unconsent`. -/
theorem trigger_off_keeps_token :
    (engineDel false (fun _ => true) s1 6 1).map (fun s => ((verify id s.tok 7 gA 7).isSome,
      (grantOf s 1).map (·.revoked))) = some (true, some true) := by
  decide

/-! ## The client delete ends its grants (M2, lead ruling 3: the Writer in a delete's Hook) -/

/-- The live grants of client `cid`. -/
def liveOf (s : OSt) (cid : Nat) : List Nat :=
  (s.grants.filter fun g => decide (g.client = cid) && !g.revoked).map (·.id)

/-- The Hook's inner deletes, in order, each an engine delete judged by the grant rows; the first refusal fails all. -/
def dels (allow : Consent → Bool) (s : OSt) (t : Time) : List Nat → Option OSt
  | [] => some s
  | gid :: l => (engineDel true allow s t gid).bind fun s₁ => dels allow s₁ t l

/-- The client delete: judged (`allowC`), its Hook ends each live grant through the Writer (`withWriter`; false: the
control, no Writer in a delete's Hook and no trigger). -/
def clientDel (withWriter allowC : Bool) (allowG : Consent → Bool) (s : OSt) (t : Time) (cid : Nat) : Option OSt :=
  if allowC = true then (if withWriter = true then dels allowG s t (liveOf s cid) else some s) else none

theorem orunW_append (w : Weak) (E : Env) :
    ∀ (a b : List (Time × Ev)) (s : OSt), orunW w E s (a ++ b) = orunW w E (orunW w E s a) b := by
  intro a; induction a with
  | nil => intro b s; rfl
  | cons x xs ih => intro b s; exact ih b _

theorem dels_run (E : Env) (allow : Consent → Bool) (t : Time) :
    ∀ (l : List Nat) (s s' : OSt), dels allow s t l = some s' → s' = orun E s (l.map fun g => (t, .unconsent g)) := by
  intro l; induction l with
  | nil => intro s s' h; cases h; rfl
  | cons g l ih =>
    intro s s' h
    simp only [dels] at h
    cases h1 : engineDel true allow s t g with
    | none => simp [h1] at h
    | some s₁ =>
      simp only [h1, Option.bind_some] at h
      rw [(revoke_via_engine_refines_unconsent E s allow t g).1 s₁ h1] at h
      exact ih _ _ h

theorem unconsent_ids (E : Env) (s : OSt) (t : Time) (g : Nat) :
    ((ostep E s t (.unconsent g)).1.grants.map (·.id)) = s.grants.map (·.id) := by
  show ((ostepW {} E s t (.unconsent g)).1.grants.map (·.id)) = _
  simp only [ostepW]
  split
  · simp [revokeG_id]
  · rfl

theorem unconsents_ids (E : Env) (t : Time) :
    ∀ (l : List Nat) (s : OSt), ((orun E s (l.map fun g => (t, .unconsent g))).grants.map (·.id)) =
      s.grants.map (·.id) := by
  intro l; induction l with
  | nil => intro s; rfl
  | cons g l ih => intro s; exact (ih _).trans (unconsent_ids E s t g)

theorem unconsents_issued (E : Env) (t : Time) :
    ∀ (l : List Nat) (s : OSt), (orun E s (l.map fun g => (t, .unconsent g))).issued = s.issued := by
  intro l; induction l with
  | nil => intro s; rfl
  | cons g l ih =>
    intro s
    refine (ih _).trans ?_
    show (ostepW {} E s t (.unconsent g)).1.issued = _
    simp only [ostepW]; split <;> rfl

theorem grantOf_of_mem {s : OSt} {i : Nat} (h : i ∈ s.grants.map (·.id)) : ∃ g, grantOf s i = some g := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  cases hf : grantOf s g.id with
  | some x => exact ⟨x, rfl⟩
  | none => exact absurd (List.find?_eq_none.1 hf g hg) (by simp)

/-- Rule (M2): "the client delete ends each live grant: Writer-on-delete, a restore brings none back". After a
committed client delete with the Writer in its Hook, for every grant of the client that was live: after ANY later
events (a client restore writes no grant, so it is one of them) the grant is ended, no token hung on it verifies, and
no family is hung on it again. -/
theorem client_delete_ends_grants (E : Env) (s : OSt) (hs : OInv E s) (allowC : Bool) (allowG : Consent → Bool)
    (t : Time) (cid : Nat) (s' : OSt) (h : clientDel true allowC allowG s t cid = some s') :
    ∀ gid ∈ liveOf s cid, ∀ es : List (Time × Ev),
      (∃ g ∈ (orun E s' es).grants, g.id = gid ∧ g.revoked = true) ∧
      (∀ t' tok a r, verify E.H (orun E s' es).tok t' tok a = some r → r.family ∉ famsOf (orun E s' es) gid) ∧
      famsOf (orun E s' es) gid = famsOf s gid := by
  intro gid hgid es
  simp only [clientDel] at h
  split_ifs at h with hc
  have hrun := dels_run E allowG t _ s s' h
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hgid
  rw [hsplit, List.map_append, List.map_cons] at hrun
  set sp := orun E s (pre.map fun g => (t, .unconsent g))
  have hsp : OInv E sp := oinv_run hs _
  have hmem : gid ∈ sp.grants.map (·.id) := by
    rw [unconsents_ids]
    simp only [liveOf, List.mem_map, List.mem_filter] at hgid
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := hgid
    exact List.mem_map_of_mem hg
  obtain ⟨g, hg⟩ := grantOf_of_mem hmem
  have hs1 := (ostep_ok hsp t (.unconsent gid)).1
  have hfin : orun E s' es = orun E (ostep E sp t (.unconsent gid)).1 (post.map (fun g => (t, .unconsent g)) ++ es) := by
    rw [hrun, orun, orunW_append, orunW_append]; rfl
  obtain ⟨hk, hf⟩ := grant_revoke_kills hsp hg (post.map (fun g => (t, .unconsent g)) ++ es)
  have hiss : famsOf sp gid = famsOf s gid := by
    simp only [famsOf, sp, unconsents_issued]
  obtain ⟨hgm, hgid'⟩ := grantOf_some hg
  have hend : ∃ g ∈ (ostep E sp t (.unconsent gid)).1.grants, g.id = gid ∧ g.revoked = true := by
    refine ⟨revokeG gid g, ?_, by rw [revokeG_id, hgid'], by simp [revokeG, hgid']⟩
    show revokeG gid g ∈ (ostepW {} E sp t (.unconsent gid)).1.grants
    simp only [ostepW, hg]
    exact List.mem_map.2 ⟨g, hgm, rfl⟩
  rw [hfin]
  exact ⟨(revoked_run hs1 hend _).1, hk, hf.trans hiss⟩

/-- Witness (M2): deleting ChatGPT (client 7) ends grant 1 and kills its token, Alice's session survives; a grant row
refused fails the client delete whole; a client with no grant is deleted with nothing to end. -/
theorem client_delete_witness :
    liveOf s1 7 = [1] ∧
    (clientDel true true (fun _ => true) s1 6 7).map (fun s => (verify id s.tok 7 gA 7,
      (verify id s.tok 7 oA 7).isSome, (grantOf s 1).map (·.revoked))) = some (none, true, some true) ∧
    clientDel true true (fun _ => false) s1 6 7 = none ∧
    clientDel true true (fun _ => false) s1 6 8 = some s1 := by
  decide

/-- Control (the Writer): with no Writer in a delete's Hook (and the trigger dropped), the client delete commits and
ChatGPT's grant stays live, its token verifying. -/
theorem no_writer_keeps_grants :
    (clientDel false true (fun _ => true) s1 6 7).map (fun s => ((verify id s.tok 7 gA 7).isSome, liveOf s 7)) =
      some (true, [1]) := by
  decide

/-! ## The edge `token.grant` in place of the trigger (18.8 P1b, RT101 §1 point 5)

Round table 101: the token is a `Private()` resource; its edges `token.grant`, `token.session` and an Optional
`token.oauth_client` are `Cascade()`, and they replace the relation triggers `oauth_grants_deleted` (`grant_ended`),
`session_deleted` and `client_deleted`. A token's revoke is its soft delete (revoked ≡ deleted: `revoked_at` goes, the
model's `revoked` IS `deleted_at`). The grant's engine delete then runs its private child's cascade as ONE judgement
and ONE statement (`SetWrite.const_set_once`): `UPDATE token SET deleted_at = now() WHERE grant_id = gid AND deleted_at
IS NULL`, which is `revokeIn` of the grant's families (`revokeIn` writes only a row not yet ended). The judgement is
asked only when a live child exists (`SetWrite.judge_empty_breaks`), and a refusal refuses the grant delete (409
`referenced`, `Reference.cascade_is_chain` C3).

Laws.
* `grant_cascade_refines_unconsent`: a committed `cascadeDel` of grant `gid` leaves exactly OAuth's `unconsent gid`
  step; it commits for every live grant the rows let in when the child's judgement allows or no child is live; a
  refusing judgement with a live child refuses the grant delete; after it and ANY later events no token hung on `gid`
  verifies and no family is hung on it again (the adversary's H2: a token minted after the cascade committed, a
  rotation's retry included, is never live); and with the judgement allowing it IS the trigger design `engineDel`.
  Its conjuncts 1 and 4 are `revoke_via_engine_refines_unconsent` carried over by `cascadeDel_some` (a committed
  cascade delete is the trigger design's commit) and its conjunct 5 is `cascadeDel_eq_engineDel`; what it adds is
  conjuncts 2 and 3, when the child's judgement lets the grant delete commit. Witness `grant_cascade_witness`; control
  `cascade_off_keeps_token` (no edge and no trigger: the soft-deleted grant's token still verifies, H2).
* `grant_edge_is_onceW` (the bridge to `SetWrite`, review L6): read as `SetWrite`'s store (`tokStore`: a row is live
  iff not ended) with the edge `token.grant = gid` as its filter (`grantEdge`: the row's family is hung on the grant,
  the column every row of a family carries, P1b Go-must 4), the live children are `SetWrite.kids`, `liveKid` says one
  exists, `cascadeDel` commits exactly when `SetWrite.onceW` with the judgement `kid` does, and the rows it ends are
  exactly those children.
-/

/-- A live child of the edge `token.grant` of grant `gid`: a row of a family hung on the grant, not yet ended. -/
def liveKid (s : OSt) (gid : Nat) : Bool :=
  s.tok.rows.any fun r => decide (r.family ∈ famsOf s gid) && r.revoked.isNone

/-- The engine's delete of grant `gid` with the edge `token.grant` declared `Cascade()` (no trigger): the judge
(`allow`), the soft delete of the grant row, and the private child's cascade: one judgement `kid`, asked only when a
live child exists (refused: 409, nothing written), then the one statement over the grant's families. `edge = false`:
the control, no edge and no trigger. -/
def cascadeDel (edge kid : Bool) (allow : Consent → Bool) (s : OSt) (t : Time) (gid : Nat) : Option OSt :=
  match grantOf s gid with
  | some g =>
    if g.revoked = false ∧ allow g = true ∧ (edge = true → liveKid s gid = true → kid = true) then
      some (if edge then revokeO { s with grants := s.grants.map (revokeG gid) } (famsOf s gid) t
        else { s with grants := s.grants.map (revokeG gid) })
    else none
  | none => none

/-- With the child's judgement allowing, the edge is the trigger: the same answer and the same state. -/
theorem cascadeDel_eq_engineDel (allow : Consent → Bool) (s : OSt) (t : Time) (gid : Nat) :
    cascadeDel true true allow s t gid = engineDel true allow s t gid := by
  unfold cascadeDel engineDel
  cases hg : grantOf s gid with
  | none => rfl
  | some g =>
    have hid := (grantOf_some hg).2
    dsimp only
    by_cases hc : g.revoked = false ∧ allow g = true
    · simp [hc.1, hc.2, trigRow, revokeG, hid, famsOf]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]

/-- The commit condition does not change what the cascade delete writes. -/
theorem cascadeDel_kid {kid : Bool} {allow : Consent → Bool} {s : OSt} {t : Time} {gid : Nat} {g : Consent}
    (hg : grantOf s gid = some g) (hr : g.revoked = false) (ha : allow g = true)
    (hk : liveKid s gid = true → kid = true) :
    cascadeDel true kid allow s t gid = cascadeDel true true allow s t gid := by
  unfold cascadeDel
  rw [hg]
  by_cases hl : liveKid s gid = true
  · simp [hr, ha, hl, hk hl]
  · simp [hr, ha, hl]

theorem cascadeDel_some {kid : Bool} {allow : Consent → Bool} {s s' : OSt} {t : Time} {gid : Nat}
    (h : cascadeDel true kid allow s t gid = some s') : engineDel true allow s t gid = some s' := by
  rw [← cascadeDel_eq_engineDel]
  cases hg : grantOf s gid with
  | none => unfold cascadeDel at h; rw [hg] at h; cases h
  | some g =>
    have hc : g.revoked = false ∧ allow g = true ∧ (true = true → liveKid s gid = true → kid = true) := by
      unfold cascadeDel at h; rw [hg] at h; dsimp only at h
      by_contra hn; rw [if_neg hn] at h; cases h
    rw [← cascadeDel_kid hg hc.1 hc.2.1 (hc.2.2 rfl)]; exact h

/-- Rule (18.8 P1b, RT101): "the edge `token.grant` (`Cascade()`) replaces the trigger `grant_ended`, and the grant's
delete is still OAuth's `unconsent`". A committed cascade delete of `gid` leaves exactly the `unconsent gid` step; it
commits for every live grant the rows let in when the token's one judgement allows or no token of the grant is live;
a refusing judgement with a live token refuses it (409, nothing written); after it and ANY later events no token hung
on `gid` verifies and no family is ever hung on `gid` again (H2: a mint after the cascade's commit, a rotation's retry
included, is never live); and with the judgement allowing, it is the trigger design `engineDel`. -/
theorem grant_cascade_refines_unconsent (E : Env) (s : OSt) (allow : Consent → Bool) (kid : Bool) (t : Time)
    (gid : Nat) :
    (∀ s', cascadeDel true kid allow s t gid = some s' → s' = (ostep E s t (.unconsent gid)).1) ∧
    (∀ g, grantOf s gid = some g → g.revoked = false → allow g = true → (kid = true ∨ liveKid s gid = false) →
      cascadeDel true kid allow s t gid = some (ostep E s t (.unconsent gid)).1) ∧
    (liveKid s gid = true → cascadeDel true false allow s t gid = none) ∧
    (OInv E s → ∀ s', cascadeDel true kid allow s t gid = some s' → ∀ es : List (Time × Ev),
      (∀ t' tok a r, verify E.H (orun E s' es).tok t' tok a = some r → r.family ∉ famsOf (orun E s' es) gid) ∧
      famsOf (orun E s' es) gid = famsOf s gid) ∧
    (kid = true → cascadeDel true kid allow s t gid = engineDel true allow s t gid) := by
  have law := revoke_via_engine_refines_unconsent E s allow t gid
  refine ⟨fun s' h => law.1 s' (cascadeDel_some h), fun g hg hr ha hk => ?_, fun hl => ?_,
    fun hs s' h es => law.2.2 hs s' (cascadeDel_some h) es, fun hk => by subst hk; exact cascadeDel_eq_engineDel _ _ _ _⟩
  · rw [cascadeDel_kid hg hr ha (fun hl => by rcases hk with hk | hk; exact hk; rw [hk] at hl; cases hl),
      cascadeDel_eq_engineDel]
    exact law.2.1 g hg hr ha
  · unfold cascadeDel
    split
    · rw [if_neg (fun h => absurd (h.2.2 rfl hl) (by simp))]
    · rfl

/-- Witness (`grant_cascade_refines_unconsent` not vacuous): grant 1 has a live token (ChatGPT's); its cascade delete
with the judgement allowing kills that token, keeps Alice's own session, and IS the `unconsent` step; with the
judgement refusing, the grant delete is refused (409) while a token is live. -/
theorem grant_cascade_witness :
    liveKid s1 1 = true ∧
    (cascadeDel true true (fun _ => true) s1 6 1).map (fun s => (verify id s.tok 7 gA 7,
      (verify id s.tok 7 oA 7).isSome)) = some (none, true) ∧
    cascadeDel true true (fun _ => true) s1 6 1 = some (ostep E0 s1 6 (.unconsent 1)).1 ∧
    cascadeDel true false (fun _ => true) s1 6 1 = none := by
  decide

/-- Control (H2, `cascade_off_keeps_token`): with no `Cascade()` edge and no trigger, the grant's soft delete commits,
the grant reads ended, and ChatGPT's token still verifies: a soft delete of the parent alone revokes nothing. -/
theorem cascade_off_keeps_token :
    (cascadeDel false true (fun _ => true) s1 6 1).map (fun s => ((verify id s.tok 7 gA 7).isSome,
      (grantOf s 1).map (·.revoked))) = some (true, some true) := by
  decide

/-! ### The bridge to `SetWrite` (review L6) -/

/-- The token rows as `SetWrite`'s store (`SetWrite.storeOf`): row `i` is live iff not ended. -/
def tokStore (s : OSt) : SetWrite.St := SetWrite.storeOf (fun r => r.revoked.isNone) s.tok.rows

/-- The edge `token.grant = gid` read on a stored row: its family is hung on the grant. -/
def grantEdge (s : OSt) (gid : Nat) : SetWrite.Rec → Bool :=
  SetWrite.filterOf s.tok.rows (fun r => decide (r.family ∈ famsOf s gid))

theorem mem_kids_tok {s : OSt} {gid i : Nat} :
    i ∈ SetWrite.kids (tokStore s) (grantEdge s gid) ↔
      ∃ r, s.tok.rows[i]? = some r ∧ r.revoked.isNone = true ∧ r.family ∈ famsOf s gid := by
  rw [SetWrite.mem_kids]
  unfold tokStore grantEdge SetWrite.storeOf SetWrite.filterOf
  rw [List.getElem?_mapIdx]
  cases h : s.tok.rows[i]? with
  | none => simp
  | some r => simp [h]

theorem kids_filterMap_isEmpty (st : SetWrite.St) (F : SetWrite.Rec → Bool) :
    ((SetWrite.kids st F).filterMap (SetWrite.kid st)).isEmpty = (SetWrite.kids st F).isEmpty := by
  cases hk : SetWrite.kids st F with
  | nil => rfl
  | cons i l =>
    obtain ⟨r, hr, -⟩ := SetWrite.mem_kids.1 (show i ∈ SetWrite.kids st F by rw [hk]; exact List.mem_cons_self ..)
    simp [List.filterMap_cons, SetWrite.kid, hr]

/-- **grant_edge_is_onceW** (18.8 P1b, review L6). The edge `token.grant` read through `SetWrite`: a live child of the
grant (`liveKid`) exists iff `SetWrite.kids` is not empty; for a live grant the rows let in, `cascadeDel` commits iff
`SetWrite.onceW` with the child's judgement `kid` commits (any engine: the one statement reads no record); and the rows
a committed cascade delete ends (live before, ended after) are exactly `SetWrite.kids`. -/
theorem grant_edge_is_onceW {M : Type} (e : SetWrite.Eng M) (kid : Bool) (allow : Consent → Bool) (s : OSt)
    (t : Time) (gid : Nat) :
    (liveKid s gid = true ↔ SetWrite.kids (tokStore s) (grantEdge s gid) ≠ []) ∧
    (∀ g, grantOf s gid = some g → g.revoked = false → allow g = true →
      (cascadeDel true kid allow s t gid).isSome = (SetWrite.onceW e kid (tokStore s) (grantEdge s gid)).isSome) ∧
    ∀ s', cascadeDel true kid allow s t gid = some s' → ∀ i,
      ((∃ r r', s.tok.rows[i]? = some r ∧ s'.tok.rows[i]? = some r' ∧ r.revoked = none ∧ r'.revoked.isSome = true) ↔
        i ∈ SetWrite.kids (tokStore s) (grantEdge s gid)) := by
  have hb : liveKid s gid = true ↔ SetWrite.kids (tokStore s) (grantEdge s gid) ≠ [] := by
    simp only [liveKid, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, hf, hl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      exact List.ne_nil_of_mem (mem_kids_tok.2 ⟨r, hi, hl, hf⟩)
    · intro hne
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨r, hi, hl, hf⟩ := mem_kids_tok.1 hi
      exact ⟨r, List.mem_iff_getElem?.2 ⟨i, hi⟩, hf, hl⟩
  refine ⟨hb, fun g hg hr ha => ?_, fun s' h i => ?_⟩
  · unfold SetWrite.onceW SetWrite.onceV
    rw [kids_filterMap_isEmpty]
    simp only [cascadeDel, hg, hr, ha, true_and, forall_const]
    cases hk : SetWrite.kids (tokStore s) (grantEdge s gid) with
    | nil =>
      have hl : liveKid s gid = false := by
        cases h : liveKid s gid
        · rfl
        · exact absurd hk (hb.1 h)
      simp [hl]
    | cons i l =>
      have hl : liveKid s gid = true := hb.2 (by simp [hk])
      cases kid <;> simp [hl]
  · have hs' : s'.tok.rows = s.tok.rows.map (revokeIn (famsOf s gid) t) := by
      unfold cascadeDel at h
      split at h
      · split_ifs at h with h1 h2 <;> first | (cases h; rfl) | exact absurd rfl h2 | cases h
      · cases h
    rw [mem_kids_tok, hs', List.getElem?_map]
    cases hr : s.tok.rows[i]? with
    | none => simp
    | some r =>
      constructor
      · rintro ⟨r0, r', h0, h1, hn, hs⟩
        simp only [Option.map_some, Option.some.injEq] at h0 h1
        subst h0 h1
        refine ⟨_, rfl, by simp [hn], ?_⟩
        unfold revokeIn at hs
        split at hs
        · rename_i hc; exact hc.1
        · simp [hn] at hs
      · rintro ⟨r0, h0, hn, hf⟩
        simp only [Option.some.injEq] at h0
        subst h0
        have hn' : r.revoked = none := by simpa using hn
        exact ⟨r, revokeIn (famsOf s gid) t r, rfl, rfl, hn', by simp [revokeIn, hf, hn']⟩

end Z0laws.IdentityWrites

import Mathlib.Tactic

/-!
# Files: who may read the bytes, one owner, a sweep that never deletes a held file

A `File` field holds the id of a row of the core table `z0_files` (uploader, owner, state); the bytes sit behind a
three-method storage (Put, Open, Delete). Upload is a raw body on `POST /{plural}/{field}/upload`: a pending row
commits, the bytes land, the row turns `stored`, the answer is the file id. The record's own SERIALIZABLE write then
CLAIMS the file: `UPDATE z0_files SET owner = $r WHERE id = $f AND created_by = $actor AND owner IS NULL AND
state = 'stored'`, zero rows refuse the write (400 `unknown_file`). A write that replaces the file releases the old
one (owner NULL). The sweep dooms (`UPDATE … SET state = 'doomed' WHERE owner IS NULL … RETURNING id`, committed),
then deletes the bytes, then the row. Download is `GET /{plural}/{id}/{field}/download` and `/open`: the Rule of the
record's get first, then the bytes.

Model, one section each.
* Lifecycle. A state holds the `z0_files` rows (`files`), the storage (`bytes`; a `Blob` stands for the content and
  its sha256), the records (`recs`: deleted or not, and the file id they hold) and the sweep's memory (`mem`, the ids
  its doom returned). Every step is ONE committed transaction or one storage call: `begin` (the pending row), `put`
  (the bytes), `store`, `write` (a record's create, update or patch, which claims), `delete` and `restore` (soft),
  `doom`, `wipe` (the sweep deletes bytes), `drop` (the sweep deletes the row; kept as `gone` so an id is never
  reused), `erase` (a deleted record's hard delete, releasing its file in the same transaction). A run is ANY list of steps: any interleaving of uploads, writes, deletes and sweeps. SERIALIZABLE makes
  the committed transactions equal to some serial order, which is why one atomic step per transaction is faithful; a
  write that aborts on 40001 and is retried is a later step, an aborted one is no step. The download asks `get` (the
  Rule at that instant as `rule actor record`: scope, tenant, the record's content and the grants are inside it; a
  deleted record answers 404) and only then reads the bytes; it returns the files it read and the answer.
* Inline. The headers of the two download routes as a function of the route, the STORED type and the file name.
* Upload. A body is a stream of chunks read once. z0 reads chunk `i` OUTSIDE any transaction, then runs its own
  transaction for it, retried on an abort with the chunk already in memory; it records the trace (reads, begins,
  commits, aborts).

Laws.
* `download_le_read`: a download reads bytes only when the record's get (same Rule, now) answers the record, and the
  bytes it returns are those of the file that record holds. By construction (the download is defined on `get`): the
  value is in the controls `blob_route_leaks` (bytes by file id: an actor the Rule hides reads them, and those of a
  deleted record), `signed_url_after_revoke` (a link minted while the Rule allowed serves after the revoke until it
  expires), `read_then_ask_reads` (the bytes read before the Rule answers). `download_iff_get`: in a reachable
  state of the ATOMIC model (the get and `Open` in one step) a download answers bytes exactly when the get answers a
  record holding a file (`no_missing`: never `missing`). The real download is the get's transaction, then `Open`
  later: a replace and a sweep between them make `Open` find no blob (audit witness `split_download_missing`), so
  the Go answers that 404 (world paragraph).
* `deleted_hidden`: a deleted record's download answers 404 and reads nothing; in any run, a record deleted, then
  any steps but its erase (uploads, writes of other records, sweeps), then restored, serves the same bytes again. Control:
  `blob_route_leaks` (bytes by key, ignoring the row). Non-vacuity: `restore_witness` (a sweep runs while deleted).
* `inline_safe`: every answer has nosniff, the sandbox CSP and the STORED type, does not depend on the file name, and
  is inline only on `/open` and only for JPEG, PNG, WebP, GIF; `open` of another type answers 406;
  `svg_html_never_inline`. Controls: `serve_content_by_name` (`http.ServeContent`: the type from the name, no
  disposition, no nosniff: a PNG named `avatar.svg` is served inline as SVG), `image_prefix_inlines_svg` (an
  allowlist `image/*` lets SVG inline). Non-vacuity: `open_png_inline`.
* `committed_only`: in a reachable state, bytes a download returns belong to a file whose row names that record as
  its owner, stored: a claim that committed. `unclaimed_invisible`: a file nobody holds is invisible to every actor
  but its uploader: every download answers as if the file did not exist and every claim by another actor is
  refused; `uploader_claims` (non-vacuity: its uploader's claim succeeds). `unclaimed_swept`: doom, wipe and drop
  remove it. Control: `keyed_store_serves_aborted` (an object store keyed by the record: the bytes put at the final
  key, then 40001: the old record serves the new bytes no commit claimed).
* `one_owner`: in a reachable state a file is held by at most one record. `race_one_wins`: claims of one stored
  file by its uploader for any number of fresh records, in any serial order: the first commits, every other create is
  refused; `sixteen_claims_one_wins` (16). `other_actor_refused`: a claim by an actor other
  than the uploader leaves the state unchanged. Controls: `split_claim_two_owners` (the check read apart from the
  write, a SELECT then an unconditional UPDATE: two records hold one file; it models that shape, not an isolation
  level), `loose_claim_steals` (a claim without `created_by`: Mallory
  attaches Alice's upload to her own record and downloads it).
* `sweep_never_deletes_attached`: in a reachable state every held file is `stored` with its bytes; every id in the
  sweep's memory is doomed or gone and held by no record. Controls: `sweep_without_doom_loses_bytes` (the sweep
  lists unowned files without dooming them; a claim between the list and the delete leaves a held file without
  bytes; z0's doom refuses that claim), `outbox_delete_loses_bytes` (FINDING: the outbox deletes the bytes of a file
  a replace released; the file stays `stored` and unowned, so its uploader claims it again before the handler runs:
  a held file without bytes). The steps include `erase`.
* `erase_releases`: the erase of a deleted record removes it and releases its file in one step: stored, bytes
  kept, owner NULL, held by no record, so the sweep removes it (`unclaimed_swept`); the erase of a record not deleted
  changes nothing. Non-vacuity `erase_witness`; control `erase_without_release_keeps_bytes` (the record removed, the
  file left owned: the doom refuses it and the bytes outlive the record).
* The design these laws prove: a release only sets owner NULL, and the SWEEP alone
  deletes, doom first; no outbox handler deletes bytes. The alternative (the releasing write dooms the old file in
  its own transaction) is safe too: audit witness `release_doom_refuses_reclaim`; it is not this model.
* `stale_put_outlives_wipe` (control): a chunk at READ COMMITTED whose EXISTS read the row before the
  doom lands after the wipe, and the swept file keeps bytes (against `unclaimed_swept`); `FOR SHARE` in the EXISTS
  makes the chunk the serial `put` at its commit.
* `upload_not_in_transaction`: whatever the aborts, the trace never reads the body between a begin and its commit
  or abort; the chunks read are a prefix of the body, each read once, in order; the chunks stored are a prefix of
  the body, and the whole body when the upload succeeds. Control: `whole_retry_truncates` (one transaction for the
  whole upload, reading the body inside: the retry after a 40001 reads what is left of the stream and stores a
  truncated file as a success; the prototype's finding). The first two parts hold by construction (z0's loop reads
  before it begins); the value is in the control.

What these laws do NOT say: that an erase is judged (rows and scope; `Reference` checks the references); the TTL (the sweep in
the model may doom a file at any age: a claim then refused is availability, not safety); the size cap, the deadline,
the quota; cache headers; the storage key (the key is the file id); the 415 check
of an upload whose bytes do not match its type, `image.DecodeConfig` on `/open`; 403 against 404 (both are "no
record"); Range and 304; that a file's bytes are what the uploader sent (the chunk law says the stored chunks are the
body's, the lifecycle stores one blob); who may upload (the Rule's `upload_<field>`, 401 for a visitor).
The world the Go must make true: each claim, release and doom is ONE SERIALIZABLE transaction (a row lock is
allowed); isolation per case: the pending row's insert (`NewFile`: blind, a fresh id, it reads nothing),
the stored update (`StoreFile`: one `UPDATE … WHERE id = $1 AND state = 'pending'` of its own row, re-checked on the
row's latest version), the wipe (`Files.Delete`, after the doom) and `DropFile` (the undo of a failed upload) are one
statement each at READ COMMITTED, begun explicitly so; a chunk's insert at READ COMMITTED reads the file row `FOR SHARE`
in its EXISTS (`… WHERE id = $1 AND state = 'pending' FOR SHARE`), so a doom waits for the chunk's commit or the chunk
re-reads `doomed` and writes nothing (`stale_put_outlives_wipe`: without the lock a chunk read before the doom lands
after the wipe); tests: a chunk blocked by an uncommitted doom of its row writes nothing and answers not pending; a
doom blocked by an uncommitted chunk waits, and the wipe after it deletes that chunk; the claim's check and its write are ONE conditional statement (`UPDATE … WHERE
owner IS NULL AND created_by = $actor AND state = 'stored'`), never a read then a write (`split_claim_two_owners`;
the one-statement UPDATE is safe even at READ COMMITTED, z0 runs it SERIALIZABLE anyway); file ids are UUID v4 and
a dropped id is never reused; bytes land only while the row is pending: the PostgreSQL adapter's chunks carry a
foreign key to `z0_files` with ON DELETE CASCADE and the sweep deletes the row, so no chunk outlives its row (F1a
measures the put-against-sweep race); an object store has nothing transactional to close it: the TTL must
exceed MaxSize divided by the floor rate, and the rest needs a bucket lifecycle rule or a reconcile listing;
`stored` only after every chunk committed; the sweep deletes only ids its doom returned and measures a released
file's age from its release (`released_at`), not from `created_at`; a deleted record is not written; the download
calls the same get as the record's GET before `Open`, and an `Open` that finds no blob answers 404, not 500 (the
get and `Open` are not atomic: `split_download_missing`); a release only sets owner NULL and the sweep alone
deletes bytes, never an outbox handler (`outbox_delete_loses_bytes`); the erase releases every File field of the
record (`ReleaseFile`) in the transaction of its `DELETE`, and deletes no bytes itself (`erase_releases`); the pass's
set erase (Reference World 5) releases every File field of every member in the set's transaction, before its one
statement, and a member refused there keeps its files.
-/

namespace Z0laws.Files

abbrev Actor := Nat
abbrev RecId := Nat
abbrev FileId := Nat
abbrev Blob := Nat

/-! ## Lifecycle -/

inductive FState
  | pending
  | stored
  | doomed
  | gone
deriving DecidableEq

/-- A row of `z0_files`. -/
structure FRow where
  uploader : Actor
  owner : Option RecId
  state : FState
deriving DecidableEq

/-- A record: soft-deleted or not, and the file id its File field holds. -/
structure Rec where
  deleted : Bool
  file : Option FileId
deriving DecidableEq

structure St where
  files : FileId → Option FRow
  bytes : FileId → Option Blob
  recs : RecId → Option Rec
  mem : List FileId

def init : St := ⟨fun _ => none, fun _ => none, fun _ => none, []⟩

def setOwner (s : St) (f : FileId) (o : Option RecId) : St :=
  { s with files := Function.update s.files f ((s.files f).map fun x => { x with owner := o }) }

/-- z0's claim: uploaded by the writing actor, held by nobody, stored. -/
def claimable (s : St) (a : Actor) (f : FileId) : Bool := decide (s.files f = some ⟨a, none, .stored⟩)

/-- A record's write by `a` setting the File field to `nf`, with the claim condition `ok`. A deleted record is not
written; a write that keeps the file claims nothing; otherwise the new file is claimed (or the whole write is
refused) and the old one released, in one transaction. -/
def writeWith (ok : St → Actor → FileId → Bool) (s : St) (a : Actor) (r : RecId) (nf : Option FileId) : St :=
  if (s.recs r).any Rec.deleted then s
  else if nf = (s.recs r).bind Rec.file then { s with recs := Function.update s.recs r (some ⟨false, nf⟩) }
  else if nf.all (ok s a) then
    let s1 := match (s.recs r).bind Rec.file with
      | some o => setOwner s o none
      | none => s
    let s2 := match nf with
      | some f => setOwner s1 f (some r)
      | none => s1
    { s2 with recs := Function.update s2.recs r (some ⟨false, nf⟩) }
  else s

def write : St → Actor → RecId → Option FileId → St := writeWith claimable

inductive Step
  | begin (a : Actor) (f : FileId)
  | put (f : FileId) (b : Blob)
  | store (f : FileId)
  | write (a : Actor) (r : RecId) (nf : Option FileId)
  | delete (r : RecId)
  | restore (r : RecId)
  | doom (f : FileId)
  | wipe (f : FileId)
  | drop (f : FileId)
  | erase (r : RecId)

def setState (s : St) (f : FileId) (row : FRow) (st : FState) : St :=
  { s with files := Function.update s.files f (some { row with state := st }) }

def step (s : St) : Step → St
  | .begin a f => if s.files f = none then { s with files := Function.update s.files f (some ⟨a, none, .pending⟩) } else s
  | .put f b => match s.files f with
    | some row => if row.state = .pending then { s with bytes := Function.update s.bytes f (some b) } else s
    | none => s
  | .store f => match s.files f with
    | some row => if row.state = .pending ∧ (s.bytes f).isSome then setState s f row .stored else s
    | none => s
  | .write a r nf => write s a r nf
  | .delete r => match s.recs r with
    | some x => { s with recs := Function.update s.recs r (some { x with deleted := true }) }
    | none => s
  | .restore r => match s.recs r with
    | some x => { s with recs := Function.update s.recs r (some { x with deleted := false }) }
    | none => s
  | .doom f => match s.files f with
    | some row =>
      if row.owner = none ∧ (row.state = .pending ∨ row.state = .stored) then
        { setState s f row .doomed with mem := f :: s.mem } else s
    | none => s
  | .wipe f => if f ∈ s.mem then { s with bytes := Function.update s.bytes f none } else s
  | .drop f => if f ∈ s.mem then (match s.files f with
      | some row => setState s f row .gone
      | none => s) else s
  | .erase r => match s.recs r with
    | some x => if x.deleted then
        let s1 := match x.file with
          | some f => setOwner s f none
          | none => s
        { s1 with recs := Function.update s1.recs r none }
      else s
    | none => s

def run (s : St) (es : List Step) : St := es.foldl step s

/-- The download's answer: bytes, no record (404, or 403), or a held file whose bytes are gone (500). -/
inductive Resp
  | bytes (b : Blob)
  | notFound
  | missing
deriving DecidableEq

/-- The record's get under the Rule at this instant. -/
def get (rule : Actor → RecId → Bool) (s : St) (p : Actor) (r : RecId) : Option Rec :=
  match s.recs r with
  | some x => if x.deleted = false ∧ rule p r = true then some x else none
  | none => none

/-- z0's download: the get first; the files it read, and the answer. -/
def download (rule : Actor → RecId → Bool) (s : St) (p : Actor) (r : RecId) : List FileId × Resp :=
  match get rule s p r with
  | none => ([], .notFound)
  | some x => match x.file with
    | none => ([], .notFound)
    | some f => ([f], match s.bytes f with
      | some b => .bytes b
      | none => .missing)

/-- What a reachable state keeps: a held file is stored and names its holder as owner; a stored file has its bytes;
an id the sweep remembers is doomed or gone. -/
structure Inv (s : St) : Prop where
  held : ∀ r x f, s.recs r = some x → x.file = some f → ∃ u, s.files f = some ⟨u, some r, .stored⟩
  stored : ∀ f row, s.files f = some row → row.state = .stored → (s.bytes f).isSome
  mem : ∀ f ∈ s.mem, ∃ row, s.files f = some row ∧ (row.state = .doomed ∨ row.state = .gone)

theorem inv_init : Inv init := ⟨by simp [init], by simp [init], by simp [init]⟩

/-- The three outcomes of a write: refused (nothing changes), the file kept, or the claim committed. -/
theorem write_cases (s : St) (a : Actor) (r : RecId) (nf : Option FileId) :
    write s a r nf = s ∨
    ((s.recs r).any Rec.deleted = false ∧ nf = (s.recs r).bind Rec.file ∧
      write s a r nf = { s with recs := Function.update s.recs r (some ⟨false, nf⟩) }) ∨
    ((s.recs r).any Rec.deleted = false ∧ nf ≠ (s.recs r).bind Rec.file ∧ nf.all (claimable s a) = true ∧
      (write s a r nf).bytes = s.bytes ∧ (write s a r nf).mem = s.mem ∧
      (write s a r nf).recs = Function.update s.recs r (some ⟨false, nf⟩) ∧
      ∀ g, (write s a r nf).files g =
        if nf = some g then (s.files g).map (fun x => { x with owner := some r })
        else if (s.recs r).bind Rec.file = some g then (s.files g).map (fun x => { x with owner := none })
        else s.files g) := by
  unfold write writeWith
  split_ifs with h1 h2 h3
  · exact .inl rfl
  · exact .inr (.inl ⟨by simpa using h1, h2, rfl⟩)
  · refine .inr (.inr ⟨by simpa using h1, h2, h3, ?_, ?_, ?_, ?_⟩)
    · cases (s.recs r).bind Rec.file <;> cases nf <;> rfl
    · cases (s.recs r).bind Rec.file <;> cases nf <;> rfl
    · cases (s.recs r).bind Rec.file <;> cases nf <;> rfl
    · intro g
      rcases ho : (s.recs r).bind Rec.file with _ | o <;> rcases nf with _ | f
      · simp [ho] at h2
      · by_cases e : g = f
        · subst e; simp [setOwner]
        · simp [setOwner, Function.update_apply, e, Ne.symm e]
      · by_cases e : g = o
        · subst e; simp [setOwner]
        · simp [setOwner, Function.update_apply, e, Ne.symm e]
      · have hfo : f ≠ o := by rw [ho] at h2; simpa using h2
        by_cases e1 : g = f
        · subst e1; simp [setOwner, Function.update_apply, hfo]
        · by_cases e2 : g = o
          · subst e2; simp [setOwner, Function.update_apply, e1, Ne.symm e1]
          · simp [setOwner, Function.update_apply, e1, e2, Ne.symm e1, Ne.symm e2]
  · exact .inl rfl

theorem inv_write (s : St) (hs : Inv s) (a : Actor) (r : RecId) (nf : Option FileId) : Inv (write s a r nf) := by
  rcases write_cases s a r nf with h | ⟨hd, hk, h⟩ | ⟨hd, hk, hc, hb, hm, hrec, hf⟩
  · rw [h]; exact hs
  · rw [h]
    refine ⟨fun r' x f hr hx => ?_, hs.stored, hs.mem⟩
    simp only [Function.update_apply] at hr
    split_ifs at hr with e
    · subst e; cases hr; simp only at hx; rw [hx] at hk
      obtain ⟨y, hy, hyf⟩ := Option.bind_eq_some_iff.mp hk.symm
      exact hs.held r' y f hy hyf
    · exact hs.held r' x f hr hx
  · have st_eq : ∀ g row, (write s a r nf).files g = some row →
        ∃ row0, s.files g = some row0 ∧ row.state = row0.state := by
      intro g row h
      rw [hf g] at h
      split_ifs at h
      · obtain ⟨row0, h0, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨row0, h0, rfl⟩
      · obtain ⟨row0, h0, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨row0, h0, rfl⟩
      · exact ⟨row, h, rfl⟩
    refine ⟨fun r' x g hr hx => ?_, fun g row h hst => ?_, fun g hg => ?_⟩
    · rw [hrec, Function.update_apply] at hr
      split_ifs at hr with e
      · subst e; cases hr; simp only at hx; subst hx
        have hcl : s.files g = some ⟨a, none, .stored⟩ := by simpa [claimable] using hc
        refine ⟨a, ?_⟩
        rw [hf g]; simp [hcl]
      · obtain ⟨u, hu⟩ := hs.held r' x g hr hx
        refine ⟨u, ?_⟩
        rw [hf g]
        have n1 : nf ≠ some g := by
          rintro rfl
          have hcl : s.files g = some ⟨a, none, .stored⟩ := by simpa [claimable] using hc
          rw [hu] at hcl; simp at hcl
        have n2 : (s.recs r).bind Rec.file ≠ some g := by
          intro ho
          obtain ⟨y, hy, hyf⟩ := Option.bind_eq_some_iff.mp ho
          obtain ⟨u', hu'⟩ := hs.held r y g hy hyf
          rw [hu] at hu'; exact e (Option.some.inj (FRow.mk.inj (Option.some.inj hu')).2.1)
        simp [n1, n2, hu]
    · obtain ⟨row0, h0, he⟩ := st_eq g row h
      rw [hb]; exact hs.stored g row0 h0 (he ▸ hst)
    · rw [hm] at hg
      obtain ⟨row0, h0, h1⟩ := hs.mem g hg
      have : ∃ row, (write s a r nf).files g = some row ∧ row.state = row0.state := by
        rw [hf g]; split_ifs <;> simp [h0]
      obtain ⟨row, h2, h3⟩ := this
      exact ⟨row, h2, h3 ▸ h1⟩

theorem inv_step (s : St) (hs : Inv s) (e : Step) : Inv (step s e) := by
  cases e with
  | begin a f =>
    simp only [step]; split_ifs with h
    · refine ⟨fun r x g hr hx => ?_, fun g row hg hst => ?_, fun g hg => ?_⟩
      · obtain ⟨u, hu⟩ := hs.held r x g hr hx
        have : g ≠ f := by rintro rfl; simp [h] at hu
        exact ⟨u, by simp [Function.update_apply, this, hu]⟩
      · simp only [Function.update_apply] at hg
        split_ifs at hg
        · cases hg; simp at hst
        · exact hs.stored g row hg hst
      · obtain ⟨row, h1, h2⟩ := hs.mem g hg
        have : g ≠ f := by rintro rfl; simp [h] at h1
        exact ⟨row, by simp [Function.update_apply, this, h1], h2⟩
    · exact hs
  | put f b =>
    simp only [step]
    rcases hf : s.files f with _ | row
    · exact hs
    · simp only
      split_ifs with hp
      · refine ⟨hs.held, fun g row' hg hst => ?_, hs.mem⟩
        simp only [Function.update_apply]
        split_ifs with e
        · rfl
        · exact hs.stored g row' hg hst
      · exact hs
  | store f =>
    simp only [step]
    rcases hf : s.files f with _ | row
    · exact hs
    · simp only
      split_ifs with hp
      · refine ⟨fun r x g hr hx => ?_, fun g row' hg hst => ?_, fun g hg => ?_⟩
        · obtain ⟨u, hu⟩ := hs.held r x g hr hx
          have : g ≠ f := by rintro rfl; rw [hu] at hf; cases hf; simp at hp
          exact ⟨u, by simp [setState, Function.update_apply, this, hu]⟩
        · simp only [setState, Function.update_apply] at hg
          split_ifs at hg with e
          · subst e; exact hp.2
          · exact hs.stored g row' hg hst
        · obtain ⟨row', h1, h2⟩ := hs.mem g hg
          have : g ≠ f := by rintro rfl; rw [h1] at hf; cases hf; rcases h2 with h2 | h2 <;> simp [h2] at hp
          exact ⟨row', by simp [setState, Function.update_apply, this, h1], h2⟩
      · exact hs
  | write a r nf => exact inv_write s hs a r nf
  | delete r =>
    simp only [step]
    rcases hr : s.recs r with _ | x
    · exact hs
    · refine ⟨fun r' y g hr' hy => ?_, hs.stored, hs.mem⟩
      simp only [Function.update_apply] at hr'
      split_ifs at hr' with e
      · subst e; cases hr'; exact hs.held r' x g hr hy
      · exact hs.held r' y g hr' hy
  | restore r =>
    simp only [step]
    rcases hr : s.recs r with _ | x
    · exact hs
    · refine ⟨fun r' y g hr' hy => ?_, hs.stored, hs.mem⟩
      simp only [Function.update_apply] at hr'
      split_ifs at hr' with e
      · subst e; cases hr'; exact hs.held r' x g hr hy
      · exact hs.held r' y g hr' hy
  | doom f =>
    simp only [step]
    rcases hf : s.files f with _ | row
    · exact hs
    · simp only
      split_ifs with hp
      · refine ⟨fun r x g hr hx => ?_, fun g row' hg hst => ?_, fun g hg => ?_⟩
        · obtain ⟨u, hu⟩ := hs.held r x g hr hx
          have : g ≠ f := by rintro rfl; rw [hu] at hf; cases hf; simp at hp
          exact ⟨u, by simp [setState, Function.update_apply, this, hu]⟩
        · simp only [setState, Function.update_apply] at hg
          split_ifs at hg with e
          · cases hg; simp at hst
          · exact hs.stored g row' hg hst
        · simp only [List.mem_cons] at hg
          by_cases e : g = f
          · subst e; exact ⟨{ row with state := .doomed }, by simp [setState], .inl rfl⟩
          · obtain ⟨row', h1, h2⟩ := hs.mem g (hg.resolve_left e)
            exact ⟨row', by simp [setState, Function.update_apply, e, h1], h2⟩
      · exact hs
  | wipe f =>
    simp only [step]
    split_ifs with hm
    · refine ⟨hs.held, fun g row hg hst => ?_, hs.mem⟩
      simp only [Function.update_apply]
      split_ifs with e
      · subst e
        obtain ⟨row', h1, h2⟩ := hs.mem g hm
        rw [h1] at hg; cases hg; rcases h2 with h2 | h2 <;> simp [h2] at hst
      · exact hs.stored g row hg hst
    · exact hs
  | drop f =>
    simp only [step]
    split_ifs with hm
    · rcases hf : s.files f with _ | row
      · exact hs
      · simp only
        obtain ⟨row0, h0, hd⟩ := hs.mem f hm
        rw [hf] at h0; cases h0
        refine ⟨fun r x g hr hx => ?_, fun g row' hg hst => ?_, fun g hg => ?_⟩
        · obtain ⟨u, hu⟩ := hs.held r x g hr hx
          have : g ≠ f := by rintro rfl; rw [hu] at hf; cases hf; simp at hd
          exact ⟨u, by simp [setState, Function.update_apply, this, hu]⟩
        · simp only [setState, Function.update_apply] at hg
          split_ifs at hg with e
          · cases hg; simp at hst
          · exact hs.stored g row' hg hst
        · by_cases e : g = f
          · subst e; exact ⟨{ row with state := .gone }, by simp [setState], .inr rfl⟩
          · obtain ⟨row', h1, h2⟩ := hs.mem g hg
            exact ⟨row', by simp [setState, Function.update_apply, e, h1], h2⟩
    · exact hs
  | erase r =>
    simp only [step]
    rcases hr : s.recs r with _ | x
    · exact hs
    · simp only
      split_ifs with hd
      · rcases hxf : x.file with _ | f
        · refine ⟨fun r' y g hr' hy => ?_, hs.stored, hs.mem⟩
          have hne : r' ≠ r := by rintro rfl; simp at hr'
          simp only [Function.update_of_ne hne] at hr'
          exact hs.held r' y g hr' hy
        · obtain ⟨u, hu⟩ := hs.held r x f hr hxf
          refine ⟨fun r' y g hr' hy => ?_, fun g row hg hst => ?_, fun g hg => ?_⟩
          · have hne : r' ≠ r := by rintro rfl; simp at hr'
            simp only [setOwner, Function.update_of_ne hne] at hr'
            obtain ⟨u', hu'⟩ := hs.held r' y g hr' hy
            have hgf : g ≠ f := by rintro rfl; rw [hu] at hu'; cases hu'; exact hne rfl
            exact ⟨u', by simp [setOwner, Function.update_of_ne hgf, hu']⟩
          · simp only [setOwner, Function.update_apply] at hg
            split_ifs at hg with e
            · subst e; exact hs.stored g _ hu rfl
            · exact hs.stored g row hg hst
          · obtain ⟨row, h1, h2⟩ := hs.mem g hg
            have hgf : g ≠ f := by rintro rfl; rw [hu] at h1; cases h1; rcases h2 with h2 | h2 <;> simp at h2
            exact ⟨row, by simp [setOwner, Function.update_of_ne hgf, h1], h2⟩
      · exact hs

theorem inv_run (s : St) (hs : Inv s) (es : List Step) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih _ (inv_step s hs e)

theorem inv_reach (es : List Step) : Inv (run init es) := inv_run _ inv_init es

/-! ### `download_le_read` -/

/-- Rule: "a download never returns bytes that the Rule of the owning record would hide: the download asks the same
Rule as the record's get, before any byte is read". It reads a file only when the get answers the record, and the
bytes it returns are those of the file that record holds. -/
theorem download_le_read (rule : Actor → RecId → Bool) (s : St) (p : Actor) (r : RecId) :
    ((download rule s p r).1 ≠ [] → (get rule s p r).isSome) ∧
    (∀ b, (download rule s p r).2 = .bytes b →
      ∃ x f, get rule s p r = some x ∧ x.file = some f ∧ s.bytes f = some b) := by
  unfold download
  rcases hg : get rule s p r with _ | x
  · simp
  · rcases hx : x.file with _ | f
    · simp [hx]
    · rcases hb' : s.bytes f with _ | b'
      · simp [hx, hb']
      · simp [hx, hb']

/-- In a reachable state of the atomic model (the get and `Open` in one step) the download answers bytes exactly
when the get answers a record holding a file: a download is allowed exactly when a get is, and it never finds a held
file without bytes. The real `Open` runs after the get's transaction: see the header's world paragraph. -/
theorem download_iff_get (rule : Actor → RecId → Bool) (es : List Step) (p : Actor) (r : RecId) :
    (∃ b, (download rule (run init es) p r).2 = .bytes b) ↔
      ∃ x f, get rule (run init es) p r = some x ∧ x.file = some f := by
  have hs := inv_reach es
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, f, h1, h2, -⟩ := (download_le_read rule _ p r).2 b hb
    exact ⟨x, f, h1, h2⟩
  · rintro ⟨x, f, hg, hx⟩
    have hrec : (run init es).recs r = some x := by
      unfold get at hg; split at hg
      · split_ifs at hg; cases hg; assumption
      · cases hg
    obtain ⟨u, hu⟩ := hs.held r x f hrec hx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs.stored f _ hu rfl)
    exact ⟨b, by simp [download, hg, hx, hb]⟩

/-- In the atomic model no reachable state answers `missing` (the real get and `Open` are two steps: the Go
answers a missing blob 404). -/
theorem no_missing (rule : Actor → RecId → Bool) (es : List Step) (p : Actor) (r : RecId) :
    (download rule (run init es) p r).2 ≠ .missing := by
  intro hm
  unfold download at hm
  rcases hg : get rule (run init es) p r with _ | x
  · simp [hg] at hm
  · rcases hx : x.file with _ | f
    · simp [hg, hx] at hm
    · have hrec : (run init es).recs r = some x := by
        unfold get at hg; split at hg
        · split_ifs at hg; cases hg; assumption
        · cases hg
      obtain ⟨u, hu⟩ := (inv_reach es).held r x f hrec hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((inv_reach es).stored f _ hu rfl)
      simp [hg, hx, hb] at hm

/-- The state of the examples: Alice (actor 1) uploads file 100 (bytes 42) and claims it for record 7. -/
def alice : List Step := [.begin 1 100, .put 100 42, .store 100, .write 1 7 (some 100)]

/-- Non-vacuity: a reader the Rule admits downloads Alice's bytes. -/
theorem serve_witness : download (fun _ _ => true) (run init alice) 2 7 = ([100], .bytes 42) := by decide

/-- Control: a route by file id (or a storage key), which skips the record. -/
def byFile (s : St) (f : FileId) : Resp :=
  match s.bytes f with
  | some b => .bytes b
  | none => .notFound

/-- Control (blob route; also `deleted_hidden`'s "bytes by key, ignoring the row"): the Rule hides record 7 from
actor 2, who reads its bytes by file id; after the delete z0 answers 404 and the route still serves them. -/
theorem blob_route_leaks :
    download (fun p _ => p = 1) (run init alice) 2 7 = ([], .notFound) ∧
    byFile (run init alice) 100 = .bytes 42 ∧
    download (fun _ _ => true) (run init (alice ++ [.delete 7])) 1 7 = ([], .notFound) ∧
    byFile (run init (alice ++ [.delete 7])) 100 = .bytes 42 := by
  decide

/-- Control: a signed URL is minted (file, expiry) while the Rule allows and served until it expires. -/
def signedServe (s : St) (now : Nat) (tok : FileId × Nat) : Resp :=
  if now < tok.2 then byFile s tok.1 else .notFound

/-- Control (signed URL after revoke): at minting the Rule allows actor 2; after the revoke z0 answers 404 and the
link minted before it serves the bytes until it expires. -/
theorem signed_url_after_revoke :
    download (fun _ _ => true) (run init alice) 2 7 = ([100], .bytes 42) ∧
    download (fun p _ => p = 1) (run init alice) 2 7 = ([], .notFound) ∧
    signedServe (run init alice) 30 (100, 60) = .bytes 42 := by
  decide

/-- Control: a download that opens the bytes before it asks the Rule. -/
def readThenAsk (rule : Actor → RecId → Bool) (s : St) (p : Actor) (r : RecId) : List FileId × Resp :=
  match (s.recs r).bind Rec.file with
  | none => ([], .notFound)
  | some f => ([f], if (get rule s p r).isSome then byFile s f else .notFound)

/-- Control ("before any byte is read"): it reads the bytes for an actor the Rule refuses. -/
theorem read_then_ask_reads :
    readThenAsk (fun p _ => p = 1) (run init alice) 2 7 = ([100], .notFound) ∧
    (get (fun p _ => p = 1) (run init alice) 2 7).isSome = false := by
  decide

/-! ### `deleted_hidden` -/

theorem write_bytes (s : St) (a : Actor) (r : RecId) (nf : Option FileId) : (write s a r nf).bytes = s.bytes := by
  rcases write_cases s a r nf with h | ⟨-, -, h⟩ | ⟨-, -, -, h, -⟩ <;> rw [h]

theorem write_recs_ne (s : St) (a : Actor) (r q : RecId) (nf : Option FileId) (h : q ≠ r) :
    (write s a r nf).recs q = s.recs q := by
  rcases write_cases s a r nf with e | ⟨-, -, e⟩ | ⟨-, -, -, -, -, e, -⟩
  · rw [e]
  · rw [e]; simp [Function.update_apply, h]
  · rw [e]; simp [Function.update_apply, h]

theorem write_deleted (s : St) (a : Actor) (r : RecId) (nf : Option FileId) (x : Rec) (hr : s.recs r = some x)
    (hd : x.deleted = true) : write s a r nf = s := by
  unfold write writeWith; simp [hr, hd]

/-- While record `r` is deleted and holds `f`, a step other than its restore and its erase changes neither. -/
theorem deleted_frozen (s : St) (hs : Inv s) (r : RecId) (f : FileId) (hr : s.recs r = some ⟨true, some f⟩)
    (e : Step) (he : e ≠ .restore r) (he' : e ≠ .erase r) :
    (step s e).recs r = some ⟨true, some f⟩ ∧ (step s e).bytes f = s.bytes f := by
  obtain ⟨u, hu⟩ := hs.held r _ f hr rfl
  cases e with
  | begin a g => simp only [step]; split_ifs <;> exact ⟨hr, rfl⟩
  | put g b =>
    simp only [step]
    rcases hg : s.files g with _ | row
    · exact ⟨hr, rfl⟩
    · simp only; split_ifs with hp
      · refine ⟨hr, ?_⟩
        have : f ≠ g := by rintro rfl; rw [hu] at hg; cases hg; simp at hp
        simp [Function.update_apply, this]
      · exact ⟨hr, rfl⟩
  | store g =>
    simp only [step]
    rcases s.files g with _ | row
    · exact ⟨hr, rfl⟩
    · simp only; split_ifs <;> exact ⟨hr, rfl⟩
  | write a q nf =>
    simp only [step]
    by_cases e : q = r
    · subst e; rw [write_deleted s a q nf _ hr rfl]; exact ⟨hr, rfl⟩
    · exact ⟨by rw [write_recs_ne s a q r nf (Ne.symm e)]; exact hr, by rw [write_bytes]⟩
  | delete q =>
    simp only [step]
    rcases hq : s.recs q with _ | x
    · exact ⟨hr, rfl⟩
    · refine ⟨?_, rfl⟩
      simp only [Function.update_apply]
      split_ifs with e
      · subst e; rw [hr] at hq; cases hq; rfl
      · exact hr
  | restore q =>
    have e : r ≠ q := fun h => he (h ▸ rfl)
    simp only [step]
    rcases s.recs q with _ | x
    · exact ⟨hr, rfl⟩
    · exact ⟨by simp [Function.update_apply, e, hr], rfl⟩
  | doom g =>
    simp only [step]
    rcases s.files g with _ | row
    · exact ⟨hr, rfl⟩
    · simp only; split_ifs <;> exact ⟨hr, rfl⟩
  | wipe g =>
    simp only [step]
    split_ifs with hm
    · refine ⟨hr, ?_⟩
      obtain ⟨row, h1, h2⟩ := hs.mem g hm
      have : f ≠ g := by rintro rfl; rw [hu] at h1; cases h1; rcases h2 with h2 | h2 <;> simp at h2
      simp [Function.update_apply, this]
    · exact ⟨hr, rfl⟩
  | drop g =>
    simp only [step]
    split_ifs
    · rcases s.files g with _ | row
      · exact ⟨hr, rfl⟩
      · exact ⟨hr, rfl⟩
    · exact ⟨hr, rfl⟩
  | erase q =>
    have e : r ≠ q := fun h => he' (h ▸ rfl)
    simp only [step]
    rcases hq : s.recs q with _ | x
    · exact ⟨hr, rfl⟩
    · simp only; split_ifs
      · rcases hxf : x.file with _ | g <;> exact ⟨by simp [setOwner, Function.update_apply, e, hr], rfl⟩
      · exact ⟨hr, rfl⟩

/-- Rule: "the file of a deleted record is not served, and a restored record serves it again". A deleted record's
download reads nothing and answers 404. In any run: a record holding `f` with bytes `b` is deleted, then ANY steps
but its restore and its erase (uploads, writes of other records, sweeps, erases of others), then restored: it holds `f` and serves `b` again. -/
theorem deleted_hidden (rule : Actor → RecId → Bool) (p : Actor) (r : RecId) :
    (∀ (s : St) (x : Rec), s.recs r = some x → x.deleted = true → download rule s p r = ([], .notFound)) ∧
    (∀ (es0 es : List Step) (f : FileId) (b : Blob),
      (run init es0).recs r = some ⟨false, some f⟩ → (run init es0).bytes f = some b →
      (∀ e ∈ es, e ≠ .restore r ∧ e ≠ .erase r) → rule p r = true →
      download rule (run (step (run init es0) (.delete r)) es) p r = ([], .notFound) ∧
      download rule (step (run (step (run init es0) (.delete r)) es) (.restore r)) p r = ([f], .bytes b)) := by
  refine ⟨fun s x hr hd => by simp [download, get, hr, hd], fun es0 es f b hr hb hes hp => ?_⟩
  set s := run init es0
  have hs1 : Inv (step s (.delete r)) := inv_step s (inv_reach es0) _
  have h1 : (step s (.delete r)).recs r = some ⟨true, some f⟩ := by simp [step, hr]
  have h1b : (step s (.delete r)).bytes f = some b := by simp only [step, hr]; exact hb
  have key : ∀ (es : List Step) (t : St), Inv t → t.recs r = some ⟨true, some f⟩ → t.bytes f = some b →
      (∀ e ∈ es, e ≠ .restore r ∧ e ≠ .erase r) → (run t es).recs r = some ⟨true, some f⟩ ∧ (run t es).bytes f = some b := by
    intro es
    induction es with
    | nil => intro t _ h1 h2 _; exact ⟨h1, h2⟩
    | cons e es ih =>
      intro t ht h1 h2 hes
      obtain ⟨k1, k2⟩ := deleted_frozen t ht r f h1 e (hes e (by simp)).1 (hes e (by simp)).2
      exact ih _ (inv_step t ht e) k1 (k2.trans h2) (fun e' he' => hes e' (by simp [he']))
  obtain ⟨k1, k2⟩ := key es _ hs1 h1 h1b hes
  set t := run (step s (.delete r)) es
  have hr2 : (step t (.restore r)).recs r = some ⟨false, some f⟩ := by simp [step, k1]
  have hb2 : (step t (.restore r)).bytes f = some b := by simp only [step, k1]; exact k2
  refine ⟨by simp [download, get, k1], ?_⟩
  simp [download, get, hr2, hb2, hp]

/-- Non-vacuity of `deleted_hidden`: record 7 (Alice's file 100, bytes 42) is deleted; Alice uploads 101, the sweep
dooms and wipes it and dooms nothing else it may (100 is held); record 7 restored serves 42. -/
theorem restore_witness :
    download (fun _ _ => true) (run init (alice ++ [.delete 7, .begin 1 101, .put 101 43, .store 101, .doom 100,
      .doom 101, .wipe 101, .drop 101])) 2 7 = ([], .notFound) ∧
    download (fun _ _ => true) (run init (alice ++ [.delete 7, .begin 1 101, .put 101 43, .store 101, .doom 100,
      .doom 101, .wipe 101, .drop 101, .restore 7])) 2 7 = ([100], .bytes 42) := by
  decide

/-! ### `committed_only` -/

/-- Rule: "bytes are readable only after the record's write that claimed them has committed". In a reachable state,
bytes a download returns are those of a file the record holds, whose row names that record as owner, stored. -/
theorem committed_only (rule : Actor → RecId → Bool) (es : List Step) (p : Actor) (r : RecId) (b : Blob)
    (h : (download rule (run init es) p r).2 = .bytes b) :
    ∃ x f u, (run init es).recs r = some x ∧ x.file = some f ∧
      (run init es).files f = some ⟨u, some r, .stored⟩ ∧ (run init es).bytes f = some b := by
  obtain ⟨x, f, hg, hx, hb⟩ := (download_le_read rule _ p r).2 b h
  have hrec : (run init es).recs r = some x := by
    unfold get at hg; split at hg
    · split_ifs at hg; cases hg; assumption
    · cases hg
  obtain ⟨u, hu⟩ := (inv_reach es).held r x f hrec hx
  exact ⟨x, f, u, hrec, hx, hu, hb⟩

/-- The state without file `f`. -/
def erase (s : St) (f : FileId) : St :=
  { s with files := Function.update s.files f none, bytes := Function.update s.bytes f none }

/-- Rule: "an upload with no claim is invisible to everyone but its uploader". In a reachable state, a file nobody
holds (any state) answers every download of an actor other than its uploader as if it did not exist, under any
Rule, and every claim of it by that actor, for any record, is refused (nothing changes). -/
theorem unclaimed_invisible (es : List Step) (f : FileId) (u : Actor) (st : FState)
    (h : (run init es).files f = some ⟨u, none, st⟩) (p : Actor) (hp : p ≠ u) :
    (∀ rule r, download rule (run init es) p r = download rule (erase (run init es) f) p r) ∧
    ∀ q, write (run init es) p q (some f) = run init es := by
  have hs := inv_reach es
  set s := run init es
  have nohold : ∀ q x, s.recs q = some x → x.file ≠ some f := by
    intro q x hq hx
    obtain ⟨u', hu'⟩ := hs.held q x f hq hx
    rw [h] at hu'; simp at hu'
  refine ⟨fun rule r => ?_, fun q => ?_⟩
  · have hg : get rule (erase s f) p r = get rule s p r := rfl
    unfold download; rw [hg]
    rcases hgr : get rule s p r with _ | x
    · rfl
    · have hrec : s.recs r = some x := by
        unfold get at hgr; split at hgr
        · split_ifs at hgr; cases hgr; assumption
        · cases hgr
      rcases hx : x.file with _ | g
      · simp [hx]
      · have : g ≠ f := fun e => nohold r x hrec (e ▸ hx)
        simp [hx, erase, Function.update_apply, this]
  · unfold write writeWith
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      obtain ⟨y, hy, hyf⟩ := Option.bind_eq_some_iff.mp h2.symm
      exact nohold q y hy hyf
    · exfalso
      have : s.files f = some ⟨p, none, .stored⟩ := by simpa [claimable] using h3
      rw [h] at this; exact hp (FRow.mk.inj (Option.some.inj this)).1.symm
    · rfl

/-- Non-vacuity: the uploader's claim of its stored file succeeds (record 7 holds file 100). -/
theorem uploader_claims :
    (run init [.begin 1 100, .put 100 42, .store 100]).files 100 = some ⟨1, none, .stored⟩ ∧
    (run init alice).recs 7 = some ⟨false, some 100⟩ := by
  decide

/-- Rule: "an upload with no claim is swept": doom, then wipe, then drop remove its bytes and its row. -/
theorem unclaimed_swept (s : St) (f : FileId) (u : Actor) (st : FState) (h : s.files f = some ⟨u, none, st⟩)
    (hst : st = .pending ∨ st = .stored) :
    (run s [.doom f, .wipe f, .drop f]).bytes f = none ∧
    (run s [.doom f, .wipe f, .drop f]).files f = some ⟨u, none, .gone⟩ := by
  simp [run, step, h, hst, setState]

/-- A chunk's statement at READ COMMITTED WITHOUT a lock, `INSERT … WHERE EXISTS (SELECT 1 FROM
z0_files WHERE id = $1 AND state = 'pending')`: the EXISTS reads the file row at the statement's snapshot `s0`, and
the bytes land in the state `s` it commits into. The foreign key's `FOR KEY SHARE` does not conflict with the doom,
which updates a non-key column. -/
def putStale (s0 s : St) (f : FileId) (b : Blob) : St :=
  match s0.files f with
  | some row => if row.state = .pending then { s with bytes := Function.update s.bytes f (some b) } else s
  | none => s

/-- **stale_put_outlives_wipe** (control). A pending upload; the sweep dooms it and wipes its
bytes; a chunk whose EXISTS read the row before the doom then lands; the sweep drops the row. The swept file keeps
bytes, against `unclaimed_swept`'s conclusion. The serial put at the stale put's place writes nothing, and one before
the doom is wiped. With `FOR SHARE` in the EXISTS the chunk holds the row until it commits, so the doom waits for it (and the
wipe, after the doom, sees its bytes), or the chunk re-reads `doomed` and writes nothing: the put is the model's
serial `put` at its commit, and every law here holds as stated. (The PostgreSQL adapter's foreign key cascade at the
drop would delete these chunks; the model's drop, and an object store, would not.) -/
theorem stale_put_outlives_wipe :
    (run (putStale (run init [.begin 1 5]) (run init [.begin 1 5, .doom 5, .wipe 5]) 5 7) [.drop 5]).bytes 5 =
      some 7 ∧
    (run (putStale (run init [.begin 1 5]) (run init [.begin 1 5, .doom 5, .wipe 5]) 5 7) [.drop 5]).files 5 =
      some ⟨1, none, .gone⟩ ∧
    (run init [.begin 1 5, .doom 5, .wipe 5, .put 5 7, .drop 5]).bytes 5 = none ∧
    (run init [.begin 1 5, .put 5 7, .doom 5, .wipe 5, .drop 5]).bytes 5 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, step, putStale, init, setState]

/-- Control: an object store keyed by the record (`record/field`), the bytes put at the final key before the
transaction. -/
def keyedDownload (rule : Actor → RecId → Bool) (s : St) (key : RecId → Option Blob) (p : Actor) (r : RecId) : Resp :=
  match get rule s p r with
  | none => .notFound
  | some _ => match key r with
    | some b => .bytes b
    | none => .notFound

/-- Control (put at the final key, then 40001): Alice's patch of record 7 puts new bytes 43 at the key of record 7
and aborts: no step. z0 serves the committed file's bytes 42 (the new upload 101 is unclaimed); the keyed store
serves 43, which no commit claimed. -/
theorem keyed_store_serves_aborted :
    download (fun _ _ => true) (run init (alice ++ [.begin 1 101, .put 101 43, .store 101])) 2 7 =
      ([100], .bytes 42) ∧
    keyedDownload (fun _ _ => true) (run init alice) (fun r => if r = 7 then some 43 else none) 2 7 = .bytes 43 := by
  decide

/-! ### `one_owner` -/

/-- Rule: "a file is claimed by at most one record at a time": in a reachable state two records holding one file
are one record. -/
theorem one_owner (es : List Step) (r₁ r₂ : RecId) (x₁ x₂ : Rec) (f : FileId)
    (h₁ : (run init es).recs r₁ = some x₁) (hf₁ : x₁.file = some f)
    (h₂ : (run init es).recs r₂ = some x₂) (hf₂ : x₂.file = some f) : r₁ = r₂ := by
  obtain ⟨u₁, k₁⟩ := (inv_reach es).held r₁ x₁ f h₁ hf₁
  obtain ⟨u₂, k₂⟩ := (inv_reach es).held r₂ x₂ f h₂ hf₂
  rw [k₁] at k₂; exact Option.some.inj (FRow.mk.inj (Option.some.inj k₂)).2.1

/-- A create claiming a file someone owns is refused. -/
theorem write_owned_refused (s : St) (a : Actor) (q : RecId) (f : FileId) (row : FRow) (hq : s.recs q = none)
    (hf : s.files f = some row) (ho : row.owner ≠ none) : write s a q (some f) = s := by
  unfold write writeWith
  have : claimable s a f = false := by
    simp only [claimable, hf, decide_eq_false_iff_not, Option.some.injEq]
    rintro rfl; exact ho rfl
  simp [hq, this]

/-- Rule: "16 concurrent claims, one wins", for any number: creates of fresh records by the uploader, each claiming
one stored unowned file, in any serial order: the first holds it, every other create is refused (its record is
not created). -/
theorem race_one_wins (s : St) (a : Actor) (f : FileId) (hf : s.files f = some ⟨a, none, .stored⟩)
    (r : RecId) (rs : List RecId) (hfresh : ∀ q ∈ r :: rs, s.recs q = none) (hnd : (r :: rs).Nodup) :
    (run s ((r :: rs).map fun q => .write a q (some f))).recs r = some ⟨false, some f⟩ ∧
    ∀ q ∈ rs, (run s ((r :: rs).map fun q => .write a q (some f))).recs q = none := by
  set s1 := write s a r (some f)
  have hc : claimable s a f = true := by simp [claimable, hf]
  have hr0 := hfresh r (by simp)
  have e1 : s1.recs = Function.update s.recs r (some ⟨false, some f⟩) := by
    simp [s1, write, writeWith, hr0, hc, setOwner]
  have f1 : s1.files f = some ⟨a, some r, .stored⟩ := by
    simp [s1, write, writeWith, hr0, hc, setOwner, hf]
  have rest : ∀ (l : List RecId), (∀ q ∈ l, s1.recs q = none) →
      run s1 (l.map fun q => .write a q (some f)) = s1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons q l ih =>
      intro hl
      simp only [List.map_cons, run, List.foldl_cons, step]
      rw [write_owned_refused s1 a q f _ (hl q (by simp)) f1 (by simp)]
      exact ih (fun q' h' => hl q' (by simp [h']))
  have hl : ∀ q ∈ rs, s1.recs q = none := by
    intro q hq
    have : q ≠ r := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hq)
    rw [e1, Function.update_apply, ite_eq_right_of_eq_false _ _ (eq_false this)]; exact hfresh q (by simp [hq])
  have hrun : run s ((r :: rs).map fun q => .write a q (some f)) = s1 := by
    simp only [List.map_cons, run, List.foldl_cons, step]
    exact rest rs hl
  rw [hrun]
  exact ⟨by rw [e1]; simp, hl⟩

/-- Witness of `race_one_wins` at 16: Alice uploads file 100, then 16 creates (records 0 to 15) claim it:
exactly one record holds it. -/
theorem sixteen_claims_one_wins :
    ((List.range 16).filter fun q =>
      ((run init (([.begin 1 100, .put 100 42, .store 100] : List Step) ++
        (List.range 16).map fun q => Step.write 1 q (some 100))).recs
        q).bind Rec.file = some 100).length = 1 := by
  decide

/-- Rule: "a claim by an actor other than the uploader is refused": in a reachable state it changes nothing. -/
theorem other_actor_refused (es : List Step) (f : FileId) (row : FRow) (hf : (run init es).files f = some row)
    (b : Actor) (hb : b ≠ row.uploader) (q : RecId) (hq : ∀ x, (run init es).recs q = some x → x.file ≠ some f) :
    write (run init es) b q (some f) = run init es := by
  unfold write writeWith
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    obtain ⟨y, hy, hyf⟩ := Option.bind_eq_some_iff.mp h2.symm
    exact hq y hy hyf
  · exfalso
    have : (run init es).files f = some ⟨b, none, .stored⟩ := by simpa [claimable] using h3
    rw [hf] at this; cases this; exact hb rfl
  · rfl

/-- Control: the claim's check read apart from its write (a SELECT, then an UPDATE without the condition): both
checks see the file unowned, then both writes land. It models that shape, not an isolation level: the one-statement
conditional UPDATE is safe even at READ COMMITTED. -/
def blindClaim (s : St) (r : RecId) (f : FileId) : St :=
  { setOwner s f (some r) with recs := Function.update s.recs r (some ⟨false, some f⟩) }

theorem split_claim_two_owners :
    claimable (run init [.begin 1 100, .put 100 42, .store 100]) 1 100 = true ∧
    ((blindClaim (blindClaim (run init [.begin 1 100, .put 100 42, .store 100]) 7 100) 8 100).recs 7 =
      some ⟨false, some 100⟩ ∧
     (blindClaim (blindClaim (run init [.begin 1 100, .put 100 42, .store 100]) 7 100) 8 100).recs 8 =
      some ⟨false, some 100⟩) ∧
    (run init [.begin 1 100, .put 100 42, .store 100, .write 1 7 (some 100), .write 1 8 (some 100)]).recs 8 =
      none := by
  decide

/-- Control: a claim with no `created_by` test. -/
def looseClaimable (s : St) (_ : Actor) (f : FileId) : Bool :=
  match s.files f with
  | some row => decide (row.owner = none ∧ row.state = .stored)
  | none => false

/-- Control (no uploader test): Mallory (actor 2) attaches Alice's unclaimed upload 100 to her own record 9 and
downloads Alice's bytes under the Rule "each actor reads its own record" (record 9 is Mallory's); z0 refuses the
claim. -/
theorem loose_claim_steals :
    download (fun p r => decide (p = 2 ∧ r = 9))
      (writeWith looseClaimable (run init [.begin 1 100, .put 100 42, .store 100]) 2 9 (some 100)) 2 9 =
      ([100], .bytes 42) ∧
    write (run init [.begin 1 100, .put 100 42, .store 100]) 2 9 (some 100) =
      run init [.begin 1 100, .put 100 42, .store 100] := by
  refine ⟨by decide, ?_⟩
  exact other_actor_refused [.begin 1 100, .put 100 42, .store 100] 100 ⟨1, none, .stored⟩ (by decide) 2 (by decide) 9
    (by intro x hx; simp [run, step, init, setState, Function.update_apply] at hx)

/-! ### `sweep_never_deletes_attached` -/

/-- Rule: "the sweep deletes only unattached, doomed files; a claim racing a sweep never leaves an attached file
without bytes". In a reachable state (any interleaving of claims, sweeps and erases) every held file is stored, names its
holder, and has bytes; every id the sweep may delete is doomed or gone and held by no record. -/
theorem sweep_never_deletes_attached (es : List Step) :
    (∀ r x f, (run init es).recs r = some x → x.file = some f →
      (∃ u, (run init es).files f = some ⟨u, some r, .stored⟩) ∧ ((run init es).bytes f).isSome) ∧
    (∀ f ∈ (run init es).mem, (∃ row, (run init es).files f = some row ∧ (row.state = .doomed ∨ row.state = .gone)) ∧
      ∀ r x, (run init es).recs r = some x → x.file ≠ some f) := by
  have hs := inv_reach es
  refine ⟨fun r x f hr hx => ?_, fun f hf => ⟨hs.mem f hf, fun r x hr hx => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hs.held r x f hr hx
    exact ⟨⟨u, hu⟩, hs.stored f _ hu rfl⟩
  · obtain ⟨u, hu⟩ := hs.held r x f hr hx
    obtain ⟨row, h1, h2⟩ := hs.mem f hf
    rw [hu] at h1; cases h1; rcases h2 with h2 | h2 <;> simp at h2

/-- Controls of the sweep: steps beside z0's. -/
inductive CStep
  | z (e : Step)
  | pick (f : FileId)
  | outboxDel (f : FileId)
  | eraseKeep (r : RecId)

def cstep (s : St) : CStep → St
  | .z e => step s e
  | .pick f => match s.files f with
    | some row => if row.owner = none then { s with mem := f :: s.mem } else s
    | none => s
  | .outboxDel f => { s with bytes := Function.update s.bytes f none }
  | .eraseKeep r => { s with recs := Function.update s.recs r none }

def crun (s : St) (es : List CStep) : St := es.foldl cstep s

/-- Control (no doom): the sweep lists file 100 as unowned without dooming it, Alice's claim for record 7 commits,
the sweep deletes the bytes: record 7 holds a file without bytes, its download answers `missing`. With z0's doom
the same claim is refused. -/
theorem sweep_without_doom_loses_bytes :
    let s := crun init [.z (.begin 1 100), .z (.put 100 42), .z (.store 100), .pick 100, .z (.write 1 7 (some 100)),
      .z (.wipe 100)]
    s.recs 7 = some ⟨false, some 100⟩ ∧ s.bytes 100 = none ∧
    download (fun _ _ => true) s 1 7 = ([100], .missing) ∧
    (run init [.begin 1 100, .put 100 42, .store 100, .doom 100, .write 1 7 (some 100), .wipe 100]).recs 7 = none := by
  decide

/-- Control (FINDING: the outbox deletes released bytes): record 7 holds file 100, a patch replaces it by 101 and
releases 100 (owner NULL, still `stored`); before the outbox handler runs, Alice claims 100 again for record 8; the
handler deletes the bytes of 100: record 8 holds a file without bytes. -/
theorem outbox_delete_loses_bytes :
    let s := crun init ((alice ++ ([.begin 1 101, .put 101 43, .store 101, .write 1 7 (some 101),
      .write 1 8 (some 100)] : List Step)).map CStep.z ++ [.outboxDel 100])
    s.recs 8 = some ⟨false, some 100⟩ ∧ download (fun _ _ => true) s 1 8 = ([100], .missing) := by
  decide

/-! ### `erase_releases` -/

/-- Rule: "an erase releases the record's files". In a reachable state the erase of a deleted record holding
`f` removes the record and releases `f` in the same step: `f` stays stored with its bytes, owner NULL, held by no
record, so the sweep's doom, wipe and drop remove it. The erase of a record that is not deleted changes nothing. -/
theorem erase_releases (es : List Step) (r : RecId) (f : FileId) (hr : (run init es).recs r = some ⟨true, some f⟩) :
    (step (run init es) (.erase r)).recs r = none ∧
    (∃ u, (step (run init es) (.erase r)).files f = some ⟨u, none, .stored⟩) ∧
    (step (run init es) (.erase r)).bytes f = (run init es).bytes f ∧ ((run init es).bytes f).isSome ∧
    (∀ q x, (step (run init es) (.erase r)).recs q = some x → x.file ≠ some f) ∧
    (run (step (run init es) (.erase r)) [.doom f, .wipe f, .drop f]).bytes f = none ∧
    ∀ (s : St) (q : RecId) (x : Rec), s.recs q = some x → x.deleted = false → step s (.erase q) = s := by
  obtain ⟨u, hu⟩ := (inv_reach es).held r _ f hr rfl
  have hf : (step (run init es) (.erase r)).files f = some ⟨u, none, .stored⟩ := by
    simp [step, hr, setOwner, hu]
  have hs : Inv (step (run init es) (.erase r)) := inv_step _ (inv_reach es) _
  refine ⟨by simp [step, hr], ⟨u, hf⟩, by simp [step, hr, setOwner], (inv_reach es).stored f _ hu rfl,
    fun q x hq hx => ?_, (unclaimed_swept _ f u .stored hf (.inr rfl)).1, fun s q x hq hd => by simp [step, hq, hd]⟩
  obtain ⟨u', hu'⟩ := hs.held q x f hq hx
  rw [hf] at hu'; simp at hu'

/-- Non-vacuity of `erase_releases`: record 7 holds Alice's file 100 (bytes 42); it is deleted and erased; the sweep
dooms, wipes and drops 100; record 7 is gone and so are the bytes. -/
theorem erase_witness :
    let s := run init (alice ++ [.delete 7, .erase 7, .doom 100, .wipe 100, .drop 100])
    s.recs 7 = none ∧ s.bytes 100 = none ∧ s.files 100 = some ⟨1, none, .gone⟩ := by
  decide

/-- Control (an erase that does not release): record 7 is deleted and removed with file 100 still naming it as owner;
the sweep's doom refuses an owned file, so the bytes outlive the record forever. z0's erase releases (above). -/
theorem erase_without_release_keeps_bytes :
    let s := crun init ((alice ++ ([.delete 7] : List Step)).map CStep.z ++
      [.eraseKeep 7, .z (.doom 100), .z (.wipe 100), .z (.drop 100)])
    s.recs 7 = none ∧ s.bytes 100 = some 42 ∧ s.files 100 = some ⟨1, some 7, .stored⟩ := by
  decide

/-! ## `inline_safe` -/

inductive CType
  | jpeg
  | png
  | webp
  | gif
  | svg
  | html
  | pdf
  | other (mime : String)
deriving DecidableEq

/-- The raster allowlist. -/
def raster : CType → Bool
  | .jpeg | .png | .webp | .gif => true
  | _ => false

inductive Disp
  | inline
  | attachment
deriving DecidableEq

/-- The headers that matter: Content-Type, Content-Disposition, `nosniff`, the sandbox CSP. -/
structure Hdr where
  ctype : CType
  disp : Disp
  nosniff : Bool
  sandbox : Bool
deriving DecidableEq

inductive Route
  | download
  | «open»
deriving DecidableEq

inductive Ans
  | ok (h : Hdr)
  | refuse (code : Nat)
deriving DecidableEq

/-- z0's headers from the route, the STORED type and the file name. -/
def serve : Route → CType → String → Ans
  | .download, t, _ => .ok ⟨t, .attachment, true, true⟩
  | .open, t, _ => if raster t then .ok ⟨t, .inline, true, true⟩ else .refuse 406

/-- Rule: "inline display only for the raster allowlist; every other type is an attachment with nosniff and the
stored type, never a type derived from the file name". -/
theorem inline_safe (rt : Route) (t : CType) (n : String) (h : Hdr) (hs : serve rt t n = .ok h) :
    h.nosniff = true ∧ h.sandbox = true ∧ h.ctype = t ∧ (h.disp = .inline → raster t = true) ∧
    (raster t = false → h.disp = .attachment) ∧ ∀ n', serve rt t n' = serve rt t n := by
  cases rt <;> simp only [serve] at hs
  · cases hs; simp [serve]
  · split_ifs at hs with hr
    · cases hs; simp [serve, hr]

theorem svg_html_never_inline (rt : Route) (n : String) (h : Hdr) :
    (serve rt .svg n = .ok h → h.disp = .attachment) ∧ (serve rt .html n = .ok h → h.disp = .attachment) :=
  ⟨fun hs => (inline_safe rt _ n h hs).2.2.2.2.1 rfl, fun hs => (inline_safe rt _ n h hs).2.2.2.2.1 rfl⟩

/-- Non-vacuity: `/open` of a PNG is inline; `/open` of an SVG is 406; `/download` of a PNG is an attachment. -/
theorem open_png_inline :
    serve .open .png "a.png" = .ok ⟨.png, .inline, true, true⟩ ∧ serve .open .svg "a.svg" = .refuse 406 ∧
    serve .download .png "a.png" = .ok ⟨.png, .attachment, true, true⟩ := by
  decide

/-- Control: `http.ServeContent` alone: the type from the name's extension, no Content-Disposition (the browser
renders inline), no `nosniff`. -/
def serveContent (_ : Route) (_ : CType) (ext : String) : Ans :=
  .ok ⟨if ext = "svg" then .svg else if ext = "html" then .html else .other "application/octet-stream", .inline,
    false, false⟩

theorem serve_content_by_name :
    serveContent .download .png "svg" = .ok ⟨.svg, .inline, false, false⟩ := by
  decide

/-- Control: an allowlist `image/*`, SVG included. -/
def servePrefix : Route → CType → String → Ans
  | .download, t, _ => .ok ⟨t, .attachment, true, true⟩
  | .open, t, _ => if raster t ∨ t = .svg then .ok ⟨t, .inline, true, true⟩ else .refuse 406

theorem image_prefix_inlines_svg : servePrefix .open .svg "a.svg" = .ok ⟨.svg, .inline, true, true⟩ := by
  decide

/-! ## `upload_not_in_transaction` -/

section Upload

variable {C : Type}

inductive Ev (C : Type)
  | read (c : C)
  | begin
  | commit
  | abort
deriving DecidableEq

/-- One chunk's transaction, retried: an attempt `true` commits, `false` aborts (40001); no attempt left fails. -/
def chunkTx : List Bool → List (Ev C) × Bool
  | [] => ([], false)
  | true :: _ => ([.begin, .commit], true)
  | false :: as => (.begin :: .abort :: (chunkTx as).1, (chunkTx as).2)

/-- z0's upload: read chunk `i` from the body, then its transaction; the chunks stored, the trace, success. -/
def upload : List C → List (List Bool) → List C × List (Ev C) × Bool
  | [], _ => ([], [], true)
  | c :: cs, atts =>
    if (chunkTx (C := C) (atts.headD [])).2 then
      ((c :: (upload cs atts.tail).1), .read c :: (chunkTx (atts.headD [])).1 ++ (upload cs atts.tail).2.1,
        (upload cs atts.tail).2.2)
    else ([], .read c :: (chunkTx (atts.headD [])).1, false)

def reads (t : List (Ev C)) : List C := t.filterMap fun
  | .read c => some c
  | _ => none

/-- No read of the body between a begin and its commit or abort. -/
def NoReadIn : Bool → List (Ev C) → Prop
  | _, [] => True
  | inTx, .read _ :: t => inTx = false ∧ NoReadIn inTx t
  | _, .begin :: t => NoReadIn true t
  | _, .commit :: t => NoReadIn false t
  | _, .abort :: t => NoReadIn false t

theorem chunkTx_noRead (as : List Bool) (rest : List (Ev C)) (h : NoReadIn false rest) :
    NoReadIn false ((chunkTx (C := C) as).1 ++ rest) := by
  induction as with
  | nil => simpa [chunkTx]
  | cons b as ih => cases b <;> simpa [chunkTx, NoReadIn]

theorem reads_chunk (as : List Bool) (t : List (Ev C)) : reads ((chunkTx (C := C) as).1 ++ t) = reads t := by
  induction as with
  | nil => rfl
  | cons b as ih => cases b
                    · exact ih
                    · rfl

/-- Rule: "the request body is never read inside the SERIALIZABLE transaction, and a retry never re-reads a
consumed body: the transaction of a chunk commits or aborts as a unit". Under any aborts: no read inside a
transaction; the chunks read are a prefix of the body (each once, in order); the chunks stored are a prefix of the
body, the whole body when the upload succeeds. -/
theorem upload_not_in_transaction (body : List C) (atts : List (List Bool)) :
    NoReadIn false (upload body atts).2.1 ∧ reads (upload body atts).2.1 <+: body ∧
    (upload body atts).1 <+: body ∧ ((upload body atts).2.2 = true → (upload body atts).1 = body) := by
  induction body generalizing atts with
  | nil => simp [upload, NoReadIn, reads]
  | cons c cs ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih atts.tail
    unfold upload
    split_ifs with h
    · dsimp only
      refine ⟨⟨rfl, chunkTx_noRead _ _ i1⟩, ?_, List.cons_prefix_cons.mpr ⟨rfl, i3⟩, fun hs => by rw [i4 hs]⟩
      change c :: reads ((chunkTx (C := C) (atts.headD [])).1 ++ (upload cs atts.tail).2.1) <+: c :: cs
      rw [reads_chunk]; exact List.cons_prefix_cons.mpr ⟨rfl, i2⟩
    · dsimp only
      have hn := chunkTx_noRead (C := C) (atts.headD []) [] trivial
      have hr := reads_chunk (C := C) (atts.headD []) []
      rw [List.append_nil] at hn hr
      refine ⟨⟨rfl, hn⟩, ?_, List.nil_prefix, fun hs => by simp at hs⟩
      change c :: reads (chunkTx (C := C) (atts.headD [])).1 <+: c :: cs
      rw [hr]; exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

end Upload

/-- Control: one transaction for the whole upload, reading the body inside it. An attempt `some k` reads `k` chunks
of what is left of the stream and aborts; `none` reads the rest and commits what it read. -/
def wholeRetry : List Nat → List (Option Nat) → List Nat × List (Ev Nat) × Bool
  | _, [] => ([], [], false)
  | rest, none :: _ => (rest, .begin :: rest.map .read ++ [.commit], true)
  | rest, some k :: atts =>
    ((wholeRetry (rest.drop k) atts).1, .begin :: (rest.take k).map .read ++ .abort :: (wholeRetry (rest.drop k) atts).2.1,
      (wholeRetry (rest.drop k) atts).2.2)

/-- Control (the prototype's finding): the body [1, 2]; the first attempt reads chunk 1 and aborts on 40001, the
retry reads what is left and commits: a success that stored [2], with reads inside the transaction. z0's upload
under one abort per chunk stores [1, 2]. -/
theorem whole_retry_truncates :
    (wholeRetry [1, 2] [some 1, none]).1 = [2] ∧ (wholeRetry [1, 2] [some 1, none]).2.2 = true ∧
    ¬ NoReadIn false (wholeRetry [1, 2] [some 1, none]).2.1 ∧
    upload [1, 2] [[false, true], [false, true]] = ([1, 2],
      [.read 1, .begin, .abort, .begin, .commit, .read 2, .begin, .abort, .begin, .commit], true) := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  simp [wholeRetry, NoReadIn]

end Z0laws.Files

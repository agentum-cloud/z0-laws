import Mathlib.Tactic
import Z0laws.Tokens

/-!
# Chunks: the long housekeeping writers committed chunk by chunk

The change: the retention erase, identity's prunes and the end of a client's grants each commit one bounded
transaction per chunk instead of one transaction per pass, so a reader sees a pass half done, and a crash leaves it
half done until the next pass. Three laws as they stood speak of a whole pass; this module states the first for a
part, says where the second holds, and replaces the third's one transaction by a mark.

## 1. The retention erase of token rows, a part at a time

`Tokens.erase_window_keeps_reuse` speaks of `eraseRows (eraseDue w te)`: every due row erased at once. A chunked pass
erases a part of the due rows (`P`, any predicate under `eraseDue w te`), and several chunks compose
(`eraseRows_eraseRows`: two chunks are one erase of either's rows). `erase_part_keeps_reuse`: after ANY part, a used
refresh row that is not due is found and its replay revokes the family, as after the whole pass. With
`Tokens.eraseDue_mono`, chunks at the instants `te₁ ≤ … ≤ teₖ ≤ t` erase a part of `eraseDue w teₖ`, so a
presentation between two chunks is covered by the chunk before it.

## 2. The prune of session records, a chunk at a time

`IdentityPredicates.prune_leaves_live` speaks of the whole prune (`.prune idle` at `t`): after it, every listed record
has a live row at `t`. A chunk that picks fewer than its limit picks every record due at its snapshot, so it IS that
step on its pre-state, and the law holds after it; a chunk before it deletes only records with no live row
(`IdentityPredicates.not_hit_of_live`), each already refused by every verifier. Go: a `pruneLive` pass loops, each chunk
its own transaction re-reading its pick with the pass's one idle value, until a chunk picks fewer than `n`.

## 3. A changed client document: the mark first, then the grants by chunks

The rule as it stood (`OAuthSpec.doc_change_revokes_grants`, `doc_change_no_code`; control
`OAuthSpec.doc_change_keeps_grant`): when the provider finds a client's metadata document changed, every grant and
token of the client is withdrawn in ONE transaction, and `/authorize` never answers a code on such a grant: the person
consents to the new document. That law is now the state after this module's pass; this module covers every state
during it. The readers of a grant read only the grant's own row (`revoked_at`, `deleted_at`, the person's cut), and a
token's verifier only the token's row. Ended chunk by chunk with nothing else, a grant not yet ended still answers a
code with no new consent, and a token on it still works (`unread_mark_keeps_code`, `tokens_by_chunk_live`); a refused
chunk would leave that for good.

The design this module proves: ONE first transaction stores the changed document, raises the client's mark and ends
every token that carries the client's id; then the grants at or below the mark are ended by chunks, each its own
transaction (the engine's set delete), each re-reading what it ends. Every reader of a grant reads the mark, the account page's list
of grants too; a consent over a grant at or below the mark ends that grant and makes a new one, as a cut does
(`Offboard.grant_widen_witness`): a stale grant is never widened, so no scope consented to the old document reaches a
code.

Model. A grant: its id, its client, its stamp `made` (the instant of its last consent, written by the writer's clock:
any value, NOT the serial order), its scopes `sc`, and whether it is ended. A token: the grant it hangs on, its
client, the scopes it carries, ended or not. The client's mark `mark c` (an instant). Events, one SERIALIZABLE
transaction each, in their serial order:
* `mark c t` (`markW`): the client's mark becomes `max OLD (max t (stampMax + 1))`, `stampMax` the largest stamp of
  the client's grants read in the transaction (the floor: a grant stamped by a replica whose clock leads stays at or
  below it); every token of the client ends (the one `UPDATE token ... WHERE client_id`).
* `chunk c ids` (`chunkW`): ends the grants of the client named in `ids` that are still live and at or below the mark
  (`picked`, re-read in the chunk's transaction), and the tokens hanging on them (the edge's cascade). A refused chunk
  writes nothing: `ids = []`.
* `consent gid c τ sc` (`consentW`): a person's consent for the client stamped `τ` with the scopes `sc`: refused at or
  below the mark; over a live grant `gid` of the client above the mark it widens it (re-stamped, the scopes joined, as
  the Go's widen keeps the stored ones); over one at or below the mark it ends it with its tokens and makes the grant
  anew with `sc` alone (in the Go a new row with a new id; here the same id, the old row ended); else it makes it.
* `issue gid` (`issueW`): a code or a refresh: a token on the grant `gid`, carrying its scopes, when it is usable.
* `drop c t` (`dropW`): the hourly prune deletes the client's mark (read as none, `0`: `unmark`) when, read in its own
  transaction, the mark is before `t` and no live grant of the client is at or below it (`pick` empty).
`usable`: not ended, and its stamp above its client's mark; `listed` (what the account page's list of a person's
grants, `grantsSQL`, shows as live): the same read. The flags of `Cfg` off are the controls' designs: `readMark` (the readers read the mark), `listMark` (the account
page's list reads it), `floor`, `endTokens` (the first transaction ends the tokens), `refuseAtMark`, `endStale` (a consent over a
stale grant makes it anew; off, it widens it as `writeGrant` does today), `dropReads` (the delete reads its condition in
its own transaction).

Laws (`design`, every flag on). Every run below may hold deletes of marks, this client's included.
* `above_mark_new`: after the mark and ANY later run (chunks of any part, refused ones, consents, issues, other
  clients' marks, deletes of marks), every live grant of the client stamped above its mark carries the stamp of a
  consent of that run, and each of its scopes was asked by a consent of that run (`stamps c es`, `scopes c es`). The
  proof's invariant (`Phase`): while the mark stands, every grant at or below the stamps before it or new; once the
  delete has run, every live grant new (`New`), kept by every transaction (`new_step`).
* `marked_needs_new_consent`: so every usable grant of the client does: no consent of before, and no scope consented
  to the old document, answers a code, at every state of the pass, half done or stopped.
* `marked_unlisted`: and every grant the account page's list shows as live does: a grant at or below the mark is not
  listed there (the client mark's analogue of `Offboard.CutInv`, by a read predicate rather than a delete).
* `old_tokens_ended`: after the mark and any later run, every token of the client that existed before the mark is
  ended (a token issued later hangs on a usable grant, so on a new consent).
* `chunk_pick`: a chunk leaves exactly the picked grants it did not name: a chunk run twice, or over ended grants,
  ends nothing more (idempotent), and the next pass resumes from what is left.
* `pass_converges`: the pass that ends the first `n ≥ 1` picked grants a chunk at a time leaves nothing picked after
  as many chunks as there were picked grants, from ANY state (a pass begun after a crash or a refusal included).
* `pick_steady`: no transaction but a new mark of the client adds to what is picked: a consent racing the pass is
  above the mark (refused at or below it) and ends what it replaces, so no chunk ends it; the delete runs only when
  nothing is picked and leaves nothing picked. With `chunk_pick` this is the pass's convergence while other writers act
  between its chunks (not stated as one theorem).
* `drop_same_reads`: once no live grant of the client is at or below its mark, every read of a grant answers the same
  with the mark and without it: usable (the code's issue, the refresh), listed, picked, widened.
* `drop_same_step`: so every transaction writes the same grants and tokens with the mark and without it, but one: a
  consent to the client stamped at or below the deleted mark (a lagging clock) is refused with it and accepted
  without it (`drop_admits_lagging_consent`). That consent is serialized after the raise, so it is new, and
  `above_mark_new` holds through it; the difference is liveness only.
* `drop_same_raise`: a later raise at an instant not before the deleted mark writes the same mark. A raise whose
  transaction began before the delete's can serialize after it with an earlier instant and write a lower mark; the
  floor still puts every grant existing at that raise at or below it, so only a consent stamped later, between the
  two marks, answers differently: the lagging consent above, liveness only.
* The same for a whole run after the delete (not stated as one theorem): it follows from `drop_same_step`,
  `drop_same_reads` and `pick_steady`.
Witnesses: `marked_witness` (an old grant refused before any chunk; a consent after the mark makes it anew with the
new scopes only, and a chunk listed before it that names the grant leaves the new one). Controls:
`unread_mark_keeps_code` (`readMark` off: after the mark and a chunk of one grant, the other grant answers a code),
`unlisted_mark_lists_old` (`listMark` off: the other grant is listed as live), `restamp_carries_old_scope` (`endStale`
off: a consent to the new document widens the stale grant and its code carries the scope consented to the old one),
`tokens_by_chunk_live` (`endTokens` off: a token of a grant not yet ended is live after the mark),
`mark_without_floor_keeps` (`floor` off: a grant stamped by a leading clock stays usable after the mark),
`consent_below_mark_grows_pick` (`refuseAtMark` off: a consent at or below the mark adds to the pass's work),
`drop_unread_revives` (`dropReads` off: a delete whose condition was read before a second raise erases the new mark,
and a grant consented to the second document answers a code). Witness of the delete: `drop_admits_lagging_consent`
(refused while a grant is live at or below the mark and at an instant not after it; run once the pass is done).

What the Go must satisfy (the Go test list):
- [ ] the mark lives where the person's cut lives: a row of the module's own schema, erased only by the prune's
  delete below (never while a live grant of the client is at or below it), the table `identity.client_marks (client_id text PRIMARY KEY, consents_after timestamptz NOT NULL)`,
  read by `identity.client_mark(client_id)` (the shape of `identity.cut`: `coalesce(consents_after, '-infinity')`),
  never on a `client_metadata` row (a drop, an eviction, the cache's prune or core's retention would lose it, and a
  lost mark reads as none); test: the document row evicted and erased in the middle of the pass, the old grants
  still refused and unlisted;
- [ ] the changed (or mismatched) document's first transaction, SERIALIZABLE: the document stored, the mark upserted
  to `greatest(OLD, now(), max(updated_at of the client's grants) + 1µs)` (never lowered; the aggregate is read in
  that transaction), and every token carrying the client's id ended; no grant is ended in it
  (`marked_needs_new_consent`, `old_tokens_ended`);
- [ ] `grantStale` gains `OR oauth_grants.updated_at <= identity.client_mark(oauth_grants.client_id)`, so every reader
  that uses it reads the mark in SQL in its own transaction: the live-grant read of `/authorize` and of the code's
  issue, `writeGrant`, and `grantsSQL` (the account page's list: `marked_unlisted`) (`readMark`, `listMark`);
- [ ] `writeGrant` over a stale grant (at or below the person's cut or the client's mark) ends it in its own
  transaction with the engine's delete (the cascade to its tokens) and creates a new grant with the asked scopes; it
  never widens it, so `recordScopes` reads no stored scope of a stale grant (`endStale`,
  `restamp_carries_old_scope`); a consent stamped at or below the mark is refused (`refuseAtMark`); that delete runs
  inside `writeGrant`'s transaction as the handler for the person (`z0.AsHandlerFor`), so the rows of oauth_grant judge
  it for the handler, as a cut's delete is judged; a row that refuses it fails the consent, which succeeds once the
  pass's chunk has ended the grant (liveness only, never a stale grant widened);
- [ ] the isolation where each writer races the mark's raise, each SERIALIZABLE (retried on 40001/40P01): the consent
  (`writeGrant`) reads the mark and writes a grant row the raise's aggregate reads: without it, a write skew lets a
  consent that read the old mark commit a stamp the floor never saw, above the mark (the consent to the old
  document usable); the code's issue reads the mark (through `grantStale`) and inserts a token row the raise's
  `UPDATE token ... WHERE client_id` reads: without it, a token inserted after the raise's snapshot lives; the
  token's rotation (refresh) reads its parent row, which the raise updates, and inserts a pair in the raise's
  predicate: without it, the new pair escapes the raise. Tests: a consent racing the raise is one 40001 and the retry
  is refused at the mark or makes a grant above it; a code's issue racing the raise is one 40001 and the retry is
  refused or its code ended; a refresh racing the raise is one 40001 and the new pair ended;
- [ ] the stamp the mark compares is `updated_at`, written by a consent alone: the grant's Hook refuses every write but
  the handler's create and widen, every member is Immutable and `NoRestore` holds, so no patch or use raises it (the
  model's only writer of `made` is `consent`); test: a PATCH of a stale grant is refused and leaves `updated_at` as it
  was;
- [ ] each chunk is its own transaction: it re-reads the grants of the client still live at or below the mark, at most
  `n`, and ends them with the engine's set delete (rows, Hook, outbox row each, the cascade to their tokens); a
  refused chunk is logged and the pass stops; the hourly prune resumes it in a step of its own (the predicate of
  `picked`), not as a disjunct of `grantsToPrune`, so `Offboard.prune_idle` stays as stated (`chunk_pick`,
  `pass_converges`);
- [ ] tests: a client with three grants and their tokens, chunks of one, the second chunk refused by a row: every
  `/authorize` of the three persons shows the consent page, every old refresh and access token is refused, the account page
  shows none of the three, and the next prune ends the rest; a consent to the new document after the mark answers a
  code with its own scopes only and no later chunk ends it;
- [ ] the hourly prune deletes a client's mark in a step of its own: `DELETE FROM identity.client_marks m WHERE
  m.consents_after < now() AND NOT EXISTS (SELECT 1 FROM oauth_grants g WHERE g.client_id = m.client_id AND <g live>
  AND g.updated_at <= m.consents_after)`, `<g live>` the very predicate `picked` reads (not ended: the chunk's own
  test), in a SERIALIZABLE transaction retried on 40001/40P01 (a read decides a write); a failure leaves the mark for
  the next hour (liveness only). The anomaly it rules out: a raise that commits between the delete's read and its write
  is lost, and a grant consented to the document before that raise answers a code (`drop_unread_revives`). Under
  SERIALIZABLE the raise and the delete write the same row: the second is one 40001 and its retry reads the new mark
  (`dropW`, `drop_same_reads`, `drop_same_step`, `above_mark_new` through deletes). Tests: (a) a client whose pass is
  done and whose mark is past: the prune deletes it, and before and after it every `/authorize`, code, refresh and the
  account page answer the same, the old refresh and access tokens stay refused; (b) one live grant at or below the
  mark (a chunk refused by a row): the mark stays; a grant stale by the person's cut but not ended, at or below the
  mark: the mark stays; (c) the mark ahead of `now()` (the floor): it stays; (d) a raise
  racing the delete (both open, the raise commits first): the delete is one 40001, its retry keeps the new mark, and
  the grants at or below it stay refused; (e) a consent and a chunk racing the delete: each order commits or retries,
  and the answers match the serial order; (f) after the delete a new document change raises a mark at `now()` that
  refuses every grant before it;
- [ ] the docs say what the delete changes: a consent stamped at or below the deleted mark (a lagging clock) is
  accepted after it (`drop_admits_lagging_consent`), and a raise that began before the delete but commits after it
  can write a mark below the deleted one, which accepts such a consent too (`drop_same_raise`); nothing else answers
  differently;
- [ ] the docs say what the floor costs: when a leading clock stamped a grant of the client, the mark is ahead of the
  database's `now()` and every consent to the client is refused until the clocks pass it (liveness only, bounded by
  the clock skew).

Not modelled: the audiences and kinds of a grant; the person's cut (`Offboard`); who may end a grant (the rows: the
engine's set delete is `SetWrite.handler_set_exact` per chunk); the document's content; the outbox. Core's GET
/oauth_grants (the engine's list, which does not read `grantStale`) still shows a grant at or below the mark until the
pass ends it; such a grant is unusable, refused at the code's issue and at the refresh. `OAuthSpec.doc_change_revokes_grants`
holds once the pass completes: a chunk that a row of the app keeps refusing leaves its grants unusable and off the
account page's list, but never revoked, until the row lets the pass (or the prune's resume) end them.
-/

namespace Z0laws.Chunks

open Z0laws.Tokens

/-- Two chunks of the erase are one erase of the rows either picks. -/
theorem eraseRows_eraseRows (P Q : Row → Bool) (s : St) :
    eraseRows P (eraseRows Q s) = eraseRows (fun z => P z || Q z) s := by
  simp only [eraseRows, List.filter_filter]
  congr 2
  funext z
  cases P z <;> cases Q z <;> rfl

/-- **erase_part_keeps_reuse**. `Tokens.erase_window_keeps_reuse` for a part of the pass: a chunk that erases any
rows `P` among the due ones (`eraseDue w te`) keeps a used refresh row with an expiry that is unexpired at `t ≥ te`;
the row is found and its replay revokes the family, public or confidential. -/
theorem erase_part_keeps_reuse {c : Conf} {H : Token → Digest} {s : St} {te t u w : Time} {tok ba br : Token}
    {P : Row → Bool} (hP : ∀ z, P z = true → eraseDue w te z = true) {r : Row}
    (hex : r.expires.isSome = true) (hte : te ≤ t)
    (hk : kindOf tok = some .refresh) (hl : lookup s (H tok) = some r) (ha : unexpired t r.expires = true)
    (hrk : r.kind = .refresh) (hu : r.used = some u) :
    lookup (eraseRows P s) (H tok) = some r ∧
    step c H (eraseRows P s) t (.refresh tok ba br) = (revokeFams (eraseRows P s) [r.family] t, false) ∧
    (u + c.grace < t → step c H (eraseRows P s) t (.refreshConf tok ba br) =
      (revokeFams (eraseRows P s) [r.family] t, false)) := by
  have h1 := (erase_window_keeps_reuse (c := c) (ba := ba) (br := br) (w := w) hex hte hk hl ha hrk hu).1
  have hmem : r ∈ s.rows.filter (fun z => !eraseDue w te z) := List.mem_of_find?_eq_some h1
  have hnd : (!eraseDue w te r) = true := (List.mem_filter.1 hmem).2
  have hkeep : (!P r) = true := by
    cases hPr : P r
    · rfl
    · have := hP r hPr
      simp [this] at hnd
  have hl' : lookup (eraseRows P s) (H tok) = some r := find?_filter_keep _ _ s.rows hl hkeep
  obtain ⟨h2, h3, -⟩ := reuse_revokes (c := c) (ba := ba) (br := br) hk hl' ha hrk hu
  exact ⟨hl', h2, h3⟩

end Z0laws.Chunks

namespace Z0laws.ClientMark

/-- A grant: its id, its client, the stamp of its last consent, its scopes, ended or not. -/
structure Grant where
  id : ℕ
  client : ℕ
  made : ℕ
  sc : List ℕ
  ended : Bool
  deriving DecidableEq, Repr

/-- A token: the grant it hangs on, its client, the scopes it carries, ended or not. -/
structure Tok where
  grant : ℕ
  client : ℕ
  sc : List ℕ
  ended : Bool
  deriving DecidableEq, Repr

structure St where
  grants : List Grant
  toks : List Tok
  mark : ℕ → ℕ

/-- The design's choices; each off is a control's design. -/
structure Cfg where
  readMark : Bool := true
  listMark : Bool := true
  floor : Bool := true
  endTokens : Bool := true
  refuseAtMark : Bool := true
  endStale : Bool := true
  dropReads : Bool := true

def design : Cfg := {}

inductive Ev
  | mark (c t : ℕ)
  | chunk (c : ℕ) (ids : List ℕ)
  | consent (gid c τ : ℕ) (sc : List ℕ)
  | issue (gid : ℕ)
  | drop (c t : ℕ)
  deriving DecidableEq, Repr

def setMark (m : ℕ → ℕ) (c v : ℕ) : ℕ → ℕ := fun x => if x = c then v else m x

/-- The largest stamp of the client's grants, read in the mark's transaction. -/
def stampMax (s : St) (c : ℕ) : ℕ := ((s.grants.filter (fun x => x.client == c)).map (·.made)).foldr max 0

/-- What every reader of a grant asks: not ended, and (when the readers read the mark) stamped above its client's mark. -/
def usable (g : Cfg) (s : St) (x : Grant) : Bool := !x.ended && (!g.readMark || decide (s.mark x.client < x.made))

/-- What the account page's list of grants (`grantsSQL`) shows as live: the same read, when it reads the mark. -/
def listed (g : Cfg) (s : St) (x : Grant) : Bool := !x.ended && (!g.listMark || decide (s.mark x.client < x.made))

/-- The ids the account page's list shows. -/
def shown (g : Cfg) (s : St) : List ℕ := (s.grants.filter (listed g s)).map (·.id)

def endTok (c : ℕ) (k : Tok) : Tok := if k.client = c then { k with ended := true } else k

def markW (g : Cfg) (s : St) (c t : ℕ) : St :=
  { grants := s.grants
    toks := if g.endTokens then s.toks.map (endTok c) else s.toks
    mark := setMark s.mark c (if g.floor then max (s.mark c) (max t (stampMax s c + 1)) else max (s.mark c) t) }

/-- A grant the pass ends: the client's, live, at or below its mark. -/
def picked (s : St) (c : ℕ) (x : Grant) : Bool := x.client == c && !x.ended && decide (x.made ≤ s.mark c)

def pick (s : St) (c : ℕ) : List ℕ := (s.grants.filter (picked s c)).map (·.id)

def hit (s : St) (c : ℕ) (ids : List ℕ) (x : Grant) : Bool := picked s c x && ids.contains x.id

def chunkW (s : St) (c : ℕ) (ids : List ℕ) : St :=
  { grants := s.grants.map (fun x => if hit s c ids x then { x with ended := true } else x)
    toks := s.toks.map (fun k => if s.grants.any (fun x => hit s c ids x && x.id == k.grant) then { k with ended := true } else k)
    mark := s.mark }

/-- The live grant `gid` of the client `c`. -/
def own (c gid : ℕ) (x : Grant) : Bool := x.id == gid && x.client == c && !x.ended

/-- The live grant `gid` of `c` a consent widens: one above the mark (any, when `endStale` is off). -/
def wid (g : Cfg) (s : St) (c gid : ℕ) (x : Grant) : Bool := own c gid x && (!g.endStale || decide (s.mark c < x.made))

/-- A consent: refused at or below the mark; a widen of a grant above it (the stored scopes kept, as the Go's widen);
else the grant `gid` of `c` ended with its tokens, if live, and made anew with the asked scopes. -/
def consentW (g : Cfg) (s : St) (gid c τ : ℕ) (sc : List ℕ) : St :=
  if g.refuseAtMark && decide (τ ≤ s.mark c) then s
  else if s.grants.any (wid g s c gid) then
    { s with grants := s.grants.map (fun x => if wid g s c gid x then { x with made := τ, sc := x.sc ++ sc } else x) }
  else
    { grants := s.grants.map (fun x => if own c gid x then { x with ended := true } else x) ++ [⟨gid, c, τ, sc, false⟩]
      toks := s.toks.map (fun k => if s.grants.any (fun x => own c gid x && x.id == k.grant) then { k with ended := true } else k)
      mark := s.mark }

def issueW (g : Cfg) (s : St) (gid : ℕ) : St :=
  match s.grants.find? (fun x => x.id == gid && usable g s x) with
  | some x => { s with toks := s.toks ++ [⟨gid, x.client, x.sc, false⟩] }
  | none => s

/-- The state without the client's mark: its row deleted, read as none (`0`, below every stamp a live grant can carry
once no live grant is at or below the mark). -/
def unmark (s : St) (c : ℕ) : St := { s with mark := setMark s.mark c 0 }

/-- The prune's delete of the client's mark at the instant `t`: when, read in its own transaction, the mark is before
`t` and no live grant of the client is at or below it (`pick` is empty). With `dropReads` off the condition is not read
in the delete's transaction: the delete of a row whose condition was read before a raise committed. -/
def dropW (g : Cfg) (s : St) (c t : ℕ) : St :=
  if !g.dropReads || ((pick s c).isEmpty && decide (s.mark c < t)) then unmark s c else s

def step (g : Cfg) (s : St) : Ev → St
  | .mark c t => markW g s c t
  | .chunk c ids => chunkW s c ids
  | .consent gid c τ sc => consentW g s gid c τ sc
  | .issue gid => issueW g s gid
  | .drop c t => dropW g s c t

def run (g : Cfg) (s : St) (es : List Ev) : St := es.foldl (step g) s

/-- The stamps of the consents for client `c` in a run. -/
def stamps (c : ℕ) : List Ev → List ℕ
  | [] => []
  | .consent _ c' τ _ :: es => if c' = c then τ :: stamps c es else stamps c es
  | _ :: es => stamps c es

/-- The scopes the consents for client `c` asked in a run. -/
def scopes (c : ℕ) : List Ev → List ℕ
  | [] => []
  | .consent _ c' _ sc :: es => if c' = c then sc ++ scopes c es else scopes c es
  | _ :: es => scopes c es

theorem stamps_cons (c : ℕ) (e : Ev) (es : List Ev) : stamps c (e :: es) = stamps c [e] ++ stamps c es := by
  cases e with
  | consent gid c' τ sc => by_cases h : c' = c <;> simp [stamps, h]
  | _ => simp [stamps]

theorem scopes_cons (c : ℕ) (e : Ev) (es : List Ev) : scopes c (e :: es) = scopes c [e] ++ scopes c es := by
  cases e with
  | consent gid c' τ sc => by_cases h : c' = c <;> simp [scopes, h]
  | _ => simp [scopes]

@[simp] theorem unmark_grants (s : St) (c : ℕ) : (unmark s c).grants = s.grants := rfl

@[simp] theorem unmark_toks (s : St) (c : ℕ) : (unmark s c).toks = s.toks := rfl

@[simp] theorem dropW_grants (g : Cfg) (s : St) (c t : ℕ) : (dropW g s c t).grants = s.grants := by
  unfold dropW; split <;> rfl

@[simp] theorem dropW_toks (g : Cfg) (s : St) (c t : ℕ) : (dropW g s c t).toks = s.toks := by
  unfold dropW; split <;> rfl

/-- No transaction but the delete of the client's own mark lowers it. -/
theorem mark_step (g : Cfg) (s : St) (e : Ev) (c : ℕ) (he : ∀ t, e ≠ .drop c t) : s.mark c ≤ (step g s e).mark c := by
  cases e with
  | mark c' t =>
    simp only [step, markW, setMark]
    split_ifs <;> subst_vars <;> simp
  | chunk c' ids => exact le_refl _
  | consent gid c' τ sc =>
    simp only [step, consentW]
    split_ifs <;> exact le_refl _
  | issue gid =>
    simp only [step, issueW]
    split <;> exact le_refl _
  | drop c' t =>
    have hc : c ≠ c' := fun h => he t (h ▸ rfl)
    simp only [step, dropW, unmark]
    split <;> simp [setMark, hc]

/-- Every grant of the client is stamped at or below `M`, or carries a stamp in `A` and scopes in `B`. -/
def Inv (c M : ℕ) (A B : List ℕ) (s : St) : Prop :=
  ∀ x ∈ s.grants, x.client = c → x.made ≤ M ∨ (x.made ∈ A ∧ ∀ q ∈ x.sc, q ∈ B)

theorem inv_mono {c M : ℕ} {A B A' B' : List ℕ} {s : St} (hA : ∀ a ∈ A, a ∈ A') (hB : ∀ b ∈ B, b ∈ B')
    (h : Inv c M A B s) : Inv c M A' B' s := by
  intro x hx hc
  rcases h x hx hc with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨hA _ h1, fun q hq => hB _ (h2 q hq)⟩

/-- One transaction of the design keeps `Inv` while the mark is above `M`, the step's consent added to `A` and `B`. -/
theorem inv_step {c M : ℕ} {A B : List ℕ} {s : St} (e : Ev) (hM : M < s.mark c) (h : Inv c M A B s) :
    Inv c M (A ++ stamps c [e]) (B ++ scopes c [e]) (step design s e) := by
  have hw : Inv c M (A ++ stamps c [e]) (B ++ scopes c [e]) s :=
    inv_mono (fun a ha => List.mem_append_left _ ha) (fun b hb => List.mem_append_left _ hb) h
  cases e with
  | mark c' t => exact hw
  | drop c' t => intro x hx; rw [step, dropW_grants] at hx; exact hw x hx
  | issue gid =>
    simp only [step, issueW]
    split
    · exact hw
    · exact hw
  | chunk c' ids =>
    intro x hx hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hyc : y.client = c := by rw [← hc]; split <;> rfl
    rcases hw y hy hyc with h1 | h1
    · left; split <;> exact h1
    · right; split <;> exact h1
  | consent gid c' τ sc =>
    simp only [step, consentW]
    split_ifs with h1 h2
    · exact hw
    · intro x hx hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases hwy : wid design s c' gid y = true
      · have hw2 := hwy
        simp only [wid, own, show design.endStale = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hw2
        obtain ⟨⟨⟨-, hyc'⟩, -⟩, hfresh⟩ := hw2
        simp only [hwy, ↓reduceIte] at hc ⊢
        have hcc : c' = c := hyc'.symm.trans hc
        subst hcc
        right
        rcases h y hy hc with h3 | ⟨-, h4⟩
        · omega
        · refine ⟨by simp [stamps], fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact List.mem_append_left _ (h4 q hq)
          · exact List.mem_append_right _ (by simp [scopes, hq])
      · simp only [Bool.not_eq_true] at hwy
        simp only [hwy, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hw y hy hc
    · intro x hx hc
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have hyc : y.client = c := by rw [← hc]; split <;> rfl
        rcases hw y hy hyc with h3 | h3
        · left; split <;> exact h3
        · right; split <;> exact h3
      · simp only [List.mem_singleton] at hx
        subst hx
        right
        simp only at hc
        subst hc
        exact ⟨by simp [stamps], fun q hq => by simp [scopes, hq]⟩

/-- Every live grant of the client carries a stamp in `A` and only scopes in `B`. -/
def New (c : ℕ) (A B : List ℕ) (s : St) : Prop :=
  ∀ x ∈ s.grants, x.client = c → x.ended = false → x.made ∈ A ∧ ∀ q ∈ x.sc, q ∈ B

/-- While the mark stands above `M`, `Inv`; once it is deleted, `New`. -/
def Phase (c M : ℕ) (A B : List ℕ) (s : St) : Prop := (M < s.mark c ∧ Inv c M A B s) ∨ New c A B s

/-- No live grant of the client at or below its mark: each live one is above it. -/
theorem live_above {s : St} {c : ℕ} (hp : pick s c = []) {x : Grant} (hx : x ∈ s.grants) (hc : x.client = c)
    (he : x.ended = false) : s.mark c < x.made := by
  by_contra h
  have hpk : picked s c x = true := by simp [picked, hc, he, not_lt.1 h]
  have : x.id ∈ pick s c := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, hpk⟩, rfl⟩
  simp [hp] at this

/-- `New` holds through every transaction of the design, the delete of a mark included. -/
theorem new_step {c : ℕ} {A B : List ℕ} {s : St} (e : Ev) (h : New c A B s) :
    New c (A ++ stamps c [e]) (B ++ scopes c [e]) (step design s e) := by
  have hw : New c (A ++ stamps c [e]) (B ++ scopes c [e]) s := fun x hx hc he =>
    let ⟨h1, h2⟩ := h x hx hc he
    ⟨List.mem_append_left _ h1, fun q hq => List.mem_append_left _ (h2 q hq)⟩
  cases e with
  | mark c' t => exact hw
  | drop c' t => intro x hx; rw [step, dropW_grants] at hx; exact hw x hx
  | issue gid =>
    simp only [step, issueW]
    split
    · exact hw
    · exact hw
  | chunk c' ids =>
    intro x hx hc he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    by_cases hh : hit s c' ids y = true
    · simp [hh] at he
    · simp only [Bool.not_eq_true] at hh
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at hc he ⊢
      exact hw y hy hc he
  | consent gid c' τ sc =>
    simp only [step, consentW]
    split_ifs with h1 h2
    · exact hw
    · intro x hx hc he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases hwy : wid design s c' gid y = true
      · have hw2 := hwy
        simp only [wid, own, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw2
        obtain ⟨⟨⟨-, hyc'⟩, hye⟩, -⟩ := hw2
        simp only [hwy, ↓reduceIte] at hc he ⊢
        have hcc : c' = c := hyc'.symm.trans hc
        subst hcc
        obtain ⟨-, h4⟩ := h y hy hc hye
        refine ⟨by simp [stamps], fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (h4 q hq)
        · exact List.mem_append_right _ (by simp [scopes, hq])
      · simp only [Bool.not_eq_true] at hwy
        simp only [hwy, Bool.false_eq_true, ↓reduceIte] at hc he ⊢
        exact hw y hy hc he
    · intro x hx hc he
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        by_cases ho : own c' gid y = true
        · simp [ho] at he
        · simp only [Bool.not_eq_true] at ho
          simp only [ho, Bool.false_eq_true, ↓reduceIte] at hc he ⊢
          exact hw y hy hc he
      · simp only [List.mem_singleton] at hx
        subst hx
        simp only at hc
        subst hc
        exact ⟨by simp [stamps], fun q hq => by simp [scopes, hq]⟩

/-- One transaction of the design keeps `Phase`: a delete of the mark finds every grant at or below `M` ended (it
reads `pick` empty above `M`), so `Inv` becomes `New`. -/
theorem phase_step {c M : ℕ} {A B : List ℕ} {s : St} (e : Ev) (h : Phase c M A B s) :
    Phase c M (A ++ stamps c [e]) (B ++ scopes c [e]) (step design s e) := by
  rcases h with ⟨hM, hI⟩ | hN
  · by_cases hd : ∃ t, e = .drop c t
    · obtain ⟨t, rfl⟩ := hd
      simp only [step, dropW, show design.dropReads = true from rfl, Bool.not_true, Bool.false_or]
      split
      · next hcond =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
        right
        intro x hx hc he
        rcases hI x hx hc with h1 | ⟨h1, h2⟩
        · exfalso
          have := live_above hcond.1 hx hc he
          omega
        · exact ⟨by simpa [stamps] using h1, fun q hq => by simpa [scopes] using h2 q hq⟩
      · left
        refine ⟨hM, inv_mono (fun a ha => List.mem_append_left _ ha) (fun b hb => List.mem_append_left _ hb) hI⟩
    · simp only [not_exists] at hd
      exact Or.inl ⟨lt_of_lt_of_le hM (mark_step design s e c (fun t h => hd t h)), inv_step e hM hI⟩
  · exact Or.inr (new_step e hN)

theorem phase_run {c M : ℕ} : ∀ (es : List Ev) (s : St) (A B : List ℕ), Phase c M A B s →
    Phase c M (A ++ stamps c es) (B ++ scopes c es) (run design s es)
  | [], s, A, B, h => by simpa [stamps, scopes, run] using h
  | e :: es, s, A, B, h => by
    have h2 := phase_run es (step design s e) _ _ (phase_step e h)
    rw [stamps_cons, scopes_cons, ← List.append_assoc, ← List.append_assoc]
    exact h2

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_stampMax {s : St} {c : ℕ} {y : Grant} (hy : y ∈ s.grants) (hc : y.client = c) : y.made ≤ stampMax s c :=
  le_foldr_max (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simp [hc]⟩, rfl⟩)

/-- **above_mark_new**. After the client's mark (`markW`, its first transaction) and ANY later run (chunks of any part,
refused chunks, consents, issues, other marks, the prune's delete of this mark or of others), every live grant of the
client stamped above its mark carries the stamp of a consent of that run, and each of its scopes was asked by a consent
of that run. Live: once the mark is deleted (read as `0`), an ended grant of the old document is stamped above it; no
reader reads an ended grant. -/
theorem above_mark_new (s : St) (c t : ℕ) (es : List Ev) {x : Grant}
    (hx : x ∈ (run design (markW design s c t) es).grants) (hc : x.client = c) (hl : x.ended = false)
    (ha : (run design (markW design s c t) es).mark c < x.made) :
    x.made ∈ stamps c es ∧ ∀ q ∈ x.sc, q ∈ scopes c es := by
  have hm1 : stampMax s c < (markW design s c t).mark c := by
    simp only [markW, setMark, design, ↓reduceIte]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right t _) (le_max_right _ _))
  have h0 : Phase c (stampMax s c) [] [] (markW design s c t) :=
    Or.inl ⟨hm1, fun y hy hyc => Or.inl (le_stampMax hy hyc)⟩
  rcases phase_run es _ [] [] h0 with ⟨hM, hI⟩ | hN
  · rcases hI x hx hc with h | ⟨h1, h2⟩
    · exfalso
      omega
    · exact ⟨by simpa using h1, fun q hq => by simpa using h2 q hq⟩
  · obtain ⟨h1, h2⟩ := hN x hx hc hl
    exact ⟨by simpa using h1, fun q hq => by simpa using h2 q hq⟩

/-- **marked_needs_new_consent**. Every usable grant of the client, after its mark and ANY later run, carries the stamp
of a consent of that run and only scopes asked by consents of that run: no consent of before, and no scope consented to
the old document, answers a code, at every state of the pass. -/
theorem marked_needs_new_consent (s : St) (c t : ℕ) (es : List Ev) {x : Grant}
    (hx : x ∈ (run design (markW design s c t) es).grants) (hc : x.client = c)
    (hu : usable design (run design (markW design s c t) es) x = true) :
    x.made ∈ stamps c es ∧ ∀ q ∈ x.sc, q ∈ scopes c es := by
  simp only [usable, design, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hu
  apply above_mark_new s c t es hx hc hu.1
  have h2 := of_decide_eq_true hu.2
  rw [hc] at h2
  exact h2

/-- **marked_unlisted**. Every grant of the client the account page's list shows as live, after its mark and any later run, carries
the stamp of a consent of that run: no grant at or below the mark is listed, at every state of the pass. -/
theorem marked_unlisted (s : St) (c t : ℕ) (es : List Ev) {x : Grant}
    (hx : x ∈ (run design (markW design s c t) es).grants) (hc : x.client = c)
    (hl : listed design (run design (markW design s c t) es) x = true) :
    x.made ∈ stamps c es ∧ ∀ q ∈ x.sc, q ∈ scopes c es := by
  simp only [listed, design, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hl
  apply above_mark_new s c t es hx hc hl.1
  have h2 := of_decide_eq_true hl.2
  rw [hc] at h2
  exact h2

theorem ended_step (g : Cfg) (s : St) (e : Ev) {i : ℕ} {k : Tok} (hk : s.toks[i]? = some k) (he : k.ended = true) :
    ∃ k', (step g s e).toks[i]? = some k' ∧ k'.ended = true := by
  cases e with
  | mark c t =>
    simp only [step, markW]
    split
    · refine ⟨endTok c k, by simp [hk], ?_⟩
      unfold endTok; split <;> simp [he]
    · exact ⟨k, hk, he⟩
  | chunk c ids =>
    simp only [step, chunkW, List.getElem?_map, hk, Option.map_some, Option.some.injEq, exists_eq_left']
    split <;> simp [he]
  | consent gid c τ sc =>
    simp only [step, consentW]
    split_ifs
    · exact ⟨k, hk, he⟩
    · exact ⟨k, hk, he⟩
    · simp only [List.getElem?_map, hk, Option.map_some, Option.some.injEq, exists_eq_left']
      split <;> simp [he]
  | issue gid =>
    simp only [step, issueW]
    split
    · have hi : i < s.toks.length := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨k, by simp [List.getElem?_append_left hi, hk], he⟩
    · exact ⟨k, hk, he⟩
  | drop c t => exact ⟨k, by rw [step, dropW_toks]; exact hk, he⟩

theorem ended_run (g : Cfg) : ∀ (es : List Ev) (s : St) {i : ℕ} {k : Tok}, s.toks[i]? = some k → k.ended = true →
    ∃ k', (run g s es).toks[i]? = some k' ∧ k'.ended = true
  | [], _, _, k, hk, he => ⟨k, hk, he⟩
  | e :: es, s, _, _, hk, he => by
    obtain ⟨k', hk', he'⟩ := ended_step g s e hk he
    exact ended_run g es (step g s e) hk' he'

/-- **old_tokens_ended**. Every token of the client that existed before its mark is ended after the mark and any
later run: the first transaction ends them, and nothing ever lives again. -/
theorem old_tokens_ended (s : St) (c t : ℕ) (es : List Ev) {i : ℕ} {k : Tok} (hk : s.toks[i]? = some k)
    (hc : k.client = c) : ∃ k', (run design (markW design s c t) es).toks[i]? = some k' ∧ k'.ended = true := by
  apply ended_run design es (markW design s c t) (k := endTok c k)
  · simp [markW, design, hk]
  · simp [endTok, hc]

theorem chunk_pick_aux (c m : ℕ) (ids : List ℕ) (l : List Grant) :
    ((l.map (fun x => if (x.client == c && !x.ended && decide (x.made ≤ m)) && ids.contains x.id then
        { x with ended := true } else x)).filter (fun x => x.client == c && !x.ended && decide (x.made ≤ m))).map (·.id) =
      ((l.filter (fun x => x.client == c && !x.ended && decide (x.made ≤ m))).map (·.id)).filter
        (fun i => !ids.contains i) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.filter_cons]
    split_ifs <;> simp_all

/-- **chunk_pick**. A chunk leaves exactly the picked grants it did not name: run again, or over ended grants, it ends
nothing more, and the next pass resumes from what is left. -/
theorem chunk_pick (s : St) (c : ℕ) (ids : List ℕ) :
    pick (chunkW s c ids) c = (pick s c).filter (fun i => !ids.contains i) :=
  chunk_pick_aux c (s.mark c) ids s.grants

/-- The pass: a chunk of the first `n` picked grants, `k` times. -/
def pass (c n : ℕ) : ℕ → St → St
  | 0, s => s
  | k + 1, s => pass c n k (chunkW s c ((pick s c).take n))

/-- **pass_converges**. From ANY state (a pass begun after a crash or a refused chunk included), the pass that ends the
first `n ≥ 1` picked grants a chunk at a time leaves nothing picked after as many chunks as there were picked
grants. The pass here has nothing between its chunks; with other writers between them, `chunk_pick` and `pick_steady`
give the same (what is picked only shrinks, and a chunk naming a picked grant removes it), not stated as one theorem. -/
theorem pass_converges (c n : ℕ) (hn : 0 < n) : ∀ (k : ℕ) (s : St), (pick s c).length ≤ k → pick (pass c n k s) c = []
  | 0, s, h => List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
  | k + 1, s, h => by
    apply pass_converges c n hn k
    rw [chunk_pick]
    rcases hl : pick s c with _ | ⟨a, l⟩
    · simp
    · rw [hl] at h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      simp only [List.take_succ_cons, List.filter_cons, List.contains_cons, beq_self_eq_true, Bool.true_or,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [List.length_cons] at h
      exact le_trans (List.length_filter_le _ _) (by omega)

/-- **pick_steady**. No transaction but a new mark of the client adds to what its pass ends: a racing consent is above
the mark and ends the stale grant it replaces, a chunk only ends, an issue and another client's mark touch no grant of
it. -/
theorem pick_steady (s : St) (c : ℕ) (e : Ev) (he : ∀ t, e ≠ .mark c t) :
    ∀ i ∈ pick (step design s e) c, i ∈ pick s c := by
  intro i hi
  simp only [pick, List.mem_map, List.mem_filter] at hi ⊢
  obtain ⟨x, ⟨hx, hp⟩, rfl⟩ := hi
  cases e with
  | mark c' t =>
    have hc' : c' ≠ c := fun h => he t (h ▸ rfl)
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    simpa [picked, step, markW, setMark, Ne.symm hc'] using hp
  | chunk c' ids =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    by_cases hh : hit s c' ids y = true
    · simp [step, chunkW, picked, hh] at hp
    · simp only [Bool.not_eq_true] at hh
      refine ⟨y, ⟨hy, ?_⟩, by simp [hh]⟩
      simpa [step, chunkW, picked, hh] using hp
  | consent gid c' τ sc =>
    simp only [step, consentW] at hx hp
    split_ifs at hx hp with h1 h2
    · exact ⟨x, ⟨hx, hp⟩, rfl⟩
    · have hτ : s.mark c' < τ := by
        simpa only [show design.refuseAtMark = true from rfl, Bool.true_and, decide_eq_true_eq, not_le] using h1
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases hw : wid design s c' gid y = true
      · exfalso
        have hyc : y.client = c' := by
          simp only [wid, own, Bool.and_eq_true, beq_iff_eq] at hw; exact hw.1.1.2
        simp only [hw, ↓reduceIte] at hp
        simp only [picked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨hcl, -⟩, hle⟩ := hp
        rw [hyc] at hcl
        subst hcl
        omega
      · simp only [Bool.not_eq_true] at hw
        refine ⟨y, ⟨hy, ?_⟩, by simp [hw]⟩
        simpa [picked, hw] using hp
    · have hτ : s.mark c' < τ := by
        simpa only [show design.refuseAtMark = true from rfl, Bool.true_and, decide_eq_true_eq, not_le] using h1
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        by_cases ho : own c' gid y = true
        · simp [picked, ho] at hp
        · simp only [Bool.not_eq_true] at ho
          refine ⟨y, ⟨hy, ?_⟩, by simp [ho]⟩
          simpa [picked, ho] using hp
      · exfalso
        simp only [List.mem_singleton] at hx
        subst hx
        simp only [picked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨hcl, -⟩, hle⟩ := hp
        subst hcl
        omega
  | issue gid =>
    revert hx hp
    simp only [step, issueW]
    split <;> exact fun hx hp => ⟨x, ⟨hx, hp⟩, rfl⟩
  | drop c' t =>
    rw [step, dropW_grants] at hx
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hm : (step design s (.drop c' t)).mark c = s.mark c ∨ (step design s (.drop c' t)).mark c = 0 := by
      simp only [step, dropW, unmark]
      split
      · simp only [setMark]; split_ifs <;> simp
      · simp
    simp only [picked, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    refine ⟨h1, ?_⟩
    rcases hm with h | h <;> rw [h] at h2 <;> omega

theorem any_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem find?_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.find?_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Under the delete's condition, a live grant compares the same with its client's mark and without it. -/
theorem unmark_lt {s : St} {c : ℕ} (hp : pick s c = []) {x : Grant} (hx : x ∈ s.grants) (he : x.ended = false) :
    (unmark s c).mark x.client < x.made ↔ s.mark x.client < x.made := by
  by_cases h : x.client = c
  · have := live_above hp hx h he
    simp only [unmark, setMark, h, ↓reduceIte]
    constructor <;> intro <;> omega
  · simp [unmark, setMark, h]

/-- **drop_same_reads**. Once no live grant of the client is at or below its mark (`pick` empty, the delete's
condition), every read of a grant answers the same with the mark and without it (`unmark`): usable (the code's issue,
the refresh), listed on the account page, picked by the pass of any client, widened by a consent to any client. -/
theorem drop_same_reads {s : St} {c : ℕ} (hp : pick s c = []) {x : Grant} (hx : x ∈ s.grants) (c' gid : ℕ) :
    usable design (unmark s c) x = usable design s x ∧ listed design (unmark s c) x = listed design s x ∧
    picked (unmark s c) c' x = picked s c' x ∧ wid design (unmark s c) c' gid x = wid design s c' gid x := by
  cases he : x.ended
  · have h1 := unmark_lt hp hx he
    by_cases hc : x.client = c'
    · subst hc
      have h3 : x.made ≤ (unmark s c).mark x.client ↔ x.made ≤ s.mark x.client := by rw [← not_lt, ← not_lt, h1]
      simp [usable, listed, picked, wid, own, design, he, h1, h3]
    · have hb : (x.client == c') = false := by simp [hc]
      simp [usable, listed, picked, wid, own, design, he, h1, hb]
  · simp [usable, listed, picked, wid, own, he]

/-- **drop_same_step**. Under the delete's condition, every transaction writes the same grants and tokens with the mark
and without it (a raise, a chunk, a code's issue or refresh, a consent, a delete), except a consent to the client stamped
at or below the deleted mark: refused with it, accepted without it (`drop_admits_lagging_consent`; `above_mark_new`
holds either way). -/
theorem drop_same_step {s : St} {c : ℕ} (hp : pick s c = []) (e : Ev)
    (hτ : ∀ gid τ sc, e = .consent gid c τ sc → s.mark c < τ) :
    (step design (unmark s c) e).grants = (step design s e).grants ∧
    (step design (unmark s c) e).toks = (step design s e).toks := by
  cases e with
  | mark c' t => exact ⟨rfl, rfl⟩
  | drop c' t => simp [step]
  | issue gid =>
    have hf : s.grants.find? (fun x => x.id == gid && usable design (unmark s c) x) =
        s.grants.find? (fun x => x.id == gid && usable design s x) :=
      find?_congr' (fun a ha => by rw [(drop_same_reads hp ha 0 0).1])
    simp only [step, issueW, unmark_grants, hf]
    split <;> exact ⟨rfl, rfl⟩
  | chunk c' ids =>
    have hh : ∀ x ∈ s.grants, hit (unmark s c) c' ids x = hit s c' ids x := fun x hx => by
      simp only [hit, (drop_same_reads hp hx c' 0).2.2.1]
    simp only [step, chunkW, unmark_grants, unmark_toks]
    have ha : ∀ g, (s.grants.any fun x => hit (unmark s c) c' ids x && x.id == g) =
        (s.grants.any fun x => hit s c' ids x && x.id == g) := fun g => any_congr' (fun x hx => by rw [hh x hx])
    refine ⟨List.map_congr_left (fun x hx => by rw [hh x hx]), ?_⟩
    simp only [ha]
  | consent gid c' τ sc =>
    have hw : ∀ x ∈ s.grants, wid design (unmark s c) c' gid x = wid design s c' gid x := fun x hx =>
      (drop_same_reads hp hx c' gid).2.2.2
    have hr : decide (τ ≤ (unmark s c).mark c') = decide (τ ≤ s.mark c') := by
      by_cases hc : c' = c
      · subst hc
        have h1 := hτ gid τ sc rfl
        have h0 : (unmark s c').mark c' = 0 := by simp [unmark, setMark]
        rw [h0]
        simp only [decide_eq_decide]
        constructor <;> intro <;> omega
      · simp [unmark, setMark, hc]
    simp only [step, consentW, hr, unmark_grants, unmark_toks, any_congr' hw]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨List.map_congr_left (fun x hx => by rw [hw x hx]), rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **drop_same_raise**. A raise of the client's mark at an instant not before the deleted mark writes the same mark
with it and without it. A raise serialized after the delete may still carry an earlier instant (its transaction began
before the delete's: `[.mark 7 5, .chunk 7 [1, 2], .drop 7 6, .mark 7 2]` gives the mark 4, not 5). The floor still
puts every grant that exists at that raise at or below its mark, so the lower mark changes only a consent stamped
later, between it and the deleted mark: the lagging consent of `drop_admits_lagging_consent`, liveness only. -/
theorem drop_same_raise (s : St) (c t : ℕ) (ht : s.mark c ≤ t) :
    (markW design (unmark s c) c t).mark c = (markW design s c t).mark c := by
  have hs : stampMax (unmark s c) c = stampMax s c := rfl
  simp only [markW, hs, design, ↓reduceIte, setMark]
  simp only [unmark, setMark, ↓reduceIte]
  omega

/-! ### Witnesses and controls

Client 7 holds grants 1 and 2 (stamped 3, scope 1: consented to the old document) and a token on each. The document
changes at 5. -/

def s0 : St :=
  { grants := [⟨1, 7, 3, [1], false⟩, ⟨2, 7, 3, [1], false⟩], toks := [⟨1, 7, [1], false⟩, ⟨2, 7, [1], false⟩],
    mark := fun _ => 0 }

/-- Witness: after the mark at 5 and a chunk of grant 1 (the pass half done), grant 2 answers no code (the issue adds no
token), every token is ended and the account page's list shows nothing; a consent to the new document at 20 asking scope 2 ends grant
2 and makes it anew: its code carries scope 2 alone, the pass has nothing left to end, and a chunk listed before the
consent that names grant 2 leaves the new one. -/
theorem marked_witness :
    (run design s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true] ∧
    pick (run design s0 [.mark 7 5, .chunk 7 [1]]) 7 = [2] ∧
    shown design (run design s0 [.mark 7 5, .chunk 7 [1]]) = [] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1], .consent 2 7 20 [2], .issue 2]).toks.map (fun k => (k.sc, k.ended)) =
      [([1], true), ([1], true), ([2], false)] ∧
    pick (run design s0 [.mark 7 5, .chunk 7 [1], .consent 2 7 20 [2]]) 7 = [] ∧
    (run design s0 [.mark 7 5, .consent 2 7 20 [2], .chunk 7 [1, 2], .issue 2]).toks.map (·.ended) =
      [true, true, false] ∧
    stamps 7 [.chunk 7 [1], .consent 2 7 20 [2], .issue 2] = [20] ∧
    scopes 7 [.chunk 7 [1], .consent 2 7 20 [2], .issue 2] = [2] := by
  decide

/-- Control (`readMark` off, the readers as they are today): after the mark and a chunk of grant 1, grant 2, consented
to the old document, still answers a code: a new token on it lives. -/
theorem unread_mark_keeps_code :
    (run { readMark := false } s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true] := by
  decide

/-- Control (`listMark` off, the account page's list as it is today): after the mark and a chunk of grant 1, it shows grant 2,
consented to the old document, as live. -/
theorem unlisted_mark_lists_old :
    shown { listMark := false } (run { listMark := false } s0 [.mark 7 5, .chunk 7 [1]]) = [2] ∧
    shown design (run design s0 [.mark 7 5, .chunk 7 [1]]) = [] := by
  decide

/-- Control (`endStale` off, the widen as `writeGrant` does it today): a consent to the new document asking scope 2,
before the chunk reaches grant 2, widens the stale grant: re-stamped above the mark, it keeps scope 1, consented to the
old document, and its code carries it. The design makes the grant anew with scope 2 alone. -/
theorem restamp_carries_old_scope :
    (run { endStale := false } s0 [.mark 7 5, .consent 2 7 20 [2], .issue 2]).toks.map (·.sc) = [[1], [1], [1, 2]] ∧
    (run design s0 [.mark 7 5, .consent 2 7 20 [2], .issue 2]).toks.map (·.sc) = [[1], [1], [2]] := by
  decide

/-- Control (`endTokens` off, the tokens ended with their grants' chunks): after the mark and a chunk of grant 1, the
token of grant 2 is live; the design's first transaction ended it. -/
theorem tokens_by_chunk_live :
    (run { endTokens := false } s0 [.mark 7 5, .chunk 7 [1]]).toks.map (·.ended) = [true, false] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1]]).toks.map (·.ended) = [true, true] := by
  decide

/-- Control (`floor` off, the mark at the transaction's instant alone): grant 2 was consented to the old document by a
replica whose clock leads (stamp 9); after the mark at 5 it answers a code. With the floor the mark is 10. -/
theorem mark_without_floor_keeps :
    let s : St := { s0 with grants := [⟨1, 7, 3, [1], false⟩, ⟨2, 7, 9, [1], false⟩] }
    (run { floor := false } s [.mark 7 5, .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    (run design s [.mark 7 5, .issue 2]).toks.map (·.ended) = [true, true] ∧
    (run design s [.mark 7 5]).mark 7 = 10 := by
  decide

/-- Control (`refuseAtMark` off): a consent stamped 4, at or below the mark 5 (a lagging clock), makes a grant the
pass must end: `pick_steady` fails; the design refuses the consent. -/
theorem consent_below_mark_grows_pick :
    pick (run { refuseAtMark := false } s0 [.mark 7 5, .consent 3 7 4 [2]]) 7 = [1, 2, 3] ∧
    pick (run design s0 [.mark 7 5, .consent 3 7 4 [2]]) 7 = [1, 2] := by
  decide

/-- Witness of the delete: refused while grant 2 is live at or below the mark, and at an instant not after the mark;
run once the pass has ended both grants. The one answer it changes: a consent stamped 4 (a lagging clock, at or below
the deleted mark 5) then makes grant 3 and its code lives; with the mark it is refused. That consent comes after the
raise, so `above_mark_new` counts it as new. -/
theorem drop_admits_lagging_consent :
    (run design s0 [.mark 7 5, .chunk 7 [1], .drop 7 6]).mark 7 = 5 ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .drop 7 5]).mark 7 = 5 ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .drop 7 6]).mark 7 = 0 ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .drop 7 6, .consent 3 7 4 [2], .issue 3]).toks.map
      (fun k => (k.sc, k.ended)) = [([1], true), ([1], true), ([2], false)] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .consent 3 7 4 [2], .issue 3]).toks.map (·.ended) = [true, true] := by
  decide

/-- Control (`dropReads` off: the delete's condition read before a raise that committed between its read and its
write): the pass of the mark at 5 has ended grants 1 and 2, a consent at 20 made grant 3 with scope 2, and the document
changes again at 30. The delete erases the new mark and grant 3, consented to the second document, answers a code. The
design's delete reads grant 3 at or below the mark and is refused; in the other serial order (the delete, then the
raise) the raise's mark stands. -/
theorem drop_unread_revives :
    (run { dropReads := false } s0
      [.mark 7 5, .chunk 7 [1, 2], .consent 3 7 20 [2], .mark 7 30, .drop 7 40, .issue 3]).toks.map (·.ended) =
      [true, true, false] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .consent 3 7 20 [2], .mark 7 30, .drop 7 40, .issue 3]).toks.map
      (·.ended) = [true, true] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1, 2], .consent 3 7 20 [2], .drop 7 40, .mark 7 30, .issue 3]).toks.map
      (·.ended) = [true, true] := by
  decide

end Z0laws.ClientMark

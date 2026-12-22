import Mathlib.Tactic
import Z0laws.Tokens

/-!
# Chunks: the long housekeeping writers committed chunk by chunk

The change: the retention erase, identity's prunes and the end of a client's grants each commit one bounded
transaction per chunk instead of one transaction per pass, so a reader sees a pass half done, and a crash leaves it
half done until the next pass. Two laws as they stood speak of a whole pass only; this module states them for a part.

## 1. The retention erase of token rows, a part at a time

`Tokens.erase_window_keeps_reuse` speaks of `eraseRows (eraseDue w te)`: every due row erased at once. A chunked pass
erases a part of the due rows (`P`, any predicate under `eraseDue w te`), and several chunks compose
(`eraseRows_eraseRows`: two chunks are one erase of either's rows). `erase_part_keeps_reuse`: after ANY part, a used
refresh row that is not due is found and its replay revokes the family, as after the whole pass. With
`Tokens.eraseDue_mono`, chunks at the instants `te₁ ≤ … ≤ teₖ ≤ t` erase a part of `eraseDue w teₖ`, so a
presentation between two chunks is covered by the chunk before it.

## 2. A changed client document: the mark first, then the grants by chunks

The rule as it stands (`OAuthSpec.doc_change_revokes_grants`, `doc_change_no_code`; control
`OAuthSpec.doc_change_keeps_grant`): when the provider finds a client's metadata document changed, every grant and
token of the client is withdrawn in ONE transaction, and `/authorize` never answers a code on such a grant: the person
consents to the new document. The readers of a grant read only the grant's own row (`revoked_at`, `deleted_at`, and
the person's cut), and a token's verifier only the token's row. Ended chunk by chunk with nothing else, a grant not yet
ended still answers a code with no new consent, and a token on it still works (`unread_mark_keeps_code`,
`tokens_by_chunk_live`); a refused chunk would leave that for good.

The design this module proves: ONE first transaction stores the changed document, raises the client's mark and ends
every token that carries the client's id; then the grants at or below the mark are ended by chunks, each its own
transaction (the engine's set delete), each re-reading what it ends; every reader of a grant reads the mark.

Model. A grant: its id, its client, its stamp `made` (the instant of its last consent, written by the writer's clock:
any value, NOT the serial order) and whether it is ended. A token: the grant it hangs on, its client, ended or not.
The client's mark `mark c` (an instant). Events, one SERIALIZABLE transaction each, in their serial order:
* `mark c t` (`markW`): the client's mark becomes `max OLD (max t (stampMax + 1))`, `stampMax` the largest stamp of
  the client's grants read in the transaction (the floor: a grant stamped by a replica whose clock leads stays at or
  below it); every token of the client ends (the one `UPDATE token ... WHERE client_id`).
* `chunk c ids` (`chunkW`): ends the grants of the client named in `ids` that are still live and at or below the mark
  (`picked`, re-read in the chunk's transaction), and the tokens hanging on them (the edge's cascade). A refused chunk
  writes nothing: `ids = []`.
* `consent gid c τ` (`consentW`): a person's consent for the client stamped `τ`: refused at or below the mark; over a
  live grant `gid` of the client it re-stamps it (a widen), else it makes the grant.
* `issue gid` (`issueW`): a code or a refresh: a token on the grant `gid` when the grant is usable.
`usable`: not ended, and its stamp above its client's mark. The flags of `Cfg` off are the controls' designs:
`readMark` (the readers read the mark), `floor`, `endTokens` (the first transaction ends the tokens),
`refuseAtMark`.

Laws (`design`, every flag on).
* `marked_needs_new_consent`: after the mark and ANY later run (chunks of any part, refused ones, consents, issues,
  other clients' marks), every usable grant of the client carries the stamp of a consent made after the mark
  (`stamps c es`): no consent of before answers a code, at every state of the pass, half done or stopped.
* `old_tokens_ended`: after the mark and any later run, every token of the client that existed before the mark is
  ended (tokens never live again: a token issued later hangs on a usable grant, so on a new consent).
* `chunk_pick`: a chunk leaves exactly the picked grants it did not name: a chunk run twice, or over ended grants,
  ends nothing more (idempotent), and the next pass resumes from what is left.
* `pass_converges`: the pass that ends the first `n ≥ 1` picked grants a chunk at a time leaves nothing picked after
  as many chunks as there were picked grants, from ANY state (a pass begun after a crash or a refusal included).
* `pick_steady`: no transaction but a new mark of the client adds to what is picked: a consent racing the pass is
  above the mark (refused at or below it), so it is not ended by a chunk.
Witnesses: `marked_witness` (an old grant refused before any chunk; a consent after the mark usable, and kept by a
chunk that names it: the chunk re-reads what it ends). Controls: `unread_mark_keeps_code` (`readMark` off: after the mark and a chunk of one grant, the other grant
answers a code), `tokens_by_chunk_live` (`endTokens` off: a token of a grant not yet ended is live after the mark),
`mark_without_floor_keeps` (`floor` off: a grant stamped by a leading clock stays usable after the mark),
`consent_below_mark_grows_pick` (`refuseAtMark` off: a consent at or below the mark adds to the pass's work).

What the Go must satisfy (the Go test list):
- [ ] the changed (or mismatched) document's first transaction: the document stored, the client's mark raised by the
  floor `greatest(OLD, now(), max(updated_at of the client's grants) + 1µs)` (never lowered), and every token carrying
  the client's id ended, all in one SERIALIZABLE transaction; no grant is ended in it (`marked_needs_new_consent`,
  `old_tokens_ended`);
- [ ] every reader of a grant reads the client's mark in its own transaction, in SQL, beside the person's cut: the
  live-grant read of `/authorize` and of the code's issue, the consent's write (a widen re-stamps a grant above the
  mark and gives it the consent's scopes only), and the list of the person's grants; a consent at or below the mark is
  refused (`readMark`, `refuseAtMark`);
- [ ] the stamp the mark is compared with is written by a consent alone (a create or a widen, from `z0.At`): no other
  write of a grant row (a patch, a use) raises it, or the mark compares a column only a consent writes; a write that
  raised it would make a consent of before usable again (the model's only writer of `made` is `consent`);
- [ ] each chunk is its own transaction: it re-reads the grants of the client still live at or below the mark, at most
  `n`, and ends them with the engine's set delete (rows, Hook, outbox row each, the cascade to their tokens); a
  refused chunk is logged and the pass stops; the hourly prune picks the same grants (the predicate of `picked`) and
  resumes (`chunk_pick`, `pass_converges`);
- [ ] tests: a client with three grants and their tokens, chunks of one, the second chunk refused by a row: every
  `/authorize` of the three persons shows the consent page, every old refresh and access token is refused, and the
  next prune ends the rest; a consent to the new document after the mark answers a code and no later chunk ends it;
  a code's issue racing the mark: one 40001, and the retry is refused or its code ended.

Not modelled: the scopes and audiences of a grant (`OAuthSpec`'s `widen` gives back only the consent's scopes); the
person's cut (`Offboard`); who may end a grant (the rows: the engine's set delete is `SetWrite.handler_set_exact` per
chunk); the document's content; the outbox.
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

/-- A grant: its id, its client, the stamp of its last consent, ended or not. -/
structure Grant where
  id : ℕ
  client : ℕ
  made : ℕ
  ended : Bool
  deriving DecidableEq, Repr

/-- A token: the grant it hangs on, its client, ended or not. -/
structure Tok where
  grant : ℕ
  client : ℕ
  ended : Bool
  deriving DecidableEq, Repr

structure St where
  grants : List Grant
  toks : List Tok
  mark : ℕ → ℕ

/-- The design's choices; each off is a control's design. -/
structure Cfg where
  readMark : Bool := true
  floor : Bool := true
  endTokens : Bool := true
  refuseAtMark : Bool := true

def design : Cfg := {}

inductive Ev
  | mark (c t : ℕ)
  | chunk (c : ℕ) (ids : List ℕ)
  | consent (gid c τ : ℕ)
  | issue (gid : ℕ)
  deriving DecidableEq, Repr

def setMark (m : ℕ → ℕ) (c v : ℕ) : ℕ → ℕ := fun x => if x = c then v else m x

/-- The largest stamp of the client's grants, read in the mark's transaction. -/
def stampMax (s : St) (c : ℕ) : ℕ := ((s.grants.filter (fun x => x.client == c)).map (·.made)).foldr max 0

/-- What every reader of a grant asks: not ended, and (when the readers read the mark) stamped above its client's mark. -/
def usable (g : Cfg) (s : St) (x : Grant) : Bool := !x.ended && (!g.readMark || decide (s.mark x.client < x.made))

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

/-- The live grant `gid` of the client `c`, which a consent re-stamps. -/
def own (c gid : ℕ) (x : Grant) : Bool := x.id == gid && x.client == c && !x.ended

def consentW (g : Cfg) (s : St) (gid c τ : ℕ) : St :=
  if g.refuseAtMark && decide (τ ≤ s.mark c) then s
  else if s.grants.any (own c gid) then
    { s with grants := s.grants.map (fun x => if own c gid x then { x with made := τ } else x) }
  else { s with grants := s.grants ++ [⟨gid, c, τ, false⟩] }

def issueW (g : Cfg) (s : St) (gid : ℕ) : St :=
  match s.grants.find? (fun x => x.id == gid && usable g s x) with
  | some x => { s with toks := s.toks ++ [⟨gid, x.client, false⟩] }
  | none => s

def step (g : Cfg) (s : St) : Ev → St
  | .mark c t => markW g s c t
  | .chunk c ids => chunkW s c ids
  | .consent gid c τ => consentW g s gid c τ
  | .issue gid => issueW g s gid

def run (g : Cfg) (s : St) (es : List Ev) : St := es.foldl (step g) s

/-- The stamps of the consents for client `c` in a run. -/
def stamps (c : ℕ) : List Ev → List ℕ
  | [] => []
  | .consent _ c' τ :: es => if c' = c then τ :: stamps c es else stamps c es
  | _ :: es => stamps c es

theorem stamps_cons (c : ℕ) (e : Ev) (es : List Ev) : stamps c (e :: es) = stamps c [e] ++ stamps c es := by
  cases e with
  | consent gid c' τ => by_cases h : c' = c <;> simp [stamps, h]
  | _ => simp [stamps]

theorem mark_step (g : Cfg) (s : St) (e : Ev) (c : ℕ) : s.mark c ≤ (step g s e).mark c := by
  cases e with
  | mark c' t =>
    simp only [step, markW, setMark]
    split_ifs <;> subst_vars <;> simp
  | chunk c' ids => exact le_refl _
  | consent gid c' τ =>
    simp only [step, consentW]
    split_ifs <;> exact le_refl _
  | issue gid =>
    simp only [step, issueW]
    split <;> exact le_refl _

theorem mark_run (g : Cfg) (c : ℕ) : ∀ (es : List Ev) (s : St), s.mark c ≤ (run g s es).mark c
  | [], _ => le_refl _
  | e :: es, s => le_trans (mark_step g s e c) (mark_run g c es (step g s e))

/-- A grant of the client after a step has the stamp of a grant of the client before it, or of the step's consent. -/
theorem made_step (g : Cfg) (s : St) (e : Ev) (c : ℕ) {x : Grant} (hx : x ∈ (step g s e).grants)
    (hc : x.client = c) : (∃ y ∈ s.grants, y.client = c ∧ y.made = x.made) ∨ x.made ∈ stamps c [e] := by
  cases e with
  | mark c' t => exact Or.inl ⟨x, hx, hc, rfl⟩
  | chunk c' ids =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    left
    refine ⟨y, hy, ?_, ?_⟩
    · rw [← hc]; split <;> rfl
    · split <;> rfl
  | consent gid c' τ =>
    simp only [step, consentW] at hx
    split_ifs at hx with h1 h2
    · exact Or.inl ⟨x, hx, hc, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases ho : own c' gid y = true
      · right
        simp only [ho, ↓reduceIte] at hc ⊢
        have : y.client = c' := by simp only [own, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho; exact ho.1.2
        simp [stamps, ← this, hc]
      · left
        simp only [ho, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact ⟨y, hy, hc, rfl⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl ⟨x, hx, hc, rfl⟩
      · simp only [List.mem_singleton] at hx
        subst hx
        right
        simp only at hc
        simp [stamps, hc]
  | issue gid =>
    simp only [step, issueW] at hx
    split at hx <;> exact Or.inl ⟨x, hx, hc, rfl⟩

theorem made_run (g : Cfg) (c : ℕ) : ∀ (es : List Ev) (s : St) {x : Grant}, x ∈ (run g s es).grants → x.client = c →
    (∃ y ∈ s.grants, y.client = c ∧ y.made = x.made) ∨ x.made ∈ stamps c es
  | [], s, x, hx, hc => Or.inl ⟨x, hx, hc, rfl⟩
  | e :: es, s, x, hx, hc => by
    rw [stamps_cons]
    rcases made_run g c es (step g s e) hx hc with ⟨y, hy, hyc, hym⟩ | h
    · rcases made_step g s e c hy hyc with ⟨z, hz, hzc, hzm⟩ | h
      · exact Or.inl ⟨z, hz, hzc, hzm.trans hym⟩
      · exact Or.inr (List.mem_append_left _ (hym ▸ h))
    · exact Or.inr (List.mem_append_right _ h)

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_stampMax {s : St} {c : ℕ} {y : Grant} (hy : y ∈ s.grants) (hc : y.client = c) : y.made ≤ stampMax s c :=
  le_foldr_max (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simp [hc]⟩, rfl⟩)

/-- **marked_needs_new_consent**. After the client's mark (`markW`, its first transaction) and ANY later run (chunks
of any part, refused chunks, consents, issues, other marks), every usable grant of the client carries the stamp of a
consent of that run: no consent given before the document changed answers a code, at every state of the pass. -/
theorem marked_needs_new_consent (s : St) (c t : ℕ) (es : List Ev) {x : Grant}
    (hx : x ∈ (run design (markW design s c t) es).grants) (hc : x.client = c)
    (hu : usable design (run design (markW design s c t) es) x = true) : x.made ∈ stamps c es := by
  rcases made_run design c es (markW design s c t) hx hc with ⟨y, hy, hyc, hym⟩ | h
  · exfalso
    have hle : y.made ≤ stampMax s c := le_stampMax hy hyc
    have hm1 : stampMax s c + 1 ≤ (markW design s c t).mark c := by
      simp only [markW, setMark, design, ↓reduceIte]
      exact le_trans (le_max_right t _) (le_max_right _ _)
    have hm2 := mark_run design c es (markW design s c t)
    have hlt : (run design (markW design s c t) es).mark c < x.made := by
      simp only [usable, design, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hu
      have h2 := of_decide_eq_true hu.2
      rw [hc] at h2
      exact h2
    omega
  · exact h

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
  | consent gid c τ =>
    simp only [step, consentW]
    split_ifs <;> exact ⟨k, hk, he⟩
  | issue gid =>
    simp only [step, issueW]
    split
    · have hi : i < s.toks.length := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨k, by simp [List.getElem?_append_left hi, hk], he⟩
    · exact ⟨k, hk, he⟩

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
grants. -/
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
the mark, a chunk only ends, an issue and another client's mark touch no grant of it. -/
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
  | consent gid c' τ =>
    simp only [step, consentW, design, Bool.true_and] at hx hp
    split_ifs at hx hp with h1 h2
    · exact ⟨x, ⟨hx, hp⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases ho : own c' gid y = true
      · exfalso
        have hyc : y.client = c' := by simp only [own, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho; exact ho.1.2
        simp only [ho, ↓reduceIte] at hp
        simp only [picked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨hcl, -⟩, hle⟩ := hp
        rw [hyc] at hcl
        subst hcl
        simp only [decide_eq_true_eq, not_le] at h1
        omega
      · simp only [Bool.not_eq_true] at ho
        refine ⟨y, ⟨hy, ?_⟩, by simp [ho]⟩
        simpa [picked, ho] using hp
    · rcases List.mem_append.1 hx with hx | hx
      · exact ⟨x, ⟨hx, hp⟩, rfl⟩
      · exfalso
        simp only [List.mem_singleton] at hx
        subst hx
        simp only [picked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨hcl, -⟩, hle⟩ := hp
        subst hcl
        simp only [decide_eq_true_eq, not_le] at h1
        omega
  | issue gid =>
    revert hx hp
    simp only [step, issueW]
    split <;> exact fun hx hp => ⟨x, ⟨hx, hp⟩, rfl⟩

/-! ### Witnesses and controls

Client 7 holds grants 1 and 2 (stamped 3) and a token on each. The document changes at 5. -/

def s0 : St := { grants := [⟨1, 7, 3, false⟩, ⟨2, 7, 3, false⟩], toks := [⟨1, 7, false⟩, ⟨2, 7, false⟩], mark := fun _ => 0 }

/-- Witness: after the mark at 5 and a chunk of grant 1 (the pass half done), grant 2 answers no code (the issue adds no
token) and every token is ended; a consent to the new document at 20 re-stamps grant 2: it answers a code, its stamp is
the consent's, the pass has nothing left to end, and a chunk listed before the consent that names grant 2 leaves it. -/
theorem marked_witness :
    (run design s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true] ∧
    pick (run design s0 [.mark 7 5, .chunk 7 [1]]) 7 = [2] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1], .consent 2 7 20, .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    pick (run design s0 [.mark 7 5, .chunk 7 [1], .consent 2 7 20]) 7 = [] ∧
    (run design s0 [.mark 7 5, .consent 2 7 20, .chunk 7 [1, 2], .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    stamps 7 [.chunk 7 [1], .consent 2 7 20, .issue 2] = [20] := by
  decide

/-- Control (`readMark` off, the readers as they are today): after the mark and a chunk of grant 1, grant 2, consented
to the old document, still answers a code: a new token on it lives. -/
theorem unread_mark_keeps_code :
    (run { readMark := false } s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    (run design s0 [.mark 7 5, .chunk 7 [1], .issue 2]).toks.map (·.ended) = [true, true] := by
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
    let s : St := { s0 with grants := [⟨1, 7, 3, false⟩, ⟨2, 7, 9, false⟩] }
    (run { floor := false } s [.mark 7 5, .issue 2]).toks.map (·.ended) = [true, true, false] ∧
    (run design s [.mark 7 5, .issue 2]).toks.map (·.ended) = [true, true] ∧
    (run design s [.mark 7 5]).mark 7 = 10 := by
  decide

/-- Control (`refuseAtMark` off): a consent stamped 4, at or below the mark 5 (a lagging clock), makes a grant the
pass must end: `pick_steady` fails; the design refuses the consent. -/
theorem consent_below_mark_grows_pick :
    pick (run { refuseAtMark := false } s0 [.mark 7 5, .consent 3 7 4]) 7 = [1, 2, 3] ∧
    pick (run design s0 [.mark 7 5, .consent 3 7 4]) 7 = [1, 2] := by
  decide

end Z0laws.ClientMark

import Mathlib.Tactic

/-!
# SessionAsk: the `session` table is asked in the issuing transaction

The defect: the module's issue (`askSession`, z0 150a4857
`contrib/identity/session_ask.go:148-181`) ran inside its SERIALIZABLE transaction on connection A and asked through
`z0.Allowed`, which outside a Hook reads in a snapshot of its own (`App.ask`: `store.View`) on a second connection B.
`Session`'s header allowed that ("the ask may read the table in another snapshot"); this module is why
it no longer does. Isolation is chosen per case; this module says which one the issue needs.

Model. `d` is everything the ask reads: the active version of `session`, its rows, and every row its conditions and
inputs read (an `Exists`, a `$input` count). `tbl d p` is the table's answer at `d` for the principal `p` of an issue
(`Session.SP` is one instance): allow `some true`, `forbidden` `some false`, `undetermined` `none`. `fams` are the
families issued (a login's record and its token rows), each live or ended. A command is one transaction; `run` plays
them in the database's serial order, which is what SERIALIZABLE gives (assumed, as in `Reference`: PostgreSQL's SSI
provides it for transactions that are ALL SERIALIZABLE, the issue and the writer both, when the reads named in
`skew_needs_ssi` are SQL in their transactions; SSI tracks no transaction of a lower level).
- `issue p`: the ask is a read of the issuing transaction, so the read of `d` and the family's write are ONE command.
- `put a p`: the issue's write when the answer `a` was read by another transaction (the ask on connection B). The
  answer travels in the process's memory, where the database cannot see it; the ask itself writes nothing, so in the
  serial order it is only the state it read.
- `cut d' sc`: a sweeping writer of scope `sc` (the principals whose families it reads: a user, or every user):
  installs `d'` and ends every live family of a principal in `sc` that `d'` does not allow, reading those families by
  a predicate over the principal. z0's instances: a Hook or a Do that ends a user's sessions in the transaction that
  removes what the rows require (a membership an `Exists` reads, an activated version that demands `mfa`), the delete
  of a user (its cascade into the records), `identity.end_credentials`.
- `change d'`: a writer that installs `d'` and reads no family (a version activated alone, an app row written with
  no sweeping Hook). A family issued before it lives until its tokens expire or a refresh asks again:
  `Session.refresh_cuts`, not this module.
- `stop q`: an END, a writer that ends the families at the places `q` picks (a family's place is the
  order of its issue: its digest) and changes nothing the ask reads: a logout (`endBrowserSQL`), the end of one token.

Laws (per principal `p`: z0's sweeps are per user, and plain changes to others are routine).
- `asked_keeps_cut` (the law): with every ask in its issuing transaction, in every serial history in which each
  writer that takes `p`'s allowance away is a sweep whose scope holds `p` (`Covered`: issues of anyone, sweeps of any
  scope, plain changes that leave `p` allowed), no live family of `p` is refused by the table in force.
- `sweep_keeps_allowed`: a sweep ends only families of its scope that the new table does not allow.
- `ends_keep_cut`: ends at ANY serial places of a history keep the law as soon as the history without them is
  `Covered`. Every placement gives a state `Below` the history without ends (`below_run`: the same table, the same
  families at the same places, each at most as live) and the invariant is closed downward (`invP_below`).
  Non-vacuity `end_story`. `rc_ends_keep_cut` is the READ COMMITTED form: every state `Below` the state of the
  SERIALIZABLE writers' own `Covered` history keeps the law, so an end needs no serial place: a one-row conditional
  `UPDATE` at READ COMMITTED, which SSI does not track, keeps the law. Witness and control `rc_end_witness`.
- `change_around_ask_is_serial`: a writer that reads no family is no race wherever the ask read: an ask that read
  after any prefix of such writers and before the rest gives the history "the prefix, the issue asked in its
  transaction, the rest". With the ask in the issuing transaction, SERIALIZABLE orders the issue before every such
  writer that commits after its first statement (the snapshot); one that committed between its BEGIN (the `now()` of
  its tokens) and that statement is read, so the `iat` precedes the commit of a version the issue was judged by, as
  `Session`'s header states.
- `skew_needs_ssi`: the issue and a sweeping writer form a cycle of two rw-antidependencies (the issue reads what the
  writer writes; the writer's predicate read covers the row the issue inserts) and no write-write conflict (the issue
  inserts a new row, the writer updates old ones): only SSI's rw tracking sees them, so first-updater-wins
  (REPEATABLE READ) does not. The read and write sets are written by hand; Go-must 3's REPEATABLE READ run is their
  tie to PostgreSQL.
Controls.
- `put_breaks` (the ask in another snapshot): the serial history "ask (B), cut, put" ends with a live family the
  table in force refuses. It is serial, so no isolation level refuses it: the stale answer passes through the
  process's memory. READ COMMITTED with the ask in the issuing transaction is the same history (each statement takes
  its own snapshot, and the writer commits between the ask's statements and the insert).
- `untracked_sweep_no_cycle` and `bounded_sweep_breaks` (Go-must 5): a sweeping writer at READ COMMITTED, or one whose
  read of the families is bounded (`created_at <= cut`), forms no cycle with the issue; SSI commits both, issue first,
  and the writer (`cutOld`: its read bounded to the rows stored before) leaves the issue's family live under a table
  that refuses it, where the design's `cut` in the same history ends it.
- `snapshot_isolation_breaks` (the ask in the transaction, at REPEATABLE READ): the issue and the cut each read the
  same snapshot, their writes merged (a state built by hand, which no serial step reaches): a live family the table
  refuses (write skew). Each serial order of the two keeps the invariant: the cut ends the family, or the issue is
  refused.
Non-vacuity: `story` (an issue allowed, a cut that ends it, an issue then refused); `end_story`; `two_users_story` (a plain change
refuses B while B's family lives, and the race of A against a sweep of A still holds; the same history with the ask in
another snapshot breaks A); `put_breaks_instance`.

The isolation the issue needs: SERIALIZABLE. A read (the table, the rows its conditions read) decides a write (the
family, its record, its tokens), and a concurrent writer may write what was read and read what is written: write
skew (Adya G2, an rw cycle), which `snapshot_isolation_breaks` shows REPEATABLE READ admits.

What it does NOT say: the pool. Two connections per issue deadlock a pool of n under n concurrent issues; one
connection per issue is a property of the Go (Go-must 1), which a theorem here would only restate. A refresh: its
rotation UPDATEs the family's own row, which a sweep UPDATEs too, so a write-write conflict aborts one of them under
either design; the model's `issue` is a new family (a login, a code's redemption, a browser login, an enrol confirm).
A plain change that takes `p`'s allowance away while `p` has a live family (`Session.refresh_cuts`). PostgreSQL's SSI
beyond its finding a cycle of rw-antidependencies among the SERIALIZABLE transactions it tracks (its false positives
and summarization only add aborts); the SQL of the judge.

The world the Go must make true (the Go test list):
1. One connection per issue. The ask runs on the issuing transaction's connection (a core seam that judges through
   the caller's transaction, as a Hook's question reads through its write's): no `store.View`, no second pool acquire
   between the issue's BEGIN and its COMMIT, on every caller of `askSession` (`pairWriter`, `newBrowser`, `issueCode`,
   `codeGrant`, `rotate`, `clientGrant`, `enrolStep`, `askCode`). Tests, the decisive one first: a login, a code
   redemption and a refresh succeed on a pool of `MaxConns = 1`; the 50 parallel redemptions of one code
   (`TestParallelRedemptionOfOneCodeLeavesAtMostOneFamily`) at pool size 12 all answer before their deadline with at
   most one family; and one issue alone takes one acquire per try (pgxpool's `Stat().AcquireCount()` delta).
2. The question in the transaction. Every read the ask makes (the active version, its rows, the record, each `Exists`
   and `$input` count) is a statement of the issuing transaction, so it reads the issue's snapshot and takes its SIRead
   locks; every run of the retried callback asks again; the instant asked is that transaction's `now()`, the `iat` of
   its tokens (the model's), which the Go stores as `auth_time` and the base of `expires_at`: `iat` = `auth_time`
   The rows' `created_at` is `z0.At`, the request's clock: `IdentityPredicates` models it, and no law here
   reads it. The code comment of `askSession` then says what the code does.
3. The issue transaction stays SERIALIZABLE, pinned in its BEGIN (not left to `default_transaction_isolation`):
   never REPEATABLE READ (`snapshot_isolation_breaks`), never READ COMMITTED (`put_breaks`). Tests: an issue on a role
   whose `default_transaction_isolation` is `read committed` still runs SERIALIZABLE (`SHOW transaction_isolation`
   inside the callback); the race of Go-must 4 with the issue forced to REPEATABLE READ commits both (the red that ties
   `skew_needs_ssi` to PostgreSQL), and at SERIALIZABLE does not. One exception: `askCode` runs REPEATABLE READ READ
   ONLY; its verdict only routes the user before the consent page, and `issueCode` asks again in the transaction that
   issues.
4. The race (`asked_keeps_cut`, red on 150a4857 by `put_breaks`): a SERIALIZABLE writer that, in one transaction,
   removes what the `session` rows require for a user (an `Exists` row, or a version that refuses) and revokes that
   user's live families by a predicate read (tokens `actor_id = $1 AND deleted_at IS NULL`), committed after an
   issue's ask and before its INSERT: never both commit leaving a live family the table now refuses. The issue fails
   with 40001, retries, asks again and is refused (or the writer retries and ends the family). On 150a4857 both commit.
   The writer is injected by a test seam that runs after the ask's answer and before the issue's first write (the
   module's `spy` runs before the ask, so it is not that seam).
5. Every writer that ends families AND takes a principal's allowance away (it changes `d`: a row, a version, a row an
   `Exists` reads) is a sweep the law covers (`Covered`): it runs at SERIALIZABLE (a Hook's or a Do's
   sweep, the user's delete and its cascade into the records, `identity.end_credentials`), and its read of the
   families is a predicate over the principal (tokens `actor_id = $1 AND deleted_at IS NULL`, records
   `user_id = $1 AND deleted_at IS NULL`) with no bound that a concurrent issue's new row can fall outside (`created_at <= cut`, as in
   `identity.users_cut_tokens`, misses it: that trigger ends by the identity floor the verifier enforces, not by the
   `session` table, and an app's sweep written so would not be covered). Test: the race of Go-must 4 run with z0's own
   sweeping writers (the user's delete, `end_credentials`), not only the hand-written SQL.
   A writer that ONLY ends families (an end, `stop`: a logout, the end of one token or of one family by its id) needs
   no isolation level for this law (`rc_ends_keep_cut`), on two world conditions that make the state the database
   reaches `Below` the SERIALIZABLE writers' serial state (its hypothesis `hu`, not proved here): the end writes only
   `deleted_at` of the rows it names (it makes nothing live and changes no table), and no SERIALIZABLE writer's effect
   depends on having read a family live or ended (`below_step`: an issue reads the table, a sweep only ends; a new
   SERIALIZABLE writer that reads a family's liveness to decide what it writes needs its own argument); other laws may
   still bind it (`/revoke` ends a family that a
   rotation can add to concurrently: `Tokens.rc_family_end_misses_successor` keeps it SERIALIZABLE). A logout at READ
   COMMITTED is such an end: `endBrowserSQL` reads and writes only its own token row by digest, and the
   deferred `session_settle` reads only the rows of its own record (a browser record is named by its one token,
   `IdentityPredicates` Go-must 6's `Shape`). If a condition of the `session` table reads `sessions` or `token` rows (a
   count of a user's live sessions), the end also changes `d`; that part is a plain change that reads no family of a
   concurrent issue (`change_around_ask_is_serial`), outside `Covered` when it refuses someone, as every plain change
   is (`Session.refresh_cuts`). Test: a logout racing an issue of the same user (the issue's ask then its INSERT, the
   logout committed between them, the logout at READ COMMITTED): both commit, the new family is live and allowed, the
   old one ended.
-/

namespace Z0laws.SessionAsk

/-- A family issued (a login's record and its token rows): the principal it was issued for, live or ended. -/
structure Fam (P : Type) where
  p : P
  live : Bool
  deriving DecidableEq, Repr

/-- The store: `d` is everything the ask reads, `fams` the families issued. -/
structure St (D P : Type) where
  d : D
  fams : List (Fam P)
  deriving DecidableEq, Repr

/-- The commands, each one transaction in the database's serial order. -/
inductive Ev (D P : Type)
  /-- an issue whose ask is a read of its own transaction: the read of `d` and the family's write are one command -/
  | issue (p : P)
  /-- the write of an issue whose answer `a` another transaction read -/
  | put (a : Option Bool) (p : P)
  /-- a sweeping writer of scope `sc`: installs `d'` and ends every live family of `sc` that `d'` does not allow -/
  | cut (d' : D) (sc : P → Bool)
  /-- a writer that installs `d'` and reads no family -/
  | change (d' : D)
  /-- a sweep Go-must 5 forbids: its read of the families is bounded (`created_at <= cut`) to the first `n` rows -/
  | cutOld (d' : D) (sc : P → Bool) (n : Nat)
  /-- an END: a writer that ends the families at the positions `q` picks (a family is named by its
  place, the order of its issue: its digest) and changes nothing the ask reads, `d`: a logout, the end of one token -/
  | stop (q : Nat → Bool)

variable {D P : Type}

/-- The issue's write: a live family when the answer is allow; a refusal or no answer writes nothing (rolled back). -/
def grant (s : St D P) (a : Option Bool) (p : P) : St D P :=
  if a = some true then { s with fams := s.fams ++ [⟨p, true⟩] } else s

/-- Every family of the scope `sc` that the table at `d'` does not allow, ended; the others kept as they are. -/
def sweep (tbl : D → P → Option Bool) (d' : D) (sc : P → Bool) (fs : List (Fam P)) : List (Fam P) :=
  fs.map fun f => if sc f.p = true ∧ tbl d' f.p ≠ some true then { f with live := false } else f

/-- The families at the positions `q` picks, ended (from position `i`). -/
def endAt (q : Nat → Bool) : Nat → List (Fam P) → List (Fam P)
  | _, [] => []
  | i, f :: fs => (if q i then { f with live := false } else f) :: endAt q (i + 1) fs

def step (tbl : D → P → Option Bool) (s : St D P) : Ev D P → St D P
  | .issue p => grant s (tbl s.d p) p
  | .put a p => grant s a p
  | .cut d' sc => ⟨d', sweep tbl d' sc s.fams⟩
  | .change d' => { s with d := d' }
  | .cutOld d' sc n => ⟨d', sweep tbl d' sc (s.fams.take n) ++ s.fams.drop n⟩
  | .stop q => { s with fams := endAt q 0 s.fams }

/-- A serial history. -/
def run (tbl : D → P → Option Bool) (s : St D P) (es : List (Ev D P)) : St D P := es.foldl (step tbl) s

theorem run_append (tbl : D → P → Option Bool) (s : St D P) (a b : List (Ev D P)) :
    run tbl s (a ++ b) = run tbl (run tbl s a) b := List.foldl_append ..

/-- No live family of `p` is refused (or left undecided) by the table in force. -/
def InvP (tbl : D → P → Option Bool) (p : P) (s : St D P) : Prop :=
  ∀ f ∈ s.fams, f.p = p → f.live = true → tbl s.d p = some true

/-- A command of the asked design that cannot take `p`'s allowance away unseen, at the state `s` it runs in: an issue
asked in its transaction (anyone's), a sweep whose scope holds `p` or that leaves `p` allowed, a plain change that
leaves `p` allowed. An issue on another transaction's answer (`put`) is never one. -/
def Safe (tbl : D → P → Option Bool) (p : P) (s : St D P) : Ev D P → Prop
  | .issue _ => True
  | .cut d' sc => sc p = true ∨ (tbl s.d p = some true → tbl d' p = some true)
  | .change d' => tbl s.d p = some true → tbl d' p = some true
  | .put _ _ => False
  | .cutOld _ _ _ => False
  | .stop _ => True

/-- Every command of the history is `Safe` for `p` at the state it runs in. -/
def Covered (tbl : D → P → Option Bool) (p : P) : St D P → List (Ev D P) → Prop
  | _, [] => True
  | s, e :: es => Safe tbl p s e ∧ Covered tbl p (step tbl s e) es

/-- What two lists of families related pointwise share: each member of the first has one in the second. -/
theorem forall₂_exists {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hr ht, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := forall₂_exists ht h
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- One family is at most as live as another of the same principal. -/
def LeF (f g : Fam P) : Prop := f.p = g.p ∧ (f.live = true → g.live = true)

/-- An end leaves each family at its place, of the same principal, at most as live. -/
theorem endAt_le (q : Nat → Bool) : ∀ (i : Nat) (fs : List (Fam P)), List.Forall₂ LeF (endAt q i fs) fs
  | _, [] => .nil
  | i, f :: fs => by
    refine .cons ?_ (endAt_le q (i + 1) fs)
    by_cases h : q i = true
    · simp [endAt, h, LeF]
    · simp [endAt, h, LeF]

theorem invP_step {tbl : D → P → Option Bool} {p : P} {s : St D P} (hs : InvP tbl p s) :
    ∀ e : Ev D P, Safe tbl p s e → InvP tbl p (step tbl s e)
  | .issue q, _ => by
    change InvP tbl p (grant s (tbl s.d q) q)
    unfold grant
    split
    · next h =>
      intro f hf hfp hl
      rcases List.mem_append.1 hf with hf | hf
      · exact hs f hf hfp hl
      · rw [List.mem_singleton] at hf; subst hf; subst hfp; exact h
    · exact hs
  | .cut d' sc, hsafe => by
    intro f hf hfp hl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    by_cases hc : sc g.p = true ∧ tbl d' g.p ≠ some true
    · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hl; exact absurd hl (by simp)
    · simp only [hc, ↓reduceIte] at hfp hl
      subst hfp
      by_cases hd : tbl d' g.p = some true
      · exact hd
      · have hsc : sc g.p = false := by
          by_contra h; exact hc ⟨by simpa using h, hd⟩
        rcases hsafe with h | h
        · rw [hsc] at h; exact absurd h (by simp)
        · exact h (hs g hg rfl hl)
  | .change d', hsafe => fun f hf hfp hl => hsafe (hs f hf hfp hl)
  | .stop q, _ => fun f hf hfp hl => by
    obtain ⟨g, hg, hpg, hlg⟩ := forall₂_exists (endAt_le q 0 s.fams) hf
    exact hs g hg (hpg.symm.trans hfp) (hlg hl)

/-- **asked_keeps_cut** (the law). Rule: "every path that issues asks the `session` table in the transaction that
issues", under SERIALIZABLE (one serial order of whole transactions): for a principal `p`, whatever issues of anyone,
sweeps of any scope and plain changes race, as long as every writer that takes `p`'s allowance away sweeps `p`, no
live family of `p` is refused by the table in force. -/
theorem asked_keeps_cut (tbl : D → P → Option Bool) (p : P) :
    ∀ (es : List (Ev D P)) (s : St D P), InvP tbl p s → Covered tbl p s es → InvP tbl p (run tbl s es)
  | [], _, hs, _ => hs
  | e :: es, s, hs, ⟨he, hes⟩ => asked_keeps_cut tbl p es (step tbl s e) (invP_step hs e he) hes

/-- **sweep_keeps_allowed**. A sweep ends no family outside its scope and none the new table allows. -/
theorem sweep_keeps_allowed (tbl : D → P → Option Bool) (d' : D) (sc : P → Bool) (fs : List (Fam P)) (f : Fam P)
    (hf : f ∈ fs) (hk : sc f.p = false ∨ tbl d' f.p = some true) : f ∈ sweep tbl d' sc fs := by
  refine List.mem_map.2 ⟨f, hf, ?_⟩
  have : ¬ (sc f.p = true ∧ tbl d' f.p ≠ some true) := by
    rcases hk with h | h <;> simp [h]
  simp only [this, ↓reduceIte]

theorem run_changes (tbl : D → P → Option Bool) :
    ∀ (cs : List D) (s : St D P), run tbl s (cs.map Ev.change) = { s with d := cs.foldl (fun _ x => x) s.d }
  | [], _ => rfl
  | c :: cs, s => by
    simp only [List.map_cons, run, List.foldl_cons] at *
    exact run_changes tbl cs _

theorem put_after_changes (tbl : D → P → Option Bool) (s : St D P) (p : P) (cs : List D) :
    run tbl s (cs.map Ev.change ++ [.put (tbl s.d p) p]) = run tbl s (.issue p :: cs.map Ev.change) := by
  have h1 : run tbl s (cs.map Ev.change ++ [.put (tbl s.d p) p]) =
      grant (run tbl s (cs.map Ev.change)) (tbl s.d p) p := by
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
  have h2 : run tbl s (.issue p :: cs.map Ev.change) = run tbl (grant s (tbl s.d p) p) (cs.map Ev.change) := rfl
  have hd : (grant s (tbl s.d p) p).d = s.d := by unfold grant; split <;> rfl
  rw [h1, h2, run_changes, run_changes, hd]
  unfold grant
  split <;> rfl

/-- **change_around_ask_is_serial**. Writers that read no family are no race wherever the ask read: the ask read
after the plain changes `cs1` (its answer is the table at that state) and before `cs2`, then the issue wrote; the
history equals the serial one "`cs1`, the issue asked in its own transaction, `cs2`". -/
theorem change_around_ask_is_serial (tbl : D → P → Option Bool) (s : St D P) (p : P) (cs1 cs2 : List D) :
    run tbl s ((cs1 ++ cs2).map Ev.change ++ [.put (tbl (run tbl s (cs1.map Ev.change)).d p) p]) =
      run tbl s (cs1.map Ev.change ++ .issue p :: cs2.map Ev.change) := by
  rw [List.map_append, List.append_assoc, run_append tbl s (cs1.map Ev.change),
    run_append tbl s (cs1.map Ev.change)]
  exact put_after_changes tbl _ p cs2

/-- **put_breaks** (control: the ask in another snapshot). The ask (transaction B) reads `s`, where the table allows
`p`; a sweeping writer whose scope holds `p` installs `d'`, which does not, and commits; the issue then writes on B's
answer. The history is serial (B, the writer, the issue), so every isolation level admits it, and a live family of
`p` the table in force refuses remains. Neither serial order of the asked design leaves one (`asked_keeps_cut`). -/
theorem put_breaks (tbl : D → P → Option Bool) (s : St D P) (p : P) (d' : D) (sc : P → Bool)
    (hs : tbl s.d p = some true) (hd' : tbl d' p ≠ some true) :
    ¬ InvP tbl p (run tbl s [.cut d' sc, .put (tbl s.d p) p]) := by
  intro h
  have hm : (⟨p, true⟩ : Fam P) ∈ (run tbl s [.cut d' sc, .put (tbl s.d p) p]).fams := by
    simp [run, step, grant, hs]
  have hdd : (run tbl s [.cut d' sc, .put (tbl s.d p) p]).d = d' := by simp [run, step, grant, hs]
  exact hd' (hdd ▸ h _ hm rfl rfl)

/-- The instance: membership as the whole of `d` (`true`: the user is in the group an `Exists` row requires). -/
def tblM : Bool → Unit → Option Bool := fun d _ => some d

/-- The scope of every user. -/
def all : P → Bool := fun _ => true

theorem put_breaks_instance :
    InvP tblM () (⟨true, []⟩ : St Bool Unit) ∧
    ¬ InvP tblM () (run tblM ⟨true, []⟩ [.cut false all, .put (tblM true ()) ()]) ∧
    InvP tblM () (run tblM ⟨true, []⟩ [.cut false all, .issue ()]) ∧
    InvP tblM () (run tblM ⟨true, []⟩ [.issue (), .cut false all]) :=
  ⟨by intro f hf; simp at hf, put_breaks tblM ⟨true, []⟩ () false all rfl (by simp [tblM]),
    asked_keeps_cut tblM () _ _ (by intro f hf; simp at hf) (by simp [Covered, Safe, all]),
    asked_keeps_cut tblM () _ _ (by intro f hf; simp at hf) (by simp [Covered, Safe, all])⟩

/-- **story** (non-vacuity). An issue allowed, a sweeping writer that ends it, an issue then refused; the invariant
holds at the end, and the first family was live before the cut. -/
theorem story :
    run tblM ⟨true, []⟩ [.issue ()] = ⟨true, [⟨(), true⟩]⟩ ∧
    run tblM ⟨true, []⟩ [.issue (), .cut false all] = ⟨false, [⟨(), false⟩]⟩ ∧
    run tblM ⟨true, []⟩ [.issue (), .cut false all, .issue ()] = ⟨false, [⟨(), false⟩]⟩ ∧
    InvP tblM () (run tblM ⟨true, []⟩ [.issue (), .cut false all, .issue ()]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact asked_keeps_cut tblM () _ _ (by intro f hf; simp at hf) (by simp [Covered, Safe, all])

/-- Two users, `false` = A and `true` = B; `d` = (A allowed, B allowed). -/
def tbl2 : Bool × Bool → Bool → Option Bool := fun d u => some (if u then d.2 else d.1)

/-- The scope of one user. -/
def only (u : Bool) : Bool → Bool := fun v => v == u

/-- The history of `two_users_story`: B logs in, a plain change refuses B (B's family lives on), A logs in, a sweep
of A refuses A. -/
def h2 : List (Ev (Bool × Bool) Bool) :=
  [.issue true, .change (true, false), .issue false, .cut (false, false) (only false)]

/-- A sweep of B that leaves A allowed: A and B log in, a sweep of B refuses B. For A it is `Safe` by the second
disjunct only (its scope does not hold A). -/
def h3 : List (Ev (Bool × Bool) Bool) :=
  [.issue false, .issue true, .cut (true, false) (only true)]

/-- **two_users_story** (non-vacuity of the per-user law). After `h2` B's family is live while the table refuses B (a
plain change: `Session.refresh_cuts`), and A's family is ended: the law for A holds. With A's ask read before the sweep
in another snapshot, A's family outlives it. After `h3` (a sweep of B) A's family is still live and A's law holds through
the second disjunct of `Safe`. -/
theorem two_users_story :
    run tbl2 ⟨(true, true), []⟩ h2 = ⟨(false, false), [⟨true, true⟩, ⟨false, false⟩]⟩ ∧
    InvP tbl2 false (run tbl2 ⟨(true, true), []⟩ h2) ∧
    ¬ InvP tbl2 true (run tbl2 ⟨(true, true), []⟩ h2) ∧
    ¬ InvP tbl2 false (run tbl2 ⟨(true, true), []⟩
      [.issue true, .change (true, false), .cut (false, false) (only false), .put (some true) false]) ∧
    run tbl2 ⟨(true, true), []⟩ h3 = ⟨(true, false), [⟨false, true⟩, ⟨true, false⟩]⟩ ∧
    Covered tbl2 false ⟨(true, true), []⟩ h3 ∧
    InvP tbl2 false (run tbl2 ⟨(true, true), []⟩ h3) := by
  have hc : Covered tbl2 false ⟨(true, true), []⟩ h3 := by simp [h3, Covered, Safe, step, grant, tbl2, only]
  refine ⟨by decide, asked_keeps_cut tbl2 false _ _ (by intro f hf; simp at hf)
    (by simp [h2, Covered, Safe, step, grant, tbl2, only]), ?_, ?_, by decide, hc,
    asked_keeps_cut tbl2 false _ _ (by intro f hf; simp at hf) hc⟩
  · intro h
    exact absurd (h ⟨true, true⟩ (by decide) rfl rfl) (by decide)
  · intro h
    exact absurd (h ⟨false, true⟩ (by decide) rfl rfl) (by decide)

/-- **snapshot_isolation_breaks** (control: the ask in the transaction at REPEATABLE READ). The issue and a sweeping
writer whose scope holds `p` each run on the snapshot `s`: the issue reads `d` allowing `p` and inserts its family,
the writer reads the families (not the new row) and ends the refused ones. Their writes merged leave a live family of
`p` the table refuses (write skew). Each serial order of the two keeps the invariant: issue first, the cut ends the
family; cut first, the issue is refused and writes nothing. -/
theorem snapshot_isolation_breaks (tbl : D → P → Option Bool) (s : St D P) (p : P) (d' : D) (sc : P → Bool)
    (hi : InvP tbl p s) (hsc : sc p = true) (hs : tbl s.d p = some true) (hd' : tbl d' p ≠ some true) :
    ¬ InvP tbl p (⟨d', sweep tbl d' sc s.fams ++ [⟨p, true⟩]⟩ : St D P) ∧
    run tbl s [.issue p, .cut d' sc] = ⟨d', sweep tbl d' sc s.fams ++ [⟨p, false⟩]⟩ ∧
    run tbl s [.cut d' sc, .issue p] = ⟨d', sweep tbl d' sc s.fams⟩ ∧
    InvP tbl p (run tbl s [.issue p, .cut d' sc]) ∧ InvP tbl p (run tbl s [.cut d' sc, .issue p]) := by
  refine ⟨fun h => hd' (h ⟨p, true⟩ (by simp) rfl rfl), ?_, ?_,
    asked_keeps_cut tbl p _ _ hi (by simp [Covered, Safe, hsc]),
    asked_keeps_cut tbl p _ _ hi (by simp [Covered, Safe, hsc])⟩
  · simp [run, step, grant, hs, sweep, hd', hsc]
  · simp [run, step, grant, hd']

/-- The keys the issue and the sweeping writer touch: the table (with the rows its conditions read), the families
stored before, and the row the issue inserts. -/
inductive Key | table | famOld | famNew
  deriving DecidableEq, Repr

/-- The transactions: the issue, the sweeping writer of the design, and two writers Go-must 5 forbids: one whose
read of the families is bounded (`created_at <= cut`: the issue's new row falls outside it), and one at READ
COMMITTED (it takes no SIRead lock, so SSI sees none of its reads). -/
inductive Tx | issue | cut | cutBounded | cutRC
  deriving DecidableEq, Repr

/-- What each reads: the issue's ask reads the table in its transaction; the writer's predicate read of the user's
live families covers old rows and a row inserted concurrently (Go-must 5: no bound it can fall outside). -/
def reads : Tx → List Key
  | .issue => [.table]
  | .cut => [.famOld, .famNew]
  | .cutBounded => [.famOld]
  | .cutRC => []

/-- What each writes: the issue inserts a new row; the writer writes the table and updates old rows. -/
def writes : Tx → List Key
  | .issue => [.famNew]
  | .cut => [.table, .famOld]
  | .cutBounded => [.table, .famOld]
  | .cutRC => [.table, .famOld]

/-- An rw-antidependency between concurrent `a` and `b`: `a` read a key `b` writes. -/
def rw (a b : Tx) : Bool := (reads a).any (· ∈ writes b)

/-- A write-write conflict: both write one key (first-updater-wins aborts one even at REPEATABLE READ). -/
def ww (a b : Tx) : Bool := (writes a).any (· ∈ writes b)

/-- **skew_needs_ssi**. The issue and the sweeping writer form a cycle of two rw-antidependencies and have no
write-write conflict: SERIALIZABLE (SSI) finds the cycle and aborts one, REPEATABLE READ has nothing to find. Both
transactions must be SERIALIZABLE and both reads SQL in them for SSI to see them: the ask's statements on the issuing
connection, and the writer's predicate read of the families. -/
theorem skew_needs_ssi : rw .issue .cut = true ∧ rw .cut .issue = true ∧ ww .issue .cut = false := by decide

/-- **untracked_sweep_no_cycle** (control, Go-must 5). A writer whose read of the families is bounded, or that runs
at READ COMMITTED, leaves only the edge issue → writer: no cycle and no write-write conflict, so SSI commits both, in
the order "the issue, then the writer", and the writer never sees the new row (`bounded_sweep_breaks`). -/
theorem untracked_sweep_no_cycle :
    rw .issue .cutBounded = true ∧ rw .cutBounded .issue = false ∧ ww .issue .cutBounded = false ∧
    rw .issue .cutRC = true ∧ rw .cutRC .issue = false ∧ ww .issue .cutRC = false := by decide

/-- **bounded_sweep_breaks** (control, Go-must 5). A sweep whose scope holds `p` but whose read of the families is
bounded to the rows stored before the issue (`cutOld`), serialized after the issue (the order SSI gives a bounded
writer; for a READ COMMITTED writer, the outcome when its UPDATE's snapshot precedes the issue's commit): a live
family of `p` the table in force refuses remains. The same history with the design's sweep (`cut`, which reads every
row) keeps `InvP`: the bound is the only difference. -/
theorem bounded_sweep_breaks (tbl : D → P → Option Bool) (s : St D P) (p : P) (d' : D) (sc : P → Bool)
    (hi : InvP tbl p s) (hsc : sc p = true) (hs : tbl s.d p = some true) (hd' : tbl d' p ≠ some true) :
    ¬ InvP tbl p (run tbl s [.issue p, .cutOld d' sc s.fams.length]) ∧
    InvP tbl p (run tbl s [.issue p, .cut d' sc]) := by
  refine ⟨?_, asked_keeps_cut tbl p _ _ hi (by simp [Covered, Safe, hsc])⟩
  have h1 : run tbl s [.issue p, .cutOld d' sc s.fams.length] =
      ⟨d', sweep tbl d' sc s.fams ++ [⟨p, true⟩]⟩ := by
    simp only [run, List.foldl_cons, List.foldl_nil, step, grant, hs, ↓reduceIte, List.take_left' rfl,
      List.drop_left' rfl]
  rw [h1]
  exact fun h => hd' (h ⟨p, true⟩ (by simp) rfl rfl)

/-! ## Ends, at any isolation level

An end (`stop`) only ends families and writes nothing the ask reads. `ends_keep_cut`: wherever ends run in a history,
the invariant holds as soon as the history without them is `Covered`. The proof is that every placement of the ends
gives a state `Below` the history without them (`below_run`: the same table, the same families at the same places,
each at most as live), and `InvP` is closed downward (`invP_below`). That is why an end needs no place in the serial
order: a one-row `UPDATE` at READ COMMITTED takes part in no SSI, so PostgreSQL may commit it in a history with no
serial order of it with the SERIALIZABLE transactions; its effect is still "these families ended", which no placement
can turn into a live family the table refuses. -/

/-- `s` is `t` with more families ended: the same table, the same families at the same places, each live in `s` only
if live in `t`. -/
def Below (s t : St D P) : Prop := s.d = t.d ∧ List.Forall₂ LeF s.fams t.fams

/-- The command is an end. -/
def Ev.isStop : Ev D P → Bool
  | .stop _ => true
  | _ => false

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {a1 : List α} {a2 : List β} {b1 : List α} {b2 : List β}, List.Forall₂ R a1 a2 → List.Forall₂ R b1 b2 →
      List.Forall₂ R (a1 ++ b1) (a2 ++ b2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons r t, h => .cons r (forall₂_append t h)

theorem forall₂_map {α : Type} {R S : α → α → Prop} (m : α → α) (hm : ∀ a b, R a b → S (m a) (m b)) :
    ∀ {l1 l2 : List α}, List.Forall₂ R l1 l2 → List.Forall₂ S (l1.map m) (l2.map m)
  | _, _, .nil => .nil
  | _, _, .cons r t => .cons (hm _ _ r) (forall₂_map m hm t)

theorem leF_refl : ∀ l : List (Fam P), List.Forall₂ LeF l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl, id⟩ (leF_refl l)

theorem leF_trans : ∀ {a b c : List (Fam P)}, List.Forall₂ LeF a b → List.Forall₂ LeF b c → List.Forall₂ LeF a c
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons r1 t1, .cons r2 t2 => .cons ⟨r1.1.trans r2.1, fun h => r2.2 (r1.2 h)⟩ (leF_trans t1 t2)

/-- A sweep keeps the order "at most as live": it ends a family by its principal and the new table only. -/
theorem leF_sweep (tbl : D → P → Option Bool) (d' : D) (sc : P → Bool) (f g : Fam P) (h : LeF f g) :
    LeF (if sc f.p = true ∧ tbl d' f.p ≠ some true then { f with live := false } else f)
      (if sc g.p = true ∧ tbl d' g.p ≠ some true then { g with live := false } else g) := by
  obtain ⟨hp, hl⟩ := h
  rw [hp]
  by_cases hc : sc g.p = true ∧ tbl d' g.p ≠ some true
  · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, LeF, hp]
    exact ⟨trivial, fun h => by simp at h⟩
  · simp only [hc, ↓reduceIte, LeF, hp]; exact ⟨trivial, hl⟩

theorem below_grant {s t : St D P} (h : Below s t) (a : Option Bool) (q : P) : Below (grant s a q) (grant t a q) := by
  unfold grant
  split
  · exact ⟨h.1, forall₂_append h.2 (.cons ⟨rfl, id⟩ .nil)⟩
  · exact h

/-- Every command but an end keeps `Below`. -/
theorem below_step (tbl : D → P → Option Bool) {s t : St D P} (h : Below s t) :
    ∀ e : Ev D P, e.isStop = false → Below (step tbl s e) (step tbl t e)
  | .issue q, _ => by
    change Below (grant s (tbl s.d q) q) (grant t (tbl t.d q) q)
    rw [h.1]; exact below_grant h _ q
  | .put a q, _ => below_grant h a q
  | .cut d' sc, _ => ⟨rfl, forall₂_map _ (leF_sweep tbl d' sc) h.2⟩
  | .change d', _ => ⟨rfl, h.2⟩
  | .cutOld d' sc n, _ =>
    ⟨rfl, forall₂_append (forall₂_map _ (leF_sweep tbl d' sc) (List.forall₂_take n h.2)) (List.forall₂_drop n h.2)⟩
  | .stop _, he => by simp [Ev.isStop] at he

/-- An end only goes down. -/
theorem below_stop (tbl : D → P → Option Bool) {s t : St D P} (h : Below s t) :
    ∀ e : Ev D P, e.isStop = true → Below (step tbl s e) t
  | .stop q, _ => ⟨h.1, leF_trans (endAt_le q 0 s.fams) h.2⟩
  | .issue _, he | .put _ _, he | .cut _ _, he | .change _, he | .cutOld _ _ _, he => by simp [Ev.isStop] at he

/-- **below_run**. A history with ends anywhere leaves a state `Below` the same history without its ends. -/
theorem below_run (tbl : D → P → Option Bool) :
    ∀ (es : List (Ev D P)) (s t : St D P), Below s t →
      Below (run tbl s es) (run tbl t (es.filter fun e => !e.isStop))
  | [], _, _, h => h
  | e :: es, s, t, h => by
    cases he : e.isStop
    · have := below_run tbl es (step tbl s e) (step tbl t e) (below_step tbl h e he)
      simpa [run, List.filter_cons, he] using this
    · have := below_run tbl es (step tbl s e) t (below_stop tbl h e he)
      simpa [run, List.filter_cons, he] using this

/-- `InvP` is closed downward: ending families never breaks it. -/
theorem invP_below {tbl : D → P → Option Bool} {p : P} {s t : St D P} (h : Below s t) (ht : InvP tbl p t) :
    InvP tbl p s := by
  intro f hf hfp hl
  obtain ⟨g, hg, hpg, hlg⟩ := forall₂_exists h.2 hf
  rw [h.1]; exact ht g hg (hpg.symm.trans hfp) (hlg hl)

/-- **ends_keep_cut** (the serial form). Whatever ends run, at any serial places of a history, the law holds when
the history without them is `Covered`. Its statement is still about one serial `run`; the READ COMMITTED content is
`rc_ends_keep_cut`. -/
theorem ends_keep_cut (tbl : D → P → Option Bool) (p : P) (es : List (Ev D P)) (s : St D P) (hs : InvP tbl p s)
    (hc : Covered tbl p s (es.filter fun e => !e.isStop)) : InvP tbl p (run tbl s es) :=
  invP_below (below_run tbl es s s ⟨rfl, leF_refl s.fams⟩) (asked_keeps_cut tbl p _ s hs hc)

/-- **rc_ends_keep_cut** (a logout or any end at READ COMMITTED). Take the SERIALIZABLE writers alone, a `Covered`
serial history `es` of them. An end at READ COMMITTED takes part in no SSI, so it has no place in their serial order,
and a SERIALIZABLE writer may read a snapshot with or without it. Whatever the ends did, the state the database reaches
is `Below` the state of `es` alone (the same table, the same families at the same places, each at most as live): an end
only ends families, and no SERIALIZABLE command's effect depends on a family's liveness (`below_step`: an issue reads
the table, a sweep only ends). Every such state keeps the law. -/
theorem rc_ends_keep_cut (tbl : D → P → Option Bool) (p : P) (es : List (Ev D P)) (s : St D P) (hs : InvP tbl p s)
    (hc : Covered tbl p s es) {u : St D P} (hu : Below u (run tbl s es)) : InvP tbl p u :=
  invP_below hu (asked_keeps_cut tbl p es s hs hc)

/-- Non-vacuity of `rc_ends_keep_cut`: the one family of an issue ended by an end the serial history does not contain
is `Below` that history's state, and the law holds there. Control, on `Below`'s liveness clause ("at most as live"),
the one the READ COMMITTED argument rests on: the history "an issue, then a sweep that refuses everyone" is `Covered`
and ends the family; the state with the same table and that family live is not `Below` it, and breaks the law. -/
theorem rc_end_witness :
    Below (⟨true, [⟨(), false⟩]⟩ : St Bool Unit) (run tblM ⟨true, []⟩ [.issue ()]) ∧
      InvP tblM () (⟨true, [⟨(), false⟩]⟩ : St Bool Unit) ∧
      Covered tblM () ⟨true, []⟩ [.issue (), .cut false (fun _ => true)] ∧
      (run tblM ⟨true, []⟩ [.issue (), .cut false (fun _ => true)]).d = false ∧
      ¬ Below (⟨false, [⟨(), true⟩]⟩ : St Bool Unit) (run tblM ⟨true, []⟩ [.issue (), .cut false (fun _ => true)]) ∧
      ¬ InvP tblM () (⟨false, [⟨(), true⟩]⟩ : St Bool Unit) := by
  have hb : Below (⟨true, [⟨(), false⟩]⟩ : St Bool Unit) (run tblM ⟨true, []⟩ [.issue ()]) :=
    ⟨rfl, .cons ⟨rfl, fun h => by simp at h⟩ .nil⟩
  refine ⟨hb, rc_ends_keep_cut tblM () _ _ (by intro f hf; simp at hf) (by simp [Covered, Safe]) hb,
    by simp [Covered, Safe], by decide, ?_, ?_⟩
  · rintro ⟨-, h⟩
    cases h with | cons h _ => exact absurd (h.2 rfl) (by decide)
  · intro h
    have := h ⟨(), true⟩ (by simp) rfl rfl
    simp [tblM] at this

/-- **end_story** (non-vacuity). Two families of one user; a point end of the first (its place `0`) ends it alone; a
sweep later ends the other; ends placed before, between and after the sweep all keep the law, and so does a history
whose only `Covered` part is the issues and the sweep. -/
theorem end_story :
    run tblM ⟨true, []⟩ [.issue (), .issue (), .stop (· == 0)] = ⟨true, [⟨(), false⟩, ⟨(), true⟩]⟩ ∧
    run tblM ⟨true, []⟩ [.issue (), .issue (), .stop (· == 0), .cut false all, .stop (· == 1)] =
      ⟨false, [⟨(), false⟩, ⟨(), false⟩]⟩ ∧
    InvP tblM () (run tblM ⟨true, []⟩ [.issue (), .stop (· == 0), .issue (), .cut false all, .stop (· == 1),
      .issue ()]) := by
  refine ⟨by decide, by decide, ?_⟩
  exact ends_keep_cut tblM () _ _ (by intro f hf; simp at hf)
    (by simp [Ev.isStop, Covered, Safe, all])

end Z0laws.SessionAsk

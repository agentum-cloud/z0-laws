import Mathlib.Tactic
import Z0laws.Cond3

/-!
# Seams: the write path under an ERP

Four seams of the core write path, found by building a sales module on z0 ("The
seams found" 1, 3, 4, 5), and the stamp order inside a `/batch`.

Model and laws, one section each.
* `generated_read_back`. One record: its version, its stored body, and the log of every observation a client made
  of it (the answer of a write, a GET), each a pair (ETag version, body). A write builds a body from the stored one
  (`w`), the database's BEFORE trigger `trig` sets the generated columns (a number, a total), and z0 answers the row
  the database returned (`RETURNING`) at the new version. `touch` is a change made around z0 (a trigger of another
  table, an operator's SQL) and bumps the version (the world's duty). Law: in every run, two observations with one
  version show one body (the ETag names one body), and a write's answer is the stored row. Controls:
  `answer_without_returning` (z0 answers the body it built: the 200 has `number` empty at version 1, a GET at
  version 1 shows the number), `touch_without_bump` (a trigger that changes a declared column
  without bumping the version: one ETag, two bodies).
* `judge_sees_stored`. The Rule judges the image of a write (its
  record after the Hook, each Generated field as the Hook found it: absent on a create, the stored value on an update
  or a patch); the store keeps `gen img`, where `gen` changes only the Generated fields (`Fills`: a generated column, a
  BEFORE trigger, z0's fold column). A row is judged on one joined record (Cond3's `Rec` over `Nm`): `cur f` the
  record's own field (bare, `$record.f`, `$new.f`), `old f` the stored record before (`$old.f`), `req n` the request.
  The save scan (`Scan`): every row of a permission table cannot judge a write (`NoWrite`: FALSE at every write action
  on every record) or reads no Generated `cur g`, directly or through an input (`rdC`, `taint`: the Go's `correlated`).
  `scan_blind`: a row the scan's name check passes gives one answer on two records that agree off the Generated
  fields (by induction over Cond3's evaluator, aggregates and the four input kinds included). Law: for every table the
  scan accepts, at every write action, the judge's verdict on the image is its verdict on the stored record. Controls:
  `generated_read_on_write_breaks` (the attack: a deny of `email_domain eq "evil.example"` and a patch of `email` to
  `x@evil.example`; allowed on the image, refused on the stored record; the scan refuses it) and
  `generated_input_breaks` (the same through an input reading `$new.email_domain`). Witnesses:
  `judge_sees_stored_witness` (a table the scan accepts, with a `$old.g` row, an input of a written field and a get row
  on `g`), `old_is_stored` (`$old.g` reads the filled stored value), `stored_readable` (a get row reads `g` of the stored
  record, which the image of its create lacks). Precision: `scan_where_bare_free` (a bare `g` inside an aggregate's
`where` reads the store and stays unmarked; `$record.g` there is marked), `scan_taint_transitive` (an input of an input
of `$new.g` is marked, and the attack's verdict splits through it).
* `generated_scale_exact` (the scale rule). The scale of an expression (`scl`: a literal its places, a
  field its column's, `+ -` the max, `*` the sum; a division, an input and an aggregate refused) at most its column's:
  the assignment cast, under any rounding that keeps an integer, stores exactly the value the grammar computes.
  Witness `scale_exact_witness` (`price + 0.5`); control `scale_over_rounds` (`price * rate`, scale 4, into
  `Decimal(10, 2)`: 1.5625 is stored as 1.56).
* `writer_within_scope`. A write runs its guards (the actor's scope, the Rule with `Request.Via`, the Hook, the
  Strict move), then is applied, then the writes its Hook or move asks through the Writer run through the same
  engine, as the same actor, with `Via` naming the parent write, one level deeper; past the depth cap the engine
  refuses, and any refusal refuses the whole (the transaction rolls back: `Option`). Law: every write of a committed
  log, outer or inner, passed every guard for the request's actor in the state it was applied to; the inner ones
  carry their parent in `Via`. `reentry_refused`: a Hook that writes itself again is refused at every depth (no
  loop, nothing committed). Control: `ignore_permissions_writes` (an inner write that skips the guards, Frappe's
  `ignore_permissions`: a clerk without the ledger scope posts to the ledger). Non-vacuity: `submit_posts` (a clerk
  with both scopes submits an invoice and posts its entry via the submit; the same entry written directly is refused
  by the ledger's Rule "only via a submit"). Both laws hold by construction: `writer_within_scope` because `exec`
  runs the same guard on every write it applies, outer or inner, and `reentry_refused` because of the depth cap. They
  are kept as the specification the Go's Writer must follow (no `ignore_permissions` path, a cap on the depth), and
  the control shows what the construction rules out.
* `part_bumps_parent` and `approval_binds_aggregate`. Orders (version, body) and lines (parent, body, live). With
  the edge option `Part()` every write, create or delete of a line bumps its order's version in the same step. Law:
  a step never lowers a version, bumps the parent of the line it writes, and leaves an order's aggregate (its body
  and its lines) unchanged whenever its version is unchanged; so through any writes, an approval whose If-Match is the
  order's version at the preview approves exactly the aggregate previewed. Control: `line_write_keeps_version`
  (without `Part()`: a line edited after the preview, the order's version unchanged, the approval with the old
  If-Match passes on a changed aggregate). Non-vacuity: `bound_approval_passes` (a line of
  another order written after the preview; the approval with the old If-Match passes).
* `retry_budget_terminates`. A write retried on 40001 within a time budget: each attempt takes at least one unit of
  time, a conflict reruns, a commit stops; each attempt keys its Idempotency-Key window with `key at start` (the
  request instant and the attempt's start). The loop has fuel (Lean needs it); `loop_fuel` shows the answer stops
  depending on it once the fuel is at least the time units left, so the runner `retry` gives it exactly that, and
  only the deadline answers contention (with less fuel, fuel can answer it first). Law: every
  attempt starts inside the budget, there are at most as many attempts as time units in it, the run either commits
  exactly once (its last attempt, and no attempt before it committed) or answers contention having committed none;
  each attempt keys `key at start`, so with z0's key (`fun at _ => win at`, the window of `Request.At`) every rerun
  keys one window. Controls, through the SAME loop: `count_loop_overruns` (ten attempts by count, each slow, start
  past the deadline, while the timed loop does not), `now_window_differs` (with the key read from the attempt's
  start, two reruns of one request key two windows; with z0's key, one). The model has no 40P01 (it is a second
  conflict outcome and behaves as 40001), no once-only retry on 23505 and 23P01, and no ambiguous commit (a commit
  whose answer is lost); none is claimed.
* `batch_stamps`. `/batch` item `i` is stamped `At + i` microseconds: the stamps are strictly increasing in the item
  order and the stamp equals `At` for item 0 only. Control: `same_stamp_batch` (every item stamped `At`: items 0 and
  1 share a stamp, so ordering by stamp cannot tell them apart and the stamp is not strictly monotone).

What these laws do NOT say: that z0's store issues `RETURNING` (the Go; a test with a trigger that numbers); that a
trigger outside z0 bumps the version (`touch` assumes it; the control shows the cost); what the Hook may write
(the target's own Rule decides; this law only says it is asked); the depth cap's value; that a rollback undoes the
effects outside the database (the outbox is written in the transaction: `Outbox`); anything about a line moved to
another order (the model's lines never change parent: `Part()` implies the edge is Immutable, or the move bumps
both); how long the budget is (2 s, or the deadline) or that it removes the 409s (a measurement, not a
law); that an aborted attempt left nothing (SERIALIZABLE's rollback); the batch's own atomicity; anything about a later request's `At`
(item `i` at `At + i` µs can equal or pass it, so stamps order a batch, not requests). Of `judge_sees_stored`: a trigger
that changes a field not marked Generated (the world's duty, as `touch`); that PostgreSQL's print of a declared
expression equals the declaration (a Go test); the store the judge reads (the law fixes it: an aggregate of the
same resource judged before the INSERT does not count the new row, as for every write); that the Go's `actionIs` is
sound (`NoWrite` is assumed of the rows it lets pass); `Check(expr)` (PostgreSQL's alone, no judge) and the compile of
an expression to SQL (`Cond3.compile_faithful` and `Builtins` cover the twins). Of `generated_scale_exact`: `round`,
`length`, `abs`, `min`, `max` (the Go's scale table), numeric overflow (22003), NULL (stored as NULL).

The world the Go must make true: inserts and updates answer from `RETURNING` and the idempotent replay stores that
answer; every change of a declared column bumps the version; the Writer writes through the engine with the
request's actor, its depth is capped, and a refused inner write fails the outer one; `Part()` bumps the parent in the
same transaction as the line write, the delete and the create; an attempt is a fresh transaction that commits or
leaves nothing; a rerun happens only on a SQLSTATE the server reported, never on an unknown commit outcome (a lost
connection after COMMIT is answered, not retried); `Request.At` is fixed once per request and every rerun keys its window on it; a batch item `i` is
stamped `At + i` µs and nothing else stamps with `At` alone. For `judge_sees_stored`: a client body naming a Generated
field is refused (`generated`), a Hook's change to one is undone, a replace or a patch keeps its stored value, and the
store writes the judged record's other fields unchanged (so the stored record is `gen img`); the save scan and
`Compile` refuse every row that may judge a write (`actionIs` true for some write action) and reads a Generated field:
bare as an atom's field at the top of its `when` (under `all`, `any`, `not`); `$record.g` or `$new.g` as a value or as
the field of an atom, at any depth, the `where` of an aggregate or of `values` included; or through an input that reads
one (transitively). A bare field inside a `where` names the store's rows and may stay (`scan_where_bare_free`).
`$old.g` reads the stored record before the write. `actionIs` is sound (`NoWrite`): when `actionIs(when, a)` is false,
the bound `when` is FALSE (never NULL) at action `a` for every record, request and input, a NULL sibling atom
included (`all[action eq get, g gt 1]` with `g` NULL, at a patch, is FALSE). For `generated_scale_exact`: the build's scale of each node is at
least `scl`'s (a literal's text may carry more places), and an expression above its column's scale is refused.
-/

namespace Z0laws.Seams

/-! ## `generated_read_back` -/

section ReadBack

variable {B : Type}

structure Rd (B : Type) where
  ver : Nat
  body : B
  log : List (Nat × B)

inductive Ev (B : Type)
  | write (w : B → B)
  | get
  | touch (f : B → B)

/-- One event; `ret`: the write answers the stored row; `bump`: a change around z0 bumps the version. -/
def stepRd (ret bump : Bool) (trig : B → B) (s : Rd B) : Ev B → Rd B
  | .write w => ⟨s.ver + 1, trig (w s.body), (s.ver + 1, if ret then trig (w s.body) else w s.body) :: s.log⟩
  | .get => ⟨s.ver, s.body, (s.ver, s.body) :: s.log⟩
  | .touch f => ⟨if bump then s.ver + 1 else s.ver, f s.body, s.log⟩

def runRd (ret bump : Bool) (trig : B → B) (s : Rd B) (es : List (Ev B)) : Rd B := es.foldl (stepRd ret bump trig) s

structure RdInv (s : Rd B) : Prop where
  now : ∀ o ∈ s.log, o.1 < s.ver ∨ (o.1 = s.ver ∧ o.2 = s.body)
  one : ∀ o ∈ s.log, ∀ o' ∈ s.log, o.1 = o'.1 → o.2 = o'.2

theorem rdInv_step (trig : B → B) (s : Rd B) (h : RdInv s) (e : Ev B) : RdInv (stepRd true true trig s e) := by
  cases e with
  | write w =>
    constructor
    · intro o ho
      simp only [stepRd, List.mem_cons, ite_true] at ho ⊢
      rcases ho with rfl | ho
      · exact .inr ⟨rfl, rfl⟩
      · rcases h.now o ho with h1 | h1 <;> left <;> omega
    · intro o ho o' ho' he
      simp only [stepRd, List.mem_cons, ite_true] at ho ho'
      have lt : ∀ x ∈ s.log, x.1 < s.ver + 1 := fun x hx => by rcases h.now x hx with h1 | h1 <;> omega
      rcases ho with rfl | ho <;> rcases ho' with rfl | ho'
      · rfl
      · have := lt o' ho'; simp at he; omega
      · have := lt o ho; simp at he; omega
      · exact h.one o ho o' ho' he
  | get =>
    have key : ∀ x ∈ s.log, x.1 = s.ver → x.2 = s.body := fun x hx he => by
      rcases h.now x hx with h1 | h1
      · omega
      · exact h1.2
    constructor
    · intro o ho
      simp only [stepRd, List.mem_cons] at ho ⊢
      rcases ho with rfl | ho
      · exact .inr ⟨rfl, rfl⟩
      · exact h.now o ho
    · intro o ho o' ho' he
      simp only [stepRd, List.mem_cons] at ho ho'
      rcases ho with rfl | ho <;> rcases ho' with rfl | ho'
      · rfl
      · exact (key o' ho' he.symm).symm
      · exact key o ho he
      · exact h.one o ho o' ho' he
  | touch f =>
    constructor
    · intro o ho
      simp only [stepRd, ite_true] at ho ⊢
      rcases h.now o ho with h1 | h1 <;> left <;> omega
    · exact h.one

/-- Rule: "what a write answers equals what the database stored: the ETag names one body". In every run, two
observations with one version show one body; a write answers the stored row at its new version. -/
theorem generated_read_back (trig : B → B) :
    (∀ (es : List (Ev B)) (b : B), ∀ o ∈ (runRd true true trig ⟨0, b, []⟩ es).log,
      ∀ o' ∈ (runRd true true trig ⟨0, b, []⟩ es).log, o.1 = o'.1 → o.2 = o'.2) ∧
    (∀ (s : Rd B) (w : B → B), (stepRd true true trig s (.write w)).log.head? =
      some ((stepRd true true trig s (.write w)).ver, (stepRd true true trig s (.write w)).body)) := by
  refine ⟨fun es b => ?_, fun s w => by simp [stepRd]⟩
  have : ∀ (es : List (Ev B)) (s : Rd B), RdInv s → RdInv (runRd true true trig s es) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e es ih => intro s h; exact ih _ (rdInv_step trig s h e)
  exact (this es _ ⟨by simp, by simp⟩).one

/-- A sales order: (amount, number); the trigger numbers it. -/
def numberIt : Nat × Nat → Nat × Nat := fun b => (b.1, 42)

/-- Control (`RETURNING`): "answered from the body z0 built, the write shows number 0 at version 1, the GET at
version 1 shows 42". -/
theorem answer_without_returning :
    (runRd false true numberIt ⟨0, (0, 0), []⟩ [.write fun b => (900, b.2), .get]).log = [(1, (900, 42)), (1, (900, 0))] := by
  decide

/-- Control (the version bump): "a trigger that changes the amount without bumping: two GETs at version 1 show two
bodies". -/
theorem touch_without_bump :
    (runRd true false numberIt ⟨0, (0, 0), []⟩ [.write fun b => (900, b.2), .touch fun b => (1, b.2), .get]).log =
      [(1, (1, 42)), (1, (900, 42))] := by
  decide

end ReadBack

/-! ## `judge_sees_stored` -/

section JudgeGenerated

open Z0laws.Cond3

variable {N F R : Type}

/-- Two records agree off the names `P` marks: every other name holds one value and one set. -/
def AgreeOff (P : N → Bool) (x y : Rec N) : Prop := ∀ n, P n = false → x.v n = y.v n ∧ x.s n = y.s n

mutual
/-- `e` reads a name `P` marks of the record decided, or an input `bad` marks. `top`: outside an aggregate, where
`col f` is the record decided; inside an aggregate's `where` (`top = false`) `col f` is a row of the store, and only
`outer f` (`$record.f`) reads the record. An aggregate's `of` field is a field of the store's rows. -/
def rdE (P : N → Bool) (bad : ℕ → Bool) (top : Bool) : Ex N R → Bool
  | .lit _ => false
  | .null => false
  | .col f => top && P f
  | .outer f => P f
  | .inp i => bad i
  | .ar _ a b => rdE P bad top a || rdE P bad top b
  | .ag _ _ _ w => rdC P bad false w
def rdC (P : N → Bool) (bad : ℕ → Bool) (top : Bool) : Cond N R → Bool
  | .cmp _ a b => rdE P bad top a || rdE P bad top b
  | .isNull a => rdE P bad top a
  | .notNull a => rdE P bad top a
  | .isIn a bs => rdE P bad top a || rdEs P bad top bs
  | .notIn a bs => rdE P bad top a || rdEs P bad top bs
  | .inL a i => rdE P bad top a || bad i
  | .notInL a i => rdE P bad top a || bad i
  | .has f a => (top && P f) || rdE P bad top a
  | .lacks f a => (top && P f) || rdE P bad top a
  | .all cs => rdL P bad top cs
  | .any cs => rdL P bad top cs
def rdEs (P : N → Bool) (bad : ℕ → Bool) (top : Bool) : List (Ex N R) → Bool
  | [] => false
  | a :: as => rdE P bad top a || rdEs P bad top as
def rdL (P : N → Bool) (bad : ℕ → Bool) (top : Bool) : List (Cond N R) → Bool
  | [] => false
  | c :: cs => rdC P bad top c || rdL P bad top cs
end

/-- Two environments agree at every position `bad` leaves unmarked. -/
def EnvAg (bad : ℕ → Bool) (env env' : Env) : Prop := ∀ i, bad i = false → env.getS i = env'.getS i

theorem agreeOff_self (P : N → Bool) (x : Rec N) : AgreeOff P x x := fun _ _ => ⟨rfl, rfl⟩

mutual
/-- Congruence of the judge: an expression that reads no marked name and no marked input has one value on two records
that agree off the marks, under two environments that agree at the unmarked inputs. -/
theorem rdE_cong (P : N → Bool) (bad : ℕ → Bool) (env env' : Env) (he : EnvAg bad env env') (db : DB N R)
    (o o' : Rec N) (ho : AgreeOff P o o') :
    ∀ (top : Bool) (r r' : Rec N), AgreeOff (fun n => top && P n) r r' →
      ∀ (e : Ex N R), rdE P bad top e = false → evE env db o r e = evE env' db o' r' e
  | _, _, _, _, .lit _, _ => rfl
  | _, _, _, _, .null, _ => rfl
  | _, _, _, hr, .col f, h => by simp only [rdE] at h; simp only [evE, (hr f h).1]
  | _, _, _, _, .outer f, h => by simp only [rdE] at h; simp only [evE, (ho f h).1]
  | _, _, _, _, .inp i, h => by simp only [rdE] at h; simp only [evE, Env.get, he i h]
  | top, r, r', hr, .ar op a b, h => by
      simp only [rdE, Bool.or_eq_false_iff] at h
      simp only [evE, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1,
        rdE_cong P bad env env' he db o o' ho top r r' hr b h.2]
  | _, _, _, _, .ag g res f w, h => by
      simp only [rdE] at h
      have hw : ∀ x, evC env db o x w = evC env' db o' x w := fun x =>
        rdC_cong P bad env env' he db o o' ho false x x (fun _ _ => ⟨rfl, rfl⟩) w h
      simp only [evE, hw]
theorem rdC_cong (P : N → Bool) (bad : ℕ → Bool) (env env' : Env) (he : EnvAg bad env env') (db : DB N R)
    (o o' : Rec N) (ho : AgreeOff P o o') :
    ∀ (top : Bool) (r r' : Rec N), AgreeOff (fun n => top && P n) r r' →
      ∀ (c : Cond N R), rdC P bad top c = false → evC env db o r c = evC env' db o' r' c
  | top, r, r', hr, .cmp c a b, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1,
        rdE_cong P bad env env' he db o o' ho top r r' hr b h.2]
  | top, r, r', hr, .isNull a, h => by
      simp only [rdC] at h; simp only [evC, rdE_cong P bad env env' he db o o' ho top r r' hr a h]
  | top, r, r', hr, .notNull a, h => by
      simp only [rdC] at h; simp only [evC, rdE_cong P bad env env' he db o o' ho top r r' hr a h]
  | top, r, r', hr, .isIn a bs, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1,
        rdEs_cong P bad env env' he db o o' ho top r r' hr bs h.2]
  | top, r, r', hr, .notIn a bs, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1,
        rdEs_cong P bad env env' he db o o' ho top r r' hr bs h.2]
  | top, r, r', hr, .inL a i, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, Env.getL, he i h.2, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1]
  | top, r, r', hr, .notInL a i, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, Env.getL, he i h.2, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1]
  | top, r, r', hr, .has f a, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, (hr f h.1).2, rdE_cong P bad env env' he db o o' ho top r r' hr a h.2]
  | top, r, r', hr, .lacks f a, h => by
      simp only [rdC, Bool.or_eq_false_iff] at h
      simp only [evC, (hr f h.1).2, rdE_cong P bad env env' he db o o' ho top r r' hr a h.2]
  | top, r, r', hr, .all cs, h => by
      simp only [rdC] at h; simp only [evC, rdL_cong P bad env env' he db o o' ho top r r' hr cs h]
  | top, r, r', hr, .any cs, h => by
      simp only [rdC] at h; simp only [evC, rdL_cong P bad env env' he db o o' ho top r r' hr cs h]
theorem rdEs_cong (P : N → Bool) (bad : ℕ → Bool) (env env' : Env) (he : EnvAg bad env env') (db : DB N R)
    (o o' : Rec N) (ho : AgreeOff P o o') :
    ∀ (top : Bool) (r r' : Rec N), AgreeOff (fun n => top && P n) r r' →
      ∀ (es : List (Ex N R)), rdEs P bad top es = false → evEs env db o r es = evEs env' db o' r' es
  | _, _, _, _, [], _ => rfl
  | top, r, r', hr, a :: as, h => by
      simp only [rdEs, Bool.or_eq_false_iff] at h
      simp only [evEs, rdE_cong P bad env env' he db o o' ho top r r' hr a h.1,
        rdEs_cong P bad env env' he db o o' ho top r r' hr as h.2]
theorem rdL_cong (P : N → Bool) (bad : ℕ → Bool) (env env' : Env) (he : EnvAg bad env env') (db : DB N R)
    (o o' : Rec N) (ho : AgreeOff P o o') :
    ∀ (top : Bool) (r r' : Rec N), AgreeOff (fun n => top && P n) r r' →
      ∀ (cs : List (Cond N R)), rdL P bad top cs = false → evL env db o r cs = evL env' db o' r' cs
  | _, _, _, _, [], _ => rfl
  | top, r, r', hr, c :: cs, h => by
      simp only [rdL, Bool.or_eq_false_iff] at h
      simp only [evL, rdC_cong P bad env env' he db o o' ho top r r' hr c h.1,
        rdL_cong P bad env env' he db o o' ho top r r' hr cs h.2]
end

/-- An input reads a marked name of the record decided or a marked input before it. -/
def rdIn (P : N → Bool) (bad : ℕ → Bool) : Inp N R → Bool
  | .one e => rdE P bad true e
  | .vals _ _ w => rdC P bad false w
  | .pathE _ _ _ _ _ _ e => rdE P bad true e
  | .pathL _ _ _ _ _ _ j => bad j
  | .req f => P f

/-- The inputs in order, each marked when it reads a marked name or a marked input before it (the Go's `correlated`
map, built in the inputs' order). -/
def taint (P : N → Bool) : List (Inp N R) → List Bool → List Bool
  | [], acc => acc
  | e :: es, acc => taint P es (acc ++ [rdIn P (fun j => acc.getD j false) e])

/-- The marked inputs of a table: a position with no input is unmarked (it reads nothing). -/
def badOf (P : N → Bool) (ins : List (Inp N R)) (i : ℕ) : Bool := (taint P ins []).getD i false

theorem evIn_cong (P : N → Bool) (bad : ℕ → Bool) (env env' : Env) (he : EnvAg bad env env') (db : DB N R)
    (o o' : Rec N) (ho : AgreeOff P o o') (e : Inp N R) (h : rdIn P bad e = false) :
    evIn db o env e = evIn db o' env' e := by
  have hoo : AgreeOff (fun n => true && P n) o o' := fun n hn => ho n (by simpa using hn)
  cases e with
  | one e => simp only [rdIn] at h; simp only [evIn, rdE_cong P bad env env' he db o o' ho true o o' hoo e h]
  | vals res f w =>
      simp only [rdIn] at h
      have hw : ∀ x, evC env db o x w = evC env' db o' x w := fun x =>
        rdC_cong P bad env env' he db o o' ho false x x (fun _ _ => ⟨rfl, rfl⟩) w h
      simp only [evIn, hw]
  | pathE res idf par dl dn K e =>
      simp only [rdIn] at h; simp only [evIn, rdE_cong P bad env env' he db o o' ho true o o' hoo e h]
  | pathL res idf par dl dn K j => simp only [rdIn] at h; simp only [evIn, Env.getL, he j h]
  | req f => simp only [rdIn] at h; simp only [evIn, (ho f h).2]

/-- The invariant of the inputs' evaluation: one length, and one slot at every unmarked position. -/
def InsAg (acc : List Bool) (env env' : Env) : Prop :=
  env.length = acc.length ∧ env'.length = acc.length ∧ EnvAg (fun i => acc.getD i false) env env'

theorem evIns_cong (P : N → Bool) (db : DB N R) (o o' : Rec N) (ho : AgreeOff P o o') :
    ∀ (ins : List (Inp N R)) (acc : List Bool) (env env' : Env), InsAg acc env env' →
      InsAg (taint P ins acc) (evIns db o ins env) (evIns db o' ins env')
  | [], _, _, _, h => h
  | e :: es, acc, env, env', ⟨hl, hl', he⟩ => by
      simp only [taint, evIns]
      apply evIns_cong P db o o' ho es
      refine ⟨by simp [hl], by simp [hl'], fun i hi => ?_⟩
      simp only [Env.getS]
      simp only at hi
      rcases Nat.lt_trichotomy i acc.length with hlt | rfl | hgt
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD] at hi
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        simpa [Env.getS] using he i hi
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp [hl, hl', evIn_cong P _ env env' he db o o' ho e hi]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- A row is blind to the names `P` marks under its table's inputs: it gives one answer on two records that agree off
them. -/
def Blind (P : N → Bool) (ins : List (Inp N R)) (c : Cond N R) : Prop :=
  ∀ (db : DB N R) (x y : Rec N), AgreeOff P x y → evC (envOf ins db x) db x x c = evC (envOf ins db y) db y y c

/-- **scan_blind** (the soundness of the save scan): a row whose condition reads no marked name (an atom's field, a
`$record` or `$new` reference, by `col` or `outer`, a set field by `has`) and no input that reads one, directly or
through an input before it, is blind to the marked names. -/
theorem scan_blind (P : N → Bool) (ins : List (Inp N R)) (c : Cond N R) (h : rdC P (badOf P ins) true c = false) :
    Blind P ins c := by
  intro db x y hxy
  have hi := evIns_cong P db x y hxy ins [] [] [] ⟨rfl, rfl, fun _ _ => rfl⟩
  exact rdC_cong P (badOf P ins) _ _ hi.2.2 db x y hxy true x y (fun n hn => hxy n (by simpa using hn)) c h

/-- The names a row of a write reads of the record decided: `cur f` the record's own field (a bare field, `$record.f`,
`$new.f`: the record the Rule judges, which `req.New` is), `old f` the stored record before the write (`$old.f`, empty
on a create), `req n` a fact of the request (`$request.action` is `req 0`, the actor's facts). Bind turns `$old`,
`$new` and the request into constants before judging; reading them as names of one joined record is the same value. -/
inductive Nm (F : Type)
  | cur (f : F)
  | old (f : F)
  | req (n : ℕ)
  deriving DecidableEq

/-- `$request.action`. -/
abbrev action : Nm F := .req 0

/-- The Generated names: `cur g` for a Generated field `g`. `$old.g` is stored, and the request is no record. -/
def Gn (G : F → Bool) : Nm F → Bool
  | .cur f => G f
  | _ => false

/-- The record decided: `x` its own fields, `prev` the stored record before the write, `q` the request. -/
def joined (x prev : Rec F) (q : Rec ℕ) : Rec (Nm F) :=
  ⟨fun | .cur f => x.v f | .old f => prev.v f | .req n => q.v n,
   fun | .cur f => x.s f | .old f => prev.s f | .req n => q.s n⟩

/-- The store's fill changes only the Generated fields `G`: a `GENERATED ALWAYS AS (…) STORED` column (its value a
function of the other columns), a BEFORE trigger that sets only its Generated columns, z0's fold column. -/
def Fills (G : F → Bool) (gen : Rec F → Rec F) : Prop := ∀ x, AgreeOff G x (gen x)

/-- A row cannot judge a write: at every action `wr` marks, it is FALSE on every record, under every input. The Go's
`actionIs(when, a)` false for every write action `a` (a get or list row: `$request.action eq "get"`). -/
def NoWrite (wr : ℚ → Bool) (c : Cond (Nm F) R) : Prop :=
  ∀ (env : Env) (db : DB (Nm F) R) (x : Rec (Nm F)) (a : ℚ), x.v action = some a → wr a = true →
    evC env db x x c = some false

/-- **The save scan** of a permission table of a resource with Generated fields `G`, at the write actions `wr` (create,
update, patch, each move, activate, regenerate): every row cannot judge a write, or reads no Generated field (bare,
`$record.g`, `$new.g`, or through an input that reads one). A row that reads `$old.g` passes. -/
def Scan (G : F → Bool) (wr : ℚ → Bool) (ins : List (Inp (Nm F) R)) (rows : List (Bool × Cond (Nm F) R)) : Prop :=
  ∀ row ∈ rows, NoWrite wr row.2 ∨ rdC (Gn G) (badOf (Gn G) ins) true row.2 = false

theorem joined_agree (G : F → Bool) (gen : Rec F → Rec F) (hgen : Fills G gen) (img prev : Rec F) (q : Rec ℕ) :
    AgreeOff (Gn G) (joined img prev q) (joined (gen img) prev q) := by
  intro n hn
  cases n with
  | cur f => exact hgen img f hn
  | old f => exact ⟨rfl, rfl⟩
  | req k => exact ⟨rfl, rfl⟩

/-- **judge_sees_stored.** Rule: "a row of a permission table that may judge a write and reads a
Generated field is refused at save, because the judge sees the record before the database fills the field". The
Rule judges the image `img` (the write's record after the Hook, every Generated field as the Hook found it: absent on a
create, the stored value on an update or a patch); the store keeps `gen img`. For every table the save scan accepts,
at every write action, every store, previous record and request, the judge gives one verdict on the image and on the
stored record: what the Rule allowed or refused is what is stored. -/
theorem judge_sees_stored (G : F → Bool) (gen : Rec F → Rec F) (hgen : Fills G gen) (wr : ℚ → Bool)
    (ins : List (Inp (Nm F) R)) (rows : List (Bool × Cond (Nm F) R)) (hs : Scan G wr ins rows)
    (db : DB (Nm F) R) (img prev : Rec F) (q : Rec ℕ) (a : ℚ) (ha : q.v 0 = some a) (hw : wr a = true) :
    judge (perm ins rows) db (joined img prev q) = judge (perm ins rows) db (joined (gen img) prev q) := by
  have hag := joined_agree G gen hgen img prev q
  unfold judge
  congr 1
  simp only [perm, evRows, List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_apply, evE, Option.join_some]
  congr 1
  rcases hs row hrow with hn | hr
  · rw [hn _ db _ a ha hw, hn _ db _ a ha hw]
  · exact scan_blind (Gn G) ins row.2 hr db _ _ hag

/-! ### The email domain: witnesses and controls -/

/-- A user: `email` (written by the client) and `email_domain` (Generated from it). -/
inductive EF | email | dom
  deriving DecidableEq

/-- `email_domain` is the one Generated field. -/
def emailG : EF → Bool
  | .dom => true
  | .email => false

/-- The address `10` is at `good.example` (domain 1), `20` at `evil.example` (domain 2). -/
def domainOf (e : ℚ) : ℚ := if e = 20 then 2 else 1

/-- The store fills `email_domain` from `email`, and changes nothing else. -/
def fillDomain (x : Rec EF) : Rec EF := ⟨fun | .dom => (x.v .email).map domainOf | .email => x.v .email, x.s⟩

theorem fillDomain_fills : Fills emailG fillDomain := by
  intro x f hf
  cases f with
  | email => exact ⟨rfl, rfl⟩
  | dom => simp [emailG] at hf

/-- A user record by its email and email domain. -/
def user (e d : Option ℚ) : Rec EF := ⟨fun | .email => e | .dom => d, fun _ => none⟩

/-- A request by its action: get is 0, create 1, patch 2. -/
def reqOf (a : ℚ) : Rec ℕ := ⟨fun | 0 => some a | _ => none, fun _ => none⟩

/-- The write actions: create and patch. -/
def writes (a : ℚ) : Bool := a == 1 || a == 2

/-- The stored user: `x@good.example`, its domain filled. -/
def storedUser : Rec EF := fillDomain (user (some 10) none)

/-- The patch to `x@evil.example`: the image keeps the stored domain (keep-on-patch); the store fills `evil.example`. -/
def patchImage : Rec EF := user (some 20) (some 1)

/-- The deny of `email_domain eq "evil.example"`, written on the bare field, beside an allow of everything. -/
def domainDeny : List (Bool × Cond (Nm EF) Unit) :=
  [(true, .all []), (false, .cmp .eq (.col (.cur .dom)) (.lit 2))]

/-- **generated_read_on_write_breaks.** Control: with the scan's premise dropped, the email-domain deny is judged
on the image: the patch to `x@evil.example` is allowed (the domain the judge sees is the old one), and the same table
on the stored record refuses it. Everything else `judge_sees_stored` assumes holds: the fill changes only the
Generated field, the action is a write; the scan refuses the table. -/
theorem generated_read_on_write_breaks :
    Fills emailG fillDomain ∧
      judge (perm [] domainDeny) (fun _ => []) (joined patchImage storedUser (reqOf 2)) = some (allow, []) ∧
      judge (perm [] domainDeny) (fun _ => []) (joined (fillDomain patchImage) storedUser (reqOf 2)) =
        some (deny, []) ∧
      ¬ Scan emailG writes [] domainDeny := by
  refine ⟨fillDomain_fills, by decide +kernel, by decide +kernel, fun hs => ?_⟩
  rcases hs (false, .cmp .eq (.col (.cur .dom)) (.lit 2)) (by simp [domainDeny]) with hn | hr
  · have := hn [] (fun _ => []) (joined (fillDomain patchImage) storedUser (reqOf 2)) 2 rfl rfl
    revert this; decide +kernel
  · revert hr; decide +kernel

/-- The same deny through an input `$input.0 = $new.email_domain`. -/
def domainDenyIn : List (Bool × Cond (Nm EF) Unit) :=
  [(true, .all []), (false, .cmp .eq (.inp 0) (.lit 2))]

/-- **generated_input_breaks.** Control (the inputs): the deny of the attack reading `$new.email_domain` through an
input. The image allows, the stored record refuses, and the scan marks the input and refuses the row. -/
theorem generated_input_breaks :
    judge (perm [.one (.outer (.cur .dom))] domainDenyIn) (fun _ => []) (joined patchImage storedUser (reqOf 2)) =
        some (allow, []) ∧
      judge (perm [.one (.outer (.cur .dom))] domainDenyIn) (fun _ => [])
          (joined (fillDomain patchImage) storedUser (reqOf 2)) = some (deny, []) ∧
      rdC (Gn emailG) (badOf (Gn emailG) [(.one (.outer (.cur .dom)) : Inp (Nm EF) Unit)]) true
        (.cmp .eq (.inp 0) (.lit 2) : Cond (Nm EF) Unit) = true ∧
      ¬ Scan emailG writes [.one (.outer (.cur .dom))] domainDenyIn := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun hs => ?_⟩
  rcases hs (false, .cmp .eq (.inp 0) (.lit 2)) (by simp [domainDenyIn]) with hn | hr
  · have := hn (envOf [(.one (.outer (.cur .dom)) : Inp (Nm EF) Unit)] (fun _ => [])
      (joined (fillDomain patchImage) storedUser (reqOf 2)))
      (fun _ => []) (joined (fillDomain patchImage) storedUser (reqOf 2)) 2 rfl rfl
    revert this; decide +kernel
  · revert hr; decide +kernel

/-- **scan_where_bare_free.** Precision: a bare `email_domain` inside an aggregate's `where` names the store's rows
(the count of users at `evil.example`), so the scan leaves the input and the row that reads it unmarked; the same
`where` on `$record.email_domain` is marked. -/
theorem scan_where_bare_free :
    rdC (Gn emailG) (badOf (Gn emailG)
        [(.one (.ag .count () (.cur .email) (.cmp .eq (.col (.cur .dom)) (.lit 2))) : Inp (Nm EF) Unit)]) true
        (.cmp .lt (.lit 0) (.inp 0) : Cond (Nm EF) Unit) = false ∧
      rdC (Gn emailG) (badOf (Gn emailG)
        [(.one (.ag .count () (.cur .email) (.cmp .eq (.outer (.cur .dom)) (.lit 2))) : Inp (Nm EF) Unit)]) true
        (.cmp .lt (.lit 0) (.inp 0) : Cond (Nm EF) Unit) = true := by
  decide +kernel

/-- Input 0 reads `$new.email_domain`; input 1 is `$input.0 + 0`. -/
def chainIns : List (Inp (Nm EF) Unit) := [.one (.outer (.cur .dom)), .one (.ar .add (.inp 0) (.lit 0))]

/-- **scan_taint_transitive.** Precision of the inputs: a deny reading only input 1, which reads only input 0, which
reads `$new.email_domain`, is marked; the image allows the attack's patch and the stored record refuses it. -/
theorem scan_taint_transitive :
    rdC (Gn emailG) (badOf (Gn emailG) chainIns) true (.cmp .eq (.inp 1) (.lit 2) : Cond (Nm EF) Unit) = true ∧
      judge (perm chainIns [(true, .all []), (false, .cmp .eq (.inp 1) (.lit 2))]) (fun _ => [])
          (joined patchImage storedUser (reqOf 2)) = some (allow, []) ∧
      judge (perm chainIns [(true, .all []), (false, .cmp .eq (.inp 1) (.lit 2))]) (fun _ => [])
          (joined (fillDomain patchImage) storedUser (reqOf 2)) = some (deny, []) := by
  decide +kernel

/-- A table the scan accepts: an allow of everything; a deny of `$old.email_domain eq "evil.example"` (stored);
a deny of `$input.0 eq 20`, the input `$new.email` (written by the client); and a get row reading the Generated
field (`$request.action eq get` and `email_domain eq "evil.example"`). -/
def okRows : List (Bool × Cond (Nm EF) Unit) :=
  [(true, .all []), (false, .cmp .eq (.outer (.old .dom)) (.lit 2)), (false, .cmp .eq (.inp 0) (.lit 30)),
   (false, .all [.cmp .eq (.outer action) (.lit 0), .cmp .eq (.col (.cur .dom)) (.lit 2)])]

def okIns : List (Inp (Nm EF) Unit) := [.one (.outer (.cur .email))]

theorem getRow_noWrite :
    NoWrite (R := Unit) writes (.all [.cmp .eq (.outer action) (.lit 0), .cmp .eq (.col (.cur EF.dom)) (.lit 2)]) := by
  intro env db x a hx hw
  have ha : (a == 0) = false := by
    rcases eq_or_ne a 0 with rfl | h
    · simp [writes] at hw
    · simpa using h
  simp [evC, evL, evE, hx, allK, kAnd, cmpV, Cmp.test, ha]

theorem okRows_scan : Scan emailG writes okIns okRows := by
  intro row hrow
  simp only [okRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl
  · exact .inr (by decide +kernel)
  · exact .inr (by decide +kernel)
  · exact .inr (by decide +kernel)
  · exact .inl getRow_noWrite

/-- **judge_sees_stored_witness.** Non-vacuity: the scan accepts `okRows` (a `$old.g` row, an input of a written field,
a get row on the Generated field). The patch to `x@evil.example` is allowed on the image and on the stored record; a
patch of a user whose STORED domain is `evil.example` is refused on both (`$old.g` reads the filled value). -/
theorem judge_sees_stored_witness :
    judge (perm okIns okRows) (fun _ => []) (joined patchImage storedUser (reqOf 2)) = some (allow, []) ∧
      judge (perm okIns okRows) (fun _ => []) (joined (fillDomain patchImage) storedUser (reqOf 2)) =
        some (allow, []) ∧
      judge (perm okIns okRows) (fun _ => [])
          (joined (user (some 10) (some 2)) (fillDomain (user (some 20) none)) (reqOf 2)) = some (deny, []) := by
  decide +kernel

/-- **old_is_stored.** `$old.g` reads the previous stored record: the user created as `x@evil.example` (the image has
no domain) is stored with domain `evil.example`; a later patch's `$old.email_domain` is that filled value, and the
scan accepts a row reading it. -/
theorem old_is_stored :
    (joined (user (some 10) (some 2)) (fillDomain (user (some 20) none)) (reqOf 2)).v (.old .dom) = some 2 ∧
      (user (some 20) none).v .dom = none ∧
      rdC (Gn emailG) (badOf (Gn emailG) okIns) true (.cmp .eq (.outer (.old EF.dom)) (.lit (2 : ℚ)) : Cond _ Unit) =
        false := by
  decide +kernel

/-- **stored_readable.** A get row reads the Generated field of the stored record: the scan accepts it (it cannot
judge a write), and a get of the stored `x@evil.example` matches `email_domain eq "evil.example"`, which the image of
its create, with no domain, would not. -/
theorem stored_readable :
    judge (perm [] [(true, .all [.cmp .eq (.outer action) (.lit 0), .cmp .eq (.col (.cur EF.dom)) (.lit 2)])])
        (fun _ => [] : Unit → _) (joined (fillDomain (user (some 20) none)) (user none none) (reqOf 0)) = some (allow, []) ∧
      judge (perm [] [(true, .all [.cmp .eq (.outer action) (.lit 0), .cmp .eq (.col (.cur EF.dom)) (.lit 2)])])
        (fun _ => [] : Unit → _) (joined (user (some 20) none) (user none none) (reqOf 0)) = none ∧
      Scan (R := Unit) emailG writes [] [(true, .all [.cmp .eq (.outer action) (.lit 0), .cmp .eq (.col (.cur EF.dom)) (.lit 2)])] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro row hrow
  simp only [List.mem_singleton] at hrow
  subst hrow
  exact .inl getRow_noWrite

end JudgeGenerated

/-! ## `generated_scale_exact` (an expression's scale within its column's) -/

section Scale

open Z0laws.Cond3

variable {F R : Type}

/-- `v` has at most `s` decimal places. -/
def HasScale (s : ℕ) (v : ℚ) : Prop := ∃ z : ℤ, v * 10 ^ s = z

theorem hasScale_mono {s t : ℕ} {v : ℚ} (h : HasScale s v) (hst : s ≤ t) : HasScale t v := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * 10 ^ (t - s), ?_⟩
  have : (10 : ℚ) ^ t = 10 ^ s * 10 ^ (t - s) := by rw [← pow_add]; congr 1; omega
  rw [this, ← mul_assoc, hz]; push_cast; ring

theorem hasScale_add {s t : ℕ} {a b : ℚ} (ha : HasScale s a) (hb : HasScale t b) : HasScale (max s t) (a + b) := by
  obtain ⟨x, hx⟩ := hasScale_mono ha (le_max_left s t)
  obtain ⟨y, hy⟩ := hasScale_mono hb (le_max_right s t)
  exact ⟨x + y, by rw [add_mul, hx, hy]; push_cast; ring⟩

theorem hasScale_sub {s t : ℕ} {a b : ℚ} (ha : HasScale s a) (hb : HasScale t b) : HasScale (max s t) (a - b) := by
  obtain ⟨x, hx⟩ := hasScale_mono ha (le_max_left s t)
  obtain ⟨y, hy⟩ := hasScale_mono hb (le_max_right s t)
  exact ⟨x - y, by rw [sub_mul, hx, hy]; push_cast; ring⟩

theorem hasScale_mul {s t : ℕ} {a b : ℚ} (ha : HasScale s a) (hb : HasScale t b) : HasScale (s + t) (a * b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by rw [pow_add]; push_cast; rw [← hx, ← hy]; ring⟩

/-- The places of a literal: the least `s` with its denominator dividing `10 ^ s` (the places of its decimal text);
none for a literal with no finite decimal form. -/
def places (q : ℚ) : Option ℕ := (List.range (q.den + 1)).find? fun s => q.den ∣ 10 ^ s

theorem places_spec {q : ℚ} {s : ℕ} (h : places q = some s) : HasScale s q := by
  have hd : q.den ∣ 10 ^ s := by simpa using List.find?_some h
  obtain ⟨k, hk⟩ := hd
  refine ⟨q.num * k, ?_⟩
  have : ((10 : ℕ) ^ s : ℚ) = (q.den : ℚ) * k := by exact_mod_cast hk
  push_cast at this
  rw [this, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring

/-- The scale of an expression of a generated column, each field `f` at the scale `fs f` of its column (0 for an Int,
the Scale of a Decimal): a literal its places, `+` and `-` the max, `*` the sum. `none` for what the build refuses
here: a division, an input, an aggregate. -/
def scl (fs : F → ℕ) : Ex F R → Option ℕ
  | .lit q => places q
  | .null => some 0
  | .col f => some (fs f)
  | .outer f => some (fs f)
  | .ar op a b =>
      match op, scl fs a, scl fs b with
      | .add, some s, some t => some (max s t)
      | .sub, some s, some t => some (max s t)
      | .mul, some s, some t => some (s + t)
      | _, _, _ => none
  | _ => none

/-- The value an assignment cast to a column of scale `S` stores, under the rounding `rnd` of `v * 10 ^ S`
(PostgreSQL's numeric and bigint casts round a tie away from zero). -/
def castS (rnd : ℚ → ℤ) (S : ℕ) (v : ℚ) : ℚ := (rnd (v * 10 ^ S) : ℚ) / 10 ^ S

theorem scl_spec (fs : F → ℕ) (env : Env) (db : DB F R) (o : Rec F)
    (ho : ∀ f v, o.v f = some v → HasScale (fs f) v) :
    ∀ (e : Ex F R) (s : ℕ) (v : ℚ), scl fs e = some s → evE env db o o e = some (some v) → HasScale s v
  | .lit q, s, v, hs, hv => by simp only [evE, Option.some.injEq] at hv; subst hv; exact places_spec hs
  | .null, _, _, _, hv => by simp [evE] at hv
  | .col f, s, v, hs, hv => by
      simp only [scl, Option.some.injEq] at hs; simp only [evE, Option.some.injEq] at hv; subst hs; exact ho f v hv
  | .outer f, s, v, hs, hv => by
      simp only [scl, Option.some.injEq] at hs; simp only [evE, Option.some.injEq] at hv; subst hs; exact ho f v hv
  | .inp _, _, _, hs, _ => by simp [scl] at hs
  | .ag _ _ _ _, _, _, hs, _ => by simp [scl] at hs
  | .ar op a b, s, v, hs, hv => by
      simp only [evE] at hv
      rcases ea : evE env db o o a with _ | _ | x <;> rcases eb : evE env db o o b with _ | _ | y <;>
        rw [ea, eb] at hv <;> cases op <;>
        simp only [arE, arV, Option.some.injEq, true_and, Option.ite_none_left_eq_some, and_self_left, reduceCtorEq,
          and_false, false_and, ↓reduceIte, and_self] at hv
      all_goals
        simp only [scl] at hs
        rcases sa : scl fs a with _ | t1 <;> rcases sb : scl fs b with _ | t2 <;> simp only [sa, sb, Option.some.injEq, reduceCtorEq] at hs
      · subst hv hs; exact hasScale_add (scl_spec fs env db o ho a t1 x sa ea) (scl_spec fs env db o ho b t2 y sb eb)
      · subst hv hs; exact hasScale_sub (scl_spec fs env db o ho a t1 x sa ea) (scl_spec fs env db o ho b t2 y sb eb)
      · subst hv hs; exact hasScale_mul (scl_spec fs env db o ho a t1 x sa ea) (scl_spec fs env db o ho b t2 y sb eb)

/-- **generated_scale_exact.** Rule: "an expression with more decimal places than its
column has is refused at build". An expression the build accepts (its scale at most the column's `S`), over a record
whose columns hold their scale, stores exactly the value the grammar computes, under every rounding that keeps an
integer: the cast rounds nothing. -/
theorem generated_scale_exact (fs : F → ℕ) (rnd : ℚ → ℤ) (hr : ∀ n : ℤ, rnd n = n) (S : ℕ) (e : Ex F R) (s : ℕ)
    (hs : scl fs e = some s) (hS : s ≤ S) (env : Env) (db : DB F R) (o : Rec F)
    (ho : ∀ f v, o.v f = some v → HasScale (fs f) v) (v : ℚ) (hv : evE env db o o e = some (some v)) :
    castS rnd S v = v := by
  obtain ⟨z, hz⟩ := hasScale_mono (scl_spec fs env db o ho e s v hs hv) hS
  simp only [castS, hz, hr]
  rw [← hz]; field_simp

/-- Two `Decimal(10, 2)` fields `price` (true) and `rate` (false). -/
def two : Bool → ℕ := fun _ => 2

/-- PostgreSQL's assignment cast: half away from zero. -/
def halfAway (x : ℚ) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋

/-- Non-vacuity: `price + 0.5` into a `Decimal(10, 2)` has scale 2 (max of 2 and 1); at 1.25 it computes 1.75, and
the column stores 1.75. -/
theorem scale_exact_witness :
    scl (R := Unit) two (.ar .add (.col true) (.lit (1 / 2))) = some 2 ∧
      evE [] (fun _ => []) (⟨fun _ => some (5 / 4), fun _ => none⟩ : Rec Bool) ⟨fun _ => some (5 / 4), fun _ => none⟩
        (.ar .add (.col true) (.lit (1 / 2)) : Ex Bool Unit) = some (some (7 / 4)) ∧
      castS halfAway 2 (7 / 4) = 7 / 4 := by
  refine ⟨by decide +kernel, by simp [evE, arE, arV]; norm_num, ?_⟩
  simp only [castS, halfAway]; norm_num

/-- **scale_over_rounds.** Control: `price * rate` into a `Decimal(10, 2)` has scale 4 (2 + 2), above the column's;
at 1.25 × 1.25 the grammar computes 1.5625 and the column stores 1.56. Wrapped to scale 2 (`round(…, 2)`, the Go's
fix, outside this model) it would store what it computes. -/
theorem scale_over_rounds :
    scl (R := Unit) two (.ar .mul (.col true) (.col false)) = some 4 ∧
      evE [] (fun _ => []) (⟨fun _ => some (5 / 4), fun _ => none⟩ : Rec Bool) ⟨fun _ => some (5 / 4), fun _ => none⟩
        (.ar .mul (.col true) (.col false) : Ex Bool Unit) = some (some (25 / 16)) ∧
      castS halfAway 2 (25 / 16) = 39 / 25 ∧ (39 / 25 : ℚ) ≠ 25 / 16 := by
  refine ⟨by decide +kernel, by simp [evE, arE, arV]; norm_num, ?_, by norm_num⟩
  simp only [castS, halfAway]; norm_num

end Scale

/-! ## `writer_within_scope` -/

section Writer

variable {St W : Type}

abbrev Actor := Nat
/-- The log of applied writes: their `Via`, the state each was applied to, the write. -/
abbrev Log (St W : Type) := List (Option W × St × W)

/-- The engine's guards and effects. -/
structure Cfg (St W : Type) where
  scope : Actor → W → Bool
  rule : Actor → Option W → St → W → Bool
  hook : St → W → Bool
  strict : St → W → Bool
  apply : St → W → St
  inner : St → W → List W

def Cfg.ok (c : Cfg St W) (a : Actor) (via : Option W) (s : St) (w : W) : Bool :=
  c.scope a w && c.rule a via s w && c.hook s w && c.strict s w

/-- Run the inner writes one after the other with `f`, failing at the first refusal. -/
def goAll (f : St → W → Option (St × Log St W)) : St → List W → Option (St × Log St W)
  | s, [] => some (s, [])
  | s, w :: ws => match f s w with
    | none => none
    | some (s1, l1) => (goAll f s1 ws).map fun p => (p.1, l1 ++ p.2)

/-- The engine: guards, apply, then the inner writes as the same actor, one level deeper, `Via` the parent. -/
def exec (c : Cfg St W) : Nat → Actor → Option W → St → W → Option (St × Log St W)
  | 0, _, _, _, _ => none
  | n + 1, a, via, s, w =>
    if c.ok a via s w then
      (goAll (exec c n a (some w)) (c.apply s w) (c.inner s w)).map fun p => (p.1, (via, s, w) :: p.2)
    else none

theorem goAll_ok (P : Option W × St × W → Prop) (f : St → W → Option (St × Log St W))
    (hf : ∀ s w s' l, f s w = some (s', l) → ∀ e ∈ l, P e) :
    ∀ ws s s' l, goAll f s ws = some (s', l) → ∀ e ∈ l, P e := by
  intro ws
  induction ws with
  | nil => intro s s' l h; simp only [goAll, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | cons w ws ih =>
    intro s s' l h e he
    simp only [goAll] at h
    cases h1 : f s w with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨s1, l1⟩ := p
      simp only [h1, Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he2⟩ := h
      simp only [Prod.mk.injEq] at he2
      rw [← he2.2] at he
      rcases List.mem_append.1 he with he | he
      · exact hf s w s1 l1 h1 e he
      · exact ih s1 s2 l2 h2 e he

/-- Rule: "an inner write through the engine as the same actor never exceeds the actor's scope and keeps every
guard: Hook, Rule, Strict moves". Every write of a committed log passed the actor's scope, the Rule (with its
`Via`), the Hook and the Strict move in the state it was applied to. -/
theorem writer_within_scope (c : Cfg St W) (n : Nat) (a : Actor) (via : Option W) (s s' : St) (w : W)
    (l : Log St W) (h : exec c n a via s w = some (s', l)) :
    ∀ e ∈ l, c.scope a e.2.2 = true ∧ c.rule a e.1 e.2.1 e.2.2 = true ∧ c.hook e.2.1 e.2.2 = true ∧
      c.strict e.2.1 e.2.2 = true := by
  induction n generalizing via s s' w l with
  | zero => simp [exec] at h
  | succ n ih =>
    simp only [exec] at h
    split at h
    · rename_i hok
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨s2, l2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he
      rw [← he.2]
      intro e he'
      rcases List.mem_cons.1 he' with rfl | he'
      · simp only [Cfg.ok, Bool.and_eq_true] at hok
        exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
      · exact goAll_ok _ _ (fun s1 w1 s1' l1 h1 => ih (some w) s1 s1' w1 l1 h1) _ _ _ _ h2 e he'
    · cases h

/-- Rule: "no re-entrancy loop": a write whose Hook writes itself again is refused at every depth, so nothing is
committed. -/
theorem reentry_refused (c : Cfg St W) (hin : ∀ s w, c.inner s w = [w]) (n : Nat) (a : Actor) (via : Option W)
    (s : St) (w : W) : exec c n a via s w = none := by
  induction n generalizing via s with
  | zero => rfl
  | succ n ih =>
    simp only [exec]
    split
    · simp [hin, goAll, ih]
    · rfl

/-- Writes: 0 submits an invoice, 1 posts a ledger entry; the state counts writes. The clerk 1 holds both scopes,
clerk 2 only the invoice's. The ledger's Rule: "only via a submit". -/
def shop : Cfg Nat Nat where
  scope a w := decide (w = 0) || decide (a = 1)
  rule _ via _ w := decide (w ≠ 1) || decide (via = some 0)
  hook _ _ := true
  strict _ _ := true
  apply s _ := s + 1
  inner _ w := if w = 0 then [1] else []

/-- Non-vacuity: clerk 1 submits and posts via the submit; the same post written directly is refused. -/
theorem submit_posts :
    exec shop 3 1 none 0 0 = some (2, [(none, 0, 0), (some 0, 1, 1)]) ∧ exec shop 3 1 none 0 1 = none := by
  decide

/-- An engine whose inner writes skip the guards (`ignore_permissions`). -/
def execIgnore (c : Cfg St W) (a : Actor) (via : Option W) (s : St) (w : W) : Option (St × Log St W) :=
  if c.ok a via s w then
    some ((c.inner s w).foldl c.apply (c.apply s w), (via, s, w) :: (c.inner s w).map fun x => (some w, s, x))
  else none

/-- Control (the inner write keeps the guards): "with `ignore_permissions`, clerk 2, who holds no ledger scope,
posts to the ledger through a submit; through the engine the submit is refused". -/
theorem ignore_permissions_writes :
    (execIgnore shop 2 none 0 0).map (·.2.map (·.2.2)) = some [0, 1] ∧ shop.scope 2 1 = false ∧
      exec shop 3 2 none 0 0 = none := by
  decide

end Writer

/-! ## `part_bumps_parent` and `approval_binds_aggregate` -/

section Part

structure Line where
  parent : Nat
  body : Nat
  live : Bool
deriving DecidableEq

structure Doc where
  orders : Nat → Nat × Nat
  lines : List Line

inductive Op
  | editOrder (o b : Nat)
  | addLine (o b : Nat)
  | editLine (i b : Nat)
  | delLine (i : Nat)

def upd (f : Nat → Nat × Nat) (i : Nat) (v : Nat × Nat) : Nat → Nat × Nat := fun j => if j = i then v else f j

def bump (part : Bool) (d : Doc) (o : Nat) : Doc :=
  if part then { d with orders := upd d.orders o ((d.orders o).1 + 1, (d.orders o).2) } else d

/-- One write; `part`: a line write bumps its order (the edge option `Part()`). -/
def stepD (part : Bool) (d : Doc) : Op → Doc
  | .editOrder o b => { d with orders := upd d.orders o ((d.orders o).1 + 1, b) }
  | .addLine o b => bump part { d with lines := d.lines ++ [⟨o, b, true⟩] } o
  | .editLine i b => match d.lines[i]? with
    | some l => bump part { d with lines := d.lines.set i { l with body := b } } l.parent
    | none => d
  | .delLine i => match d.lines[i]? with
    | some l => bump part { d with lines := d.lines.set i { l with live := false } } l.parent
    | none => d

def runD (part : Bool) (d : Doc) (ops : List Op) : Doc := ops.foldl (stepD part) d

def ver (d : Doc) (o : Nat) : Nat := (d.orders o).1

/-- The aggregate of order `o`: its body and its lines. -/
def agg (d : Doc) (o : Nat) : Nat × List (Nat × Bool) :=
  ((d.orders o).2, (d.lines.filter fun l => decide (l.parent = o)).map fun l => (l.body, l.live))

theorem filter_set_other (ls : List Line) (i o : Nat) (l l' : Line) (hi : ls[i]? = some l) (hp : l'.parent = l.parent)
    (ho : l.parent ≠ o) :
    (ls.set i l').filter (fun x => decide (x.parent = o)) = ls.filter fun x => decide (x.parent = o) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [hp, ho]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp [List.filter_cons, ih i hi]

theorem bump_ver (d : Doc) (o p : Nat) : ver (bump true d p) o = if o = p then ver d o + 1 else ver d o := by
  by_cases h : o = p <;> simp [bump, ver, upd, h]

theorem step_part (d : Doc) (op : Op) (o : Nat) :
    ver d o ≤ ver (stepD true d op) o ∧ (ver (stepD true d op) o = ver d o → agg (stepD true d op) o = agg d o) := by
  cases op with
  | editOrder o' b =>
    by_cases h : o = o'
    · subst h; simp [stepD, ver, upd]
    · simp [stepD, ver, agg, upd, h]
  | addLine o' b =>
    simp only [stepD]
    rw [bump_ver]
    by_cases h : o = o'
    · subst h; simp [ver]
    · simp only [h, ite_false]
      refine ⟨le_of_eq rfl, fun _ => ?_⟩
      simp [agg, bump, upd, h, Ne.symm h]
  | editLine i b =>
    simp only [stepD]
    cases hi : d.lines[i]? with
    | none => simp
    | some l =>
      simp only
      rw [bump_ver]
      by_cases h : o = l.parent
      · simp [h, ver]
      · simp only [h, ite_false]
        refine ⟨le_of_eq rfl, fun _ => ?_⟩
        have hf := filter_set_other d.lines i o l { l with body := b } hi rfl (Ne.symm h)
        simp only [agg, bump, upd, ite_true, h, ite_false]
        rw [hf]
  | delLine i =>
    simp only [stepD]
    cases hi : d.lines[i]? with
    | none => simp
    | some l =>
      simp only
      rw [bump_ver]
      by_cases h : o = l.parent
      · simp [h, ver]
      · simp only [h, ite_false]
        refine ⟨le_of_eq rfl, fun _ => ?_⟩
        have hf := filter_set_other d.lines i o l { l with live := false } hi rfl (Ne.symm h)
        simp only [agg, bump, upd, ite_true, h, ite_false]
        rw [hf]

/-- Rule: "a write or delete of a line bumps the parent's version in the same transaction": the line's order is
bumped; no version falls; an order whose version did not move kept its aggregate. -/
theorem part_bumps_parent (d : Doc) (op : Op) (o : Nat) :
    (ver d o ≤ ver (stepD true d op) o) ∧
    (ver (stepD true d op) o = ver d o → agg (stepD true d op) o = agg d o) ∧
    (∀ i b l, d.lines[i]? = some l → ver (stepD true d (.editLine i b)) l.parent = ver d l.parent + 1 ∧
      ver (stepD true d (.delLine i)) l.parent = ver d l.parent + 1) ∧
    (∀ b, ver (stepD true d (.addLine o b)) o = ver d o + 1) := by
  refine ⟨(step_part d op o).1, (step_part d op o).2, fun i b l hi => ?_, fun b => ?_⟩
  · simp [stepD, hi, ver, bump, upd]
  · simp [stepD, ver, bump, upd]

/-- The approval of order `o` with If-Match `v`. -/
def approveIf (d : Doc) (o v : Nat) : Option Doc :=
  if ver d o = v then some (stepD true d (.editOrder o 1)) else none

/-- Rule: "an approval is bound to the aggregate version of the order and its lines": through any writes, an
approval whose If-Match is the order's version at the preview succeeds only if the order and every line of it are
as previewed. -/
theorem approval_binds_aggregate (d : Doc) (ops : List Op) (o : Nat) :
    (ver d o ≤ ver (runD true d ops) o ∧ (ver (runD true d ops) o = ver d o → agg (runD true d ops) o = agg d o)) ∧
    (∀ d', approveIf (runD true d ops) o (ver d o) = some d' → agg (runD true d ops) o = agg d o) := by
  have key : ∀ (ops : List Op) (d : Doc), ver d o ≤ ver (runD true d ops) o ∧
      (ver (runD true d ops) o = ver d o → agg (runD true d ops) o = agg d o) := by
    intro ops
    induction ops with
    | nil => intro d; simp [runD]
    | cons op ops ih =>
      intro d
      obtain ⟨h1, h2⟩ := step_part d op o
      obtain ⟨h3, h4⟩ := ih (stepD true d op)
      simp only [runD, List.foldl_cons] at h3 h4 ⊢
      refine ⟨le_trans h1 h3, fun he => ?_⟩
      rw [h4 (by omega), h2 (by omega)]
  refine ⟨key ops d, fun d' h => ?_⟩
  unfold approveIf at h
  split at h
  · exact (key ops d).2 (by assumption)
  · cases h

def doc0 : Doc := ⟨fun _ => (3, 900), [⟨0, 10, true⟩]⟩

/-- Control (`Part()`): "without it, a line of order 0 edited after the preview keeps the order at version 3; the
approval with If-Match 3 passes on an aggregate that changed". -/
theorem line_write_keeps_version :
    ver (runD false doc0 [.editLine 0 99]) 0 = 3 ∧ agg (runD false doc0 [.editLine 0 99]) 0 ≠ agg doc0 0 ∧
      ver (runD true doc0 [.editLine 0 99]) 0 = 4 := by
  decide

/-- Non-vacuity: a line of order 1 is added after the preview of order 0; order 0 keeps version 3 and the approval
with If-Match 3 passes on the aggregate previewed. -/
theorem bound_approval_passes :
    (∃ d', approveIf (runD true doc0 [.addLine 1 5]) 0 3 = some d') ∧
      agg (runD true doc0 [.addLine 1 5]) 0 = agg doc0 0 := by
  refine ⟨⟨_, rfl⟩, by decide⟩

end Part

/-! ## `retry_budget_terminates` -/

section Retry

inductive Outcome
  | commit | conflict
deriving DecidableEq

inductive Res
  | committed (at_ : Nat)
  | contention
deriving DecidableEq

/-- The retry loop: attempt at `t` (taking `dur t + 1`), until a commit or the deadline `dl`; each attempt records
its start and the Idempotency-Key window it keys, `key at_ t`. -/
def loop (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ : Nat) :
    Nat → Nat → Res × List (Nat × Nat)
  | 0, _ => (.contention, [])
  | f + 1, t =>
    if dl ≤ t then (.contention, [])
    else match att t with
      | .commit => (.committed t, [(t, key at_ t)])
      | .conflict =>
        let p := loop att dur dl key at_ f (t + dur t + 1)
        (p.1, (t, key at_ t) :: p.2)

/-- The runner: fuel equal to the time units left. -/
def retry (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ t : Nat) :
    Res × List (Nat × Nat) :=
  loop att dur dl key at_ (dl - t) t

/-- With at least the time units left as fuel, the answer does not depend on the fuel. -/
theorem loop_fuel (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat) (at_ : Nat) :
    ∀ f f' t, dl - t ≤ f → dl - t ≤ f' → loop att dur dl key at_ f t = loop att dur dl key at_ f' t := by
  intro f
  induction f with
  | zero =>
    intro f' t h _
    cases f' with
    | zero => rfl
    | succ f' => simp [loop, show dl ≤ t by omega]
  | succ f ih =>
    intro f' t h h'
    cases f' with
    | zero => simp [loop, show dl ≤ t by omega]
    | succ f' =>
      simp only [loop]
      split
      · rfl
      · cases att t with
        | commit => rfl
        | conflict => rw [ih f' _ (by omega) (by omega)]

/-- Rule: "a write retried on 40001 within a time budget either commits once or answers contention, never commits
twice, and the Idempotency-Key window is the same on every rerun". From instant `t` with deadline `dl`: every
attempt starts in `[t, dl)`; there are at most `dl - t` attempts; the result commits at an attempt that committed and
no other attempt committed, or is contention with no attempt committed; every attempt keys `key at_` of its start;
with z0's key every attempt keys the window of `At`; the runner's answer is the answer of any larger fuel. -/
theorem retry_budget_terminates (att : Nat → Outcome) (dur : Nat → Nat) (dl : Nat) (key : Nat → Nat → Nat)
    (at_ : Nat) :
    (∀ f t, let p := loop att dur dl key at_ f t
      (∀ x ∈ p.2, t ≤ x.1 ∧ x.1 < dl) ∧ p.2.length ≤ dl - t ∧
      (p.2.filter fun x => decide (att x.1 = .commit)).length = (if p.1 = .contention then 0 else 1) ∧
      (∀ c, p.1 = .committed c → (c, key at_ c) ∈ p.2 ∧ att c = .commit) ∧
      (∀ x ∈ p.2, x.2 = key at_ x.1)) ∧
    (∀ (win : Nat → Nat) t, ∀ x ∈ (retry att dur dl (fun a _ => win a) at_ t).2, x.2 = win at_) ∧
    (∀ t f, dl - t ≤ f → loop att dur dl key at_ f t = retry att dur dl key at_ t) := by
  have main : ∀ (key : Nat → Nat → Nat) f t, let p := loop att dur dl key at_ f t
      (∀ x ∈ p.2, t ≤ x.1 ∧ x.1 < dl) ∧ p.2.length ≤ dl - t ∧
      (p.2.filter fun x => decide (att x.1 = .commit)).length = (if p.1 = .contention then 0 else 1) ∧
      (∀ c, p.1 = .committed c → (c, key at_ c) ∈ p.2 ∧ att c = .commit) ∧
      (∀ x ∈ p.2, x.2 = key at_ x.1) := by
    intro key f
    induction f with
    | zero => intro t; simp [loop]
    | succ f ih =>
      intro t
      simp only [loop]
      split
      · simp
      · rename_i hdl
        cases ha : att t with
        | commit => simp [ha]; omega
        | conflict =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih (t + dur t + 1)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨le_rfl, by omega⟩
            · have := h1 x hx; omega
          · simp only [List.length_cons]; omega
          · simp only [List.filter_cons, ha]; simpa using h3
          · intro c hc
            obtain ⟨m, hm⟩ := h4 c hc
            exact ⟨List.mem_cons_of_mem _ m, hm⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · rfl
            · exact h5 x hx
  exact ⟨main key, fun win t x hx => (main _ _ t).2.2.2.2 x hx,
    fun t f h => loop_fuel att dur dl key at_ f (dl - t) t h le_rfl⟩

/-- z0's key: the window (hours of 100) of the request instant. -/
def zkey (a _ : Nat) : Nat := a / 100
/-- The control's key: the window of the attempt's start. -/
def nowKey (_ t : Nat) : Nat := t / 100

/-- Non-vacuity: two conflicts then a commit, inside a budget of 10. -/
theorem retry_commits_once :
    retry (fun t => if t < 4 then .conflict else .commit) (fun _ => 1) 10 zkey 7 0 =
      (.committed 4, [(0, 0), (2, 0), (4, 0)]) := by
  decide

/-- Control (a time budget): "ten attempts by count (fuel 10, no real deadline), each taking 3, start past 10; the
timed runner with a deadline of 10 starts none past it". -/
theorem count_loop_overruns :
    (loop (fun _ => .conflict) (fun _ => 2) 1000 zkey 7 10 0).2.any (fun x => decide (10 ≤ x.1)) = true ∧
    (retry (fun _ => .conflict) (fun _ => 2) 10 zkey 7 0).2.all (fun x => decide (x.1 < 10)) = true := by
  decide

/-- Control (the window of `At`): "with the key read from the attempt's start, a request at 99 reruns at 101 and keys
another window; with z0's key, the same window". -/
theorem now_window_differs :
    (retry (fun t => if t < 100 then .conflict else .commit) (fun _ => 1) 200 nowKey 99 99).2.map (·.2) = [0, 1] ∧
    (retry (fun t => if t < 100 then .conflict else .commit) (fun _ => 1) 200 zkey 99 99).2.map (·.2) = [0, 0] := by
  decide

end Retry

/-! ## `batch_stamps` -/

/-- Item `i` of a `/batch` at `At` is stamped `At + i` microseconds. -/
def stamp (at_ i : Nat) : Nat := at_ + i

/-- Rule: "item i is stamped At + i µs": the stamps are strictly increasing in the item order, and equal `At` for item
0 only. -/
theorem batch_stamps (at_ : Nat) : StrictMono (stamp at_) ∧ ∀ i, stamp at_ i = at_ ↔ i = 0 := by
  refine ⟨fun i j h => by simp [stamp]; omega, fun i => by simp [stamp]⟩

/-- Every item stamped `At`. -/
def stampAt (at_ _ : Nat) : Nat := at_

/-- Control: "every item stamped `At`: items 0 and 1 share a stamp, so the stamps do not order the batch". -/
theorem same_stamp_batch : stampAt 5 0 = stampAt 5 1 ∧ ¬ StrictMono (stampAt 5) ∧ stamp 5 0 < stamp 5 1 := by
  refine ⟨rfl, fun h => ?_, by decide⟩
  have := h (show (0 : Nat) < 1 by decide)
  simp [stampAt] at this

end Z0laws.Seams

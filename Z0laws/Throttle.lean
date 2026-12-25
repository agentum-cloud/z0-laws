import Mathlib.Tactic

/-!
# Throttle: at most L verifications per key and window, and no lockout

The identity module throttles a login before it checks a password. An attempt on a key is two transactions: a BLIND
INSERT of one row `(id, key, at)` (UUID v4 id, no read) in its own SERIALIZABLE transaction, which commits; then its
OWN read-only REPEATABLE READ transaction, whose snapshot is taken after the insert's COMMIT has returned, that counts
the key's rows of the window (`at >= now() - window`, `LIMIT L+1`). All the law needs of the count: it sees every row
committed before its snapshot. Writes stay SERIALIZABLE; a read-only REPEATABLE READ transaction takes no predicate
locks and cannot abort with 40001. The
attempt is admitted (the verification runs: the password hash, the OTP check) iff the count did not fail and is at most
`L`; otherwise it is refused (429). A count that fails (an error) refuses:
the throttle fails CLOSED. A success writes nothing to the throttle. The keys of an attempt are the pair
(email, address), the address, and the account (email); the account key is counted on the PASSWORD path only, so
email OTP stays open when a stranger spends the account's password budget. This is not "no lockout": a stranger CAN
make one email's password login answer 429 by spending the account key (100 per hour), and, behind the same NAT, the
same IPv6 /64 or a wrong `TrustedProxies`, both paths through the address key. The honest property: no stranger causes
a 503 or an abort of a correct login; a stranger can make one email's login answer 429 only by spending that email's
bounded budgets, visible with `Retry-After`.

Model, one key. A worker is one concurrent attempt, named by its row's id. Its two steps that other attempts can see
are `ins w` (its insert commits) and `cnt w` (its count takes its snapshot: it sees the stored rows and every insert
that committed before). A schedule is an interleaving of these steps; `run` plays it and lists the admitted workers.
The clock: the row of `w` has the time `atTime w`, the count of `w` runs at `now w`, and the count sees a row iff
`now w - window ≤ at` (no upper bound: see below). "One window": every insert of the schedule is at or after `t0` and
every count at or before `t0 + window`. The law is per key and per window; over time a key admits `L` per window.

Laws.
* `throttle_at_most_L_admitted`: under ANY interleaving of attempts on one key in one window, from any stored rows, at
  most `L` are admitted, whatever counts fail. The argument: a count runs after its own insert committed, so the k-th
  count of the schedule sees the inserts of the k workers that counted so far, its own included: it sees at least k.
* `throttle_sequential_min`: `n` attempts one after the other grant exactly the first `min n L`.
* `no_stranger_contention_on_a_correct_login`: a stranger's attempts from ANOTHER source key never change the
  verdict of a victim's email-OTP login, and change the verdict of the victim's password login only through the
  account key, by password attempts on the victim's email; and the transactions of the design meet no abort condition
  beside the victim's successful login. What part (3) proves and assumes: `MayAbort` is a DEFINITION (two updates of
  one row, or a pivot that reads what one writes and writes what another reads), the sufficient condition of
  PostgreSQL's SSI, not a model of its reads and writes; the read and write sets of each transaction are hypotheses
  the Go must make true (blind inserts, read-only counts and verifications, a success that reads nothing they write).
* `otp_guesses_bounded_by_sends`: the guesses judged on one email are at most 3 times the challenges sent to it; a
  new send invalidates no earlier challenge (`later_send_keeps_earlier_code`).
Witnesses (every hypothesis satisfiable, the bound reached): `interleaved_reaches_L`, `all_inserts_first_admits_none`
(64 concurrent attempts, limit 5, admitted 0 in the prototype: the same shape), `sequential_eight_grant_five`,
`acct_delays_passwords_only`.

Negative controls (proved counterexamples):
* `check_then_insert_admits_all`: the count BEFORE the insert commits: every worker counts 0 and is admitted
  (Keycloak CVE-2024-4629, Devise CVE-2019-5421 class);
* `uncommitted_insert_admits_all`: the verification runs before the attempt's row commits (the insert in the
  verification's transaction, rolled back on a failure or abort): no row is ever counted (the 788 uncounted attacker
  attempts of the threats probe);
* `fail_open_admits_all`: a failed count treated as zero rows: every attempt is admitted;
* `strict_window_grants_two`: a count `at > now() - window` against the closed window of the law: two attempts at
  the window's two ends are both admitted with `L = 1`;
* `unanchored_refuses_forever`: a count with no lower bound of time still counts rows older than the window. Not a
  leak (`unanchored_never_more`: it never admits more), an availability defect: a key refuses until pruning;
* `reset_counter_contends`: a success that resets a shared counter reads and writes what the attackers read and write:
  a pivot and an update conflict (measured: 24 of 30 victim logins got 503 under 64 attackers);
* `success_reads_throttle_and_rehashes_contends`: a success transaction that reads the throttle rows AND rewrites the
  password row (a rehash) that the attackers' verifications read is a pivot too.

What the Go must satisfy (each a hypothesis of a law or a statement of the model):
- [ ] the insert commits BEFORE the count's transaction begins, and the count is its own `REPEATABLE READ READ ONLY`
  transaction whose snapshot is taken after the insert's COMMIT has returned (`hord`: `ins w` before `cnt w`); the
  verification runs only after the count's verdict;
- [ ] the count is NOT `SERIALIZABLE READ ONLY DEFERRABLE`: a deferrable count waits for every open serializable
  read-write transaction of the server, an availability lever (measured: it stalls every login behind them);
- [ ] a failed count (an error) refuses with no verification (`grants`: fail closed);
- [ ] the count runs on the PRIMARY (never a replica a pooler routes to) and begins only after the insert's COMMIT
  has returned (`hord`); the throttle table is written with `synchronous_commit = on` (with it off, a crash can drop
  acknowledged rows and grant up to `L` more attempts after a restart);
- [ ] the count filters on the key and `at >= now() - window` only (closed: `strict_window_grants_two`). With an extra upper bound `at <= now()`, the law
  needs every row committed before the count's snapshot to have `at` at most the count's `now()`; true when `at` is the
  insert transaction's `now()` and the count's transaction begins after the commit, but the model does not check it:
  leave the upper bound out;
- [ ] the row's `at` and the count's `now()` come from one clock (the database's), so "one window" means one
  interval of that clock;
- [ ] one row per key per attempt, its id fresh (UUID v4: workers are distinct, `s.Nodup`); `LIMIT L+1` changes no
  verdict (a count over `L` refuses whatever its value);
- [ ] the account key is counted on the password path only; the pair and address keys on both (the model's choice
  for OTP: the law needs only that the account key is not among its keys);
- [ ] the success transaction does not read the throttle rows (the count is its own transaction), or, if it does, it
  writes nothing that the attackers' transactions read: a rehash of the password row in a transaction that also reads
  the throttle is a pivot (`success_reads_throttle_and_rehashes_contends`);
- [ ] a failed attempt writes only its throttle rows (blind inserts, no UPDATE or DELETE); the pruning goroutine
  deletes only rows older than every window (`unanchored_refuses_forever`: rows in the window are the throttle).

Not modelled: the clock source and its skew; the SERIALIZABLE retry of 40001 (the law holds for each attempt that
finishes; an attempt that cannot finish is refused); the derivation of the address key (IPv4 /32, IPv6 /64,
`TrustedProxies` and `X-Forwarded-For`: an input of the model); the pruning goroutine (a row it deletes is one that no
window counts); the hash cost and the semaphore (a blocked attempt costs no hash: a Go test); timing and enumeration
(answers independent of existence: a separate law of the module story); PostgreSQL's SSI beyond its abort condition
(the model aborts on a pivot or an update conflict; a read-only or write-only transaction is never a pivot at any
predicate-lock granularity, and inserts of fresh ids update nothing); the advisory-lock design (measured worse: the
snapshot is taken before the wait).

Decision of the module story (the lead's ruling, from the audit of this law): OTP sends are keyed by (email, address)
5 per hour AND by email 20 per hour; a new send never invalidates the earlier outstanding codes (so a stranger's send
cannot kill the victim's code); each challenge judges at most 3 guesses, so the guesses on one email per hour are at
most 3 x its sends per hour (`otp_guesses_bounded_by_sends`; the hourly bound on sends is the send limiter's, not
modelled).
-/

namespace Z0laws.Throttle

/-- A worker: one concurrent attempt on the key, named by the id of its row. -/
abbrev Worker := Nat
/-- A stored attempt row of the key: its id and its time `at` (a time of the database's clock). -/
abbrev Row := Worker × Nat

/-- The two steps of an attempt that other attempts can see: its insert commits, its count takes its snapshot. -/
inductive Step where
  | ins (w : Worker)
  | cnt (w : Worker)
  deriving DecidableEq, Repr

/-- The throttle of one key: the limit `L`, the window's length, the time of each worker's row, the time of each
worker's count, and whether its count fails. -/
structure Cfg where
  limit : Nat
  window : Nat
  atTime : Worker → Nat
  now : Worker → Nat
  fails : Worker → Bool

/-- The count of `w` sees row `r` iff `now w - window ≤ r.at` (written without subtraction). -/
def inWindow (c : Cfg) (w : Worker) (r : Row) : Bool := decide (c.now w ≤ r.2 + c.window)

/-- How many rows the count of `w` sees in the window. -/
def seen (c : Cfg) (w : Worker) (rows : List Row) : Nat := (rows.filter (inWindow c w)).length

/-- The verdict of `w`'s count: admitted (the verification runs) iff the count did not fail and saw at most `L`. -/
def grants (c : Cfg) (w : Worker) (rows : List Row) : Bool := !c.fails w && decide (seen c w rows ≤ c.limit)

/-- Play a schedule from the stored rows with the verdict `g`; the output lists the admitted workers in the order of
their counts. An insert adds the worker's row; a count is judged on the rows committed so far. -/
def runWith (stamp : Worker → Nat) (g : Worker → List Row → Bool) : List Row → List Step → List Worker
  | _, [] => []
  | rows, .ins w :: s => runWith stamp g ((w, stamp w) :: rows) s
  | rows, .cnt w :: s => (if g w rows then [w] else []) ++ runWith stamp g rows s

/-- The rows stored after a schedule. -/
def after (stamp : Worker → Nat) : List Row → List Step → List Row
  | rows, [] => rows
  | rows, .ins w :: s => after stamp ((w, stamp w) :: rows) s
  | rows, .cnt _ :: s => after stamp rows s

/-- The design: play a schedule with the verdict `grants`. -/
def run (c : Cfg) : List Row → List Step → List Worker := runWith c.atTime (grants c)

/-- The workers that count in a schedule, in order. -/
def counted : List Step → List Worker
  | [] => []
  | .ins _ :: s => counted s
  | .cnt w :: s => w :: counted s

/-- The count of a worker runs after its own insert committed: in every split of the schedule at `cnt w`, `ins w` is
in the part before. -/
def InsFirst (s : List Step) : Prop := ∀ a b w, s = a ++ .cnt w :: b → .ins w ∈ a

theorem runWith_append (stamp : Worker → Nat) (g : Worker → List Row → Bool) :
    ∀ (rows : List Row) (a b : List Step),
      runWith stamp g rows (a ++ b) = runWith stamp g rows a ++ runWith stamp g (after stamp rows a) b
  | _, [], _ => rfl
  | rows, .ins w :: a, b => by
      simp only [List.cons_append, runWith, after]; exact runWith_append stamp g _ a b
  | rows, .cnt w :: a, b => by
      simp only [List.cons_append, runWith, after, List.append_assoc]; rw [runWith_append stamp g rows a b]

theorem after_append (stamp : Worker → Nat) :
    ∀ (rows : List Row) (a b : List Step), after stamp rows (a ++ b) = after stamp (after stamp rows a) b
  | _, [], _ => rfl
  | rows, .ins w :: a, b => by simp only [List.cons_append, after]; exact after_append stamp _ a b
  | rows, .cnt w :: a, b => by simp only [List.cons_append, after]; exact after_append stamp rows a b

theorem mem_after_of_mem (stamp : Worker → Nat) :
    ∀ (rows : List Row) (s : List Step) (r : Row), r ∈ rows → r ∈ after stamp rows s
  | _, [], _, h => h
  | _, .ins _ :: s, r, h => mem_after_of_mem stamp _ s r (List.mem_cons_of_mem _ h)
  | rows, .cnt _ :: s, r, h => mem_after_of_mem stamp rows s r h

theorem mem_after_of_ins (stamp : Worker → Nat) :
    ∀ (rows : List Row) (s : List Step) (j : Worker), Step.ins j ∈ s → (j, stamp j) ∈ after stamp rows s
  | _, [], _, h => by simp at h
  | rows, .ins w :: s, j, h => by
      rcases List.mem_cons.1 h with h | h
      · cases h; exact mem_after_of_mem stamp _ s _ List.mem_cons_self
      · exact mem_after_of_ins stamp _ s j h
  | rows, .cnt w :: s, j, h => by
      rcases List.mem_cons.1 h with h | h
      · cases h
      · exact mem_after_of_ins stamp rows s j h

theorem mem_counted : ∀ (s : List Step) (w : Worker), w ∈ counted s ↔ Step.cnt w ∈ s
  | [], _ => by simp [counted]
  | .ins _ :: s, w => by simp [counted, mem_counted s w]
  | .cnt v :: s, w => by simp [counted, mem_counted s w, eq_comm]

theorem counted_nodup : ∀ s : List Step, s.Nodup → (counted s).Nodup
  | [], _ => by simp [counted]
  | .ins _ :: s, h => counted_nodup s (List.nodup_cons.1 h).2
  | .cnt w :: s, h => by
      rw [List.nodup_cons] at h
      exact List.nodup_cons.2 ⟨by rw [mem_counted]; exact h.1, counted_nodup s h.2⟩

theorem runWith_sublist (stamp : Worker → Nat) (g : Worker → List Row → Bool) :
    ∀ (rows : List Row) (s : List Step), (runWith stamp g rows s).Sublist (counted s)
  | _, [] => by simp [runWith, counted]
  | rows, .ins w :: s => by simpa [runWith, counted] using runWith_sublist stamp g _ s
  | rows, .cnt w :: s => by
      simp only [runWith, counted]
      split
      · exact (runWith_sublist stamp g rows s).cons_cons w
      · exact (runWith_sublist stamp g rows s).cons w

/-- The heart of the law: the count of `w`, after the prefix `a`, sees at least one row more than the workers
admitted in `a`: its own, and one for every worker that counted in `a`. -/
theorem admitted_lt_seen (c : Cfg) (rows : List Row) (a : List Step) (w : Worker)
    (hnd : (a ++ [Step.cnt w]).Nodup) (hord : InsFirst (a ++ [Step.cnt w]))
    (hwin : ∀ j, Step.ins j ∈ a → c.now w ≤ c.atTime j + c.window) :
    (run c rows a).length + 1 ≤ seen c w (after c.atTime rows a) := by
  have h1 := List.nodup_cons.1 (List.nodup_append_comm.1 hnd)
  have hnodup : (w :: counted a).Nodup :=
    List.nodup_cons.2 ⟨by rw [mem_counted]; exact h1.1, counted_nodup a h1.2⟩
  have hinj : Function.Injective (fun j : Worker => ((j, c.atTime j) : Row)) :=
    fun x y h => congrArg Prod.fst h
  have hL : ((w :: counted a).map fun j => ((j, c.atTime j) : Row)).Nodup := hnodup.map hinj
  have hsub : ((w :: counted a).map fun j => ((j, c.atTime j) : Row)) ⊆
      (after c.atTime rows a).filter (inWindow c w) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have hins : Step.ins j ∈ a := by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hord a [] j rfl
      · obtain ⟨a1, a2, rfl⟩ := List.append_of_mem ((mem_counted a j).1 hj)
        exact List.mem_append_left _ (hord a1 (a2 ++ [Step.cnt w]) j (by simp))
    exact List.mem_filter.2 ⟨mem_after_of_ins _ _ _ _ hins, by simp [inWindow, hwin j hins]⟩
  have hle := (hL.subperm hsub).length_le
  have hrun := (runWith_sublist c.atTime (grants c) rows a).length_le
  simp only [List.length_map, List.length_cons] at hle
  unfold seen; unfold run at *; omega

/-- The law in its pairwise form: if every count of the schedule sees every insert of the schedule by time (the
window), at most `L` workers are admitted. -/
theorem at_most_L_pairwise (c : Cfg) (rows : List Row) (s : List Step) (hnd : s.Nodup) (hord : InsFirst s)
    (hwin : ∀ w j, Step.cnt w ∈ s → Step.ins j ∈ s → c.now w ≤ c.atTime j + c.window) :
    (run c rows s).length ≤ c.limit := by
  induction s using List.reverseRecOn with
  | nil => simp [run, runWith]
  | append_singleton s e ih =>
    have hnd' := hnd.sublist (List.sublist_append_left s [e])
    have hord' : InsFirst s := fun a b w h => hord a (b ++ [e]) w (by simp [h])
    have hwin' : ∀ w j, Step.cnt w ∈ s → Step.ins j ∈ s → c.now w ≤ c.atTime j + c.window :=
      fun w j hw hj => hwin w j (List.mem_append_left _ hw) (List.mem_append_left _ hj)
    have ih' := ih hnd' hord' hwin'
    cases e with
    | ins w => simpa [run, runWith_append, runWith] using ih'
    | cnt w =>
      have hb := admitted_lt_seen c rows s w hnd hord
        (fun j hj => hwin w j (by simp) (List.mem_append_left _ hj))
      unfold run at *
      rw [runWith_append]
      simp only [runWith, List.append_nil, List.length_append]
      split
      · rename_i hg
        simp only [grants, Bool.and_eq_true, decide_eq_true_eq] at hg
        simp only [List.length_singleton]; omega
      · simpa using ih'

/-- **At most `L` admitted under any interleaving.** Any schedule of attempts on one key in which every worker
inserts and counts at most once and counts after its own insert committed, every insert at or after `t0` and every
count at or before `t0 + window` (one window), admits at most `L` workers, from any stored rows and whichever counts
fail. -/
theorem throttle_at_most_L_admitted (c : Cfg) (rows : List Row) (s : List Step) (t0 : Nat)
    (hnd : s.Nodup) (hord : InsFirst s)
    (hat : ∀ j, Step.ins j ∈ s → t0 ≤ c.atTime j) (hnow : ∀ w, Step.cnt w ∈ s → c.now w ≤ t0 + c.window) :
    (run c rows s).length ≤ c.limit :=
  at_most_L_pairwise c rows s hnd hord fun w j hw hj => by have := hat j hj; have := hnow w hw; omega

/-- `n` attempts one after the other: each inserts, then counts. -/
def seq (n : Nat) : List Step := (List.range n).flatMap fun k => [Step.ins k, Step.cnt k]

theorem seq_succ (n : Nat) : seq (n + 1) = seq n ++ [Step.ins n, Step.cnt n] := by
  simp [seq, List.range_succ, List.flatMap_append]

theorem after_seq (stamp : Worker → Nat) :
    ∀ n, after stamp [] (seq n) = (List.range n).reverse.map fun j => (j, stamp j)
  | 0 => rfl
  | n + 1 => by
      rw [seq_succ, after_append, after_seq stamp n]
      simp [after, List.range_succ]

/-- **Sequential attempts grant exactly the first `min n L`.** With no failed count and every attempt in one
window, `n` attempts one after the other grant the workers `0, …, min n L - 1`. -/
theorem throttle_sequential_min (c : Cfg) (n : Nat) (t0 : Nat) (hf : ∀ w, c.fails w = false)
    (hat : ∀ j < n, t0 ≤ c.atTime j) (hnow : ∀ j < n, c.now j ≤ t0 + c.window) :
    run c [] (seq n) = List.range (min n c.limit) := by
  induction n with
  | zero => simp [run, runWith, seq]
  | succ n ih =>
    have ih' := ih (fun j hj => hat j (by omega)) (fun j hj => hnow j (by omega))
    unfold run at *
    rw [seq_succ, runWith_append, ih', after_seq]
    have hseen : seen c n ((n, c.atTime n) :: (List.range n).reverse.map fun j => (j, c.atTime j)) = n + 1 := by
      unfold seen
      rw [List.filter_eq_self.2]
      · simp
      · intro r hr
        simp only [List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hr
        have hn := hnow n (by omega)
        rcases hr with rfl | ⟨j, hj, rfl⟩
        · have := hat n (by omega); simp only [inWindow, decide_eq_true_eq]; omega
        · have := hat j (by omega); simp only [inWindow, decide_eq_true_eq]; omega
    simp only [runWith, grants, hf, hseen, Bool.not_false, Bool.true_and, List.append_nil]
    by_cases h : n + 1 ≤ c.limit
    · simp [h, Nat.min_eq_left (Nat.le_of_succ_le h), List.range_succ]
    · simp [h, Nat.min_eq_right (by omega : c.limit ≤ n + 1), Nat.min_eq_right (by omega : c.limit ≤ n)]

/-- `InsFirst` checked step by step: a count's worker must be among the inserts seen so far. -/
def insFirstB : List Worker → List Step → Bool
  | _, [] => true
  | d, .ins w :: s => insFirstB (w :: d) s
  | d, .cnt w :: s => decide (w ∈ d) && insFirstB d s

theorem insFirst_of_B : ∀ (d : List Worker) (s : List Step), insFirstB d s = true →
    ∀ a b w, s = a ++ .cnt w :: b → w ∈ d ∨ Step.ins w ∈ a
  | _, [], _, a, b, w, h => by simp at h
  | d, .ins x :: s, hB, a, b, w, h => by
      cases a with
      | nil => simp at h
      | cons y a =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases insFirst_of_B (x :: d) _ hB a b w rfl with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
  | d, .cnt x :: s, hB, a, b, w, h => by
      simp only [insFirstB, Bool.and_eq_true, decide_eq_true_eq] at hB
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Step.cnt.injEq] at h
        obtain ⟨rfl, -⟩ := h; exact Or.inl hB.1
      | cons y a =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases insFirst_of_B d _ hB.2 a b w rfl with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem insFirst_of_check (s : List Step) (h : insFirstB [] s = true) : InsFirst s := fun a b w he => by
  simpa using insFirst_of_B [] s h a b w he

/-- A small throttle: limit `L`, every time `0`, no failed count. -/
def small (L : Nat) : Cfg := ⟨L, 0, fun _ => 0, fun _ => 0, fun _ => false⟩

/-- Witness: an interleaving where two counts overlap reaches the limit `2` exactly, and the third is refused. -/
theorem interleaved_reaches_L :
    let s := [Step.ins 0, .ins 1, .cnt 1, .cnt 0, .ins 2, .cnt 2]
    s.Nodup ∧ InsFirst s ∧ run (small 2) [] s = [1, 0] :=
  ⟨by decide, insFirst_of_check _ (by decide), by decide⟩

/-- Witness: when every insert commits before any count, every count sees all of them: limit 5, six attempts, none
admitted (the prototype's 64 attempts, limit 5, admitted 0, in small). -/
theorem all_inserts_first_admits_none :
    let s := (List.range 6).map Step.ins ++ (List.range 6).map Step.cnt
    s.Nodup ∧ InsFirst s ∧ run (small 5) [] s = [] :=
  ⟨by decide, insFirst_of_check _ (by decide), by decide⟩

/-- Witness: eight sequential attempts, limit 5, grant five (the prototype's numbers). -/
theorem sequential_eight_admit_five : (run (small 5) [] (seq 8)).length = 5 := by
  rw [throttle_sequential_min (small 5) 8 0 (fun _ => rfl) (fun _ _ => le_refl _) (fun _ _ => le_refl _)]
  rfl

/-- Control: the count BEFORE the insert commits (check, then insert). Every count sees nothing, so three attempts
pass a limit of one. Only `InsFirst` fails. -/
theorem check_then_insert_admits_all :
    let s := [Step.cnt 0, .cnt 1, .cnt 2, .ins 0, .ins 1, .ins 2]
    s.Nodup ∧ ¬ InsFirst s ∧ (run (small 1) [] s).length = 3 :=
  ⟨by decide, fun h => by simpa using h [] _ 0 rfl, by decide⟩

/-- Control: the verification runs before the attempt's row commits, and the row is rolled back with it: no insert
ever commits, every count sees nothing, three attempts pass a limit of one. -/
theorem uncommitted_insert_admits_all :
    let s := [Step.cnt 0, .cnt 1, .cnt 2]
    s.Nodup ∧ ¬ InsFirst s ∧ (run (small 1) [] s).length = 3 :=
  ⟨by decide, fun h => by simpa using h [] _ 0 rfl, by decide⟩

/-- A throttle whose every count fails. -/
def failing : Cfg := ⟨1, 0, fun _ => 0, fun _ => 0, fun _ => true⟩

/-- The fail-open verdict: a failed count is read as zero rows. -/
def grantsOpen (c : Cfg) (w : Worker) (rows : List Row) : Bool := c.fails w || decide (seen c w rows ≤ c.limit)

/-- Control: fail open. On a schedule that meets every hypothesis of the law, with every count failing, the design
admits none and the fail-open verdict admits all three past a limit of one. -/
theorem fail_open_admits_all :
    let s := [Step.ins 0, .ins 1, .ins 2, .cnt 0, .cnt 1, .cnt 2]
    s.Nodup ∧ InsFirst s ∧ run failing [] s = [] ∧
      (runWith failing.atTime (grantsOpen failing) [] s).length = 3 :=
  ⟨by decide, insFirst_of_check _ (by decide), by decide, by decide⟩

/-- The strict verdict: the count sees a row iff `now - window < at`. -/
def grantsStrict (c : Cfg) (w : Worker) (rows : List Row) : Bool :=
  !c.fails w && decide ((rows.filter fun r => decide (c.now w < r.2 + c.window)).length ≤ c.limit)

/-- A throttle with limit 1, window 10; worker 0 inserts and counts at 0, worker 1 at 10. -/
def edges : Cfg := ⟨1, 10, fun w => 10 * w, fun w => 10 * w, fun _ => false⟩

/-- Control: the strict count `at > now() - window` against the law's closed window `[0, 10]`: the design grants one
of two attempts at the window's two ends, the strict count grants both past `L = 1`. -/
theorem strict_window_grants_two :
    let s := [Step.ins 0, .cnt 0, .ins 1, .cnt 1]
    s.Nodup ∧ InsFirst s ∧ (run edges [] s).length = 1 ∧
      (runWith edges.atTime (grantsStrict edges) [] s).length = 2 :=
  ⟨by decide, insFirst_of_check _ (by decide), by decide, by decide⟩

/-- The unanchored verdict: the count has no lower bound of time and sees every stored row. -/
def grantsAll (c : Cfg) (w : Worker) (rows : List Row) : Bool := !c.fails w && decide (rows.length ≤ c.limit)

/-- The unanchored count is never a leak: it sees at least what the window sees, so it admits only what the design
admits. -/
theorem unanchored_never_more (c : Cfg) (w : Worker) (rows : List Row) (h : grantsAll c w rows = true) :
    grants c w rows = true := by
  simp only [grantsAll, grants, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨h.1, le_trans (List.length_filter_le _ _) h.2⟩

/-- A throttle with limit 1, window 10, every count at time 100. -/
def late : Cfg := ⟨1, 10, fun _ => 100, fun _ => 100, fun _ => false⟩

/-- Control: two rows of time 0, far older than the window, are still counted by the unanchored count: a new attempt
at time 100 is refused, though the design admits it (availability, not a leak). -/
theorem unanchored_refuses_forever :
    run late [(7, 0), (8, 0)] [.ins 0, .cnt 0] = [0] ∧
      runWith late.atTime (grantsAll late) [(7, 0), (8, 0)] [.ins 0, .cnt 0] = [] :=
  ⟨by decide, by decide⟩

/-! ## The keys of an attempt: no stranger locks a victim out -/

/-- The path of a login: a password, or an email OTP. -/
inductive Path where
  | password
  | otp
  deriving DecidableEq

/-- An attempt: its email, its source address key (IPv4 /32 or IPv6 /64, derived outside the model), its path. -/
structure Attempt where
  email : Nat
  addr : Nat
  path : Path

/-- A throttle key: the pair (email, address), the address, or the account (email). -/
inductive Key where
  | pair (e a : Nat)
  | addr (a : Nat)
  | acct (e : Nat)
  deriving DecidableEq

/-- The keys an attempt counts on: the account key on the password path only. -/
def keys (x : Attempt) : List Key :=
  match x.path with
  | .password => [.pair x.email x.addr, .addr x.addr, .acct x.email]
  | .otp => [.pair x.email x.addr, .addr x.addr]

/-- A stored row of the multi-key store: its key and its time. -/
abbrev KRow := Key × Nat

/-- The rows an attempt at time `t` inserts: one per key. -/
def rowsOf (x : Attempt) (t : Nat) : List KRow := (keys x).map fun k => (k, t)

/-- The rows of a list of attempts with their times. -/
def rowsOfAll (atk : List (Attempt × Nat)) : List KRow := atk.flatMap fun y => rowsOf y.1 y.2

/-- The limit and window of each key (pair 5 per 15 min, address 50 per 15 min, account 100 per hour). -/
structure Limits where
  limit : Key → Nat
  window : Key → Nat

/-- The rows of key `k` a count at `now` sees in the key's window. -/
def countKey (lim : Limits) (k : Key) (now : Nat) (rows : List KRow) : Nat :=
  (rows.filter fun r => decide (r.1 = k) && decide (now ≤ r.2 + lim.window k)).length

/-- The verdict of attempt `x` counted at `now` on the store `rows`: every key of `x` admits it. -/
def passes (lim : Limits) (now : Nat) (rows : List KRow) (x : Attempt) : Bool :=
  (keys x).all fun k => decide (countKey lim k now rows ≤ lim.limit k)

/-- Rows of other keys change no verdict: a victim's verdict reads only the rows of its own keys. -/
theorem passes_ignores_other_keys (lim : Limits) (now : Nat) (rows extra : List KRow) (v : Attempt)
    (h : ∀ k ∈ keys v, ∀ r ∈ extra, r.1 ≠ k) : passes lim now (extra ++ rows) v = passes lim now rows v := by
  have hc : ∀ k ∈ keys v, countKey lim k now (extra ++ rows) = countKey lim k now rows := by
    intro k hk
    have : countKey lim k now extra = 0 := by
      unfold countKey
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr; simp [h k hk r hr]
    simp only [countKey, List.filter_append, List.length_append] at this ⊢
    omega
  unfold passes; apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun H k hk => by rw [← hc k hk]; exact H k hk, fun H k hk => by rw [hc k hk]; exact H k hk⟩

/-- Two attempts from different source keys share a key only if it is the account key of their common email, and
both are password attempts. -/
theorem same_key_is_acct (v y : Attempt) (k : Key) (hk : k ∈ keys v) (k' : Key) (hk' : k' ∈ keys y)
    (hsrc : y.addr ≠ v.addr) (he : k' = k) :
    k = .acct v.email ∧ y.path = .password ∧ y.email = v.email ∧ v.path = .password := by
  obtain ⟨e, a, p⟩ := v
  obtain ⟨e', a', p'⟩ := y
  subst he
  cases p <;> cases p' <;>
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk hk' <;>
    rcases hk' with rfl | rfl | rfl <;> simp_all

/-- A transaction: the items it reads (rows and predicate ranges), writes (inserted or changed rows, and the ranges
they fall in), and updates in place (UPDATE, DELETE, an upsert on an existing row); `id` tells two transactions apart. -/
structure Tx where
  id : Nat
  reads : List Nat
  writes : List Nat
  updates : List Nat

/-- A read-write antidependency from `t` to `u`: `t` reads an item that `u` writes. -/
def RW (t u : Tx) : Prop := t.id ≠ u.id ∧ ∃ x ∈ t.reads, x ∈ u.writes

/-- PostgreSQL's SERIALIZABLE may abort one of `txs` (40001) only if two of them update one row, or one of them is a
pivot: it writes what another reads and reads what another writes. -/
def MayAbort (txs : List Tx) : Prop :=
  (∃ t ∈ txs, ∃ u ∈ txs, t.id ≠ u.id ∧ ∃ x ∈ t.updates, x ∈ u.updates) ∨
    ∃ t1 ∈ txs, ∃ t2 ∈ txs, ∃ t3 ∈ txs, RW t1 t2 ∧ RW t2 t3

/-- **No stranger contention on a correct login** (not "no lockout": the account key is a stranger-spendable 429 of
the password path, `acct_delays_passwords_only`). (1) Attempts from another source key never change the verdict of the
victim's email-OTP login. (2) They change the verdict of the victim's password login only by being password attempts
on the victim's email (the account key, a delay of passwords only). (3) The victim's successful login `v`, run beside
any other transactions of the design (blind inserts that write and read nothing, counts and failed verifications that
only read), meets no abort condition of `MayAbort` (a definition), if it reads nothing they write. -/
theorem no_stranger_contention_on_a_correct_login (lim : Limits) (now : Nat) (rows : List KRow) (v : Attempt)
    (atk : List (Attempt × Nat)) (hsrc : ∀ y ∈ atk, y.1.addr ≠ v.addr)
    (sv : Tx) (others : List Tx)
    (hothers : ∀ t ∈ others, (t.reads = [] ∨ t.writes = []) ∧ t.updates = [])
    (hsv : ∀ t ∈ others, ∀ x ∈ sv.reads, x ∉ t.writes) :
    (v.path = .otp → passes lim now (rowsOfAll atk ++ rows) v = passes lim now rows v) ∧
    ((∀ y ∈ atk, y.1.path = .password → y.1.email ≠ v.email) →
      passes lim now (rowsOfAll atk ++ rows) v = passes lim now rows v) ∧
    ¬ MayAbort (sv :: others) := by
  refine ⟨fun hp => ?_, fun hacct => ?_, ?_⟩ <;> try apply passes_ignores_other_keys
  all_goals try
    intro k hk r hr
    obtain ⟨⟨y, t⟩, hy, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hr
    intro he
    obtain ⟨rfl, hp', hpe, hpv⟩ := same_key_is_acct v y k hk k' hk' (hsrc _ hy) he
  · rw [hp] at hpv; cases hpv
  · exact hacct _ hy hp' hpe
  · rintro (⟨t, ht, u, hu, hid, x, hx, hx'⟩ | ⟨t1, -, t2, ht2, t3, ht3, ⟨-, x, hx, hx'⟩, ⟨hid, y, hy, hy'⟩⟩)
    · rcases List.mem_cons.1 ht with rfl | ht
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hid rfl
        · simp [(hothers u hu).2] at hx'
      · simp [(hothers t ht).2] at hx
    · rcases List.mem_cons.1 ht2 with rfl | ht2
      · rcases List.mem_cons.1 ht3 with rfl | ht3
        · exact hid rfl
        · exact hsv t3 ht3 y hy hy'
      · rcases (hothers t2 ht2).1 with h | h
        · simp [h] at hy
        · simp [h] at hx'

/-- Witness of (1) and (2): a stranger from address 1 spends the account budget (limit 1) of email 0 with two
password attempts. The victim at address 0 alone would pass; with them, its password attempt is refused and its OTP
attempt still passes. -/
theorem acct_delays_passwords_only :
    let lim : Limits := ⟨fun _ => 1, fun _ => 10⟩
    let atk := rowsOf ⟨0, 1, .password⟩ 0 ++ rowsOf ⟨0, 1, .password⟩ 0
    passes lim 0 (rowsOf ⟨0, 0, .password⟩ 0) ⟨0, 0, .password⟩ = true ∧
    passes lim 0 (atk ++ rowsOf ⟨0, 0, .password⟩ 0) ⟨0, 0, .password⟩ = false ∧
    passes lim 0 (atk ++ rowsOf ⟨0, 0, .otp⟩ 0) ⟨0, 0, .otp⟩ = true := by
  decide

/-- Witness of (3): the design's transactions on one key: two blind inserts, two counts, a failed verification that
reads the password row (item 7), and a success that rehashes it and reads nothing they write. None may abort. -/
theorem design_txs_never_abort :
    ¬ MayAbort [⟨0, [7], [7], [7]⟩, ⟨1, [], [5, 11], []⟩, ⟨2, [], [5, 12], []⟩, ⟨3, [5], [], []⟩,
      ⟨4, [5], [], []⟩, ⟨5, [7], [], []⟩] := by
  have := (no_stranger_contention_on_a_correct_login ⟨fun _ => 0, fun _ => 0⟩ 0 [] ⟨0, 0, .otp⟩ [] (by simp)
    ⟨0, [7], [7], [7]⟩ [⟨1, [], [5, 11], []⟩, ⟨2, [], [5, 12], []⟩, ⟨3, [5], [], []⟩, ⟨4, [5], [], []⟩,
      ⟨5, [7], [], []⟩] (by simp) (by simp)).2.2
  exact this

/-- Control: a success that resets a shared counter (item 0) that every failure reads and upserts: the victim's
transaction updates the row the attackers update, and is a pivot between two of them. -/
theorem reset_counter_contends :
    MayAbort [⟨0, [0], [0], [0]⟩, ⟨1, [0], [0], [0]⟩, ⟨2, [0], [0], [0]⟩] ∧
      RW ⟨1, [0], [0], [0]⟩ ⟨0, [0], [0], [0]⟩ ∧ RW ⟨0, [0], [0], [0]⟩ ⟨2, [0], [0], [0]⟩ := by
  refine ⟨Or.inl ⟨⟨0, [0], [0], [0]⟩, by simp, ⟨1, [0], [0], [0]⟩, by simp, by simp, 0, by simp, by simp⟩,
    ⟨by simp, 0, by simp, by simp⟩, ⟨by simp, 0, by simp, by simp⟩⟩

/-- Control: a success transaction that reads the throttle range (item 5) and rehashes the password row (item 7),
beside a failed verification that reads item 7 and an insert that writes item 5, is a pivot: the hypothesis that the
success reads nothing the others write is needed. -/
theorem success_reads_throttle_and_rehashes_contends :
    MayAbort [⟨0, [5, 7], [7], [7]⟩, ⟨5, [7], [], []⟩, ⟨1, [], [5, 11], []⟩] :=
  Or.inr ⟨⟨5, [7], [], []⟩, by simp, ⟨0, [5, 7], [7], [7]⟩, by simp, ⟨1, [], [5, 11], []⟩, by simp,
    ⟨by simp, 7, by simp, by simp⟩, ⟨by simp, 5, by simp, by simp⟩⟩

/-! ## Email OTP: guesses bounded by sends -/

/-- Play OTP guesses: `sends` lists the email of each challenge (its index is its id); each guess names a challenge.
A guess is judged iff the challenge exists and has judged fewer than 3 guesses (the single `UPDATE ... attempts < 3`).
A later send changes nothing for an earlier challenge. The output lists the judged challenges, in order. -/
def judge (sends : List Nat) : List Nat → List Nat → List Nat
  | j, [] => j
  | j, i :: g => judge sends (if i < sends.length ∧ j.count i < 3 then j ++ [i] else j) g

/-- The challenges sent to email `e`. -/
def chalsOf (sends : List Nat) (e : Nat) : List Nat :=
  (List.range sends.length).filter fun i => sends[i]? = some e

theorem judge_inv (sends : List Nat) : ∀ (g j : List Nat), (∀ i ∈ j, i < sends.length) → (∀ i, j.count i ≤ 3) →
    (∀ i ∈ judge sends j g, i < sends.length) ∧ ∀ i, (judge sends j g).count i ≤ 3
  | [], j, h1, h2 => ⟨h1, h2⟩
  | i :: g, j, h1, h2 => by
      simp only [judge]
      split
      · rename_i h
        refine judge_inv sends g _ ?_ ?_
        · intro x hx; rcases List.mem_append.1 hx with hx | hx
          · exact h1 x hx
          · simp at hx; omega
        · intro x; rw [List.count_append]
          by_cases hx : x = i
          · subst hx; simp; omega
          · have := h2 x
            have h0 : List.count x [i] = 0 := List.count_eq_zero.2 (by simp [hx])
            omega
      · exact judge_inv sends g j h1 h2

/-- A list whose members are among the `Nodup` list `t`, each at most 3 times, is at most 3 times as long as `t`. -/
theorem length_le_three_mul : ∀ (t j : List Nat), t.Nodup → (∀ i ∈ j, i ∈ t) → (∀ i, j.count i ≤ 3) →
    j.length ≤ 3 * t.length
  | [], j, _, h1, _ => by
      cases j with
      | nil => simp
      | cons x _ => exact absurd (h1 x List.mem_cons_self) (by simp)
  | x :: t, j, hn, h1, h2 => by
      have hsplit := List.length_eq_countP_add_countP (fun i => decide (i = x)) (l := j)
      have hc : j.countP (fun i => decide (i = x)) = j.count x := by
        rw [List.count_eq_countP]; congr
      have hrest := length_le_three_mul t (j.filter fun i => !decide (i = x)) (List.nodup_cons.1 hn).2
        (by
          intro i hi
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hi
          rcases List.mem_cons.1 (h1 i hi.1) with h | h
          · exact absurd h hi.2
          · exact h)
        (fun i => le_trans (List.Sublist.count_le _ List.filter_sublist) (h2 i))
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
      rw [List.countP_eq_length_filter] at hc
      have := h2 x
      simp only [List.length_cons]
      have hf : (j.filter fun i => !decide (i = x)).length = (j.filter fun a => decide ¬decide (a = x) = true).length := by
        congr 1
      omega

/-- **Guesses on one email are at most 3 per challenge sent to it.** For any sends and any guesses, the judged
guesses on challenges of email `e` are at most 3 times the challenges sent to `e`. -/
theorem otp_guesses_bounded_by_sends (sends g : List Nat) (e : Nat) :
    ((judge sends [] g).filter fun i => sends[i]? = some e).length ≤ 3 * (chalsOf sends e).length := by
  obtain ⟨h1, h2⟩ := judge_inv sends g [] (by simp) (by simp)
  apply length_le_three_mul
  · exact (List.nodup_range).filter _
  · intro i hi
    simp only [List.mem_filter] at hi
    simp only [chalsOf, List.mem_filter, List.mem_range]
    exact ⟨h1 i hi.1, hi.2⟩
  · exact fun i => le_trans (List.Sublist.count_le _ List.filter_sublist) (h2 i)

/-- Witness: two challenges to email 0; four guesses on the first and two on the second judge 3 + 2; and a guess on
the first challenge, made after the second send, is still judged (a later send keeps the earlier code). -/
theorem later_send_keeps_earlier_code :
    judge [0, 0] [] [0, 0, 1, 0, 0, 1] = [0, 0, 1, 0, 1] := by decide

end Z0laws.Throttle

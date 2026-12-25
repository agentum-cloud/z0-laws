import Mathlib.Tactic
import Z0laws.Decisions
import Z0laws.ScopeRefusal

/-!
# StepUp: a refusal the same table would lift for a stronger login answers 401 with the challenge (plan-set §F, L3)

Source: hub `tools/briefs/plan-set.md` §F items 3, 4, 8 and "Lean" L3; round table 58 (`docs/round-table-58/synthesis.md`
"Làm" 3, 4, 8). RFC 9470 §3 (the `insufficient_user_authentication` challenge, `acr_values`, `max_age`).

Model. A permission table (`Cond3.judge`) decides a record into which the request is bound (as in `Decisions`: Bind
makes `$request.amr`, `$request.auth_age` literals, so reading them as fields of the record decided is the same
judgment). `P : Facts F` names the two request fields: `amr` (a set field: `pwd otp mfa` coded 1 2 3) and `age`
(`auth_age`, seconds). `judge` gives `none` (no result, the code `undetermined`), a value other than `allow` (the code
`forbidden`), or `allow`. On `forbidden`, for a principal whose `amr` is a non-empty set (a person's login, direct or
through a consent: `personal`), core asks the same table again, with the principal changed one fact at a time, in this
order: amr `pwd otp mfa` (`up P true false`), age 0 (`up P false true`), both (`up P true true`) (`reask`). The first
that allows is the challenge (`acr_values` the multi-factor URI when `acr`, `max_age=0` when `maxAge`); none: the plain
403. `answer` is the request's outcome. Reads: `q` names the request fields (amr and age among them); a table that names
only request fields (`reqOnly`, `Decisions.tableIn`) is asked once before the row is looked up (list and get answer its
outcome); any other table is a filter (`get`, `list`). A write is asked on a record the actor can get (`write`).

Laws.
- `challenge_iff_lift`: a challenge is sent iff the table refuses as `forbidden`, the principal has a login amr, and the
  table allows one of the stepped-up principals; the challenge names the first that allows. `undetermined` never
  challenges (`undetermined_never_challenges`).
- `reask_pure`: the re-ask is a refusal: with its challenge read as a 403 the outcome is the plain judgment's, and the
  state after the request is the state the plain judgment leaves.
- `challenge_lifts`: a new login meeting the challenge, nothing else changed, is allowed (no loop).
- `challenge_where_row_shows`: on a list or a get a challenge comes only from a request-only table, and then every id,
  an absent one included, answers the same challenge (the `ScopeRefusal.get_refusal_uniform` shape); a table naming a
  record field never challenges a list or a get, and a hidden record answers as an absent one; a write's challenge
  comes only on a record the actor can get. `reqOnly_uniform`: the request-only answer is each record's own answer.
- `no_amr_no_challenge`: a principal whose amr is NULL (a key, an outside issuer's token) or empty
  (`client_credentials`) never gets a challenge.
Non-vacuity: `stepup_story`, `reads_story`. Controls: `undetermined_reask_breaks`, `lifted_effect_breaks`,
`stored_output_breaks`, `stepup_unhidden_breaks`, `key_reask_breaks`.

What it does NOT say: the header's text, the URI, the problem body; how a client meets a challenge (MCP clients: M0);
that a real new login also resets the age: `challenge_lifts` is for the stepped-up principal exactly (amr `pwd otp mfa`,
the old age when the challenge has no `max_age`); a table whose rows refuse a fresh login (`deny age lt 60`) may refuse
the new login, then the answer is the plain 403 or a different challenge, never asserted here; that a met challenge
lifts the whole request: `challenge_lifts` is per table, and a write's challenge (`write`) lifts the write table only,
while the stepped-up principal must also pass the read table's get on the record, unproved (a read table that is not
monotone in amr and age, `deny auth_age lt 60`, turns the met challenge into a 404); the amr a TOTP login
produces (`Mfa.lean`); `_controls` (item 8's buttons); batches and MCP.

The world the Go must make true: the re-ask reads the same snapshot as the first ask, in the same transaction, and
writes nothing (no outbox row, no audit row, no counter); the stepped-up amr is exactly `pwd otp mfa` and a TOTP login
gives exactly that set (`joinedAMR`); the re-ask runs only on the code `forbidden` (never `undetermined`, never a Hook's
or a guard's refusal), only for a token whose amr is a non-empty list; the binder gives amr NULL for a key and for a
token of an issuer z0 does not trust, the empty set for `client_credentials`; the table has no `require` or
`acr_values` output (rejected at save); a table is "request-only" (401 on list and get) only when it names no field of
the record (else it is a filter: list drops, get 404s, no challenge); a write on a record the actor cannot get answers
the absent id's 404 before the write table is asked.
-/

namespace Z0laws.StepUp

open Z0laws.Cond3 Z0laws.Decisions

variable {F R : Type} [DecidableEq F]

/-! ## The re-ask -/

/-- The amr values: `pwd`, `otp`, `mfa`. -/
def pwd : ℚ := 1
def otp : ℚ := 2
def mfa : ℚ := 3

/-- The stepped-up amr, what a TOTP login gives. -/
def stepped : List ℚ := [pwd, otp, mfa]

/-- The two request fields the re-ask changes. -/
structure Facts (F : Type) where
  amr : F
  age : F

/-- The principal with amr `pwd otp mfa`. -/
def withMfa (P : Facts F) (r : Rec F) : Rec F := ⟨r.v, fun f => if f = P.amr then some stepped else r.s f⟩

/-- The principal with age 0. -/
def fresh (P : Facts F) (r : Rec F) : Rec F := ⟨fun f => if f = P.age then some 0 else r.v f, r.s⟩

/-- The stepped-up principal: `acr` gives amr `pwd otp mfa`, `maxAge` age 0. -/
def up (P : Facts F) (acr maxAge : Bool) (r : Rec F) : Rec F :=
  (if maxAge then fresh P else id) ((if acr then withMfa P else id) r)

/-- A login's principal: its amr is a non-empty set (not a key's NULL, not `client_credentials`' empty set). -/
def personal (P : Facts F) (r : Rec F) : Bool :=
  match r.s P.amr with
  | some (_ :: _) => true
  | _ => false

/-- The table allows. -/
def admitsB (t : Table F R) (db : DB F R) (r : Rec F) : Bool := decide ((judge t db r).map Prod.fst = some allow)

/-- A request's outcome: allowed, `undetermined`, a plain `forbidden`, or a 401 challenge. -/
inductive Out | allowed | undetermined | forbidden | challenge (acr maxAge : Bool)
  deriving DecidableEq

/-- The order of the re-ask. -/
def tries : List (Bool × Bool) := [(true, false), (false, true), (true, true)]

/-- The re-ask: the first stepped-up principal the same table allows names the challenge. -/
def reask (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) : Out :=
  if admitsB t db (up P true false r) then .challenge true false
  else if admitsB t db (up P false true r) then .challenge false true
  else if admitsB t db (up P true true r) then .challenge true true
  else .forbidden

/-- The answer of core's judge with the re-ask. -/
def answer (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) : Out :=
  match judge t db r with
  | none => .undetermined
  | some (v, _) => if v = allow then .allowed else if personal P r then reask P t db r else .forbidden

lemma reask_challenge {P : Facts F} {t : Table F R} {db : DB F R} {r : Rec F} {a m : Bool}
    (h : reask P t db r = .challenge a m) :
    (a, m) ∈ tries ∧ admitsB t db (up P a m r) = true ∧
      ∀ am ∈ tries.take (tries.idxOf (a, m)), admitsB t db (up P am.1 am.2 r) = false := by
  unfold reask at h
  split_ifs at h with h1 h2 h3 <;> cases h <;> simp_all [tries]

lemma reask_not_forbidden_iff {P : Facts F} {t : Table F R} {db : DB F R} {r : Rec F} :
    (∃ a m, reask P t db r = .challenge a m) ↔ ∃ am ∈ tries, admitsB t db (up P am.1 am.2 r) = true := by
  unfold reask
  split_ifs with h1 h2 h3 <;> simp_all [tries]

lemma answer_of_admits {P : Facts F} {t : Table F R} {db : DB F R} {r : Rec F} (h : admitsB t db r = true) :
    answer P t db r = .allowed := by
  unfold admitsB at h; unfold answer
  rcases hj : judge t db r with _ | ⟨v, fs⟩ <;> simp_all

/-! ## Laws of the re-ask -/

/-- Rule (plan-set L3): "a 401 challenge is sent iff the table refuses as `forbidden` and allows the stepped-up
principal; `undetermined` never challenges". The principal is a login's (`personal`); the challenge names the first
stepped-up principal of `tries` the table allows, and none before it allows. -/
theorem challenge_iff_lift (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) :
    ((∃ a m, answer P t db r = .challenge a m) ↔
      (∃ v fs, judge t db r = some (v, fs) ∧ v ≠ allow) ∧ personal P r = true ∧
        ∃ am ∈ tries, admitsB t db (up P am.1 am.2 r) = true) ∧
    ∀ a m, answer P t db r = .challenge a m →
      admitsB t db (up P a m r) = true ∧
        ∀ am ∈ tries.take (tries.idxOf (a, m)), admitsB t db (up P am.1 am.2 r) = false := by
  refine ⟨?_, fun a m h => ?_⟩
  · unfold answer
    rcases hj : judge t db r with _ | ⟨v, fs⟩
    · simp
    · by_cases hv : v = allow
      · simp [hv]
      · by_cases hp : personal P r = true
        · simp only [hv, ite_false, hp, ite_true, ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]
          rw [reask_not_forbidden_iff]; simp [hv]
        · simp [hv, hp]
  · unfold answer at h
    rcases hj : judge t db r with _ | ⟨v, fs⟩ <;> simp only [hj] at h
    · cases h
    · split_ifs at h
      exact (reask_challenge h).2

/-- Rule (plan-set L3): "`undetermined` never challenges": no result answers `undetermined`, never a challenge. -/
theorem undetermined_never_challenges (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F)
    (h : judge t db r = none) : answer P t db r = .undetermined := by
  simp [answer, h]

/-- The answer without the re-ask. -/
def plain (j : Option (ℚ × List F)) : Out :=
  match j with
  | none => .undetermined
  | some (v, _) => if v = allow then .allowed else .forbidden

/-- A challenge read as the 403 it replaces. -/
def Out.strip : Out → Out
  | .challenge _ _ => .forbidden
  | o => o

/-- A write request: the outcome, and the store after it (the write `w` applies only when allowed). -/
def serve (P : Facts F) (t : Table F R) (w : DB F R → DB F R) (db : DB F R) (r : Rec F) : Out × DB F R :=
  let o := answer P t db r
  (o, if o = .allowed then w db else db)

/-- The same request judged without the re-ask. -/
def servePlain (t : Table F R) (w : DB F R → DB F R) (db : DB F R) (r : Rec F) : Out × DB F R :=
  let o := plain (judge t db r)
  (o, if o = .allowed then w db else db)

/-- Rule (plan-set L3): "the re-ask changes no state and never the effect". With its challenge read as the 403 it
replaces, the outcome is the plain judgment's, and the store after the request is the one the plain judgment leaves.
Not covered: that the Go re-ask writes nothing and reads the same snapshot (world list: the model's re-ask is a pure
function of the snapshot). -/
theorem reask_pure (P : Facts F) (t : Table F R) (w : DB F R → DB F R) (db : DB F R) (r : Rec F) :
    (serve P t w db r).1.strip = (servePlain t w db r).1 ∧ (serve P t w db r).2 = (servePlain t w db r).2 := by
  have key : (answer P t db r).strip = plain (judge t db r) := by
    unfold answer plain
    rcases judge t db r with _ | ⟨v, fs⟩
    · rfl
    · simp only
      split_ifs
      · rfl
      · unfold reask; split_ifs <;> rfl
      · rfl
  have hal : answer P t db r = .allowed ↔ plain (judge t db r) = .allowed := by
    rw [← key]; cases answer P t db r <;> simp [Out.strip]
  simp only [serve, servePlain, key, hal, true_and]

/-- Rule (plan-set L3): "a new login meeting the challenge, nothing else changed, is allowed: no loop". The new login
is the stepped-up principal the challenge names. -/
theorem challenge_lifts (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) (a m : Bool)
    (h : answer P t db r = .challenge a m) : answer P t db (up P a m r) = .allowed :=
  answer_of_admits ((challenge_iff_lift P t db r).2 a m h).1

/-- Rule (plan-set L3): "`no_amr_no_challenge` (keys, `client_credentials`, outside issuers)": an amr NULL (a key, a
token of an issuer z0 does not trust) or empty (`client_credentials`) never gets a challenge. -/
theorem no_amr_no_challenge (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F)
    (h : r.s P.amr = none ∨ r.s P.amr = some []) (a m : Bool) : answer P t db r ≠ .challenge a m := by
  intro hc
  have := ((challenge_iff_lift P t db r).1.1 ⟨a, m, hc⟩).2.1
  rcases h with h | h <;> simp [personal, h] at this

/-! ## Reads and writes -/

section Reads

variable (q : F → Bool)

/-- The table names only request fields: asked once, before the row is looked up. -/
def reqOnly (t : Table F R) : Bool := tableIn q (fun _ => true) t

/-- The record decided: the request fields from the principal `p`, the others from the stored record `x`. -/
def bindR (p x : Rec F) : Rec F := ⟨fun f => if q f then p.v f else x.v f, fun f => if q f then p.s f else x.s f⟩

/-- A read's answer: the record, the absent id's 404, or a refusal (403 or 401). -/
inductive RAns | ok | notFound | no (o : Out)
  deriving DecidableEq

/-- A list's answer: the ids of the rows, or a refusal. -/
inductive LAns | rows (ids : List ℕ) | no (o : Out)
  deriving DecidableEq

/-- `GET` of an id whose stored row is `x` (`none`: absent). -/
def get (P : Facts F) (t : Table F R) (db : DB F R) (p : Rec F) (x : Option (Rec F)) : RAns :=
  if reqOnly q t then
    match answer P t db (dropR q p) with
    | .allowed => if x.isSome then .ok else .notFound
    | o => .no o
  else match x with
    | some r => if admitsB t db (bindR q p r) then .ok else .notFound
    | none => .notFound

/-- A list of the rows `xs` (id, row). -/
def list (P : Facts F) (t : Table F R) (db : DB F R) (p : Rec F) (xs : List (ℕ × Rec F)) : LAns :=
  if reqOnly q t then
    match answer P t db (dropR q p) with
    | .allowed => .rows (xs.map Prod.fst)
    | o => .no o
  else .rows ((xs.filter fun x => admitsB t db (bindR q p x.2)).map Prod.fst)

/-- A write on the id whose stored row is `x`: asked only on a row the actor can get; else the absent id's 404. -/
def write (P : Facts F) (rt wt : Table F R) (db : DB F R) (p : Rec F) (x : Option (Rec F)) : RAns :=
  match get q P rt db p x, x with
  | .ok, some r => match answer P wt db (bindR q p r) with
    | .allowed => .ok
    | o => .no o
  | _, _ => .notFound

omit [DecidableEq F] in
lemma dropR_idem (r : Rec F) : dropR q (dropR q r) = dropR q r := by
  cases r; simp only [dropR, Rec.mk.injEq]; constructor <;> funext f <;> split_ifs <;> rfl

omit [DecidableEq F] in
lemma dropR_bindR (p x : Rec F) : dropR q (bindR q p x) = dropR q p := by
  simp only [dropR, bindR, Rec.mk.injEq]; constructor <;> funext f <;> split_ifs <;> rfl

lemma dropR_up (P : Facts F) (hA : q P.amr = true) (hG : q P.age = true) (a m : Bool) (r : Rec F) :
    dropR q (up P a m (dropR q r)) = dropR q (up P a m r) := by
  cases a <;> cases m <;>
    simp only [up, withMfa, fresh, dropR, Rec.mk.injEq, id, ite_true, ite_false] <;>
    refine ⟨?_, ?_⟩ <;> funext f <;> by_cases hq : q f <;> by_cases hA' : f = P.amr <;> by_cases hG' : f = P.age <;>
    simp_all

omit [DecidableEq F] in
lemma judge_req {t : Table F R} (ht : reqOnly q t = true) (db : DB F R) (r : Rec F) :
    judge t db r = judge t db (dropR q r) := by
  have h1 := start_after_drop q (fun _ => true) db t r
  have h2 := start_after_drop q (fun _ => true) db t (dropR q r)
  simp only [reqOnly] at ht
  simp only [startJudge, ht, ite_true, dropR_idem] at h1 h2
  rw [← h1, h2]

omit [DecidableEq F] in
lemma personal_drop (P : Facts F) (hA : q P.amr = true) (r : Rec F) : personal P (dropR q r) = personal P r := by
  simp [personal, dropR, hA]

/-- A request-only table answers each record as it answers the principal alone. -/
lemma answer_req (P : Facts F) (hA : q P.amr = true) (hG : q P.age = true) {t : Table F R}
    (ht : reqOnly q t = true) (db : DB F R) (r : Rec F) : answer P t db r = answer P t db (dropR q r) := by
  have hup : ∀ a m, admitsB t db (up P a m (dropR q r)) = admitsB t db (up P a m r) := fun a m => by
    unfold admitsB
    rw [judge_req q ht db (up P a m (dropR q r)), judge_req q ht db (up P a m r), dropR_up q P hA hG]
  unfold answer reask
  rw [← judge_req q ht db r, personal_drop q P hA, hup, hup, hup]

/-- **reqOnly_uniform.** Under a request-only table the list's answer is each row's own: allowed, the list has every
row; refused, every row's own answer is that refusal (the 401 or 403 hides no row the actor may read). -/
theorem reqOnly_uniform (P : Facts F) (hA : q P.amr = true) (hG : q P.age = true) {t : Table F R}
    (ht : reqOnly q t = true) (db : DB F R) (p x : Rec F) :
    answer P t db (bindR q p x) = answer P t db (dropR q p) := by
  rw [answer_req q P hA hG ht, dropR_bindR]

/-- Rule (plan-set L3): "a challenge appears only where a 403 with `row` appears: a record-conditioned row hides on
list and get, the `ScopeRefusal` shape". (1) A get's challenge comes only from a request-only table and every id, an
absent one included, answers the same; the challenge is then each row's own answer. (2) A list's challenge likewise.
(3) A table naming a record field never refuses a list or a get, and a hidden row answers as an absent id. (4) A write's
challenge comes only on a row the actor can get. -/
theorem challenge_where_row_shows (P : Facts F) (hA : q P.amr = true) (hG : q P.age = true)
    (rt wt : Table F R) (db : DB F R) (p : Rec F) (a m : Bool) :
    (∀ x, get q P rt db p x = .no (.challenge a m) →
      reqOnly q rt = true ∧ (∀ y, get q P rt db p y = .no (.challenge a m)) ∧
        ∀ r, answer P rt db (bindR q p r) = .challenge a m) ∧
    (∀ xs, list q P rt db p xs = .no (.challenge a m) →
      reqOnly q rt = true ∧ ∀ x ∈ xs, answer P rt db (bindR q p x.2) = .challenge a m) ∧
    (reqOnly q rt = false → (∀ x o, get q P rt db p x ≠ .no o) ∧ (∀ xs o, list q P rt db p xs ≠ .no o) ∧
      ∀ r, get q P rt db p (some r) ≠ .ok → get q P rt db p (some r) = get q P rt db p none) ∧
    (∀ x, write q P rt wt db p x = .no (.challenge a m) → get q P rt db p x = .ok) := by
  refine ⟨fun x h => ?_, fun xs h => ?_, fun hr => ⟨fun x o => ?_, fun xs o => ?_, fun r hn => ?_⟩, fun x h => ?_⟩
  · unfold get at h
    by_cases hr : reqOnly q rt = true
    · simp only [hr, ite_true] at h
      generalize ho : answer P rt db (dropR q p) = o at h
      have hc : o = .challenge a m := by cases o <;> (try split_ifs at h) <;> simp_all
      subst hc
      refine ⟨hr, fun y => by simp [get, hr, ho], fun r => by rw [reqOnly_uniform q P hA hG hr, ho]⟩
    · simp only [hr, Bool.false_eq_true, ite_false] at h
      cases x with
      | none => cases h
      | some r => simp only at h; split_ifs at h
  · unfold list at h
    by_cases hr : reqOnly q rt = true
    · simp only [hr, ite_true] at h
      generalize ho : answer P rt db (dropR q p) = o at h
      have hc : o = .challenge a m := by cases o <;> simp_all
      subst hc
      exact ⟨hr, fun x _ => by rw [reqOnly_uniform q P hA hG hr, ho]⟩
    · simp [hr] at h
  · unfold get; simp only [hr, Bool.false_eq_true, ite_false]
    split
    · split_ifs <;> simp
    · simp
  · unfold list; simp [hr]
  · unfold get at hn ⊢; simp only [hr, Bool.false_eq_true, ite_false] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all
  · unfold write at h
    split at h
    · rename_i hg; exact hg
    · cases h

end Reads

/-! ## Witnesses: a person `kind 1` with a password login an hour old; a key `kind 2`; a `client_credentials` client
`kind 3`; rows with an `amount` -/

inductive WF | amr | age | kind | amount
  deriving DecidableEq

def WP : Facts WF := ⟨.amr, .age⟩

/-- The request fields: all but `amount`. -/
def isReq (f : WF) : Bool := f != .amount

/-- A person, amr `pwd`, logged in an hour ago. -/
def alice : Rec WF := ⟨fun | .age => some 3600 | .kind => some 1 | _ => none, fun | .amr => some [pwd] | _ => none⟩

/-- A key: amr and age NULL. -/
def key : Rec WF := ⟨fun | .kind => some 2 | _ => none, fun _ => none⟩

/-- A `client_credentials` client: amr empty, age NULL. -/
def svc : Rec WF := ⟨fun | .kind => some 3 | _ => none, fun | .amr => some [] | _ => none⟩

/-- "Every person needs MFA": deny `kind eq person and amr lacks mfa`. -/
def mfaRow : Cond WF Unit := .all [.cmp .eq (.col .kind) (.lit 1), .lacks .amr (.lit mfa)]

/-- "A login of the last ten minutes": deny `auth_age eq null or auth_age gt 600`. -/
def recentRow : Cond WF Unit := .any [.isNull (.col .age), .cmp .lt (.lit 600) (.col .age)]

def mfaT : Table WF Unit := perm [] [(true, .all []), (false, mfaRow)]
def recentT : Table WF Unit := perm [] [(true, .all []), (false, recentRow)]
def bothT : Table WF Unit := perm [] [(true, .all []), (false, mfaRow), (false, recentRow)]

/-- A row of 1000 or more needs MFA: deny `amount ge 1000 and amr lacks mfa` (names a record field). -/
def bigT : Table WF Unit :=
  perm [] [(true, .all []), (false, .all [.cmp .le (.lit 1000) (.col .amount), .lacks .amr (.lit mfa)])]

def row (n : ℚ) : Rec WF := ⟨fun | .amount => some n | _ => none, fun _ => none⟩

def none_ : DB WF Unit := fun _ => []

/-- Non-vacuity: Alice is challenged for MFA by `mfaT`, for a fresh login by `recentT`, for both by `bothT`; the
stepped-up login is allowed each time; a key and a client pass `mfaT` (not persons) and get a plain 403 under
`recentT`. -/
theorem stepup_story :
    answer WP mfaT none_ alice = .challenge true false ∧ answer WP mfaT none_ (up WP true false alice) = .allowed ∧
    answer WP recentT none_ alice = .challenge false true ∧
    answer WP recentT none_ (up WP false true alice) = .allowed ∧
    answer WP bothT none_ alice = .challenge true true ∧ answer WP bothT none_ (up WP true true alice) = .allowed ∧
    answer WP mfaT none_ key = .allowed ∧ answer WP mfaT none_ svc = .allowed ∧
    answer WP recentT none_ key = .forbidden ∧ answer WP recentT none_ svc = .forbidden := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Non-vacuity of the reads: under `mfaT` (request-only) Alice's get of any id, absent included, and her list are the
MFA challenge; under `bigT` (a record field) her list drops the row of 5000, its get is the absent id's 404, and a
write under `mfaT` on the visible row of 5 is the challenge. -/
theorem reads_story :
    get isReq WP mfaT none_ alice (some (row 5)) = .no (.challenge true false) ∧
    get isReq WP mfaT none_ alice none = .no (.challenge true false) ∧
    list isReq WP mfaT none_ alice [(1, row 5), (2, row 5000)] = .no (.challenge true false) ∧
    list isReq WP bigT none_ alice [(1, row 5), (2, row 5000)] = .rows [1] ∧
    get isReq WP bigT none_ alice (some (row 5000)) = .notFound ∧
    write isReq WP bigT mfaT none_ alice (some (row 5)) = .no (.challenge true false) ∧
    write isReq WP bigT mfaT none_ alice (some (row 5000)) = .notFound ∧
    reqOnly isReq mfaT = true ∧ reqOnly isReq bigT = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Controls -/

/-- An engine that re-asks on `undetermined` too. -/
def answerU (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) : Out :=
  match judge t db r with
  | some (v, _) => if v = allow then .allowed else if personal P r then reask P t db r else .forbidden
  | none => if personal P r then reask P t db r else .undetermined

/-- "Logged in over ten minutes ago": deny `auth_age gt 600` (NULL when there is no age). -/
def oldT : Table WF Unit := perm [] [(true, .all []), (false, .cmp .lt (.lit 600) (.col .age))]

/-- Alice through a path that lost her age (NULL). -/
def aliceNoAge : Rec WF := ⟨fun | .kind => some 1 | _ => none, fun | .amr => some [pwd] | _ => none⟩

/-- **undetermined_reask_breaks.** Re-asking on `undetermined`: a row that cannot be computed (no age) is shown as a
`max_age=0` challenge; z0 answers `undetermined`. -/
theorem undetermined_reask_breaks :
    judge oldT none_ aliceNoAge = none ∧ answerU WP oldT none_ aliceNoAge = .challenge false true ∧
    answer WP oldT none_ aliceNoAge = .undetermined := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- An engine that lets a refusal the re-ask would lift through ("the person can do MFA"). -/
def serveLift (P : Facts F) (t : Table F R) (w : DB F R → DB F R) (db : DB F R) (r : Rec F) : Out × DB F R :=
  match answer P t db r with
  | .challenge _ _ => (.allowed, w db)
  | o => (o, if o = .allowed then w db else db)

/-- A write that adds one row. -/
def addRow (db : DB WF Unit) : DB WF Unit := fun u => row 7 :: db u

/-- **lifted_effect_breaks.** Taking the re-ask's answer as the effect: Alice's write under `mfaT` is done; z0's
outcome read as a 403 is the plain judgment's and the store is unchanged. -/
theorem lifted_effect_breaks :
    ((serveLift WP mfaT addRow none_ alice).2 ()).length = 1 ∧ (servePlain mfaT addRow none_ alice).1 = .forbidden ∧
    ((serve WP mfaT addRow none_ alice).2 ()).length = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- An engine whose challenge is a stored output of the table (`require`), written by the admin beside the rows. -/
def answerS (req : Bool × Bool) (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) : Out :=
  match judge t db r with
  | none => .undetermined
  | some (v, _) => if v = allow then .allowed else if personal P r then .challenge req.1 req.2 else .forbidden

/-- **stored_output_breaks.** A `require` output saying "MFA" beside `bothT`, whose rows also want a recent login:
Alice meets the challenge and gets the same challenge again (a loop); z0 asks for both and the new login is allowed. -/
theorem stored_output_breaks :
    answerS (true, false) WP bothT none_ alice = .challenge true false ∧
    answerS (true, false) WP bothT none_ (up WP true false alice) = .challenge true false ∧
    answer WP bothT none_ alice = .challenge true true ∧ answer WP bothT none_ (up WP true true alice) = .allowed := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- An engine that re-asks a record-conditioned table per row on a get. -/
def getU (q : F → Bool) (P : Facts F) (t : Table F R) (db : DB F R) (p : Rec F) (x : Option (Rec F)) : RAns :=
  match x with
  | some r => match answer P t db (bindR q p r) with
    | .allowed => .ok
    | .challenge a m => .no (.challenge a m)
    | _ => .notFound
  | none => .notFound

/-- **stepup_unhidden_breaks.** Challenging per row under `bigT`: the row of 5000 answers 401, an absent id 404, so
the challenge tells a hidden row from an absent one; z0 answers 404 for both. -/
theorem stepup_unhidden_breaks :
    getU isReq WP bigT none_ alice (some (row 5000)) = .no (.challenge true false) ∧
    getU isReq WP bigT none_ alice none = .notFound ∧
    get isReq WP bigT none_ alice (some (row 5000)) = get isReq WP bigT none_ alice none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- An engine that re-asks for every principal. -/
def answerAll (P : Facts F) (t : Table F R) (db : DB F R) (r : Rec F) : Out :=
  match judge t db r with
  | none => .undetermined
  | some (v, _) => if v = allow then .allowed else reask P t db r

/-- **key_reask_breaks.** Re-asking for a key: under `recentT` a key is told to log in again (`max_age=0`), which no
key can do; z0 answers the plain 403. -/
theorem key_reask_breaks :
    answerAll WP recentT none_ key = .challenge false true ∧ answer WP recentT none_ key = .forbidden := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end Z0laws.StepUp

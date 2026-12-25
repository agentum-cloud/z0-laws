import Mathlib.Tactic

/-!
# ResetFactors: a password reset by mail, over every second factor

The rule. Once an address is proved and a second factor is on, of any kind and any number, no run of requests by one
who holds the mailbox and none of those factors ends in a login or turns a factor off.

`Mfa.reset_keeps_factor` says it of the authenticator. A passkey is more than an authenticator: it also signs in alone.
So a reset has two things to do with it, and they pull apart. Ended by the reset, it is no second factor any more, and
the mailbox alone signs in (`ended_mailbox_passes`). Kept as it was, whoever had added one goes on signing in with it
after the reset that was to throw them out (`kept_thief_stays`), which one who had added an authenticator does not
(`kept_authenticator_thief_out`). The design keeps it as a SECOND factor: from a reset on, a passkey registered or last
used at or before the reset's mark signs nobody in alone; it answers the second step of a login, and that use, above
the mark, lets it sign in alone again. A change of the password by a signed-in person does the same with every passkey,
under the same mark, and keeps the login it was made from.

Model. One account; every request is on it (a request on another account writes nothing here:
`Passkey.asserts_own_user`). A `World` says what each actor (a number) holds, for the whole run: mailboxes, passwords
known, private keys of passkeys, authenticators (the secret or its unused recovery codes), and who may act as an
administrator. The account (`St`): the address and whether it is proved, the password, the authenticator that is on,
the passkeys, the live logins and the pending second steps with who holds each, and two marks:
`cca` (`credentials_changed_at`) and `frs` (`factors_reset_at`); `cutK` is the later. A passkey (`Pk`) has the instant
its credential was stored (`reg`, the credential row's `created_at`), the instant it lives from (`made`, the passkey
row's `created_at`) and its last accepted use (`used`, 0 for none); it is live when `made` is above `cutK`.
An event is one committed SERIALIZABLE transaction, in the serial order, with two instants that are ANY numbers: `at`
(the request's, a replica's clock) and `now` (the database's). So no law here needs a clock to be right or to agree
with another. A mark is stamped above both and above every instant of a row it judges (`stamp`).
The configuration `Cfg` is the form: what a reset of a proved address and a change of the password do with the passkeys
(`keep`), whether a passkey must be armed to sign in alone (`arm`), whether a reset asks a factor first (`ask`), and
whether the stamp reads the last uses (`floorUsed`), and whether a use in a second step arms a passkey again (`rearm`).
`design` is the form chosen; `ended`, `kept`, `asked`, `never` are the others.

Laws.
- `mailbox_alone`: from a state where the address is proved, a factor is on and the actor holds none of the factors and
  no login (`Safe`), over any run of the actor's requests mixed with any requests of others, as long as no other person
  turns the factor off or registers one the actor holds (`Fair`), the actor has no login and a factor is still on. The
  actor may know every password and hold every mailbox. It holds for every form that keeps the passkeys
  (`Cfg.keep = restamp`). `mailbox_alone_run` is the actor's own run, with the factors exactly as they were (`facs`).
- `off_needs_factor`: whatever turns the last factor off is an administrator's act or a login that used a factor.
- `thief_out`: from the reset (of a proved address or not), the proof of an address or a change of the password by
  another person, whoever held passkeys, an authenticator, the old password, logins and pending steps, but neither the
  mailbox nor the new password, has no login, over any run mixed with others' requests (`Quiet`).
- `alone_refused_after_reset` and `rearm`: after a reset no passkey signs in alone, for anybody; after its use in a
  second step above the mark it does.
- `reset_answers_second_step`: a reset with a factor on still changes the password, ends every login and answers the
  second step, not a login.
- `facs_change`, `change_answers`, `alone_refused_after_change`: a change of the password leaves the factors that are on
  exactly as they were; accepted, it leaves one login, the one it was made from, and no pending step, and no passkey
  signs in alone after it, the changer's own neither.
Controls: `ended_mailbox_passes`, `cut_without_restamp_passes`, `late_keeps_none`, `late_mailbox_passes`,
`kept_thief_stays`, `kept_authenticator_thief_out`, `asked_thief_stays`, `never_refuses_for_ever`,
`floor_without_use_rearms`, `factor_reset_leaves_password`; of a change: `change_ended_passes`,
`change_kept_thief_stays`, `change_floor_without_use_rearms`, `change_leaves_step_passes`. Witnesses: `safe_own0`,
`fair_both`, `fair_change`, `design_witness`, `admin_lets_back`, `owner_takes_back`, `change_witness`,
`thief_change_then_reset`.

The price, which no form avoids. A person who holds the mailbox and has lost every factor is, to the server, the same as
one who took the mailbox: `mailbox_alone` applied to that person says that no request of theirs gives a login. An
administrator's factor reset lets them back (`admin_lets_back`).

The login a change keeps is that of whoever made it, a thief's when the thief, signed in with a factor, makes the change;
the person's reset by mail then puts the thief out (`thief_out`, `thief_change_then_reset`). A login has one holder here,
so a token of the person's present login that somebody else copied is outside the law: a change keeps it, a reset ends it.

What it does NOT say. A passkey somebody else added stays a second factor after a reset and after a change: it signs
nobody in without the new password or the mailbox, and only its delete ends it. Keys, links and consents
(`Offboard.cut_is_set_delete`: a reset ends them all, the design changes nothing of it). The throttle, the lockout, the
methods a login states (`Mfa`), the freshness of a login that writes a credential and the last way in
(`Passkey.cred_write_check`): each refuses more than this model does. A login's forced enrolment, which exists only with
no factor on. The code a sign-up answered, which proves the address and keeps the password of the one who holds it; an
address proved so has the factors of that one. A login that allows an unproved address. A pending step begun from a live
login.

The world the implementation must make true.
1. The reset of a PROVED address and a change of the password, each in its one transaction, keep every live passkey:
   `made` is written above the new mark (`Keep.restamp`), and which are live is read against the mark of BEFORE, so the
   passkeys are written before the mark rises; read after it, none is live and none is kept (`late_keeps_none`). One dead
   before is not brought back. The copy of the factor set is on at the commit.
   The proof of an address and an administrator's factor reset go on deleting the passkeys.
2. The mark is above the request's instant, the cut it replaces, and `created_at` of the passkey row and of its
   credential and the last use of every passkey (`stamp`).
3. A passkey signs in alone only when its credential's `created_at` or its last use is above the cut, read in the
   transaction of the login; as a second step it needs neither. An accepted use writes the last use.
4. The login's transaction and that of the reset or the change both write the passkey's row, so one of two that race
   aborts and runs again.
5. A reset ends every pending step and every login before it answers its own. A change ends every pending step and every
   login but the one it was made from: a second step does not ask whether the passkey is armed, so one begun with the old
   password would end in a login (`change_leaves_step_passes`).
-/

namespace Z0laws.ResetFactors

/-- What each actor holds, for the whole run. -/
structure World where
  /-- The actor reads the mail of the address. -/
  mail : ℕ → ℕ → Bool
  knows : ℕ → ℕ → Bool
  /-- The private key of the passkey. -/
  key : ℕ → ℕ → Bool
  /-- The secret of the authenticator, or its unused recovery codes. -/
  code : ℕ → ℕ → Bool
  /-- The rows let the actor reset the factors and end the logins of this account. -/
  admin : ℕ → Bool

structure Pk where
  k : ℕ
  /-- When the credential was stored (never rewritten). -/
  reg : ℕ
  /-- What the passkey lives from. -/
  made : ℕ
  /-- The last accepted use, 0 for none. -/
  used : ℕ := 0
  deriving DecidableEq

/-- A live login: who holds it, and whether it used a factor. -/
structure Sess where
  who : ℕ
  mfa : Bool
  deriving DecidableEq

/-- A pending second step: who holds its challenge, and whether the first factor was the password. -/
structure Pend where
  who : ℕ
  pwd : Bool
  deriving DecidableEq

structure St where
  addr : ℕ
  /-- The address is proved. -/
  ver : Bool
  pw : Option ℕ
  totp : Option ℕ := none
  pks : List Pk := []
  sess : List Sess := []
  pend : List Pend := []
  /-- `credentials_changed_at`. -/
  cca : ℕ := 0
  /-- `factors_reset_at`. -/
  frs : ℕ := 0
  deriving DecidableEq

/-- What a reset of a proved address and a change of the password do with the passkeys: `ended` deletes them, `asIs`
leaves the rows below the new mark, `restamp` makes each one that was live before the mark live above it, `late` does so
after the mark has risen, for those it still finds live. -/
inductive Keep | ended | asIs | restamp | late
  deriving DecidableEq

structure Cfg where
  keep : Keep := .restamp
  arm : Bool := true
  /-- The last use counts for it. -/
  rearm : Bool := true
  ask : Bool := false
  floorUsed : Bool := true

/-- The form chosen: kept as second factors, armed again by a use in a second step. -/
def design : Cfg := {}
/-- A reset deletes the passkeys. -/
def ended : Cfg := { keep := .ended }
/-- A reset keeps the passkeys as they were. -/
def kept : Cfg := { arm := false }
/-- A reset asks a factor before it changes anything. -/
def asked : Cfg := { arm := false, ask := true }

/-- Kept, and never again a passkey that signs in alone. -/
def never : Cfg := { rearm := false }

def cutK (st : St) : ℕ := max st.cca st.frs
def live (st : St) (p : Pk) : Bool := decide (cutK st < p.made)
def factorOn (st : St) : Bool := st.totp.isSome || st.pks.any (live st)
/-- Stored or used above the cut: it may sign in alone. -/
def armed (c : Cfg) (st : St) (p : Pk) : Bool := decide (cutK st < max p.reg (if c.rearm then p.used else 0))
/-- The factors that are on: the authenticator, and the live passkeys by their credential. -/
def facs (st : St) : Option ℕ × List ℕ := (st.totp, (st.pks.filter (live st)).map Pk.k)

/-- The instant of a mark: above both clocks' readings that the rows hold, the cut it replaces and the request. -/
def stamp (c : Cfg) (st : St) (t : ℕ) : ℕ :=
  1 + max t (max (cutK st) (st.pks.foldr (fun p m => max m (max (max p.reg p.made) (if c.floorUsed then p.used else 0))) 0))

inductive Fac | totp | pk (k : ℕ)
  deriving DecidableEq

inductive Req
  /-- The password alone. -/
  | login (x : ℕ)
  /-- A reset with the mailed code and a new password; `f` is a factor sent with it (read by the form `ask` only). -/
  | reset (x : ℕ) (f : Option Fac)
  /-- The proof of an address by a mailed code. -/
  | verify
  | second (p : Pend) (f : Fac)
  /-- A passkey alone. -/
  | alone (k : ℕ)
  | addPk (s : Sess) (k : ℕ)
  | delPk (s : Sess) (k : ℕ)
  | enrol (s : Sess) (x : ℕ)
  | unenrol (s : Sess)
  | change (s : Sess) (x : ℕ)
  /-- A change of the address, the new one proved by its code. -/
  | move (s : Sess) (m : ℕ)
  | adminReset
  | endSessions

/-- One committed transaction: `at'` is the request's instant, `now` the database's. -/
structure Ev where
  who : ℕ
  at' : ℕ
  now : ℕ
  req : Req

/-- The actor answers the factor `f` of the account. -/
def holds (w : World) (st : St) (a : ℕ) : Fac → Bool
  | .totp => st.totp.any (w.code a)
  | .pk k => w.key a k && st.pks.any fun p => live st p && p.k == k

/-- An accepted use of a factor (the codes of an authenticator are `Mfa`'s). -/
def touch (st : St) (now : ℕ) : Fac → St
  | .totp => st
  | .pk k => { st with pks := st.pks.map fun p => if p.k = k then { p with used := now } else p }

/-- A first factor passed: a login, or the second step when a factor is on. -/
def issue (st : St) (a : ℕ) (pwd : Bool) : St :=
  if factorOn st then { st with pend := ⟨a, pwd⟩ :: st.pend } else { st with sess := ⟨a, false⟩ :: st.sess }

/-- The actor's own login, with a factor when one is on: what a write of a credential asks. -/
def own (st : St) (a : ℕ) (s : Sess) : Bool := decide (s ∈ st.sess) && s.who == a && (s.mfa || !factorOn st)

/-- The passkeys after the reset of a proved address or a change of the password, with the new mark `n`. -/
def keepPks (c : Cfg) (st : St) (n : ℕ) : List Pk :=
  match c.keep with
  | .ended => []
  | .asIs => st.pks
  | .restamp => (st.pks.filter (live st)).map fun p => { p with made := n + 1 }
  | .late => st.pks.map fun p => if n < p.made then { p with made := n + 1 } else p

/-- The first proof of an address: everything set before it ends. -/
def proof (c : Cfg) (st : St) (t : ℕ) (pw : Option ℕ) : St :=
  { st with ver := true, pw := pw, totp := none, pks := [], sess := [], pend := [], cca := stamp c st t }

/-- The reset of a proved address. A change of the password is the same with the changer's login kept (`step`). -/
def resetTo (c : Cfg) (st : St) (t x : ℕ) : St :=
  { st with pw := some x, pks := keepPks c st (stamp c st t), sess := [], pend := [], cca := stamp c st t }

def isPk : Fac → Bool | .pk _ => true | .totp => false

def step (w : World) (c : Cfg) (st : St) (e : Ev) : St :=
  let a := e.who
  match e.req with
  | .login x => if st.ver && st.pw == some x && w.knows a x then issue st a true else st
  | .reset x f =>
      if w.mail a st.addr && w.knows a x && (!c.ask || !st.ver || !factorOn st || f.any (holds w st a)) then
        if st.ver then issue (resetTo c st e.at' x) a false else issue (proof c st e.at' (some x)) a false
      else st
  | .verify => if w.mail a st.addr && !st.ver then issue (proof c st e.at' none) a false else st
  | .second p f =>
      if decide (p ∈ st.pend) && p.who == a && holds w st a f then
        { touch st e.now f with pend := st.pend.filter (· ≠ p), sess := ⟨a, p.pwd || isPk f⟩ :: st.sess }
      else st
  | .alone k =>
      if w.key a k && st.pks.any (fun p => live st p && p.k == k && (!c.arm || armed c st p)) then
        { touch st e.now (.pk k) with sess := ⟨a, true⟩ :: st.sess }
      else st
  | .addPk s k =>
      if own st a s && w.key a k && st.pks.all (fun p => p.k != k) && decide (cutK st < e.at') then
        { st with pks := { k := k, reg := e.now, made := e.at' } :: st.pks }
      else st
  | .delPk s k => if own st a s then { st with pks := st.pks.filter fun p => p.k != k } else st
  | .enrol s x => if own st a s && st.ver && st.totp.isNone && w.code a x then { st with totp := some x } else st
  | .unenrol s => if own st a s && st.totp.any (w.code a) then { st with totp := none } else st
  | .change s x =>
      if own st a s && w.knows a x then
        { resetTo c st e.at' x with sess := [s] }
      else st
  | .move s m => if decide (s ∈ st.sess) && s.who == a && w.mail a m then { st with addr := m, ver := true } else st
  | .adminReset =>
      if w.admin a then { st with totp := none, pks := [], sess := [], pend := [], frs := stamp c st e.at' } else st
  | .endSessions => if w.admin a then { st with sess := [], pend := [] } else st

def run (w : World) (c : Cfg) (st : St) (es : List Ev) : St := es.foldl (step w c) st

/-! ## The stamp and the passkeys through it -/

theorem le_fold (b : Bool) (l : List Pk) {p : Pk} (hp : p ∈ l) :
    max (max p.reg p.made) (if b then p.used else 0) ≤
      l.foldr (fun p m => max m (max (max p.reg p.made) (if b then p.used else 0))) 0 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | h
    · exact le_max_right _ _
    · exact (ih h).trans (le_max_left _ _)

theorem cut_lt_stamp (c : Cfg) (st : St) (t : ℕ) : cutK st < stamp c st t := by unfold stamp; omega

theorem row_lt_stamp {c : Cfg} (hc : c.floorUsed = true) (st : St) (t : ℕ) {p : Pk} (hp : p ∈ st.pks) :
    max p.reg p.used < stamp c st t := by
  have := le_fold c.floorUsed st.pks hp
  rw [hc] at this
  unfold stamp
  rw [hc]
  simp only [ite_true] at this ⊢
  omega

theorem made_lt_stamp (c : Cfg) (st : St) (t : ℕ) {p : Pk} (hp : p ∈ st.pks) : p.made < stamp c st t := by
  have := le_fold c.floorUsed st.pks hp
  unfold stamp
  omega

/-- The rows after a mark `n` above the cut, in every form: each is one of before with at most `made` written. -/
theorem mem_keepPks {c : Cfg} {st : St} {n : ℕ} (hn : cutK st < n) {p : Pk} (hp : p ∈ keepPks c st n) :
    ∃ q ∈ st.pks, p.k = q.k ∧ p.reg = q.reg ∧ p.used = q.used ∧ (live st q = true ∨ p.made = q.made) := by
  simp only [keepPks] at hp
  cases hkeep : c.keep <;> simp only [hkeep] at hp
  · cases hp
  · exact ⟨p, hp, rfl, rfl, rfl, .inr rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨q, (List.mem_filter.1 hq).1, rfl, rfl, rfl, .inl (List.mem_filter.1 hq).2⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine ⟨q, hq, ?_⟩
    split
    · rename_i h
      exact ⟨rfl, rfl, rfl, .inl (by simpa [live] using hn.trans h)⟩
    · exact ⟨rfl, rfl, rfl, .inr rfl⟩

/-- No row is armed after the mark: its registration and its last use are below it. -/
theorem reset_unarmed {c : Cfg} (hu : c.floorUsed = true) (st : St) (t x : ℕ) {p : Pk}
    (hp : p ∈ (resetTo c st t x).pks) : max p.reg p.used < stamp c st t := by
  obtain ⟨q, hq, -, h1, h2, -⟩ := mem_keepPks (cut_lt_stamp c st t) hp
  rw [h1, h2]
  exact row_lt_stamp hu st t hq

theorem cutK_reset (c : Cfg) (st : St) (t x : ℕ) : cutK (resetTo c st t x) = stamp c st t := by
  have := cut_lt_stamp c st t
  simp only [cutK, resetTo] at this ⊢
  omega

/-- The reset keeps exactly the factors that were on. -/
theorem facs_reset {c : Cfg} (hc : c.keep = .restamp) (st : St) (t x : ℕ) : facs (resetTo c st t x) = facs st := by
  have h : ∀ p ∈ (resetTo c st t x).pks, live (resetTo c st t x) p = true := by
    intro p hp
    simp only [resetTo, keepPks, hc, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    simp [live, cutK_reset]
  rw [facs, List.filter_eq_self.2 h]
  simp [facs, resetTo, keepPks, hc, List.map_map, Function.comp_def]

/-- In every form, a factor on after it was on before. -/
theorem facs_reset_sub (c : Cfg) (st : St) (t x : ℕ) : ∀ k ∈ (facs (resetTo c st t x)).2, k ∈ (facs st).2 := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  obtain ⟨hp, hl⟩ := List.mem_filter.1 hp
  obtain ⟨q, hq, h1, -, -, h2⟩ := mem_keepPks (cut_lt_stamp c st t) hp
  refine List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, h2.elim id fun h => ?_⟩, h1.symm⟩
  simp only [live, decide_eq_true_eq, cutK_reset] at hl ⊢
  exact h ▸ (cut_lt_stamp c st t).trans hl

/-- **late_keeps_none.** Control, the passkeys written after the mark has risen: from every state no passkey is on, for
none is above a mark that was stamped above them all. It is no better than not writing them. -/
theorem late_keeps_none {c : Cfg} (hc : c.keep = .late) (st : St) (t x : ℕ) :
    (facs (resetTo c st t x)).2 = [] ∧ (resetTo c st t x).pks = st.pks := by
  have h : (resetTo c st t x).pks = st.pks := by
    simp only [resetTo, keepPks, hc]
    exact (List.map_congr_left fun p hp => ite_eq_right (made_lt_stamp c st t hp).asymm).trans (List.map_id _)
  refine ⟨?_, h⟩
  simp only [facs, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  rw [h] at hp
  simpa [live, cutK_reset] using (made_lt_stamp c st t hp).le

theorem factorOn_iff (st : St) : factorOn st = true ↔ facs st ≠ (none, []) := by
  rcases h : st.totp with _ | x <;>
    simp [factorOn, facs, h, List.filter_eq_nil_iff]

theorem facs_touch (st : St) (now : ℕ) (f : Fac) : facs (touch st now f) = facs st := by
  cases f with
  | totp => rfl
  | pk k =>
    have : ∀ l : List Pk, (((l.map fun p => if p.k = k then { p with used := now } else p).filter (live st)).map Pk.k)
        = (l.filter (live st)).map Pk.k := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        have e1 : live st (if p.k = k then { p with used := now } else p) = live st p := by split <;> rfl
        have e2 : (if p.k = k then { p with used := now } else p).k = p.k := by split <;> rfl
        rw [List.map_cons, List.filter_cons, List.filter_cons, e1]
        split <;> simp [ih, e2]
    exact Prod.ext rfl (this st.pks)

theorem facs_issue (st : St) (a : ℕ) (b : Bool) : facs (issue st a b) = facs st := by unfold issue; split <;> rfl

theorem holds_facs {w : World} {st : St} {a : ℕ} {f : Fac} (h : holds w st a f = true) :
    (∃ x, (facs st).1 = some x ∧ w.code a x = true) ∨ ∃ k ∈ (facs st).2, w.key a k = true := by
  cases f with
  | totp =>
    obtain ⟨x, hx, hc⟩ := (Option.any_eq_true _ _).1 h
    exact .inl ⟨x, hx, hc⟩
  | pk k =>
    simp only [holds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨hk, p, hp, hl, rfl⟩ := h
    exact .inr ⟨p.k, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, hl⟩, rfl⟩, hk⟩

/-! ## The mailbox alone -/

/-- The address is proved, a factor is on, and the actor `a` holds none of the factors that are on and no login. The
passwords and the mailboxes `a` holds are not asked. -/
structure Safe (w : World) (a : ℕ) (st : St) : Prop where
  ver : st.ver = true
  on : factorOn st = true
  totp : ∀ x, (facs st).1 = some x → w.code a x = false
  pks : ∀ k ∈ (facs st).2, w.key a k = false
  sess : ∀ s ∈ st.sess, s.who ≠ a

theorem safe_holds {w : World} {a : ℕ} {st : St} (h : Safe w a st) (f : Fac) : holds w st a f = false := by
  rw [Bool.eq_false_iff]
  intro hh
  rcases holds_facs hh with ⟨x, hx, hc⟩ | ⟨k, hk, hc⟩
  · rw [h.totp x hx] at hc; cases hc
  · rw [h.pks k hk] at hc; cases hc

theorem safe_own {w : World} {a : ℕ} {st : St} (h : Safe w a st) (s : Sess) : own st a s = false := by
  rw [Bool.eq_false_iff]
  intro hh
  simp only [own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  exact h.sess s hh.1.1 hh.1.2

/-- A state with the same factors, its address proved and no login of `a`, is as safe. -/
theorem Safe.of_facs {w : World} {a : ℕ} {st st' : St} (h : Safe w a st) (hf : facs st' = facs st) (hv : st'.ver = true)
    (hs : ∀ s ∈ st'.sess, s.who ≠ a) : Safe w a st' :=
  ⟨hv, (factorOn_iff _).2 (hf ▸ (factorOn_iff _).1 h.on), hf ▸ h.totp, hf ▸ h.pks, hs⟩

/-- A first factor passed with a factor on gives a pending step and no login. -/
theorem issue_on {st : St} (h : factorOn st = true) (a : ℕ) (b : Bool) :
    issue st a b = { st with pend := ⟨a, b⟩ :: st.pend } := by simp [issue, h]

theorem factorOn_reset {c : Cfg} (hc : c.keep = .restamp) {st : St} (h : factorOn st = true) (t x : ℕ) :
    factorOn (resetTo c st t x) = true :=
  (factorOn_iff _).2 (facs_reset hc st t x ▸ (factorOn_iff _).1 h)

/-- One request of `a`: no login, and the factors exactly as they were. -/
theorem safe_step {w : World} {c : Cfg} (hc : c.keep = .restamp) {a : ℕ} (ha : w.admin a = false) {st : St}
    (h : Safe w a st) (e : Ev) (he : e.who = a) :
    Safe w a (step w c st e) ∧ facs (step w c st e) = facs st := by
  obtain ⟨who, t, now, req⟩ := e
  obtain rfl : who = a := he
  have hh := safe_holds h
  have ho := safe_own h
  cases req with
  | login x =>
    simp only [step]
    split
    · refine ⟨h.of_facs (facs_issue _ _ _) ?_ ?_, facs_issue _ _ _⟩ <;> rw [issue_on h.on]
      · exact h.ver
      · exact h.sess
    · exact ⟨h, rfl⟩
  | reset x f =>
    simp only [step, h.ver, ite_true]
    split
    · have hf := (facs_issue (resetTo c st t x) who false).trans (facs_reset hc st t x)
      refine ⟨h.of_facs hf ?_ ?_, hf⟩ <;> rw [issue_on (factorOn_reset hc h.on t x)]
      · exact h.ver
      · intro s hs; cases hs
    · exact ⟨h, rfl⟩
  | verify => simpa [step, h.ver] using h
  | second p f => simpa [step, hh f] using h
  | alone k =>
    have : (w.key who k && st.pks.any fun p => live st p && p.k == k && (!c.arm || armed c st p)) = false := by
      have := hh (.pk k)
      rw [Bool.eq_false_iff] at this ⊢
      intro hk
      apply this
      simp only [holds, Bool.and_eq_true, List.any_eq_true] at hk ⊢
      exact ⟨hk.1, hk.2.imp fun p hp => ⟨hp.1, hp.2.1⟩⟩
    simp only [step, this]
    exact ⟨h, rfl⟩
  | addPk s k => simpa [step, ho s] using h
  | delPk s k => simpa [step, ho s] using h
  | enrol s x => simpa [step, ho s] using h
  | unenrol s => simpa [step, ho s] using h
  | change s x => simpa [step, ho s] using h
  | move s m =>
    have : (decide (s ∈ st.sess) && s.who == who && w.mail who m) = false := by
      rw [Bool.eq_false_iff]
      intro hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      exact h.sess s hk.1.1 hk.1.2
    simp only [step, this]
    exact ⟨h, rfl⟩
  | adminReset => simpa [step, ha] using h
  | endSessions => simpa [step, ha] using h

/-- A request that registers no factor `a` holds. -/
def Foreign (w : World) (a : ℕ) : Req → Prop
  | .addPk _ k => w.key a k = false
  | .enrol _ x => w.code a x = false
  | _ => True

/-- Every request is `a`'s, or another person's that registers no factor `a` holds and does not itself leave the account
with no factor on. -/
def Fair (w : World) (c : Cfg) (a : ℕ) : St → List Ev → Prop
  | _, [] => True
  | st, e :: es => (e.who = a ∨ Foreign w a e.req ∧ factorOn (step w c st e) = true) ∧ Fair w c a (step w c st e) es

/-- What another person's request may do to the logins: a login it adds is its own. -/
theorem sess_step (w : World) (c : Cfg) (st : St) (e : Ev) :
    ∀ s ∈ (step w c st e).sess, s ∈ st.sess ∨ s.who = e.who := by
  have hi : ∀ (st' : St) (b : Bool), ∀ s ∈ (issue st' e.who b).sess, s ∈ st'.sess ∨ s.who = e.who := by
    intro st' b s hs
    unfold issue at hs
    split at hs
    · exact .inl hs
    · rcases List.mem_cons.1 hs with rfl | h
      · exact .inr rfl
      · exact .inl h
  intro s hs
  unfold step at hs
  cases hr : e.req with
  | change s' x =>
    simp only [hr] at hs
    split at hs
    · rename_i hg
      simp only [own, Bool.and_eq_true, decide_eq_true_eq] at hg
      rw [List.mem_singleton.1 hs]
      exact .inl hg.1.1.1
    · exact .inl hs
  | login x =>
    simp only [hr] at hs
    split at hs
    · exact hi _ _ _ hs
    · exact .inl hs
  | reset x f =>
    simp only [hr] at hs
    split at hs
    · split at hs <;> rcases hi _ _ _ hs with h | h
      · cases h
      · exact .inr h
      · cases h
      · exact .inr h
    · exact .inl hs
  | verify =>
    simp only [hr] at hs
    split at hs
    · rcases hi _ _ _ hs with h | h
      · cases h
      · exact .inr h
    · exact .inl hs
  | second p f | alone k =>
    simp only [hr] at hs
    split at hs
    · rcases List.mem_cons.1 hs with rfl | h
      · exact .inr rfl
      · exact .inl h
    · exact .inl hs
  | _ =>
    simp only [hr] at hs
    split at hs <;> first
      | exact .inl hs
      | cases hs

/-- A proved address stays proved. -/
theorem ver_step (w : World) (c : Cfg) (st : St) (e : Ev) (h : st.ver = true) : (step w c st e).ver = true := by
  have hi : ∀ (st' : St) (a : ℕ) (b : Bool), (issue st' a b).ver = st'.ver := by
    intro st' a b; unfold issue; split <;> rfl
  have ht : ∀ f, (touch st e.now f).ver = st.ver := by intro f; cases f <;> rfl
  unfold step
  cases e.req <;> simp only <;> repeat' split
  all_goals first | exact h | rfl | (rw [hi]; exact h) | (simp only [ht]; exact h)

/-- The factors that are on after a request are among those of before, or the one it registers. -/
theorem facs_step (w : World) (c : Cfg) (st : St) (e : Ev) :
    (∀ x, (facs (step w c st e)).1 = some x → (facs st).1 = some x ∨ ∃ s, e.req = .enrol s x) ∧
      ∀ k ∈ (facs (step w c st e)).2, k ∈ (facs st).2 ∨ ∃ s, e.req = .addPk s k := by
  suffices h : (∀ x, (facs (step w c st e)).1 = some x → (facs st).1 = some x) ∧
      (∀ k ∈ (facs (step w c st e)).2, k ∈ (facs st).2) ∨ (∃ s x, e.req = .enrol s x) ∨ ∃ s k, e.req = .addPk s k by
    rcases h with h | ⟨s, x, hr⟩ | ⟨s, k, hr⟩
    · exact ⟨fun x hx => .inl (h.1 x hx), fun k hk => .inl (h.2 k hk)⟩
    · simp only [step, hr]
      split
      · exact ⟨fun y hy => .inr ⟨s, by rw [Option.some.inj hy]⟩, fun k hk => .inl hk⟩
      · exact ⟨fun y hy => .inl hy, fun k hk => .inl hk⟩
    · simp only [step, hr]
      split
      · refine ⟨fun x hx => .inl hx, fun j hj => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
        obtain ⟨hp, hl⟩ := List.mem_filter.1 hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact .inr ⟨s, rfl⟩
        · exact .inl (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, hl⟩, rfl⟩)
      · exact ⟨fun y hy => .inl hy, fun k hk => .inl hk⟩
  have heq : ∀ st' : St, facs st' = facs st →
      (∀ x, (facs st').1 = some x → (facs st).1 = some x) ∧ ∀ k ∈ (facs st').2, k ∈ (facs st).2 :=
    fun st' h => h ▸ ⟨fun _ hx => hx, fun _ hk => hk⟩
  have hnone : ∀ st' : St, facs st' = (none, []) →
      (∀ x, (facs st').1 = some x → (facs st).1 = some x) ∧ ∀ k ∈ (facs st').2, k ∈ (facs st).2 :=
    fun st' h => h ▸ ⟨fun _ hx => (by cases hx), fun _ hk => (by cases hk)⟩
  obtain ⟨who, t, now, req⟩ := e
  cases req with
  | enrol s x => exact .inr (.inl ⟨s, x, rfl⟩)
  | addPk s k => exact .inr (.inr ⟨s, k, rfl⟩)
  | login x =>
    left; simp only [step]; split
    · exact heq _ (facs_issue _ _ _)
    · exact heq _ rfl
  | reset x f =>
    left; simp only [step]; split
    · split
      · rw [facs_issue]
        exact ⟨fun _ hx => hx, facs_reset_sub c st t x⟩
      · exact hnone _ ((facs_issue _ _ _).trans rfl)
    · exact heq _ rfl
  | verify =>
    left; simp only [step]; split
    · exact hnone _ ((facs_issue _ _ _).trans rfl)
    · exact heq _ rfl
  | second p f =>
    left; simp only [step]; split
    · exact heq _ (facs_touch st now f)
    · exact heq _ rfl
  | alone k =>
    left; simp only [step]; split
    · exact heq _ (facs_touch st now (.pk k))
    · exact heq _ rfl
  | delPk s k =>
    left; simp only [step]; split
    · refine ⟨fun _ hx => hx, fun j hj => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
      obtain ⟨hp, hl⟩ := List.mem_filter.1 hp
      exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨(List.mem_filter.1 hp).1, hl⟩, rfl⟩
    · exact heq _ rfl
  | unenrol s =>
    left; simp only [step]; split
    · exact ⟨fun _ hx => (by cases hx), fun _ hk => hk⟩
    · exact heq _ rfl
  | change s x =>
    left; simp only [step]; split
    · exact ⟨fun _ hx => hx, facs_reset_sub c st t x⟩
    · exact heq _ rfl
  | move s m => left; simp only [step]; split <;> exact heq _ rfl
  | adminReset =>
    left; simp only [step]; split
    · exact hnone _ rfl
    · exact heq _ rfl
  | endSessions => left; simp only [step]; split <;> exact heq _ rfl

/-- **mailbox_alone.** The address is proved, a factor is on, and `a` holds none of the factors, no login, and is no
administrator of the account; `a` may hold the mailbox, know every password and hold pending steps. Over any run of
`a`'s requests and others' (`Fair`), `a` has no login and a factor is on. -/
theorem mailbox_alone {w : World} {c : Cfg} (hc : c.keep = .restamp) {a : ℕ} (ha : w.admin a = false) :
    ∀ (es : List Ev) {st : St}, Safe w a st → Fair w c a st es → Safe w a (run w c st es) := by
  intro es
  induction es with
  | nil => exact fun h _ => h
  | cons e es ih =>
    intro st h ⟨he, hf⟩
    refine ih ?_ hf
    by_cases hw : e.who = a
    · exact (safe_step hc ha h e hw).1
    · obtain ⟨hq, hon⟩ := he.resolve_left hw
      obtain ⟨h1, h2⟩ := facs_step w c st e
      refine ⟨ver_step w c st e h.ver, hon, fun x hx => ?_, fun k hk => ?_, fun s hs => ?_⟩
      · rcases h1 x hx with h1 | ⟨s, hs⟩
        · exact h.totp x h1
        · rw [hs] at hq; exact hq
      · rcases h2 k hk with h2 | ⟨s, hs⟩
        · exact h.pks k h2
        · rw [hs] at hq; exact hq
      · rcases sess_step w c st e s hs with h3 | h3
        · exact h.sess s h3
        · exact h3 ▸ hw

/-- **mailbox_alone_run.** The actor's own run, of any length and at any instants: no login of theirs, and the factors
that are on are exactly those of before. -/
theorem mailbox_alone_run {w : World} {c : Cfg} (hc : c.keep = .restamp) {a : ℕ} (ha : w.admin a = false) :
    ∀ (es : List Ev) {st : St}, Safe w a st → (∀ e ∈ es, e.who = a) →
      (∀ s ∈ (run w c st es).sess, s.who ≠ a) ∧ facs (run w c st es) = facs st := by
  intro es
  induction es with
  | nil => exact fun h _ => ⟨h.sess, rfl⟩
  | cons e es ih =>
    intro st h he
    obtain ⟨h1, h2⟩ := safe_step hc ha h e (he e (by simp))
    obtain ⟨h3, h4⟩ := ih h1 fun x hx => he x (by simp [hx])
    exact ⟨h3, h4.trans h2⟩

/-- **off_needs_factor.** With the address proved and a factor on, a request after which none is on is an
administrator's, or made with the requester's own live login that used a factor. -/
theorem off_needs_factor {w : World} {c : Cfg} (hc : c.keep = .restamp) {st : St} (hv : st.ver = true)
    (hon : factorOn st = true) (e : Ev) (hoff : factorOn (step w c st e) = false) :
    w.admin e.who = true ∨ ∃ s ∈ st.sess, s.who = e.who ∧ s.mfa = true := by
  have hsame : ∀ st' : St, facs st' = facs st → factorOn st' = false → False := fun st' h h' => by
    rw [(factorOn_iff _).2 (h ▸ (factorOn_iff _).1 hon)] at h'; cases h'
  have hown : ∀ s, own st e.who s = true → ∃ s ∈ st.sess, s.who = e.who ∧ s.mfa = true := by
    intro s hs
    simp only [own, hon, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_true, Bool.or_false] at hs
    exact ⟨s, hs.1.1, hs.1.2, hs.2⟩
  unfold step at hoff
  cases hr : e.req with
  | login x => simp only [hr] at hoff; split at hoff <;> exact (hsame _ (by first | exact facs_issue _ _ _ | rfl) hoff).elim
  | reset x f =>
    simp only [hr, hv, ite_true] at hoff
    split at hoff
    · exact (hsame _ ((facs_issue _ _ _).trans (facs_reset hc _ _ _)) hoff).elim
    · exact (hsame _ rfl hoff).elim
  | verify => simp only [hr, hv, Bool.not_true, Bool.and_false] at hoff; exact (hsame _ rfl hoff).elim
  | second p f =>
    simp only [hr] at hoff
    split at hoff
    · exact (hsame _ (facs_touch st e.now f) hoff).elim
    · exact (hsame _ rfl hoff).elim
  | alone k =>
    simp only [hr] at hoff
    split at hoff
    · exact (hsame _ (facs_touch st e.now (.pk k)) hoff).elim
    · exact (hsame _ rfl hoff).elim
  | move s m => simp only [hr] at hoff; split at hoff <;> exact (hsame _ rfl hoff).elim
  | endSessions => simp only [hr] at hoff; split at hoff <;> exact (hsame _ rfl hoff).elim
  | adminReset =>
    simp only [hr] at hoff
    split at hoff
    · rename_i h; exact .inl h
    · exact (hsame _ rfl hoff).elim
  | addPk s k | delPk s k | enrol s x =>
    simp only [hr] at hoff
    split at hoff
    · rename_i h
      first
        | exact .inr (hown s h)
        | (simp only [Bool.and_eq_true] at h; exact .inr (hown s h.1.1.1))
    · exact (hsame _ rfl hoff).elim
  | change s x =>
    simp only [hr] at hoff
    split at hoff
    · exact (hsame _ (facs_reset hc st e.at' x) hoff).elim
    · exact (hsame _ rfl hoff).elim
  | unenrol s =>
    simp only [hr] at hoff
    split at hoff
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact .inr (hown s h.1)
    · exact (hsame _ rfl hoff).elim

/-! ## One who held everything but the mailbox -/

/-- What keeps `a` out: `a` does not read the address, does not know the password, holds no login and no pending step,
and every live passkey whose key `a` holds is not armed. -/
structure Out (w : World) (a : ℕ) (st : St) : Prop where
  mail : w.mail a st.addr = false
  pw : ∀ x, st.pw = some x → w.knows a x = false
  sess : ∀ s ∈ st.sess, s.who ≠ a
  pend : ∀ p ∈ st.pend, p.who ≠ a
  pks : ∀ p ∈ st.pks, w.key a p.k = true → max p.reg p.used ≤ cutK st

/-- What another person must not do for `a`: choose a password `a` knows, move the account to a mailbox `a` reads,
register or use a passkey whose key `a` holds too. -/
def Quiet (w : World) (a : ℕ) : Req → Prop
  | .reset x _ | .change _ x => w.knows a x = false
  | .second _ (.pk k) | .alone k | .addPk _ k => w.key a k = false
  | .move _ m => w.mail a m = false
  | _ => True

theorem out_issue {w : World} {a b : ℕ} (hb : b ≠ a) {st : St} (h : Out w a st) (q : Bool) : Out w a (issue st b q) := by
  unfold issue
  split
  · exact ⟨h.mail, h.pw, h.sess, by simpa [hb] using h.pend, h.pks⟩
  · exact ⟨h.mail, h.pw, by simpa [hb] using h.sess, h.pend, h.pks⟩

theorem out_reset {w : World} {c : Cfg} (hu : c.floorUsed = true) {a : ℕ} {st : St} (hm : w.mail a st.addr = false)
    {x : ℕ} (hx : w.knows a x = false) (t : ℕ) : Out w a (resetTo c st t x) := by
  refine ⟨hm, fun y hy => Option.some.inj hy ▸ hx, fun s hs => (by cases hs), fun p hp => (by cases hp), fun p hp _ => ?_⟩
  rw [cutK_reset]
  exact (reset_unarmed hu st t x hp).le

theorem out_proof {w : World} (c : Cfg) {a : ℕ} {st : St} (hm : w.mail a st.addr = false) (t : ℕ) (pw : Option ℕ)
    (hx : ∀ x, pw = some x → w.knows a x = false) : Out w a (proof c st t pw) :=
  ⟨hm, hx, fun s hs => (by cases hs), fun p hp => (by cases hp), fun p hp => (by cases hp)⟩

theorem out_touch {w : World} {a : ℕ} {st : St} (h : Out w a st) (now : ℕ) (f : Fac)
    (hf : ∀ k, f = .pk k → w.key a k = false) :
    ∀ p ∈ (touch st now f).pks, w.key a p.k = true → max p.reg p.used ≤ cutK st := by
  cases f with
  | totp => exact h.pks
  | pk k =>
    intro p hp hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    by_cases e : q.k = k
    · simp only [e, ite_true] at hk; rw [hf k rfl] at hk; cases hk
    · simp only [e, ite_false] at hk ⊢; exact h.pks q hq hk

theorem touch_frame (st : St) (now : ℕ) (f : Fac) :
    (touch st now f).addr = st.addr ∧ (touch st now f).pw = st.pw ∧ cutK (touch st now f) = cutK st := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

/-- One request, `a`'s own or another's that is quiet, leaves `a` out. -/
theorem out_step {w : World} {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) {a : ℕ} {st : St} (h : Out w a st) (e : Ev) (he : e.who = a ∨ Quiet w a e.req) :
    Out w a (step w c st e) := by
  have hno : ∀ s, own st e.who s = true → e.who ≠ a := by
    intro s hs
    simp only [own, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact hs.1.2 ▸ h.sess s hs.1.1
  unfold step
  cases hr : e.req with
  | login x =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact out_issue (fun hb => by rw [hb, h.pw x hg.1.2] at hg; cases hg.2) h _
    · exact h
  | reset x f =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      have hb : e.who ≠ a := fun hb => by rw [hb, h.mail] at hg; cases hg.1.1
      have hx : w.knows a x = false := by have := he.resolve_left hb; rwa [hr] at this
      split
      · exact out_issue hb (out_reset hu h.mail hx _) _
      · exact out_issue hb (out_proof c h.mail _ _ fun y hy => Option.some.inj hy ▸ hx) _
    · exact h
  | verify =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      exact out_issue (fun hb => by rw [hb, h.mail] at hg; cases hg.1)
        (out_proof c h.mail _ _ fun y hy => (by cases hy)) _
    · exact h
  | second p f =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
      have hb : e.who ≠ a := hg.1.2 ▸ h.pend p hg.1.1
      have hq := he.resolve_left hb
      have hf := touch_frame st e.now f
      refine ⟨by simpa [hf.1] using h.mail, by simpa [hf.2.1] using h.pw, by simpa [hb] using h.sess,
        fun q hq => h.pend q (List.mem_filter.1 hq).1, ?_⟩
      intro q hq' hk
      exact (out_touch h e.now f (fun k hk => by rw [hr, hk] at hq; exact hq) q hq' hk).trans hf.2.2.ge
    · exact h
  | alone k =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, harm, Bool.not_true, Bool.false_or, armed,
        decide_eq_true_eq] at hg
      obtain ⟨hk, p, hp, ⟨-, hpk⟩, hab⟩ := hg
      have hb : e.who ≠ a := fun hb => by
        have := h.pks p hp (by rw [hpk, ← hb]; exact hk)
        split at hab <;> omega
      have hq := he.resolve_left hb
      exact ⟨h.mail, h.pw, by simpa [hb] using h.sess, h.pend,
        out_touch h e.now (.pk k) fun j hj => by rw [hr] at hq; exact Fac.pk.inj hj ▸ hq⟩
    · exact h
  | addPk s k =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      have hq := he.resolve_left (hno s hg.1.1.1)
      rw [hr] at hq
      refine ⟨h.mail, h.pw, h.sess, h.pend, fun p hp hk => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [show w.key a k = false from hq] at hk; cases hk
      · exact h.pks p hp hk
    · exact h
  | delPk s k =>
    simp only
    split
    · exact ⟨h.mail, h.pw, h.sess, h.pend, fun p hp => h.pks p (List.mem_filter.1 hp).1⟩
    · exact h
  | enrol s x => simp only; split <;> exact ⟨h.mail, h.pw, h.sess, h.pend, h.pks⟩
  | unenrol s => simp only; split <;> exact ⟨h.mail, h.pw, h.sess, h.pend, h.pks⟩
  | change s x =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      have hb := hno s hg.1
      have hq := he.resolve_left hb
      rw [hr] at hq
      refine ⟨h.mail, fun y hy => Option.some.inj hy ▸ hq, fun s' hs => ?_, fun p hp => (by cases hp),
        (out_reset hu h.mail hq e.at').pks⟩
      have hg := hg.1
      simp only [own, Bool.and_eq_true, beq_iff_eq] at hg
      rw [List.mem_singleton.1 hs, hg.1.2]
      exact hb
    · exact h
  | move s m =>
    simp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
      have hq := he.resolve_left (hg.1.2 ▸ h.sess s hg.1.1)
      rw [hr] at hq
      exact ⟨hq, h.pw, h.sess, h.pend, h.pks⟩
    · exact h
  | adminReset =>
    simp only
    split
    · exact ⟨h.mail, h.pw, fun s hs => (by cases hs), fun p hp => (by cases hp), fun p hp => (by cases hp)⟩
    · exact h
  | endSessions =>
    simp only
    split
    · exact ⟨h.mail, h.pw, fun s hs => (by cases hs), fun p hp => (by cases hp), h.pks⟩
    · exact h

theorem out_run {w : World} {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) {a : ℕ} : ∀ (es : List Ev) {st : St}, Out w a st → (∀ e ∈ es, e.who = a ∨ Quiet w a e.req) →
      Out w a (run w c st es) := by
  intro es
  induction es with
  | nil => exact fun h _ => h
  | cons e es ih =>
    exact fun h he => ih (out_step harm hu h e (he e (by simp))) fun x hx => he x (by simp [hx])

/-- A cut another person makes, accepted: a reset with the mailbox, the first proof of the address, a change of the
password with an own login. -/
inductive CutBy (w : World) (st : St) (b : ℕ) : Req → Prop
  | reset {x : ℕ} (f : Option Fac) (hm : w.mail b st.addr = true) (hk : w.knows b x = true) : CutBy w st b (.reset x f)
  | verify (hm : w.mail b st.addr = true) (hv : st.ver = false) : CutBy w st b .verify
  | change {s : Sess} {x : ℕ} (ho : own st b s = true) (hk : w.knows b x = true) : CutBy w st b (.change s x)

/-- **thief_out.** From ANY state of the account (passkeys, an authenticator, logins and pending steps of `a`, the
password known to `a`), one accepted cut by another person, whose new password `a` does not know, of an account whose
mailbox `a` does not read: over any run after it, `a` has no login. So a reset throws out one who had added a passkey as
it does one who had added an authenticator. -/
theorem thief_out {w : World} {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) (hask : c.ask = false) {a : ℕ}
    (st : St) (hm : w.mail a st.addr = false) (e : Ev) (hb : e.who ≠ a)
    (hcut : CutBy w st e.who e.req) (hq : Quiet w a e.req) (es : List Ev)
    (hes : ∀ e ∈ es, e.who = a ∨ Quiet w a e.req) :
    ∀ s ∈ (run w c (step w c st e) es).sess, s.who ≠ a := by
  refine (out_run harm hu es ?_ hes).sess
  obtain ⟨b, t, now, req⟩ := e
  cases hcut with
  | reset f h1 h2 =>
    simp only at h1 h2
    simp only [step, h1, h2, hask, Bool.not_false, Bool.true_or, Bool.and_self, ite_true]
    split
    · exact out_issue hb (out_reset hu hm hq _) _
    · exact out_issue hb (out_proof c hm _ _ fun y hy => Option.some.inj hy ▸ hq) _
  | verify h1 hv =>
    simp only at h1
    simp only [step, h1, hv, Bool.not_false, Bool.and_self, ite_true]
    exact out_issue hb (out_proof c hm _ _ fun y hy => (by cases hy)) _
  | @change s x ho hk =>
    simp only at ho hk
    simp only [step, ho, hk, Bool.and_self, ite_true]
    simp only [own, Bool.and_eq_true, beq_iff_eq] at ho
    refine ⟨hm, fun y hy => Option.some.inj hy ▸ hq, fun s' hs => ?_, fun p hp => (by cases hp), (out_reset hu hm hq t).pks⟩
    rw [List.mem_singleton.1 hs, ho.1.2]
    exact hb

/-! ## The passkey after a reset -/

/-- After the mark no passkey signs in alone, whatever logins are left. -/
theorem alone_refused (w : World) {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) (st : St)
    (t x k b t' now : ℕ) (l : List Sess) :
    step w c { resetTo c st t x with sess := l } ⟨b, t', now, .alone k⟩ = { resetTo c st t x with sess := l } := by
  simp only [step]
  rw [ite_eq_right]
  simp only [Bool.and_eq_true, List.any_eq_true, not_and, not_exists, harm, Bool.not_true, Bool.false_or, armed,
    decide_eq_true_eq, Nat.not_lt]
  intro _ p hp _
  exact le_trans (b := max p.reg p.used) (by split <;> omega)
    ((reset_unarmed hu st t x hp).le.trans (cutK_reset c st t x).ge)

/-- **alone_refused_after_reset.** After a reset of a proved address no passkey signs in alone, whoever holds it and
whatever the clocks say. -/
theorem alone_refused_after_reset (w : World) {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) (st : St)
    (t x k b t' now : ℕ) :
    step w c (resetTo c st t x) ⟨b, t', now, .alone k⟩ = resetTo c st t x :=
  alone_refused w harm hu st t x k b t' now []

/-- **rearm.** A passkey its holder uses in the second step of a pending login, at an instant of the database above the
cut, signs in that holder alone from then on. -/
theorem rearm {w : World} {c : Cfg} (hr : c.rearm = true) {st : St} {p : Pend} {b k now : ℕ} (hp : p ∈ st.pend) (hw : p.who = b)
    (hh : holds w st b (.pk k) = true) (hnow : cutK st < now) (t t' now' : ℕ) :
    ⟨b, true⟩ ∈ (step w c st ⟨b, t, now, .second p (.pk k)⟩).sess ∧
      (step w c (step w c st ⟨b, t, now, .second p (.pk k)⟩) ⟨b, t', now', .alone k⟩).sess =
        ⟨b, true⟩ :: (step w c st ⟨b, t, now, .second p (.pk k)⟩).sess := by
  have h1 : (decide (p ∈ st.pend) && p.who == b && holds w st b (.pk k)) = true := by simp [hp, hw, hh]
  simp only [holds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hh
  obtain ⟨hk, q, hq, hl, rfl⟩ := hh
  simp only [step, h1, ite_true]
  refine ⟨by simp [isPk], ?_⟩
  rw [ite_eq_left]
  simp only [hk, Bool.true_and, List.any_eq_true, touch, List.mem_map, Bool.and_eq_true, beq_iff_eq]
  refine ⟨_, ⟨q, hq, rfl⟩, ⟨?_, by simp⟩, ?_⟩
  · simpa [live, cutK] using hl
  · simp only [Bool.or_eq_true, armed, decide_eq_true_eq, ite_true]
    right
    simp only [cutK, hr, ite_true] at hnow ⊢
    omega

/-- **reset_answers_second_step.** With a factor on, a reset with the mailed code is still accepted without the factor:
the password is the new one, every login and every pending step of before ends, and the answer is one pending step. -/
theorem reset_answers_second_step {w : World} {c : Cfg} (hc : c.keep = .restamp) (hask : c.ask = false) {st : St}
    (hv : st.ver = true) (hon : factorOn st = true) {b x : ℕ} (hm : w.mail b st.addr = true)
    (hx : w.knows b x = true) (f : Option Fac) (t now : ℕ) :
    let st' := step w c st ⟨b, t, now, .reset x f⟩
    st'.pw = some x ∧ st'.sess = [] ∧ st'.pend = [⟨b, false⟩] ∧ facs st' = facs st := by
  simp only [step, hm, hx, hask, hv, Bool.not_false, Bool.true_or, Bool.and_self, ite_true]
  rw [issue_on (factorOn_reset hc hon t x)]
  exact ⟨rfl, rfl, rfl, facs_reset hc st t x⟩

/-! ## The change of the password -/

/-- **facs_change.** A change of the password, accepted or refused, leaves the factors that are on exactly as they
were. -/
theorem facs_change {w : World} {c : Cfg} (hc : c.keep = .restamp) (st : St) (b t now : ℕ) (s : Sess) (x : ℕ) :
    facs (step w c st ⟨b, t, now, .change s x⟩) = facs st := by
  simp only [step]; split
  · exact facs_reset hc st t x
  · rfl

/-- **change_answers.** The holder's own login, which used a factor when one is on, changes the password: it is the new
one, that login is the only one left and may still write a credential, no pending step is left, and the factors are
those of before. -/
theorem change_answers {w : World} {c : Cfg} (hc : c.keep = .restamp) {st : St} {b x : ℕ} {s : Sess}
    (ho : own st b s = true) (hx : w.knows b x = true) (t now : ℕ) :
    let st' := step w c st ⟨b, t, now, .change s x⟩
    st'.pw = some x ∧ st'.sess = [s] ∧ s.who = b ∧ own st' b s = true ∧ st'.pend = [] ∧ facs st' = facs st := by
  have hf := facs_change (w := w) hc st b t now s x
  have hon : factorOn (step w c st ⟨b, t, now, .change s x⟩) = factorOn st := by
    rw [Bool.eq_iff_iff, factorOn_iff, factorOn_iff, hf]
  simp only [step, ho, hx, Bool.and_self, ite_true] at hf hon ⊢
  simp only [own, Bool.and_eq_true, decide_eq_true_eq] at ho
  exact ⟨by trivial, by trivial, beq_iff_eq.1 ho.1.2, by simp [own, hon, ho.1.2, ho.2], by trivial, hf⟩

/-- **alone_refused_after_change.** After an accepted change no passkey signs in alone, the changer's own neither. -/
theorem alone_refused_after_change {w : World} {c : Cfg} (harm : c.arm = true) (hu : c.floorUsed = true) {st : St}
    {b x : ℕ} {s : Sess} (ho : own st b s = true) (hx : w.knows b x = true) (t now k b' t' now' : ℕ) :
    let st' := step w c st ⟨b, t, now, .change s x⟩
    step w c st' ⟨b', t', now', .alone k⟩ = st' := by
  have : step w c st ⟨b, t, now, .change s x⟩ = { resetTo c st t x with sess := [s] } := by
    simp [step, ho, hx]
  simp only [this]
  exact alone_refused w harm hu st t x k b' t' now' [s]

/-! ## Witnesses and controls

Actor 1 holds the mailbox of address 5 and nothing else, 2 is the person (the mailbox, the passkey 20 and the
authenticator 200), 3 a thief (the first password 7, the passkey 30, the authenticator 300), 4 an administrator. Each
knows the passwords 10 times their number and above, up to nine. -/

def w0 : World where
  mail a m := decide (m = 5) && (a == 1 || a == 2)
  knows a x := decide (x / 10 = a) || (x == 7 && (a == 2 || a == 3))
  key a k := decide (k / 10 = a)
  code a x := decide (x / 100 = a)
  admin a := a == 4

/-- The person's account: the password 7 and the passkey 20. -/
def own0 : St := { addr := 5, ver := true, pw := some 7, pks := [⟨20, 40, 40, 60⟩] }
/-- The same account after the thief 3, who had the password, added the passkey 30; it has a login of the thief. -/
def thief0 : St := { addr := 5, ver := true, pw := some 7, pks := [⟨30, 40, 40, 60⟩], sess := [⟨3, true⟩] }
/-- The same thief, with an authenticator. -/
def thiefT : St := { addr := 5, ver := true, pw := some 7, totp := some 300, sess := [⟨3, true⟩] }

/-- `mailbox_alone` has a state: the person's account and the holder of its mailbox. -/
theorem safe_own0 : Safe w0 1 own0 :=
  ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- `Fair` has a run with both: the mailbox's holder resets the password, the person resets it again, passes the second
step, adds a passkey and deletes the old one, and the other tries once more. -/
def both : List Ev := [⟨1, 100, 100, .reset 10 none⟩, ⟨2, 110, 110, .reset 20 none⟩,
  ⟨2, 120, 120, .second ⟨2, false⟩ (.pk 20)⟩, ⟨2, 130, 130, .addPk ⟨2, true⟩ 21⟩, ⟨2, 140, 140, .delPk ⟨2, true⟩ 20⟩,
  ⟨1, 150, 150, .reset 11 none⟩]

theorem fair_both : Fair w0 design 1 own0 both ∧ (facs (run w0 design own0 both)).2 = [21] := by
  refine ⟨?_, by decide⟩
  refine ⟨.inl rfl, .inr ⟨trivial, by decide⟩, .inr ⟨trivial, by decide⟩, .inr ⟨(by decide : w0.key 1 21 = false), by decide⟩,
    .inr ⟨trivial, by decide⟩, .inl rfl, trivial⟩

/-- Control, the reset that deletes the passkeys: the mailbox alone gives a login, and the new password alone gives
another: no factor is on any more. The design answers two second steps and no login. -/
theorem ended_mailbox_passes :
    let es : List Ev := [⟨1, 100, 100, .reset 10 none⟩, ⟨1, 110, 110, .login 10⟩]
    (run w0 ended own0 es).sess = [⟨1, false⟩, ⟨1, false⟩] ∧ factorOn (run w0 ended own0 es) = false ∧
      (run w0 design own0 es).sess = [] ∧ (run w0 design own0 es).pend = [⟨1, true⟩, ⟨1, false⟩] := by decide

/-- Control, the delete dropped and the passkeys' instants left: the reset's own mark ends them all the same. -/
theorem cut_without_restamp_passes :
    (run w0 { design with keep := .asIs } own0 [⟨1, 100, 100, .reset 10 none⟩]).sess = [⟨1, false⟩] := by decide

/-- Control, the passkeys written after the mark has risen (`late_keeps_none`): the mailbox alone gives a login. -/
theorem late_mailbox_passes :
    (run w0 { design with keep := .late } own0 [⟨1, 100, 100, .reset 10 none⟩]).sess = [⟨1, false⟩] := by decide

/-- Control, the passkeys kept as they were: the person resets the password, and the thief signs in with the passkey
alone; the design refuses it. -/
theorem kept_thief_stays :
    let es : List Ev := [⟨2, 100, 100, .reset 20 none⟩, ⟨3, 110, 110, .alone 30⟩]
    (run w0 kept thief0 es).sess = [⟨3, true⟩] ∧ (run w0 design thief0 es).sess = [] := by decide

/-- The measure for it: the same thief with an authenticator is out after the same reset, in every form that does not
ask a factor first: the old password is void and no other first factor is theirs. -/
theorem kept_authenticator_thief_out :
    let es : List Ev := [⟨2, 100, 100, .reset 20 none⟩, ⟨3, 110, 110, .login 7⟩, ⟨3, 120, 120, .second ⟨3, true⟩ .totp⟩]
    (run w0 kept thiefT es).sess = [] ∧ (run w0 design thiefT es).sess = [] ∧
      (run w0 asked thiefT es).sess = [⟨3, true⟩, ⟨3, true⟩] := by decide

/-- Control, the reset that asks a factor first: the person, who has none of the thief's, changes nothing, and the
thief keeps the login and the password. -/
theorem asked_thief_stays :
    let es : List Ev := [⟨2, 100, 100, .reset 20 none⟩]
    run w0 asked thief0 es = thief0 ∧ (run w0 design thief0 es).sess = [] ∧
      (run w0 design thief0 es).pw = some 20 := by decide

/-- Control, a mark that does not read the last use: the thief's last use is at 105 of the database, the reset is
stamped from a request at 100, and the passkey goes on signing in alone. -/
theorem floor_without_use_rearms :
    let es : List Ev := [⟨3, 99, 105, .alone 30⟩, ⟨2, 100, 106, .reset 20 none⟩, ⟨3, 110, 110, .alone 30⟩]
    (run w0 { design with floorUsed := false } thief0 es).sess = [⟨3, true⟩] ∧ (run w0 design thief0 es).sess = [] := by
  decide

/-- Control, an administrator's factor reset ALONE: it keeps the password, so a thief who knows it signs in with no
factor. The person's own reset by mail goes before it (`admin_lets_back`) or right after it. -/
theorem factor_reset_leaves_password :
    (run w0 design thief0 [⟨4, 100, 100, .adminReset⟩, ⟨3, 110, 110, .login 7⟩]).sess = [⟨3, false⟩] := by decide

/-- Witness: the person after a reset. The passkey alone is refused, the second step takes it, and from then on it
signs in alone. -/
theorem design_witness :
    let r : List Ev := [⟨2, 100, 100, .reset 20 none⟩, ⟨2, 110, 110, .alone 20⟩]
    let s := r ++ [⟨2, 120, 120, .login 20⟩, ⟨2, 130, 130, .second ⟨2, true⟩ (.pk 20)⟩]
    (run w0 design own0 r).sess = [] ∧ (run w0 design own0 s).sess = [⟨2, true⟩] ∧
      (run w0 design own0 (s ++ [⟨2, 140, 140, .alone 20⟩])).sess = [⟨2, true⟩, ⟨2, true⟩] := by decide

/-- Control, the form that never arms a passkey again: the same person, after the second step that proved both the new
password and the passkey, is refused with the passkey alone. It keeps nobody out who is let in by the design: the one
who armed the passkey held, by that same request, a login that used a factor (`rearm`), and may add a new one. -/
theorem never_refuses_for_ever :
    let s : List Ev := [⟨2, 100, 100, .reset 20 none⟩, ⟨2, 120, 120, .login 20⟩, ⟨2, 130, 130, .second ⟨2, true⟩ (.pk 20)⟩]
    (run w0 never own0 s).sess = [⟨2, true⟩] ∧
      (run w0 never own0 (s ++ [⟨2, 140, 140, .alone 20⟩])).sess = [⟨2, true⟩] := by decide

/-- Witness: a person whose only factor is not theirs (or is lost). The reset throws the thief out and gives the person
the second step; an administrator's factor reset, then the new password, gives a login; the thief has none. -/
theorem admin_lets_back :
    let r : List Ev := [⟨2, 100, 100, .reset 20 none⟩]
    let s := r ++ [⟨4, 110, 110, .adminReset⟩, ⟨3, 115, 115, .alone 30⟩, ⟨3, 116, 116, .login 7⟩, ⟨2, 120, 120, .login 20⟩]
    (run w0 design thief0 r).sess = [] ∧ (run w0 design thief0 s).sess = [⟨2, false⟩] := by decide

/-- Witness: one who took the mailbox reset the password; the person, who has the mailbox too and the passkey, resets
it again, passes the second step and is the only one with a login. -/
theorem owner_takes_back :
    let es : List Ev := [⟨1, 100, 100, .reset 10 none⟩, ⟨2, 110, 110, .reset 20 none⟩,
      ⟨2, 120, 120, .second ⟨2, false⟩ (.pk 20)⟩, ⟨1, 130, 130, .login 10⟩]
    (run w0 design own0 es).sess = [⟨2, true⟩] ∧ (run w0 design own0 es).pend = [] := by decide

/-! ### A change of the password -/

/-- The person's account with the passkey 20 beside the passkey 30 a thief added, who knows the password 7. The person
and the thief are signed in with a factor, and the thief holds a pending second step besides. -/
def shared0 : St := { own0 with
  pks := [⟨20, 40, 40, 60⟩, ⟨30, 45, 45, 70⟩], sess := [⟨2, true⟩, ⟨3, true⟩], pend := [⟨3, true⟩] }

/-- The person changes the password to 20. -/
def chg : Ev := ⟨2, 100, 100, .change ⟨2, true⟩ 20⟩

/-- `Fair` has a run with a change by another person, on an account whose only factors are passkeys, before a try of the
mailbox's holder; the factors stay on. -/
theorem fair_change : Safe w0 1 shared0 ∧ Fair w0 design 1 shared0 [chg, ⟨1, 110, 110, .reset 10 none⟩] ∧
    (facs (run w0 design shared0 [chg, ⟨1, 110, 110, .reset 10 none⟩])).2 = [20, 30] :=
  ⟨⟨rfl, by decide, by decide, by decide, by decide⟩,
    ⟨.inr ⟨trivial, by decide⟩, .inl rfl, trivial⟩, by decide⟩

/-- Control, every other thing a change may do with the passkeys (delete them, leave them below the mark, write them
after the mark has risen), with all that follows as designed: the change itself has turned the factor off, and the new
password alone, or the mailbox alone, gives a login. The design answers a second step to each. -/
theorem change_ended_passes :
    (∀ k ∈ [Keep.ended, .asIs, .late], let st := step w0 { design with keep := k } shared0 chg
      factorOn st = false ∧ (run w0 design st [⟨2, 110, 110, .login 20⟩]).sess = [⟨2, false⟩, ⟨2, true⟩] ∧
        (run w0 design st [⟨1, 110, 110, .reset 10 none⟩]).sess = [⟨1, false⟩]) ∧
      let st := step w0 design shared0 chg
      factorOn st = true ∧ (run w0 design st [⟨2, 110, 110, .login 20⟩]).sess = [⟨2, true⟩] ∧
        (run w0 design st [⟨1, 110, 110, .reset 10 none⟩]).sess = [] := by decide

/-- Control, the passkeys kept as they were through a change: the thief signs in with the passkey alone. -/
theorem change_kept_thief_stays :
    let es : List Ev := [chg, ⟨3, 110, 110, .alone 30⟩]
    (run w0 kept shared0 es).sess = [⟨3, true⟩, ⟨2, true⟩] ∧ (run w0 design shared0 es).sess = [⟨2, true⟩] := by decide

/-- Control, a change whose mark does not read the last use: the thief's last use is at 105 of the database, the change
is stamped from a request at 100, and the passkey goes on signing in alone. -/
theorem change_floor_without_use_rearms :
    let es : List Ev := [⟨3, 99, 105, .alone 30⟩, chg, ⟨3, 110, 110, .alone 30⟩]
    (run w0 { design with floorUsed := false } shared0 es).sess = [⟨3, true⟩, ⟨2, true⟩] ∧
      (run w0 design shared0 es).sess = [⟨2, true⟩] := by decide

/-- Control, a change that leaves the pending steps: the one the thief began with the old password takes the passkey
kept, which signs nobody in alone, and gives a login. The design has ended the step. -/
theorem change_leaves_step_passes :
    let st := step w0 design shared0 chg
    let es : List Ev := [⟨3, 110, 110, .second ⟨3, true⟩ (.pk 30)⟩]
    (run w0 design { st with pend := shared0.pend } es).sess = [⟨3, true⟩, ⟨2, true⟩] ∧
      (run w0 design st es).sess = [⟨2, true⟩] := by decide

/-- Witness: after the change the thief's passkey, old password and pending step are refused; the person's passkey is
refused alone, taken with the new password, and signs in alone from then on. The thief's stays a second factor. -/
theorem change_witness :
    let r : List Ev := [chg, ⟨3, 101, 101, .alone 30⟩, ⟨3, 102, 102, .login 7⟩,
      ⟨3, 103, 103, .second ⟨3, true⟩ (.pk 30)⟩, ⟨2, 110, 110, .alone 20⟩]
    let s := r ++ [⟨2, 120, 120, .login 20⟩, ⟨2, 130, 130, .second ⟨2, true⟩ (.pk 20)⟩, ⟨2, 140, 140, .alone 20⟩]
    (run w0 design shared0 r).sess = [⟨2, true⟩] ∧
      (run w0 design shared0 s).sess = [⟨2, true⟩, ⟨2, true⟩, ⟨2, true⟩] ∧
      (facs (run w0 design shared0 s)).2 = [20, 30] := by decide

/-- Witness, the change the thief makes from a login with the passkey added: the login that stays is the thief's and the
person's ends. The person's passkey is kept, so a reset by mail and that passkey give the person the only login, and the
thief's passkey, the password they chose and their login are refused. -/
theorem thief_change_then_reset :
    let r : List Ev := [⟨3, 100, 100, .change ⟨3, true⟩ 31⟩]
    let s := r ++ [⟨2, 110, 110, .reset 20 none⟩, ⟨2, 120, 120, .second ⟨2, false⟩ (.pk 20)⟩, ⟨3, 130, 130, .alone 30⟩,
      ⟨3, 131, 131, .login 31⟩, ⟨3, 132, 132, .delPk ⟨3, true⟩ 20⟩]
    (run w0 design shared0 r).sess = [⟨3, true⟩] ∧ (run w0 design shared0 s).sess = [⟨2, true⟩] ∧
      (facs (run w0 design shared0 s)).2 = [20, 30] := by decide

end Z0laws.ResetFactors

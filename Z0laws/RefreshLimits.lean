import Mathlib.Tactic
import Z0laws.IdentityPredicates

/-!
# RefreshLimits: a refresh token is checked at its use against the limits in force

> A refresh token is checked at use against the current `idle_ttl` and `absolute_ttl` settings, not only against the
> `expires_at` fixed at issue. Lowering either setting ends every live family that is past the new bound, at its next
> use, with `expires_at` kept as an upper bound.

Model. `IdentityPredicates`' trace (`St`, `act`, `post`) with its rotation replaced (`ract`): a refresh presenting row
`j` at the database instant `t` reads the limits in force in its own transaction (`Lim`: `identity.token.idle_ttl` and
`absolute_ttl`, each the shorter of the setting and its public cap for a public client's family, `limOf`), and rotates
only when the row passes the browser's form of the idle term and the absolute term (`within`):
`coalesce(used_at, created_at) > now() - idle AND auth_time + absolute > now()`. A row the rotation may pick has
`used_at IS NULL` (its use ends it), so the idle term reads its `created_at` (`made`). It then rotates as before
(`IdentityPredicates.rotOk`: live, `expires_at > now()`, the user able to act, above `cut S`), the new row's
`expires_at` the issue's `least(now() + idle, auth_time + absolute)` (`expOf`). Every other event is `act`'s
(`REv.base`); `act`'s own rotation is not an event here. `chk := false` is today's rotation (`expires_at` alone), the
control.

Laws.
- `family_stays`: if every rotation of a run refuses every live refresh row a family has at its start, the run makes no
  row of that family (whatever else happens: logins, uses, revokes, marks, enables, deletes, prunes, cascades), and every
  live refresh row of it later is one of those rows, its `created_at` and `auth_time` unchanged.
- `lowered_idle_ends_family`: when every live refresh row of family `f` is unused for `i` at `t0`, every rotation at or
  after `t0` that reads an idle limit at most `i` refuses it: the family issues nothing from `t0` on, and none of its
  rows passes any such check later.
- `lowered_absolute_ends_family`: in a reachable state (`fam_auth_run`: the rows of a family share its login's
  `auth_time`, which every rotation copies), when the family's login is at least `a` old at `t0`, the same follows for
  every rotation that reads an absolute limit at most `a`, whatever idle limit it reads.
- `limOf_mono`: a lowered setting or a lowered public cap lowers the limit read, so both laws hold for either.
- `rotates_within` (the positive half): a row within both limits rotates exactly as today.
- `expiry_bounds_rotation`: whatever limits a rotation reads, raised ones included, it refuses a row at or past its
  `expires_at`; `expOf_le`: the row it makes expires within the limits it read. `expires_at` stays the upper bound.
Witnesses `ends_family_instances` (both laws' hypotheses on a reached state) and `limits_witness` (a family rotates within its limits; a lowered idle or absolute limit refuses it; a raised one
revives it, never past `expires_at`). Control `stored_limits_break` (today's rotation: after the absolute limit is
lowered below the family's age, it still rotates, and the family makes a row).

What it does NOT say. `IdentityPredicates.live` is unchanged: the verifiers, `holds_credential`, the session record
(its `expires_at`, the largest of its rows') and the hourly prune read `expires_at` alone, so a family refused by a
lowered limit stays listed and counted until its `expires_at` or a revoke (`listed_iff_live` speaks of `live`, not of
the rotation's check). A refused rotation writes nothing: a raised setting revives the family until its `expires_at`
(`limits_witness`), as `IdentityPredicates.idle_raise_revives` for a browser session. The reuse of a used row
(`Tokens.reuse_revokes`) reads `expires_at`, not the limits, and `Tokens.erase_window_keeps_reuse` keeps the row until
it, so neither changes. Which client is public is given (`limOf`'s `pub`); the client of a family never changes
(every rotation copies it).

The world the Go must make true (each a PostgreSQL test).
1. The rotation's ONE statement (`rotateSQL`) carries in its WHERE, beside `identity.session_live`,
   `coalesce(t.used_at, t.created_at) > now() - $idle AND t.auth_time + $abs > now()`, with `$idle` and `$abs` read in
   the rotating transaction: `m.capped(refreshIdle)` and `m.capped(refreshAbsolute)` with the family's client's `public`
   flag, as the issue reads them. Test: a family logged in, the setting `identity.token.absolute_ttl` (then `idle_ttl`,
   then a public client's `public_absolute_ttl`) lowered below its age with no other write: its next refresh is
   `invalid_grant` and writes nothing; raised again before its `expires_at`, it refreshes; a refresh within both
   limits rotates as before.
2. `expires_at` is written at the issue only, as today (`least(now() + idle, auth_time + absolute)`), and never
   rewritten by a check: the reuse check and the retention pass read it. Test: after a lowered limit refuses a
   family, a used row of it presented again still revokes the family until its `expires_at`.
3. Every rotation copies `auth_time` (`fam_auth_run`), and a login's family is new (`newUUID`).
4. One clock per term: `auth_time` is written by `now()` at a login, so the absolute term is exact; `created_at` is
   `z0.At`, so the idle term is exact up to the skew between Go's clock and the database's (the bound moves by that
   skew; `idle_ttl` is at least an hour).
-/

namespace Z0laws.RefreshLimits

open Z0laws.IdentityPredicates

/-- The limits a refresh check reads in its transaction: the idle limit and the absolute limit. -/
structure Lim where
  idle : ℕ
  abs : ℕ
  deriving DecidableEq, Repr

/-- `capped` (settings.go): a public client's limit is the shorter of the setting and its cap. -/
def capped (pub : Bool) (d cap : ℕ) : ℕ := if pub then min d cap else d

/-- The limits read: the settings, each capped for a public client. -/
def limOf (pub : Bool) (set cap : Lim) : Lim := ⟨capped pub set.idle cap.idle, capped pub set.abs cap.abs⟩

/-- THE refresh term, the browser's form: unused within `idle` and the login within `abs`, at `now`. -/
def within (now : ℕ) (l : Lim) (x : Tk) : Bool := decide (now < x.made + l.idle) && decide (now < x.auth + l.abs)

/-- The new row's `expires_at`: `least(now() + idle, auth_time + absolute)`. -/
def expOf (t : ℕ) (l : Lim) (x : Tk) : ℕ := min (t + l.idle) (x.auth + l.abs)

inductive REv
  /-- A refresh presenting row `j` with the limits `l` read in its transaction: a new row `i` stamped `τ`. -/
  | rotate (j i τ : ℕ) (l : Lim)
  /-- Any other event of `IdentityPredicates`. -/
  | base (e : Ev)

def isRot : Ev → Bool
  | .rotate _ _ _ _ => true
  | _ => false

/-- One committed transaction at `t`. `chk`: the rotation reads the limits; `false`: today's rotation. -/
def ract (g : Cfg) (chk : Bool) (s : St) (t : ℕ) : REv → St
  | .rotate j i τ l =>
    match s.toks.find? (·.id == j) with
    | some x => if !chk || within t l x then act g s t (.rotate j i τ (expOf t l x)) else s
    | none => s
  | .base e => if isRot e then s else act g s t e

def rstep (g : Cfg) (chk : Bool) (s : St) (te : ℕ × REv) : St := post g te.1 (ract g chk s te.1 te.2)

def rrun (g : Cfg) (chk : Bool) (s : St) (es : List (ℕ × REv)) : St := es.foldl (rstep g chk) s

/-! ## The shape of a step -/

/-- A map of rows that keeps a row's family, `created_at`, `auth_time` and kind, and never undoes an end. -/
def Keeps (φ : Tk → Tk) : Prop :=
  ∀ x, (φ x).fam = x.fam ∧ (φ x).made = x.made ∧ (φ x).auth = x.auth ∧ (φ x).kind = x.kind ∧
    ((φ x).revoked = false → x.revoked = false)

theorem keeps_id : Keeps id := fun _ => ⟨rfl, rfl, rfl, rfl, id⟩

theorem keeps_revF (p : Tk → Bool) : Keeps (revF p) := by
  intro x; unfold revF; split <;> simp

theorem keeps_touch (g : Cfg) (t j : ℕ) : Keeps (touchTok g t j) := by
  intro x; unfold touchTok; split <;> simp

/-- Every event but a rotation maps the rows by a `Keeps` map and adds at most one row, of a family no row had. -/
theorem act_base (g : Cfg) (s : St) (t : ℕ) (e : Ev) (he : isRot e = false) :
    ∃ φ extra, Keeps φ ∧ (act g s t e).toks = s.toks.map φ ++ extra ∧ extra.length ≤ 1 ∧
      ∀ y ∈ extra, ∀ x ∈ s.toks, x.fam ≠ y.fam := by
  cases e with
  | login k a f i τ e =>
    simp only [act]
    split
    · rename_i h
      refine ⟨id, [newTok g t k a f i τ e], keeps_id, by simp, by simp, ?_⟩
      intro y hy x hx hxy
      simp only [List.mem_singleton] at hy
      subst hy
      simp only [loginOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
      exact h.1.2 x hx (by simpa [newTok] using hxy)
    · exact ⟨id, [], keeps_id, by simp, by simp, by simp⟩
  | rotate j i τ e => simp [isRot] at he
  | touch j =>
    simp only [act]
    split
    · split
      · exact ⟨touchTok g t j, [], keeps_touch g t j, by simp, by simp, by simp⟩
      · exact ⟨id, [], keeps_id, by simp, by simp, by simp⟩
    · exact ⟨id, [], keeps_id, by simp, by simp, by simp⟩
  | revoke f => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩
  | mark a d => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩
  | enable a => exact ⟨id, [], keeps_id, by simp [act], by simp, by simp⟩
  | udel a => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩
  | settleLater => exact ⟨id, [], keeps_id, by simp [act, settle], by simp, by simp⟩
  | prune idle => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩
  | recDel f => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩
  | cascade p => exact ⟨_, [], keeps_revF _, by simp only [act, List.append_nil]; rfl, by simp, by simp⟩

/-- `act`'s rotation of a found row `x`: refused, or the rows ended by id and one new row of `x`'s family with `x`'s
`auth_time`, `x` a live refresh row. -/
theorem act_rotate (g : Cfg) (s : St) (t j i τ e : ℕ) (x : Tk) (hx : s.toks.find? (·.id == j) = some x) :
    (act g s t (.rotate j i τ e)).toks = s.toks ∨
      (x ∈ s.toks ∧ x.kind = .refresh ∧ x.revoked = false ∧ t < x.exp ∧
        (act g s t (.rotate j i τ e)).toks = s.toks.map (revF (·.id == j)) ++ [⟨i, .refresh, x.user, x.fam, τ, false, e, x.auth, t⟩]) := by
  simp only [act, hx]
  split
  · rename_i h
    right
    simp only [rotOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hr, -, -, -, -⟩ := live_iff.1 h.1.2
    have he := (live_iff.1 h.1.2).2.1
    exact ⟨find_mem hx, h.1.1, hr, he, by rw [revokeIf_toks]⟩
  · left; rfl

/-- The rows of family `f` among `l`. -/
def nf (f : ℕ) (l : List Tk) : ℕ := l.countP (·.fam == f)

/-! ## What a run keeps of a family -/

/-- What a run from `s0` keeps of family `f` in `s`: the family has a row, as many rows as in `s0`, and every live
refresh row of it is a live refresh row of `s0` with the same `created_at` and `auth_time`. -/
structure FamOf (s0 : St) (f : ℕ) (s : St) : Prop where
  has : ∃ x ∈ s.toks, x.fam = f
  count : nf f s.toks = nf f s0.toks
  back : ∀ y ∈ s.toks, y.fam = f → y.revoked = false → y.kind = .refresh →
    ∃ x ∈ s0.toks, x.fam = f ∧ x.revoked = false ∧ x.kind = .refresh ∧ x.made = y.made ∧ x.auth = y.auth

theorem famOf_refl (s0 : St) (f : ℕ) (h : ∃ x ∈ s0.toks, x.fam = f) : FamOf s0 f s0 where
  has := h
  count := rfl
  back := fun y hy hf hr hk => ⟨y, hy, hf, hr, hk, rfl, rfl⟩

theorem famOf_map {s0 s s' : St} {f : ℕ} (h : FamOf s0 f s) {φ : Tk → Tk} {extra : List Tk} (hφ : Keeps φ)
    (ht : s'.toks = s.toks.map φ ++ extra) (hx : ∀ y ∈ extra, y.fam ≠ f) : FamOf s0 f s' where
  has := by
    obtain ⟨x, hx', hf⟩ := h.has
    exact ⟨φ x, by rw [ht]; exact List.mem_append_left _ (List.mem_map_of_mem hx'), (hφ x).1.trans hf⟩
  count := by
    rw [← h.count, nf, ht, List.countP_append, List.countP_map]
    have h1 : extra.countP (·.fam == f) = 0 := List.countP_eq_zero.2 (fun y hy => by simpa using hx y hy)
    have h2 : s.toks.countP ((fun x : Tk => x.fam == f) ∘ φ) = s.toks.countP (·.fam == f) := by
      congr 1; funext x; simp [Function.comp, (hφ x).1]
    rw [h1, h2, Nat.add_zero, nf]
  back := by
    intro y hy hf hr hk
    rw [ht] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2, h3, h4, h5⟩ := hφ x
      obtain ⟨z, hz, zf, zr, zk, zm, za⟩ := h.back x hx' (h1 ▸ hf) (h5 hr) (h4 ▸ hk)
      exact ⟨z, hz, zf, zr, zk, zm.trans h2.symm, za.trans h3.symm⟩
    · exact absurd hf (hx y hy)

/-- A step keeps `FamOf` when its rotation, if any, refuses every live refresh row of `f` in `s0`. -/
theorem famOf_step {g : Cfg} {s0 s : St} {f : ℕ} (h : FamOf s0 f s) (te : ℕ × REv)
    (hr : ∀ j i τ l, te.2 = .rotate j i τ l →
      ∀ x ∈ s0.toks, x.fam = f → x.revoked = false → x.kind = .refresh → within te.1 l x = false) :
    FamOf s0 f (rstep g true s te) := by
  obtain ⟨t, e⟩ := te
  unfold rstep
  cases e with
  | base e =>
    simp only [ract]
    split
    · exact famOf_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp)
    · rename_i hb
      obtain ⟨φ, extra, hφ, ht, -, hfr⟩ := act_base g s t e (by simpa using hb)
      obtain ⟨x, hx, hxf⟩ := h.has
      exact famOf_map h hφ (by rw [post_toks, ht]) (fun y hy hyf => hfr y hy x hx (hxf.trans hyf.symm))
  | rotate j i τ l =>
    simp only [ract]
    split
    · rename_i x hfind
      simp only [Bool.not_true, Bool.false_or]
      split
      · rename_i hw
        rcases act_rotate g s t j i τ (expOf t l x) x hfind with ht | ⟨hxm, hxk, hxr, -, ht⟩
        · exact famOf_map (extra := []) h keeps_id (by rw [post_toks, ht]; simp) (by simp)
        · refine famOf_map h (keeps_revF _) (by rw [post_toks, ht]) ?_
          intro y hy hyf
          simp only [List.mem_singleton] at hy
          subst hy
          obtain ⟨z, hz, zf, zr, zk, zm, za⟩ := h.back x hxm hyf hxr hxk
          have := hr j i τ l rfl z hz zf zr zk
          simp only [within, zm, za] at this
          simp only [within] at hw
          rw [this] at hw
          exact Bool.false_ne_true hw
      · exact famOf_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp)
    · exact famOf_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp)

/-- **family_stays**. If every rotation of the run refuses every live refresh row family `f` has in `s0`, the run
makes no row of `f`, and every live refresh row of `f` after it is one of those rows, with its `created_at` and
`auth_time`. -/
theorem family_stays (g : Cfg) (s0 : St) (f : ℕ) :
    ∀ (es : List (ℕ × REv)) (s : St), FamOf s0 f s →
      (∀ te ∈ es, ∀ j i τ l, te.2 = .rotate j i τ l →
        ∀ x ∈ s0.toks, x.fam = f → x.revoked = false → x.kind = .refresh → within te.1 l x = false) →
      FamOf s0 f (rrun g true s es)
  | [], s, h, _ => h
  | te :: es, s, h, hr => by
    unfold rrun
    rw [List.foldl_cons]
    exact family_stays g s0 f es _ (famOf_step h te (hr te (by simp)))
      (fun te' h' => hr te' (List.mem_cons_of_mem _ h'))

/-- The conclusion both laws give: no new row of `f`, and no live refresh row of `f` passes a check at or after `t0`
with limits `P` admits. -/
def Ended (s s' : St) (f t0 : ℕ) (P : Lim → Prop) : Prop :=
  nf f s'.toks = nf f s.toks ∧
    ∀ y ∈ s'.toks, y.fam = f → y.revoked = false → y.kind = .refresh → ∀ t l, t0 ≤ t → P l → within t l y = false

theorem ended_of {g : Cfg} {s : St} {f t0 : ℕ} {P : Lim → Prop} (hf : ∃ x ∈ s.toks, x.fam = f)
    (hpast : ∀ x ∈ s.toks, x.fam = f → x.revoked = false → x.kind = .refresh → ∀ t l, t0 ≤ t → P l →
      within t l x = false)
    (es : List (ℕ × REv)) (hes : ∀ te ∈ es, t0 ≤ te.1 ∧ ∀ j i τ l, te.2 = .rotate j i τ l → P l) :
    Ended s (rrun g true s es) f t0 P := by
  have h := family_stays g s f es s (famOf_refl s f hf) (fun te hte j i τ l he x hx hxf hxr hxk =>
    hpast x hx hxf hxr hxk te.1 l (hes te hte).1 ((hes te hte).2 j i τ l he))
  refine ⟨h.count, fun y hy hyf hyr hyk t l ht hl => ?_⟩
  obtain ⟨z, hz, zf, zr, zk, zm, za⟩ := h.back y hy hyf hyr hyk
  have := hpast z hz zf zr zk t l ht hl
  simpa [within, zm, za] using this

/-! ## The laws -/

/-- **lowered_idle_ends_family**. Every live refresh row of family `f` unused for `i` at `t0` (`coalesce(used_at,
created_at) + i ≤ t0`): over any run whose events are at or after `t0` and whose rotations read an idle limit at most
`i` (the setting, or a public client's cap, lowered to `i` or below), the family makes no row, and none of its live
refresh rows passes such a check at any instant from `t0` on, whatever the absolute limit. -/
theorem lowered_idle_ends_family (g : Cfg) (s : St) (f t0 i : ℕ) (hf : ∃ x ∈ s.toks, x.fam = f)
    (hidle : ∀ x ∈ s.toks, x.fam = f → x.revoked = false → x.kind = .refresh → x.made + i ≤ t0)
    (es : List (ℕ × REv)) (hes : ∀ te ∈ es, t0 ≤ te.1 ∧ ∀ j k τ l, te.2 = .rotate j k τ l → l.idle ≤ i) :
    Ended s (rrun g true s es) f t0 (fun l => l.idle ≤ i) :=
  ended_of hf (fun x hx hxf hxr hxk t l ht hl => by
    have := hidle x hx hxf hxr hxk
    simp only [within, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    left; omega) es hes

/-- The rows of one family share one `auth_time`. -/
def FamAuth (s : St) : Prop := ∀ x ∈ s.toks, ∀ y ∈ s.toks, x.fam = y.fam → x.auth = y.auth

theorem famAuth_map {s s' : St} (h : FamAuth s) {φ : Tk → Tk} {extra : List Tk} (hφ : Keeps φ)
    (ht : s'.toks = s.toks.map φ ++ extra) (hl : extra.length ≤ 1)
    (hx : ∀ y ∈ extra, ∀ x ∈ s.toks, x.fam = y.fam → x.auth = y.auth) : FamAuth s' := by
  have hm : ∀ y ∈ s'.toks, (∃ x ∈ s.toks, y.fam = x.fam ∧ y.auth = x.auth) ∨ y ∈ extra := by
    intro y hy
    rw [ht] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hy
      exact Or.inl ⟨x, hx', (hφ x).1, (hφ x).2.2.1⟩
    · exact Or.inr hy
  intro a ha b hb hab
  rcases hm a ha with ⟨x, hx', af, aa⟩ | ha'
  · rcases hm b hb with ⟨z, hz', bf, ba⟩ | hb'
    · rw [aa, ba]; exact h x hx' z hz' (af.symm.trans (hab.trans bf))
    · rw [aa]; exact hx b hb' x hx' (af.symm.trans hab)
  · rcases hm b hb with ⟨z, hz', bf, ba⟩ | hb'
    · rw [ba]; exact (hx a ha' z hz' (bf.symm.trans hab.symm)).symm
    · match extra, hl, ha', hb' with
      | [w], _, ha', hb' => simp only [List.mem_singleton] at ha' hb'; rw [ha', hb']

theorem famAuth_step (g : Cfg) (chk : Bool) {s : St} (h : FamAuth s) (te : ℕ × REv) : FamAuth (rstep g chk s te) := by
  obtain ⟨t, e⟩ := te
  unfold rstep
  cases e with
  | base e =>
    simp only [ract]
    split
    · exact famAuth_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp) (by simp)
    · rename_i hb
      obtain ⟨φ, extra, hφ, ht, hl, hfr⟩ := act_base g s t e (by simpa using hb)
      exact famAuth_map h hφ (by rw [post_toks, ht]) hl (fun y hy x hx hxy => absurd hxy (hfr y hy x hx))
  | rotate j i τ l =>
    simp only [ract]
    split
    · rename_i x hfind
      split
      · rcases act_rotate g s t j i τ (expOf t l x) x hfind with ht | ⟨hxm, -, -, -, ht⟩
        · exact famAuth_map (extra := []) h keeps_id (by rw [post_toks, ht]; simp) (by simp) (by simp)
        · refine famAuth_map h (keeps_revF _) (by rw [post_toks, ht]) (by simp) ?_
          intro y hy z hz hzy
          simp only [List.mem_singleton] at hy
          subst hy
          exact h z hz x hxm hzy
      · exact famAuth_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp) (by simp)
    · exact famAuth_map (extra := []) h keeps_id (by rw [post_toks]; simp) (by simp) (by simp)

/-- **fam_auth_run**. Under either rotation, the rows of a family keep one `auth_time` (its login's) over every run. -/
theorem fam_auth_run (g : Cfg) (chk : Bool) : ∀ (es : List (ℕ × REv)) (s : St), FamAuth s → FamAuth (rrun g chk s es)
  | [], _, h => h
  | te :: es, s, h => by
    unfold rrun
    rw [List.foldl_cons]
    exact fam_auth_run g chk es _ (famAuth_step g chk h te)

theorem famAuth_empty (users : ℕ → U) (recs : List Rec) : FamAuth ⟨users, [], recs⟩ := by
  intro x hx; simp at hx

/-- **lowered_absolute_ends_family**. In a state where a family's rows share its login's `auth_time` (every reachable
state: `fam_auth_run`, `famAuth_empty`), when a row of family `f` has `auth_time + a ≤ t0` (the login is at least `a`
old): over any run whose events are at or after `t0` and whose rotations read an absolute limit at most `a`, the family
makes no row, and none of its live refresh rows passes such a check from `t0` on, whatever the idle limit. -/
theorem lowered_absolute_ends_family (g : Cfg) (s : St) (hs : FamAuth s) (f t0 a : ℕ) {x0 : Tk} (hx0 : x0 ∈ s.toks)
    (hf : x0.fam = f) (hpast : x0.auth + a ≤ t0)
    (es : List (ℕ × REv)) (hes : ∀ te ∈ es, t0 ≤ te.1 ∧ ∀ j k τ l, te.2 = .rotate j k τ l → l.abs ≤ a) :
    Ended s (rrun g true s es) f t0 (fun l => l.abs ≤ a) :=
  ended_of ⟨x0, hx0, hf⟩ (fun x hx hxf _ _ t l ht hl => by
    have := hs x hx x0 hx0 (hxf.trans hf.symm)
    simp only [within, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    right; omega) es hes

/-- A lowered setting or a lowered public cap lowers the limit read. -/
theorem capped_mono {pub : Bool} {d d' c c' : ℕ} (hd : d ≤ d') (hc : c ≤ c') : capped pub d c ≤ capped pub d' c' := by
  unfold capped; split <;> omega

theorem limOf_mono {pub : Bool} {s s' c c' : Lim} (hi : s.idle ≤ s'.idle) (ha : s.abs ≤ s'.abs) (hci : c.idle ≤ c'.idle)
    (hca : c.abs ≤ c'.abs) : (limOf pub s c).idle ≤ (limOf pub s' c').idle ∧ (limOf pub s c).abs ≤ (limOf pub s' c').abs :=
  ⟨capped_mono hi hci, capped_mono ha hca⟩

/-- **expiry_bounds_rotation**. Whatever limits a rotation reads, raised ones included, it writes nothing for a row
at or past its `expires_at`. -/
theorem expiry_bounds_rotation (g : Cfg) (chk : Bool) (s : St) (t j i τ : ℕ) (l : Lim) (x : Tk)
    (hx : s.toks.find? (·.id == j) = some x) (he : x.exp ≤ t) :
    (rstep g chk s (t, .rotate j i τ l)).toks = s.toks := by
  unfold rstep
  rw [post_toks]
  simp only [ract, hx]
  split
  · rcases act_rotate g s t j i τ (expOf t l x) x hx with ht | ⟨-, -, -, hlt, -⟩
    · exact ht
    · omega
  · rfl

/-- The row a rotation makes expires within the limits it read: `least(now() + idle, auth_time + absolute)`. -/
theorem expOf_le (t : ℕ) (l : Lim) (x : Tk) : expOf t l x ≤ t + l.idle ∧ expOf t l x ≤ x.auth + l.abs :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- The positive half: the rule refuses only what is past a limit. A row within both limits rotates exactly as
today's rotation does. -/
theorem rotates_within (g : Cfg) (s : St) (t j i τ : ℕ) (l : Lim) (x : Tk) (hx : s.toks.find? (·.id == j) = some x)
    (hw : within t l x = true) : ract g true s t (.rotate j i τ l) = ract g false s t (.rotate j i τ l) := by
  simp [ract, hx, hw]

/-! ## Witness and control -/

def g1 : Cfg := { idle := 5, abs := 100 }
def s1 : St := ⟨fun _ => {}, [], []⟩

/-- User 1 logs in at 10: family 7, its refresh row 1 (`expires_at` 1000). -/
def login1 : List (ℕ × REv) := [(10, .base (.login .refresh 1 7 1 10 1000))]

/-- Non-vacuity. Within its limits (idle 100, absolute 500) the family rotates at 50 (a second row). With the idle
limit lowered to 30, or the absolute limit to 30, the rotation at 50 is refused and the family keeps one row. Raised
again to 100 before `expires_at`, it rotates at 60. With the limits raised to 2000, a row whose `expires_at` (40) has
passed is still refused at 50. -/
theorem limits_witness :
    nf 7 (rrun g1 true s1 (login1 ++ [(50, .rotate 1 2 50 ⟨100, 500⟩)])).toks = 2 ∧
    nf 7 (rrun g1 true s1 (login1 ++ [(50, .rotate 1 2 50 ⟨30, 500⟩)])).toks = 1 ∧
    nf 7 (rrun g1 true s1 (login1 ++ [(50, .rotate 1 2 50 ⟨100, 30⟩)])).toks = 1 ∧
    nf 7 (rrun g1 true s1 (login1 ++ [(50, .rotate 1 2 50 ⟨30, 500⟩), (60, .rotate 1 2 60 ⟨100, 500⟩)])).toks = 2 ∧
    nf 7 (rrun g1 true s1 [(10, .base (.login .refresh 1 7 1 10 40)), (50, .rotate 1 2 50 ⟨2000, 2000⟩)]).toks = 1 := by
  decide

/-- The hypotheses of both laws hold together on a reached state: after `login1`, at 40 the family's login is 30 old
and its row unused for 30; a run at 50 and later reading an absolute (or idle) limit of 30 makes no row of family 7. -/
theorem ends_family_instances :
    let sL := rrun g1 true s1 login1
    let es : List (ℕ × REv) := [(50, .rotate 1 2 50 ⟨100, 30⟩), (55, .base (.touch 1)), (60, .rotate 1 3 60 ⟨100, 30⟩)]
    let es' : List (ℕ × REv) := [(50, .rotate 1 2 50 ⟨30, 500⟩), (60, .rotate 1 3 60 ⟨20, 500⟩)]
    Ended sL (rrun g1 true sL es) 7 40 (fun l => l.abs ≤ 30) ∧ Ended sL (rrun g1 true sL es') 7 40 (fun l => l.idle ≤ 30) :=
  ⟨lowered_absolute_ends_family g1 _ (fam_auth_run g1 true _ _ (famAuth_empty _ _)) 7 40 30
      (x0 := ⟨1, .refresh, 1, 7, 10, false, 1000, 10, 10⟩) (by decide) rfl (by decide) _ (by
        intro te hte
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hte
        rcases hte with rfl | rfl | rfl <;> simp <;> rintro _ _ _ _ - - - rfl <;> decide),
    lowered_idle_ends_family g1 _ 7 40 30 ⟨⟨1, .refresh, 1, 7, 10, false, 1000, 10, 10⟩, by decide, rfl⟩
      (by decide) _ (by
        intro te hte
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hte
        rcases hte with rfl | rfl <;> simp <;> rintro _ _ _ _ - - - rfl <;> decide)⟩

/-- Control (`chk := false`, today's rotation: `expires_at` alone). The family of `login1` stores `expires_at` 1000.
The absolute limit lowered to 30 at 40: the family's login is 30 old, past the new bound. Today's rotation at 50
reading that limit still makes a row (the conclusion of `lowered_absolute_ends_family` fails); the rule's makes none. -/
theorem stored_limits_break :
    nf 7 (rrun g1 false s1 (login1 ++ [(50, .rotate 1 2 50 ⟨100, 30⟩)])).toks = 2 ∧
    nf 7 (rrun g1 true s1 (login1 ++ [(50, .rotate 1 2 50 ⟨100, 30⟩)])).toks = 1 := by
  decide

end Z0laws.RefreshLimits

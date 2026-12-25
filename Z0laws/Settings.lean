import Z0laws.Grants
import Z0laws.Cond3

/-!
# Settings: an admin's choice with a default, inside the bounds the code declares now (round table 28, Epic 9)

Calvin's settings pattern (docs/deferred.md, "Round table 28 decided ... and the settings pattern"): a SETTING is
declared in Go by the module that owns it, with its bounds, its DEFAULT, and whether it applies live or at restart;
the effective value is the stored override or the default; reset deletes the override. Story 15.6 removed the
high-impact flag: whether a change of a key needs approval, and who approves, are rows of the decision tables, and a
confirmed change applies exactly the approved proposal (`SettingsApproval.confirm_applies_approved`). This file keeps
what the code still declares: bounds, default, live or restart.

Model. A declaration `Decl` (the code of the running release): a decidable bounds predicate `ok`, a default, `live`.
`register` refuses a declaration whose default fails `ok` (the registry, at start). The state `St`: the current
declaration, the stored override (`Option V`), and the process's snapshot `snap` of the value (taken at start and at
every restart, under the NEW registered declaration). Events: `set v` and `reset` (refused out of the current
bounds, a 422), `upgrade d'` (the app restarts with the new code: the registry checks `d'`; the stored override is
kept, as a database keeps it). `effective` rechecks the override against the CURRENT bounds and answers the default
when it fails; `read` is what the process serves: the effective value of a live setting, the snapshot of a restart
setting. A confirm of a proposal is, for this file, a `set` of the proposed value (it writes `value` like any write).

Laws.
* `effective_in_bounds`: from a registered declaration, after any events (upgrades included), `decl.ok (effective s)`
  and `decl.ok (read s)`. Any fallback in the bounds (a clamp, the last good value) would satisfy it; that the
  fallback is THE DEFAULT is fixed by the definition of `effective`, by `in_bounds_after_narrowing` (the Go's
  conformance case) and by `reset_returns_default`. Controls: `override_trusted_after_upgrade`,
  `unchecked_default_out_of_bounds`, `snapshot_under_old_decl`.
* `reset_returns_default`: after a reset, and after any upgrades that follow, `effective` is the default the code
  declares now.
* `restart_setting_fixed`: from a start or a restart (an accepted `upgrade`), during in-process events, a restart
  setting reads the effective value just after that (re)start, under the declaration then registered. Controls:
  `restart_read_live_changes` (the snapshot refreshed at a set) and `snapshot_under_old_decl` (taken before the
  registry check of the new release: 8 served under a bound of 5).
* `redacted_hidden` (L96, W1; restated in 15.7 over the row of Q4, owner 2026-12-05): under ANY permission table that
  carries the deny row `redacted-needs-reveal` (`q4Row`: action get or list, `redacted eq true`, and an actor
  condition the reader fails; the scope atom `$request.scopes lacks settings:reveal` is one example: G4 deletes that
  scope, and the owner picks the condition, e.g. the reader not in the revealers' group), for every read whose token lacks the reveal scope, each row of a key the CURRENT
  declaration marks Redacted answers, in the list and in every `Get`, exactly as an absent row. The table is the
  judge (`Cond3.judge`, `deny_wins`); the module's part is the stamp: `redacted` is read from the current declaration
  (`decl`), never from the stored copy. Controls: `stored_flag_breaks` (the row judged on an old stored `redacted
  false` shows the value of a key declared Redacted now), `masked_list_tells_redacted` (a list that keeps the key and
  masks the value tells that the key holds a Redacted row).
* Controls on `Grants` (a setting reaching `allow` or `issue`): `ceiling_as_disjunct_allows_ungranted`,
  `issue_reading_setting_outlives_parent`; that `allow` and `issue` read no setting is a World item.
Non-vacuity: `start_ex`, `in_bounds_after_narrowing`, `reset_ex`, `live_moves`, `restart_ex`,
`widening_revives_override`, the runs of each control under the correct step.
Controls: the above, `reset_as_write_freezes_default`.

What these laws do NOT say. That the poll of live settings is timely, or that a live change reaches every instance at
all (the model reads the state, not a cache). That the JSON Schema form matches `ok`. Anything of the stored value's
encoding; the value type `V` is fixed (a value that no longer decodes is, for the Go, a failed `ok`: the default).
WHO may set a setting or which keys need approval (rows, not modelled here; `SettingsApproval`). Several settings,
keys, cross-key constraints (two values each in bounds can be jointly wrong, min > max), the registry's duplicates, the
change history. Concurrent writes (each step is one SERIALIZABLE transaction on the setting's row). Two releases at
once (one `decl`). An upgrade changes the served value with no write, by a new default or by widening the bounds again
so that an override that had fallen out of them is served again (`widening_revives_override`).

The world the Go must make true:
- the registry refuses, at start, a declaration whose default fails its bounds, and a duplicate key (the app does not
  start); `Get` before the registry is built, or of a key not in the registry, panics, fails at start or cannot compile,
  never answers an unchecked default (it answers the registered, checked default);
- `Get` rechecks a stored value against the CURRENT bounds (and decoding; the type may change between releases) and
  answers the current default when it fails, never a clamp, never the stored value; the API marks such an override
  "not in effect";
- reset deletes the override value, never writes the default; every write of `value` (a direct write and a confirm
  alike) outside the current bounds is a 422;
- a restart setting is read once, after the registry check of the release, and cached for the process;
- a setting is read from the process cache once per request, outside the SERIALIZABLE write; the cache is invalidated
  on every write of `value` and every instance rechecks against its own declaration;
- a reader without the reveal right gets, for a Redacted row, the answer of an absent row: not listed, not counted, its
  key's `Get` the default (`redacted_hidden`), under a table that carries `q4Row` (the settings README gives it; a
  table without it shows the values: a data choice); the module stamps each row's `redacted` from the current
  declaration at start, before any read (an assumption of the law: `recOf` reads `decl`);
- a settings write (create, update, patch) asks the rows (`z0.Allowed`) about the write as it stands, `base` and
  `redacted` stamped, BEFORE any value check (start, pin, `CheckSetting`), and answers their refusal as it is
  (`ErrAsRule`): a refused writer gets one answer whether the key is Redacted, undeclared, or its value out of bounds;
- no setting is read by `Grants.issue` or `allow`; a setting reaches the access decision only as a ceiling, a conjunct
  of `allow`.
-/

namespace Z0laws.Settings

/-- A setting's declaration: the code of the running release. -/
structure Decl (V : Type) where
  ok : V → Bool
  dflt : V
  live : Bool

variable {V : Type} [DecidableEq V]

/-- The registry at start: a declaration whose default fails its bounds is refused. -/
def register (d : Decl V) : Option (Decl V) := if d.ok d.dflt then some d else none

/-- The current declaration, the stored override, and the process's snapshot. -/
structure St (V : Type) where
  decl : Decl V
  ovr : Option V
  snap : V

/-- The value in use: the override when it is in the CURRENT bounds, else the current default. -/
def effective (s : St V) : V :=
  match s.ovr with
  | some v => if s.decl.ok v then v else s.decl.dflt
  | none => s.decl.dflt

/-- What the process serves: a live setting its effective value, a restart setting its snapshot. -/
def read (s : St V) : V := if s.decl.live then effective s else s.snap

/-- The first process, from a registered declaration, nothing stored. -/
def start (d : Decl V) : Option (St V) := (register d).map fun d => ⟨d, none, d.dflt⟩

inductive Ev (V : Type)
  | set (v : V)
  | reset
  | upgrade (d : Decl V)

/-- An override in the bounds (`none`, the default, always). -/
def inB (d : Decl V) : Option V → Bool
  | some v => d.ok v
  | none => true

/-- A write of the override `o`: refused out of the bounds, else applied. -/
def write (s : St V) (o : Option V) : Option (St V) :=
  if inB s.decl o = false then none else some { s with ovr := o }

/-- The restart: the registry checks the new declaration; the snapshot is taken under it. -/
def restart (s : St V) (d : Decl V) : Option (St V) :=
  (register d).map fun d => { s with decl := d, snap := effective { s with decl := d } }

def step (s : St V) : Ev V → Option (St V)
  | .set v => write s (some v)
  | .reset => write s none
  | .upgrade d => restart s d

/-- A run under any step function (the controls run their bad step through it). -/
def runWith (f : St V → Ev V → Option (St V)) : St V → List (Ev V) → Option (St V)
  | s, [] => some s
  | s, e :: es => (f s e).bind fun s' => runWith f s' es

abbrev run : St V → List (Ev V) → Option (St V) := runWith step

/-! ## `effective_in_bounds` -/

omit [DecidableEq V] in
theorem effective_ok (s : St V) (h : s.decl.ok s.decl.dflt = true) : s.decl.ok (effective s) = true := by
  unfold effective; split
  · split <;> assumption
  · exact h

omit [DecidableEq V] in
theorem write_keeps {s s' : St V} {o : Option V} (h : write s o = some s') :
    s'.decl = s.decl ∧ s'.snap = s.snap := by
  unfold write at h; split_ifs at h; cases h; exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
theorem restart_snap {s s' : St V} {d : Decl V} (h : restart s d = some s') :
    s'.decl.ok s'.decl.dflt = true ∧ s'.snap = effective s' := by
  simp only [restart, register] at h; split_ifs at h with hd
  · cases h; exact ⟨hd, rfl⟩
  · cases h

/-- The invariant: the default and the snapshot are in the current bounds. -/
def Good (s : St V) : Prop := s.decl.ok s.decl.dflt = true ∧ s.decl.ok s.snap = true

omit [DecidableEq V] in
theorem step_good (s s' : St V) (e : Ev V) (hi : Good s) (h : step s e = some s') : Good s' := by
  cases e with
  | set v => simp only [step] at h; obtain ⟨h1, h2⟩ := write_keeps h; rw [Good, h1, h2]; exact hi
  | reset => simp only [step] at h; obtain ⟨h1, h2⟩ := write_keeps h; rw [Good, h1, h2]; exact hi
  | upgrade d =>
    simp only [step] at h; obtain ⟨h1, h2⟩ := restart_snap h
    exact ⟨h1, h2 ▸ effective_ok s' h1⟩

omit [DecidableEq V] in
theorem run_good : ∀ (es : List (Ev V)) (s s' : St V), Good s → run s es = some s' → Good s' := by
  intro es
  induction es with
  | nil => intro s s' hi h; cases h; exact hi
  | cons e es ih =>
    intro s s' hi h
    simp only [run, runWith] at h
    cases hs : step s e with
    | none => simp [hs] at h
    | some s1 => simp only [hs, Option.bind_some] at h; exact ih s1 s' (step_good s s1 e hi hs) h

omit [DecidableEq V] in
/-- Rule: "the value in use is always within the bounds the code declares NOW, whatever the admin, an old stored
value or an upgrade does". From a registered declaration, after any events, upgrades included: the effective value and
the value the process serves. -/
theorem effective_in_bounds (d : Decl V) (s0 : St V) (h0 : start d = some s0) (es : List (Ev V))
    (s : St V) (h : run s0 es = some s) : s.decl.ok (effective s) = true ∧ s.decl.ok (read s) = true := by
  have hg : Good s := by
    refine run_good es s0 s ?_ h
    simp only [start, register] at h0; split_ifs at h0 with hd
    · cases h0; exact ⟨hd, hd⟩
    · cases h0
  refine ⟨effective_ok s hg.1, ?_⟩
  unfold read; split
  · exact effective_ok s hg.1
  · exact hg.2

/-- A declaration over `Nat`: bounds `≤ m`, default `d0`. -/
def dN (m d0 : Nat) (live : Bool) : Decl Nat := ⟨fun v => decide (v ≤ m), d0, live⟩

def s10 : St Nat := ⟨dN 10 3 true, none, 3⟩

theorem start_ex : (start (dN 10 3 true)).map effective = some 3 ∧ (start (dN 5 20 true)).isNone := by
  decide

/-- Non-vacuity: 8 is set under a bound of 10 and served; an upgrade narrows the bound to 5: the DEFAULT 3 is served
(not a clamp to 5), in the bounds, the stored 8 kept. -/
theorem in_bounds_after_narrowing :
    ((run s10 [.set 8]).map effective = some 8) ∧
    ((run s10 [.set 8, .upgrade (dN 5 3 true)]).map fun s => (effective s, s.ovr)) = some (3, some 8) := by
  decide

/-- Non-vacuity of "the override, not the served value": 8 set under a bound of 10; narrowing to 5 serves 3; widening
back to 10 serves 8 again, with no write since. -/
theorem widening_revives_override :
    (run s10 [.set 8, .upgrade (dN 5 3 true), .upgrade (dN 10 3 true)]).map effective = some 8 ∧
    (run s10 [.set 8, .upgrade (dN 5 3 true)]).map effective = some 3 := by
  decide

/-! ## `reset_returns_default` -/

omit [DecidableEq V] in
theorem run_upgrades_ovr : ∀ (ds : List (Decl V)) (s s' : St V),
    run s (ds.map .upgrade) = some s' → s'.ovr = s.ovr := by
  intro ds
  induction ds with
  | nil => intro s s' h; cases h; rfl
  | cons d ds ih =>
    intro s s' h
    simp only [List.map_cons, run, runWith] at h
    cases hs : step s (.upgrade d) with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      simp only [step, restart, Option.map_eq_some_iff] at hs
      obtain ⟨d', _, rfl⟩ := hs
      exact ih { s with decl := d', snap := effective { s with decl := d' } } s' h

omit [DecidableEq V] in
/-- Rule: "reset returns to the default the code declares NOW". After a reset, and after any upgrades that follow it,
`effective` is the current default. -/
theorem reset_returns_default (s s1 : St V) (h1 : step s .reset = some s1) (ds : List (Decl V)) (s2 : St V)
    (h2 : run s1 (ds.map .upgrade) = some s2) : effective s2 = s2.decl.dflt := by
  have hn : s1.ovr = none := by simp only [step, write, inB] at h1; cases h1; rfl
  rw [effective, run_upgrades_ovr ds s1 s2 h2, hn]

/-- Non-vacuity: 8 set, reset, then an upgrade to the default 4: 4 is served. -/
theorem reset_ex : (run s10 [.set 8, .reset, .upgrade (dN 10 4 true)]).map effective = some 4 := by
  decide

/-! ## `restart_setting_fixed` -/

def inProcess : Ev V → Bool
  | .upgrade _ => false
  | _ => true

omit [DecidableEq V] in
theorem step_keeps (s s' : St V) (e : Ev V) (hp : inProcess e = true) (h : step s e = some s') :
    s'.decl = s.decl ∧ s'.snap = s.snap := by
  cases e with
  | set v => exact write_keeps h
  | reset => exact write_keeps h
  | upgrade d => cases hp

omit [DecidableEq V] in
theorem run_keeps : ∀ (es : List (Ev V)) (s0 s : St V), es.all inProcess = true →
    run s0 es = some s → s.decl = s0.decl ∧ s.snap = s0.snap := by
  intro es
  induction es with
  | nil => intro s0 s _ h; cases h; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    intro s0 s hp h
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [run, runWith] at h
    cases hs : step s0 e with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih s1 s hp.2 h
      obtain ⟨h3, h4⟩ := step_keeps s0 s1 e hp.1 hs
      exact ⟨h1.trans h3, h2.trans h4⟩

omit [DecidableEq V] in
/-- Rule: "a setting that applies at restart reads, for the whole run of a process, the effective value at its
start". `s0` is a start or the state just after a restart (an accepted upgrade); over any in-process events, the
declaration is unchanged and a restart setting reads the effective value of `s0`, under the declaration registered
at that restart. -/
theorem restart_setting_fixed (s0 : St V)
    (hs : (∃ d, start d = some s0) ∨ ∃ s d, step s (.upgrade d) = some s0) (es : List (Ev V)) (s : St V)
    (hp : es.all inProcess = true) (h : run s0 es = some s) (hl : s0.decl.live = false) :
    s.decl = s0.decl ∧ read s = effective s0 := by
  have h0 : s0.snap = effective s0 := by
    rcases hs with ⟨d, hd⟩ | ⟨s', d, hd⟩
    · simp only [start, register] at hd; split_ifs at hd
      · cases hd; rfl
      · cases hd
    · exact (restart_snap hd).2
  obtain ⟨h1, h2⟩ := run_keeps es s0 s hp h
  exact ⟨h1, by simp [read, h1, hl, h2, h0]⟩

/-- Non-vacuity: a LIVE setting set to 8 during the process reads 8. -/
theorem live_moves : (run s10 [.set 8]).map read = some 8 := by decide

def r10 : St Nat := ⟨dN 10 3 false, none, 3⟩

/-- Non-vacuity: a restart setting set to 8 reads 3 until the restart, then 8. -/
theorem restart_ex :
    (run r10 [.set 8]).map read = some 3 ∧ (run r10 [.set 8, .upgrade (dN 10 3 false)]).map read = some 8 := by
  decide

/-! ## Controls -/

/-- The bad design: the stored override served without the recheck. -/
def effT (s : St V) : V := s.ovr.getD s.decl.dflt

/-- Control: trusting the stored override, an upgrade that narrows the bounds to 5 serves 8. -/
theorem override_trusted_after_upgrade :
    (run s10 [.set 8, .upgrade (dN 5 3 true)]).map (fun s => (effT s, s.decl.ok (effT s))) = some (8, false) := by
  decide

/-- The bad design: an upgrade without the registry check. -/
def stepNR (s : St V) : Ev V → Option (St V)
  | .upgrade d => some { s with decl := d, snap := effective { s with decl := d } }
  | e => step s e

/-- Control: without the registry check at restart, a default of 20 under a bound of 5 is served; the registry refuses
that release. -/
theorem unchecked_default_out_of_bounds :
    ((stepNR s10 (.upgrade (dN 5 20 true))).map fun s => s.decl.ok (effective s)) = some false ∧
    (step s10 (.upgrade (dN 5 20 true))).isNone := by
  decide

/-- The bad design: reset writes the current default as an override. -/
def stepRW (s : St V) : Ev V → Option (St V)
  | .reset => write s (some s.decl.dflt)
  | e => step s e

/-- Control: with reset as a write, after an upgrade to the default 4 the old default 3 stays; the correct step serves
4. -/
theorem reset_as_write_freezes_default :
    (runWith stepRW s10 [.set 8, .reset, .upgrade (dN 10 4 true)]).map effective = some 3 ∧
    (run s10 [.set 8, .reset, .upgrade (dN 10 4 true)]).map effective = some 4 := by
  decide

/-- The bad design: the snapshot of a restart taken before the registry check, under the OLD declaration. -/
def stepOld (s : St V) : Ev V → Option (St V)
  | .upgrade d => (register d).map fun d => { s with decl := d, snap := effective s }
  | e => step s e

def narrowR : List (Ev Nat) := [.set 8, .upgrade (dN 5 3 false)]

/-- Control: a restart setting set to 8 under a bound of 10; the upgrade narrows to 5: the old-declaration snapshot
serves 8, out of the bounds; the correct restart serves the default 3. -/
theorem snapshot_under_old_decl :
    (runWith stepOld r10 narrowR).map (fun s => (read s, s.decl.ok (read s))) = some (8, false) ∧
    (run r10 narrowR).map read = some 3 := by
  decide

/-- The bad design: the snapshot refreshed at a set (the Go calling `Get` at each use of a restart setting). -/
def stepRF (s : St V) : Ev V → Option (St V)
  | .set v => (step s (.set v)).map fun s' => { s' with snap := effective s' }
  | e => step s e

/-- Control: the refreshed snapshot moves the restart setting from 3 to 8 during the process; the correct one stays
3. -/
theorem restart_read_live_changes :
    (runWith stepRF r10 [.set 8]).map read = some 8 ∧ (run r10 [.set 8]).map read = some 3 := by
  decide

/-! ## Controls on `Grants`: a setting reaching `allow` or `issue` -/

/-- The bad design: a ceiling read from the settings as a DISJUNCT of the grants. -/
def allowD {Op R : Type} [DecidableEq Op] (rd : Op) (n : Nat) (s : Grants.Store Op R) (t : Grants.Time)
    (tok : Op → Bool) (cs : List (Op × (R → Bool))) (a : Grants.Actor) (ids : List Nat) (op : Op) (r : R) : Bool :=
  tok op && (Grants.ceil cs op r || Grants.holdsOver rd n s t a ids op r)

/-- Control: with no grant at all, the disjunct ceiling allows operation 0; `allow` (a conjunct) refuses it. -/
theorem ceiling_as_disjunct_allows_ungranted :
    allowD (R := Nat) 0 1 [] 0 (fun _ => true) [(0, fun _ => true)] 1 [] 0 0 = true ∧
    Grants.allow (R := Nat) 0 1 [] 0 (fun _ => true) [(0, fun _ => true)] 1 [] 0 0 = false := by
  decide

/-- The bad design: `issue` reads a setting `outlive` ("a child may outlive its parent") that drops the end check. -/
def issueS {Op R : Type} [DecidableEq Op] (outlive : Bool) (s : Grants.Store Op R) (t : Grants.Time)
    (issuer : Grants.Actor) (pid : Nat) (child : Grants.Row Op R) : Option (Grants.Store Op R) :=
  match s[pid]? with
  | none => none
  | some p =>
    if p.subject = issuer ∧ p.status = .granted ∧ p.start ≤ t ∧ t < p.stop ∧ (∀ o ∈ child.ops, o ∈ p.ops) ∧
        (outlive = true ∨ child.stop ≤ p.stop) then
      some (s ++ [{ child with parent := some pid, status := .granted }])
    else none

def parentRow : Grants.Row Nat Nat := ⟨1, [0], fun _ => true, 0, 10, none, .granted, 0⟩
def childRow : Grants.Row Nat Nat := ⟨2, [0], fun _ => true, 0, 20, none, .pending, 0⟩

/-- Control: with the setting on, the issued child's row ends at 20, after its parent's 10 (`derive_le`'s issue half
fails); `Grants.issue` refuses it. The use-time chain of `effF` still bounds what the child gives. -/
theorem issue_reading_setting_outlives_parent :
    (issueS true [parentRow] 0 1 0 childRow).map (fun s => s.map Grants.Row.stop) = some [10, 20] ∧
    (Grants.issue [parentRow] 0 1 0 childRow).isNone := by
  decide

/-! ## `redacted_hidden` (L96, W1; the row of Q4, story 15.7) -/

section Redacted
open Z0laws.Cond3

/-- A stored setting row: its key, its value, and the STORED copy of its Redacted flag (possibly stale). -/
structure Row where
  key : Nat
  val : ℚ
  redacted : Bool

/-- The fields a settings table reads: the row's key, value and `redacted`; the request's action and scopes, bound into
the record decided (as `Decisions` binds `$request`). -/
inductive SF | key | val | redacted | action | scopes
  deriving DecidableEq

def aGet : ℚ := 1
def aList : ℚ := 2
/-- The atom the reader fails, here the scope `settings:reveal` as an example (G4 deletes that scope: the owner's row
names an actor condition instead; the proof uses only that the reader fails the atom). -/
def reveal : ℚ := 7

/-- The deny row of Q4: `{"key":"redacted-needs-reveal","when":{"all":[{"field":"$request.action","in":["get","list"]},
{"field":"redacted","eq":true},{"field":"$request.scopes","lacks":"settings:reveal"}]},"then":{"effect":"deny"}}`. -/
def q4Row : Cond SF Unit :=
  .all [.isIn (.col .action) [.lit aGet, .lit aList], .cmp .eq (.col .redacted) (.lit 1), .lacks .scopes (.lit reveal)]

/-- The record a read decides: `redacted` stamped from the flag `fl` of the row's key (z0: the current declaration). -/
def recBy (fl : Row → Bool) (act : ℚ) (sc : List ℚ) (r : Row) : Rec SF :=
  ⟨fun | .key => some r.key | .val => some r.val | .redacted => some (if fl r then 1 else 0) | .action => some act
       | .scopes => none,
   fun | .scopes => some sc | _ => none⟩

/-- z0's stamp: the current declaration `decl` of the key. -/
def recOf (decl : Nat → Bool) : ℚ → List ℚ → Row → Rec SF := recBy fun r => decl r.key

/-- What a read gets: the rows the table admits, as (key, value). -/
def visibleBy (fl : Row → Bool) (t : Table SF Unit) (db : DB SF Unit) (act : ℚ) (sc : List ℚ) (rows : List Row) :
    List (Nat × ℚ) :=
  (rows.filter fun r => (judge t db (recBy fl act sc r)).map Prod.fst == some allow).map fun r => (r.key, r.val)

def visible (decl : Nat → Bool) : Table SF Unit → DB SF Unit → ℚ → List ℚ → List Row → List (Nat × ℚ) :=
  visibleBy fun r => decl r.key

/-- The stored value a `Get` of key `k` finds (none: it answers the default, as for an absent row). -/
def getV (decl : Nat → Bool) (t : Table SF Unit) (db : DB SF Unit) (act : ℚ) (sc : List ℚ) (rows : List Row)
    (k : Nat) : Option ℚ :=
  ((visible decl t db act sc rows).find? fun x => x.1 == k).map (·.2)

lemma lacks_reveal (sc : List ℚ) (hs : reveal ∉ sc) : lacksV (some sc) (some reveal) = some true := by
  induction sc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hs
    have hx : (reveal != x) = true := by simpa using hs.1
    have := ih hs.2
    simp only [lacksV, Option.bind_some, List.map_cons, allK, List.foldr_cons] at this ⊢
    rw [this]; simp [cmpV, Cmp.test, hx, kAnd]

/-- Rule: "a reader without `settings:reveal` gets, for a row of a key declared Redacted now, exactly the answer of an
absent row, and never its value", under every permission table that carries `q4Row`: removing that row anywhere changes
neither the list nor the `Get` of any key. -/
theorem redacted_hidden (ins : List (Inp SF Unit)) (rows : List (Bool × Cond SF Unit)) (hq : (false, q4Row) ∈ rows)
    (db : DB SF Unit) (decl : Nat → Bool) (act : ℚ) (ha : act = aGet ∨ act = aList) (sc : List ℚ)
    (hs : reveal ∉ sc) (xs ys : List Row) (r : Row) (hr : decl r.key = true) :
    visible decl (perm ins rows) db act sc (xs ++ r :: ys) = visible decl (perm ins rows) db act sc (xs ++ ys) ∧
    ∀ k, getV decl (perm ins rows) db act sc (xs ++ r :: ys) k = getV decl (perm ins rows) db act sc (xs ++ ys) k := by
  have hd : ¬ admits (perm ins rows) db (recOf decl act sc r) := by
    refine deny_wins ins rows db _ _ hq rfl ?_
    have hl := lacks_reveal sc hs
    rcases ha with rfl | rfl <;>
      simp [q4Row, recOf, recBy, evC, evL, evE, evEs, allK, anyK, kAnd, kOr, cmpV, Cmp.test, hr, aGet, aList, hl]
  have hf : ((judge (perm ins rows) db (recOf decl act sc r)).map Prod.fst == some allow) = false := by
    simpa [admits] using hd
  have h : visible decl (perm ins rows) db act sc (xs ++ r :: ys) = visible decl (perm ins rows) db act sc (xs ++ ys) := by
    simp only [recOf] at hf
    simp only [visible, visibleBy, List.filter_append, List.filter_cons, hf]
    simp
  exact ⟨h, fun k => by simp only [getV, h]⟩

/-- The table of the settings README: allow every read, then `q4Row`. -/
def t4 : Table SF Unit := perm [] [(true, .all []), (false, q4Row)]
def noDB : DB SF Unit := fun _ => []
def declR : Nat → Bool := fun k => k == 1

/-- Non-vacuity: with `settings:reveal` the Redacted value 7 of key 1 is read; without it the key answers as absent;
a key not declared Redacted (2) is read without it. -/
theorem redacted_witness :
    getV declR t4 noDB aGet [reveal] [⟨1, 7, true⟩] 1 = some 7 ∧ getV declR t4 noDB aGet [] [⟨1, 7, true⟩] 1 = none ∧
    getV declR t4 noDB aList [] [⟨2, 5, false⟩] 2 = some 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Control (the stamp): "the row judged on the stored copy": key 1 is declared Redacted now, its stored copy says
`false` (written under an older declaration); judged on the stored flag the value 7 is shown without the reveal scope,
where z0's stamp hides it. -/
theorem stored_flag_breaks :
    visibleBy Row.redacted t4 noDB aGet [] [⟨1, 7, false⟩] = [(1, 7)] ∧
    visible declR t4 noDB aGet [] [⟨1, 7, false⟩] = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The control variant of `visible`: every row listed with its key, its value masked unless the table admits it. -/
def visibleMasked (decl : Nat → Bool) (t : Table SF Unit) (db : DB SF Unit) (act : ℚ) (sc : List ℚ) (rows : List Row) :
    List (Nat × Option ℚ) :=
  rows.map fun r => (r.key, if (judge t db (recOf decl act sc r)).map Prod.fst == some allow then some r.val else none)

/-- Control: "a Redacted row listed with its value masked" (`visibleMasked`): without the reveal scope the masked list
tells that key 1 holds a Redacted row, where `visible` answers as with no row. -/
theorem masked_list_tells_redacted :
    visibleMasked declR t4 noDB aGet [] [⟨1, 7, true⟩] ≠ visibleMasked declR t4 noDB aGet [] [] ∧
    visible declR t4 noDB aGet [] [⟨1, 7, true⟩] = visible declR t4 noDB aGet [] [] := by
  refine ⟨by simp [visibleMasked], ?_⟩
  decide +kernel

end Redacted

end Z0laws.Settings

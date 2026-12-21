import Mathlib.Tactic

/-!
# SigningKeys: the moves of the signing keys of `contrib/identity`

The table `signing_keys`: a key goes `next`, `active`, `retired` and never back; its kid, algorithm, keys and
`not_before` never change (trigger `signing_key_life`); one `next` and one `active` key per algorithm (unique index
`signing_keys_one_live`). `Sign` reads the active key of the algorithm at each call; the JWKS lists the next and active
keys and every retired key until its `retire_at`, with a `Cache-Control` max-age = `identity.keys.jwks_max_age` in force
when it is served. SET opens two API actions judged by the rows of the app's `signing_keys` table: create (`POST {"alg"}`:
a next key, `not_before` by the rule of law 2) and the move `rotate` (next to active; its Hook queues the step `retire` of
the active key with `retire_at` = the instant + `identity.keys.retired_window` read now). Core judges the queued step as
a request of its own (`runQueue`: its own hook, rule and scope): the rows see `Move "retire"` with `Outer` = the rotate.
A request `retire` with no rotate `Outer`, a PATCH and a delete are refused by the Hook. `Module.AddNextKey`,
`Module.Rotate` and the start (`first`: an active key for an algorithm with none) are the module's own writes: `z0.Do(AsModule(z0_identity))`, judged by the rows the app writes for the module (`Cfg.mod`), never
outside them.

Model. Per algorithm a `Slot`: the next key, the active key, the retired keys with their `retire_at`. The index is the
type (at most one next and one active key per algorithm): "exactly one active key" is `active.isSome`. A `Key` holds
its kid, algorithm, `not_before` (`nb`) and two ghosts: `born` (when it entered the JWKS) and `boot` (made by the start).
The rows in force are any predicate `pol` over the actor, the action, its `Outer` action and the key row (`Cond3.judge`
of the app's table; every law holds for every `pol`). A client's fetch of the JWKS is an event: the ghost `held` keeps
each fetch's instant, the max-age it announced and the keys it listed; the client may hold it until instant + max-age.
`hold` is real state the Go keeps: the horizon `H`, the largest `L + v` over every change at `L` of `jwks_max_age` away
from a value `v`. Each event carries its instant `t`; a step with `t` before the last one is no schedule (the clock never
goes back: a world hypothesis, not a Go check). `Cfg` holds the design; each `false` flag is z0, each `true` one a
weakened design used by a control.

Laws (per event; (2) and (4) also over runs).
1. `active_stays`: a step never leaves an algorithm that had an active key without one (rotate is one transaction).
2. `key_kept`: a step keeps every key, with its kid, algorithm and `not_before`; `create_publishes`: create fixes
   `not_before` = max (instant + max-age in force) `H`; `signs_after_published`: in every reachable state the key that
   signs at `t` has `not_before` ≤ `t` and, unless it is the start key, is listed in every JWKS a client may still hold
   at `t`, whatever the max-age was or became (a lowered `jwks_max_age` included).
3. `retire_only_by_rotate`: a key leaves `active` only in a rotate (API, allowed by the rows in force: `rotate` on the
   next key and `retire` under `Outer` = rotate on the active key; or the operator's), which makes the next key active
   and retires the old one with `retire_at` = instant + window in force; `rotate_judged_with_step`: an API rotate is
   accepted iff the rows allow `rotate` on the next key and `retire` (`Outer` = rotate) on the active key.
4. `retired_kept`: a step keeps every retired key with its `retire_at`; `verifiable_until`: after any run, a retired
   key is in the JWKS at every instant before the `retire_at` fixed at its rotate.
5. `no_row_refuses`: under rows that allow nothing, every API event on the keys is refused.
5'. `module_needs_its_row`: every committed event of the module was let in by the module's row for that
   action on that key (the rotate also by the row for its queued `retire` under `Outer` = rotate); under rows that
   allow nothing every event on the keys, the module's included, is refused, and the start fails naming each of the
   three rows (`needs`). `module_row_rotates`: `AddNextKey` is the API create and `Rotate` the API rotate of the
   module's request (so laws 1 to 4 cover them as any event), and with the rows let in the start passes its check.
   `start_restarts`: with the rows let in and an active key already there (a restart, a second replica) the start is
   ok and changes nothing; under rows that allow nothing that restart still fails naming the three rows. The law
   says `.error needs` for any content of `needs`: WHICH three rows the start asks for is carried by the control
   `module_row_needs_retire` (it pins the retire row under a rotate `Outer`), not by law 5'.
Witnesses: `rotate_witness`, `lowered_age_witness`, `window_witness`, `retire_row_bound_to_rotate`,
`module_row_witness` (5': under the module's row the start, `AddNextKey` and `Rotate` sign kid 8; the API is refused),
`restart_witness` (5': a second start is ok and kid 7 still signs; the first-key step alone, the start before the
fix, is refused there; under deny-all the restart names the three rows).
Controls: `retire_alone_breaks` (1, 3), `age_at_rotate_breaks` and `lowered_age_breaks` (2), `exempt_step_breaks` (3),
`patch_breaks` (4), `allow_all_rotates` (5: drop "no row" and the same rotate passes), `operator_outside_breaks` (5':
the design before G1, `opOutside`: under deny-all rows the operator's path still rotates), `module_row_needs_retire`
(5': without the row for the queued `retire` the start names it missing and `Rotate` is refused).

True by construction (no proof content beyond the model's shape):
- "at most one next and one active key per algorithm" is the type `Option`, i.e. the unique index;
- in `key_kept` the fields of a key never change because no event rebuilds a `Key`: the model's key is immutable, the
  trigger `signing_key_life` is what makes the Go's so; the law's content is that no event drops a key;
- `no_row_refuses`: every API branch of `step` conjoins `s.pol … = true`; its only content is the `Api` classification
  (the settings and a fetch are outside the rows);
- `module_needs_its_row` and `module_row_rotates` likewise read the module's branches; their content is that the
  module's branches are the API's with `p = Cfg.mod` (the queued step included) and the control `opOutside`. The
  module's mark itself (no API principal is `Cfg.mod`) is ModuleWrite's `module_mark_unforgeable`.

The world the Go must make true (P3's tests):
- [ ] create and rotate check the unique index in their transaction (a second next key, two concurrent rotates of
  one algorithm: one wins, 409 or 40001 for the other);
- [ ] rotate is ONE transaction: the retire step queued through `z0.WriterFrom(ctx)` commits with the move or not at all;
  core judges that step by the rows as `retire` with `Outer` = the rotate (`runQueue`); the Hook refuses a `retire`
  with no rotate `Outer`;
- [ ] every key create (`POST /signing_keys`, `AddNextKey`, `firstKey`) sets `not_before` = max (`t` + the max-age
  last seen, `signing_horizon.max_age_ms`, read by the trigger) `H`: the value the JWKS last announced, which is the
  model's max-age in force at a fetch; `H` is kept monotone. The setting's own transaction writes no horizon: the one
  writer of `H` is `horizon`, run first in the transaction of each JWKS fetch, of `addNextKey` and of `rotateKey`; it
  reads the stored value, and only when the value it sees differs (the fetch's write branch; the read-only branch sees
  it unchanged and writes nothing) raises `H` to the later of itself and `now()` plus the value last seen. The model's
  change at `L` from `v` is that first sight of the new value (its `L` is no earlier than the setting's commit, and
  every answer that announced `v` came before it, because each answer runs `horizon` first), so `H` ≥ `L + v` as the
  model asks; rotate compares the stored
  `not_before` with `Request.At` (the API) or `now()` (the operator), never with a max-age read at the rotate; rotate
  reads `identity.keys.retired_window` once;
- [ ] the JWKS response announces `Cache-Control: max-age` = the `jwks_max_age` in force when served, never more (no
  proxy or CDN in front of it keeps it longer);
- [ ] a fetch is a read: it writes nothing but the horizon row, and only when the stored value
  seen differs from the one it announces. Its read of `signing_horizon` and of the keys is ONE `REPEATABLE READ READ
  ONLY` snapshot when the stored value equals the one announced (the fetch event of this model: the keys of one
  state, nothing written); otherwise one SERIALIZABLE transaction that writes the horizon and reads the keys, as
  before. A SERIALIZABLE transaction that writes nothing reads one snapshot too and only adds aborts; its one extra
  promise, no read-only anomaly, the fetch does not need: no law reads two writers' effects against each other in
  it, and a key, once committed, is listed by every later snapshot until its `retire_at`. Test: a fetch whose stored
  value equals the setting writes no row and takes no SIRead lock (`pg_locks`); after a change of the setting the next
  fetch writes the horizon;
- [ ] the `REPEATABLE READ READ ONLY` fetch is sound only because every transaction that writes `signing_horizon` is
  SERIALIZABLE and reads, before it writes, the key rows a fetch lists, and every key insert or rotate (`POST
  /signing_keys`, `addNextKey`, `firstKey`, `rotateKey`) reads `signing_horizon` in its own transaction (the trigger
  of `signing_keys`). A writer of the horizon that read no key could commit before a create that read the old
  horizon, and a read-only fetch between their commits would announce the new value without listing the key, against
  `signs_after_published` (the read-only anomaly). Tests: every writer of the horizon is SERIALIZABLE and reads the
  keys (`TestEveryWriterOfTheHorizonIsSerializableAndReadsTheKeys`); a create held after its horizon read while a
  horizon-writing fetch commits gives one 40001;
- [ ] the API refuses a request `retire` with no rotate `Outer`, a PATCH of any member, and a delete; no path sets
  `deleted_at` of a key and no path runs a hard `DELETE` of a key row (`signing_key_life` guards INSERT and UPDATE, and
  `signing_key_kept`, `BEFORE DELETE`, runs it on a `DELETE`, which it refuses: `identity.sql`; closed. A
  deleted active key would leave its algorithm with none, against `active_stays`, `key_kept` and `verifiable_until`);
- [ ] `retire_at` of a key never changes once set: the trigger `signing_key_life` refuses it (`Z0S05`, with kid, alg,
  the keys and `not_before`); the model has no such event outside the control `patchRetire`;
- [ ] the clock of the instants is monotone across instances (one database clock, or `Request.At` taken from it);
- [ ] `AddNextKey` is `tx.Create` and `Rotate` `tx.Move("rotate")` in `z0.Do(AsModule(z0_identity))`; the
  first key is made in `z0.WithStart`, after a check that the app has a row for the module on `signing_keys` create,
  rotate and retire-under-rotate: an app without one fails to start, naming each missing row (a test with deny-all
  rows and one with the retire row dropped); with the rows, the first key and a rotate leave outbox rows and run the
  Hook `rotate` (`signing.go:146`), the queued `retire` judged with the module's request and `Outer` = the rotate.
- [ ] the rows check runs on EVERY start, not only when the first key is made: a restart (or a second
  replica) with a key already active and every row present starts and changes nothing; a restart under deny-all rows
  fails loudly, naming the three rows (a test of each).
- [ ] the rows can change after the start (`setRows`): a refused `AddNextKey` or `Rotate`, the scheduled
  rotate included, returns an error and is logged, never a nil skip (the model's `none` cannot tell the two apart);
  a test drops the rotate row after the start and `Rotate` errors.

Records. `missing` is evaluated on the would-be first key `⟨k, a, t, t, true⟩`: a row conditioned on
record fields could pass the start check and refuse a later rotate; the Go-must above makes that refusal loud.
The KEK rewrap (core's one rewrap of every Secret field, `Sealed`) and the CLI `z0identity` are not events of the module here: law 5' covers
`AddNextKey`, `Rotate` and the start only.

Not modelled: the instant of an event against its serial place (low, older than the change):
an event's instant is its transaction's `now()`, its BEGIN, while its place in the serial order is near its commit,
so a create that began at `L` and committed after a fetch that began at `f > L` (the fetch did not list it) fixes
`not_before = L + max-age`, and the fetch's client may hold its answer until `f + max-age`: the key may sign in that
gap, as wide as the create's transaction; the clock hypothesis ("a step with `t` before the last one is no
schedule") excludes it; the KEK seal of the private key (`Sealed`); the kid's randomness (no two keys share a kid); the life of
a token signed by a key against `retired_window` (the window's documented bound); the outbox row of `rotate`; which
kinds or principals the rows allow (data); a client that refetches on an unknown kid (law 2 holds without it). The
start key (`first`) signs at once: a client holding a JWKS fetched before the start does not list it until its cache
expires; law 2 excludes it (`boot`).
-/

namespace Z0laws.SigningKeys

abbrev T := ℕ
abbrev Alg := ℕ
abbrev Kid := ℕ
abbrev Actor := ℕ

/-- A key row: kid, algorithm, `not_before`, and the ghosts `born` (published) and `boot` (made by the start). -/
structure Key where
  kid : Kid
  alg : Alg
  nb : T
  born : T
  boot : Bool
deriving DecidableEq

inductive Act | create | rotate | retire | patch
deriving DecidableEq

/-- One algorithm: the next key, the active key, the retired keys with their `retire_at`. -/
structure Slot where
  next : Option Key := none
  active : Option Key := none
  retired : List (Key × T) := []

/-- The rows in force: may this actor do this action, under this `Outer` action, on this key row. -/
abbrev Pol := Actor → Act → Option Act → Key → Bool

/-- A client's fetch of the JWKS: its instant, the max-age announced, the slots served. -/
abbrev Fetch := T × T × (Alg → Slot)

structure St where
  slot : Alg → Slot
  now : T
  /-- `identity.keys.jwks_max_age` -/
  maxAge : T
  /-- `identity.keys.retired_window` -/
  window : T
  pol : Pol
  /-- the horizon `H` the Go keeps: the largest `L + v` over every change at `L` of the max-age away from `v` -/
  hold : T
  /-- ghost: every fetch of the JWKS so far -/
  held : List Fetch

/-- The design: `algs` the module signs with; every flag `false` is z0. -/
structure Cfg where
  algs : Alg → Bool
  /-- control: rotate reads the max-age in force instead of the stored `not_before` -/
  ageAtRotate : Bool := false
  /-- control: create sets `not_before` from the max-age in force only, ignoring `H` -/
  nbNoHold : Bool := false
  /-- control: a request `retire` of its own (no `Outer`) is accepted when a row allows it -/
  retireAlone : Bool := false
  /-- control: a PATCH of `retire_at` is accepted when a row allows it -/
  patchRetire : Bool := false
  /-- control: the queued step `retire` is exempt from the rows (judged only through the rotate) -/
  exemptStep : Bool := false
  /-- the module's request (`AsModule` of `z0_identity`, ModuleWrite): an actor of the rows no API principal is -/
  mod : Actor := 99
  /-- control (the design before G1): the start, `AddNextKey` and `Rotate` run outside the rows -/
  opOutside : Bool := false

inductive Ev
  | create (p : Actor) (k : Kid) (a : Alg) (t : T)
  | rotate (p : Actor) (a : Alg) (t : T)
  | retire (p : Actor) (a : Alg) (t : T)
  | patch (p : Actor) (a : Alg) (k : Kid) (v t : T)
  | opAdd (k : Kid) (a : Alg) (t : T)
  | opRotate (a : Alg) (t : T)
  | first (k : Kid) (a : Alg) (t : T)
  | fetch (t : T)
  | setAge (v t : T)
  | setWindow (v : T)
  | setRows (q : Pol)

def upd (f : Alg → Slot) (a : Alg) (v : Slot) : Alg → Slot := fun b => if b = a then v else f b

def put (s : St) (a : Alg) (sl : Slot) (t : T) : St := { s with slot := upd s.slot a sl, now := t }

/-- The `not_before` of a key published at `t`: max (`t` + max-age in force) `H` (z0), or the control's. -/
def nbAt (g : Cfg) (s : St) (t : T) : T := if g.nbNoHold then t + s.maxAge else max (t + s.maxAge) s.hold

/-- A new next key published at `t`. -/
def fresh (g : Cfg) (s : St) (k : Kid) (a : Alg) (t : T) : Key := ⟨k, a, nbAt g s t, t, false⟩

/-- The rotate of `a` to `x`: the old active key retired with `retire_at` = `t` + window in force. -/
def rotSlot (s : St) (a : Alg) (x : Key) (t : T) : Slot :=
  { next := none, active := some x,
    retired := ((s.slot a).active.map (fun y => (y, t + s.window))).toList ++ (s.slot a).retired }

def ready (g : Cfg) (s : St) (x : Key) (t : T) : Bool :=
  if g.ageAtRotate then decide (x.born + s.maxAge ≤ t) else decide (x.nb ≤ t)

/-- The queued step: judged by the rows as `retire` with `Outer` = rotate (z0), or exempt (control). -/
def stepOK (g : Cfg) (s : St) (p : Actor) (a : Alg) : Bool :=
  g.exemptStep || (match (s.slot a).active with | some y => s.pol p .retire (some .rotate) y | none => true)

def step (g : Cfg) (s : St) : Ev → Option St
  | .create p k a t =>
    if s.now ≤ t ∧ g.algs a = true ∧ (s.slot a).next = none ∧ s.pol p .create none (fresh g s k a t) = true
    then some (put s a { s.slot a with next := some (fresh g s k a t) } t) else none
  | .rotate p a t =>
    match (s.slot a).next with
    | some x =>
      if s.now ≤ t ∧ ready g s x t = true ∧ s.pol p .rotate none x = true ∧ stepOK g s p a = true
      then some (put s a (rotSlot s a x t) t) else none
    | none => none
  | .retire p a t =>
    match (s.slot a).active with
    | some y =>
      if g.retireAlone = true ∧ s.now ≤ t ∧ s.pol p .retire none y = true
      then some (put s a { s.slot a with active := none, retired := (y, t + s.window) :: (s.slot a).retired } t)
      else none
    | none => none
  | .patch p a k v t =>
    match (s.slot a).retired.find? (fun yr => yr.1.kid = k) with
    | some (y, _) =>
      if g.patchRetire = true ∧ s.now ≤ t ∧ s.pol p .patch none y = true
      then some (put s a { s.slot a with
        retired := (s.slot a).retired.map (fun yr => if yr.1.kid = k then (yr.1, v) else yr) } t)
      else none
    | none => none
  | .opAdd k a t =>
    if s.now ≤ t ∧ g.algs a = true ∧ (s.slot a).next = none
    then (if g.opOutside = true ∨ s.pol g.mod .create none (fresh g s k a t) = true
      then some (put s a { s.slot a with next := some (fresh g s k a t) } t) else none) else none
  | .opRotate a t =>
    match (s.slot a).next with
    | some x => if s.now ≤ t ∧ ready g s x t = true
      then (if g.opOutside = true ∨ (s.pol g.mod .rotate none x = true ∧ stepOK g s g.mod a = true)
        then some (put s a (rotSlot s a x t) t) else none) else none
    | none => none
  | .first k a t =>
    if s.now ≤ t ∧ g.algs a = true ∧ (s.slot a).active = none
    then (if g.opOutside = true ∨ s.pol g.mod .create none ⟨k, a, t, t, true⟩ = true
      then some (put s a { s.slot a with active := some ⟨k, a, t, t, true⟩ } t) else none) else none
  | .fetch t => if s.now ≤ t then some { s with now := t, held := (t, s.maxAge, s.slot) :: s.held } else none
  | .setAge v t =>
    if s.now ≤ t then some { s with maxAge := v, hold := max s.hold (t + s.maxAge), now := t } else none
  | .setWindow v => some { s with window := v }
  | .setRows q => some { s with pol := q }

def run (g : Cfg) : St → List Ev → Option St
  | s, [] => some s
  | s, e :: es => (step g s e).bind (fun s' => run g s' es)

def init (age w : T) (q : Pol) : St := ⟨fun _ => {}, 0, age, w, q, 0, []⟩

def Reach (g : Cfg) (s : St) : Prop := ∃ age w q es, run g (init age w q) es = some s

/-- The key that signs for `a`. -/
def sign (s : St) (a : Alg) : Option Key := (s.slot a).active

/-- The keys of a slot (next, active, retired). -/
def keys (sl : Slot) : List Key := sl.next.toList ++ sl.active.toList ++ sl.retired.map Prod.fst

/-- In the JWKS served at `t`: the next and active keys, a retired key before its `retire_at`. -/
def inJwks (sl : Slot) (t : T) (y : Key) : Bool :=
  decide (sl.next = some y) || decide (sl.active = some y) || sl.retired.any (fun yr => decide (yr.1 = y ∧ t < yr.2))

/-- Every JWKS a client may still hold at `t` (fetched at `f` under max-age `m`, `t < f + m`) lists `x` for `a`. -/
def cachesList (s : St) (a : Alg) (x : Key) (t : T) : Bool :=
  s.held.all (fun e => !decide (t < e.1 + e.2.1) || inJwks (e.2.2 a) e.1 x)

/-- The API events (judged by the rows). -/
def Api : Ev → Prop
  | .create .. | .rotate .. | .retire .. | .patch .. => True
  | _ => False

/-! ## Helpers -/

@[simp] theorem upd_same (f : Alg → Slot) (a : Alg) (v : Slot) : upd f a v a = v := by simp [upd]
@[simp] theorem upd_other (f : Alg → Slot) {a b : Alg} (v : Slot) (h : b ≠ a) : upd f a v b = f b := by
  simp [upd, h]

theorem mem_keys {sl : Slot} {x : Key} :
    x ∈ keys sl ↔ sl.next = some x ∨ sl.active = some x ∨ ∃ r, (x, r) ∈ sl.retired := by
  simp [keys, Option.mem_toList, eq_comm]

/-! ## 1. An algorithm with an active key keeps one -/

/-- Law 1: no event leaves an algorithm that had an active key without one (the index makes it at most one). -/
theorem active_stays {g : Cfg} (hg : g.retireAlone = false) {s s' : St} {e : Ev} (h : step g s e = some s')
    (b : Alg) (hb : ((s.slot b).active).isSome) : ((s'.slot b).active).isSome := by
  cases e with
  | create p k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a <;> simp_all [put]
  | rotate p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a <;> simp_all [put, rotSlot]
    · cases h
  | retire p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h with hc; simp_all
    · cases h
  | patch p a k v t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a <;> simp_all [put]
    · cases h
  | opAdd k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a <;> simp_all [put]
  | opRotate a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a <;> simp_all [put, rotSlot]
    · cases h
  | first k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a <;> simp_all [put]
  | fetch t => simp only [step] at h; split_ifs at h; cases h; exact hb
  | setAge v t => simp only [step] at h; split_ifs at h; cases h; exact hb
  | setWindow v => cases h; exact hb
  | setRows q => cases h; exact hb

/-! ## 2. A key signs only once every JWKS a client may hold lists it -/

/-- Law 2a: every event keeps every key of every algorithm: no key is dropped (they move between next, active and
retired only). -/
theorem key_kept {g : Cfg} {s s' : St} {e : Ev} (h : step g s e = some s') (b : Alg) {x : Key}
    (hx : x ∈ keys (s.slot b)) : x ∈ keys (s'.slot b) := by
  rw [mem_keys] at hx ⊢
  cases e with
  | create p k a t =>
    simp only [step] at h; split_ifs at h with hc; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | rotate p a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hn
      split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp only [put, upd_same, rotSlot]
        rcases hx with hx | hx | ⟨r, hr⟩
        · rw [hn] at hx; cases hx; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨t + s.window, by simp [hx]⟩)
        · exact Or.inr (Or.inr ⟨r, by simp [hr]⟩)
      · simp_all [put]
    · cases h
  | retire p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp only [put, upd_same]
        rcases hx with hx | hx | ⟨r, hr⟩
        · exact Or.inl hx
        · rename_i y0 hy0; rw [hy0] at hx; cases hx
          exact Or.inr (Or.inr ⟨t + s.window, by simp⟩)
        · exact Or.inr (Or.inr ⟨r, by simp [hr]⟩)
      · simp_all [put]
    · cases h
  | patch p a k v t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp only [put, upd_same]
        rcases hx with hx | hx | ⟨r, hr⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · refine Or.inr (Or.inr ⟨if x.kid = k then v else r, List.mem_map.2 ⟨(x, r), hr, ?_⟩⟩)
          by_cases hk : x.kid = k <;> simp [hk]
      · simp_all [put]
    · cases h
  | opAdd k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | opRotate a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hn
      split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp only [put, upd_same, rotSlot]
        rcases hx with hx | hx | ⟨r, hr⟩
        · rw [hn] at hx; cases hx; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨t + s.window, by simp [hx]⟩)
        · exact Or.inr (Or.inr ⟨r, by simp [hr]⟩)
      · simp_all [put]
    · cases h
  | first k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]; tauto
    · simp_all [put]
  | fetch t => simp only [step] at h; split_ifs at h; cases h; exact hx
  | setAge v t => simp only [step] at h; split_ifs at h; cases h; exact hx
  | setWindow v => cases h; exact hx
  | setRows q => cases h; exact hx

/-- Law 2b: an accepted create publishes a next key whose `not_before` is max (the instant plus the max-age in force)
`H`, allowed by the rows in force on that row. -/
theorem create_publishes {g : Cfg} (hg : g.nbNoHold = false) {s s' : St} {p : Actor} {k : Kid} {a : Alg} {t : T}
    (h : step g s (.create p k a t) = some s') :
    (s'.slot a).next = some ⟨k, a, max (t + s.maxAge) s.hold, t, false⟩ ∧
      s.pol p .create none ⟨k, a, max (t + s.maxAge) s.hold, t, false⟩ = true := by
  simp only [step] at h; split_ifs at h with hc; cases h
  have := hc.2.2.2
  simp only [fresh, nbAt, hg] at this ⊢
  exact ⟨by simp [put], by simpa using this⟩

/-- A next or active key of `b` (the keys a JWKS lists whatever the instant). -/
def Live (sl : Slot) (x : Key) : Prop := sl.next = some x ∨ sl.active = some x

/-- What every reachable state keeps: the active key's `not_before` has passed; every held JWKS expires by
max (now + max-age) `H`; a held JWKS that does not list a live non-start key expires by that key's `not_before`. -/
structure Inv (s : St) : Prop where
  live : ∀ b x, (s.slot b).active = some x → x.nb ≤ s.now
  horizon : ∀ e ∈ s.held, e.1 + e.2.1 ≤ max (s.now + s.maxAge) s.hold
  cache : ∀ b x, Live (s.slot b) x → x.boot = false → ∀ e ∈ s.held, x.nb < e.1 + e.2.1 → Live (e.2.2 b) x

theorem inv_init (age w : T) (q : Pol) : Inv (init age w q) :=
  ⟨fun b x hx => by simp [init] at hx, fun e he => by simp [init] at he, fun b x _ _ e he => by simp [init] at he⟩

/-- The horizon bound survives a step that keeps `held` and `maxAge`, `hold` and moves `now` forward. -/
theorem horizon_fwd {s : St} {t : T} (hl : s.now ≤ t)
    (hh : ∀ e ∈ s.held, e.1 + e.2.1 ≤ max (s.now + s.maxAge) s.hold) :
    ∀ e ∈ s.held, e.1 + e.2.1 ≤ max (t + s.maxAge) s.hold :=
  fun e he => (hh e he).trans (max_le_max (Nat.add_le_add_right hl _) le_rfl)

/-- A fresh key published under z0's rule is listed by no held JWKS that outlives its `not_before`. -/
theorem fresh_unheld {g : Cfg} (hn : g.nbNoHold = false) {s : St} {t : T} (hl : s.now ≤ t)
    (hh : ∀ e ∈ s.held, e.1 + e.2.1 ≤ max (s.now + s.maxAge) s.hold) (k : Kid) (a : Alg) :
    ∀ e ∈ s.held, ¬ (fresh g s k a t).nb < e.1 + e.2.1 := by
  intro e he; have := horizon_fwd hl hh e he
  simp only [fresh, nbAt, hn, Bool.false_eq_true, ↓reduceIte]; exact not_lt.2 this

theorem inv_step {g : Cfg} (hg : g.ageAtRotate = false) (hn : g.nbNoHold = false) {s s' : St} {e : Ev}
    (hi : Inv s) (h : step g s e = some s') : Inv s' := by
  obtain ⟨hl, hh, hc⟩ := hi
  cases e with
  | create p k a t =>
    simp only [step] at h; split_ifs at h with hq; cases h
    refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.1 hh, fun b x hx hb e he hlt => ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same] at hx; exact (hl b x hx).trans hq.1
      · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.1
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same, Live] at hx
        rcases hx with hx | hx
        · cases hx; exact absurd hlt (fresh_unheld hn hq.1 hh k b e he)
        · exact hc b x (Or.inr hx) hb e he hlt
      · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
  | rotate p a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hx0
      split_ifs at h with hq; cases h
      refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.1 hh, fun b x hx hb e he hlt => ?_⟩
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same, rotSlot] at hx; cases hx
          have := hq.2.1; simpa [ready, hg, put] using this
        · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.1
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same, rotSlot, Live] at hx
          rcases hx with hx | hx
          · cases hx
          · cases hx; exact hc b _ (Or.inl hx0) hb e he hlt
        · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
    · cases h
  | retire p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h with hq; cases h
      refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.2.1 hh, fun b x hx hb e he hlt => ?_⟩
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same] at hx; cases hx
        · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.2.1
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same, Live] at hx
          rcases hx with hx | hx
          · exact hc b x (Or.inl hx) hb e he hlt
          · cases hx
        · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
    · cases h
  | patch p a k v t =>
    simp only [step] at h
    split at h
    · split_ifs at h with hq; cases h
      refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.2.1 hh, fun b x hx hb e he hlt => ?_⟩
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same] at hx; exact (hl b x hx).trans hq.2.1
        · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.2.1
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same] at hx; exact hc b x hx hb e he hlt
        · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
    · cases h
  | opAdd k a t =>
    simp only [step] at h; split_ifs at h with hq; cases h
    refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.1 hh, fun b x hx hb e he hlt => ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same] at hx; exact (hl b x hx).trans hq.1
      · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.1
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same, Live] at hx
        rcases hx with hx | hx
        · cases hx; exact absurd hlt (fresh_unheld hn hq.1 hh k b e he)
        · exact hc b x (Or.inr hx) hb e he hlt
      · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
  | opRotate a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hx0
      split_ifs at h with hq; cases h
      refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.1 hh, fun b x hx hb e he hlt => ?_⟩
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same, rotSlot] at hx; cases hx
          have := hq.2; simpa [ready, hg, put] using this
        · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.1
      · by_cases hba : b = a
        · subst hba; simp only [put, upd_same, rotSlot, Live] at hx
          rcases hx with hx | hx
          · cases hx
          · cases hx; exact hc b _ (Or.inl hx0) hb e he hlt
        · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
    · cases h
  | first k a t =>
    simp only [step] at h; split_ifs at h with hq; cases h
    refine ⟨fun b x hx => ?_, horizon_fwd (s := s) hq.1 hh, fun b x hx hb e he hlt => ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same] at hx; cases hx; exact le_rfl
      · simp only [put, upd_other _ _ hba] at hx; exact (hl b x hx).trans hq.1
    · by_cases hba : b = a
      · subst hba; simp only [put, upd_same, Live] at hx
        rcases hx with hx | hx
        · exact hc b x (Or.inl hx) hb e he hlt
        · cases hx; cases hb
      · simp only [put, upd_other _ _ hba] at hx; exact hc b x hx hb e he hlt
  | fetch t =>
    simp only [step] at h; split_ifs at h with hq; cases h
    refine ⟨fun b x hx => (hl b x hx).trans hq, fun e he => ?_, fun b x hx hb e he hlt => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact le_max_left _ _
      · exact (hh e he).trans (max_le_max (Nat.add_le_add_right hq _) le_rfl)
    · rcases List.mem_cons.1 he with rfl | he
      · exact hx
      · exact hc b x hx hb e he hlt
  | setAge v t =>
    simp only [step] at h; split_ifs at h with hq; cases h
    refine ⟨fun b x hx => (hl b x hx).trans hq, fun e he => ?_, hc⟩
    exact (hh e he).trans (max_le (le_max_of_le_right (le_max_of_le_right (Nat.add_le_add_right hq _)))
      (le_max_of_le_right (le_max_left _ _)))
  | setWindow v => cases h; exact ⟨hl, hh, hc⟩
  | setRows q => cases h; exact ⟨hl, hh, hc⟩

theorem inv_run {g : Cfg} (hg : g.ageAtRotate = false) (hn : g.nbNoHold = false) :
    ∀ (es : List Ev) {s s' : St}, Inv s → run g s es = some s' → Inv s'
  | [], _, _, hi, h => by cases h; exact hi
  | e :: es, s, s', hi, h => by
    simp only [run] at h
    cases hs : step g s e with
    | none => simp [hs] at h
    | some s₁ => simp only [hs, Option.bind_some] at h; exact inv_run hg hn es (inv_step hg hn hi hs) h

/-- Law 2 (headline): in every reachable state, the key that signs for `a` at any instant `t` not before the last
event has `not_before` ≤ `t`, and (unless it is the start key) every JWKS a client fetched at `f` under the max-age `m`
announced then and may still hold at `t` (`t < f + m`) lists it: a client that cached the JWKS can verify, whatever
the max-age was when it fetched and whatever it became later. -/
theorem signs_after_published {g : Cfg} (hg : g.ageAtRotate = false) (hn : g.nbNoHold = false) {s : St}
    (hr : Reach g s) {a : Alg} {x : Key} (hs : sign s a = some x) {t : T} (ht : s.now ≤ t) :
    x.nb ≤ t ∧ (x.boot = false → ∀ f m sl, (f, m, sl) ∈ s.held → t < f + m → inJwks (sl a) f x = true) := by
  obtain ⟨age, w, q, es, h⟩ := hr
  have hi := inv_run hg hn es (inv_init age w q) h
  have hnb := (hi.live a x hs).trans ht
  refine ⟨hnb, fun hb f m sl he hlt => ?_⟩
  rcases hi.cache a x (Or.inr hs) hb (f, m, sl) he (lt_of_le_of_lt hnb hlt) with hx | hx <;>
    simp only at hx <;> simp [inJwks, hx]

/-! ## 3. A key retires only as the step of a rotate, judged by the rows under it -/

/-- Law 3 (headline): a key leaves `active` only in a rotate of its algorithm, the API's (allowed by the rows in
force: `rotate` on the next key and `retire` with `Outer` = rotate on the leaving key) or the operator's; the rotate
makes the next key active and retires the old one with `retire_at` = its instant + the window in force. -/
theorem retire_only_by_rotate {g : Cfg} (hg : g.retireAlone = false) (hx : g.exemptStep = false) {s s' : St} {e : Ev}
    (h : step g s e = some s') {b : Alg} {y : Key} (hy : (s.slot b).active = some y)
    (hy' : (s'.slot b).active ≠ some y) :
    ∃ t x, (s.slot b).next = some x ∧ (s'.slot b).active = some x ∧ (y, t + s.window) ∈ (s'.slot b).retired ∧
      ((∃ p, e = .rotate p b t ∧ s.pol p .rotate none x = true ∧ s.pol p .retire (some .rotate) y = true) ∨
        e = .opRotate b t) := by
  cases e with
  | create p k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | rotate p a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hn
      split_ifs at h with hc; cases h
      by_cases hba : b = a
      · subst hba
        have hst := hc.2.2.2; simp only [stepOK, hx, hy, Bool.false_or] at hst
        exact ⟨t, x0, hn, by simp [put, rotSlot], by simp [put, rotSlot, hy], Or.inl ⟨p, rfl, hc.2.2.1, hst⟩⟩
      · simp_all [put]
    · cases h
  | retire p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h with hc; simp_all
    · cases h
  | patch p a k v t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp_all [put]
      · simp_all [put]
    · cases h
  | opAdd k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | opRotate a t =>
    simp only [step] at h
    split at h
    · rename_i x0 hn
      split_ifs at h with hc; cases h
      by_cases hba : b = a
      · subst hba
        exact ⟨t, x0, hn, by simp [put, rotSlot], by simp [put, rotSlot, hy], Or.inr rfl⟩
      · simp_all [put]
    · cases h
  | first k a t =>
    simp only [step] at h; split_ifs at h with hc; cases h
    by_cases hba : b = a
    · subst hba; simp_all
    · simp_all [put]
  | fetch t => simp only [step] at h; split_ifs at h; cases h; exact absurd hy hy'
  | setAge v t => simp only [step] at h; split_ifs at h; cases h; exact absurd hy hy'
  | setWindow v => cases h; exact absurd hy hy'
  | setRows q => cases h; exact absurd hy hy'

/-- Law 3b: an API rotate is accepted exactly when the next key exists, its `not_before` has passed, the rows in force
allow `rotate` on it, and they allow `retire` with `Outer` = rotate on the active key if there is one (core judges the
queued step as a request of its own). -/
theorem rotate_judged_with_step {g : Cfg} (hx : g.exemptStep = false) (ha : g.ageAtRotate = false) (s : St)
    (p : Actor) (a : Alg) (t : T) :
    (step g s (.rotate p a t)).isSome = true ↔
      ∃ x, (s.slot a).next = some x ∧ s.now ≤ t ∧ x.nb ≤ t ∧ s.pol p .rotate none x = true ∧
        ∀ y, (s.slot a).active = some y → s.pol p .retire (some .rotate) y = true := by
  have hst : stepOK g s p a = true ↔ ∀ y, (s.slot a).active = some y → s.pol p .retire (some .rotate) y = true := by
    simp only [stepOK, hx, Bool.false_or]
    split <;> simp_all
  simp only [step]
  split
  · rename_i x hn
    split_ifs with hc
    · simp only [Option.isSome_some, true_iff]
      exact ⟨x, hn, hc.1, by simpa [ready, ha] using hc.2.1, hc.2.2.1, hst.1 hc.2.2.2⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro x' hx' h1 h2 h3 h4
      rw [hn] at hx'; cases hx'
      exact hc ⟨h1, by simp [ready, ha, h2], h3, hst.2 h4⟩
  · rename_i hn
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx; rw [hn] at hx; cases hx

/-! ## 4. A retired key stays in the JWKS until the `retire_at` fixed at its rotate -/

/-- Law 4a: every event keeps every retired key with its `retire_at`. -/
theorem retired_kept {g : Cfg} (hg : g.patchRetire = false) {s s' : St} {e : Ev} (h : step g s e = some s')
    {b : Alg} {y : Key} {r : T} (hm : (y, r) ∈ (s.slot b).retired) : (y, r) ∈ (s'.slot b).retired := by
  cases e with
  | create p k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | rotate p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp_all [put, rotSlot]
      · simp_all [put]
    · cases h
  | retire p a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp_all [put]
      · simp_all [put]
    · cases h
  | patch p a k v t =>
    simp only [step] at h
    split at h
    · split_ifs at h with hc; simp_all
    · cases h
  | opAdd k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | opRotate a t =>
    simp only [step] at h
    split at h
    · split_ifs at h; cases h
      by_cases hba : b = a
      · subst hba; simp_all [put, rotSlot]
      · simp_all [put]
    · cases h
  | first k a t =>
    simp only [step] at h; split_ifs at h; cases h
    by_cases hba : b = a
    · subst hba; simp_all [put]
    · simp_all [put]
  | fetch t => simp only [step] at h; split_ifs at h; cases h; exact hm
  | setAge v t => simp only [step] at h; split_ifs at h; cases h; exact hm
  | setWindow v => cases h; exact hm
  | setRows q => cases h; exact hm

/-- Law 4 (headline): after any run, a key retired with `retire_at` `r` is in the JWKS at every instant before `r`,
whatever the window, the max-age or the rows became. -/
theorem verifiable_until {g : Cfg} (hg : g.patchRetire = false) :
    ∀ (es : List Ev) {s s' : St} {b : Alg} {y : Key} {r t : T}, run g s es = some s' →
      (y, r) ∈ (s.slot b).retired → t < r → inJwks (s'.slot b) t y = true
  | [], _, _, _, _, _, _, h, hm, ht => by
    cases h; simp only [inJwks, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact Or.inr ⟨_, hm, rfl, ht⟩
  | e :: es, s, s', b, y, r, t, h, hm, ht => by
    simp only [run] at h
    cases hs : step g s e with
    | none => simp [hs] at h
    | some s₁ => simp only [hs, Option.bind_some] at h; exact verifiable_until hg es h (retired_kept hg hs hm) ht

/-! ## 5. Without a row, no key changes; the module's path goes through the rows -/

/-- Law 5: under rows that allow nothing, every API event on the keys (create, rotate, a retire, a PATCH) is refused,
in every design. -/
theorem no_row_refuses (g : Cfg) {s : St} (hp : s.pol = fun _ _ _ _ => false) {e : Ev} (he : Api e) :
    step g s e = none := by
  cases e <;> simp only [Api] at he <;> simp only [step, hp]
  · simp
  · split <;> simp
  · split <;> simp
  · split <;> simp

/-- The module's events: the start's first key, `AddNextKey`, `Rotate`. -/
def Op : Ev → Prop
  | .opAdd .. | .opRotate .. | .first .. => True
  | _ => False

/-- The rows the module needs (Go: its `Need`s): create, rotate, and `retire` under a rotate `Outer`. -/
def needs : List (Act × Option Act) := [(.create, none), (.rotate, none), (.retire, some .rotate)]

/-- The needs the rows in force refuse to the module on key row `y`. -/
def missing (g : Cfg) (s : St) (y : Key) : List (Act × Option Act) := needs.filter fun n => !s.pol g.mod n.1 n.2 y

/-- The start (`z0.WithStart`): on EVERY start (a restart and a second replica included) it checks the module's rows
on the key it would make and fails naming each missing one; then, if the algorithm already has an active key, it
changes nothing (a restart); else it makes the first key (`first`), and fails if that step is refused. -/
def start (g : Cfg) (s : St) (k : Kid) (a : Alg) (t : T) : Except (List (Act × Option Act)) St :=
  match missing g s ⟨k, a, t, t, true⟩ with
  | [] => if (s.slot a).active.isSome then .ok s else match step g s (.first k a t) with
    | some s' => .ok s'
    | none => .error []
  | m => .error m

/-- Law 5' (`module_needs_its_row`): "deny-all rows refuse the start and the operator, loudly". In z0 every committed
event of the module was let in by the module's own row for that action on that key row (the rotate also by the row
for its queued `retire` under `Outer` = rotate on the active key); under rows that allow nothing every event on the
keys, the API's and the module's, is refused, and the start fails naming each of the three rows. -/
theorem module_needs_its_row (g : Cfg) (hg : g.opOutside = false) (s : St) :
    (∀ k a t s', step g s (.opAdd k a t) = some s' → s.pol g.mod .create none (fresh g s k a t) = true) ∧
    (∀ a t s', step g s (.opRotate a t) = some s' →
      ∃ x, (s.slot a).next = some x ∧ s.pol g.mod .rotate none x = true ∧ stepOK g s g.mod a = true) ∧
    (∀ k a t s', step g s (.first k a t) = some s' → s.pol g.mod .create none ⟨k, a, t, t, true⟩ = true) ∧
    (s.pol = (fun _ _ _ _ => false) → (∀ e, Api e ∨ Op e → step g s e = none) ∧
      ∀ k a t, start g s k a t = .error needs) := by
  refine ⟨fun k a t s' h => ?_, fun a t s' h => ?_, fun k a t s' h => ?_, fun hp => ⟨fun e he => ?_, fun k a t => ?_⟩⟩
  · simp only [step, hg] at h; split_ifs at h with h1 h2 <;> simp_all
  · simp only [step, hg] at h
    split at h
    · rename_i x hx; split_ifs at h with h1 h2 <;> simp_all
    · cases h
  · simp only [step, hg] at h; split_ifs at h with h1 h2 <;> simp_all
  · rcases he with he | he
    · exact no_row_refuses g hp he
    · cases e <;> simp only [Op] at he <;> simp only [step, hp, hg]
      · simp
      · split <;> simp
      · simp
  · simp [start, missing, needs, hp]

/-- Law 5' (`module_row_rotates`): "with the app's row the start and rotate pass through the engine": in z0
`AddNextKey` IS the API create and `Rotate` IS the API rotate of the module's request (the same guards, the queued
`retire` judged as the module's), so laws 1 to 4, which hold for every event, hold for them as for the API's. With the
rows let in, the start passes its check. -/
theorem module_row_rotates (g : Cfg) (hg : g.opOutside = false) (s : St) :
    (∀ k a t, step g s (.opAdd k a t) = step g s (.create g.mod k a t)) ∧
    (∀ a t, step g s (.opRotate a t) = step g s (.rotate g.mod a t)) ∧
    (∀ k a t, missing g s ⟨k, a, t, t, true⟩ = [] → (s.slot a).active = none →
      start g s k a t = match step g s (.first k a t) with | some s' => .ok s' | none => .error []) := by
  refine ⟨fun k a t => ?_, fun a t => ?_, fun k a t hm ha => by simp only [start, hm, ha, Option.isSome_none,
    Bool.false_eq_true, if_false]⟩
  · simp only [step, hg]; split_ifs <;> simp_all
  · simp only [step, hg]
    split
    · split_ifs <;> simp_all
    · rfl

/-- Law 5' (`start_restarts`): "a restart, or a second replica, starts": with every row of the module present and an
active key already there, the start is ok and changes nothing; and the rows check runs on it all the same, so under
rows that allow nothing a restart still fails naming each of the three rows. -/
theorem start_restarts (g : Cfg) (s : St) (k : Kid) (a : Alg) (t : T) (ha : (s.slot a).active.isSome = true) :
    (missing g s ⟨k, a, t, t, true⟩ = [] → start g s k a t = .ok s) ∧
    (s.pol = (fun _ _ _ _ => false) → start g s k a t = .error needs) := by
  refine ⟨fun hm => by simp only [start, hm, ha, if_true], fun hp => by simp [start, missing, needs, hp]⟩

/-! ## Witnesses and controls -/

/-- The module signs with algorithm 1 only. -/
def g0 : Cfg := { algs := fun a => a == 1 }
def allowAll : Pol := fun _ _ _ _ => true
def denyAll : Pol := fun _ _ _ _ => false
/-- Rows that allow `create` and `rotate` only. -/
def rotOnly : Pol := fun _ c _ _ => c == .create || c == .rotate
/-- Rows that allow `create`, `rotate`, and `retire` only with `Outer` = rotate. -/
def rotStep : Pol := fun _ c o _ => c == .create || c == .rotate || (c == .retire && o == some .rotate)
/-- The start key (kid 7), the next key (kid 8) published at 0 under max-age 10. -/
def k7 : Key := ⟨7, 1, 0, 0, true⟩
def k8 : Key := ⟨8, 1, 10, 0, false⟩

/-- Witness (1, 3): a start, a create and a rotate at 10 under max-age 10 and window 5: kid 8 signs, kid 7 is retired
with `retire_at` 15. -/
theorem rotate_witness :
    (run g0 (init 10 5 allowAll) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10]).map
      (fun s => (sign s 1, (s.slot 1).retired)) = some (some k8, [(k7, 15)]) := by decide

/-- Witness (2): a client fetches at 0 under max-age 100; the max-age is lowered to 10 at 0, then kid 8 is created
at 0: its `not_before` is 100 (`H`), so a rotate at 10 is refused and one at 100 signs, listed by every held JWKS.
A create at 100, once `H` is past, takes the lowered value: `not_before` 110. -/
theorem lowered_age_witness :
    run g0 (init 100 5 allowAll) [.first 7 1 0, .fetch 0, .setAge 10 0, .create 0 8 1 0, .rotate 0 1 10] = none ∧
    (run g0 (init 100 5 allowAll) [.first 7 1 0, .fetch 0, .setAge 10 0, .create 0 8 1 0, .rotate 0 1 100]).map
      (fun s => (sign s 1, cachesList s 1 ⟨8, 1, 100, 0, false⟩ 100)) = some (some ⟨8, 1, 100, 0, false⟩, true) ∧
    (run g0 (init 100 5 allowAll) [.first 7 1 0, .fetch 0, .setAge 10 0, .create 0 8 1 100]).map
      (fun s => (s.slot 1).next) = some (some ⟨8, 1, 110, 100, false⟩) := by decide

/-- Witness (4): retired at 10 under window 5, the window lowered to 0 after: kid 7 is in the JWKS at 14, not at 15. -/
theorem window_witness :
    (run g0 (init 10 5 allowAll) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10, .setWindow 0]).map
      (fun s => (inJwks (s.slot 1) 14 k7, inJwks (s.slot 1) 15 k7)) = some (true, false) := by decide

/-- Witness (3): rows that allow `retire` only under a rotate `Outer` accept the rotate, and refuse a `retire` of its
own even in the design that would otherwise take it. -/
theorem retire_row_bound_to_rotate :
    (run g0 (init 10 5 rotStep) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10]).map (fun s => sign s 1) =
      some (some k8) ∧
    run { g0 with retireAlone := true } (init 10 5 rotStep) [.first 7 1 0, .retire 0 1 1] = none := by decide

/-- Control (5, the design before G1): the start, `AddNextKey` and `Rotate` outside the rows. Under rows that allow
nothing the API rotate is refused but the operator's path still rotates; z0 (`g0`) refuses the same run. -/
theorem operator_outside_breaks :
    run { g0 with opOutside := true } (init 10 5 denyAll) [.first 7 1 0, .opAdd 8 1 0, .rotate 0 1 10] = none ∧
    (run { g0 with opOutside := true } (init 10 5 denyAll) [.first 7 1 0, .opAdd 8 1 0, .opRotate 1 10]).map
      (fun s => sign s 1) = some (some k8) ∧
    run g0 (init 10 5 denyAll) [.first 7 1 0, .opAdd 8 1 0, .opRotate 1 10] = none := by decide

/-- The app's rows for the module (actor 99 = `$request.handler eq z0_identity`): create, rotate, and `retire` under a
rotate `Outer`; nothing for any other actor. -/
def modRow : Pol := fun p c o _ => p == 99 && (c == .create || c == .rotate || (c == .retire && o == some .rotate))

/-- Witness (5'): under the module's row the start makes kid 7, `AddNextKey` kid 8, `Rotate` makes kid 8 sign and
retires kid 7 at 15; the API (actor 0) is refused a create under the same rows. -/
theorem module_row_witness :
    (match start g0 (init 10 5 modRow) 7 1 0 with
      | .ok s => (run g0 s [.opAdd 8 1 0, .opRotate 1 10]).map (fun s => (sign s 1, (s.slot 1).retired))
      | .error _ => none) = some (some k8, [(k7, 15)]) ∧
    run g0 (init 10 5 modRow) [.first 7 1 0, .create 0 8 1 0] = none := by decide

/-- Control (5'): rows for the module without `retire` under a rotate `Outer`: the start names that row as missing,
and `Rotate` is refused, though create and rotate are allowed: the queued step is the module's write too. -/
theorem module_row_needs_retire :
    missing g0 (init 10 5 rotOnly) k7 = [(.retire, some .rotate)] ∧
    run g0 (init 10 5 rotOnly) [.first 7 1 0, .opAdd 8 1 0, .opRotate 1 10] = none := by decide

/-- Witness and control (5', the restart): after a first start under the module's row, a second start (a restart, a
second replica) is ok and leaves the state unchanged, while the first-key step alone (the start before the fix) is
refused there, a failure naming no row; with the rows dropped to deny-all the restart fails naming the three rows. -/
theorem restart_witness :
    (match start g0 (init 10 5 modRow) 7 1 0 with
      | .ok s => ((match start g0 s 9 1 3 with | .ok s' => sign s' 1 == some k7 | .error _ => false),
          (step g0 s (.first 9 1 3)).isNone,
          (match start g0 { s with pol := denyAll } 9 1 3 with | .error m => m == needs | .ok _ => false))
      | .error _ => (false, false, false)) = (true, true, true) := by decide

/-- Control (5): drop "no row": under rows that allow all, the same API create and rotate change the signing key. -/
theorem allow_all_rotates :
    (run g0 (init 10 5 allowAll) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10]).map (fun s => sign s 1) =
      some (some k8) := by decide

/-- Control (1, 3): a request `retire` of its own, accepted by a row, leaves algorithm 1 with no key to sign, and
retires kid 7 with no rotate. -/
theorem retire_alone_breaks :
    (run { g0 with retireAlone := true } (init 10 5 allowAll) [.first 7 1 0, .retire 0 1 1]).map
      (fun s => (sign s 1, (s.slot 1).retired)) = some (none, [(k7, 6)]) := by decide

/-- Control (2): a rotate that reads the max-age in force (lowered to 0) instead of the stored `not_before` lets kid 8
sign at 5, while a client that fetched at 0 under max-age 10 holds a JWKS without it until 10. -/
theorem age_at_rotate_breaks :
    (run { g0 with ageAtRotate := true } (init 10 5 allowAll)
      [.first 7 1 0, .fetch 0, .create 0 8 1 0, .setAge 0 0, .rotate 0 1 5]).map
      (fun s => (sign s 1, s.now, cachesList s 1 k8 5)) = some (some k8, 5, false) := by decide

/-- Control (2): create that takes the max-age in force only (the counterexample): a client fetched at 0
under max-age 100; lowered to 10, kid 8 gets `not_before` 10 and signs at 10 while that client holds `[kid 7]` until
100. -/
theorem lowered_age_breaks :
    (run { g0 with nbNoHold := true } (init 100 5 allowAll)
      [.first 7 1 0, .fetch 0, .setAge 10 0, .create 0 8 1 0, .rotate 0 1 10]).map
      (fun s => (sign s 1, cachesList s 1 k8 10)) = some (some k8, false) := by decide

/-- Control (3): exempting the queued step from the rows, rows that allow `create` and `rotate` only retire kid 7 with
no row allowing `retire`; z0 refuses the same rotate. -/
theorem exempt_step_breaks :
    (run { g0 with exemptStep := true } (init 10 5 rotOnly) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10]).map
      (fun s => (sign s 1, (s.slot 1).retired)) = some (some k8, [(k7, 15)]) ∧
    run g0 (init 10 5 rotOnly) [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10] = none := by decide

/-- Control (4): a PATCH of `retire_at` accepted by a row takes kid 7 out of the JWKS at 12, before the 15 fixed at
its rotate. -/
theorem patch_breaks :
    (run { g0 with patchRetire := true } (init 10 5 allowAll)
      [.first 7 1 0, .create 0 8 1 0, .rotate 0 1 10, .patch 0 1 7 10 10]).map
      (fun s => inJwks (s.slot 1) 12 k7) = some false := by decide

end Z0laws.SigningKeys

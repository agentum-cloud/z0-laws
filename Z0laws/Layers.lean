import Z0laws.Policy

/-!
# Layers: the order the engine runs a write's layers in, as the code runs it (L96; Reconciliation 1, B1)

Since 9.6 and 9.18 the code runs, for a write: the Hook FIRST (it builds the record the Rule sees, may refuse, and may
queue effects through its Writer), then the visitor gate, the Rule (with the hooked record), the token scopes, the
grants term (true until grants exist) and the meta layer (the meta rows of the policy document, evaluated by `Kinds.floorCheck` for decision moves). The probe (`Actions`)
asks the layers with the record built, NEVER the Hook.

Model. A write's record `r` (any type) and whether its target is visible to the actor (`vis`: the Rule's get scope; a
create has no target and is visible). `Layers`: the hook (a refusal, or the record to write and its Writer's queue)
and each other layer's verdict on the record it sees. The engine runs the hook, then the other layers in an order
`ord`, stopping at the first refusal (`firstRefusal`); a refusal answers the remap of `Policy`: NotFound on an
invisible target, else the refusing layer's status. The Writer's queue runs only on a write every layer accepted.

Laws.
* `layers_conjoin` (L95 cites it): for EVERY order of the five layers after the hook, a write is accepted iff the hook
  and every layer (the Rule with the hooked record) accept; a refused write on an invisible target answers NotFound,
  on a visible one the status of a layer that refused; the Writer's queue runs only on an accepted write. The engine
  stops at the first refusal; the law compares it with the plain conjunction, for every permutation.
* `probe_hidden_refused`: a control the probe hides because a layer that does not read the record (gate, scopes,
  grants, meta rows) refuses is refused by the write, whatever the hook; for the Rule on a row the actor cannot get, the
  write answers NotFound whatever the hook: that part IS `Policy.hook_cannot_widen` (cited, `probe_hidden_invisible`).
* `as_rule_refuses` (`z0.ErrAsRule` of a Hook on a create, an update or a patch; the amendment of
  VERDICT-frw (a)): the hook's refusal flagged `asRule` is never an acceptance and runs no effect (by the model: a refusing hook carries no queue; that a hook's queued Writer
  effects are discarded rests on the Go test); it is answered by the
  Rule on the record as the hook got it (its status when the Rule refuses, else the hook's own plain 403), NotFound on
  an invisible target. `layers_conjoin`'s status clause has this one case besides "a layer refused the hooked record".
Non-vacuity: `layers_witness`, `as_rule_witness`, `probe_offers_hook_refuses` (a control the probe offers that a Hook refuses: the
probe may offer what the write refuses, never the other way for the layers above).
Control: `writer_before_rule` (the Hook's Writer queue run as the hook runs: a write the Rule refuses leaves its
effects).

What these laws do NOT say. That the Rule's verdict on the hooked record is the verdict on the record built: a Hook may
change the record so the Rule accepts what the probe, without the Hook, hid (an under-offer, the safe side). Each
layer's own content (`Policy`, `Scopes`, `Kinds`, `Grants`); the statuses' bodies; the order between layers of a
VISIBLE refused write (which status is shown is the first refusing layer's in the code's order).

The world the Go must make true: the Hook runs first and reads only its arguments; its Writer's queue is held and run
after every layer accepted, in the write's transaction (8.5); every layer's refusal goes through one remap (NotFound
on a row the actor cannot get, the Hook's 422 and 403 included); the grants term is `true` until grants exist; the
probe asks every layer but the Hook.
-/

namespace Z0laws.Layers

/-- The layers after the Hook. -/
inductive L
  | gate
  | rule
  | scopes
  | grants
  | metaRows
deriving DecidableEq

def allL : List L := [.gate, .rule, .scopes, .grants, .metaRows]

theorem mem_allL (l : L) : l ∈ allL := by cases l <;> simp [allL]

/-- A write's layers: the hook (a refusal, or the record to write and its Writer's queue) and each other layer's
verdict on the record it sees. -/
structure Layers (R : Type) where
  hook : R → Option (R × List Nat)
  ok : L → R → Bool
  /-- A refusal of the hook on `r` that is `z0.ErrAsRule` (a create, an update or a patch): answered as the Rule
  answers the record as the hook got it. Read only where the hook refuses. -/
  asRule : R → Bool

/-- An answer: the record written and the effects run, NotFound, or the status of the refusing layer (`none`: the
hook's). -/
inductive Out (R : Type)
  | done (r : R) (fx : List Nat)
  | notFound
  | refused (by_ : Option L)
deriving DecidableEq

def Out.isDone {R : Type} : Out R → Bool
  | .done .. => true
  | _ => false

/-- The effects a run carried out. -/
def Out.fx {R : Type} : Out R → List Nat
  | .done _ fx => fx
  | _ => []

/-- The first layer of `ord` that refuses. -/
def firstRefusal (ok : L → Bool) : List L → Option L
  | [] => none
  | l :: ls => if ok l then firstRefusal ok ls else some l

/-- The remap: NotFound on an invisible target. -/
def remap {R : Type} (vis : Bool) (x : Option L) : Out R := if vis then .refused x else .notFound

/-- The status of a refusal by the hook: the Rule's, when the hook returned `ErrAsRule` and the Rule refuses the record
as the hook got it; else the hook's own (`none`, a plain 403 where the Rule would allow). -/
def hookRefusal {R : Type} (Z : Layers R) (r : R) : Option L :=
  if Z.asRule r = true ∧ Z.ok .rule r = false then some .rule else none

/-- z0's engine: the hook first, then the layers in the order `ord` with the hooked record. -/
def exec {R : Type} (Z : Layers R) (ord : List L) (vis : Bool) (r : R) : Out R :=
  match Z.hook r with
  | none => remap vis (hookRefusal Z r)
  | some (r', fx) => match firstRefusal (fun l => Z.ok l r') ord with
    | none => .done r' fx
    | some l => remap vis (some l)

/-- The control: the Hook's Writer queue run as the hook runs (the effects, then the answer). -/
def execEarly {R : Type} (Z : Layers R) (ord : List L) (vis : Bool) (r : R) : List Nat × Out R :=
  match Z.hook r with
  | none => ([], remap vis (hookRefusal Z r))
  | some (_, fx) => (fx, exec Z ord vis r)

/-- The probe: every layer but the hook, with the record built. -/
def probe {R : Type} (Z : Layers R) (ord : List L) (r : R) : Bool := (firstRefusal (fun l => Z.ok l r) ord).isNone

theorem firstRefusal_none {ok : L → Bool} : ∀ {ord : List L}, firstRefusal ok ord = none ↔ ∀ l ∈ ord, ok l = true
  | [] => by simp [firstRefusal]
  | l :: ls => by
    by_cases h : ok l = true <;> simp [firstRefusal, h, firstRefusal_none]

theorem firstRefusal_some {ok : L → Bool} : ∀ {ord : List L} {l : L}, firstRefusal ok ord = some l →
    l ∈ ord ∧ ok l = false
  | [], _, h => by simp [firstRefusal] at h
  | x :: xs, l, h => by
    unfold firstRefusal at h
    split_ifs at h with hx
    · exact ⟨List.mem_cons_of_mem _ (firstRefusal_some h).1, (firstRefusal_some h).2⟩
    · cases h; exact ⟨List.mem_cons_self .., by simpa using hx⟩

/-- Rule: "the layers compose as an AND whatever the order of the refusals; the answer of a refused write follows the
visibility rule; the Hook's effects run only after every layer accepted". For every order `ord` of the five layers:
the write is accepted iff the hook accepts and every layer accepts the hooked record; a refused write answers NotFound
on an invisible target and, on a visible one, the hook's refusal or the status of a layer that refused that record;
effects are carried out only by an accepted write, and they are the hook's queue. The status of a visible refusal is
the status of a layer that refused the hooked record, or, where the hook itself refused with `ErrAsRule` (`asRule`), the
Rule's when it refuses the record as the hook got it (`as_rule_refuses` says which). -/
theorem layers_conjoin {R : Type} (Z : Layers R) (ord : List L) (hp : ord.Perm allL) (vis : Bool) (r : R) :
    ((exec Z ord vis r).isDone = true ↔ ∃ r' fx, Z.hook r = some (r', fx) ∧ ∀ l, Z.ok l r' = true) ∧
    ((exec Z ord vis r).isDone = false → (vis = false → exec Z ord vis r = .notFound) ∧
      (vis = true → ∃ x, exec Z ord vis r = .refused x ∧
        ∀ l, x = some l → (∃ r' fx, Z.hook r = some (r', fx) ∧ Z.ok l r' = false) ∨
          (Z.hook r = none ∧ Z.asRule r = true ∧ l = .rule ∧ Z.ok .rule r = false))) ∧
    ((exec Z ord vis r).fx ≠ [] → (exec Z ord vis r).isDone = true ∧ ∃ r', Z.hook r = some (r', (exec Z ord vis r).fx)) := by
  have hall : ∀ ok : L → Bool, (∀ l ∈ ord, ok l = true) ↔ ∀ l, ok l = true :=
    fun ok => ⟨fun h l => h l (hp.symm.subset (mem_allL l)), fun h l _ => h l⟩
  rcases hh : Z.hook r with _ | ⟨r', fx⟩
  · have e : exec Z ord vis r = remap vis (hookRefusal Z r) := by simp [exec, hh]
    rw [e]
    refine ⟨by cases vis <;> simp [remap, Out.isDone, hh],
      fun _ => ⟨fun hv => by simp [remap, hv], fun hv => ⟨hookRefusal Z r, by simp [remap, hv], fun l hl => ?_⟩⟩,
      fun h => by cases vis <;> simp [remap, Out.fx] at h⟩
    right
    unfold hookRefusal at hl
    split_ifs at hl with hc
    cases hl
    exact ⟨rfl, hc.1, rfl, hc.2⟩
  · rcases hf : firstRefusal (fun l => Z.ok l r') ord with _ | l
    · have e : exec Z ord vis r = .done r' fx := by simp [exec, hh, hf]
      have := (hall _).1 (firstRefusal_none.1 hf)
      rw [e]
      exact ⟨by simp [Out.isDone, this], by simp [Out.isDone], fun _ => ⟨rfl, r', by simp [Out.fx]⟩⟩
    · obtain ⟨-, hl⟩ := firstRefusal_some hf
      have e : exec Z ord vis r = remap vis (some l) := by simp [exec, hh, hf]
      rw [e]
      refine ⟨⟨fun h => by cases vis <;> simp [remap, Out.isDone] at h, ?_⟩,
        fun _ => ⟨fun hv => by simp [remap, hv], fun hv => ⟨some l, by simp [remap, hv], ?_⟩⟩,
        fun h => by cases vis <;> simp [remap, Out.fx] at h⟩
      · rintro ⟨r'', fx', he, hok⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, -⟩ := he
        simp [hok] at hl
      · intro l' hl'; cases hl'; exact Or.inl ⟨r', fx, rfl, hl⟩

/-- Rule: "a control the probe hides is refused by the write". If the probe hides the move because a layer that reads
no record (its verdict the same on every record: the gate, the scopes, the grants, the meta rows) refuses, then the write
is refused, whatever the hook, in every order of the layers. -/
theorem probe_hidden_refused {R : Type} (Z : Layers R) (ord : List L) (hp : ord.Perm allL) (vis : Bool) (r : R)
    (l : L) (hl : Z.ok l r = false) (hind : ∀ r1 r2, Z.ok l r1 = Z.ok l r2) :
    probe Z allL r = false ∧ (exec Z ord vis r).isDone = false := by
  refine ⟨?_, ?_⟩
  · simp only [probe, Option.isNone_iff_eq_none, Bool.eq_false_iff, ne_eq]
    intro h; have := firstRefusal_none.1 h l (mem_allL l); simp [hl] at this
  · rcases hd : (exec Z ord vis r).isDone with _ | _
    · rfl
    · obtain ⟨r', fx, -, hok⟩ := ((layers_conjoin Z ord hp vis r).1).1 hd
      have := hok l; rw [hind r' r, hl] at this; cases this

open Z0Laws.Reference Z0Laws.Policy in
/-- Rule: "for the Rule on a row the actor cannot get, the write answers NotFound whatever the hook": this IS the second
part of `Policy.hook_cannot_widen` (cited, not new content), under a rule that lets the actor write only what it can
get. -/
theorem probe_hidden_invisible {c : Conf} {a : Actor} {s : St} {w : W}
    (hws : WritesSeen c a w.op) (ht : w.targeted = true) (hv : seen Guards.all c a s w.id = none) (hk : Hook) :
    pstep Guards.all { c with hook := hk } a s w = .notFound :=
  ((hook_cannot_widen hws).2 ht hv hk).1

/-- A Hook that refuses record `0` and queues effect `9` on every other; a Rule that refuses record `2`; the other
layers accept. -/
def Zx : Layers Nat :=
  ⟨fun r => if r = 0 then none else some (r, [9]), fun l r => !(l == .rule && r == 2), fun _ => false⟩

/-- Non-vacuity: record `1` is written with its effect, in the code's order and in reverse; record `2` is refused by
the Rule (visible: the Rule's status; invisible: NotFound) with no effect. -/
theorem layers_witness :
    exec Zx allL true 1 = .done 1 [9] ∧ exec Zx allL.reverse true 1 = .done 1 [9] ∧
    (exec Zx allL true 2).fx = [] ∧ (exec Zx allL true 2).isDone = false ∧ (exec Zx allL false 2).isDone = false := by
  decide

/-- Non-vacuity: "a control the probe offers that a Hook refuses": the probe of record `0` offers it, the Hook refuses
the write. -/
theorem probe_offers_hook_refuses : probe Zx allL 0 = true ∧ (exec Zx allL true 0).isDone = false := by
  decide

/-- Control: "the Hook's Writer queue run before the Rule": record `2`, refused by the Rule, leaves its effect `9`;
z0 carries out none. -/
theorem writer_before_rule : (execEarly Zx allL true 2).1 = [9] ∧ (execEarly Zx allL true 2).2.isDone = false ∧
    (exec Zx allL true 2).fx = [] := by
  decide

/-- Non-vacuity of `probe_hidden_refused`: a gate that refuses every record (it reads none) hides the move from the
probe and refuses the write. -/
theorem probe_hidden_witness :
    probe (⟨fun r => some (r, []), fun l _ => l != .gate, fun _ => false⟩ : Layers Nat) allL 0 = false ∧
    (exec (⟨fun r => some (r, []), fun l _ => l != .gate, fun _ => false⟩ : Layers Nat) allL true 0).isDone = false := by
  decide

/-- Rule (`ErrAsRule` on a create, an update or a patch): "a Hook that refuses with `ErrAsRule` is answered by the Rule on
the record as the hook got it, and by a plain 403 where the Rule would allow; nothing is stored; on a record the actor
cannot get, NotFound". The write is never accepted and runs no effect; the status is the Rule's when the Rule refuses
the record, else the hook's own. -/
theorem as_rule_refuses {R : Type} (Z : Layers R) (ord : List L) (vis : Bool) (r : R)
    (hh : Z.hook r = none) (ha : Z.asRule r = true) :
    (exec Z ord vis r).isDone = false ∧ (exec Z ord vis r).fx = [] ∧
    (vis = false → exec Z ord vis r = .notFound) ∧
    (vis = true → exec Z ord vis r = .refused (if Z.ok .rule r = true then none else some .rule)) := by
  have e : exec Z ord vis r = remap vis (hookRefusal Z r) := by simp [exec, hh]
  rw [e]
  cases vis <;> cases hk : Z.ok .rule r <;> simp [remap, hookRefusal, ha, hk, Out.isDone, Out.fx]

/-- A Hook that refuses records `3` and `4` with `ErrAsRule`; a Rule that refuses record `3` only. -/
def Zr : Layers Nat :=
  ⟨fun r => if r = 3 ∨ r = 4 then none else some (r, []), fun l r => !(l == .rule && r == 3),
    fun r => decide (r = 3 ∨ r = 4)⟩

/-- Non-vacuity and control: record `3` (the Rule refuses it) answers the Rule's status, record `4` (the Rule allows it)
a plain refusal, and an invisible `3` NotFound; the same hook refusing without `ErrAsRule` answers record `3` with the
hook's own status, so the flag changes the answer. -/
theorem as_rule_witness :
    exec Zr allL true 3 = .refused (some .rule) ∧ exec Zr allL true 4 = .refused none ∧
    exec Zr allL false 3 = .notFound ∧
    exec { Zr with asRule := fun _ => false } allL true 3 = .refused none := by
  decide

end Z0laws.Layers

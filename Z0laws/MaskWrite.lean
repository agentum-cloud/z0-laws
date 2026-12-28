import Mathlib.Tactic

/-!
# MaskWrite: a write tells its caller nothing of a field the caller's mask hides

The defect: a writer whose get mask hides a Strict,
Immutable or HookSet field learned its value: a guessed value answered 400 or 200, and the PUT of its own GET was
refused, listing the hidden fields off their start. The rule: a hidden guarded field is outside the caller's
write: a body that names it answers as an unknown field, with any value, and a PUT keeps its stored value, required or
not; a hidden field that is not guarded (write-only) keeps today's behaviour; the action's own route, a Hook's, a
step's and a handler's write are exempt. On a PUT every hidden field that is not outside counts as
changed, so the update row's field list judges it; a PATCH keeps "changed = named".

**Guarded** (one definition, which the Go derives from what each check declares, never from a list of kinds): a field
whose stored value some check of a client write reads to decide its answer. In the model it is `hcover`: a field a
guard can refuse is guarded. Today's instances are:
* an Enum field with declared moves (the derived move and its From read the stored value);
* every Strict field;
* a field that an `Only` action's effect holds Strict or Immutable (`effectFault`);
* an Immutable, a HookSet and a Generated field.

The Ref scope check (`RefScope`: the token is asked only when the body changes the stored Ref) does not make a Ref
guarded. For a Ref the caller's mask hides, "changes" is judged by provenance: the body names the field. So the check
reads no hidden stored value (`changed`, `ref_by_value_breaks`).

Model.
* A record gives every field a value or null (`Rec`). A body names some fields (`Body`): a PATCH, a PUT, a batch item.
* The schema gives:
  - the guarded fields and the guard `step` (old, new) of every field. Every guard accepts keeping a value (`hrefl`),
    and only a guarded field's guard can refuse (`hcover`);
  - `dflt`, the PUT's fill of a field the body leaves out;
  - `valid`, the field rules of Check;
  - `same`, `model.SameValue`;
  - `noScope`, the Ref fields whose target's read name the token lacks.
* The caller's mask `mk o` is the set of fields its get hides on the stored record `o`. It may be any function of the
  record, as in `Mask`.
* `rule o n e` is the write's Rule, which reads the old and the new record and the edit set `e` (`edits`, z0's
  `model.Edits`): a hidden field is an edit by provenance (`named`: the body names it, or a PUT writes it because it is
  not outside), a shown field by value. An update row that lists fields is `rowRule`: every edit is in its list.
* The fields are a two-point lattice per record: shown (low) and hidden (high). Two stored records `Twin f` differ at
  most in `f`.
* `runC c chk` is the engine under a configuration `c` and a Check predicate `chk`. `run' c` uses z0's Check
  (`checked`). z0 is `run` (`run' {}`). The engine runs these steps:
  1. a body that names an outside field (hidden and guarded: `outF`) answers `unknown`, listing every such field;
  2. it builds the new record: an outside field keeps its stored value; otherwise a PATCH takes the body's value or
     the stored one, and a PUT takes the body's value or `dflt`;
  3. Check (`invalid`, listing the fields) runs on every field except one whose new value is, by provenance, the
     stored value of a hidden field (`fromStore`: an outside field, and a hidden field a PATCH leaves out);
  4. the scope check (`scope`, listing the fields) refuses a body-named Ref the token may not read and that the write
     `changed`. For a hidden Ref, "changed" means "named". For a shown Ref it means "its value changes";
  5. the Rule (`forbidden`, on the edit set) and the guards of every field (`guard`, listing the fields) run, in
     either order (`guardFirst`).

Laws.
* `noninterference_any_order`: for a caller whose mask hides `f`, any write (PATCH or PUT, any body) answers the same
  on two stored records that differ only in `f`: the same code with the same field list, or two commits whose records
  differ only in `f`. A guarded `f` keeps its stored value.
  - The law holds with the guards before or after the Rule. Once a hidden guarded field is kept as stored, no guard
    can fire on it, so the law does not need D235's order. That order stays as defence in depth under
    `Actions.order_of_checks`.
  - `write_noninterference` is z0's instance; `guard_first_noninterfering` is the guards-first instance.
* `declassify_any_order`, `write_declassify`: the same without `hrule`. If the two answers differ, then the Rule's
  bits differ and one of the answers is `forbidden`. Each answer is `forbidden`, or is the answer under the
  always-allow Rule on the other twin (up to `f`; `run_allow`), so the guards, Check, the scope check and the field
  lists never carry `f`, and a Rule that reads a hidden field tells exactly the one bit its condition computes: never
  a value, never a field list. A field the caller's own write rows read is declassified to that caller by those rows. That is
  policy, not an engine invariant, and the Rule half of the law keeps it as the hypothesis `hrule`.
* `batch_noninterference`: the same for any sequence of writes (a /batch, or the caller's writes in a row), when `f` is
  hidden on every record. A batch that moves the record into a mask that shows `f` is out of scope: from there a get
  shows `f` anyway.
* `named_outside_unknown`: a body that names a hidden guarded field answers `unknown` with that field in the list,
  whatever its value, on both routes.
* `put_of_get_keeps`: the PUT of the caller's own GET (shown fields with their values, hidden ones left out) never
  answers `unknown`, `scope` or `guard`, and its `invalid` names no hidden guarded field (required or not). It keeps
  every shown field and every guarded field. A hidden write-only field takes its Default and is an edit
  (`put_needs_row`).
* `write_only_writes`: a field that is not guarded (shown or hidden) and is named in a body is written as the body
  says, and is never listed as `unknown`.
* `write_edits_cover`: a write that commits had the Rule allow its edit set, and every field whose value it
  changes is in that set. A row's field list never misses a change, hidden or shown.
* `put_needs_row`: a PUT that a row listing `L` lets commit has every hidden write-only field in `L`, whatever
  the body and the stored values. A PATCH keeps "changed = named".

Non-vacuity: `write_witness`. A record-dependent mask meets every hypothesis, the hidden `vip` and `note` differ
between the twins, a PATCH commits under a row that lists `name` and `note` (which meets `hrule`: a field list reads
no value), and the write-only `note` is written.

Controls. Each is one setting of the same engine, with z0's answers beside it:
* `no_outside_guard_first_breaks`: the earlier engine, with no field outside and the guards first. A caller the
  Rule refuses gets 400 for one stored value and 403 for the other. z0, with the guards first, answers `unknown` on
  both.
* `sent_compare_breaks`: the engine at D235, with no field outside. A hidden guarded field that the body sends
  answers 400 for one stored value and 200 for the other, and so does the PUT of the own GET.
* `narrow_guarded_breaks`: a guarded list narrower than what the guards compare (P-1). A PATCH of `vip` answers
  `guard` where `vip` is 0 and commits where it is 1.
* `hide_all_breaks`: every hidden field is outside, so a PATCH of the write-only `note` is refused.
* `put_named_only_breaks`: "changed = named" on a PUT too. Under a row that lists `name`
  alone, the PUT of the caller's own GET wipes the hidden write-only `note` (1 to null) and commits, a change outside
  its edit set. z0 refuses it, and a row that lists `note` lets it commit.
* `check_all_breaks`: Check also runs on a hidden field the PATCH leaves out.
* `check_outside_breaks`: Check also runs on an outside field.
* `check_by_equality_breaks`: Check is skipped where the new value equals the stored one. The answer becomes a guess
  oracle.
* `ref_by_value_breaks`: "changed" judged by value on a hidden Ref. A guessed value answers 200 or `scope`. Its
  positive, `shown_ref_resend_asks_nothing`: a shown Ref sent again unchanged asks nothing (RefScope).
* `rule_reads_hidden_breaks`: `hrule` is needed. A Rule that allows where the hidden `vip` is 0 answers 200 or 403.
* `mask_reads_hidden_breaks`: `hmk` is needed. A mask that hides `vip` only where it is 1 answers `unknown` or
  `guard`.

What it does NOT say:
* which fields a mask hides (`Mask`, the table's `fields`).
* a mask that reads the field it hides (`hmk`, the table author's choice, as in `Mask`).
* a Rule that reads the field (`hrule`, bounded by `write_declassify`). A permission-row condition on `$old` or `$new`
  that reads a field the same caller's mask hides answers by that field. `hrule` also excludes a Rule that reads a
  sent write-only `f`, which leaks nothing, because a PATCH that leaves `f` out carries its stored value. A row that
  reads "`f` changed" is safe on an outside `f`, which never changes. The edit set is not under `hrule`: it is the
  same on the twins (`edits_twin`), so a row's field list may read it freely.
* the body of a 200, which is the get of the new record (`Mask.mask_noninterference`).
* constraints that read other records or several fields. A `z0.Unique`, a CHECK, an exclusion constraint or a probe
  key over a hidden field and a field the caller writes answers 409 by the hidden value, and its detail names the
  fields.
* the named action itself. Its From reads the stored value of its field, so a caller whose mask hides that field
  learns it from `action_refused` against the rows' answer, and from the action's control in `_controls`. The
  invoker does not see every field. The exemption is a non-claim, like `hrule`.
* Secret, a third class, and with it every field a PUT keeps that the server sets (a Digest and its hint):
  - a body that names it writes it;
  - one that leaves it out keeps it, a PUT too (`keepSecrets`), so it is no edit (Go-must 6);
  - Check skips an unsent Secret by provenance, as `fromStore` does;
  - it is neither outside nor write-only here.
* the Hook. Here it is the identity: a Hook that reads or sets a hidden field is the module's own channel.
* visibility and If-Match. Both are shown and equal on the twins (`Actions.order_of_checks`). The ETag must be the
  version, never a hash of the content, or If-Match differs on the twins.
* the create, which has no stored record.
* the write-time `Handler.Match`, the outbox row and timing. The row of the trail is "The trail" below.
* a bridge between `changed` here and RefScope's `asksTok`: they agree on a shown field by definition only; if RefScope
  ever models a mask, prove it.

The world the Go must make true. The conformance tests: `named_outside_unknown` on a PATCH, a PUT and a batch item;
`put_of_get_keeps` with a hidden Immutable, HookSet and Strict field that is required and off its Default; a
hidden `status` with a plain PATCH on an action edge, answering `unknown_field` for every stored value; the probe
(`put_named_only_breaks`: a hidden write-only `memo` with no Default, an update row with `fields ["note"]`; the PUT of
the caller's GET is 403, and `memo` is unchanged when read through a row that shows it); and each control below on its
z0 side.
1. Guarded is derived from what each check declares: the fields whose stored value it reads to decide (`hcover`). It
   is never a list of kinds (`narrow_guarded_breaks`). `outside` reads that one predicate.
   - One Go test fails when a check reads a stored value without declaring the field.
   - Today the set covers an Enum with declared moves (`r.Moves[].Field`), Strict, the fields an `Only` action's
     effect holds Strict or Immutable, Immutable, HookSet and Generated.
2. `outside` is the guarded fields that the get mask of the write's caller hides on the stored record. It is never
   every hidden field (`hide_all_breaks`).
   - Every hidden Strict or moved Enum field is outside a plain PATCH, PUT or batch item, edges of declared actions
     included.
   - Only the action's route (`POST /{id}/{name}`), `Tx.Action` and its `/batch` operation move such a field.
   - `outside` is empty only for those, and for a Hook's Writer, a cascade, a step and a handler's write.
3. A PATCH, PUT or batch item whose body names an outside field answers `unknown_field`, listing every such field,
   with any value.
   - It reads no stored value of an outside field. The mask reads the record, as `Mask` does.
   - It comes before Check, the scope check, the Rule and the guards.
   - A PUT never keeps such a field silently.
   - The mask (`hiddenOn`) is asked once on every client update and patch of a resource with a Policy, before the
     merge, as the model computes `mk o` on every write. Whether it is asked never depends on the body or on a stored
     value, so an error of that ask answers alike on twins.
4. The new record keeps the stored value of every outside field, on a PUT too. PrepareReplace's Default fill and its
   `required` refusal skip an outside field (`sent_compare_breaks`).
5. Check skips exactly the outside fields and the hidden fields a PATCH leaves out, by provenance, never by comparing
   the new value with the stored one (`check_by_equality_breaks`, `check_all_breaks`, `check_outside_breaks`).
   - Each rule of Check reads one field.
   - Docs: a stored value that breaks a rule tightened later survives a write by a caller who cannot see the field,
     as for a Secret.
6. For a field the caller's mask hides, "changed" is by provenance (`named`), never a value comparison: on a PATCH,
   named in the body; on a PUT (a replace), named in the body or not outside, because the PUT writes each such field
   with the body's value, its Default or null (`rd.named[f]` is "the body has `f`, or the op is a replace and
   `f` is neither outside nor a kept field the body leaves out", since a kept field is not written; the model has no
   kept class, see the Secret non-claim). The kept fields are a Secret and a z0-made field the PUT keeps (a Digest and
   its hint, which the server sets). It depends on the op, the body and the caller's mask, never on a stored value of a hidden field. A shown
   field is an edit by value (today's `Edits`).
   - So a caller whose update row lists fields and whose mask hides a write-only field the list omits can never PUT
     the record, only PATCH it. That is the authority fix, and policy.md's line on field lists says it, so a 403 on
     the PUT of one's own GET is not reported as a bug.
   - The edit set (`model.Edits`, `edits`) that the Rule and a row's field list judge takes it, so a row's field list
     never misses a change (`write_edits_cover`, `put_needs_row`; control `put_named_only_breaks`).
   - The Ref scope check (`asksTok`) asks the token only for a Ref the body names and changes (`changed`, refs.go
     `inBody`), so on a PUT it is unchanged: a hidden Ref is changed when named (`ref_by_value_breaks`). For a shown
     Ref, RefScope stands: a PATCH that sends an unchanged Ref again asks nothing (`shown_ref_resend_asks_nothing`).
     RefScope's model has no mask, and one amendment line there says its "changes" reads "names" for an edge the
     caller's mask hides.
7. Each guard reads only its own field's stored and new value (the model's `step g (o g) (n g)`). A check that reads
   a stored value to decide about another field is a Rule (under `hrule`, bounded by `write_declassify`) or is split.
   Every guard accepts an unchanged value. An unchanged Enum is no move (`Actions`). HookSet and Generated compare by
   `model.SameValue`. Strict's "a value outside Values returns to the Default" does not refuse a write that leaves
   the field as it is.
8. A hidden field that is neither guarded nor a Secret keeps today's behaviour and is never `unknown_field`: a PATCH
   writes the body's value, and a PUT writes the body's value or the Default (or answers `required`). A PATCH that
   names it and every PUT make it an edit the Rule judges (Go-must 6): a row that does not list it refuses the PUT
   that wipes it.
9. D235's order (the guards after the Rule) is not required by this law.
10. A /batch is atomic, and its items run in order on the record each leaves.
11. Table activation warns, and does not refuse, when a patch or update row's condition reads `$old.f` or `$new.f`
    and some get row of the same table can hide `f`: its `fields` output leaves `f` out, or shows it under a
    condition.
    - Refusing such a table is a product decision.
    - The check is syntactic and conservative. "The same caller" is over-approximated as any caller, so it may warn
      too often.
    - The same warning covers a get row whose condition reads a field that row's `fields` output hides (`hmk`,
      `mask_reads_hidden_breaks`): no new leak, since the GET gives the bit away already.
    - policy.md says it in one line: such a row tells its principals that field's bit with every answer. It sits with
      the Unique line and the named-action line above.

## The trail: what the row of a write keeps when its writer may not read the record

The trail has, for each field a write changed, `[old, new]` (a create: the value), or `{"changed":true}` where core
announced the name as hidden. Until now the writer's own mask, on either image, hid both sides; so a record that its
writer may not read had no value in its trail, and an approval that takes a record out of its writer's sight lost its
status. That mask is there for a rule that lets people read the rows of their own writes. The rule here keeps it for
that, side by side:
* the NEW value is kept where the writer sees the new image, or gave the value that is stored: a member of the body as
  sent, or what the declared action sets its field to;
* the OLD value is kept where the writer sees the old image;
* the names hidden from everybody (`hid`: the table's names, Secret, Digest, redacted) lose both sides, as before. The
  table's names are what some row that reads leaves out, and every field where no row reads the resource;
* a write that is not the writer's own (`own`: no actor, a handler's, one made for an outer write) is as before.

Model. `Wrt` is one committed write: the image before, the image STORED (whatever a Hook made of it), the mask, `hid`,
`given`, `own`. `note0` is what core announces today, `note1` from now on: the same list `hidden`, and beside it the
names whose old and whose new side may be kept. `trig0` and `trig1` are the two triggers, `row0` and `row1` the rows of
today and of z0.

Laws.
* `own_row_tells_nothing`: two worlds the writer cannot tell apart (`Alike`: the same request, the same sight of both
  images, the same names changed) give the same row today; and the same row in z0 if in both, too, the same values given
  are the values stored (`SameKept`).
* `blind_row_tells_exactly`: for a writer who sees nothing, an IFF. Today's row tells the names that changed. z0's tells
  that, and whether each value given is the one stored: the one thing that is new. With no Hook that is known from the
  request, and nothing is new (`no_hook_names_alone`).
* `others_as_today`: a field hidden from everybody is `{"changed":true}`, as today; so is a write not the writer's own.
* `off_the_table_is_the_record`: of any other field some row reads the resource, and the rows hide the whole record or
  nothing. So what other readers of the trail read from now on is a value of a RECORD that the rules keep from its
  writer, never one of a field that a row's list leaves out (`others_read_what_was_sent` is the case), nor one of a
  resource that no row reads (`read_by_nobody_breaks`). A record that a deny row keeps from everybody is no such
  resource: a value sent to it is in the trail (`denied_to_all_is_kept`);
* `keeps_what_was_asked`, `sides_apart`: a create has every value sent, an approval both sides of its status, a blind
  patch the new side; no entry says less than today's.
* `release_pairs`: the old trigger under the new program, and the new trigger under the old one, write today's row.

What is told, to a writer who may read the rows of their own writes and not the record:
* the names that changed, hence that a value sent equals the one stored (no entry), today too (`equal_is_told_today`);
* whether the value given is the one stored (the entry is hidden where it is not): new. It is one bit for each field
  given and each write:
  - a Hook made another value of the one sent (`hook_bit_is_new`). A Hook that decides by a hidden value whether to
    replace what was sent answers so a question about it at each write;
  - the Default of a field that a create left out did not stand, where Defaults are counted (item 12);
  - a patch of a JSON field was merged into a value with members that it did not name (`newR` has no such field), with
    no Hook at all. It is kept exactly when the stored value has no other member, so a few patches find their names;
* which fields every reader is refused, today too. `Alike` has `hid` equal: where it follows the record (a stamp
  `redacted`), the row tells that stamp.

Rivals refuted: `no_mask_breaks` (the writer's mask dropped), `one_seen_both_kept_breaks` (both sides kept when one is
seen, either way round), `sent_by_name_breaks` ("sent" by the name alone), `compare_with_merged_breaks` (compared with
the record before the Hook: a patch of a JSON field is merged into the hidden value), `compare_before_store_breaks`
(compared before the database makes the value). Controls: `inner_write_breaks` (`own`), `everyones_mask_breaks` and
`read_by_nobody_breaks` (`hid`), `hookset_default_breaks` (`given`).
Witness: `trail_witness`.

What it does NOT say: who may read the trail; another program that acts for the same person with less sight and reads
the rows of that person; a row read after the rules changed; the rows of a record that a later write of somebody else
leaves; what a client's own code, acting as the person, puts in a body.

The world the Go must make true.
12. `given` is the body as the client sent it, in canonical form, with the field a declared action sets: the member
    itself, never the record made of it. It is compared by `SameValue` with the record handed to the store, after the
    last Hook.
    - `new` is the image STORED. The two are one but for a field the database makes (Generated), which is never given,
      and for a field that a `BEFORE` trigger of the application rewrites: assumed, there is none that is not declared
      Generated. Were there one, the comparison would say "as sent" and the row would show what the trigger made.
    - The Default of a field that a create leaves out counts as given: the published description has it. Not that of a
      field no client may send (HookSet, Generated, made by z0; `hookset_default_breaks`), nor a Default of a replace.
13. `own` is false for a write with no actor (an anonymous visitor has none), under a handler's mark, or made for an
    outer one (a Hook's Writer, a cascade): their values are not the actor's, and the mask may be the handler's. A step
    of a flow is the flow's own write: the flow is its actor and its body is what the flow sends.
14. Every mask that is not made of the rows, and hides a field from every reader, is in `hid`, on both images: the value
    of a setting declared redacted, where the stamp of its row does not say so.
15. `hidden` is announced as before, whole; the two lists beside it hold no name of `hid`; a trigger that finds none
    keeps no side. An entry that keeps no side is `{"changed":true}`, never a pair of two.
-/

namespace Z0laws.MaskWrite

/-- A record: a value or null for every field. -/
abbrev Rec (F V : Type) := F → Option V

/-- A body: `none` leaves the field out, `some v` names it with `v` (null included). -/
abbrev Body (F V : Type) := F → Option (Option V)

/-- The guarded fields, the guard (old, new) of every field, the PUT's fill, Check's field rules, `SameValue`, and the
Refs whose target's read name the token lacks. -/
structure Schema (F V : Type) where
  guarded : F → Bool
  step : F → Option V → Option V → Bool
  dflt : F → Option V
  valid : F → Option V → Bool
  same : Option V → Option V → Bool
  noScope : F → Bool

inductive Op | patch | put
  deriving DecidableEq

/-- The answers that refuse, with the fields they list. -/
inductive Code (F : Type)
  | unknown (fs : Finset F) | invalid (fs : Finset F) | scope (fs : Finset F) | forbidden | guard (fs : Finset F)

/-- The engine's configuration; `{}` is z0's. -/
structure Cfg where
  /-- a hidden guarded field is outside the caller's write -/
  outGuarded : Bool := true
  /-- a PUT writes every hidden field that is not outside, so it counts as changed; `false` is "changed = named"
  on a PUT too (control) -/
  putWrites : Bool := true
  /-- every hidden field is outside (control) -/
  outAll : Bool := false
  /-- the guards before the Rule -/
  guardFirst : Bool := false
  /-- "changed" by value on a hidden field too (control) -/
  refByValue : Bool := false

variable {F V : Type} [Fintype F] [DecidableEq F]

/-- Outside the caller's write: hidden and guarded (z0). -/
def outF (c : Cfg) (S : Schema F V) (h : F → Bool) (g : F) : Bool :=
  h g && (c.outAll || c.outGuarded && S.guarded g)

/-- The new record: an outside field as stored; a PATCH merges the body, a PUT fills what the body leaves out. -/
def newR (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (o : Rec F V) (b : Body F V) : Rec F V := fun g =>
  if outF c S h g then o g else
    match op with
    | .patch => (b g).getD (o g)
    | .put => (b g).getD (S.dflt g)

/-- The provenance: the new value of `g` is the stored value of a field the caller does not see. -/
def fromStore (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (g : F) : Bool :=
  outF c S h g || match op with
    | .patch => h g && (b g).isNone
    | .put => false

/-- z0's Check reads `g`: every field but those of `fromStore`. -/
def checked (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (g : F) : Bool :=
  !fromStore c S h op b g

/-- The body changes `g` (RefScope's `asksTok`): it names `g`, and for a hidden `g` that is all (provenance); for a
shown `g` its value changes. -/
def changed (c : Cfg) (S : Schema F V) (h : F → Bool) (b : Body F V) (o n : Rec F V) (g : F) : Bool :=
  (b g).isSome && (h g && !c.refByValue || !S.same (n g) (o g))

/-- The provenance of a hidden field (`rd.named`): the write writes `g` from the client's side. A body that names it
does; a PUT (a replace) writes every field that is not outside, with the body's value, its Default or null. -/
def named (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (g : F) : Bool :=
  (b g).isSome || (op == .put && c.putWrites && !outF c S h g)

/-- The edit set the Rule and its rows' field lists judge (`model.Edits`): a hidden field by provenance (`named`), a
shown field by value. -/
def edits (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (o n : Rec F V) (g : F) : Bool :=
  if h g then named c S h op b g else !S.same (n g) (o g)

/-- A Rule over the stored record, the new record and the edit set. -/
abbrev Rule (F V : Type) := Rec F V → Rec F V → (F → Bool) → Bool

/-- An update row that lists fields: every edit is in the list `L`. It reads no value. -/
def rowRule (L : F → Bool) : Rule F V := fun _ _ e => decide (∀ g, e g = true → L g = true)

/-- One write of the caller on the stored record `o` with the Check predicate `chk h op b o n g` (Check reads `g`):
the refusal, or the record committed. -/
def runC (c : Cfg) (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V)
    (chk : (F → Bool) → Op → Body F V → Rec F V → Rec F V → F → Bool) (op : Op)
    (o : Rec F V) (b : Body F V) : Except (Code F) (Rec F V) :=
  let h := mk o
  let n := newR c S h op o b
  let un := Finset.univ.filter fun g => outF c S h g = true ∧ (b g).isSome = true
  let iv := Finset.univ.filter fun g => chk h op b o n g = true ∧ S.valid g (n g) = false
  let sc := Finset.univ.filter fun g => S.noScope g = true ∧ changed c S h b o n g = true
  let gd := Finset.univ.filter fun g => S.step g (o g) (n g) = false
  if un.Nonempty then .error (.unknown un)
  else if iv.Nonempty then .error (.invalid iv)
  else if sc.Nonempty then .error (.scope sc)
  else if c.guardFirst = true ∧ gd.Nonempty then .error (.guard gd)
  else if rule o n (edits c S h op b o n) = false then .error .forbidden
  else if gd.Nonempty then .error (.guard gd)
  else .ok n

/-- The engine under `c` with z0's Check. -/
def run' (c : Cfg) (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op)
    (o : Rec F V) (b : Body F V) : Except (Code F) (Rec F V) :=
  runC c S mk rule (fun h op b _ _ g => checked c S h op b g) op o b

/-- z0's write. -/
def run (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op) (o : Rec F V)
    (b : Body F V) : Except (Code F) (Rec F V) :=
  run' {} S mk rule op o b

/-- The Rule's bit on a write. -/
def bit (c : Cfg) (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op) (o : Rec F V)
    (b : Body F V) : Bool :=
  rule o (newR c S (mk o) op o b) (edits c S (mk o) op b o (newR c S (mk o) op o b))

/-- Two records that differ at most in `f`. -/
def Twin (f : F) (r r' : Rec F V) : Prop := ∀ g, g ≠ f → r g = r' g

/-- The same answer: the same refusal (with its field list), or two commits that differ at most in `f`. -/
def Same (f : F) : Except (Code F) (Rec F V) → Except (Code F) (Rec F V) → Prop
  | .error c, .error c' => c = c'
  | .ok n, .ok n' => Twin f n n'
  | _, _ => False

omit [DecidableEq F] in
lemma run_ok {c : Cfg} {S : Schema F V} {mk : Rec F V → F → Bool} {rule : Rule F V} {op : Op}
    {o : Rec F V} {b : Body F V} {n : Rec F V} (h : run' c S mk rule op o b = .ok n) :
    n = newR c S (mk o) op o b := by
  simp only [run', runC] at h
  split_ifs at h
  exact (Except.ok.inj h).symm

omit [Fintype F] [DecidableEq F] in
lemma newR_twin (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (o o' : Rec F V) (f : F)
    (ht : Twin f o o') : Twin f (newR c S h op o b) (newR c S h op o' b) := by
  intro g hg
  simp only [newR, ht g hg]

omit [Fintype F] [DecidableEq F] in
/-- The edit set carries nothing of a hidden `f`: it is the same on two twins. -/
lemma edits_twin (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (b : Body F V) (o o' n n' : Rec F V) (f : F)
    (hf : h f = true) (ht : Twin f o o') (hn : Twin f n n') : edits c S h op b o n = edits c S h op b o' n' := by
  funext g
  by_cases hgf : g = f
  · subst hgf; simp [edits, hf]
  · simp only [edits, ht g hgf, hn g hgf]

/-- Rule (declassification): "for a caller whose mask hides `f`, two stored records that differ only in `f` get the
same answer, or the Rule's bits differ on them and one answer is `forbidden`": the guards, Check, the scope check and
the field lists never carry `f`; a guarded `f` keeps its stored value. Any order of the Rule and the guards. -/
theorem declassify_any_order (c : Cfg) (hc1 : c.outGuarded = true) (hc2 : c.outAll = false)
    (hc3 : c.refByValue = false) (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (op : Op) (b : Body F V) (o o' : Rec F V) (hf : mk o f = true) (ht : Twin f o o') :
    (Same f (run' c S mk rule op o b) (run' c S mk rule op o' b) ∨
      bit c S mk rule op o b ≠ bit c S mk rule op o' b ∧
        (run' c S mk rule op o b = .error .forbidden ∨ run' c S mk rule op o' b = .error .forbidden)) ∧
      ∀ n, run' c S mk rule op o b = .ok n → S.guarded f = true → n f = o f := by
  have hm := hmk o o' hf ht
  have hn := newR_twin c S (mk o) op b o o' f ht
  have hc : ∀ g, checked c S (mk o) op b g = true →
      newR c S (mk o) op o b g = newR c S (mk o) op o' b g := by
    intro g hg
    by_cases hgf : g = f
    · subst hgf
      cases op <;> cases hb : b g <;> cases hgd : S.guarded g <;>
        simp_all [checked, fromStore, newR, outF]
    · exact hn g hgf
  have hiv : (Finset.univ.filter fun g => checked c S (mk o) op b g = true ∧
        S.valid g (newR c S (mk o) op o b g) = false) =
      Finset.univ.filter fun g => checked c S (mk o) op b g = true ∧
        S.valid g (newR c S (mk o) op o' b g) = false := by
    apply Finset.filter_congr
    intro g _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hc g h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hc g h1]; exact h2⟩
  have hsc : (Finset.univ.filter fun g => S.noScope g = true ∧
        changed c S (mk o) b o (newR c S (mk o) op o b) g = true) =
      Finset.univ.filter fun g => S.noScope g = true ∧
        changed c S (mk o) b o' (newR c S (mk o) op o' b) g = true := by
    apply Finset.filter_congr
    intro g _
    by_cases hgf : g = f
    · subst hgf
      simp [changed, hf, hc3]
    · simp only [changed, ht g hgf, hn g hgf]
  have hgd : (Finset.univ.filter fun g => S.step g (o g) (newR c S (mk o) op o b g) = false) =
      Finset.univ.filter fun g => S.step g (o' g) (newR c S (mk o) op o' b g) = false := by
    apply Finset.filter_congr
    intro g _
    by_cases hgf : g = f
    · subst hgf
      by_cases hg : S.guarded g = true
      · simp [newR, outF, hf, hrefl, hc1, hg]
      · have hs : ∀ a a', S.step g a a' = true := fun a a' => by
          by_contra hne
          exact hg (hcover g a a' (by simpa using hne))
        simp [hs]
    · rw [ht g hgf, hn g hgf]
  refine ⟨?_, fun n hrun hg => ?_⟩
  · simp only [run', runC, bit, ← hm]
    rw [hiv, hsc, hgd]
    split_ifs <;> first
      | (left; simp [Same, hn]; done)
      | (right; refine ⟨?_, by simp⟩; simp_all)
  · rw [run_ok hrun]
    simp [newR, outF, hf, hg, hc1]

/-- Rule: "for a caller whose mask hides `f`, any write answers the same on two stored records that differ only in
`f` (the code and its field list, or commits that differ only in `f`), and a guarded `f` keeps its stored value",
whichever order the Rule and the guards run in, once every hidden guarded field is outside. -/
theorem noninterference_any_order (c : Cfg) (hc1 : c.outGuarded = true) (hc2 : c.outAll = false)
    (hc3 : c.refByValue = false) (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (hrule : ∀ o o' n n' e, mk o f = true → Twin f o o' → Twin f n n' → rule o n e = rule o' n' e)
    (op : Op) (b : Body F V) (o o' : Rec F V) (hf : mk o f = true) (ht : Twin f o o') :
    Same f (run' c S mk rule op o b) (run' c S mk rule op o' b) ∧
      ∀ n, run' c S mk rule op o b = .ok n → S.guarded f = true → n f = o f := by
  obtain ⟨h1, h2⟩ := declassify_any_order c hc1 hc2 hc3 S hrefl hcover mk rule f hmk op b o o' hf ht
  refine ⟨?_, h2⟩
  rcases h1 with h | ⟨hr, _⟩
  · exact h
  · have hn := newR_twin c S (mk o) op b o o' f ht
    have := (hrule o o' _ _ (edits c S (mk o) op b o (newR c S (mk o) op o b)) hf ht hn).trans
      (congrArg (rule o' (newR c S (mk o) op o' b)) (edits_twin c S (mk o) op b o o' _ _ f hf ht hn))
    simp only [bit, ← hmk o o' hf ht] at hr
    exact absurd this hr

omit [DecidableEq F] in
/-- A write answers `forbidden`, or exactly what it answers under the always-allow Rule. -/
lemma run_allow (c : Cfg) (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op)
    (o : Rec F V) (b : Body F V) :
    run' c S mk rule op o b = .error .forbidden ∨ run' c S mk rule op o b = run' c S mk (fun _ _ _ => true) op o b := by
  simp only [run', runC]
  split_ifs <;> simp_all

/-- Rule (z0, declassification): "the only answer a hidden `f` can change is the Rule's one bit": where the twins'
answers differ, the Rule's bits differ and one is `forbidden`; and each answer is `forbidden` or, up to `f`, the answer
of the always-allow Rule on the other twin, which carries nothing of `f`. -/
theorem write_declassify (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (op : Op) (b : Body F V) (o o' : Rec F V) (hf : mk o f = true) (ht : Twin f o o') :
    (Same f (run S mk rule op o b) (run S mk rule op o' b) ∨
      bit {} S mk rule op o b ≠ bit {} S mk rule op o' b ∧
        (run S mk rule op o b = .error .forbidden ∨ run S mk rule op o' b = .error .forbidden)) ∧
    (run S mk rule op o b = .error .forbidden ∨
      Same f (run S mk rule op o b) (run S mk (fun _ _ _ => true) op o' b)) ∧
    (run S mk rule op o' b = .error .forbidden ∨
      Same f (run S mk rule op o' b) (run S mk (fun _ _ _ => true) op o b)) := by
  have ht' : Twin f o' o := fun g hg => (ht g hg).symm
  have hf' : mk o' f = true := by rw [← hmk o o' hf ht]; exact hf
  have hT := fun x y (hx : mk x f = true) (hxy : Twin f x y) =>
    (noninterference_any_order {} rfl rfl rfl S hrefl hcover mk (fun _ _ _ => true) f hmk
      (fun _ _ _ _ _ _ _ _ => rfl) op b x y hx hxy).1
  refine ⟨(declassify_any_order {} rfl rfl rfl S hrefl hcover mk rule f hmk op b o o' hf ht).1, ?_, ?_⟩
  · rcases run_allow {} S mk rule op o b with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [run] at h ⊢; rw [h]; exact hT o o' hf ht)
  · rcases run_allow {} S mk rule op o' b with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [run] at h ⊢; rw [h]; exact hT o' o hf' ht')

/-- Rule (z0): "for a caller whose mask hides `f`, any write answers the same on two stored records that differ only
in `f`, and a guarded `f` keeps its stored value". -/
theorem write_noninterference (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (hrule : ∀ o o' n n' e, mk o f = true → Twin f o o' → Twin f n n' → rule o n e = rule o' n' e)
    (op : Op) (b : Body F V) (o o' : Rec F V) (hf : mk o f = true) (ht : Twin f o o') :
    Same f (run S mk rule op o b) (run S mk rule op o' b) ∧
      ∀ n, run S mk rule op o b = .ok n → S.guarded f = true → n f = o f :=
  noninterference_any_order {} rfl rfl rfl S hrefl hcover mk rule f hmk hrule op b o o' hf ht

/-- Positive example: with every hidden guarded field outside, the guards before the Rule leak nothing either. -/
theorem guard_first_noninterfering (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (hrule : ∀ o o' n n' e, mk o f = true → Twin f o o' → Twin f n n' → rule o n e = rule o' n' e)
    (op : Op) (b : Body F V) (o o' : Rec F V) (hf : mk o f = true) (ht : Twin f o o') :
    Same f (run' { guardFirst := true } S mk rule op o b) (run' { guardFirst := true } S mk rule op o' b) :=
  (noninterference_any_order { guardFirst := true } rfl rfl rfl S hrefl hcover mk rule f hmk hrule op b o o' hf
    ht).1

/-- A sequence of writes on one record (a /batch, or the caller's writes in a row): the first refusal, or the last
record. -/
def runs (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) :
    List (Op × Body F V) → Rec F V → Except (Code F) (Rec F V)
  | [], o => .ok o
  | w :: ws, o => match run S mk rule w.1 o w.2 with
    | .error c => .error c
    | .ok n => runs S mk rule ws n

/-- Rule: "any sequence of writes by a caller from whom `f` is hidden on every record answers the same on two stored
records that differ only in `f`, and leaves a guarded `f` as stored". -/
theorem batch_noninterference (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (f : F)
    (hmk : ∀ r r', mk r f = true → Twin f r r' → mk r = mk r')
    (hrule : ∀ o o' n n' e, mk o f = true → Twin f o o' → Twin f n n' → rule o n e = rule o' n' e)
    (hall : ∀ r, mk r f = true) (ws : List (Op × Body F V)) (o o' : Rec F V) (ht : Twin f o o') :
    Same f (runs S mk rule ws o) (runs S mk rule ws o') ∧
      ∀ n, runs S mk rule ws o = .ok n → S.guarded f = true → n f = o f := by
  induction ws generalizing o o' with
  | nil =>
    refine ⟨ht, fun n h _ => ?_⟩
    simp only [runs, Except.ok.injEq] at h
    rw [h]
  | cons w ws ih =>
    obtain ⟨hs, hk⟩ := write_noninterference S hrefl hcover mk rule f hmk hrule w.1 w.2 o o' (hall o) ht
    simp only [runs]
    revert hs hk
    cases run S mk rule w.1 o w.2 <;> cases run S mk rule w.1 o' w.2 <;> intro hs hk <;>
      simp only [Same] at hs
    · simp [Same, hs]
    · exact ⟨(ih _ _ hs).1, fun n h hg => by rw [(ih _ _ hs).2 n h hg, hk _ rfl hg]⟩

omit [DecidableEq F] in
/-- Rule: "a body that names a hidden guarded field answers as an unknown field, whatever its value". -/
theorem named_outside_unknown (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V)
    (op : Op) (o : Rec F V) (b : Body F V) (g : F) (v : Option V) (hh : mk o g = true) (hg : S.guarded g = true)
    (hb : b g = some v) :
    ∃ fs, run S mk rule op o b = .error (.unknown fs) ∧ g ∈ fs := by
  have hin : g ∈ Finset.univ.filter fun g => outF {} S (mk o) g = true ∧ (b g).isSome = true := by
    simp [outF, hh, hg, hb]
  have hne : (Finset.univ.filter fun g => outF {} S (mk o) g = true ∧ (b g).isSome = true).Nonempty := ⟨g, hin⟩
  exact ⟨_, by simp only [run, run', runC, hne, ↓reduceIte], hin⟩

/-- The body of the caller's GET: every shown field with its value, every hidden one left out. -/
def getBody (h : F → Bool) (o : Rec F V) : Body F V := fun g => if h g then none else some (o g)

omit [DecidableEq F] in
/-- Rule: "the PUT of the caller's own GET keeps every hidden guarded field, required or not": it never answers
`unknown`, `scope` or `guard`, its `invalid` lists no hidden guarded field, and it keeps every shown and every guarded
field (a hidden write-only field takes its Default, as today). -/
theorem put_of_get_keeps (S : Schema F V) (hrefl : ∀ g a, S.step g a a = true)
    (hcover : ∀ g a a', S.step g a a' = false → S.guarded g = true) (hsame : ∀ a, S.same a a = true)
    (mk : Rec F V → F → Bool) (rule : Rule F V) (o : Rec F V) :
    (∀ c, run S mk rule .put o (getBody (mk o) o) = .error c →
      c = .forbidden ∨ ∃ fs, c = .invalid fs ∧ ∀ g ∈ fs, mk o g = true → S.guarded g = false) ∧
    (∀ n, run S mk rule .put o (getBody (mk o) o) = .ok n →
      ∀ g, (mk o g = false ∨ S.guarded g = true) → n g = o g) := by
  have keep : ∀ g, (mk o g = false ∨ S.guarded g = true) →
      newR {} S (mk o) .put o (getBody (mk o) o) g = o g := by
    intro g hg
    rcases hg with hg | hg <;> by_cases hh : mk o g = true <;> simp_all [newR, outF, getBody]
  have hun : ¬(Finset.univ.filter fun g => outF {} S (mk o) g = true ∧
      (getBody (mk o) o g).isSome = true).Nonempty := by
    rintro ⟨g, hg⟩
    simp only [outF, getBody] at hg
    by_cases hh : mk o g = true <;> simp_all
  have hsc : ¬(Finset.univ.filter fun g => S.noScope g = true ∧
      changed {} S (mk o) (getBody (mk o) o) o (newR {} S (mk o) .put o (getBody (mk o) o)) g = true).Nonempty := by
    rintro ⟨g, hg⟩
    rw [Finset.mem_filter] at hg
    by_cases hh : mk o g = true
    · simp [changed, getBody, hh] at hg
    · have hk := keep g (Or.inl (by simpa using hh))
      simp [changed, getBody, hh, hk, hsame] at hg
  have hgd : ¬(Finset.univ.filter fun g =>
      S.step g (o g) (newR {} S (mk o) .put o (getBody (mk o) o) g) = false).Nonempty := by
    rintro ⟨g, hg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [keep g (Or.inr (hcover _ _ _ hg)), hrefl] at hg
    exact absurd hg (by simp)
  refine ⟨fun c h => ?_, fun n h => by rw [run_ok h]; exact keep⟩
  simp only [run, run', runC] at h
  split_ifs at h
  all_goals first
    | exact (hun ‹_›).elim
    | exact (hsc ‹_›).elim
    | exact (hgd ‹_›).elim
    | exact absurd (‹_ ∧ _›).1 (by decide)
    | exact Or.inl (Except.error.inj h).symm
    | skip
  refine Or.inr ⟨_, (Except.error.inj h).symm, fun g hg hh => ?_⟩
  simp only [checked, fromStore, outF] at hg
  cases hgg : S.guarded g <;> simp_all

omit [DecidableEq F] in
/-- Rule: "a field that is not guarded, hidden or shown, named in a body is written as the body says and is never
refused as unknown" (the write-only field keeps today's behaviour). -/
theorem write_only_writes (S : Schema F V) (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op)
    (o : Rec F V) (b : Body F V) (g : F) (v : Option V) (hg : S.guarded g = false) (hb : b g = some v) :
    (∀ n, run S mk rule op o b = .ok n → n g = v) ∧
      ∀ fs, run S mk rule op o b = .error (.unknown fs) → g ∉ fs := by
  refine ⟨fun n h => ?_, fun fs h => ?_⟩
  · rw [run_ok h]
    cases op <;> simp [newR, outF, hg, hb]
  · simp only [run, run', runC] at h
    split_ifs at h <;> simp only [Except.error.injEq, reduceCtorEq] at h
    simp only [Code.unknown.injEq] at h
    subst h
    simp [outF, hg]

omit [DecidableEq F] in
/-- A write that commits had the Rule allow it on its edit set. -/
lemma run_ok_rule {c : Cfg} {S : Schema F V} {mk : Rec F V → F → Bool} {rule : Rule F V} {op : Op}
    {o : Rec F V} {b : Body F V} {n : Rec F V} (h : run' c S mk rule op o b = .ok n) :
    rule o n (edits c S (mk o) op b o n) = true := by
  have hn := run_ok h
  subst hn
  simp only [run', runC] at h
  split_ifs at h
  simp_all

omit [DecidableEq F] in
/-- Rule: "every field a write changes is an edit the Rule judged": a write that commits had the Rule allow its
edit set, and every field whose new value differs from the stored one is in that set, a hidden one by provenance (a
PATCH names it, or a PUT writes it). So a row's field list never misses a change. -/
theorem write_edits_cover (S : Schema F V) (hsame : ∀ a a', S.same a a' = true → a = a')
    (mk : Rec F V → F → Bool) (rule : Rule F V) (op : Op) (o : Rec F V) (b : Body F V) (n : Rec F V)
    (h : run S mk rule op o b = .ok n) :
    rule o n (edits {} S (mk o) op b o n) = true ∧ ∀ g, n g ≠ o g → edits {} S (mk o) op b o n g = true := by
  refine ⟨run_ok_rule h, fun g hg => ?_⟩
  have hn := run_ok h
  subst hn
  simp only [edits]
  split_ifs with hh
  · cases op <;> cases hb : b g <;> cases hgd : S.guarded g <;> simp_all [named, newR, outF]
  · cases hs : S.same (newR {} S (mk o) op o b g) (o g)
    · rfl
    · exact absurd (hsame _ _ hs) hg

omit [DecidableEq F] in
/-- Rule: "on a PUT, every hidden field that is not outside counts as changed, so the update
row's field list judges it": a PUT that a row listing `L` lets commit has every hidden write-only field in `L`,
whatever the body and the stored values. A PATCH keeps "changed = named" (`edits`, `named`). -/
theorem put_needs_row (S : Schema F V) (mk : Rec F V → F → Bool) (L : F → Bool) (o : Rec F V) (b : Body F V)
    (n : Rec F V) (h : run S mk (rowRule L) .put o b = .ok n) (g : F) (hh : mk o g = true)
    (hg : S.guarded g = false) : L g = true := by
  have hr := run_ok_rule h
  simp only [rowRule, decide_eq_true_eq] at hr
  exact hr g (by simp [edits, named, outF, hh, hg])

/-! ## Witness and controls: a clerk whose get hides `vip` (Immutable) and `note` (a write-only Ref) -/

inductive MF | name | vip | note
  deriving DecidableEq

instance : Fintype MF := ⟨⟨([MF.name, MF.vip, MF.note] : List MF), by decide⟩, fun x => by cases x <;> decide⟩

/-- `vip` is guarded (its guard keeps its value; no other field's guard refuses); every Default is 0; `note` holding
9 and `vip` holding 7 break rules tightened since they were stored; the token may read every Ref's target. -/
def S0 : Schema MF ℕ where
  guarded g := g == .vip
  step g a b := g != .vip || a == b
  dflt _ := some 0
  valid g v := !(g == .note && v == some 9) && !(g == .vip && v == some 7)
  same a b := a == b
  noScope _ := false

/-- A guarded list narrower than the guards: `vip` is compared but not listed. -/
def S1 : Schema MF ℕ := { S0 with guarded := fun _ => false }

/-- The token lacks the read name of `note`'s target. -/
def S2 : Schema MF ℕ := { S0 with noScope := fun g => g == .note }

/-- The clerk's mask in the controls: `vip` and `note` hidden on every record. -/
def mk0 : Rec MF ℕ → MF → Bool := fun _ g => g != .name

/-- A mask that reads the record: `note` always hidden, `vip` hidden where `name` is 1. -/
def mkR : Rec MF ℕ → MF → Bool := fun r g => g == .note || (g == .vip && r .name == some 1)

/-- A mask that reads the field it hides: `vip` hidden where it is 1. -/
def mkV : Rec MF ℕ → MF → Bool := fun r g => g == .note || (g == .vip && r .vip == some 1)

/-- A mask that shows `note`. -/
def mkS : Rec MF ℕ → MF → Bool := fun _ g => g == .vip

def allow : Rule MF ℕ := fun _ _ _ => true
def deny : Rule MF ℕ := fun _ _ _ => false
/-- A Rule that reads the hidden `vip`: "may write a non-VIP record". -/
def ruleVip : Rule MF ℕ := fun o _ _ => o .vip == some 0
/-- An update row whose field list is `name` alone (a `fields ["note"]` row, renamed to this schema). -/
def onlyName : Rule MF ℕ := rowRule fun g => g == .name
/-- An update row whose field list is `name` and `note`. -/
def nameNote : Rule MF ℕ := rowRule fun g => g == .name || g == .note

def rec3 (nm vp nt : ℕ) : Rec MF ℕ := fun | .name => some nm | .vip => some vp | .note => some nt

def oA : Rec MF ℕ := rec3 1 0 1
def oB : Rec MF ℕ := rec3 1 1 1
def oC : Rec MF ℕ := rec3 1 0 9
def oE : Rec MF ℕ := rec3 1 7 1
def oF : Rec MF ℕ := rec3 1 0 5

def setVip : Body MF ℕ := fun g => if g = .vip then some (some 1) else none
def setName : Body MF ℕ := fun g => if g = .name then some (some 2) else none
def setNote : Body MF ℕ := fun g => if g = .note then some (some 5) else none
def setNote9 : Body MF ℕ := fun g => if g = .note then some (some 9) else none

inductive Tag | ok | unknown | invalid | scope | forbidden | guard
  deriving DecidableEq

def tag {R : Type} : Except (Code MF) R → Tag
  | .ok _ => .ok
  | .error (.unknown _) => .unknown
  | .error (.invalid _) => .invalid
  | .error (.scope _) => .scope
  | .error .forbidden => .forbidden
  | .error (.guard _) => .guard

/-- Non-vacuity: every hypothesis of `write_noninterference` holds for the record-dependent mask `mkR` with
`f := vip` (which does read the record: it shows `vip` where `name` is 2); `oA` and `oB` differ in the hidden `vip`,
`oC` and `oA` in the hidden `note`; a PATCH of `name` commits on both twins, and a PATCH of the write-only `note`
commits with 5. -/
theorem write_witness :
    (∀ g a, S0.step g a a = true) ∧ (∀ g a a', S0.step g a a' = false → S0.guarded g = true) ∧
    (∀ a, S0.same a a = true) ∧
    (∀ r r', mkR r .vip = true → Twin .vip r r' → mkR r = mkR r') ∧
    (∀ o o' n n' e, mkR o .vip = true → Twin .vip o o' → Twin .vip n n' → nameNote o n e = nameNote o' n' e) ∧
    mkR (rec3 2 0 1) .vip = false ∧
    Twin .vip oA oB ∧ oA .vip ≠ oB .vip ∧ Twin .note oC oA ∧ oC .note ≠ oA .note ∧
    mkR oA .vip = true ∧ mkR oA .note = true ∧
    tag (run S0 mkR nameNote .patch oA setName) = .ok ∧ tag (run S0 mkR nameNote .patch oB setName) = .ok ∧
    (run S0 mkR nameNote .patch oA setNote).toOption.map (· .note) = some (some 5) := by
  refine ⟨fun g _ => by cases g <;> simp [S0], fun g a a' h => by cases g <;> simp_all [S0],
    fun _ => by simp [S0], fun r r' _ ht => ?_, fun _ _ _ _ _ _ _ _ => rfl, by decide, ?_, by decide, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · funext g; simp [mkR, ht .name (by decide)]
  · intro g hg; cases g <;> simp_all [oA, oB, rec3]
  · intro g hg; cases g <;> simp_all [oA, oC, rec3]

/-- The earlier engine: no field outside, the guards before the Rule. -/
def oldEngine : Cfg := { outGuarded := false, guardFirst := true }
/-- The engine at D235: no field outside, the guards after the Rule. -/
def atD235 : Cfg := { outGuarded := false }
/-- Every hidden field outside. -/
def hideAll : Cfg := { outAll := true }

/-- Control (the earlier engine, no field outside, the guards first): a clerk the Rule refuses sends `vip := 1`:
`guard` where `vip` is 0, `forbidden` where it is 1. z0 with the guards first (and z0) answers `unknown` on both. -/
theorem no_outside_guard_first_breaks :
    tag (run' oldEngine S0 mk0 deny .patch oA setVip) = .guard ∧
    tag (run' oldEngine S0 mk0 deny .patch oB setVip) = .forbidden ∧
    tag (run' { guardFirst := true } S0 mk0 deny .patch oA setVip) = .unknown ∧
    tag (run' { guardFirst := true } S0 mk0 deny .patch oB setVip) = .unknown ∧
    tag (run S0 mk0 deny .patch oA setVip) = .unknown ∧ tag (run S0 mk0 deny .patch oB setVip) = .unknown := by
  decide

/-- Control (the engine at D235: no field outside, a sent hidden guarded field compared after the Rule): a clerk the
Rule allows sends `vip := 1`: `guard` where `vip` is 0, a commit where it is 1; the PUT of the clerk's own GET fills
`vip` with its Default 0: a commit where it is 0, `guard` where it is 1. z0: `unknown` on both, and the PUT commits on
both. -/
theorem sent_compare_breaks :
    tag (run' atD235 S0 mk0 allow .patch oA setVip) = .guard ∧
    tag (run' atD235 S0 mk0 allow .patch oB setVip) = .ok ∧
    tag (run' atD235 S0 mk0 allow .put oA (getBody (mk0 oA) oA)) = .ok ∧
    tag (run' atD235 S0 mk0 allow .put oB (getBody (mk0 oB) oB)) = .guard ∧
    tag (run S0 mk0 allow .patch oA setVip) = .unknown ∧ tag (run S0 mk0 allow .patch oB setVip) = .unknown ∧
    tag (run S0 mk0 allow .put oA (getBody (mk0 oA) oA)) = .ok ∧
    tag (run S0 mk0 allow .put oB (getBody (mk0 oB) oB)) = .ok := by
  decide

/-- Control (P-1, a guarded list narrower than the guards: `hcover` fails): `vip` is compared but not listed, so it is
not outside: a PATCH `vip := 1` answers `guard` where `vip` is 0 and commits where it is 1; z0's derived list answers
`unknown` on both. -/
theorem narrow_guarded_breaks :
    S1.step .vip (some 0) (some 1) = false ∧ S1.guarded .vip = false ∧
    tag (run S1 mk0 allow .patch oA setVip) = .guard ∧ tag (run S1 mk0 allow .patch oB setVip) = .ok ∧
    tag (run S0 mk0 allow .patch oA setVip) = .unknown ∧ tag (run S0 mk0 allow .patch oB setVip) = .unknown := by
  decide

/-- Control (every hidden field outside): the clerk's PATCH of the write-only `note` is refused; z0 writes it. -/
theorem hide_all_breaks :
    tag (run' hideAll S0 mk0 allow .patch oA setNote) = .unknown ∧
    (run S0 mk0 allow .patch oA setNote).toOption.map (· .note) = some (some 5) := by
  decide

/-- `note` has no Default. -/
def S3 : Schema MF ℕ := { S0 with dflt := fun g => if g = .note then none else some 0 }

/-- Control ("changed = named" on a PUT too, as in an earlier z0): the clerk's update row lists `name` alone. The
PATCH of the write-only `note` is `forbidden` on both engines. The PUT of the clerk's own GET leaves `note` out, so
`note` is no edit: the PUT commits and wipes it (1 to null), a change outside its edit set (`write_edits_cover`
fails), though the row lets the clerk neither read nor write `note`. z0: the PUT writes `note`, so it is an edit and
the row refuses it; a row that lists `note` lets the same PUT commit and write null. -/
theorem put_named_only_breaks :
    tag (run' { putWrites := false } S3 mk0 onlyName .patch oA setNote) = .forbidden ∧
    tag (run S3 mk0 onlyName .patch oA setNote) = .forbidden ∧
    (run' { putWrites := false } S3 mk0 onlyName .put oA (getBody (mk0 oA) oA)).toOption.map (· .note) =
      some none ∧ oA .note = some 1 ∧
    edits { putWrites := false } S3 (mk0 oA) .put (getBody (mk0 oA) oA) oA
      (newR { putWrites := false } S3 (mk0 oA) .put oA (getBody (mk0 oA) oA)) .note = false ∧
    tag (run S3 mk0 onlyName .put oA (getBody (mk0 oA) oA)) = .forbidden ∧
    (run S3 mk0 nameNote .put oA (getBody (mk0 oA) oA)).toOption.map (· .note) = some none := by
  decide

/-- Control (Check on every field, a hidden field the PATCH leaves out included): a PATCH of `name` answers `invalid`
where the hidden `note` holds 9 and commits where it holds 1; z0 commits on both. -/
theorem check_all_breaks :
    tag (runC {} S0 mk0 allow (fun _ _ _ _ _ _ => true) .patch oC setName) = .invalid ∧
    tag (runC {} S0 mk0 allow (fun _ _ _ _ _ _ => true) .patch oA setName) = .ok ∧
    tag (run S0 mk0 allow .patch oC setName) = .ok ∧ tag (run S0 mk0 allow .patch oA setName) = .ok := by
  decide

/-- Control (Check on an outside field, the `outF` side of `fromStore` dropped): the PUT of the clerk's own GET
answers `invalid` where the stored `vip` is 7 (a rule tightened since) and commits where it is 0; z0 commits on both. -/
theorem check_outside_breaks :
    tag (runC {} S0 mk0 allow (fun h op b _ _ g => !(match op with
      | .patch => h g && (b g).isNone
      | .put => false)) .put oE (getBody (mk0 oE) oE)) = .invalid ∧
    tag (runC {} S0 mk0 allow (fun h op b _ _ g => !(match op with
      | .patch => h g && (b g).isNone
      | .put => false)) .put oA (getBody (mk0 oA) oA)) = .ok ∧
    tag (run S0 mk0 allow .put oE (getBody (mk0 oE) oE)) = .ok ∧
    tag (run S0 mk0 allow .put oA (getBody (mk0 oA) oA)) = .ok := by
  decide

/-- Control (Check skipped by comparing values, not by provenance): a PATCH that sends the hidden `note` the value 9,
which the rule refuses, commits where `note` holds 9 and answers `invalid` where it holds 1 (a guess oracle); z0
answers `invalid` on both. -/
theorem check_by_equality_breaks :
    tag (runC {} S0 mk0 allow (fun h _ _ o n g => !(h g && n g == o g)) .patch oC setNote9) = .ok ∧
    tag (runC {} S0 mk0 allow (fun h _ _ o n g => !(h g && n g == o g)) .patch oA setNote9) = .invalid ∧
    tag (run S0 mk0 allow .patch oC setNote9) = .invalid ∧ tag (run S0 mk0 allow .patch oA setNote9) = .invalid := by
  decide

/-- Control (the Ref scope check judges "changed" by value on a hidden Ref): a token without the read name of
`note`'s target sends `note := 5`: a commit where the hidden `note` holds 5, `scope` where it holds 1; z0 (named is
changed, for a hidden Ref) answers `scope` on both. -/
theorem ref_by_value_breaks :
    tag (run' { refByValue := true } S2 mk0 allow .patch oF setNote) = .ok ∧
    tag (run' { refByValue := true } S2 mk0 allow .patch oA setNote) = .scope ∧
    tag (run S2 mk0 allow .patch oF setNote) = .scope ∧ tag (run S2 mk0 allow .patch oA setNote) = .scope := by
  decide

/-- Positive (RefScope kept for a shown Ref): a caller who sees `note` and sends its stored value again asks nothing
and commits; a change asks the scope. -/
theorem shown_ref_resend_asks_nothing :
    tag (run S2 mkS allow .patch oF setNote) = .ok ∧ tag (run S2 mkS allow .patch oA setNote) = .scope := by
  decide

/-- Control (`hrule` is needed): a Rule "may write a non-VIP record" reads the hidden `vip`: a PATCH of `name` commits
where `vip` is 0 and answers `forbidden` where it is 1, the one bit `write_declassify` allows. -/
theorem rule_reads_hidden_breaks :
    tag (run S0 mk0 ruleVip .patch oA setName) = .ok ∧ tag (run S0 mk0 ruleVip .patch oB setName) = .forbidden := by
  decide

/-- Control (`hmk` is needed): a mask that hides `vip` only where it is 1: a PATCH `vip := 1` answers `unknown` where
`vip` is 1 (hidden) and `guard` where it is 0 (shown, so not outside). -/
theorem mask_reads_hidden_breaks :
    mkV oB .vip = true ∧ Twin .vip oB oA ∧
    tag (run S0 mkV allow .patch oB setVip) = .unknown ∧ tag (run S0 mkV allow .patch oA setVip) = .guard := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro g hg; cases g <;> simp_all [oA, oB, rec3]

/-! ## The row of the trail: what it keeps of a write whose writer may not read the record

The model, the laws and the world are in the last part of the header. -/

section Trail

/-- One side of a changed field in the row: its value, or that it changed (`{"changed":true}`). -/
inductive Side (V : Type) | val (v : Option V) | changed
  deriving DecidableEq

/-- What the row says of a changed field: `{"changed":true}` in the place of both sides, the value of a create, or
`[old, new]`. -/
inductive Entry (V : Type) | whole | one (v : Option V) | pair (a b : Side V)
  deriving DecidableEq

/-- One committed write as its row is made: the image before (`none`: a create), the image STORED, the writer's mask,
the names hidden from every reader of the trail, what the writer gave (the members of the body as sent, and what the
declared action sets its field to), and whether the write is the writer's own (an actor, no handler, not made for an
outer write). -/
structure Wrt (F V : Type) where
  old : Option (Rec F V)
  new : Rec F V
  mask : Rec F V → F → Bool
  hid : F → Bool
  given : Body F V
  own : Bool

/-- What core announces to the trigger: the names of today, and beside them the sides that may be kept. -/
structure Note (F : Type) where
  hidden : F → Bool
  keepOld : F → Bool
  keepNew : F → Bool

omit [Fintype F] [DecidableEq F]
variable [DecidableEq V]

/-- The write changes `g`: a create gives it a value, an update another one. -/
def Wrt.chg (w : Wrt F V) (g : F) : Bool :=
  match w.old with
  | none => w.new g != none
  | some o => o g != w.new g

/-- What the writer gave for `g` is what is stored. -/
def Wrt.asGiven (w : Wrt F V) (g : F) : Bool := w.given g == some (w.new g)

/-- The names a program announces as hidden, in this release as in the one before: those hidden from every reader, and
the writer's own mask on either image. -/
def Wrt.hidden (w : Wrt F V) (g : F) : Bool := w.hid g || w.mask w.new g || w.old.any fun o => w.mask o g

/-- The announcement of the release before: it knows one list. -/
def note0 (w : Wrt F V) : Note F := ⟨w.hidden, fun _ => false, fun _ => false⟩

/-- An announcement whose new sides are kept by `kn`; the old side is kept where the writer sees the old image. -/
def noteBy (kn : F → Bool) (w : Wrt F V) : Note F :=
  ⟨w.hidden, fun g => w.own && !w.hid g && w.old.any fun o => !w.mask o g, fun g => w.own && !w.hid g && kn g⟩

/-- z0's announcement: the new side is kept where the writer sees the new image, or gave the value stored. -/
def note1 (w : Wrt F V) : Note F := noteBy (fun g => !w.mask w.new g || w.asGiven g) w

/-- An entry with both values. -/
def full (old : Option (Rec F V)) (n : Rec F V) (g : F) : Entry V :=
  match old with
  | none => .one (n g)
  | some o => .pair (.val (o g)) (.val (n g))

/-- An entry with the sides `ko` and `kn` kept. -/
def sides (ko kn : Bool) (old : Option (Rec F V)) (n : Rec F V) (g : F) : Entry V :=
  match old with
  | none => if kn then .one (n g) else .whole
  | some o => if ko || kn then
      .pair (if ko then .val (o g) else .changed) (if kn then .val (n g) else .changed) else .whole

omit [DecidableEq V] in
lemma sides_none (old : Option (Rec F V)) (n : Rec F V) (g : F) : sides false false old n g = .whole := by
  cases old <;> simp [sides]

/-- The trigger of the release before: a name in the list `hidden` loses both sides. -/
def trig0 (a : Note F) (w : Wrt F V) (g : F) : Option (Entry V) :=
  if w.chg g then some (if a.hidden g then .whole else full w.old w.new g) else none

/-- The new trigger: a name in the list `hidden` keeps the sides the announcement says. -/
def trig1 (a : Note F) (w : Wrt F V) (g : F) : Option (Entry V) :=
  if w.chg g then
    some (if a.hidden g then sides (a.keepOld g) (a.keepNew g) w.old w.new g else full w.old w.new g)
  else none

/-- The row of today. -/
def row0 (w : Wrt F V) : F → Option (Entry V) := trig0 (note0 w) w

/-- The row z0 writes. -/
def row1 (w : Wrt F V) : F → Option (Entry V) := trig1 (note1 w) w

/-- Two worlds that the writer cannot tell apart: the same request, the same sight of the old and of the new image
(`getBody`: a hidden field is absent, never null), the same names hidden from everybody, and the same fields changed. -/
def Alike (w w' : Wrt F V) : Prop :=
  w.given = w'.given ∧ w.own = w'.own ∧
    w.old.map (fun o => getBody (w.mask o) o) = w'.old.map (fun o => getBody (w'.mask o) o) ∧
    getBody (w.mask w.new) w.new = getBody (w'.mask w'.new) w'.new ∧ w.hid = w'.hid ∧ w.chg = w'.chg

/-- The one bit more: on a changed field that the writer gave and does not see after the write, whether the value
stored is the one given. -/
def SameKept (w w' : Wrt F V) : Prop :=
  ∀ g, w.own = true → w.chg g = true → w.hid g = false → w.mask w.new g = true → w.asGiven g = w'.asGiven g

omit [DecidableEq V] in
lemma getBody_eq {h h' : F → Bool} {r r' : Rec F V} (e : getBody h r = getBody h' r') (g : F) :
    h g = h' g ∧ (h g = false → r g = r' g) := by
  have := congrFun e g
  simp only [getBody] at this
  by_cases h1 : h g = true <;> by_cases h2 : h' g = true <;> simp_all

/-- Rule: "the writer learns nothing from their own row". Two worlds that agree on what the writer sent and the action,
on what they see of the old and of the new image, and on which fields changed, give the same row today; they give the
same row in z0 when they agree, too, on whether each value given is the value stored (`SameKept`: a Hook's bit). -/
theorem own_row_tells_nothing (w w' : Wrt F V) (h : Alike w w') :
    row0 w = row0 w' ∧ (SameKept w w' → row1 w = row1 w') := by
  obtain ⟨o, n, mk, hid, given, own⟩ := w
  obtain ⟨o', n', mk', hid', given', own'⟩ := w'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h5
  have hn := getBody_eq h4
  constructor
  · funext g
    obtain ⟨hng, hnv⟩ := hn g
    have h6g := congrFun h6 g
    rcases o with _ | o <;> rcases o' with _ | o' <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h3
    · simp only [row0, trig0, note0, Wrt.hidden, ← h6g, ← hng]
      by_cases hm : mk n g = true <;> simp_all [full]
    · obtain ⟨hog, hov⟩ := getBody_eq h3 g
      simp only [row0, trig0, note0, Wrt.hidden, ← h6g, ← hng]
      by_cases hm : mk n g = true <;> by_cases hm' : mk o g = true <;> simp_all [full]
  · intro hk
    funext g
    obtain ⟨hng, hnv⟩ := hn g
    have h6g := congrFun h6 g
    have hkg := hk g
    have hval : ∀ a b : Option V, (given g == some a) = true → (given g == some b) = true → a = b := by
      intro a b ha hb
      rw [beq_iff_eq] at ha hb
      exact Option.some.inj (ha.symm.trans hb)
    simp only [Wrt.asGiven] at hkg
    have hv := hval (n g) (n' g)
    rcases o with _ | o <;> rcases o' with _ | o' <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h3
    · simp only [row1, trig1, note1, noteBy, Wrt.hidden, Wrt.asGiven, ← h6g, ← hng]
      by_cases hc : (Wrt.chg ⟨none, n, mk, hid, given, own⟩ g) = true <;> by_cases hm : mk n g = true <;>
        by_cases hh : hid g = true <;>
        by_cases q1 : own = true <;> by_cases hs : (given g == some (n g)) = true <;> simp_all [full, sides]
    · obtain ⟨hog, hov⟩ := getBody_eq h3 g
      simp only [row1, trig1, note1, noteBy, Wrt.hidden, Wrt.asGiven, ← h6g, ← hng]
      by_cases hc : (Wrt.chg ⟨some o, n, mk, hid, given, own⟩ g) = true <;> by_cases hm : mk n g = true <;>
        by_cases hm' : mk o g = true <;>
        by_cases hh : hid g = true <;> by_cases q2 : own = true <;> by_cases hs : (given g == some (n g)) = true <;>
          simp_all [full, sides]

/-- Rule: "say exactly what is told". For a writer who sees nothing of the record, before or after, and who sent the
same: the row of today tells which fields changed and nothing else; z0's row tells that, and of each changed field that
no name hides whether the value given is the value stored. Nothing else, and no less. -/
theorem blind_row_tells_exactly (w w' : Wrt F V) (hb : ∀ r g, w.mask r g = true) (hb' : ∀ r g, w'.mask r g = true)
    (hg : w.given = w'.given) (hh : w.hid = w'.hid) (ho : w.own = true) (ho' : w'.own = true)
    (hop : w.old.isSome = w'.old.isSome) :
    (row0 w = row0 w' ↔ ∀ g, w.chg g = w'.chg g) ∧
    (row1 w = row1 w' ↔ ∀ g, w.chg g = w'.chg g ∧
      (w.chg g = true → w.hid g = false → w.asGiven g = w'.asGiven g)) := by
  have hval : ∀ g, w.asGiven g = true → w'.asGiven g = true → w.new g = w'.new g := by
    intro g h1 h2
    simp only [Wrt.asGiven, beq_iff_eq, hg] at h1 h2
    exact Option.some.inj (h1.symm.trans h2)
  constructor
  · rw [funext_iff]
    refine forall_congr' fun g => ?_
    simp only [row0, trig0, note0, Wrt.hidden, hb, hb']
    by_cases q3 : w.chg g = true <;> by_cases q4 : w'.chg g = true <;> simp_all
  · rw [funext_iff]
    refine forall_congr' fun g => ?_
    have hv := hval g
    rcases h1 : w.old with _ | o <;> rcases h2 : w'.old with _ | o' <;> simp [h1, h2] at hop <;>
      simp only [row1, trig1, note1, noteBy, Wrt.hidden, hb, hb', ho, ho', h1, h2, ← hh] <;>
      by_cases q5 : w.chg g = true <;> by_cases q6 : w'.chg g = true <;> by_cases q7 : w.hid g = true <;>
        by_cases hs : w.asGiven g = true <;>
      by_cases hs' : w'.asGiven g = true <;> simp_all [sides]

omit [DecidableEq V] in
/-- With no Hook the record a write leaves holds each value of the body as sent (`newR`; no body that commits names an
outside field). -/
lemma no_hook_as_given [DecidableEq V] (c : Cfg) (S : Schema F V) (h : F → Bool) (op : Op) (o : Rec F V) (w : Wrt F V)
    (hn : w.new = newR c S h op o w.given) (hout : ∀ g, (w.given g).isSome = true → outF c S h g = false) (g : F) :
    w.asGiven g = (w.given g).isSome := by
  simp only [Wrt.asGiven, hn, newR]
  cases hb : w.given g with
  | none => simp
  | some v => have := hout g (by simp [hb]); cases op <;> simp [this]

/-- With no Hook the bit says nothing: the row of a blind writer tells which fields changed, as today, and no more. -/
theorem no_hook_names_alone (c : Cfg) (S : Schema F V) (h h' : F → Bool) (op : Op) (o o' : Rec F V) (w w' : Wrt F V)
    (hb : ∀ r g, w.mask r g = true) (hb' : ∀ r g, w'.mask r g = true) (hg : w.given = w'.given)
    (hh : w.hid = w'.hid) (ho : w.own = true) (ho' : w'.own = true) (hop : w.old.isSome = w'.old.isSome)
    (hn : w.new = newR c S h op o w.given) (hn' : w'.new = newR c S h' op o' w'.given)
    (hout : ∀ g, (w.given g).isSome = true → outF c S h g = false ∧ outF c S h' g = false) :
    row1 w = row1 w' ↔ ∀ g, w.chg g = w'.chg g := by
  rw [(blind_row_tells_exactly w w' hb hb' hg hh ho ho' hop).2]
  refine forall_congr' fun g => and_iff_left fun _ _ => ?_
  rw [no_hook_as_given c S h op o w hn (fun g hs => (hout g hs).1),
    no_hook_as_given c S h' op o' w' hn' (fun g hs => (hout g (hg ▸ hs)).2), hg]

/-- Rule: "nobody else learns what is hidden from everybody": a field of the table's names, a Secret, a Digest or a
redacted one is `{"changed":true}`, both sides at once, as today; and a write that is not the writer's own (no actor, a
handler's, one made for an outer write) leaves the row of today. -/
theorem others_as_today (w : Wrt F V) (g : F) :
    (w.hid g = true → row1 w g = row0 w g ∧ row0 w g = if w.chg g then some .whole else none) ∧
    (w.own = false → row1 w g = row0 w g) := by
  constructor <;> intro h <;>
    simp [row1, row0, trig1, trig0, note1, noteBy, note0, Wrt.hidden, h, sides_none]

/-- The mask that the allow rows of a get give (`rows`: the records each takes, no deny row taking them, and the fields
it shows). -/
def rowsMask (rows : List ((Rec F V → Bool) × (F → Bool))) (r : Rec F V) (g : F) : Bool :=
  !rows.any fun a => a.1 r && a.2 g

/-- The table's names: what some allow row of a get or a list leaves out, and every field where there is no such row. -/
def tableNames (rows : List ((Rec F V → Bool) × (F → Bool))) (g : F) : Bool :=
  rows.isEmpty || rows.any fun a => !a.2 g

omit [DecidableEq V] in
/-- Of a field that is none of the table's names, some row reads the resource, and the rows hide the whole record or
nothing. So what a reader of the trail reads now and did not before is a value of a record that the rules keep from its
WRITER, of a resource that they let somebody read, and never one of a field that a row's list leaves out. -/
theorem off_the_table_is_the_record (rows : List ((Rec F V → Bool) × (F → Bool))) (g : F)
    (h : tableNames rows g = false) :
    rows ≠ [] ∧ ∀ r, rowsMask rows r g = !rows.any fun a => a.1 r := by
  simp only [tableNames, Bool.or_eq_false_iff] at h
  refine ⟨fun e => by simp [e] at h, fun r => ?_⟩
  have h2 := h.2
  clear h
  induction rows with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h2
    have := ih h2.2
    simp only [rowsMask, List.any_cons, h2.1, Bool.and_true, Bool.not_or] at this ⊢
    rw [this]

/-- Rule: "it keeps what was asked", for a writer's own write and a field that is hidden from nobody by name. A create
has every value given that is stored; a value given to a record that the writer saw before has both sides, seen after or
not; one given to a record never seen has the new side alone. And no entry says less than today's. -/
theorem keeps_what_was_asked (w : Wrt F V) (ho : w.own = true) (g : F) (hh : w.hid g = false) :
    (∀ v, w.old = none → w.given g = some (some v) → w.new g = some v → row1 w g = some (.one (some v))) ∧
    (∀ o v, w.old = some o → w.given g = some v → w.new g = v → o g ≠ v →
      (w.mask o g = false → row1 w g = some (.pair (.val (o g)) (.val v))) ∧
      (w.mask o g = true → row1 w g = some (.pair .changed (.val v)))) ∧
    (∀ e, row0 w g = some e → e ≠ .whole → row1 w g = some e) := by
  refine ⟨fun v h1 h2 h3 => ?_, fun o v h1 h2 h3 h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩, fun e he hne => ?_⟩
  · by_cases hm : w.mask w.new g = true <;>
      simp [row1, trig1, note1, noteBy, Wrt.chg, Wrt.hidden, Wrt.asGiven, sides, full, *]
  · by_cases hm : w.mask w.new g = true <;>
      simp [row1, trig1, note1, noteBy, Wrt.chg, Wrt.hidden, Wrt.asGiven, sides, full, *]
  · by_cases hm : w.mask w.new g = true <;>
      simp [row1, trig1, note1, noteBy, Wrt.chg, Wrt.hidden, Wrt.asGiven, sides, full, *]
  · simp only [row0, trig0, note0] at he
    simp only [row1, trig1, note1, noteBy]
    by_cases hc : w.chg g = true <;> by_cases hd : w.hidden g = true <;> simp_all

/-- Rule: "a side is kept or hidden by itself": the whole of what z0 writes for a changed field of the writer's own
update. -/
theorem sides_apart (w : Wrt F V) (o : Rec F V) (ho : w.own = true) (hold : w.old = some o) (g : F)
    (hc : w.chg g = true) (hh : w.hid g = false) :
    let ko := !w.mask o g
    let kn := !w.mask w.new g || w.asGiven g
    row1 w g = some (if ko || kn then
      .pair (if ko then .val (o g) else .changed) (if kn then .val (w.new g) else .changed) else .whole) := by
  simp only [row1, trig1, note1, noteBy, Wrt.hidden, hold, hc, hh, ho]
  by_cases q10 : w.mask o g = true <;> by_cases q11 : w.mask w.new g = true <;> by_cases q12 : w.asGiven g = true <;>
    simp_all [sides, full]

/-- Rule: "a release beside this one". The trigger and the program each of either release: only the new trigger under
the new program writes the new row. The three other pairs write today's. -/
theorem release_pairs (w : Wrt F V) :
    trig0 (note0 w) w = row0 w ∧ trig0 (note1 w) w = row0 w ∧ trig1 (note0 w) w = row0 w ∧
      trig1 (note1 w) w = row1 w := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  funext g
  by_cases q : w.chg g = true <;> by_cases q' : w.hidden g = true <;>
    simp [row0, trig1, trig0, note0, sides_none, q, q']

end Trail

/-! ### Witness and controls of the trail

`note` is what a clerk writes and may not read; `vip` is what a Hook or a Default fills; `name` moves the record in and
out of sight. -/

/-- The clerk sees nothing. -/
def blind : Rec MF ℕ → MF → Bool := fun _ _ => true

/-- The clerk sees the record while `name` is 0 ("waiting"). -/
def whileNew : Rec MF ℕ → MF → Bool := fun r _ => r .name != some 0

def noName : MF → Bool := fun _ => false

/-- Witness: a blind create has what was sent and hides what a Hook filled in; an approval by one who saw the record
before and not after keeps both sides of its status and hides the new side of what a Hook changed; a blind patch has the
new value alone. Today each is names alone. -/
theorem trail_witness :
    let create : Wrt MF ℕ := ⟨none, rec3 0 7 5, blind, noName,
      fun | .vip => none | .name => some (some 0) | .note => some (some 5), true⟩
    let approve : Wrt MF ℕ := ⟨some (rec3 0 7 5), rec3 2 8 5, whileNew, noName, setName, true⟩
    let patch : Wrt MF ℕ := ⟨some (rec3 0 7 4), rec3 0 7 5, blind, noName, setNote, true⟩
    (row1 create .name = some (.one (some 0)) ∧ row1 create .note = some (.one (some 5)) ∧
      row1 create .vip = some .whole ∧ ∀ g, row0 create g = some .whole) ∧
    (row1 approve .name = some (.pair (.val (some 0)) (.val (some 2))) ∧
      row1 approve .vip = some (.pair (.val (some 7)) .changed) ∧ row1 approve .note = none ∧
      row0 approve .name = some .whole) ∧
    (row1 patch .note = some (.pair .changed (.val (some 5))) ∧ row0 patch .note = some .whole) := by
  decide

/-- Told today too: a blind patch of `note := 5` leaves no entry where the stored `note` is 5, and an entry where it is
4. The trail of names alone answers a guess as well. -/
theorem equal_is_told_today :
    let w (o : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 7 o), rec3 0 7 5, blind, noName, setNote, true⟩
    row0 (w 5) .note = none ∧ row0 (w 4) .note = some .whole ∧ row1 (w 5) .note = none := by
  decide

/-- Told from now on, the declassification of `SameKept`: a Hook that puts the hidden `vip` in the `note` that the clerk
sent. Two worlds that the clerk cannot tell apart, one row today and two in z0: the entry is hidden where the Hook made
another value. The value it made is in neither. -/
theorem hook_bit_is_new :
    let w (vip : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 vip 4), rec3 0 vip vip, blind, noName, setNote, true⟩
    Alike (w 5) (w 6) ∧ row0 (w 5) = row0 (w 6) ∧
    row1 (w 5) .note = some (.pair .changed (.val (some 5))) ∧ row1 (w 6) .note = some .whole ∧
    row1 (w 6) = row1 (w 7) := by
  unfold Alike; decide

/-- Control (which Default counts as given): `vip` is a flag that no client may send; its Default is 0, and a Hook sets
it by a rule of its own. The clerk creates a record and sends no `vip`. With the Default counted as given, their row
tells what the Hook decided; z0 counts it for no field that a client may not send, and gives one row. -/
theorem hookset_default_breaks :
    let sent : Body MF ℕ := fun g => if g = .vip then none else some (rec3 0 0 5 g)
    let filled : Body MF ℕ := fun g => some (rec3 0 0 5 g)
    let w (given : Body MF ℕ) (flag : ℕ) : Wrt MF ℕ := ⟨none, rec3 0 flag 5, blind, noName, given, true⟩
    Alike (w filled 0) (w filled 1) ∧ row0 (w filled 0) = row0 (w filled 1) ∧
    row1 (w filled 0) .vip = some (.one (some 0)) ∧ row1 (w filled 1) .vip = some .whole ∧
    row1 (w sent 0) = row1 (w sent 1) := by
  unfold Alike; decide

/-- Rival (the writer's mask dropped whole): the clerk reads in their own row the old value of what they patched. Two
worlds alike, two rows; z0 gives one. -/
theorem no_mask_breaks :
    let w (o : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 7 o), rec3 0 7 5, blind, noName, setNote, true⟩
    let all (w : Wrt MF ℕ) : Note MF := ⟨w.hid, fun _ => false, fun _ => false⟩
    Alike (w 3) (w 4) ∧ SameKept (w 3) (w 4) ∧
    trig1 (all (w 3)) (w 3) .note = some (.pair (.val (some 3)) (.val (some 5))) ∧
    trig1 (all (w 4)) (w 4) .note = some (.pair (.val (some 4)) (.val (some 5))) ∧ row1 (w 3) = row1 (w 4) := by
  unfold Alike SameKept; decide

/-- Rival (both sides kept when one is seen): an approver who sees the record before and not after reads the `vip` that
a Hook gave it as it left their sight; and one who sees it after and not before, the old `vip`. z0 gives one row. -/
theorem one_seen_both_kept_breaks :
    let out (v : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 7 5), rec3 2 v 5, whileNew, noName, setName, true⟩
    let into (v : ℕ) : Wrt MF ℕ := ⟨some (rec3 1 v 5), rec3 0 9 5, whileNew, noName,
      fun g => if g = .name then some (some 0) else none, true⟩
    let either (w : Wrt MF ℕ) : Note MF :=
      let k := fun g => (note1 w).keepOld g || (note1 w).keepNew g
      ⟨w.hidden, k, k⟩
    (Alike (out 8) (out 9) ∧ SameKept (out 8) (out 9) ∧
      trig1 (either (out 8)) (out 8) .vip ≠ trig1 (either (out 9)) (out 9) .vip ∧ row1 (out 8) = row1 (out 9)) ∧
    (Alike (into 7) (into 8) ∧ SameKept (into 7) (into 8) ∧
      trig1 (either (into 7)) (into 7) .vip ≠ trig1 (either (into 8)) (into 8) .vip ∧
      row1 (into 7) = row1 (into 8)) := by
  unfold Alike SameKept; exact ⟨by decide, by decide⟩

/-- Rival ("sent" judged by the name alone): a Hook puts the hidden `vip` in the `note` that the clerk sent, and the
clerk reads it. Neither value is the one sent, so the worlds agree on that bit too. -/
theorem sent_by_name_breaks :
    let w (vip : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 vip 4), rec3 0 vip vip, blind, noName, setNote, true⟩
    let byName (w : Wrt MF ℕ) : Note MF := noteBy (fun g => !w.mask w.new g || (w.given g).isSome) w
    Alike (w 6) (w 7) ∧ SameKept (w 6) (w 7) ∧
    trig1 (byName (w 6)) (w 6) .note = some (.pair .changed (.val (some 6))) ∧
    trig1 (byName (w 7)) (w 7) .note = some (.pair .changed (.val (some 7))) ∧ row1 (w 6) = row1 (w 7) := by
  unfold Alike SameKept; decide

/-- A JSON value of two members (0: the member is absent). -/
structure Json where
  a : ℕ
  b : ℕ
  deriving DecidableEq

/-- A patch of it: a member left out keeps the stored one (RFC 7396). -/
def mergeJ (base p : Json) : Json := ⟨if p.a = 0 then base.a else p.a, if p.b = 0 then base.b else p.b⟩

/-- Rival ("sent" judged against the record before the Hook): the patch of a JSON field is merged into the stored value,
so that record holds members the clerk never sent. Compared with it the entry is kept, and the clerk reads the hidden
member; compared with the member of the body it is hidden. -/
theorem compare_with_merged_breaks :
    let made (b : ℕ) : Rec MF Json := fun _ => some (mergeJ ⟨0, b⟩ ⟨1, 0⟩)
    let w (b : ℕ) : Wrt MF Json :=
      ⟨some fun _ => some ⟨0, b⟩, made b, fun _ _ => true, fun _ => false, fun _ => some (some ⟨1, 0⟩), true⟩
    let byMade (b : ℕ) : Note MF := noteBy (fun g => ((w b).given g).isSome && made b g == (w b).new g) (w b)
    Alike (w 8) (w 9) ∧ SameKept (w 8) (w 9) ∧
    trig1 (byMade 8) (w 8) .note = some (.pair .changed (.val (some ⟨1, 8⟩))) ∧
    trig1 (byMade 9) (w 9) .note = some (.pair .changed (.val (some ⟨1, 9⟩))) ∧
    row1 (w 8) .note = some .whole ∧ row1 (w 9) .note = some .whole := by
  unfold Alike SameKept; decide

/-- Rival ("sent" judged on core's record where the database makes the value): core's record holds the `note` that the
body repeats, and the column is computed as the row is stored. The row takes the column, so core must compare with what
is stored, and a Generated field is never "sent". -/
theorem compare_before_store_breaks :
    let core : Rec MF ℕ := rec3 1 7 5
    let w (v : ℕ) : Wrt MF ℕ := ⟨some (rec3 0 7 5), rec3 1 7 v, whileNew, noName,
      fun g => if g = .vip then none else some (core g), true⟩
    let byCore (w : Wrt MF ℕ) : Note MF := noteBy (fun g => !w.mask w.new g || w.given g == some (core g)) w
    Alike (w 8) (w 9) ∧ SameKept (w 8) (w 9) ∧
    trig1 (byCore (w 8)) (w 8) .note ≠ trig1 (byCore (w 9)) (w 9) .note ∧ row1 (w 8) = row1 (w 9) := by
  unfold Alike SameKept; decide

/-- Control (`own`): the write a Hook makes for the actor, of a record of its own, with the hidden `vip` in `note`. The
actor sent none of it. Taken for the actor's own body it is told to them; z0 leaves the row of today. -/
theorem inner_write_breaks :
    let w (own : Bool) (vip : ℕ) : Wrt MF ℕ := ⟨none, rec3 0 0 vip, blind, noName,
      fun g => some (rec3 0 0 vip g), own⟩
    row1 (w true 6) .note = some (.one (some 6)) ∧ row1 (w true 7) .note = some (.one (some 7)) ∧
    row1 (w false 6) = row1 (w false 7) ∧ row1 (w false 6) .note = some .whole := by
  decide

/-- Control (`hid`): a mask that hides a field from EVERY reader and is told to core as the writer's own (the value of a
setting declared redacted, on a row stamped open). Today it is in the list `hidden`. Were it not one of the names hidden
from everybody, the value sent would be kept for every reader of the trail. -/
theorem everyones_mask_breaks :
    let every : Rec MF ℕ → MF → Bool := fun _ g => g == .note
    let w (hid : MF → Bool) : Wrt MF ℕ := ⟨none, rec3 0 0 5, every, hid, fun g => some (rec3 0 0 5 g), true⟩
    row0 (w noName) .note = some .whole ∧ row1 (w noName) .note = some (.one (some 5)) ∧
    row1 (w (· == .note)) .note = some .whole ∧ row1 (w (· == .note)) .name = some (.one (some 0)) := by
  decide

/-- What another reader of the trail reads from now on: the value that a writer sent to a record kept from them. The
field is none of the table's names. -/
theorem others_read_what_was_sent :
    let rows : List ((Rec MF ℕ → Bool) × (MF → Bool)) := [(fun r => r .name == some 0, fun g => g != .vip)]
    let w : Wrt MF ℕ := ⟨some (rec3 1 7 4), rec3 1 8 5, rowsMask rows, tableNames rows, setNote, true⟩
    tableNames rows .vip = true ∧ tableNames rows .note = false ∧
    row0 w .note = some .whole ∧ row1 w .note = some (.pair .changed (.val (some 5))) ∧
    row1 w .vip = some .whole := by
  decide

/-- Control (the table's names are not the lists alone): a resource that some may write and no row reads. The lists
leave nothing out, so by them alone every value sent stands in the trail; z0 leaves the row of today. -/
theorem read_by_nobody_breaks :
    let rows : List ((Rec MF ℕ → Bool) × (MF → Bool)) := []
    let lists : MF → Bool := fun g => rows.any fun a => !a.2 g
    let w (hid : MF → Bool) : Wrt MF ℕ :=
      ⟨none, rec3 0 0 5, rowsMask rows, hid, fun g => some (rec3 0 0 5 g), true⟩
    row1 (w lists) .note = some (.one (some 5)) ∧ (∀ g, row1 (w (tableNames rows)) g = some .whole) ∧
    row1 (w (tableNames rows)) = row0 (w (tableNames rows)) := by
  decide

/-- What stays open: some row reads the resource, and a deny row keeps this record from everybody (here: `name` is 0).
No name is hidden from every reader, so the value sent is in the trail. -/
theorem denied_to_all_is_kept :
    let rows : List ((Rec MF ℕ → Bool) × (MF → Bool)) := [(fun r => r .name != some 0, fun _ => true)]
    let w : Wrt MF ℕ := ⟨none, rec3 0 0 5, rowsMask rows, tableNames rows, fun g => some (rec3 0 0 5 g), true⟩
    rowsMask rows w.new .note = true ∧ row0 w .note = some .whole ∧ row1 w .note = some (.one (some 5)) := by
  decide

end Z0laws.MaskWrite

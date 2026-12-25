import Mathlib.Tactic
import Z0laws.Rounding
import Z0laws.Cond3

/-!
# Builtins: the closed set of built-in functions, a Go meaning and a SQL twin each (story 18.53)

Source: hub `docs/round-table-85/flow.md` §3 ("Functions") and `adversary.md` B7; the rulings of RT85's synthesis item 6:
`round` is half-even with a written SQL twin (PostgreSQL's `round(numeric)` breaks a tie away from zero), `lower` and
`upper` go through the app's replaceable fold, a date in a zone is allowed in flow values only.

Model. A value is a number (`ℚ`) or a text (its code points). As in Cond3's `evE`, an expression is computed, empty
(NULL) or cannot be computed (`R3 := Option (Option V)`). A term is a literal, a field of the record (`col`), or a
built-in applied to terms: `lower upper trim length abs round(·, s)`, `concat min max date`, `split_part`. Go's meaning
`ev`: a failure in an argument fails; an argument outside its function's domain (a wrong type, an empty delimiter, a
field number that is not an integer in `[1, 2^31 - 1]`, a zone Go does not know) fails, even beside a NULL (as Cond3's
`NULL / 0`); otherwise a NULL argument gives NULL; otherwise the function's value. Types are checked at save and are
not modelled: the model reads a mistyped argument as outside the domain on both sides.

SQL. A SQL value is a value, NULL, or "the statement raises" (`SX`); a compiled term is a value and a boolean `ok`
(Cond3's `okS`); the judge reads `CASE WHEN ok THEN v END` (`read`). A closed term (no field: Bind has made every fact a
literal) is computed by Go at bind and sent as two parameters (`param`). Every other application is its twin, written
with PostgreSQL's own functions (`prim1`, `prim2`, `prim3`); `ok` adds the argument's domain test (`x IS NULL OR ...`).

The twins (the SQL each Go compile emits, `x`, `a`, `b` the arguments' value columns):
* `round(x, s)`: `(CASE WHEN floor(x * 1eS + 0.5) - x * 1eS = 0.5 AND mod(floor(x * 1eS + 0.5), 2) <> 0
  THEN floor(x * 1eS + 0.5) - 1 ELSE floor(x * 1eS + 0.5) END) * 1e-S`, `1eS` and `1e-S` numeric literals (`sqlRound`).
* `trim(x)`: `btrim(x, ' ')`; Go strips U+0020 only. `length(x)`: `char_length(x)`; Go counts code points. `abs(x)`: `abs(x)`.
* `concat(a, b)`: `a || b` (strict), never `concat(a, b)`, which skips a NULL.
* `min(a, b)`, `max`: `CASE WHEN a IS NULL OR b IS NULL THEN NULL ELSE LEAST(a, b) END` (`GREATEST`); numbers only.
* `split_part(x, d, n)`: `split_part(x, d, (CASE WHEN n >= 1 AND n = floor(n) AND n <= 2147483647 THEN n END)::int)`,
  `ok` adds `(d IS NULL OR d <> '') AND (n IS NULL OR (n >= 1 AND n = floor(n) AND n <= 2147483647))`.
* `lower`, `upper`: no twin (the fold is the app's Go function); in a row only over a closed term. `date`: no twin
  (each side reads its own zone database); never in a row.

Laws.
* Per function, Go equals SQL on every input, NULL and "cannot be computed" included, and the twin never raises:
  `round_twin` (with `heInt_eq`: the written expression is `Rounding.halfEven` on every rational), `trim_twin`,
  `length_twin`, `abs_twin`, `concat_twin`, `min_twin`, `max_twin`, `splitPart_twin`.
* `compile_faithful`: every term the save check admits in a table row (`rowOk`) compiles to SQL that never raises and
  whose `CASE WHEN ok THEN v END` is Go's three values, on every record.
* Refused at save: `rowOk_refuses_date`, `rowOk_refuses_fold` (a function with no exact twin is refused in a row);
  `flow_date_witness` (Go alone computes a date in a flow value).
* Propagation, as Cond3 says: `fails_propagate`, `null_propagates`, `domain_beats_null` (with Cond3's own `NULL / 0`).
Witness: `faithful_witness` (a currency tie `round(2.345, 2) = 2.34` and a NULL `min`, both sides, from a field).

Controls (each a weakened twin or save check that must fail):
* `pg_round_breaks`: PostgreSQL's `round` as the twin gives `2.35` and `-3` where half-even gives `2.34` and `-2`.
* `mod_one_breaks`: the twin with `mod(r, 2) = 1` keeps `-1` for `-1.5` (PostgreSQL's `mod` has the dividend's sign).
* `least_breaks`, `concat_fn_breaks`: bare `LEAST` and `concat()` skip a NULL where Go gives NULL; a twin built on
  either (`twin2On`) reads a value where Go reads NULL.
* `trim_space_breaks`: a Go `strings.TrimSpace` strips a tab `btrim` keeps; a twin built on it (`twin1On`) reads
  another text than Go's `trim`. `byte_length_breaks`: Go's `len` counts
  3 for `ễ`.
* `split_raw_raises` (no `CASE` on `n`: `n = 0` raises), `split_unguarded_breaks` (no domain test: `n = -1` reads
  from the end where Go cannot compute).
* `lower_col_breaks`, `date_breaks`: a save check that admits `lower` over a field or `date`, compiled to PostgreSQL's
  `lower` or `AT TIME ZONE`, is wrong whenever the two sides differ once; `c_locale_differs` shows they do
  (`lower` under `LC_CTYPE=C` leaves `Ễ`).

Assumed of PostgreSQL 18 (the definitions of the `pg`/`prim` functions; each is a Go test, not proved): the database
encoding is UTF8; numeric `+ - *` and `floor` are exact; `x * 1eS` with a numeric literal is exact (never `10 ^ S`,
which is double precision, and never `/ 10^S`, which rounds); `round(numeric)` breaks a tie away from zero; `mod` on
integers has the dividend's sign; `numeric::int` rounds a tie away from zero and raises outside int4; `split_part`
raises on field 0, reads from the end for a negative field, and for a non-empty delimiter and a field `n >= 1` is the
`n`-th piece or `''` (`field`, shared with Go: `strings.Split(x, d)[n-1]`); `btrim(x, ' ')` strips U+0020 at both
ends; `char_length` counts code points; `||`, `abs`, `split_part`, `btrim`, `char_length` are strict; `LEAST`,
`GREATEST` and `concat()` skip NULL; a `CASE` branch not taken is not evaluated; `IS NULL` is never NULL.

What it does NOT say: that Cond3's `Ex` carries these nodes (its laws are over `ℚ` alone; the Go compile must emit the
twins of this file inside `compileE`, and its `okS` must AND the domain tests); anything of `date`'s value (Go's own);
the text order (min and max are numbers only); a number turned to text.
-/

namespace Z0laws.Builtins

open Z0Laws.Rounding (halfEven)

/-- A text: its code points. -/
abbrev Txt := List Char

inductive V where
  | num (q : ℚ)
  | txt (s : Txt)
  deriving DecidableEq

/-- Cond3's three values: `none` cannot be computed, `some none` empty (NULL). -/
abbrev R3 := Option (Option V)

/-- Built-ins of one argument; `round s` rounds at `s` places, `s` a literal fixed at save. -/
inductive F1 where
  | lower | upper | trim | length | abs | round (s : ℕ)
  deriving DecidableEq

inductive F2 where
  | concat | min | max | date
  deriving DecidableEq

/-- A term: a literal, a field of the record, a built-in applied (`sp`: `split_part`). -/
inductive Tm (F : Type) where
  | lit (v : Option V)
  | col (f : F)
  | u (g : F1) (a : Tm F)
  | b (g : F2) (a c : Tm F)
  | sp (s d n : Tm F)

/-! ## Go -/

/-- What the app gives Go: the replaceable fold behind `lower` and `upper`, and its zone database (`day z t`: the
day of instant `t` in zone `z`, for a zone it knows). -/
structure W where
  lower : Txt → Txt
  upper : Txt → Txt
  known : Txt → Bool
  day : Txt → ℚ → ℚ

/-- Go's `round(x, s)`: half-even at `s` places, on exact decimals. -/
def goRound (s : ℕ) (q : ℚ) : ℚ := (halfEven (q * 10 ^ s) : ℚ) * (1 / 10) ^ s

/-- Go's `trim`: U+0020 stripped at both ends. -/
def trimSp (s : Txt) : Txt := ((s.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- A field number: an integer in `[1, 2^31 - 1]`. -/
def okN (q : ℚ) : Bool := decide (1 ≤ q) && decide ((⌊q⌋ : ℚ) = q) && decide (q ≤ 2147483647)

def d1 : F1 → V → Bool
  | .lower, .txt _ | .upper, .txt _ | .trim, .txt _ | .length, .txt _ => true
  | .abs, .num _ | .round _, .num _ => true
  | _, _ => false

def g1 (w : W) : F1 → V → V
  | .lower, .txt s => .txt (w.lower s)
  | .upper, .txt s => .txt (w.upper s)
  | .trim, .txt s => .txt (trimSp s)
  | .length, .txt s => .num s.length
  | .abs, .num q => .num |q|
  | .round s, .num q => .num (goRound s q)
  | _, v => v

def go1 (w : W) (g : F1) : R3 → R3
  | some a => if a.all (d1 g) then some (a.map (g1 w g)) else none
  | none => none

def dL : F2 → V → Bool
  | .concat, .txt _ => true
  | .min, .num _ | .max, .num _ | .date, .num _ => true
  | _, _ => false

def dR (w : W) : F2 → V → Bool
  | .concat, .txt _ => true
  | .min, .num _ | .max, .num _ => true
  | .date, .txt z => w.known z
  | _, _ => false

def g2 (w : W) : F2 → V → V → V
  | .concat, .txt a, .txt b => .txt (a ++ b)
  | .min, .num a, .num b => .num (min a b)
  | .max, .num a, .num b => .num (max a b)
  | .date, .num t, .txt z => .num (w.day z t)
  | _, a, _ => a

def go2 (w : W) (g : F2) : R3 → R3 → R3
  | some a, some b => if a.all (dL g) && b.all (dR w g) then some (a.bind fun x => b.map (g2 w g x)) else none
  | _, _ => none

def dS : V → Bool
  | .txt _ => true
  | _ => false

def dD : V → Bool
  | .txt d => !d.isEmpty
  | _ => false

def dN : V → Bool
  | .num q => okN q
  | _ => false

/-- `field x d n`: the `n`-th piece of `x` split on the non-empty `d`, or `''` past the end (shared by both sides). -/
def gSp (field : Txt → Txt → ℕ → Txt) : V → V → V → V
  | .txt s, .txt d, .num n => .txt (field s d ⌊n⌋.toNat)
  | a, _, _ => a

def go3 (field : Txt → Txt → ℕ → Txt) : R3 → R3 → R3 → R3
  | some a, some b, some c =>
    if a.all dS && b.all dD && c.all dN then some (a.bind fun x => b.bind fun y => c.map (gSp field x y)) else none
  | _, _, _ => none

variable {F : Type}

/-- Go's meaning of a term on record `r`. -/
def ev (w : W) (field : Txt → Txt → ℕ → Txt) (r : F → Option V) : Tm F → R3
  | .lit v => some v
  | .col f => some (r f)
  | .u g a => go1 w g (ev w field r a)
  | .b g a c => go2 w g (ev w field r a) (ev w field r c)
  | .sp s d n => go3 field (ev w field r s) (ev w field r d) (ev w field r n)

/-- A term reads no field. -/
def closed : Tm F → Bool
  | .lit _ => true
  | .col _ => false
  | .u _ a => closed a
  | .b _ a c => closed a && closed c
  | .sp s d n => closed s && closed d && closed n

/-- The save check of a table row: no `date`; `lower` and `upper` only over a closed term. -/
def rowOk : Tm F → Bool
  | .lit _ => true
  | .col _ => true
  | .u g a => (if g = .lower ∨ g = .upper then closed a else true) && rowOk a
  | .b g a c => g != .date && rowOk a && rowOk c
  | .sp s d n => rowOk s && rowOk d && rowOk n

/-! ## SQL -/

/-- A SQL value: `none` the statement raises, `some none` NULL. -/
abbrev SX := Option (Option V)

/-- A compiled term: its value and its `ok` (it can be computed). -/
structure SQ where
  v : SX
  ok : Bool

/-- What the judge reads: `CASE WHEN ok THEN v END`, a value that cannot be computed when `ok` is FALSE. -/
def read (q : SQ) : R3 := if q.ok then q.v else none

/-- What PostgreSQL brings that Go does not share: `lower` and `upper` under the database's `LC_CTYPE`, its zone
database (`none`: an unknown zone raises), `split_part` with a negative field. -/
structure P where
  lower : Txt → Txt
  upper : Txt → Txt
  day : Txt → ℚ → Option ℚ
  splitEnd : Txt → Txt → ℕ → Txt

/-- PostgreSQL `round(numeric)`: a tie away from zero. -/
def pgRound (q : ℚ) : ℤ := if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋

/-- The written half-even on PostgreSQL's `floor` and `mod` (`Int.tmod`: the dividend's sign). -/
def heInt (y : ℚ) : ℤ := if ((⌊y + 1 / 2⌋ : ℤ) : ℚ) - y = 1 / 2 ∧ (⌊y + 1 / 2⌋).tmod 2 ≠ 0 then ⌊y + 1 / 2⌋ - 1
  else ⌊y + 1 / 2⌋

/-- The twin of `round(x, s)`. -/
def sqlRound (s : ℕ) (q : ℚ) : ℚ := (heInt (q * 10 ^ s) : ℚ) * (1 / 10) ^ s

/-- PostgreSQL `btrim(x, cs)`. -/
def btrim (cs s : Txt) : Txt := ((s.dropWhile cs.contains).reverse.dropWhile cs.contains).reverse

/-- A strict PostgreSQL function of one argument: NULL in, NULL out; a raise stays a raise. -/
def strict1 (f : V → SX) : SX → SX
  | some (some v) => f v
  | x => x

/-- The domain test `x IS NULL OR ...` of an argument (a raise reads as FALSE: it is never met, `compile_faithful`). -/
def okv (d : V → Bool) : SX → Bool
  | some x => x.all d
  | none => false

/-- The value of a one-argument twin on a non-NULL value; a mistyped argument (refused at save) is NULL. -/
def prim1 (p : P) : F1 → V → SX
  | .lower, .txt s => some (some (.txt (p.lower s)))
  | .upper, .txt s => some (some (.txt (p.upper s)))
  | .trim, .txt s => some (some (.txt (btrim [' '] s)))
  | .length, .txt s => some (some (.num s.length))
  | .abs, .num q => some (some (.num |q|))
  | .round s, .num q => some (some (.num (sqlRound s q)))
  | _, _ => some none

def twin1 (p : P) (g : F1) (a : SQ) : SQ := ⟨strict1 (prim1 p g) a.v, a.ok && okv (d1 g) a.v⟩

/-- PostgreSQL `LEAST` (`GREATEST` with `mx`): NULL arguments are skipped. -/
def pgLeast (mx : Bool) : Option V → Option V → Option V
  | some (.num a), some (.num b) => some (.num (if mx then max a b else min a b))
  | some x, none => some x
  | none, y => y
  | some x, some _ => some x

/-- The SQL domain test of a second argument: as Go's, except `date`, where PostgreSQL decides (it raises). -/
def dRs : F2 → V → Bool
  | .concat, .txt _ => true
  | .min, .num _ | .max, .num _ => true
  | .date, .txt _ => true
  | _, _ => false

def prim2 (p : P) : F2 → Option V → Option V → SX
  | .concat, some (.txt x), some (.txt y) => some (some (.txt (x ++ y)))
  | .concat, _, _ => some none
  | .min, a, b => if a.isNone || b.isNone then some none else some (pgLeast false a b)
  | .max, a, b => if a.isNone || b.isNone then some none else some (pgLeast true a b)
  | .date, some (.num t), some (.txt z) => (p.day z t).map fun d => some (.num d)
  | .date, _, _ => some none

def twin2 (p : P) (g : F2) (a b : SQ) : SQ :=
  ⟨(match a.v, b.v with
    | some x, some y => prim2 p g x y
    | _, _ => none), a.ok && b.ok && okv (dL g) a.v && okv (dRs g) b.v⟩

/-- PostgreSQL `split_part(x, d, k)` on an int `k`. -/
def pgSplit (field : Txt → Txt → ℕ → Txt) (p : P) (s d : Txt) (k : ℤ) : SX :=
  if k = 0 then none
  else if d = [] then some (some (.txt (if k = 1 ∨ k = -1 then s else [])))
  else if 0 < k then some (some (.txt (field s d k.toNat)))
  else some (some (.txt (p.splitEnd s d (-k).toNat)))

/-- PostgreSQL `numeric::int`: a tie away from zero, a raise outside int4. -/
def pgInt (q : ℚ) : Option ℤ :=
  if -2147483648 ≤ pgRound q ∧ pgRound q ≤ 2147483647 then some (pgRound q) else none

/-- `split_part(x, d, (CASE WHEN <okN n> THEN n END)::int)` on non-NULL-or-NULL values. -/
def prim3 (field : Txt → Txt → ℕ → Txt) (p : P) : Option V → Option V → Option V → SX
  | some (.txt s), some (.txt d), some (.num n) =>
    if okN n then (match pgInt n with
      | some k => pgSplit field p s d k
      | none => none) else some none
  | _, _, _ => some none

def twin3 (field : Txt → Txt → ℕ → Txt) (p : P) (a b c : SQ) : SQ :=
  ⟨(match a.v, b.v, c.v with
    | some x, some y, some z => prim3 field p x y z
    | _, _, _ => none), a.ok && b.ok && c.ok && okv dS a.v && okv dD b.v && okv dN c.v⟩

/-- A closed term computed by Go at bind: its value and its `ok` as two parameters. -/
def param (x : R3) : SQ := ⟨some (x.getD none), x.isSome⟩

/-- The compile of a term on record `r`. -/
def sq (w : W) (p : P) (field : Txt → Txt → ℕ → Txt) (r : F → Option V) : Tm F → SQ
  | .lit v => ⟨some v, true⟩
  | .col f => ⟨some (r f), true⟩
  | .u g a => if closed a then param (ev w field (fun _ => none) (.u g a)) else twin1 p g (sq w p field r a)
  | .b g a c => if closed a && closed c then param (ev w field (fun _ => none) (.b g a c))
    else twin2 p g (sq w p field r a) (sq w p field r c)
  | .sp s d n => if closed s && closed d && closed n then param (ev w field (fun _ => none) (.sp s d n))
    else twin3 field p (sq w p field r s) (sq w p field r d) (sq w p field r n)

/-! ## The round twin -/

/-- The written expression is half-even on every rational. -/
theorem heInt_eq (y : ℚ) : heInt y = halfEven y := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  unfold heInt halfEven
  rcases lt_trichotomy (y - ⌊y⌋) (1 / 2) with h | h | h
  · have hr : ⌊y + 1 / 2⌋ = ⌊y⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [hr, if_pos h, if_neg]
    rintro ⟨he, -⟩; linarith
  · have hr : ⌊y + 1 / 2⌋ = ⌊y⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hn : ¬ (y - ⌊y⌋ < 1 / 2) := by linarith
    have hn' : ¬ (1 / 2 < y - ⌊y⌋) := by linarith
    have ht : ((⌊y⌋ + 1 : ℤ) : ℚ) - y = 1 / 2 := by push_cast; linarith
    rw [hr, if_neg hn, if_neg hn']
    have hp : (⌊y⌋ + 1).tmod 2 ≠ 0 ↔ ⌊y⌋ % 2 = 0 := by
      rw [Ne, ← Int.dvd_iff_tmod_eq_zero]; omega
    by_cases he : ⌊y⌋ % 2 = 0
    · rw [if_pos ⟨ht, hp.2 he⟩, if_pos he]; ring
    · rw [if_neg (fun h => he (hp.1 h.2)), if_neg he]
  · have hr : ⌊y + 1 / 2⌋ = ⌊y⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hn : ¬ (y - ⌊y⌋ < 1 / 2) := by linarith
    rw [hr, if_neg hn, if_pos h, if_neg]
    rintro ⟨he, -⟩; push_cast at he; linarith

theorem sqlRound_eq (s : ℕ) (q : ℚ) : sqlRound s q = goRound s q := by
  simp [sqlRound, goRound, heInt_eq]

theorem btrim_sp (s : Txt) : btrim [' '] s = trimSp s := by
  have h : ([' '] : Txt).contains = (· == ' ') := by funext c; cases h : c == ' ' <;> simp_all
  simp [btrim, trimSp, h]

/-! ## One law per function -/

/-- A one-argument twin (all but the fold) never raises on arguments that do not, and the judge reads Go's value. -/
theorem twin1_faithful (w : W) (p : P) (g : F1) (hl : g ≠ .lower) (hu : g ≠ .upper) (a : SQ) (ha : a.v ≠ none) :
    (twin1 p g a).v ≠ none ∧ read (twin1 p g a) = go1 w g (read a) := by
  rcases a with ⟨_ | x, ok⟩
  · exact absurd rfl ha
  cases ok <;> rcases x with _ | v
  all_goals first
    | (simp [twin1, read, go1, strict1, okv]; done)
    | (cases g <;> cases v <;> simp_all [twin1, read, go1, strict1, okv, prim1, d1, g1, sqlRound_eq, btrim_sp])

/-- A two-argument twin (all but `date`) never raises on arguments that do not, and the judge reads Go's value. -/
theorem twin2_faithful (w : W) (p : P) (g : F2) (hd : g ≠ .date) (a b : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none) :
    (twin2 p g a b).v ≠ none ∧ read (twin2 p g a b) = go2 w g (read a) (read b) := by
  rcases a with ⟨_ | x, oka⟩
  · exact absurd rfl ha
  rcases b with ⟨_ | y, okb⟩
  · exact absurd rfl hb
  cases oka <;> cases okb <;> rcases x with _ | x <;> rcases y with _ | y <;> cases g <;> (try cases x) <;>
    (try cases y) <;> simp_all [twin2, read, go2, prim2, okv, dL, dR, dRs, g2, pgLeast]

theorem okN_pgInt {n : ℚ} (h : okN n = true) : pgInt n = some ⌊n⌋ ∧ 1 ≤ ⌊n⌋ := by
  simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hr : pgRound n = ⌊n⌋ := by
    unfold pgRound
    rw [if_pos (by linarith), Int.floor_eq_iff]
    constructor <;> linarith
  have hf1 : (1 : ℚ) ≤ ((⌊n⌋ : ℤ) : ℚ) := by rw [h2]; exact h1
  have hf3 : ((⌊n⌋ : ℤ) : ℚ) ≤ 2147483647 := by rw [h2]; exact h3
  have e1 : (1 : ℤ) ≤ ⌊n⌋ := by exact_mod_cast hf1
  have e3 : ⌊n⌋ ≤ 2147483647 := by exact_mod_cast hf3
  refine ⟨?_, e1⟩
  simp only [pgInt, hr]
  rw [if_pos ⟨by omega, e3⟩]

/-- The `split_part` twin never raises: the `CASE` keeps field 0 and a field outside int4 away from it. -/
theorem prim3_ne (field : Txt → Txt → ℕ → Txt) (p : P) (x y z : Option V) : prim3 field p x y z ≠ none := by
  rcases x with _ | (_ | s) <;> rcases y with _ | (_ | d) <;> rcases z with _ | (n | _)
  all_goals try (simp [prim3]; done)
  by_cases hn : okN n = true
  · obtain ⟨h1, h2⟩ := okN_pgInt hn
    simp only [prim3, hn, if_true, h1, pgSplit, show ⌊n⌋ ≠ 0 by omega, if_false]
    split_ifs <;> simp
  · simp [prim3, hn]

theorem prim3_dom (field : Txt → Txt → ℕ → Txt) (p : P) (s d : Txt) (n : ℚ) (hd : d ≠ []) (hn : okN n = true) :
    prim3 field p (some (.txt s)) (some (.txt d)) (some (.num n)) = some (some (.txt (field s d ⌊n⌋.toNat))) := by
  obtain ⟨h1, h2⟩ := okN_pgInt hn
  simp only [prim3, hn, if_true, h1, pgSplit, hd, if_false]
  rw [if_neg (by omega), if_pos (by omega)]

/-- The `split_part` twin: Go's value on every input, NULL, an empty delimiter and every field number included. -/
theorem twin3_faithful (field : Txt → Txt → ℕ → Txt) (p : P) (a b c : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none)
    (hc : c.v ≠ none) :
    (twin3 field p a b c).v ≠ none ∧ read (twin3 field p a b c) = go3 field (read a) (read b) (read c) := by
  rcases a with ⟨_ | x, oka⟩
  · exact absurd rfl ha
  rcases b with ⟨_ | y, okb⟩
  · exact absurd rfl hb
  rcases c with ⟨_ | z, okc⟩
  · exact absurd rfl hc
  refine ⟨by simpa [twin3] using prim3_ne field p x y z, ?_⟩
  cases oka <;> cases okb <;> cases okc <;> simp only [twin3, read, go3, okv, Bool.false_and, Bool.and_false,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  rcases x with _ | (_ | s) <;> rcases y with _ | (_ | d) <;> rcases z with _ | (n | _)
  all_goals try (simp [dS, dD, dN, gSp, prim3]; done)
  by_cases hd : d = [] <;> by_cases hn : okN n = true <;> simp [dS, dD, dN, gSp, hd, hn, prim3_dom]

/-! ## The compile -/

theorem ev_closed (w : W) (field : Txt → Txt → ℕ → Txt) {t : Tm F} (h : closed t = true) (r r' : F → Option V) :
    ev w field r t = ev w field r' t := by
  induction t with
  | lit => rfl
  | col => simp [closed] at h
  | u g a ih => simp only [closed] at h; simp only [ev]; rw [ih h]
  | b g a c iha ihc =>
    simp only [closed, Bool.and_eq_true] at h; simp only [ev]; rw [iha h.1, ihc h.2]
  | sp s d n ihs ihd ihn =>
    simp only [closed, Bool.and_eq_true] at h; simp only [ev]; rw [ihs h.1.1, ihd h.1.2, ihn h.2]

theorem param_read (x : R3) : (param x).v ≠ none ∧ read (param x) = x := by
  cases x <;> simp [param, read]

/-- **The law.** Every term a table row may hold compiles to SQL that never raises, and the judge's
`CASE WHEN ok THEN v END` is Go's value on every record: computed, NULL, or cannot be computed. -/
theorem compile_faithful (w : W) (p : P) (field : Txt → Txt → ℕ → Txt) (r : F → Option V) (t : Tm F)
    (ht : rowOk t = true) : (sq w p field r t).v ≠ none ∧ read (sq w p field r t) = ev w field r t := by
  induction t with
  | lit v => simp [sq, read, ev]
  | col f => simp [sq, read, ev]
  | u g a ih =>
    simp only [rowOk, Bool.and_eq_true] at ht
    obtain ⟨hg, ha⟩ := ht
    simp only [sq]
    split_ifs with hc
    · rw [(param_read _).2, ev_closed w field (t := .u g a) (by simpa [closed] using hc) _ r]
      exact ⟨(param_read _).1, rfl⟩
    · have hl : g ≠ .lower := by rintro rfl; simp_all
      have hu : g ≠ .upper := by rintro rfl; simp_all
      obtain ⟨h1, h2⟩ := ih ha
      obtain ⟨k1, k2⟩ := twin1_faithful w p g hl hu _ h1
      exact ⟨k1, by rw [k2, h2]; rfl⟩
  | b g a c iha ihc =>
    simp only [rowOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    obtain ⟨⟨hg, ha⟩, hc⟩ := ht
    simp only [sq]
    split_ifs with hcl
    · rw [(param_read _).2, ev_closed w field (t := .b g a c) (by simpa [closed] using hcl) _ r]
      exact ⟨(param_read _).1, rfl⟩
    · obtain ⟨h1, h2⟩ := iha ha
      obtain ⟨h3, h4⟩ := ihc hc
      obtain ⟨k1, k2⟩ := twin2_faithful w p g hg _ _ h1 h3
      exact ⟨k1, by rw [k2, h2, h4]; rfl⟩
  | sp s d n ihs ihd ihn =>
    simp only [rowOk, Bool.and_eq_true] at ht
    obtain ⟨⟨hs, hd⟩, hn⟩ := ht
    simp only [sq]
    split_ifs with hcl
    · rw [(param_read _).2, ev_closed w field (t := .sp s d n) (by simpa [closed] using hcl) _ r]
      exact ⟨(param_read _).1, rfl⟩
    · obtain ⟨h1, h2⟩ := ihs hs
      obtain ⟨h3, h4⟩ := ihd hd
      obtain ⟨h5, h6⟩ := ihn hn
      obtain ⟨k1, k2⟩ := twin3_faithful field p _ _ _ h1 h3 h5
      exact ⟨k1, by rw [k2, h2, h4, h6]; rfl⟩

/-! ## One law per function, by name -/

section PerFunction
variable (w : W) (p : P)

theorem round_twin (s : ℕ) (a : SQ) (ha : a.v ≠ none) :
    (twin1 p (.round s) a).v ≠ none ∧ read (twin1 p (.round s) a) = go1 w (.round s) (read a) :=
  twin1_faithful w p _ (by simp) (by simp) a ha

theorem trim_twin (a : SQ) (ha : a.v ≠ none) :
    (twin1 p .trim a).v ≠ none ∧ read (twin1 p .trim a) = go1 w .trim (read a) :=
  twin1_faithful w p _ (by simp) (by simp) a ha

theorem length_twin (a : SQ) (ha : a.v ≠ none) :
    (twin1 p .length a).v ≠ none ∧ read (twin1 p .length a) = go1 w .length (read a) :=
  twin1_faithful w p _ (by simp) (by simp) a ha

theorem abs_twin (a : SQ) (ha : a.v ≠ none) :
    (twin1 p .abs a).v ≠ none ∧ read (twin1 p .abs a) = go1 w .abs (read a) :=
  twin1_faithful w p _ (by simp) (by simp) a ha

theorem concat_twin (a b : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none) :
    (twin2 p .concat a b).v ≠ none ∧ read (twin2 p .concat a b) = go2 w .concat (read a) (read b) :=
  twin2_faithful w p _ (by simp) a b ha hb

theorem min_twin (a b : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none) :
    (twin2 p .min a b).v ≠ none ∧ read (twin2 p .min a b) = go2 w .min (read a) (read b) :=
  twin2_faithful w p _ (by simp) a b ha hb

theorem max_twin (a b : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none) :
    (twin2 p .max a b).v ≠ none ∧ read (twin2 p .max a b) = go2 w .max (read a) (read b) :=
  twin2_faithful w p _ (by simp) a b ha hb

theorem splitPart_twin (field : Txt → Txt → ℕ → Txt) (a b c : SQ) (ha : a.v ≠ none) (hb : b.v ≠ none)
    (hc : c.v ≠ none) :
    (twin3 field p a b c).v ≠ none ∧ read (twin3 field p a b c) = go3 field (read a) (read b) (read c) :=
  twin3_faithful field p a b c ha hb hc

end PerFunction

/-! ## Refused at save, and Go alone in a flow value -/

theorem rowOk_refuses_date (a c : Tm F) : rowOk (.b .date a c) = false := by simp [rowOk]

theorem rowOk_refuses_fold (g : F1) (hg : g = .lower ∨ g = .upper) (a : Tm F) (ha : closed a = false) :
    rowOk (.u g a) = false := by simp [rowOk, hg, ha]

/-- A flow value is computed by Go alone: a date in a zone Go knows is a value. -/
theorem flow_date_witness (w : W) (field : Txt → Txt → ℕ → Txt) (r : F → Option V) (t : ℚ) (z : Txt)
    (hz : w.known z = true) :
    ev w field r (.b .date (.lit (some (.num t))) (.lit (some (.txt z)))) = some (some (.num (w.day z t))) := by
  simp [ev, go2, dL, dR, g2, hz]

/-! ## NULL and "cannot be computed", as Cond3 says -/

theorem fails_propagate (w : W) (field : Txt → Txt → ℕ → Txt) (g : F1) (h : F2) (a b c : R3) :
    go1 w g none = none ∧ go2 w h none b = none ∧ go2 w h a none = none ∧
    go3 field none b c = none ∧ go3 field a none c = none ∧ go3 field a b none = none := by
  cases a <;> cases b <;> cases c <;> simp [go1, go2, go3]

theorem null_propagates (w : W) (field : Txt → Txt → ℕ → Txt) (g : F1) (h : F2) (x y : Option V)
    (hx : x.all (dL h) = true) (hy : y.all (dR w h) = true) (s d n : Option V) (hs : s.all dS = true)
    (hd : d.all dD = true) (hn : n.all dN = true) :
    go1 w g (some none) = some none ∧ go2 w h (some none) (some y) = some none ∧
    go2 w h (some x) (some none) = some none ∧ go3 field (some none) (some d) (some n) = some none ∧
    go3 field (some s) (some none) (some n) = some none ∧ go3 field (some s) (some d) (some none) = some none := by
  simp [go1, go2, go3, hx, hy, hs, hd, hn]

/-- An argument outside its domain fails even beside a NULL, as Cond3's `NULL / 0` does. -/
theorem domain_beats_null (field : Txt → Txt → ℕ → Txt) :
    go3 field (some none) (some (some (.txt []))) (some (some (.num 1))) = none ∧
    go3 field (some none) (some (some (.txt [',']))) (some (some (.num 0))) = none ∧
    Cond3.arE .div (some none) (some (some 0)) = none := by
  refine ⟨by simp [go3, dD], by simp [go3, dD, dN, okN], rfl⟩

/-! ## Witness -/

/-- A world: the fold is the identity, no zone, no field. -/
def w0 : W := ⟨id, id, fun _ => false, fun _ _ => 0⟩
def p0 : P := ⟨id, id, fun _ _ => none, fun _ _ _ => []⟩
def f0 : Txt → Txt → ℕ → Txt := fun _ _ _ => []

/-- `round(price, 2)` with price `2.345` (a tie) is `2.34` on both sides; `min(qty, 3)` with an empty `qty` is NULL on
both sides; both terms read a field, so they go through the twins, not through `param`. -/
theorem faithful_witness :
    rowOk (.u (.round 2) (.col ()) : Tm Unit) = true ∧
    ev w0 f0 (fun _ => some (.num (469 / 200))) (.u (.round 2) (.col ())) = some (some (.num (117 / 50))) ∧
    read (sq w0 p0 f0 (fun _ => some (.num (469 / 200))) (.u (.round 2) (.col ()))) = some (some (.num (117 / 50))) ∧
    rowOk (.b .min (.col ()) (.lit (some (.num 3))) : Tm Unit) = true ∧
    ev w0 f0 (fun _ => none) (.b .min (.col ()) (.lit (some (.num 3))) : Tm Unit) = some none ∧
    read (sq w0 p0 f0 (fun _ => none) (.b .min (.col ()) (.lit (some (.num 3))) : Tm Unit)) = some none := by
  decide +kernel

/-! ## Controls -/

/-- PostgreSQL's `round` at `s` places. -/
def pgRoundAt (s : ℕ) (q : ℚ) : ℚ := (pgRound (q * 10 ^ s) : ℚ) * (1 / 10) ^ s

/-- Control: PostgreSQL's `round` as the twin gives `2.35` for the currency tie `2.345` and `-3` for `-2.5`, where
half-even (Go, and the written twin) gives `2.34` and `-2`. -/
theorem pg_round_breaks :
    pgRoundAt 2 (469 / 200) = 47 / 20 ∧ goRound 2 (469 / 200) = 117 / 50 ∧ sqlRound 2 (469 / 200) = 117 / 50 ∧
    pgRoundAt 0 (-5 / 2) = -3 ∧ goRound 0 (-5 / 2) = -2 ∧ sqlRound 0 (-5 / 2) = -2 := by
  decide +kernel

/-- The written twin with `mod(r, 2) = 1` in place of `<> 0`. -/
def heIntOne (y : ℚ) : ℤ := if ((⌊y + 1 / 2⌋ : ℤ) : ℚ) - y = 1 / 2 ∧ (⌊y + 1 / 2⌋).tmod 2 = 1 then ⌊y + 1 / 2⌋ - 1
  else ⌊y + 1 / 2⌋

/-- Control: `mod(-1, 2)` is `-1` in PostgreSQL, so the `= 1` twin keeps `-1` for `-1.5`; half-even is `-2`. -/
theorem mod_one_breaks : heIntOne (-3 / 2) = -1 ∧ halfEven (-3 / 2) = -2 ∧ heInt (-3 / 2) = -2 := by
  decide +kernel

/-- A one-argument twin on the primitive `pr` in place of `prim1`: a control's mutant. -/
def twin1On (pr : V → SX) (g : F1) (a : SQ) : SQ := ⟨strict1 pr a.v, a.ok && okv (d1 g) a.v⟩

/-- A two-argument twin on the primitive `pr` in place of `prim2`: a control's mutant. -/
def twin2On (pr : Option V → Option V → SX) (g : F2) (a b : SQ) : SQ :=
  ⟨(match a.v, b.v with
    | some x, some y => pr x y
    | _, _ => none), a.ok && b.ok && okv (dL g) a.v && okv (dRs g) b.v⟩

/-- Control: a bare `LEAST` skips the NULL (`LEAST(1, NULL) = 1`); Go's `min(1, NULL)` is NULL. The twin built on it
reads `1` where Go reads NULL; the real twin reads Go's NULL (review of 18.53, L2: the control reaches `read`). -/
theorem least_breaks (w : W) (p : P) :
    pgLeast false (some (.num 1)) none = some (.num 1) ∧
    read (twin2On (fun a b => some (pgLeast false a b)) .min (param (some (some (.num 1)))) (param (some none))) ≠
      go2 w .min (read (param (some (some (.num 1))))) (read (param (some none))) ∧
    read (twin2 p .min (param (some (some (.num 1)))) (param (some none))) =
      go2 w .min (read (param (some (some (.num 1))))) (read (param (some none)))  := by
  refine ⟨by simp [pgLeast], ?_, (twin2_faithful w p .min (by decide) _ _ (by simp [param]) (by simp [param])).2⟩
  simp [twin2On, param, read, pgLeast, go2, dL, dR, dRs, okv]

/-- PostgreSQL `concat()`: a NULL is skipped. -/
def pgConcatFn : Option V → Option V → Option V
  | some (.txt a), some (.txt b) => some (.txt (a ++ b))
  | some x, none => some x
  | none, y => y
  | some x, some _ => some x

/-- Control: `concat('a', NULL)` is `'a'`; Go's `concat` of a NULL is NULL (`'a' || NULL`). The twin built on
`concat()` reads `'a'` where Go reads NULL; the real twin (`||`) reads Go's NULL. -/
theorem concat_fn_breaks (w : W) (p : P) :
    pgConcatFn (some (.txt ['a'])) none = some (.txt ['a']) ∧
    read (twin2On (fun a b => some (pgConcatFn a b)) .concat (param (some (some (.txt ['a'])))) (param (some none))) ≠
      go2 w .concat (read (param (some (some (.txt ['a']))))) (read (param (some none))) ∧
    read (twin2 p .concat (param (some (some (.txt ['a'])))) (param (some none))) =
      go2 w .concat (read (param (some (some (.txt ['a']))))) (read (param (some none))) := by
  refine ⟨by simp [pgConcatFn], ?_, (twin2_faithful w p .concat (by decide) _ _ (by simp [param]) (by simp [param])).2⟩
  simp [twin2On, param, read, pgConcatFn, go2, dL, dR, dRs, okv]

/-- The ASCII white space of Go's `strings.TrimSpace`. -/
def ws : Txt := [' ', '\t', '\n', '\r', '\x0B', '\x0C']

/-- Control: Go's `strings.TrimSpace` (its ASCII part) strips a tab that `btrim(x, ' ')` keeps. A twin built on
`btrim(x, <white space>)` reads `A` where Go's `trim` (U+0020 only) reads the tab and `A`; the real twin reads Go's. -/
theorem trim_space_breaks (w : W) (p : P) :
    btrim ws ['\t', 'A'] = ['A'] ∧ btrim [' '] ['\t', 'A'] = ['\t', 'A'] ∧
    read (twin1On (fun v => match v with
        | .txt s => some (some (.txt (btrim ws s)))
        | v => some (some v)) .trim (param (some (some (.txt ['\t', 'A']))))) ≠
      go1 w .trim (read (param (some (some (.txt ['\t', 'A']))))) ∧
    read (twin1 p .trim (param (some (some (.txt ['\t', 'A']))))) =
      go1 w .trim (read (param (some (some (.txt ['\t', 'A']))))) := by
  have h1 : btrim ws ['\t', 'A'] = ['A'] := by decide
  have h2 : trimSp ['\t', 'A'] = ['\t', 'A'] := by decide
  refine ⟨h1, by decide, ?_, (twin1_faithful w p .trim (by decide) (by decide) _ (by simp [param])).2⟩
  simp [twin1On, param, read, strict1, okv, d1, go1, g1, h1, h2]

/-- Control: Go's `len` counts the UTF-8 bytes, 3 for `ễ`; `char_length` counts one code point. -/
theorem byte_length_breaks : (['ễ'].map Char.utf8Size).sum = 3 ∧ (['ễ'] : Txt).length = 1 := by
  decide

/-- Control: without the `CASE` on `n`, field 0 reaches `split_part`, which raises; with it, the value is NULL and
`ok` is FALSE, Go's "cannot be computed". -/
theorem split_raw_raises (field : Txt → Txt → ℕ → Txt) (p : P) (s d : Txt) :
    pgSplit field p s d 0 = none ∧ prim3 field p (some (.txt s)) (some (.txt d)) (some (.num 0)) = some none ∧
    go3 field (some (some (.txt s))) (some (some (.txt d))) (some (some (.num 0))) = none := by
  refine ⟨by simp [pgSplit], by simp [prim3, okN], by simp [go3, dN, okN]⟩

/-- Control: without the domain test on `n`, `split_part(x, ',', -1)` reads the last piece (PostgreSQL 14+) where Go
cannot compute. -/
theorem split_unguarded_breaks (field : Txt → Txt → ℕ → Txt) (p : P) (s : Txt) :
    (match pgInt (-1) with
      | some k => pgSplit field p s [','] k
      | none => none) = some (some (.txt (p.splitEnd s [','] 1))) ∧
    go3 field (some (some (.txt s))) (some (some (.txt [',']))) (some (some (.num (-1)))) = none := by
  refine ⟨?_, by simp [go3, dS, dD, dN, okN]⟩
  have : pgInt (-1) = some (-1) := by decide +kernel
  rw [this]; simp [pgSplit]

/-- Control: a save check that admits `lower` over a field compiles it to PostgreSQL's `lower`, which disagrees with
Go on any text where the database's `LC_CTYPE` and the app's fold differ. -/
theorem lower_col_breaks (w : W) (p : P) (field : Txt → Txt → ℕ → Txt) (s : Txt) (hs : p.lower s ≠ w.lower s) :
    rowOk (.u .lower (.col ()) : Tm Unit) = false ∧
    read (sq w p field (fun _ => some (.txt s)) (.u .lower (.col ()))) ≠
      ev w field (fun _ => some (.txt s)) (.u .lower (.col ())) := by
  refine ⟨by decide, ?_⟩
  simp [sq, closed, twin1, strict1, prim1, okv, d1, read, ev, go1, g1, hs]

/-- The hypothesis of `lower_col_breaks` is met: under `LC_CTYPE=C` PostgreSQL folds ASCII only and leaves `Ễ`,
which any Unicode fold turns to `ễ`. -/
theorem c_locale_differs (w : W) (field : Txt → Txt → ℕ → Txt) (hw : w.lower ['Ễ'] = ['ễ']) :
    read (sq w ⟨List.map Char.toLower, id, fun _ _ => none, fun _ _ _ => []⟩ field (fun _ => some (.txt ['Ễ']))
      (.u .lower (.col ()))) ≠ ev w field (fun _ => some (.txt ['Ễ'])) (.u .lower (.col ())) :=
  (lower_col_breaks w _ field ['Ễ'] (by rw [hw]; decide)).2

/-- Control: a save check that admits `date` compiles it to `AT TIME ZONE`, which disagrees with Go (or raises) on a
zone where the two zone databases differ. -/
theorem date_breaks (w : W) (p : P) (field : Txt → Txt → ℕ → Txt) (z : Txt) (t : ℚ) (hz : w.known z = true)
    (hd : p.day z t ≠ some (w.day z t)) :
    rowOk (.b .date (.col ()) (.lit (some (.txt z))) : Tm Unit) = false ∧
    read (sq w p field (fun _ => some (.num t)) (.b .date (.col ()) (.lit (some (.txt z))))) ≠
      ev w field (fun _ => some (.num t)) (.b .date (.col ()) (.lit (some (.txt z)))) := by
  refine ⟨by simp [rowOk], ?_⟩
  cases h : p.day z t <;> simp_all [sq, closed, twin2, prim2, okv, dL, dRs, read, ev, go2, dR, g2]

end Z0laws.Builtins

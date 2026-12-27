import Mathlib.Tactic
import Z0laws.Mfa

/-!
# Session: every path that issues a login asks the `session` table

Source: RFC 9470 §5 (`unmet_authentication_requirements`).

Model. The store of `Mfa` (factors, pending second steps, login families, the ghost log) under the design `Mfa.Design`,
plus the families as the token endpoint sees them (`SFam`: the `Mfa` family, its `auth_time`, revoked), the tokens
issued (`Tok`: the principal the token carries, the instant, the credential, its family and the family's row, whether
the request named the multi-factor `acr`), the `kind` column of the pending rows (`enr`: the ids of kind `enrol`; every
other row is kind `mfa`), and the password writes (`pwd`). The `session` table in
force at an instant is ANY function `Tbl` of the instant and the principal (`SP`: `$actor.id`, kind, `$request.amr`,
`$request.auth_age`): allow (`some true`), `forbidden` (`some false`), `undetermined` (`none`); a `Cond3` permission
table read at its active version is one instance, a version activated at `t` is a function that changes at `t`.
An event is one SERIALIZABLE transaction at the database instant `now` (as in `Mfa`); a refusal rolls it back, but a
reset's own write (below).

The paths that issue a login (`sstep`): an `Mfa` event that would issue a family (a first factor of a user with no factor
on, a won second step: `Mfa.step`) commits only if the table allows the family's principal, age 0; refused, a
first factor `pwd` of a user with no factor on whose principal with amr `pwd otp mfa` the table allows gets the
enrolment challenge (a pending row of kind `enrol`, which the second step never matches), or 503 without a KEK,
or `password_login_required` on the email path; a reset (`Mfa`'s: an email login) commits its new password and ends
every pending row of the user, both kinds, whatever the table answers (the reset is one step, issuing
the session the next; the person logs in again and meets the requirement), and a password change ends the user's
`enrol` rows; a second step naming an `enrol` row matches nothing; a refresh asks with the family's amr and the login's
age (`auth_time` copied, never reset) and, refused, revokes the family; `/authorize` reusing a browser family reads
`acr_values` (without `openid`, values z0 does not know alone: `unmet_authentication_requirements`; under `openid`
they are ignored; the multi-factor value, on a password family without `mfa`, young
enough, not `prompt=none`: the second step for a user with a factor on and a KEK; else, WITHOUT `openid`,
`unmet_authentication_requirements` (RFC 9470 §5), and UNDER `openid` the request goes on as one without `acr_values`
(OpenID Core 3.1.2.1, 5.5.1.1)) and `max_age` (and, under `openid`, `prompt=none`: `login_required`
where the login page would be), then asks; `client_credentials` asks with amr the empty set; the enrolment challenge opens only enrol and confirm, and a
confirm by the factor's own code issues a family with amr `pwd otp mfa` through the `enrol` row, consumed, asked as a
login. A key mint asks the `api_key` table (not modelled) and carries no amr.

Laws.
- `every_issue_asked`: every token but a key carries a principal the table allowed at the token's instant.
- `refresh_cuts`: after a version refusing persons whose amr lacks `mfa` is in force from `t0`, no person's login token
  without `mfa` is issued at or after `t0`, so none is live from `t0 + ttl`; a refused refresh revokes its family.
- `undetermined_issues_nothing`: a step that answers `undetermined` issues nothing and changes nothing but a reset's
  own write.
- `age_is_login_age`: every login token's `auth_age` is its instant minus its family's `auth_time`, the instant of the
  family's login token (age 0).
- `reset_commits`: under every table a reset writes its password and ends every pending row of the user.
- `reset_ends_enrol`: after a reset or a password change no enrolment challenge of the user is live.
- `table_only_adds`: `Mfa.enrolled_needs_second` and `Mfa.amr_honest` hold under every table.
- `enrol_before_token`: a user every table version refuses without `mfa` gets only tokens with `mfa`, of a family that
  came through a consumed pending row of theirs (a won second step, or the enrol confirm).
- `no_kek_no_enrol`: without a KEK no enrolment challenge is ever made.
- `email_never_mfa`: no token whose amr has `email` has `mfa`.
- `key_never_mfa`: a key carries no amr.
- `authorize_honours_acr`: a token issued for an `/authorize` WITHOUT `openid` naming the
  multi-factor `acr` has `mfa`; under `openid` (the granted scopes) no `/authorize` answers
  `unmet_authentication_requirements`; without `openid`, values z0 does not know alone, and a password family without
  `mfa` of a user who cannot take the second step, answer it and change nothing.
- `acr_voluntary_under_openid`: under `openid`, an `/authorize` is the second step, or answers and writes what the same
  request without `acr_values` would (the token's `acr` flag aside): the code carries the family's amr, so the `acr`
  reached (`acrOf`: none for one factor).
- `second_step_only_with_factor`: the second-step page only for the multi-factor value on a password family without
  `mfa` of a user with a factor on and a KEK, never for `prompt=none` under `openid`.
Non-vacuity: `enrol_story`, `paths_story`, `pw_change_story`, `p_story` (P2, P3). Controls:
`refresh_unasked_breaks`, `token_then_enrol_breaks`, `ignore_acr_loops`, `refresh_resets_age_breaks`,
`reset_rolled_back_breaks` (the run `resetRun`), `strict_oid_errors` (today's rule under `openid`: P1 and P2 fail).

What it does NOT say: `acr` in the ID token and introspection (one function of amr in the Go, `acr = multi-factor iff
mfa ∈ amr`; a theorem would restate it: a test pins it); the re-ask (`StepUp`); who may call enrol and confirm
outside the challenge (`Mfa.factor_by_own_login`); that a forced user with no factor and no KEK gets no token at all (the
model does not tie `Mfa`'s enrol and confirm events to a token held, so `no_kek_no_enrol` says only that the enrolment
path is shut); the code's exchange at the token endpoint (a code is a token here); the ID token, the consent, PKCE
(`OAuth`); a key's own table; the client: `SP` has no `client`, so a row on `$new.client` (plan §F asks with
`New = {user, client}`) is outside `Tbl`, and `/authorize` and `client_credentials` carry no client; the second step's
page and its answer (`secondStep` is the answer, and the token of the won step is `Mfa`'s second step); the consent,
the grant and the redirect of `/authorize` (`OAuthSpec`); which scopes are granted (`ask` and `oid` are given: the Go
reads the asked scope for `prompt` and the granted scopes for `acr`, the world list below); who may change a password (`pwChange` is the
user's own change, unguarded here).

The world the Go must make true: each path asks inside the transaction that issues, at the transaction's `now()`,
with exactly the principal the token will carry (the family's amr and `auth_time` at a refresh and an `/authorize`
reuse, the final amr after the second step, age 0 at a login); a refusal rolls back the issue (a refused second step
keeps no consumed row); a refused refresh (`forbidden`) revokes the family in its transaction, and an `undetermined`
refresh revokes nothing; the `enrol` row is a pending row the `/mfa/verify` consume never matches (`kind = 'mfa'` in its
WHERE), opened only by `POST /mfa/totp` and its confirm, its id the primary key of `identity.token`; the confirm on the
challenge is `Mfa`'s confirm (the factor's own secret, in the window, `last_step` raised); without a KEK the forced
login answers 503 and makes no row; the email path never gets the enrolment; a key's amr is NULL (`tokens.go:108-128`);
every access token lives `ttl`; a refresh and an `/authorize` reuse ask with `auth_age = now() - auth_time` of the
family's row, the `auth_time` written once when the family's login is issued and copied, never rewritten, by every
rotation; a reset writes the password and revokes every pending row of the user (`kind` `mfa` and `enrol`) in a
transaction that commits whatever the `session` table answers (refused, it answers the refusal and issues nothing); a
password change revokes the user's open `enrol` rows in the transaction that writes the password; the challenge's enrol
and confirm read the `enrol` row with the live WHERE of `kind = 'mfa'` (`revoked_at IS NULL` included). The ask is a
read of the issuing transaction itself, never of another snapshot (`SessionAsk`, core's `View` on a second
connection lets a sweeping writer miss the family, `SessionAsk.put_breaks`, and holds two pool connections per issue):
its statements run on that transaction's connection, at SERIALIZABLE, and every retry asks again; the instant asked
and the token's `iat` (the model's) are both that transaction's `now()`, on one database clock never stepped back: the
Go stores it as `auth_time` (a login's) and the base of `expires_at`, so `iat` = `auth_time`; the row's
`created_at` is `z0.At`, the request's clock, which `IdentityPredicates` models and no law here reads; `tbl t` is the
version in that transaction's snapshot: every version committed (visible) by `t` (so a version is in force from its
commit, the `t0` of `refresh_cuts`, and an activation's own `now()` is not its instant), or a newer one committed
between `t` and the transaction's first statement. `/authorize` (`proceed`, `stepUp`, `issueCode`, and every
place that reads `areq.weak` or `unfit`) decides "an `openid` request" by ONE predicate, the GRANTED scopes of the
stored request (`slices.Contains(a.scopes, "openid")`); without it, `acr_values` holding only
values z0 does not know is `unmet_authentication_requirements`; under
it, a password session without `mfa` of a user with a factor gets the step page unless `prompt=none`, and a user with no
factor (or a session that cannot step: an email code) goes on through `max_age`, the `session` rows, the consent and
the code, never straight to the code; the code and the ID token carry the session's amr and `acr = acrOf(amr)`, no
`acr` claim for one factor; without it, `unmet_authentication_requirements` stays.
-/

namespace Z0laws.Session

open Z0laws.Mfa

/-- The principal the `session` table is asked about: `$actor.id`, kind, `$request.amr`, `$request.auth_age`. -/
structure SP where
  user : Option User
  kind : Kind
  amr : Option (List Amr)
  age : Option Nat
  deriving DecidableEq, Repr

/-- The `session` table in force at an instant: allow, `forbidden`, or no result. -/
abbrev Tbl := Nat → SP → Option Bool

/-- An issued token: the principal it carries, its instant, its credential, its family, whether the request's
`acr_values` held the multi-factor value (`acr`), whether the request held the scope `openid` (`oid`). -/
structure Tok where
  sp : SP
  iat : Nat
  cred : Cred
  fam : Option Fam
  acr : Bool
  oid : Bool
  /-- The family's row (its index in `SS.fams`): `family_id` of the token. -/
  fi : Option Nat
  deriving DecidableEq, Repr

/-- A family at the token endpoint: the `Mfa` family, its `auth_time`, revoked. -/
structure SFam where
  fam : Fam
  auth : Nat
  revoked : Bool
  deriving DecidableEq, Repr

/-- The store. `enr` is the `kind` column of the pending rows: the ids of kind `enrol`; every other row of `m.pend` is
kind `mfa`. `pwd` logs the committed password writes (instant, user). -/
structure SS where
  m : Mfa.St
  fams : List SFam
  toks : List Tok
  enr : List Nat
  pwd : List (Nat × User)

inductive Resp | token | none_ | forbidden | undetermined | enrol (cid : Nat) | unavailable | pwdRequired
  | invalidGrant | secondStep | unmet | login | loginRequired
  deriving DecidableEq, Repr

inductive SEv
  | mfa (e : Mfa.Ev)
  | refresh (i : Nat)
  /-- `/authorize` reusing the browser family `i`: the values of `acr_values`, `max_age`, whether the scope ASKED holds
  `openid` (`ask`: the Go reads `prompt` only then), whether the scopes GRANTED to the request hold `openid` (`oid`:
  `slices.Contains(a.scopes, "openid")`: the rule follows what is issued, an ID token only
  then), and `prompt=none` (`pnone`). -/
  | authorize (i : Nat) (acr : List Nat) (maxAge : Option Nat) (ask oid pnone : Bool)
  | cc (c : User)
  | mintKey (u : User)
  | enrolOpen (cid sec : Nat)
  | enrolConfirm (cid : Nat) (c : Code) (s : Nat)
  /-- a password change by the user's own login (who may change it is not modelled) -/
  | pwChange (u : User)

/-- The deploy: `Mfa`'s configuration, the kind of each user, the access TTL, a KEK; the three cuts the controls make. -/
structure SCfg where
  k : Mfa.Cfg
  kind : User → Kind
  ttl : Nat := 3600
  kek : Bool := true
  askRefresh : Bool := true
  tokenAtEnrol : Bool := false
  ignoreAcr : Bool := false
  resetAge : Bool := false
  rollbackReset : Bool := false
  /-- Today's rule (8025c025 to 1e4435d4): the multi-factor `acr` is necessary under `openid` too. -/
  strictOid : Bool := false

structure SDesign (g : SCfg) : Prop where
  k : Mfa.Design g.k
  askRefresh : g.askRefresh = true
  tokenAtEnrol : g.tokenAtEnrol = false
  ignoreAcr : g.ignoreAcr = false
  resetAge : g.resetAge = false
  rollbackReset : g.rollbackReset = false
  strictOid : g.strictOid = false

def mfaAmr : List Amr := [.pwd, .otp, .mfa]

/-- `http://schemas.openid.net/pape/policies/2007/06/multi-factor`. -/
def multi : Nat := 1

/-- The amr values a family can have (`Mfa.amrOf`, `First.amr`). -/
def amrs : List (List Amr) := [[.pwd], [.email], [.pwd, .otp, .mfa], [.email, .otp]]

/-- The id the enrolment challenge takes: the pending id of a first-factor login (a reset is email: never enrolled). -/
def pidOf : Ev → Option Nat
  | .login _ _ pid => some pid
  | _ => none

/-- The pending rows that `p` selects ended (`revoked_at = now()`, `dead`). -/
def kill (p : Pend → Prop) [DecidablePred p] (m : St) : St :=
  { m with pend := m.pend.map fun q => if p q then { q with dead := true } else q }

/-- A second step naming a row of kind `enrol`: the consume's `kind = 'mfa'` matches nothing. -/
def enrolKind (s : SS) : Ev → Bool
  | .second pid _ => decide (pid ∈ s.enr)
  | _ => false

/-- The password writes an `Mfa` event commits. -/
def pwOf (now : Nat) : Ev → List (Nat × User)
  | .reset u _ => [(now, u)]
  | _ => []

/-- What a refused `Mfa` event keeps: nothing, but a reset is one step and issuing the session the next: its new
password and the end of every pending row of the user (both kinds) commit. -/
def rb (g : SCfg) (s : SS) (now : Nat) : Ev → SS
  | .reset u _ => if g.rollbackReset then s else { s with m := kill (fun q => q.user = u) s.m, pwd := s.pwd ++ [(now, u)] }
  | _ => s

/-- The login age a refresh asks with. -/
def ageOf (g : SCfg) (x : SFam) (now : Nat) : Nat := if g.resetAge then 0 else now - x.auth

def famSP (g : SCfg) (f : Fam) (age : Nat) : SP := ⟨some f.user, g.kind f.user, some f.amr, some age⟩

/-- The `enrol` row: a pending row of kind `enrol` (its id goes into `enr`), the life of `kind = 'mfa'`. -/
def enrolRow (g : SCfg) (now cid : Nat) (u : User) : Pend := ⟨cid, u, .pwd, 0, now + g.k.ttl, false, false⟩

/-- The challenge's caller for enrol and confirm: the user as a fresh person login. -/
def enrolPr (u : User) : Pr := ⟨u, .person, .login, true, [.pwd]⟩

/-- A live enrolment challenge: a row of kind `enrol`, the live WHERE of `kind = 'mfa'` (not used, not revoked, not
expired, under the cap). -/
def enrolOf (g : SCfg) (s : SS) (now cid : Nat) : Option Pend :=
  if cid ∈ s.enr then (s.m.pend.find? fun q => decide (q.id = cid)).filter (Mfa.live g.k now) else none

/-- The family a confirm on the challenge issues: amr `pwd otp mfa`, through the `enrol` row `cid`. -/
def enrolFam (u : User) (cid : Nat) : Fam := ⟨u, mfaAmr, some cid, true⟩

/-- The store after a confirm on the challenge: `Mfa`'s confirm, the `enrol` row consumed, the family issued. -/
def enrolled (g : SCfg) (s : SS) (now cid : Nat) (c : Code) (st : Nat) (q : Pend) : St :=
  let m1 := Mfa.step g.k s.m (now, .confirm (enrolPr q.user) c st)
  { m1 with
    pend := setPend m1.pend cid (fun r => { r with used := true })
    fams := m1.fams ++ [enrolFam q.user cid] }

/-- A request the browser family cannot answer: the login page, or `login_required` for `prompt=none`. -/
def reask (pn : Bool) : Resp := if pn then .loginRequired else .login

/-- `/authorize` goes on with the live family `x` (row `i`): the `session` table asked with the family's principal
and the login's age; allowed, the code (a token here) carries the family's amr, so the `acr` it says is the one the
login reached. -/
def authTok (g : SCfg) (tbl : Tbl) (s : SS) (now i : Nat) (x : SFam) (acr oid : Bool) : SS × Resp :=
  match tbl now (famSP g x.fam (now - x.auth)) with
  | some true =>
    ({ s with toks := s.toks ++ [⟨famSP g x.fam (now - x.auth), now, .login, some x.fam, acr, oid, some i⟩] }, .token)
  | some false => (s, .forbidden)
  | none => (s, .undetermined)

def sstep (g : SCfg) (tbl : Tbl) (s : SS) : Nat × SEv → SS × Resp
  | (now, .mfa e) =>
    if enrolKind s e then (s, .none_) else
    match (Mfa.step g.k s.m (now, e)).fams.drop s.m.fams.length with
    | [] => ({ s with m := Mfa.step g.k s.m (now, e), pwd := s.pwd ++ pwOf now e }, .none_)
    | f :: _ =>
      match tbl now (famSP g f 0) with
      | some true =>
        ({ s with
            m := Mfa.step g.k s.m (now, e)
            fams := s.fams ++ [⟨f, now, false⟩]
            toks := s.toks ++ [⟨famSP g f 0, now, .login, some f, false, false, some s.fams.length⟩]
            pwd := s.pwd ++ pwOf now e }, .token)
      | none => (rb g s now e, .undetermined)
      | some false =>
        if f.via.isNone ∧ on s.m f.user = false ∧ tbl now { famSP g f 0 with amr := some mfaAmr } = some true then
          if Amr.email ∈ f.amr then (rb g s now e, .pwdRequired)
          else if g.kek = false then (rb g s now e, .unavailable)
          else match pidOf e with
            | some cid =>
              if s.m.pend.any (fun q => decide (q.id = cid)) then (rb g s now e, .forbidden)
              else
                ({ s with
                    m := { s.m with pend := s.m.pend ++ [enrolRow g now cid f.user] }
                    enr := s.enr ++ [cid]
                    toks := if g.tokenAtEnrol then s.toks ++ [⟨famSP g f 0, now, .login, some f, false, false, none⟩] else s.toks },
                  .enrol cid)
            | none => (rb g s now e, .forbidden)
        else (rb g s now e, .forbidden)
  | (now, .refresh i) =>
    match s.fams[i]? with
    | none => (s, .invalidGrant)
    | some x =>
      if x.revoked then (s, .invalidGrant)
      else if g.askRefresh = false then
        ({ s with toks := s.toks ++ [⟨famSP g x.fam (ageOf g x now), now, .login, some x.fam, false, false, some i⟩] }, .token)
      else match tbl now (famSP g x.fam (ageOf g x now)) with
        | some true =>
          ({ s with toks := s.toks ++ [⟨famSP g x.fam (ageOf g x now), now, .login, some x.fam, false, false, some i⟩] }, .token)
        | some false => ({ s with fams := s.fams.set i { x with revoked := true } }, .invalidGrant)
        | none => (s, .undetermined)
  | (now, .authorize i acr maxAge ask oid pnone) =>
    let pn := ask && pnone
    match s.fams[i]? with
    | none => (s, reask pn)
    | some x =>
      if x.revoked then (s, reask pn)
      else
        let stale := maxAge.any fun n => decide (n < now - x.auth)
        let weak := decide (multi ∈ acr) && decide (Amr.mfa ∉ x.fam.amr) && !g.ignoreAcr
        let strict := !oid || g.strictOid
        if strict && !acr.isEmpty && decide (multi ∉ acr) && !g.ignoreAcr then (s, .unmet)
        else if weak && !stale && !pn && decide (Amr.pwd ∈ x.fam.amr) then
          if g.kek && on s.m x.fam.user then (s, .secondStep)
          else if strict then (s, .unmet)
          else authTok g tbl s now i x (decide (multi ∈ acr)) oid
        else if stale || (weak && strict) then (s, reask pn)
        else authTok g tbl s now i x (decide (multi ∈ acr)) oid
  | (now, .cc c) =>
    match tbl now ⟨some c, .machine, some [], none⟩ with
    | some true => ({ s with toks := s.toks ++ [⟨⟨some c, .machine, some [], none⟩, now, .client, none, false, false, none⟩] }, .token)
    | some false => (s, .forbidden)
    | none => (s, .undetermined)
  | (now, .mintKey u) => ({ s with toks := s.toks ++ [⟨⟨some u, g.kind u, none, none⟩, now, .key, none, false, false, none⟩] }, .token)
  | (now, .enrolOpen cid sec) =>
    match enrolOf g s now cid with
    | some q => ({ s with m := Mfa.step g.k s.m (now, .enrol (enrolPr q.user) sec) }, .none_)
    | none => (s, .forbidden)
  | (now, .enrolConfirm cid c st) =>
    match enrolOf g s now cid with
    | some q =>
      if confirmed (Mfa.step g.k s.m (now, .confirm (enrolPr q.user) c st)) q.user = true ∧ on s.m q.user = false then
        match tbl now (famSP g (enrolFam q.user cid) 0) with
        | some true =>
          ({ s with
              m := enrolled g s now cid c st q
              fams := s.fams ++ [⟨enrolFam q.user cid, now, false⟩]
              toks := s.toks ++
                [⟨famSP g (enrolFam q.user cid) 0, now, .login, some (enrolFam q.user cid), false, false, some s.fams.length⟩] },
            .token)
        | some false => (s, .forbidden)
        | none => (s, .undetermined)
      else (s, .forbidden)
    | none => (s, .forbidden)
  | (now, .pwChange u) =>
    ({ s with m := kill (fun q => q.user = u ∧ q.id ∈ s.enr) s.m, pwd := s.pwd ++ [(now, u)] }, .none_)

def srun (g : SCfg) (tbl : Tbl) : SS → List (Nat × SEv) → SS
  | s, [] => s
  | s, e :: es => srun g tbl (sstep g tbl s e).1 es

/-! ## The invariant -/

structure TokOk (tbl : Tbl) (m : Mfa.St) (fams : List SFam) (t : Tok) : Prop where
  asked : t.cred ≠ .key → tbl t.iat t.sp = some true
  key : t.cred = .key → t.sp.amr = none
  login : t.cred = .login → ∃ f, t.fam = some f ∧ f ∈ m.fams ∧ t.sp.amr = some f.amr ∧ t.sp.user = some f.user
  client : t.cred = .client → t.sp.amr = some []
  acr : t.acr = true → t.oid = false → Amr.mfa ∈ t.sp.amr.getD []
  age : t.cred = .login → ∃ i x, t.fi = some i ∧ fams[i]? = some x ∧ t.fam = some x.fam ∧
    t.sp.age = some (t.iat - x.auth)

/-- Every family row has its login token: age 0, at the row's `auth_time`. -/
def Born (fams : List SFam) (toks : List Tok) : Prop :=
  ∀ (i : Nat) (x : SFam), fams[i]? = some x → ∃ t ∈ toks, t.cred = .login ∧ t.fi = some i ∧ t.iat = x.auth ∧ t.sp.age = some 0

structure SInv (g : SCfg) (tbl : Tbl) (s : SS) : Prop where
  m : Mfa.Inv g.k s.m
  amrs : ∀ f ∈ s.m.fams, f.amr ∈ amrs
  fams : ∀ x ∈ s.fams, x.fam ∈ s.m.fams
  toks : ∀ t ∈ s.toks, TokOk tbl s.m s.fams t
  born : Born s.fams s.toks
  enr : ∀ c ∈ s.enr, c ∈ s.m.pend.map (·.id)

theorem start_fams (k : Cfg) (st : St) (now u : Nat) (f : First) (pid : Nat) :
    (start k st now u f pid).fams = st.fams ∨ (start k st now u f pid).fams = st.fams ++ [⟨u, [f.amr], none, on st u⟩] := by
  unfold start; split
  · split <;> exact Or.inl rfl
  · exact Or.inr rfl

theorem first_amrs (f : First) : [f.amr] ∈ amrs := by cases f <;> simp [amrs, First.amr]

/-- `Mfa.step` keeps the families and adds at most one, with an amr of `amrs`. -/
theorem mfa_fams {k : Cfg} (hd : Design k) (m : St) (now : Nat) (e : Ev) :
    (Mfa.step k m (now, e)).fams = m.fams ∨ ∃ f, (Mfa.step k m (now, e)).fams = m.fams ++ [f] ∧ f.amr ∈ amrs := by
  cases e with
  | login u f pid =>
    simp only [Mfa.step]
    rcases start_fams k m now u f pid with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, h, first_amrs f⟩
  | reset u pid =>
    simp only [Mfa.step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
    rcases start_fams k { m with pend := m.pend.map fun q => if q.user = u then { q with dead := true } else q }
      now u .email pid with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, h, first_amrs .email⟩
  | second pid a =>
    simp only [Mfa.step]
    split
    · exact Or.inl rfl
    · split
      · split
        · rename_i p _ _ _
          refine Or.inr ⟨_, rfl, ?_⟩
          cases p.first <;> simp [amrOf, amrs, hd.emailMfa]
        · split <;> exact Or.inl rfl
      · exact Or.inl rfl
  | enrol p sec => simp only [Mfa.step]; split <;> exact Or.inl rfl
  | confirm p c s => simp only [Mfa.step]; split <;> (try split) <;> exact Or.inl rfl
  | regen p hs => simp only [Mfa.step]; split <;> exact Or.inl rfl
  | remove p a =>
    simp only [Mfa.step]
    split
    · cases a <;> exact Or.inl rfl
    · split <;> exact Or.inl rfl
  | passkey u b => exact Or.inl rfl

theorem mfa_grow {k : Cfg} (hd : Design k) (m : St) (now : Nat) (e : Ev) :
    ∀ f ∈ m.fams, f ∈ (Mfa.step k m (now, e)).fams := fun f hf => by
  rcases mfa_fams hd m now e with h | ⟨_, h, _⟩ <;> rw [h] <;> simp [hf]

theorem mfa_amrs {k : Cfg} (hd : Design k) {m : St} (ha : ∀ f ∈ m.fams, f.amr ∈ amrs) (now : Nat) (e : Ev) :
    ∀ f ∈ (Mfa.step k m (now, e)).fams, f.amr ∈ amrs := fun f hf => by
  rcases mfa_fams hd m now e with h | ⟨f', h, hf'⟩ <;> rw [h] at hf
  · exact ha f hf
  · rcases List.mem_append.1 hf with hf | hf
    · exact ha f hf
    · simp only [List.mem_singleton] at hf; subst hf; exact hf'

theorem confirm_frame (k : Cfg) (m : St) (now : Nat) (p : Pr) (c : Code) (s : Nat) :
    (Mfa.step k m (now, .confirm p c s)).pend = m.pend ∧ (Mfa.step k m (now, .confirm p c s)).fams = m.fams := by
  simp only [Mfa.step]; split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem kill_ids (p : Pend → Prop) [DecidablePred p] (m : St) : (kill p m).pend.map (·.id) = m.pend.map (·.id) := by
  simp only [kill, List.map_map]; congr 1; funext q; simp only [Function.comp]; split <;> rfl

theorem mem_kill {p : Pend → Prop} [DecidablePred p] {m : St} {q : Pend} (hq : q ∈ (kill p m).pend) :
    ∃ r ∈ m.pend, q.id = r.id ∧ q.user = r.user ∧ (p r → q.dead = true) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  refine ⟨r, hr, ?_, ?_, fun h => ?_⟩
  · split <;> rfl
  · split <;> rfl
  · simp [h]

theorem inv_kill {k : Cfg} {m : St} (hi : Mfa.Inv k m) (p : Pend → Prop) [DecidablePred p] : Mfa.Inv k (kill p m) :=
  ⟨hi.t, hi.r, invP_pend hi.p _ (kill_ids p m)
    (fun q hq hu => ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, by split <;> rfl, by split <;> simp [hu], by split <;> rfl⟩)
    (fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; split <;> exact hi.p.cap r hr)⟩

/-- `Mfa.step` keeps every pending id. -/
theorem mfa_ids {k : Cfg} (hd : Design k) (m : St) (now : Nat) (e : Ev) :
    ∀ c ∈ m.pend.map (·.id), c ∈ (Mfa.step k m (now, e)).pend.map (·.id) := by
  intro c hc
  have hs : ∀ (st : St) u f pid, c ∈ st.pend.map (·.id) → c ∈ (start k st now u f pid).pend.map (·.id) := by
    intro st u f pid h; unfold start; split
    · split
      · exact h
      · simp only [List.map_append]; exact List.mem_append_left _ h
    · exact h
  cases e with
  | login u f pid => exact hs m u f pid hc
  | reset u pid =>
    simp only [Mfa.step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false]
    refine hs _ u .email pid ?_
    have := kill_ids (fun q => q.user = u) m
    simp only [kill] at this; rw [this]; exact hc
  | second pid a =>
    simp only [Mfa.step]
    split
    · exact hc
    · split
      · split
        · simp only [win]; rw [setPend_map_id]; exact hc; intro; rfl
        · split
          · dsimp only; rw [setPend_map_id]; exact hc; intro; rfl
          · exact hc
      · exact hc
  | enrol p sec => simp only [Mfa.step]; split <;> exact hc
  | confirm p c' s => rw [(confirm_frame k m now p c' s).1]; exact hc
  | regen p hh => simp only [Mfa.step]; split <;> exact hc
  | remove p a =>
    simp only [Mfa.step]
    split
    · cases a <;> exact hc
    · split <;> exact hc
  | passkey u b => exact hc

/-- The family rows of `a` stay in `b` at their index, with their family and `auth_time`. -/
def Keep (a b : List SFam) : Prop :=
  ∀ (i : Nat) (x : SFam), a[i]? = some x → ∃ y : SFam, b[i]? = some y ∧ y.fam = x.fam ∧ y.auth = x.auth

theorem keep_refl (a : List SFam) : Keep a a := fun _ x h => ⟨x, h, rfl, rfl⟩

theorem keep_append (a b : List SFam) : Keep a (a ++ b) := fun _ x h =>
  ⟨x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, rfl, rfl⟩

theorem keep_revoke {a : List SFam} {i : Nat} {x : SFam} (hx : a[i]? = some x) :
    Keep a (a.set i { x with revoked := true }) := fun j y h => by
  by_cases hij : i = j
  · subst hij; rw [hx] at h; cases h
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl, rfl⟩
  · exact ⟨y, by rw [List.getElem?_set_ne hij]; exact h, rfl, rfl⟩

theorem no_new {a : List SFam} {i : Nat} {y : SFam} (hy : a[i]? = some y) (hl : a.length ≤ i) : False := by
  rw [List.getElem?_eq_none hl] at hy; cases hy

theorem new_row {a : List SFam} {v y : SFam} {i : Nat} (hy : (a ++ [v])[i]? = some y) (hl : a.length ≤ i) :
    i = a.length ∧ y = v := by
  rw [List.getElem?_append_right hl] at hy
  rcases h : i - a.length with _ | n
  · rw [h] at hy; simp at hy; exact ⟨by omega, hy.symm⟩
  · rw [h] at hy; simp at hy

theorem tokOk_mono {tbl : Tbl} {m m' : St} {a b : List SFam} (h : ∀ f ∈ m.fams, f ∈ m'.fams) (hk : Keep a b)
    {t : Tok} (ht : TokOk tbl m a t) : TokOk tbl m' b t :=
  ⟨ht.asked, ht.key, fun hc => let ⟨f, h1, h2, h3, h4⟩ := ht.login hc; ⟨f, h1, h f h2, h3, h4⟩, ht.client, ht.acr,
    fun hc => by
      obtain ⟨i, x, h1, h2, h3, h4⟩ := ht.age hc
      obtain ⟨y, h5, h6, h7⟩ := hk i x h2
      exact ⟨i, y, h1, h5, by rw [h6]; exact h3, by rw [h7]; exact h4⟩⟩

theorem sinv_of {g : SCfg} {tbl : Tbl} {s s' : SS} (hi : SInv g tbl s) (hm : Mfa.Inv g.k s'.m)
    (ha : ∀ f ∈ s'.m.fams, f.amr ∈ amrs) (hg : ∀ f ∈ s.m.fams, f ∈ s'.m.fams)
    (hf : ∀ x ∈ s'.fams, x ∈ s.fams ∨ x.fam ∈ s'.m.fams) (hk : Keep s.fams s'.fams)
    (htg : ∀ t ∈ s.toks, t ∈ s'.toks) (ht : ∀ t ∈ s'.toks, t ∈ s.toks ∨ TokOk tbl s'.m s'.fams t)
    (hb : ∀ i y, s'.fams[i]? = some y → s.fams.length ≤ i →
      ∃ t ∈ s'.toks, t.cred = .login ∧ t.fi = some i ∧ t.iat = y.auth ∧ t.sp.age = some 0)
    (hid : ∀ c ∈ s.m.pend.map (·.id), c ∈ s'.m.pend.map (·.id))
    (he : ∀ c ∈ s'.enr, c ∈ s.enr ∨ c ∈ s'.m.pend.map (·.id)) :
    SInv g tbl s' where
  m := hm
  amrs := ha
  fams := fun x hx => (hf x hx).elim (fun h => hg _ (hi.fams x h)) id
  toks := fun t htt => (ht t htt).elim (fun h => tokOk_mono hg hk (hi.toks t h)) id
  born := fun i y hy => by
    by_cases hl : s.fams.length ≤ i
    · exact hb i y hy hl
    · obtain ⟨x, hx⟩ : ∃ x, s.fams[i]? = some x := ⟨_, List.getElem?_eq_some_iff.2 ⟨by omega, rfl⟩⟩
      obtain ⟨y', hy', -, ha'⟩ := hk i x hx
      rw [hy] at hy'; cases hy'
      obtain ⟨t, htm, h1, h2, h3, h4⟩ := hi.born i x hx
      exact ⟨t, htg t htm, h1, h2, h3.trans ha'.symm, h4⟩
  enr := fun c hc => (he c hc).elim (fun h => hid c (hi.enr c h)) id

/-- A step that touches only pending rows (ids kept) and the password log. -/
theorem sinv_frame {g : SCfg} {tbl : Tbl} {s s' : SS} (hi : SInv g tbl s) (hm : Mfa.Inv g.k s'.m)
    (hmf : s'.m.fams = s.m.fams) (hf : s'.fams = s.fams) (ht : s'.toks = s.toks) (he : s'.enr = s.enr)
    (hid : s'.m.pend.map (·.id) = s.m.pend.map (·.id)) : SInv g tbl s' :=
  sinv_of hi hm (by rw [hmf]; exact hi.amrs) (fun f h => by rw [hmf]; exact h) (fun x hx => Or.inl (hf ▸ hx))
    (by rw [hf]; exact keep_refl _) (fun t h => by rw [ht]; exact h) (fun t h => Or.inl (ht ▸ h))
    (fun i y hy hl => (no_new (hf ▸ hy) hl).elim) (fun c h => by rw [hid]; exact h) (fun c h => Or.inl (he ▸ h))

theorem sinv_rb {g : SCfg} (hd : SDesign g) {tbl : Tbl} {s : SS} (hi : SInv g tbl s) (now : Nat) (e : Ev) :
    SInv g tbl (rb g s now e) := by
  cases e with
  | reset u pid =>
    simp only [rb, hd.rollbackReset, Bool.false_eq_true, ite_false]
    exact sinv_frame hi (inv_kill hi.m _) rfl rfl rfl rfl (kill_ids _ _)
  | _ => exact hi

@[simp] theorem rb_toks (g : SCfg) (s : SS) (now : Nat) (e : Ev) : (rb g s now e).toks = s.toks := by
  cases e <;> simp only [rb] <;> (try split) <;> rfl

@[simp] theorem rb_fams (g : SCfg) (s : SS) (now : Nat) (e : Ev) : (rb g s now e).fams = s.fams := by
  cases e <;> simp only [rb] <;> (try split) <;> rfl

@[simp] theorem rb_enr (g : SCfg) (s : SS) (now : Nat) (e : Ev) : (rb g s now e).enr = s.enr := by
  cases e <;> simp only [rb] <;> (try split) <;> rfl

@[simp] theorem rb_mfams (g : SCfg) (s : SS) (now : Nat) (e : Ev) : (rb g s now e).m.fams = s.m.fams := by
  cases e <;> simp only [rb] <;> (try split) <;> rfl

theorem rb_other (g : SCfg) (s : SS) (now : Nat) (e : Ev) (h : ∀ u pid, e ≠ .reset u pid) : rb g s now e = s := by
  cases e <;> simp_all [rb]

theorem invP_add_row {cap : Nat} {pend : List Pend} {fams : List Fam} (hi : InvP cap pend fams) (r : Pend)
    (hn : r.id ∉ pend.map (·.id)) (hc : r.attempts ≤ cap) : InvP cap (pend ++ [r]) fams where
  nodup := by rw [List.map_append]; exact List.nodup_append.2 ⟨hi.nodup, by simp, by simpa using hn⟩
  link := fun f hf i hfi => let ⟨q, hq, h1, h2, h3⟩ := hi.link f hf i hfi; ⟨q, List.mem_append_left _ hq, h1, h2, h3⟩
  once := hi.once
  cap := fun q hq => (List.mem_append.1 hq).elim (hi.cap q) (fun h => by simp at h; subst h; exact hc)
  honest := hi.honest

theorem invP_add_via {cap : Nat} {pend : List Pend} {fams : List Fam} (hi : InvP cap pend fams) (f : Fam) (i : Nat)
    (hv : f.via = some i) (hq : ∃ q ∈ pend, q.id = i ∧ q.used = true ∧ q.user = f.user)
    (hno : ∀ g ∈ fams, g.via ≠ some i) (hh : Honest f) : InvP cap pend (fams ++ [f]) where
  nodup := hi.nodup
  link := by
    intro g hg j hgj
    rcases List.mem_append.1 hg with hg | hg
    · exact hi.link g hg j hgj
    · simp only [List.mem_singleton] at hg; subst hg; rw [hv] at hgj; cases hgj; exact hq
  once := by
    intro j; rw [List.countP_append]
    by_cases hj : j = i
    · subst hj
      have : fams.countP (fun g => decide (g.via = some j)) = 0 :=
        List.countP_eq_zero.2 fun g hg => by simpa using hno g hg
      simp [this, hv]
    · have hij : ¬ i = j := fun h => hj h.symm
      have := hi.once j; simp [hv, hij]; omega
  cap := hi.cap
  honest := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hi.honest g hg
    · simp only [List.mem_singleton] at hg; subst hg; exact hh

theorem sinv_enrol {g : SCfg} (hd : SDesign g) {tbl : Tbl} {s : SS} (hi : SInv g tbl s) {now cid : Nat} {u : User}
    {x : Tok} (hn : cid ∉ s.m.pend.map (·.id)) :
    SInv g tbl { s with
      m := { s.m with pend := s.m.pend ++ [enrolRow g now cid u] }
      enr := s.enr ++ [cid]
      toks := if g.tokenAtEnrol then s.toks ++ [x] else s.toks } := by
  rw [hd.tokenAtEnrol]
  refine sinv_of hi ⟨hi.m.t, hi.m.r, invP_add_row hi.m.p _ hn (Nat.zero_le _)⟩ hi.amrs (fun _ h => h)
    (fun x hx => Or.inl hx) (keep_refl _) (fun t h => h) (fun t ht => Or.inl ht)
    (fun i y hy hl => (no_new hy hl).elim) (fun c h => by simp only [List.map_append]; exact List.mem_append_left _ h)
    (fun c hc => ?_)
  rcases List.mem_append.1 hc with hc | hc
  · exact Or.inl hc
  · simp only [List.mem_singleton] at hc; subst hc; right; simp [enrolRow]

theorem enrolOf_spec {g : SCfg} {s : SS} {now cid : Nat} {q : Pend} (h : enrolOf g s now cid = some q) :
    q ∈ s.m.pend ∧ q.id = cid ∧ q.used = false ∧ q.dead = false ∧ cid ∈ s.enr := by
  unfold enrolOf at h
  split at h
  · rename_i hc
    rw [Option.filter_eq_some_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hm := List.mem_of_find?_eq_some h1
    have hp := List.find?_some h1
    simp only [decide_eq_true_eq] at hp
    simp only [Mfa.live, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact ⟨hm, hp, h2.1.1.1, h2.1.1.2, hc⟩
  · cases h

/-- `authTok` keeps the invariant when a token that asked the multi-factor `acr` without `openid` comes only from a
family with `mfa`. -/
theorem sinv_authTok {g : SCfg} {tbl : Tbl} {s : SS} (hi : SInv g tbl s) {now i : Nat} {x : SFam}
    (hx : s.fams[i]? = some x) {acr oid : Bool} (ha : acr = true → oid = false → Amr.mfa ∈ x.fam.amr) :
    SInv g tbl (authTok g tbl s now i x acr oid).1 := by
  have hxm : x ∈ s.fams := List.mem_of_getElem? hx
  unfold authTok
  split
  · rename_i htb
    refine sinv_of hi hi.m hi.amrs (fun _ h => h) (fun x hx => Or.inl hx) (keep_refl _)
      (fun t ht => List.mem_append_left _ ht) (fun t ht => ?_) (fun j y hy hl => (no_new hy hl).elim)
      (fun _ h => h) (fun c hc => Or.inl hc)
    rcases List.mem_append.1 ht with ht | ht
    · exact Or.inl ht
    · simp only [List.mem_singleton] at ht; subst ht; right
      exact ⟨fun _ => htb, by simp, fun _ => ⟨x.fam, rfl, hi.fams x hxm, rfl, rfl⟩, by simp,
        fun h1 h2 => by simpa [famSP] using ha h1 h2, fun _ => ⟨i, x, rfl, hx, rfl, by simp [famSP]⟩⟩
  · exact hi
  · exact hi

theorem sinv_step {g : SCfg} (hd : SDesign g) {tbl : Tbl} {s : SS} (hi : SInv g tbl s) :
    ∀ e, SInv g tbl (sstep g tbl s e).1
  | (now, .mfa e) => by
    simp only [sstep]
    split
    · exact hi
    have hm' := Mfa.inv_step hd.k hi.m (now, e)
    have hg := mfa_grow hd.k s.m now e
    have ha := mfa_amrs hd.k hi.amrs now e
    have hid := mfa_ids hd.k s.m now e
    rcases mfa_fams hd.k s.m now e with h | ⟨f, h, hfa⟩
    · simp only [h, List.drop_length]
      exact sinv_of hi hm' ha hg (fun x hx => Or.inl hx) (keep_refl _) (fun _ h => h) (fun t ht => Or.inl ht)
        (fun i y hy hl => (no_new hy hl).elim) hid (fun c hc => Or.inl hc)
    · simp only [h, List.drop_left]
      split
      · rename_i htb
        refine sinv_of hi hm' ha hg (fun x hx => ?_) (keep_append _ _) (fun t ht => List.mem_append_left _ ht)
          (fun t ht => ?_) (fun i y hy hl => ?_) hid (fun c hc => Or.inl hc)
        · rcases List.mem_append.1 hx with hx | hx
          · exact Or.inl hx
          · simp only [List.mem_singleton] at hx; subst hx; right; simp [h]
        · rcases List.mem_append.1 ht with ht | ht
          · exact Or.inl ht
          · simp only [List.mem_singleton] at ht; subst ht; right
            exact ⟨fun _ => htb, by simp, fun _ => ⟨f, rfl, by simp [h], rfl, rfl⟩, by simp, by simp,
              fun _ => ⟨s.fams.length, ⟨f, now, false⟩, rfl, by simp, rfl, by simp [famSP]⟩⟩
        · obtain ⟨rfl, rfl⟩ := new_row hy hl
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl⟩
      · exact sinv_rb hd hi now e
      · split
        · split
          · exact sinv_rb hd hi now e
          · split
            · exact sinv_rb hd hi now e
            · split
              · split
                · exact sinv_rb hd hi now e
                · rename_i hany; exact sinv_enrol hd hi (by simpa [enrolRow] using hany)
              · exact sinv_rb hd hi now e
        · exact sinv_rb hd hi now e
  | (now, .refresh i) => by
    simp only [sstep]
    split
    · exact hi
    · rename_i x hx
      have hxm : x ∈ s.fams := List.mem_of_getElem? hx
      split_ifs
      · exact hi
      · simp_all [hd.askRefresh]
      · split
        · rename_i htb
          refine sinv_of hi hi.m hi.amrs (fun _ h => h) (fun x hx => Or.inl hx) (keep_refl _)
            (fun t ht => List.mem_append_left _ ht) (fun t ht => ?_) (fun j y hy hl => (no_new hy hl).elim)
            (fun _ h => h) (fun c hc => Or.inl hc)
          rcases List.mem_append.1 ht with ht | ht
          · exact Or.inl ht
          · simp only [List.mem_singleton] at ht; subst ht; right
            exact ⟨fun _ => htb, by simp, fun _ => ⟨x.fam, rfl, hi.fams x hxm, rfl, rfl⟩, by simp, by simp,
              fun _ => ⟨i, x, rfl, hx, rfl, by simp [famSP, ageOf, hd.resetAge]⟩⟩
        · refine sinv_of hi hi.m hi.amrs (fun _ h => h) (fun y hy => ?_) (keep_revoke hx) (fun _ h => h)
            (fun t ht => Or.inl ht) (fun j y hy hl => (no_new hy (by rw [List.length_set]; exact hl)).elim)
            (fun _ h => h) (fun c hc => Or.inl hc)
          rcases List.mem_or_eq_of_mem_set hy with hy | hy
          · exact Or.inl hy
          · subst hy; exact Or.inr (hi.fams x hxm)
        · exact hi
  | (now, .authorize i acr maxAge ask oid pnone) => by
    simp only [sstep]
    split
    · exact hi
    · rename_i x hx
      have hxm : x ∈ s.fams := List.mem_of_getElem? hx
      have hd' : g.ignoreAcr = false ∧ g.strictOid = false := ⟨hd.ignoreAcr, hd.strictOid⟩
      split_ifs
      all_goals first
        | exact hi
        | exact sinv_authTok hi hx (fun _ ho => by subst ho; simp_all)
  | (now, .cc c) => by
    simp only [sstep]
    split
    · rename_i htb
      refine sinv_of hi hi.m hi.amrs (fun _ h => h) (fun x hx => Or.inl hx) (keep_refl _)
        (fun t ht => List.mem_append_left _ ht) (fun t ht => ?_) (fun j y hy hl => (no_new hy hl).elim)
        (fun _ h => h) (fun c hc => Or.inl hc)
      rcases List.mem_append.1 ht with ht | ht
      · exact Or.inl ht
      · simp only [List.mem_singleton] at ht; subst ht; right
        exact ⟨fun _ => htb, by simp, by simp, fun _ => rfl, by simp, by simp⟩
    · exact hi
    · exact hi
  | (now, .mintKey u) => by
    simp only [sstep]
    refine sinv_of hi hi.m hi.amrs (fun _ h => h) (fun x hx => Or.inl hx) (keep_refl _)
      (fun t ht => List.mem_append_left _ ht) (fun t ht => ?_) (fun j y hy hl => (no_new hy hl).elim)
      (fun _ h => h) (fun c hc => Or.inl hc)
    rcases List.mem_append.1 ht with ht | ht
    · exact Or.inl ht
    · simp only [List.mem_singleton] at ht; subst ht; right
      exact ⟨fun h => absurd rfl h, fun _ => rfl, by simp, by simp, by simp, by simp⟩
  | (now, .enrolOpen cid sec) => by
    simp only [sstep]
    split
    · rename_i q _
      dsimp only
      exact sinv_of hi (Mfa.inv_step hd.k hi.m (now, .enrol (enrolPr q.user) sec))
        (mfa_amrs hd.k hi.amrs now (.enrol (enrolPr q.user) sec)) (mfa_grow hd.k s.m now (.enrol (enrolPr q.user) sec))
        (fun x hx => Or.inl hx) (keep_refl _) (fun _ h => h) (fun t ht => Or.inl ht)
        (fun j y hy hl => (no_new hy hl).elim) (mfa_ids hd.k s.m now _) (fun c hc => Or.inl hc)
    · exact hi
  | (now, .enrolConfirm cid c st) => by
    simp only [sstep]
    split
    · rename_i q hq
      obtain ⟨hqm, hqi, hqu, -, -⟩ := enrolOf_spec hq
      split_ifs
      · split
        · rename_i htb
          have hm1 := Mfa.inv_step hd.k hi.m (now, .confirm (enrolPr q.user) c st)
          obtain ⟨hp1, hf1⟩ := confirm_frame g.k s.m now (enrolPr q.user) c st
          set m1 := Mfa.step g.k s.m (now, .confirm (enrolPr q.user) c st)
          have hA : InvP g.k.cap (setPend m1.pend cid fun r => { r with used := true }) m1.fams := by
            refine invP_pend hm1.p _ (setPend_map_id _ _ _ fun _ => rfl) (fun r hr hru => ?_) (fun r hr => ?_)
            · refine ⟨_, mem_setPend hr, ?_⟩; split <;> simp [hru]
            · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr; split <;> exact hm1.p.cap r' hr'
          have hB := invP_add_via hA ⟨q.user, mfaAmr, some cid, true⟩ cid rfl
            ⟨_, mem_setPend (hp1 ▸ hqm), by simp [hqi], by simp [hqi], by simp [hqi]⟩
            (fun f hf hv => by
              obtain ⟨r, hr, h1, h2, _⟩ := hm1.p.link f hf cid hv
              rw [hp1] at hr
              have := same_of_id hi.m.p.nodup hr hqm (h1.trans hqi.symm)
              subst this; rw [hqu] at h2; cases h2)
            (by simp [Honest, mfaAmr])
          refine sinv_of hi ⟨hm1.t, hm1.r, hB⟩ ?_ ?_ ?_ (keep_append _ _) (fun t ht => List.mem_append_left _ ht) ?_
            ?_ ?_ (fun c hc => Or.inl hc)
          · intro f hf
            rcases List.mem_append.1 hf with hf | hf
            · rw [hf1] at hf; exact hi.amrs f hf
            · simp only [List.mem_singleton] at hf; subst hf; simp [amrs, mfaAmr, enrolFam]
          · intro f hf; exact List.mem_append_left _ (hf1 ▸ hf)
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact Or.inl hx
            · simp only [List.mem_singleton] at hx; subst hx; right; simp [enrolled]
          · intro t ht
            rcases List.mem_append.1 ht with ht | ht
            · exact Or.inl ht
            · simp only [List.mem_singleton] at ht; subst ht; right
              exact ⟨fun _ => htb, by simp, fun _ => ⟨_, rfl, by simp [enrolled], rfl, rfl⟩, by simp, by simp,
                fun _ => ⟨s.fams.length, ⟨enrolFam q.user cid, now, false⟩, rfl, by simp, rfl, by simp [famSP]⟩⟩
          · intro j y hy hl
            obtain ⟨rfl, rfl⟩ := new_row hy hl
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl⟩
          · intro c' hc'
            simp only [enrolled, setPend_map_id _ _ _ (fun _ => rfl : ∀ r : Pend, ({ r with used := true } : Pend).id = r.id)]
            rw [hp1]; exact hc'
        · exact hi
        · exact hi
      · exact hi
    · exact hi
  | (now, .pwChange u) => by
    simp only [sstep]
    exact sinv_frame hi (inv_kill hi.m _) rfl rfl rfl rfl (kill_ids _ _)

def Clean (s : SS) : Prop := Mfa.Clean s.m ∧ s.fams = [] ∧ s.toks = [] ∧ s.enr = []

theorem sinv_clean (g : SCfg) (tbl : Tbl) {s : SS} (h : Clean s) : SInv g tbl s where
  m := inv_empty g.k s.m h.1.1 h.1.2.1 h.1.2.2
  amrs := by simp [h.1.2.2]
  fams := by simp [h.2.1]
  toks := by simp [h.2.2.1]
  born := fun i x hx => by simp [h.2.1] at hx
  enr := by simp [h.2.2.2]

theorem sinv_run {g : SCfg} (hd : SDesign g) {tbl : Tbl} : ∀ {s : SS}, SInv g tbl s → ∀ es, SInv g tbl (srun g tbl s es)
  | _, hi, [] => hi
  | _, hi, e :: es => sinv_run hd (sinv_step hd hi e) es

/-! ## Laws -/

/-- Rule: "`every_issue_asked` (each issuing event carries an allow of the `session` table at
its instant, in its transaction)". Every token but a key carries a principal the table in force at its instant
allowed; the principal asked is the one the token carries. -/
theorem every_issue_asked {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s : SS} (h0 : Clean s) (es : List (Nat × SEv)) :
    ∀ t ∈ (srun g tbl s es).toks, t.cred ≠ .key → tbl t.iat t.sp = some true :=
  fun t ht => ((sinv_run hd (sinv_clean g tbl h0) es).toks t ht).asked

/-- A token is live at `now`: issued at or before `now`, within its TTL. -/
def live (g : SCfg) (t : Tok) (now : Nat) : Prop := t.iat ≤ now ∧ now < t.iat + g.ttl

/-- Rule: "`refresh_cuts` (after a version refusing `amr lacks mfa` activates at t, no token of a family
without `mfa` is issued after t and none is live after t + access TTL)", for persons (the documented row is `deny`
`kind eq person and amr lacks mfa`); and a refused refresh revokes its family. -/
theorem refresh_cuts {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (t0 : Nat)
    (hreq : ∀ t, t0 ≤ t → ∀ sp : SP, sp.kind = .person → Amr.mfa ∉ sp.amr.getD [] → tbl t sp ≠ some true)
    (es : List (Nat × SEv)) :
    (∀ t ∈ (srun g tbl s0 es).toks, t.cred = .login → t.sp.kind = .person → Amr.mfa ∉ t.sp.amr.getD [] →
      t.iat < t0 ∧ ∀ now, t0 + g.ttl ≤ now → ¬ live g t now) ∧
    ∀ (s : SS) (now i : Nat) (x : SFam), s.fams[i]? = some x → x.revoked = false →
      tbl now (famSP g x.fam (now - x.auth)) = some false →
      (sstep g tbl s (now, .refresh i)).2 = .invalidGrant ∧
        (sstep g tbl s (now, .refresh i)).1.fams[i]? = some { x with revoked := true } := by
  refine ⟨fun t ht hc hk hm => ?_, fun s now i x hx hr hf => ?_⟩
  · have ha := every_issue_asked hd tbl h0 es t ht (by rw [hc]; decide)
    have hlt : t.iat < t0 := by
      by_contra hle; exact hreq t.iat (by omega) t.sp hk hm ha
    exact ⟨hlt, fun now hn hl => by unfold live at hl; omega⟩
  · simp [sstep, hx, hr, hd.askRefresh, ageOf, hd.resetAge, hf,
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1]

/-- Rule: "`undetermined_issues_nothing`": a step that answers `undetermined` issues nothing (no token,
no family, no enrolment challenge) and changes nothing else, but for a reset, whose own write commits (`reset_commits`). -/
theorem undetermined_issues_nothing (g : SCfg) (tbl : Tbl) (s : SS) (e : Nat × SEv)
    (h : (sstep g tbl s e).2 = .undetermined) :
    (sstep g tbl s e).1.toks = s.toks ∧ (sstep g tbl s e).1.fams = s.fams ∧ (sstep g tbl s e).1.enr = s.enr ∧
      (sstep g tbl s e).1.m.fams = s.m.fams ∧ ((∀ u pid, e.2 ≠ .mfa (.reset u pid)) → (sstep g tbl s e).1 = s) := by
  obtain ⟨now, e⟩ := e
  cases e
  case mfa e =>
    simp only [sstep] at h ⊢
    split at h
    · simp at h
    · rename_i hk
      simp only [hk, Bool.false_eq_true, ite_false]
      split at h
      · simp at h
      · split at h
        · simp at h
        · exact ⟨rb_toks .., rb_fams .., rb_enr .., rb_mfams ..,
            fun hr => rb_other _ _ _ _ fun u pid he => hr u pid (by rw [he])⟩
        · split at h <;> (repeat' split at h) <;> simp at h
  all_goals simp only [sstep, authTok, reask] at h ⊢ <;> (repeat' split at h) <;> (repeat' split) <;> simp_all

/-- The families are those of a password, a mail and a CODE, as in `Mfa`: a second step answered by a passkey, whose methods
hold `hwk` and no `otp`, is `Passkey`'s.
Rule: "`table_only_adds` (`enrolled_needs_second` holds under every table)". Under every table, from
a clean store, every family issued while a factor of its user was on carries `otp` and came through a pending row
of that user, consumed; and every family's amr is honest (`Mfa.amr_honest`). -/
theorem table_only_adds {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (es : List (Nat × SEv)) :
    (∀ f ∈ (srun g tbl s0 es).m.fams, f.gated = true →
      Amr.otp ∈ f.amr ∧ ∃ q ∈ (srun g tbl s0 es).m.pend, f.via = some q.id ∧ q.used = true ∧ q.user = f.user) ∧
    ∀ f ∈ (srun g tbl s0 es).m.fams, (Amr.mfa ∈ f.amr ↔ Amr.pwd ∈ f.amr ∧ Amr.otp ∈ f.amr) ∧
      (Amr.otp ∈ f.amr ↔ f.via.isSome) := by
  have hi := (sinv_run hd (sinv_clean g tbl h0) es).m
  refine ⟨fun f hf hg => ?_, fun f hf => (hi.p.honest f hf).2⟩
  obtain ⟨ho, hv⟩ := (hi.p.honest f hf).1 hg
  obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨q, hq, h1, h2, h3⟩ := hi.p.link f hf i hi'
  exact ⟨ho, q, hq, by rw [hi', h1], h2, h3⟩

/-- Rule: "`enrol_before_token` (a forced user gets no token until a factor of their own secret is
confirmed on the `enrol` challenge, which opens only enrol and confirm)". A user `u` every version refuses without
`mfa` gets only login tokens with `mfa`, each of a family that came through a pending row of `u`, consumed: a second
step won by a right code of a confirmed factor (`Mfa`), or the `enrol` row consumed by the confirm (`Mfa`'s confirm:
the factor's own secret, `Mfa.confirm_by_own_code`). Not covered: the routes the challenge opens are the two events
`enrolOpen` and `enrolConfirm` by construction. -/
theorem enrol_before_token {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (u : User)
    (hforced : ∀ t (sp : SP), sp.user = some u → Amr.mfa ∉ sp.amr.getD [] → tbl t sp ≠ some true)
    (es : List (Nat × SEv)) :
    ∀ t ∈ (srun g tbl s0 es).toks, t.cred = .login → t.sp.user = some u →
      Amr.mfa ∈ t.sp.amr.getD [] ∧ ∃ f, t.fam = some f ∧ f ∈ (srun g tbl s0 es).m.fams ∧
        ∃ q ∈ (srun g tbl s0 es).m.pend, f.via = some q.id ∧ q.used = true ∧ q.user = u := by
  intro t ht hc hu
  have hi := sinv_run hd (sinv_clean g tbl h0) es
  have hok := hi.toks t ht
  have hm : Amr.mfa ∈ t.sp.amr.getD [] := by
    by_contra hn; exact hforced _ _ hu hn (hok.asked (by rw [hc]; decide))
  refine ⟨hm, ?_⟩
  obtain ⟨f, hf, hfm, ha, hus⟩ := hok.login hc
  rw [ha] at hm; simp only [Option.getD_some] at hm
  have hon := hi.m.p.honest f hfm
  have hv := hon.2.2.1 (hon.2.1.1 hm).2
  obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨q, hq, h1, h2, h3⟩ := hi.m.p.link f hfm i hi'
  rw [hu] at hus; cases hus
  exact ⟨f, hf, hfm, q, hq, by rw [hi', h1], h2, h3⟩

/-- Rule: "`no_kek_no_token`", narrowed to what the model supports: without a KEK no enrolment
challenge is ever made (the forced login answers 503, `enrol_story`), so no token comes from the enrolment path. -/
theorem no_kek_no_enrol (g : SCfg) (hk : g.kek = false) (tbl : Tbl) (s : SS) (e : Nat × SEv) :
    (sstep g tbl s e).1.enr = s.enr ∧ ∀ cid, (sstep g tbl s e).2 ≠ .enrol cid := by
  obtain ⟨now, e⟩ := e
  cases e <;> simp only [sstep, authTok, reask] <;> (repeat' split) <;> simp_all

/-- Rule: "`email_never_mfa`": no token whose amr has `email` has `mfa` (800-63B-4 §3.1.3.1); and a
forced email login answers `password_login_required`, with no enrolment (`paths_story`). -/
theorem email_never_mfa {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (es : List (Nat × SEv)) :
    ∀ t ∈ (srun g tbl s0 es).toks, Amr.email ∈ t.sp.amr.getD [] → Amr.mfa ∉ t.sp.amr.getD [] := by
  intro t ht he
  have hi := sinv_run hd (sinv_clean g tbl h0) es
  have hok := hi.toks t ht
  cases hc : t.cred with
  | key => simp [hok.key hc] at he
  | client => simp [hok.client hc] at he
  | login =>
    obtain ⟨f, _, hfm, ha, _⟩ := hok.login hc
    have hm := hi.amrs f hfm
    rw [ha] at he ⊢; simp only [Option.getD_some] at he ⊢
    simp only [amrs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> rw [h] at he ⊢ <;> simp_all

/-- Rule: "`key_never_mfa`": a key carries no amr, so a row on `amr` never sees `mfa` on a
key. -/
theorem key_never_mfa {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (es : List (Nat × SEv)) :
    ∀ t ∈ (srun g tbl s0 es).toks, t.cred = .key → t.sp.amr = none :=
  fun t ht => ((sinv_run hd (sinv_clean g tbl h0) es).toks t ht).key

/-- The `acr` the Go's ID token and introspection say for a login whose methods are `amr` (`oidc.go` `acrOf`): the
multi-factor value when `mfa` is there, none otherwise. -/
def acrOf (amr : List Amr) : Option Nat := if Amr.mfa ∈ amr then some multi else none

/-- The store with every token's `acr` flag dropped: what an answer issued is, but for which `acr_values` it asked. -/
def eraseAcr (s : SS) : SS := { s with toks := s.toks.map fun t => { t with acr := false } }

/-- Rule (
"`acr_values` is voluntary (OpenID Core 3.1.2.1): the code is issued with the `acr` reached"; RFC 9470 §5 for a request
without `openid`): "a code for a request naming the multi-factor `acr` WITHOUT `openid` carries `mfa`, else
`unmet_authentication_requirements`; under `openid` no request is answered `unmet_authentication_requirements`".
(1) Every token issued for a request without `openid` whose `acr_values` held the multi-factor value has `mfa`.
(2) Under `openid` no `/authorize` answers `unmet_authentication_requirements`.
(3) Without `openid`, `acr_values` holding only values z0 does not know: `unmet_authentication_requirements` (they
can never be met; RFC 9470 §5), nothing changed.
(4) Without `openid`, a password family without `mfa` of a user who cannot take the second step (no factor on,
or no KEK), young enough for `max_age`, asked the multi-factor value, not `prompt=none` under an asked `openid` (that
one is `login_required`): `unmet_authentication_requirements`, nothing changed. -/
theorem authorize_honours_acr {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0)
    (es : List (Nat × SEv)) :
    (∀ t ∈ (srun g tbl s0 es).toks, t.acr = true → t.oid = false → Amr.mfa ∈ t.sp.amr.getD []) ∧
    (∀ (s : SS) (now i : Nat) (acr : List Nat) (ma : Option Nat) (ask pnone : Bool),
      (sstep g tbl s (now, .authorize i acr ma ask true pnone)).2 ≠ .unmet) ∧
    (∀ (s : SS) (now i : Nat) (x : SFam) (acr : List Nat) (ma : Option Nat) (ask pnone : Bool), s.fams[i]? = some x →
      x.revoked = false → acr ≠ [] → multi ∉ acr →
      sstep g tbl s (now, .authorize i acr ma ask false pnone) = (s, .unmet)) ∧
    ∀ (s : SS) (now i : Nat) (x : SFam) (acr : List Nat) (ma : Option Nat) (ask pnone : Bool), s.fams[i]? = some x →
      x.revoked = false → multi ∈ acr → Amr.mfa ∉ x.fam.amr → Amr.pwd ∈ x.fam.amr →
      ma.all (fun n => decide (now - x.auth ≤ n)) = true → (g.kek && on s.m x.fam.user) = false →
      (ask && pnone) = false → sstep g tbl s (now, .authorize i acr ma ask false pnone) = (s, .unmet) := by
  refine ⟨fun t ht => ((sinv_run hd (sinv_clean g tbl h0) es).toks t ht).acr, fun s now i acr ma ask pnone => ?_,
    fun s now i x acr ma ask pnone hx hr hne hm => ?_, fun s now i x acr ma ask pnone hx hr ha hm hp hma hk hpn => ?_⟩
  · have h1 := hd.strictOid
    simp only [sstep]
    split
    · simp [reask]; split <;> simp
    · split_ifs <;> simp_all [reask, authTok] <;> split <;> simp
  · have h1 := hd.ignoreAcr
    have he : acr.isEmpty = false := by cases acr <;> simp_all
    simp only [sstep, hx, hr]
    simp_all
  · have h1 := hd.ignoreAcr
    have hst : (ma.any fun n => decide (n < now - x.auth)) = false := by
      cases ma with
      | none => rfl
      | some n => simp only [Option.all_some, decide_eq_true_eq] at hma; simp; omega
    have hc : ask = false ∨ pnone = false := by cases ask <;> simp_all
    have hk' : ¬(g.kek = true ∧ on s.m x.fam.user = true) := fun ⟨h2, h3⟩ => by simp_all
    simp only [sstep, hx, hr, hst]
    simp_all

/-- Rule (OpenID Core 3.1.2.1 "the acr Claim is requested as a Voluntary Claim", 5.5.1.1, 15.1 "the minimum
level of support ... is simply to have its use not result in an error"): under `openid`, `acr_values` changes nothing
but the second-step page: every `/authorize` with `openid` is either the second step, or answers and writes what the
same request without `acr_values` answers and writes (but the token's `acr` flag, which records what was asked). -/
theorem acr_voluntary_under_openid {g : SCfg} (hd : SDesign g) (tbl : Tbl) (s : SS) (now i : Nat) (acr : List Nat)
    (ma : Option Nat) (ask pnone : Bool) :
    (sstep g tbl s (now, .authorize i acr ma ask true pnone)).2 = .secondStep ∨
      ((sstep g tbl s (now, .authorize i acr ma ask true pnone)).2 =
          (sstep g tbl s (now, .authorize i [] ma ask true pnone)).2 ∧
        eraseAcr (sstep g tbl s (now, .authorize i acr ma ask true pnone)).1 =
          eraseAcr (sstep g tbl s (now, .authorize i [] ma ask true pnone)).1) := by
  have h1 := hd.strictOid
  simp only [sstep]
  split
  · exact Or.inr ⟨rfl, rfl⟩
  · split_ifs <;> simp_all [authTok, eraseAcr] <;> split <;> simp

/-- Rule (OpenID Core 5.5.1.1: the server "MAY ask the End-User to re-authenticate"; RFC 9470 §5): the
second-step page answers only a request naming the multi-factor value, not `prompt=none` under an asked `openid` (the
Go reads `prompt` only then; `(ask && pnone) = false`), for a password
family without `mfa` of a user who has a factor on, with a KEK. A user with no factor never gets it (no endless
second step). -/
theorem second_step_only_with_factor {g : SCfg} (tbl : Tbl) (s : SS) (now i : Nat) (acr : List Nat)
    (ma : Option Nat) (ask oid pnone : Bool)
    (h : (sstep g tbl s (now, .authorize i acr ma ask oid pnone)).2 = .secondStep) :
    ∃ x, s.fams[i]? = some x ∧ multi ∈ acr ∧ Amr.mfa ∉ x.fam.amr ∧ Amr.pwd ∈ x.fam.amr ∧ (ask && pnone) = false ∧
      g.kek = true ∧ on s.m x.fam.user = true := by
  simp only [sstep, reask, authTok] at h
  split at h
  · split at h <;> simp at h
  · rename_i x hx
    refine ⟨x, hx, ?_⟩
    (repeat' split at h) <;> simp_all <;> (intro ho; simp_all)

/-- Rule: "`$request.auth_age` is the age of the login". Every login token
carries the age its instant minus the `auth_time` of its family's row, and that row's `auth_time` is the instant of
the family's login (its login token, age 0): a refresh and an `/authorize` reuse copy the login's age, never reset it. -/
theorem age_is_login_age {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (es : List (Nat × SEv)) :
    ∀ t ∈ (srun g tbl s0 es).toks, t.cred = .login → ∃ i x, t.fi = some i ∧ (srun g tbl s0 es).fams[i]? = some x ∧
      t.fam = some x.fam ∧ t.sp.age = some (t.iat - x.auth) ∧
      ∃ t0 ∈ (srun g tbl s0 es).toks, t0.cred = .login ∧ t0.fi = some i ∧ t0.iat = x.auth ∧ t0.sp.age = some 0 := by
  intro t ht hc
  have hi := sinv_run hd (sinv_clean g tbl h0) es
  obtain ⟨i, x, h1, h2, h3, h4⟩ := (hi.toks t ht).age hc
  exact ⟨i, x, h1, h2, h3, h4, hi.born i x h2⟩

theorem reset_pend {k : Cfg} (hd : Design k) (m : St) (now u pid : Nat) :
    ∀ q ∈ (Mfa.step k m (now, .reset u pid)).pend,
      (∃ r ∈ m.pend, q.id = r.id ∧ q.user = r.user ∧ (r.user = u → q.dead = true)) ∨ q.id ∉ m.pend.map (·.id) := by
  intro q hq
  simp only [Mfa.step, hd.resetBypass, hd.resetClears, Bool.false_eq_true, ite_false] at hq
  unfold start at hq
  split at hq
  · split at hq
    · exact Or.inl (mem_kill (p := fun q => q.user = u) hq)
    · rename_i hany
      rcases List.mem_append.1 hq with hq | hq
      · exact Or.inl (mem_kill (p := fun q => q.user = u) hq)
      · simp only [List.mem_singleton] at hq; subst hq; right
        intro hm
        obtain ⟨r, hr, hri⟩ := List.mem_map.1 hm
        apply hany
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, by split <;> exact hri⟩
  · exact Or.inl (mem_kill (p := fun q => q.user = u) hq)

theorem sstep_reset {g : SCfg} (hd : SDesign g) (tbl : Tbl) (s : SS) (now u pid : Nat) :
    (sstep g tbl s (now, .mfa (.reset u pid))).1.enr = s.enr ∧
    ((sstep g tbl s (now, .mfa (.reset u pid))).1.m = Mfa.step g.k s.m (now, .reset u pid) ∨
      (sstep g tbl s (now, .mfa (.reset u pid))).1.m = kill (fun q => q.user = u) s.m) ∧
    (sstep g tbl s (now, .mfa (.reset u pid))).1.pwd = s.pwd ++ [(now, u)] := by
  simp only [sstep, enrolKind, pidOf, rb, pwOf, hd.rollbackReset, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals simp

/-- Rule: "the reset's new password commits even when the session
table then refuses to issue a session (the reset is one step, issuing is the next)". Under every table, a reset writes
its password and ends every pending row the user had (both kinds), and makes no enrolment challenge; whether a session
is issued is the table's answer (`every_issue_asked`). -/
theorem reset_commits {g : SCfg} (hd : SDesign g) (tbl : Tbl) (s : SS) (now u pid : Nat) :
    (sstep g tbl s (now, .mfa (.reset u pid))).1.pwd = s.pwd ++ [(now, u)] ∧
    (sstep g tbl s (now, .mfa (.reset u pid))).1.enr = s.enr ∧
    ∀ q ∈ (sstep g tbl s (now, .mfa (.reset u pid))).1.m.pend, q.user = u → q.id ∈ s.m.pend.map (·.id) →
      q.dead = true := by
  obtain ⟨he, hm, hp⟩ := sstep_reset hd tbl s now u pid
  refine ⟨hp, he, fun q hq hu hid => ?_⟩
  rcases hm with hm | hm <;> rw [hm] at hq
  · rcases reset_pend hd.k s.m now u pid q hq with ⟨r, -, -, h2, h3⟩ | hn
    · exact h3 (h2.symm.trans hu)
    · exact absurd hid hn
  · obtain ⟨r, -, -, h2, h3⟩ := mem_kill hq
    exact h3 (h2.symm.trans hu)

/-- Rule: "a reset or a password change ends every open enrol challenge" of the user. After
either, under every table, no enrolment challenge of the user is live: enrol and confirm on it are refused. -/
theorem reset_ends_enrol {g : SCfg} (hd : SDesign g) (tbl : Tbl) {s0 : SS} (h0 : Clean s0) (es : List (Nat × SEv))
    (now u : Nat) (e : SEv) (he : (∃ pid, e = .mfa (.reset u pid)) ∨ e = .pwChange u) (now' cid : Nat) (q : Pend)
    (hq : enrolOf g (sstep g tbl (srun g tbl s0 es) (now, e)).1 now' cid = some q) : q.user ≠ u := by
  intro hu
  have hi := sinv_run hd (sinv_clean g tbl h0) es
  obtain ⟨hqm, hqi, -, hqd, hce⟩ := enrolOf_spec hq
  rcases he with ⟨pid, rfl⟩ | rfl
  · obtain ⟨-, he', hk⟩ := reset_commits hd tbl (srun g tbl s0 es) now u pid
    rw [he'] at hce
    rw [hk q hqm hu (by rw [hqi]; exact hi.enr cid hce)] at hqd; cases hqd
  · simp only [sstep] at hqm hce
    obtain ⟨r, -, h1, h2, h3⟩ := mem_kill hqm
    rw [h3 ⟨h2.symm.trans hu, by rw [← h1, hqi]; exact hce⟩] at hqd; cases hqd

/-! ## Witnesses and controls: user 0 a person, code `sec + step` -/

def otpC (sec s : Nat) : Code := sec + s

def gD : SCfg := { k := dk otpC, kind := fun _ => .person }

theorem gD_design : SDesign gD := ⟨design_dk otpC, rfl, rfl, rfl, rfl, rfl, rfl⟩

def m0 : St := ⟨fun _ => none, fun _ => 0, fun _ _ => none, fun _ => 0, [], [], [], fun _ => false⟩

def s0 : SS := ⟨m0, [], [], [], []⟩

theorem s0_clean : Clean s0 := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

def allowAll : Tbl := fun _ _ => some true

/-- "Every person needs MFA". -/
def needMfa : Tbl := fun _ sp => if sp.kind = .person ∧ Amr.mfa ∉ sp.amr.getD [] then some false else some true

/-- `needMfa` activated at 10. -/
def from10 : Tbl := fun t sp => if t < 10 then some true else needMfa t sp

/-- The answers of a run. -/
def answers (g : SCfg) (tbl : Tbl) : SS → List (Nat × SEv) → List Resp
  | _, [] => []
  | s, e :: es => (sstep g tbl s e).2 :: answers g tbl (sstep g tbl s e).1 es

def enrolRun : List (Nat × SEv) :=
  [(0, .mfa (.login 0 .pwd 7)), (1, .enrolOpen 7 5), (30, .enrolConfirm 7 (otpC 5 1) 1), (40, .refresh 0),
   (50, .authorize 0 [multi] none false false false)]

/-- Non-vacuity: under "every person needs MFA" user 0's password login gets the enrolment challenge (no token);
enrol and a confirm by the factor's code give a token with `pwd otp mfa`; a refresh and an `/authorize` naming the
multi-factor `acr` are allowed, with the login's age (10 and 20). Without a KEK the same login answers 503 and makes no challenge. -/
theorem enrol_story :
    answers gD needMfa s0 enrolRun = [.enrol 7, .none_, .token, .token, .token] ∧
    (srun gD needMfa s0 enrolRun).toks.map (fun t => (t.sp.amr, t.iat, t.acr, t.sp.age)) =
      [(some mfaAmr, 30, false, some 0), (some mfaAmr, 40, false, some 10), (some mfaAmr, 50, true, some 20)] ∧
    answers { gD with kek := false } needMfa s0 [(0, .mfa (.login 0 .pwd 7))] = [.unavailable] ∧
    (srun { gD with kek := false } needMfa s0 [(0, .mfa (.login 0 .pwd 7))]).enr = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Non-vacuity of the other paths: the email path refused answers `password_login_required`; a pwd login under
`from10` at 0, refreshed at 5000, is `invalid_grant` and its family revoked; `/authorize` with an unknown `acr` value is
`unmet` without `openid` (it can never be met); with the multi-factor value, without `openid`, on a `pwd` family of a
user with no factor, `unmet`; `client_credentials` asks (refused by a table
refusing machines); a key carries no amr. -/
theorem paths_story :
    answers gD needMfa s0 [(0, .mfa (.login 0 .email 7))] = [.pwdRequired] ∧
    answers gD from10 s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)] = [.token, .invalidGrant] ∧
    ((srun gD from10 s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)]).fams.map (·.revoked)) = [true] ∧
    answers gD allowAll s0 [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [2] none false false false),
      (2, .authorize 0 [multi] none false false false)] = [.token, .unmet, .unmet] ∧
    answers gD (fun _ sp => decide (sp.kind ≠ .machine)) s0 [(0, .cc 9)] = [.forbidden] ∧
    (srun gD allowAll s0 [(0, .mintKey 0)]).toks.map (·.sp.amr) = [none] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **refresh_unasked_breaks.** A refresh that skips the question: a `pwd` family made at 0, before "every person needs
MFA" activates at 10, gets a token without `mfa` at 5000; z0 answers `invalid_grant` and issues none. -/
theorem refresh_unasked_breaks :
    ((srun { gD with askRefresh := false } from10 s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)]).toks.map
      fun t => (t.sp.amr, t.iat)) = [(some [.pwd], 0), (some [.pwd], 5000)] ∧
    ((srun gD from10 s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)]).toks.map fun t => (t.sp.amr, t.iat)) =
      [(some [.pwd], 0)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **token_then_enrol_breaks**. A token given with the enrolment challenge: the forced user holds a
`pwd` token before any factor exists; z0 gives none. -/
theorem token_then_enrol_breaks :
    ((srun { gD with tokenAtEnrol := true } needMfa s0 [(0, .mfa (.login 0 .pwd 7))]).toks.map (·.sp.amr)) =
      [some [.pwd]] ∧
    (srun gD needMfa s0 [(0, .mfa (.login 0 .pwd 7))]).toks = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **ignore_acr_loops.** An `/authorize` without `openid` that ignores `acr_values`: the code for a request naming the
multi-factor `acr` carries amr `pwd` only, so the resource's step-up challenge (`StepUp`) answers it again: a loop
(RFC 9470 §5). z0 answers `unmet_authentication_requirements` to a user with no factor, and the second step to one
with a factor (`p_story`). -/
theorem ignore_acr_loops :
    ((srun { gD with ignoreAcr := true } allowAll s0 [(0, .mfa (.login 0 .pwd 7)),
      (1, .authorize 0 [multi] none false false false)]).toks.map fun t => (t.sp.amr, t.acr)) =
      [(some [.pwd], false), (some [.pwd], true)] ∧
    answers gD allowAll s0 [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none false false false)] = [.token, .unmet] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- User 0 logs in with the password (family 0, amr `pwd`), then enrols and confirms a factor: a `pwd` family of a user
who has a factor. -/
def factorRun : List (Nat × SEv) :=
  [(0, .mfa (.login 0 .pwd 7)), (1, .mfa (.enrol (enrolPr 0) 5)), (30, .mfa (.confirm (enrolPr 0) (otpC 5 1) 1))]

/-- The answer of the last event of a run. -/
def lastAns (g : SCfg) (tbl : Tbl) (es : List (Nat × SEv)) : Option Resp := (answers g tbl s0 es).getLast?

/-- The `acr` (`acrOf`) of every token of a run, with the `openid` flag. -/
def acrs (g : SCfg) (tbl : Tbl) (es : List (Nat × SEv)) : List (Option Nat × Bool) :=
  (srun g tbl s0 es).toks.map fun t => (acrOf (t.sp.amr.getD []), t.oid)

/-- Non-vacuity of the `acr` rule (P2, P3), multi-factor value asked, under "allow all":
- P1: `openid`, a `pwd` session of a user with no factor: the code, its `acr` none (one factor).
- P2: `openid` and `prompt=none`, a `pwd` session of a user WITH a factor: the code, its `acr` none; without
  `prompt=none` the second step (Core 5.5.1.1 MAY).
- P3: without `openid`, a user with no factor: `unmet_authentication_requirements`; with a factor, the second step.
- An unknown value: the code under `openid` (also beside the multi-factor value), `unmet` without (it can never be met).
- A client that asks for `openid` but may not hold it (`ask` true, `oid` false: no ID token, plain OAuth), the multi-factor value or an unknown one, a user with no factor: `unmet`.
- `max_age` exceeded under `openid` with `prompt=none`: `login_required`, so the voluntary `acr` does not loosen
  `max_age`. -/
theorem p_story :
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none true true false)] = some .token ∧
    acrs gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none true true false)] =
      [(none, false), (none, true)] ∧
    lastAns gD allowAll (factorRun ++ [(31, .authorize 0 [multi] none true true true)]) = some .token ∧
    acrs gD allowAll (factorRun ++ [(31, .authorize 0 [multi] none true true true)]) = [(none, false), (none, true)] ∧
    lastAns gD allowAll (factorRun ++ [(31, .authorize 0 [multi] none true true false)]) = some .secondStep ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none false false false)] = some .unmet ∧
    lastAns gD allowAll (factorRun ++ [(31, .authorize 0 [multi] none false false false)]) = some .secondStep ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [2] none true true false)] = some .token ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [2] none false false false)] = some .unmet ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [2, multi] none true true false)] = some .token ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none true false false)] = some .unmet ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [2] none true false false)] = some .unmet ∧
    lastAns gD allowAll [(0, .mfa (.login 0 .pwd 7)), (100, .authorize 0 [multi] (some 10) true true true)] =
      some .loginRequired := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **strict_oid_errors** (today's rule, 8025c025 to 1e4435d4: the multi-factor `acr` necessary under `openid` too;
probes P1, the OIDF module `oidcc-ensure-request-with-acr-values-succeeds`). P1: `openid`, a user
with no factor: `unmet_authentication_requirements`. P2: `openid` and `prompt=none`, a user with a factor:
`login_required`. The design answers both with the code (`p_story`). This breaks `authorize_honours_acr` (2) and
`acr_voluntary_under_openid`. -/
theorem strict_oid_errors :
    lastAns { gD with strictOid := true } allowAll
      [(0, .mfa (.login 0 .pwd 7)), (1, .authorize 0 [multi] none true true false)] = some .unmet ∧
    lastAns { gD with strictOid := true } allowAll
      (factorRun ++ [(31, .authorize 0 [multi] none true true true)]) = some .loginRequired := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- "No login older than 10 minutes": `deny` `$request.auth_age gt 600`. -/
def ageCap : Tbl := fun _ sp => if 600 < sp.age.getD 0 then some false else some true

/-- **refresh_resets_age_breaks**. A refresh that asks with age 0: under "no login older
than 10 minutes" a `pwd` login at 0 is refreshed at 5000 and allowed (an agent refreshing forever passes "MFA in the
last 10 minutes"); z0 asks with the login's age, 5000, answers `invalid_grant`. -/
theorem refresh_resets_age_breaks :
    answers { gD with resetAge := true } ageCap s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)] =
      [.token, .token] ∧
    answers gD ageCap s0 [(0, .mfa (.login 0 .pwd 7)), (5000, .refresh 0)] = [.token, .invalidGrant] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The run: user 0's password login gets the challenge 7; the password is reset (an email login, refused:
`password_login_required`); then the challenge 7 is opened with the secret 99 and confirmed. -/
def resetRun : List (Nat × SEv) :=
  [(0, .mfa (.login 0 .pwd 7)), (1, .mfa (.reset 0 8)), (2, .enrolOpen 7 99), (30, .enrolConfirm 7 (otpC 99 1) 1)]

/-- **reset_rolled_back_breaks**. A reset rolled back whole when the session is refused:
the challenge made with the old password survives, and whoever held that password enrols the secret 99 and gets a
token `pwd otp mfa` for user 0. z0 commits the reset: the challenge is ended (enrol and confirm refused, no token), the
new password is written, and the next password login gets a new challenge. -/
theorem reset_rolled_back_breaks :
    answers { gD with rollbackReset := true } needMfa s0 resetRun = [.enrol 7, .pwdRequired, .none_, .token] ∧
    (srun { gD with rollbackReset := true } needMfa s0 resetRun).toks.map (·.sp.amr) = [some mfaAmr] ∧
    answers gD needMfa s0 (resetRun ++ [(31, .mfa (.login 0 .pwd 9))]) =
      [.enrol 7, .pwdRequired, .forbidden, .forbidden, .enrol 9] ∧
    (srun gD needMfa s0 resetRun).toks = [] ∧ (srun gD needMfa s0 resetRun).pwd = [(1, 0)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Non-vacuity of the password change: user 0's change ends user 0's challenge; user 1's change does not. -/
theorem pw_change_story :
    answers gD needMfa s0 [(0, .mfa (.login 0 .pwd 7)), (1, .pwChange 0), (2, .enrolOpen 7 99)] =
      [.enrol 7, .none_, .forbidden] ∧
    answers gD needMfa s0 [(0, .mfa (.login 0 .pwd 7)), (1, .pwChange 1), (2, .enrolOpen 7 99)] =
      [.enrol 7, .none_, .none_] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end Z0laws.Session

# z0-laws

The laws of z0, stated and proved in Lean 4 with Mathlib. z0 is a Go library for data-driven business applications:
a declared schema served as a hypermedia API, with permission tables, an outbox, flows, identity and OAuth. A law here
is a theorem about the model z0 implements; z0's tests check the implementation against it. Most laws come with
witnesses (the law is not vacuous) and controls (a broken engine fails it).

Every module is `Z0laws/<Name>.lean`, imported by `Z0laws.lean`, and listed below: the pre-push hook refuses a module
the table does not name.

| Group | Modules |
|---|---|
| The write path and the policy | `Policy`, `Reference`, `Unique`, `Expand`, `Layers`, `Pipeline`, `Compile`, `Seams`, `Secret`, `SecretDigest`, `Sealed`, `Mask`, `MaskWrite`, `Replay`, `RefScope`, `SetWrite`, `Audit` |
| Scopes, grants and principals | `Scopes`, `ScopeCheck`, `ReleaseScopes`, `ScopeRefusal`, `Actions`, `Controls`, `Untouched`, `Trial`, `Grants`, `Approval`, `ApprovalRequest`, `Kinds`, `Delegation`, `Anonymous`, `Public`, `Audience`, `OverridePaths`, `OwnLists`, `Writable`, `Contains`, `Pages`, `PageLogin` |
| Decision tables and conditions | `Tables`, `Sources`, `Records`, `Conditions`, `Cond3`, `Decisions`, `CountRow`, `Engine`, `Path`, `Builtins`, `Intersects`, `SetTheory`, `ValueBounds`, `ValueOut` |
| Modules and handlers | `ModuleWrite`, `OnlyEffect`, `ConfirmFact`, `HookSetEdit`, `FirstRules`, `Origin` |
| Protected writes and database roles | `Duties` |
| Exact numeric answers, bounds and table signatures | `Expression` |
| Identity and OAuth | `Tokens`, `RefreshLimits`, `Otp`, `Throttle`, `SigningKeys`, `Mfa`, `ResetFactors`, `StepUp`, `Session`, `SessionRecord`, `SessionAsk`, `IdentityPredicates`, `IdentityWrites`, `Offboard`, `Invite`, `Accounts`, `CredTx`, `Passkey`, `Logout`, `OAuth`, `OAuthSpec`, `OidcScope`, `Chunks` |
| Outbox, runner and flow | `Outbox`, `OutboxRows`, `Runner`, `Instances`, `Agents`, `Flow`, `FlowAuthority`, `Schedule`, `FlowTry`, `FlowSettle`, `FlowMoves`, `FlowMoves2`, `FlowSteps`, `FlowExpect`, `FlowTrigger`, `FlowWait`, `FlowDecide`, `FlowEach`, `FlowCompute`, `FlowPreview`, `FlowDelivery`, `FlowMask`, `FlowAt` |
| Settings | `Settings`, `SettingsApproval`, `Narrowing` |
| Files and JSON | `Files`, `Json` |
| Business arithmetic | `Ledger`, `LedgerPeriods`, `Rounding`, `Sequence`, `Closure` |

Names: z0's Go renamed `Move` to `Action` (`z0.Act`) and `Module` to `Handler` (`AsModule` to `AsHandler`,
`AsModuleFor` to `AsHandlerFor`); the laws keep `Move`, `Act`, `Handle`, `asModule` and `asModuleFor`. A law's
`MoveTo(name, f).From(..)` is Go's `z0.Act(name).Sets(f, to).From(..)` and its `MoveAny(name, f)` is
`z0.Act(name).Sets(f)`; a law's Rule is z0's permission table.

## Build

```sh
lake exe cache get                     # Mathlib's prebuilt files, about 7 GB, once
lake build                             # checks every law
bin/check-axioms Z0laws                # every theorem rests on propext, Classical.choice and Quot.sound only
bin/check-kernel all Z0laws            # replays every module through Lean's independent kernel checker
git config core.hooksPath .githooks
```

The pre-push hook (`.githooks/pre-push`) runs `lake build`, refuses `sorry`, `admit`, `axiom` and `native_decide`,
runs `bin/check-axioms`, and replays the changed modules through `bin/check-kernel`.

## License

Apache-2.0: see `LICENSE` and `NOTICE`.

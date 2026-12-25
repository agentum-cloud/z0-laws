# z0-laws

The laws of z0, stated and proved in Lean 4 with Mathlib. A law here is a theorem about the model that z0 implements;
z0's tests check the implementation against it. Every module is `Z0laws/<Name>.lean`, imported by `Z0laws.lean`.

| Group | Modules |
|---|---|
| The write path and the policy | `Policy`, `Reference`, `Unique`, `Expand`, `Layers`, `Pipeline`, `Compile`, `Seams`, `Secret` |
| Scopes, grants and principals | `Scopes`, `Actions`, `Controls`, `ScopeRefusal`, `Grants`, `Approval`, `Kinds`, `Anonymous`, `Public` |
| Decision tables and the engine | `Tables`, `Sources`, `Records`, `Conditions`, `Cond3`, `Decisions`, `Mask`, `CountRow`, `Engine` |
| Identity | `Tokens`, `Otp`, `Throttle`, `SigningKeys` |
| Outbox, runner and flow | `Outbox`, `OutboxRows`, `Runner`, `Flow`, `Agents`, `FlowSteps`, `FlowTrigger`, `FlowWait`, `FlowMoves2` |
| Settings | `Settings`, `SettingsApproval`, `Narrowing` |
| Files and JSON | `Files`, `Json` |
| Older business laws | `Ledger`, `LedgerPeriods`, `Rounding`, `Sequence`, `Closure` |

Earlier laws are kept at git tags, not on `main`: the pre-restart laws of the archived design (`Z0laws/Spec/`, its
case files `tests/` and their scripts) at `z0laws-pre-restart`; the modules removed in the tidy at `z0laws-pre-tidy`;
the Elixir-era island at `z0laws-pre-island`; `Check`, `Widen` and the high-impact settings laws, dropped with the old
engine in story 15.6, at `z0laws-pre-156`; the implied-read scope laws (`Scopes.action_implies_read`,
`success_not_hidden`), dropped in story 15.7, at `00e07141ea`. Since L-158 no module imports `Engine` (`FlowAuthority`
judges a step by `Cond3`); it stays in the build until the old engine is deleted (story 15.7). `Kinds` stays: `OAuth`,
`Flow` and `Sources` import it.
The seven `Partition*.lean` modules (8,224 lines, 477 theorems; no other module imported them) were dropped from the build on
2026-12-12 (round table 88) after the Go partition was removed; they are at the tag `z0laws-partition` (bb3e5962).

Names (z0 story 18.2r, 2026-12-10): Go renamed `Move` to `Action` (`z0.Act`) and `Module` to `Handler` (`AsModule` to
`AsHandler`, `AsModuleFor` to `AsHandlerFor`); the laws keep `Move`, `Act`, `Handle`, `asModule` and `asModuleFor`.

```sh
lake exe cache get   # Mathlib's prebuilt files, about 7 GB, once
lake build           # checks every law
git config core.hooksPath .githooks
```

The pre-push hook (`.githooks/pre-push`) runs `lake build`, refuses `sorry`, `admit`, `axiom` and `native_decide`,
checks that every theorem rests on `propext`, `Classical.choice` and `Quot.sound` only (`bin/check-axioms`), and replays
the changed modules through the kernel checker (`bin/check-kernel`).

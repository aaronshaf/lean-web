# Plan: trust and soundness (M1)

Lane: tooling, for FR2, FR3, FR6 and the list of FR5.

1. **`cargo xtask axioms`** (FR2, FR6). Loads every module of every library, prints the axioms of every theorem, and fails on anything but `propext`, `Quot.sound` and `Classical.choice`, on an `axiom` declared in the repository, on a `partial` or `unsafe` definition or an override that a theorem reaches, on an override outside tactic code that `docs/compiled-overrides.md` does not list (FR5), and on anything written `partial` or `unsafe` in `Ecma` and `EcmaEngine` (spec 011 FR5). Shown by a fixture with one bad theorem per rule, each refused, and one good one, accepted.
2. **`cargo xtask replay`** (FR3). Runs `leanchecker`, which ships with the pinned toolchain, on every module. Shown by running it on this repository.

## Decisions

- **The axiom check is a Lean program run by `xtask`.** `implemented_by` and which definitions were `partial` are recorded in Lean's environment, not in what the kernel sees, so only a program inside Lean can read them: `xtask/lean/Axioms.lean`, run by `xtask`, which reads its report and decides. It follows the declarations the kernel checked, and does not use the axiom lists Lean stores beside them.

## Not in M1

`assumptions` (FR4), `overrides --check` (FR5: that each listed override has a passing test; none is listed yet), `counterexample-replay` (FR7).

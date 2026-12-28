# Plan: trust and soundness (M1)

Lane: tooling, for FR2, FR3 and FR6.

1. **`cargo xtask axioms`** (FR2, FR6). Loads every module of every library, prints the axioms of every theorem, and fails on anything but `propext`, `Quot.sound` and `Classical.choice`, on an `axiom` declared in the repository, and on a `partial` or `unsafe` definition or an `implemented_by` that a theorem reaches. Shown by a fixture with one bad theorem per rule, each refused, and one good one, accepted.
2. **`cargo xtask replay`** (FR3). Runs `leanchecker`, which ships with the pinned toolchain, on every module. Shown by running it on this repository.

## Decisions

- **The axiom check is a Lean program run by `xtask`.** `implemented_by` and which definitions were `partial` are recorded in Lean's environment, not in what the kernel sees, so only a program inside Lean can read them. `xtask` runs it, reads its report and decides.

## Not in M1

`assumptions` (FR4), `overrides --check` (FR5: no override exists yet, and `axioms` refuses any a theorem reaches), `counterexample-replay` (FR7).

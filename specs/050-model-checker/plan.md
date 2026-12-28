# Plan: the model checker (spec 050)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"): FR1–FR4, FR8, FR10 and FR13 in miniature.

## Files

| File | Holds |
|---|---|
| `lean/Check/System.lean` | a system with choices: states, the choices to try in a state, what a choice leads to, what is a violation; `Reachable`; what a canonical form must satisfy |
| `lean/Check/Bfs.lean` | the breadth-first search, its result, its statistics |
| `lean/Check/Sound.lean` | `Check.sound`, `Check.visits_reachable`, `Check.trace_replays`, `Check.shortest` |
| `lean/Check/Certificate.lean` | certificates, the checker the kernel runs, `Check.certificate_sound` |
| `lean/Check/Tactic.lean` | the tactic that searches with compiled code, then writes a proof the kernel checks |
| `lean/Check/Machine.lean` | the JavaScript machine as a system: its states are the configurations where a run waits for a choice or is over |
| `lean/Check/Examples/` | small hand-made systems with known state counts and shortest traces |
| `lean/Run/Check/` | the executable |

## Tasks, in order

1. **The search on an abstract system** (FR2, FR4, FR13): shown by `theorem Check.sound`, `theorem Check.visits_reachable`, `theorem Check.shortest`, `bfs_traces_shortest` (against brute-force enumeration), `coverage_report`.
2. **Certificates** (FR10): shown by `theorem Check.certificate_sound` and an example theorem per hand-made system, checked by the kernel.
3. **The machine as a system** (FR1, FR3): a state is a configuration whose next step needs a choice; a choice leads to the next such configuration, to the end of the run, to a stop, or out of the step budget (which is never a finished pass). Shown by `theorem Check.choices_complete` and `theorem Check.machine_reachable` (the instance's states are configurations reachable by `Machine.Step`).
4. **Traces replay** (FR8): every reported trace is replayed from the start with `Machine.run` before it is printed; shown by `Check.trace_replays` on the abstract system and by a replay of the printed `*.choices` file in the executable's tests.
5. **The executable** (FR13, spec 041 FR10): `check <input directory>`.

## Design

- **The queue holds real states, the visited set holds their canonical forms.** The search goes on from the first real state found for each canonical form, so a trace is a choice stream from the real start and replays as it is, with no renaming to undo.
- **What a canonical form must satisfy** is one hypothesis, `Check.Canonical`: two states with the same canonical form allow matching choices, which lead to states with the same canonical form, and one is a violation when the other is. `Check.sound` and `Check.certificate_sound` take it, and each canonical form lands with its proof. The first one forgets the history (the effects log, the step counter, causes nothing refers to any more). Dropping unreachable objects and renumbering identities is the next one, with its own theorem (`Check.canonical_sound` for the JavaScript machine); until that theorem exists, the search does not use it.
- **A search result says how it ended**: `pass` (finished), `violation` with its trace, `cut` by a bound, or `stuck` on a run that ran out of steps or stopped at a limit. Only the first one is a pass, and the soundness theorem is about it alone (FR2, spec 002 FR13).
- **The compiled search uses `Std.HashSet` with exact states** (the `--exact` mode of FR12), whose lemmas ship with Lean. Fingerprints come with FR12.
- **Certificates are paths, not states.** A certificate lists the search tree: for every state found, which state it came from and by which choice, and for every other choice, which listed state it leads back to. It is small, and checking it never searches. The kernel recomputes the states by running the system.
- **Long runs are cut into segments.** The kernel keeps what it computed for as long as it checks one theorem (measured: 35–180 KB per step of a toy machine), so the tactic can prove `run n a = b` in pieces, each its own theorem, and join them.

## Measurements (Lean 4.37.1, `decide +kernel`)

A toy register machine with binary tries for locals and heap: 0.8 ms per step with fuel recursion and instance-based arithmetic, 0.5 ms in plain style with `Nat.beq`, `Nat.div`, `Nat.mod` and `match`, 0.14 ms written on recursors. A comparison of two 23-character `String`s: 1.1 ms. A map operation over 300 `Nat` keys: binary trie 0.28 ms, `Std.TreeMap` 0.9 ms; `Std.HashMap` does not reduce.

The machine of `lean/Ecma/Machine/` with the exact model, in loops of one instruction and one jump: 0.2 ms for a jump, 0.3 to 1.2 ms for the other instructions, 50 to 250 KB of kernel cache a step. A store that is never matched open makes a chain of projections that every read walks again, which is quadratic: a run in the kernel matches the configuration open every few steps.

## Needed from other lanes

- Machine: `Config`, `StepResult`, `step`, `run`, `Step`, `step_spec`, decidable equality and hashing of configurations (spec 011 FR12–FR14).

## Not in M1

FR5's garbage and renumbering, FR6 reductions, FR7 depth-first and random modes, FR9 liveness, FR11 parallel search, FR12 fingerprints.

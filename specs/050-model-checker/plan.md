# Plan: the model checker (spec 050)

Written by the check agent: FR1–FR4, FR8, FR10 and FR13 in miniature. The checker waits for spec 006 M5, after every subsystem (spec 001 DEC-12): what is on `main` stays as it is until then.

## Files

| File | Holds |
|---|---|
| `lean/Check/System.lean` | a system with choices: states, the choices to try in a state, what a choice leads to, what is a violation; `Reachable`; what a canonical form must satisfy |
| `lean/Check/Bfs.lean` | the breadth-first search, its result, its statistics |
| `lean/Check/Sound.lean` | `Check.sound`, `Check.visits_reachable`, `Check.trace_replays`, `Check.shortest` |
| `lean/Check/Certificate.lean` | certificates, the checker the kernel runs, `Check.certificate_sound` |
| `lean/Check/Tactic/ModelCheck.lean` | the tactic that searches with compiled code, then writes a proof the kernel checks |
| `lean/Check/Machine.lean` | the JavaScript machine as a system: its states are the configurations where a run waits for a choice or is over |
| `lean/Check/Covered.lean`, `lean/Check/Pieces.lean` | a finished search put together from theorems about its states, and what the kernel evaluates to follow a run of the machine in pieces |
| `lean/Check/Tactic/KernelCopy.lean` | `kernel_copy`: a copy of a function that the kernel evaluates in fewer steps, with a proof that it is the same function |
| `lean/Check/Kernel.lean` | the copies of the machine's functions that every host shares |
| `lean/Check/Tactic/Literal.lean` | configurations of the machine as terms, with a constant for each cell and each larger part |
| `lean/Check/Tactic/Explore.lean` | `explore_runs`, `check_runs`, `conclude_runs`: every run of a scenario as theorems, in modules that are checked side by side |
| `lean/Check/Examples/` | small hand-made systems with known state counts and shortest traces |
| `lean/Run/Check/` | the executable, to come in M5 |

## Tasks, in order

1. **The search on an abstract system** (FR2, FR4, FR13): shown by `theorem Check.sound`, `theorem Check.visits_reachable`, `theorem Check.shortest`, `bfs_traces_shortest` (against brute-force enumeration), `coverage_report`.
2. **Certificates** (FR10): shown by `theorem Check.certificate_sound` and an example theorem per hand-made system, checked by the kernel.
3. **The machine as a system** (FR1, FR3): a state is a configuration whose next step needs a choice; a choice leads to the next such configuration, to the end of the run, to a stop, or out of the step budget (which is never a finished pass). Shown by `theorem Web.choices_complete` and `theorem Check.Machine.machine_reachable` (the instance's states are configurations reachable by `Machine.Step`).
4. **Traces replay** (FR8): every reported trace is replayed from the start with `Machine.run` before it is printed; shown by `Check.trace_replays` on the abstract system and by a replay of the printed `*.choices` file in the executable's tests.
5. **Every run of a program in the kernel** (FR10): shown by `theorem Check.Tactic.ExploreTest.fewer_than_four_heads`.

Then, from M5 on, in the order in which others need them:

6. **The executable** (FR13, spec 041 FR10): `check <input directory>`.
7. **The user surface:** the properties of spec 041 FR3 and FR8 as monitors, with their theorems (FR18); `check_functions_change_nothing`; bounds by name (FR16); refusals by name (FR20); `xtask counterexample-replay` (FR8); following a given run (FR17), which `check-browser` and the React model's comparison wait for.
8. **The canonical form of the machine** (FR5, with spec 032 FR7), one row of Annex C after the other, each with its `System.Canonical` proof. Today's search uses the exact state, so two runs that allocate in another order are two states.
9. **Fingerprints** (FR12) and the parallel search (FR11), once states are too many to keep.
10. **Liveness** (FR9), after the predicates of spec 014 FR13.
11. **Reductions** (FR6): the snapshot first, which needs no footprints, then joined steps of agents, then partial order.
12. **Depth-first search and simulation** (FR7), deadlocks (FR15), candidate invariants (FR19, with spec 051 FR7).

## Design

- **The queue holds real states, the visited set holds their canonical forms.** The search goes on from the first real state found for each canonical form, so a trace is a choice stream from the real start and replays as it is, with no renaming to undo.
- **What a canonical form must satisfy** is one hypothesis, `Check.Canonical`: two states with the same canonical form allow matching choices, which lead to states with the same canonical form, and one is a violation when the other is. `Check.sound` and `Check.certificate_sound` take it, and each canonical form lands with its proof. The first one forgets the history (the effects log, the step counter, causes nothing refers to any more). Dropping unreachable objects and renumbering identities is the next one, with its own theorem (`Check.canonical_sound` for the JavaScript machine); until that theorem exists, the search does not use it.
- **A search result says how it ended**: `pass` (finished), `violation` with its trace, `cut` by a bound, or `stuck` on a run that ran out of steps or stopped at a limit. Only the first one is a pass, and the soundness theorem is about it alone (FR2, spec 002 FR13).
- **The compiled search uses `Std.HashSet` with exact states** (the `--exact` mode of FR12), whose lemmas ship with Lean. Fingerprints come with FR12.
- **Certificates are paths, not states.** A certificate lists the search tree: for every state found, which state it came from and by which choice, and for every other choice, which listed state it leads back to. It is small, and checking it never searches. The kernel recomputes the states by running the system.
- **Long runs are cut into pieces.** The kernel keeps what it computed for as long as it checks one theorem (measured: 35–180 KB per step of a toy machine). A piece is a theorem that says where 2,000 steps lead, from one configuration that is written out to another. Compiled code finds the configurations; the kernel only checks them, so a wrong one is a theorem that it refuses. `Check.Pieces` puts the pieces together, and nothing about the search is trusted: each state's choices are computed by the kernel, and each of them has to lead somewhere.
- **A configuration is written once.** It has thousands of cells, and a piece changes a few of them. Every cell and every third level of the store's tree is a constant, which the next configuration names again, and what has the same name is equal without a look inside.
- **The kernel runs a copy of the machine.** Lean compiles matches and structural recursion to terms that the kernel takes many steps for: a match goes through `casesOn` and functions that take proofs, a recursion through `brecOn` and pairs of all smaller results. `kernel_copy` makes a copy with recursors only, and proves the equation of each function in it. `Machine.step` stays written as its authors want it.
- **The copies are made once, for every host.** All but a few of the machine's functions do not ask which host they run with, so `Check.Kernel` has them, and a program's own `kernel_copy` adds the ones that call its host.
- **What is not worth a copy is named** after `without`: what V8 computes with floating-point numbers, and the start of a month. The kernel needs gigabytes for the equations of their copies. The library `Check` has a limit of 3.5 GB (`lakefile.toml`), and a copy that reaches it is an error with the function's name, so that a change of the machine can not use up a machine's memory without a word.
- **The program is a literal** (`literal_program`, spec 011 FR14), with the algorithms that the runs call lowered once.

## Measurements (Lean 4.37.1, `decide +kernel`)

A toy register machine with binary tries for locals and heap: 0.8 ms per step with fuel recursion and instance-based arithmetic, 0.5 ms in plain style with `Nat.beq`, `Nat.div`, `Nat.mod` and `match`, 0.14 ms written on recursors. A comparison of two 23-character `String`s: 1.1 ms. A map operation over 300 `Nat` keys: binary trie 0.28 ms, `Std.TreeMap` 0.9 ms; `Std.HashMap` does not reduce.

On main fa052a5, on one of three processors: `Check.Kernel` has 1,108 copies and takes 18 to 24 s and 1.9 GB; without V8's floating-point numbers on its list, it did not finish within 4.5 GB. The host of `Check.Tactic.ExploreTest` adds 31 copies, and its 90 theorems take 1.4 s. Of its 1.6 GB, 1.5 are what Lean's own library takes.

The machine of `lean/Ecma/Machine/` with the exact model, in loops of one instruction and one jump: 0.2 ms for a jump, 0.3 to 1.2 ms for the other instructions, 50 to 250 KB of kernel cache a step. A store that is never matched open makes a chain of projections that every read walks again, which is quadratic: a run in the kernel matches the configuration open every few steps.

## Notes on what is to come

- **A monitor is a part of the state.** The system that the search explores is then the product of the machine and the monitors, so `Check.sound` needs no change: `bad` asks the monitors. For `causedBy`, the monitor is a set of events, and the canonical form keeps for each waiting piece of work only which of them it descends from.
- **Why the bound for fingerprints is proved with seeds** (FR12). A fixed hash gives no probability: for some program two states collide, always. With a seed that is drawn after the program is known, the statement is a count: of all seeds, at most so many give a search that finishes and has missed a state. For a polynomial of degree *d* over a field with *q* elements two different states collide for at most *d* seeds, the number of roots of their difference.
- **Liveness needs a finite graph,** and the clock makes it infinite, so the difference between deadlines (Annex C) has to come first. A run that only moves the clock is no cycle worth reporting: `timersFire` asks that timers fire.
- **The two readings of a temporal property.** On a run that ends, `eventually(p)` means that `p` holds in one of its states, and `leadsTo` that nothing is owed at its end.
- **Partial order over a click.** Two tasks that both write to the DOM never commute, so this helps with timers, answers and workers that touch different things, and little with one page's handlers. Its worth has to be measured before its theorem is written.
- **What `equivalent` compares.** Two functions run from the same state each on a copy of it, so an observation includes the state that they leave, reachable from the arguments, the result and the globals, up to renaming.

## TLC's options, and what they are here

Gone through one by one for the audit (DEC-2), from the usage text that tla-ts documents.

| TLC, tla-ts | Here |
|---|---|
| `-simulate`, `-generate`, `-depth`, `-seed`, `-aril` | FR7's simulation with its seed; `runs` and `length` of Annex B |
| `-dfid` | FR7's depth-first search |
| `-workers`, `-shared` | FR11 |
| `-fp`, `-fpbits`, `-fpmem` | FR12: the seed instead of a list of polynomials |
| `-deadlock`, `-checkDeadlock` | FR15 |
| `-continue` | FR18's `--all` |
| `-coverage` | FR13 |
| `-lncheck` | FR9: a pass needs the whole graph, and a search that is cut can still report a violation |
| `-inv`, `-postCondition`, `-invlevel` | properties of the check file; an `invariant` that is false on purpose gives a trace to a state |
| `-difftrace`, `-tool`, `-github`, `-terse`, message codes | spec 041 FR10's reports |
| `-dumpTrace`, `-loadTrace`, `--trace` | the `*.choices` file, and FR17 |
| `-calls` | `calls` of Annex B |
| `-checkTypes`, `-strictThrows` | spec 041 FR8 |
| `-frame`, `-maxSetSize` | the bounds and domains that a run prints first (spec 041 FR7) |
| CONSTRAINT, ACTION_CONSTRAINT | bounds, and the scenario |
| SYMMETRY | FR6, with its proof; TLC trusts the user |
| VIEW | left out: a canonical form on the user's word, which nothing proves |
| `-checkpoint`, `-recover`, `-dump`, `-debugger`, trace exploration specs | left out for now: a search that was cut starts again, a run is looked at by replaying it, and nothing yet reads a whole graph |

## Needed from other lanes

- Machine: `Config`, `StepResult`, `step`, `run`, `Step`, `step_spec`, decidable equality and hashing of configurations (spec 011 FR12–FR14). For FR5 what the machine's fields refer to, and for FR6 what a step reads and writes.
- Host: a function that says of an effect what it is caused by among given events, over the canonical form's part of the ledger; the predicates of spec 014 FR13.
- Surface: the list of the properties and of the defaults of spec 041, as data that `every_property_has_a_check` and `every_bound_is_printed` read.

## Not there yet

FR5's garbage and renumbering, FR6 reductions, FR7 depth-first and random modes, FR9 liveness, FR11 parallel search, FR12 fingerprints (states are always exact), FR15 deadlocks, FR17 beyond replaying, FR18 beyond one property with `causedBy`, FR19. Of Annex B's bounds there are `choices`, `states` and `steps`; user events have counts, and everything else is what the scenario lists.

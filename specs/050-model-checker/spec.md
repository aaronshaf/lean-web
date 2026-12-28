**ID**: `050-model-checker` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: checker · **Builds on**: spec 001, spec 014, spec 041

# Model checker

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Explore the runs of a program in its scenario: every choice the scenario allows, within its bounds, checking every property on the way; stop at the first violation with the shortest trace, or finish and say what was covered. Over finite domains a finished search can become a theorem (FR10). The checker explores runs of the same machine that proofs talk about (spec 001 FR6); it is written in Lean and compiled.

## Terms

- **State**: a configuration of the machine (spec 011) at a point where the next step needs a choice (spec 014 FR3), in canonical form (FR5).
- **Fingerprint**: a hash of a canonical state.
- **Search**: breadth-first by default (shortest traces), depth-first with iterative deepening, or random simulation (FR7).

## Requirements

- **FR1 — Same machine.** The checker MUST explore runs of `Machine.Step` (or of a layer covered by its simulation theorem, spec 001 FR7), and every state it visits MUST be a configuration reachable by those runs from the scenario's start.
- **FR2 — Soundness of a pass.** `theorem Check.sound` MUST state: if a search finishes without a violation, then every run within the reported bounds (choices from the scenario's domains, depth, events) satisfies every checked safety property. A search cut by a bound MUST NOT report a finished pass (spec 041 FR9).
- **FR3 — Valid choices only.** The checker MUST generate, at each state, exactly the choices `Host.choose` accepts there within the scenario's bounds (spec 014 FR3), so it neither misses runs nor explores impossible ones; `theorem Check.choices_complete` states it.
- **FR4 — Shortest traces.** In breadth-first mode the trace reported for a safety violation MUST have the fewest choices among violating runs within the bounds.
- **FR5 — Canonical states.** Before fingerprinting, the checker MUST put states in canonical form: unreachable objects removed, object and timer identities renumbered in a fixed traversal order from the roots (spec 032 FR7), so states that differ only by allocation order are one state. `theorem Check.canonical_sound` MUST show that the properties the checker handles cannot tell a state from its canonical form.
- **FR6 — Reductions with proofs.** A reduction (partial-order reduction over tasks whose footprints, read and written locations and effects, do not overlap; symmetry over values the user declares interchangeable; starting all runs from a snapshot after the page or program has loaded) MUST land with its theorem that a property violated in the full search is violated in the reduced one (spec 002 FR3).
- **FR7 — Modes.** The checker MUST support breadth-first search, depth-first search with iterative deepening, and random simulation with a seed (for spaces too large to finish, reported as such: simulation never reports a finished pass).
- **FR8 — Traces replay.** Every reported trace MUST be its choice stream (spec 014 FR7), and the checker MUST replay it on L0 (with real libraries when L4 models were used, spec 033 FR3) before reporting it (spec 005 FR7).
- **FR9 — Liveness.** Temporal properties (`eventually`, `leadsTo`, spec 041 FR3) MUST be checked by finding fair cycles in the explored graph, with the fairness assumptions the check file names; a violation is reported as a lasso (a prefix and a cycle).
- **FR10 — Certificates.** When every domain of a scenario is complete (unions of literals, booleans, finite enumerations) and the search finishes, the checker MUST be able to emit a certificate (the set of canonical states, or an inductive invariant) and a Lean theorem that the kernel checks from it: `theorem Check.certificate_sound` (the prototype's `certOk_sound` generalized). Large certificates use representations the kernel can check in time (sorted arrays and binary search, or a decision diagram); `native_decide` is never used (spec 005 DEC-1).
- **FR11 — Parallel search.** The checker SHOULD run on several cores with a sharded fingerprint set; results MUST be the same as the single-threaded search (the same verdict; in breadth-first mode a trace of the same length).
- **FR12 — Fingerprint collisions.** A fingerprint collision can hide a state; the checker MUST use fingerprints of at least 128 bits and MUST report the probability bound of a missed state, as TLC does, or keep full canonical states when asked (`--exact`).
- **FR13 — Coverage and progress.** The checker MUST print the number of states, distinct states, depth, the queue, and at the end which actions, events and responses were never taken (a sign of a scenario that cannot reach what it should).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem Check.visits_reachable` (any system with choices), `theorem Check.Machine.machine_reachable` (the JavaScript machine as one) | proof |
| FR2 | `theorem Check.sound`, `theorem Check.cut_sound`, `theorem Check.Machine.machine_sound` (looking where runs pause misses nothing), `cut_is_not_a_pass`, `stuck_is_not_a_pass` | proof, unit |
| FR3 | `theorem Web.choices_complete` (a page); `TODO theorem Node.choices_complete` | proof |
| FR4 | `theorem Check.shortest`; `bfs_traces_shortest` (against brute-force enumeration on small models) | proof, unit |
| FR5 | `TODO theorem Check.canonical_sound` | proof |
| FR6 | `TODO theorem Check.por_sound`, `TODO reductions_same_verdict` (with and without each reduction on the examples) | proof, unit |
| FR7 | `TODO modes_agree_on_examples` | unit |
| FR8 | `theorem Check.trace_replays`; `TODO xtask counterexample-replay` | proof, integration |
| FR9 | `TODO liveness_examples` | unit |
| FR10 | `theorem Check.certificate_sound`, `theorem Check.Covered.of_follows`; `theorem Check.Examples.RaceTest.atomic_is_safe` and the other examples; `theorem Check.Tactic.ExploreTest.fewer_than_four_heads` (every run of a small program on the machine), `theorem copy_is_equal`, `copy_has_nothing_slow`, `copy_leaves_what_it_is_told` | proof, unit |
| FR11 | `TODO parallel_equals_sequential` | unit |
| FR12 | `TODO collision_bound_reported` | unit |
| FR13 | `coverage_report`, `counts_of_a_pass`, `queue_counts` | unit |

## Decision log

### DEC-1 — The checker is Lean code

Writing the checker in Lean lets its soundness be a theorem (FR2) and keeps it on the same definitions as proofs. The December 2026 prototype's breadth-first checker, compiled by Lean, reproduced tla-ts's state counts and explored 960,800 states in 2.44 s against tla-ts's 20.35 s on the same machine, on one model, which suggests speed will come from the semantics' layers rather than from the search loop. Accepted by vjeux, Dec 28 2026.

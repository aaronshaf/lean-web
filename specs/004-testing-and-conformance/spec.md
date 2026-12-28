**ID**: `004-testing-and-conformance` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: conformance · **Builds on**: spec 001, spec 002, spec 003

# Testing and conformance

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The proofs are checked by Lean's kernel; what they are *about* is the semantics, and nothing checks that the semantics matches JavaScript, the browser and Node except testing. This spec is that testing: the official conformance suites, differential runs against real engines, the gates that decide what lands, and the scoreboard that says where the project stands.

## Terms

- **Suite**: an upstream test collection run by `cargo xtask conformance` (test262, WPT, Node's tests, TypeScript's emit baselines, React's tests, the npm corpus).
- **Status** of one test: `pass`, `fail` (a wrong answer: the test ran and its assertion or expected outcome did not hold), `timeout`, `crash` (the runner or the semantics stopped abnormally), `skip(reason)` (not run, with a reason from the suite's skip list).
- **Expectations file**: per suite, the committed list of tests that are not `pass`, each with its status and reason. A run is green when its results equal the expectations except for tests that newly pass.
- **Differential run**: the same generated program run on the semantics and on real engines, observations compared (spec 001 FR3).
- **Landing check, cycle, release check**: the three cadences of FR10.

## Requirements

- **FR1 — test262.** `cargo xtask conformance test262` MUST run test262 at the pinned commit as its `INTERPRETING.md` says: strict and non-strict runs per the `flags`, modules, async tests through `$DONE`, negative tests matched on phase and error type, `includes`, and the `$262` host API (`createRealm`, `evalScript`, `detachArrayBuffer`, `gc`, `agent`) provided by the minimal test host (spec 014 FR9). Every directory MUST be run except those the skip list names with a reason (ECMA-402 `intl402/` until spec 001 FR10 moves it; features not in the pinned ECMA-262).
- **FR2 — WPT.** `cargo xtask conformance wpt` MUST run the testharness.js tests of the directories spec 020 puts in scope, inside the web environment, with `testharness.js` and `testharnessreport.js` provided as the suite ships them. Tests that need the WPT server MUST get their responses from a recorded server model replayed as choices (spec 014 FR3), not from a live server. Reftests, manual tests and visual tests are out of scope.
- **FR3 — Node's tests.** `cargo xtask conformance node` MUST run the files of Node's `test/parallel`, `test/es-module` and `test/sequential` that spec 021 puts in scope, inside the Node environment, with Node's `test/common` helpers loaded as Node loads them; I/O goes through the environment's file system and network models (spec 021 FR6, FR7).
- **FR4 — Zero wrong answers.** A `fail` or `crash` that is not in the expectations file MUST fail the run. A `timeout` MUST be reported in its own count and MUST NOT be counted as a pass or as a fail. A release MUST have no `fail` and no `crash` in test262, and none outside the expectations file in the other suites.
- **FR5 — Expectations only shrink.** Expectations files MUST be committed; a commit that adds an entry MUST say why in its message and name the spec requirement or DIFFERENCES.md entry that explains it. A test that starts passing MUST be removed from the file in the same commit.
- **FR6 — Differential testing against real engines.** `cargo xtask differential <target>` MUST generate programs and compare observations between the semantics and real engines at pinned versions: Node (V8) for language and Node programs; Chromium and Firefox, headless, for DOM programs. Generators:
  1. JavaScript programs from the grammar, guided by which spec steps they reach (spec 010 FR8), printing values and effects;
  2. DOM programs: sequences of DOM API calls, event dispatches, timers, microtasks and fetches against a recorded server, logging DOM serializations and event order;
  3. Node programs: module graphs (CommonJS and ES modules), timers, `process.nextTick`, file system calls against a scripted file system.
  When all real engines agree and the semantics differs, it is a bug in the semantics until shown otherwise. When engines disagree, the spec decides and the case is recorded in `docs/engine-disagreements.md`.
- **FR7 — Implementation-defined behavior in comparisons.** Comparisons MUST hold the profile's choices fixed (spec 012 FR8): the `v8` profile when comparing with Node or Chromium, the `spidermonkey` profile with Firefox. Error message text and `Error.prototype.stack` MUST NOT be compared unless the profile pins them.
- **FR8 — Layers agree.** Every suite MUST also run on the fastest enabled stack of layers (spec 001 FR7), and its results MUST equal those on L0 test by test. This is the positive control for the simulation theorems and catches a theorem that is true but about the wrong thing.
- **FR9 — Proofs are checked twice.** `lake build` checks every proof; `cargo xtask replay` MUST also replay every module with Lean's `leanchecker` (spec 005 FR3), and `cargo xtask axioms` MUST list the axioms of every theorem (spec 005 FR2).
- **FR10 — Three cadences.**
  1. **Landing check** (`full-check --landing`): what a change's files can affect, chosen by a committed map from paths to suites and slices, plus `spec-check`, `deps`, `axioms` of touched modules and the touched modules' proofs; under five minutes of wall time in total (spec 002 FR10).
  2. **Cycle** (`full-check --cycle`): every suite on `main` all the time, on L0 and on the fastest stack, both Lean toolchains, `replay` of every module; a red result names the first bad commit by bisection, and that commit is reverted at once.
  3. **Release check** (`full-check --release`): the cycle's results on the exact release commit, plus the differential targets for a fixed budget, plus the benchmarks of FR12.
- **FR11 — Our own tests.** Every requirement in every spec MUST end up with at least one test, in `tests/<spec>/` or as a Lean theorem or `#guard`, citing the requirement in its doc comment. A bug fix MUST add a test that fails without the fix (spec 002 FR7).
- **FR12 — Honest benchmarks.** `cargo xtask bench` MUST report end-to-end wall time and peak memory for a fixed list of scenarios (test262 in full; a React app loading and handling a click; a model check of the race examples; a model check of a React component with its scenario; a proof of the north-star property), on L0 and on the fastest stack, from the published release, with no extra flags, showing the cases that got slower.
- **FR13 — Mutation testing of the semantics.** Each release MUST run a mutation campaign: single-step mutations of the transcription (spec 010) and of environment algorithms (spec 020, 021), each run against a fixed slice of the suites; the share of mutations no test catches is reported, and every surviving mutation in a spec area is a missing test to add.
- **FR14 — The scoreboard.** `cargo xtask conformance --report` MUST produce per suite: counts per status, the change since the last release, and the slowest tests. `README.md` quotes only numbers from a published release.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask conformance test262`; `TODO test262_runner_handles_flags` unit tests (strict, module, async, negative, raw) | conformance, unit |
| FR2 | `TODO xtask conformance wpt`; `TODO wpt_server_model_replays` | conformance, unit |
| FR3 | `TODO xtask conformance node` | conformance |
| FR4 | `TODO runner_fails_on_unexpected_fail`, `TODO runner_counts_timeouts_apart` | unit |
| FR5 | `TODO xtask pre-push` (an added expectation needs a reason line) | integration |
| FR6 | `TODO xtask differential node`, `TODO xtask differential chromium`, `TODO xtask differential firefox` | differential |
| FR7 | `TODO differential_uses_profile` | unit |
| FR8 | `TODO xtask conformance --layers fastest --compare L0` | conformance |
| FR9 | `TODO xtask replay`, `TODO xtask axioms` | proof |
| FR10 | `TODO xtask full-check --landing` (prints wall time; fails past 5 minutes), `TODO xtask full-check --cycle`, `TODO xtask full-check --release` | integration |
| FR11 | `TODO xtask spec-check --coverage` (every requirement of an Active spec has a resolving entry) | integration |
| FR12 | `TODO xtask bench` | integration |
| FR13 | `TODO xtask mutate` | integration |
| FR14 | `TODO xtask conformance --report` | integration |

## Decision log

### DEC-1 — Browsers and Node are the oracles, not other models *(proposed)*

Differential testing compares with real engines (V8 through Node and Chromium, SpiderMonkey through Firefox), not with jsdom or another model: other models have their own bugs, and the semantics must match what users run. Proposed Dec 28 2026.

### DEC-2 — Recorded servers instead of live networks *(proposed)*

Tests that need a server (WPT's `wptserve` handlers, Node's HTTP tests) get their responses from recorded models replayed as choices. Live servers would make runs depend on the network and the clock, which breaks replay (spec 001 FR2). Proposed Dec 28 2026.

## Open questions

- **OQ1 — Safari.** WebKit has no headless build on Linux in the pinned set; add a macOS differential target later?
- **OQ2 — The npm corpus.** Which packages, at which commits, and run with which test runners (spec 021 FR11)?

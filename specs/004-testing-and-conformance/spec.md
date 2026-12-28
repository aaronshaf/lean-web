**ID**: `004-testing-and-conformance` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: conformance · **Builds on**: spec 001, spec 002, spec 003

# Testing and conformance

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The proofs are checked by Lean's kernel; what they are *about* is the semantics, and nothing checks that the semantics matches JavaScript, the browser and Node except testing. This spec is that testing: the official conformance suites, differential runs against real engines, the gates that decide what lands, and the scoreboard that says where the project stands.

## Terms

- **Suite**: an upstream test collection run by `cargo xtask conformance` (test262, WPT, Node's tests, TypeScript's emit baselines, React's tests, the npm corpus).
- **Status** of one test: `pass`, `fail` (a wrong answer: the test ran and its assertion or expected outcome did not hold), `timeout`, `crash` (the runner or the semantics stopped abnormally), `skip(reason)` (not run, with a reason from the suite's skip list, or `unsupported: <what>` when the test needs something the semantics does not implement yet: FR17).
- **Expectations file**: per suite, the committed list of tests that are not `pass`, each with its status and reason. A run is green when its results equal the expectations except for tests that newly pass.
- **Differential run**: the same generated program run on the semantics and on real engines, observations compared (spec 001 FR3).
- **Landing check, cycle, release check**: the three cadences of FR10.

## Requirements

- **FR1 — test262.** `cargo xtask conformance test262` MUST run test262 at the version set's commit (FR16) as its `INTERPRETING.md` says: strict and non-strict runs per the `flags`, modules, async tests through `$DONE`, negative tests matched on phase and error type, `includes`, and the `$262` host API (`createRealm`, `evalScript`, `detachArrayBuffer`, `gc`, `agent`) provided by the minimal test host (spec 014 FR9). Every directory MUST be run except those the skip list names with a reason (ECMA-402 `intl402/` until spec 001 FR10 moves it; features not in the version set's edition, by test262's `features` metadata).
- **FR2 — WPT.** `cargo xtask conformance wpt` MUST run the testharness.js tests of the directories spec 020 puts in scope, inside the web environment, with `testharness.js` and `testharnessreport.js` provided as the suite ships them. Tests that need the WPT server MUST get their responses from a recorded server model replayed as choices (spec 014 FR3), not from a live server. Reftests, manual tests and visual tests are out of scope.
- **FR3 — Node's tests.** `cargo xtask conformance node` MUST run the files of Node's `test/parallel`, `test/es-module` and `test/sequential` that spec 021 puts in scope, inside the Node environment, with Node's `test/common` helpers loaded as Node loads them; I/O goes through the environment's file system and network models (spec 021 FR6, FR7).
- **FR4 — Zero wrong answers.** A `fail` or `crash` that is not in the expectations file MUST fail the run. A `timeout` MUST be reported in its own count and MUST NOT be counted as a pass or as a fail. A run that stops at a limit of the machine (spec 011 FR8) is a `timeout` with the limit's name. A release MUST have no `fail` and no `crash` in test262, and none outside the expectations file in the other suites.
- **FR5 — Expectations only shrink.** Expectations files MUST be committed, one per suite and version set (`tests/expectations/<suite>/<version-set>.txt`); a commit that adds runs to one MUST say why in its message and name the spec requirement or DIFFERENCES.md entry that explains it. The runs are listed under what they say, so that reasons can be counted. A run that starts passing MUST be removed from the file: in the same commit where a landing runs it, and otherwise in the next update after a cycle, which lists such runs.
- **FR6 — Differential testing against real engines.** `cargo xtask differential <target>` MUST generate programs and compare observations between the semantics and real engines at the version set's versions: Node (V8) for language and Node programs; Chromium and Firefox, headless, for DOM programs; WebKit (Playwright's Linux build) for DOM programs from phase 2 of spec 020 (DEC-3). Generators:
  1. JavaScript programs from the grammar, guided by which spec steps they reach (spec 010 FR8), printing values and effects;
  2. DOM programs: sequences of DOM API calls, event dispatches, timers, microtasks and fetches against a recorded server, logging DOM serializations and event order;
  3. Node programs: module graphs (CommonJS and ES modules), timers, `process.nextTick`, file system calls against a scripted file system.
  When all real engines agree and the semantics differs, it is a bug in the semantics until shown otherwise. When engines disagree, the spec decides and the case is recorded in `docs/engine-disagreements.md`.
- **FR7 — Implementation-defined behavior in comparisons.** Comparisons MUST hold the profile's choices fixed (spec 012 FR8): the `v8` profile when comparing with Node or Chromium, the `spidermonkey` profile with Firefox, the `javascriptcore` profile with WebKit. Error message text and `Error.prototype.stack` MUST NOT be compared unless the profile pins them.
- **FR8 — Layers agree.** Every suite MUST also run on the fastest enabled stack of layers (spec 001 FR7), and its results MUST equal those on L0 test by test. This is the positive control for the simulation theorems and catches a theorem that is true but about the wrong thing.
- **FR9 — Proofs are checked twice.** `lake build` checks every proof; `cargo xtask replay` MUST also replay every module with Lean's `leanchecker` (spec 005 FR3), and `cargo xtask axioms` MUST list the axioms of every theorem (spec 005 FR2).
- **FR10 — Three cadences.** There MUST be three checks of the whole project, each one command:
  1. **Landing check** (`full-check --landing`): what a change's files can affect, chosen by a committed map from paths to suites and slices, plus `spec-check`, `deps`, `axioms` of touched modules and the touched modules' proofs; under five minutes of wall time in total (spec 002 FR10).
  2. **Cycle** (`full-check --cycle`): every suite on `main` all the time with the `latest` version set, and once a day with every other listed version set, on L0 and on the fastest stack, both Lean toolchains, `replay` of every module; a red result names the first bad commit by bisection, and that commit is reverted at once.
  3. **Release check** (`full-check --release`): the cycle's results on the exact release commit for every listed version set, plus the differential targets for a fixed budget, plus the benchmarks of FR12.

  How far a run goes in a landing and in the cycle is data with its reason, in `tests/expectations/<suite>/budgets.toml`. The expectations are written with the cycle's budget. A run that passes there with more steps than a landing waits for is listed as `long`; a landing leaves it to the cycle. A run that does not end there either is listed as `timeout`, and only an update that names it or its directory runs it again. Whoever leaves runs out says how many. The release check (item 3) MUST run every listed `timeout` again, so that none stays unrun across a release.
- **FR11 — Our own tests.** Every requirement in every spec MUST end up with at least one test, in `tests/<spec>/` or as a Lean theorem or `#guard`, citing the requirement in its doc comment. A bug fix MUST add a test that fails without the fix (spec 002 FR7).
- **FR12 — Honest benchmarks.** `cargo xtask bench` MUST report end-to-end wall time and peak memory for a fixed list of scenarios (test262 in full; a React app loading and handling a click; a model check of the race examples; a model check of a React component with its scenario; a proof of the north-star property), on L0 and on the fastest stack, from the published release, with no extra flags, showing the cases that got slower.
- **FR13 — Mutation testing of the semantics.** Each release MUST run a mutation campaign: single-step mutations of the transcription (spec 010) and of environment algorithms (spec 020, 021), each run against a fixed slice of the suites; the share of mutations no test catches is reported, and every surviving mutation in a spec area is a missing test to add.
- **FR14 — The scoreboard.** `cargo xtask conformance --report` MUST produce per suite: counts per status and per reason, the change since the last release, and the slowest tests. `README.md` quotes only numbers from a published release.
- **FR15 — Suites per version.** Every suite MUST run against the versions its version set names: test262 against the edition, WPT against the standards' versions, Node's tests from the Node release, React's tests from the React release, TypeScript's baselines from the TypeScript release; the scoreboard (FR14) MUST report per version set.
- **FR16 — Suites without releases.** test262 and WPT have no releases: a version set pins each to the newest commit on the day it is made. Tests of features outside the version set's edition or standards' versions MUST be skipped through the suite's own metadata where it has it (test262's `features`), and otherwise listed in the expectations file with the reason `after <version>`.
- **FR17 — Unsupported is never an answer.** When a run reaches a construct, algorithm or host operation the semantics does not implement yet, the runner MUST stop with the completion `unsupported` and say what is missing; the suite runner MUST report the test as `skip(unsupported: <what>)`, never as a pass or a fail, and list it in the expectations file. A construct outside what the parser implements MUST NOT come out as a syntax error, so that a negative test can never pass for the wrong reason. A step that has no meaning, because the transcription and the machine disagree about a type or a name, is a mistake and not something missing: the runner names the error `stuck`, and the run is a `crash`.
- **FR18 — The runner contract (DEC-5).** The Lean runner `lean-web-run` (spec 015's lane) and the suite runners (this spec's lane) MUST talk through this protocol only:
  - `lean-web-run --host <host> [--profile <name>] --batch` reads one JSON request per line on standard input and writes one JSON answer per line, in order, flushed after each, until the end of its input. `lean-web-run --host <host> [--profile <name>] [--strict | --module] [--prelude <file>]... [--steps <n>] [--cannot-block] [--parse] <test file>` answers one request the same way. `--profile` names the profile whose answers a run gives where the standard leaves the choice to engines (spec 012 FR8); without it, that is `test262` (spec 002 FR1).
  - A request: `{"test": "<path>", "mode": "strict" | "non-strict" | "module", "preludes": ["<path>", ...], "steps": <budget>}`. The step budget makes `out-of-steps` the same on every machine; a wall-clock limit stays behind it in the suite runner. With `"canBlock": false`, or `--cannot-block`, the agent that runs the test is one that cannot block ([[CanBlock]], §9.6), as test262's flag `CanBlockIsFalse` asks. With `"parse": true` the runner only says whether the test is a program, `normal`, `parse-error` or `early-error`, and runs nothing, the preludes included (spec 015 FR7).
  - An answer: `{"completion": "normal" | "throw" | "parse-error" | "early-error" | "resolution-error" | "out-of-steps" | "limit" | "assert-failed" | "unsupported", "in": null | "<path>", "error": {"name": ..., "message": ...} | null, "printed": [...], "async": "done" | "failed" | null, "steps": <number>}`. `in` names the prelude the completion comes from (null for the test itself), so a failure in a harness file is a `crash`, never the error a negative test expects. `steps` is the steps the run took.
  - Strings in `error` and `printed` are UTF-8 with each lone surrogate written as U+FFFD, as engines write them to standard output; the observation itself keeps code units (spec 014 FR8).
  - The configuration after setting up the realm and running the preludes MAY be computed once per list of preludes and reused for every request that names the same list: it is the same immutable value, so results do not change.
  - The suites of the sub-projects (spec 060 FR3) have programs of their own, which answer the same way, line by line, in terms that each suite and its program agree on. Two answers mean the same everywhere: `{"unsupported": "<what>"}` is a `skip` (FR17), and `{"limit": "<which>"}` a `timeout` (FR4).

- **FR19 — Browsers checked against the semantics (spec 001 FR13).** `cargo xtask check-browser <chromium | firefox | webkit>` MUST drive the pinned browser (spec 003 FR7) through WebDriver BiDi on generated pages (FR6) and on the suites' pages, collect its observations at every level the semantics has (the DOM and the order of events, effects and the bytes of each connection, computed style and geometry, frames, audio samples, GPU readbacks, decoded images and video frames, the accessibility tree), and check each against what the semantics allows under that browser's profile. A difference MUST be reduced to a small case and classified: a bug of the browser, a bug of the semantics, or a profile parameter to set. Reporting a browser bug to its vendor needs vjeux's word for that report (spec 002 FR8).
## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask conformance test262`; `test262_runner_handles_flags` (strict, module, async, raw), `some_agents_cannot_block`, `raw_modules_are_modules`, `errors_are_matched_on_phase_and_type`, `async_tests_must_say_they_are_done`, `metadata_is_read`, `unknown_metadata_is_an_error`, `every_directory_runs_or_is_on_the_skip_list` | conformance, unit |
| FR2 | `TODO xtask conformance wpt`; `TODO wpt_server_model_replays` | conformance, unit |
| FR3 | `TODO xtask conformance node` | conformance |
| FR4 | `runner_fails_on_unexpected_fail`, `runner_counts_timeouts_apart`, `abnormal_ends_are_not_answers`, `broken_runners_are_replaced` | unit |
| FR5 | `xtask pre-push` (an added expectation needs a reason line); `added_expectations_are_explained`, `added_runs_are_counted`, `expectations_round_trip`, `updates_replace_the_slices_that_ran`, `stale_expectations_are_found`, `updated_expectations_are_met`, `explanations_are_of_one_way_to_go_wrong`, `explanations_of_expectations_exist` | integration, unit |
| FR6 | `xtask differential node --numbers` (spec 012 FR10), `xtask differential node`, `spidermonkey` and `javascriptcore` (programs that a grammar writes; the cycle tries new ones in Node), `programs_depend_on_the_seed_only`, `a_wrong_grammar_is_refused`, `answers_are_compared`, `engines_are_told_apart`, `differences_are_made_small`, `TODO xtask differential chromium`, `TODO xtask differential firefox` | differential |
| FR7 | `answers_are_compared` (no message is compared), `differential_uses_profile` | unit |
| FR8 | `TODO xtask conformance --layers fastest --compare L0` | conformance |
| FR9 | `xtask replay`, `xtask axioms` | proof |
| FR10 | `xtask full-check --landing` (prints wall time; fails past 5 minutes), `landing_plan_follows_the_map`, `landing_map_covers_the_repository`, `budgets_have_reasons`, `the_committed_budgets_are_read`, `long_runs_have_to_pass`, `a_landing_leaves_long_runs_to_the_cycle`, `a_change_to_a_check_runs_it`, `a_change_to_a_generator_builds_its_lean`, `a_change_to_the_semantics_runs_test262`; `xtask full-check --cycle`, `the_cycle_has_every_check`, `the_first_bad_commit_is_found`, `probes_share_the_builds`, `what_no_commit_broke_is_told_apart`, `commits_that_cannot_be_tried_are_said`, `probes_are_command_lines`, `commits_are_judged_by_how_the_probe_ended`, `a_commit_is_tried_with_its_own_cargo`, `lent_inputs_stay_as_they_are`, `absent_slices_are_left_out_when_asked`; `TODO xtask full-check --release` | integration, unit |
| FR11 | `xtask spec-check --coverage` (every requirement of an Active spec has a resolving entry) | integration |
| FR12 | `TODO xtask bench` | integration |
| FR13 | `TODO xtask mutate` | integration |
| FR14 | `xtask conformance --report`; `scoreboard_counts_and_compares`, `reasons_are_counted`, `the_scoreboard_needs_the_whole_suite`, `another_runner_has_its_own_log` | integration, unit |
| FR15 | `xtask versions --check` (runs the suites with every listed set, each with its own expectations) | conformance |
| FR16 | `test262_features_skipped_by_edition`, `skip_list_names_known_features`, `explanations_of_expectations_exist`; `review: reasons in expectations files` | unit, review |
| FR17 | `unsupported_is_skip_not_pass` (a negative test whose construct is unsupported is reported as skip), `a_stuck_run_is_a_crash` | unit |
| FR18 | `runner_protocol_fields`, `one_runner_answers_many_requests`, `answers_are_not_shifted`, `harness_errors_are_crashes`; `runner_protocol_cases`; `theorem profile_cases`, `theorem request_cases`; `xtask conformance test262` (it first asks the runner small programs with known answers, in the batch and one-shot forms, twice, with failing preludes among them, and runs nothing if one is wrong) | unit, integration |
| FR19 | `TODO xtask check-browser chromium`, `TODO xtask check-browser firefox`, `TODO xtask check-browser webkit` | differential |

## Decision log

### DEC-1 — Browsers and Node are the oracles, not other models

Differential testing compares with real engines (V8 through Node and Chromium, SpiderMonkey through Firefox), not with jsdom or another model: other models have their own bugs, and the semantics must match what users run. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Recorded servers instead of live networks

Tests that need a server (WPT's `wptserve` handlers, Node's HTTP tests) get their responses from recorded models replayed as choices. Live servers would make runs depend on the network and the clock, which breaks replay (spec 001 FR2). Accepted by vjeux, Dec 28 2026.

### DEC-3 — WebKit through Playwright's Linux build

Safari's engine is tested through the WebKit build that Playwright publishes for Linux, as a third differential target from phase 2 of spec 020, so every engine family is covered without a macOS machine. Coordinator's decision, Dec 28 2026.

### DEC-4 — The npm corpus

The corpus is the most depended-upon packages on npm that ship a test suite runnable under Node, at their latest published versions, picked by `cargo xtask corpus --pick` and listed in `external.toml` (spec 021 FR13). Coordinator's decision, Dec 28 2026.

### DEC-5 — One process for many runs

Setting up the realm and running test262's harness files for each of thousands of runs, on L0, would alone break the five-minute landing limit. In Lean the configuration after set-up is an immutable value, so one process computes it once per list of preludes and starts every test from it, with nothing to prove. A step budget per request keeps results independent of machine speed, and naming the file a completion comes from keeps a harness failure from passing a negative test. Proposed by the tooling agent; coordinator's decision, Dec 28 2026.

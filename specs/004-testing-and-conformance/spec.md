**ID**: `004-testing-and-conformance` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: conformance · **Builds on**: spec 001, spec 002, spec 003

# Testing and conformance

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The proofs are checked by Lean's kernel; what they are *about* is the semantics, and nothing checks that the semantics matches JavaScript, the browser and Node except testing. This spec is that testing: the official conformance suites, differential runs against real engines, the gates that decide what lands, and the scoreboard that says where the project stands.

## Terms

- **Suite**: a collection of tests that others publish, run by `cargo xtask conformance`. Annex B lists them. Those of the main project have a name of one word (`test262`), those of a sub-project the name of its folder before it (`crypto/cavp`, spec 060).
- **Run**: a test executed in one way, which is what a status is about: a file of test262 in strict mode, a file of WPT in a worker with one variant, a case of a file of vectors.
- **Slice**: the runs of a directory, of a file, or of the beginning of a case's name.
- **Status** of a run: `pass`; `fail`, a wrong answer: the test ran, and its assertion or expected outcome did not hold; `crash`: the runner or the semantics stopped abnormally; `timeout`: the run was stopped at its budget or at a limit of the machine (FR4), so nobody knows; `skip(reason)`: not run, with a reason from the suite's skip list, or `unsupported: <what>` when it needs something that the semantics does not implement yet (FR17).
- **Budget**: the most steps, seconds and megabytes that a run may take on an occasion: a landing, a cycle or a release.
- **Long**: said of a run that passes, but takes more steps than a landing waits for.
- **Expectations file**: per suite and version set, the committed list of the runs that are not `pass`, or are long, each under what it says. A suite is green when nothing goes otherwise than the file says, except that a run may pass now.
- **Comparison**, or differential run: the same input, which nobody wrote, given to the semantics and to something real, and what the two do compared (spec 001 FR3).
- **Find**: an input on which a comparison shows a difference that nobody has explained yet.
- **Landing check, cycle, release check**: the three cadences of FR10.

## Requirements

- **FR1 — test262.** `cargo xtask conformance test262` MUST run test262 at the version set's commit (FR16) as its `INTERPRETING.md` says:
  - every directory of `test/` (`annexB`, `built-ins`, `harness`, `intl402`, `language`, `staging`) except those that the skip list names with a reason (ECMA-402's until spec 001 FR10 moves it), and no test of a feature that the version set's edition does not have, by test262's `features` metadata (FR16). Files named `_FIXTURE` belong to tests and are none;
  - the harness: `assert.js`, `sta.js`, `doneprintHandle.js` for asynchronous tests, and what `includes` names, each a script of its own before the test. Before a `raw` test nothing runs;
  - the flags: a run in sloppy and one in strict code unless `onlyStrict`, `noStrict`, `module` or `raw` says otherwise; `async` tests end through `$DONE`; `CanBlockIsFalse` asks for an agent that cannot block; `CanBlockIsTrue`, `generated` and `non-deterministic` change nothing. A flag or a key of the metadata that the runner does not know is an error, never a guess;
  - `negative` tests pass only with an error of the phase (`parse`, `resolution`, `runtime`) and the constructor that they name;
  - the `$262` API (`createRealm`, `evalScript`, `detachArrayBuffer`, `gc`, `global`, `IsHTMLDDA`, `AbstractModuleSource`, and `agent` with `start`, `broadcast`, `getReport`, `sleep` and `monotonicNow`, and inside an agent `receiveBroadcast`, `report`, `sleep`, `leaving` and `monotonicNow`) comes from the minimal test host (spec 014 FR9).

  It runs with the `test262` profile (spec 002 FR1). In a cycle it MUST also run with each engine's profile and in the engine itself, by the same rules: `--profile <name>` holds the profile's runs to the engine's, run by run. A run that ends otherwise than the engine's is listed in the profile's own expectations (Annex A), and these only shrink as the others do (FR5).
- **FR2 — WPT.** `cargo xtask conformance wpt` MUST run, inside the web environment, the tests of the directories that the specs name as `suite wpt/<directory>`. Every directory at the pinned commit MUST be named by a spec or be on the skip list with its reason, and the runner refuses one that is neither. By the kind of a test, which its name and its metadata say:
  1. **testharness tests** (markup, which is `.html`, `.htm`, `.xhtml`, `.xht`, `.xml` and `.svg`, and `.any.js`, `.window.js`, `.worker.js` and `.extension.js`, whose documents the suite's server makes; the last are about what browser extensions can call, and are on the skip list until a spec has that): with `testharness.js` and `testharnessreport.js` as the suite ships them. A run is a file in one scope and one variant: an `.any.js` runs in every scope that its `// META: global=` names (a window and a dedicated worker without one), and each `// META: variant=`, or `<meta name=variant>`, is a run of its own. Each subtest has a status of its own; the expectations list a subtest behind the run (Annex A), and a run whose harness ends with an error or a timeout says so apart from its subtests. `// META: script=` and `timeout=long` hold as the suite says, the latter by a larger budget.
  2. **Reference tests** (`<link rel=match>` and `rel=mismatch>`) run once frames are drawn (specs 022 and 023; M12 and M18): the frame that the semantics draws of the test against the frame that it draws of the reference, under the same profile. They compare exactly under a profile that rasterizes in software, and within the `fuzzy` range of the test's metadata, or the profile's tolerance where that is larger, otherwise. When several references are named, the suite's rules say which have to match.
  3. **Crash tests** (`-crash.html`, and what is in a `crashtests/` directory) pass when the run ends, with whatever result.
  4. **Print reference tests** (`-print.html`, and what is in a `print/` directory) run once spec 022 lays out pages, and until then are on the skip list with that reason.
  5. **Manual tests** (`-manual`), **visual tests** (`-visual`), the tests of WebDriver itself and of what browsers tell assistive technology (`.py`, in `webdriver/` and `aamtests/`), those of WPT's own tools, and its copy of test262 (`third_party/test262/`, which FR1 runs from its source) are not run, and are counted as such.

  `testdriver.js` MUST work: its clicks, keys, pointer actions, permissions and virtual devices become events and choices of the harness (spec 041), as a user's would be. What a test loads MUST come from a server model replayed as choices (spec 014 FR3), never from a live server: files as they are; `.headers`, `.sub` and `?pipe=` as the suite's documentation defines them, with the hosts, the ports and the certificates of WPT's default configuration; and for a Python handler its recorded answers. `cargo xtask conformance wpt --record` runs the suite's own server, asks it what the runs asked for, and writes request and answer into `tests/wpt-server/<version>/`, one file for each handler. A handler whose answer depends on earlier requests has a model instead, beside the recordings, whose answers are compared with the server's when it is recorded. A request that has neither ends the run as `unsupported: <handler>`.
- **FR3 — Node's tests.** `cargo xtask conformance node` MUST run the files that spec 021 puts in scope, of `test/parallel`, `test/es-module`, `test/sequential` and the other directories that it names, inside the Node environment, and every directory and every group of `test/parallel` MUST be named there or be on the skip list with its reason. A file runs as Node's own runner runs it:
  - as the main module, with the helpers of `test/common` loaded as Node loads them, `NODE_TEST_DIR` and the port of its slot set, and the arguments of its `// Flags:` line. With `--expose-internals` it can ask for `internal/…` modules: such a file runs when the environment has what it asks for, and otherwise ends as `unsupported: <module>`;
  - I/O goes through the environment's file system, network and process models (spec 021 FR6, FR7), a child process included, which is another run of the environment with its own configuration;
  - it passes when it ends with the exit code 0, or with the code or signal that it says it expects, and with every `common.mustCall` satisfied; a file with an `.out` or a snapshot beside it passes when what it printed matches that, with the wildcards that `test/common/assertSnapshot.js` replaces;
  - what the `.status` files of the directories say of Node itself (`SKIP`, `FLAKY`) is read, and a run that they skip on Linux is skipped here with that reason. A flaky test of theirs is no excuse here, for a run of ours is the same every time (FR24).
- **FR4 — Zero wrong answers.** A `fail` or `crash` that is not in the expectations file MUST fail the run. A `timeout` MUST be reported in its own count and MUST NOT be counted as a pass or as a fail. A run that stops at a limit of the machine (spec 011 FR8) is a `timeout` with the limit's name; running out of memory is a `crash`. A release MUST have no `fail` and no `crash` in test262, and none outside the expectations file in the other suites, and its notes MUST say for each suite how many runs are timeouts and how many are skipped, with the reasons.
- **FR5 — Expectations only shrink.** Expectations files MUST be committed, one per suite and version set (`tests/expectations/<suite>/<version-set>.txt`); a commit that adds runs to one MUST say why in its message and name the spec requirement or DIFFERENCES.md entry that explains it. The runs are listed under what they say, so that reasons can be counted (Annex A). Only a run with the cycle's budget writes one (`--update`); when two landings have changed the same file, the second writes it again for the slices of both, and nobody puts it together by hand. A run that starts passing MUST be removed from the file: in the same commit where a landing runs it, and otherwise in the next update after a cycle, which lists such runs. A run that says something else than its line does not count as expected when the line has an explanation, for an explanation is of one way to go wrong.
- **FR6 — Differential testing against real engines.** `cargo xtask differential <target>` MUST write inputs that nobody wrote, give them to the semantics and to the target at the version set's version, and compare what the two do. Annex C lists the comparisons: what each writes, what it compares, and with what. The main project's targets are engines and browsers: Node (V8) for language and Node programs, the shells of SpiderMonkey and JavaScriptCore for language programs, and Chromium, Firefox and, from phase 2 of spec 020, WebKit (Playwright's Linux build, DEC-3), headless, for DOM programs. An option says which part is compared where it is not whole programs (`--parse`). A sub-project's comparison is called as its suites are, `<sub-project>/<target>` (`compression/node`, `raster/chromium`), and is a program of its crate (spec 060 FR3). For all of them:
  1. **Inputs** come from a grammar or a generator that is data or code of the project, and depend on the seed alone, so that a seed brings an input back. Programs of the language are written from a grammar in which every program ends, and print values and effects; those that are only parsed come from test262's files, from the same with tokens changed, and from the transcribed grammar. DOM programs are sequences of DOM API calls, event dispatches, timers, microtasks and fetches against a recorded server; Node programs are module graphs of CommonJS and ES modules, timers, `process.nextTick` and file system calls against a scripted file system.
  2. **Coverage.** The generators MUST be guided by which steps of the standards the inputs so far have reached (spec 010 FR8): the share of steps that a search has reached is printed with its result, and a way to write something that has reached nothing new for long is taken less often.
  3. **What counts as the same** is said for each comparison in Annex C: the values that are printed, the order of effects, how the input ended and the name of what it threw; never the text of an error's message or `stack` unless the profile pins them (FR7).
  4. **A difference** MUST be made as small as it gets while it stays the same difference, and shown with what every other target does there. When all real engines agree and the semantics differs, it is a mistake of the semantics until shown otherwise. When engines disagree, the standard decides for the `test262` profile and each engine for its own (spec 002 FR1), and the case becomes a case of `tests/profiles/` with a line in `docs/disagreements.md` (FR20, FR26).
  5. **A find** MUST be explained within a week of the day it is found: as a mistake, which gets a fix and a test; as a disagreement, as above; or by a program that says `// open since: <date>` when nobody knows yet. A difference that a kept program shows already is counted by that program's name and is no find.
  6. **In the cycle** every comparison looks for something new for a fixed time (Annex D). What it finds is listed, and does not make the cycle red, for new inputs say nothing about the newest commit; the inputs that were kept do.
- **FR7 — Implementation-defined behavior in comparisons.** Comparisons MUST hold the profile's choices fixed (spec 012 FR8): the `v8` profile when comparing with Node or Chromium, the `spidermonkey` profile with SpiderMonkey's shell or Firefox, the `javascriptcore` profile with JavaScriptCore's shell or WebKit. Error message text and `Error.prototype.stack` MUST NOT be compared unless the profile pins them. What is the machine's and not the engine's MUST be the same on both sides: the time zone is UTC and the locale English unless the comparison is about them, the fonts are the pinned ones, and an engine or a browser MUST load the libraries that `external.toml` pins for it, first on the library path, and not those that the machine happens to have (Firefox and WebKit on Linux take FreeType and HarfBuzz from the system). The runner MUST record which libraries were loaded, from the process itself, and MUST refuse a result when one of those that matter to the comparison is another than the pinned one.
- **FR8 — Layers agree.** Every suite MUST also run on the fastest enabled stack of layers (spec 001 FR7), and its results MUST equal those on L0 run by run: the status, how the run ended, the error's name and message, and all that it printed. Runs that only one of the two finishes in its budget are counted apart. `cargo xtask conformance <suite> --layers <stack> --compare L0` does this and prints the runs that differ. This is the positive control for the simulation theorems and catches a theorem that is true but about the wrong thing.
- **FR9 — Proofs are checked twice.** `lake build` checks every proof; `cargo xtask replay` MUST also replay every module with Lean's `leanchecker` (spec 005 FR3), and `cargo xtask axioms` MUST list the axioms of every theorem (spec 005 FR2).
- **FR10 — Three cadences.** There MUST be three checks of the whole project, each one command:
  1. **Landing check** (`full-check --landing`): what a change's files can affect, chosen by a committed map from paths and modules to checks and slices (Annex A), plus the checks that every landing has; under five minutes of wall time in total (spec 002 FR10) on the landing machine. A file that the map does not know fails it.
  2. **Cycle** (`full-check --cycle`): every suite on `main` all the time with the `latest` version set, and once a day with every other listed version set, on L0 and on the fastest stack, `replay` of every module; a red result names the first bad commit by bisection, and that commit is reverted at once.
  3. **Release check** (`full-check --release`): the cycle's results on the exact release commit for every listed version set, plus every comparison of Annex C for an hour each, plus the runs that are listed as timeouts, with the release's budget, plus the benchmarks of FR12 and the mutations of FR13.

  Annex D has the steps of each. How far a run goes in a landing, in the cycle and in a release is data with its reason, in `tests/expectations/<suite>/budgets.toml`. The expectations are written with the cycle's budget. A run that passes there with more steps than a landing waits for is listed as `long`; a landing leaves it to the cycle. A run that does not end there either is listed as `timeout`, and only an update that names it or its directory runs it again. Whoever leaves runs out says how many. The release check (item 3) MUST run every listed `timeout` again, so that none stays unrun across a release, and a release MUST NOT claim a run that did not pass there. The largest such group is test262's `built-ins/RegExp/property-escapes`: each of its tests goes over all code points one by one, which L0 cannot do in the cycle's budget, and spec 030's compiled algorithms can.
- **FR11 — Our own tests.** Every requirement in every spec MUST end up with at least one test, in `tests/<spec>/` or as a Lean theorem or `#guard`, citing the requirement in its doc comment; `specs/README.md` says which kinds of tests count and where they are named. A bug fix MUST add a test that fails without the fix (spec 002 FR7). A new check MUST come with a test that gives it something wrong and sees it refused, so that no check passes for want of looking.
- **FR12 — Honest benchmarks.** `cargo xtask bench` MUST report end-to-end wall time and peak memory for a fixed list of scenarios (test262 in full; a TypeScript app loading and handling a click, and a React app from spec 006 M24 on; a model check of the race examples; a model check of a TypeScript app with its scenario, and of a React component from M24 on; a proof of the north-star property), on L0 and on the fastest stack, from the published release, with no extra flags, showing the cases that got slower. A scenario is run six times on the release machine with nothing else on it; the first does not count, and the result is the middle of the other five with the lowest and the highest beside it. Results are written as Annex A says and kept in the release's notes. A scenario that takes 5% more time or memory than in the release before MUST be named there, with why; it does not hold up the release.
- **FR13 — Mutation testing of the semantics.** Each release MUST run a mutation campaign, `cargo xtask mutate`: single mutations of the transcriptions (spec 010) and of environment algorithms (spec 020, 021), each run against the tests that reach the mutated step (spec 010 FR8), at most a hundred of them. The mutations are: a step left out; a condition turned around; two operands or two arguments exchanged; a constant replaced by its neighbor (0 and 1, *true* and *false*, *null* and *undefined*); `?` for `!` and the other way round; a return moved before the step before it; a restriction taken out of a production; an early error rule left out. A campaign takes 1,000 mutations, spread evenly over the algorithms that the suites reach, by a seed that it prints. The share of mutations that no test catches is reported for each part of each standard, and every surviving mutation becomes a test, or a line that says why nothing can tell it from the original. The same campaign MUST also be run against the theorems (spec 005 FR13): a mutation under which every theorem still proves is reported as one they cannot see. A proof that breaks does not show that its statement refuses the mutation; that is counted apart, and as refused only when the statement is shown false of it.
- **FR14 — The scoreboard.** `cargo xtask conformance --report` MUST produce per suite: counts per status and per reason, the change since the last release, and the slowest tests. `README.md` quotes only numbers from a published release.
- **FR15 — Suites per version.** Every suite MUST run against the versions its version set names: test262 against the edition, WPT against the standards' versions, Node's tests from the Node release, React's tests from the React release, TypeScript's baselines from the TypeScript release; the scoreboard (FR14) MUST report per version set.
- **FR16 — Suites without releases.** test262 and WPT have no releases: a version set pins each to the newest commit on the day it is made. Tests of features outside the version set's edition or standards' versions MUST be skipped through the suite's own metadata where it has it (test262's `features`), and otherwise listed in the expectations file with the reason `after <version>`.
- **FR17 — Unsupported is never an answer.** When a run reaches a construct, algorithm or host operation the semantics does not implement yet, the runner MUST stop with the completion `unsupported` and say what is missing; the suite runner MUST report the test as `skip(unsupported: <what>)`, never as a pass or a fail, and list it in the expectations file. A construct outside what the parser implements MUST NOT come out as a syntax error, so that a negative test can never pass for the wrong reason. A step that has no meaning, because the transcription and the machine disagree about a type or a name, is a mistake and not something missing: the runner names the error `stuck`, and the run is a `crash`.
- **FR18 — The runner contract (DEC-5).** The Lean runner `lean-web-run` (spec 015's lane) and the suite runners (this spec's lane) MUST talk through this protocol only:
  - `lean-web-run --host <host> [--profile <name>] --batch` reads one JSON request per line on standard input and writes one JSON answer per line, in order, flushed after each, until the end of its input. `lean-web-run --host <host> [--profile <name>] [--strict | --module] [--prelude <file>]... [--steps <n>] [--cannot-block] [--parse] <test file>` answers one request the same way. `--profile` names the profile whose answers a run gives where the standard leaves the choice to engines (spec 012 FR8); without it, that is `test262` (spec 002 FR1).
  - A request: `{"test": "<path>", "mode": "strict" | "non-strict" | "module", "preludes": ["<path>", ...], "steps": <budget>}`. The step budget makes `out-of-steps` the same on every machine; a wall-clock limit stays behind it in the suite runner. With `"canBlock": false`, or `--cannot-block`, the agent that runs the test is one that cannot block ([[CanBlock]], §9.6), as test262's flag `CanBlockIsFalse` asks. With `"parse": true` the runner only says whether the test is a program, `normal`, `parse-error` or `early-error`, and runs nothing, the preludes included (spec 015 FR7).
  - An answer: `{"completion": "normal" | "throw" | "parse-error" | "early-error" | "resolution-error" | "out-of-steps" | "limit" | "assert-failed" | "unsupported", "in": null | "<path>", "error": {"name": ..., "message": ...} | null, "printed": [...], "async": "done" | "failed" | null, "steps": <number>}`. `in` names the prelude the completion comes from (null for the test itself), so a failure in a harness file is a `crash`, never the error a negative test expects. `steps` is the steps the run took.
  - Strings in `error` and `printed` are UTF-8 with each lone surrogate written as U+FFFD, as engines write them to standard output; the observation itself keeps code units (spec 014 FR8).
  - The configuration after setting up the realm and running the preludes MAY be computed once per list of preludes and reused for every request that names the same list, as long as the same stands in the files: it is the same immutable value, so results do not change. A file that has changed is read and run again.
  - The runner exits with 0 at the end of its input and after a request that it answered, whatever the answer. It exits with 2, and one line that says why, when its arguments are wrong, when it cannot read a file that a request names, and when it cannot read a request; one with a key that it does not know is such a request, for an older runner would otherwise do something else than it was asked.
  - A suite asks nothing before the runner has answered a dozen small programs with known answers, in both forms and twice (`runner_protocol_cases`).
  - The hosts to come answer in the same terms and add their own. `--host web`: a request has the test's `url`, its `scope` and the server model's file beside `steps`; an answer has `harness` (`ok`, `error`, `timeout`, `precondition-failed`) and `subtests`, each with `name`, `status` and `message`, and for a reference test the hash and the file of each `frame`. `--host node`: a request has `flags`; an answer has `exit`, a code or a signal, and what was written to `stdout` and `stderr`.
  - The suites of the sub-projects (spec 060 FR3) have programs of their own, which answer the same way, line by line, in terms that each suite and its program agree on. Two answers mean the same everywhere: `{"unsupported": "<what>"}` is a `skip` (FR17), and `{"limit": "<which>"}` a `timeout` (FR4).
- **FR19 — Browsers checked against the semantics (spec 001 FR13).** `cargo xtask check-browser <chromium | firefox | webkit>` MUST drive the pinned browser (spec 003 FR7) through WebDriver BiDi on generated pages (FR6) and on the suites' pages, collect its observations at every level the semantics has (the DOM and the order of events, effects and the bytes of each connection, computed style and geometry, frames, audio samples, GPU readbacks, decoded images and video frames, the accessibility tree), and check each against what the semantics allows under that browser's profile. Chromium's pinned browser MUST be Chrome for Testing's full browser (`chrome-linux64`), since it is what a page sees: the names on `window` and `navigator`, the PDF viewer and the plugins. Its headless shell differs in both (it has `Fence`, `FencedFrameConfig` and `HTMLFencedFrameElement`, lacks `navigator.globalPrivacyControl`, and has no PDF viewer), so it serves only for frames, where spec 065 compares pictures and the two draw alike. A difference MUST be reduced to a small case and classified: a bug of the browser, a bug of the semantics, or a profile parameter to set. Reporting a browser bug to its vendor needs vjeux's word for that report (spec 002 FR8). So that a difference is about the browser and not about the machine:
  - the browser starts from an empty profile directory, headless, with the pinned fonts alone, UTC, `en-US`, a viewport of 1280 by 720 at one device pixel per pixel, software rasterization and a software GPU, no field trials, no background requests, and the libraries of FR7;
  - every request of the page is answered by the driver from the recorded server model, and one that the model does not have fails the case;
  - time goes on by virtual time where the browser has it (Chromium), and otherwise nothing that depends on it is compared;
  - each observation is written as the semantics writes it (spec 001 FR3), and what a browser cannot be asked is said to be missing, never taken for equal;
  - a difference counts only when it shows again in a fresh browser, and one that comes and goes is reported as such;
  - a case that was explained is kept, a page with what each browser and the semantics does, in `tests/browsers/`, and `check-browser` holds all of them on every run, as `profiles` does for engines (FR20).
- **FR20 — What each implementation does, case by case (DEC-6).** `tests/profiles/` MUST have a case for every point on which the implementations that a profile models or a comparison names (the JavaScript engines, the browsers, Node, and the references of the sub-projects, spec 060 FR7), or such an implementation and its text, are known to differ: a program for an engine or for Node, a page for a browser, an input for a sub-project's reference; ECMA-262's at the folder's top and every other text's in `tests/profiles/<text>/`, with what each profile gives (Annex A). `cargo xtask profiles` MUST run each on the semantics with every profile and on every implementation that is there, and fails when an implementation does not do what the case says of it, when the semantics with a profile does not, and when a profile that is said not to do something yet does it. `// not yet: <profile>` marks what the semantics does not do as the implementation yet, and each such case MUST have its line in `docs/disagreements.md` (FR26); a release says how many there are. `// open since: <date>` marks a difference that nobody has explained, for at most a week (FR6). `--update` writes what the implementations give, and for the `test262` and standards profiles what the semantics gives, which the author reads and answers for.
- **FR21 — TypeScript's emit.** `cargo xtask conformance ts-emit` MUST run the front end (spec 040) on the test cases of the TypeScript release, `tsc/testdata/tests/cases/{compiler,conformance}`, each with the options in its `// @` comments, and compare with the release's baselines byte for byte: the JavaScript that type stripping gives with the baseline's `.js`, for the options that spec 040 FR3 supports; the source map with `.js.map`; with `--parse`, whether the file is accepted, and the codes and places of the errors with the `.errors.txt` as far as they are of the parser. A case with options that spec 040 leaves out is skipped with the option as its reason.
- **FR22 — React's tests.** `cargo xtask conformance react` MUST run the test files of the React release that spec 053 FR3 names, in `packages/*/src/__tests__/`, inside the web environment, or the Node environment for the server packages. The release's own sources are built once, by its build scripts, as the `stable` and the `experimental` channel; the test runner is a small one of ours with Jest's API as far as the tests use it (`describe`, `it`, `beforeEach`, `expect` with React's own matchers, module resets, fake timers through the environment's clock). A run is a test by its full name in one channel. A test that React gates by a flag (`@gate`) runs, and has to fail, where the gate is closed, as in React's own runs.
- **FR23 — npm packages.** `cargo xtask conformance npm` MUST run the test suites of the corpus (DEC-4) on the Node environment (spec 021 FR13). `external.toml` has each package as an input: its repository at the commit of the release, its dependencies as its lock file pins them, and its license; `tests/expectations/npm/corpus.toml` has the command that runs its tests and how their results are read (TAP, or the output of the usual runners). A run is a test by the name that the package's runner gives it, and it passes when it passes. A test that fails in the pinned Node itself is not run, and is counted.
- **FR24 — The same everywhere.** A run MUST end the same way on every machine, every time: what stops it is the number of its steps; the clock starts at a fixed moment and goes on with the steps; random numbers come from the number of the step; agents take turns by steps; the time zone is UTC and the locale English unless the request says otherwise; and what a run reads is only what the request names. Seconds and megabytes stay behind the steps, for a runner that hangs. A run that ends in two ways on two tries is a mistake of the project and MUST be fixed before anything else about that test.
- **FR25 — What is done, counted, and never less (spec 002 FR18).** `cargo xtask coverage` MUST count, for every subsystem and each text of its spec's Scope, the units the text has (its step lists and definitions; every paragraph that states a requirement or defines something outside a step list, such as "The supported property names are…"; its tables, grammar productions and structures; the files of its conformance suites), and of those how many are **transcribed** (every step and sentence read, none left out, each reading read by a second agent) and how many are **closed** (transcribed, and everything they call is defined as well), and MUST list what is not done by construct, with the number of units each construct holds back, largest first. A text of a Scope that is not pinned yet MUST show as such, never as zero units. The count of a text MUST be made from the text itself by its reader, never from a list kept by hand. The cycle MUST record the counts on the scoreboard (FR14). A landing MUST NOT lower a text's count of transcribed or of closed units for the same pinned version (`coverage --check`), unless a decision of the subsystem's spec gives that unit up by name, or the commit names a unit found wrong and says why, which then counts as not done again. A status of the project MUST lead with these counts.
- **FR26 — One place for every departure (DEC-6).** Departures from the texts MUST be recorded in these places only, the same for every subsystem: (1) `docs/disagreements.md`, a section for each text, for every place where an implementation of FR20 does otherwise than its text says or than the others do: the section and its sentence, what each implementation does, its case in `tests/profiles/`, and which profiles do what; (2) `DIFFERENCES.md` for every difference that the semantics means to have from its text, with vjeux's approval (spec 002 FR1), and `docs/spec-issues/` for a page on each correction (spec 010 FR7); (3) `docs/open-points.md`, a section for each text, for every place where a text leaves something to the implementation: ECMA-262's (spec 012 FR8), every web standard's (spec 014 FR11) and every sub-project's. No subsystem MAY keep such a list anywhere else. A comparison (FR6, FR19, spec 060 FR7) or a run that finds a departure MUST add its case and its entry in the same commit, and an entry MUST name the versions of the text and of each implementation it was seen with.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask conformance test262`; `test262_runner_handles_flags` (strict, module, async, raw), `some_agents_cannot_block`, `raw_modules_are_modules`, `errors_are_matched_on_phase_and_type`, `async_tests_must_say_they_are_done`, `metadata_is_read`, `unknown_metadata_is_an_error`, `every_directory_runs_or_is_on_the_skip_list`; `TODO engine_profiles_run_test262` | conformance, unit |
| FR2 | `TODO xtask conformance wpt`; `TODO wpt_kinds_of_tests`, `TODO wpt_metadata_is_read`, `TODO wpt_server_model_replays`, `TODO reference_tests_compare_frames` | conformance, unit |
| FR3 | `TODO xtask conformance node`; `TODO node_flags_and_outputs_are_read` | conformance, unit |
| FR4 | `runner_fails_on_unexpected_fail`, `runner_counts_timeouts_apart`, `abnormal_ends_are_not_answers`, `broken_runners_are_replaced`, `reasons_are_counted` | unit |
| FR5 | `xtask pre-push` (an added expectation needs a reason line); `added_expectations_are_explained`, `added_runs_are_counted`, `expectations_round_trip`, `updates_replace_the_slices_that_ran`, `stale_expectations_are_found`, `updated_expectations_are_met`, `explanations_are_of_one_way_to_go_wrong`, `explanations_of_expectations_exist` | integration, unit |
| FR6 | `xtask differential node --numbers` (spec 012 FR10), `xtask differential node`, `xtask differential spidermonkey`, `xtask differential javascriptcore` (programs that a grammar writes; the cycle tries new ones in Node), `programs_depend_on_the_seed_only`, `a_wrong_grammar_is_refused`, `answers_are_compared`, `engines_are_told_apart`, `scripts_of_a_program_are_taken_apart`, `every_way_to_hold_an_object_comes_up`, `programs_about_garbage_depend_on_the_seed_only`, `differences_are_made_small`, `known_programs_are_found_again`; `own_comparisons_are_found`; `TODO searches_say_what_they_reached`; `TODO xtask differential chromium`, `TODO xtask differential firefox`, `TODO xtask differential webkit` | differential, unit |
| FR7 | `answers_are_compared` (no message is compared), `differential_uses_profile`; `TODO loaded_libraries_are_the_pinned_ones` | unit |
| FR8 | `TODO xtask conformance --layers fastest --compare L0` | conformance |
| FR9 | `xtask replay`, `xtask axioms` | proof |
| FR10 | `xtask full-check --landing` (prints wall time; fails past 5 minutes), `landing_plan_follows_the_map`, `landing_map_covers_the_repository`, `budgets_have_reasons`, `the_committed_budgets_are_read`, `long_runs_have_to_pass`, `a_landing_leaves_long_runs_to_the_cycle`, `a_change_to_a_check_runs_it`, `a_change_to_a_generator_builds_its_lean`, `a_change_to_the_semantics_runs_test262`; `xtask full-check --cycle`, `the_cycle_has_every_check`, `the_first_bad_commit_is_found`, `probes_share_the_builds`, `what_no_commit_broke_is_told_apart`, `commits_that_cannot_be_tried_are_said`, `probes_are_command_lines`, `commits_are_judged_by_how_the_probe_ended`, `a_commit_is_tried_with_its_own_cargo`, `lent_inputs_stay_as_they_are`, `absent_slices_are_left_out_when_asked`; `TODO daily_cycle_reports_drift`, `TODO stopped_cycle_jobs_restart`; `TODO xtask full-check --release`, `TODO release_report_has_every_field` | integration, unit |
| FR11 | `xtask spec-check --coverage` (every requirement of an Active spec has a resolving entry) | integration |
| FR12 | `TODO xtask bench` | integration |
| FR13 | `TODO xtask mutate` (against the tests and against the theorems) | integration |
| FR14 | `xtask conformance --report`; `scoreboard_counts_and_compares`, `the_scoreboard_needs_the_whole_suite`, `another_runner_has_its_own_log` | integration, unit |
| FR15 | `xtask versions --check` (runs the suites with every listed set, each with its own expectations) | conformance |
| FR16 | `test262_features_skipped_by_edition`, `skip_list_names_known_features`, `explanations_of_expectations_exist`; `review: reasons in expectations files` | unit, review |
| FR17 | `unsupported_is_skip_not_pass` (a negative test whose construct is unsupported is reported as skip), `a_stuck_run_is_a_crash` | unit |
| FR18 | `runner_protocol_fields`, `one_runner_answers_many_requests`, `answers_are_not_shifted`, `harness_errors_are_crashes`; `runner_protocol_cases`; `theorem Run.Test262.Test.profile_cases`, `theorem Run.Test262.Test.request_cases`, `theorem Run.Test262.Test.unknown_requests_are_refused`, `what_nobody_can_answer_is_refused`, `a_runner_reads_changed_files_again`, `a_long_request_is_read_in_time`; `theorem Protocol.Json.Test.strings_of_requests`, `theorem Protocol.Json.Test.strings_that_are_refused`; `xtask conformance test262` (it first asks the runner small programs with known answers, in the batch and one-shot forms, twice, with failing preludes and files that change among them, and requests that it has to refuse, one of them a megabyte long, and runs nothing if one is wrong) | unit, integration |
| FR19 | `TODO xtask check-browser chromium`, `TODO xtask check-browser firefox`, `TODO xtask check-browser webkit` | differential |
| FR20 | `xtask profiles`; `profile_programs_round_trip`, `profiles_and_engines_are_held_to_the_lines`, `an_engine_has_to_answer`, `the_page_has_every_known_difference`, `named_programs_are_found_from_anywhere` | differential, unit |
| FR21 | `TODO xtask conformance ts-emit`, `TODO xtask conformance ts-emit --parse` | conformance |
| FR22 | `TODO xtask conformance react` | conformance |
| FR23 | `TODO xtask conformance npm`, `TODO xtask corpus --pick` | conformance |
| FR24 | `theorem Host.Test.need_exact` (a run's choices are always allowed ones); `TODO xtask replay-determinism`; `review: what the runner reads besides the request` | proof, integration, review |
| FR25 | `TODO xtask coverage`; `TODO coverage_counts_units_from_the_text` (the reader of each kind of text, against a text with known counts); `TODO coverage_check_refuses_fewer_done_units` (and lets a unit named as wrong go back); `TODO coverage_lists_constructs_largest_first`; `TODO coverage_shows_texts_not_pinned`; `TODO coverage_closed_needs_every_callee` | integration, unit |
| FR26 | `xtask profiles`; `TODO disagreements_names_every_case_that_is_not_yet` (for every text, not only ECMA-262's); `TODO open_points_has_a_section_for_each_text`; `review: no list of departures outside the three places` | integration, unit, review |

## Decision log

### DEC-1 — Browsers and Node are the oracles, not other models

Differential testing compares with real engines (V8 through Node and Chromium, SpiderMonkey through Firefox), not with jsdom or another model: other models have their own bugs, and the semantics must match what users run. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Recorded servers instead of live networks

Tests that need a server (WPT's `wptserve` handlers, Node's HTTP tests) get their responses from recorded models replayed as choices. Live servers would make runs depend on the network and the clock, which breaks replay (spec 001 FR2). Accepted by vjeux, Dec 28 2026.

### DEC-3 — WebKit through Playwright's Linux build

Safari's engine is tested through the WebKit build that Playwright publishes for Linux, as a third differential target from phase 2 of spec 020, so every engine family is covered without a macOS machine. Coordinator's decision, Dec 28 2026.

### DEC-4 — The npm corpus

The corpus is the most depended-upon packages on npm that ship a test suite runnable under Node, at their latest published versions, picked by `cargo xtask corpus --pick` and listed in `external.toml` (spec 021 FR13). Coordinator's decision, Dec 28 2026.

What npm publishes rarely has the tests, so a package comes from its repository, at the commit of its latest version (FR23). The pick goes through the packages in the order of how many others depend on them, and takes one when its repository has that version, its license is among those of spec 003 FR5, and its own test command passes in the pinned Node within five minutes without a network. It stops at 100 packages. Proposed by the tooling agent, Dec 28 2026.

### DEC-5 — One process for many runs

Setting up the realm and running test262's harness files for each of thousands of runs, on L0, would alone break the five-minute landing limit. In Lean the configuration after set-up is an immutable value, so one process computes it once per list of preludes and starts every test from it, with nothing to prove. A step budget per request keeps results independent of machine speed, and naming the file a completion comes from keeps a harness failure from passing a negative test. Proposed by the tooling agent; coordinator's decision, Dec 28 2026.

### DEC-6 — One place for every departure

vjeux, Dec 29 2026, 02:16 Paris, after hearing of the three places where browsers do otherwise than the web standards that the check lane found, and that none of them was recorded: "Do we have a consistent way to record these deviations from the spec across the project like we did for ecma?", and at 02:18, told that the web and the sub-projects had no such record: "Yes make one place for the whole project". FR26 makes `docs/disagreements.md` (until now `docs/engine-disagreements.md`, for ECMA-262's engines alone), `DIFFERENCES.md` and `docs/open-points.md` the only places, one section per text; FR20 extends the cases of `tests/profiles/` and `cargo xtask profiles` to the browsers, Node and the sub-projects' references. `docs/web-open-points.md` becomes the web standards' sections of `docs/open-points.md`. Decided by vjeux, Dec 29 2026.

## Annex A — Formats

What is common to all: blank lines and lines that start with `#` say nothing, and a word, a key or a value that is not described here is an error with its line.

**The expectations of a suite,** `tests/expectations/<suite>/<version set>.txt`, in a sub-project under its own `tests/`:

```
run <slice>

<word>: <what the runs say>
<word> (<explanation>): <what the runs say>
  <test> [<mode>, …]
  <directory>/ (<number> runs)
```

- `run` names a slice that runs when nobody names one. Every test of the suite is in such a slice or on the skip list, and a suite with one that is neither does not run at all.
- The word is a status, `fail`, `crash`, `timeout` or `skip`, or `long` for runs that pass with more steps than a landing waits for. What the runs say is one line, as the runner reports it.
- The explanation is a page of this repository, a requirement, or `after <version>` for a test of what came after a version that the version set picks (FR16). It is written by hand and stays while the run says the same.
- Under it, indented by two spaces, are the runs that say so: a test by its path from the suite's root, with its modes (`non-strict`, `strict`, `module`, `raw`), or a case by its name, which has none. A directory stands for all its runs while every one of them is skipped for one reason; the number of its runs has to be right, and nothing else in it is listed.
- For WPT a test is its path with its variant, its mode is the scope, and a subtest follows behind ` | `, with a line feed in its name written as `\n`.
- `--update` writes the file sorted, with a head that says all this, so that the same results give the same bytes.

**The skip list,** `skip.toml` beside it. `[directories]` has `"<directory>" = "<why>"`. For test262, `[features]` has `"<feature>" = "<why>"` for one that no edition has although the suite does not list it as proposed, and `[editions]` has `<edition> = ["<feature>", …]` for those that came after an edition that is kept here, by the first edition that has them. A feature that the suite does not know is an error.

**The budgets,** `budgets.toml` beside it: `[landing]`, `[cycle]` and `[release]`, each with `steps`, `seconds`, `megabytes` and `why`. None may be smaller in anything than the one before. The steps are what stops a run (FR24). The suites of a sub-project have their limits in the crate's `Cargo.toml` (spec 003 Annex B).

**The landing map,** `xtask/landing.toml`: a list of rules. A changed file asks for what every rule that matches it lists.

```toml
[[rule]]
paths = ["<pattern>", …]     # `*` is any text without `/`, `**` any text
reaches = ["<module>", …]    # the rule also holds for a change to these modules or to anything they import
checks = ["rust", "gen", "lean", "test-knowledge", "profiles"]
test262 = ["<slice>", …]
```

- `rust` is format, `clippy` and the tests of every crate. `gen` is `gen --check`. `lean` is the build of the libraries that the change reaches, by what imports what, and the axioms of their theorems; for a file that is no module, every library, or those of its sub-project. `test-knowledge` is spec 002 FR17. `profiles` is FR20.
- A file that no rule matches fails the landing. Without a change since the base, everything that the map has runs.
- A suite of a sub-project needs no rule: it runs when the change reaches the module that its program starts in, or touches its crate or the sub-project's `tests/`.

**The log of a suite's last run,** `target/conformance/<suite>-<version set>.jsonl`, a JSON value on each line. The first is about the run: `{"slices": […], "origin": "commit <hash>", "steps": <the most steps of a run>, "left": <how many runs were left out>}`, with ` with uncommitted changes` in `origin` when there were some. Every other line is a run: `{"test": …, "mode": …, "status": …, "why": …, "steps": <number> | null, "seconds": <number>}`, without steps when the runner gave no answer. `--last` takes the results from it, also from one that was brought from another machine. While the run goes on, its results are in a file of the same form with `.part` behind its name, in the order in which they come. When the run is cut off, that file stays, nothing takes an older log for the last one, and `--resume` goes on with it if the slices, the commit and the budget are the same. With uncommitted changes it does not, for nobody can say whether they are the same.

**The summary** that a sub-project's suite writes: `{"unexpected": <runs>, "stale": <lines that are not true any more>, "counts": {"<status>": <runs>, …}, "reasons": [{"cause": {"status": …, "why": …, "explained": … | null}, "runs": <number>, "test": "<one of them>"}, …]}`, the reasons of what is unexpected, the most frequent first.

**The scoreboard** (FR14): for each suite the commit and the version set, a table with the runs of every slice by status, what has changed since the last release in the slices that it ran, every reason with its number of runs, and the ten runs with the most steps. It is made from the log of a run of everything with the cycle's budget, and refuses to be made from less.

**A program of `tests/profiles/`** is a script for the runner of FR18, which can use what `crates/differential/src/prelude.js` has. Comments at its top can say

- `// mode: strict`, `// mode: module` or `// mode: non-strict`, which is a script in sloppy code and holds without a line;
- `// parse`: the program is only parsed, and what each profile says is `is a program` or `is no program`; a module has to say this;
- `// also: <text>`: another text that is only parsed, about which all say the same for the same reason, with `⏎` for a line break; `// also in strict code: <text>`, `// also in sloppy code: <text>` and `// also in a module: <text>` when it is parsed in another mode than the program, which names the strictest one in which the difference shows;
- `// not yet: <profile>, …`: with these profiles the semantics does something else yet;
- `// open since: <date>`: nobody has said yet who is right.

Other comments say what it is about and where the standard says it. The comment at the end says what each profile prints, `all:` when they all print the same:

```js
/* v8, spidermonkey:
1
javascriptcore, test262:
throws RangeError
*/
```

A line that is not printed says how the program ended, when that is not normally: `throws <name>` for an error of the standard, `throws something else`, `is no program`, or `stops: <why>`.

**A result of a benchmark** (FR12), `target/bench/<scenario>.json`: the scenario, the commit and the version set, the machine by its processor, their number and its memory, the stack of layers, and for each of the six runs the seconds and the largest resident memory in megabytes.

**The report of a mutation campaign** (FR13), `target/mutate/<seed>.jsonl`: first the seed, the commit and the number of mutations, then a line for each: the standard, the algorithm or production, the step, the kind of mutation, how many runs it was tried on, and the first run that caught it, or null.

## Annex B — The suites

Which slices run is in the specs that name them as `suite <name>/<slice>`, and in the `run` lines of the expectations.

| Suite | Its input | A run is | It passes when | |
|---|---|---|---|---|
| `test262` | `test262` | a file in one mode | FR1 | |
| `wpt` | `wpt` | a file in one scope and one variant; under it, each subtest | FR2 | to be built, M3 |
| `node` | `node`, its tests | a file with its flags | FR3 | to be built, M4 |
| `ts-emit` | `typescript` | a case with one set of options; with `--parse`, a case | FR21 | to be built, M5 |
| `react` | `react` | a test by its full name, in one channel | FR22 | to be built, M24 |
| `npm` | the packages of DEC-4 | a test of a package | FR23 | to be built, M4 |
| `cldr` | `cldr` | a line of CLDR's test data | spec 017 FR25 | to be built, M15 |
| `webgl-cts` | Khronos's WebGL conformance tests | a test page, and each of its results | spec 026 | to be built, M19 |
| `webgpu-cts` | the WebGPU conformance test suite | a case with its parameters | spec 026 | to be built, M19 |

The suites of the sub-projects are cases of their crates (spec 060 FR3), and their specs say where the cases come from and what is right: `unicode/…` (spec 061), `compression/…` (spec 062), `crypto/…` (spec 063), `fonts/…` (spec 064 Annex H; HarfBuzz's shaping tests are `fonts/harfbuzz`), `raster/…` (spec 065), `images/…` (spec 066), `shaders/…` (spec 067), `codecs/…` (spec 068), `net/…` (spec 069), `wasm/…` (spec 016).

## Annex C — The comparisons

`<engine>` is `node`, `spidermonkey` or `javascriptcore`, and `<browser>` is `chromium`, `firefox` or `webkit`.

| `cargo xtask differential` | What it writes | What is compared | |
|---|---|---|---|
| `<engine>` | programs of the language, from `crates/differential/src/grammar.txt`; one of twelve is about garbage collection: objects that hold each other in every way there is, and weak collections (spec 013 FR5) | each line that they print, how they end, the name of what they throw; which objects are still there after each collection, and which callbacks ran | |
| `node --parse` | files of test262, the same with tokens changed, texts from the transcribed grammar | whether each engine and the semantics with its profile take the text for a program, and the name of the error (spec 015 FR7) | |
| `node --numbers` | an operation on Numbers, with its operands as bits | the result, bit by bit or as a String (spec 012 FR10) | |
| `<engine> --regexp` | patterns from the grammar of §22.2.1 and Annex B, with flags, and strings that nearly match | what `exec`, `match`, `matchAll`, `replace`, `search`, `split` and `test` give, with groups, indices and `lastIndex` (spec 013 FR4) | to be built |
| `<engine> --intl` | calls of ECMA-402's constructors and functions, over option values, boundary values and every locale of the profile | the exact strings, the parts and the resolved options (spec 017 FR25) | to be built |
| `node --env` | module graphs, timers, `nextTick`, promises, scripts on a file system | the output, the effects, the file system at the end and the exit code; where Node may choose the order, the semantics is given the one that Node took (spec 021 FR12) | to be built |
| `<browser>` | DOM programs | the DOM after each task, the listeners that ran with their events and phases, the effects, the console (spec 020 FR14) | to be built |
| `<browser> --layout` | pages with styles, in pinned fonts | the computed style and the geometry of every element after each frame (spec 022 FR18) | to be built |
| `<browser> --audio` | graphs of an `OfflineAudioContext` | every sample, within the profile's tolerance (spec 027) | to be built |
| `<browser> --media` | pages with media elements and their sources, over recorded files | the order of the events and the states of the elements (spec 027) | to be built |
| `<browser> --policies` | pages with policies of every kind, and what they may and may not do | which requests, scripts and accesses go through, the reports and the names of the errors (spec 029 FR23) | to be built |
| `react-model` | components, hooks and events in the model's fragment | that the model can do what the real library does on the semantics (spec 033 FR4) | to be built, M24 |

A sub-project's comparisons are in its spec: `unicode/<engine>` and `unicode/<browser>` (spec 061 FR21), `compression/node` and `compression/<browser>` (spec 062 FR5), `crypto/<browser>` (spec 063 FR16), `fonts/<browser>` (spec 064 FR9), `raster/<browser>` (spec 065 FR7), `images/<browser>` (spec 066 FR10), `shaders/<browser>` (spec 067), `codecs/<browser>` (spec 068 FR7), `net/<browser>` (spec 069 FR21), `wasm/<engine>` (spec 016 FR8).

## Annex D — The steps of the checks

**A landing** runs these, in this order; the ones in brackets only when the map or what the change reaches asks for them:

1. the files, and the rules on the commits: each names what it serves, a fix has its sweep and its test, added expectations are explained, somebody else has read each, each hand-off says how far its requirements are, and what cites a requirement with a new title was looked at (spec 002 FR7, FR11, FR15, FR17; spec 003 FR18); the branch starts at the newest `main`;
2. `spec-check`; `gen`, which writes; [`gen --check`]; `deps --external`;
3. [Rust: format, `clippy`, the tests]; [Lean: the libraries that the change reaches, and the axioms of their theorems];
4. [`test-knowledge`]; [`profiles`]; [the slices of test262]; [the suites of the sub-projects, their landing slices].

`public-check` is not among them: whoever pushes runs it, with the private list (spec 006 FR10).

**A cycle** is about a commit, so it refuses a checkout with changes. It runs, and for each check that passes it moves the reference `refs/cycle/<check>` to the commit:

1. `fetch --verify`; `files`; `spec-check`; `gen --check`; `deps --external`; Rust's format, `clippy` and tests;
2. the build of every library; `axioms`; `replay`;
3. `test-knowledge`; new calculations with Node for half a minute (`--numbers`); `profiles`; every suite in full, with the cycle's budget;
4. searches for finds, which do not make it red: programs with Node for a minute, texts that are only parsed for a minute, and each comparison of a sub-project for the seconds that its crate says.

A cycle writes one report, with what spec 007 FR6 lists. The daily one runs every version set, and ends with `fetch --latest`: what is newer than the pins goes into the report, and does not make it red (spec 007 FR2; to be built).

Where a landing and a cycle share a machine (spec 007 FR3), the landing goes first (to be built): `full-check --landing` tells the cycle that runs there to stop, and waits until its jobs have ended. The cycle starts each of them again from the beginning when the landing is over. What they had used before counts for no limit of a run or of a check, and the cycle's own time is measured without it.

Still to come, each when it is there: the suites on the fastest stack (FR8); test262 with the engines' profiles (FR1); the other engines and the browsers in turn, a different one each cycle; `counterexample-replay`, `replay-determinism`, `effects`, `layers`, `open-points`, `overrides`, `web-apis` and `check-browser`.

What fails is searched for. A check that fails becomes probes, command lines that show one thing that is wrong each: a run for each reason of a suite, a calculation for each operation, a module of `replay`, and otherwise the check itself; at most twelve for a check, and it says how many more there are. The search tries commits of `main` between the last one that passed the check here, or the one that `--good` names, and this one, halving what is left, in a second working tree, where each commit is built once for all probes. It ends for each probe with the first bad commit; or with a range, when the commits in it cannot be tried; or by saying that the good commit fails as well, so no commit broke it, or that the probe passes when it runs again.

`--sub-project <name>` leaves out the other parts' libraries, crates, suites and comparisons.

**A release check** runs on the commit of the release: a cycle for every version set; every comparison for an hour; every run that is listed as `timeout`, with the release's budget; `versions --check`; `bench`; `mutate`. It writes one report, `target/check/release.json`, and the notes of a release have no number that is not in it (spec 007 FR11):

- the commit, the version sets, what `fetch --latest` finds newer than the pins, and each check with its time and its memory;
- for each suite and version set, the runs by status and by reason: the skips with their reasons, and the runs that are timeouts with the release's budget too, each with the steps that it took;
- the programs of `tests/profiles/` that a profile does `not yet` do, by profile;
- the benchmarks: the rows that lose and those that were not measured first, and each scenario that is 5% slower than at the last release, with why, which a commit since then says in a line `Slower: <scenario>: <why>`;
- the mutations that no run noticed, by algorithm and step;
- the entries of `DIFFERENCES.md` that are new or changed since the last release;
- for each spec, how many requirements are complete, partial and unsupported, and what is missing of each that is partial: from the last `Requirements:` line about each in the commits up to the release (spec 002 FR17);
- the commits since the last release by lane: that of the directory that most of the commit's lines are in (spec 006).

# Plan: testing and conformance

Lane: conformance (built by the tooling agent), for FR1, FR4, FR5, FR10, FR11 and FR14–FR18.

1. **test262 metadata** (FR1). Every test's front matter: `includes`, `flags`, `negative`, `features`, and the runs its flags ask for (strict, non-strict, module, raw). Shown by `test262_runner_handles_flags` and by reading every test of the pinned commit without an unknown form.
2. **Features by edition** (FR16). Which edition each test262 feature belongs to, so tests of features after the version set's edition are skipped with that reason. Shown by `test262_features_skipped_by_edition`.
3. **Running and judging** (FR1, FR4). Each run goes through the Lean runner `slean-ts-run`; its answer becomes `pass`, `fail`, `timeout`, `crash` or `skip` (FR17). Shown by `runner_fails_on_unexpected_fail`, `runner_counts_timeouts_apart`, `unsupported_is_skip_not_pass`.
4. **Expectations** (FR4, FR5) in `tests/expectations/test262/latest.txt`. Shown by unit tests of the comparison. `--update` writes the file, and a landing runs M1's slices against it.
5. **M1's slices** (spec 006): `language/expressions/addition`, `language/statements/if`, `language/statements/function`, `built-ins/Promise/prototype/then`.
6. **`full-check --landing`** (FR10): the committed map from paths to checks, the wall time, the five-minute limit. Shown by running it.

For M2:

7. **`full-check --cycle`** (FR10, spec 005 FR3): everything a landing can ask for, `replay` of every module and every suite with the cycle's budget, on one commit; what fails is searched for the first bad commit. Shown by unit tests of the search, and by a run on a branch with a commit that breaks a proof and one that breaks a test262 run, which has to name both.
8. **All of test262 in the cycle** (FR1, FR4, FR5, spec 006 M2): expectations for every directory outside the skip list, with reasons that can be counted. Landings keep M1's slices. Shown by the cycle, and by the scoreboard by reason.
9. **`differential node --numbers`** (FR6, spec 012 FR10), for a fixed budget in the cycle.
10. **`differential node` on generated programs** (FR6, FR7).

## Decisions

- **The runner protocol is FR18.** `crates/conformance` keeps one Lean runner per processor alive, sends it requests, and replaces it when it crashes, runs out of time or takes more than 2 GiB. Runs with the same harness files follow each other, so the runner prepares them once.
- **The runner is tested before the suite.** Every `conformance` run first asks the runner twelve small programs with known answers, in a batch, again in the same batch, and one by one: errors in the test and in a prelude, printing, strictness, the step budget, nothing left over from the run before. If one answer is wrong, the suite does not run.
- **A run is a test in one mode.** The expectations name the modes of each test, so a test that breaks only in strict mode shows.
- **The expectations are grouped by reason.** Under what the runs say are the runs that say it, so the reasons can be counted, and what a new built-in brings is one block that goes. A directory in which every run is skipped for one reason is one line with its number of runs: that is most of test262 until M2 is done. A wrong answer, a crash or a long run is always listed by its test. The scoreboard has every reason with its count.
- **A line that adds nothing needs no reason.** When one test of a skipped directory passes, many lines replace one. The commit rule compares the runs the two versions of the file list, not their lines.
- **What is not run is not listed.** Tests the skip list or test262's own metadata leave out (`tests/expectations/test262/skip.toml`: directories, and the first edition of each newer feature) are counted by reason. A run the semantics cannot do yet (`unsupported`) was asked for, so it is listed.
- **Only the status is compared.** Reasons in the expectations file are what the last `--update` saw; a different reason for the same status is not a change.
- **Budgets are data, by occasion.** `tests/expectations/test262/budgets.toml` has how far a run goes in a landing and in the cycle, each with its reason. The expectations are written with the cycle's, and say of a run that passes there with more steps than a landing waits for that it is `long`. In the cycle such a run has to pass. A landing does not run the ones that are listed as `long` or `timeout`, whose end is known, and the cycle not those listed as `timeout`; both say how many they are. On Dec 28 2026 those were 97 runs of 84,862, such as the 65,536 calls of `decodeURI/S15.1.3.1_A1.10_T1.js`: to see each cycle that they still do not end would take most of its time. An update of everything leaves both kinds out and keeps their lines, so it takes minutes; naming a directory (`--update language/identifiers`) runs all of it.
- **What long runs need is memory.** A run keeps what it allocates, some 15 bytes for each step, so with a processor for each of them they would take more than a machine has. A run that is not known to be long starts with the landing's budget, and only when that is not enough again with the cycle's; and of those, no more go at once than half of the free memory holds.
- **Long runs start first.** With a processor for each run, a suite takes as long as its longest run and what it waited for before it started.
- **The last run can be used again.** Its log has all that the scoreboard and the expectations need, so `--last --update` writes the expectations from a cycle without running the suite a second time.
- **An explanation is bound to what it explains.** A line can name, in parentheses after the modes, what explains why the run does not pass: a page, such as an issue of the standard, a requirement, or `after <version>` for a test of what came after a version that the set picks (FR16). It is written by hand and vouches for one way to go wrong: the run is unexpected as soon as its reason changes, and `--update` keeps the explanation only while the reason stays. `pre-push` refuses one that names nothing.
- **The suite runner has a control.** `--runner <program>` asks another program that speaks the protocol. On Dec 28 2026 an adapter around Node 26.15.1 gave, for M1's four slices, 1,156 passes in 1,158 runs; the two others are tail calls, which V8 does not implement. For everything but the skip list it gave 83,431 passes in 84,887 runs, in 92 seconds on 3 processors.
- **What five minutes hold.** Measured on Dec 28 2026 on 3 processors, from nothing: 46 s for the Lean files of the 256 modules under a runner (Ecma with all of ES2026's generated modules, EcmaEngine, EcmaParse, Host), 43 s to compile them to native code and link, 20 s for the Rust checks. That leaves the landing slices of test262 over two minutes in the worst case, about 0.3 s for each of M1's 1,158 runs. A process that has all of it starts in 0.06 s.

- **The cycle is about one commit.** `full-check --cycle` refuses to run with uncommitted changes. A check that passes leaves the commit in `refs/cycle/<check>` of the checkout, so the search for what broke a check starts at the last commit that is known to pass it; `--good <commit>` names another.
- **A search tries what went wrong, not the whole check.** What fails becomes probes: for a suite one test for each reason, for `replay` the refused modules, for the rest the check itself. A probe is a command line, and every commit is tried with its own `xtask`, in a second working tree under `target/cycle/`. All probes are searched for together, so two commits that broke two things are both named, and a commit is built once.
- **The two ends are tried first.** A probe that passes on the newest commit when it runs again was not broken by a commit, and one that fails on the last good commit neither: the machine or an input has changed. A commit that cannot be tried is said to be one, and never taken for good or bad.
- **A line that is out of date does not make the cycle red.** It means that a run passes that was not expected to, and there is no commit to revert. The cycle lists such lines. A landing still refuses them in the slices it runs.

## Not in M1

The other suites (FR2, FR3), the differential targets (FR6, FR7), layers (FR8), `--release` (FR10), `bench` (FR12), mutation testing (FR13).

## For the slices after M1's

- `built-ins/Promise/try/avoids-wrap.js` and `avoids-wrap-for-subclass.js` test a change made after ES2026: its text (§27.2.4.8) makes a new promise always, and the tests want the callback's own. Their metadata does not tell (`features: [promise-try]`, which ES2026 has), so their lines say `(after es2026)`. The machine agent found them; the other 1,284 runs of `built-ins/Promise` passed on Dec 28 2026.

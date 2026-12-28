# Plan: testing and conformance (M1)

Lane: conformance (built by the tooling agent), for FR1, FR4, FR5, FR10, FR11 and FR14–FR16.

1. **test262 metadata** (FR1). Every test's front matter: `includes`, `flags`, `negative`, `features`, and the runs its flags ask for (strict, non-strict, module, raw). Shown by `test262_runner_handles_flags` and by reading every test of the pinned commit without an unknown form.
2. **Features by edition** (FR16). Which edition each test262 feature belongs to, so tests of features after the version set's edition are skipped with that reason. Shown by `test262_features_skipped_by_edition`.
3. **Running and judging** (FR1, FR4). Each run goes through the Lean runner `slean-ts-run`; its answer becomes `pass`, `fail`, `timeout`, `crash` or `skip`. Shown by `runner_fails_on_unexpected_fail`, `runner_counts_timeouts_apart`.
4. **Expectations** (FR4, FR5) in `tests/expectations/test262/latest.txt`. Shown by unit tests of the comparison.
5. **M1's slices** (spec 006): `language/expressions/addition`, `language/statements/if`, `language/statements/function`, `built-ins/Promise/prototype/then`.
6. **`full-check --landing`** (FR10): the committed map from paths to checks, the wall time, the five-minute limit. Shown by running it.

## The Lean runner

`slean-ts-run --host test262 [--strict] [--module] [--prelude <file>]... <test file>` prints one line of JSON:
`{"completion": "normal"|"throw"|"parse-error"|"early-error"|"resolution-error"|"out-of-steps"|"limit"|"assert-failed", "error": {"name": ..., "message": ...} | null, "printed": [...], "async": "done"|"failed"|null}`.
The parser lane provides it in `lean/Run/`.

## Not in M1

The other suites (FR2, FR3), the differential targets (FR6, FR7), layers (FR8), `--cycle` and `--release` (FR10), `bench` (FR12), mutation testing (FR13).

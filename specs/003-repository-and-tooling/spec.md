**ID**: `003-repository-and-tooling` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002

# Repository and tooling

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Where everything lives, how it builds, and the one command line (`cargo xtask`) every contributor and agent uses. A new agent should be able to clone, run one command, and know what is red.

## Layout

```
slean-typescript/
  README.md  AGENTS.md  DIFFERENCES.md  LICENSE
  specs/                         the specs (this directory's README explains them)
  docs/                          explanations, prior art, spec issues found (docs/spec-issues/)
  external.toml                  every upstream input, pinned by commit (FR7)
  lakefile.toml  lean-toolchain  the Lean workspace (FR3)
  lean/
    Ecma/                        L0 language: notation, the transcription's generated code (Gen/),
                                 abstract model and laws, machine, lowering (spec 010, 011)
    EcmaEngine/                  L0 concrete model: binary64, UTF-16, BigInt, stores (spec 011, 012)
    EcmaParse/                   the parser and early errors (spec 015)
    Host/                        host interface, choices, causes, effects, the minimal test host (spec 014)
    Web/                         the web platform environment (spec 020)
    Node/                        the Node environment (spec 021)
    Compiled/                    L1, generated, with its equivalence proofs (spec 030)
    Closure/                     L2 (spec 031)
    Fast/                        L3 (spec 032)
    Models/                      L4 library models (spec 033)
    Check/                       the model checker (spec 050)
    Logic/                       program logic, property library, tactics (spec 051)
    Effects/                     effect analysis (spec 052)
    React/                       React facts and their proofs (spec 053)
    Run/                         command-line entry points of the Lean side (runner, checker)
  crates/                        the Rust workspace (FR5)
    front/                       the TypeScript front end (spec 040)
    notation/                    transcription tools: spec text ↔ notation, generation of Lean (spec 010)
    conformance/                 test262, WPT, Node, TypeScript-emit and React runners (spec 004)
    differential/                program generators and the drivers for Node, Chromium, Firefox (spec 004)
    report/                      reading checker and runner output for humans and agents (spec 041)
  xtask/                         `cargo xtask` (FR6)
  spec-data/                     the transcriptions: ecma262/, dom/, html/, fetch/, url/, encoding/,
                                 webidl/, node/ (spec 010, 020, 021)
  tests/                         our own cases, one directory per spec (tests/013-built-ins/…)
  external/                      fetched upstreams (git-ignored; FR7)
```

## Requirements

- **FR1 — The layout above.** *(review)* Directories MUST follow the layout above; a new top-level directory is a spec change. Each Lean directory is one Lake library with a one-line purpose in `lakefile.toml`.
- **FR2 — Library dependencies form a fixed graph.** Each Lean library MUST import only the libraries listed for it here; `cargo xtask deps` fails on any other import:
  - `Ecma`: none (Lean core and `Std` only).
  - `EcmaEngine`, `EcmaParse`, `Host`: `Ecma` and the ones before them in this list.
  - `Web`, `Node`: `Host` and below.
  - `Compiled`: `Web`, `Node` and below (it is generic over the model, so it does not import `Fast`).
  - `Fast`: `EcmaEngine` and below (a second concrete model, refined to the first).
  - `Closure`: `Compiled`, `EcmaParse` and below.
  - `Models`: `Closure`, `Fast` and below.
  - `Check`, `Logic`: any library above.
  - `Effects`: `Logic` and below. `React`: `Effects`, `Models` and below.
  - `Run`: any library.
- **FR3 — Lean version.** The workspace MUST pin one Lean release in `lean-toolchain` and build with it and with slean's toolchain for that release; both are part of the cycle on `main` (spec 004 FR10). Moving to a new release is one commit that moves everything.
- **FR4 — Dependencies.** L0 through L3 (`Ecma` to `Fast`) MUST depend on Lean's core and `Std` only. Proof libraries (`Logic`, `Effects`, `React`) MAY depend on published Lean libraries that are pinned in `lake-manifest.json` and listed in spec 005 FR1 (for example iris-lean, FloatLib), each with its license recorded.
- **FR5 — Rust workspace.** Tools MUST be crates in one Cargo workspace with a pinned toolchain (`rust-toolchain.toml`) and `Cargo.lock` committed. `#![forbid(unsafe_code)]` in every crate.
- **FR6 — `cargo xtask` is the one command line.** It MUST provide at least:
  - `spec-check` (specs/README.md), `deps` (FR2), `public-check` (FR9);
  - `fetch` (FR7), `gen` (regenerate everything generated; FR8), `build`;
  - `conformance <suite> [slice]` for `test262`, `wpt`, `node`, `ts-emit`, `react`, `npm` (spec 004);
  - `differential <target>` for `node`, `chromium`, `firefox` (spec 004 FR6);
  - `axioms` (spec 005 FR2), `replay` (`leanchecker` on every module; spec 005 FR3);
  - `pre-push` (format, the checks above that are fast, a type check of every target, the commit message rules of spec 002 FR7 and FR15), `full-check` (`--landing`, `--cycle`, `--release`; spec 004 FR10), `land`;
  - `bench <scenario>` (spec 004 FR12), `layers --check` (spec 001 FR1).
  Each subcommand has a `--help` that names the spec requirement it serves.
- **FR7 — Pinned upstreams.** Every upstream input (ECMA-262, test262, WPT and the WHATWG standards, Node and its tests, React, TypeScript and its test baselines, the npm corpus) MUST be listed in `external.toml` with its repository, commit and license, and fetched by `cargo xtask fetch` into `external/`. Nothing is fetched from a moving branch at build or test time. Moving a pin is one commit that updates the expectations it changes.
- **FR8 — Generated code.** Generated files MUST live in `Gen/` directories, MUST NOT be edited by hand, and MUST be byte-for-byte reproducible by `cargo xtask gen` from `spec-data/` and `external/`. Generated Lean is not committed; `cargo xtask gen --check` verifies that generation is deterministic and that the transcription round-trips (spec 010 FR3).
- **FR9 — The public check.** `cargo xtask public-check` MUST refuse added lines, file names and commit messages that contain an entry of a private word list read from a path outside the repository, and MUST refuse to run without that list rather than pass.
- **FR10 — GitHub Actions only for releases.** *(review)* No general CI on GitHub: checks run through `cargo xtask` on project machines, and the cycle on `main` runs there (spec 004 FR10). GitHub Actions MAY be used to publish a release.
- **FR11 — Every check runs from a clean clone.** `git clone` then `cargo xtask fetch && cargo xtask full-check --landing` MUST work on a fresh Linux machine with only the pinned Rust and Lean toolchains installed (Node, Chromium and Firefox are fetched by `xtask fetch` for the differential targets, at pinned versions).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: layout` | review |
| FR2 | `TODO xtask deps` | integration |
| FR3 | `TODO xtask full-check --cycle` builds with both toolchains | integration |
| FR4 | `TODO xtask deps --external` (lists Lake packages per library, fails on one not allowed) | integration |
| FR5 | `TODO xtask pre-push` (checks `forbid(unsafe_code)` in every crate) | integration |
| FR6 | `TODO xtask_help_names_specs` | unit |
| FR7 | `TODO xtask fetch --verify` (every input at its pinned commit, no network at test time) | integration |
| FR8 | `TODO xtask gen --check` | integration |
| FR9 | `TODO public_check_refuses_listed_words`, `TODO public_check_refuses_without_list` | unit |
| FR10 | `review: .github/ holds release workflows only` | review |
| FR11 | `TODO xtask full-check --landing` on a fresh machine, monthly | integration |

## Decision log

### DEC-1 — Pinned manifest instead of git submodules *(proposed)*

Upstreams are fetched by `cargo xtask fetch` from `external.toml` rather than kept as git submodules: one place lists every input with its license, a pin moves in one reviewed line, and fetching can verify hashes. Proposed Dec 28 2026.

### DEC-2 — Generated Lean is not committed *(proposed)*

The transcription produces tens of thousands of lines of Lean; committing it would turn every transcription edit into a huge diff and invite hand edits. `cargo xtask gen` regenerates it deterministically, and the build depends on it. Proposed Dec 28 2026.

### DEC-3 — One Lake workspace with libraries by layer *(proposed)*

One workspace with one library per layer keeps imports checkable (FR2) and lets the cycle build each layer alone. Separate repositories per layer were rejected: the layers change together while the project is young. Proposed Dec 28 2026.

## Open questions

- **OQ1 — Lean release.** Which release to pin first (spec 001 OQ2).
- **OQ2 — Machines.** Which machines run the cycle on `main`, and how many agents run at once (spec 006 FR4).

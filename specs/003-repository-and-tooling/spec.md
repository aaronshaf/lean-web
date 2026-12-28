**ID**: `003-repository-and-tooling` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002

# Repository and tooling

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Where everything lives, how it builds, and the one command line (`cargo xtask`) every contributor and agent uses. A new agent should be able to clone, run one command, and know what is red.

## Layout

```
lean-web/
  README.md  AGENTS.md  DIFFERENCES.md  LICENSE
  Cargo.toml  Cargo.lock  rust-toolchain.toml  rustfmt.toml  .cargo/config.toml
                                 the Rust workspace and the `cargo xtask` alias (FR5, FR6)
  specs/                         the specs (this directory's README explains them)
  docs/                          explanations, prior art, spec issues found (docs/spec-issues/)
  external.toml                  every upstream input and its versions, each pinned (FR7)
  versions.toml                  version sets: one version of each input; `latest` is the default (FR12)
  lakefile.toml  lake-manifest.json  lean-toolchain
                                 the Lean workspace, with no packages (FR3, FR4)
  lean/
    Ecma/                        L0 language: notation, the transcription's generated code (Gen/),
                                 abstract model and laws, machine, lowering (spec 010, 011)
    EcmaEngine/                  L0 concrete model: binary64, UTF-16, BigInt, stores (spec 011, 012)
    EcmaParse/                   the parser and early errors (spec 015)
    Host/                        host interface, choices, causes, effects, the minimal test host (spec 014)
    Web/                         the browser environment (spec 020): Css/ and Layout/ (spec 022), Graphics/
                                 (spec 023), Apis/ (spec 024), Gpu/ (spec 026), Media/ (spec 027), Security/
                                 (spec 029)
    Node/                        the Node environment (spec 021)
    Intl/                        ECMA-402 (spec 017)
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
    versions/                    reads external.toml and versions.toml: which version of each input a
                                 set names, and where it is (FR7, FR12)
    front/                       the TypeScript front end (spec 040)
    notation/                    transcription tools: spec text ↔ notation, generation of Lean (spec 010)
    conformance/                 test262, WPT, Node, TypeScript-emit and React runners (spec 004)
    differential/                program generators and the drivers for Node, Chromium, Firefox (spec 004)
    report/                      reading checker and runner output for humans and agents (spec 041)
  xtask/                         `cargo xtask` (FR6)
  subprojects/                   the sub-projects, a folder each (spec 060): unicode/, compression/, crypto/,
                                 fonts/, raster/, images/, shaders/, codecs/, net/, wasm/; each with its
                                 README.md, specs/, lean/, spec-data/ and tests/
  spec-data/                     the transcriptions, one directory per version: ecma262/<edition>/,
                                 html/<version>/, dom/, fetch/, streams/, url/, encoding/, webidl/, …
                                 (spec 010, 020)
  tests/                         our own cases, one directory per spec (tests/013-built-ins/…)
  external/                      fetched upstreams (git-ignored; FR7)
```

## Requirements

- **FR1 — The layout above.** *(review)* Directories MUST follow the layout above; a new top-level directory is a spec change. Each Lean directory is one Lake library with a one-line purpose in `lakefile.toml`.
- **FR2 — Library dependencies form a fixed graph.** Each Lean library MUST import only the libraries listed for it here; `cargo xtask deps` fails on any other import:
  - The standalone sub-projects (spec 060): `Unicode`, `Compression`, `Crypto`, `Raster` and `Wasm`: none (Lean core and `Std` only). `Fonts`: `Unicode`, `Compression`, `Raster`. `Codecs`: `Raster`. `Images`: `Compression`, `Raster`, `Codecs`. `Shaders`: `Raster`. `Net`: `Compression`, `Crypto`. Each may also import the notation's Lean types once they are a library of their own, `Notation` (spec 060 FR2). Their modules are in their folders, `subprojects/<name>/lean/<Lib>/` (spec 060 FR1).
  - `Protocol`: none. It holds the JSON value with its reader and printer and the loop of a batch runner (spec 004 FR18), written once (spec 002 FR6). `Host`, `Run` and the runner executables of the sub-projects (each in its folder, beside its library) may import it; a sub-project's own library MUST NOT. The modules of such an executable are `<Lib>.Run.*`, which nothing else imports.
  - `Ecma`: none (Lean core and `Std` only).
  - `EcmaEngine`, `EcmaParse`, `Host`: `Ecma`, `Unicode` and the ones before them in this list.
  - `Intl`: `Host` and below.
  - `Web`, `Node`: `Host`, `Intl` and below, and every standalone sub-project.
  - `Compiled`: `Web`, `Node` and below (it is generic over the model, so it does not import `Fast`).
  - `Fast`: `EcmaEngine` and below (a second concrete model, refined to the first).
  - `Closure`: `Compiled`, `EcmaParse` and below.
  - `Models`: `Closure`, `Fast` and below.
  - `Check`: any library above.
  - `Logic`: `Check` and below (a finished check proves the statement: spec 050 FR10, spec 051 FR8).
  - `Effects`: `Logic` and below. `React`: `Effects`, `Models` and below.
  - `Run`: any library.
- **FR3 — Lean version.** The workspace MUST pin the latest published stable Lean release in `lean-toolchain` and build with it, and also with slean's toolchain for that release once slean supports it; both are part of the cycle on `main` (spec 004 FR10). Moving to a new release is one commit that moves everything.
- **FR4 — Only Lean's own library (DEC-4).** Every Lean library MUST use only what ships with the pinned Lean toolchain: `Init` (imported by default), `Std`, and `Lean` (only in modules under a `Meta/` or `Tactic/` directory, for tactics and code generation). There MUST NOT be any Lake package dependency (no Mathlib, Batteries, Aesop or any other package): `lake-manifest.json` lists no packages.
- **FR5 — Rust workspace.** Tools MUST be crates in one Cargo workspace with a pinned toolchain (`rust-toolchain.toml`) and `Cargo.lock` committed. `#![forbid(unsafe_code)]` in every crate.
- **FR6 — `cargo xtask` is the one command line.** It MUST provide at least:
  - `spec-check` (specs/README.md), `deps` (FR2), `public-check` (FR9);
  - `fetch` (FR7), `gen` (regenerate everything generated; FR8), `build`;
  - `conformance <suite> [slice]` for `test262`, `wpt`, `node`, `ts-emit`, `react`, `npm` (spec 004);
  - `differential <target>` for `node`, `spidermonkey`, `javascriptcore`, `chromium`, `firefox` (spec 004 FR6);
  - `profiles` (what each profile prints, and its engine; spec 002 FR1, spec 012 FR8);
  - `axioms` (spec 005 FR2), `replay` (`leanchecker` on every module; spec 005 FR3);
  - `pre-push` (format, the checks above that are fast, a type check of every target, the commit message rules of spec 002 FR7 and FR15), `full-check` (`--landing`, `--cycle`, `--release`; spec 004 FR10), `land`;
  - `bench <scenario>` (spec 004 FR12), `layers --check` (spec 001 FR1).
  Each subcommand has a `--help` that names the spec requirement it serves.
- **FR7 — Pinned upstreams, latest published by default.** Every upstream input (ECMA-262, test262, the web standards of spec 020, WPT, Node and its tests, React and its tests, TypeScript and its test baselines, the bundlers of spec 040 FR11, the npm corpus, Unicode, the time zone database, Chromium, Firefox, WebKit, the shells of SpiderMonkey and JavaScriptCore) MUST be listed in `external.toml` with one or more versions, each with where it comes from, its exact release or commit, its hash and its license, and fetched by `cargo xtask fetch` into `external/<input>/<version>/`. The default version of each input MUST be its latest published version:
  - ECMA-262: the latest published edition;
  - each WHATWG standard: its latest published Review Draft; each W3C standard: its latest published version;
  - Node, React, TypeScript, the bundlers, Chromium, Firefox, WebKit, SpiderMonkey's shell, and Lean (FR3): the latest stable release;
  - JavaScriptCore's shell, which has no releases: the newest build on the day the default moves;
  - Unicode and the time zone database: the latest published version;
  - test262 and WPT, which have no releases: the newest commit on the day the default moves (spec 004 FR16).
  Nothing is fetched from a moving branch at build or test time. `cargo xtask fetch --latest` MUST report every input whose default is no longer its latest published version. An input whose server does not keep its versions says so in `external.toml` (`kept-for`): only such a one may be missing, and a check that wants it MUST say that it goes without it. An input that never changes, such as an RFC, says why (`latest = { fixed = "<why>" }`), and one that people read and no command does (`read-by = "people"`) is only fetched when it is named.
- **FR8 — Generated code.** Generated files MUST live in `Gen/` directories, MUST NOT be edited by hand, and MUST be byte-for-byte reproducible by `cargo xtask gen` from `spec-data/` and `external/`. Generated Lean is not committed; `cargo xtask gen --check` verifies that generation is deterministic and that the transcription round-trips (spec 010 FR3).
- **FR9 — The public check.** `cargo xtask public-check` MUST refuse added lines, file names and messages of any commit of the branch, and of what is not committed yet, that contain an entry of a private word list read from a path outside the repository, and MUST refuse to run without that list rather than pass. `--history` MUST do the same for every commit there is. Strings that are public although an entry matches in them are listed in `xtask/public.toml`, each with its reason; a match passes only inside such a string standing by itself.
- **FR10 — GitHub Actions only for releases.** *(review)* No general CI on GitHub: checks run through `cargo xtask` on project machines, and the cycle on `main` runs there (spec 004 FR10). GitHub Actions MAY be used to publish a release.
- **FR11 — Every check runs from a clean clone.** `git clone` then `cargo xtask fetch && cargo xtask full-check --landing` MUST work on a fresh Linux machine with only the pinned Rust and Lean toolchains installed (Node, Chromium, Firefox and WebKit are fetched by `xtask fetch` for the differential targets, at the version set's versions).
- **FR12 — Version sets.** `versions.toml` MUST name version sets, each picking one version of every input in `external.toml`. Where the engines bring an input themselves in another version (the Unicode Character Database today), `[<set>.profiles]` names that version, and what answers for a profile uses it (spec 012 FR8). `latest`, made of the default versions of FR7, MUST always exist and is what every command uses unless given `--versions <set>`. A user project MAY name a version set or override single inputs (`node = "22"`) in its configuration (spec 041 FR12).
- **FR13 — A version is data, not a fork.** Adding a version of an input MUST add only that version's data and records: its transcription directory (spec 010 FR9, spec 020 FR1), its expectations files (spec 004 FR5), its release record where behavior is not data (spec 021 FR14, spec 053 FR7), and its entry in `external.toml`. Code MUST NOT compare version numbers outside those records; in Rust and Lean code, a string naming a version of `external.toml` MAY appear only in tests and in files named `Release.lean` (what differs between releases of a program) or `Editions.lean` (the editions the Lean side holds). Moving a default to a newly published version is one commit that adds the version, makes it the default and updates the expectations it changes; an older version stays until a decision removes it. `cargo xtask versions --check` MUST build and test every listed version set.
- **FR14 — Standards' text keeps its own license (DEC-6).** Text copied from a standard (the layout sidecars of spec 010, the standards' own sources) MUST live under `spec-data/<standard>/<version>/` (in a sub-project, its own `spec-data/`, spec 060 FR1) with that standard's copyright notice and license in a `LICENSE.md` there, and nothing else in the repository MAY contain it. The README MUST say the repository is MIT except `spec-data/`. Data or algorithms taken from an implementation rather than a standard (an engine's rasterizer, a decoder's inverse DCT, the modes of a font engine's interpreter) MUST come only from implementations whose licenses allow it (BSD, MIT, Apache 2.0, zlib, the FreeType License, the PSF License, the Unicode License), with their notices in `spec-data/<implementation>/<version>/LICENSE.md` and whatever else their license asks (the PSF License asks for a brief summary of the changes made); a closed implementation MUST only be compared with, never transcribed.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: layout`; `links_lead_somewhere` (what a page links to is where it says) | review, unit |
| FR2 | `xtask deps`; `the_graph_is_the_specs`, `imports_outside_the_graph_are_refused` | integration, unit |
| FR3 | `TODO xtask full-check --cycle` builds with both toolchains | integration |
| FR4 | `xtask deps --external` (fails when `lake-manifest.json` lists a package, or a module imports from outside `Init`, `Std` and `Lean`); `external_code_is_refused` | integration, unit |
| FR5 | `xtask pre-push` (checks `forbid(unsafe_code)` in every crate); `crates_forbid_unsafe_code` | integration, unit |
| FR6 | `xtask_help_names_specs` | unit |
| FR7 | `xtask fetch --verify` (every input at its pinned version, no network at test time); `xtask fetch --latest`; `newest_versions_are_found`, `tree_hash_covers_paths_and_contents`, `incomplete_pins_are_refused`, `only_what_is_not_kept_may_be_gone`, `texts_are_for_people_and_can_be_fixed` | integration, unit |
| FR8 | `xtask gen --check`; `generators_exist_and_write_ignored_files`, `only_unowned_generated_files_are_left_over`, `a_crate_says_that_it_generates`, `generated_files_are_not_committed`, `modules_are_listed_after_they_are_written` | integration, unit |
| FR9 | `public_check_refuses_listed_words`, `public_check_reads_every_commit`, `public_check_reads_the_working_tree`, `public_check_refuses_without_list`, `public_strings_let_only_themselves_pass`, `public_strings_switch_no_entry_off` | unit |
| FR10 | `review: .github/ holds release workflows only` | review |
| FR11 | `xtask full-check --landing` on a fresh machine, monthly | integration |
| FR12 | `versions_toml_has_latest`, `sets_pick_every_input`, `profiles_have_versions_of_their_own`, `cli_takes_versions_flag` | unit |
| FR13 | `xtask versions --check`; `no_version_checks_outside_records` | integration, unit |
| FR14 | `xtask spec-data --check` (every version directory has its LICENSE.md); `spec_data_has_licenses`; `review: README license line` | integration, review |

## Decision log

### DEC-1 — Pinned manifest instead of git submodules

Upstreams are fetched by `cargo xtask fetch` from `external.toml` rather than kept as git submodules: one place lists every input with its license, a pin moves in one reviewed line, and fetching can verify hashes. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Generated Lean is not committed

The transcription produces tens of thousands of lines of Lean; committing it would turn every transcription edit into a huge diff and invite hand edits. `cargo xtask gen` regenerates it deterministically, and the build depends on it. Accepted by vjeux, Dec 28 2026.

### DEC-3 — One Lake workspace with libraries by layer

One workspace with one library per layer keeps imports checkable (FR2) and lets the cycle build each layer alone. Separate repositories per layer were rejected: the layers change together while the project is young. Accepted by vjeux, Dec 28 2026.

### DEC-4 — No Mathlib, no packages

vjeux, Dec 28 2026: "do we need mathlib? if not, let's not use it. Just use the prelude". Nothing in the plan needs Mathlib. Binary64 numbers are integers times powers of two, so their arithmetic, rounding and conversions are integer computations, and the spec's exact mathematical values are rational (spec 012 FR1). The proofs are about discrete structures (runs, heaps, syntax) and use the tactics in Lean's core (`simp`, `omega`, `grind`, `decide`, `mvcgen`). Without packages, a new Lean release can be adopted as soon as it is out, builds stay fast, and nothing outside the toolchain is trusted. "The prelude" is read as what ships with the toolchain: `Init`, `Std`, and `Lean` for tactics. What the project needs beyond it (exact binary64, a separation logic) is written here.

### DEC-5 — Latest published versions, side by side

vjeux, Dec 28 2026: "pins: let's use the latest published version for each. Can we make it modular so that different versions can be swapped easily?" Defaults follow FR7, and versions live side by side as data (FR12, FR13). The WHATWG standards are living standards; their published versions are the Review Drafts the WHATWG publishes every six months.

### DEC-6 — Standards' text under their own licenses

The byte-for-byte round trip (spec 010 FR3) needs each standard's headings, notes and prose in the repository. That text stays under its standard's copyright notice and license, kept beside it in `spec-data/` (FR14), while everything the project writes is MIT, as vjeux chose. Proposed by the notation agent; coordinator's decision, Dec 28 2026.

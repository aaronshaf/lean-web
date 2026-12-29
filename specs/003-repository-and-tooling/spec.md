**ID**: `003-repository-and-tooling` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002

# Repository and tooling

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Where everything lives, how it builds, and the one command line (`cargo xtask`) every contributor and agent uses. A new agent should be able to clone, run one command, and know what is red.

## Layout

```
lean-web/
  README.md  AGENTS.md  DIFFERENCES.md  LICENSE  .gitignore
  Cargo.toml  Cargo.lock  rust-toolchain.toml  rustfmt.toml  .cargo/config.toml
                                 the Rust workspace and the `cargo xtask` alias (FR5, FR6)
  specs/                         the specs (this directory's README explains them)
  docs/                          pages for people, some of which checks read (FR15)
  external.toml                  every upstream input and its versions, each pinned (FR7)
  versions.toml                  version sets: one version of each input; `latest` is the default (FR12)
  lakefile.toml  lake-manifest.json  lean-toolchain
                                 the Lean workspace, with no packages (FR3, FR4)
  lean/
    Protocol/                    JSON, and the loop of a program that answers line by line (spec 004 FR18)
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
    units/                       what the readers of texts share: units, the sentences that bind, and what the
                                 repository cites and quotes (spec 004 FR25)
    rfc-text/                    reads RFCs, and says which of their sections the libraries have (spec 004 FR25)
    pdf-text/                    reads the text of PDFs and their sections, and says the same of them (spec 004 FR25)
    unicode/                     Lean tables from the Unicode Character Database (spec 012 FR6)
    conformance/                 what every suite shares, and the runner of each: test262, then WPT, Node,
                                 TypeScript's emit, React and npm packages (spec 004)
    differential/                programs that a grammar writes, their comparison with the engines, and what
                                 each profile prints (spec 004 FR6, FR20)
    numbers/                     Number arithmetic against Node's, an operation at a time (spec 012 FR10)
    report/                      reading checker and runner output for humans and agents (spec 041)
  xtask/                         `cargo xtask` (FR6), and what it reads: landing.toml, the landing map (spec 004
                                 FR10); public.toml (FR9); literals.toml (spec 002 FR17); coverage.toml (spec 004 FR25); readmes.toml
                                 (FR19); lean/, the programs behind `axioms` and `compare-builds`
  subprojects/                   the sub-projects, a folder each (spec 060): unicode/, compression/, crypto/,
                                 fonts/, raster/, images/, shaders/, codecs/, net/, wasm/; each with its
                                 README.md, specs/, lean/, spec-data/ and tests/
  spec-data/                     the transcriptions, one directory per version: ecma262/<edition>/,
                                 html/<version>/, dom/, fetch/, streams/, url/, encoding/, webidl/, …
                                 (spec 010, 020)
  tests/                         our own cases, one directory per spec (tests/013-built-ins/…), and
    expectations/<suite>/        what is expected of each suite, its budgets and its skip list (spec 004 Annex A)
    profiles/                    programs with what each profile prints (spec 004 FR20)
  external/                      fetched upstreams (git-ignored; FR7)
  target/  .lake/                what cargo, Lake and the tools write (git-ignored; Annex C)
```

## Requirements

- **FR1 — The layout above.** *(review)* Directories MUST follow the layout above; a new top-level directory is a spec change. Each Lean directory is one Lake library with a one-line purpose in `lakefile.toml`, and each directory of `crates/` is one crate with a purpose above. What only a sub-project needs is in its folder (spec 060 FR1).
- **FR2 — Library dependencies form a fixed graph.** Each Lean library MUST import only the libraries listed for it here; `cargo xtask deps` fails on any other import, and on one of a module that is not there:
  - The standalone sub-projects (spec 060): `Unicode`, `Compression`, `Crypto`, `Raster` and `Wasm`: none (Lean core and `Std` only). `Fonts`: `Unicode`, `Compression`, `Raster`. `Codecs`: `Raster`, `Compression`. `Images`: `Compression`, `Raster`, `Codecs`. `Shaders`: `Raster`. `Net`: `Compression`, `Crypto`. Each may also import the notation's Lean types once they are a library of their own, `Notation` (spec 060 FR2). Their modules are in their folders, `subprojects/<name>/lean/<Lib>/` (spec 060 FR1).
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

  A module MUST NOT have the name of a directory that has modules (`X.lean` beside `X/`): `leanchecker`, which replays a module (spec 005 FR3), takes a name for the beginning of names, and would check all of them with it. A module of test cases, which holds others to something for the inputs that it names, ends in `Test`, or in a sub-project is in `<Lib>.Test.*`, and only other such modules import it; theorems about all inputs are no test cases.
- **FR3 — Lean version and toolchain.** The workspace MUST pin, in `lean-toolchain`, the latest published slean release for the latest published stable Lean release (`vjeux/slean:v<lean>-slean.<release>`), and build with it (DEC-8). Every module MUST also be built from the sources and checked by stock Lean of the same version, an input that `external.toml` pins, so that soundness rests on stock Lean's kernel and not on slean's (spec 005 FR11). Moving to a new release of either is one commit that moves everything, and `files` MUST refuse a toolchain that builds with another version of Lean than a version set checks with. Since the agents' machines cannot reach GitHub, the coordinator brings both to the shared inputs: slean as elan has it, and stock Lean like any other input (FR7). A slowdown or a fault that the slean toolchain shows on this repository, and stock Lean does not, MUST be reported to slean's coordinator with a case that reproduces it from this public repository (DEC-8).
- **FR4 — Only Lean's own library (DEC-4).** Every Lean library MUST use only what ships with the pinned Lean toolchain: `Init` (imported by default), `Std`, and `Lean` (only in modules under a `Meta/` or `Tactic/` directory, for tactics and code generation). A module MUST NOT be a `prelude`, which does without `Init`: it could give the names of Lean's library another meaning, `False` and the axioms among them. There MUST NOT be any Lake package dependency (no Mathlib, Batteries, Aesop or any other package): `lake-manifest.json` lists no packages.
- **FR5 — Rust workspace.** Tools MUST be crates in one Cargo workspace with a pinned toolchain (`rust-toolchain.toml`) and `Cargo.lock` committed. `#![forbid(unsafe_code)]` in every crate. The format of `rustfmt.toml` and `clippy` with every warning refused are part of every landing that touches Rust.
  - **Crates from outside.** A dependency MUST be listed here, with a license that lets it into an MIT project (MIT, Apache 2.0, BSD, ISC, zlib, Unicode), and the commit that adds it says why the standard library is not enough: `anyhow` (errors with their context), `serde`, `serde_json` and `toml` (the formats of Annexes B and C), `sha2` (the hashes of FR7), `zip` (archives that `tar` does not unpack, and the sheets of corrections that NIST only gives in the format of Office Open XML), `flate2` (an input that its server only gives compressed, in gzip, and the streams of PDFs).
  - **Reference programs in C and C++** (a rasterizer, a shaper, a decoder that ours is compared with) MUST be built from pinned sources by the crate that uses them, with the machine's compiler, into `target/`, as programs of their own, and only in the cycle and by hand. A landing uses their results on a small corpus, which are kept in `tests/`.
- **FR6 — `cargo xtask` is the one command line.** Every check and every tool of the repository MUST be a command of `cargo xtask`, and the commands MUST be those of Annex A with the arguments given there. For all of them:
  - `--help` says what each argument is and which requirements the command serves. An argument that is not declared is an error (spec 002 FR13).
  - They work from any directory of the checkout, on what is checked out, with changes that are not committed yet, unless Annex A says otherwise.
  - The exit status is 0 when what was asked for holds, 1 when the command ran and found something wrong, and 2 when it could not run, or could not do all of it.
  - What is wrong is printed as `<path>:<line>: <message>`, and every check prints how much it looked at, so that one that looked at nothing is seen.
  - A check made of others runs them all, also after one has failed, and ends with a table: how each ended, how long it took, and its largest process with its memory.
  - None writes into the checkout except `gen`, `fetch` and `versions`, into places that git ignores, and the options whose purpose is to write what gets committed, `--update`, `corpus --pick`, `conformance wpt --record`, `fetch --pin` and `spec-check --whole-names`, each into the files that it is about. Results, logs and finds go to `target/` (Annex C).
  - Only `fetch`, `versions` (which fetches the inputs of every set), `corpus`, `conformance wpt --record` (which runs the suite's own server) and `land` use the network, besides cargo and elan for what `Cargo.lock` and the toolchain files pin. `curl` and `git` take a proxy from the environment as they always do.
  - What runs at once is as much as there are processors, and as the free memory holds, counting what a container still leaves. `LEAN_WEB_MEMORY=<megabytes>` says that there is less.
  - `--versions <set>` names the version set where a command reads one (FR12), and `--base <rev>` the commit that a branch is compared with, which is where it left `origin/main` unless said.

  Somebody who uses lean-web on their own program needs none of this: their command line is `lean-web` (spec 041).
- **FR7 — Pinned upstreams, latest published by default.** Every upstream input (standards, conformance suites and test vectors, engines and browsers, Node, React, TypeScript, the bundlers of spec 040 FR11, the npm corpus, reference implementations, fonts and media files that tests use, and data such as Unicode's and the time zones) MUST be listed in `external.toml` in the form of Annex B, with one or more versions, each with where it comes from, its exact release or commit, its hash and its license, and fetched by `cargo xtask fetch` into `external/<input>/<version>/`. A version comes by https only, is put in place only when all of it is there and has the hash, and is never changed afterwards. One that somebody has put there by hand, on a machine that cannot fetch it, is taken when it has the hash. Whoever reads one MUST be told when the hash that it had when it came is not what `external.toml` says, for a pin can get more files under the same version. One that does not come, or is not what was pinned, fails `fetch` and keeps no other one from coming, and a server that says nothing MUST be given up. The default version of each input MUST be its latest published version:
  - ECMA-262: the latest published edition;
  - each WHATWG standard: its latest published Review Draft; each W3C standard: its latest published version;
  - Node, React, TypeScript, the bundlers, Chromium, Firefox, WebKit, SpiderMonkey's shell, and Lean (FR3): the latest stable release;
  - JavaScriptCore's shell, which has no releases: the newest build on the day the default moves;
  - Unicode and the time zone database: the latest published version;
  - test262 and WPT, which have no releases: the newest commit on the day the default moves (spec 004 FR16);
  - the W3C's registry of performance entry types: its editor's draft, since its only dated version (2019) lacks entry types that HTML uses (`visibility-state`);
  - an RFC never changes; a draft of the IETF: its latest revision;
  - Compositing and Blending Level 2 and CSS Shapes Module Level 2, which the W3C has not published yet, and every other text that its makers only keep in a repository (drafts of community groups, a WHATWG standard without a Review Draft): the editors' draft, at the newest commit on the day the default moves.
  Every text that a spec's Scope names MUST have an entry, for no text can be read or counted before it is there (spec 002 FR18): `cargo xtask spec-check --inputs` finds the texts by their titles in the W3C's list of web specifications or by their numbers, and names each that is missing with its address, and each item of a Scope that is about no text it knows. For a text that neither has, the Scope names the input: XPath 1.0 (`xpath-1`). `cargo xtask fetch --pin` MUST write the entry of a text whose makers publish in one of the ways above, with what its newest version says of itself, its license among it; it MUST write nothing for a text whose title, version or license it does not find.
  Nothing is fetched from a moving branch at build or test time. `cargo xtask fetch --latest` MUST report every input whose default is no longer its latest published version. An input whose server does not keep its versions says so in `external.toml` (`kept-for`): only such a one may be missing, and a check that wants it MUST say that it goes without it. A text MUST be all of it: what its sources include, and the pages and the data that its pages link beside them, are there too, or its entry says why each is left out (`without`). Pictures, examples and what a build makes are left aside. `fetch` and `fetch --verify` refuse a text with a part that is missing without a word, and `fetch --pin` says what it did not bring. A version keeps its name when more of a text is pinned, so a command that asks for an input whose tree is not the pinned one, by the hash beside it, MUST be told to fetch it again. An input that never changes, such as an RFC, says why (`latest = { fixed = "<why>" }`), and one that people read and no command does (`read-by = "people"`) is only fetched when it is named.
- **FR8 — Generated code.** Generated files MUST live in `Gen/` directories, MUST NOT be edited by hand, and MUST be byte-for-byte reproducible by `cargo xtask gen` from `spec-data/` and `external/`. Generated Lean is not committed; `cargo xtask gen --check` verifies that generation is deterministic and that the transcription round-trips (spec 010 FR3). A generator is a crate with one program: `<package> gen` writes, `<package> gen --check` checks what it has written, and `<package> gen --coverage`, for one that transcribes a standard, lists the clauses that the standard has and says which are not transcribed; each exits as FR6 says. Each writes one or more `Gen/` directories that no other writes, all generators at the same time, and `cargo xtask gen` removes what none of them writes, such as the files of another branch. Each says which inputs it reads to write, and `test-knowledge` MUST refuse one that writes something else, or nothing, where it finds only those. So whoever builds a library MUST need no other input than what it, and what it imports, is generated from: `cargo xtask fetch --to-build <library>` brings these alone, and `cargo xtask build <library>` runs no other generator.
- **FR9 — The public check.** `cargo xtask public-check` MUST refuse added lines, file names and messages of any commit of the branch, and of what is not committed yet, that contain an entry of a private word list read from a path outside the repository (Annex B; the environment variable `LEAN_WEB_PRIVATE_WORDS` names it), and MUST refuse to run without that list rather than pass. Authors and committers count as part of the message, and binary files are read as text. A finding names the line of the list, never the entry. `--history` MUST do the same for every commit there is. Strings that are public although an entry matches in them are listed in `xtask/public.toml`, each with its reason; a match passes only inside such a string standing by itself.
- **FR10 — GitHub Actions only for releases.** *(review)* No general CI on GitHub: checks run through `cargo xtask` on project machines, and the cycle on `main` runs there (spec 004 FR10). GitHub Actions MAY be used to publish a release.
- **FR11 — Every check runs from a clean clone.** `git clone` then `cargo xtask fetch && cargo xtask full-check --landing` MUST work on a fresh Linux machine with only the pinned Rust and Lean toolchains installed (Node, Chromium, Firefox and WebKit are fetched by `xtask fetch` for the differential targets, at the version set's versions). `docs/building.md` MUST say what such a machine needs besides them: the system, its programs, and the memory, the disk and the time that the check takes.
- **FR12 — Version sets.** `versions.toml` MUST name version sets, each picking one version of every input in `external.toml`. Where the engines bring an input themselves in another version (the Unicode Character Database today), `[<set>.profiles]` names that version, and what answers for a profile uses it (spec 012 FR8). `latest`, made of the default versions of FR7, MUST always exist and is what every command uses unless given `--versions <set>`. Its form is that of Annex B. A second set, `previous`, MUST exist from M4 on, with the edition of ECMA-262, the Node release line and the React release before those of `latest`, so that FR13 is held by more than one version (nothing runs with a React release before spec 006 M24). A user project MAY name a version set or override single inputs (`node = "22"`) in its configuration (spec 041 FR12).
- **FR13 — A version is data, not a fork.** Adding a version of an input MUST add only that version's data and records: its transcription directory (spec 010 FR9, spec 020 FR1), its expectations files (spec 004 FR5), its release record where behavior is not data (spec 021 FR14, spec 053 FR10), and its entry in `external.toml`. Code MUST NOT compare version numbers outside those records; in Rust and Lean code, a string naming a version of `external.toml` (but for a number of one to three digits, which can be anything) MAY appear only in tests and in files named `Release.lean` (what differs between releases of a program) or `Editions.lean` (the editions the Lean side holds). Moving a default to a newly published version is one commit that adds the version, makes it the default and updates the expectations it changes; an older version stays until a decision removes it. `cargo xtask versions --check` MUST build and test every listed version set.
- **FR14 — Whose words are here, and under which notice (DEC-6, DEC-9).** Text copied from a standard (the layout sidecars of spec 010, the standards' own sources, tables made from them) MUST live under `spec-data/<standard>/<version>/` (in a sub-project, its own `spec-data/`, spec 060 FR1) with that standard's copyright notice and license, word for word, in a `LICENSE.md` there. Outside of `spec-data/`, a comment, a page, a spec or the test of a program that reads the text MAY quote a sentence or a line of it, in quotation marks and with the text and the section that it is from, when that `LICENSE.md` is there; nothing else in the repository MAY contain a standard's words. Only these texts' words are in the repository: those of the W3C and of the WHATWG, ECMA-262 and ECMA-404, the IETF's RFCs and those Internet-Drafts whose "Copyright Notice" is the newer RFCs' word for word (cited with their exact version), NIST's publications, SEC 1 and SEC 2, PKCS #3, version 2 of the ICC's profile format, those under an open license (MIT, BSD, Apache 2.0, CC0, CC BY, zlib, MPL, the Unicode License of Unicode's data files), and the seven of spec 060 DEC-5. **The words of every other text MUST NOT be in the repository, nor in a release (spec 007 FR12):** Unicode's annexes, reports and the chapters of its standard, the ITU's Recommendations, Khronos's specifications, ECMA-402, the proposal of Temporal, the ICC's profile format of 2022, VP9, AV1 and AVIF, Vorbis, WTLS, and those that name no license for their text (GIF89a, ID3v2, EBU Tech 3306, the list of ISO 4217, MS-NLMP, the errata of RFCs, the texts of SM2, SM3 and SM4), the list of ISO 15924, like the ISO/IEC texts that are sold. Those are cited by the numbers of their sections (an erratum by its own number), in our own words where something has to be said; what is generated from one is made from its pinned copy when the project is built, into the ignored `Gen/` directories. A phrasebook has a text's words, and so has a transcription with its sentences: for such a text the committed file names the place of each wording (section, item and step) and a number of its words, says in the notation what they mean, and has none of them; the generator reads the words at that place of the pinned copy, and MUST refuse them when their number is another. A generator that reads such a text and an allowed one MUST NOT put what it makes of both into one module. A text on which nobody has decided counts as one of those. The README MUST say the repository is MIT except `spec-data/` and quoted sentences. Data or algorithms taken from an implementation rather than a standard (an engine's rasterizer, a decoder's inverse DCT, the modes of a font engine's interpreter) MUST come only from implementations whose licenses allow it (BSD, MIT, Apache 2.0, zlib, the FreeType License, the PSF License, the Unicode License), with their notices in `spec-data/<implementation>/<version>/LICENSE.md` and whatever else their license asks, in the same directory (the PSF License asks for a brief summary of the changes made: `CHANGES.md`); a closed implementation MUST only be compared with, never transcribed.
- **FR15 — Pages that checks read.** The pages of `docs/`, and those at the root that rules are about, MUST have the forms of Annex D, and what a page links to in the repository MUST be there.
- **FR16 — The formats.** The files of Annex B MUST be read by one piece of code each, which refuses a key it does not know, an entry that lacks something, and an entry without its reason where one is asked for, and says where. The files of Annex C MUST be written so that a later command can read them without running anything again.
- **FR17 — The Lean workspace.** `lakefile.toml` MUST declare each library with its source directory and every module in it (`globs = ["<Lib>.+"]`), so that no file is left out for want of an import, and each executable with its root module, called `lean-web-<what>`. Our own tools in Lean are no part of it: stock Lean compiles them when a command needs them (`xtask/lean/`). `autoImplicit` is off. A build MUST fail on any warning, `sorry` among them. A module SHOULD take at most 2 GB of memory and a minute to build, and the same to replay. Stock Lean builds each module in a process of its own, and `replay` has one for each; the checks say which took the most. slean builds many modules in one process, so of its build only the whole is known.
- **FR18 — Citations keep their meaning.** Whoever gives a requirement, a decision or an open question another title than it has on `main` MUST change every citation of it in the other files of the repository, or say in a commit of the same branch that they all still mean it: `Citations-hold: spec 022 FR20`. A landing and `pre-push` MUST refuse the branch otherwise, and name each citation that is left. `spec-check --citations` MUST print every citation with the title of what it cites.
- **FR19 — Each system says how it is used from Lean (DEC-10).** A system that has Lean code MUST have a README that tells somebody who does not know the project how to use it from Lean: the `README.md` of a sub-project's folder, and for a system of the main project that of the library which one begins with (`lean/Ecma/` for JavaScript, `lean/Web/` for the web platform, `lean/Node/`, `lean/Intl/`). Its section `Use it from Lean` MUST have what to import, short examples of the main things that the system does, what comes back for input that is wrong, and what is not there yet; an example of a theorem where there is a short one. The root `README.md` MUST say once how a project of one's own takes lean-web in, and have a line for each system with its README. **A README shows what is there: nothing is built for it.** An example that needs a helper of a few lines has it in the README. Every block marked `lean` in these files MUST be a whole file, its imports first, and what each of its commands prints MUST stand right below the command, as comments, up to the first line that is none. An example that needs a file reads it by a plain name, as somebody would who tries it, and `xtask/readmes.toml` (Annex B) says which one that is. No example MAY have what a proof may not rest on (`axiom`, `sorry`, `native_decide`), what keeps one from the kernel, `partial`, `unsafe`, or an attribute that gives a definition other code, for people copy from it. `cargo xtask readmes` MUST compile every such block with the built libraries, and refuse one that does not compile, that a warning is about, that ends Lean before its last line, that imports a module of ours that is not there, or that prints something else; a landing runs it for the READMEs that it changes and for those that import what it changes. The section comes with the first code of a system that lands, and a commit that changes a name which an example uses changes the example.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `the_layout_names_what_there_is` (every crate, library and file at the root); `review: layout` | unit, review |
| FR2 | `xtask deps`; `the_graph_is_the_specs`, `sub_projects_import_what_the_spec_lists`, `imports_outside_the_graph_are_refused`, `imports_of_what_is_gone_are_refused`, `modules_are_no_directories`, `tests_are_imported_by_nobody` | integration, unit |
| FR3 | `xtask full-check` (builds with what `lean-toolchain` pins, and checks with the stock Lean of `external.toml`); `what_builds_and_what_checks_are_one_version` | integration, unit |
| FR4 | `xtask deps --external` (fails when `lake-manifest.json` lists a package, a module imports from outside `Init`, `Std` and `Lean`, or it is a `prelude`); `external_code_is_refused` | integration, unit |
| FR5 | `xtask pre-push` (checks `forbid(unsafe_code)` in every crate); `crates_forbid_unsafe_code`, `crates_from_outside_are_listed`; `TODO reference_programs_are_built` | integration, unit |
| FR6 | `xtask_help_names_specs`, `the_commands_are_those_of_the_spec` (Annex A against the command table: names, arguments, and which are still to be built), `command_names_are_unique_and_listed`, `options_are_read_as_declared`, `xtask_refuses_unknown_arguments`, `help_lists_every_argument`, `steps_fail_late_and_together`, `a_container_has_its_own_memory`; `TODO xtask assumptions`, `TODO xtask corpus`, `TODO xtask counterexample-replay`, `TODO xtask effects`, `TODO xtask land`, `TODO xtask layers`, `TODO xtask open-points`, `TODO xtask overrides`, `TODO xtask owners`, `TODO xtask replay-determinism`, `TODO xtask web-apis` | unit, integration |
| FR7 | `xtask fetch --verify` (every input at its pinned version, no network at test time); `xtask fetch --latest`; `newest_versions_are_found`, `pages_in_other_encodings_are_read`, `tree_hash_covers_paths_and_contents`, `incomplete_pins_are_refused`, `only_what_is_not_kept_may_be_gone`, `a_suite_can_go_without_what_may_be_gone`, `what_is_left_out_is_no_step`, `what_may_be_gone_is_not_asked_for`, `one_input_keeps_no_other_from_coming`, `what_was_put_there_by_hand_is_read`, `what_is_read_is_what_is_pinned`, `an_old_hash_beside_the_right_files_is_corrected`, `a_suite_does_not_go_without_what_is_here`, `what_cannot_be_looked_up_is_told`, `a_silent_server_is_given_up`, `texts_are_for_people_and_can_be_fixed`, `texts_are_found_in_a_scope`, `what_no_list_has_is_told`, `pinned_texts_are_known`, `a_text_is_known_by_its_whole_name`, `texts_are_whole`, `pinned_texts_are_whole`, `newest_versions_are_pinned`, `pins_are_as_people_write_them`, `a_repository_says_what_is_new`; `TODO xtask spec-check --inputs` (passes: every text of every Scope has its entry); `TODO the npm corpus, w3c/webref and React's documentation are pinned` | integration, unit |
| FR8 | `xtask gen --check`; `generators_exist_and_write_ignored_files`, `only_unowned_generated_files_are_left_over`, `a_generator_writes_in_directories_of_its_own`, `a_crate_says_that_it_generates`, `a_library_needs_its_own_generators`, `patterns_of_nothing_are_refused`, `generated_files_are_not_committed`, `modules_are_listed_after_they_are_written` | integration, unit |
| FR9 | `public_check_refuses_listed_words`, `public_check_reads_every_commit`, `public_check_reads_the_working_tree`, `public_check_refuses_without_list`, `public_strings_let_only_themselves_pass`, `public_strings_switch_no_entry_off` | unit |
| FR10 | `review: .github/ holds release workflows only` | review |
| FR11 | `xtask full-check --landing` on a fresh machine, monthly | integration |
| FR12 | `versions_toml_has_latest`, `sets_pick_every_input`, `profiles_have_versions_of_their_own`, `cli_takes_versions_flag`, `a_line_is_added_to_the_set` | unit |
| FR13 | `xtask versions --check`; `no_version_checks_outside_records` | integration, unit |
| FR14 | `xtask spec-data --check` (every version directory has its LICENSE.md); `spec_data_has_licenses`; `TODO words_are_of_texts_that_may_be_here` (no run of six words of a text whose words are not to be here, names of characters aside; a quotation only where its text's LICENSE.md is); `review: README license line` | integration, review |
| FR15 | `links_lead_somewhere`, `disagreements_names_every_departure`, `corrections_have_a_page_and_fit`; `TODO spec_issues_have_programs`, `TODO xtask open-points --check`, `TODO xtask overrides --check` | unit, integration |
| FR16 | `versions_toml_has_latest`, `sets_pick_every_input`, `profiles_have_versions_of_their_own`, `incomplete_pins_are_refused`, `texts_are_for_people_and_can_be_fixed`, `public_strings_switch_no_entry_off`, `a_sub_project_has_its_own_crates`, `budgets_have_reasons`, `expectations_round_trip`, `the_last_run_can_be_read_again`, `a_run_that_was_cut_off_goes_on`, `runs_go_on_where_they_were_cut_off`, `only_a_commit_goes_on`, `each_comparison_has_a_place_for_its_finds` | unit |
| FR17 | `modules_outside_the_layout_are_refused`; `xtask build`, `xtask replay` (each names what took the most memory) | unit, integration |
| FR18 | `renamed_requirements_are_cited_anew`, `titles_are_compared_with_the_base`, `citations_are_shown_with_titles` | unit |
| FR19 | `xtask readmes` (every block compiles, and prints what stands below its commands); `systems_have_a_readme` (each library with code that one begins with has the section, and the root README a line for it), `examples_of_a_readme_are_found`, `commands_have_the_lines_below_them`, `what_is_printed_is_what_stands_there`, `a_readme_is_written_with_what_is_printed`, `examples_have_nothing_that_is_refused`, `an_example_is_read_to_its_end`, `a_landing_has_the_examples_that_it_reaches`, `examples_name_their_files`; `review: what a README tells somebody who does not know the project, with each system's first landing` | integration, unit, review |

## Decision log

### DEC-1 — Pinned manifest instead of git submodules

Upstreams are fetched by `cargo xtask fetch` from `external.toml` rather than kept as git submodules: one place lists every input with its license, a pin moves in one reviewed line, and fetching can verify hashes. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Generated Lean is not committed

The transcription produces tens of thousands of lines of Lean; committing it would turn every transcription edit into a huge diff and invite hand edits. `cargo xtask gen` regenerates it deterministically, and the build depends on it. Accepted by vjeux, Dec 28 2026. A release's tag carries the generated modules (spec 007 FR12), in a commit that only the release tool makes and that `main` never contains, so neither reason applies there.

### DEC-3 — One Lake workspace with libraries by layer

One workspace with one library per layer keeps imports checkable (FR2) and lets the cycle build each layer alone. Separate repositories per layer were rejected: the layers change together while the project is young. Accepted by vjeux, Dec 28 2026.

### DEC-4 — No Mathlib, no packages

vjeux, Dec 28 2026: "do we need mathlib? if not, let's not use it. Just use the prelude". Nothing in the plan needs Mathlib. Binary64 numbers are integers times powers of two, so their arithmetic, rounding and conversions are integer computations, and the spec's exact mathematical values are rational (spec 012 FR1). The proofs are about discrete structures (runs, heaps, syntax) and use the tactics in Lean's core (`simp`, `omega`, `grind`, `decide`, `mvcgen`). Without packages, a new Lean release can be adopted as soon as it is out, builds stay fast, and nothing outside the toolchain is trusted. "The prelude" is read as what ships with the toolchain: `Init`, `Std`, and `Lean` for tactics. What the project needs beyond it (exact binary64, a separation logic) is written here.

### DEC-5 — Latest published versions, side by side

vjeux, Dec 28 2026: "pins: let's use the latest published version for each. Can we make it modular so that different versions can be swapped easily?" Defaults follow FR7, and versions live side by side as data (FR12, FR13). The WHATWG standards are living standards; their published versions are the Review Drafts the WHATWG publishes every six months.

### DEC-6 — Standards' text under their own licenses

The byte-for-byte round trip (spec 010 FR3) needs each standard's headings, notes and prose in the repository. That text stays under its standard's copyright notice and license, kept beside it in `spec-data/` (FR14), while everything the project writes is MIT, as vjeux chose. Proposed by the notation agent; coordinator's decision, Dec 28 2026.

### DEC-7 — Stock Lean only

vjeux, Dec 28 2026, 17:58 Paris, after asking whether lean-web uses slean or stock Lean: "Okay no worries, keep using stock lean". lean-web builds and checks with stock Lean's toolchain only; slean's toolchain, which FR3 had planned as a second toolchain of the cycle, is not part of any check. Decided by vjeux, Dec 28 2026.

### DEC-8 — slean builds, stock Lean checks

vjeux, Dec 28 2026, 22:08 Paris: "Okay, can you move to slean instead of lean and report any perf issues you see to the slean session so they can fix it". This replaces DEC-7. lean-web builds with slean's toolchain for the same Lean version (FR3), and keeps stock Lean as what builds and checks every theorem too, so the trusted base does not grow (spec 005 FR11, DEC-6, DEC-7). Slowdowns and faults go to slean's coordinator, each with a case that reproduces it from this public repository. Decided by vjeux, Dec 28 2026.

### DEC-9 — Some texts are cited by their numbers only

vjeux, Dec 29 2026, asked whether what is generated and quoted from the texts beyond those of the W3C, the WHATWG, TC39, the RFCs and NIST may go into the repository, with the sentences of Unicode's, the ITU's and Khronos's terms before him: at 21:25 Paris, "You can reference them with their numbers but not write down the original text". So FR14 lists the texts whose words may be here, and every other text is cited by its numbers. The build reads the pinned copies, so what is generated from such a text is held to it as closely as for any other (spec 004 FR25, spec 060 FR12). The seven texts of spec 060 DEC-5 stay as he decided there. That a sentence of the other texts may be quoted beside the Lean that does it, with its text's notice under `spec-data/`, is the coordinator's decision of the same day, from vjeux's words at 16:38: "Please make sure we are matching their specs 1-1, that's the whole point of the project". Decided by vjeux, Dec 29 2026.

### DEC-10 — A README for each system

vjeux, Dec 29 2026, 22:39 Paris: "Can we have a readme for every system to explain how to use them from lean?" So each system says in a README of its own how it is used from Lean (FR19). At 23:22, of code that the coordinator had begun to write so that the examples would be shorter: "I want a readme to show how things work, why are you building a full blown evaluator infrastructure?" So nothing is built for a README. That the examples are compiled and compared at the landings that reach them, and which README a system of the main project has, are the coordinator's decisions of the same day. Decided by vjeux, Dec 29 2026.

## Annex A — The commands

The first cell of a row is the command as its `--help` shows it, and a test holds the two to each other. *Landing* and *cycle* are the checks of spec 004 FR10; the landing map says which changes ask for a command there.

### The commands that there are

| Command | What it does | Where it runs |
|---|---|---|
| `spec-check [--coverage] [--citations] [--whole-names] [--inputs]` | Every spec against the rules of `specs/README.md`, every name in its verification plan (spec 005 FR14), and every citation of a spec, a requirement or a decision anywhere in the repository. `--coverage` prints how the verification of each requirement stands: it resolves, it is to be built, or it is by review. `--citations` prints every citation with the title of what it cites (FR18). `--whole-names` first writes each theorem and test of a verification plan by its whole name, where it is only the end of one, and leaves what fits several. `--inputs` says which texts the specs of spec 006's map are about and `external.toml` does not have (FR7), and exits with 1 while there are any. | every landing, cycle, `pre-push` |
| `files` | What is committed: no script (spec 002 FR2), `forbid(unsafe_code)` in every crate and no unlisted dependency (FR5), nothing generated (FR8), no version named in code (FR13), licenses beside standards' text (FR14), nothing of a sub-project outside its layout (spec 060 FR1), nothing named by a sub-project's crate that is not there (Annex B), no link that leads nowhere (FR15), no expectations file that cannot be read or explains a run by something that does not exist (spec 004 FR5). | every landing, cycle, `pre-push` |
| `deps [--external]` | Every import of every Lean module, those of generated modules too, against the graph of FR2, and that the module is there. With `--external` also that there is no package, and that `Lean` is imported only under `Meta/` and `Tactic/` (FR4). | every landing, cycle, `pre-push` |
| `coverage [--check] [--base <rev>] [--counts <file>] [<subsystem>...]` | How much of every subsystem is done (spec 004 FR25): for each row of spec 006's map the units that its texts have, how many somebody has read once, how many are transcribed and closed, and what is left out; then the constructs that hold units back, largest first, whether each subsystem is complete and what is left of it, the texts that nobody has pinned, those that are sold and held as private copies, and how the runs of every suite are expected to end. With names, the texts of those subsystems and all that they wait for, what their runs say that do not pass, those that are not meant to apart from the others, and which suites and comparisons are to be built. The crates that read texts count them, as their `Cargo.toml` says (Annex B); a text that none reads has a unit for each of its sections. With `--check` it refuses a text in which a unit is not transcribed or closed any more that was at the base, or that its reader does not find any more, by the rules of spec 004 FR25. With `--counts` it writes which units of every text are done, in JSON: `{"done": {"<text> <version>": {"units": ["<name>", …], "transcribed": […], "closed": […]}, …}, "gone": ["<text> <version>", …]}`, where `gone` has the texts that are not on this machine. The check of a later commit asks the program of its base for that, so a field is only ever added. | by hand; `--check` in the landings that can lower a count; the scoreboard, once the cycle keeps it |
| `test-knowledge [--versions <set>]` | That nothing of a test suite is in the libraries (spec 002 FR17). It takes every string, number and list from the code of each module that is no module of test cases, and of what a generator writes the strings, with the numbers and lists of the generator itself, and looks for it in every file of the suites that are fetched and of `tests/`, and in the files' names. What a test has there and no text that is fetched is refused, and so is a string that is the name of a suite, unless `xtask/literals.toml` says where it comes from (Annex B). How it compares is below. | landings that touch Lean, its generators and their data, or tests; cycle |
| `public-check [--base <rev>] [--history]` | FR9, on the commits of the branch and on what is not committed; with `--history` on every commit there is. | `pre-push`, and whoever pushes |
| `fetch [--versions <set>] [--verify] [--latest] [--pin] [--sub-project <name>] [--to-build] [<input>...]` | Brings the inputs of a version set (FR7): the named ones, or those that some command reads, or those that one sub-project cannot be checked without. With `--to-build` the names are libraries, and it brings what they, and what they import, are generated from (FR8): two RFCs for `Compression`, nothing for `Crypto`. It says which it leaves out, and why. Without the name of an input it also starts the Lean that builds, which elan brings, since slean unpacks its library at its first start. `--verify` brings nothing: it computes the hash of everything that is there. `--latest` brings nothing either: it compares every default, and the pinned slean and Rust, with the newest published version, and exits with 1 when one is behind. `--pin` takes addresses of texts, or the numbers of specs for all that they name and nobody has pinned: it brings the newest version of each and writes its entry and its line in `versions.toml`, or says why not. | by hand; `--verify` in the cycle, `--latest` before a default moves and before a release |
| `gen [--check] [--coverage]` | Writes the generated Lean (FR8). `--check` then checks that writing it again gives the same bytes and that every transcribed clause prints as its standard has it; `--coverage` lists the clauses that are not transcribed. | every landing and `pre-push` write it; `--check` in the landings that touch a generator, its data or a pinned version, and in the cycle |
| `build [--allow-warnings] [--stock] [--from-nothing] [<target>...]` | Writes the generated Lean that the named targets of Lake need, and builds them, or everything. A warning fails it (FR17); `--allow-warnings` is for work in progress. `--stock` builds with stock Lean, in a place of its own: that is what `axioms` and `replay` look at (spec 005 FR11); with `--from-nothing` it keeps nothing of what it had built. | cycle, `pre-push`; a landing builds the libraries that the change reaches, with both at the same time where there is memory for it |
| `readmes [--update] [<system>...]` | Compiles every block marked `lean` in the README of the project and in those of the systems, each as a file of its own in a directory of its own, with the libraries as slean builds them here, and compares what each command prints with the lines right below it that begin with `--` (FR19). An example may take two minutes. Below a command that prints nothing and is not there for that, a definition, such lines are a comment. `--update` writes what the commands print, which then has to be read; it refuses an error and a warning all the same, and leaves an example that has one as it is. A system is named as its library or its folder is, and `lean-web` is the project. `files` refuses a library with Lean code that has no such section, or no line in the README of the project, and that `xtask/readmes.toml` does not say is a part of another one; a word that no example may have; and a block that looks like an example and that nobody would compile: one marked `lean4`, one between other marks than three backticks, or one that nothing ends. | landings that reach a README with examples, or what one imports or reads; cycle |
| `axioms [--summary] [<library>...]` | Has stock Lean build the libraries, and prints what every theorem written in them rests on (spec 005 FR2, FR5, FR6), which a program reads from there that stock Lean compiles (spec 005 FR11); with `--summary` how many there are for each set of axioms. It refuses any axiom but the three allowed, `partial` and `unsafe` under a theorem, an override that `docs/compiled-overrides.md` does not list, and a definition that uses one of the functions of Lean which go on silently outside of the bounds (spec 005 FR15). | landings that reach a library, for that library; cycle |
| `replay [--text] [--if-present] [<module>...]` | Has stock Lean's kernel check modules again from what stock Lean has built, a process for each, with its `leanchecker` (spec 005 FR3, FR11); all of them, or the named modules and libraries. With `--text` it has the declarations written as text by `leanexport` and checked from that by `con-leche` instead (spec 005 FR3): every declaration of all modules with all that they use, or of the named ones their theorems with all that these use. | landings that reach a module, for those that it reaches; cycle, both ways |
| `compare-builds [<library>...]` | Compares what slean builds with what stock Lean builds, says which Lean each of the two is, and refuses a declaration that is not the same in both: its name, universe parameters, type and value, what makes up an inductive type, whether a source file has it, and its compiled code where that is another. The proof of a theorem may be another one, and it says where each of them parts, and why where slean lists that (spec 005 FR11). | cycle |
| `conformance [--versions <set>] [--update] [--last] [--resume] [--report] [--jobs <n>] [--if-present] [--budget <occasion>] [--steps <n>] [--seconds <n>] [--runner <program>] [<suite>...]` | Runs a suite, or slices of it, and compares with what is expected (spec 004 FR1–FR5, Annex B). `--budget landing`, which holds without it, or `--budget cycle` says how far a run goes, and `--steps` and `--seconds` set it by hand. `--update` writes the expectations, with the cycle's budget. `--last` takes the results of the last run from its log, `--resume` goes on with one that was cut off, on the same commit without changes, and `--report` prints the scoreboard from the logs (spec 004 FR14). `--runner` asks another program, whose results are never taken for ours. | landings, for the slices that the map names; cycle |
| `differential [--versions <set>] [--numbers] [--parse] [--seed <n>] [--seconds <n>] [--case <file>] <engine>` | Compares the semantics with something real on inputs that nobody wrote (spec 004 FR6, Annex C). `--numbers` and `--parse` say which part is compared. `--seed` says where the random cases start, `--seconds` how long it goes on, and `--case` runs one file, such as a find of an earlier run. | cycle, for new cases; by hand |
| `profiles [--versions <set>] [--update] [<file>...]` | Holds each profile and its engine to what the programs of `tests/profiles/` say (spec 004 FR20). | landings that reach what a run goes through; cycle |
| `spec-data [--check]` | Only the part of `files` about licenses (FR14). | by hand |
| `pre-push [--base <rev>] [--no-public-check]` | Everything fast, before a branch is handed over: format, `files`, the rules on the branch's commits (spec 002 FR7, FR15, spec 004 FR5), `spec-check`, `gen`, `deps --external`, `public-check`, `clippy` on every target and a build of every library. `--no-public-check` leaves that one to whoever pushes, and says so. | before every hand-off |
| `full-check [--landing] [--cycle] [--good <commit>] [--sub-project <name>] [--base <rev>] [--versions <set>]` | The checks of spec 004 FR10, whose steps are in its Annex D. `--good` says where the search for a bad commit starts, and `--sub-project` leaves out what is not one sub-project's. | landing, cycle |
| `versions [--check]` | Builds everything, then brings the inputs of every version set and runs the suites with it (FR13). | once a day |

**How `test-knowledge` compares.** Both sides are read in the same way, whatever form they have:

- A string by its characters, with what its escapes stand for, and characters one after another as one string. All of it, when it has at most 32 bytes; of a longer one each part of 32 bytes; and whatever a test has between quotes, or as a line of its own, wherever it is in the string between two words. A word or two of English in a sentence, fewer than 12 characters in small letters, say nothing: `no cause` in the message `it keeps no cause`, but not in `1=no cause;2=…`. A string with characters that a text does not have is also compared as bytes, one for each character: `"\x28\x85…"`.
- A whole number by its value, in any base. It has 8 digits or more, and is not round: more than three of its digits are something else than 0, or in hexadecimal than 0 and f. One with a fraction or an exponent by the binary64 that is nearest, when it has 8 digits or more between the first and the last that are not 0; the 64 bits of that binary64 are the same number.
- A list of bytes, written as numbers or as hexadecimal digits, by each part of 16 bytes, or as a whole when it has 8 to 16; a list with greater numbers by each four of them, and by the bytes of its numbers in both orders, for a digest can be written as words. Lists that go on in even steps say nothing, also when all their bytes are of words of two, four or eight bytes that do (`14, 1, 14, 2, 14, 3`, the numbers of sections), and neither do those that count for more than half of them, each number one more than the one before it, as in `9, 2, 3, 4, 5, 6, 7, 0`, nor bytes of which half or more are 0.
- The numbers below 256 of a whole module in their order, whatever is between them: all of them, every second and every third, from each beginning. So the answers of a table are found in the arms of a `match`, in `if … else if`, beside their places, in calls of `UInt8.ofNat` and in definitions of their own. Sixteen of them in a row say something, when eight of these are different.
- Eight bytes are the least that says something.
- **Of a module that a generator writes, the strings are compared, and not the numbers and lists:** tables have them by the thousands, and any can be in some test by chance. What they are is known another way. The numbers and lists that a generator says itself are compared like a module's: those in its crate, in the crates of this project that it is built from, and in the `spec-data/` of its part; its tests and what people read about it are no part of it, and the strings in it count for the digits that they have. What nobody could see that way is refused: a file that is no text, one that a program has in it (`include_str!`, `#[path = …]`) and that is not looked at, a program that runs while the crate is built, and `CARGO_MANIFEST_DIR`, by which a program finds the checkout from any place. All others it has from the inputs that it reads, and that these are no tests is tried: each generator writes once more in a place outside of the checkout, which has only `external.toml`, `versions.toml`, `spec-data/`, and every version of the inputs whose `used-by` has `gen`, without what of them is a test. A module that is another one there, or that is not written there, is refused. An input that generators and a suite read has to say in `PARTS` of `xtask/src/test_knowledge.rs` what of it is a test. A generator that has written the same there once is not asked again until its modules or these inputs are others.
- Comments are no part of a module's code, and neither are `#guard`, `#eval`, `#check`, `#print`, `#reduce`, `example`, and a definition that a `#guard` runs by its name alone.
- The programs that suites and comparisons ask (`Run.*`, and `<Lib>.Run.*` of a sub-project, spec 060 FR8) are read like the libraries, for a table of answers would do most there. But a string that a crate of the same part of the project has too, outside of its tests, is a name that the two agreed on, such as `x25519 public key`: the key of a request, an operation, the name of a format. Digits in such a string are still compared as bytes.
- The name of a suite is refused in every module, also in a runner, for a crate that asks one always says it. Where it is the name of something else, `[suites.<name>]` in `xtask/literals.toml` says in which modules and of what.
- The texts are the fetched standards, Node's documentation and its library, and test262's description of its host. A name that a generator puts together from words of a text, as `%Array.prototype.sort%`, `get dotAll` or `BoundNames@ForBinding.2`, is the text's. `spec-data/` is no such text: what comes from a standard is in the standard.
- An input that a suite compares with as a text, and that may be gone (`kept-for`), is neither a test nor a text: what is found must not depend on whether it is there. So far that is OpenType's pages.

It cannot see what a module calculates, or what is shorter. Readings, audits and `mutate` are for that.

### The commands to be built

A command that gets built moves up, with its test. The milestone is the one that needs it.

| Command | What it does | Where it runs |
|---|---|---|
| `assumptions [<library>...]` | Prints every assumption (spec 005 FR4) with the theorems that take it, and how many there are. An assumption is a proposition defined in a module called `Assumptions`, one for each library that has some. It refuses a theorem whose statement has one anywhere else than as a hypothesis of its own, for then the statement would hide it, and an assumption that no theorem takes. | cycle, release; M7 |
| `bench [<scenario>...]` | spec 004 FR12. | release; M6 |
| `check-browser [--seed <n>] [--seconds <n>] [--case <file>] <browser>` | spec 004 FR19. | cycle; M22 |
| `corpus [--pick]` | Picks the npm corpus (spec 004 FR23) and writes it into `external.toml`. It runs the packages' own tests in the pinned Node to see which qualify, so it is run by a person, and its result is reviewed like any change of a pin. | by hand; M4 |
| `counterexample-replay [<trace>...]` | Runs traces of the checker on L0, with the real libraries where a model was used: those kept in `tests/050-model-checker/traces/`, or the named files. The property has to break at the step that the trace names, and the observation has to be the trace's byte for byte (spec 005 FR7, spec 050 FR8). | landings that reach the checker or the machine; cycle; M5 |
| `effects [--audit]` | Finds in the built libraries `Web` and `Node` every function that reaches the one that appends an effect (spec 014 FR5), and compares them with the list of effect sites that the analysis has (spec 052 FR2). One that is missing in either is refused. | landings that reach `Web`, `Node` or `Effects`; M7 |
| `land <branch>` | For whoever lands (spec 006 FR10): puts the branch on the newest `main`, runs the landing check on its last commit, and on every commit that a later one does not contain in full, then `public-check`, and pushes only when all of it has passed. It asks before it pushes, and says what it would push. | the coordinator |
| `layers [--check]` | For each layer that the runner can turn on: the theorem that covers it exists, has the form that spec 001 FR7 gives it, and passes `axioms`; and the predicate that says which programs it covers is the one that the runner asks. | landings that reach a layer; M6 |
| `mutate [--seed <n>] [--count <n>]` | spec 004 FR13. | release |
| `open-points [--check]` | Reads `docs/open-points.md`: every clause it names is in the pinned edition, every point has an answer for each engine and says how a run treats it, every point that is a profile's names a field of `EcmaEngine.Profile`, and every such field has a point. It counts the answers that nobody has checked. For the web standards it reads their sections of the same file (spec 004 FR26), and finds in the pinned texts the phrases that spec 014 FR11 names: a sentence of a transcribed section with one that has no entry is an error, and the others are counted. | cycle; M2, the web standards' with M3 |
| `overrides [--check]` | Runs the test of each entry of `docs/compiled-overrides.md`: compiled code against the definition, on the edge cases that the test names and on random ones for ten seconds. | landings that touch an override; cycle |
| `owners [--check]` | Prints the lane of every directory, by the list of spec 006. `--check` refuses a committed file that is in no lane's directory, and one that is in two. | every landing |
| `replay-determinism [--versions <set>] <suite> [<slice>...]` | Runs slices twice, the second time from the choices that the first wrote (spec 014 FR7), in another order and with another number of programs at once. Every observation has to be the same byte for byte (spec 001 FR2). | cycle |
| `web-apis [--inventory]` | Prints every interface of the API inventory with the spec that models it and its state, member by member (spec 024 FR14). An interface that no spec has is refused. | cycle; M13 |

And options of commands that there are: `full-check --release` (spec 004 FR10); `conformance --step-coverage` (spec 010 FR8) and `conformance --layers <stack> --compare <stack>` (spec 004 FR8); the suites of spec 004 Annex B and the comparisons of its Annex C that are marked as to be built.

## Annex B — The files that people write

The formats of what is expected of suites, their budgets, their skip lists, the landing map and the programs of `tests/profiles/` are in spec 004 Annex A; that of a project's own configuration, `lean-web.toml`, is in spec 041 FR12.

**`external.toml`** has a table for each input and one for each of its versions:

```toml
[<input>]
title = "<what it is>"
used-by = ["<command line>", …]     # what reads it, without `cargo xtask`: "conformance test262"
read-by = "people"                  # instead of used-by, for a text that no command reads
kept-for = "<how long>"             # only when its server does not keep a version for good
without = { "<part>" = "<why>" }    # what a text names as a part of it and is not here; `*` is any part of a name
latest = { tags = "<repository>", pattern = "refs/tags/v{version}\n" }  # the newest of its tags,
latest = { page = "<address>", pattern = "\"{version}/\"" }             # or of what a page lists,
latest = { head = "<repository>" }                                      # or no releases: the newest commit
                                                                       # (`branch = "<name>"`: of that branch),
latest = { fixed = "<why>" }                                            # or it never changes

[<input>.versions.<version>]
git = "<repository>"                # a commit of a repository
commit = "<40 hex digits>"
paths = ["<path>", …]               #   and what to take of it; all of it without this
files = { "<name>" = "<address>" }  # files, each with its name in the version's directory
archives = { "<directory>" = "<address>" }  # archives (`.zip`, or what `tar` reads), and where each is unpacked
hash = "sha256:<64 hex digits>"
license = "<its name, and the file that has it>"
```

- An input and a version are names of directories: letters, digits, `.`, `-` and `_`, and no `.` at the start. A version is called as its publisher calls it; where there are no releases, by the day it was pinned (`2026-12-28`), or by the number of its build.
- A version has at least one of `git`, `files` and `archives`, and every address is an `https` one.
- An input has either `used-by` or `read-by`. `fetch` brings an input without being told its name once a command line of `used-by` exists.
- In a `pattern`, `{version}` stands for numbers joined by `.` or `-`, with one more letter allowed at the end (`2026f`). The newest version is the greatest by these numbers and then by the letter, so a candidate or a preview is not one.
- `hash` is the SHA-256 of a list with a line for each file of the version, sorted by path: the SHA-256 of its content in hex digits, two spaces, its path from the version's directory, and a line feed. The content of a symbolic link is `-> ` and its target.

**`versions.toml`** has a table for each version set, with a version for every input of `external.toml`, and where the engines bring one of them themselves in another version, a table for the profiles:

```toml
[latest]
ecma262 = "es2026"
unicode = "18.0.0"
…
[latest.profiles]
unicode = "17.0.0"
```

**The private word list** (FR9) is outside the repository. It has an entry on each line, which matches without regard to case; `<word>` matches only as a whole word, between characters that are not letters or digits. Blank lines and lines that start with `#` say nothing. A list without an entry is refused.

**`xtask/public.toml`** has a line `"<string>" = "<why it is public>"` for each string that is public although an entry of that list matches in it. It lets a match pass only inside the string, written exactly so and standing by itself. A string that is no more than an entry is refused.

**`xtask/literals.toml`** has what the libraries say that a test says too and no text that is fetched (`test-knowledge`), in three tables: `[strings]`, each whole or only the part that the check names, `[numbers]` as the module writes them, in lowercase and without `_`, and `[bytes]` in hexadecimal digits. Each line is `"<literal>" = "<where it comes from>"`: an engine whose behavior a profile has, a standard that is not fetched, or the project itself. `[suites.<name>]` is for the name of a suite that is also the name of something else: `modules`, by their paths, and `why`. Whoever reads a change checks the origin of each new line, and a line that nothing needs is refused.

**`xtask/readmes.toml`** has two tables for the examples of the READMEs (FR19). `[files]` has the files that they read, by the plain names that they have there, each as `<input>/<path>` for one of an input, whose `used-by` in `external.toml` has `readmes <system>`, or as a path from the root; one that no example reads is refused. `[within]` has the libraries that nobody begins with: each with the library whose README says how it is used, or with why it is for nobody to use.

**`xtask/coverage.toml`** has what `coverage` cannot see in the specs (spec 004 FR25), in nine tables. `[texts]` has, for a row of spec 006's map, the texts that are its own though the Scopes of several rows name them or none does: an input, or `<input>/<path>` for what is there of it, where `*` is any part of a path. A part beside its input is a text of its own, which the input is without. `[parts]` has the paths of a text that is several parts of an input, under a name of ours: `"skia/fonts" = ["src/sfnt", "src/core/SkFont*"]`. `[copies]` has the texts that are another one with changes in it, each with the inputs that have it without them, as a proposal for WebAssembly is WebAssembly's text with the proposal in it: where no crate reads such a text, a section counts when none of these has it in the same file, word for word, or when all of them have it there and it has not. `[no-text]` has the inputs that are no texts of their own, such as a suite, and the parts that are none, each with why; an input that has texts stands there for all the rest of it, and `wasm*/test` is about every input of such a name. Every file of an input is in one text or in one such line: of all that have it, the one that says the most of its path has it, a path says more than a pattern, and one about this input more than one about several. `coverage` refuses a file that is in none, one that is in two, and a line that is about nothing, and prints these lines with how many files each is about. It passes over what is beside every text: licenses, what a repository says of itself and is built with, pictures and style sheets. `[left-out]` has the texts that are not to be done, each with why: the decision that gives it up, or what it says of itself. `[not-pinned]` has texts that are not pinned on purpose, by their titles, each with why: it is sold, or another text has taken its place. `[held]` has texts that are sold and of which there is a private copy, by their titles, each with what is read of it: nobody can fetch them, so they are not pinned, and they are to be done like the others. `[runs]` has the runs of a suite that are for another row than the suite's own, by what they say: `"test262: Temporal is in es2027" = "Temporal"`. `[units."<row>"]` has the units of a text that are for another row than the text's own, by the text: an RFC about a compression defines headers and frames too, which are the network's. Every input of `external.toml` MUST be a text whose row the specs or this file say, or be in one of these tables: whoever pins one says whose it is, and none falls out of the count without a word.

**The `Cargo.toml` of a sub-project's crate** says to the tools what it adds (spec 060 FR3), so that a sub-project changes nothing outside its folder but `lakefile.toml` and `external.toml`:

```toml
[package.metadata.suites.<name>]       # cargo xtask conformance <sub-project>/<name>
runner = "<Lean executable>"
inputs = ["<input>", …]                # each says so in its used-by; none without this
landing = ["<slice>", …]               # what a landing runs; everything without this, and nothing with []
seconds = 60                           # the most time for a case, and the most memory of the program:
megabytes = 2048                       #   these are the values without the two

[package.metadata.comparisons.<name>]  # cargo xtask differential <sub-project>/<name>
runner = "<Lean executable>"
inputs = ["<input>", …]
seconds = 30                           # how long a cycle looks for something new

[package.metadata.gen]                 # its program is a generator (FR8)
writes = "lean/<Lib>/Gen/"             # from the folder of the sub-project
transcribes = false                    # whether it takes `gen --coverage`
checks = ["lean/<Lib>/**.lean", …]     # what `gen --check` reads besides its data and its inputs, from the folder of the sub-project:
                                       # a landing that changes one of these runs that check (spec 004 FR10), and `files`
                                       # refuses a pattern that no file has

[package.metadata.coverage]            # its program counts the units of texts (spec 004 FR25)
inputs = ["<input>", …]                # the texts that it reads
every = ["<pattern>", …]               # every text with a file of such a name that is in no other crate's inputs: "rfc*.txt"
reads = ["<input>", …]                 # what it reads beside them, and is no text whose units count
```

- A suite is run as `<package> <name>`, with what `cargo xtask` gives it: the names of the suite and of the version set, the program that answers, a directory for each input, the sub-project's `tests/`, the places of the expectations, the log and the summary, the limits, how many programs may run at once, and the slices. `conformance::main` reads them, so a crate only has its cases and how each is judged.
- A comparison is run as `<package> compare <name> --runner <program> --input <input>=<directory>… --found <directory>`, and then `--seed <n> --seconds <n>` or `--case <file>`. It writes into `--found` each case that shows a difference, as small as it can make it, in a form that `--case` takes.
- Units are counted by `<package> coverage --input <input>=<directory>…`, called once with all of its texts at the root of the checkout. A crate of the main project says so too. It prints a line of JSON for each unit, in any order, and nothing for a text that it cannot read. For each text that it reads it prints a line with the files that it has read, by their paths from the directory that it was given, each with how many of the units are from it, `{"text": "<input>", "read": {"<path>": <count>, …}}`; `cargo xtask coverage` counts the others by their sections, so that none is lost, and one in which the crate finds nothing needs a line in `[no-text]` of `xtask/coverage.toml` that says why. The line of a unit has:
  - `text`, the input, and `unit`, its name in the text, which no other unit of the text has;
  - `kind`: `algorithm`, `definition`, `requirement`, `table`, `production`, `structure`, `data` for examples and test vectors, or `prose` for a paragraph in which no word says that it asks for something and that nobody has looked at yet: these count apart;
  - `waits`: the constructs that have to be there first, the same words for the same construct in every text, and nothing when the unit is transcribed. One that nobody but its writer has read waits for `a second reader`;
  - `uses`: the units that it calls or refers to, `5.1.3` of its own text and `fips180-4:6.4` of another;
  - `excluded`: why it is not to be done, the decision that gives it up or what the text says of it; and `subsystem`, the row of spec 006's map that it belongs to where that is not its text's.
- These, and a generator, exit as FR6 says.

## Annex C — The files that tools write

Git ignores all of them, and all of them can be deleted: the next command makes them again. Only the references `refs/cycle/*` are more than a copy, for a search for a bad commit starts at them, and without them has to be told where to start (`--good`).

| Place | What it has | Who writes it | Who reads it |
|---|---|---|---|
| `external/<input>/<version>/` | a version of an input; beside it, `<version>.sha256` with the hash that it had when it came | `fetch` | every command that needs the input |
| `lean/**/Gen/`, `subprojects/*/lean/**/Gen/` | the generated Lean | `gen` | Lake |
| `.lake/build/` | built modules and executables: slean's, which run | `build` | `compare-builds`, the suites |
| `target/stock/build/` | the same modules, built by stock Lean: what the theorems are judged by | `build --stock`, `axioms`, `replay`, `compare-builds` | the last three |
| `target/stock/<program>-<hash>` | a program of `xtask/lean/`, compiled by stock Lean, with the hash of what it is made of | `axioms`, `compare-builds`, and a test | the same |
| `target/conformance/<suite>-<set>.jsonl` | every result of the suite's last run (spec 004 Annex A), with a `-` for the `/` of a sub-project's suite; `<suite>-<set>.other-runner.jsonl` for a run with `--runner`. While a run goes on, each result is in `….jsonl.part` as soon as it is known | `conformance` | `--last`, `--report`; the part, `--resume` |
| `target/conformance/<suite>-<set>.summary.json` | what a sub-project's suite comes to: the counts, and the reasons of what is unexpected | its crate's program | `conformance`, the cycle |
| `target/conformance/protocol/` | the small programs that a runner has to answer before a suite runs (spec 004 FR18) | `conformance` | the runner |
| `target/differential/<engine>/<seed>.js` | the programs of the last search that show a difference, as small as they got; `work/` beside them has what the runners share, and `target/differential/profiles/work/` what those of `profiles` do | `differential`, `profiles` | people, `--case`, the cycle |
| `target/differential/parse/<seed>.js` | the same for texts that are only parsed, on all engines | `differential node --parse` | people, `--case`, the cycle |
| `target/differential/numbers.txt` | the calculations of the last run whose results differ, a line each | `differential node --numbers` | `--case`, the cycle |
| `target/differential/<sub-project>/<name>/` | the finds of a sub-project's comparison | its crate's program | `--case`, the cycle |
| `target/replay/<module>` | what the kernel's second look at a module printed | `replay` | people |
| `target/replay/text/<module>.ndjson` | declarations as text; one that was accepted is removed | `replay --text` | `replay --text`; people, when one is refused |
| `target/cycle/tree/`, `target/cycle/logs/<commit>.txt` | the second working tree, in which a cycle tries other commits, and what each try printed | `full-check --cycle` | people |
| `refs/cycle/<check>` | a reference of git: the last commit that passed the check on this machine | `full-check --cycle` | the next cycle |

## Annex D — The pages

| Page | What it has | What reads it |
|---|---|---|
| `README.md` | what the project is and does, for somebody who does not know it, and how a project of one's own uses it from Lean, with a line for each system (FR19); every number is from a published release (spec 004 FR14) | people; `readmes` |
| the README of a system: `subprojects/<name>/README.md`, and `lean/<Lib>/README.md` for one of the main project | what the system is, for somebody who does not know the project; `Use it from Lean`, with its examples (FR19); what there is, and what is not there yet; how it is built and checked alone (spec 060 FR1) | people; `readmes` |
| `AGENTS.md` | the rules of spec 002 in short, for whoever works here; where the two differ, the spec holds | people |
| `DIFFERENCES.md` | an entry for each place where the semantics means to differ from its reference (spec 002 FR1): *the reference*, *here*, *why*, what the engines do, *approval* and *tests* | people; what explains a run may name it (spec 004 FR5) |
| `docs/building.md` | what a machine needs, the way from a clone to a green check, what each command is good for while working, and how a sub-project adds something | people |
| `docs/notation.md` | the notation of the transcriptions (spec 010 FR1) | people |
| `docs/open-points.md` | the one list of what the texts leave to implementations, a section for each text of every subsystem (spec 004 FR26): for ECMA-262 a table for each part, with the clause, what the standard allows, the answer of each engine, and how a run treats the point (spec 012 FR8); for each web standard the section, the sentence, what each browser profile does, and how a run treats the point (spec 014 FR11); for each sub-project's text the same with its references (spec 060 FR7). *Seen* marks an answer that was observed, and `?` one that nobody has checked | `open-points --check` |
| `docs/disagreements.md` | the one list of where implementations depart from their texts or from each other, for every subsystem (spec 004 FR20, FR26): a section for each text, and for each departure the section and sentence, what each implementation does (engines, browsers, Node, the sub-projects' references), its case in `tests/profiles/` and which profiles do what | `profiles`, and a test: it names every case in which an implementation departs from its text or from the others, and marks there each case that says `// not yet:`; a profile that catches up changes a mark and deletes nothing |
| `docs/compiled-overrides.md` | an entry for each definition whose compiled code is another (spec 005 FR5): its name, its reference definition, and the test that compares the two | `axioms`, `overrides --check` |
| `docs/spec-issues/<name>.md`, and `README.md` with a line for each | a place where a standard is wrong or unclear (spec 010 FR7), of any standard, those of the sub-projects too: *clause*, *what the text says*, *the problem*, *a program*, *what the transcription does*, *what engines do*, *known elsewhere*. Its programs are in `tests/profiles/`, called as the page, so that `profiles` keeps what the page says of each engine true | a test: a correction of a transcription names its page; `profiles` |
| `docs/prior-art.md` | what others have done, and what this project takes from it | people |

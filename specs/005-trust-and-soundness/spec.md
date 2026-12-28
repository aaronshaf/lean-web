**ID**: `005-trust-and-soundness` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002, spec 004

# Trust and soundness

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A result of lean-web is only worth what it rests on. This spec lists everything that is trusted, keeps that list short and fixed, and sets the rules that keep a theorem from quietly depending on something outside it.

## Terms

- **Trusted base**: what a user must believe for a theorem about their program to mean what it says.
- **Assumption**: a statement a theorem relies on without proof, written as a hypothesis of that theorem (FR4), never as an `axiom`.
- **Fidelity**: how closely a model (the transcription of a standard, an environment, a library model) matches what real engines and libraries do. Fidelity is tested (spec 004), not proved.

## Requirements

- **FR1 — The trusted base is this list.** *(review)* A theorem produced by lean-web MUST rest only on:
  1. Lean's kernel with its three axioms (FR2), with the proofs also replayed by `leanchecker` (FR3), and the definitions of Lean's own library that a statement uses (`Nat`, `Int`, `Rat`, `BitVec`, `Char`, `String` with `String.utf8EncodeChar`, `ByteArray` and the others), on which a theorem's meaning rests;
  2. the transcription of ECMA-262 (spec 010) and of the WHATWG standards (spec 020), each checked to print back to its standard's text (spec 010 FR3) and tested by the suites (spec 004); and the sub-projects' transcribed data (Unicode's data files, CLDR and the time zone database, the Khronos Data Format Specification's CC-BY-4.0 sources, the RFCs' tables), each checked the same way, and the WebAssembly specification's source, of which what is checked today is that our reading prints exactly what its official tool prints (11,886 lines), the round trip against the published text being still to come (spec 016 FR1);
  3. what gives transcribed data its meaning: the notation's semantics and the machine that runs each step (spec 010, spec 011), and the generators that turn transcriptions into Lean (`gen` for ECMA-262 and the WHATWG standards, `wasm-gen`, about 6,600 lines with its tests, for WebAssembly), which the suites test and nothing proves;
  4. the corrections (spec 010 FR7): where a standard contradicts itself or all engines, the generated Lean differs from the text on purpose, each with its page in `docs/spec-issues/` and its entry in `DIFFERENCES.md` (21 corrections on 11 pages today; the other pages of `docs/spec-issues/` describe problems where the generated Lean follows the text);
  5. the readings (spec 020 FR1, spec 022 FR1): steps written beside sentences that give no steps, each read by a second agent and tested against the engines or browsers;
  6. the definitions written by hand from a standard's text, neither transcribed nor readings in item 5's sense (the cryptography of spec 063, the codecs of spec 068, the compression of spec 062, and the functions that WebAssembly's document defines only in prose): they rest on that reading, cited by clause, and on published vectors and comparisons;
  7. the texts that contributors read and may not copy (the ISO standards of fonts, images and media, and the Khronos specifications of GLSL ES and OpenGL ES, `read-by = "people"` in `external.toml`, spec 003 FR14): what is built from them rests on their reading, cited by clause, and on their conformance suites;
  8. the parts of the environments with no formal standard (Node, spec 021 FR1; implementation-defined choices fixed by a profile, spec 012 FR8; each engine's and browser's behavior that a profile pins, spec 001 FR13), tested against the pinned engines and browsers;
  9. what the TypeScript front end hands over (spec 001 FR8): the JavaScript of each module as the project's own pipeline produced it (spec 040 FR3), and the resolved module graph (spec 040 FR4), which decide which program a theorem is about; they are outside the semantics, so a theorem is about the JavaScript and the graph the front end handed over, which are tested against the project's own build and resolution (spec 040 FR10), and the pipeline's tools (the official compiler, Node, the bundler) are trusted to be the ones the project ships with;
  10. the assumptions the theorem lists as hypotheses (FR4).
  No Lean package is trusted: there are none (spec 003 FR4).
  Results of the runner and the checker (not theorems) additionally rest on Lean's compiler and on hardware floating point (FR5).
- **FR2 — Axioms.** `cargo xtask axioms` MUST print the axioms of every theorem in the repository and MUST fail when any depends on something other than `propext`, `Quot.sound` and `Classical.choice`: no `sorryAx`, no `Lean.ofReduceBool` (that is, no `native_decide`), no `axiom` declared in the repository.
- **FR3 — Replay.** Every module MUST be replayed by Lean's `leanchecker` in the cycle (spec 004 FR10), and a module it rejects is red, whatever `lake build` said.
- **FR4 — Assumptions are hypotheses.** A fact not yet proved (for example that the React model over-approximates React, spec 033 FR2) MUST enter as a named hypothesis of the theorems that use it (`(h : React.Refines)`), defined in one place, so a theorem's statement shows everything it assumes. `cargo xtask assumptions` MUST list, for every theorem the user surface exposes, the assumptions it takes.
- **FR5 — Where compiled code may differ from definitions.** `@[implemented_by]` and `@[extern]` MUST appear only on: observers that do not change results (tracing, progress), binary64 operations that replace the exact reference definitions with hardware instructions in compiled code (spec 012 FR3), and tactic code in modules under a `Meta/` or `Tactic/` directory (spec 003 FR4), which no theorem may reach (FR6). Each override outside tactic code MUST be listed in `docs/compiled-overrides.md` with the test that checks it against its reference definition. The kernel never runs them, so theorems do not depend on them.
- **FR6 — Totality.** No definition reachable from a theorem MAY be `partial` or `unsafe`, or use `implemented_by` (FR5 aside). `cargo xtask axioms` MUST also fail on that.
- **FR7 — Counterexamples are replayed on the reference.** A trace the checker reports MUST be replayed on L0, with the real libraries when L4 models were used (spec 033 FR3), and reported only if the replay breaks the property too (spec 050 FR8).
- **FR8 — A pass says what it covered.** A model checking pass MUST report its bounds, the actions and arguments it did not try and why, and whether the search finished (spec 041 FR9). A pass over incomplete bounds MUST NOT be presented as a proof.
- **FR9 — Fidelity bugs are soundness bugs.** *(review)* A difference between the semantics and the reference that changes a property's truth value MUST be handled like a wrong proof: a `Soundness-Fix:` line in the fix's commit, a sweep (spec 002 FR7), and a note in the release that lists the properties checked before that may change.
- **FR10 — The trusted base, printed.** `cargo xtask trusted-base` MUST print FR1's list as it is in the repository: every transcription and data input with the check that holds it to its source, every reading with its reader, every text read by people with its pin, every profile with what it pins and how that was measured, and every hypothesis with the theorems that take it, every correction with its page, and every constant without a value (`opaque`) that a theorem reaches, since a theorem about one is sound but says nothing about the real function; a release's notes MUST include it (spec 007 FR11).
- **FR11 — One toolchain.** *(review)* Every theorem MUST be checked by stock Lean's kernel when it builds and again by Lean's `leanchecker` (FR3, spec 004 FR9), and by no other toolchain or checker (spec 003 FR3 and DEC-7; this spec's DEC-4); a module that either refuses is red.
- **FR12 — Generated code is checked like written code.** Modules that a generator writes (from a transcription, spec 010; from a table, spec 022 FR1; from SpecTec, spec 016) MUST pass the same `axioms`, `replay` and totality checks as hand-written ones, and `gen --check` MUST hold each to its source, so that generation adds no trust beyond FR1's items (the generators being item 3).
- **FR13 — Statements are strong enough.** A theorem MUST say what its requirement asks, not only something true. For every theorem that a requirement names:
  - a wrong implementation that its statement refuses MUST be in the repository as a theorem, `¬ Spec wrong`, where `Spec` is the statement as a predicate of the function (for a garbage collector, one that collects nothing; for a parser, one that never answers), so that the kernel checks it and no reader has to remember it;
  - the reading of the hand-off MUST answer four questions: which outcomes the statement leaves open (`limit`, `ambiguous`, `unsupported`, `none`) and what bounds when each can happen; which definitions the statement shares with the implementation, and which text or test holds those; whether the statement is about the function that runs, with each of its hypotheses proved of what runs; and whether each "exists" in it is tied to the input;
  - a hand-off MUST NOT call a requirement complete while a mutation of its definitions survives every theorem about it (spec 004 FR13); until `cargo xtask mutate` exists, the hand-off MUST say "mutations: not run", or name the mutations the reader made and what refused each.
- **FR14 — Claims name what exists.** Every theorem and test that a spec's verification table, a commit message or a hand-off names as done MUST exist, prove or pass on that commit; `spec-check` MUST look up every name of every table, for every spec, refuse one that does not exist unless it says `TODO`, refuse one that fits more than one theorem or test (a name is whole, not the end of a longer one), and refuse a theorem named there whose comment does not cite the requirement, as it does for Rust tests.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: this list against the code and lake-manifest.json, each release` | review |
| FR2 | `xtask axioms`; `axioms_refuses_each_fault`, `executables_are_imported_alone` | proof, unit |
| FR3 | `xtask replay`, in `xtask full-check --cycle`; `each_job_has_its_own_end`, `a_module_is_replayed_when_leanchecker_says_so` | proof, unit |
| FR4 | `TODO xtask assumptions`; `review: no axiom declarations` | proof, review |
| FR5 | `xtask axioms` (every override outside tactic code is in docs/compiled-overrides.md); `axioms_refuses_each_fault`; `TODO xtask overrides --check` (each has a passing test) | integration, unit |
| FR6 | `xtask axioms`; `axioms_refuses_each_fault`, `partial_is_refused_in_total_libraries` | proof, unit |
| FR7 | `TODO xtask counterexample-replay` | integration |
| FR8 | `TODO checker_reports_coverage` | unit |
| FR9 | `review` | review |
| FR10 | `TODO xtask trusted-base` (prints every item of FR1 with its check) | integration |
| FR11 | `xtask replay`; `review: no toolchain or checker but stock Lean's in any check` | integration, review |
| FR12 | `xtask axioms`, `xtask replay` (generated modules included); `TODO xtask gen --check` | proof, integration |
| FR13 | `TODO xtask mutate` (against the theorems); `TODO every_named_theorem_has_a_refuted_wrong_implementation` (a `¬ Spec wrong` theorem beside each); `review: each reading answers the four questions` | integration, unit, review |
| FR14 | `xtask spec-check` (every name of every table exists, or says `TODO`), `a_draft_names_only_what_is_there`, `a_table_runs_what_a_crate_has`, `a_table_runs_what_test262_has`, `a_suite_belongs_to_its_sub_project`, `what_is_there_is_not_to_be_built`; `a_name_is_whole` (one that fits several is refused), `theorems_cite_what_they_prove`, `new_rules_hold_from_their_time`; `TODO names_of_a_message_are_there` (those that a commit message names) | integration, unit |

## Decision log

### DEC-1 — No `native_decide`

`native_decide` trusts the compiler and every `implemented_by` in its way; a result obtained that way is a run, not a proof. Large finite checks that should become theorems use certificates the kernel checks (spec 050 FR10). This is the rule slean follows too. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Assumptions as hypotheses, not axioms

An `axiom` enters every theorem that touches it, invisibly; a hypothesis appears in the statement of each theorem that uses it. Accepted by vjeux, Dec 28 2026.

### DEC-3 — The trusted base, exhaustive

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The trusted base now names what the whole stack rests on, sub-projects included: transcribed data, readings, the texts that only people read, and what profiles measure; it is printed by a command, checked by Lean's kernel and replayed by `leanchecker`, and generated code adds nothing to it. Coordinator's decision, Dec 28 2026.

### DEC-4 — Stock Lean only

vjeux, Dec 28 2026, 17:58 Paris: "Okay no worries, keep using stock lean". FR11 checks theorems with stock Lean's kernel and `leanchecker` only, with no second toolchain and no other checker (spec 003 DEC-7). Decided by vjeux, Dec 28 2026.

### DEC-5 — Statements tested for strength, and claims for existence

vjeux, Dec 28 2026, 18:16 Paris, after hearing what the readers had caught: "This is very concerning, how can false theorems be checked in?" Lean's kernel refuses a false proof, but two weaker failures had happened: a theorem true but weaker than its requirement (the collector's `collect_spec` held for a collector that collects nothing, while its hand-off called the requirement complete), and a verification table naming a test that did not exist (spec 062 FR7's row, landed with Brotli), which `spec-check` let through because it looked up names only for Active specs. FR13 tests statements against wrong implementations and mutations; FR14 makes every claimed name exist. The parser lane's reading (Dec 28 2026) showed why a broken proof is not enough: with one lemma's proof adapted, `collect_spec` still proved for the collector that collects nothing, WeakMaps holding their entries strongly broke no theorem because the statement shares `isWeak` with the code, and a parser that always answers `limit` satisfies `Parse.sound`, `Parse.refuses` and `Parse.complete` together; so the wrong implementation is refuted by a theorem, and the reading asks about open outcomes, shared definitions, what runs and "exists". Coordinator's decision, Dec 28 2026.

**ID**: `010-ecma262-as-data` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: notation, ecma-language · **Builds on**: spec 001, spec 003, spec 005

# ECMA-262 as data

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The JavaScript semantics is the text of ECMA-262, transcribed into a formal notation that a program can read and that prints back to the standard's own words. Every algorithm step the machine runs (spec 011) traces to a step of the standard, an auditor can check any line against the spec text, and moving to a newer edition is a diff of the transcription.

## Terms

- **Edition**: a published edition of ECMA-262; the version set picks one, the latest published by default (spec 003 FR7, FR12). Each edition has its own transcription and generated Lean.
- **Notation**: the formal language the transcription is written in: grammar productions, algorithm steps, syntax-directed operations, early error rules, tables, records and the realm's intrinsics (FR1).
- **Transcription**: `spec-data/ecma262/<edition>/`, an edition written in the notation, one file per clause.
- **Round trip**: printing the transcription back to the standard's text and comparing it with `spec.html` (FR3).
- **Layout sidecar**: name-keyed data (`spec-data/ecma262/<edition>/layout/`) that holds what the notation does not need but the text has: headings, notes, line breaks and editorial wording, with a hole where each transcribed piece goes, so the round trip can be byte-for-byte. It is per edition because that text changes between editions (FR9).
- **Phrasebook**: the table (`spec-data/ecma262/<edition>/phrasebook.txt`) that gives every construct of the notation its words in the standard; printing applies it (FR3). It is the only place where English gets a meaning.
- **Generated Lean**: `lean/Ecma/Gen/<Edition>/`, produced from the transcription by `cargo xtask gen` (spec 003 FR8).
- **Spec issue**: a place where an edition is ambiguous, contradictory or wrong, found while transcribing or testing (FR7).

## Requirements

- **FR1 — The notation.** The notation MUST express, as data: the lexical and syntactic grammars with parameters and lookahead restrictions (§5.1); algorithm steps with their conventions (§5.2): `Let`, `Set`, `If`, `Repeat`, `For each`, `Return`, `Assert`, `?` and `!` shorthands, `Perform`, records and lists; syntax-directed operations as rules per production, including chain productions; static semantics and early errors; abstract closures; tables (well-known intrinsics, well-known symbols, internal methods and slots); the realm's intrinsics and their property attributes; and algorithms declared without steps, which are host-defined (spec 011 FR12). Its definition lives in `crates/notation/` with a reference document `docs/notation.md`.
- **FR2 — Complete transcription.** Every algorithm, syntax-directed operation, early error rule, grammar production, table and intrinsic of an edition MUST be in its transcription, Annex B included (the web and Node profiles turn it on, spec 012 FR9). `cargo xtask gen --coverage` MUST list every clause id of `spec.html` and whether it is transcribed; the list MUST be complete for M2 (spec 006). Until then `spec-data/ecma262/<edition>/missing.txt` MUST list the clauses with a gap, and `gen --check` MUST fail when that is not what the transcription lacks, so that a loss shows in a diff.
- **FR3 — Round trip.** `cargo xtask gen --check` MUST print every transcribed clause back to text and compare it with the edition's published `spec.html` (its tag in `tc39/ecma262`), after applying the layout sidecar, byte for byte, and MUST fail on any difference. It MUST also check that parsing the printed notation gives back the same data, and that the standard's words have exactly one reading by the phrasebook and that it is the transcription, because two constructs can have the same words.
- **FR4 — Generation.** `cargo xtask gen` MUST produce `lean/Ecma/Gen/<Edition>/` for every edition deterministically: the grammar as data, every algorithm as data (`Ecma.Gen.Alg`), the syntax-directed operations, early errors, tables and the realm. Ids (clauses, algorithms, productions, nonterminals, fields, property keys) MUST be natural numbers that do not move when other declarations are added: each is the name's bytes read as one number, which prints without a table and is the same in every edition and standard. Tables keyed by them are search trees written out balanced, so the kernel compares ids as numbers (spec 011 FR14).
- **FR5 — No hand-written semantics in the language.** *(review)* The behavior of the language and its built-ins MUST come from the generated data. Hand-written Lean in `lean/Ecma/` MAY only define the notation's primitives (spec 011 FR2) and the machine; a hand-written special case for one algorithm is a bug unless it is an L1 shortcut with its theorem (spec 030).
- **FR6 — Assertions.** Every `Assert` step of the spec MUST be checked when the machine runs (a failed assertion stops the run with the assertion's clause id and is reported as a spec issue or a bug) and SHOULD, where cheap, be proved to hold for every run (spec 011 FR9).
- **FR7 — Spec issues are written up.** Every spec issue found MUST get a page in `docs/spec-issues/` with the clause, the steps, the observed problem, a minimal program, what the transcription does, and what engines do. Raising it with TC39 needs vjeux's approval (spec 002 FR8).
- **FR8 — Coverage of steps.** The machine MUST be able to record which steps of which algorithms a run reached, and `cargo xtask conformance test262 --step-coverage` MUST report, per algorithm, the steps that no test262 test reaches. The differential generators (spec 004 FR6) use this to aim at unreached steps.
- **FR9 — Editions side by side (spec 003 FR13).** A new edition MUST be added as a new transcription directory, started as a copy of the previous edition's and edited until its round trip passes, so the difference between the two directories is exactly what the edition changed. Its generated Lean lives in its own namespace, the machine runs it unchanged (spec 011 FR1), and the previous edition stays until a decision removes it.
- **FR10 — Proposals, and what engines ship.** *(review)* A proposal that no published edition includes MUST NOT be transcribed for the `strict-spec` profile. The `test262` profile has the proposals that are finished and that the pinned test262 tests (spec 015 FR16 does so for `using`). An engine profile has what its engine ships turned on at its pinned version, beyond the pinned edition (syntax, built-ins such as `Temporal` and `DisposableStack`, changed steps), since each engine profile does what its engine does (DIFFERENCES.md's rule; DEC-3). Such a proposal MUST be transcribed from the standard's draft where it is merged (the pinned draft commit, db75a09a of Dec 23 2026), else from the proposal's own text at its latest published version, pinned like every input (spec 003 FR7), and turned on only for those profiles; `docs/disagreements.md` lists each one under the engines that ship it, and the edition's text replaces the transcription when an edition includes it. What an engine has with no proposal behind it (SpiderMonkey's `InternalError`, `Error.captureStackTrace`, `Function.prototype.caller`) has no text to transcribe: it is a correction with its page (FR7) for that engine's profile.
- **FR11 — Linking programs.** Programs from several standards MUST combine by one function, `Program.link`, which gives host-defined declarations (FR1) the steps another standard defines (HTML defines several of ECMA-262's host hooks) and refuses a link where a declaration gets two definitions or a definition has no declaration to fill.
- **FR12 — Every sentence outside a list is tied to what makes it true.** A paragraph, definition or requirement that is no algorithm, table, grammar or fact MUST have a mark in its layout, `<p>{{= <mark>}}words`, that says which definitions and theorems of our Lean are what it says (by their whole names), which steps or data of the text do it (by the ids of their clauses and tables), which words of the phrasebook have that meaning, which section of another input says it, which entry of `docs/open-points.md` has what it leaves open, that it only tells the reader something, or that it is not to be done, for a reason from a fixed list. A sentence that means the same wherever it stands MAY have its mark once, in the phrasebook. `cargo xtask gen --check` MUST fail when a mark names something that is not there: Lean that nothing declares, a clause without the steps or data it names, a section that `docs/open-points.md` doesn't have. A mark MUST NOT count as done before a second agent has read it with what it names; `readings.txt` keeps who did, with a number made of the words, the mark and the Lean, and the sentence is open again when that number changes.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `notation_parses_every_construct` (one case per construct of §5.1–5.2) | unit |
| FR2 | `what_is_lost_is_seen`; `TODO` a complete transcription (`xtask gen --coverage` lists every clause, and which are missing) | unit, integration |
| FR3 | `xtask gen --check`; `a_clause_goes_around`, `check_fails_on_a_changed_step`, `ambiguous_phrases_are_refused` | integration, unit |
| FR4 | `xtask gen --check` (twice, identical output); `lean_is_generated_the_same_twice` | integration, unit |
| FR5 | `review: lean/Ecma outside Gen/ holds primitives and the machine only` | review |
| FR6 | `TODO machine_stops_on_failed_assert`; `suite test262` | unit, conformance |
| FR7 | `review: docs/spec-issues/ entries have a minimal program that runs` ; `TODO xtask spec-issues --run` | review, integration |
| FR8 | `TODO xtask conformance test262 --step-coverage` | integration |
| FR9 | `TODO xtask gen --check` for every edition in `external.toml`; `xtask versions --check` | integration |
| FR10 | `review`; `TODO a_shipped_proposal_is_on_for_its_engine_only` (a program of `tests/profiles/` that each engine profile runs as its engine does, and the `strict-spec` profile refuses) | review, integration |
| FR11 | `theorem Ecma.Notation.Test.link_fills`, `theorem Ecma.Notation.Test.link_alone`, `theorem Ecma.Notation.Test.link_refuses_double_definition`, `theorem Ecma.Notation.Test.link_refuses_undeclared` | proof |
| FR12 | `marks_are_read`, `declarations_have_their_whole_names`, `marks_name_what_there_is`, `marks_stay_when_a_clause_is_drafted_again`, `sentences_of_the_phrasebook_are_whole`; `xtask gen --check` | unit, integration |

## Decision log

### DEC-1 — A notation in the SpecTec family

The notation follows SpecTec, the language the WebAssembly specification uses to mechanize itself and that ecma-formal adapted for ECMA-262: algorithms stay readable as the standard writes them, and a printer can reproduce prose. Writing the semantics directly as Lean definitions was rejected: nothing would tie a definition to the text it comes from, and moving to a new edition would be a rewrite. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Transcribe, don't extract

The transcription is written by agents and checked by the round trip, rather than extracted automatically from `spec.html` (the approach of ESMeta, which compiles the spec's prose into an intermediate language). Extraction depends on heuristics about prose and still needs hand fixes; a transcription checked byte for byte has no unchecked step between the text and the data. ESMeta stays useful as an independent oracle for the differential tests. Accepted by vjeux, Dec 28 2026.

### DEC-3 — What engines ship, for their profiles

vjeux, Dec 28 2026, 08:49 Paris, approving the first corrections: "Let's build what is live for these cases instead of the literal spec. Keep it in differences.md": each engine profile does what its live engine does (DIFFERENCES.md). The machine lane found on Dec 29 2026 that every engine's realm has properties beyond ES2026 (explicit resource management, RegExp's statics, `Temporal`, the iterator helpers that came later), and that 6,843 files of test262 name `Temporal`. FR10 therefore transcribes what an engine ships turned on, from the proposal's latest published text, for that engine's profile only, as spec 015 already does for `using`; the `test262` profile has the finished proposals that the pinned test262 tests, and the `strict-spec` profile keeps the published edition. A finished proposal is transcribed from the standard's draft where it is merged, and what an engine has with no proposal is a correction (FR7). Coordinator's decision within vjeux's rule, Dec 29 2026, after notation's reading.

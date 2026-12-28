**ID**: `010-ecma262-as-data` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: notation, ecma-language · **Builds on**: spec 001, spec 003, spec 005

# ECMA-262 as data

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The JavaScript semantics is the text of ECMA-262, transcribed into a formal notation that a program can read and that prints back to the standard's own words. Every algorithm step the machine runs (spec 011) traces to a step of the standard, an auditor can check any line against the spec text, and moving to a newer edition is a diff of the transcription.

## Terms

- **Pinned spec**: the commit of `tc39/ecma262` named in `external.toml` (spec 003 FR7).
- **Notation**: the formal language the transcription is written in: grammar productions, algorithm steps, syntax-directed operations, early error rules, tables, records and the realm's intrinsics (FR1).
- **Transcription**: `spec-data/ecma262/`, the pinned spec written in the notation, one file per clause.
- **Round trip**: printing the transcription back to the standard's text and comparing it with `spec.html` (FR3).
- **Layout sidecar**: name-keyed data (`spec-data/ecma262/layout/`) that holds what the notation does not need but the text has: line breaks, notes, editorial wording, so the round trip can be byte-for-byte.
- **Generated Lean**: `lean/Ecma/Gen/`, produced from the transcription by `cargo xtask gen` (spec 003 FR8).
- **Spec issue**: a place where the pinned spec is ambiguous, contradictory or wrong, found while transcribing or testing (FR7).

## Requirements

- **FR1 — The notation.** The notation MUST express, as data: the lexical and syntactic grammars with parameters and lookahead restrictions (§5.1); algorithm steps with their conventions (§5.2): `Let`, `Set`, `If`, `Repeat`, `For each`, `Return`, `Assert`, `?` and `!` shorthands, `Perform`, records and lists; syntax-directed operations as rules per production, including chain productions; static semantics and early errors; abstract closures; tables (well-known intrinsics, well-known symbols, internal methods and slots); the realm's intrinsics and their property attributes. Its definition lives in `crates/notation/` with a reference document `docs/notation.md`.
- **FR2 — Complete transcription.** Every algorithm, syntax-directed operation, early error rule, grammar production, table and intrinsic of the pinned spec MUST be in the transcription, except Annex sections the web profile does not use when running the minimal host (they are still transcribed: Annex B is part of the web profile, spec 012 FR8). `cargo xtask gen --coverage` MUST list every clause id of `spec.html` and whether it is transcribed; the list MUST be complete for M2 (spec 006).
- **FR3 — Round trip.** `cargo xtask gen --check` MUST print every transcribed clause back to text and compare it with the pinned `spec.html`, after applying the layout sidecar, byte for byte, and MUST fail on any difference. It MUST also check that parsing the printed notation gives back the same data.
- **FR4 — Generation.** `cargo xtask gen` MUST produce `lean/Ecma/Gen/` deterministically: the grammar as data, every algorithm as data (`Ecma.Gen.Alg`), the syntax-directed operations, early errors, tables and the realm. Ids (clauses, algorithms, productions, nonterminals, fields) MUST be sorted and stable, so that a change to one declaration changes only its lines.
- **FR5 — No hand-written semantics in the language.** *(review)* The behavior of the language and its built-ins MUST come from the generated data. Hand-written Lean in `lean/Ecma/` MAY only define the notation's primitives (spec 011 FR2) and the machine; a hand-written special case for one algorithm is a bug unless it is an L1 shortcut with its theorem (spec 030).
- **FR6 — Assertions.** Every `Assert` step of the spec MUST be checked when the machine runs (a failed assertion stops the run with the assertion's clause id and is reported as a spec issue or a bug) and SHOULD, where cheap, be proved to hold for every run (spec 011 FR9).
- **FR7 — Spec issues are written up.** Every spec issue found MUST get a page in `docs/spec-issues/` with the clause, the steps, the observed problem, a minimal program, what the transcription does, and what engines do. Raising it with TC39 needs vjeux's approval (spec 002 FR8).
- **FR8 — Coverage of steps.** The machine MUST be able to record which steps of which algorithms a run reached, and `cargo xtask conformance test262 --step-coverage` MUST report, per algorithm, the steps that no test262 test reaches. The differential generators (spec 004 FR6) use this to aim at unreached steps.
- **FR9 — Moving the pin.** Moving the pinned spec MUST be one commit that updates the transcription, the layout sidecar, the test262 pin and the expectations it changes, and whose message lists the clauses that changed.
- **FR10 — Proposals.** *(review)* Stage 3 proposals that are not in the pinned spec MUST NOT be in the transcription. A proposal that reaches the spec arrives with the next pin.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO notation_parses_every_construct` (one case per construct of §5.1–5.2) | unit |
| FR2 | `TODO xtask gen --coverage` | integration |
| FR3 | `TODO xtask gen --check` | integration |
| FR4 | `TODO xtask gen --check` (twice, identical output) | integration |
| FR5 | `review: lean/Ecma outside Gen/ holds primitives and the machine only` | review |
| FR6 | `TODO machine_stops_on_failed_assert`; `suite test262` | unit, conformance |
| FR7 | `review: docs/spec-issues/ entries have a minimal program that runs` ; `TODO xtask spec-issues --run` | review, integration |
| FR8 | `TODO xtask conformance test262 --step-coverage` | integration |
| FR9 | `review` | review |
| FR10 | `review` | review |

## Decision log

### DEC-1 — A notation in the SpecTec family *(proposed)*

The notation follows SpecTec, the language the WebAssembly specification uses to mechanize itself and that ecma-formal adapted for ECMA-262: algorithms stay readable as the standard writes them, and a printer can reproduce prose. Writing the semantics directly as Lean definitions was rejected: nothing would tie a definition to the text it comes from, and moving to a new edition would be a rewrite. Proposed Dec 28 2026.

### DEC-2 — Transcribe, don't extract *(proposed)*

The transcription is written by agents and checked by the round trip, rather than extracted automatically from `spec.html` (the approach of ESMeta, which compiles the spec's prose into an intermediate language). Extraction depends on heuristics about prose and still needs hand fixes; a transcription checked byte for byte has no unchecked step between the text and the data. ESMeta stays useful as an independent oracle for the differential tests. Proposed Dec 28 2026.

## Open questions

- **OQ1 — Which commit.** Pin the ES2026 edition, or a recent `main` commit with the features engines ship?
- **OQ2 — ecma-formal.** If its author licenses it (spec 001 OQ1), start from its transcription and round-trip tools instead of writing ours.

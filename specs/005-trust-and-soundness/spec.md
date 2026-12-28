**ID**: `005-trust-and-soundness` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 002, spec 004

# Trust and soundness

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A result of slean-typescript is only worth what it rests on. This spec lists everything that is trusted, keeps that list short and fixed, and sets the rules that keep a theorem from quietly depending on something outside it.

## Terms

- **Trusted base**: what a user must believe for a theorem about their program to mean what it says.
- **Assumption**: a statement a theorem relies on without proof, written as a hypothesis of that theorem (FR4), never as an `axiom`.
- **Fidelity**: how closely a model (the transcription of a standard, an environment, a library model) matches what real engines and libraries do. Fidelity is tested (spec 004), not proved.

## Requirements

- **FR1 — The trusted base is this list.** *(review)* A theorem produced by slean-typescript MUST rest only on:
  1. Lean's kernel, with the proofs also replayed by `leanchecker` (FR3);
  2. the transcription of ECMA-262 (spec 010) and of the WHATWG standards (spec 020), each checked to print back to its standard's text (spec 010 FR3) and tested by the suites (spec 004);
  3. the parts of the environments with no formal standard (Node, spec 021 FR1; implementation-defined choices fixed by a profile, spec 012 FR8), tested against the pinned engines;
  4. the TypeScript front end's type stripping (spec 040 FR3), which is outside the semantics: a theorem is about the JavaScript the front end produced, and that JavaScript is tested to equal the official TypeScript emit;
  5. the assumptions the theorem lists as hypotheses (FR4).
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

## Decision log

### DEC-1 — No `native_decide`

`native_decide` trusts the compiler and every `implemented_by` in its way; a result obtained that way is a run, not a proof. Large finite checks that should become theorems use certificates the kernel checks (spec 050 FR10). This is the rule slean follows too. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Assumptions as hypotheses, not axioms

An `axiom` enters every theorem that touches it, invisibly; a hypothesis appears in the statement of each theorem that uses it. Accepted by vjeux, Dec 28 2026.

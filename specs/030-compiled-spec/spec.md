**ID**: `030-compiled-spec` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: compiled · **Builds on**: spec 010, spec 011, spec 014, spec 020, spec 021

# Compiled spec (L1)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

L0 runs every spec step through a generic machine that reads algorithms stored as data. L1 removes that layer of interpretation: from the same transcription, it generates one ordinary Lean function per spec algorithm, in direct style, which Lean compiles to native code. A theorem says each generated function does exactly what the machine does for that algorithm. This is expected to be the largest single speed-up, together with L2 (spec 031).

## Terms

- **Spec monad**: the monad generated functions run in: the configuration's store, environment state, effects log and choice stream as state; abrupt completions, suspension (for generators and async functions) and stops (limits, failed assertions, out of steps) as results.
- **Agreement**: generated function and machine produce the same result and the same configuration for the same arguments, budget and choices (FR3).

## The shape in Lean

```lean
namespace Compiled

/-- Generated: one function per algorithm id, from the same data the machine reads. -/
def call (alg : AlgId) (args : List (Value M)) : SpecM M H (Completion M)

/-- The machine's run of one algorithm call, from a configuration where it is on top. -/
def Machine.callRun (P : Program) (alg : AlgId) (args) : SpecM M H (Completion M)

theorem agree (alg : AlgId) (args) : call alg args = Machine.callRun P alg args
```

## Requirements

- **FR1 — Generated from the transcription.** `cargo xtask gen` MUST produce `lean/Compiled/Gen/` from the same data as `lean/Ecma/Gen/` (spec 010 FR4) and the environments' transcriptions (spec 020 FR1, spec 021), with one function per algorithm and per syntax-directed operation, named after its spec id.
- **FR2 — Direct style, no interpretation.** Generated functions MUST NOT consult the algorithm table at run time: calls to other algorithms are direct calls, locals are Lean variables, steps are sequential code. Suspension points (yield, await) MUST be compiled to resumable states that the machine's frame representation maps to one-to-one.
- **FR3 — Agreement theorem.** `theorem Compiled.agree` MUST state, for every algorithm id and arguments, that the generated function and the machine's run of that call give the same completion, configuration, effects and choices consumed, including stops at limits and budgets. It MUST be proved either per algorithm by proofs that `cargo xtask gen` generates and Lean checks, or once for the generator; generated proofs MUST use only the lemmas of `lean/Compiled/Lemmas/`, which are proved by hand.
- **FR4 — All or nothing.** L1 MUST be enabled for execution only when every algorithm has its generated function and `Compiled.agree` holds for all of them (spec 001 FR1): there is no per-algorithm fallback to the machine. Until then, runs use L0.
- **FR5 — Shortcuts with theorems.** A hand-written faster version of one algorithm (a RegExp matcher that compiles patterns, a sort, a string search) MAY replace the generated function only with `theorem Compiled.shortcut_<alg>` stating it equals the generated function on every input, landed in the same commit (spec 002 FR3).
- **FR6 — Proved assertions disappear.** An `Assert` step MAY be dropped from the generated code only where `theorem Assert.holds_<clause>` proves it (spec 011 FR9); otherwise it stays as a check.
- **FR7 — Same results on every suite.** Every conformance suite MUST give the same result per test on L1 as on L0 (spec 004 FR8).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` | integration |
| FR2 | `TODO compiled_has_no_table_lookup` (no reference to the algorithm table from `Compiled.Gen`) | unit |
| FR3 | `TODO theorem Compiled.agree` | proof |
| FR4 | `TODO xtask layers --check` | integration |
| FR5 | `TODO theorem Compiled.shortcut_*` for each shortcut; `review` | proof, review |
| FR6 | `TODO theorem Assert.holds_*` | proof |
| FR7 | `TODO xtask conformance --layers L1 --compare L0` | conformance |

## Decision log

### DEC-1 — Generate code and its proofs together *(proposed)*

Proving a generator correct once is elegant but slow to get; generating per-algorithm proofs from a small set of hand-proved lemmas gets agreement early and turns each mismatch into a failing proof for one algorithm, which is easy to find. Either way the theorem statement is the same. Proposed Dec 28 2026.

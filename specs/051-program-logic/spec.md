**ID**: `051-program-logic` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: logic · **Builds on**: spec 001, spec 005, spec 011, spec 014, spec 030, spec 041

# Program logic and proof automation

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Proofs about programs need more than the semantics: one line of JavaScript is many spec steps, so reasoning directly about the machine does not scale. This spec is the layer between the semantics and the user's properties: proved rules for what each JavaScript construct does (derived from the semantics, never assumed), a logic for the heap, specifications of built-ins and environment APIs, tactics that use them, the standard shapes of theorems users get, and how a property in a check file becomes a theorem with its proof.

## Terms

- **Derived rule**: a theorem about the semantics describing one construct's effect under side conditions, for example: assigning `o.p = v` where `o` is an ordinary extensible object whose prototype chain has no setter or non-writable `p` and no proxy, sets `o`'s own `p` to `v` and does nothing else.
- **Weakest precondition**: `wp code Q`: the condition on a configuration under which every run of `code` within its budget ends in a configuration satisfying `Q`, or diverges, or stops at a limit the statement allows.
- **Heap assertion**: a statement about part of the store (separation logic), with a frame rule.
- **Theorem shape**: a standard statement form for a class of properties (FR8).

## Requirements

- **FR1 — Derived rules are theorems.** Every rule the logic uses MUST be a Lean theorem about `Machine.Step` (or about L1 through `Compiled.agree`); no rule is an axiom or a hypothesis (spec 005 FR2, FR4).
- **FR2 — Rules per construct.** There MUST be derived rules for: expressions (literals, identifiers, member access, calls, `new`, operators with their coercions), statements (declarations, assignment, control flow, `try`/`catch`/`finally`, loops with invariants), functions and closures, classes, iterators and `for…of`, generators and async functions (as state machines with their suspension points), promises (reactions as jobs), modules; each with the side conditions under which it applies ("plain data": no proxies, getters or setters on the path, no prototype pollution) stated as heap assertions.
- **FR3 — A heap logic.** The logic MUST include a separation logic over the store, with points-to assertions for objects and their properties, a frame rule, and invariants over shared objects, written in `lean/Logic/Heap/` on Lean's own library (spec 003 DEC-4); Iris's design MAY guide it.
- **FR4 — Specifications of built-ins.** Built-ins that programs commonly call (`Array.prototype` methods, `Object.keys`/`entries`/`assign`, `Map` and `Set`, `JSON`, `Promise` combinators, string methods) MUST have specifications proved against their transcribed algorithms, so user proofs use the specification and not the algorithm.
- **FR5 — Specifications of environment APIs.** The DOM, event dispatch, timers, `fetch` and Node APIs the north-star example and the worked examples use MUST have specifications in terms of the environment's state, effects and causes (spec 014), proved against their transcribed algorithms.
- **FR6 — Tactics.** The logic MUST provide tactics that symbolically execute code with the derived rules (`js_step`, `js_run`), discharge side conditions with `simp`, `omega`, `grind`, `decide` and the binary64 lemma library (spec 012 FR2), and leave the user readable goals named after source positions. `bv_decide` MUST NOT be used: when its simplifier does not close a goal, it checks the SAT certificate by compiled evaluation and leaves an axiom of its own, which spec 005 FR2 refuses (DEC-3).
- **FR7 — Inductive invariants from the checker.** For an `invariant` property, the prover MUST state the inductive step per action and event; candidate strengthenings (as in tla-ts's `isStarted` example, where `y >= 0` needs `x >= 0`) MUST be testable with the checker (spec 050) before a proof is attempted, and the prover MUST report the first action whose step fails with the counterexample to induction it found.
- **FR8 — Theorem shapes.** `lean/Logic/Shapes/` MUST define the statements properties translate to (spec 041 FR4), at least:
  - invariant: `∀ s, Reachable P S s → I s`;
  - no effect caused by an event, the north star:
    ```lean
    theorem click_sends_nothing :
        ∀ c, Reachable P S c →
        ∀ c', RunsAfter (.userEvent (click target)) c c' →
          ∀ e ∈ newEffects c c', isRequest e → ¬ causedBy e.cause (clickCause c)
    ```
  - temporal: `eventually`, `leadsTo` under named fairness;
  - equivalence of two functions (FR10);
  - linearizability of a service.
  Each shape comes with a proof strategy and a checker mode.
- **FR9 — Proofs as files.** `lean-web prove` MUST produce a Lean file per property in the project's `.lean-web/proofs/` directory, with the theorem in its shape, the program input it is about (by content hash, spec 040 FR9), the assumptions it takes, and the proof script; the file MUST be checkable by `lake build` alone, without the front end.
- **FR10 — Equivalence of functions.** For two functions (an optimization of a function, a refactor), the prover MUST state and attempt `∀ args, Observation (call f args) = Observation (call g args)` under the declared argument types, with explicit assumptions where the types are unsound (spec 040 DEC-1).
- **FR11 — Assumptions listed.** Every theorem the prover produces MUST be listed by `cargo xtask assumptions` with the hypotheses it takes (spec 005 FR4): typically the program's declared types, `Models.React.Refines` while unproved, and the scenario's choice domains.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask axioms` (no axioms or hypotheses in `Logic`'s rules) | proof |
| FR2 | `TODO theorem Logic.Rules.*`; `TODO derived_rules_examples` | proof |
| FR3 | `TODO theorem Logic.Heap.frame` | proof |
| FR4 | `TODO theorem Logic.Specs.Array.*` | proof |
| FR5 | `TODO theorem Logic.Specs.Dom.*`, `TODO theorem Logic.Specs.Fetch.*` | proof |
| FR6 | `TODO tactic_examples` (each worked example's properties proved with the tactics) | proof |
| FR7 | `TODO induction_failure_reports_cti` | unit |
| FR8 | `theorem Logic.noEffectCausedBy_of_pass` (a finished check proves the shape); the click example's theorems come with spec 006 M7 and M24 | proof |
| FR9 | `TODO prove_writes_checkable_files` | integration |
| FR10 | `TODO equivalence_examples` | proof |
| FR11 | `TODO xtask assumptions` | proof |

## Decision log

### DEC-1 — Derived rules over the spec machine

The logic is derived from the semantics rather than defining its own meaning for JavaScript, so a proof in the logic is a proof about the semantics, and the logic grows rule by rule as programs need it. A separate verification language with its own semantics (the approach of LemmaScript or TScert's calculus) was rejected for the core, though their ideas (contracts, footprints, effect annotations) are welcome on top. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Properties over two runs come second

Some properties compare two runs ("the click changes nothing the server sees", noninterference). A relational shape, with product runs in the checker and relational rules in the logic, comes after the cause-based shapes of FR8 work on the north star (spec 014 DEC-1). Coordinator's decision, Dec 28 2026.

### DEC-3 — No `bv_decide`

In Lean 4.37.1, `bv_decide` checks its SAT certificate by compiled evaluation when its simplifier does not close the goal, and leaves an auxiliary axiom for it, as `native_decide` does; `cargo xtask axioms` refuses it (spec 005 FR2, DEC-1). Bit-vector side conditions are proved with `decide`, `omega`, `simp` or `grind`, or by a certificate checked in the kernel. Found by the tooling agent; coordinator's decision, Dec 28 2026.

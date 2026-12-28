# Prior art

Projects this plan learned from, what each does, and what slean-typescript takes from it. Designs and public results are cited; no code is copied from them (spec 001 DEC-6), and none of them is a dependency (spec 003 DEC-4).

## Checking TypeScript and JavaScript

- **[tla-ts](https://github.com/aidenybai/tla-ts)** (Aiden Bai, 2026). Checks TypeScript by translating it to TLA+: top-level `let` bindings are state, exported functions are actions, exported boolean functions are invariants; parameter types give bounded domains; traces in TLC's format. It runs code either through a direct translation or through `JS.tla`, a JavaScript interpreter written in TLA+, checks with a TypeScript port of TLC, and proves invariants through a port of tlapm. *Taken:* the conventions for plain modules (spec 041 FR1), service checks with linearizability (spec 041 FR3), the emphasis on traces an agent can act on. *Changed:* one semantics for checking and proving (spec 001 DEC-4); default domains that include `NaN`, `-0`, `2 ** 53` and fractions (spec 041 DEC-2).
- **[TScert](https://github.com/cristianoc/TScert)**. Verifies type safety of strict TypeScript against an operational calculus in Lean 4, with a soundness theorem for its checker; verified its own front end and the Pretext library. *Taken:* ideas for type-derived properties (spec 041 FR8) and effect and footprint annotations (spec 051 DEC-1).
- **[LemmaScript](https://docs.lemmascript.org/model/)**. Translates TypeScript with contracts to Dafny or Lean, modeling data as values and `number` as unbounded integers, with the gap documented. *Taken:* contracts as a possible user surface on top of the logic.

## JavaScript semantics

- **[ecma-formal](https://github.com/drcarney66/ecma-formal)** (2026). ECMA-262 formalized in Lean: the spec as data in an ECMA SpecTec notation, checked against `spec.html`; a step machine generic in a model with laws; a concrete engine with binary64 numbers, UTF-16 strings and a parser, proved to implement the spec's machine; proved shortcuts; a spec-step debugger; about 99% of the test262 tests it runs passing, with no wrong answers recorded. *Taken:* the design of specs 010, 011 and 015 (spec 001 DEC-5). Its code is not reused (spec 001 DEC-6). It has no license yet; [#3](https://github.com/drcarney66/ecma-formal/issues/3) asks for one.
- **[ESMeta](https://github.com/es-meta/esmeta)**. Extracts a mechanized specification from ECMA-262 into an executable intermediate language; interpreter, conformance test synthesis, type analysis. *Taken:* as an independent oracle and an idea source for spec-coverage-guided test generation (spec 004 FR6, spec 010 DEC-2).
- **JSCert** (Coq) and **KJS** (K framework): earlier mechanized semantics of ECMAScript 5; evidence that full semantics are feasible and costly when hand-written.

## Browsers and React

- **Modeling and Reasoning about DOM Events** (WebApps 2012): a formal model of DOM event dispatch. *Taken:* event dispatch as an explicit part of the semantics (spec 020 FR3, FR7).
- **[React-tRace](https://arxiv.org/abs/2507.05234)** (2025): a small-step semantics of React hooks (state setters, re-renders, effects) with an interpreter. *Taken:* input for the React model and facts (spec 053).

## Lean infrastructure

- **[Veil](https://github.com/verse-lab/veil)**: transition systems in Lean with explicit-state model checking, temporal checking, SMT-backed invariant checks and proofs. *Taken:* ideas for the checker and liveness (spec 050).
- **[iris-lean](https://github.com/leanprover-community/iris-lean)**: the Iris separation logic in Lean. *Taken:* design ideas for the heap logic (spec 051 FR3).
- **[FloatLib](https://github.com/lean-dojo/FloatLib)**: verified floating point arithmetic in Lean. *Taken:* design ideas for the exact binary64 model (spec 012 DEC-1).
- Lean's own `mvcgen`, `grind` and `omega`: automation for the program logic (spec 051 FR6). `bv_decide` is not used: it leaves an axiom (spec 051 DEC-3).
- The Sail-to-Lean backend for instruction set specifications and **Talos** (a WebAssembly interpreter in Lean for proofs): precedents for large executable semantics in Lean generated from or checked against specifications.

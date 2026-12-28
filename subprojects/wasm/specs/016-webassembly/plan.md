# Plan: WebAssembly

Lane: wasm. Order of work, except that task 3 comes after task 4: the internal form is already the official tool's, so nothing waits for the round trip, and everything after waits for the language in Lean; each task names the requirements it serves and the test that shows it. "The source" is the core specification's SpecTec text, "the document" its prose with the formulas the source is spliced into.

1. **The pinned input** (FR1, FR8; spec 003 FR7). `wasm` in `external.toml`: the specification's repository at the commit its latest published draft was built from (version `20261211`, the W3C Candidate Recommendation Draft of December 11 2026), with the source, the document, the core test suite and the official tool's own expected outputs; and, with task 3, the published pages of that same commit. Nothing of it is copied into the repository. Shown by `cargo xtask fetch`.
2. **A reader of SpecTec** (FR1), `crates/spectec`: its lexical structure, its grammar, and its elaboration into the internal language, where every notation is resolved, every variable has its type and every coercion is written out. Shown by `cargo xtask gen --check`: our internal form of the whole source, printed, equals byte for byte the 11,886 lines the official tool prints for it (`crates/wasm-gen`, which is not a port, compares them).
3. **The round trip** (FR1). The formulas of the document, rendered from what the reader read, are those of the published pages, character for character. Shown by `cargo xtask gen --check`, which fails on a formula that differs and on one that is not compared.
4. **The core language in Lean** (FR1), generated from the internal form: syntax becomes types, functions become definitions, relations and grammars become inductive propositions. Shown by `cargo xtask build Wasm`, and by `gen --coverage`: every definition of the source is generated, or is in the list of those written by hand with the reason (the functions the source leaves to its prose, such as the integer and floating-point operators).
5. **The numbers** (FR1, FR3): integers, floating-point numbers of any format, conversions and vectors, from the prose of the document's chapter on numerics, with each clause quoted and the quotes checked against the pinned text. A result that is not determined is a set. Shown by `nan_results_are_allowed_sets`, and by theorems that each operation is the exact one, rounded.
6. **The text format and scripts** (FR2, FR8): the lexer, the parser with its abbreviations, and the reader of `.wast` scripts, which the test suite is written in; then `suite wasm/core` counts its first scripts (`assert_malformed` of the text format).
7. **The binary format** (FR2): the decoder. Shown by the theorem that it accepts exactly what the generated grammar derives, with the same module, and by the scripts of the binary format.
8. **Validation** (FR1, FR2): the algorithm, after the appendix of the specification. Shown by the theorem that it accepts a module exactly when the generated relation holds of it, and by `assert_invalid`.
9. **The machine** (FR1, FR3): the store, configurations, one step, instantiation and invocation. What a step may choose is a set, and a run takes the choices as an argument. Shown by the theorem that the machine's steps are exactly the steps of the generated relation, with every choice the relation allows; by `machine_config_has_decidable_eq`; and by the rest of `suite wasm/core`.
10. **Engine profiles** (FR3): NaN bits, relaxed SIMD, growth, limits of the stack and the implementation limits of the appendix, each a parameter that picks from the allowed set. Shown by `relaxed_simd_per_profile` and `cargo xtask differential node --wasm` (FR8).
11. **Proposals** (FR4): a version set turns on a proposal by name; without one, exactly the pinned version. Shown by `features_follow_the_version_set`.
12. **Threads** (FR7): shared memories and atomic instructions over the memory model the machine lane builds for ECMA-262. They are a proposal, not part of the pinned version, so they come from the proposal's own specification (FR4). Shown by `suite wasm/threads`.
13. **The JavaScript and Web APIs** (FR5, FR6), with the check and parser lanes, in `lean/Web/` and `lean/Node/`. Shown by `suite wpt/wasm/jsapi` and `suite wpt/wasm/webapi`.

Tasks 6 to 9 land in parts: a chapter of the language at a time, each with its scripts.

## Decisions

- **SpecTec has a reader of its own.** It is a typed language with overloaded notation: what `x y*` means depends on the types declared around it, and the published text is rendered from it with rules of its own. The notation of ECMA-262 (`crates/notation`) shares nothing with that. The reader is a port of the official tool, whose result it has to equal.
- **The generated form is Lean's own types, definitions and propositions, not data for an interpreter** (a change of FR1's wording, DEC-2 of the spec). The source is already formal, so nothing has to be interpreted: Lean checks the types of everything the generator writes, a theorem is about the specification's relation itself, and functions run as compiled code. Data with one interpreter is right for ECMA-262, whose steps are commands. Here validation, instantiation and the grammars are relations that do not say how to compute them.
- **What runs is an algorithm with a theorem.** The decoder, the parser, the validator and the machine are written to be run; each lands with the proof that it answers what the generated relation says, or is listed as unproved in the coverage report until it is there.
- **The version is the latest published draft, not the tag `wg-3.0`.** The tag is of September 2025; more than 400 changes came after it, many of them corrections of the source. The published draft and its source are of the same commit.
- **One version of the core language at a time.** Versions of the core specification only add to each other and correct each other; a second version side by side would double the library for nothing. A proposal adds its own definitions, turned on by the version set that names it (FR4).
- **Two places where the internal form of the official tool says less than the source** are kept in ours: the length of a grammar's symbols (`||X||`, which sizes the sections of a module) and the equations of grammars (`==`, the abbreviations of the text format). The printed form agrees with the official one without them.

## Needed from other lanes

- **tooling**: a generator in a sub-project's folder (`crates/spectec` writes `lean/Wasm/Gen/`), and a suite whose tests are scripts, read by a runner of this folder.
- **machine**: the shared memory model as a library that imports nothing of JavaScript (FR7).
- **check** and **parser**: where the bindings go, once the machine runs (FR5, FR6).

## Not yet

- The document's prose that the official tool generates from the source (its algorithms in words): it restates the same rules, and the round trip compares the formulas.
- Type soundness (the specification's appendix): a theorem of its own, useful to the machine and not needed by it.
- The custom sections that carry no meaning for execution (names, branch hints), beyond accepting them as the specification asks.

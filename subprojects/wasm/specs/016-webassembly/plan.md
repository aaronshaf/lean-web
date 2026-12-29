# Plan: WebAssembly

Lane: wasm. Each task names the requirements it serves and the test that shows it; its number is its name, and not its place in the order. "The source" is the core specification's SpecTec text, "the document" its prose with the formulas the source is spliced into.

**The order** is by what each step unlocks in the whole of the texts, and each step takes a construct everywhere at once (spec 002 FR18). The numbers are a first count of Dec 29 2026; `cargo xtask coverage` will have them (spec 004 FR25).

| Step | Tasks | What it unlocks |
|---|---|---|
| there | 1, 2, 4 | 781 of the 997 definitions of the source |
| first | 6: every grammar of the text format | 138 definitions |
| second | 5: every function that the document defines in its prose | 78 definitions; then all 997 are in Lean |
| third | the rest of 6, and 7, 8, 9: the parser, the decoder, the validator and the machine, for every instruction at once | the 260 files of the core suite, about 65,500 commands |
| fourth | 13: the 36 operations of the embedding appendix, and what else the steps of the JS API and the Web API call | the 113 algorithms of these two texts, which notation transcribes |
| fifth | 3: the round trip | a check of the 1,873 places where the document quotes the source |
| beside them | 12, 11, 10: threads, the other proposals, and the engines' profiles | 13 texts, not counted yet |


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

Tasks 5 to 9 are each done for the whole language at once, never a chapter or an example at a time.

## The language in Lean (task 4)

`crates/wasm-gen` writes one module for each file of the source, in `lean/Wasm/Gen/`; a definition is in the module of its file, or of the last file that it uses. It stops when it can't write a definition, and when one is in none of the modules. How each kind of definition is translated:

- **Names.** Types get Lean's casing (`moduleinst` is `ModuleInst`), in the namespace `Wasm`; functions, relations and grammars keep the source's names, in `Wasm.Spec`. A case or a field is its atom, with `_` for `.` (`.REF_NULL`, `s.FUNCS`); a case without an atom is `mk`. `t_1*` is `t_1s`, a keyword of Lean gets a `_` at its end, and a function that has a relation's name starts with a small letter (`Spec.notImmutReachable`).
- **Types.** Aliases are `abbrev`s, records `structure`s, variants inductive types, recursive ones mutual. A family (`num_`, `unop_`) is a function to types, with one type for the instances that have the same cases, and an equation where an instance is written in two ways (`Num__of_AddrType : Num_ (at.toNumType) = …`). A side condition of a case is a proof that the case carries: `i64x2.avgr_u` cannot be written down. Seven types are Lean's own, and the generator checks that the source defines each as that: `uN(N)` and `sN(N)` are `BitVec N`, `byte` is `UInt8`, `bit` is `BitVec 1`, `char` is `Char`, `list(X)` is `List X` and `name` is `List Char`. The letters that the source uses as types (`N`, `n`, `M`) are written as what they stand for.
- **Subtyping.** `ref <: val` is a function `Ref.toVal` and its partial inverse `Val.toRef?`.
- **Functions.** The clauses are tried in order. A premise that is false leads to the next clause, and so does one that is undefined: an index, `!`, a number out of its type's range, a partial function (DEC-7 of the spec). Where the result of a clause is undefined, the call is. A function where that can happen, or that has no clause for some arguments, gives an `Option`; the generator finds which are total. Numbers are computed exactly, and only have to fit where a type says so. Lean needs three helpers: `f_each` maps a recursive `f` over a list, `f_rev` is a function that the source defines from the end of its list, and a function whose types depend on a partial function takes that function's value as one more parameter.
- **Functions that are relations.** Nine functions have premises that use a relation (`$instantiate`), or clauses that do not say how to find the result. Each is an inductive proposition over its arguments and its result.
- **Relations and grammars** are inductive propositions, a constructor for each rule and production, with everything partial as a premise `e = some v`. A quotient or a difference that is used as a natural number has to be one: `8 ∣ Spec.size nt` and `1 ≤ n` are premises, which the source does not write, and where one does not hold the rule does not apply, as with everything undefined (DEC-7). Both sides of an `or` have to be defined, as both official texts have it. A premise under an iteration is one for each element (`∀ x ∈ xs`; `∀ x y, (x, y) ∈ List.zip xs ys`, with equal lengths apart). `otherwise` is that no earlier rule applies: `¬ Spec.Step_pure.before_<rule> …`, a proposition of its own over the earlier rules that can meet the same input. A grammar relates a string of bytes to its value.
- **What the source leaves open** is a parameter of whatever uses it: `P : Choices` has `$ND` and the choices of relaxed operations (`$R_fmadd`), and `H : Host` what host functions do (`$hostcall`).
- **By hand** is `$utf8single`, whose clauses only say of which bytes a character is the number: it is Lean's own encoder, with the theorem that the clauses, which are generated too, hold of nothing else.

What holds it to the source, besides reading:

- Lean checks the types of everything, and every module goes through the kernel twice.
- **Examples** (`Gen/Examples*.lean`): the source's own evaluator, which the reader has as a port of the official tool's, computes functions, and Lean has to give the same, `none` included. The two share nothing but the source. `gen` prints the numbers.
  - The arguments are searched for by their types (`values.rs`). Each place of an argument has choices: the cases of its type, no element and up to 16, the edges of numbers (0, 1, 2^N, 2^(N-1) and the numbers before them for the widths among the arguments, and every number that the source names there), and widths from 0 to 128. The search takes first what no example has yet.
  - The evaluator notes what becomes of each clause that it comes to: taken, a premise that does not hold, or one that is undefined. `gen` stops when no example shows one of these, unless it is known why: the clause needs a function that is not there yet, or it is in the list `NEVER` (`hand.rs`), whose reasons are theorems in `Wasm.Test.Never`. An entry of that list that an example shows stops it too.
  - Calls whose arguments have to fit together are given in the source's own notation (`given.spectec`), such as the allocation of a module that has two of everything, and a state whose indices are not the addresses. What they give is computed like the rest.
  - Every function with examples has one with a result, or `gen` stops: examples of `none` alone say little.
  - The generator makes single changes in the clauses of each function (`mutants.rs`): a number that is one more, another comparison or operation, two parts in the other order, another variable or case of the same type, a condition the other way round or left out. For each it asks the evaluator whether an example would see it, and the search goes on until one does. How many no example finds is in the list `NOT_FOUND` (`hand.rs`) for each clause, with the reason: the function is the same with the change, or the evaluator cannot compute what would show it (the values are too large, or it needs a function without clauses), and then a theorem of `Wasm.Test.Large` says for all arguments what the function is, or when it has no result. `gen` stops at any other number.
  - `gen --coverage` lists the functions without an example, what no example shows, the changes that none finds, and the choices that none has.
- **Rule by rule** (`complete.rs`): relations and grammars do not compute, so no example reaches them. `gen` reads every constructor back from the text that it wrote, works out from the source what the rule, the clause or the production says, and stops unless the two are the same: each premise, the conclusion, the types of the variables, and what the proposition is over. What `otherwise` negates has to have every earlier rule whose left side can be the same, and a clause that is taken apart a constructor for each case.
  - `gen --check` measures this comparison. It changes every constructor in one place at a time: each premise left out, each word made another one (a variable, a sign, a number, a case, a field, a function), each part of a sequence left out, each two arguments exchanged, each variable given another type or made one with another. It fails if a change gives no difference, and if it has none for some word. Changes that only Lean's types see are counted apart, such as the equation of a `cast`.
  - Both sides share the reader, the names of things, how types reduce, how a rule is taken into its parts, and which functions are partial or propositions; a mistake there would be in both.
  - Of types, and of functions that compute, it only sees that they are there. Examples hold the functions, and types are read.
  - The other side was measured in the reading of Dec 29 2026: of 47,536 single changes in the source, held against the unchanged text, the check saw all but 4,451, and these say the same as before, but for lengths such as `(x+)*`. The source has none; the generator stops at one now.
- **Clause by clause** (`Gen/Clauses.lean`): for each function where one clause can lead to the next, what becomes of every clause is a list, `Spec.<f>_tried`, and Lean proves that the function is what the first clause gives that applies (`Wasm/Tried.lean`). So the order of the clauses and what an undefined premise does are stated once, and not once for each function.
- `Wasm.Test.Language` has small derivations of typing, steps and the binary format, and what cannot be derived.
- `Wasm.Test.Strength` has a wrong version that each named theorem refuses (spec 005 FR13).

The official evaluator is made for what the types of the source need, and stops or errs on some things that functions do. Ours differs in seven places, each marked in `crates/spectec/src/eval.rs` and with a test that fails without it: what is computed for each element is computed after its variables have values; content that is no tuple can be checked, and a field is checked by its own type; an optional value matches an optional pattern; an iteration over an optional value gives an optional one; a function given as an argument gets its name in the clause, and not the other way round; and a case that a smaller type has not is no value of it. For the examples it also stops where it is open whether an earlier clause applies, at a call with an argument that is undefined, and at sequences of more than 4,096 elements. The printed internal form stays the official tool's.

What is not there yet, and stops with its name:

- **78 functions that the document defines in its prose** (`hint(builtin)`): integers and floating-point numbers, conversions, vectors' lanes, bytes of values, and two on sequences. Until tasks 5 and 9 write them, each is a constant without a value (`opaque`) of the type that the source says, so that a theorem can say nothing about what it computes.
- **138 grammars of the text format**, with task 6, where the lexer decides what a token is.
- **The length of `list` and `name`, below 2^32,** which the source has as a side condition. It would be about values of the types being defined, so it is in none of them. It becomes a predicate, `WellFormed`, which the decoder and the parser are proved to give; until then the generated types have values that the source excludes.
- **The document's notation** (files `X.*`, 30 definitions) shows how the document writes grammars and rules, and defines nothing.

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
- A theorem for each kind of change that leaves a function the same: 61 of the 136 mistakes that no example finds (`NOT_FOUND`) have a reason in words, and 75 rest on a theorem.
- The comparison rule by rule for types: their cases, fields and side conditions.
- Examples that are only searched for when the source or the generator changed: the search is most of the time that `gen` takes.
- Type soundness (the specification's appendix): a theorem of its own, useful to the machine and not needed by it.
- The custom sections that carry no meaning for execution (names, branch hints), beyond accepting them as the specification asks.

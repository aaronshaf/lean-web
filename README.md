# lean-web

Check and prove what TypeScript and JavaScript programs do, with Lean.

Your code, React and the browser or Node APIs it calls run on a formal semantics of JavaScript, the DOM and Node written in Lean. On that one semantics you can:

- **model check**: try every order of events and every input within bounds, and get the exact sequence of steps that breaks a rule;
- **prove**: show that a rule holds for every input, every state and every order of events, checked by Lean's kernel;
- **check browsers**: run pages in Chromium, Firefox and WebKit and check what they do, down to pixels, audio samples and network bytes, against what the standards allow ([spec 004](specs/004-testing-and-conformance/spec.md) FR19). The whole stack under the browser (fonts, images, shaders, codecs, protocols) is formalized as sub-projects that stand alone, each in its folder under `subprojects/` ([spec 060](specs/060-sub-projects/spec.md)).

The example this project is built around: *after a click on this button, nothing makes a network request because of that click*, for every state an app can reach. It comes last: first the entire browser and the stack under it are complete in Lean, then the example is proved for a TypeScript app, and then for a React app ([spec 001](specs/001-architecture/spec.md) FR10).

**Status: being built; nothing runs yet.** Work started on Dec 28 2026 with milestone M1, the walking skeleton ([spec 006](specs/006-milestones-and-lanes/spec.md)). The [specs](specs/README.md) lay out every piece, its requirements and how it is tested. Start with [spec 001](specs/001-architecture/spec.md) and spec 006. To build and check the project from a clone, see [docs/building.md](docs/building.md).

## How it fits together

```
your TypeScript ──► front end (Rust): type stripping, module graph, types, harness
                         │
                         ▼
             ┌──────────────────────────────────────────────┐
  checks ──► │ L4  library models (React …)                 │ ◄── proofs
             │ L2  compiled programs (closures)             │
             │ L1  compiled spec (one Lean function per     │
             │     spec algorithm)                          │
             │ L3  engine data structures                   │
             │ L0  reference semantics: ECMA-262 as data,   │
             │     the machine, web and Node environments   │
             └──────────────────────────────────────────────┘
```

- **L0** is the semantics. Everything else is a faster way to run it, and each layer comes with a theorem that it behaves like L0. A layer without its theorem never runs.
- Everything outside the program is an explicit **choice**: which task runs next, when a timer fires, what the network answers, what the user clicks, what `Date.now()` and `Math.random()` return. A run is its starting state plus its choices, so every counterexample can be replayed.
- Every host **effect** (a request, a storage write, a navigation, output) is logged with the **cause** that led to it, so "because of the click" is something the semantics can state.
- Every upstream (ECMA-262, the web standards, Node, React, TypeScript, the bundler) is a **version** chosen by a version set. Each defaults to its latest published version; other versions are added beside it as data and swapped by name.

## The specs

- Cross-cutting: [001 architecture](specs/001-architecture/spec.md), [002 project rules](specs/002-project-rules/spec.md), [003 repository and tooling](specs/003-repository-and-tooling/spec.md), [004 testing and conformance](specs/004-testing-and-conformance/spec.md), [005 trust and soundness](specs/005-trust-and-soundness/spec.md), [006 milestones and lanes](specs/006-milestones-and-lanes/spec.md)
- JavaScript (L0): [010 ECMA-262 as data](specs/010-ecma262-as-data/spec.md), [011 machine and model](specs/011-machine-and-model/spec.md), [012 numbers, strings and implementation choices](specs/012-numbers-strings-and-implementation-choices/spec.md), [013 built-ins](specs/013-built-ins/spec.md), [014 host interface, choices, causes and effects](specs/014-host-choices-causes-effects/spec.md), [015 parsing and early errors](specs/015-parsing-and-early-errors/spec.md)
- Environments: [020 web platform](specs/020-web-platform/spec.md), [021 Node](specs/021-node/spec.md)
- Speed layers: [030 compiled spec](specs/030-compiled-spec/spec.md), [031 compiled programs](specs/031-compiled-programs/spec.md), [032 engine data structures](specs/032-engine-data-structures/spec.md), [033 library models](specs/033-library-models/spec.md)
- Front end and user surface: [040 TypeScript front end](specs/040-typescript-front-end/spec.md), [041 properties, harnesses and reports](specs/041-properties-harnesses-reports/spec.md)
- Checking and proving: [050 model checker](specs/050-model-checker/spec.md), [051 program logic and proof automation](specs/051-program-logic/spec.md), [052 effect analysis](specs/052-effect-analysis/spec.md), [053 React](specs/053-react/spec.md)

Related work and what this project takes from it: [docs/prior-art.md](docs/prior-art.md).

## License

MIT, except `spec-data/`: text copied from the standards keeps each standard's own copyright notice and license, which sit beside it in `spec-data/<standard>/<version>/LICENSE.md`. The few Lean files that are ported from an engine or a library say so at their head and keep its license, which is in `spec-data/<implementation>/<version>/LICENSE.md`.

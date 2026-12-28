**ID**: `040-typescript-front-end` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: front-end · **Builds on**: spec 001, spec 005, spec 015

# TypeScript front end

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

From a TypeScript project to the semantics' input (spec 001 FR8): JavaScript for each module, exactly as TypeScript would emit it; the module graph as the target environment resolves it; the types TypeScript's checker resolved, for bounds and for properties; source maps back to the TypeScript; and the harness. The front end is a Rust tool outside the semantics: its output is tested, not trusted, and theorems are about the JavaScript it produced (spec 005 FR1).

## Terms

- **Project**: a `tsconfig.json` (or a directory with `package.json`), the files it includes, and its dependencies in `node_modules`.
- **Type table**: for each declaration and expression the harness refers to, the type the TypeScript checker resolved, as data (FR5).
- **Target**: the environment the project runs in: `web` (spec 020) or `node` (spec 021), and its resolution conditions.

## Requirements

- **FR1 — A Rust tool.** The front end MUST be the `crates/front` crate, run as `lean-web front <project>` and through the user commands of spec 041.
- **FR2 — Parsing TypeScript.** The front end MUST parse TypeScript and TSX with a parser that accepts what the TypeScript compiler of the version set accepts, and MUST refuse what it refuses, with TypeScript's diagnostic codes.
- **FR3 — Type stripping equals TypeScript's emit.** For each module, the emitted JavaScript MUST be byte-identical to what the version set's TypeScript compiler (the latest published release by default) emits with the project's options for the target (`target`, `module`, `jsx`, `useDefineForClassFields`, `experimentalDecorators`, `verbatimModuleSyntax`, `importsNotUsedAsValues`, `preserveConstEnums`, …), including enums, namespaces, parameter properties, decorators, import elision and the JSX transform (`react-jsx` with `react/jsx-runtime`, or classic `React.createElement`). Where byte identity is impossible (comments, formatting), the emitted programs MUST parse to the same Parse Nodes.
- **FR4 — Module graph.** The front end MUST resolve every import as the target resolves it: for `node`, Node's resolution (spec 021 FR2); for `web`, the bundler plugin's rules (FR11). It MUST list every module with its resolved specifier, kind (ES module, CommonJS, JSON, asset) and source. Non-code imports (CSS, images) MUST become modules that export what the bundler plugin says the bundler gives (a URL string, an object), and MUST be listed as such. Build-time constants (`process.env.NODE_ENV`, `import.meta.env`) MUST be replaced only as the bundler plugin and the project's configuration say, and listed.
- **FR5 — Types from the official checker.** The type table MUST come from the official TypeScript compiler of the version set (the latest published release by default), run as an external program through its programmatic API; the front end MUST NOT implement type checking. It MUST include: parameter and return types of exported functions and methods, types of top-level `let` bindings, union members and literal types, object and tuple shapes, generic instantiations at the use sites the harness names, and whether `strictNullChecks` is on.
- **FR6 — Parse certificates.** The front end MAY send, with each module's JavaScript, a parse tree as a certificate (spec 015 FR6).
- **FR7 — Harness extraction.** The front end MUST find the harness declarations of spec 041 (exported state, actions, invariants, properties, scenarios in `*.check.ts` files) and emit them as data with their types.
- **FR8 — Source maps.** Every emitted module MUST come with a source map from JavaScript ranges to TypeScript ranges, and traces (spec 041 FR10) MUST show TypeScript positions.
- **FR9 — The input format.** The front end's output MUST be one directory: per module its JavaScript, source map and optional certificate; `graph.json`, `types.json`, `harness.json`; and a manifest with hashes. The Lean side reads it through one loader (`Run.Input.load`), and `theorem`s about a program refer to the module sources by content hash.
- **FR10 — Tested against TypeScript and bundlers.** `cargo xtask conformance ts-emit` MUST compare FR3's output with TypeScript's emit on TypeScript's own compiler test baselines and on the npm corpus (spec 021 FR13); module graphs MUST be compared with Node's resolver (node target) and with each bundler plugin's real bundler (web target) on fixtures (FR11).
- **FR11 — Bundlers are plugins (DEC-3).** For the web target, everything a bundler decides MUST sit behind one interface, `Bundler`, in `crates/front/src/bundler/`: resolution (conditions, aliases, `tsconfig` paths, `browser` fields), transforms (the JSX runtime, defined constants, environment variables and their prefixes), what asset imports evaluate to (CSS, images, JSON, `?url` and `?raw` style queries), the entry (the HTML page and its module scripts), and the mode (development or production). Each plugin names the bundler release it follows, from the version set. The first plugin MUST follow Vite at its latest published release and MUST be checked against Vite's own build of the fixtures: the module graph, what each asset import evaluates to, and the replaced constants. Other bundlers (webpack, esbuild, Rspack, Next.js) are added as plugins without changing the rest of the front end.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `front_cli_smoke` | integration |
| FR2 | `TODO xtask conformance ts-emit --parse` (accept/refuse parity on TypeScript's test cases) | conformance |
| FR3 | `TODO xtask conformance ts-emit` | conformance |
| FR4 | `TODO resolution_fixtures_node`, `TODO resolution_fixtures_web` | differential |
| FR5 | `TODO type_table_fixtures` | unit |
| FR6 | `TODO theorem Parse.check_sound` (spec 015) | proof |
| FR7 | `TODO harness_extraction_cases` | unit |
| FR8 | `TODO source_map_roundtrip` | unit |
| FR9 | `front_end_input_roundtrip`, `changed_files_are_refused`; `input_refuses_what_it_does_not_know`, `sha256_examples` (`Run.Input`); `TODO` the same directory read by `Run.Input.load` in a check that runs | integration, unit |
| FR10 | `TODO xtask conformance ts-emit` | conformance |
| FR11 | `TODO bundler_vite_matches_vite` (fixtures built by Vite and by the plugin; graphs, asset values and constants compared); `review: no bundler-specific code outside crates/front/src/bundler/` | differential, review |

## Decision log

### DEC-1 — Keep the types, run the JavaScript

vjeux asked on Dec 28 2026 whether reading the raw TypeScript types would help write better rules than transpiled JavaScript. The answer adopted here: the semantics runs the type-stripped JavaScript, since types are erased at runtime, and the types travel beside it as data, to give the checker its input domains, proofs their assumptions, some properties for free (spec 041 FR8), and rule writers names for things. Types are unsound in TypeScript (`any`, casts, unchecked index reads), so they are assumptions that the runtime checks or that proofs carry, never facts. Accepted by vjeux, Dec 28 2026.

### DEC-2 — The official checker for types

Writing a TypeScript type checker is a project of its own and would never match the official one exactly. The front end calls the official compiler as an external program for types, whichever implementation its latest published release ships, and only parses and strips types itself (FR2, FR3). Accepted by vjeux, Dec 28 2026.

### DEC-3 — Bundlers are plugins, Vite first

vjeux, Dec 28 2026: "bundler: can you make them pluggable and build one to start?" Bundler conventions sit behind one interface (FR11). Vite comes first: React's documentation recommends it for apps built without a framework, and it is the most common setup for new React apps. A project names its bundler in its configuration (spec 041 FR12); without one, the front end uses the Vite plugin when it finds a Vite configuration and refuses to guess otherwise. Coordinator's decision for the choice of Vite, Dec 28 2026.

**ID**: `016-webassembly` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: wasm · **Builds on**: spec 010, spec 011, spec 014, spec 060

# WebAssembly

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

WebAssembly as browsers and Node run it: the core language, its JavaScript API and its Web API. Its core specification is written formally, in SpecTec, so it is transcribed from that source and checked against its published text like ECMA-262 (spec 010), and run by a machine of its own whose memories, tables and globals JavaScript can share. Where the core specification allows more than one result (the bits of a NaN, relaxed SIMD, whether memory grows), the semantics gives exactly the allowed set, and each engine profile pins what its engine does (spec 001 FR13). The core language is the sub-project `subprojects/wasm/` (spec 060); the JavaScript and Web APIs are bindings in the main project's environments.

## Terms

- **Core specification**: the WebAssembly Core Specification at its latest published version (spec 003 FR7), with its SpecTec source.
- **JS API** and **Web API**: the WebAssembly JavaScript Interface and Web API specifications, at their latest published versions.

## Requirements

- **FR1 — The core language from its formal source.** The syntax, validation and execution of the core specification MUST be read from its SpecTec source by a reader whose result equals the official tool's, checked by a round trip against the published text (spec 010 FR3), and generated into Lean as types, functions and inductive relations (DEC-2). A machine in `subprojects/wasm/lean/Wasm/`, whose configurations hold the store of modules, functions, memories, tables, globals, tags and structured data, MUST run it, with the theorem that its steps are those of the generated relation.
- **FR2 — Binary and text formats.** Decoding of the binary format and parsing of the text format MUST be exact, and every decoding and validation error MUST be the one the specification gives.
- **FR3 — Nondeterminism as allowed sets.** NaN bit patterns, relaxed SIMD results, the failure of `memory.grow` and `table.grow`, and resource limits MUST be choices constrained to what the core specification allows; each engine profile MUST pin what its engine does.
- **FR4 — Features by version.** Every feature of the pinned version of the core specification MUST be in; a proposal outside it MAY be enabled only by a version set that names it (spec 003 FR12).
- **FR5 — JavaScript API.** `WebAssembly.Module`, `Instance`, `Memory`, `Table`, `Global`, `Tag`, `Exception`, `validate`, `compile` and `instantiate`, the conversion of values between JavaScript and WebAssembly, and calls across the boundary MUST follow the JS API specification, transcribed with the web standards' tools (spec 020 FR1, FR2).
- **FR6 — Web API.** `compileStreaming` and `instantiateStreaming`, their checks of the response's type and of the page's policies (spec 029 FR1), and the module's fetch as a request effect (spec 020 FR8) MUST follow the Web API specification.
- **FR7 — Threads.** Shared memories and atomic instructions MUST follow the same memory model as ECMA-262's, with agents that are workers (spec 024 FR1, FR2).
- **FR8 — Conformance.** The core specification's test suite (its `.wast` scripts) and WPT's `wasm` directories MUST run under spec 004 FR2, and `cargo xtask differential <engine> --wasm` MUST compare generated modules with the engines (spec 004 FR6).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (round trip of the core specification) | integration |
| FR2 | `TODO suite wasm/core` (the scripts of the binary and text formats) | conformance |
| FR3 | `TODO nan_results_are_allowed_sets`; `TODO relaxed_simd_per_profile` | unit |
| FR4 | `TODO features_follow_the_version_set` | unit |
| FR5 | `TODO suite wpt/wasm/jsapi` | conformance |
| FR6 | `TODO suite wpt/wasm/webapi` | conformance |
| FR7 | `TODO suite wasm/threads` | conformance |
| FR8 | `TODO xtask conformance wasm`; `TODO xtask differential node --wasm` | conformance, differential |

## Decision log

### DEC-1 — From the official formal source

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". WebAssembly is part of that stack, and its core specification is maintained in SpecTec; transcribing that source keeps the transcription close to the standard by construction, leaving only the JS and Web APIs to read from prose. Coordinator's decision, Dec 28 2026.

### DEC-2 — Lean's own types and relations, not data in the notation

The core specification is formal already: its source has types, functions and inductive relations, and says nothing about how to compute with them (validation picks types it does not name, instantiation quantifies over the addresses it will allocate, a grammar only derives). Data in the notation of ECMA-262 would need an interpreter that decides what the source leaves open, and theorems would be about that interpreter. Generated as Lean's own types, definitions and inductive propositions, the source is the semantics itself, Lean checks everything the generator writes, functions run as compiled code, and what runs (decoder, validator, machine) is an algorithm proved to answer what the relations say. Until that proof is done for an algorithm, the coverage report lists it as unproved, and no theorem rests on it (spec 005). Proposed by the wasm lane; coordinator's decision, Dec 28 2026.

**ID**: `006-milestones-and-lanes` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001–005

# Milestones and lanes

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How the work is ordered and split so that many agents can build it in parallel without stepping on each other: milestones with exit criteria that can be checked, lanes that each own a part of the repository and a set of specs, and the protocol a lane follows from its first task to a spec becoming Active.

## Terms

- **Lane**: a unit of ownership: one to three agents that own a set of directories and specs (FR2). A lane is active or dormant.
- **Coordinator**: the lane that owns specs 001–006, the landing queue, the cycle and releases.
- **Exit criterion**: a check a milestone ends with; every one names a command or a theorem.

## Milestones

Milestones follow spec 001 FR10's order; their numbers are names, and their order puts each one after the milestones it builds on (DEC-6): M0, M1, M2, M16, M14, M15, M3, M9, M21, M10, M13, M4, M17, M11, M12, M18, M19, M20, M22, then M5, M6, M7, M8, and M24 last. Where a milestone needs a part of a later one, that part comes first: spec 065's painting before M12 ends, its rasterizer before M17 (on `main` already), spec 024's workers (FR1 to FR3) before M21's policies for workers, and spec 068's AV1 before M18's AVIF. Lanes may start a later milestone's work when agents are free, and a sub-project's milestone may end early, but a milestone counts as done only once every milestone before it in this order is. **Complete** means, for every suite and comparison a subsystem milestone names: no `unsupported` left but what a decision in its spec excludes by name, no `fail`, no `crash`, no timeout and no stop at a limit of the semantics, every run reaching its result within the release check's budget of at most 1 billion steps, 30 minutes and 16 GB a run (spec 001 FR10; an error that an engine's profile throws at that engine's limit is a result); a skip that the expectations list is green but not complete. A run that needs a part of a later milestone (a test that also runs in a worker, before M10) is listed as `unsupported` with that milestone as its reason, and counts in that milestone's exit; at M22 no such line is left. Each milestone ends when all its exit criteria hold on `main`.

- **M0 — The plan.** This repository with the specs. Exit: vjeux has read the specs and accepted, changed or rejected each decision.
- **M1 — Foundations.** What every subsystem builds on; no checker, proofs about programs or causes, which come at the end (DEC-7).
  - `cargo xtask` with `spec-check`, `deps`, `public-check`, `fetch`, `gen --check`, `axioms`, `replay`, `pre-push`, `full-check --landing` (spec 003, 004).
  - The notation and its round trip for ECMA-262 (spec 010); the machine and the exact model (spec 011, 012); the parser (spec 015); the minimal test host and `$262` (spec 014 FR9).
  - test262 slices running with expectations at every landing that reaches them: `language/expressions/addition`, `language/statements/if`, `language/statements/function`, `built-ins/Promise/prototype/then` (spec 004).
  - Exit: `xtask full-check --landing` green in under five minutes; `gen --check` round-trips ES2026's transcription; the four slices pass against their expectations. All three hold on `main` since Dec 28 2026 (DEC-7); M1 counts, for the order and for releases (spec 007 FR7, FR8), once M0 does.
- **M2 — ECMA-262 at L0.** The whole pinned ECMA-262 transcribed, round-tripping, compiled to the machine (spec 010, 011, 012, 013, 015). Exit: test262 with every directory run, complete (above): no `unsupported` but what a decision of specs 010 to 015 excludes by name, zero `fail`, zero `crash`, and no timeout, the property escapes included, through fast paths for what their runs spend their steps on (matching character classes against Unicode's properties, building long strings), each proved equal to the text's algorithm (spec 012); `xtask differential node` running for a fixed budget in the cycle with no open disagreement older than a week.
- **M3 — Web platform, phase 1.** Spec 020's phase 1 scope, from the standards' own text (DEC-4). It starts with the slice of DEC-4: Infra's primitives; the DOM standard's nodes and trees with the mutation algorithms, `EventTarget`, `Event` and event dispatch; HTML's event loop with its task queues, microtask checkpoint, timers, `queueMicrotask` and activation behavior; Web IDL's ECMAScript binding algorithms; the URL parser; and `fetch()` up to the request it makes, with the response chosen (spec 014). It then goes on to the whole of phase 1. No web algorithm is written by hand: hand-written Lean is only the primitives the notation needs and the choice points of spec 014 (spec 020 FR1), and a step not yet transcribed stops with `unsupported` and the standard's section. Exit: no hand-written web algorithm left in `lean/Web/` (review); the WPT directories of spec 020 FR11 complete (above), with WPT's `wasm` tests that run in a page: 260 of `wasm/core`, 15 of `wasm/proposals`, 49 of `wasm/jsapi` (82 of them also in M14's shell) and 43 of `wasm/webapi`; `xtask differential chromium` and `firefox` running in the cycle.
- **M4 — Node, whole.** Spec 021, every phase of its FR22, with spec 040 FR16, the stripping of types that Node does itself. Exit: every directory of Node's tests that spec 021 FR11 lists complete (above); `xtask differential node` covering module graphs, timers, file system, network and process programs.
- **M5 — Front end, user surface and checker.** Specs 040, 041 and 050, with spec 014's causes, fairness and the effect kinds that properties are stated over (FR4, FR6, FR13, FR16 to FR19, Annexes E and F) and the cause points of each transcription (spec 020 FR1), which come here and not before (DEC-7). Exit: the JavaScript handed over equal to the projects' own pipelines on TypeScript's baselines and the fixtures (spec 040 FR3, FR10); a TypeScript app without React (a page whose own code handles the DOM) with a scenario model checked end to end with a source-mapped trace; the race examples of spec 041 FR11 give the expected traces and counts.
- **M6 — Speed: L1 and L2.** Spec 030 and 031. Exit: `theorem Compiled.agree` and `theorem Closure.sound` checked; test262 and the WPT slices give identical results on L0 and on L1+L2 (spec 004 FR8); `xtask bench` shows the speed-up on its scenarios.
- **M7 — Proofs on real code.** Spec 051, 052. Exit: the effect analysis with its soundness theorem; the click example's theorem for a real TypeScript app without React (a page whose click handlers change the DOM through its own code) checked, with its assumptions listed by `xtask assumptions`.
- **M8 — L3.** Spec 032. Exit: `theorem Fast.refines` checked and the suites identical on the fastest stack.
- **M9 — Web platform, phases 2 and 3.** Spec 020's phase 2 (origins, CORS, credentials and cookies, shadow trees, `XMLHttpRequest`, history and navigation, ranges and traversal, forms) and phase 3, which makes every standard of its Scope complete (FR17, FR18, FR21, FR22, FR24, FR26 and FR27, by its FR28). Exit: every directory of spec 020 FR29 complete (above); `xtask differential webkit` running in the cycle.
- **M10 — Workers, storage and networking.** Spec 024 FR1–FR11 with ECMA-262's memory model. Exit: spec 024 FR17's directories for workers, service workers, messaging, WebSocket, EventSource, IndexedDB, storage, cookies, Web Crypto and files complete (above), with WPT's `wasm/serialization` (24 files), its worker test, and the runs in a worker of every `wasm` test; the memory model's litmus cases find every allowed outcome and no other.
- **M11 — Style.** Spec 022's first phase: CSS syntax, selectors, the cascade, values, the CSSOM, media queries, exact invalidation. Exit: their WPT directories complete (above); `getComputedStyle` equal to Chromium's on generated pages in the cycle.
- **M12 — Layout and rendering.** Spec 022's second and third phases. Exit: the layout directories of spec 022 FR22 complete (above); `xtask differential chromium --layout` and `firefox --layout` in the cycle; `theorem Visual.no_shift_above_fold` checked on a sample page.
- **M13 — Devices and the inventory.** Spec 024 FR12–FR14 and FR19 (the built-in AI APIs). Exit: spec 024 FR17's directories for devices and permissions complete (above); `xtask web-apis --inventory` lists every interface with the spec that models it.
- **M14 — WebAssembly.** Spec 016. Exit: the core specification's test suite complete (above), and the 82 files of WPT's `wasm/jsapi` that also run in a JavaScript shell; WPT's other `wasm` tests count in M3's exit (the pages of `wasm/core`, `wasm/proposals`, `wasm/jsapi` and `wasm/webapi`) and in M10's (`wasm/serialization`, and every test's runs in a worker); `xtask differential node --wasm` in the cycle.
- **M15 — Intl.** Spec 017. Exit: test262's `intl402` complete (above) under each engine profile's CLDR.
- **M16 — Unicode, compression and cryptography.** Specs 061, 062, 063. Exit: Unicode's conformance files, each compression format's vectors, NIST's and Wycheproof's vectors, all complete (above).
- **M17 — Fonts.** Spec 064. Exit: shaping equal to HarfBuzz on its tests and on the font corpus; glyph images equal to FreeType's under the profiles that use it; `theorem Fonts.exact_coverage_is_area` checked.
- **M18 — 2D rendering and images.** Specs 065, 066, 023. Exit: the image formats' conformance suites decoded exactly; canvas and SVG WPT complete (above); frames equal to Chromium's software rendering on reference tests and generated pages.
- **M19 — Shaders and GPU.** Specs 067, 026. Exit: Khronos's WebGL conformance tests and the WebGPU conformance test suite complete (above), every result in its allowed set.
- **M20 — Media and audio.** Specs 068, 027. Exit: the codecs' conformance streams decoded exactly or within their tolerance; the media and Web Audio WPT directories complete (above); `OfflineAudioContext` output equal to Chromium's under its profile.
- **M21 — Network protocols and security policies.** Specs 069, 029. Exit: h2spec and the protocols' suites complete (above); WPT's `fetch`, `cookies` and policy directories complete (above); a browser's traffic checked against the semantics in the cycle.
- **M22 — Browsers checked.** Spec 004 FR19, spec 001 FR13. Exit: `xtask check-browser` for Chromium, Firefox and WebKit at every level of observation in the cycle, with every difference classified.
- **M24 — React, last.** Specs 053 (every phase of its FR8) and 033, once every milestone before it in the order holds (spec 001 FR10, DEC-10). Exit: React's production build (spec 053 FR1) loads, renders a component tree and handles a click on L0, its observations equal to Chromium's; React's own tests (spec 004 FR22) complete (above); a TypeScript React app with a scenario model checked end to end with a source-mapped trace; React facts stated as hypotheses and the click example's theorem for a real React component (spec 053 FR9) checked, with its assumptions listed by `xtask assumptions`; the React model (spec 033) used by checks, with its counterexamples replayed on real React; each React fact either proved against React's code or still listed, with the count going down release by release.

The subsystem milestones come before M5 to M8, and all of them before M24 (DEC-6). Lanes of different subsystem milestones may work at the same time when agents are free, as FR1 allows when this spec records it: the browser's lanes (css, layout, graphics, web-apis) may start once M3 is done (vjeux, Dec 28 2026: "Okay please put the whole browser in the plan"), and no agent works on React (spec 053, the React model of spec 033) before M24. The standalone sub-projects (spec 060) wait for no milestone of the JavaScript semantics, so their lanes may start whenever an agent is free, within FR4's cap; M12 needs spec 064's shaping and metrics, so the fonts lane comes before it; WebAssembly and Intl may start once M2 is done (vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it", and "You may want to split into sub projects").

## Lanes

Each lane owns directories and specs; others touch them only for small interface fixes named as such in the commit.

- **coordinator**: specs 001–006 and 060, `AGENTS.md`, `DIFFERENCES.md`, the landing queue, the cycle, releases. Active from M0.
- **tooling**: `xtask/`, `external.toml`, the scoreboard (spec 003; spec 004 FR10, FR14). Active from M1.
- **notation**: `crates/notation/`, the notation itself, round trip and generation (spec 010 FR1–FR5). Active from M1.
- **ecma-language**: transcription of ECMA-262's language clauses (types, abstract operations, executable code and execution contexts, syntax-directed operations, statements, expressions, functions, classes, scripts and modules) in `spec-data/ecma262/` (spec 010 FR2). Active from M1.
- **ecma-builtins**: transcription of the built-in clauses (spec 013). Active from M2, one to three agents split by clause groups (spec 013 FR2).
- **machine**: `lean/Ecma/` outside `Gen/`: the machine, lowering, the abstract model and its laws (spec 011). Active from M1.
- **numerics**: `lean/EcmaEngine/` numbers, strings, BigInt, Unicode data, profiles (spec 012). Active from M1.
- **parser**: `lean/EcmaParse/` (spec 015). Active from M1.
- **host**: `lean/Host/` (spec 014). Active from M1.
- **conformance**: `crates/conformance/`, expectations files (spec 004 FR1–FR5, FR8). Active from M1.
- **differential**: `crates/differential/` (spec 004 FR6, FR7, FR13). Active from M2.
- **web-dom**: DOM, WebIDL bindings, HTML elements (spec 020 FR2–FR4). Active from M3, starting with the slice of DEC-4.
- **web-loop**: the HTML event loop, timers, messaging, user input, rendering opportunities (spec 020 FR5–FR7). Active from M3, starting with the slice of DEC-4.
- **web-net**: Fetch, URL, Encoding, storage, resource loading, navigation (spec 020 FR8–FR10). Active from M3.
- **css**: `lean/Web/Css/`, the CSS standards' transcriptions, style and the CSSOM (spec 022 FR1–FR6). Active from M11.
- **layout**: `lean/Web/Layout/`, layout, fonts and text, rendering, visual stability (spec 022 FR7–FR20). Active from M12.
- **graphics**: `lean/Web/Graphics/`, canvas, images in documents, SVG and frames (spec 023). Active from M18.
- **web-apis**: `lean/Web/Apis/`, workers, shared memory, messaging across agents, WebSocket and the other networking APIs, storage, Web Crypto, files, devices and the API inventory (spec 024). Active from M10.
- **gpu**: `lean/Web/Gpu/`, WebGL and WebGPU (spec 026). Active from M19.
- **media**: `lean/Web/Media/`, media elements, the media APIs, Web Audio and WebRTC's media (spec 027). Active from M20.
- **security**: `lean/Web/Security/`, the security and privacy policies (spec 029). Active from M21.
- **wasm**: `subprojects/wasm/`, WebAssembly (spec 016). Active from M14.
- **intl**: `lean/Intl/`, ECMA-402 and its locale data (spec 017). Active from M15.
- **unicode**: `subprojects/unicode/`, the Character Database and Unicode's algorithms (spec 061). Active from M16.
- **compression**: `subprojects/compression/`, the compression formats (spec 062). Active from M16.
- **crypto**: `subprojects/crypto/`, cryptography and certificates (spec 063). Active from M16.
- **fonts**: `subprojects/fonts/`, font files, hinting, shaping and glyph rasterization (spec 064). Active from M17.
- **raster**: `subprojects/raster/`, 2D rasterization, compositing, filters and color (spec 065). Active from M18.
- **images**: `subprojects/images/`, the image formats (spec 066). Active from M18.
- **shaders**: `subprojects/shaders/`, GLSL ES, WGSL and the GPU pipelines (spec 067). Active from M19.
- **codecs**: `subprojects/codecs/`, containers and the video and audio codecs (spec 068). Active from M20.
- **net**: `subprojects/net/`, the network protocols (spec 069). Active from M21.
- **node-modules**: module resolution and loading, CommonJS and ES modules (spec 021 FR2–FR4). Active from M4.
- **node-runtime**: the Node event loop, process, timers, events, Buffer, fs, net, http, crypto (spec 021 FR5–FR10). Active from M4.
- **front-end**: `crates/front/` (spec 040). Active from M5; the stub that passes JavaScript through stays as it is until then.
- **surface**: the property API, harnesses, reports (spec 041, `crates/report/`). Active from M5 (DEC-7).
- **checker**: `lean/Check/` (spec 050). Active from M5 (DEC-7).
- **compiled**: `lean/Compiled/`, `lean/Closure/` (spec 030, 031). Active from M6.
- **fast**: `lean/Fast/` (spec 032). Active from M8.
- **logic**: `lean/Logic/` (spec 051). Active from M7 (DEC-7).
- **effects**: `lean/Effects/` (spec 052). Active from M7.
- **react**: `lean/Models/`, `lean/React/` (spec 033, 053). Active from M24, after every other milestone (DEC-6).

## M1 assignment

The coordinator lands everything (FR10). Five agents build M1, each covering several lanes:

1. **tooling** (lanes tooling, conformance): the Cargo workspace; `cargo xtask` with M1's commands (`spec-check`, `deps`, `public-check`, `fetch`, `gen --check`, `axioms`, `replay`, `pre-push`, `full-check --landing`); `external.toml` and `versions.toml` with the `latest` set (spec 003); the test262 runner with expectations (spec 004 FR1, FR4, FR5).
2. **notation** (lanes notation, ecma-language): `crates/notation`; the notation's Lean types in `lean/Ecma/Notation/`; M1's slice of the latest edition transcribed in `spec-data/ecma262/<edition>/`, its round trip, and its generation into `lean/Ecma/Gen/` (spec 010); and the web slice of DEC-4, now the start of M3 (DEC-7): the readers of the WHATWG standards' published sources (Bikeshed and Wattsi output) and of Web IDL, the slice transcribed in `spec-data/<standard>/<version>/`, its round trip, and its generation into `lean/Web/Gen/` (spec 020 FR1, FR2).
3. **machine** (lanes machine, numerics): the machine, lowering, model and laws in `lean/Ecma/` outside `Notation/` and `Gen/`; the exact model in `lean/EcmaEngine/` (spec 011, 012).
4. **parser** (lanes parser, and the host lane's test host): `lean/EcmaParse/` for the slice (spec 015); the minimal test host with `$262` in `lean/Host/Test/` (spec 014 FR9); the runner executables in `lean/Run/` except `lean/Run/Check/`.
5. **check** (lanes host, web-dom, web-loop, checker, logic, surface, front-end, in miniature): the host interface with choices, causes, effects and observations in `lean/Host/` outside `Test/` (spec 014); the web environment in `lean/Web/` outside `Gen/`: the host's hooks, choices and effects around the generated slice, nothing that a standard's text defines (spec 020 FR1, DEC-4); the checker in `lean/Check/` and its executable in `lean/Run/Check/` (spec 050); the theorem shapes and the skeleton theorem in `lean/Logic/` (spec 051); the front end as a stub that passes JavaScript through (spec 040).

The interfaces between them are spec 011's model, machine and host seam (`HostOps`, FR12–FR14) and spec 014's host shapes: agents 3 and 5 land those signatures first, and agent 2 lands the notation's Lean types first. Agents may message each other directly to exchange signatures and branch names; decisions and spec changes go through the coordinator.

From Dec 28 2026, 23:11 Paris (DEC-7), M1 holds without the checker, the logic, the surface and the causes: the check agent's lanes are host, web-dom and web-loop, building M3 from notation's transcriptions, and the checker, logic, surface and front-end lanes wait for M5 and M7.


## Sub-project assignment

From Dec 28 2026, five more agents work on the sub-projects of spec 060, alongside the five of M1, each in its own folders and through the same landing queue (FR10):

6. **compression-unicode** (lanes compression, unicode): `subprojects/compression/` first, which fonts and images need, then `subprojects/unicode/` (specs 062, 061).
7. **fonts** (lane fonts): `subprojects/fonts/` (spec 064).
8. **raster-images** (lanes raster, images): `subprojects/raster/` first, then `subprojects/images/` (specs 065, 066).
9. **crypto** (lane crypto): `subprojects/crypto/` (spec 063).
10. **wasm** (lane wasm): `subprojects/wasm/`, and the JavaScript and Web APIs' bindings in `lean/Web/` and `lean/Node/` when the core runs (spec 016).

Their milestones (M14, M16–M18) start now, as FR1 allows when this spec records why: these sub-projects import nothing of the JavaScript semantics, so they wait for none of M1–M13.
## Requirements

- **FR1 — Milestones in order.** *(review)* A lane MUST NOT start work that belongs to a later milestone than the next one, unless the coordinator records why in this spec. Exit criteria MUST be checked on `main` by the command or theorem they name before a milestone is called done.
- **FR2 — Ownership.** *(review)* Every directory MUST belong to exactly one lane, as listed above. A change to another lane's directory MUST be a small interface fix and say so in its commit message.
- **FR3 — A lane starts with a plan.** Before its first code, a lane MUST write `specs/<NNN-slug>/plan.md` for each spec it owns: the tasks in order, each naming the requirements it serves and the test that will show it; the interfaces it needs from other lanes; what it will not do yet.
- **FR4 — Agent count.** *(review)* At most 10 agents MUST work on this project at once, helpers counted and the coordinator not (DEC-3); a lane goes dormant before another starts when the cap is reached. The cap is this project's alone.
- **FR5 — Interfaces are specs.** *(review)* The types and theorem statements one lane gives another (the model's laws, the host interface, the choice and effect types, the layers' theorems, the input format, the observation type) MUST be written in the owning spec before either side codes against them. Changing one is a spec change: vjeux decides.
- **FR6 — Definition of done for a task.** *(review)* A task MUST NOT be called done before its tests cite the requirements it serves, the landing check is green, another agent has read it (spec 002 FR11), and the spec's Verification cells it covers name real tests instead of `TODO`.
- **FR7 — A spec becomes Active.** When every requirement of a spec has a resolving Verification entry, its lane MUST ask vjeux to mark it Active. `cargo xtask spec-check` MUST then hold it there.
- **FR8 — Progress is numbers.** *(review)* Lanes MUST report progress as numbers the tools print: suite counts by status (spec 004 FR14), requirements with resolving entries (spec 003 FR6), theorems checked and assumptions left (spec 005 FR4), benchmark rows (spec 004 FR12). Status reports without them are not progress.
- **FR9 — Blocked means said.** *(review)* A lane that waits on another MUST name the requirement it waits for in its `plan.md` and tell the coordinator; it MUST NOT build a local substitute (spec 002 FR5).
- **FR10 — The coordinator lands.** *(review)* Agents MUST NOT push to the public repository. A lane hands a finished branch to the coordinator, who runs the landing check and the public check on it, makes sure another agent has read it, and lands it on `main`.
- **FR11 — Readers and backups.** Every lane MUST have a reader and a backup reader, listed here; a hand-off goes to the backup when the reader has not started within 30 minutes, and the coordinator is told. Readers: machine by parser (backup notation); parser by machine (backup tooling); notation by parser (backup check); check by notation (backup machine); tooling by parser (backup machine); compression-unicode by fonts (backup raster-images); fonts by raster-images (backup compression-unicode); raster-images by fonts (backup compression-unicode); crypto by wasm (backup compression-unicode); wasm by crypto (backup parser). The coordinator's own spec commits are read by the lane that knows their subject best, and lanes' spec-only commits by the coordinator. A reader who asked for changes MUST confirm the corrected text before it lands with their name (spec 002 FR11, FR17).
- **FR12 — Every spec audited by its owner.** *(review)* Each spec MUST be made exhaustive against the texts it models (vjeux, Dec 28 2026, 13:08) by its owning lane, or by the coordinator for specs whose lane has not started, in a spec-only commit read as FR11 says.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: milestone exit criteria checked by their commands` | review |
| FR2 | `TODO xtask owners --check` (every directory listed in `OWNERS.toml`, generated from this spec) | integration |
| FR3 | `xtask spec-check` (a lane's spec has `plan.md` once a test protects it) | integration |
| FR4 | `review` | review |
| FR5 | `review: interface types and theorem statements appear in the owning spec` | review |
| FR6 | `review` | review |
| FR7 | `xtask spec-check`; `active_specs_need_resolving_entries` | integration, unit |
| FR8 | `review` | review |
| FR9 | `review` | review |
| FR10 | `review: every commit on main was landed by the coordinator` | review |
| FR11 | `what_lands_was_read` (with `Read-by:`, spec 002 FR11); `review: hand-offs moved to the backup after 30 minutes, corrected texts confirmed` | unit, review |
| FR12 | `review: each spec's audit commit, read` | review |

## Decision log

### DEC-1 — A walking skeleton first (superseded by DEC-7)

M1 builds every layer the click example needs in miniature before any layer is built in full, so the interfaces between lanes (model laws, host interface, choices, effects, checker, theorem shapes) are exercised end to end early, when they are cheap to change. Building L0 completely first was rejected: the interfaces would be designed without their users. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Speed after proofs on L0

Proofs (M7) are first developed against L0 and L1 rather than waiting for L3 and L4, because the simulation theorems make them carry over. Speed work starts at M6 with L1 and L2, the largest expected gains. Accepted by vjeux, Dec 28 2026.

### DEC-3 — Ten agents, independent of slean

vjeux, Dec 28 2026: "Can you have a maximum of 5 subagents for this work. This is independent from the slean project. Please go for it." The project has its own coordinator and its own cap (FR4), and M1 starts with the assignment above. The same day, at 12:17 Paris, once the sub-projects of spec 060 gave work that conflicts little with the first five lanes: "Do it to 10". The five new agents take sub-projects (the sub-project assignment above).

### DEC-4 — M1's web slice from the standards' text

vjeux, Dec 28 2026, 12:52 Paris, after the check lane's audit found wrong answers in the hand-written web environment (the order of a click's events, the `location` setter that Web IDL's `[PutForwards]` defines, a style's `url()` load not logged, coarse tasks): "For m1, can we focus on actual full spec correctness instead of building an adhoc thing that is likely wrong and will need tons of small iterations". M1's web environment is the slice of the standards the click example in miniature runs, transcribed and generated as spec 020 FR1 and FR2 ask, instead of a model written by hand: what it covers is right by construction, and what it does not cover stops instead of guessing. The hand-written models in `lean/Web/` are deleted when the generated slice replaces them (no two paths, spec 002), and the skeleton theorem is proved again on the slice. The notation lane writes the readers of the WHATWG sources; the check lane binds the generated code to the host. Coordinator's decision on the split, Dec 28 2026.

### DEC-5 — Readers, backups and audits, enforced

vjeux, Dec 28 2026, 15:17 Paris: "Okay, please enforce that all the subagents are doing an exhaustive job. In their nature they are likely trying to cheat." Then, 15:24, asking whether any process was suboptimal: hand-offs waited on readers, so each lane got a backup (FR11), and a reader now confirms the corrected text before it lands under their name; every spec is audited by its owner (FR12). Coordinator's decision, Dec 28 2026.

### DEC-6 — The entire browser first, the apps' examples and React last

vjeux, Dec 28 2026, 21:47 Paris: "Can you update the overall plan to focus on completeness of subsystems before going to react work", and at 21:51: "Same for the click handler of a typescript app. Let's do it last after we have the entire browser in lean". The milestones keep their numbers as names, and their order (above) now runs: ECMA-262 (M2), WebAssembly and Intl (M14, M15), the web platform whole (M3, M9), Node whole (M4, which now takes every phase of spec 021), workers, style, layout and devices (M10 to M13), graphics, GPU, media and network (M18 to M21), the standalone sub-projects (M16, M17 and theirs in M14, M18 to M21) whenever agents are free, and browsers checked (M22); then the front end, the checker, the proofs and the speed layers with the example for a TypeScript app (M5 to M8, without React); and React last (M24), which takes every React exit criterion that M3, M5, M7 and M8 had. M1 keeps its example in miniature, on a page of plain JavaScript, as the walking skeleton's exit. Decided by vjeux, Dec 28 2026 (spec 001 DEC-10).

The tooling lane's reading (Dec 28 2026) found that the first order let a milestone end before what it builds on: of the 44 dependencies between subsystem milestones, 20 pointed to a later one (Node needs workers, zlib, crypto, TLS and HTTP/2; workers need the policies and the protocols; layout needs Unicode, fonts and raster). The order above is sorted by those dependencies, with the four that no order can avoid named with the part that goes first. It also found that "green against its expectations" lets listed skips pass, so **complete** now means no `unsupported` but what a decision excludes by name; that spec 020's phase 3 and spec 024 FR19 had no milestone (now M9 and M13), that the checker belongs to M5, that most of WPT's `wasm` tests need pages or workers (counted in M3 and M10, M14 keeping the 82 that also run in a shell), that tests which also run in a worker belong to M10's exit until workers are in, and that Node's own stripping of types (spec 040 FR16) belongs to M4. Coordinator's decision, Dec 28 2026, within vjeux's order.

### DEC-7 — No walking skeleton: the checker, proofs, causes and effects at the end

vjeux, Dec 28 2026, 23:11 Paris: "Please stop the "walking skeleton" and the effect work. This should happen at the very end". This replaces DEC-1, the part of DEC-4 that proves the skeleton theorem again on the slice, and the line of DEC-6 that kept the example in M1. M1 is now the foundations alone (tooling, ECMA-262's transcription, the machine, the parser, the test host, test262's slices), which hold on `main`; the web slice of DEC-4 is the start of M3, from the standards' text as before; the checker, the property surface and spec 014's causes and the effect kinds that only properties read come in M5, effect analysis and proofs about programs in M7, after every subsystem. What a run outputs (printed text, test results, and what tests compare) stays with the subsystems as their observation (spec 014 FR8), and the cause code already on `main` stays as it is until M5: spec 014 FR18 requires that causes change no answer, and its theorem `Host.ledger_is_invisible` comes with the causes in M5. Decided by vjeux, Dec 28 2026 (spec 001 DEC-12).

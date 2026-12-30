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

Milestones are checkpoints of completeness, not a schedule (DEC-8); their numbers are names. The subsystem milestones (M2, M3, M4, M9 to M23 and M25; M26 after all of these) are worked on side by side, one agent for each subsystem (DEC-10), and each subsystem is taken to complete before its agent takes another (DEC-9, FR1). Each is worked on horizontally (spec 002 FR18): every pinned text of the subsystem is read and transcribed in bulk, by construct, whatever milestone its sections belong to. A subsystem milestone ends whenever its exit holds on `main`, in any order, and spec 004 FR25's counts say how far each one is. Only the milestones that use the whole browser come after all of them (spec 001 FR10, DEC-6, DEC-7): M5, M6, M7 and M8, then M24 last. **Complete** means, for every suite and comparison a subsystem milestone names: no `unsupported` left but what a decision in its spec excludes by name, no `fail`, no `crash`, no timeout and no stop at a limit of the semantics, every run reaching its result within the release check's budget of at most 1 billion steps, 30 minutes and 16 GB a run, or within its own limit if `tests/long-runs.toml` names it (spec 001 FR10, DEC-14; an error that an engine's profile throws at that engine's limit is a result); a skip that the expectations list is green but not complete. A run that needs a part of another milestone (a test that also runs in a worker, before M10 holds) is listed as `unsupported` with that milestone as its reason, and counts in that milestone's exit; at M22 no such line is left. Each milestone ends when all its exit criteria hold on `main`. A row of the map (a subsystem) is **complete** when every text of its Scope is pinned and has a reader, every unit of those texts is transcribed and closed with no paragraph left that nobody has looked at (spec 004 FR25), and its suites and comparisons are complete as just defined, or each failure stands in `docs/disagreements.md`, and its README shows how each part of it is used from Lean (spec 003 FR19); a milestone with several rows ends when all of them are complete (FR1, DEC-9).

- **M0 — The plan.** This repository with the specs. Exit: vjeux has read the specs and accepted, changed or rejected each decision.
- **M1 — Foundations.** What every subsystem builds on; no checker, proofs about programs or causes, which come at the end (DEC-7).
  - `cargo xtask` with `spec-check`, `deps`, `public-check`, `fetch`, `gen --check`, `axioms`, `replay`, `pre-push`, `full-check --landing` (spec 003, 004).
  - The notation and its round trip for ECMA-262 (spec 010); the machine and the exact model (spec 011, 012); the parser (spec 015); the minimal test host and `$262` (spec 014 FR9).
  - test262 slices running with expectations at every landing that reaches them: `language/expressions/addition`, `language/statements/if`, `language/statements/function`, `built-ins/Promise/prototype/then` (spec 004).
  - Exit: `xtask full-check --landing` green in under five minutes; `gen --check` round-trips ES2026's transcription; the four slices pass against their expectations. All three hold on `main` since Dec 28 2026 (DEC-7); M1 counts for releases (spec 007 FR7, FR8) once M0 does.
- **M2 — ECMA-262 at L0.** The whole pinned ECMA-262 transcribed, round-tripping, compiled to the machine (spec 010, 011, 012, 013, 015). Exit: test262 with every directory run, complete (above): no `unsupported` but what a decision of specs 010 to 015 excludes by name, zero `fail`, zero `crash`, and no timeout, the property escapes included, through fast paths for what their runs spend their steps on (matching character classes against Unicode's properties, building long strings, and the collection of garbage, which visits a chain of WeakMap keys once for each key today), each proved equal to the text's algorithm (spec 012); `xtask differential node` running for a fixed budget in the cycle with no open disagreement older than a week.
- **M3 — Web platform, phase 1.** Spec 020's phase 1 scope, from the standards' own text (DEC-4), transcribed in bulk, by construct, with the other texts of its subsystem (DEC-8, DEC-9). No web algorithm is written by hand: hand-written Lean is only the primitives the notation needs and the choice points of spec 014 (spec 020 FR1), and a step not yet transcribed stops with `unsupported` and the standard's section. Exit: no hand-written web algorithm left in `lean/Web/` (review); the WPT directories of spec 020 FR11 complete (above), with WPT's `wasm` tests that run in a page: 260 of `wasm/core`, 15 of `wasm/proposals`, 49 of `wasm/jsapi` (82 of them also in M14's shell) and 43 of `wasm/webapi`; `xtask differential chromium` and `firefox` running in the cycle.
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
- **M23 — PDF.** Spec 070. Exit: the JBIG2 conformance streams decoded exactly and those of JPEG 2000 within the errors that T.803 allows; the corpora of pdf.js and PDFium rendered and compared with each viewer under its profile, every difference classified (spec 070 FR21).
- **M25 — SQLite.** Its spec will be number 071 (spec 060 DEC-7, by vjeux's decision). Exit: `node:sqlite` runs on it, with Node's `test/sqlite` complete (above); SQLite's own tests that need nothing but SQL and the database file, complete; generated statements answered as the pinned SQLite answers them.
- **M26 — WebDriver, browser extensions and the developer tools.** The last subsystems of the browser (spec 001 DEC-15), begun when M2 to M4, M9 to M23 and M25 hold; their specs will be numbers 042 to 044. Exit: WPT's `webdriver/` complete (above); the extensions of a pinned corpus run as in their browser; every command and event of the DevTools protocol answered as the pinned browser answers it.
- **M24 — React, last.** Specs 053 (every phase of its FR8) and 033, once every other milestone holds (spec 001 FR10, DEC-10). Exit: React's production build (spec 053 FR1) loads, renders a component tree and handles a click on L0, its observations equal to Chromium's; React's own tests (spec 004 FR22) complete (above); a TypeScript React app with a scenario model checked end to end with a source-mapped trace; React facts stated as hypotheses and the click example's theorem for a real React component (spec 053 FR9) checked, with its assumptions listed by `xtask assumptions`; the React model (spec 033) used by checks, with its counterexamples replayed on real React; each React fact either proved against React's code or still listed, with the count going down release by release.

Every subsystem milestone comes before M5 to M8, and all of them before M24 (DEC-6). Among the subsystem milestones none waits for another's number (DEC-8), and they go on side by side, one agent for each subsystem, which it takes to complete before it takes another (DEC-9, DEC-10): the browser's lanes (web-dom, web-loop, web-net, css, layout, graphics, web-apis, gpu, media, security), Node's lanes, Intl, WebAssembly and every sub-project (spec 060) each work on the whole of their texts when they have their agent, within FR4's cap of agents (vjeux, Dec 28 2026: "Okay please put the whole browser in the plan"; 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it", and "You may want to split into sub projects"). No agent works on React (spec 053, the React model of spec 033) before M24, nor on the lanes of M5 to M8 before every subsystem milestone holds.

## Lanes

Each lane owns directories and specs; others touch them only for small interface fixes named as such in the commit.

- **coordinator**: specs 001–006 and 060, `AGENTS.md`, `DIFFERENCES.md`, the landing queue, the cycle, releases. Active from M0.
- **tooling**: `xtask/`, `external.toml`, the scoreboard (spec 003; spec 004 FR10, FR14). Active from M1.
- **notation**: `crates/notation/`, the notation itself, round trip and generation (spec 010 FR1–FR5). Active from M1.
- **ecma-language**: transcription of ECMA-262's language clauses (types, abstract operations, executable code and execution contexts, syntax-directed operations, statements, expressions, functions, classes, scripts and modules) in `spec-data/ecma262/` (spec 010 FR2). Active from M1.
- **ecma-builtins**: transcription of the built-in clauses (spec 013). Active now, one to three agents split by clause groups (spec 013 FR2).
- **machine**: `lean/Ecma/` outside `Gen/`: the machine, lowering, the abstract model and its laws (spec 011). Active from M1.
- **numerics**: `lean/EcmaEngine/` numbers, strings, BigInt, Unicode data, profiles (spec 012). Active from M1.
- **parser**: `lean/EcmaParse/` (spec 015). Active from M1.
- **host**: `lean/Host/` (spec 014). Active from M1.
- **conformance**: `crates/conformance/`, expectations files (spec 004 FR1–FR5, FR8). Active from M1.
- **differential**: `crates/differential/` (spec 004 FR6, FR7, FR13). Active while its subsystem has an agent (the map; DEC-9).
- **web-dom**: DOM, WebIDL bindings, HTML elements (spec 020 FR2–FR4). Active while its subsystem has an agent (the map; DEC-9).
- **web-loop**: the HTML event loop, timers, messaging, user input, rendering opportunities (spec 020 FR5–FR7). Active while its subsystem has an agent (the map; DEC-9).
- **web-net**: Fetch, URL, Encoding, storage, resource loading, navigation (spec 020 FR8–FR10). Active while its subsystem has an agent (the map; DEC-9).
- **css**: `lean/Web/Css/`, the CSS standards' transcriptions, style and the CSSOM (spec 022 FR1–FR6). Active while its subsystem has an agent (the map; DEC-9).
- **layout**: `lean/Web/Layout/`, layout, fonts and text, rendering, visual stability (spec 022 FR7–FR20). Active while its subsystem has an agent (the map; DEC-9).
- **graphics**: `lean/Web/Graphics/`, canvas, images in documents, SVG and frames (spec 023). Active while its subsystem has an agent (the map; DEC-9).
- **web-apis**: `lean/Web/Apis/`, workers, shared memory, messaging across agents, WebSocket and the other networking APIs, storage, Web Crypto, files, devices and the API inventory (spec 024). Active while its subsystem has an agent (the map; DEC-9).
- **gpu**: `lean/Web/Gpu/`, WebGL and WebGPU (spec 026). Active while its subsystem has an agent (the map; DEC-9).
- **media**: `lean/Web/Media/`, media elements, the media APIs, Web Audio and WebRTC's media (spec 027). Active while its subsystem has an agent (the map; DEC-9).
- **security**: `lean/Web/Security/`, the security and privacy policies (spec 029). Active while its subsystem has an agent (the map; DEC-9).
- **wasm**: `subprojects/wasm/`, WebAssembly (spec 016). Active while its subsystem has an agent (the map; DEC-9).
- **intl**: `lean/Intl/`, ECMA-402 and its locale data (spec 017). Active while its subsystem has an agent (the map; DEC-9).
- **unicode**: `subprojects/unicode/`, the Character Database and Unicode's algorithms (spec 061). Active while its subsystem has an agent (the map; DEC-9).
- **compression**: `subprojects/compression/`, the compression formats (spec 062). Active while its subsystem has an agent (the map; DEC-9).
- **crypto**: `subprojects/crypto/`, cryptography and certificates (spec 063). Active while its subsystem has an agent (the map; DEC-9).
- **fonts**: `subprojects/fonts/`, font files, hinting, shaping and glyph rasterization (spec 064). Active while its subsystem has an agent (the map; DEC-9).
- **raster**: `subprojects/raster/`, 2D rasterization, compositing, filters and color (spec 065). Active while its subsystem has an agent (the map; DEC-9).
- **images**: `subprojects/images/`, the image formats (spec 066). Active while its subsystem has an agent (the map; DEC-9).
- **shaders**: `subprojects/shaders/`, GLSL ES, WGSL and the GPU pipelines (spec 067). Active while its subsystem has an agent (the map; DEC-9).
- **codecs**: `subprojects/codecs/`, containers and the video and audio codecs (spec 068). Active while its subsystem has an agent (the map; DEC-9).
- **net**: `subprojects/net/`, the network protocols (spec 069). Active while its subsystem has an agent (the map; DEC-9).
- **pdf**: `subprojects/pdf/`, PDF as browsers' viewers show it (spec 070). Active while its subsystem has an agent (the map; DEC-9).
- **node-modules**: module resolution and loading, CommonJS and ES modules (spec 021 FR2–FR4). Active while its subsystem has an agent (the map; DEC-9).
- **node-runtime**: the Node event loop, process, timers, events, Buffer, fs, net, http, crypto (spec 021 FR5–FR10). Active while its subsystem has an agent (the map; DEC-9).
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
2. **notation** (lanes notation, ecma-language): `crates/notation`; the notation's Lean types in `lean/Ecma/Notation/`; M1's slice of the latest edition transcribed in `spec-data/ecma262/<edition>/`, its round trip, and its generation into `lean/Ecma/Gen/` (spec 010); and, once ECMA-262 is complete (DEC-9), the web standards in bulk (DEC-8): the readers of the WHATWG and W3C standards' published sources (Bikeshed and Wattsi output) and of Web IDL, every pinned web text transcribed in `spec-data/<standard>/<version>/` by construct, its round trip, and its generation into `lean/Web/Gen/` (spec 020 FR1, FR2).
3. **machine** (lanes machine, numerics): the machine, lowering, model and laws in `lean/Ecma/` outside `Notation/` and `Gen/`; the exact model in `lean/EcmaEngine/` (spec 011, 012).
4. **parser** (lanes parser, and the host lane's test host): `lean/EcmaParse/` for the slice (spec 015); the minimal test host with `$262` in `lean/Host/Test/` (spec 014 FR9); the runner executables in `lean/Run/` except `lean/Run/Check/`.
5. **check** (lanes host, web-dom, web-loop, checker, logic, surface, front-end, in miniature): the host interface with choices, causes, effects and observations in `lean/Host/` outside `Test/` (spec 014); the web environment in `lean/Web/` outside `Gen/`: the host's hooks, choices and effects around the generated slice, nothing that a standard's text defines (spec 020 FR1, DEC-4); the checker in `lean/Check/` and its executable in `lean/Run/Check/` (spec 050); the theorem shapes and the skeleton theorem in `lean/Logic/` (spec 051); the front end as a stub that passes JavaScript through (spec 040).

The interfaces between them are spec 011's model, machine and host seam (`HostOps`, FR12–FR14) and spec 014's host shapes: agents 3 and 5 land those signatures first, and agent 2 lands the notation's Lean types first. Agents may message each other directly to exchange signatures and branch names; decisions and spec changes go through the coordinator.

From Dec 28 2026, 23:11 Paris (DEC-7), M1 holds without the checker, the logic, the surface and the causes: the check agent's lanes are host, web-dom and web-loop, building M3 from notation's transcriptions, and the checker, logic, surface and front-end lanes wait for M5 and M7. From Dec 29 2026, 02:09 Paris (DEC-8), every agent works horizontally: notation transcribes every pinned web text in bulk, the CSS standards and the rest of the browser's included, and the lanes take the constructs that spec 004 FR25's counts show holding back the most units, not what one page needs. From Dec 29 2026, 12:56 Paris (DEC-9), each agent takes one subsystem to complete before it takes another, and works horizontally within it.


## Sub-project assignment

From Dec 28 2026, five more agents work on the sub-projects of spec 060, alongside the five of M1, each in its own folders and through the same landing queue (FR10):

6. **compression-unicode** (lanes compression, unicode): `subprojects/compression/` first, which fonts and images need, then `subprojects/unicode/` (specs 062, 061).
7. **fonts** (lane fonts): `subprojects/fonts/` (spec 064).
8. **raster-images** (lane raster): `subprojects/raster/`, and the canvas, SVG and geometry of the web (specs 065, 023). The images, which its name is from, are images' (DEC-10).
9. **crypto** (lane crypto): `subprojects/crypto/` (spec 063).
10. **wasm** (lane wasm): `subprojects/wasm/`, all of WebAssembly to complete: the core language, the text format, the decoder, the embedding operations, the JS API and the Web API (spec 016, DEC-9).

Their milestones (M14, M16–M18) started Dec 28 2026: these sub-projects import nothing of the JavaScript semantics, so they wait for none of the others. Since DEC-9 each sub-project agent takes its own subsystem to complete before it takes another, working on the whole of its specs by construct (spec 060 FR11).

Since Dec 30 2026, 00:23 Paris, seven more have what had no agent (DEC-10):

11. **intl** (lane intl): `lean/Intl/`, ECMA-402 and its data (spec 017).
12. **node** (lanes node-modules, node-runtime): `lean/Node/`, what Node's JavaScript gets from C++ (spec 021).
13. **net** (lane net): `subprojects/net/` (spec 069).
14. **media** (lanes codecs, media): `subprojects/codecs/` first, then `lean/Web/Media/` (specs 068, 027).
15. **images** (lane images): `subprojects/images/` (spec 066).
16. **gpu** (lanes shaders, gpu): `subprojects/shaders/` first, then `lean/Web/Gpu/` (specs 067, 026).
17. **pdf**: `subprojects/pdf/`, with the decoders that PDF adds (spec 070).

Each begins with a reader for the form that most of its texts' units have, and hands that off with the Lean it generates, before the rest (DEC-10).

## The map

Every subsystem of spec 001 FR10's items 1 to 4, who works on it now, and where it stands is spec 004 FR25's count (FR13). The order of the queue below is the order in which subsystems without an agent get one.

| Subsystem | Specs | Agent now | Checkpoint |
|---|---|---|---|
| ECMA-262 | 010–015 | notation (the text's open units: definitions, tables, laws and sentences), machine (machine, exact model, and the causes of every test262 run that doesn't pass) | M2 |
| WebAssembly | 016 | wasm (all of it, to complete: the core language, the text format, the decoder, the JS API and the Web API) | M14 |
| Intl | 017 | intl | M15 |
| Temporal | 010 FR10, 013 (shipped by all three engines; its calendars and time zones with 017) | parser | M2 |
| Web platform | 020 | check (every text of its list, by construct, the devices among them, with Infra, Web IDL, Encoding, URL, DOM and Fetch closed first); notation once ECMA-262 is complete (DEC-9) | M3, M9 |
| Node | 021 | node (from Node's source, spec 021 DEC-6) | M4 |
| CSS, layout and rendering | 022 | notation's reader has read every text once; the rest after ECMA-262 (DEC-9); its readings: queue, 2nd | M11, M12 |
| Canvas, SVG and frames | 023 | raster-images (the sentences of HTML's canvas, SVG and geometry, nearly complete); the rest after Raster (DEC-9); SVG's readings: queue, 3rd | M18 |
| Workers, storage and devices | 024 | check (the texts of its list, the devices among them, after the web platform's dependencies; DEC-9) | M10, M13 |
| WebGL and WebGPU | 026 | gpu, after Shaders | M19 |
| Media and audio | 027 | media, after Codecs | M20 |
| Security policies | 029 | check (the texts of its list, after the web platform's dependencies; DEC-9) | M21 |
| Unicode | 061 | compression-unicode (boundaries, bidirectional text, emoji, identifiers, domain names), after compression; intl (case, collation) | M16 |
| Compression | 062 | compression-unicode | M16 |
| Cryptography | 063 | crypto | M16 |
| Fonts | 064 | fonts | M17 |
| Raster | 065 | raster-images (all of it, to complete: the exact functions, Skia's stages, formulas and tables, the canvas's algorithms, compositing, gradients, filters and ICC; DEC-9) | M18 |
| Images | 066 | images | M18 |
| Shaders | 067 | gpu | M19 |
| Codecs | 068 | media | M20 |
| Network protocols | 069 | net | M21 |
| PDF | 070 | pdf | M23 |
| SQLite | 071, to be written | queue, 1st: its agent writes the spec first | M25 |
| WebDriver | 042, to be written | at the end, after every row above (spec 001 DEC-15) | M26 |
| Browser extensions | 043, to be written | at the end, after WebDriver | M26 |
| Developer tools | 044, to be written | at the end, after the extensions | M26 |

## Requirements

- **FR1 — Started subsystems to complete, one agent each, horizontally within each.** *(review)* Each agent MUST work on one subsystem of the map at a time and take it to complete (Milestones) before it takes another (DEC-9). The subsystems go on side by side, one agent each (DEC-10); a second agent works on a subsystem only where the work splits with nothing shared (ECMA-262's text and its machine). Within its subsystem an agent MUST work by construct across all of its texts (DEC-8; spec 002 FR18), not in the order that examples need, and no lane MAY hold work back because its milestone has a larger number. No subsystem of the queue MAY start while a started one has no agent, and none MAY start the work of M5 to M8 or of M24 before every subsystem milestone holds (DEC-6, DEC-7). Readings for other lanes are part of every agent's work and no subsystem of their own, and neither is a reader that only counts the units of texts (spec 004 FR25). A row of the map is complete as Milestones defines it. Exit criteria MUST be checked on `main` by the command or theorem they name before a milestone is called done.
- **FR2 — Ownership.** *(review)* Every directory MUST belong to exactly one lane, as listed above. A change to another lane's directory MUST be a small interface fix and say so in its commit message.
- **FR3 — A lane starts with a plan.** Before its first code, a lane MUST write `specs/<NNN-slug>/plan.md` for each spec it owns: the tasks in order, ordered by the units of its whole texts that each one unlocks (spec 002 FR18), never by an example or a page, each naming the requirements it serves and the test that will show it; the interfaces it needs from other lanes; what it will not do yet.
- **FR4 — Agent count.** *(review)* At most 17 agents MUST work on this project at once, helpers counted and the coordinator not (DEC-10); a lane goes dormant before another starts when the cap is reached. The cap is this project's alone.
- **FR5 — Interfaces are specs.** *(review)* The types and theorem statements one lane gives another (the model's laws, the host interface, the choice and effect types, the layers' theorems, the input format, the observation type) MUST be written in the owning spec before either side codes against them. Changing one is a spec change: vjeux decides.
- **FR6 — Definition of done for a task.** *(review)* A task MUST NOT be called done before its tests cite the requirements it serves, the landing check is green, another agent has read it (spec 002 FR11), and the spec's Verification cells it covers name real tests instead of `TODO`.
- **FR7 — A spec becomes Active.** When every requirement of a spec has a resolving Verification entry, its lane MUST ask vjeux to mark it Active. `cargo xtask spec-check` MUST then hold it there.
- **FR8 — Progress is numbers.** *(review)* Lanes MUST report progress as numbers the tools print: suite counts by status (spec 004 FR14), requirements with resolving entries (spec 003 FR6), theorems checked and assumptions left (spec 005 FR4), benchmark rows (spec 004 FR12). Status reports without them are not progress.
- **FR9 — Blocked means said.** *(review)* A lane that waits on another MUST name the requirement it waits for in its `plan.md` and tell the coordinator; it MUST NOT build a local substitute (spec 002 FR5).
- **FR10 — The coordinator lands.** *(review)* Agents MUST NOT push to the public repository. A lane hands a finished branch to the coordinator, who runs the landing check and the public check on it, makes sure another agent has read it, and lands it on `main`.
- **FR11 — Readers and backups.** Every lane MUST have a reader and a backup reader, listed here; a hand-off goes to the backup when the reader has not started within 30 minutes, and the coordinator is told. Readers: machine by parser (backup notation); parser by machine (backup tooling); notation by parser (backup check); check by notation (backup machine); tooling by parser (backup machine); compression-unicode by fonts (backup raster-images); fonts by raster-images (backup compression-unicode); raster-images by fonts (backup compression-unicode); crypto by wasm (backup compression-unicode); wasm by crypto (backup parser). Of the seven of DEC-10, the first hand-off and then the later ones: intl by parser, then node; node by machine, then intl; net by crypto (backup node); media by compression-unicode, then images; images by raster-images, then media; gpu by wasm, then pdf; pdf by fonts, then gpu. The coordinator's own spec commits are read by the lane that knows their subject best, and lanes' spec-only commits by the coordinator. A reader who asked for changes MUST confirm the corrected text before it lands with their name (spec 002 FR11, FR17).
- **FR12 — Every spec audited by its owner.** *(review)* Each spec MUST be made exhaustive against the texts it models (vjeux, Dec 28 2026, 13:08) by its owning lane, or by the coordinator for specs whose lane has not started, in a spec-only commit read as FR11 says.
- **FR13 — One map, one count, one queue.** *(review)* With FR4's cap of agents and one for each subsystem (FR1), the work MUST stay structured: (1) **the map** above names every subsystem of spec 001 FR10's items 1 to 4 with its specs, the agent on it now and its checkpoint, and the coordinator MUST change it in the same commit as the change of assignment it records; (2) **the count** is spec 004 FR25's: `cargo xtask coverage` MUST print every subsystem of the map, those without an agent included, and a status of the project MUST give every row, none left out; (3) **the queue** orders the subsystems without an agent: an agent whose subsystem is complete MUST take the started subsystem nearest to complete that can use it without two agents sharing work (FR1), and else the head of the queue; an agent whose work waits on a reading or on another lane MUST meanwhile read for others or work on another part of its own subsystem, never start one; and no agent MAY have more than one subsystem in flight (FR1, DEC-9). A subsystem leaves the map only by vjeux's decision.
- **FR14 — Every unit written, then measured.** *(review)* A lane MUST write every unit of its text before it does anything else with it. `xtask/lanes.toml` has for each lane its texts in the order in which it writes them, one after the other or several together where they share a notation; its text is the first one with a unit that nobody has written, and `cargo xtask next <lane>` prints the units that come next there. A unit is written when it is transcribed, when it waits for nothing but a second reader, or when it is left out with its reason (spec 004 FR25); a paragraph that nobody has looked at is not. While its text has unwritten units, what a lane hands over MUST write some of them, or MUST bring what some of them wait for (`Unlocks: <text>: <what>`), or repair a wrong answer (`Repair: <what was asked> gave <what came>; <text, section> says <what>`), or read another lane's units (`Second-reading: <text>`). Suites, more test data, random inputs, comparisons, profiles and speed come once, when the text has no unwritten unit, and what they find is corrected in the reading. Along with the writing runs only what shows that it is well formed: the build, the round trip, `gen --check`, `coverage` and the landing check. A reading meanwhile is the text beside the Lean. Every commit MUST name its lane (`Lane: <name>`), and the landing check MUST refuse a hand-off that does none of the four, by the order and the counts of the commit that it starts from. Only the tooling lane and the coordinator change the order, and the coordinator MUST look every half hour at how many units each lane has written since the last time, and find out why where it is none (DEC-11).
- **FR15 — Written and read by the hundred.** *(review)* What many units have in common MUST be done once, and not at each of them. (a) A lane that begins a text MUST first go through every paragraph that nobody has looked at, some three hundred at a time, and mark those that ask for nothing and define nothing (`reader`, `head`, `out <reason>`; spec 010 FR12): what is left is what there is to write. (b) What has a form, steps, tables, grammars, declarations, formulas, goes through a program for the whole text. What the program prints back word for word is transcribed and is read by nobody again place by place; the second agent reads each rule and each wording of the program once. (c) The other sentences are written at least a hundred at a time: their Lean, one build, one file of marks. (d) The second agent reads some three hundred at a time, each text beside its mark and the Lean that it names, writes down only those that are wrong, and signs the others with one command. It writes no program, starts no build and asks no engine for a single sentence, but where it doubts what the text means. When more than one in fifty is wrong, all of them go back to who wrote them. (e) A mark that says that there is nothing to do is where a unit is given away most easily, so the coordinator MUST read fifty of them of each lane that has written some that day, picked by chance, and a lane with more than one wrong among them looks at all of its marks again. The aim is 500 units an hour for each lane; a lane that is far below says what holds it up, and the tool, the rule or the order is changed (DEC-12).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: milestone exit criteria checked by their commands`; `review: each agent has one subsystem in flight and takes it to complete (the map); no lane holds back work for its milestone's number, and none starts M5 to M8 or M24 early`; `xtask coverage` (whether each row of the map is complete), `xtask coverage --check` (spec 004 FR25) | review, integration |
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
| FR13 | `review: the map names every subsystem of spec 001 FR10 items 1 to 4 and changes with each assignment`; `the_map_is_read`; `xtask coverage` (spec 004 FR25); `coverage_prints_every_subsystem_of_the_map`, `a_subsystem_is_complete_when_nothing_is_left`; `review: each status gives every row` | review, unit |
| FR14 | `xtask next`; `lanes_have_their_texts_in_order`, `written_is_told_from_read`, `next_prints_the_units_that_come_next`, `each_lane_is_at_its_first_open_step`, `every_name_of_a_step_has_units`; `xtask units-first`; `units_first_refuses_what_writes_none`, `a_new_reader_counts`, `a_written_text_is_measured`, `other_ways_are_held_to_the_counts`, `every_commit_names_its_lane`, `units_move_in_one_way_each`; `review: units written by each lane, every half hour` | unit, review |
| FR15 | `xtask next --since yesterday`; `a_lanes_work_is_on_its_branch`, `signatures_are_counted_by_lane`; `what_waits_for_a_reader_is_listed`, `units_are_shown_by_a_program`; `unknown_options_sign_nothing`, `web_refuses_options`, `names_with_spaces_are_read_back`; `review: units written and read by each lane, every half hour; fifty marks of each lane that say that there is nothing to do, every day` | unit, review |

## Decision log

### DEC-1 — A walking skeleton first (superseded by DEC-7)

M1 builds every layer the click example needs in miniature before any layer is built in full, so the interfaces between lanes (model laws, host interface, choices, effects, checker, theorem shapes) are exercised end to end early, when they are cheap to change. Building L0 completely first was rejected: the interfaces would be designed without their users. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Speed after proofs on L0

Proofs (M7) are first developed against L0 and L1 rather than waiting for L3 and L4, because the simulation theorems make them carry over. Speed work starts at M6 with L1 and L2, the largest expected gains. Accepted by vjeux, Dec 28 2026.

### DEC-3 — Ten agents, independent of slean (the number superseded by DEC-10)

vjeux, Dec 28 2026: "Can you have a maximum of 5 subagents for this work. This is independent from the slean project. Please go for it." The project has its own coordinator and its own cap (FR4), and M1 starts with the assignment above. The same day, at 12:17 Paris, once the sub-projects of spec 060 gave work that conflicts little with the first five lanes: "Do it to 10". The five new agents take sub-projects (the sub-project assignment above).

### DEC-4 — M1's web slice from the standards' text (the slice superseded by DEC-8)

vjeux, Dec 28 2026, 12:52 Paris, after the check lane's audit found wrong answers in the hand-written web environment (the order of a click's events, the `location` setter that Web IDL's `[PutForwards]` defines, a style's `url()` load not logged, coarse tasks): "For m1, can we focus on actual full spec correctness instead of building an adhoc thing that is likely wrong and will need tons of small iterations". M1's web environment is the slice of the standards the click example in miniature runs, transcribed and generated as spec 020 FR1 and FR2 ask, instead of a model written by hand: what it covers is right by construction, and what it does not cover stops instead of guessing. The hand-written models in `lean/Web/` are deleted when the generated slice replaces them (no two paths, spec 002), and the skeleton theorem is proved again on the slice. The notation lane writes the readers of the WHATWG sources; the check lane binds the generated code to the host. Coordinator's decision on the split, Dec 28 2026.

### DEC-5 — Readers, backups and audits, enforced

vjeux, Dec 28 2026, 15:17 Paris: "Okay, please enforce that all the subagents are doing an exhaustive job. In their nature they are likely trying to cheat." Then, 15:24, asking whether any process was suboptimal: hand-offs waited on readers, so each lane got a backup (FR11), and a reader now confirms the corrected text before it lands under their name; every spec is audited by its owner (FR12). Coordinator's decision, Dec 28 2026.

### DEC-6 — The entire browser first, the apps' examples and React last

vjeux, Dec 28 2026, 21:47 Paris: "Can you update the overall plan to focus on completeness of subsystems before going to react work", and at 21:51: "Same for the click handler of a typescript app. Let's do it last after we have the entire browser in lean". The milestones keep their numbers as names, and their order (above) now runs: ECMA-262 (M2), WebAssembly and Intl (M14, M15), the web platform whole (M3, M9), Node whole (M4, which now takes every phase of spec 021), workers, style, layout and devices (M10 to M13), graphics, GPU, media and network (M18 to M21), the standalone sub-projects (M16, M17 and theirs in M14, M18 to M21) whenever agents are free, and browsers checked (M22); then the front end, the checker, the proofs and the speed layers with the example for a TypeScript app (M5 to M8, without React); and React last (M24), which takes every React exit criterion that M3, M5, M7 and M8 had. M1 keeps its example in miniature, on a page of plain JavaScript, as the walking skeleton's exit. Decided by vjeux, Dec 28 2026 (spec 001 DEC-10).

The tooling lane's reading (Dec 28 2026) found that the first order let a milestone end before what it builds on: of the 44 dependencies between subsystem milestones, 20 pointed to a later one (Node needs workers, zlib, crypto, TLS and HTTP/2; workers need the policies and the protocols; layout needs Unicode, fonts and raster). The order above is sorted by those dependencies, with the four that no order can avoid named with the part that goes first. It also found that "green against its expectations" lets listed skips pass, so **complete** now means no `unsupported` but what a decision excludes by name; that spec 020's phase 3 and spec 024 FR19 had no milestone (now M9 and M13), that the checker belongs to M5, that most of WPT's `wasm` tests need pages or workers (counted in M3 and M10, M14 keeping the 82 that also run in a shell), that tests which also run in a worker belong to M10's exit until workers are in, and that Node's own stripping of types (spec 040 FR16) belongs to M4. Coordinator's decision, Dec 28 2026, within vjeux's order.

The order among the subsystem milestones is superseded by DEC-8 and DEC-9: they end in any order, a few worked on at a time, and the dependencies above only say which run counts in which milestone's exit until the part it needs holds.

### DEC-7 — No walking skeleton: the checker, proofs, causes and effects at the end

vjeux, Dec 28 2026, 23:11 Paris: "Please stop the "walking skeleton" and the effect work. This should happen at the very end". This replaces DEC-1, the part of DEC-4 that proves the skeleton theorem again on the slice, and the line of DEC-6 that kept the example in M1. M1 is now the foundations alone (tooling, ECMA-262's transcription, the machine, the parser, the test host, test262's slices), which hold on `main`; the web slice of DEC-4 is the start of M3, from the standards' text as before; the checker, the property surface and spec 014's causes and the effect kinds that only properties read come in M5, effect analysis and proofs about programs in M7, after every subsystem. What a run outputs (printed text, test results, and what tests compare) stays with the subsystems as their observation (spec 014 FR8), and the cause code already on `main` stays as it is until M5: spec 014 FR18 requires that causes change no answer, and its theorem `Host.ledger_is_invisible` comes with the causes in M5. Decided by vjeux, Dec 28 2026 (spec 001 DEC-12).

### DEC-8 — Every subsystem at once, horizontally

vjeux, Dec 29 2026, 02:09 Paris, after learning that the web standards were being transcribed in the order that test pages needed them: "Please do this horizontally in bulk instead of whatsver is needed for one example. We want EVERYTHiNG so we need to schedule the work that way. Your way would take forever. Please encode it in the spec and whatever you need not to regress", and at 02:11: "We should have all of CSS done now and not in M11 for example. Please revisit all the milestones". The milestones are checkpoints of completeness that end in any order, no longer a schedule: every subsystem milestone (M2, M3, M4, M9 to M23) is worked on now, every pinned text of every spec's Scope is pinned and transcribed in bulk from the start, and each lane works by construct across all of its texts (spec 002 FR18). DEC-4's slice and DEC-6's order among the subsystem milestones are superseded; M5 to M8 still come after every subsystem milestone and M24 last (DEC-6, DEC-7). Spec 004 FR25's counts measure every subsystem on every cycle, and no landing may lower them. Decided by vjeux, Dec 29 2026. Its "every subsystem now" is superseded by DEC-9 (12:56 Paris), each to complete, and since DEC-10 with one agent for each subsystem; the work by construct within a subsystem stands.

### DEC-9 — Complete what is started, a few at a time (how many superseded by DEC-10)

vjeux, Dec 29 2026, 12:56 Paris: "Okay, I want to make sure that when we start one, we do it fully before going to the next. I want completion over a bunch of half done", and at 12:57: "You can have a few in parallel though, having multiple agents may not be the most efficient on one system". Each agent works on one subsystem of the map until it is complete; a few subsystems go on in parallel, one agent each, and a second agent only where the work splits with nothing shared; no subsystem of the queue starts while a started one has no agent; and an agent whose subsystem is complete takes the started subsystem nearest to complete, else the head of the queue (FR1, FR13). Within a subsystem the work stays horizontal, by construct across all of its texts (DEC-8, spec 002 FR18); what DEC-8 superseded stays superseded. The shares of the web's sentences that went to other lanes on Dec 29 at 11:02 were withdrawn at 12:56, but for raster-images' canvas, SVG and geometry, which were nearly complete: the web platform stays with check, and notation joins it once ECMA-262 is complete. Decided by vjeux, Dec 29 2026.

### DEC-10 — Seventeen agents, and the text first

vjeux, Dec 29 2026, 23:44 Paris, asked: "If we had 3x more workers would it reduce it by 3 times?" The answer was that about twice as fast is what to expect, because much of the web waits for one reader and everything lands through one queue, and that seven subsystems had no agent at all: Intl, Node, network protocols, media, GPU, images and PDF. At 23:46: "Okay add the seven. But make sure they are operating efficiently and translate from the spec first instead of the dance of building the code and have to map back after". So the cap of FR4 is 17, every row of the map has an agent or stands in the queue behind one that has, and DEC-9's "a few at a time" gives way to one agent for each subsystem; the rest of DEC-9 stays. The second sentence is how each of them works (spec 060 FR12, for the main project's parts too): it sorts the units of its texts by their form, writes the reader for the form that most of them have, for the whole of every text that has it, generates the Lean from what was read, and only then writes what stands in prose, from its unit. Suites and real programs come last, to measure. Its first hand-off is that reader with what it generates. Decided by vjeux, Dec 29 2026.

### DEC-11 — All units of a text first, held by the landing check

On Dec 30 2026 vjeux asked why one codec, whose whole specification is there, takes a night. Its decoder gave the right pictures two hours after its lane had begun; in the six hours after that the lane ran 3,400 more streams, wrote pages about slips of the text and began the next codec, while 1,426 of the specification's 3,834 units were not written. vjeux, 08:05 Paris: "Wait what, why is it on vp8 when 1.4k pieces are missing?"; 08:19: "Why are we not writing all the units at once and then testing?"; 08:23: "It seems to be systemic. Please do a real fix, we will never finish if they don't actually focus on porting the spec and just wander around after they have a working version". DEC-9 and DEC-10 had said it, and nothing held it: a landing could not lower the count, and could leave it as it was. So the order of the texts is a file, a command gives each lane its next units, and the landing check refuses what writes none (FR14). A second reader who is slow stops nobody: what is written and not read counts as written, and is shown apart. Requested by vjeux, Dec 30 2026; the form is the coordinator's.

### DEC-12 — By the hundred

On Dec 30 2026 vjeux heard that two agents had signed 226 and 317 marks in about an hour, and said at 09:03 Paris: "This seems like a terribly inefficient process? Can we do better? As you said we have 100k specs to port over. We can't have things at 100 an hour or we'll never finish". Of the 77,000 units that nobody had written, one in six had a form that a program can read; the others were sentences, and nearly half of all were paragraphs that nobody had looked at. The coordinator read 392 of these in one go, of DOM, Fetch and the URL Standard: two minutes, and 213 of them ask for nothing. The tools took a file with hundreds of marks at once, and lanes went from sentence to sentence, with a small Lean program for many of them. So the size of the lots is a rule now, for whoever writes and for whoever reads (FR15). What a second agent has to read stays the same (spec 004 FR25): the rules of a program once instead of each place where it applied them, and every mark. Requested by vjeux, Dec 30 2026; the form is the coordinator's.

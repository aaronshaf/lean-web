**ID**: `023-graphics-and-media` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: graphics · **Builds on**: spec 014, spec 020, spec 022

# Graphics and media

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Canvas, WebGL, WebGPU, images, video and audio. Their APIs are state machines with exact rules (which call is valid in which state, which error it raises, which event comes next), so those rules are semantics like the DOM's. What a GPU, a decoder or a sound card computes is hardware: it enters a run as choices, and what the page asks of it leaves as effects. So properties such as "nothing is drawn because of a click before the response arrives", "the game never issues a draw call with an invalid buffer" or "the video's play promise is always handled" can be checked and proved, without simulating a GPU.

## Terms

- **Graphics standards**: the canvas, image and media sections of the HTML standard, OffscreenCanvas, WebGL 1 and 2 (Khronos) with GLSL ES, WebGPU with WGSL (W3C), Media Capabilities, Media Source Extensions, Encrypted Media Extensions, Web Audio and WebCodecs, each at its latest published version (spec 003 FR7).
- **Draw effect**: an effect (spec 014 FR5) for each operation that would change pixels or audio output: a 2D drawing operation, a WebGL draw call, a WebGPU queue submission, the presentation of a frame, the start or stop of playback.
- **Rasterization**: turning a display list or drawing operations into pixels.

## Requirements

- **FR1 — Canvas 2D.** The 2D context MUST be complete as the HTML standard defines it: state and its stack, transforms, compositing, styles, gradients and patterns, paths and `Path2D`, clipping, text with the fonts of spec 022 FR5, images, filters and shadows. Every drawing operation MUST log a draw effect with its cause. Reading pixels back (`getImageData`, `toDataURL`, `toBlob`, `isPointInPath` on curved paths) MUST give choices until rasterization is in (FR6).
- **FR2 — OffscreenCanvas and ImageBitmap.** `OffscreenCanvas`, `ImageBitmap`, `createImageBitmap` and their transfer to workers (spec 024 FR1) MUST follow the HTML standard.
- **FR3 — WebGL.** WebGL 1 and 2 MUST be modeled as their specifications and the OpenGL ES specifications they reference define the API: objects, bindings and state, every validation rule with the error `getError` reports, context loss as a choice, extensions as profile parameters. GLSL ES shaders MUST be parsed and type-checked as the GLSL ES specification says, so compilation and link errors are exact; what a shader computes (`readPixels`, framebuffer contents) MUST be choices. Draw calls MUST log draw effects.
- **FR4 — WebGPU.** The WebGPU API MUST be modeled with its validation rules, error scopes, device loss and the timing of its promises as choices; WGSL MUST be transcribed like the other standards (spec 010) and checked: parsing, types, uniformity analysis and validation errors exact. Buffer mappings, readbacks and query results MUST be choices; queue submissions MUST log draw effects.
- **FR5 — Images and media elements.** Image decoding (whether it succeeds, natural size, pixels) MUST be a choice from the harness's server model (spec 020 FR9). `HTMLMediaElement` MUST follow the HTML standard's state machine (network and ready states, the order of its events, `play()` and its promise, the autoplay policy of the profile, text tracks), with buffering progress, playback position and decode errors as choices. Media Source Extensions, Encrypted Media Extensions and WebCodecs MUST follow their standards with the same split: state and validation exact, codec output as choices.
- **FR6 — Rasterization.** A rasterizer SHOULD turn display lists (spec 022 FR6) and canvas operations into pixels, with the coverage and anti-aliasing rules of each browser's profile as parameters, so that canvas read-back and pixel reference tests (spec 022 OQ1) can be exact. Until it is in, pixels are choices (FR1, FR3).
- **FR7 — Web Audio.** The audio graph (`AudioContext`, nodes, connections, parameters and their automation), its state machine and its events MUST follow the Web Audio standard; the rendered samples MUST be choices until nodes are computed exactly, which SHOULD come first for the nodes whose output the standard defines by a formula (gain, delay, oscillator, biquad, convolver).
- **FR8 — Conformance.** These suites MUST run under spec 004 FR2: WPT `html/canvas`, `offscreen-canvas`, `html/semantics/embedded-content/media-elements`, `media-source`, `encrypted-media`, `webcodecs`, `webaudio`; Khronos's WebGL conformance tests, for their API and GLSL validation parts; the WebGPU conformance test suite, for its API and WGSL validation parts. Each is pinned in `external.toml` when its phase starts (spec 003 FR7).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite wpt/html/canvas`; `TODO every_drawing_operation_logs_a_draw_effect` | conformance, unit |
| FR2 | `suite wpt/offscreen-canvas` | conformance |
| FR3 | `TODO suite webgl-conformance` (API and GLSL validation); `TODO glsl_errors_exact` | conformance, unit |
| FR4 | `TODO suite webgpu-cts` (API and WGSL validation); `TODO xtask gen --check` (WGSL round trip) | conformance, integration |
| FR5 | `suite wpt/html/semantics/embedded-content/media-elements`; `TODO media_event_order_matches_chromium` | conformance, differential |
| FR6 | `TODO rasterizer_matches_profile_on_reftests` | differential |
| FR7 | `suite wpt/webaudio`; `TODO formula_nodes_exact` | conformance, unit |
| FR8 | `TODO xtask conformance` over the suites of FR8 | conformance |

## Decision log

### DEC-1 — APIs exact, hardware as choices

vjeux, Dec 28 2026: "Okay please put the whole browser in the plan". The graphics and media APIs are specified as state machines and validation rules, which the semantics models exactly; GPU, decoder and audio output are hardware and enter as choices, so proofs hold on every GPU and every codec. Simulating a GPU was rejected: it would tie proofs to one device and cost more than the properties need. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Rasterization last, per profile

Browsers rasterize differently (anti-aliasing, color management, text), and few application properties depend on exact pixels. A rasterizer comes after the APIs, with each browser's rules as profile parameters, mainly for canvas read-back and reference tests. Coordinator's decision, Dec 28 2026.

## Open questions

- **OQ1 — Shader execution.** Is there a use for executing GLSL and WGSL exactly (for properties about what a shader outputs), or do choices for shader results stay enough?

**ID**: `026-webgl-and-webgpu` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: gpu · **Builds on**: spec 014, spec 020, spec 023, spec 067

# WebGL and WebGPU

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The GPU APIs of the web, bound to spec 067's shading languages and pipelines: WebGL 1 and 2 and WebGPU, with their state machines and validation exact, and what draws and dispatches compute given by the allowed sets of spec 067, so properties of a page's GPU use can be checked and proved, and a browser's GPU output checked against its profile.

## Terms

- **Draw effect**: an effect (spec 014 FR5) for each draw call, dispatch and queue submission.

## Requirements

- **FR1 — WebGL.** WebGL 1 and 2, with the OpenGL ES specifications they reference, MUST be modeled as their API defines it: objects, bindings and state, every validation rule with the error `getError` reports, context loss as a choice, and extensions as profile parameters.
- **FR2 — WebGPU.** The WebGPU API MUST be modeled with its validation rules, error scopes, device loss, and the timing of its promises as choices.
- **FR3 — Execution.** Draws and dispatches MUST run on spec 067's pipelines and shaders, and readbacks (`readPixels`, `mapAsync`, copies) and presented canvases MUST answer from them, as allowed sets narrowed by the browser's profile (spec 067 FR5).
- **FR4 — Draw effects.** Every draw call, dispatch and queue submission MUST log a draw effect with its cause, so that "nothing is drawn because of this click" is a property like the north star's.
- **FR5 — Conformance.** Khronos's WebGL conformance tests and the WebGPU conformance test suite MUST run through this binding (spec 067 FR7), and WPT's `webgpu` directory MUST run under spec 004 FR2.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite webgl-cts/api` | conformance |
| FR2 | `TODO suite webgpu-cts/api` | conformance |
| FR3 | `TODO readbacks_in_allowed_sets` | unit |
| FR4 | `TODO every_draw_logs_an_effect` | unit |
| FR5 | `TODO xtask conformance webgl-cts`, `TODO suite wpt/webgpu` | conformance |

## Decision log

### DEC-1 — GPU output from the semantics

vjeux, Dec 28 2026, 11:47 Paris: "Same for glsl". What spec 023 first left as choices, the output of shaders and pipelines, now comes from spec 067; this spec keeps the API part that spec 023 had. Coordinator's decision on the split, Dec 28 2026.

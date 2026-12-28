**ID**: `067-shaders-and-gpu` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: shaders · **Builds on**: spec 010, spec 014, spec 060, spec 065

# Shading languages and GPU pipelines

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What a GPU computes for WebGL and WebGPU. GLSL ES and WGSL are parsed, checked and executed, and the OpenGL ES and WebGPU pipelines (vertex processing, rasterization, fragment operations, textures and sampling) are modeled. GPUs legitimately differ within what the standards allow, so results are allowed sets defined by the standards' rules of precision and rasterization (spec 001 FR13); a browser's output passes when it is in the set, and a profile narrows the set where a browser's shader translation or backend pins more. A standalone sub-project (spec 060).

## Terms

- **Allowed set**: for a draw or a dispatch, every output the standards permit, given by intervals for floating-point values and by the rules' alternatives for rasterization.
- **Membership checker**: a decision procedure that says whether a given output is in the allowed set.

## Requirements

- **FR1 — GLSL ES.** GLSL ES 1.00 and 3.00 MUST be preprocessed, parsed and type-checked with every compile and link error exact, and executed: exactly on integers and booleans; on floating point within what each precision qualifier allows (the ranges and relative precisions of `lowp`, `mediump` and `highp`); built-in functions within the accuracy the specification gives each; and with results the specification leaves undefined (division by zero, out-of-range shifts, NaN) as allowed sets.
- **FR2 — WGSL.** WGSL MUST be transcribed into the notation (spec 010 FR1) and checked by a round trip against its published text; parsing, types, the uniformity analysis and every validation error MUST be exact, and execution MUST give each operation and built-in function the accuracy WGSL specifies (correctly rounded, or within its ULPs or absolute error) as intervals. Workgroup memory, barriers and atomics MUST interleave invocations by `interleave` choices (spec 014 FR3).
- **FR3 — The OpenGL ES pipeline.** Vertex fetch and attribute conversion, primitive assembly, clipping, rasterization (points, lines with the diamond-exit rule, polygons, polygon offset, multisampling), the fragment operations (scissor, stencil, depth, blending, dithering, sample coverage), framebuffer formats and conversions, and textures (formats, completeness, mipmapping, sampling and filtering with the precision the specification allows) MUST be modeled as the OpenGL ES 2.0 and 3.0 specifications and WebGL's stricter rules define them, with their latitude as allowed sets.
- **FR4 — The WebGPU pipeline.** Render and compute pipelines, vertex and index formats, rasterization with its rules, depth, stencil, blending, multisampling and alpha-to-coverage, texture formats, sampling and filtering, and storage textures MUST be modeled as the WebGPU specification defines them, with the same treatment of latitude.
- **FR5 — Profiles narrow the sets.** Each browser profile MUST state what its shader translator and GPU backend pin beyond the standards (for example how out-of-bounds accesses behave), narrowing the allowed sets.
- **FR6 — Checking outputs.** For readbacks (`readPixels`, copies to buffers, mapped buffers) and presented canvases, a membership checker MUST decide whether an output is in the allowed set (spec 004 FR19); it SHOULD be proved to agree with the definition of the set.
- **FR7 — Conformance.** Khronos's WebGL conformance tests and the WebGPU conformance test suite MUST run in full (API, validation, shader execution and rendering) through spec 026, with every expected result checked by membership in its allowed set.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite webgl-cts/glsl` | conformance |
| FR2 | `TODO xtask gen --check` (WGSL's round trip); `TODO suite webgpu-cts/shader` | integration, conformance |
| FR3 | `TODO suite webgl-cts/rendering` | conformance |
| FR4 | `TODO suite webgpu-cts/rendering` | conformance |
| FR5 | `TODO profiles_narrow_sets` | unit |
| FR6 | `TODO theorem Shaders.membership_decides_the_set` | proof |
| FR7 | `TODO xtask conformance webgl-cts`, `TODO xtask conformance webgpu-cts` | conformance |

## Decision log

### DEC-1 — GLSL and the pipelines formalized

vjeux, Dec 28 2026, 11:47 Paris: "Same for glsl", after "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had what shaders compute as choices; it is now executed. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Allowed sets from the standards, not from a GPU

Simulating one GPU would make every other GPU look wrong. The standards state how far a result may vary, so the semantics is the set they allow, and a profile narrows it only by what a browser itself pins. Coordinator's decision, Dec 28 2026.

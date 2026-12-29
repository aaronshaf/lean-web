**ID**: `067-shaders-and-gpu` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: shaders · **Builds on**: spec 010, spec 012, spec 014, spec 060, spec 065

# Shading languages and GPU pipelines

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What a GPU computes for WebGL and WebGPU: GLSL ES and WGSL parsed, checked and executed, and the OpenGL ES and WebGPU pipelines (vertex processing, primitive assembly, clipping, rasterization, fragment operations, blending, textures with their formats and sampling) modeled with every rule their specifications give. GPUs legitimately differ within what the standards allow, so results are the allowed sets defined by the standards' rules of precision, accuracy, rasterization and filtering (spec 001 FR13); a browser's output passes when it is in the set, and a profile narrows the set where a browser's shader translator, backend or software rasterizer pins more. Exact comparison is possible against the software rasterizers the browsers ship or run on (SwiftShader, Mesa's llvmpipe), whose arithmetic a profile can pin bit for bit. The APIs that drive the pipelines are spec 026's. A standalone sub-project (spec 060).

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), under its own license (DEC-3):

- **WGSL** (W3C, the latest Candidate Recommendation Draft): §2 modules; §3 textual structure (logical phases, comments, tokens, literals, keywords, identifiers, context-dependent names, diagnostic names, template lists); §4 directives (`enable`, `requires`, `diagnostic`) with every enable extension and language extension; §5 declaration and scope; §6 types (type checking; buffer types (§6.3); plain types: `bool`, `i32`, `u32`, `f32`, `f16`, the abstract numeric types, vectors, matrices, atomics, arrays fixed and runtime-sized, structures; memory views with references and pointers; textures and samplers of every kind; enumerations of address spaces, access modes and texel formats; aliases); §7 `const`, `override`, `let` and `var`; §8 expressions (early evaluation of const and override expressions, indeterminate values, every expression form, precedence); §9 statements with the behavior analysis; §10 `const_assert`; §11 functions with their restrictions and alias analysis; §12 every attribute; §13 entry points and shader interfaces; §14 memory (locations, access modes, address spaces, layout with alignment and size, the memory model with atomics, scopes and ordering); §15 execution (program order, the uniformity analysis, compute shaders and workgroups, fragment shaders and helper invocations, subgroups, collective operations, floating-point evaluation with the accuracy of every operation); §16 keywords; §17 every built-in function (constructors, bit reinterpretation, logical, array, numeric, derivative, texture, atomic, data packing and unpacking, synchronization, subgroup, quad, buffer view); §18 its grammar.
- **WebGPU** (W3C, the latest Candidate Recommendation Draft), for what the pipeline computes: §3.3 coordinate systems, §3.4 the programming model (timelines, memory model, resource usages, synchronization), §3.11 color spaces and conversions, §3.12 numeric conversions from JavaScript to WGSL, §6 and §7's texture and sampler semantics, §10 pipelines (primitive, multisample, fragment, color target with blending, depth and stencil, vertex state), §11 copies, §23 detailed operations (computing; rendering: index resolution, vertex processing, primitive assembly, clipping, rasterization, fragment processing, output merging, no color output, alpha to coverage, per-sample shading, sample masking), §26 texture format capabilities (plain color, depth and stencil, packed formats).
- **GLSL ES 1.00** (`khronos-gles`; for WebGL 1, with its Appendix A's limitations, which WebGL makes mandatory) and **GLSL ES 3.00** (for WebGL 2): §3 basics (phases of compilation, character set, source strings, version declaration, the preprocessor, comments, tokens, keywords, identifiers, static use, uniform control flow, dynamically uniform expressions), §4 variables and types (basic and opaque types, structures, arrays, scoping, storage qualifiers with constant expressions, inputs, uniforms, outputs, interface blocks, layout qualifiers, interpolation and linking, parameter qualifiers, precision with its range and precision table, conversions and defaults, invariance, order of qualification), §5 operators and expressions, §6 statements and structure, §7 built-in variables and constants, §8 built-in functions, §9 the grammar.
- **OpenGL ES 2.0 and 3.0** (`khronos-gles`) for the pipeline WebGL draws with: vertex specification and fetch, instancing, primitive assembly, transform feedback, clipping and the viewport, rasterization (points, lines with the diamond-exit rule, polygons, polygon offset, multisampling with sample positions), per-fragment operations (scissor, sample coverage and alpha to coverage, stencil, depth, blending with every equation and factor, sRGB conversion, dithering), framebuffers and renderbuffers with their formats, textures (internal formats, completeness, mipmapping and the level-of-detail computation, filtering, wrap modes, swizzles, comparison, immutable storage, sampler objects, texel fetch, sRGB decoding), pixel transfer (`readPixels` and uploads with their conversions, alignment and pixel buffers), queries and sync objects, and Appendix A's invariance rules.
- **WebGL 1.0 and 2.0** (Khronos) for what they change in those: the differences from OpenGL ES (identifier limits, the `webgl_` prefix, the allowed character set, structure nesting, Appendix A, out-of-range accesses that must stay safe, uploads with `UNPACK_FLIP_Y_WEBGL`, `UNPACK_PREMULTIPLY_ALPHA_WEBGL` and `UNPACK_COLORSPACE_CONVERSION_WEBGL`), and every ratified and community-approved extension a profile exposes, with its shader and pipeline behavior (float and half-float textures and color buffers, standard derivatives, draw buffers, instancing, multi-draw, multiview, clip control, depth clamp, anisotropic filtering, timer queries, the compressed texture families).
- **Texel formats and compressed textures:** the Khronos Data Format Specification for format encodings, transfer functions, and the decoding of BC1 to BC7, ETC1, ETC2 and EAC, and ASTC, pinned as the CC-BY-4.0 sources of Khronos's `DataFormat` repository at its pinned commit (DEC-3), not as the published page.

## Terms

- **Allowed set**: for a draw, a dispatch or a readback, every output the standards permit, given by intervals for floating-point values (from each operation's accuracy) and by the rules' alternatives for rasterization, filtering and dithering.
- **Membership checker**: a procedure that says whether a given output is in the allowed set, exactly where the set is computed exactly and conservatively where it is over-approximated, saying which (FR13).
- **Software rasterizer**: SwiftShader (Chromium's software path) or Mesa's llvmpipe (what Firefox and WebKit use without a GPU on Linux), whose arithmetic a profile can pin.

## Requirements

### Languages

- **FR1 — WGSL's front end.** Parsing with template list disambiguation (§3.9), every directive and extension, name resolution and scope, type checking with abstract numeric types and their concretization, constant and override evaluation (§8.1, with the errors the text gives for overflow and division), the behavior analysis (§9.7), the uniformity analysis (§15.2) with its diagnostics and their severities, alias analysis (§11.4.1), entry point and interface validation (§13), and memory layout (§14.4) MUST be exact, with every error and warning the specification names, at the step and with the location it gives.
- **FR2 — WGSL's execution.** Every expression, statement and built-in function MUST execute as §8, §9 and §17 define: integers and booleans exactly (with the defined wrapping and the results the text gives for division by zero and shifts); floating point within the accuracy §15.7 gives each operation (correctly rounded, which in WGSL means either neighbor of the exact result since the text specifies no rounding mode (§15.7.4); within a number of ULPs; within an absolute error; or inherited from the expression an operation is defined by), with the reassociation, contraction and flush-to-zero latitude the text allows, as intervals, a runtime overflow giving an indeterminate value and the sign of a zero left free; indeterminate values (§8.2) and out-of-bounds accesses (§6.5.5, §6.5.7, with the robust behaviors the text permits) as allowed sets; swizzle views and their assignment (§6.5.4, §8.6, §9.2.2); atomics, barriers and workgroup memory by the memory model of §14.5, with invocations interleaved by `interleave` choices (spec 014 FR3); helper invocations, derivatives (coarse and fine), subgroups and quads as §15 defines them, with subgroup sizes as choices within the device's limits.
- **FR3 — WGSL's transcription.** WGSL's grammar, type rules, built-in function table (with each overload, its constraints and its accuracy) and uniformity rules MUST be transcribed from its published source into the notation (spec 010 FR1) and checked by a round trip against it (spec 010 FR3).
- **FR4 — GLSL ES.** GLSL ES 1.00 and 3.00 MUST be preprocessed (every directive, macro expansion, `#version`, `#extension` with WebGL's allowed list, `#pragma`, `#line`, the predefined macros), parsed, type-checked and linked with every compile and link error the specifications name (and WebGL's added restrictions), and executed: integers and booleans exactly; floating point within each precision qualifier's range and relative precision (§4.5.1's table) as intervals, `lowp`, `mediump` and `highp` each; built-in functions within the accuracy the specification gives; and results the specifications leave undefined (division by zero, out-of-range shifts and conversions, NaN, out-of-range array indices under WebGL's rules) as allowed sets.

### Pipelines

- **FR5 — Vertex processing and assembly.** Vertex and index fetch with every vertex and index format and their conversions to the shader's types, instancing and base vertex or instance, primitive restart, transform feedback (OpenGL ES 3.0), primitive assembly for every topology, clipping against the view volume and user clip distances, the perspective divide and the viewport and depth range transforms, MUST follow OpenGL ES and WebGPU §23.2.1 to §23.2.4.
- **FR6 — Rasterization.** Points, lines and polygons (front and back faces, culling, polygon offset), with subpixel precision as a choice within the specification's minimum, multisampling, sample masks, alpha to coverage and per-sample shading, and interpolation (perspective-correct, linear, flat, centroid and sample) MUST follow OpenGL ES and WebGPU §23.2.5 and §23.2.9 to §23.2.11, each with its own latitude. Under OpenGL ES, of two polygons sharing an edge with identical endpoints exactly one produces a fragment for a sample on that edge (§3.6.1), lines follow the diamond-exit rule with its latitude, and invariance holds (Appendix A: the same draw on the same state gives the same pixels); under WebGPU, whether a pixel center on an edge is covered is not defined (§23.2.5.4) and the line algorithm is not defined, so both are sets, and the sample positions are those §23.2.5 fixes for 1 and 4 samples and implementation-defined otherwise. A profile MAY pin a tie-break, a line algorithm and sample positions to its browser's.
- **FR7 — Fragment operations and blending.** Fragment shader outputs to every attachment, discard, depth output, the scissor and sample coverage tests, stencil (every function and operation, front and back), depth (every function, depth bias, clamping), occlusion queries, blending (every equation, factor and constant, dual-source blending where enabled) with each format's precision, sRGB encoding, and dithering (as the profile's or as a choice where the specification lets an implementation dither) MUST follow OpenGL ES and WebGPU §23.2.6 to §23.2.8.
- **FR8 — Formats.** Every texel format of OpenGL ES 3.0, WebGL's extensions and WebGPU §26 MUST be encoded and decoded as the Khronos Data Format Specification and the APIs define: normalized, integer, floating point (with half-float and packed float formats, `RGB9E5`, `RG11B10`), sRGB with its transfer functions, depth and stencil formats, and the compressed families (BC1 to BC7, ETC1, ETC2, EAC, ASTC with HDR where exposed) decoded as the Data Format Specification defines them, with the decoding latitude it allows as sets.
- **FR9 — Textures and sampling.** Texture completeness, the level-of-detail computation with bias, clamping and the derivative approximations the specifications allow (as sets), minification and magnification filters (nearest, linear, mipmap modes), anisotropic filtering (its latitude as a set unless a profile pins its algorithm), every address mode and border behavior, swizzles, depth comparison sampling, cube maps with seam behavior, array and 3D textures, multisampled textures, storage textures with their formats and access modes, external textures (WebGPU) with their color conversion, `textureGather`, texel fetch with out-of-bounds results, and every texture built-in of GLSL ES and WGSL MUST be modeled.
- **FR10 — Readbacks and uploads.** `readPixels` with every format and type combination and its conversions, pack and unpack parameters, WebGL's upload transformations (flip, premultiplication, color space conversion through spec 065), copies between buffers and textures (WebGPU §11) with their format rules, and canvas presentation with its alpha and color space, MUST be exact or allowed sets as their specifications say.

### Profiles, checks and proofs

- **FR11 — Profiles narrow the sets.** Each browser profile MUST state what its shader translator, backend and rasterizer pin beyond the standards, checked by running it: Chromium's ANGLE (GLSL ES to the backend's language) and Dawn with its WGSL compiler, Firefox's WebGL path and its WebGPU implementation with its WGSL compiler, WebKit's ANGLE on the system's GL; the precision each gives `mediump` and `lowp` (desktop paths compute them at full precision), denormal and NaN behavior, contraction into fused multiply-adds, robust-access behavior for out-of-bounds reads and writes, derivative computation, sample positions, dithering, anisotropic filtering, and the exposed extensions and limits. A profile on a software rasterizer (SwiftShader for Chromium; llvmpipe for Firefox and WebKit on Linux) MAY pin that rasterizer's arithmetic, and MUST then name the browser switches that select it (Chromium 159 has no WebGL or WebGPU without a GPU unless started with `--use-angle=swiftshader`, and for WebGPU `--enable-unsafe-webgpu --use-webgpu-adapter=swiftshader`), and pin apart the precision a shader precision format reports and the precision it computes with (SwiftShader reports 15, 15 and 10 bits for `mediump` and `lowp` but computes at full precision); SwiftShader's Subzero backend divides instead of using approximate reciprocals, so its results can be pinned on any processor, and whoever pins llvmpipe MUST check where it fuses multiply-adds, which makes its set a single output that can be compared bit for bit; such a profile MUST name the rasterizer's version, and where the browser takes it from the system, the system's packages (spec 060).
- **FR12 — Limits.** Every limit of the APIs and languages (texture sizes, attribute and varying counts, uniform and storage sizes, workgroup sizes and storage, binding counts, loop and expression complexity that a translator refuses) MUST be a named parameter with each profile's values (spec 011 FR8), and exceeding one MUST give the error the specification or the profile's translator gives.
- **FR13 — Checking outputs.** For readbacks (`readPixels`, copies to buffers, mapped buffers) and presented canvases, a membership checker MUST decide whether an output is in the allowed set (spec 004 FR19). Where the set is computed exactly (integer arithmetic, exact rasterization, a profile that pins a software rasterizer), the checker MUST be exact. Where intervals over-approximate the set, the checker MUST say "outside" only when the output is outside the set, and MUST report every other verdict as "consistent with the bounds", never as a proof of membership; where the standard leaves an algorithm undefined (WebGPU's lines and edge coverage), the checker MUST answer at most "consistent with the bounds" unless a profile pins the algorithm.
- **FR17 — Readings.** Where a text's sentences cannot be followed as written, or contradict each other, the semantics MUST state its reading beside the quoted sentences, counted and read by a second agent (spec 020 FR1's rule), with a page in `docs/spec-issues/`. The first: WebGPU §23.2.5 fixes the sample positions for 1 and 4 samples, while §23.2.5.4 calls sample positions implementation-defined.
- **FR14 — Order of work.** *(review)* Phase 1 (spec 006 M19): FR1 to FR4. Phase 2: FR5 to FR10 and FR12. Phase 3: the compressed formats, the extensions, FR11's profiles on GPUs, and FR13's proofs. Until a stage is on `main`, a draw that reaches it MUST stop with `unsupported` and its section. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR15 — Conformance.** These MUST run with every expected result checked by membership in its allowed set (FR13), through spec 026's bindings: Khronos's WebGL conformance tests (`sdk/tests/conformance/` with `attribs`, `buffers`, `canvas`, `context`, `extensions`, `glsl`, `limits`, `misc`, `more`, `offscreencanvas`, `ogles`, `programs`, `reading`, `renderbuffers`, `rendering`, `state`, `textures`, `typedarrays`, `uniforms`; `sdk/tests/conformance2/` with `attribs`, `buffers`, `canvas`, `context`, `extensions`, `glsl3`, `misc`, `offscreencanvas`, `programs`, `query`, `reading`, `renderbuffers`, `rendering`, `samplers`, `state`, `sync`, `textures`, `transform_feedback`, `uniforms`, `vertex_arrays`, `wasm`; and the dEQP tests ported in `sdk/tests/deqp/`), and the WebGPU conformance test suite (`src/webgpu/` with `api`, `shader` (`execution`, `validation`, `regression`), `web_platform`, `compat`, `idl`, `webworker`). `cargo xtask differential shaders/<browser>` MUST run generated shaders and draws in each browser under a software-rasterizer profile and compare bit for bit.
- **FR16 — Theorems.** These MUST be proved:
  - `intervals_contain_results`: for every operation and built-in function, the interval semantics contains every result its accuracy allows, and the exact result where the text requires one;
  - `const_eval_agrees`: WGSL's constant evaluation gives the value runtime execution gives, where both are exact;
  - `uniformity_sound`: a WGSL program that passes the uniformity analysis reaches each barrier and each derivative in uniform control flow;
  - `watertight`: under OpenGL ES's rasterization rules, a sample on an edge shared by two triangles of a mesh with identical endpoints is covered by exactly one of them; under WebGPU it holds only for a profile that pins a tie-break, and is not claimed for WebGPU's allowed set;
  - `formats_round_trip`: encoding then decoding a value representable in a format gives the value, for every uncompressed format;
  - `membership_sound`: the checker's "outside" implies that the output is not in the allowed set, and on exact sets its "inside" implies membership.

## The shape in Lean

```lean
namespace Shaders

/-- A floating-point result as the standards allow it: bounds that may be infinite, "any value" for an indeterminate one, NaN and the sign of zero as the text leaves them. -/
inductive Bound where | finite (q : Rat) | negInf | posInf
inductive Interval where
  | range (lo hi : Bound) (allowsNaN : Bool) (zeroSignFree : Bool)
  | any                                                    -- an indeterminate value (WGSL §8.2), or a runtime overflow

namespace Wgsl
  structure Module where …                                   -- the parsed module, with its directives
  inductive Error where …                                    -- every error of the specification, by name
  def check : Module → Except Error Typed                    -- FR1
  def run : Typed → EntryPoint → Inputs → Choices → Outputs → Prop   -- FR2, a relation: the allowed set
end Wgsl

namespace Glsl
  def compile : Version → Profile → Source → Except Error Shader     -- FR4
  def link : Shader → Shader → Except Error Program
end Glsl

namespace Pipeline
  def drawGles : State → DrawCall → AllowedSet Framebuffer           -- FR5 to FR10
  def drawWebGpu : RenderPass → DrawCall → AllowedSet Attachments
  def dispatch : ComputePass → Dispatch → AllowedSet Buffers
end Pipeline

inductive Verdict where | outside (witness : Location) | exactInside | consistentWithBounds
def check : AllowedSetSpec → Output → Verdict                        -- FR13
theorem membership_sound (s : AllowedSetSpec) (o : Output) :
    (∀ w, check s o = .outside w → o ∉ s.set) ∧ (s.Exact → check s o = .exactInside → o ∈ s.set)
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite webgpu-cts/shader/validation` | conformance |
| FR2 | `TODO suite webgpu-cts/shader/execution`; `TODO theorem Shaders.intervals_contain_results` | conformance, proof |
| FR3 | `TODO xtask gen --check` (WGSL's round trip) | integration |
| FR4 | `TODO suite webgl-cts/conformance/glsl`, `TODO suite webgl-cts/conformance2/glsl3` | conformance |
| FR5 | `TODO suite webgl-cts/conformance2/transform_feedback`; `TODO suite webgpu-cts/api/operation` (vertex state) | conformance |
| FR6 | `TODO suite webgl-cts/conformance/rendering`; `TODO theorem Shaders.watertight` | conformance, proof |
| FR7 | `TODO suite webgl-cts/conformance2/rendering`; `TODO suite webgpu-cts/api/operation` (blending, depth, stencil) | conformance |
| FR8 | `TODO theorem Shaders.formats_round_trip`; `TODO compressed_format_vectors` | proof, unit |
| FR9 | `TODO suite webgl-cts/conformance/textures`, `TODO suite webgl-cts/conformance2/samplers`, `TODO suite webgl-cts/deqp` | conformance |
| FR10 | `TODO suite webgl-cts/conformance/reading`, `TODO suite webgl-cts/conformance2/reading` | conformance |
| FR11 | `TODO xtask differential shaders/chromium` (SwiftShader), `TODO xtask differential shaders/firefox` (llvmpipe) | differential |
| FR12 | `TODO suite webgl-cts/conformance/limits` | conformance |
| FR13 | `TODO theorem Shaders.membership_sound` | proof |
| FR14 | `review: phase order; unsupported stages stop with their section` | review |
| FR15 | `TODO xtask conformance webgl-cts`, `TODO xtask conformance webgpu-cts` | conformance |
| FR16 | `TODO theorem Shaders.intervals_contain_results`, `TODO theorem Shaders.const_eval_agrees`, `TODO theorem Shaders.uniformity_sound`, `TODO theorem Shaders.watertight`, `TODO theorem Shaders.formats_round_trip`, `TODO theorem Shaders.membership_sound` | proof |
| FR17 | `TODO readings_are_counted` (each reading listed by `gen --check`, with its page); `review: each reading read by a second agent` | unit, review |

## Decision log

### DEC-1 — GLSL and the pipelines formalized

vjeux, Dec 28 2026, 11:47 Paris: "Same for glsl", after "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had what shaders compute as choices; it is now executed. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Allowed sets from the standards, not from a GPU

Simulating one GPU would make every other GPU look wrong. The standards state how far a result may vary, so the semantics is the set they allow, and a profile narrows it only by what a browser itself pins, down to one output when the browser draws with a software rasterizer whose arithmetic is known. Coordinator's decision, Dec 28 2026.

### DEC-3 — Each text under its own license

WGSL and WebGPU are under the W3C's document license, which allows copying with its notice, so WGSL is transcribed and round-tripped (FR3). The GLSL ES and OpenGL ES specifications forbid reproduction and allow use for implementing them: like the ISO standards, they are inputs that contributors read (`read-by = "people"` in `external.toml`), implemented and cited by section, never copied into the repository, and checked through the conformance suites and the software rasterizers instead of a round trip. The Khronos Data Format Specification's published page forbids reproduction in the same words, but its sources in Khronos's `DataFormat` repository are marked CC-BY-4.0, so that repository is what is pinned, and the BC7, ETC and ASTC tables are transcribed from it with attribution. The WebGL conformance tests (MIT) and the WebGPU conformance test suite (BSD-3-Clause) run as they are. Coordinator's decision, Dec 28 2026, with the raster-images lane's reading.

### DEC-4 — Exhaustive, by the texts' tables of contents

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every part of WGSL, WebGPU's pipeline, GLSL ES 1.00 and 3.00, OpenGL ES's pipeline, WebGL's differences and extensions, and the Data Format Specification, from their tables of contents; the conformance directories, each checked to exist; the profiles with their translators and software rasterizers; and an honest membership checker. Coordinator's decision, Dec 28 2026.

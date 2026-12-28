**ID**: `023-canvas-svg-and-frames` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: graphics · **Builds on**: spec 014, spec 020, spec 022, spec 064, spec 065, spec 066

# Canvas, images, SVG and frames

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The drawing APIs of the web and the frames a page shows, bound to the standalone sub-projects that compute them: canvas 2D and OffscreenCanvas, images in documents, SVG, and the rasterization of each frame's display list into pixels. Rasterization, compositing and color come from spec 065, text from spec 064 and image decoding from spec 066, so canvas read-back and the pixels of a frame are computed, not chosen, and a browser's screenshots can be checked against its profile. WebGL and WebGPU are spec 026; media and audio are spec 027.

## Terms

- **Draw effect**: an effect (spec 014 FR5) for each operation that changes pixels: a canvas drawing operation, the presentation of a frame.
- **Frame**: the pixels of the viewport at a rendering opportunity (spec 020 FR5), an observation (spec 001 FR3).

## Requirements

- **FR1 — Canvas 2D.** The 2D context MUST be complete as the HTML standard defines it: state and its stack, transforms, compositing, styles, gradients and patterns, paths and `Path2D`, clipping, text, images, filters and shadows, with geometry and pixels from spec 065, text from spec 064 and images from spec 066. Every drawing operation MUST log a draw effect with its cause, and reading pixels back (`getImageData`, `toDataURL`, `toBlob`, `isPointInPath`) MUST answer from the computed pixels.
- **FR2 — OffscreenCanvas and ImageBitmap.** `OffscreenCanvas`, `ImageBitmap`, `createImageBitmap` and their transfer to workers (spec 024 FR1) MUST follow the HTML standard.
- **FR3 — Images in documents.** `<img>` and `<picture>` with `srcset` and `sizes`, CSS images (`background-image`, `image-set()`, gradients with their color interpolation through spec 065), `decode()`, lazy loading and the decoding of what arrives (spec 066 FR8) MUST follow HTML and CSS Images, with the network's bytes as choices (spec 020 FR9).
- **FR4 — SVG.** SVG 2's rendering model (shapes and paths, painting with fill, stroke, markers and paint order, gradients and patterns, text through spec 064, `use` and symbols, clipping and masking, filters through spec 065), the SVG DOM, and SVG's declarative animations MUST follow SVG 2 and the specifications it builds on, with CSS and layout through spec 022.
- **FR5 — Frames.** At each rendering opportunity the display list of spec 022 FR6 MUST be rasterized into the frame's pixels through spec 065, and presenting it MUST log a draw effect. A frame MUST be exact under a profile whose browser rasterizes in software with pinned fonts, and an allowed set within the profile's stated tolerance otherwise (spec 001 FR13).
- **FR6 — Conformance.** WPT's `html/canvas`, `offscreen-canvas`, `css/css-images`, `css/compositing`, `css/filter-effects`, `css/css-masking`, `css/css-color` and `svg` MUST run under spec 004 FR2, and WPT's reference tests MUST compare frames (FR5).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/html/canvas`; `TODO every_drawing_operation_logs_a_draw_effect` | conformance, unit |
| FR2 | `TODO suite wpt/offscreen-canvas` | conformance |
| FR3 | `TODO suite wpt/css/css-images` | conformance |
| FR4 | `TODO suite wpt/svg` | conformance |
| FR5 | `TODO frames_match_chromium_software_raster` | differential |
| FR6 | `TODO xtask conformance wpt` (the directories of FR6, reference tests by frames) | conformance |

## Decision log

### DEC-1 — Pixels computed, not chosen

This spec first had what a GPU, a decoder or a rasterizer computes as choices, with a rasterizer last (Dec 28 2026, after vjeux's "Okay please put the whole browser in the plan"). vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it", then "Same for glsl" and "Same for image loading...". Pixels now come from spec 065, text from spec 064, images from spec 066, shaders from spec 067 (through spec 026) and media from spec 068 (through spec 027); this spec keeps the 2D APIs, SVG and frames. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact frames need software rasterization

GPU rasterization varies with the hardware, so a frame can be compared bit for bit only when the browser rasterizes in software, with pinned fonts; otherwise it is compared within its profile's tolerance. Coordinator's decision, Dec 28 2026.

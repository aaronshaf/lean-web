**ID**: `065-raster-and-color` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: raster · **Builds on**: spec 012, spec 060

# 2D rasterization, compositing and color

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How drawing becomes pixels: path geometry and stroking, anti-aliased coverage, compositing and blending, filters, image resampling, and color spaces with their conversions. The standards define compositing, blending, filters and color conversions by formulas, which are exact here. They leave anti-aliasing, resampling filters and the precision of color arithmetic to the implementation, so each engine profile pins its engine's, and a browser's pixels are checked exactly against its profile, or against the allowed set where its engine is not known (spec 001 FR13). A standalone sub-project (spec 060).

## Terms

- **Exact coverage**: the area of the part of a pixel's square that lies inside a filled region.
- **Engine rasterizer**: what a browser draws with, for example Skia in Chromium.
- **Working arithmetic**: the number formats an engine computes colors in (8-bit integers, binary16, binary32), a profile parameter.

## Requirements

- **FR1 — Geometry.** Paths (lines, quadratic and cubic Béziers, elliptical arcs, rectangles, rounded rectangles), affine and projective transforms, and stroking (widths, joins, caps, miter limits, dashes, as HTML's "trace a path" algorithm and SVG's stroking rules define the outline) MUST be exact; flattening of curves, where an engine approximates, MUST be the profile's.
- **FR2 — Coverage.** Filling with the nonzero and even-odd rules MUST give each pixel its exact coverage and, per profile, its engine rasterizer's coverage (analytic or supersampled anti-aliasing, the engine's fixed-point precision), written as spec 003 FR14 allows; a closed rasterizer MUST be an allowed set within the profile's stated tolerance. Theorems MUST state that every coverage is between 0 and 1, that exact coverage is the area, and that the coverages of disjoint regions add.
- **FR3 — Compositing and blending.** The Porter–Duff operators and the separable and non-separable blend modes of Compositing and Blending, premultiplied alpha, isolated groups and group opacity MUST be computed by their formulas in each profile's working arithmetic, with its rounding to the stored precision; a theorem SHOULD state that source-over is associative on exact values.
- **FR4 — Filters.** The primitives of the Filter Effects Module (`feBlend`, `feColorMatrix`, `feComponentTransfer`, `feComposite`, `feConvolveMatrix`, `feDiffuseLighting`, `feDisplacementMap`, `feDropShadow`, `feFlood`, `feGaussianBlur`, `feImage`, `feMerge`, `feMorphology`, `feOffset`, `feSpecularLighting`, `feTile`, `feTurbulence`, whose reference code is part of the standard) and the CSS filter functions MUST be computed by their formulas; where the standard allows an approximation (a Gaussian blur by three box blurs), the profile MUST pin its engine's.
- **FR5 — Color.** The color spaces and conversions of CSS Color 4 and 5 (sRGB and linear sRGB, display-p3, a98-rgb, prophoto-rgb, rec2020, xyz-d50 and xyz-d65, lab, lch, oklab, oklch, hsl, hwb), their interpolation, `color-mix()`, relative colors and gamut mapping, and ICC profiles of versions 2 and 4 (ICC.1) with their transforms MUST be computed exactly on rationals where the formulas allow, and in each profile's working arithmetic for comparisons; the conversion to the output device's color space MUST be the profile's.
- **FR6 — Resampling.** Drawing an image scaled or transformed (nearest, bilinear, bicubic and mipmapped filters, CSS `image-rendering`) MUST be exact for the profile's filter.
- **FR7 — Conformance.** The formulas MUST reproduce the standards' worked examples, and `cargo xtask differential <browser> --raster` MUST compare generated drawings with each browser's software rendering under its profile; canvas and SVG suites run through spec 023 FR6.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO stroke_outlines_cases` | unit |
| FR2 | `theorem Raster.coverage_between_0_and_1`, `theorem Raster.exact_coverage_is_area`, `theorem Raster.coverage_adds`; for paths with curves `theorem Raster.curved_coverage_between_0_and_1`, `theorem Raster.curved_coverage_is_area`, `theorem Raster.coverage_bounds_close`, `theorem Raster.curved_coverage_adds`; `coverage_cases`, `fill_rule_cases`, `curve_cases`; `TODO coverage_matches_skia` | proof, unit, differential |
| FR3 | `TODO theorem Raster.source_over_associative`; `TODO blend_modes_examples` | proof, unit |
| FR4 | `TODO filter_examples`; `TODO suite wpt/css/filter-effects` | unit, conformance |
| FR5 | `TODO color_conversion_examples`; `TODO suite wpt/css/css-color` | unit, conformance |
| FR6 | `TODO resampling_matches_profile` | differential |
| FR7 | `TODO xtask differential chromium --raster` | differential |

## Decision log

### DEC-1 — Pixels in the stack

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had pixels as choices until a late rasterizer; rasterization is now part of the stack, so that frames, canvas read-back and screenshots can be checked. Coordinator's decision, Dec 28 2026.

### DEC-2 — The standards' formulas exact, each engine's latitude as its profile

Where a standard gives a formula, the formula is the semantics. Where it leaves room (anti-aliasing, resampling, precision), each profile pins its engine's choice, written from the engine's documentation and source where its license allows (spec 003 FR14), and a closed engine is compared within a tolerance. Coordinator's decision, Dec 28 2026.

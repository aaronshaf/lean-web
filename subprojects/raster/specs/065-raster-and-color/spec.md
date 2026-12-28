**ID**: `065-raster-and-color` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: raster · **Builds on**: spec 012, spec 060

# 2D rasterization, compositing and color

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How drawing becomes pixels: path geometry and stroking, anti-aliased coverage, compositing and blending, filters, image resampling, and color spaces with their conversions. The standards define compositing, blending, filters and color conversions by formulas, which are exact here. They leave anti-aliasing, resampling filters and the precision of color arithmetic to the implementation, so each engine profile pins its engine's, and a browser's pixels are checked exactly against its profile, or against the allowed set where its engine is not known (spec 001 FR13). A standalone sub-project (spec 060).

## Terms

- **Exact coverage**: the area of the part of a pixel's square that lies inside a filled region.
- **Engine rasterizer**: what a browser draws with, for example Skia in Chromium.
- **Working arithmetic**: the number formats an engine computes colors in (8-bit integers, binary16, binary32), a profile parameter.

## The shape in Lean

What the other lanes code against (spec 006 FR5). Coordinates are rational numbers, in pixels; x grows to the right and y down. The pixel (i, j) is the square from (i, j) to (i + 1, j + 1).

```lean
namespace Raster

structure Point where (x y : Rat)
/-- A piece of a contour, from the point before it. -/
inductive Segment where
  | line (p : Point) | quad (c p : Point) | cubic (c₁ c₂ p : Point)
/-- `closed` matters to strokes only: filling takes every contour as closed. -/
structure Contour where (start : Point) (segments : List Segment) (closed : Bool := true)
abbrev Path := List Contour
/-- (x, y) goes to (a x + c y + e, b x + d y + f). -/
structure Transform where (a b c d e f : Rat)
def Path.transform : Transform → Path → Path
inductive FillRule where | nonzero | evenodd

structure Edge where (a b : Point)
/-- Decided exactly, by the winding number. -/
def inside (rule : FillRule) (edges : List Edge) (p : Point) : Bool
/-- The exact coverage of the pixel (i, j) by what straight edges bound. -/
def coverage (rule : FillRule) (edges : List Edge) (i j : Int) : Rat

/-- Each curve halved `n` times, then the chords of its parts. -/
def Path.flatten (n : Nat) (path : Path) : List Edge
/-- What every flattening agrees on from some `n` on. -/
def Path.Inside (rule : FillRule) (path : Path) (p : Point) : Prop
/-- A lower and an upper bound of the exact coverage of the pixel (i, j), closer by 4 or more with each `n`. -/
def Path.coverage (rule : FillRule) (path : Path) (i j : Int) (n : Nat) : Rat × Rat

/-- Of the centres of N × N equal cells of a pixel, the share that is inside is its coverage, up to a constant over N. -/
theorem exact_coverage_is_area : 0 < N →
    (((centres i j N).countP (inside rule edges) : Rat) / (N * N) - coverage rule edges i j).abs ≤
      (edges.length * edges.length + 5 * edges.length) / N
/-- The share of those centres that are inside a path with curves comes as close as one likes to each pair of bounds. -/
theorem curved_coverage_is_area : 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → 0 < N →
    (path.coverage rule i j n).1 - ε ≤ path.share rule i j N ∧ path.share rule i j N ≤ (path.coverage rule i j n).2 + ε
```

## Requirements

- **FR1 — Geometry.** Paths (lines, quadratic and cubic Béziers, elliptical arcs, rectangles, rounded rectangles), affine and projective transforms, and stroking (widths, joins, caps, miter limits, dashes, as HTML's "trace a path" algorithm and SVG's stroking rules define the outline) MUST be exact; flattening of curves, where an engine approximates, MUST be the profile's.
- **FR2 — Coverage.** Filling with the nonzero and even-odd rules MUST give each pixel its exact coverage and, per profile, its engine rasterizer's coverage (analytic or supersampled anti-aliasing, the engine's fixed-point precision), written as spec 003 FR14 allows; a closed rasterizer MUST be an allowed set within the profile's stated tolerance. Theorems MUST state that every coverage is between 0 and 1, that exact coverage is the area, and that the coverages of disjoint regions add.
- **FR3 — Compositing and blending.** The Porter–Duff operators and the separable and non-separable blend modes of Compositing and Blending, premultiplied alpha, isolated groups and group opacity MUST be computed by their formulas in each profile's working arithmetic, with its rounding to the stored precision; a theorem SHOULD state that source-over is associative on exact values.
- **FR4 — Filters.** The primitives of the Filter Effects Module (`feBlend`, `feColorMatrix`, `feComponentTransfer`, `feComposite`, `feConvolveMatrix`, `feDiffuseLighting`, `feDisplacementMap`, `feDropShadow`, `feFlood`, `feGaussianBlur`, `feImage`, `feMerge`, `feMorphology`, `feOffset`, `feSpecularLighting`, `feTile`, `feTurbulence`, whose reference code is part of the standard) and the CSS filter functions MUST be computed by their formulas; where the standard allows an approximation (a Gaussian blur by three box blurs), the profile MUST pin its engine's.
- **FR5 — Color.** The color spaces and conversions of CSS Color 4 and 5 (sRGB and linear sRGB, display-p3, a98-rgb, prophoto-rgb, rec2020, xyz-d50 and xyz-d65, lab, lch, oklab, oklch, hsl, hwb), their interpolation, `color-mix()`, relative colors and gamut mapping, and ICC profiles of versions 2 and 4 (ICC.1) with their transforms MUST be computed exactly on rationals where the formulas allow, and in each profile's working arithmetic for comparisons; the conversion to the output device's color space MUST be the profile's.
- **FR6 — Resampling.** Drawing an image scaled or transformed (nearest, bilinear, bicubic and mipmapped filters, CSS `image-rendering`) MUST be exact for the profile's filter.
- **FR7 — Conformance.** The formulas MUST reproduce the standards' worked examples, and `cargo xtask differential <browser> --raster` MUST compare generated drawings with each browser's software rendering under its profile; canvas and SVG suites run through spec 023 FR6.
- **FR8 — Paints.** What a shape is filled or stroked with MUST have its color at each point as the standards define it: solid colors; the linear, radial and conic gradients of HTML's canvas, CSS Images, SVG 2 and OpenType's `COLR` table, with their color stops, spread or extend modes, transforms, interpolation space and premultiplication; and patterns made of images, with their repetition (FR6). Where an engine computes a paint approximately, the profile MUST give its engine's values.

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
| FR8 | `TODO gradient_cases`; `TODO paints_match_profile` | unit, differential |

## Decision log

### DEC-1 — Pixels in the stack

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 023 had pixels as choices until a late rasterizer; rasterization is now part of the stack, so that frames, canvas read-back and screenshots can be checked. Coordinator's decision, Dec 28 2026.

### DEC-2 — The standards' formulas exact, each engine's latitude as its profile

Where a standard gives a formula, the formula is the semantics. Where it leaves room (anti-aliasing, resampling, precision), each profile pins its engine's choice, written from the engine's documentation and source where its license allows (spec 003 FR14), and a closed engine is compared within a tolerance. Coordinator's decision, Dec 28 2026.

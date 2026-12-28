# Plan: 2D rasterization, compositing and color (spec 065)

Lane: raster. Everything is in `subprojects/raster/`; the library is `Raster` and imports nothing but Lean's own.

## Files

| File in `lean/Raster/` | Holds |
|---|---|
| `Geometry.lean` | points, affine transforms, paths of lines and quadratic and cubic Bézier curves |
| `Winding.lean` | sides of a path, the winding number of a point, the two fill rules |
| `Integral.lean` | exact integrals of functions made of straight lines, and what they mean as limits of means |
| `Coverage.lean` | the exact coverage of a pixel by a region with straight edges |
| `Curve.lean` | flattening by exact halving, and the bounds of a pixel's coverage by a path with curves |
| `Area.lean`, `Triangle.lean`, `Halving.lean`, `Region.lean` | the proofs that these numbers are the area |
| `Arc.lean`, `Stroke.lean` | arcs, ellipses and rounded rectangles; strokes with joins, caps, miter limits and dashes |
| `Bitmap.lean` | pixels in memory: size, format, color space |
| `Composite.lean`, `Blend.lean`, `Group.lean` | the operators and blend modes on exact values, and isolated groups |
| `Color/` | color spaces, conversions, interpolation, gamut mapping, ICC profiles |
| `Paint/` | solid colors, gradients, patterns |
| `Filter/` | one file for each primitive of Filter Effects |
| `Resample.lean` | drawing an image scaled or transformed |
| `Binary.lean`, `Elementary.lean`, `Libm.lean` | conversions of binary floating point; elementary functions to the nearest number; sines and cosines as the C library of Linux has them |
| `Skia/` | what Skia computes, in its own numbers: matrices, paths and their edges, coverage and fills without it, strokes, blitters, the raster pipeline |
| `Blink/` | what Chromium computes between a script and Skia: numbers, matrices, the path of a canvas |
| `Profile.lean` | what each engine does where the standards leave it open: which of the above it uses |

`crates/raster-tests/` generates drawings, runs them in a browser and on the semantics, and compares.

## Tasks, in order

1. **Exact coverage** (FR2, and the paths of FR1). The coverage of a pixel by a region with straight edges, as a rational number; for paths with curves, a lower and an upper bound that close by 4 or more with each halving. Shown by `theorem Raster.exact_coverage_is_area`, `theorem Raster.coverage_between_0_and_1`, `theorem Raster.coverage_adds`, and for curves `theorem Raster.curved_coverage_is_area`, `theorem Raster.coverage_bounds_close` and `theorem Raster.curved_coverage_adds`; values worked out by hand in `coverage_cases`. **Done**, with the interface that the fonts lane codes against.
2. **Skia's coverage** (FR2). The analytic scan converter that Chromium 159 fills every anti-aliased path with (`SkScan_AAAPath`): edges in 16.16 fixed point, quadratic and cubic edges by forward differences, heights snapped to quarters of a pixel, partial rows, the masks for small paths and the runs for large ones. Shown by generated paths, filled in black on a software canvas and read back, equal bit for bit, and by shapes with the pixels that Chromium has for them (`small_shapes` and the others of `Raster.Skia.Test`). Then the same without antialiasing (`SkScan::FillPath` and its edges, `aliased_shapes`), and the tiles in which Skia draws on a bitmap beyond 8191 pixels. **Done** for fills. Left: whether a point is in a path, by the winding number and as Skia answers it (`SkPath::contains`).
3. **The comparison** (FR7), in the same change as the first part of task 2, because it is how that task is checked: `cargo xtask differential raster/chromium` generates drawings from a seed and makes each difference small. The pinned headless shell answers a page of 400 shapes in 0.4 s. What it does not reach, it cannot find: so a bug that a reader finds is put back once, and the shapes are widened until it is found. **Done** for fills; every later task adds its operations.
4. **Arcs, rounded rectangles and strokes** (FR1, FR9). HTML's `arcTo`, `ellipse` and `roundRect` and SVG's path data with its elliptical arcs; lengths along a path; "trace a path" with its caps, joins, miter limit and dashes. Shown by `path_building_cases`, `path_data_cases`, `arcs_cases`, `dash_positions_cases` and `stroke_outlines_cases`, and by `theorem Raster.stroke_of_a_line`, that a point is in the stroke of a line exactly when its distance and its place along the line say so. Then what Skia does instead: conics, its stroker's quadratic approximations, its dashes, and strokes of one pixel or less, which it draws as lines without width and a coverage (`SkScan_Antihair.cpp`). What Chromium makes of the calls that build a canvas's path came first, with matrices, since every other comparison goes through it: arcs as conics, ovals, rounded rectangles, calls that throw or that a number makes empty (`Raster.Blink.Test`). **Done** is that; the exact arcs, path data, lengths and strokes are left.
5. **Compositing and blending** (FR3). The Porter–Duff operators and all blend modes of Compositing and Blending on exact premultiplied values; groups. Shown by `theorem Raster.source_over_associative`, by theorems that every operator keeps colors within their alpha and alpha within 0 to 1, and by `blend_modes_examples`. Then Skia's arithmetic for each: 8-bit integers with its rounding, 16-bit fixed point (its low precision pipeline) and binary32 (the high one), and the rule by which it picks one.
6. **Color** (FR5). The spaces and conversions of CSS Color 4 and 5, exact where the formulas are rational and by closing bounds where they have roots and powers; hue interpolation, `color-mix()`, relative colors, gamut mapping. Shown by `color_conversion_examples`, which runs the examples of both standards, and by theorems that the pairs of conversions undo each other. Then each engine's numbers.
7. **Paints** (FR8): solid colors; linear, radial and conic gradients as HTML, CSS Images, SVG and OpenType's `COLR` define them; patterns; the tree of drawings that `COLR`, SVG groups and canvas layers share. Shown by `gradient_cases`, `pattern_cases` and by the comparison.
8. **Resampling** (FR6). Nearest, bilinear, bicubic and mipmapped filters as formulas; each engine's choice of filter, its sampling positions and its rounding. Shown by `resampling_matches_profile`.
9. **Filters** (FR4). The seventeen primitives and the CSS filter functions; `feTurbulence` from the reference code in the standard; the Gaussian blur by its formula and as each engine approximates it. Shown by `filter_examples` and the comparison.
10. **ICC profiles** (FR14). Reading versions 2 and 4, their curves, matrices and tables, rendering intents, and the transform between two profiles. Shown by `icc_transform_cases` and by the profiles that skcms publishes with their expected values (`suite raster/skcms-profiles`), since Chromium uses skcms.
11. **Clips and masks** (FR10). Clips as intersections of exact regions; alpha and luminance masks, mask layers and their operators; how Skia combines anti-aliased clips. Shown by `clip_and_mask_cases` and the comparison.
12. **Firefox and WebKit** (FR12, for FR2 to FR11). Both draw a software canvas with their own copies of Skia, in Playwright's build of WebKit too, so their profiles are parameters of the same definitions where the copies differ. Shown by `cargo xtask differential raster/firefox` and `raster/webkit`.

The spec asks for strokes before coverage. Coverage comes first because the fonts lane waits for it, and Skia's right after it because everything a canvas shows goes through it: until it is exact, no later task can be compared with a browser bit for bit.

## Decisions

- **Coordinates are rational numbers, in pixels, y down.** The Numbers of a canvas, CSS lengths and font units are all rational, so geometry is exact without a second number type. What is not rational (a square root in a normal, a sine in an arc, a power in a transfer function) is a pair of rational bounds that close as fast as one asks, with the theorem that they do.
- **Area is defined by counting.** Lean's own library has no measure theory. The area of a region in a pixel is what the share of points inside comes to on finer and finer grids, with every point decided exactly by its winding number. So the theorems about coverage say something about the definition of inside and nothing about how the number was computed, and `coverage` can be replaced by a faster function that is proved equal to it.
- **A region with curves is what its flattenings agree on.** A point that is not on a curve is on one side of all chords from some halving on. This needs no algebraic numbers, and it is the definition the theorems use.
- **Engine arithmetic is Lean's own `Float32`.** Since Lean 4.37 it has a logical model, IEEE 754's binary32 on the bits, and compiled code uses the hardware. So Skia's float code can be written as it is, runs fast, and can be proved about, with no override to list (spec 005 FR5).
- **What is taken from Skia says so.** Its files name the function they follow, and `spec-data/skia/` has its license (BSD-3-Clause) for the revision that the pinned Chromium is built from.
- **Skia draws pieces, not coverage.** Its scan converter calls the device for a row, a column, a rectangle or a mask at a time. Two of them can touch one pixel, and each has its own rounding. So `Path.fill` gives the list of pieces, and a device makes pixels of it: one of 32 bits for a canvas, one of 8 for the mask of a glyph.
- **Elementary functions are the nearest number, or the C library's.** Skia asks its C library for a cosine or a cube root, whose last bit differs from one library to the next. `Raster.Elementary` computes with 256 bits and rounds once, which is what they all aim at. In binary64 that is enough. It matters where a cubic curve is cut at the edge of the area: `cbrt` of glibc 2.39 misses the nearest number for about every second argument, by up to 3 units in the last place, but the points of the two parts are rounded to binary32 then, and the height of the cut becomes that of the edge. Of 1,379,440,642 cuts of random curves in an area of 140 by 140 pixels, made by Skia's own code with both, 221 have another number besides that height, one in six million. In binary32 it is not enough: `sinf` of Linux misses the nearest number for one angle in eighty, and the ends of an arc move with it. So `Raster.Libm` computes that one as the library does.
- **A profile is data.** `Raster.Profile` picks, for each thing a standard leaves open, one of the definitions here. The exact answers are a profile too, so a test can ask for them.

## Measurements

The proofs of task 1 are 2,900 lines and build in 12 seconds on 3 processors. The exact coverage of all 400 pixels of a circle of radius 10, as four cubics in 32 parts each, takes 0.5 s in Lean's interpreter.

Skia's scan converter, compiled, fills 12,000 shapes of up to 100 by 100 pixels in 9.4 s on one processor, with reading and writing them as JSON. Chromium has the same pixels.

## What others get

- **Fonts** (spec 064 FR8): `Path`, `FillRule`, `coverage`, `Path.coverage` and their theorems; Skia's coverage of an outline, `Raster.Skia.Path.glyph`; paints, transforms and composites for `COLR` after tasks 5 and 7.
- **Images** (spec 066): `Bitmap` with task 5, color spaces and ICC transforms with tasks 6 and 10.
- **Canvas, SVG and frames** (spec 023), **codecs** (spec 068 FR4) and **shaders** (spec 067): the same definitions, through one profile.

## What this needs

- From the **graphics** lane, later: WPT's `css/compositing`, `css/filter-effects`, `css/css-color` and `html/canvas` run through its bindings (spec 023 FR18); until then the formulas are held to the standards' worked examples and to the comparison.

## In every task

- Bitmaps and the order of drawing (FR11) grow with tasks 5, 8 and 9: each brings the formats and the steps of the drawing model it needs.
- What the profile pins (FR12) lands with the definition that has the choice, with the file and function of the engine it follows.
- Arguments that are not finite, degenerate shapes and limits (FR13) are cases of each task's tests, not a task at the end.
- A sentence of a standard that cannot be followed as it is written goes into `readings.md` (FR15) in the commit that reads it.

## Not yet

- Rasterization on a GPU: it varies with the hardware, so it is an allowed set within a tolerance (spec 023 DEC-2), after the software profiles.
- Closed rasterizers (Core Graphics, Direct2D): compared within a tolerance once a machine to compare on exists.
- Everything about glyph masks after their coverage: gamma, contrast and subpixels are the fonts lane's.

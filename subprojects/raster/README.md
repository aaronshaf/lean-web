# 2D rasterization, compositing and color

How drawing becomes pixels: path geometry and strokes, coverage, compositing and blending, filters, resampling, and color spaces.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Raster`.

**How much of a pixel a path covers,** as an exact fraction:

```lean
import Raster.Curve

open Raster

/-- The triangle with the corners (0, 0), (2, 2) and (0, 2). -/
def triangle : Raster.Path := [{ start := ⟨0, 0⟩, segments := [.line ⟨2, 2⟩, .line ⟨0, 2⟩] }]

#eval [0, 1].map (fun row => [0, 1].map fun column => (triangle.coverage .nonzero column row 0).1)
-- [[(1 : Rat)/2, 0], [1, (1 : Rat)/2]]
```

A path with curves gets two bounds, which come as close to each other as you like (the last argument says how often a curve is halved). `Raster.curved_coverage_is_area` proves that they bound the area that is really inside.

**A canvas, as Chromium draws it.** The two are compared pixel by pixel:

```lean
import Raster.Blink.Canvas

open Raster Raster.Blink

/-- A canvas with a filled triangle on it. -/
def drawn : Except Skia.Gap Canvas :=
  let path := (({} : CanvasPath).moveTo ⟨0, 0⟩ |>.lineTo ⟨6, 6⟩).lineTo ⟨0, 6⟩
  ({ width := 6, height := 6, path } : Canvas).fill

/-- The rows of a picture: `#` for black, `+` for a pixel that is partly covered, `.` for none. -/
def rows (canvas : Canvas) : List String :=
  (List.range canvas.height).map fun y => String.ofList <| (List.range canvas.width).map fun x =>
    match canvas.alphas[y * canvas.width + x]! with
    | 0 => '.' | 255 => '#' | _ => '+'

#eval match drawn with
  | .ok canvas => IO.println ("\n".intercalate (rows canvas))
  | .error _ => IO.println "not drawn"
-- +.....
-- #+....
-- ##+...
-- ###+..
-- ####+.
-- #####+
```

A canvas also has `stroke`, `fillRect`, `strokeRect`, `clearRect`, `rotate`, `scale`, `translate`, `setLineWidth`, `setLineDash`, `save` and `restore`, and a path has `arc`, `ellipse`, `rect`, `roundRect` and curves.

**Not there yet:** everything is drawn in black. There are no colors, no blending, no filters and no images yet, and nothing of how Firefox and WebKit draw.

- [Spec 065](specs/065-raster-and-color/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Raster/` is its library, `Raster`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Raster
cargo xtask full-check --cycle --sub-project raster
```

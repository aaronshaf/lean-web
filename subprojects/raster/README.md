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

/-- A curve from (0, 1) to (1, 1) that is drawn towards (1/2, 0). A third of the pixel is under it. -/
def arch : Raster.Path := [{ start := ⟨0, 1⟩, segments := [.quad ⟨1 / 2, 0⟩ ⟨1, 1⟩] }]

-- two bounds, by the curve halved 0, 1, 2 and 3 times
#eval [0, 1, 2, 3].map (arch.coverage .nonzero 0 0)
-- [(0, (1 : Rat)/3), ((1 : Rat)/6, (1 : Rat)/3), ((7 : Rat)/24, (1 : Rat)/3), ((31 : Rat)/96, (1 : Rat)/3)]
```

A curve gets two bounds, which come as close to each other as you like: the last argument says how often it is halved. For straight edges both are the exact number. `Raster.curved_coverage_is_area`, in `Raster.Region`, proves that they bound the area that is really inside.

**Roots, angles and logarithms between two bounds,** which are as close as you ask for:

```lean
import Raster.Real.Elementary

open Raster.Real

-- √2, with 20 binary digits behind the point
#eval (sqrt 20 2).map fun i => (i.low.toRat, i.high.toRat)
-- some ((741455 : Rat)/524288, (1482911 : Rat)/1048576)

-- is it less than 1.5?
#eval (sqrt 20 2).bind fun i => i.less (.point (scaled 3 (-1)))
-- some true
```

`Raster.Real` is for what has to be true of the value itself: a comparison is decided when all numbers between the bounds agree, and with more digits when they don't. `Raster.Real.Interval` proves that sums, products and quotients of numbers stay between the bounds, `Raster.Real.Series` the same for the sums that a sine, an exponential or a logarithm is made of, and `sqrt_says` in `Raster.Real.Elementary` for roots. `Raster.Elementary` is for what a program goes on with: it has the binary64 number that is nearest to a value, as a good C library does.

**A canvas, as Chromium draws it.** `cargo xtask differential raster/chromium` compares the two pixel by pixel, on drawings that it makes up:

```lean
import Raster.Blink.Canvas

open Raster Raster.Blink

/-- Shows a picture: `#` for black, `+` for a pixel that is partly covered, `.` for none. -/
def draw : Except Skia.Gap Canvas → IO Unit
  | .error _ => IO.println "not drawn"
  | .ok canvas => do
    let alphas := canvas.alphas
    for y in [0:canvas.height] do
      IO.println <| String.ofList <| (List.range canvas.width).map fun x =>
        match alphas[y * canvas.width + x]! with
        | 0 => '.' | 255 => '#' | _ => '+'

-- a path, filled
def triangle : CanvasPath := (({} : CanvasPath).moveTo ⟨0, 0⟩ |>.lineTo ⟨6, 6⟩).lineTo ⟨0, 6⟩
#eval draw ({ width := 6, height := 6, path := triangle } : Canvas).fill
-- +.....
-- #+....
-- ##+...
-- ###+..
-- ####+.
-- #####+

-- a line, stroked with a pen of two pixels and with dashes
def line : CanvasPath := (({} : CanvasPath).moveTo ⟨0, 2⟩).lineTo ⟨20, 2⟩
#eval draw (({ width := 20, height := 4, path := line } : Canvas).setLineWidth 2 |>.setLineDash [5, 3] |>.stroke)
-- ....................
-- #####...#####...####
-- #####...#####...####
-- ....................

-- a square, turned by an eighth of a circle around the middle
#eval draw (({ width := 12, height := 12 } : Canvas).translate 6 6 |>.rotate 0.7853981633974483 |>.fillRect (-3) (-3) 6 6)
-- ............
-- .....++.....
-- ....++++....
-- ...++##++...
-- ..++####++..
-- .++######++.
-- .++######++.
-- ..++####++..
-- ...++##++...
-- ....++++....
-- .....++.....
-- ............

-- a number that is none draws nothing, and a radius below 0 throws in JavaScript: here the path stays, and this says why
#eval draw (({ width := 4, height := 1 } : Canvas).fillRect 0 0 (0 / 0) 1)
-- ....
#eval (({} : CanvasPath).arc ⟨5, 5⟩ (-1) 0 3 false).2
-- some (Raster.Blink.Refusal.radius (-1.000000))
```

`canvas.alphas` has a byte for each pixel, row by row. A canvas also has `strokeRect`, `clearRect`, `scale`, `transform`, `save`, `restore` and all line styles, and a path has `arc`, `ellipse`, `arcTo`, `rect`, `roundRect`, `closePath` and curves. What draws gives an `Except`, whose error is `.tooLongAnOutline` for a stroke that would have an outline of more than a million steps. The other one, `.tooManySteps`, is for a walk along a path that takes more steps than there can be, which none ever did.

**In a proof of your own,** a triangle whose corners are on one line covers nothing of any pixel:

```lean
import Raster.Triangle

open Raster

example (a b c : Point) (h : cross a b c = 0) (x y : Int) : coverage .nonzero (triangle a b c) x y = 0 := by
  have most := triangle_coverage_le a b c x y
  have least := (coverage_between_0_and_1 .nonzero (triangle a b c) x y).1
  rw [h] at most
  grind
```

**Which bytes stand for a value,** for the files that pictures, fonts and profiles are in. `Images` has the chunks of PNG so, and a form of your own is put together from the same parts:

```lean
import Raster.Layout

open Raster

/-- A size in four bytes, with the lowest byte of each number first. -/
structure Size where
  width : Nat
  height : Nat
deriving Repr, DecidableEq

def Size.layout : Layout .own Size :=
  .map (.pair (.little 2) (.little 2)) (fun (width, height) => ⟨width, height⟩) fun x => (x.width, x.height)

#eval Size.layout.write { width := 260, height := 2 }
-- [4, 1, 2, 0]
#eval Size.layout.of ⟨#[4, 1, 2, 0]⟩
-- some { width := 260, height := 2 }
#eval Size.layout.of ⟨#[4, 1, 2]⟩
-- none

-- every layout reads a value from its own bytes and from no others
example (data : ByteArray) (size : Size) (h : Size.layout.of data = some size) : Size.layout.write size = data :=
  (Size.layout.of_iff.1 h).2
```

**Not there yet:** everything is drawn in black. There are no colors, no blending, no clips, no shadows, no filters and no images, no `Path2D` and no `isPointInPath`. A canvas that is too large for Chromium, with more than 65,535 pixels in a row or a column or more than 2²⁸ in all, is drawn here and stays empty there. What Firefox and WebKit draw is not here either.

- [Spec 065](specs/065-raster-and-color/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Raster/` is its library, `Raster`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Raster
cargo xtask full-check --cycle --sub-project raster
```

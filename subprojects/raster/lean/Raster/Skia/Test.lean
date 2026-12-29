import Raster.Skia.Dash
import Raster.Skia.Device
import Raster.Skia.Hairline
import Raster.Skia.RoundRect

/-!
# Skia's scan converter, by hand

Shapes with the pixels that Chromium 159.0.8154.112 draws for them on a canvas, at least one for each way in which Skia fills a
path. `cargo xtask differential raster/chromium` compares any others.
-/

namespace Raster.Skia.Test

/-- What is drawn in each row of an area, each pixel by its coverage. -/
def drawn (width height : Nat) (blits : Except Gap (Array Blit)) (pixel : UInt8 → List Char) : List String :=
  match blits with
  | .error _ => []
  | .ok blits =>
    let alphas := Device.argb32.coverage ⟨0, 0, width, height⟩ blits
    (List.range height).map fun j =>
      String.ofList ((alphas.extract (j * width) ((j + 1) * width)).toList.flatMap pixel)

/-- The coverage of each pixel in two hexadecimal digits. -/
def digits (width height : Nat) (blits : Except Gap (Array Blit)) : List String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  drawn width height blits fun a => [digit (a.toNat / 16), digit (a.toNat % 16)]

/-- With antialiasing. -/
def rows (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  digits width height ((Path.ofSteps steps rule).draw width height)

/-- Without antialiasing: whether each pixel is inside. -/
def picture (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  drawn width height ((Path.ofSteps steps rule).draw width height false) fun a =>
    if a == 0 then ['.'] else if a == 255 then ['#'] else ['?']

/-- A closed path through some points. -/
def polygon : List (Float32 × Float32) → List Verb
  | [] => []
  | (x, y) :: points => .move ⟨x, y⟩ :: points.map (fun (x, y) => .line ⟨x, y⟩) ++ [.close]

def star : List Verb := polygon [(7, 0.5), (10.8, 12.2), (0.9, 5), (13.1, 5), (3.2, 12.2)]

/-- spec 065 FR2: small shapes, which Skia draws through a mask of their size: convex ones, and any with both fill rules. -/
def small_shapes : Bool :=
  rows 12 12 .nonzero (polygon [(1.25, 1.5), (10.75, 4.25), (3.5, 10.6)]) ==
    ["000000000000000000000000", "004424000000000000000000", "0080ffda9046060000000000", "0040fffffffff4b1671b0000",
      "0007f8fffffffffffffe5000", "0000c0fffffffffff9520000", "000080ffffffffeb3c000000", "000040ffffffd52200000000",
      "000007f8ffc30f0000000000", "000000c0a106000000000000", "0000002d0000000000000000", "000000000000000000000000"] &&
  rows 14 13 .nonzero star ==
    ["0000000000000a0a000000000000", "0000000000005352000000000000", "000000000000a6a5000000000000",
      "000000000006f2f2060000000000", "00000000004cffff4a0000000000", "0070f9fffffffffffffffff97000",
      "00002fdcffffffffffffdc2f0000", "0000000cb3ffffffffb00c000000", "0000000098ffffffff9500000000",
      "00000001eaffcdcfffe801000000", "0000003eff8f050592ff3b000000", "0000008146000000004b7d000000",
      "0000000800000000000008000000"] &&
  rows 14 13 .evenodd star ==
    ["0000000000000a0a000000000000", "0000000000005352000000000000", "000000000000a6a5000000000000",
      "000000000006f2f2060000000000", "00000000004cffff4a0000000000", "0070f9ffff60000062fffff97000",
      "00002fdcfc0d000012fcdc2f0000", "0000000c7b000000007f0c000000", "0000000099a00a0aa99500000000",
      "00000001eaffa7aaffe801000000", "0000003eff8f050592ff3b000000", "0000008146000000004b7d000000",
      "0000000800000000000008000000"]

#guard small_shapes

/-- spec 065 FR2: a rectangle that is three pixels wide or more, which is drawn without walking along its edges, and a thinner
one. -/
def rectangles : Bool :=
  rows 9 6 .nonzero (polygon [(1.25, 1.5), (7.4, 1.5), (7.4, 4.75), (1.25, 4.75)]) ==
    ["000000000000000000", "005f7f7f7f7f7f3300", "00bfffffffffff6600", "00bfffffffffff6600", "008fbfbfbfbfbf4c00",
      "000000000000000000"] &&
  rows 6 5 .nonzero (polygon [(1.25, 0.5), (2.75, 0.5), (2.75, 4.25), (1.25, 4.25)]) ==
    ["006060000000", "00bfbf000000", "00bfbf000000", "00bfbf000000", "003030000000"]

#guard rectangles

/-- spec 065 FR2: curves: a convex shape of two quadratic ones, and a cubic one that crosses itself. -/
def curves : Bool :=
  rows 12 10 .nonzero [.move ⟨1, 5⟩, .quad ⟨6, -3⟩ ⟨11, 5⟩, .quad ⟨6, 13⟩ ⟨1, 5⟩] ==
    ["000000000000000000000000", "0000001396e7e79613000000", "000020dfffffffffdf200000", "0020dfffffffffffffdf2000",
      "00a8ffffffffffffffffa800", "00a8ffffffffffffffffa800", "0011dcffffffffffffdc1100", "000020dfffffffffdf200000",
      "0000001396e7e79613000000", "000000000000000000000000"] &&
  rows 12 10 .nonzero [.move ⟨1, 9⟩, .cubic ⟨16, 1⟩ ⟨-4, 1⟩ ⟨11, 9⟩] ==
    ["000000000000000000000000", "000000000000000000000000", "000000000000000000000000", "0000000000b6c20000000000",
      "0000000000b2a90000000000", "00000000004b390000000000", "000000003dede53000000000", "00000f90fefffffb83080000",
      "0055e9ffffffffffffe24700", "000000000000000000000000"]

#guard curves

/-- spec 065 FR2: a path that leaves the area on all sides, whose curve is cut at them. -/
def clipped_shapes : Bool :=
  rows 12 8 .evenodd [.move ⟨-3, -2⟩, .cubic ⟨20, 3⟩ ⟨-8, 6⟩ ⟨14, 11⟩, .line ⟨6, -4⟩, .close] ==
    ["000000004fdcffff65000000", "000000000005bcffe5080000", "00000000000056ffff760000", "00000000000098ffffee0f00",
      "000000000033fdffffff8600", "0000000000c9fffffffff818", "0000000004ffffffffffff96", "0000000000acfffffffffffb"]

#guard clipped_shapes

/-- spec 065 FR2: shapes that are wider than 32 pixels, which are drawn row by row: a convex one and any. -/
def wide_shapes : Bool :=
  rows 40 4 .nonzero (polygon [(1, 0.25), (39.5, 1.5), (20, 3.8)]) ==
    ["00103b62889a92898179716860584f473f362e261d150d0000000000000000000000000000000000",
      "0000000000114371a2d1fffffffffffffffffffffffffffffff5ede4dcd4ccc3bbb3aa99744d2800",
      "00000000000000000000052e5d8dbcebfffffffffffffffffffffce2c4a7896c4e31130000000000",
      "000000000000000000000000000000001a4a79a8b19376583b1d0000000000000000000000000000"] &&
  rows 40 4 .evenodd (polygon [(1, 0.25), (39.5, 3.5), (38, 0.5), (2, 3.8)] ++ polygon [(10, 1), (14, 1), (14, 3)]) ==
    ["00a1a087755f4a341e0000000000000000000000000000000000000000000000001930475e750f00",
      "00a3ffffffffffffffffff9e45788080725c44311b001a314560778ea5bbd3eaffffffffffff7c00",
      "005affffffffffffffffffe58e20b885715a412c150011273b52687c93a8bdd4e9ffffffffffee0d",
      "0013b59e847059402a13000000000000000000000000000000000000000000000000142a3e556b2d"]

#guard wide_shapes

/-- spec 065 FR2, FR13: a clip beyond 32,767 pixels is cut to those from 0 up to there, for a row has 16 bits for a place in it.
A shape in that part stays the same, and nothing is drawn of another one. -/
def wide_clips : Bool :=
  let alphas (steps : List Verb) (clip : IRect) : Option ByteArray :=
    ((Path.ofSteps steps).fill clip).toOption.map (Device.argb32.coverage ⟨-100, -100, 100, 100⟩)
  let inside := alphas (polygon [(1.25, 0.5), (90.5, 0.5), (50, 37.75)])
  let outside := alphas (polygon [(-90, -90.5), (-10, -80), (-50, -20.25)])
  let nothing := some ⟨.replicate 40000 0⟩
  inside ⟨-100, -100, 100, 100⟩ != nothing && outside ⟨-100, -100, 32767, 100⟩ == outside ⟨-100, -100, 100, 100⟩ &&
    outside ⟨-100, -100, 32767, 100⟩ != nothing && outside ⟨-100, -100, 32768, 100⟩ == nothing &&
    [32767, 32768, 40000].all fun width => inside ⟨-100, -100, width, 100⟩ == inside ⟨-100, -100, 100, 100⟩

#guard wide_clips

/-- spec 065 FR2: a pixel is in or out without antialiasing: a path with both fill rules, curves, one that is cut at all sides, and
convex shapes. -/
def aliased_shapes : Bool :=
  let star := polygon [(7, 0.5), (10.75, 12.25), (0.875, 5), (13.125, 5), (3.25, 12.25)]
  picture 14 13 .nonzero star ==
    ["..............", "..............", "......##......", "......##......", "......##......", "..##########..", "...########...",
      "....######....", "....######....", "....######....", "....##..##....", "...#......#...", ".............."] &&
  picture 14 13 .evenodd star ==
    ["..............", "..............", "......##......", "......##......", "......##......", "..###....###..", "...##....##...",
      "....#....#....", "....##..##....", "....######....", "....##..##....", "...#......#...", ".............."] &&
  picture 12 10 .nonzero [.move ⟨1, 5⟩, .quad ⟨6, -3⟩ ⟨11, 5⟩, .quad ⟨6, 13⟩ ⟨1, 5⟩] ==
    ["............", "....####....", "...######...", "..########..", ".##########.", ".##########.", "..########..", "...######...",
      "....####....", "............"] &&
  picture 12 10 .nonzero [.move ⟨1, 9⟩, .cubic ⟨16, 1⟩ ⟨-4, 1⟩ ⟨11, 9⟩] ==
    ["............", "............", "............", ".....##.....", ".....##.....", "............", ".....##.....", "....####....",
      "..########..", "............"] &&
  picture 12 8 .evenodd [.move ⟨-3, -2⟩, .cubic ⟨20, 3⟩ ⟨-8, 6⟩ ⟨14, 11⟩, .line ⟨6, -4⟩, .close] ==
    [".....###....", "......###...", ".......##...", "......####..", "......#####.", ".....######.", ".....#######", ".....#######"] &&
  picture 12 7 .nonzero (polygon [(1.5, 1.5), (9.25, 1.5), (9.25, 5.5), (1.5, 5.5)]) ==
    ["............", "............", "..#######...", "..#######...", "..#######...", "..#######...", "............"] &&
  picture 12 7 .nonzero (polygon [(1.25, 1.5), (10.75, 2.25), (3.5, 6.75)]) ==
    ["............", "............", "..########..", "..#######...", "...####.....", "...###......", "...#........"]

#guard aliased_shapes

/-- √½, the weight of a quarter of a circle. -/
def quarter : Float32 := 0.707106781

/-- spec 065 FR1: whole shapes in both directions and from other points than the first: the steps that `SkPathRawShapes.cpp` puts
together. Radii that are too large make an oval, and a shape that is alone is known to be convex. -/
def whole_shapes : Bool :=
  let r : FRect := ⟨1, 2, 9, 6⟩
  let b : PathBuilder := {}
  let isMadeOf (b : PathBuilder) (steps : List Verb) : Bool := b.verbs.toList == steps && b.convexity == some true
  let s := RoundRect.of ⟨0, 0, 10, 8⟩ ⟨1, 2⟩ ⟨2, 1⟩ ⟨3, 2⟩ ⟨1, 1⟩
  isMadeOf (b.addRect r) [.move ⟨1, 2⟩, .line ⟨9, 2⟩, .line ⟨9, 6⟩, .line ⟨1, 6⟩, .close] &&
  isMadeOf (b.addRect r false 2) [.move ⟨9, 6⟩, .line ⟨9, 2⟩, .line ⟨1, 2⟩, .line ⟨1, 6⟩, .close] &&
  isMadeOf (b.addOval r) [.move ⟨9, 4⟩, .conic ⟨9, 6⟩ ⟨5, 6⟩ quarter, .conic ⟨1, 6⟩ ⟨1, 4⟩ quarter, .conic ⟨1, 2⟩ ⟨5, 2⟩ quarter,
    .conic ⟨9, 2⟩ ⟨9, 4⟩ quarter, .close] &&
  isMadeOf (b.addOval r false 0) [.move ⟨5, 2⟩, .conic ⟨1, 2⟩ ⟨1, 4⟩ quarter, .conic ⟨1, 6⟩ ⟨5, 6⟩ quarter,
    .conic ⟨9, 6⟩ ⟨9, 4⟩ quarter, .conic ⟨9, 2⟩ ⟨5, 2⟩ quarter, .close] &&
  isMadeOf (b.addRoundRect s) [.move ⟨1, 0⟩, .line ⟨8, 0⟩, .conic ⟨10, 0⟩ ⟨10, 1⟩ quarter, .line ⟨10, 6⟩, .conic ⟨10, 8⟩ ⟨7, 8⟩ quarter,
    .line ⟨1, 8⟩, .conic ⟨0, 8⟩ ⟨0, 7⟩ quarter, .line ⟨0, 2⟩, .conic ⟨0, 0⟩ ⟨1, 0⟩ quarter, .close] &&
  isMadeOf (b.addRoundRect s false) [.move ⟨1, 0⟩, .conic ⟨0, 0⟩ ⟨0, 2⟩ quarter, .line ⟨0, 7⟩, .conic ⟨0, 8⟩ ⟨1, 8⟩ quarter, .line ⟨7, 8⟩,
    .conic ⟨10, 8⟩ ⟨10, 6⟩ quarter, .line ⟨10, 1⟩, .conic ⟨10, 0⟩ ⟨8, 0⟩ quarter, .close] &&
  (b.addRoundRect (.of r ⟨8, 4⟩ ⟨8, 4⟩ ⟨8, 4⟩ ⟨8, 4⟩)).verbs == (b.addOval r true 0).verbs &&
  (b.addRoundRect (.of r ⟨8, 0⟩ ⟨0, 4⟩ ⟨-1, 4⟩ ⟨0, 0⟩)).verbs == (b.addRect r).verbs &&
  ((b.lineTo ⟨1, 1⟩).addRect r).convexity == none && ((b.addRect r).lineTo ⟨3, 3⟩).convexity == none

#guard whole_shapes

/-- spec 065 FR1: arcs by quarters, whose points are exact, in both directions; and what a conic becomes by its weight. -/
def arcs_and_conics : Bool :=
  let arc (start sweep : Float32) : List Verb := (({} : PathBuilder).arcTo ⟨0, 0, 8, 4⟩ start sweep true).verbs.toList
  let conic (w : Float32) : List Verb := (({} : PathBuilder).conicTo ⟨1, 2⟩ ⟨3, 4⟩ w).verbs.toList.tail
  arc 0 90 == [.move ⟨8, 2⟩, .conic ⟨8, 4⟩ ⟨4, 4⟩ quarter] && arc 0 (-90) == [.move ⟨8, 2⟩, .conic ⟨8, 0⟩ ⟨4, 0⟩ quarter] &&
  arc 90 180 == [.move ⟨4, 4⟩, .conic ⟨0, 4⟩ ⟨0, 2⟩ quarter, .conic ⟨0, 0⟩ ⟨4, 0⟩ quarter] && arc 360 0 == [.move ⟨8, 2⟩] &&
  (Path.ofArc ⟨0, 0, 8, 4⟩ 7 (-400)).map (·.verbs) == some (({} : PathBuilder).addOval ⟨0, 0, 8, 4⟩).verbs.toList &&
  (Path.ofArc ⟨0, 0, 8, 0⟩ 0 90).isNone && (Path.ofArc ⟨0, 0, 8, 4⟩ 7 0).isNone &&
  conic 0 == [.line ⟨3, 4⟩] && conic (-1) == [.line ⟨3, 4⟩] && conic 1 == [.quad ⟨1, 2⟩ ⟨3, 4⟩] &&
  conic 0.5 == [.conic ⟨1, 2⟩ ⟨3, 4⟩ 0.5] && conic (1 / 0) == [.line ⟨1, 2⟩, .line ⟨3, 4⟩]

#guard arcs_and_conics

/-- spec 065 FR1: matrices: which of two comes first, what they do to a point and a rectangle, and that a path whose sides are
straight up and down is still known to be convex after one that keeps them so. -/
def matrices : Bool :=
  let (scale, turn) := (Matrix.scale 2 3, Matrix.turn 1 0)
  let path := (({} : PathBuilder).addRect ⟨1, 2, 9, 6⟩).path
  (scale.concat turn).map ⟨5, 7⟩ == ⟨-14, 15⟩ && (turn.concat scale).map ⟨5, 7⟩ == ⟨-21, 10⟩ &&
  ((scale.thenShift 1 2).concat (.shift 10 20)).map ⟨5, 7⟩ == ⟨31, 83⟩ && turn.keepsRectangles && scale.keepsRectangles &&
  !(Matrix.turn 0.6 0.8).keepsRectangles && !(Matrix.scale 0 1).keepsRectangles &&
  (Matrix.scale (-1) 2).mapRect ⟨1, 2, 9, 6⟩ == ⟨-9, 4, -1, 12⟩ && turn.mapRect ⟨1, 2, 9, 6⟩ == ⟨-6, 1, -2, 9⟩ &&
  (path.transform (.scale 2 2)).convexity == some true && (path.transform (.turn 0.6 0.8)).convexity == none

#guard matrices

/-- spec 065 FR2: a rounded rectangle after a quarter turn, which rounding leaves with a corner that turns the wrong way. Skia no
longer takes it as convex when it draws it. The pixels are those of a box with these corners in Chromium, turned by a matrix. -/
def turned_shapes : Bool :=
  let corner (x y : UInt32) : FPoint := ⟨.ofBits x, .ofBits y⟩
  let shape := RoundRect.of ⟨2, 2, 11, 12⟩ (corner 0x3FC13456 0x4047E993) (corner 0x3F1C6622 0x3FC967B9)
    (corner 0x40768CB3 0x3FFA79AB) (corner 0x40A4B9A7 0x40890C5E)
  let path := (({} : PathBuilder).addRoundRect shape).path.transform { sx := 0, kx := -1, tx := 14, ky := 1, sy := 0 }
  let pixels (path : Path) : List String := digits 14 14 (path.fill ⟨0, 0, 14, 14⟩)
  !path.isConvex && pixels path != pixels { path with convexity := some true } &&
  pixels path ==
    ["0000000000000000000000000000", "0000000000000000000000000000", "0000000061c4fdffffdea8560000", "000000a6fffffffffffffff70000",
      "00004affffffffffffffffff0000", "0000b9ffffffffffffffffff0000", "0000e5ffffffffffffffffff0000", "0000faffffffffffffffffff0000",
      "0000ecffffffffffffffffff0000", "0000bdffffffffffffffffff0000", "00003ddeffffffffffffffe50000", "0000000000000000000000000000",
      "0000000000000000000000000000", "0000000000000000000000000000"]

#guard turned_shapes

/-- spec 065 FR2: what cannot be seen on a bitmap is not drawn, and neither is what has no width. One pixel more is looked at. -/
def rejected_shapes : Bool :=
  quickReject {} ⟨11, 0, 20, 5⟩ 10 10 && !quickReject {} ⟨10.5, 0, 20, 5⟩ 10 10 && quickReject {} ⟨5, 0, 5, 5⟩ 10 10 &&
  quickReject (.shift 0 (-20)) ⟨2, 0, 5, 19⟩ 10 10 && !quickReject (.shift 0 (-20)) ⟨2, 0, 5, 19.5⟩ 10 10 &&
  quickReject (.scale 1e38 1) ⟨0, 0, 9, 5⟩ 10 10 && !quickReject (.turn 1 0) ⟨2, -5, 5, 0⟩ 10 10

#guard rejected_shapes

/-- spec 065 FR2: a bitmap beyond 8191 pixels is drawn in tiles, as many as the shape needs, and a tile counts from its corner. -/
theorem large_bitmaps_are_tiled :
    tiles ⟨0, 0, 8191, 8191⟩ ⟨-5, 3, 9000, 4⟩ = [(⟨0, 0, 8191, 8191⟩, 0, 0)] ∧
    tiles ⟨0, 0, 9000, 9⟩ ⟨100, 2, 8000, 20⟩ = [(⟨0, 0, 9000, 9⟩, 0, 0)] ∧
    tiles ⟨0, 0, 9000, 9⟩ ⟨100, 2, 8900, 20⟩ = [(⟨100, 2, 8291, 9⟩, 100, 2), (⟨8291, 2, 9000, 9⟩, 8291, 2)] ∧
    tiles ⟨0, 0, 9000, 9⟩ ⟨100, 9, 8900, 20⟩ = [] := by
  decide +kernel

/-- spec 065 FR2: Skia's order of equal edges, when there are more than 32: here 40 of three kinds, in turn. -/
def equal_edges_in_skias_order : Bool :=
  (Sorting.quick (fun a b => a % 3 < b % 3) (Array.range 40)).toList ==
    [0, 3, 6, 9, 12, 15, 18, 39, 21, 24, 27, 30, 33, 36, 19, 16, 7, 22, 1, 25, 10, 28, 31, 4, 34, 13, 37, 5, 17, 2, 20, 8, 23, 26, 29, 11, 32, 35, 38, 14]

#guard equal_edges_in_skias_order

/-- spec 065 FR12: the conversions between the two sizes of floating point are those of the machine: at zero, at the smallest and
the largest numbers, at ties, and at what is no number. -/
def conversions : Bool :=
  [0, 0x80000000, 1, 0x7FFFFF, 0x800000, 0x3F800000, 0xBF800001, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000].all
    (fun bits => (widen (.ofBits bits)).toBits == (Float32.ofBits bits).toFloat.toBits) &&
  [0, 0x8000000000000000, 1, 0x3FF0000010000000, 0x3FF0000010000001, 0x3FF0000030000000, 0x47EFFFFFEFFFFFFF, 0x47EFFFFFF0000000,
    0x36A0000000000000, 0x36A0000000000001, 0x380FFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000].all
    (fun bits => (narrow (.ofBits bits)).toBits == (Float.ofBits bits).toFloat32.toBits)

#guard conversions

/-- spec 065 FR13: rounding a number to 32 bits ends at the largest ones that binary32 has, and NaN counts as large. -/
def roundings : Bool :=
  let ends : List Float32 := [1.5, -1.5, 3e9, -3e9, 1 / 0, -1 / 0, 0 / 0]
  ends.map floor2int == [1, -2, 2147483520, -2147483520, 2147483520, -2147483520, 2147483520] &&
    ends.map ceil2int == [2, -1, 2147483520, -2147483520, 2147483520, -2147483520, 2147483520]

#guard roundings

/-- spec 065 FR2: some of the table of `quick_inverse`. -/
theorem inverses :
    [0, 1, 3, 512, 1008, 1023, 1024, -3].map quickInverse = [0, 4194304, 1398101, 8192, 4161, 4100, 4096, -1398101] := by
  decide +kernel

/-- spec 065 FR13: a path with a number that is not finite draws nothing, and neither does one that reaches further than Skia
computes. -/
def answers_for_every_path : Bool :=
  let area : IRect := ⟨0, 0, 10000, 4⟩
  let blits (p : Path) : Option Nat := (p.fill area).toOption.map (·.size)
  blits (.ofSteps (polygon [(0, 0), (4, 0), (0.0 / 0.0, 4)])) == some 0 &&
  blits (.ofSteps []) == some 0 && blits (.ofSteps [.move ⟨1, 1⟩, .close]) == some 0 &&
  -- just not too big to be drawn, and too big
  blits (.ofSteps (polygon [(1, 1), (8e37, 1), (1, 15)])) != some 0 && blits (.ofSteps (polygon [(1, 1), (1e38, 1), (1, 15)])) == some 0

#guard answers_for_every_path

/-- spec 065 FR1, FR12: the direction of curves at their ends and in their middle, also where the control point is on an end, and the
parts of a cubic curve between one to four places, of which the last one can be its end. The numbers are those of `SkGeometry.cpp`. -/
def directions_and_cuts : Bool :=
  let ends (p₁ : FPoint) : List FPoint :=
    let q : Quad := ⟨⟨1, 2⟩, p₁, ⟨5, 8⟩⟩
    let c : Conic := ⟨⟨1, 2⟩, p₁, ⟨5, 8⟩, 0.5⟩
    [0, 0.5, 1].flatMap fun t => [q.tangentAt t, c.tangentAt t]
  let points (places : List Float32) : List FPoint :=
    ((⟨⟨0, 0⟩, ⟨9, 6⟩, ⟨-3, 6⟩, ⟨6, 0⟩⟩ : Cubic).between places).flatMap fun c => [c.p₁, c.p₂, c.p₃]
  let (one, two) : List FPoint × List FPoint :=
    ([⟨1.125, 0.75⟩, ⟨1.921875, 1.40625⟩, ⟨2.47265625, 1.96875⟩], [⟨3.0234375, 2.53125⟩, ⟨3.328125, 3⟩, ⟨3.46875, 3.375⟩])
  let (three, half) : List FPoint × List FPoint := ([⟨3.75, 4.125⟩, ⟨3.375, 4.5⟩, ⟨3, 4.5⟩], [⟨2.25, 4.5⟩, ⟨1.5, 3⟩, ⟨6, 0⟩])
  ends ⟨1, 2⟩ == [⟨4, 6⟩, ⟨4, 6⟩, ⟨4, 6⟩, ⟨1.5, 2.25⟩, ⟨8, 12⟩, ⟨2, 3⟩] &&
  ends ⟨5, 8⟩ == [⟨8, 12⟩, ⟨2, 3⟩, ⟨4, 6⟩, ⟨1.5, 2.25⟩, ⟨4, 6⟩, ⟨4, 6⟩] &&
  ends ⟨4, 9⟩ == [⟨6, 14⟩, ⟨1.5, 3.5⟩, ⟨4, 6⟩, ⟨1.5, 2.25⟩, ⟨2, -2⟩, ⟨0.5, -0.5⟩] &&
  (points [0.125]).take 3 == one && (points [0.125, 0.25]).take 6 == one ++ two &&
  points [0.125, 0.25, 0.5] == one ++ two ++ three ++ half &&
  points [0.125, 0.25, 0.5, 0.75] ==
    one ++ two ++ three ++ [⟨2.625, 4.5⟩, ⟨2.25, 4.125⟩, ⟨2.53125, 3.375⟩, ⟨2.8125, 2.625⟩, ⟨3.75, 1.5⟩, ⟨6, 0⟩] &&
  points [0.25, 0.5, 1] == [⟨2.25, 1.5⟩, ⟨3.1875, 2.625⟩, ⟨3.46875, 3.375⟩] ++ three ++ half ++ .replicate 3 ⟨6, 0⟩ &&
  points [0.5, 1] == [⟨4.5, 3⟩, ⟨3.75, 4.5⟩, ⟨3, 4.5⟩] ++ half ++ .replicate 3 ⟨6, 0⟩

#guard directions_and_cuts

/-- spec 065 FR9: the last point of a closed path is that of the step before it closes. -/
def last_points_change : Bool :=
  let b := ((({} : PathBuilder).moveTo ⟨1, 2⟩).lineTo ⟨3, 4⟩).lineTo ⟨5, 6⟩
  (b.setLast ⟨7, 8⟩).verbs == #[.move ⟨1, 2⟩, .line ⟨3, 4⟩, .line ⟨7, 8⟩] &&
    (b.close.setLast ⟨7, 8⟩).verbs == #[.move ⟨1, 2⟩, .line ⟨3, 4⟩, .line ⟨7, 8⟩, .close]

#guard last_points_change

/-- spec 065 FR9, FR12: what of a line is in a rectangle from (2, 1) to (8, 5), whose edges belong to it for a line along them, by
`SkLineClipper::IntersectLine`: lines inside, across, along each edge, beside it, and past its corners. -/
def lines_that_are_cut : Bool :=
  [
    ((⟨3, 2⟩, ⟨7, 4⟩), some (⟨3, 2⟩, ⟨7, 4⟩)), ((⟨0, 0⟩, ⟨10, 10⟩), some (⟨2, 2⟩, ⟨5, 5⟩)),
    ((⟨10, 10⟩, ⟨0, 0⟩), some (⟨5, 5⟩, ⟨2, 2⟩)), ((⟨0, 3⟩, ⟨10, 3⟩), some (⟨2, 3⟩, ⟨8, 3⟩)),
    ((⟨10, 3⟩, ⟨0, 3⟩), some (⟨8, 3⟩, ⟨2, 3⟩)), ((⟨4, -9⟩, ⟨4, 9⟩), some (⟨4, 1⟩, ⟨4, 5⟩)),
    ((⟨2, 0⟩, ⟨2, 9⟩), some (⟨2, 1⟩, ⟨2, 5⟩)), ((⟨8, 9⟩, ⟨8, 0⟩), some (⟨8, 5⟩, ⟨8, 1⟩)), ((⟨1, 0⟩, ⟨1, 9⟩), none),
    ((⟨9, 0⟩, ⟨9, 9⟩), none), ((⟨0, 5⟩, ⟨9, 5⟩), some (⟨2, 5⟩, ⟨8, 5⟩)), ((⟨0, 1⟩, ⟨9, 1⟩), some (⟨2, 1⟩, ⟨8, 1⟩)),
    ((⟨0, 6⟩, ⟨9, 6⟩), none), ((⟨0, 5⟩, ⟨3, 9⟩), none), ((⟨3, -1⟩, ⟨4, 1⟩), none), ((⟨3, 5⟩, ⟨4, 7⟩), none),
    ((⟨0, 0⟩, ⟨2, 3⟩), none), ((⟨8, 2⟩, ⟨9, 9⟩), none), ((⟨0, 0⟩, ⟨1.5, 9⟩), none), ((⟨9, 0⟩, ⟨8.5, 9⟩), none),
    ((⟨0, 3⟩, ⟨4, 9⟩), none), ((⟨6, 0⟩, ⟨10, 4⟩), some (⟨7, 1⟩, ⟨8, 2⟩)), ((⟨4, 1⟩, ⟨4, 1⟩), some (⟨4, 1⟩, ⟨4, 1⟩)),
    ((⟨1, 1⟩, ⟨1, 1⟩), none), ((⟨2, 5⟩, ⟨2, 9⟩), none), ((⟨0, 4⟩, ⟨4, 0⟩), some (⟨2, 2⟩, ⟨3, 1⟩)),
    ((⟨4, -1⟩, ⟨0, 3⟩), none), ((⟨6, -1⟩, ⟨10, 3⟩), none), ((⟨0, 3⟩, ⟨4, 7⟩), none), ((⟨10, 3⟩, ⟨6, 7⟩), none),
    ((⟨3, 0⟩, ⟨1, 2⟩), none), ((⟨7, 0⟩, ⟨9, 2⟩), none), ((⟨1, 4⟩, ⟨3, 6⟩), none), ((⟨9, 4⟩, ⟨7, 6⟩), none),
    -- so steep that it has one place across for all of the clip
    ((⟨1.75, -1e+08⟩, ⟨2.125, 1e+08⟩), none), ((⟨8.25, -1e+08⟩, ⟨7.875, 1e+08⟩), none)
  ].all fun (((p, q), part) : (FPoint × FPoint) × Option (FPoint × FPoint)) => lineInside ⟨2, 1, 8, 5⟩ p q == part

#guard lines_that_are_cut

/-- spec 065 FR9, FR12: the part of a path between two lengths, by `SkPathMeasure::getSegment`, of one that has a line, a quadratic, a
conic and a cubic curve: parts inside of one of them, over several, with the start and the end of the path, and none. -/
def parts_of_a_path : Bool :=
  let p : Path := .ofSteps [.move ⟨1, 1⟩, .line ⟨4, 1⟩, .quad ⟨7, 1⟩ ⟨7, 4⟩, .conic ⟨7, 7⟩ ⟨4, 7⟩ 0.5, .cubic ⟨1, 7⟩ ⟨1, 7⟩ ⟨1, 4⟩]
  let parts : List ((Float32 × Float32) × List Verb) := [
    ((0, 3), [.move ⟨1, 1⟩, .line ⟨4, 1⟩]),
    ((1, 2), [.move ⟨2, 1⟩, .line ⟨3, 1⟩]),
    ((3, 5), [.move ⟨4, 1⟩, .line ⟨4, 1⟩, .quad ⟨5.26491117, 1⟩ ⟨5.99648905, 1.53333354⟩]),
    ((4, 6), [.move ⟨5.13157797, 1.13333344⟩, .quad ⟨6.12982225, 1.4000001⟩ ⟨6.59473324, 2.20000029⟩]),
    ((5, 9), [
      .move ⟨5.99648905, 1.53333354⟩, .quad ⟨7, 2.26491117⟩ ⟨7, 4⟩, .conic ⟨7, 4.5214982⟩ ⟨6.66752625, 5.12254095⟩ 0.95753926]),
    ((7.6, 10), [
      .move ⟨6.99725723, 3.82133436⟩, .quad ⟨7, 3.90929604⟩ ⟨7, 4⟩, .conic ⟨7, 5.08686543⟩ ⟨5.86993742, 6.12464857⟩ 0.847044528]),
    ((8, 11), [
      .move ⟨6.98836613, 4.19236231⟩, .conic ⟨6.77977943, 5.96412277⟩ ⟨4.84864426, 6.80276155⟩ 0.718385637]),
    ((9, 12), [
      .move ⟨6.66752625, 5.12254095⟩, .conic ⟨5.62898731, 7⟩ ⟨4, 7⟩ 0.728447139,
      .cubic ⟨3.99397254, 7⟩ ⟨3.98795724, 7⟩ ⟨3.98195386, 7⟩]),
    ((12, 15), [
      .move ⟨3.98195386, 7⟩, .cubic ⟨2.23443055, 6.99999285⟩ ⟨1.51101351, 6.99792433⟩ ⟨1.21154273, 6.39363337⟩]),
    ((13, 14), [
      .move ⟨2.86784673, 6.99064445⟩, .cubic ⟨2.47986317, 6.97928619⟩ ⟨2.17247057, 6.95413923⟩ ⟨1.92892849, 6.89846325⟩]),
    ((0, 99), [
      .move ⟨1, 1⟩, .line ⟨4, 1⟩, .quad ⟨7, 1⟩ ⟨7, 4⟩, .conic ⟨7, 7⟩ ⟨4, 7⟩ 0.5, .cubic ⟨1, 7⟩ ⟨1, 7⟩ ⟨1, 4⟩]),
    ((2, 14), [
      .move ⟨3, 1⟩, .line ⟨4, 1⟩, .quad ⟨7, 1⟩ ⟨7, 4⟩, .conic ⟨7, 7⟩ ⟨4, 7⟩ 0.5,
      .cubic ⟨3.02958965, 7⟩ ⟨2.37307811, 7⟩ ⟨1.92892838, 6.89846325⟩]),
    ((-5, 1), [.move ⟨1, 1⟩, .line ⟨2, 1⟩]),
    ((5, 4), []),
    ((14, 99), [.move ⟨1.92892838, 6.89846325⟩, .cubic ⟨1, 6.68610144⟩ ⟨1, 6.02958965⟩ ⟨1, 4⟩])]
  match p.measures 1 with
  | [m] => m.length == 17.3543663 && parts.all fun ((start, stop), steps) => (m.between {} start stop true).path.verbs == steps
  | _ => false

#guard parts_of_a_path

/-- spec 065 FR12: which way a path goes around its area, by `SkPathPriv::ComputeFirstDirection`: `true` for clockwise. Some are so
flat that binary32 has no area for them, and binary64 does, and some have none. -/
def first_directions : Bool :=
  let cases : List (List FPoint × Option Bool) := [
    ([⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 3⟩, ⟨0, 0⟩], some true), ([⟨0, 0⟩, ⟨2, 3⟩, ⟨4, 0⟩, ⟨0, 0⟩], some false),
    ([⟨0, 0⟩, ⟨2, -3⟩, ⟨4, 0⟩, ⟨0, 0⟩], some true), ([⟨1, 1⟩, ⟨8388609, 8388609⟩, ⟨4, 4⟩, ⟨1, 1⟩], none),
    ([⟨0, 0⟩, ⟨16777216, 16777214⟩, ⟨8388609, 8388608⟩, ⟨0, 0⟩], some true),
    ([⟨0, 0⟩, ⟨16777214, 16777216⟩, ⟨8388608, 8388609⟩, ⟨0, 0⟩], some false),
    ([⟨0, 0⟩, ⟨16777213, 16777215⟩, ⟨8388607, 8388608⟩, ⟨0, 0⟩], some false), ([⟨0, 5⟩, ⟨4, 5⟩, ⟨9, 5⟩, ⟨0, 5⟩], some false),
    ([⟨4, 5⟩, ⟨0, 5⟩, ⟨9, 5⟩, ⟨2, 1⟩], some false), ([⟨0, 5⟩, ⟨9, 5⟩, ⟨4, 5⟩, ⟨2, 1⟩], some false)]
  cases.all fun (points, direction) => match points with
    | p :: ps => (Path.ofSteps (.move p :: ps.map .line ++ [.close])).firstDirection == direction
    | [] => false

#guard first_directions

/-- spec 065 FR9, FR12: how many steps Skia makes of the stroke of a curve that is very large: one whose pieces are halved fifteen
times before their directions meet, and one with pieces that are too short to be halved. A small one that is nearly straight has a
line for each side. An outline with as many steps as the limit is made, and one with more is not. -/
def steps_of_large_strokes : Bool :=
  let steps (p a b c : FPoint) (width : Float32) : Option Nat :=
    ((Path.ofSteps [.move p, .cubic a b c]).stroke { width, miterLimit := 10 } 1 { acos := (Libm.acos · .fused) }).toOption.map
      (·.verbs.length)
  steps ⟨209522.296875, -56244.98828125⟩ ⟨-49064.01171875, -72428.6015625⟩ ⟨-64915.28515625, 7568.66455078125⟩
      ⟨-52119.84375, -19070.91796875⟩ 10 == some 107 &&
    steps ⟨2208942, 1774439.125⟩ ⟨7616165, -374057.6875⟩ ⟨4281426.5, 1563579.75⟩ ⟨-1453397, 1387708.375⟩ 1 == some 365 &&
    steps ⟨0, 0⟩ ⟨10, 0.001⟩ ⟨20, 0⟩ ⟨30, 0⟩ 2 == some 6 &&
    [6, 5].map (fun mostSteps => ((Path.ofSteps [.move ⟨0, 0⟩, .cubic ⟨10, 0.001⟩ ⟨20, 0⟩ ⟨30, 0⟩]).stroke
      { width := 2, miterLimit := 10 } 1 { mostSteps }).toOption.isSome) == [true, false]

#guard steps_of_large_strokes

/-- spec 065 FR9, FR13: the outline of a stroke stops at its limit and says so. This curve is ten million pixels large, so that each
of its sides has more than a million parts; one a tenth as large has a few. -/
def outlines_have_a_limit : Bool :=
  let steps (size : Float32) (setup : Setup) : Except Gap Nat :=
    let p : Path := .ofSteps [.move ⟨-0.71 * size, -0.62 * size⟩,
      .cubic ⟨0.33 * size, 0.91 * size⟩ ⟨0.84 * size, -0.12 * size⟩ ⟨-0.44 * size, 0.77 * size⟩]
    (p.stroke { width := 2 } 1 setup).map (·.verbs.length)
  let isRefused (made : Except Gap Nat) : Bool := match made with | .error .tooLongAnOutline => true | _ => false
  -- the steps of both sides count while they are made, also where only one side is kept
  let kept (mostSteps : Nat) : Except Gap Nat :=
    ((Path.ofSteps (polygon [(0, 4), (2, 1), (6, 0), (10, 2), (11, 6), (7, 9), (2, 8)])).stroke
      { width := 2, join := .bevel, isFilled := true } 1 { mostSteps }).map (·.verbs.length)
  isRefused (steps 1e7 { mostSteps := 1000 }) && (steps 1e6 { mostSteps := 1000 }).toOption == some 128 &&
    isRefused (steps 1e6 { mostSteps := 100 }) &&
    [34, 33].map (fun most => (kept most).toOption.isSome) == [true, false]

#guard outlines_have_a_limit

end Raster.Skia.Test

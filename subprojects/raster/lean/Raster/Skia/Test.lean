import Raster.Skia.Device
import Raster.Skia.RoundRect

/-!
# Skia's scan converter, by hand

Shapes with the pixels that Chromium 159.0.8154.112 draws for them on a canvas, at least one for each way in which Skia fills a
path. `cargo xtask differential raster/chromium` compares any others. What no canvas asks of Skia has the pixels of Skia m159 itself,
built with Chromium's settings and compiler.
-/

namespace Raster.Skia.Test

/-- The rows of a bitmap, each pixel written by its alpha. -/
def written (width : Nat) (alphas : ByteArray) (pixel : UInt8 → List Char) : List String :=
  (List.range (alphas.size / width)).map fun j =>
    String.ofList ((alphas.extract (j * width) ((j + 1) * width)).toList.flatMap pixel)

/-- An alpha in two hexadecimal digits. -/
def digits (a : UInt8) : List Char :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  [digit (a.toNat / 16), digit (a.toNat % 16)]

/-- The rows of a bitmap after some pieces are drawn on it. -/
def drawn (width height : Nat) (blits : Except Gap (Array Blit)) (pixel : UInt8 → List Char := digits) : List String :=
  match blits with
  | .error _ => []
  | .ok blits => written width (Device.argb32.coverage ⟨0, 0, width, height⟩ blits) pixel

/-- The pieces that a path is drawn with. -/
def pieces (drawn : Except Gap (Array Coat × Path)) : Except Gap (Array Blit) := drawn.map fun (coats, _) => coats.flatMap (·.blits)

/-- With antialiasing. -/
def rows (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  drawn width height (pieces ((Path.ofSteps steps rule).draw width height))

/-- Without antialiasing: whether each pixel is inside. -/
def picture (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  drawn width height (pieces ((Path.ofSteps steps rule).draw width height false)) fun a =>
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
  let pixels (path : Path) : List String := drawn 14 14 (path.fill ⟨0, 0, 14, 14⟩)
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

/-- What a pen that fills, too, draws for a path. -/
def filledBy (width height : Nat) (pen : Pen) (rule : FillRule) (steps : List Verb) : List String :=
  drawn width height (pieces ((Path.ofSteps steps rule).draw width height (style := .stroke { pen with isFilled := true })))

/-- spec 065 FR9, FR12: what is stroked and filled at once, which Skia does to make a glyph bolder: a path that goes around in
either direction, one with curves, a triangle in both directions, whose middle needs no path of its own, one that is small beside
its pen, a point, and a pen without a width, which leaves the path with its rule. -/
def strokes_that_fill : Bool :=
  let star : List (Float32 × Float32) := [(9, 2.5), (12.75, 14.25), (2.875, 7), (15.125, 7), (5.25, 14.25)]
  filledBy 18 17 { width := 1.5 } .nonzero (polygon star) ==
    ["000000000000000028270000000000000000", "00000000000000007a770000000000000000", "0000000000000000cac90000000000000000",
      "000000000000001bffff1b00000000000000", "000000000000006effff6a00000000000000", "00000000000000c0ffffbe00000000000000",
      "0fa0c0c0c0c0c0fcfffffcc0c0c0c0c0a00f", "000ea9ffffffffffffffffffffffffa80e00", "00000066f8fffffffffffffffff865000000",
      "000000002ad7ffffffffffffd32800000000", "000000000050ffffffffffff4e0000000000", "0000000000a6ffffffffffffa60000000000",
      "0000000006f2ffffcacafffff10500000000", "000000004affff8c04048cffff4800000000", "000000009bec480000000049ef9a00000000",
      "00000001b01700000000000019b001000000", "000000070200000000000000000206000000"] &&
  filledBy 18 17 { width := 1.5, join := .round } .evenodd (polygon (star.take 1 ++ (star.drop 1).reverse)) ==
    ["000000000000000000000000000000000000", "000000000000000018110000000000000000", "0000000000000000c7c40000000000000000",
      "0000000000000019ffff1900000000000000", "000000000000006effff6d00000000000000", "00000000000000c0ffffbf00000000000000",
      "00007ec0c0c0c0fcfffffcc0c0c0c0820000", "00007fffffffffffffffffffffffff7a0000", "00000046ebffffffffffffffffeb46000000",
      "0000000017c3ffffffffffffc31700000000", "000000000059ffffffffffff570000000000", "0000000000aaffffffffffffa90000000000",
      "0000000006f6fffffffffffff60600000000", "000000004dfff96d00006df9ff4b00000000", "0000000056d82e0000000030de6000000000",
      "000000000000000000000000000000000000", "000000000000000000000000000000000000"] &&
  filledBy 14 13 { width := 0 } .evenodd (polygon (star.map fun (x, y) => (x - 2, y - 2))) ==
    ["0000000000000a0a000000000000", "0000000000005151000000000000", "000000000000a3a3000000000000",
      "000000000003f1f1030000000000", "000000000046ffff460000000000", "0175faffff67000067fffffa7501",
      "000033dffe13000013fedf330000", "0000000e7a000000007a0e000000", "000000008e9a08089a8e00000000",
      "00000000dfffaaaaffdf00000000", "00000030ff99080899ff30000000", "0000007450000000005074000000",
      "0000000800000000000008000000"] &&
  filledBy 14 11 { width := 2, cap := .round, join := .bevel } .nonzero [.move ⟨2, 10⟩, .quad ⟨7, -6⟩ ⟨12, 10⟩, .quad ⟨7, 4⟩ ⟨2, 10⟩] ==
    ["0000000000000000000000000000", "000000000077d8d8740000000000", "0000000075ffffffff7100000000",
      "0000003dffffffffffff39000000", "000000ccffffffffffffc8000000", "00005cffffffffffffffff540000",
      "0000cfffffffffffffffffc70000", "0029ffffffffffffffffffff2300", "0086fffff28b2c2e8cf3ffff7f00",
      "04e4ffeb310000000033edffca00", "02d6e42600000000000028901300"] &&
  filledBy 13 15 { width := 3 } .nonzero (polygon [(3, 3), (10, 4), (9, 11)]) ==
    ["00000000000000000000000000", "d4c59d75502a05000000000000", "40fefffffffffedfb8936e3200", "007effffffffffffffffff9600",
      "0001beffffffffffffffff7100", "000013e8ffffffffffffff4c00", "0000003bfdffffffffffff2700", "000000007cfffffffffffc0300",
      "0000000001beffffffffdd0000", "000000000013e8ffffffb80000", "0000000000003bfdffff930000", "000000000000007affff6e0000",
      "0000000000000001beff490000", "000000000000000013e8240000", "0000000000000000003b030000"] &&
  filledBy 13 15 { width := 3 } .nonzero (polygon [(3, 3), (9, 11), (10, 4)]) ==
    ["00000000000000000000000000", "ecc6a079532d07000000000000", "49fffffffffffee0ba946d3300", "0090ffffffffffffffffff9800",
      "0005caffffffffffffffff7000", "000020efffffffffffffff5000", "0000004fffffffffffffff2800", "0000000090fffffffffffc0300",
      "0000000005beffffffffe00000", "000000000017e8ffffffb80000", "00000000000041fdffff900000", "0000000000000080ffff700000",
      "0000000000000002beff480000", "000000000000000017e8200000", "0000000000000000003f030000"] &&
  filledBy 14 12 { width := 8, join := .bevel } .nonzero (polygon [(5, 7), (4.5, 9), (6, 9.5)]) ==
    ["0000000000000000000000000000", "0000000000000000000000000000", "0000000000000000000000000000",
      "0000000000000000000000000000", "0000000000000000000000000000", "0000000000448210000000000000",
      "0000000000a9f609000000000000", "00000a67cdffe05b180000000000", "0066f4ffffffffffc00000000000",
      "004efffffeb28ac67d0000000000", "0004cd821c000000000000000000", "0000000000000000000000000000"] &&
  filledBy 6 6 { width := 0.884, cap := .round } .nonzero [.move ⟨3, 3⟩, .close] ==
    ["000000000000", "000000000000", "00001d1c0000", "000025210000", "000000000000", "000000000000"]

#guard strokes_that_fill

/-- spec 065 FR2, FR12: the mask of a glyph, with a sample for each pixel and with four in a row: a letter with a round hole, in a box
that does not begin at 0, and a shape whose pixels are drawn twice, where the sum of both has a rounding of its own. -/
def masks_of_glyphs : Bool :=
  let mask (steps : List Verb) (bounds : IRect) (samples : Nat) : List String :=
    match (Path.ofSteps steps).glyph bounds samples with
    | .ok alphas => written (bounds.width.toNat * samples) alphas digits
    | .error _ => []
  let letter : List Verb :=
    polygon [(-1.5, 9.25), (2.25, 1), (3.75, 1), (7.5, 9.25), (6, 9.25), (5, 6.75), (1, 6.75), (0, 9.25)] ++
      [.move ⟨1.5, 5.5⟩, .quad ⟨3, 7⟩ ⟨4.5, 5.5⟩, .line ⟨3, 2⟩, .close]
  mask letter ⟨-2, 1, 8, 10⟩ 1 ==
    ["00000009eeee09000000", "0000006dc8c96e000000", "000002e45a5be4020000", "000057e80404e8570000", "0000ceb80505b8ce0000",
      "003efcc0a8a8c0fc3e00", "00b4b300000000b3b400", "27fe4c000000004cfe27", "1c40030000000003401c"] &&
  mask letter ⟨-2, 1, 8, 10⟩ 4 ==
    ["0000000000000000000000000000002cbbffffffffffffbb2c000000000000000000000000000000",
      "000000000000000000000000001a9fffffffdd4848ddfffffd9f1a00000000000000000000000000",
      "00000000000000000000000d86f6fffff2750500000575f2fffff6860d0000000000000000000000",
      "000000000000000000046cebfffffea01600000000000016a0feffffeb6c04000000000000000000",
      "000000000000000055ddffffffffa141140000000000001441a1ffffffffdd550000000000000000",
      "00000000000038c7fffffff3c0c0c0c0c0b6a18888a1b6c0c0c0c0c0f3ffffffc738000000000000",
      "0000000023acffffffffb41c000000000000000000000000000000001cb4ffffffffac2300000000",
      "00001393faffffffe350000000000000000000000000000000000000000050e3fffffffa93130000",
      "00003140404040400c000000000000000000000000000000000000000000000c4040404040310000"] &&
  mask (polygon [(1.5, 2.75), (9, 0.25), (0.25, 2.75), (5, 0.25)]) ⟨0, 0, 9, 3⟩ 4 ==
    ["000000000000000000000000000000292c1f1100000000000000131b1815120f0a090000",
      "000000000000011a3c5e7266666864483c3836332f2c2a26231e0a000000000000000000",
      "0000192836465c7086734f4936210b000000000000000000000000000000000000000000"]

#guard masks_of_glyphs

/-- What is drawn for something on a small canvas. -/
def onCanvas (width height : Nat) (draw : Nat → Nat → Except Gap (Array Coat)) : List String :=
  match draw width height with
  | .ok coats => written width (alphas width height coats) digits
  | .error _ => []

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

/-- spec 065 FR9, FR12: where Skia's strokes turn on a small thing: a line outside, of which only a corner of its square end is
seen; lengths of dashes that are not whole; dashes that end exactly where a rectangle does, which leave its corner alone; dashes
that begin two rounds before; an upright line with dashes; frames that are 32,763 pixels wide or high; a hole that leaves 1/256 of a
row; and a circle whose pen reaches its center. -/
def edges_of_strokes : Bool :=
  let line (p q : FPoint) (width : Float32) (dashes : List Float32) (phase : Float32) (w h : Nat) : List String :=
    onCanvas w h fun w h => drawLineOnCanvas p q w h { width, miterLimit := 10 } (Dashes.of dashes phase)
  let frame (r : FRect) (dashes : List Float32) (w h : Nat) : List String :=
    onCanvas w h fun w h => r.drawOnCanvas w h (style := .stroke { width := 2, miterLimit := 10 } (Dashes.of dashes 0))
  let along (steps : List Verb) (pen : Pen) (w h : Nat) : List String :=
    drawn w h (pieces ((Path.ofSteps steps).drawOnCanvas w h (style := .stroke { pen with miterLimit := 10 })))
  let q : Float32 := 0.707106781
  along [.move ⟨-15, -8⟩, .line ⟨-5, 2⟩] { width := 8, cap := .square, join := .round } 4 5 ==
    ["00000000", "3b000000", "58000000", "00000000", "00000000"] &&
  line ⟨1, 0⟩ ⟨1, 10⟩ 1 [2.25, 2.25] 0 3 10 ==
    ["7f8000", "7f8000", "1f2000", "000000", "3f4000", "7f8000", "5f6000", "000000", "000000", "7f8000"] &&
  frame ⟨2, 2, 6, 4⟩ [3, 9] 8 6 ==
    ["0000000000000000", "0000ffffff000000", "0000ffffff000000", "0000000000000000", "0000000000000000", "0000000000000000"] &&
  line ⟨0, 1.5⟩ ⟨12, 1.5⟩ 1 [2, 3] (-10) 12 3 ==
    ["000000000000000000000000", "ffff000000ffff000000ffff", "000000000000000000000000"] &&
  line ⟨1, 1.5⟩ ⟨11, 1.5⟩ 0 [2, 2] 0 12 3 == ["000000000000000000000000", "00ffff0000ffff0000ffff00", "000000000000000000000000"] &&
  -- an upright line that goes over the lower edge, beside which nothing is cut off
  line ⟨0.25, 4.75⟩ ⟨0.25, 5.75⟩ 0.5 [1, 1] 0 2 6 == ["0000", "0000", "0000", "0000", "2000", "6000"] &&
  -- a phase that is as long as all dashes together is none: it and the length of this rectangle have no sum in binary32
  drawn 4 5 (pieces ((Path.ofSteps [.move ⟨1, 2⟩, .line ⟨2.00000024, 2⟩, .line ⟨2.00000024, 3⟩, .line ⟨1, 3⟩, .close]).drawOnCanvas 4 5
    (style := .stroke { width := 1, miterLimit := 10, cap := .square, join := .bevel } (Dashes.of [3, 1] 4)))) ==
    ["00000000", "6eb60000", "adf18000", "40800000", "00000000"] &&
  -- a line without length, which has the ends of its pen
  ([.butt, .round, .square] : List Cap).map (fun cap => onCanvas 6 5 fun w h =>
      drawLineOnCanvas ⟨3, 3⟩ ⟨3, 3⟩ w h { width := 2, miterLimit := 10, cap } (Dashes.of [3, 1] 0)) ==
    [["000000000000", "000000000000", "000000000000", "000000000000", "000000000000"],
      ["000000000000", "000000000000", "0000bfbf0000", "0000bfbf0000", "000000000000"],
      ["000000000000", "000000000000", "0000ffff0000", "0000ffff0000", "000000000000"]] &&
  -- their other ends are 1.5 pixels before the last place that a rectangle of its own can have
  frame ⟨1.25, 1.25, 32764.5, 4.5⟩ [] 8 7 ==
    ["90c0c0c0c0c0c0c0", "c0ffffffffffffff", "c0ff704040404040", "c0ff9f7f7f7f7f7f", "c0ffffffffffffff", "6080808080808080",
      "0000000000000000"] &&
  frame ⟨1.25, 1.25, 4.5, 32764.5⟩ [] 7 8 ==
    ["90c0c0c0c06000", "c0ffffffff8000", "c0ff709fff8000", "c0ff407fff8000", "c0ff407fff8000", "c0ff407fff8000",
      "c0ff407fff8000", "c0ff407fff8000"] &&
  frame ⟨2, 1.00390625, 8, 4⟩ [] 10 6 ==
    ["00ffffffffffffffff00", "00ffffffffffffffff00", "00ffff01010101ffff00", "00ffffffffffffffff00", "00ffffffffffffffff00",
      "00000000000000000000"] &&
  along [.move ⟨7, 5⟩, .conic ⟨7, 7⟩ ⟨5, 7⟩ q, .conic ⟨3, 7⟩ ⟨3, 5⟩ q, .conic ⟨3, 3⟩ ⟨5, 3⟩ q, .conic ⟨7, 3⟩ ⟨7, 5⟩ q, .close]
      { width := 4, cap := .round } 10 10 ==
    ["00000000000000000000", "00004fc5f0f0c54b0000", "004cffffffffffff4a00", "00c5ffffffffffffc500", "00ecffffffffffffec00",
      "00edffffffffffffed00", "00c4ffffffffffffc400", "004cffffffffffff4900", "00004cc6f1eec44a0000", "00000000000000000000"]

#guard edges_of_strokes

/-- spec 065 FR9, FR12: lines without a width, which Skia draws a pixel wide and without an outline, each with antialiasing and
without: flat and steep ones, some that go over every edge of the bitmap or stay outside, a curve of each kind, inside, over the edges
and with its start outside, square and round ends, also of what has no length, a closed path, and the edges of rectangles. -/
def hairlines : Bool :=
  let empty : List String := List.replicate 6 "0000000000000000"
  let hair (steps : List Verb) (smooth crisp : List String) (cap : Cap := .butt) : Bool :=
    let get (isAntialiased : Bool) : List String :=
      drawn 8 6 (pieces ((Path.ofSteps steps).drawOnCanvas 8 6 isAntialiased (style := .stroke { width := 0, miterLimit := 10, cap })))
    get true == smooth && get false == crisp
  let frame (r : FRect) (smooth crisp : List String) : Bool :=
    let get (isAntialiased : Bool) : List String :=
      onCanvas 8 6 fun w h => r.drawOnCanvas w h isAntialiased (style := .stroke { width := 0, miterLimit := 10 })
    get true == smooth && get false == crisp
  hair [.move ⟨1.25, 0.5⟩, .line ⟨2.75, 4.5⟩, .move ⟨0.5, 3.25⟩, .line ⟨7.5, 1.75⟩]
      ["1f60000000000000", "00df20001b52895f", "1fbad6e4e4ad7620", "6097ea1b00000000", "00005f2000000000", "0000000000000000"]
      ["0000000000000000", "00ff0000000000ff", "00ff00ffffffff00", "00ffff0000000000", "0000ff0000000000", "0000000000000000"] &&
  hair [.move ⟨-3, 2.5⟩, .line ⟨11, 3.5⟩, .move ⟨3.5, -4⟩, .line ⟨4.5, 9⟩]
      ["000000a956000000", "000000956a000000", "c0ae9cc5ba665442", "3f5163b0cc99abbd", "00000059a6000000", "00000045ba000000"]
      ["000000ff00000000", "000000ff00000000", "ffffffff00000000", "00000000ffffffff", "00000000ff000000", "00000000ff000000"] &&
  hair [.move ⟨-3, -2⟩, .line ⟨-1, 9⟩, .move ⟨9.5, 0⟩, .line ⟨12, 6⟩] empty empty &&
  hair [.move ⟨1, 5⟩, .quad ⟨4, -3⟩ ⟨7, 5⟩]
      ["0000002a2a000000", "00003fd5d5400000", "003fd00000ce4000", "00bf4000003fc000", "3fc000000000bf40", "0000000000000000"]
      ["0000000000000000", "00000000ffff0000", "0000ffff00ff0000", "00ff00000000ff00", "00ff00000000ff00", "0000000000000000"] &&
  hair [.move ⟨-2, 1⟩, .cubic ⟨12, -3⟩ ⟨-4, 9⟩ ⟨10, 4⟩]
      ["b49b8bad2f000000", "000000409d000000", "0000006480000000", "0000009b51000000", "0000009d72456999", "0000000086937844"]
      ["ffffffff00000000", "00000000ff000000", "00000000ff000000", "000000ff00000000", "000000ff000000ff", "00000000ffffff00"] &&
  hair [.move ⟨1, 5⟩, .conic ⟨1, 1⟩ ⟨7, 1⟩ 0.7071]
      ["0000000024517000", "00001faeb1ae8f00", "000fbc5100000000", "0ac0000000000000", "5ba4000000000000", "0000000000000000"]
      ["0000000000000000", "000000ffffffff00", "0000ff0000000000", "00ff000000000000", "00ff000000000000", "0000000000000000"] &&
  hair [.move ⟨2.5, 2⟩, .line ⟨5.5, 2⟩, .move ⟨1, 3.5⟩, .line ⟨2, 4.5⟩]
      ["0000000000000000", "00007f7f7f7f0000", "0000808080800000", "6d6e000000000000", "006b6c0000000000", "0000000000000000"]
      ["0000000000000000", "0000000000000000", "0000ffffffff0000", "00ff000000000000", "0000ff0000000000", "0000000000000000"] (.square) &&
  hair [.move ⟨1, 1⟩, .line ⟨6, 1.5⟩, .line ⟨3, 4.5⟩, .close]
      ["00735940260c0000", "36e7a6bfd9f64000", "00a45b007f800000", "0012ed7f80000000", "00006e7000000000", "0000000000000000"]
      ["0000000000000000", "00ffffffffff0000", "00ff00000000ff00", "0000ff0000ff0000", "0000ff00ff000000", "0000000000000000"] &&
  hair [.move ⟨-3, 7⟩, .quad ⟨3, 1⟩ ⟨6, 4⟩]
      ["0000000000000000", "0000000000000000", "0000465d55000000", "4ed89ca28bc70000", "b127000000380000", "0000000000000000"]
      ["0000000000000000", "0000000000000000", "0000000000000000", "00ffffffffff0000", "ff00000000000000", "0000000000000000"] &&
  hair [.move ⟨0.75, 4⟩, .quad ⟨4, 3⟩ ⟨0.5, 0.25⟩]
      ["603e000000000000", "00b7270000000000", "002da40000000000", "17df280000000000", "281c000000000000", "0000000000000000"]
      ["00ff000000000000", "0000000000000000", "0000ff0000000000", "00ff000000000000", "0000000000000000", "0000000000000000"] &&
  hair [.move ⟨4, 1.5⟩, .line ⟨0.75, 0.75⟩, .line ⟨4, 1⟩]
      ["5adebf9600000000", "1999c9ef00000000", "0000000000000000", "0000000000000000", "0000000000000000", "0000000000000000"]
      ["00ffffff00000000", "0000ffff00000000", "0000000000000000", "0000000000000000", "0000000000000000", "0000000000000000"] &&
  hair [.move ⟨2, 2⟩, .quad ⟨2, 2⟩ ⟨6, 4⟩]
      ["0000000000000000", "004f3d0000000000", "001ba4c13c000000", "0000003e9fc01b00", "00000000003f5400", "0000000000000000"]
      ["0000000000000000", "0000000000000000", "0000ffff00000000", "00000000ffff0000", "0000000000000000", "0000000000000000"] (.square) &&
  hair [.move ⟨2, 2⟩, .cubic ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 2⟩, .move ⟨5, 3⟩, .line ⟨5, 3⟩]
      ["0000000000000000", "00363f0000000000", "003a40003f3f0000", "0000000040400000", "0000000000000000", "0000000000000000"]
      ["0000000000000000", "0000000000000000", "0000ff0000000000", "0000000000ff0000", "0000000000000000", "0000000000000000"] (.square) &&
  hair [.move ⟨2, 2⟩, .cubic ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 2⟩, .move ⟨5, 3⟩, .line ⟨5, 3⟩]
      ["0000000000000000", "002c310000000000", "0030320033310000", "0000000034320000", "0000000000000000", "0000000000000000"]
      ["0000000000000000", "0000000000000000", "0000000000000000", "0000000000000000", "0000000000000000", "0000000000000000"] (.round) &&
  frame ⟨1.25, 1, 6.5, 4.75⟩
      ["005f7f7f7f7f3f00", "3fd880808080ff00", "3fc000000000ff00", "3fc000000000ff00", "2fcebfbfbfbfd700", "0030404040402000"]
      ["0000000000000000", "00ffffffffffff00", "00ff00000000ff00", "00ff00000000ff00", "00ffffffffffff00", "0000000000000000"] &&
  frame ⟨-1.5, 2.25, 5.5, 8⟩
      ["0000000000000000", "3f3f3f3f3f1f0000", "c0c0c0c0c0d70000", "0000000000ff0000", "0000000000ff0000", "0000000000ff0000"]
      ["0000000000000000", "0000000000000000", "ffffffffffff0000", "0000000000ff0000", "0000000000ff0000", "0000000000ff0000"] &&
  frame ⟨9, 1, 12, 4⟩ empty empty

#guard hairlines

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

/-- spec 065 FR9, FR12: hairlines that are too long to be drawn at once, which are drawn in halves: what they have at both ends and
in the middle. And two that touch an edge of the bitmap from outside, by half of a pixel or less. -/
def long_hairlines : Bool :=
  let hair (q : FPoint) (width height : Nat) : List String :=
    onCanvas width height fun w h => drawLineOnCanvas ⟨0.5, 0.5⟩ q w h { width := 0 } none
  let edge (p q : FPoint) (width height : Nat) : List String :=
    drawn width height (pieces ((Path.ofSteps [.move p, .line q]).drawOnCanvas width height
      (style := .stroke { width := 0, miterLimit := 10 })))
  edge ⟨0, 1.25⟩ ⟨0.25, 0⟩ 4 3 == ["a6000000", "1c000000", "00000000"] &&
  edge ⟨3.5, 2.25⟩ ⟨0, 0⟩ 3 4 == ["d28900", "0076e4", "00001b", "000000"] &&
  let flat := (hair ⟨599.5, 2.5⟩ 600 3).map fun row => [row.take 8, (row.drop 592).take 16, row.drop 1192].map (·.toString)
  let steep := hair ⟨2.5, 599.5⟩ 3 600
  flat == [["7ffffefd", "0303020100000000", "00000000"], ["00000102", "fcfcfdfefffefdfd", "03020100"],
    ["00000000", "0000000000010202", "fcfdfe7f"]] &&
    steep.take 3 ++ (steep.drop 298).take 4 ++ steep.drop 597 ==
      ["7f0000", "ff0000", "fe0100", "02fd00", "01fe00", "00ff00", "00fe01", "0002fd", "0001fe", "00007f"]

#guard long_hairlines

/-- spec 065 FR9, FR12: turns and ends of strokes: cubic curves on a line that come back over their start; a closed path, whose pen
has no ends; a miter limit of 1, which cuts every corner, also one that is nearly straight; paths that go back the way that they
came, or nearly, which have no miter however long it may be; a line that is next to nothing before a long one and after it; cubic
curves with a control point on the other end; a curve that has next to no bend; a curve without length before a line; curves whose
control points are on their starts; a closed curve, and one that is a point, whose ends are drawn; a cubic curve that comes to a
point and turns around, which gets a round dot there unless three of its points are on one line; and curves that stand still next to
an end. -/
def turns_of_strokes : Bool :=
  let along (steps : List Verb) (pen : Pen) (w h : Nat) : List String :=
    drawn w h (pieces ((Path.ofSteps steps).drawOnCanvas w h (style := .stroke pen)))
  along [.move ⟨6, 4⟩, .cubic ⟨10, 4⟩ ⟨-2, 4⟩ ⟨18, 4⟩] { width := 4, miterLimit := 10 } 20 8 ==
    ["0000000000000000000000000000000000000000", "0000000000000000000000000000000000000000",
      "0000000054d8ffffffffffffffffffffffff0000", "00000000d5ffffffffffffffffffffffffff0000",
      "00000000d5ffffffffffffffffffffffffff0000", "0000000054dbffffffffffffffffffffffff0000",
      "0000000000000000000000000000000000000000", "0000000000000000000000000000000000000000"] &&
  along [.move ⟨2, 2⟩, .line ⟨7, 3⟩, .line ⟨3, 6⟩, .close] { width := 1, miterLimit := 10, cap := .square } 9 8 ==
    ["000000000000000000", "000066330000000000", "005fd9ccffcca50000", "001fe000007fec0000", "0000df209fa0000000",
      "00009feb6000000000", "000000200000000000", "000000000000000000"] &&
  along [.move ⟨2, 6⟩, .line ⟨4.5, 2⟩, .line ⟨7, 6⟩] { width := 2, miterLimit := 1 } 9 8 ==
    ["000000000000000000", "000000418040000000", "000010e9ffe8100000", "000098ffffff980000", "0039fff842f8ff3900",
      "0090ff780079ff8b00", "00004a050005460000", "000000000000000000"] &&
  along [.move ⟨2, 2⟩, .line ⟨7, 6⟩, .line ⟨2, 2⟩] { width := 2, miterLimit := 1.5 } 10 8 ==
    ["00000000000000000000", "0000771c000000000000", "0059ffec3e0000000000", "0009a8fffc7200000000", "00000073fcffa8070000",
      "0000000043edff570000", "00000000002075000000", "00000000000000000000"] &&
  along [.move ⟨8, 8⟩, .quad ⟨8, 8⟩ ⟨8, 8⟩, .line ⟨4, 4⟩] { width := 5, miterLimit := 10, cap := .round, join := .round } 12 11 ==
    ["000000000000000000000000", "0000169c9b14000000000000", "0003dbffffe1220000000000", "0067ffffffffe32000000000",
      "0067ffffffffffe320000000", "0004dcffffffffffe4220000", "000022e4ffffffffffe61700", "00000020e3ffffffffff6b00",
      "0000000020e3ffffffff6c00", "000000000021defffffb1f00", "000000000000095f641f0000"] &&
  along [.move ⟨5.5, 20⟩, .conic ⟨5.5, 20⟩ ⟨10.5, 11.5⟩ 2, .quad ⟨12, 1⟩ ⟨15, 10⟩]
      { width := 5, miterLimit := 10, cap := .round } 18 24 ==
    ["000000000000000000000000000000000000", "000000000000000000000000000000000000", "000000000000000000000000000000000000",
      "00000000000000000000036db39015000000", "00000000000000000001beffffffd7130000", "0000000000000000006dffffffffffaa0000",
      "000000000000000000deffffffffffff4800", "000000000000000031ffffffffffffffb100", "000000000000000075fffffffffffffffc17",
      "0000000000000000a6ffffffffffffffff6d", "0000000000000001dcffffffffffffffff74", "0000000000000062fffffffffddcffffd619",
      "0000000000000deaffffffffbd0f675e0300", "00000000000091fffffffffe290000000000", "000000000029fcffffffff97000000000000",
      "0000000000c3ffffffffee11000000000000", "0000000055ffffffffff6c00000000000000", "00000007e6ffffffffd60300000000000000",
      "00000080ffffffffff3f0000000000000000", "000006f4ffffffffab000000000000000000", "00000bfdfffffff91d000000000000000000",
      "00000084ffffff6700000000000000000000", "00000000537e460000000000000000000000", "000000000000000000000000000000000000"] &&
  along [.move ⟨2, 2⟩, .quad ⟨6, 2⟩ ⟨5, 5⟩, .close] { width := 1, miterLimit := 10, cap := .square } 8 7 ==
    ["0000000000000000", "0000715200000000", "0000ff8dba080000", "000000ff638a0000", "00000000ff920000", "0000000000000000",
      "0000000000000000"] &&
  along [.move ⟨4, 3⟩, .quad ⟨4, 3⟩ ⟨4, 3⟩, .close] { width := 3, miterLimit := 10, cap := .square } 8 7 ==
    ["0000000000000000", "00003f7f7f3f0000", "00007fffff7f0000", "00007fffff7f0000", "00003f7f7f3f0000", "0000000000000000",
      "0000000000000000"] &&
  along [.move ⟨6, 8⟩, .cubic ⟨12, 1⟩ ⟨3, 8⟩ ⟨15, 8⟩] { width := 4, miterLimit := 10 } 18 12 ==
    ["000000000000000000000000000000000000", "000000000000000000000000000000000000", "000000000000000000000000000000000000",
      "000000000000000000000000000000000000", "000000000001a9982d000000000000000000", "000000000082ffffffca6d10000000000000",
      "0000000041ffffffffffffffffffff000000", "000000000397ffffffffffffffffff000000", "0000000000006af3d7ffffffffffff000000",
      "0000000000000010004289aac2ddf5000000", "000000000000000000000000000000000000", "000000000000000000000000000000000000"] &&
  along [.move ⟨6, 8⟩, .cubic ⟨12, 1⟩ ⟨3, 8.01⟩ ⟨15, 8⟩] { width := 4, miterLimit := 10 } 18 12 ==
    ["000000000000000000000000000000000000", "000000000000000000000000000000000000", "000000000000000000000000000000000000",
      "00000000000018c0fdaf0000000000000000", "000000000003bdffffff3900000000000000", "000000000085fcffffffa021000000000000",
      "0000000040fffffffffffffffffffc000000", "000000000397fffffffffffffffffd000000", "0000000000006af3d4fffffffffffd000000",
      "0000000000000010003e89a9c2ddf2000000", "000000000000000000000000000000000000", "000000000000000000000000000000000000"] &&
  along [.move ⟨2.5, 2⟩, .line ⟨5, 1⟩, .line ⟨7.5, 0.0625⟩] { width := 3, miterLimit := 1, cap := .round } 10 8 ==
    ["0037b1f9ffffffffef02", "02f2fffffffffeb63200", "00d9ffffea831b000000", "00247c53030000000000", "00000000000000000000",
      "00000000000000000000", "00000000000000000000", "00000000000000000000"] &&
  along [.move ⟨4, 2⟩, .line ⟨8, 1⟩, .line ⟨3.9375, 2⟩] { width := 4, miterLimit := 1.5 } 12 9 ==
    ["0000006cffffffe000000000", "0000002fffffffff1f000000", "00000002f2ffffff5d000000", "00000000aebf7f3f07000000",
      "000000000000000000000000", "000000000000000000000000", "000000000000000000000000", "000000000000000000000000",
      "000000000000000000000000"] &&
  along [.move ⟨4, 4⟩, .cubic ⟨5, 4⟩ ⟨0, 4⟩ ⟨16, 4⟩] { width := 2, miterLimit := 10, join := .round } 20 8 ==
    ["0000000000000000000000000000000000000000", "0000000000000000000000000000000000000000",
      "0000000000000000000000000000000000000000", "0000009affffffffffffffffffffffff00000000",
      "000000aaffffffffffffffffffffffff00000000", "0000000000000000000000000000000000000000",
      "0000000000000000000000000000000000000000", "0000000000000000000000000000000000000000"] &&
  along [.move ⟨1, 6⟩, .cubic ⟨3, 7⟩ ⟨0, 5.5⟩ ⟨22, 5.5⟩] { width := 6, miterLimit := 10 } 24 12 ==
    ["000000000000000000000000000000000000000000000000", "000000000000000000000000000000000000000000000000",
      "000000000000031625333f464c52575d62686d73787e0000", "0000a6d2e5f7ffffffffffffffffffffffffffffffff0000",
      "0046ffffffffffffffffffffffffffffffffffffffff0000", "00c7ffffffffffffffffffffffffffffffffffffffff0000",
      "43ffffffffffffffffffffffffffffffffffffffffff0000", "c0ffffffffffffffffffffffffffffffffffffffffff0000",
      "dcfffffffffffff3e4d4c2bdb7b1aba6a09a958f89800000", "00123e3c2916020000000000000000000000000000000000",
      "000000000000000000000000000000000000000000000000", "000000000000000000000000000000000000000000000000"] &&
  along [.move ⟨2, 3⟩, .line ⟨8, 3⟩, .line ⟨2, 3.0625⟩] { width := 2, miterLimit := 1000 } 14 6 ==
    ["0000000000000000000000000000", "0000000000000000000000000000", "0002ffffffffffff000000000000",
      "0000ffffffffffff000000000000", "0000000000000000000000000000", "0000000000000000000000000000"] &&
  along [.move ⟨3, 3⟩, .line ⟨3, 3.00003⟩, .line ⟨9, 3⟩] { width := 2, miterLimit := 10 } 12 6 ==
    ["000000000000000000000000", "000000000000000000000000", "000000ffffffffffff000000", "000000ffffffffffff000000",
      "000000000000000000000000", "000000000000000000000000"] &&
  along [.move ⟨3, 3⟩, .line ⟨3.00003, 3⟩, .line ⟨3, 9⟩] { width := 2, miterLimit := 10 } 6 11 ==
    ["000000000000", "000000000000", "000000000000", "0000ffff0000", "0000ffff0000", "0000ffff0000", "0000ffff0000",
      "0000ffff0000", "0000ffff0000", "000000000000", "000000000000"] &&
  along [.move ⟨3, 3⟩, .line ⟨9, 3⟩, .line ⟨9, 3.00003⟩] { width := 2, miterLimit := 10, cap := .square } 12 6 ==
    ["000000000000000000000000", "000000000000000000000000", "0000ffffffffffffffff0000", "0000ffffffffffffffff0000",
      "000000000000000000000000", "000000000000000000000000"] &&
  along [.move ⟨1, 3⟩, .cubic ⟨6, 8.5⟩ ⟨1, 3⟩ ⟨10.5, 7.5⟩] { width := 2, miterLimit := 10 } 12 10 ==
    ["000000000000000000000000", "000000000000000000000000", "007319000000000000000000", "6effdb150000000000000000",
      "1bd9ffb97052220000000000", "0017d4ffffffffde79140000", "0000054e82b3eefffffc8f00", "0000000000000253c8ff7f00",
      "0000000000000000003e1600", "000000000000000000000000"] &&
  along [.move ⟨10.5, 7.5⟩, .cubic ⟨1, 3⟩ ⟨6, 8.5⟩ ⟨1, 3⟩] { width := 2, miterLimit := 10 } 12 10 ==
    ["000000000000000000000000", "000000000000000000000000", "007319000000000000000000", "6effdb150000000000000000",
      "1bd9ffb97052220000000000", "0017d4ffffffffde79140000", "0000054e82b3eefffffc8f00", "0000000000000253c8ff7f00",
      "0000000000000000003e1600", "000000000000000000000000"] &&
  -- curves that stand still 1/8192 of the way before their end, and after their start
  along [.move ⟨45.998047, 28⟩, .cubic ⟨13.998046, 3.9999995⟩ ⟨5.998046, 3.9999995⟩ ⟨6, 4⟩] { width := 4, miterLimit := 10 } 12 8 ==
    ["000000000000000000000000", "000000000000000000000000", "0000000000b7cab2761f0000", "000000000097a3ffffffc669",
      "00000000005b68ffffffffff", "00000000001e48ffffffffff", "0000000000002965b8ffffff", "000000000000000000359cf6"] &&
  along [.move ⟨6, 4⟩, .cubic ⟨5.9980464, 3.9980462⟩ ⟨13.998046, 11.998046⟩ ⟨29.998047, 43.998047⟩] { width := 4, miterLimit := 10 } 12 8 ==
    ["000000000000000000000000", "000000000000000000000000", "000000000000002e00000000", "00000000000089ff40000000",
      "00000000007bffffef1e0000", "0000000025ffffffffc30000", "000000000073ffffffff8200", "000000000000b1ffffffff48"]

#guard turns_of_strokes

/-- spec 065 FR2, FR9, FR12: what lies on the second tile of a bitmap beyond 8191 pixels, across and down, of every kind of thing
that is drawn in pieces of its own: frames, flat and steep hairlines, paths and rectangles. -/
def pieces_on_the_second_tile : Bool :=
  let across (rows : List String) : List String := rows.map fun row => ((row.drop 16384).take 16).toString
  let down (rows : List String) : List String := (rows.drop 8192).take 8
  let frame (r : FRect) (w h : Nat) : List String :=
    onCanvas w h fun w h => r.drawOnCanvas w h (style := .stroke { width := 1, miterLimit := 10 })
  let hair (p q : FPoint) : List String := onCanvas 8200 4 fun w h => drawLineOnCanvas p q w h { width := 0 } none
  let filled (steps : List Verb) (w h : Nat) : List String := drawn w h (pieces ((Path.ofSteps steps).drawOnCanvas w h))
  across (frame ⟨8193.25, 1.25, 8197.5, 4.5⟩ 8200 6) ==
    ["1040404040400000", "40efc0c0c0ff0000", "40c0000000ff0000", "40c0000000ff0000", "40ffffffffff0000", "0000000000000000"] &&
  across (hair ⟨8188.5, 1.25⟩ ⟨8196.5, 2.5⟩) == ["0000000000000000", "9f774f2700000000", "6088b0d87f000000", "0000000000000000"] &&
  across (hair ⟨8193.25, 0.5⟩ ⟨8194.5, 3.5⟩) == ["1f60000000000000", "00d52a0000000000", "006a950000000000", "00007f0000000000"] &&
  across (filled [.move ⟨8192.5, 0.5⟩, .line ⟨8197.25, 2⟩, .line ⟨8193, 4.5⟩] 8200 5) ==
    ["3230000000000000", "60ffdc8b3a020000", "40fffff172040000", "20fea11600000000", "0438000000000000"] &&
  across (onCanvas 8200 5 fun w h => (⟨8189.25, 1.25, 8195.5, 3.5⟩ : FRect).drawOnCanvas w h) ==
    ["0000000000000000", "c0c0c06000000000", "ffffff8000000000", "8080804000000000", "0000000000000000"] &&
  down (frame ⟨1.25, 8193.25, 4.5, 8197.5⟩ 6 8200) ==
    ["104040404000", "40efc0c0ff00", "40c00000ff00", "40c00000ff00", "40c00000ff00", "40ffffffff00", "000000000000",
      "000000000000"] &&
  down (filled [.move ⟨0.5, 8192.5⟩, .line ⟨2, 8197.25⟩, .line ⟨4.5, 8193⟩] 5 8200) ==
    ["3060402004", "28ffffff36", "00d8ffa000", "0088f21500", "0038700000", "0002040000", "0000000000", "0000000000"] &&
  down (onCanvas 8 8200 fun w h => drawLineOnCanvas ⟨1.25, 8194.5⟩ ⟨6.5, 8195.75⟩ w h { width := 0 } none) ==
    ["0000000000000000", "0000000000000000", "00b4b37639000000", "000b4c89c6fc6000", "0000000000031f00", "0000000000000000",
      "0000000000000000", "0000000000000000"]

#guard pieces_on_the_second_tile

/-- spec 065 FR9, FR12, FR13: a line that would have more than a million dashes. Skia gives them up only after it has made the line's
pen one that fills, and a line has no inside, so nothing is drawn. Where the pen has round ends, or the path another line, the pen
is still one that strokes, and all of the path is drawn. -/
def lines_with_too_many_dashes : Bool :=
  let (p, q) : FPoint × FPoint := (⟨1, 1⟩, ⟨2100000, 1.5⟩)
  let dashes := Dashes.of [1, 1] 0
  let empty : String := "0000000000000000"
  onCanvas 8 4 (fun w h => drawLineOnCanvas p q w h { width := 2, miterLimit := 10 } dashes) == [empty, empty, empty, empty] &&
  onCanvas 8 4 (fun w h => drawLineOnCanvas p q w h { width := 2, miterLimit := 10, cap := .round } dashes) ==
    ["bfffffffffffffff", "c2ffffffffffffff", empty, empty] &&
  drawn 8 4 (pieces ((Path.ofSteps [.move p, .line q, .line ⟨2100000, 9⟩]).drawOnCanvas 8 4
    (style := .stroke { width := 2, miterLimit := 10 } dashes))) == ["00ffffffffffffff", "00ffffffffffffff", empty, empty]

#guard lines_with_too_many_dashes

/-- spec 065 FR13: what Skia draws for numbers that are not finite. A line with such an end is not drawn. A side of a rectangle that is
no number is the other one when that comes first, so what is left is a line. -/
def numbers_that_are_not_finite : Bool :=
  let (infinity, nan) : Float32 × Float32 := (1 / 0, 0 / 0)
  let line (p q : FPoint) : List String := onCanvas 6 4 fun w h => drawLineOnCanvas p q w h { width := 0 } none
  let frame (r : FRect) : List String := onCanvas 7 5 fun w h => r.drawOnCanvas w h (style := .stroke { width := 2, miterLimit := 10 })
  let (six, seven) : String × String := ("000000000000", "00000000000000")
  line ⟨3, infinity⟩ ⟨3, 1⟩ == [six, six, six, six] && line ⟨3, 1⟩ ⟨3, 9⟩ == [six, "00007f800000", "00007f800000", "00007f800000"] &&
  frame ⟨1, 1, 5, nan⟩ == ["00ffffffff0000", "00ffffffff0000", seven, seven, seven] &&
  frame ⟨1, 1, nan, 3⟩ == [seven, "ffff0000000000", "ffff0000000000", seven, seven] &&
  frame ⟨5, nan, 1, 1⟩ == [seven, seven, seven, seven, seven] &&
  -- nothing is drawn of a rectangle with an infinite side
  [infinity, -infinity].all fun x =>
    let rects : List FRect := [⟨x, 1.25, 4.5, 3⟩, ⟨1.25, x, 4.5, 3⟩, ⟨1.25, 1.25, x, 3⟩, ⟨1.25, 1.25, 4.5, x⟩]
    rects.all fun r => ([.fill, .stroke { width := 2 }, .stroke { width := 0 }] : List Style).all fun style =>
      onCanvas 6 4 (fun w h => r.drawOnCanvas w h (style := style)) == [six, six, six, six]

#guard numbers_that_are_not_finite

/-- spec 065 FR2, FR9: a line on a bitmap beyond 8191 pixels is drawn in tiles that begin at its corner. -/
def lines_on_large_bitmaps : Bool :=
  let coats := drawLineOnCanvas ⟨0, 0.5⟩ ⟨2, 0.5⟩ 9000 1 { width := 1 } none
  (coats.toOption.map fun coats => (alphas 9000 1 coats).toList.zipIdx.filter (·.1 != 0)) == some [(255, 0), (255, 1)]

#guard lines_on_large_bitmaps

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

import Raster.Skia.Device

/-!
# Skia's scan converter, by hand

Shapes with the pixels that Chromium 159.0.8154.112 draws for them on a canvas, at least one for each way in which Skia fills a
path. `cargo xtask differential raster/chromium` compares any others.
-/

namespace Raster.Skia.Test

/-- What is drawn in each row of an area, each pixel by its coverage. -/
def drawn (width height : Nat) (rule : FillRule) (steps : List Verb) (isAntialiased : Bool) (pixel : UInt8 → List Char) :
    List String :=
  match (Path.ofSteps steps rule).draw width height isAntialiased with
  | .error _ => []
  | .ok blits =>
    let alphas := Device.argb32.coverage ⟨0, 0, width, height⟩ blits
    (List.range height).map fun j =>
      String.ofList ((alphas.extract (j * width) ((j + 1) * width)).toList.flatMap pixel)

/-- With antialiasing: two hexadecimal digits for each pixel. -/
def rows (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  drawn width height rule steps true fun a => [digit (a.toNat / 16), digit (a.toNat % 16)]

/-- Without antialiasing: whether each pixel is inside. -/
def picture (width height : Nat) (rule : FillRule) (steps : List Verb) : List String :=
  drawn width height rule steps false fun a => if a == 0 then ['.'] else if a == 255 then ['#'] else ['?']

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

/-- spec 065 FR2: some of the table of `quick_inverse`. -/
theorem inverses :
    [0, 1, 3, 512, 1008, 1023, 1024, -3].map quickInverse = [0, 4194304, 1398101, 8192, 4161, 4100, 4096, -1398101] := by
  decide +kernel

/-- spec 065 FR13: a path with a number that is not finite draws nothing, and neither does one that reaches further than Skia computes. -/
def answers_for_every_path : Bool :=
  let area : IRect := ⟨0, 0, 10000, 4⟩
  let blits (p : Path) : Option Nat := (p.fill area).toOption.map (·.size)
  blits (.ofSteps (polygon [(0, 0), (4, 0), (0.0 / 0.0, 4)])) == some 0 &&
  blits (.ofSteps []) == some 0 && blits (.ofSteps [.move ⟨1, 1⟩, .close]) == some 0 &&
  -- just not too big to be drawn, and too big
  blits (.ofSteps (polygon [(1, 1), (8e37, 1), (1, 15)])) != some 0 && blits (.ofSteps (polygon [(1, 1), (1e38, 1), (1, 15)])) == some 0

#guard answers_for_every_path

end Raster.Skia.Test

import Raster.Blink.Playback
import Raster.Blink.Test

/-!
# Drawing on a canvas, by hand

What a script draws with a pen, in rectangles and under matrices that change, with the pixels that Chromium 159.0.8154.112 has for
it, at least one for each way that a stroke can go. `cargo xtask differential raster/chromium` compares any others.
-/

namespace Raster.Blink.CanvasTest

open Skia (Gap FPoint)

/-- What a script does to a canvas. -/
abbrev Step := Canvas → Except Gap Canvas

/-- What is drawn in each row of a canvas after some calls, in two hexadecimal digits for each pixel. -/
def rows (width height : Nat) (steps : List Step) : List String :=
  Test.drawn (steps.foldlM (fun c step => step c) { width, height })

/-- A call that draws nothing. -/
def set (f : Canvas → Canvas) : Step := fun c => .ok (f c)

/-- Calls that make the path longer. -/
def path (f : CanvasPath → CanvasPath) : Step := set fun c => { c with path := f c.path }

/-- A path through some points. -/
def lines : List (Float32 × Float32) → Step
  | [] => .ok
  | (x, y) :: points => path fun p => points.foldl (fun p (x, y) => p.lineTo ⟨x, y⟩) (p.moveTo ⟨x, y⟩)

def quad (p q r : FPoint) : Step := path fun c => (c.moveTo p).quadraticCurveTo q r
def cubic (p q r s : FPoint) : Step := path fun c => (c.moveTo p).bezierCurveTo q r s

/-- `Canvas.stroke`, which the calls end with. -/
def stroke : Step := (·.stroke)

/-- spec 065 FR9, FR12: the joins of two lines, a miter that its limit makes a bevel, and a closed path, which has one more. -/
def joins : Bool :=
  let corner := lines [(2, 8.5), (5, 2), (8.5, 8)]
  let joined (join : String) : List String := rows 11 11 [set (·.setLineWidth 2.5), set (·.setLineJoin join), corner, stroke]
  let bevel := ["0000000000000000000000", "0000002093b03900000000", "00000097ffffcb01000000", "000015f9ffffff63000000",
    "000084ffffffffe90d0000", "0009f2ffbe7affff8e0000", "0071ffff4905e1fffc2300", "04e2ffd200004effea3c00", "0049b95c0000007c140000",
    "0000000000000000000000", "0000000000000000000000"]
  joined "miter" ==
    ["00000000b0920000000000", "00000026fefc2800000000", "0000009affffc200000000", "000015f9ffffff59000000", "000086ffffffffe50a0000",
      "000df2ffbe7affff890000", "0074ffff4905e1fffa2200", "04e4ffd200004effea3b00", "0049b95c0000007c140000", "0000000000000000000000",
      "0000000000000000000000"] &&
  joined "round" ==
    ["000000001b2b0000000000", "00000022f4fd3800000000", "00000097ffffcb01000000", "000015f9ffffff63000000", "000084ffffffffe90d0000",
      "0009f2ffbe7affff8e0000", "0071ffff4905e1fffc2300", "04e2ffd200004effea3c00", "0049b95c0000007c140000", "0000000000000000000000",
      "0000000000000000000000"] &&
  joined "bevel" == bevel && rows 11 11 [set (·.setLineWidth 2.5), set (·.setMiterLimit 1.5), corner, stroke] == bevel &&
  rows 11 11 [set (·.setLineWidth 2), corner, path (·.closePath), stroke] ==
    ["000000006a440000000000", "00000002dfdc0500000000", "00000057ffff7600000000", "000000d3fffff519000000", "000046ffefbaffa4000000",
      "0000beff8423faff3c0000", "0034fff9150088ffd60300", "00adfffbb3c0caffff6a00", "1fffffffffffffffecc105", "55a4876f55392005000000",
      "0000000000000000000000"]

#guard joins

/-- spec 065 FR9, FR12: the ends of a curve. -/
def caps : Bool :=
  let capped (cap : String) : List String :=
    rows 11 11 [set (·.setLineWidth 3), set (·.setLineCap cap), quad ⟨3, 3⟩ ⟨8, 2.5⟩ ⟨7.5, 7.5⟩, stroke]
  capped "butt" ==
    ["0000000000000000000000", "00000f806e500f00000000", "00000cffffffe850000000", "000000f4fffffffa1f0000", "00000070aff4ffffac0000",
      "00000000003cfffff60000", "000000000004fffff90000", "0000000000005281aa0000", "0000000000000000000000", "0000000000000000000000",
      "0000000000000000000000"] &&
  capped "round" ==
    ["0000000000000000000000", "000257806e500f00000000", "0057ffffffffe850000000", "005ffffffffffff9200000", "00096880aff4ffffab0000",
      "00000000003cfffff60000", "000000000004fffff90000", "000000000000f0fff80000", "00000000000084f6950000", "0000000000000000000000",
      "0000000000000000000000"] &&
  capped "square" ==
    ["0000000000000000000000", "002f72806e500f00000000", "0091ffffffffe850000000", "0078fffffffffffa1f0000", "00489c80b0f5ffffab0000",
      "00000000003cfffff60000", "000000000004fffff90000", "000000000004fffffa0000", "000000000015dcfee70000", "00000000000000072a0000",
      "0000000000000000000000"]

#guard caps

/-- spec 065 FR9, FR12: curves of each degree, a cubic one that turns twice, and a quadratic one that goes back on itself. -/
def curves : Bool :=
  rows 12 12 [set (·.setLineWidth 2), cubic ⟨1.5, 9⟩ ⟨14, -2⟩ ⟨-2, -2⟩ ⟨10.5, 9⟩, stroke] ==
    ["0000000037fefe3500000000", "0000000094ffff8f00000000", "000000008cffff8700000000", "0000000041ffff3f00000000",
      "00000000b7ffffb100000000", "0000007fffffffff74000000", "000077ffff5a60ffff710000", "0069ffff81000086ffff6c00",
      "06ddff830000000189ffdb05", "00246a0000000000006d2100", "000000000000000000000000", "000000000000000000000000"] &&
  rows 12 12 [set (·.setLineWidth 2.25), path fun p => (p.ellipse ⟨6, 6⟩ 4.5 3 0.5 0.25 4 false).1, stroke] ==
    ["000000000000000000000000", "00000d573a00000000000000", "0037e7ff7f00000000000000", "0eeffff36900000000000000",
      "46fff4070000000000000000", "44fffc180000000000000000", "04e6ffa90100000000000000", "006bffffa811000000000000",
      "00008dffffeba380c5410000", "00000064f3ffffffffd50600", "000000001a85a9ab56040000", "000000000000000000000000"] &&
  rows 12 6 [set (·.setLineWidth 2), quad ⟨2, 3⟩ ⟨12, 3⟩ ⟨6, 3⟩, stroke] ==
    ["000000000000000000000000", "000000000000000000000000", "0000ffffffffffffe8170000", "0000ffffffffffffe7160000",
      "000000000000000000000000", "000000000000000000000000"]

#guard curves

/-- spec 065 FR9, FR12: arcs that Skia gets by themselves: around the circle more than once, a part of it, and that part closed. -/
def arcs : Bool :=
  let arc (radius first last : Float32) : Step := path fun p => (p.arc ⟨5, 5⟩ radius first last false).1
  rows 10 10 [set (·.setLineWidth 1.5), arc 3.5 0 7, stroke] ==
    ["00000006303006000000", "000060f3fffff35c0000", "0051ffab5858abff4e00", "00e39b000000009bde00", "27ff510000000051ff22",
      "2aff510000000051ff29", "03f79a000000009bf303", "0064ffab565baaff5c00", "00005ef3fffff35d0000", "00000006312d06000000"] &&
  rows 10 10 [set (·.setLineWidth 2), arc 3 1 5.5, stroke] ==
    ["00000000000000000000", "00001390def1ac160000", "0017d6ffffffff750000", "00c6ffa41f2852000000", "1efff706000000000000",
      "16fffd1a000000000000", "00c2ffc11b0f0b000000", "002cf3ffffff9c000000", "000038e2ffffa3030000", "000000002e1200000000"] &&
  rows 10 10 [set (·.setLineWidth 2), arc 3 1 5.5, path (·.closePath), stroke] ==
    ["00000000000000000000", "00001390def1ac160000", "0018d6ffffffffe81300", "00c6ffa41f28f8ff0d00", "1efff706000efff20000",
      "16fffd1a002affd50000", "00c2ffc11b46ffb80000", "002cf3ffffffff9c0000", "000038e2ffffa3180000", "000000002e1200000000"]

#guard arcs

/-- spec 065 FR9, FR12, FR13: a path that is one point draws nothing, whatever its ends are. In a path with more, a point has the
ends of the pen, closed or not. -/
def points : Bool :=
  rows 6 6 [set (·.setLineWidth 4), set (·.setLineCap "round"), lines [(3, 3), (3, 3)], stroke] == .replicate 6 "000000000000" &&
  rows 6 6 [set (·.setLineWidth 4), set (·.setLineCap "round"), lines [(3, 3), (3, 3)], lines [(9, 9), (9, 9.5)], stroke] ==
    ["000000000000", "0054d8d85400", "00d5ffffd500", "00d5ffffd500", "0054dbd85400", "000000000000"] &&
  rows 8 6 [set (·.setLineWidth 3), set (·.setLineCap "square"), lines [(2, 3)], path (·.closePath), lines [(5.5, 3), (5.5, 3)],
      stroke] ==
    ["0000000000000000", "4080804080808000", "7fffff7fffffff00", "7fffff7fffffff00", "4080804080808000", "0000000000000000"]

#guard points

/-- spec 065 FR9, FR12: a line of a pixel's width or less is drawn as one without width, and thinned out: a line, one on the grid, and
curves with ends that go on. -/
def thin_lines : Bool :=
  rows 11 6 [set (·.setLineWidth 0.5), lines [(1, 1.25), (9.5, 4)], stroke] ==
    ["000b000000000000000000", "007461380f000000000000", "00001e4770653c12000000", "00000000001a436c682000", "0000000000000000161f00",
      "0000000000000000000000"] &&
  rows 11 5 [lines [(1.5, 2), (9.25, 2)], stroke] ==
    ["0000000000000000000000", "003f7f7f7f7f7f7f7f1f00", "0040808080808080802000", "0000000000000000000000",
      "0000000000000000000000"] &&
  rows 11 8 [set (·.setLineWidth 0.75), set (·.setLineCap "round"), quad ⟨1.5, 6⟩ ⟨5, -4⟩ ⟨9.5, 6.25⟩, stroke] ==
    ["0000000000210000000000", "0000001a988e5800000000", "00001a9d26006d6c000000", "0000902f0000007a4c0000", "002e910000000007b80000",
      "008a3400000000005a6500", "0e3600000000000000690b", "0000000000000000000000"] &&
  rows 12 8 [set (·.setLineCap "square"), cubic ⟨1.5, 6⟩ ⟨16, 1⟩ ⟨-5, 1⟩ ⟨10, 6.25⟩, stroke] ==
    ["000000000000000000000000", "00000000002b030000000000", "0000000083a6a10a00000000", "000000019884aa0200000000",
      "0000004bbfd6a23900000000", "0082b5b440003ea1ae720900", "00781a00000000002a8d6d00", "000000000000000000000000"]

#guard thin_lines

/-- spec 065 FR9, FR12: dashes: three lengths, which are taken twice, along a curve; two of the same length along a line, which are
drawn as rectangles; dashes without length, whose round ends are dots; around a rectangle and an arc; and lengths of 0 only, which
are no dashes. -/
def dashes : Bool :=
  rows 14 7 [set (·.setLineWidth 2), set (·.setLineDash [3, 1.5, 2]), set (·.setLineDashOffset 1), quad ⟨1, 5.5⟩ ⟨7, -4⟩ ⟨13, 5⟩,
      stroke] ==
    ["0000001c2d000074ff2400000000", "000022efce01006eb30005390000", "000018d0cd1100000000a1fc5000", "05ba350e0600000000009cfff723",
      "82ffcc0000000000000002ab6e00", "33cb270000000000000000000000", "0000000000000000000000000000"] &&
  rows 14 4 [set (·.setLineWidth 2), set (·.setLineDash [2, 2]), set (·.setLineDashOffset 0.5), lines [(1, 2), (12.5, 2)], stroke] ==
    ["0000000000000000000000000000", "00ff800080ff800080ff80000000", "00ff800080ff800080ff80000000", "0000000000000000000000000000"] &&
  rows 12 5 [set (·.setLineWidth 2), set (·.setLineCap "round"), set (·.setLineDash [0, 3]), lines [(1.5, 2.5), (11, 2.5)], stroke] ==
    ["000000000000000000000000", "146c14146c14146c14146c14", "6aff6a6aff6a6aff6a6aff6a", "146e13146e13146e13146e13",
      "000000000000000000000000"] &&
  rows 11 9 [set (·.setLineWidth 1.5), set (·.setLineDash [4, 2]), (·.strokeRect 1.5 1.5 8 6)] ==
    ["1040404040200020404010", "40ffffffff800080ffff40", "40ff70404020002070ff40", "40ff400000000000208020", "40ff400000000000000000",
      "2080200000000000208020", "002040404020002070ff40", "0080ffffff800080ffff40", "0020404040200020404010"] &&
  rows 10 10 [set (·.setLineWidth 2), set (·.setLineDash [2.5, 1.5]), path fun p => (p.arc ⟨5, 5⟩ 3.5 0 Test.whole false).1, stroke] ==
    ["000000000a6c38000000", "0008994d13ffff950000", "009fffb908a7de220000", "09b2dc18000000197e33", "0000000000000095ff72",
      "4cc06e0000000095ff65", "28ffe00d000004e9ff27", "00a18c0095930e4b9700", "000d002fffff62000000", "0000001f7e8036000000"] &&
  rows 11 5 [set (·.setLineWidth 2), set (·.setLineDash [0, 0]), lines [(2, 2.5), (9, 2.5)], stroke] ==
    ["0000000000000000000000", "00007f7f7f7f7f7f7f0000", "0000ffffffffffffff0000", "00007f7f7f7f7f7f7f0000", "0000000000000000000000"]

#guard dashes

/-- spec 065 FR9, FR12, FR13: rectangles that are drawn by one call: a frame, one thinner than a pixel, one with corners cut off, some
without a width or a height, and a filled one with negative sides. -/
def rectangles : Bool :=
  rows 10 8 [set (·.setLineWidth 1.5), (·.strokeRect 1.75 2 6.5 4)] ==
    ["00000000000000000000", "00c0c0c0c0c0c0c0c000", "00ffe0c0c0c0c0dfff00", "00ff80000000007fff00", "00ff80000000007fff00",
      "00ffdfbfbfbfbfdfff00", "00c0c0c0c0c0c0c0c000", "00000000000000000000"] &&
  rows 10 8 [set (·.setLineWidth 0.5), (·.strokeRect 1.75 2 6.5 4)] ==
    ["00000000000000000000", "00204040404040402000", "00804040404040408000", "00800000000000008000", "00800000000000008000",
      "00803f3f3f3f3f3f8000", "00204040404040402000", "00000000000000000000"] &&
  rows 10 8 [set (·.setLineWidth 2), set (·.setLineJoin "bevel"), (·.strokeRect 2 2 6 4)] ==
    ["00000000000000000000", "0080ffffffffffff8000", "00ffffffffffffffff00", "00ffff00000000ffff00", "00ffff00000000ffff00",
      "00ffffffffffffffff00", "0080ffffffffffff8000", "00000000000000000000"] &&
  rows 10 7 [set (·.setLineWidth 2), set (·.setLineJoin "round"), (·.strokeRect 2 2 6 0), set (·.setLineJoin "miter"),
      (·.strokeRect 2 5.5 5.5 0), (·.strokeRect 1 1 0 0)] ==
    ["00000000000000000000", "00bfffffffffffffbf00", "00bfffffffffffffbb00", "00000000000000000000", "00008080808080400000",
      "0000ffffffffff800000", "00008080808080400000"] &&
  rows 8 6 [(·.fillRect 6.75 4.5 (-5.25) (-3.25))] ==
    ["0000000000000000", "0060c0c0c0c09000", "0080ffffffffc000", "0080ffffffffc000", "0040808080806000", "0000000000000000"] &&
  -- on canvases that are wider than high, and higher than wide
  rows 16 4 [(·.strokeRect 11.5 1.25 3 1.5)] ==
    ["00000000000000000000004040404000", "0000000000000000000000ffc0c0ff00", "0000000000000000000000ffbfbfff00",
      "00000000000000000000004040404000"] &&
  (rows 4 16 [(·.strokeRect 1.25 11.5 1.5 3)]).drop 10 == ["00000000", "40ffff40", "40c0bf40", "40c0bf40", "40ffff40", "00000000"] &&
  rows 12 4 [(·.fillRect 7.5 1.25 3 2)] ==
    ["000000000000000000000000", "0000000000000060c0c06000", "0000000000000080ffff8000", "000000000000002040402000"] &&
  (rows 4 12 [(·.fillRect 1.25 7.5 2 3)]).drop 7 == ["00608020", "00c0ff40", "00c0ff40", "00608020", "00000000"]

#guard rectangles

/-- spec 065 FR3, FR12: `clearRect` takes away whole pixels, also under a turn, and everything when it covers the canvas; what is drawn
again comes over what is there. -/
def clearing : Bool :=
  rows 8 6 [(·.fillRect 0 0 8 6), (·.clearRect 1.5 1.4 4 3)] ==
    ["ffffffffffffffff", "ffff00000000ffff", "ffff00000000ffff", "ffff00000000ffff", "ffffffffffffffff", "ffffffffffffffff"] &&
  rows 10 8 [(·.fillRect 0 0 10 8), set (·.translate 5 1), set (·.rotate 0.75), (·.clearRect 0 0 4 4)] ==
    ["ffffffffffffffffffff", "ffffffffff00ffffffff", "ffffffff000000ffffff", "ffffff0000000000ffff", "ffffff00000000ffffff",
      "ffffffff0000ffffffff", "ffffffffffffffffffff", "ffffffffffffffffffff"] &&
  rows 10 6 [(·.fillRect 1 1 5 4), set (·.save), set (·.rotate 0.5), (·.clearRect (-20) (-20) 60 60), set (·.restore),
      (·.fillRect 6.5 1.5 2 2)] ==
    ["00000000000000000000", "00000000000040804000", "00000000000080ff8000", "00000000000040804000", "00000000000000000000",
      "00000000000000000000"] &&
  rows 8 5 (set (·.setLineWidth 0.5) :: .replicate 3 (·.strokeRect 1.5 1.5 5 2)) ==
    ["0000000000000000", "00fce0e0e0e0e000", "00e000000000e000", "00e0e0e0e0e09400", "0000000000000000"]

#guard clearing

/-- spec 065 FR1, FR12: a matrix that changes when the path has begun: the path stays where it is, and what comes then is moved. The
pen has the matrix of the end. -/
def matrices_in_mid_path : Bool :=
  let to (x y : Float32) : Step := path (·.lineTo ⟨x, y⟩)
  rows 12 10 [set (·.setLineWidth 1.5), lines [(1, 1)], set (·.scale 2 1.5), to 5 1, set (·.rotate 0.5), set (·.translate (-1) 2),
      to 5 1, set (·.transform 1 0.25 (-0.5) 1 0 1), to 3 0, stroke] ==
    ["00e5fef1e4d7c9bcafa29484", "22ffffffffffffffffffffdd", "000b1928364289e1effdd216", "000000000049f7ffffc90d00",
      "0000000062fdffffb9090000", "939c7ca5ffffffa204000000", "fdffffffffff900100000000", "8ca7c1dbf57d000000000000",
      "000000000000000000000000", "000000000000000000000000"] &&
  rows 12 10 [set (·.setLineWidth 2), set (·.setTransform 0 1.5 (-1) 0 10 1), lines [(1, 1), (5, 7)], set (·.resetTransform),
      to 10 1.5, stroke] ==
    ["0000000000000000000f0000", "000000000000000082e31b00", "0000000000000073ffff6200", "00000000000073ffff710000",
      "00000000006cffff6c000000", "000000006cffff6c00000000", "0000006cffff6c0000000000", "000064ffff73000000000000",
      "00001fe57300000000000000", "000000100000000000000000"] &&
  rows 12 10 [set (·.setLineWidth 2), set (·.save), set (·.setLineWidth 9), set (·.translate 3 2), set (·.scale 1 2),
      lines [(0, 0), (7, 2)], set (·.restore), to 1 8, stroke] ==
    ["000000000000000000000000", "000000812c00000000000000", "000042ffffa51a0000000000", "00000052ddfff6830b000000",
      "000000000776f2ffe7650200", "00000000000e53d7ffffd345", "012a629ad3feffffffffd69c", "1dfffffffff9c68a4f120000",
      "00d8b3773c07000000000000", "000000000000000000000000"]

#guard matrices_in_mid_path

/-- spec 065 FR13: while the matrix has no inverse, nothing is drawn and `translate` does nothing, but the path gets the points as the
matrix moves them. It stays when `restore` or `resetTransform` brings an inverse back. -/
def matrices_that_lose_their_inverse : Bool :=
  let to (x y : Float32) : Step := path (·.lineTo ⟨x, y⟩)
  rows 12 10 [set (·.setLineWidth 2), lines [(1, 1)], set (·.save), set (·.scale 0 3), set (·.translate 4 4), to 9 1, stroke,
      (·.fillRect 0 0 9 9), (·.strokeRect 0 0 9 9), set (·.restore), to 9 8, stroke] ==
    ["420000000000000000000000", "ff9600000000000000000000", "ff7d00000000000000000000", "ffffa11a0000000000000000",
      "80f6fff8860b000000000000", "001492f9ffe9680300000000", "0000001ea1fdffd64b000000", "00000000002aacffff3b0000",
      "00000000000000377e000000", "000000000000000000000000"] &&
  rows 12 10 [set (·.setLineWidth 2), lines [(1, 1)], set (·.transform 1 1 1 1 2 2), to 2 1, set (·.resetTransform), to 9 8, stroke] ==
    ["007218000000000000000000", "69ffdb190000000000000000", "17ddffdb1800000000000000", "0017d8ffdb18000000000000",
      "000016d6ffca210000000000", "00000015d3fff05100000000", "00000000089cffff92060000", "00000000000057f6ff4f0000",
      "000000000000002477000000", "000000000000000000000000"]

#guard matrices_that_lose_their_inverse

/-- spec 065 FR9, FR13: a width, a limit, a word, a list or an offset that means nothing changes nothing. -/
def pens_that_stay : Bool :=
  let (nan, infinite) := ((0 / 0 : Float), (1 / 0 : Float))
  let wrong : List Step := [set (·.setLineWidth 0), set (·.setLineWidth (-1)), set (·.setLineWidth nan), set (·.setLineWidth infinite),
    set (·.setLineCap "Round"), set (·.setLineCap "miter"), set (·.setLineJoin "butt"), set (·.setMiterLimit 0),
    set (·.setMiterLimit (-3)),
    set (·.setLineDash [3, -1]), set (·.setLineDash [nan]), set (·.setLineDashOffset infinite)]
  rows 11 5 ([set (·.setLineWidth 2), set (·.setLineCap "square"), set (·.setLineJoin "round"), set (·.setLineDash [3, 1]),
      set (·.setLineDashOffset 1)] ++ wrong ++ [lines [(2, 2.5), (9, 2.5)], stroke]) ==
    ["0000000000000000000000", "0080808080808080800000", "00ffffffffffffffff0000", "0080808080808080800000", "0000000000000000000000"]

#guard pens_that_stay

/-- spec 065 FR12: after five paths Chromium draws a line as a path, too, which can change a pixel, until five lines have come. -/
def lines_after_paths : Bool :=
  let paths (count : Nat) : List Step := (List.replicate count [lines [(1, 1), (3, 1), (3, 2)], stroke, path (·.clear)]).flatten
  let others (count : Nat) : List Step := (List.replicate count [lines [(1, 3), (3, 3)], stroke, path (·.clear)]).flatten
  let last : List Step := [set (·.setLineWidth 0.5), set (·.setLineDash [1, 1]), lines [(3, 5.5), (7.5, 5.5)], stroke]
  let sixth (steps : List Step) : Option String := (rows 9 7 (steps ++ last))[5]?
  -- a rectangle without a width or a height is a path, and one with both is not
  let frames (width height : Float) : List Step := List.replicate 5 (·.strokeRect 1 1 width height)
  sixth (frames 2 0) == some "0000007f007f003f00" && sixth (frames 0 2) == some "0000007f007f003f00" &&
    sixth (frames 2 1) == some "0000007f007f004000" &&
  sixth (paths 4) == some "0000007f007f004000" && sixth (paths 5) == some "0000007f007f003f00" &&
    sixth (paths 5 ++ others 3) == some "0000007f007f003f00" && sixth (paths 5 ++ others 4) == some "0000007f007f004000"

#guard lines_after_paths

/-- spec 065 FR12: whether six lines with dashes count as slow ones, which shows in the next path: it is convex only after its
matrix has moved it, and Chromium asks it before that while there are less than six. Lines with one dash and one gap do not count
unless their ends are round, and neither do dashes that all have no length. -/
def dashed_lines_that_are_slow : Bool :=
  let row (count : Nat) (cap : String) (dashes : List Float) : Option String :=
    let line : List Step := [path (·.clear), lines [(-33, -8.5), (-28, -8.5)], stroke]
    let curves : Step := path fun p =>
      let p := p.clear.quadraticCurveTo ⟨number (-35.4842950548431), number 31.69882737201884⟩
        ⟨number (-28.02082410985691), number 8.9967132042004⟩
      (p.quadraticCurveTo ⟨number (-26.449147579246493), number 4.2160447597459125⟩ ⟨-24, 1⟩).lineTo ⟨-5, -2⟩
    (rows 19 9 ([set (·.translate 34 9), set (·.setLineCap cap), set (·.setLineDash dashes)] ++ (List.replicate count line).flatten ++
      [curves, (·.fill)]))[8]?
  let (asked, unasked) := (some "00000000000000000000000000000000083969", some "00000000000000000000000000000000093969")
  row 6 "butt" [1, 1] == asked && row 6 "square" [1, 1] == asked && row 6 "round" [1, 1] == unasked && row 6 "butt" [0, 0] == asked &&
    row 6 "butt" [1, 1, 1, 1] == unasked && row 5 "butt" [1, 1, 1, 1] == asked

#guard dashed_lines_that_are_slow

/-- spec 065 FR12: what else counts as slow, seen in the same way: a path that is not convex when it is 64 pixels wide, and not when
it is smaller, wherever it is; arcs with dashes that are stroked, and not those that are filled; and a rectangle with dashes, once.
-/
def shapes_that_are_slow : Bool :=
  let row (count : Nat) (before after shape : List Step) : Option String :=
    let curves : Step := path fun p =>
      let p := p.clear.quadraticCurveTo ⟨number (-35.4842950548431), number 31.69882737201884⟩
        ⟨number (-28.02082410985691), number 8.9967132042004⟩
      (p.quadraticCurveTo ⟨number (-26.449147579246493), number 4.2160447597459125⟩ ⟨-24, 1⟩).lineTo ⟨-5, -2⟩
    (rows 19 9 ([set (·.translate 34 9)] ++ before ++ (List.replicate count shape).flatten ++ after ++ [curves, (·.fill)]))[8]?
  let (asked, unasked) := (some "00000000000000000000000000000000083969", some "00000000000000000000000000000000093969")
  let flag (right : Float32) : List Step :=
    [path (·.clear), lines [(right - 5, -8.5), (right, -8.5), (right, -8), (right - 2, -8.4), (right - 5, -8)], path (·.closePath),
      (·.fill)]
  let below : List Step :=
    [path (·.clear), lines [(72, 41.5), (77, 41.5), (77, 42), (75, 41.6), (72, 42)], path (·.closePath), (·.fill)]
  let wide : List Step :=
    [path (·.clear), lines [(40, -8.5), (110, -8.5), (110, -8), (75, -8.4), (40, -8)], path (·.closePath), (·.fill)]
  let dashed : List Step := [set (·.setLineDash [1, 1, 1, 1])]
  let far (count : Nat) (shape : List Step) : Option String :=
    row count [set (·.save), set (·.translate (-105) 0)] [set (·.restore)] shape
  let arc : List Step := [path (·.clear), path fun p => (p.arc ⟨-31, -8.5⟩ 1 0 3 false).1]
  far 6 (flag 77) == asked && row 6 [set (·.save), set (·.translate (-105) (-50))] [set (·.restore)] below == asked &&
    far 5 wide == asked && far 6 wide == unasked && row 6 dashed [] (arc ++ [(·.fill)]) == asked &&
    row 6 dashed [] (arc ++ [stroke]) == unasked && row 3 dashed [] [(·.strokeRect (-33) (-8.5) 3 0.5)] == asked &&
    row 6 dashed [] [(·.strokeRect (-33) (-8.5) 3 0.5)] == unasked

#guard shapes_that_are_slow

/-- spec 065 FR12: a canvas draws what it has recorded when a script reads its pixels, and gives Skia the matrix as it is then, but
only if something was drawn since the last time: these moves add up to one pixel in binary32, and to nothing in the matrix of the
canvas. -/
def pixels_that_are_read : Bool :=
  let read : Step := set (·.flush)
  let square (x y : Float) : Step := (·.fillRect x y 1 1)
  let moves : List Step := [set (·.translate 16777216 0), set (·.translate 1 0), set (·.translate (-16777216) 0)]
  rows 4 2 ([square 3 1, read] ++ moves ++ [square 0 0]) == ["ff000000", "000000ff"] &&
  rows 4 2 ([square 3 1, read] ++ moves ++ [read, square 0 0]) == ["ff000000", "000000ff"] &&
  rows 4 2 ([square 3 1, read] ++ moves ++ [square 0 1, read, square 0 0]) == ["00ff0000", "ff0000ff"] &&
  -- the same picture whether they are read or not
  [[], [read]].all fun more =>
    rows 12 10 ([square 0 0, set (·.rotate 0.5), set (·.translate 1 2), set (·.transform 1 0.25 (-0.5) 1 3 1)] ++ more ++
        [(·.fillRect 1 0 4 2)]) ==
      ["ff0000000000000000000000", "000000000000000000000000", "000000000000000000000000", "000000000000000000000000",
        "000000000000000000000000", "0005842d0000000000000000", "00acfff04000000000000000", "0016d2fff858000000000000",
        "000010bedf40000000000000", "000000080c00000000000000"]

#guard pixels_that_are_read

/-- spec 065 FR9, FR12: strokes at the edges of what can be told apart: a thin line that comes in over the left edge, whose part
beside the edge is drawn by itself; two curves so far out that numbers are a whole pixel apart, where a point on an edge of the box
around a piece is not beside it; and rectangles with dashes, one whose left side begins exactly where the pen can't be seen any more,
and one whose right side ends there. -/
def strokes_at_the_limits : Bool :=
  let moved (x y : Float) : Step := set (·.setTransform 1 0 0 1 x y)
  let bent (width height : Nat) (p q r : FPoint) : List String :=
    rows width height [moved (-11329274) (-11329274), set (·.setLineWidth 2), set (·.setLineJoin "bevel"), quad p q r, stroke]
  rows 2 7 [set (·.setLineWidth 0.5), set (·.setLineCap "square"), lines [(-2, 2), (4, 0)], path (·.closePath), stroke] ==
    ["4e8d", "8b4b", "0000", "0000", "0000", "0000", "0000"] &&
  bent 9 4 ⟨11329277, 11329280⟩ ⟨11329277, 11329270⟩ ⟨11329273, 11329275⟩ ==
    ["ffffff930000000000", "00b5ffbd0000000000", "0056ffd80000000000", "002affec0000000000"] &&
  bent 6 6 ⟨11329277, 11329274⟩ ⟨11329279, 11329280⟩ ⟨11329272, 11329278⟩ ==
    ["0000d0ff1b00", "00008cff5000", "0000b7ff6f00", "80a8ffff7600", "ffffffff3d00", "808080380000"] &&
  rows 45 6 [moved (-268435456) 0, set (·.setMiterLimit 4), set (·.setLineDash [48, 80]), (·.strokeRect 268435488 3 416 416)] ==
    (let row (left right : String) : String := String.join (List.replicate 32 left ++ List.replicate 13 right)
    [row "00" "00", row "00" "00", row "00" "7f", row "00" "80", row "00" "00", row "00" "00"]) &&
  rows 3 3 [moved (-8390718) 0, set (·.setLineWidth 7), set (·.setLineJoin "bevel"), set (·.setLineCap "square"),
      set (·.setLineDash [1, 2]), (·.strokeRect 8390693 2.5 21 13)] == ["ffffff", "ffffff", "ffffff"]

#guard strokes_at_the_limits

/-- What is drawn for a path of an SVG image, in 1024ths of a pixel, with `shape-rendering: crispEdges`. -/
def crisp (width height : Nat) (pen : Skia.Pen) (steps : List Skia.Verb) (dashes : Option Skia.Dashes := none) : List String :=
  let flags : Flags := { style := .stroke { pen with miterLimit := 4 } dashes, isAntialiased := false }
  match flags.drawPath (.ofSteps steps) width height (.scale (1 / 1024) (1 / 1024)) with
  | .ok coats => Skia.Test.written width (Skia.alphas width height coats) Skia.Test.digits
  | .error _ => []

/-- spec 065 FR2, FR9, FR12: strokes without antialiasing: with round joins and square ends, along a curve, in dashes, and around a
rectangle. -/
def crisp_strokes : Bool :=
  crisp 12 10 { width := 2560, join := .round, cap := .square } [.move ⟨2048, 8192⟩, .line ⟨5120, 2048⟩, .line ⟨9216, 7168⟩] ==
    ["000000000000000000000000", "00000000ffff000000000000", "000000ffffffff0000000000", "000000ffffffffff00000000",
      "0000ffffffffffffff000000", "0000ffffff00ffffff000000", "00ffffff000000ffffff0000", "00ffffff00000000ffff0000",
      "ffffff000000000000000000", "0000ff000000000000000000"] &&
  crisp 12 10 { width := 1536 } [.move ⟨1536, 8704⟩, .quad ⟨6144, -6144⟩ ⟨10240, 8704⟩] ==
    ["000000000000000000000000", "00000000ffffffff00000000", "000000ffff0000ff00000000", "000000ff000000ffff000000",
      "0000ffff00000000ff000000", "0000ff0000000000ffff0000", "00ffff000000000000ff0000", "00ffff000000000000ff0000",
      "000000000000000000ff0000", "000000000000000000000000"] &&
  crisp 12 8 { width := 2048 } [.move ⟨1024, 6144⟩, .line ⟨10240, 2048⟩] (Skia.Dashes.of [3072, 1536] 0) ==
    ["000000000000000000000000", "000000000000000000ff0000", "000000000000ffff00ff0000", "0000000000ffffff00000000",
      "0000ffff00ffff0000000000", "00ffffff0000000000000000", "00ff00000000000000000000", "000000000000000000000000"] &&
  (({ style := .stroke { width := 1536 }, isAntialiased := false } : Flags).drawRect ⟨1792, 2048, 8448, 6144⟩ 10 8
      (.scale (1 / 1024) (1 / 1024))).toOption.map (fun coats => Skia.Test.written 10 (Skia.alphas 10 8 coats) Skia.Test.digits) ==
    some ["00000000000000000000", "00ffffffffffffffff00", "00ffffffffffffffff00", "00ffff0000000000ff00", "00ffff0000000000ff00",
      "00ffffffffffffffff00", "00ffffffffffffffff00", "00000000000000000000"]

#guard crisp_strokes

/-- spec 065 FR9, FR12: a stroke without antialiasing that is thinner than a pixel, which Chromium makes a line of a pixel's width with
less alpha, or antialiases if its ends or corners are not the plain ones. -/
def thin_crisp_strokes : Bool :=
  let line : List Skia.Verb := [.move ⟨1024, 6144⟩, .line ⟨8192, 2048⟩]
  crisp 10 8 { width := 640 } line ==
    ["00000000000000000000", "00000000000000000000", "0000000000009f9f0000", "00000000009f00000000", "0000009f9f0000000000",
      "009f9f00000000000000", "00000000000000000000", "00000000000000000000"] &&
  crisp 10 8 { width := 640, cap := .round } line ==
    ["00000000000000000000", "00000000000000242a00", "00000000000d687a0a00", "00000000519136000000", "00003b954d0000000000",
      "0c7e6409000000000000", "2a200000000000000000", "00000000000000000000"] &&
  crisp 12 8 { width := 512 } [.move ⟨1024, 7168⟩, .cubic ⟨17408, 0⟩ ⟨-5120, 0⟩ ⟨11264, 7168⟩] ==
    ["000000000000000000000000", "000000000080800000000000", "000000008000008000000000", "000000000080800000000000",
      "000000000080800000000000", "000000808000008080000000", "008080000000000000808000", "000000000000000000000000"] &&
  -- a pixel wide, which is not thinner; and twice as wide in one direction as in the other
  crisp 10 8 { width := 1024 } line ==
    ["00000000000000000000", "00000000000000000000", "000000000000ffff0000", "00000000ffff00000000", "000000ffff0000000000",
      "00ffff00000000000000", "00000000000000000000", "00000000000000000000"] &&
  ((({ style := .stroke { width := 400 }, isAntialiased := false } : Flags).drawPath
      (.ofSteps [.move ⟨512, 3072⟩, .line ⟨4096, 1024⟩]) 12 4 (.scale (1 / 512) (1 / 1024))).toOption.map fun coats =>
        Skia.Test.written 12 (Skia.alphas 12 4 coats) Skia.Test.digits) ==
    some ["000000000000000000000000", "00000000008d8d8d00000000", "008d8d8d8d00000000000000", "000000000000000000000000"] &&
  ((({ style := .stroke { width := 400 }, isAntialiased := false } : Flags).drawRect ⟨1536, 1536, 7680, 5632⟩ 10 8
      (.scale (1 / 1024) (1 / 1024))).toOption.map fun coats => Skia.Test.written 10 (Skia.alphas 10 8 coats) Skia.Test.digits) ==
    some ["00000000000000000000", "00646464646464640000", "00640000000000640000", "00640000000000640000", "00640000000000640000",
      "00646464646464640000", "00000000000000000000", "00000000000000000000"]

#guard thin_crisp_strokes

/-- What is drawn for a filled path of an SVG image with a matrix, all in 1024ths of a pixel. -/
def imaged (width height : Nat) (m : Skia.Matrix) (steps : List Skia.Verb) : List String :=
  let small (x : Float32) : Float32 := x / 1024
  let m : Skia.Matrix := { sx := small m.sx, kx := small m.kx, tx := small m.tx, ky := small m.ky, sy := small m.sy, ty := small m.ty }
  let path : Skia.Path := .ofSteps steps
  let coats := if isLeftOut path .fill then .ok #[] else ({} : Flags).drawPath path width height m
  match coats with
  | .ok coats => Skia.Test.written width (Skia.alphas width height coats) Skia.Test.digits
  | .error _ => []

/-- spec 065 FR2, FR12, FR13: a path is asked whether it is convex when it is recorded: this one is, and the matrix puts all of it on
one line, where a path that is asked then draws nothing. -/
def convex_before_the_matrix : Bool :=
  let steps : List Skia.Verb := [.move ⟨25600, 48128⟩, .line ⟨38912, 45056⟩, .quad ⟨20480, 54272⟩ ⟨25572, 48128⟩]
  imaged 4 6 { sx := 2, kx := -2, tx := 15516, ky := -3, sy := 3, ty := -18744 } steps ==
    ["00000200", "00030400", "00080000", "05000000", "00000000", "00000000"]

#guard convex_before_the_matrix

/-- spec 065 FR2, FR12, FR13: what a page draws of a filled path that has no height at all, which is nothing, although a matrix
gives it one, and of a path that is a thousandth of a pixel high. -/
def flat_paths_are_left_out : Bool :=
  let curve (y : Float32) : List Skia.Verb := [.move ⟨1022, 1024⟩, .quad ⟨713, y⟩ ⟨781, 1024⟩]
  let drawn (y : Float32) : List String :=
    (imaged 6 9 { sx := 3, kx := 1, tx := 1619, ky := -2, sy := 2, ty := 3008 } (curve y)).drop 3
  (drawn 1024).all (· == "000000000000") && (drawn 1025).head? == some "000000000509" &&
    !isLeftOut (.ofSteps (curve 1024)) (.stroke { width := 1 })

#guard flat_paths_are_left_out

end Raster.Blink.CanvasTest

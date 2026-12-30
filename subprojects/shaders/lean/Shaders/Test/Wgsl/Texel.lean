import Shaders.Wgsl.Sample

/-!
# Tests of texels

Texels as they are stored and read (WGSL §6.6.1), and the texels that a coordinate selects.
-/

namespace Shaders.Test.Wgsl.Texel

open Shaders.Wgsl Raster.Real

/-! ## Texels -/

/-- The number that is taken for a scalar. -/
def taken : Approx → Rat
  | .float (.finite x) _ _ => x.toRat
  | .int n _ _ => n
  | _ => -99

/-- A format, bits, and what a shader reads of them. -/
def reads : List (TexelFormat × Nat × List Rat) := [
    (.rgba8uint, 0x04030201, [1, 2, 3, 4]), (.rgba8sint, 0x04FF8001, [1, -128, -1, 4]), (.bgra8unorm, 0xFF0000FF, [0, 0, 1, 1]), (.r8unorm, 0xFF, [1, 0, 0, 1]), (.rg8snorm, 0x8081, [-1, -1, 0, 1]),
    (.r16snorm, 0x8000, [-1, 0, 0, 1]), (.rg16float, 0xC0003C00, [1, -2, 0, 1]), (.r32sint, 0xFFFFFFFF, [-1, 0, 0, 1]), (.r32float, 0x3FC00000, [3 / 2, 0, 0, 1]),
    (.rgb10a2uint, 0xC0100401, [1, 1, 1, 3]), (.rgb10a2unorm, 0xFFFFFFFF, [1, 1, 1, 1]),
    -- 11 bits with 6 of fraction, twice, and 10 bits with 5: 1, 2 and 1/2.
    (.rg11b10ufloat, 0x3C0 + 0x400 <<< 11 + 0x1C0 <<< 22, [1, 2, 1 / 2, 1]), (.rgba16uint, 0x0004000300020001, [1, 2, 3, 4])
  ]

/-- Every channel format of the table. -/
def channels : List ChannelLayout := Gen.channelFormats

/-- spec 067 FR8: texels have the values that §6.6.1 gives them, and channels that are missing are 0, 0 and 1. -/
def texels_are_read : Bool := reads.all fun (format, bits, all) => ((TexelFormatLayout.ofFormat format).read (.bits bits)).map taken = all

#guard texels_are_read

/-- spec 067 FR8: what a shader reads of a channel becomes the same bits again, but for the two numbers that -1 has in `8snorm` and in `16snorm`, and for what is no number. -/
def texels_go_around : Bool := channels.all fun c =>
  let count := min (2 ^ c.bits) 4096
  (List.range count).all fun i =>
    let bits := if c.bits ≤ 12 then i else i * (2 ^ c.bits / count) + i % 7
    let code := c.codeOf bits
    let isLeast : Bool := match c.stored, c.loaded with | .integer low _, .over _ => low < 0 ∧ code = low | _, _ => false
    let goesBack : Bool := match c.load (.point code) with
      | .float (.finite x) _ _ => (c.store (.ofFloat x)).value = (if isLeast then code + 1 else if x = 0 then 0 else code)
      | x => (c.store x).value = code
    c.bitsOf code = bits && ((c.number? code).isNone || goesBack)

#guard texels_go_around

/-- A channel format, a number that is written, and the integers in order between which its bits are. -/
def writes : List (ChannelFormat × Approx × Code) := [
    (.«8unorm», .ofFloat 2, .point 255), (.«8unorm», .ofFloat (-1), .point 0), (.«8unorm», .ofFloat (twoTo (-1)), ⟨128, 127, 128⟩), (.«8snorm», .ofFloat (-2), .point (-127)),
    (.«8uint», .ofInt 300, .point 255), (.«8sint», .ofInt (-300), .point (-128)), (.«16uint», .int 5 3 9, ⟨5, 3, 9⟩), (.«32sint», .ofInt (-1), .point (-1)),
    (.«2unorm», .float (.finite 1) none none, ⟨3, 0, 3⟩), (.«16float», .ofFloat 1, .point 0x3C00), (.«16float», .ofFloat (1 + twoTo (-12)), ⟨0x3C00, 0x3C00, 0x3C01⟩),
    (.«16float», .ofFloat (twoTo (-24)), ⟨1, 0, 1⟩), (.«10float», .ofFloat (-5), .point 0), (.«11float», .ofFloat 1, .point 0x3C0), (.«11float», .ofFloat (twoTo 17), ⟨0x7BF, 0x7BF, 0x7C0⟩)
  ]

/-- spec 067 FR8, FR13: numbers are stored as §6.6.1 says, and one between two that can be stored is either of them. -/
def texels_are_written : Bool := writes.all fun (format, x, code) => (ChannelLayout.of? format).any fun c => c.store x = code

#guard texels_are_written

/-! ## Which texels are selected -/

/-- spec 067 FR9: the address modes go on beyond both ends of a grid as WebGPU §7.1.1 says. -/
def modes_wrap : Bool :=
  let all (mode : AddressMode) : List Int := (Sampling.numbersFrom (-4) 10).map (mode.wrap 3)
  all .clampToEdge = [0, 0, 0, 0, 0, 1, 2, 2, 2, 2] ∧ all .«repeat» = [2, 0, 1, 2, 0, 1, 2, 0, 1, 2] ∧ all .mirrorRepeat = [2, 2, 1, 0, 0, 1, 2, 2, 1, 0]

#guard modes_wrap

/-- spec 067 FR9: on every edge of a cube the texel beside it is one of the next face, and going back over the same edge leads to where one was. Over no corner there is one. -/
def cubes_have_no_seams : Bool :=
  [1, 2, 4].all fun (n : Nat) => (List.range 6).all fun face => (List.range n).all fun i =>
    let last : Int := (n : Int) - 1
    let i : Int := i
    [((-1, i), (0, i)), ((last + 1, i), (last, i)), ((i, -1), (i, 0)), ((i, last + 1), (i, last))].all fun ((x, y), (x', y')) =>
      match Sampling.across n face x y with
      | none => false
      | some (g, u, v) => g ≠ face ∧ 0 ≤ u ∧ u < n ∧ 0 ≤ v ∧ v < n ∧
        -- One of the four steps from there comes back.
        [(u - 1, v), (u + 1, v), (u, v - 1), (u, v + 1)].any fun (a, b) => Sampling.across n g a b = some (face, x', y')

#guard cubes_have_no_seams

/-- spec 067 FR9: the six axes go through the middle of the faces +X, -X, +Y, -Y, +Z, -Z, and what is right of and below the middle is where the picture of WebGPU §6.2.1 has it. -/
def faces_are_in_their_order : Bool :=
  let through (x y z : Int) : List (Nat × Bool × Bool) :=
    (Sampling.throughFaces [.point (x : Dyadic), .point (y : Dyadic), .point (z : Dyadic)]).map fun (i, u, v) => (i, decide (twoTo (-1) < u.middle), decide (twoTo (-1) < v.middle))
  ([(9, 0, 0), (-9, 0, 0), (0, 9, 0), (0, -9, 0), (0, 0, 9), (0, 0, -9)].map fun (x, y, z) => through x y z) =
    [[(0, false, false)], [(1, false, false)], [(2, false, false)], [(3, false, false)], [(4, false, false)], [(5, false, false)]] ∧
  through 9 (-1) (-1) = [(0, true, true)] ∧ through (-9) (-1) 1 = [(1, true, true)] ∧ through 1 9 1 = [(2, true, true)] ∧ through 1 (-9) (-1) = [(3, true, true)] ∧
  through 1 (-1) 9 = [(4, true, true)] ∧ through (-1) (-1) (-9) = [(5, true, true)]

#guard faces_are_in_their_order

end Shaders.Test.Wgsl.Texel

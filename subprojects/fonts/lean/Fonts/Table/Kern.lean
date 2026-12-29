import Fonts.Gen.Kern

/-!
# `kern`: kerning

How the table is stored (OpenType, "kern — Kerning"). Apple has other versions and formats of it, which are not here.
-/

namespace Fonts.Kern

/-- What the bits of `KernSubtableHeader.coverage` say (`kern#`). -/
structure KernCoverage where
  horizontal : Bool
  minimum : Bool
  crossStream : Bool
  /-- The values take the place of what the subtables before gave. -/
  override : Bool
  format : Nat
deriving DecidableEq, Inhabited

def KernCoverage.of (coverage : Nat) : KernCoverage :=
  let bit := coverage.testBit
  { horizontal := bit CoverageBit.horizontal, minimum := bit CoverageBit.minimum, crossStream := bit CoverageBit.crossStream,
    override := bit CoverageBit.override, format := coverage / 2 ^ CoverageBit.format.1 }

/-- The class values that follow a `KernClassTable`: a `uint16` for each of its glyphs. -/
def KernClassTable.values (t : KernClassTable) (b : Bytes) : Read (Elems Nat) := Elems.of uint16 b 4 t.nGlyphs

end Fonts.Kern

import Fonts.Gen.MathTable

/-!
# `MATH`: how formulas are set

What the page of the table has in prose. How it is stored is in `Fonts.Gen.MathTable`. -/

namespace Fonts.MathTable

/-- `GlyphPart.partFlags`: the part can be left out or repeated. "0xFFFE Reserved". -/
def EXTENDER_FLAG : Nat := 0x0001

end Fonts.MathTable

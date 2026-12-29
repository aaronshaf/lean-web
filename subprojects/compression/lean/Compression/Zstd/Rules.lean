import Compression.Gen.Zstd.Tables

/-!
# Where RFC 8878 and the reference decoder part (spec 062 FR13)
-/

namespace Compression.Zstd

/-- What a decoder does where the text and the reference decoder are not the same. -/
structure Rules where
  /-- The longest code of a Huffman tree. "This specification limits the maximum code length to 11 bits" (§4.2.1), and the
  reference decoder takes 12. -/
  depth : Nat
  /-- How many symbols the distribution of a tree's weights may have, when its accuracy log is 5 and when it is 6. "If the
  number of symbols decoded is not equal to the expected, the header should be considered corrupt" (§4.1.1), and weights are
  from 0 to 11. The reference decoder takes as many as it has memory for. -/
  weights : Nat × Nat
  /-- Whether a block reaches the dictionary when it begins before Window_Size bytes are decoded, and all of it does. The text
  says it of each sequence: "As long as the amount of data decoded from this frame is less than or equal to Window_Size" (§5). -/
  dictionaryByBlock : Bool
  /-- How many symbols of a distribution have a probability, at least: "Note that there must be two or more symbols with nonzero
  probability" (§4.1.1), and the mode of a table that has one "must not be used when only one symbol is present"
  (§3.1.1.3.2.1). The reference decoder takes one symbol. -/
  symbols : Nat
  /-- Whether a dictionary may be one of raw content with fewer than eight bytes, or have the identifier 0. The text says of the
  former that "they must be at least 8 bytes", and "Dictionary_ID can be any value, except 0" (§5). The reference decoder takes
  both. -/
  anyDictionary : Bool
  /-- The largest offset code: "Offset codes are values ranging from 0 to N. A decoder is free to limit its maximum supported value for N.
  Support for values of at least 22 is recommended. At the time of this writing, the reference decoder supports a maximum N value of 31"
  (§3.1.1.3.2.1.1). "That expected number of symbols never exceeds 256" (§4.1.1), so without such a limit it is 255, and an offset that
  goes beyond the window is an error where it is used. -/
  offsetCode : Nat
deriving Repr, DecidableEq

/-- What RFC 8878 says. -/
def Rules.standard : Rules :=
  { depth := Gen.Zstd.mostTreeDepth, weights := (12, 12), dictionaryByBlock := false, symbols := 2, anyDictionary := false,
    offsetCode := Gen.Zstd.mostSymbols - 1 }

/-- What the reference decoder does, since its version 1.6, but for three things that it lets through and that are errors by these
rules too: a stream of literals that is not used up, an offset beyond Window_Size into the frame's own content, and the
description of a table that goes on after its block. What it lets through of the first depends on its processor, and of the
second on what its memory has. -/
def Rules.reference : Rules :=
  { depth := 12, weights := (92, 12), dictionaryByBlock := true, symbols := 1, anyDictionary := true,
    offsetCode := Gen.Zstd.mostOffsetCode }

end Compression.Zstd

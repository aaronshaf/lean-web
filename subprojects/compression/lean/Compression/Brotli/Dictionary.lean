import Compression.Gen.Brotli.Code
import Compression.Gen.Brotli.Dictionary
import Compression.Gen.Brotli.Transforms

/-!
# The static dictionary (RFC 7932 §8)
-/

namespace Compression.Brotli

/-- "The static dictionary word for a <length, distance> pair", before its transformation: `length` is one that has words, and
`index` less than their number. -/
def word (length index : Nat) : List UInt8 := (Gen.Brotli.words[length]?.getD (.leaf 0)).get length index

/-- A function of the text in C, on a word. -/
def inPlace (f : ByteArray → (word_len : Nat) → ByteArray) (word : List UInt8) : List UInt8 :=
  (f word.toByteArray word.length).data.toList

/-- An elementary transformation by its value in appendix B: "0 for Identity, 1 for FermentFirst, 2 for FermentAll, 3 to 11 for
OmitFirst1 to OmitFirst9, and 12 to 20 for OmitLast1 to OmitLast9". The last ones leave the "empty string if length(word) < k". -/
def elementary (t : Nat) (word : List UInt8) : List UInt8 :=
  if t = 0 then word
  else if t = 1 then inPlace Gen.Brotli.FermentFirst word
  else if t = 2 then inPlace Gen.Brotli.FermentAll word
  else if t < 12 then word.drop (t - 2)
  else word.take (word.length - (t - 11))

/-- "transform_i(word) = prefix_i + T_i(word) + suffix_i", if there is a transformation `i`. -/
def transform? (i : Nat) (word : List UInt8) : Option (List UInt8) :=
  match Gen.Brotli.transforms[i]? with
  | some (pre, t, post) => some (pre ++ elementary t word ++ post)
  | none => none

end Compression.Brotli

import Compression.Gen.Brotli.Dictionary
import Compression.Gen.Brotli.Transforms

/-!
# The static dictionary (RFC 7932 §8)
-/

namespace Compression.Brotli

/-- "The static dictionary word for a <length, distance> pair", before its transformation: `length` is one that has words, and
`index` less than their number. -/
def word (length index : Nat) : List UInt8 := (Gen.Brotli.words[length]?.getD (.leaf 0)).get length index

/-- FermentFirst: what the C function `Ferment` of the text does at the beginning of a word. -/
def fermentFirst : List UInt8 → List UInt8
  | [] => []
  | a :: rest =>
    if a < 192 then (if 97 ≤ a && a ≤ 122 then a ^^^ 32 else a) :: rest
    else if a < 224 then match rest with
      | b :: rest => a :: (b ^^^ 32) :: rest
      | [] => [a]
    else match rest with
      | b :: c :: rest => a :: b :: (c ^^^ 5) :: rest
      | rest => a :: rest

/-- FermentAll: the same, and again after the one, two or three bytes that it has done. -/
def fermentAll : List UInt8 → List UInt8
  | [] => []
  | a :: rest =>
    if a < 192 then (if 97 ≤ a && a ≤ 122 then a ^^^ 32 else a) :: fermentAll rest
    else if a < 224 then match rest with
      | b :: rest => a :: (b ^^^ 32) :: fermentAll rest
      | [] => [a]
    else match rest with
      | b :: c :: rest => a :: b :: (c ^^^ 5) :: fermentAll rest
      | rest => a :: rest

/-- An elementary transformation by its value in appendix B: "0 for Identity, 1 for FermentFirst, 2 for FermentAll, 3 to 11 for
OmitFirst1 to OmitFirst9, and 12 to 20 for OmitLast1 to OmitLast9". The last ones leave the "empty string if length(word) < k". -/
def elementary (t : Nat) (word : List UInt8) : List UInt8 :=
  if t = 0 then word
  else if t = 1 then fermentFirst word
  else if t = 2 then fermentAll word
  else if t < 12 then word.drop (t - 2)
  else word.take (word.length - (t - 11))

/-- "transform_i(word) = prefix_i + T_i(word) + suffix_i", if there is a transformation `i`. -/
def transform? (i : Nat) (word : List UInt8) : Option (List UInt8) :=
  match Gen.Brotli.transforms[i]? with
  | some (pre, t, post) => some (pre ++ elementary t word ++ post)
  | none => none

end Compression.Brotli

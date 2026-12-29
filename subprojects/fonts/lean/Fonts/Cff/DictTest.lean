import Fonts.Cff.Test

/-!
# DICTs, and what they lead to: FDSelect, charsets, encodings and INDEXes
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- spec 064 FR2: the two examples of Adobe #5176 (§4), and what CFF2 says of a point alone, of nothing, and of zeros before a
number. -/
theorem decimals :
    (∀ isCff2, (real isCff2 [0xE2, 0xA2, 0x5F]).toOption = some (-2.25, 3) ∧
      (real isCff2 [0x0A, 0x14, 0x05, 0x41, 0xC3, 0xFF]).toOption = some (0.000140541, 6) ∧
      (real isCff2 [0xAF]).toOption = some (0, 1) ∧ (real isCff2 [0xFF]).toOption = some (0, 1) ∧
      (real isCff2 [0x2A, 0xFF]).toOption = some (2, 2) ∧ (real isCff2 [0x1B, 0x2F]).toOption = some (100, 2) ∧
      fault (real isCff2 [0xF5]) = some (.broken "a real number that goes on after its end") ∧
      fault (real isCff2 [0x12]) = some (.broken "a real number without an end") ∧
      fault (real isCff2 [0x1B, 0xFF]) = some (.broken "a real number that is none")) ∧
    -- `05`, `E5` and `1E05`
    fault (real true [0x05, 0xFF]) = some (.broken "a real number with a 0 before it") ∧
    fault (real true [0xB5, 0xFF]) = some (.broken "an exponent without a number") ∧
    fault (real true [0x1B, 0x05, 0xFF]) = some (.broken "a real number that is none") ∧
    (real false [0x05, 0xFF]).toOption = some (5, 2) ∧ (real false [0xB5, 0xFF]).toOption = some (0, 2) ∧
    (real false [0x1B, 0x05, 0xFF]).toOption = some (100000, 3) := by
  decide +kernel

/-- spec 064 FR2: an operator that is twice in a DICT counts the last time in `CFF `, and is refused in CFF2. -/
theorem operators_that_are_twice :
    let twice (operator : UInt8) : Bytes := window [n 1, operator, n 2, operator]
    ((Dict.read false (twice 10)).toOption.bind (·.get? 10)) = some #[2] ∧
    fault (Dict.read true (twice 10)) = some (.broken "an operator that is twice in a DICT") := by
  decide +kernel

/-- spec 064 FR1, FR2: an operator that CFF2 does not have is ignored, however often it is there (`cff2#dict-data`). -/
theorem operators_that_cff2_does_not_have :
    let read (isCff2 : Bool) := (Dict.read isCff2 (window [n 1, 20, n 2, 20, n 3, 10])).toOption
    (read true).map (·.map (·.1)) = some [10] ∧ (read true).bind (·.get? 10) = some #[3] ∧
    (read false).bind (·.get? 20) = some #[2] ∧ (read false).bind (·.get? 10) = some #[3] := by
  decide +kernel

/-- spec 064 FR1, FR2: an operator of another DICT is ignored where CFF2 does not have it, which the text leaves open: here a FontMatrix
of 0.002 in a FontDICT. It can not be there twice either. -/
theorem operators_of_another_dict :
    let double : List UInt8 := [30, 0xA0, 0x02, 0xFF, n 0, n 0, 30, 0xA0, 0x02, 0xFF, n 0, n 0, 12, 7]
    let get (fontDict : List UInt8) := glyphAt (cff2 [[], longer] (fontDict := fontDict)) #[0] 1
    (get double).toOption = (get []).toOption ∧ (get []).toOption.isSome ∧
    fault (get (double ++ double)) = some (.broken "an operator that is twice in a DICT") := by
  decide +kernel

/-- spec 064 FR2: the ranges of FDSelect begin with glyph 0, are in order, and end where the glyphs do (Adobe #5176 §19). -/
theorem ranges_of_glyphs :
    let read (firsts : List Nat) (sentinel : Nat) := FontSelect.ofRanges firsts.length sentinel 5 fun k => .ok (firsts[k]!, k)
    let select (firsts : List Nat) := (List.range 5).map fun g => ((read firsts 5).bind (·.get g)).toOption
    select [0] = List.replicate 5 (some 0) ∧ select [0, 3] = [some 0, some 0, some 0, some 1, some 1] ∧
    select [0, 1, 2, 3, 4] = [some 0, some 1, some 2, some 3, some 4] ∧
    fault (read [0, 3] 6) = some (.broken "a sentinel that is not the number of glyphs") ∧
    ∀ firsts ∈ [[1, 3], [0, 3, 3], [0, 3, 2], [0, 5], []],
      fault (read firsts 5) = some (.broken "ranges of glyphs that are not in order") := by
  decide +kernel

/-- spec 064 FR2: the predefined charsets, and the two formats with ranges, the last of which can go on beyond the glyphs (Adobe
#5176 §13). A font with CIDs has no predefined one. -/
theorem formats_of_charsets :
    let get (count offset : Nat) (bytes : List UInt8) (others : Dict := []) := Table.charset {
      (default : Table) with
      bytes := window (0 :: 0 :: 0 :: bytes), top := (15, #[(offset : Rat)]) :: others
      charStrings := { (default : Index) with count } }
    (get 5 3 ([1] ++ words [10] ++ [1] ++ words [20] ++ [5])).toOption = some #[0, 10, 11, 20, 21] ∧
    (get 5 3 ([2] ++ words [10, 1, 20, 5])).toOption = some #[0, 10, 11, 20, 21] ∧
    (get 3 3 ([0] ++ words [7, 9])).toOption = some #[0, 7, 9] ∧
    fault (get 3 3 [3]) = some (.broken "an unknown format of a charset") ∧
    (get 3 0 []).toOption = some #[0, 1, 2] ∧ (get 3 1 []).toOption = some #[0, 1, 229] ∧
    (get 3 2 []).toOption = some #[0, 1, 231] ∧
    fault (get 3 0 [] [(0x0C1E, #[1, 2, 0])]) = some (.broken "a CIDFont with a charset of names") := by
  decide +kernel

/-- The codes that have a glyph, by an encoding at 11, which `operator` names. The font has the glyphs `.notdef`, `A`, `B` and `C`; their
charset is at 4. -/
def codes (bytes : List UInt8) (operator : Dict := [(16, #[11])]) (others : Dict := []) : Read (List (Nat × Nat)) := do
  let glyphs ← Table.encoding {
    (default : Table) with
    bytes := window ([0, 0, 0, 0, 0] ++ words [34, 35, 36] ++ bytes), top := operator ++ (15, #[4]) :: others
    charStrings := { (default : Index) with count := 4 } }
  return (glyphs.toList.zipIdx.filter (·.1 ≠ 0)).map fun (glyph, code) => (code, glyph)

/-- spec 064 FR1: the glyph of each code (Adobe #5176 §12), by an array and by ranges. Codes beyond the glyphs or beyond 255 are for
nothing. -/
theorem formats_of_encodings :
    (codes [0, 2, 80, 70]).toOption = some [(70, 2), (80, 1)] ∧
    (codes [0, 5, 80, 70, 60, 50, 40]).toOption = some [(60, 3), (70, 2), (80, 1)] ∧
    (codes [1, 2, 70, 0, 50, 1]).toOption = some [(50, 2), (51, 3), (70, 1)] ∧ (codes [1, 1, 254, 2]).toOption = some [(254, 1), (255, 2)] ∧
    fault (codes [2, 0]) = some (.broken "an unknown format of an encoding") := by
  decide +kernel

/-- spec 064 FR1: the last glyph of a code counts, also one that a supplement adds (Adobe #5176 §12), and a supplement names glyphs of the
font. -/
theorem supplements_of_encodings :
    (codes [0, 2, 70, 70]).toOption = some [(70, 2)] ∧
    (codes ([0x80, 2, 80, 70, 2, 70] ++ words [36] ++ [90] ++ words [34])).toOption = some [(70, 3), (80, 1), (90, 1)] ∧
    (codes ([0x81, 1, 70, 1, 1, 90] ++ words [34])).toOption = some [(70, 1), (71, 2), (90, 1)] ∧
    fault (codes ([0x80, 0, 1, 70] ++ words [99])) = some (.broken "a code for a glyph that is not in the font") := by
  decide +kernel

/-- spec 064 FR1: a predefined encoding is one of names (Adobe #5176 §12), and the Standard Encoding is that of a font that says none. -/
theorem standard_encoding : (codes [] []).toOption = some [(65, 1), (66, 2), (67, 3)] := by
  decide +kernel

/-- spec 064 FR1: the Standard Encoding by its number. -/
theorem standard_encoding_by_number : (codes [] [(16, #[0])]).toOption = some [(65, 1), (66, 2), (67, 3)] := by
  decide +kernel

/-- spec 064 FR1: the Expert Encoding by its number. It has none of these three glyphs. -/
theorem expert_encoding : (codes [] [(16, #[1])]).toOption = some [] := by
  decide +kernel

/-- spec 064 FR1: a font with CIDs has no encoding, whatever it says (Adobe #5176 §12). -/
theorem encoding_of_a_cid_font : (codes [0, 1, 70] [(16, #[11])] [(0x0C1E, #[1, 2, 0])]).toOption = some [] := by
  decide +kernel

/-- spec 064 FR1, FR2: the offsets of an INDEX begin with 1 and go up (Adobe #5176 §5). -/
theorem offsets_of_an_index :
    let get (offsets : List UInt8) := do
      let (i, _) ← Index.read false (window (words [1] ++ [1] ++ offsets ++ [7, 8, 9])) 0
      return (← i.get 0).toByteArray.data.toList
    (get [1, 3]).toOption = some [7, 8] ∧ (get [2, 3]).toOption = some [8] ∧ (get [2, 2]).toOption = some [] ∧
    ∀ offsets ∈ [[0, 3], [3, 2]], fault (get offsets) = some (.broken "the offsets of an INDEX are not in order") := by
  decide +kernel

end Fonts.Cff.Test

import Compression.Brotli.Laws

/-!
# Tests of Brotli

Small streams that the kernel decodes, written field by field.
-/

namespace Compression.Brotli.Test

/-- The bytes of a stream with these fields, each a number and how many bits it has: "Data elements […] are packed into bytes in
order of increasing bit number within the byte", and numbers "starting with the least-significant bit of the data element"
(RFC 7932 §1.5.1). -/
def stream (fields : List (Nat × Nat)) : ByteArray :=
  let (n, size) := fields.foldr (fun (n, size) (rest, all) => (n + rest * 2 ^ size, size + all)) (0, 0)
  ⟨((List.range ((size + 7) / 8)).map fun i => (n / 2 ^ (8 * i)).toUInt8).toArray⟩

/-- A window of 64 KiB and a last meta-block of `length` bytes, up to its prefix codes: one block type for each category, no
postfix bits and no direct distances, a context mode of 0, and one tree for literals and for distances. -/
def begin (length : Nat) : List (Nat × Nat) :=
  [(0, 1), (1, 1), (0, 1), (0, 2), (length - 1, 16), (0, 3), (0, 6), (0, 2), (0, 2)]

/-- A simple prefix code for up to three symbols of an alphabet whose symbols are written in `bits` bits. -/
def simple (bits : Nat) (symbols : List Nat) : List (Nat × Nat) := (1, 2) :: (symbols.length - 1, 2) :: symbols.map ((·, bits))

/-- What a stream decodes to: how it ends, and the output. -/
def ending (fields : List (Nat × Nat)) (rules : Rules := .standard) (known : String := "") : End Error × String :=
  let d := decode (stream fields) {} rules known.toUTF8
  (d.ended, String.ofList (d.output.toList.map fun b => Char.ofNat b.toNat))

/-- spec 062 FR1: two literals, and a copy of six bytes from two before, which overlaps itself. -/
theorem a_copy_may_overlap_itself :
    ending (begin 8 ++ simple 8 [97, 98] ++ simple 10 [148] ++ simple 6 [16] ++ [(0, 1), (1, 1), (1, 1)]) =
      (.done, "abababab") := by
  decide +kernel

/-- spec 062 FR10: the first word of the static dictionary, as it is, and with the transformation 5, whose suffix is " the ". -/
theorem words_of_the_dictionary :
    ending (begin 4 ++ simple 8 [0] ++ simple 10 [130] ++ simple 6 [16] ++ [(0, 1)]) = (.done, "time") ∧
    ending (begin 9 ++ simple 8 [0] ++ simple 10 [130] ++ simple 6 [36] ++ [(1028, 11)]) = (.done, "time the ") := by
  decide +kernel

/-- spec 062 FR10: metadata are "not part of the uncompressed data or the sliding window" (§9.2). -/
theorem metadata_is_skipped :
    ending [(0, 1), (0, 1), (3, 2), (0, 1), (1, 2), (2, 8), (0, 1), (42, 8), (43, 8), (44, 8), (3, 2)] = (.done, "") := by
  decide +kernel

/-- spec 062 FR9: an LZ77 dictionary (RFC 9841 §3.2). The copy of four bytes from two before the beginning goes on in the output,
which the reference decoder refuses. The other stream is a test of google/brotli's, whose dictionary is all of its text. -/
theorem copies_from_a_dictionary :
    let fields := begin 4 ++ simple 8 [0] ++ simple 10 [130] ++ simple 6 [16] ++ [(1, 1)]
    ending fields (known := "ab") = (.done, "abab") ∧
    ending fields .reference "ab" = (.error .dictionaryEnd, "") ∧
    let text := "kot lomom kolol slona\n".toUTF8
    decode ⟨#[0xa1, 0xa8, 0x00, 0xc0, 0x2f, 0x01, 0x10, 0xc4, 0x44, 0x09, 0x00]⟩ {} .reference text = ⟨text, 11, .done⟩ := by
  decide +kernel

/-- spec 062 FR2, FR9: a window above the limit, a large window (RFC 9841 §6) by the rules, and the sizes of its distance
alphabet, which are those that the reference decoder computes. -/
theorem windows_above_the_limit_are_refused :
    let small := stream [(0, 1), (3, 2)]
    let large := stream [(17, 8), (30, 6), (3, 2)]
    decode small { window := some 65520 } = ⟨.empty, 1, .done⟩ ∧
    decode small { window := some 65519 } = ⟨.empty, 1, .limit .window⟩ ∧
    decode large = ⟨.empty, 0, .error .windowBits⟩ ∧
    decode large {} .shared = ⟨.empty, 2, .done⟩ ∧ decode large {} .referenceLarge = ⟨.empty, 2, .done⟩ ∧
    decode large { window := some (2 ^ 24) } .shared = ⟨.empty, 2, .limit .window⟩ := by
  decide +kernel

/-- spec 062 FR9: the sizes of the distance alphabets of large windows (RFC 9841 §6). Those of the reference decoder are what its
function `BrotliCalculateDistanceCodeLimit` gives. With three postfix bits and 32 direct distances the last group is cut. -/
theorem large_windows_have_their_distances :
    let size (rules : Rules) (npostfix ndirect : Nat) := (distanceAlphabet (.ofBits 30 rules.largeWindow) npostfix ndirect).size
    [(0, 0), (0, 1), (0, 15), (1, 0), (2, 16), (3, 32), (3, 120)].map (fun (npostfix, ndirect) =>
      (size .referenceLarge npostfix ndirect, size .shared npostfix ndirect)) =
      [(74, 138), (74, 138), (88, 152), (128, 256), (244, 500), (456, 972), (544, 1056)] ∧
    size .standard 3 32 = 432 := by
  decide +kernel


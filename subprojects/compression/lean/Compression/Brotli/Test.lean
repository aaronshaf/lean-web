import Compression.Brotli.Laws
import Compression.Test

/-!
# Tests of Brotli

Small streams that the kernel decodes, written field by field.
-/

namespace Compression.Brotli.Test

open Compression.Test (stream)

/-- A window of 64 KiB and a last meta-block of `length` bytes, up to its prefix codes: one block type for each category, no
postfix bits and no direct distances, a context mode of 0, and one tree for literals and for distances. -/
def begin (length : Nat) : List (Nat × Nat) :=
  [(0, 1), (1, 1), (0, 1), (0, 2), (length - 1, 16), (0, 3), (0, 6), (0, 2), (0, 2)]

/-- A simple prefix code for up to three symbols of an alphabet whose symbols are written in `bits` bits. -/
def simple (bits : Nat) (symbols : List Nat) : List (Nat × Nat) := (1, 2) :: (symbols.length - 1, 2) :: symbols.map ((·, bits))

/-- What a stream decodes to: how it ends, and the output. -/
def ending (fields : List (Nat × Nat)) (rules : Rules := .standard) (known : String := "") : End Error × String :=
  let d := decode (stream fields) {} rules (known.toUTF8 : ByteArray)
  (d.ended, String.ofList (d.output.toList.map fun b => Char.ofNat b.toNat))

/-- spec 062 FR1: two literals, and a copy of six bytes from two before, which overlaps itself. -/
theorem a_copy_of_brotli_may_overlap_itself :
    ending (begin 8 ++ simple 8 [97, 98] ++ simple 10 [148] ++ simple 6 [16] ++ [(0, 1), (1, 1), (1, 1)]) =
      (.done, "abababab") := by
  decide +kernel

/-- A header for `length` bytes with two block types of one category of symbols, whose first block has one symbol: `distances`
says that these are the distances, and otherwise they are the commands. The next block has the type that the symbol `next` says
and one symbol, for which only the extra bits of its count are read, two zeros. Then come the codes of `literals`, `commands` and
distances, of which there is only "last distance", and of commands one for each block type. -/
def twoTypes (length : Nat) (distances : Bool) (next : Nat) (literals : List Nat) (commands : List (List Nat)) :
    List (Nat × Nat) :=
  let two : List (Nat × Nat) := (1, 4) :: simple 2 [next] ++ simple 5 [0] ++ [(0, 2)]
  [(0, 1), (1, 1), (0, 1), (0, 2), (length - 1, 16), (0, 1)] ++ (if distances then (0, 1) :: two else two ++ [(0, 1)]) ++
    [(0, 6), (0, 2), (0, 2)] ++ simple 8 literals ++ (if literals.length = 4 then [(0, 1)] else []) ++
    commands.flatMap (simple 10) ++ simple 6 [0]

/-- spec 062 FR1: a stream in which erratum 6977 of RFC 7932 matters, which is not verified. There are two types of blocks of
distances, and the first block has one distance, the last one: 4. The second command has an implicit distance. By the erratum, and
by §10, that reads no block switch; by §9.3 as it stands it would, because the count is zero, and the stream would be another one.
The third command has a distance of the second type. The reference decoder decodes it like this. -/
theorem erratum_of_brotli :
    let fields := twoTypes 12 true 1 [97, 98, 99, 100] [[162, 0, 128]] ++
      -- "abcd" and four bytes from 4 before; two more without a distance; and two after the block switch.
      [(0, 1), (0, 2), (2, 2), (1, 2), (3, 2)] ++ [(1, 1), (0, 1)] ++ [(3, 2), (0, 2)]
    ending fields = (.done, "abcdabcdabcd") ∧ ending fields .reference = (.done, "abcdabcdabcd") ∧
    -- The suite `compression/vectors` has the same stream.
    stream fields = ⟨#[0x62, 0x01, 0x80, 0x88, 0x02, 0x00, 0x40, 0x87, 0x89, 0x8D, 0x91, 0x49, 0x51, 0x00, 0x00, 0x24, 0x00, 0xD8,
      0x0D]⟩ := by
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

/-- spec 062 FR7: a stream for each thing that makes one malformed, and what comes out before. A copy over the end of the LZ77
dictionary is in `copies_from_a_dictionary`. A block of the only type of its category has 2^24 symbols, so a stream with more is
too long for this test, which asks for the next block when none are left. -/
theorem every_error_of_brotli_has_a_stream :
    let error (fields : List (Nat × Nat)) := ending fields
    error [(17, 8)] = (.error .windowBits, "") ∧
    error [(0, 1), (0, 1), (3, 2), (1, 1)] = (.error .reserved, "") ∧
    error [(0, 1), (0, 1), (3, 2), (0, 1), (2, 2), (5, 8), (0, 8)] = (.error .metadataLength, "") ∧
    error [(0, 1), (1, 1), (0, 1), (1, 2), (5, 16), (0, 4)] = (.error .metaBlockLength, "") ∧
    error [(0, 1), (0, 1), (3, 2), (0, 1), (0, 2), (1, 1)] = (.error .padding, "") ∧
    error [(0, 1), (3, 2), (1, 5)] = (.error .lastPadding, "") ∧
    error (begin 1 ++ simple 8 [0] ++ simple 10 [704]) = (.error .symbolRange, "") ∧
    error (begin 1 ++ simple 8 [1, 1]) = (.error .symbolTwice, "") ∧
    error (begin 1 ++ [(0, 2), (0, 36)]) = (.error .codeLengthSpace, "") ∧
    -- The lengths 2 and 255 times 1, for all 256 literals.
    error (begin 1 ++ [(0, 2), (7, 4), (7, 4), (1, 1), (0, 255)]) = (.error .codeSpace, "") ∧
    -- 65 zeros in a context map of 64 numbers.
    error ((begin 1).take 8 ++ [(1, 4), (1, 1), (5, 4)] ++ simple 3 [6] ++ [(1, 6)]) = (.error .contextMapRepeat, "") ∧
    error (begin 3 ++ simple 8 [97] ++ simple 10 [148] ++ simple 6 [16]) = (.error .tooLong, "aa") ∧
    -- A distance of 1, and then the last one less 1.
    error (begin 9 ++ simple 8 [97] ++ simple 10 [136] ++ simple 6 [4, 16] ++ [(1, 1), (0, 1), (0, 1)]) =
      (.error .distance, "aaaa") ∧
    error (begin 4 ++ simple 8 [0] ++ simple 10 [128] ++ simple 6 [16] ++ [(0, 1)]) = (.error .wordLength, "") ∧
    -- The transformation 121 of the first word of four letters.
    error (begin 4 ++ simple 8 [0] ++ simple 10 [130] ++ simple 6 [45] ++ [(25604, 15)]) = (.error .transform, "") ∧
    Types.next .standard ⟨1, none⟩ { left := 0 } ⟨#[0]⟩ 0 = .error .blockSwitch := by
  decide +kernel

/-- A block of one byte with two trees for literals, of which the first one has only "a" and the second one only "b". `map` is the
code of the context map's values, and the values, and `transform` its IMTF bit. -/
def twoTrees (map : List (Nat × Nat)) (transform : Nat := 0) : List (Nat × Nat) :=
  (begin 1).take 8 ++ [(1, 4), (0, 1)] ++ map ++ [(transform, 1), (0, 1)] ++ simple 8 [97] ++ simple 8 [98] ++ simple 10 [136] ++
    simple 6 [0]

/-- spec 062 FR1, FR13: a tree is used when its number is in the context map after "an inverse move-to-front transform on the
values in the context map to get the prefix code indexes" (RFC 7932 §7.3). Of the values 1, 1, 1 and so on it makes 1, 0, 1, 0,
which has both trees, and of 1, 0, 0 and so on 1, 1, 1, which has only one of them. -/
theorem trees_are_counted_after_the_transform :
    ending (twoTrees (simple 1 [1]) 1) = (.done, "b") ∧
    ending (twoTrees (simple 1 [0, 1] ++ [(1, 64)]) 1) = (.error .unusedTree, "") ∧
    ending (twoTrees (simple 1 [0, 1] ++ [(1, 64)]) 1) .reference = (.done, "b") := by
  decide +kernel

/-- spec 062 FR7, FR13: what a header says and the stream does not use: a block type that no command has (§6), a block of the type
of the one before it (§2), and a prefix code that is nowhere in the context map (§7.3). By `standard` these streams are none, and
the reference decoder does not look. -/
theorem block_types_and_trees_are_all_used :
    -- The commands of the first type have four literals and copy four bytes; those of the second type have one and copy two.
    let commands := [[162], [136]]
    let one := twoTypes 8 false 1 [97] commands
    let both := twoTypes 11 false 1 [97] commands ++ [(0, 2)]
    let same := twoTypes 16 false 2 [97] commands ++ [(0, 2)]
    ending both = (.done, "aaaaaaaaaaa") ∧ ending both .reference = (.done, "aaaaaaaaaaa") ∧
    ending one = (.error .unusedBlockType, "aaaaaaaa") ∧ ending one .reference = (.done, "aaaaaaaa") ∧
    ending same = (.error .sameBlockType, "aaaaaaaa") ∧ ending same .reference = (.done, "aaaaaaaaaaaaaaaa") ∧
    -- The first value of the map is the second tree, and then all of them are the first one.
    ending (twoTrees (simple 1 [0, 1] ++ [(1, 64)])) = (.done, "b") ∧
    ending (twoTrees (simple 1 [0])) = (.error .unusedTree, "") ∧ ending (twoTrees (simple 1 [0])) .reference = (.done, "a") := by
  decide +kernel

/-- spec 062 FR1: what each symbol of a block type means (RFC 7932 §6), in three blocks with one command each. 0 is "the block
type that preceded the current type", which is 1 before the first block, so the types are 0, 1 and 0. 1 is "the current block type
plus one", and at the last type it "results in wrapping to a new block type of 0", so they are the same. §10 says otherwise what
precedes the first block: `docs/spec-issues/brotli-first-block-types.md`, whose stream is the last one here. -/
theorem block_types_go_back_and_around :
    -- A command of the type 0 has four literals and copies four bytes, and one of the type 1 has one and copies two.
    let blocks (length next : Nat) := twoTypes length false next [97] [[162], [136]]
    ending (blocks 19 0 ++ [(0, 2), (0, 2)]) = (.done, "aaaaaaaaaaaaaaaaaaa") ∧
    ending (blocks 19 1 ++ [(0, 2), (0, 2)]) = (.done, "aaaaaaaaaaaaaaaaaaa") ∧
    ending (blocks 11 0 ++ [(0, 2)]) = (.done, "aaaaaaaaaaa") ∧
    stream (blocks 11 0 ++ [(0, 2)]) =
      ⟨#[0x42, 0x01, 0x40, 0x04, 0x01, 0x00, 0x40, 0x84, 0x85, 0x28, 0x81, 0x48, 0x00, 0x00]⟩ := by
  decide +kernel

/-- spec 062 FR1: "The context IDs are 0, 1, 2, and 3 for copy lengths 2, 3, 4, and more than 4, respectively" (RFC 7932 §7.2).
There are four codes for distances, which have only the distance 4, 3, 2 or 1, and copies of 2, 3, 4 and `last` bytes. -/
theorem distances_have_the_context_of_their_length :
    let fields (last : Nat) := (begin (13 + last)).take 6 ++
      -- Four direct distances, whose symbols are 16 to 19; the context mode 0; one tree for literals, and four for distances.
      [(0, 2), (4, 4), (0, 2), (0, 1), (3, 4), (1, 1)] ++
      -- The context map 0, 1, 2, 3, by a code of two bits for each value.
      (0, 1) :: simple 2 [0, 1, 2, 3] ++ [(0, 1)] ++ [(0, 2), (2, 2), (1, 2), (3, 2)] ++ [(0, 1)] ++
      -- Four literals, and commands: one with four literals, and three without any.
      simple 8 [97, 98, 99, 100] ++ [(0, 1)] ++ simple 10 [160, 129, 130, 126 + last] ++ [(0, 1)] ++
      [19, 18, 17, 16].flatMap (simple 7 [·]) ++
      [(3, 2), (0, 2), (2, 2), (1, 2), (3, 2)] ++ [(0, 2), (2, 2), (1, 2)]
    ending (fields 5) = (.done, "abcd" ++ "ab" ++ "dab" ++ "abab" ++ "bbbbb") ∧
    ending (fields 6) = (.done, "abcd" ++ "ab" ++ "dab" ++ "abab" ++ "bbbbbb") := by
  decide +kernel

/-- Whether the "Trivial Compressor" of the text gives a stream for some bytes that decodes to them, "with a valid brotli stream
that is not longer than N + (3 * (N >> 16) + 5) bytes" (§11.1). -/
def isStored (u : ByteArray) : Bool :=
  let stream := Gen.Brotli.BrotliCompressTrivial u
  decode stream = ⟨u, stream.size, .done⟩ && stream.size ≤ Gen.Brotli.S u.size

/-- spec 062 FR10: what the code of §11.1 writes for nothing, for some bytes, and for 33, whose number has bits in two of its
bytes. -/
theorem the_trivial_compressor_writes_streams :
    [ByteArray.empty, "a".toUTF8, "brotli".toUTF8, ⟨Array.replicate 33 7⟩].all isStored = true := by
  decide +kernel

/-- spec 062 FR10: the same for one meta-block that is full, for a byte more, and for two that are full. The kernel would take
long. -/
def the_trivial_compressor_writes_full_blocks : Bool :=
  [65535, 65536, 65537, 131072].all fun size => isStored ⟨Array.ofFn (n := size) fun i => (i.val * 7).toUInt8⟩

#guard the_trivial_compressor_writes_full_blocks

/-- spec 062 FR9: an LZ77 dictionary (RFC 9841 §3.2). The copy of four bytes from two before the beginning goes on in the output,
which the reference decoder refuses. The other stream is a test of google/brotli's, whose dictionary is all of its text. -/
theorem copies_from_a_dictionary :
    let fields := begin 4 ++ simple 8 [0] ++ simple 10 [130] ++ simple 6 [16] ++ [(1, 1)]
    ending fields (known := "ab") = (.done, "abab") ∧
    ending fields .reference "ab" = (.error .dictionaryEnd, "") ∧
    let text := "kot lomom kolol slona\n".toUTF8
    decode ⟨#[0xa1, 0xa8, 0x00, 0xc0, 0x2f, 0x01, 0x10, 0xc4, 0x44, 0x09, 0x00]⟩ {} .reference (text : ByteArray) = ⟨text, 11, .done⟩ := by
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

/-- spec 062 FR2, FR10: the window that a stream asks for, by the table of §9.1: "window size = (1 << WBITS) - 16". The other
bit pattern "is invalid and must not be used", and asks for none. -/
theorem windows_of_the_standard :
    let asked (pattern bits : Nat) := (format .standard .empty).asked (stream [(pattern, bits), (0, 8)])
    [(0b0100001, 7), (0b0110001, 7), (0b1000001, 7), (0b1010001, 7), (0b1100001, 7), (0b1110001, 7), (0b0, 1), (0b0000001, 7),
      (0b0011, 4), (0b0101, 4), (0b0111, 4), (0b1001, 4), (0b1011, 4), (0b1101, 4), (0b1111, 4)].map (fun (p, n) => asked p n) =
      (List.range 15).map (fun i => 2 ^ (10 + i) - 16) ∧
    asked 0b0010001 7 = 0 := by
  decide +kernel

/-- spec 062 FR10: the table of §9.1 has every sequence of bits but one, the "bit pattern 0010001", which "is invalid and must not
be used". -/
theorem one_bit_pattern_is_invalid :
    windowBits.isComplete = false ∧
    ((windowBits.insert 0 (Gen.Brotli.invalidWindow.map (· = 1))).map (·.isComplete)) = some true := by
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


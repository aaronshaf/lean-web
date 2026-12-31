import Compression.Brotli.Compress
import Compression.Brotli.Container
import Compression.Test

/-!
# Tests of shared dictionaries and of the framing format (RFC 9841)

All of them are written by hand, or by `SharedStream.write` and `write`. Brotli's C and mbrotli write others, and read them too: the suite
`compression/shared` and the comparisons `compression/brotli` and `compression/mbrotli`.
-/

namespace Compression.Brotli.ContainerTest

open Compression.Test (stream)
open Container Gen.Brotli.Shared

/-- The bytes of a text. -/
def text (s : String) : List UInt8 := s.toUTF8.data.toList

/-! ## Operations on words (§3.1.1) -/

/-- spec 062 FR9: ShiftFirst moves one scalar and ShiftAll all of them. Cyrillic letters are 32 apart from their capitals, and a PARAMETER
from 0x8000 on is a negative one, here -32. A scalar keeps its number of bytes, whatever has one to four of them; a word that ends inside of
one keeps what is left of it; and a byte that begins none stays. The upper two bits of the bytes behind the first can be anything. The other
operations have other numbers than in RFC 7932. -/
def shifts_of_scalars : Bool :=
  operate ShiftAll 0xFFE0 (text "привет") == text "ПРИВЕТ" && operate ShiftFirst 0xFFE0 (text "привет") == text "Привет" &&
  operate ShiftAll 1 (text "az€𐍈") == text "b{₭𐍉" && operate ShiftAll 1 [0x61, 0xE2, 0x82] == [0x62, 0xE2, 0x82] &&
  operate ShiftAll 1 [0xFF, 0x61] == [0xFF, 0x62] && operate ShiftFirst 1 [0xC4, 0x3F, 0x61] == [0xC5, 0x00, 0x61] &&
  operate 1 0 [1, 2, 3] == [1, 2] && operate 12 0 [1, 2, 3] == [2, 3] && operate 10 0 (text "ab") == text "Ab"

#guard shifts_of_scalars

/-! ## Streams that describe a dictionary (§5) -/

/-- A dictionary with bytes, a list of two words of four letters with three transformations, the built-in one after it, and a context map by
which only the context 63 begins with the second. -/
def own : Shared where
  bytes := "xyz".toUTF8
  dictionaries := [⟨.custom (#[1] ++ Array.replicate 27 0) "leanrocq".toUTF8,
    .custom #[⟨[], 0, 0, []⟩, ⟨text "<", 10, 0, text ">"⟩, ⟨[], 22, 1, text "!"⟩]⟩, {}]
  contexts := some (Array.replicate 63 0 ++ #[1])

/-- What a stream is, or its error. -/
def readAll (bytes : List UInt8) : Except SharedStream.Error Shared := SharedStream.read bytes.toByteArray

/-- Whether two results are the same. -/
def isError {ε α : Type} [DecidableEq ε] (r : Except ε α) (e : ε) : Bool := match r with | .error own => own = e | .ok _ => false

/-- spec 062 FR9, FR7: a dictionary is read back as it was written, with bytes alone, too, and each kind of stream that is none has its
error. -/
def dictionaries_are_read : Bool :=
  let s := (SharedStream.write own).data.toList
  let at! (i : Nat) (b : UInt8) := readAll (s.set i b)
  (SharedStream.read (SharedStream.write own)).toOption == some own &&
  (readAll [0x91, 0, 3, 0x61, 0x62, 0x63, 0, 0]).toOption == some { bytes := "abc".toUTF8 } &&
  isError (readAll [0x91, 1, 0, 0, 0]) .signature && isError (readAll []) .tooShort && isError (readAll (s ++ [0])) .extraData &&
  (List.range s.length).all (fun n => isError (readAll (s.take n)) .tooShort) &&
  isError (readAll ([0x91, 0] ++ List.replicate 8 0x80 ++ [0x81, 0])) .varint &&
  isError (readAll ([0x91, 0] ++ List.replicate 8 0xFF ++ [0x7F])) .bytesTooLong &&
  isError (readAll [0x91, 0, 0, 65]) .tooManyLists && isError (readAll [0x91, 0, 0, 0, 65]) .tooManyLists &&
  -- In `s` the 28 sizes begin at the byte 7, the stringlets at 46, the transformations at 53, their parameters at 63, the dictionaries at 69.
  isError (at! 7 16) .sizeBits && isError (at! 46 9) .stringlets && isError (at! 52 1) .stringlets && isError (at! 54 4) .stringletIndex &&
  isError (at! 55 23) .operation && isError (at! 56 4) .stringletIndex && isError (at! 63 1) .parameter &&
  isError (at! 69 0) .dictionaries && isError (at! 69 65) .dictionaries &&
  isError (at! 70 2) .listIndex && isError (at! 74 2) .contextEnabled && isError (at! 75 2) .contextMap

#guard dictionaries_are_read

/-- spec 062 FR9, FR13: the three bytes of a transformation are its prefix, its operation and its suffix, as Brotli's C and mbrotli have them, and not as §5
says (`docs/spec-issues/brotli-transform-triplets.md`): here the last string, FermentFirst, and "<". By §5 there is no string with the number 10. -/
def triplets_of_a_transformation : Bool :=
  let bytes : List UInt8 := [0x91, 0, 0, 0, 1, 3, 0, 1, 0x3C, 0, 1, 1, 10, 0, 1, 0, 0, 0]
  (readAll bytes).toOption == some { dictionaries := [⟨.builtIn, .custom #[⟨[], 10, 0, text "<"⟩]⟩] }

#guard triplets_of_a_transformation

/-- spec 062 FR9, FR13: what the reference decoder does otherwise than the text with the stream of a dictionary: a varint has five bytes at most, the
LZ77 dictionary fewer than 2³⁰, and nobody looks at what follows. -/
def dictionaries_by_rules : Bool :=
  let is (bytes : List UInt8) (rules : DictionaryStream) (e : Option SharedStream.Error) := match SharedStream.read bytes.toByteArray rules with
    | .ok _ => e = none
    | .error own => e = some own
  let varint (width : Nat) : List UInt8 := [0x91, 0] ++ List.replicate (width - 1) 0x80 ++ [0, 0, 0]
  is (varint 5) {} none && is (varint 6) {} none && is (varint 9) {} none && is (varint 10) {} (some .varint) &&
  is (varint 5) Rules.reference.dictionary none && is (varint 6) Rules.reference.dictionary (some .varint) &&
  is (varint 1 ++ [7]) {} (some .extraData) && is (varint 1 ++ [7]) Rules.reference.dictionary none &&
  -- 2³⁰ - 1 and 2³⁰ bytes, none of which are there.
  is [0x91, 0, 0xFF, 0xFF, 0xFF, 0xFF, 3] Rules.reference.dictionary (some .tooShort) &&
  is [0x91, 0, 0x80, 0x80, 0x80, 0x80, 4] Rules.reference.dictionary (some .bytesTooLong) &&
  is [0x91, 0, 0x80, 0x80, 0x80, 0x80, 4] {} (some .tooShort)

#guard dictionaries_by_rules

/-- spec 062 FR3, FR9: a varint of nine bytes says a number of 63 bits, and one of eight a smaller one that ends with zeros. -/
def largest_varint : Bool :=
  let is (bytes : List UInt8) (n : Nat) := match (SharedStream.varint bytes.toByteArray).run 0 with
    | .ok (value, i) => value = n && i = bytes.length
    | .error _ => false
  is (List.replicate 8 0xFF ++ [0x7F]) (2 ^ 63 - 1) && is (SharedStream.writeVarint (2 ^ 62)) (2 ^ 62) && is [0x80, 0x00] 0

#guard largest_varint

/-! ## Streams with a shared dictionary (§3, §7) -/

/-- A stream that decodes to one word: a last meta-block of so many bytes with one command, which copies `length` bytes from one more than
this number of bytes back. The distance has `extra` as its extra bits. -/
def oneWord (size command distance bits extra : Nat) : ByteArray :=
  stream ([(0, 1), (1, 1), (0, 1), (0, 2), (size - 1, 16), (0, 3), (0, 6), (0, 2), (0, 2)] ++ [(1, 2), (0, 2), (0, 8)] ++
    [(1, 2), (0, 2), (command, 10)] ++ [(1, 2), (0, 2), (distance, 6)] ++ [(extra, bits)])

/-- What it decodes to. -/
def wordOf (size distance bits extra : Nat) (shared : Shared) : End Error × String :=
  let d := decode (oneWord size 130 distance bits extra) {} .standard shared
  (d.ended, String.ofList (d.output.toList.map fun b => Char.ofNat b.toNat))

/-- spec 062 FR9: a distance of 4 and more goes beyond the three bytes of the dictionary, and then to its words: the two of the first list
with each of its three transformations, and behind these six the words of the built-in dictionary, whose first is "time". The context at the
start of the output is 0, for which the first list comes first. By a context map that begins with the other one, "time" is at the distance 4,
and so it is when the lists are not there. -/
theorem custom_dictionaries_of_brotli :
    -- The symbols 17, 18 and 19 have one or two extra bits, for the distances from 3, 5 and 9 on.
    [wordOf 4 17 1 1 own, wordOf 4 18 2 0 own, wordOf 6 18 2 1 own, wordOf 6 18 2 2 own, wordOf 5 18 2 3 own, wordOf 5 19 2 0 own,
      wordOf 4 19 2 1 own] = ["lean", "rocq", "<Lean>", "<Rocq>", "mfbo!", "spdr!", "time"].map (End.done, ·) ∧
    wordOf 4 17 1 1 { own with contexts := some (Array.replicate 64 1) } = (.done, "time") ∧
    wordOf 4 17 1 1 { bytes := own.bytes } = (.done, "time") ∧ wordOf 6 17 1 1 { own with bytes := .empty } = (.done, "<Rocq>") := by
  decide +kernel

/-- spec 062 FR9, FR13: a word that is empty after its transformation, once as the first behind 119 bytes, at the distance 120, and once behind 120. The
text lets both be, and the four bytes come from the next command, a copy of the dictionary. The reference decoder refuses the nearer one. -/
theorem empty_words_by_rules :
    let ending (rules : Rules) (before extra : Nat) := (decode (oneWord 4 130 25 5 extra) {} rules
      { bytes := (List.replicate before 0).toByteArray, dictionaries := [⟨.builtIn, .custom #[⟨[], 9, 0, []⟩]⟩] }).ended
    (ending .standard 119 27, ending .standard 120 28) = (.done, .done) ∧
    (ending .reference 119 27, ending .reference 120 28) = (.error .transform, .done) := by
  decide +kernel

/-! ## Files (§8) -/

/-- Three resources: one with a name and a time, one that is not to be shown, and an empty one, which is a directory. -/
def file : File where
  metadata := [⟨text "AB", "x".toUTF8⟩]
  resources := [
    { start := 0, contents := "Hello".toUTF8, footer := [⟨text "ZZ", .empty⟩]
      metadata := [⟨text "id", "a/b.txt".toUTF8⟩, ⟨text "mt", (List.replicate 8 255).toByteArray⟩] },
    { start := 0, contents := "world".toUTF8, isHidden := true },
    { start := 0, contents := .empty, metadata := [⟨text "id", "c/".toUTF8⟩] }]

/-- What a file with this flag and these chunks is, or its error. -/
def readChunks (flags : UInt8) (chunks : List (List UInt8)) (env : Environment := {}) : Except Container.Error File :=
  Container.read (containerSignature ++ flags :: chunks.flatten).toByteArray env

/-- Chunks: one of this type without compression, metadata with one field, and a final footer without numbers. -/
def data (contents : String) (type : UInt8 := 2) (flags : UInt8 := 0) : List UInt8 := chunk ([type, 0, flags] ++ text contents)
def fields (type : UInt8) (code : String) (contents : List UInt8) (more : List UInt8 := []) : List UInt8 :=
  chunk ([type, 0] ++ more ++ text code ++ [contents.length.toUInt8] ++ contents)
def last : List UInt8 := chunk [10, 0, 0]

/-- The contents of all resources of a file. -/
def contentsOf (r : Except Container.Error File) : Option (List String) :=
  r.toOption.map fun f => f.resources.map fun r => (String.fromUTF8? r.contents).getD "?"

/-- spec 062 FR9: a file is read back with all that was written: names, times, hidden resources, metadata of the whole file. -/
def files_are_read : Bool :=
  match Container.read (write file) with
  | .error _ => false
  | .ok f =>
    f.resources.map (fun r => { r with start := 0 }) == file.resources && f.metadata == file.metadata && f.shown.length == 2 &&
    f.resources.map (·.path) == [some (["a", "b.txt"], false), none, some (["c"], true)] && f.resources.map (·.modified) == [some (-1), none, none]

#guard files_are_read

/-- "Hello" that Brotli only stores, as one stream. -/
def hello : List UInt8 := (Gen.Brotli.BrotliCompressTrivial "Hello".toUTF8).data.toList

/-- spec 062 FR9: the codecs. A stream can go on in the next chunk, whose size is only what this one adds; a prefix is a resource before, a
single chunk, or one by its hash; and a serialized dictionary has words. -/
def codecs_of_files : Bool :=
  let brotli (type codec size : UInt8) (bytes : List UInt8) (references : List UInt8 := []) :=
    chunk ([type, codec, size] ++ references ++ [0] ++ bytes)
  let word (distance bits extra size : Nat) := (oneWord size 130 distance bits extra).data.toList
  let shared := (SharedStream.write own).data.toList
  contentsOf (readChunks 0 [brotli 2 2 5 hello]) == some ["Hello"] &&
  (List.range hello.length).all (fun n =>
    let sizes := (List.range 6).filter fun k => contentsOf (readChunks 0
      [brotli 3 2 k.toUInt8 (hello.take n), brotli 5 1 (5 - k).toUInt8 (hello.drop n)]) == some ["Hello"]
    sizes.length == 1) &&
  -- "able" by a copy from 4 bytes back, which is all of the resource at the byte 5.
  contentsOf (readChunks 4 [data "able", brotli 2 3 4 (word 17 1 1 4) [1, 0, 5], last]) == some ["able", "able"] &&
  contentsOf (readChunks 4 [data "able", brotli 2 3 4 (word 17 1 1 4) [1, 1, 5], last]) == some ["able", "able"] &&
  contentsOf (readChunks 0 [brotli 2 3 4 (word 17 1 1 4) ([1, 2, 3] ++ List.replicate 32 7)]
    { dictionary := fun code => if code.data.all (· = 7) then some "able".toUTF8 else none }) == some ["able"] &&
  contentsOf ((readChunks 4 [chunk ([2, 0, 1] ++ shared), brotli 2 3 4 (word 17 1 1 4) [1, 4, 5], last]).map fun f =>
    { f with resources := f.shown }) == some ["lean"]

#guard codecs_of_files

/-- spec 062 FR9: "Hello World" with a large window, as web-platform-tests have it: "shared brotli" takes that, and "brotli [RFC7932]" has none
(§8.2). -/
def large_windows_of_files : Bool :=
  let stream : List UInt8 := [17, 25, 20, 0, 2] ++ text "Hello World" ++ [3]
  contentsOf (readChunks 0 [chunk ([2, 3, 11, 0, 0] ++ stream)]) == some ["Hello World"] &&
  isError (readChunks 0 [chunk ([2, 2, 11, 0] ++ stream)]) (.stream .windowBits)

#guard large_windows_of_files

/-- spec 062 FR9, FR7: each rule of the framing format, by a file that breaks it alone. -/
def files_and_what_is_none : Bool :=
  let is (flags : UInt8) (chunks : List (List UInt8)) (e : Container.Error) := isError (readChunks flags chunks) e
  let ok (flags : UInt8) (chunks : List (List UInt8)) := (readChunks flags chunks).toOption.isSome
  let hashed (code : UInt8) := chunk ([2, 0, 2, 3] ++ List.replicate 32 code ++ text "a")
  let hash : Environment := { hash := some fun _ => (List.replicate 32 5).toByteArray }
  -- The beginning of the file, and what a file without a final footer may have.
  isError (Container.read .empty) .tooShort && isError (Container.read (write file |>.set! 1 0)) .signature && is 1 [data "a"] .version &&
  ok 0 [data "a"] && is 0 [] .order && is 0 [[0]] .order && ok 0 [[0], data "a", padding 300] && is 0 [data "a", data "b"] .order &&
  is 0 [data "a", last] .order &&
  is 0 [fields 1 "id" (text "a"), data "a"] .order && ok 4 [last] && is 4 [data "a"] .order && is 4 [last, last] .order &&
  is 4 [last, [0]] .order &&
  -- The parts of a resource, and what stands beside them.
  contentsOf (readChunks 0 [data "a" 3, data "b" 4, [0], data "c" 4, data "d" 5]) == some ["abcd"] && is 0 [data "a" 3] .order &&
  is 0 [data "a" 4] .order && is 0 [data "a" 5] .order && is 0 [data "a" 3, data "b" 2] .order && is 4 [data "a" 3, last] .order &&
  is 4 [fields 1 "id" (text "a"), last] .order && is 4 [fields 1 "id" (text "a"), fields 1 "id" (text "a"), data "a", last] .order &&
  is 4 [fields 6 "ZZ" [], last] .order && is 4 [data "a", fields 6 "ZZ" [], fields 6 "ZZ" [], last] .order && ok 4 [fields 7 "ZZ" [], last] &&
  -- Types, codecs, flags, hashes.
  is 0 [chunk [11, 0]] .chunkType && is 0 [chunk [2, 4, 0, 0]] .codec && is 0 [data "a" 2 4] .dataFlags && is 0 [data "a" 3 2] .dataFlags &&
  is 0 [data "a" 3, data "b" 5 1] .dataFlags && is 0 [chunk [2, 0, 2, 2]] .hashType && ok 0 [hashed 4] &&
  isError (readChunks 0 [hashed 4] hash) .hash && (readChunks 0 [hashed 5] hash).toOption.isSome &&
  is 0 [chunk ([2, 2, 4, 0] ++ hello)] .size && is 0 [chunk ([2, 1, 0, 0])] .noDecoder && is 0 [chunk ([2, 2, 0, 0] ++ hello.take 2)] .unfinished &&
  -- References to dictionaries.
  is 0 [chunk ([2, 3, 5, 1, 0x10, 5, 0] ++ hello)] .referenceFlags && is 0 [chunk ([2, 3, 5, 1, 5, 5, 0] ++ hello)] .referenceFlags &&
  is 0 [chunk ([2, 3, 5, 1, 3, 5, 0] ++ hello)] .referenceFlags && is 0 [chunk ([2, 3, 5, 1, 0, 5, 0] ++ hello)] .pointer &&
  is 0 [chunk ([2, 3, 5, 1, 2, 3] ++ List.replicate 32 0 ++ [0] ++ hello)] .unknownDictionary &&
  is 0 [chunk ([2, 3, 5, 16] ++ (List.replicate 16 [0, 5]).flatten ++ [0] ++ hello)] .tooManyDictionaries &&
  is 0 [chunk ([2, 3, 5, 2] ++ (List.replicate 2 [4, 5]).flatten ++ [0] ++ hello)] .tooManyDictionaries &&
  -- Padding and fields.
  is 0 [chunk [0, 0, 1]] .padding && is 4 [fields 7 "id" (text "a"), last] .field && is 4 [fields 1 "xy" [], data "a", last] .field &&
  is 4 [fields 1 "Ab" [], data "a", last] .field && is 4 [fields 1 "mt" [1], data "a", last] .field && is 4 [fields 1 "id" [255], data "a", last] .field &&
  is 4 [chunk ([1, 0] ++ text "id" ++ [2, 97]), data "a", last] .field &&
  is 4 [chunk ([1, 0] ++ text "id" ++ [0] ++ text "id" ++ [0]), data "a", last] .field &&
  -- Repeated metadata: all of it, in its order, with the same fields.
  ok 4 [fields 1 "id" (text "a"), data "a", fields 8 "id" (text "a") [1], last] &&
  is 4 [fields 1 "id" (text "a"), data "a", fields 8 "id" (text "b") [1], last] .repeated &&
  is 4 [fields 1 "AB" (text "a"), data "a", fields 8 "AB" (text "a") [6], last] .repeated &&
  is 4 [fields 1 "id" (text "a"), data "a", fields 1 "id" (text "b"), data "b", fields 8 "id" (text "a") [1], last] .repeated &&
  ok 4 [fields 1 "id" (text "a"), data "a", chunk [8, 0, 1], last] && is 4 [data "a", chunk [8, 0, 2], last] .repeated &&
  -- The central directory begins at the byte 9, and has the chunk at the byte 5 with its five first bytes; and the final footer.
  ok 4 [data "a", chunk [9, 0, 5, 4, 4, 2, 0, 0], chunk [10, 0, 10]] && is 4 [data "a", chunk [9, 0, 5, 4, 4, 2, 0, 1], chunk [10, 0, 10]] .directory &&
  is 4 [data "a", chunk [9, 0], last] .directory && is 4 [data "a", chunk [9, 0, 5, 4, 4, 2, 0, 0], last] .footer &&
  is 4 [data "a", chunk [9, 0, 5, 4, 4, 2, 0, 0], chunk [9, 0, 5, 4, 4, 2, 0, 0], last] .order &&
  ok 4 [chunk [10, 9, 0]] && is 4 [chunk [10, 8, 0]] .footer && is 4 [chunk [10, 0, 0, 0]] .footer

#guard files_and_what_is_none

/-! ## Independent parts of a stream (RFC 7932 §11.3) -/

/-- spec 062 FR3: what `Compression.Brotli.parts_are_independent` says needs its condition: this part writes one literal by a code for the
context of the byte before it, and gives "a" at the start of a stream and another byte behind "x". -/
def contexts_reach_back : Bool :=
    let part : List UInt8 := [0x80, 0x50, 0xfa] ++ List.replicate 7 0xff ++ [0x13, 0x61, 0x21, 0x16, 0x88, 0x04, 0x30]
    (decode ([0x0c, 0, 0, 0] ++ part).toByteArray).output == "a".toUTF8 &&
    (decode ([0, 0, 0x10, 0x78, 0, 0, 0] ++ part).toByteArray).output == "xb".toUTF8

#guard contexts_reach_back

end Compression.Brotli.ContainerTest

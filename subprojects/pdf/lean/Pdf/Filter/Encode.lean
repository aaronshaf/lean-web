import Pdf.Filter.Ascii
import Pdf.Filter.Predictor
import Std.Data.HashMap

/-!
# The other way: data as filters expect them (ISO 32000-2, 7.4)

The standard says for these filters how data are written, and the decoders undo that. Here it is done, for the tests of the decoders and for
whoever writes a file. Of several ways the one is taken that the text describes.
-/

namespace Pdf.Filter.Encode

/-! ## ASCII -/

/-- A digit of a number with the base 16. -/
def hexadecimalDigit (n : Nat) : UInt8 := (if n < 10 then '0'.toNat + n else 'A'.toNat + n - 10).toUInt8

/-- Two digits for each byte, and the end (7.4.2: 0x057bbe51, 0xb7bc4e13). -/
def asciiHex (data : ByteArray) : ByteArray :=
  let both (output : ByteArray) (c : UInt8) := (output.push (hexadecimalDigit (c.toNat / 16))).push (hexadecimalDigit (c.toNat % 16))
  (data.foldl both .empty).push '>'.toUInt8

/-- The digits of a number with the base 85, as characters from `!` on (7.4.3: 0x3f50dd26, 0x65e85b37, 0x56d248de). -/
def base85 (value : Nat) : List UInt8 := [4, 3, 2, 1, 0].map fun i => (value / 85 ^ i % 85 + '!'.toNat).toUInt8

/-- Five characters for four bytes, or `z` for four zeros (0x842f5eb7, 0xa5b3879a). Of the last group, which can be shorter, as many
characters and one more, from those that it has with zeros behind it (0xb6873ba9, 0xaedea7f1, 0x3eea60d9, 0x783eeadb). -/
def ascii85 : List UInt8 → List UInt8
  | a :: b :: c :: d :: rest =>
    let value := ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
    (if value = 0 then ['z'.toUInt8] else base85 value) ++ ascii85 rest
  | [a, b, c] => (base85 (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256)).take 4 ++ ending
  | [a, b] => (base85 ((a.toNat * 256 + b.toNat) * 256 * 256)).take 3 ++ ending
  | [a] => (base85 (a.toNat * 256 * 256 * 256)).take 2 ++ ending
  | [] => ending
where
  ending : List UInt8 := ['~'.toUInt8, '>'.toUInt8]

/-! ## Runs -/

/-- How often a byte stands at the beginning, and what is behind it. -/
def times (c : UInt8) : (atMost : Nat) → List UInt8 → Nat × List UInt8
  | atMost + 1, d :: rest => if c == d then let (count, rest) := times c atMost rest; (count + 1, rest) else (0, d :: rest)
  | _, rest => (0, rest)

/-- Runs (7.4.5: 0x7410ae65): a byte that stands there at least twice, up to 128 times, as its number of times and itself (0xdacea15f), and
all others as they are, up to 128 of them (0xcc712e57). `before` has those that are not written yet, the last first. -/
def runLength : (fuel : Nat) → List UInt8 → (before : List UInt8) → List UInt8
  | 0, _, before => plain before ++ [128]
  | _, [], before => plain before ++ [128]
  | fuel + 1, c :: rest, before =>
    let (count, others) := times c 127 rest
    if count ≠ 0 then plain before ++ (256 - count).toUInt8 :: c :: runLength fuel others []
    else if before.length = 128 then plain before ++ runLength fuel rest [c]
    else runLength fuel rest (c :: before)
where
  plain (before : List UInt8) : List UInt8 := if before.isEmpty then [] else (before.length - 1).toUInt8 :: before.reverse

/-! ## LZW -/

/-- Bits that are not a whole byte yet: how many, and their value. -/
structure Bits where
  count : Nat := 0
  value : Nat := 0
  output : ByteArray := .empty

/-- A code behind the others, the highest bit first (7.4.4.2: 0xe464088b, 0xdbf87053, 0xc9a232bc). -/
def Bits.add (bits : Bits) (width code : Nat) : Bits :=
  let count := bits.count + width
  let value := bits.value <<< width ||| code
  whole count value bits.output count
where
  whole (count value : Nat) (output : ByteArray) : Nat → Bits
    | 0 => { count, value, output }
    | fuel + 1 =>
      if count < 8 then { count, value, output }
      else whole (count - 8) (value % 2 ^ (count - 8)) (output.push (value >>> (count - 8)).toUInt8) fuel

/-- All bytes, with 0 in the bits that are left (0x6c03b7e5). -/
def Bits.all (bits : Bits) : ByteArray :=
  if bits.count = 0 then bits.output else bits.output.push (bits.value <<< (8 - bits.count)).toUInt8

/-- The steps for each code (0xff2ab6cd). `sequence` is the code of what has been read and stands in the table (0xd54d3b50, 0x3ab9cc4f).
Where that with the next byte does not, its code goes out (0xdbcb29c9), and it is a new entry with that byte (0xdcef08ba, 0x93719072), up to
the number 4095 (0xaa0fcd51). Then the table is full, and all begins anew (0xe10155e7, 0x4eee8317).

- `entries` has for a code and a byte the entry that is both. The next number is 258 and how many there are.
- With `early` a code gets longer behind the entry 511 (0x9e91903a), and else behind 512; and so at 1023 and 2047.
- `later` is how many codes still come with a full table: none as the text has it, but there are encoders that wait.
- Behind the last code no byte comes, so it makes no entry. A decoder can't know that, and reads what follows as if there were one. -/
def lzwFrom (early later : Nat) :
    List UInt8 → (sequence : Option Nat) → (width waited : Nat) → (entries : Std.HashMap (Nat × UInt8) Nat) → Bits → Bits
  | [], none, width, _, _, bits => bits.add width 257
  | [], some sequence, width, _, entries, bits => (bits.add width sequence).add (wider width (entries.size + 1)) 257
  | c :: rest, none, width, waited, entries, bits => lzwFrom early later rest (some c.toNat) width waited entries bits
  | c :: rest, some sequence, width, waited, entries, bits =>
    match entries[(sequence, c)]? with
    | some longer => lzwFrom early later rest (some longer) width waited entries bits
    | none =>
      let bits := bits.add width sequence
      let isNew := entries.size < 4096 - 258
      let entries := if isNew then entries.insert (sequence, c) (258 + entries.size) else entries
      if entries.size = 4096 - 258 then
        if waited = later then lzwFrom early later rest (some c.toNat) 9 0 {} (bits.add 12 256)
        else lzwFrom early later rest (some c.toNat) 12 (waited + 1) entries bits
      else lzwFrom early later rest (some c.toNat) (wider width entries.size) waited entries bits
where
  wider (width count : Nat) : Nat := if 2 ^ width ≤ 257 + count + early && width < 12 then width + 1 else width

/-- LZW, which begins with the code for a new table (0x60312278). -/
def lzw (data : ByteArray) (early : Nat := 1) (later : Nat := 0) : ByteArray :=
  (lzwFrom early later data.toList none 9 0 {} (({} : Bits).add 9 256)).all

/-! ## Predictors (7.4.4.4) -/

open Predictor
open Images.Gen.Png (FilterType)

/-- The bytes of a row as differences from what the predictor says, from those before in the picture. -/
def pngRow (layout : Layout) (type : FilterType) (data : ByteArray) (row : Nat) : ByteArray :=
  let start := row * layout.row
  let at' (isInside : Bool) (place : Nat) : UInt8 := if isInside then data[place]! else 0
  (List.range layout.row).foldl (init := .empty) fun output i =>
    let place := start + i
    let isBehind := layout.sample ≤ i
    let a := at' isBehind (place - layout.sample)
    let b := at' (row ≠ 0) (place - layout.row)
    let c := at' (isBehind && row ≠ 0) (place - layout.row - layout.sample)
    output.push (type.filt data[place]! a b c)

/-- Rows of the PNG group, each with the number of its predictor before it (0x98e23c53): `type` gives that of a row. -/
def png (layout : Layout) (type : Nat → FilterType) (data : ByteArray) : ByteArray :=
  (List.range (data.size / layout.row)).foldl (init := .empty) fun output row => output.push (type row).number.toUInt8
      ++ pngRow layout (type row) data row

/-- Rows of the TIFF group: each component as the difference from that of the sample before (0x6415bbc6). -/
def tiff (layout : Layout) (data : ByteArray) : ByteArray :=
  let bits := layout.bitsPerComponent
  (List.range (data.size / layout.row)).foldl (init := .empty) fun output row =>
    let value (i : Nat) := component data (row * layout.row) (i * bits) bits
    let differences := (List.range (layout.columns * layout.colors)).map fun i =>
      if i < layout.colors then value i else (value i + 2 ^ bits - value (i - layout.colors)) % 2 ^ bits
    output ++ (differences.foldl (init := ({} : Bits)) fun all value => all.add bits value).all

end Pdf.Filter.Encode

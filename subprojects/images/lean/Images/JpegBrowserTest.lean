import Compression.Bytes
import Images.JpegFilesTest
import Images.Jpeg.Libjpeg.Shown

/-!
# JPEG files as libjpeg-turbo shows them

What browsers give for damaged files is what libjpeg-turbo makes of them, and `Images.Jpeg.Libjpeg` is written from its source. The numbers here are those of the pixels that libjpeg-turbo 3.2.2 itself gave for these files, with
the instructions for SSE2 and AVX2, on Dec 30 2026.
-/

namespace Images.JpegBrowserTest

open Compression (hex)
open Images.Jpeg Images.Jpeg.Libjpeg Images.Gen.Jpeg
open Images.JpegFilesTest (picture coding factors scans)

/-- 254 codes of 9 bits and two of 10. None has nothing but ones, for libjpeg-turbo refuses such a table. -/
def codes (Th : Nat) : HuffmanTable := { Tc := 1, Th, L := #[0, 0, 0, 0, 0, 0, 0, 0, 254, 2, 0, 0, 0, 0, 0, 0], V := .ofFn fun i : Fin 256 => i.val }

/-- The same for categories, which libjpeg-turbo wants to be 15 at most, or 16 in a lossless frame: 14 codes of 4 bits, two of 5 and one of 6. -/
def categories (Th : Nat) (count : Nat := 16) : HuffmanTable := { Tc := 0, Th, L := #[0, 0, 0, 14, 2, count - 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], V := .ofFn fun i : Fin count => i.val }

/-- A small picture as four processes code it, the first and the last one with restart markers. -/
def files : List ByteArray :=
  let of (p : Picture) (plan : Plan) : List ByteArray := (encode p plan).toOption.toList
  let small := picture 17 9 256 factors
  let rough := baseline factors
  of small { rough with Ri := 1 } ++ of small { rough with coding := coding .progressive, passes := scans, huffman := #[categories 0, categories 1, codes 0, codes 1] } ++
    of small { rough with coding := coding .sequential true, huffman := #[] } ++ of (picture 9 7) { Images.JpegFilesTest.lossless false 4 with huffman := #[categories 0 17], Ri := 9 }

/-- A file as it is, without its last 40 bytes, without 7 of them in the middle, and with another byte. -/
def variants (file : ByteArray) : List ByteArray :=
  [file, file.extract 0 (file.size - 40), file.extract 0 (file.size - 60) ++ file.extract (file.size - 53) file.size, file.set! (file.size - 70) 0x5A]

/-- A number for all pixels that a file shows, or 0 for one that is refused. -/
def shown (data : ByteArray) : Nat := match show_ data with
  | .ok s => s.lines.foldl (fun sum line => line.foldl (fun sum b => (sum * 31 + b.toNat) % 1000000007) sum) 1
  | .error _ => 0

/-- spec 066 FR3, FR13: files of four processes have the pixels that libjpeg-turbo gives, whole ones and those that are cut, have a hole or a wrong byte. The same picture in a baseline frame and with arithmetic coding is the same
one. -/
def files_have_the_pixels_of_libjpeg_turbo : Bool :=
  files.map (fun file => (variants file).map shown) = [[694079849, 826918580, 758628359, 803034809], [834199239, 988009201, 907017048, 834199175],
    [694079849, 592237075, 21847124, 253521871], [212874781, 875993090, 149408739, 975557418]]
#guard files_have_the_pixels_of_libjpeg_turbo

/-- spec 066 FR3: a table that has a code with nothing but ones, or a category above 15, is refused with the whole file, as libjpeg-turbo does. -/
def tables_are_refused : Bool :=
  let of (table : HuffmanTable) : Option Nat := (encode (picture 9 7) { baseline with huffman := #[table, codes 0] }).toOption.map shown
  let full := { categories 0 with L := #[0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }
  (of (categories 0)).any (· ≠ 0) && of (categories 0 17) = some 0 && of full = some 0
#guard tables_are_refused

/-- How many bytes a file gets for the numbers of its frame, with the size that its header says. -/
def room (data : ByteArray) : Option (Nat × Nat × Nat) := match readImage.run { data } with
  | .ok _ r => some (r.width, r.height, r.numbers.rows.foldl (fun sum rows => rows.foldl (fun sum row => sum + row.size) sum) 0)
  | .error _ _ => none

/-- An image of 65500 by 65500 samples in a lossless frame, by its header. It has one byte of data. -/
def lossless : ByteArray := hex "ffd8 ffc3 000b 08 ffdc ffdc 01 00 11 00 ffc4 0014 00 01 000000000000000000000000000000 05 ffda 0008 01 00 00 01 00 00 00"

/-- One of the same size in a baseline frame with three components, two tables of one code each and a quantization table of ones. It has two bytes of data. -/
def blocks : ByteArray := hex "ffd8 ffdb 0043 00" ++ ⟨.replicate 64 1⟩ ++
  hex "ffc0 0011 08 ffdc ffdc 03 01 22 00 02 11 00 03 11 00 ffc4 0014 00 01 000000000000000000000000000000 05 ffc4 0014 10 01 000000000000000000000000000000 00 ffda 000c 03 01 00 02 00 03 00 00 3f 00 5555"

/-- spec 066 FR9: files of 48 and 158 bytes that say they have four billion pixels don't take memory for them: their numbers have room for the few rows that the data begin, and lines that are the same are there once. (With
arithmetic coding there is a value for each block also behind the end of the data, so a limit has to hold there.) -/
def room_is_for_what_data_bring : Bool :=
  let few (data : ByteArray) (most size : Nat) : Bool := match room data, show_ data with
    | some (65500, 65500, own), .ok s => data.size ≤ most && own ≤ size && s.runs.size ≤ 40 && (s.runs.map (·.1)).sum = 65500
    | _, _ => false
  few lossless 48 (2 * 65500) && few blocks 158 (4 * 2 * 65536 * 8)
#guard room_is_for_what_data_bring

end Images.JpegBrowserTest

import Pdf.Fax.Encode
import Pdf.Filter.Decode

/-!
# Cases of fax (ITU-T T.4 and T.6; ISO 32000-2, 7.4.6)

The examples of T.4's figures, and pictures that the encoder writes with every parameter, which have to come back.
-/

namespace Pdf.FaxTest

open Fax

/-- Some bits as bytes, with zeros behind them. -/
def bytes (text : String) : ByteArray :=
  let bits := text.toList.filterMap fun c => if c == '1' then some 1 else if c == '0' then some 0 else none
  (Encode.aligned 0 (bits.foldl (fun all bit => all.add 1 bit) {})).output

/-- The bits that a line gets by the one above it, from a place on with the color there. -/
def coded (columns : Nat) (above : List Nat) (a0 : Int) (isBlack : Bool) (changes : List Nat) : ByteArray :=
  (Encode.aligned 0 (Encode.two columns above (2 * columns + 2) a0 isBlack changes {})).output

/-- A line that the decoder reads behind another one, from the beginning on: its changes, and the place behind it. -/
def read? (columns : Nat) (above : List Nat) (text : String) (isTwo : Bool := true) : Option (List Nat × Nat) :=
  let data := bytes text
  (line data columns isTwo false above.toArray (16 * data.size + 16) 0 (-1) 0 #[] none).toOption.map fun (changes, pos, _) => (changes.toList, pos)

/-- spec 070 FR5: the examples of Figures 10 and 11 of T.4, with 1728 elements: five beginnings of lines, each with the rest of it in black or
white, and eight ends, from a place that is before the first change. Each is coded with the modes that the figure says, and those of the
first figure are read again. -/
def examples_of_the_figures : Bool :=
  let first : List (List Nat × List Nat × String) := [([0], [0], "1 1"), ([1], [0], "010 1"), ([0, 3], [], "0001 1"), ([0], [2], "000011 1"),
    ([9], [0, 3, 10], "001 00110101 10 011 1")]
  let last : List (List Nat × Int × Bool × List Nat × String) := [([1724], 1700, false, [1724], "1 1"),
    ([1724, 1726], 1700, false, [1724], "1 000011"), ([1722, 1723], 1722, true, [1723, 1726], "1 000010 1"),
    ([1724], 1723, false, [1724, 1726], "1 000010 1"), ([1722, 1723, 1725], 1722, true, [1723], "1 0000011"),
    ([1725, 1727], 1723, false, [], "0001 1"), ([1718], 1720, false, [1722], "001 0111 0010"),
    ([1719, 1721, 1723], 1719, true, [1721], "1 001 1111 0000110111")]
  first.all (fun (above, changes, text) => coded 1728 above (-1) false changes == bytes text
      && read? 1728 above text == some (changes, (text.toList.filter (· != ' ')).length))
    && last.all fun (above, a0, isBlack, changes, text) => coded 1728 above a0 isBlack changes == bytes text

#guard examples_of_the_figures

/-- spec 070 FR5: the examples of the coding modes, Figures 4 to 6 of T.4 and 2 to 4 of T.6, each as a whole line: a pass mode; `b2` right above
`a1`, which is none; and a change two places left of `b1`, for which whoever reads takes the horizontal mode as well. -/
def modes_of_the_figures : Bool :=
  let all : List (Nat × List Nat × List Nat × String) := [(14, [0, 4, 6, 9], [0, 2, 12], "1 000010 0001 000010 1"),
    (14, [0, 4, 6, 9], [0, 2, 9], "1 000010 0000011 1"), (21, [1, 6, 14, 18], [12, 19], "0001 000010 011 1")]
  let comesBack (columns : Nat) (above changes : List Nat) (text : String) : Bool :=
    read? columns above text == some (changes, (text.toList.filter (· != ' ')).length)
  all.all (fun (columns, above, changes, text) => coded columns above (-1) false changes == bytes text && comesBack columns above changes text)
    && comesBack 21 [1, 6, 14, 18] [12, 19] "0001 001 1110 00011 1"

#guard modes_of_the_figures

/-- spec 070 FR5: the examples of Figure 12 of T.4, the third one with the code that stands there. -/
def examples_with_codes : Bool :=
  coded 12 [2, 5, 7, 10, 11] (-1) false [5, 8, 11] == bytes "0000011 000010 1 1"
    && coded 12 [4, 11] 2 false [9, 11] == bytes "001 1111 11 1"
    && (coded 40 [1, 3, 5, 7, 10, 12, 20, 24] 2 false [9, 12, 15, 19]).extract 0 2 == (bytes "0001 010 1 001 1000 011 0001").extract 0 2
    && (coded 40 [1, 3, 5, 7, 10, 12, 20, 24] 2 false [9, 12, 15, 19]) == bytes "0001 010 1 001 1000 011 0001 1"

#guard examples_with_codes

/-- spec 070 FR5: each run up to 5200 elements, of both colors, has its words and comes back: the words of every table, and 2560 up to three
times (T.4, 4.1.1 and the note of table 3b; T.6, 2.2.4). -/
def runs_come_back : Bool :=
  (List.range 5201).all fun length => [false, true].all fun isBlack =>
    let data := (Encode.aligned 0 (Encode.run isBlack length {})).output
    match run data isBlack 5200 (8 * data.size) 0 0 false with
    | .ok (some own, pos) => own = length && 8 * data.size < pos + 8
    | _ => false

#guard runs_come_back

/-- Lines of a picture that look like chance: each has runs like those above it, or its own. -/
def lines (columns count longest : Nat) (seed : Nat) : List (List Nat) :=
  go count seed []
where
  random (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  own : Nat → Nat → Nat → Nat × List Nat
    | 0, seed, _ => (seed, [])
    | fuel + 1, seed, place =>
      let seed := random seed
      let next := place + seed / 2 ^ 40 % longest + (if place = 0 then 0 else 1)
      if columns ≤ next then (seed, []) else let (seed, rest) := own fuel seed (max next 1); (seed, next :: rest)
  /-- The changes of the line above, each moved by up to four places. -/
  near (seed : Nat) (above : List Nat) : Nat × List Nat :=
    let (seed, all) := above.foldl (init := (seed, ([] : List Nat))) fun (seed, all) place =>
      let seed := random seed
      let moved := place + seed / 2 ^ 40 % 9 - 4
      (seed, if (match all.head? with | some last => last < moved | none => true) && moved < columns then moved :: all else all)
    (seed, all.reverse)
  go : Nat → Nat → List Nat → List (List Nat)
    | 0, _, _ => []
    | fuel + 1, seed, above =>
      let seed := random seed
      let (seed, next) := if seed / 2 ^ 50 % 4 = 0 then own columns seed 0 else near seed above
      next :: go fuel seed next

/-- The picture as bytes, by the way that the decoder makes them. -/
def picture (p : Parameters) (lines : List (List Nat)) : ByteArray :=
  lines.foldl (init := .empty) fun all changes => all ++ bytesOf p changes.toArray

/-- spec 070 FR5: a line as bytes has at each place the color that its changes say, and nothing behind its last element, for lines whose changes
are at the ends of bytes, inside of them and in the same one (table 11, `BlackIs1`, `Columns`). -/
def lines_have_their_colors : Bool :=
  [([], 5), ([0], 8), ([0, 8], 16), ([3, 4, 5, 6], 9), ([7, 8, 9, 23], 24), ([8, 16], 17), ([1, 2, 6, 7, 15, 17], 30), ([0, 1, 40], 41), ([22], 23)].all
    fun ((changes, columns) : List Nat × Nat) => [false, true].all fun blackIs1 =>
      let row := bytesOf { columns, blackIs1 } changes.toArray
      row.size = (columns + 7) / 8 && (List.range (8 * row.size)).all fun i =>
        let isBlack := (changes.filter (· ≤ i)).length % 2 = 1
        bitAt row i == (i < columns && isBlack == blackIs1)

#guard lines_have_their_colors

/-- Whether an encoder's picture comes back, and all of the data was read. -/
def comesBack (p : Parameters) (lines : List (List Nat)) : Bool :=
  let data := Encode.picture p lines
  match decode data p with
  | .ok (found, used) => found == picture p lines && used = data.size
  | .error _ => false

/-- spec 070 FR5: a picture comes back with every parameter of table 11: each way of coding, with ends of lines or without, lines that begin
with new bytes or not, the word for the end of the picture or only a number of lines, and both colors for 1. -/
def fax_with_every_parameter : Bool :=
  let all : List Parameters := [-1, 0, 1, 4].flatMap fun (k : Int) => [false, true].flatMap fun endOfLine => [false, true].flatMap fun isByteAligned =>
    [false, true].flatMap fun endOfBlock => [false, true].map fun blackIs1 => { k, endOfLine, isByteAligned, endOfBlock, blackIs1 }
  -- Group 4 has no ends of lines.
  (all.filter fun p => !(p.k < 0 && p.endOfLine)).all fun p =>
    [(1, 9, 1), (7, 9, 3), (8, 12, 3), (64, 20, 9), (100, 40, 30), (1728, 12, 300), (5400, 6, 3000)].all fun (columns, count, longest) =>
      let own := lines columns count longest (columns + 7)
      comesBack { p with columns, rows := count } own && comesBack { p with columns } own

#guard fax_with_every_parameter

/-- spec 070 FR5: ends of lines are read where nobody has said that they are there (table 11, `EndOfLine`), and wherever they begin: with zeros
in front of them that take time (T.4, 4.1.3, 4.2.3), and where lines begin with new bytes also at the beginning of a byte or at its end. -/
def ends_of_lines_are_always_read : Bool :=
  [0, 3].all fun (k : Int) => [false, true].all fun isByteAligned => [40, 1728].all fun columns => (List.range 6).all fun seed =>
    let p : Parameters := { k, endOfLine := true, isByteAligned, columns }
    let own := lines columns 12 9 (seed + 3)
    [Encode.Fill.toItsEnd, .toItsBeginning, .zeros 0, .zeros 3, .zeros 100].all fun fill => [false, true].all fun endOfLine =>
      match decode (Encode.picture p own fill) { p with endOfLine } with
      | .ok (found, _) => found == picture p own
      | .error _ => false

#guard ends_of_lines_are_always_read

/-- spec 070 FR5: no more bytes are read than there are, also where the data end behind an end of a line and before the bit that belongs to it
(T.4, 4.2.2). -/
def no_more_is_read_than_there_is : Bool :=
  let text := "000000000001 1 1000 0011 0000000 000000000001"
  match decode (bytes text) { k := 1, columns := 8, blackIs1 := true } with
  | .ok (found, used) => (bytes text).size = 5 && used = 5 && found.toList == [0b00011111]
  | .error _ => false

#guard no_more_is_read_than_there_is

/-- What is decoded of some bits, as bytes with 1 for black. -/
def shown (p : Parameters) (text : String) : Option (List UInt8) := ((decode (bytes text) { p with blackIs1 := true }).toOption).map (·.1.toList)

/-- spec 070 FR5: pictures as they are (T.4, table 5; T.6, 2.3.1): patterns with black at the end, five white elements, and the ways out with up
to four white elements before them and the color of the next run; in T.6 a pattern can go on in the next line. -/
def pictures_as_they_are : Bool :=
  let of (k : Int) (columns : Nat) (endOfBlock : Bool := false) : Parameters := { k, columns, endOfBlock }
  -- By itself: 1, 01, 001, 0001, 00001, 00000, and then white up to the end, by the way out and a run of three.
  shown (of 0 23) "000000001 111 1 01 001 0001 00001 000001 0000001 0 1000" == some [0b10100100, 0b01000010, 0b00000000]
    -- By the line above: two white elements before the way out, and then black, up to `b1`.
    && shown (of (-1) 8) "0000001 111 01 01 000000001 1 1" == some [0b01010011]
    -- 1111 and 0 of the pattern 00001 are the first line, and the rest of that with one more 1 the second one. Then the mode ends.
    && shown (of (-1) 5) "0000001 111 1 1 1 1 00001 1 0000001 1" == some [0b11110000, 0b00011000]
    -- Where the mode ends with the line, the next one begins as every other, whatever color the way out says.
    && ["0", "1"].all (fun color => shown (of (-1) 4) s!"0000001 111 01 01 0000001 {color} 1 1 1 1" == some [0b01010000, 0b01010000])
    -- The picture can end in the mode, with a number of lines or without.
    && shown (of (-1) 4) "0000001 111 1 1 1 1" == some [0b11110000] && shown { of (-1) 4 with rows := 1 } "0000001 111 1 1 1 1" == some [0b11110000]
    && shown { of (-1) 4 true with rows := 2 } "0000001 111 1 1 1 1" == none
    -- A way out without an element, at the beginning of a line below one that begins black: `b1` is that beginning. With black, `b1` is its end.
    && ["0 1 1 1", "1 1 1"].all (fun behind =>
      shown (of (-1) 8) s!"001 00110101 011 1 0000001 111 0000001 {behind}" == some [0b11110000, 0b11110000])
    -- Another way than this one is not known.
    && shown (of (-1) 8) "0000001 110 1 1 1 1" == none

#guard pictures_as_they_are

/-- spec 070 FR5: a line that is damaged is the one above it, and where that was damaged too a white one, as long as there are no more of them
than `DamagedRowsBeforeError` says, and only where ends of lines have to be there and the data are of Group 3 (table 11). -/
def damaged_lines_are_replaced : Bool :=
  let ending := "000000000001"
  -- Eight elements: three white and five black, twice as something that is no word, and four white and four black.
  let text := ending ++ "1000 0011" ++ ending ++ "0000 0000 11" ++ ending ++ "0000 0000 11" ++ ending ++ "1011 011" ++ String.join (List.replicate 6 ending)
  let p : Parameters := { columns := 8, endOfLine := true }
  shown { p with damaged := 2 } text == some [0b00011111, 0b00011111, 0, 0b00001111] && shown { p with damaged := 1 } text == none
    && shown p text == none && shown { p with damaged := 9, endOfLine := false } text == none
    -- A line that is too short is damaged as well.
    && shown { p with damaged := 1 } (ending ++ "1000" ++ ending ++ "1011 011" ++ String.join (List.replicate 6 ending)) == some [0, 0b00001111]

#guard damaged_lines_are_replaced

/-- spec 070 FR5: what the texts don't allow is refused: a run beyond the line, a word that is none, a pass where there is no `b2`, a change
that is not behind the last one, two words for a multiple of 64, a line without its end where that has to be there, no word for the end of
the picture where there is a number of lines, and a picture without columns; and more bytes than are allowed. -/
def other_data_are_refused : Bool :=
  let p : Parameters := { columns := 8, endOfBlock := false }
  let two : Parameters := { p with k := -1 }
  let stop (p : Parameters) (text : String) (atMost : Nat := 100) : Option Stop := match decode (bytes text) p atMost with
    | .ok _ => none
    | .error stop => some stop
  (stop p "10100").isSome && (stop p "000000001 000").isSome && (stop two "0001 1").isSome && (stop two "0000010 1").isNone
    && (stop two "0000010 0000010 1").isSome && (stop { p with columns := 200 } "11011 11011 00110101").isSome && (stop { p with endOfLine := true } "10011").isSome
    && (stop { p with rows := 2, endOfBlock := true } "10011").isSome && (stop { p with rows := 2 } "10011").isNone && (stop { p with columns := 0 } "1").isSome
    && stop p "10011 10011 10011" 2 == some (.limit "decoded data") && (stop p "10011 10011 10011" 3).isNone
    -- The word for the end of the picture needs no more room.
    && (stop { p with k := -1, endOfBlock := true } "1 1 1 000000000001 000000000001" 3).isNone

#guard other_data_are_refused

/-- spec 070 FR5: the filter of a stream with its parameters (7.4.6, table 11), and with those that hold without any: 1728 elements, 1 for
white, lines by themselves, and six ends of lines at the end. -/
def filter_with_its_parameters : Bool :=
  let decoded (parameters : Dictionary) (data : ByteArray) : Option ByteArray :=
    (Pdf.decoded { version := ⟨2, 0⟩ } [("Filter", .name "CCITTFaxDecode"), ("DecodeParms", .dictionary parameters)] data).toOption
  let own := lines 1728 5 300 1
  let four := lines 30 9 7 5
  let p : Parameters := { k := -3, columns := 30, rows := 9, endOfBlock := false, isByteAligned := true, blackIs1 := true }
  decoded [] (Encode.picture {} own) == some (picture {} own)
    && decoded [("K", .integer (-1)), ("Columns", .integer 30), ("Rows", .integer 9), ("EndOfBlock", .boolean false),
        ("EncodedByteAlign", .boolean true), ("BlackIs1", .boolean true)] (Encode.picture p four) == some (picture p four)
    && decoded [("Columns", .integer 8), ("EndOfLine", .boolean true), ("DamagedRowsBeforeError", .integer 1), ("Rows", .integer 1),
        ("EndOfBlock", .boolean false)] (bytes "000000000001 1000 000000000001") == some ⟨#[0xFF]⟩

#guard filter_with_its_parameters

end Pdf.FaxTest

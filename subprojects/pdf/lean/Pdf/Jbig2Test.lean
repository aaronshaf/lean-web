import Pdf.Filter.Decode
import Pdf.Filter.Encode
import Pdf.Itu.Gen.Jbig2Examples
import Pdf.Jbig2.Write

/-!
# Tests of JBIG2

The text's own examples come first (`Gen.Examples`), whose bytes and answers are read from it. Behind them each way of coding has pictures
that `Encode` writes and that have to come back, and streams that keep to a condition and break it.
-/

namespace Pdf.Jbig2Test

open Jbig2

def bytes (own : List UInt8) : ByteArray := ⟨own.toArray⟩

/-- What a reader gives of some bytes, and at which bit it is then. -/
def read {α : Type} (reader : Reader α) (own : List UInt8) (contexts : ByteArray := .empty) : Option (α × Nat) :=
  match reader { data := bytes own, stop := own.length, contexts } with
  | .ok (a, s) => some (a, s.pos)
  | .error _ => none

/-- A picture as somebody sees it: `#` is 1. -/
def picture (rows : List String) : Bitmap :=
  { width := (rows.head?.map (·.length)).getD 0, height := rows.length,
    pixels := bytes (rows.flatMap fun row => row.toList.map fun c => if c = '#' then 1 else 0) }

/-- The pictures of a file by their pages, where nothing at all is wrong with them. -/
def pagesOf (own : List UInt8) : Option (List (Nat × Bitmap)) :=
  match readPages (bytes own) with
  | .ok (pages, []) => pages.mapM fun (number, page) => match page with
    | .ok { picture, faults := [], .. } => some (number, picture)
    | _ => none
  | _ => none

/-! ## The arithmetic coder (annexes E and G, H.2) -/

/-! Annex G has a decoder that keeps the code the other way round, which needs one step less where the more probable decision comes. It
gives the same, and table H.1 has its code in the last column. -/
namespace Soft

/-- BYTEIN (Figure G.3): a byte is added as what is missing in it. -/
def byteIn (data : ByteArray) (stop bp : Nat) (c : UInt32) : Nat × UInt32 × Nat :=
  if byteAt data stop bp = 0xFF then
    let next := byteAt data stop (bp + 1)
    let missing := (0xFE00 : UInt32) - (next <<< 9)
    if 0x8F < next then (bp, c, 8) else (bp + 1, c + missing, 7)
  else
    let missing := (0xFF00 : UInt32) - (byteAt data stop (bp + 1) <<< 8)
    (bp + 1, c + missing, 8)

/-- INITDEC (Figure G.1): where it is, the code, and how many bits it has left. The interval begins as in the other one. -/
def start (data : ByteArray) (stop first : Nat) : Nat × UInt32 × Nat :=
  let (bp, c, ct) := byteIn data stop first ((byteAt data stop first ^^^ 0xFF) <<< 16)
  (bp, c <<< 7, ct - 7)

def renormalize (data : ByteArray) (stop : Nat) : (fuel bp : Nat) → (c a : UInt32) → (ct : Nat) → Nat × UInt32 × UInt32 × Nat
  | 0, bp, c, a, ct => (bp, c, a, ct)
  | fuel + 1, bp, c, a, ct =>
    let (bp, c, ct) := if ct = 0 then byteIn data stop bp c else (bp, c, ct)
    let (c, a, ct) := (c <<< 1, a <<< 1, ct - 1)
    if a &&& 0x8000 = 0 then renormalize data stop fuel bp c a ct else (bp, c, a, ct)

/-- DECODE (Figure G.2): one decision by its estimate, with what the context holds after it, if it is another one. -/
def decision (data : ByteArray) (stop : Nat) (own : UInt8) (bp : Nat) (c a : UInt32) (ct : Nat) :
    Bool × UInt8 × Nat × UInt32 × UInt32 × Nat :=
  let { qe, more, less } := estimateOf own
  let isMore := own &&& 1 = 1
  let a := a - qe
  let exchange (isLower : Bool) (c : UInt32) : Bool × UInt8 × Nat × UInt32 × UInt32 × Nat :=
    let isLess := isLower != decide (a < qe)
    (isLess != isMore, if isLess then less else more, renormalize data stop 16 bp c (if isLower then qe else a) ct)
  if c >>> 16 < a then if a &&& 0x8000 = 0 then exchange false c else (isMore, own, bp, c, a, ct)
  else exchange true (c - (a <<< 16))

/-- So many decisions in one context. -/
def all (data : ByteArray) (count : Nat) : List Bool :=
  let (bp, c, ct) := start data data.size 0
  let (_, _, _, _, _, out) := count.fold (init := ((0 : UInt8), bp, c, (0x8000 : UInt32), ct, [])) fun _ _ (own, bp, c, a, ct, out) =>
    let (isOne, own, bp, c, a, ct) := decision data data.size own bp c a ct
    (own, bp, c, a, ct, isOne :: out)
  out.reverse

end Soft

def decisions : List Bool := Gen.Examples.decisions.flatMap fun byte => (List.range 8).map fun i => byte.toNat.testBit (7 - i)

def oneContext : ByteArray := bytes [0]

/-- The data of some decisions, each with its context (E.2, Figures E.1 and E.2). -/
def encoded (contexts : ByteArray) (decisions : List (Nat × Bool)) : ByteArray :=
  Encode.finish (decisions.foldl (init := Encode.start contexts) fun coder (context, isOne) => Encode.decision coder context isOne)

/-- spec 070 FR6: the test sequence of H.2 becomes the bytes that the text shows, and comes back from them, with both decoders. -/
def test_sequence_comes_back : Bool :=
  encoded oneContext (decisions.map ((0, ·))) == bytes Gen.Examples.coded
    && (read (do startCoder 30; (List.range 256).mapM fun _ => decision 0) Gen.Examples.coded oneContext).map (·.1) == some decisions
    && Soft.all (bytes Gen.Examples.coded) 256 == decisions
#guard test_sequence_comes_back

/-- spec 070 FR6: before each decision of H.2 every register has what table H.1 says: the estimate, the interval, whether the two values
change their places, and the codes of the encoder and of both decoders. -/
def registers_are_those_of_the_table : Bool :=
  let ofEncoder := Gen.Examples.trace.foldl (init := (true, Encode.start oneContext)) fun (isRight, coder) row =>
    let own := coder.contexts[0]?.getD 0
    let { qe, .. } := estimateOf own
    let isSame := own.toNat = 2 * row.index + row.mps && qe.toNat = row.qe && coder.a.toNat = row.a &&
      (coder.c.toNat, coder.ct) = (row.encoder.1, row.encoder.2.1) &&
      -- The two change their places where the interval gets smaller than what belongs to the less probable one.
      row.isExchanged = (row.a - row.qe < row.qe && row.a - row.qe < 0x8000)
    let coder := Encode.decision coder 0 (row.decision = 1)
    -- The byte is the one behind the decision, for it stands in the row in which it is taken from the code.
    (isRight && isSame && coder.b.toNat = row.encoder.2.2, coder)
  let first : State := { data := bytes Gen.Examples.coded, stop := 30, contexts := oneContext }
  let start := match startCoder 30 first with | .ok (_, s) => s | .error _ => first
  let ofDecoder := Gen.Examples.trace.foldl (init := (true, start)) fun (isRight, s) row =>
    let isSame := (s.c.toNat, s.ct) = row.decoder && s.a.toNat = row.a && (s.contexts[0]?.getD 0).toNat = 2 * row.index + row.mps
    match decision 0 s with
    | .ok (own, s) => (isRight && isSame && own = (row.decision = 1), s)
    | .error _ => (false, s)
  let data := bytes Gen.Examples.coded
  let (bp, c, ct) := Soft.start data 30 0
  let (isSoft, _) := Gen.Examples.trace.foldl (init := (true, (0 : UInt8), bp, c, (0x8000 : UInt32), ct))
    fun (isRight, own, bp, c, a, ct) row =>
      let isSame := c.toNat = row.soft && a.toNat = row.a && own.toNat = 2 * row.index + row.mps
      let (isOne, own, bp, c, a, ct) := Soft.decision data 30 own bp c a ct
      (isRight && isSame && isOne = (row.decision = 1), own, bp, c, a, ct)
  ofEncoder.1 && ofDecoder.1 && isSoft && Gen.Examples.trace.map (·.decision == 1) == decisions
#guard registers_are_those_of_the_table

/-- Some decisions that look like nothing: each in one of three contexts. -/
def mixed (count seed : Nat) : List (Nat × Bool) :=
  ((List.range count).foldl (init := ([], seed)) fun (all, x) _ =>
    let x := (x * 1103515245 + 12345) % 2 ^ 31
    ((x / 2 ^ 16 % 3, x / 2 ^ 8 % 7 < x / 2 ^ 16 % 3) :: all, x)).1

/-- spec 070 FR6: whatever the encoder writes comes back from both forms of the decoder, also where a carry goes through a byte and where
the byte in front of the data is one of eight 1s. -/
def decisions_come_back : Bool :=
  let all := [(0, 1), (1, 2), (9, 3), (100, 4), (3000, 5), (3000, 77)].all fun (count, seed) =>
    let own := mixed count seed
    let data := encoded (bytes [0, 0, 0]) own
    let back := read (do startCoder data.size; own.mapM fun (context, _) => decision context) data.toList (bytes [0, 0, 0])
    back.map (·.1) == some (own.map (·.2)) && data.toList.getLast? == some 0xAC
  let one := (mixed 3000 9).map (·.2)
  let coder := one.foldl (init := Encode.start oneContext 0xFF) fun coder own => Encode.decision coder 0 own
  all && Soft.all (encoded oneContext (one.map ((0, ·)))) 3000 == one && coder.ct ≤ 13 && (Encode.start oneContext 0xFF).ct == 13
#guard decisions_come_back

/-! ## Whole numbers (annex A) -/

/-- spec 070 FR6: numbers at both ends of each range of table A.1 come back, with both signs, and so does the value that is none; and those
of symbols (A.3). The example of A.2 is 12 as 0101000. -/
def numbers_come_back : Bool :=
  let ends : List Int := [0, 1, 2, 3, 4, 12, 19, 20, 83, 84, 339, 340, 4435, 4436, 4437, 100000, 2 ^ 32 + 4435]
  let all : List (Option Int) := none :: (ends ++ ends.map (- ·)).map some
  let own := Encode.output 0 (all.forM (Encode.writeInteger .width))
  let back := read (do resetContexts 0; startCoder own.size; all.mapM fun _ => integer .width) own.toList
  let numbers := [0, 1, 2, 5, 7]
  let symbols := Encode.output 3 (numbers.forM (Encode.writeSymbolNumber 3))
  let again := read (do resetContexts 3; startCoder symbols.size; numbers.mapM fun _ => symbolNumber 3) symbols.toList
  -- A 0 below 0 is written as the value that is none.
  back.map (·.1) == some all && again.map (·.1) == some numbers
#guard numbers_come_back

/-- spec 070 FR6: the examples of A.2 and A.3 with their contexts, many times one after the other, so that each context has learned
something of its own: decisions that are written in the contexts of the text are read as its numbers, a width and a symbol. -/
def numbers_have_the_contexts_of_the_examples : Bool :=
  let (ofWidth, width) := Gen.Examples.ofWidth
  let (ofSymbol, symbol) := Gen.Examples.ofSymbol
  let coded (contexts : ByteArray) (base : Nat) (own : List (Nat × Bool)) : ByteArray :=
    encoded contexts (List.replicate 40 (own.map fun (context, isOne) => (base + context, isOne))).flatten
  let widths := coded (newContexts 0) Label.width.base ofWidth
  let numbers := coded (newContexts 3) Label.symbol.base ofSymbol
  (read (do startCoder widths.size; (List.range 40).mapM fun _ => integer .width) widths.toList (newContexts 0)).map (·.1)
      == some (List.replicate 40 (some (width : Int)))
    && (read (do startCoder numbers.size; (List.range 40).mapM fun _ => symbolNumber 3) numbers.toList (newContexts 3)).map (·.1)
      == some (List.replicate 40 symbol)
#guard numbers_have_the_contexts_of_the_examples

/-! ## Tables of words (annex B) -/

/-- spec 070 FR6: the table of B.4 is read from its segment, is the standard table B.1 with a line that is never used, and has the words
that the text gives it. Nothing is left but the bits that fill its last byte. -/
def the_table_of_the_example_is_read : Bool :=
  let first := (Gen.tables[0]?).getD []
  match read readTable Gen.Examples.firstTable with
  | some (lines, pos) =>
    lines.filter (·.wordLength ≠ 0) == first && lines.any (fun line => line.wordLength = 0 && line.kind = .lower && line.least = -1)
      && wordsOf (lines.map (·.wordLength)) == [some 0, some 2, some 6, none, some 7] && pos == 8 * 13 - 7
  | none => false
#guard the_table_of_the_example_is_read

open Encode (bitsOf packed wordOf)

/-- spec 070 FR6: each line of each standard table gives the numbers at both ends of its range by its word and the bits behind it, those
that go on below count down, and the line for no number gives none (B.5). The two that have no end go as far as four bytes do (B.2), and one
more is refused. -/
def standard_tables_have_their_ranges : Bool :=
  Gen.tables.zipIdx.all fun (lines, i) =>
    let words := wordsOf (lines.map (·.wordLength))
    (lines.zip words).all fun (line, word) =>
      let number (offset : Nat) : Option (Option Int) :=
        let own := bitsOf line.wordLength (word.getD 0) ++ bitsOf line.rangeLength offset
        (read (Table.standard (i + 1)).read (packed own)).bind fun (value, pos) => if pos = own.length then some value else none
      let last := 2 ^ line.rangeLength - 1
      match line.kind with
      | .none => number 0 == some none
      | .range => number 0 == some (some line.least) && number last == some (some (line.least + last))
      | .lower => number 0 == some (some line.least) && number (line.least + 2 ^ 31).toNat == some (some (-2 ^ 31)) &&
          number (line.least + 2 ^ 31 + 1).toNat == none
      | .upper => number 0 == some (some line.least) && number (2 ^ 31 - 1 - line.least).toNat == some (some (2 ^ 31 - 1)) &&
          number (2 ^ 31 - line.least).toNat == none
#guard standard_tables_have_their_ranges

/-- spec 070 FR6: the first word of each length is behind all shorter ones, so that no word begins another one, in each standard table; and
a table with more words than its lengths have room for is refused (B.3, B.4). -/
def words_are_told_apart : Bool :=
  let isOne (lengths : List Nat) : Bool :=
    let words := (lengths.zip (wordsOf lengths)).filterMap fun (length, word) => word.map ((length, ·))
    words.zipIdx.all fun ((length, word), i) => words.zipIdx.all fun ((length', word'), j) =>
      i = j || length' < length || word' >>> (length' - length) ≠ word
  Gen.tables.all (fun lines => isOne (lines.map (·.wordLength)) && areWords (lines.map (·.wordLength)))
    && !areWords [1, 1, 1] && !areWords [1, 2, 2, 2] && areWords [0, 0] && areWords [2, 2, 1]
#guard words_are_told_apart

/-- spec 070 FR6: the lengths of the words of 32 symbols are those of 7.4.3.1.7, and the last byte is read as a whole; a run that goes
beyond the last symbol is refused, and so are symbols without a run and a run that repeats a length where there is none. -/
def words_of_symbols_are_read : Bool :=
  let lengths := [0, 0, 0, 9, 6, 6, 6, 6, 3, 4, 4, 4, 4, 4, 4, 0, 7, 9, 8, 7, 5, 5, 5, 5, 5, 5, 3, 6, 7, 4, 7, 7]
  read (readSymbolLengths 32) Gen.Examples.symbolWords == some (lengths, 8 * 27)
    && (read (readSymbolLengths 24) Gen.Examples.symbolWords).isNone && (read (readSymbolLengths 60) Gen.Examples.symbolWords).isNone
    && runLengths 32 0 none == none && runLengths 32 3 (some 7) == some [7, 7, 7, 7, 7, 7]
    && runLengths 33 7 none == some (List.replicate 10 0) && runLengths 34 127 none == some (List.replicate 138 0)
#guard words_of_symbols_are_read

/-! ## Segments (7.2) and the stream of H.1 -/

/-- spec 070 FR6: the two headers of 7.2.8 are what the text says of them. In the second one the two bytes that say which segments are still
needed stand the other way round than 7.2.4 has them, which is what is read here: what the text says of them comes out of `FD 02`. -/
def headers_of_the_examples_are_read : Bool :=
  let short : Header :=
    { number := 32, kind := .region .text (.immediate false), page := 4, isDeferred := true, isRetained := true, length := some 9,
      others := [(2, true), (30, false), (5, true)] }
  let long : Header :=
    { number := 564, kind := .symbols, page := 1025, isRetained := true, length := some 9,
      others := [(256, false), (2, true), (30, true), (5, true), (512, true), (513, true), (514, true), (515, false), (516, true)] }
  let own := Gen.Examples.longHeader ++ [0, 0, 0, 9]
  let exchanged := own.take 9 ++ [0xFD, 0x02] ++ own.drop 11
  let opposite := long.others.map fun (other, isNeeded) => (other, !isNeeded)
  read readHeader (Gen.Examples.shortHeader ++ [0, 0, 0, 9]) == some (short, 8 * 14)
    && read readHeader exchanged == some (long, 8 * 37)
    && read readHeader own == some ({ long with isRetained := false, others := opposite }, 8 * 37)
#guard headers_of_the_examples_are_read

/-- spec 070 FR6: the stream of H.1 has the headers that the text describes, its first two pages are the same picture, one by words and by
the coder of T.6 and one by the arithmetic coder, and the third one is the line of text on them, whose symbols are refined and drawn
together. -/
def the_stream_of_the_text_is_decoded : Bool :=
  let headers := match readFile (bytes Gen.Examples.stream) with
    | .ok (header, segments, _) => if header = { isSequential := true, pages := some 3 } then segments.map fun own =>
        (own.header.number, own.header.others.map (·.1), own.header.page, own.stop - own.first) else []
    | .error _ => []
  let text := picture [
    ".####....####...####....####....####.",
    "#....#.......#..#...#.......#..#....#",
    "#........#####..#...#...#####..#.....",
    "#.......#....#..#...#..#....#..#.....",
    "#....#..#....#..####...#....#..#....#",
    ".####....#####..#.......#####...####.",
    "................#....................",
    "................#...................."]
  headers == (Gen.Examples.headers.map fun (number, _, others, page, length) => (number, others, page, length)) &&
    match pagesOf Gen.Examples.stream with
    | some [(1, first), (2, second), (3, third)] =>
      first.width = 64 && first.height = 56 && first == second && third == text && first.part 4 1 37 8 == text
        -- The frame around the grays, two pixels wide.
        && first.part 4 11 54 2 == .filled 54 2 1 && first.part 4 13 2 40 == .filled 2 40 1 && first.part 6 13 10 2 == .filled 10 2 0
        -- The last pattern of the dictionary, at the lower right corner of the grid.
        && first.part 44 47 4 4 == .filled 4 4 1
    | _ => false
#guard the_stream_of_the_text_is_decoded


/-! ## Pictures that come back -/

/-- A picture that looks like nothing, with rows that are as the one above them in between. -/
def noise (width height seed : Nat) : Bitmap :=
  { width, height, pixels := bytes ((List.range (width * height)).map fun i =>
      let row := i / width - (if i / width % 4 = 3 then 1 else 0)
      let x := (row * width + i % width + seed) * 2654435761 % 2 ^ 32
      if x / 2 ^ 13 % 5 < 2 then 1 else 0) }

def pageOf (width height : Nat) (more : PageInfo → PageInfo := id) : List UInt8 :=
  Encode.segment 0 48 1 [] (Encode.page (more
    { width, height := some height, resolution := (0, 0), isLossless := true, hasRefinements := true, needsBuffers := true, pixel := 0,
      operator := .or, isOverridden := true, stripe := none }))

/-- A page of these segments behind the first one, and its end. -/
def whole (first : List UInt8) (rest : List (List UInt8)) (isExtended : Bool := false) : List UInt8 :=
  (Encode.file 1 (first ++ rest.flatten ++ Encode.segment 99 49 1 [] []) isExtended).toList

/-- The picture of its only page, where nothing is wrong. -/
def only (own : List UInt8) : Option Bitmap := match pagesOf own with | some [(1, own)] => some own | _ => none

def everywhere (own : Bitmap) : Info := { width := own.width, height := own.height, x := 0, y := 0, operator := .or }

/-- spec 070 FR6: a generic region comes back with each template, with and without typical rows, with its adaptive pixels at their nominal
places and at others, one of them on top of another pixel of the template, and as wide as one pixel. -/
def generic_regions_come_back : Bool :=
  [(0, false), (0, true), (1, false), (2, false), (3, false)].all fun (template, isExtended) => [false, true].all fun isTypical =>
    let count := adaptiveCount template isExtended
    let far : List (Int × Int) := (List.range count).map fun (i : Nat) => if i % 2 = 0 then (-20 + (i : Int), 0) else (17 - (i : Int), -3)
    let field := [(-128, 0), (127, -1), (-128, -128), (127, -128)]
    let own := (List.range count).map fun i => field[i % 4]?.getD (-1, 0)
    let sizes := [(33, 11), (1, 5), (140, 3)]
    [nominal template isExtended, far, own, List.replicate count (-1, 0)].all fun adaptive => sizes.all fun (width, height) =>
      let picture := noise width height (template + width)
      let g : Generic := { template, isExtended, isTypical, adaptive }
      let own := [Encode.segment 1 38 1 [] (Encode.genericSegment (everywhere picture) picture g)]
      -- The file says whether there are twelve of them (D.4.2).
      only (whole (pageOf width height) own isExtended) == some picture && (!isExtended || only (whole (pageOf width height) own) == none)
#guard generic_regions_come_back

/-- spec 070 FR6: a region by the coder of T.6 comes back with the word for its end and without it (6.2.6). -/
def regions_by_fax_come_back : Bool :=
  [(33, 11), (1, 5), (200, 3)].all fun (width, height) => [true, false].all fun hasEnd =>
    let picture := noise width height 5
    only (whole (pageOf width height) [Encode.segment 1 39 1 [] (Encode.mmrSegment (everywhere picture) picture hasEnd)]) == some picture
#guard regions_by_fax_come_back

/-- spec 070 FR6: a region whose length isn't known has it in its data (7.2.7): up to the end of what is coded, whatever the places of its
adaptive pixels look like, and it can have fewer rows than its header says (7.4.6.4). More of them are refused. A page that doesn't say how
high it is grows by the rows that there are, however many the header has. -/
def regions_of_unknown_length_are_read : Bool :=
  let picture := noise 30 6 8
  let unknown (data : List UInt8) (rows : Nat) : List UInt8 :=
    let own := Encode.segment 1 38 1 [] (data ++ Encode.number 4 rows)
    own.take 7 ++ [0xFF, 0xFF, 0xFF, 0xFF] ++ own.drop 11
  let page := pageOf 30 9
  let info := { everywhere picture with height := 9 }
  -- The first adaptive pixel is at (-1, -84), whose two bytes are those of the end.
  let g : Generic := { template := 2, adaptive := [(-1, -84)] }
  let coded := Encode.genericSegment info picture g
  let byFax := Encode.mmrSegment info picture true
  let grown := picture.grow 9 0
  let striped := pageOf 30 0 fun own => { own with height := none, stripe := some 9 }
  let stop (last : Nat) := Encode.segment 2 50 1 [] (Encode.number 4 last)
  let high := Encode.genericSegment { info with height := 2 ^ 31 } picture g
  only (whole page [unknown coded 6]) == some grown && only (whole page [unknown (byFax ++ [0, 0]) 6]) == some grown
    && only (whole page [unknown coded 10]) == none
    && only (whole striped [unknown high 6, stop 5]) == some picture && only (whole striped [unknown high 6, stop 8]) == some grown
#guard regions_of_unknown_length_are_read

/-- spec 070 FR6: a refinement comes back with both templates, typical and not, of the page and of a region that waits, whose place and
operator it has; its reference can have another place (6.3). -/
def refinements_come_back : Bool :=
  let before := noise 40 12 3
  let picture := (noise 40 12 3).draw (noise 7 5 9) 11 4 .xor
  [0, 1].all fun template => [false, true].all fun isTypical =>
    let adaptive := if template = 0 then [(-3, -1), (4, 5)] else []
    let r : Refinement := { template, isTypical, adaptive, reference := before }
    let first (type : Nat) := Encode.segment 1 type 1 [] (Encode.genericSegment (everywhere before) before {})
    let second (others : List Nat) (operator : Jbig2.Operator) :=
      Encode.segment 2 42 1 others (Encode.refinementSegment { everywhere picture with operator } picture r)
    let ofPage := only (whole (pageOf 40 12) [first 38, second [] .replace])
    let ofRegion := only (whole (pageOf 40 12) [first 36, second [1] .or])
    let moved : Refinement := { r with dx := -2, dy := 3 }
    let own := Encode.output 0 (Encode.writeRefinement picture moved)
    let back := read (do resetContexts 0; startCoder own.size; readRefinement 40 12 moved) own.toList
    ofPage == some picture && ofRegion == some picture && back.map (·.1) == some picture
#guard refinements_come_back

/-- spec 070 FR6: a refinement of a page without a height finds the page's first value in the rows that nothing has reached yet (7.4.7.4;
8.2, steps 2 and 3): all of them, or those below a region, and to the right of the page there is still nothing. -/
def a_page_that_grows_is_refined : Bool :=
  let picture := noise 12 6 7
  [0, 1].all fun template => [0, 1].all fun (pixel : UInt8) => [0, 4].all fun drawn =>
    let first := noise 10 drawn 3
    let page := pageOf 10 0 fun own => { own with height := none, stripe := some 6, pixel }
    let there := (first.grow 6 pixel).part 0 0 12 6
    let r : Refinement := { template, adaptive := if template = 0 then nominalRefinement else [], reference := there }
    let region := if drawn = 0 then []
      else [Encode.segment 1 38 1 [] (Encode.genericSegment { everywhere first with operator := .replace } first {})]
    let refined := Encode.segment 2 42 1 [] (Encode.refinementSegment { everywhere picture with operator := .replace } picture r)
    only (whole page (region ++ [refined, Encode.segment 3 50 1 [] (Encode.number 4 5)])) == some (picture.part 0 0 10 6)
#guard a_page_that_grows_is_refined

/-! ## Symbols and text -/

/-- Three symbols of two heights. -/
def symbols : List Bitmap :=
  [picture ["#.#", "###"], picture ["####", "#..#"], picture ["#", "#", "#", "#"]]

def dictionary : List UInt8 := Encode.segment 1 0 1 [] (Encode.symbolSegment symbols {})

/-- Where the corner of a symbol is that a line of text begins with, and what its picture covers: a line by itself, `S` along it. -/
def drawn (corner : Corner) (isTransposed : Bool) : Option Bitmap :=
  let info : Info := { width := 20, height := 20, x := 0, y := 0, operator := .or }
  let t : Text := { count := 3, symbolBits := 2, corner, isTransposed, offset := 1, stripBits := 1 }
  only (whole (pageOf 20 20) [dictionary, Encode.segment 2 6 1 [1] (Encode.textSegment info t symbols.toArray
    [(3, [{ distance := 5, symbol := 0, inStrip := 1 }, { distance := 1, symbol := 2 }]), (4, [{ distance := -2, symbol := 1 }])])])

/-- spec 070 FR6: text with each corner and both directions (6.4.5). The first symbol has its corner at 5 on S and at 3 strips of 2 and 1
more on T; the next one is behind its last pixel, 1 for the offset and 1 more; and the second strip is 4 strips further, 2 before the first
S. -/
def corners_and_directions : Bool :=
  let of (places : List (Nat × Nat × Nat)) : Bitmap :=
    places.foldl (init := .filled 20 20 0) fun all (i, x, y) => all.draw (symbols[i]?.getD default) x y .or
  -- Each corner gives the place of the first pixel of the symbols `0`, `2` and `1`, which are 3, 1 and 4 wide and 2, 4 and 2 high.
  drawn .topLeft false == some (of [(0, 5, 7), (2, 9, 6), (1, 3, 14)])
    && drawn .bottomLeft false == some (of [(0, 5, 6), (2, 9, 3), (1, 3, 13)])
    && drawn .topRight false == some (of [(0, 5, 7), (2, 9, 6), (1, 3, 14)])
    && drawn .bottomRight false == some (of [(0, 5, 6), (2, 9, 3), (1, 3, 13)])
    && drawn .topLeft true == some (of [(0, 7, 5), (2, 6, 8), (1, 14, 3)])
    && drawn .bottomLeft true == some (of [(0, 7, 5), (2, 6, 8), (1, 14, 3)])
    && drawn .topRight true == some (of [(0, 5, 5), (2, 6, 8), (1, 11, 3)])
    && drawn .bottomRight true == some (of [(0, 5, 5), (2, 6, 8), (1, 11, 3)])
#guard corners_and_directions

/-- spec 070 FR6: a symbol of a text can be refined before it is drawn, with another size and place (6.4.11, table 12), and symbols that lie
outside of the region leave there what is outside (6.4.5). -/
def symbols_of_a_text_are_refined : Bool :=
  let refined := noise 6 7 2
  let info : Info := { width := 12, height := 6, x := 2, y := 1, operator := .xor }
  let t : Text := { count := 2, symbolBits := 2, isRefining := true, template := 1, pixel := 1, operator := .xor }
  let first : List Encode.Instance := [{ distance := -1, symbol := 1 }, { distance := 3, symbol := 0, refined := some (refined, -1, 2) }]
  let own := only (whole (pageOf 20 20)
    [dictionary, Encode.segment 2 7 1 [1] (Encode.textSegment info t symbols.toArray [(1, first)])])
  let region := ((Bitmap.filled 12 6 1).draw (symbols[1]?.getD default) (-1) 1 .xor).draw refined 5 1 .xor
  own == some ((Bitmap.filled 20 20 0).draw region 2 1 .xor)
#guard symbols_of_a_text_are_refined

/-- A table with one line for numbers from `least` on, and perhaps one for none. -/
def tableFrom (least : Int) (rangeLength : Nat) (hasNone : Bool := false) : List Gen.Line :=
  [{ kind := .range, least, wordLength := 1, rangeLength }, { kind := .lower, least := least - 1, wordLength := 0, rangeLength := 32 },
    { kind := .upper, least := least + 2 ^ rangeLength, wordLength := 0, rangeLength := 32 }] ++
    if hasNone then [{ kind := .none, least := 0, wordLength := 1, rangeLength := 0 }] else []

def standard (number : Nat) : List Gen.Line := Gen.tables[number - 1]?.getD []

/-- Some bits, and data in whole bytes behind them. -/
def withBytes (own : List Bool) (data : ByteArray) : List Bool :=
  own ++ List.replicate ((8 - own.length % 8) % 8) false ++ data.toList.flatMap fun byte => bitsOf 8 byte.toNat

/-- spec 070 FR6: a dictionary takes the tables that it names for the values that say so, in their order (7.4.2.1.6 with its example): the
first one for heights and the second one for how many symbols one is made of. Its symbol refines one that another dictionary has handed to
it. -/
def a_dictionary_uses_tables_of_others : Bool :=
  let refined := noise 6 5 12
  let (heights, counts) := (tableFrom 2 4, tableFrom 1 3)
  let tables := [Encode.segment 2 53 1 [] (Encode.tableSegment heights), Encode.segment 3 53 1 [] (Encode.tableSegment counts)]
  let reference := symbols[1]?.getD default
  let data := Encode.output 0 (Encode.writeRefinement refined { reference, dx := 1, dy := -1 })
  let own := withBytes (wordOf heights (some 5) ++ wordOf (standard 2) (some 6) ++ wordOf counts (some 1) ++ bitsOf 2 1 ++
      wordOf (standard 15) (some 1) ++ wordOf (standard 15) (some (-1)) ++ wordOf (standard 1) (some data.size)) data ++
    wordOf (standard 2) none ++ wordOf (standard 1) (some 3) ++ wordOf (standard 1) (some 1)
  let flags := 1 + 2 + 3 * 4 + 128
  let made (others : List Nat) := Encode.segment 4 0 1 others
    (Encode.number 2 flags ++ [0xFF, 0xFF, 0xFF, 0xFF] ++ Encode.number 4 1 ++ Encode.number 4 1 ++ packed own)
  let info : Info := { width := 20, height := 20, x := 0, y := 0, operator := .or }
  let text := Encode.segment 5 6 1 [4]
    (Encode.textSegment info { count := 1, symbolBits := 0 } #[refined] [(3, [{ distance := 2, symbol := 0 }])])
  let shown (others : List Nat) := only (whole (pageOf 20 20) ([dictionary] ++ tables ++ [made others, text]))
  shown [1, 2, 3] == some ((Bitmap.filled 20 20 0).draw refined 2 3 .or) && shown [1, 3, 2] == none && shown [1, 2] == none

/-- spec 070 FR6: a text takes up to eight tables of others in their order (7.4.3.1.6), each of which begins with another number here, so
that no two can change their places. The words of its symbols are its own (7.4.3.1.7), and one of the two symbols is refined (6.4.11). -/
def a_text_uses_tables_of_others : Bool :=
  let refined := noise 4 4 21
  let all := [tableFrom (-7) 5, tableFrom (-5) 5 true, tableFrom (-3) 5, tableFrom (-6) 5, tableFrom (-4) 5, tableFrom (-2) 5,
    tableFrom (-8) 5, tableFrom 3 7]
  let word (table : Nat) (value : Option Int) := wordOf (all[table]?.getD []) value
  let tables := all.zipIdx.map fun (own, i) => Encode.segment (10 + i) 53 1 [] (Encode.tableSegment own)
  let reference := symbols[0]?.getD default
  let data := Encode.output 0 (Encode.writeRefinement refined { template := 1, adaptive := [], reference, dx := 0, dy := 2 })
  let lengths := (List.range 35).flatMap fun run => bitsOf 4 (if run = 1 || run = 2 then 1 else 0)
  let own := withBytes (lengths ++ [false, true, true]) .empty ++
    withBytes (word 2 (some 0) ++ word 2 (some 3) ++ word 0 (some 4) ++ [true] ++ [true, true] ++ [false] ++
      word 1 (some 2) ++ [false] ++ [false] ++ [true] ++ word 3 (some 1) ++ word 4 (some 2) ++ word 5 (some 0) ++ word 6 (some 1) ++
      word 7 (some data.size)) data ++ word 1 none
  let info : Info := { width := 20, height := 20, x := 0, y := 0, operator := .or }
  let flags := 1 + 2 + 4 + 16 + 2 ^ 15
  let text (order : List Nat) := Encode.segment 30 6 1 ([1] ++ order.map (10 + ·))
    (Encode.info info ++ Encode.number 2 flags ++ Encode.number 2 (2 ^ 15 - 1) ++ Encode.number 4 2 ++ packed own)
  let shown (order : List Nat) := only (whole (pageOf 20 20) ([dictionary] ++ tables ++ [text order]))
  shown (List.range 8) == some (((Bitmap.filled 20 20 0).draw (symbols[2]?.getD default) 4 7 .or).draw refined 6 6 .or)
    && shown [0, 1, 2, 3, 4, 6, 5, 7] ≠ shown (List.range 8) && shown [0, 1, 2, 4, 3, 5, 6, 7] ≠ shown (List.range 8)
    && shown (List.range 7) == none && shown [1, 0, 2, 3, 4, 5, 6, 7] == none

/-- spec 070 FR6: dictionaries and texts take the tables that they name for the values that say so, in their order (7.4.2.1.6, 7.4.3.1.6). -/
def tables_of_others_are_used : Bool := a_dictionary_uses_tables_of_others && a_text_uses_tables_of_others
#guard tables_of_others_are_used

/-- spec 070 FR6: a dictionary goes on with the contexts of the last one that it names (7.4.2.2, steps 3 and 7; E.3.8), if that one has kept
them and has the same template; without them its data are others. -/
def contexts_are_handed_on : Bool :=
  let own := [noise 9 7 31, noise 12 7 32]
  let first := (Encode.writeSymbols symbols {}).run (Encode.start (newContexts 0)) |>.2
  let contexts := first.contexts.extract 0 Label.ofPictures ++ (newContexts 0).extract Label.ofPictures (newContexts 0).size
  let second := Encode.finish ((Encode.writeSymbols own {} symbols.length).run (Encode.start contexts)).2
  let kept := Encode.symbolSegment symbols {}
  let going := Encode.number 2 256 ++ Encode.places (nominal 0 false) ++ Encode.number 4 2 ++ Encode.number 4 2 ++ second.toList
  let info : Info := { width := 30, height := 9, x := 0, y := 0, operator := .or }
  let strip : List Encode.Instance := [{ distance := 0, symbol := 0 }, { distance := 2, symbol := 1 }]
  let text := Encode.segment 3 6 1 [2] (Encode.textSegment info { count := 2, symbolBits := 1 } own.toArray [(1, strip)])
  let shown (isKept : Bool) := whole (pageOf 30 9)
    [Encode.segment 1 0 1 [] (if isKept then kept.set 0 2 else kept), Encode.segment 2 0 1 [1] going, text]
  only (shown true) == some (((Bitmap.filled 30 9 0).draw (own[0]?.getD default) 0 1 .or).draw (own[1]?.getD default) 10 1 .or)
    && only (shown false) == none
#guard contexts_are_handed_on

/-! ## Halftones -/

/-- Patterns of grays, by how many pixels are 1. -/
def patterns (count width height : Nat) : List Bitmap := (List.range count).map fun gray =>
  { width, height, pixels := bytes ((List.range (width * height)).map fun i => if (i * 7 + 3) % (width * height) < gray then 1 else 0) }

/-- spec 070 FR6: a halftone comes back with each template, with a grid that is straight and one that is turned, with numbers that are left
out where their patterns are outside of the region, and with every operator (6.6). The place of a pattern is that of Figure 26: a row is one
step `(dy, dx)` further, and a column one step `(dx, -dy)`. -/
def halftones_come_back : Bool :=
  let own := patterns 11 3 4
  let dictionary (template : Nat) := Encode.segment 1 16 1 [] (Encode.patternSegment template own)
  let info : Info := { width := 26, height := 19, x := 1, y := 2, operator := .replace }
  [0, 1, 2, 3].all fun template => [Jbig2.Operator.or, .and, .xor, .xnor, .replace].all fun operator => [false, true].all fun isSkipping =>
    [(0, 0, 4 * 256, 0), (-300, 700, 700, 450)].all fun (x, y, dx, dy) =>
      let pixel : UInt8 := if template = 1 then 1 else 0
      let h : Halftone := { template, isSkipping, operator, pixel, gridWidth := 7, gridHeight := 6, x, y, dx, dy }
      let place (row column : Nat) : Int × Int :=
        ((x + (row : Int) * dy + (column : Int) * dx) / 256, (y + (row : Int) * dx - (column : Int) * dy) / 256)
      let isOut (row column : Nat) : Bool := let (x, y) := place row column; x ≤ -3 || 26 ≤ x || y ≤ -4 || 19 ≤ y
      let value (row column : Nat) : Nat := if isSkipping && isOut row column then 0 else (row * 5 + column * 3 + template) % 11
      let grid := (List.range 6).flatMap fun row => (List.range 7).map fun column => (row, column)
      let region := grid.foldl (init := Bitmap.filled 26 19 h.pixel) fun region (row, column) =>
        let (x, y) := place row column
        region.draw (own[value row column]?.getD default) x y operator
      let data := Encode.halftoneSegment info h own (grid.map fun (row, column) => value row column)
      only (whole (pageOf 40 30) [dictionary template, Encode.segment 2 22 1 [1] data])
        == some ((Bitmap.filled 40 30 0).draw region 1 2 .or)
#guard halftones_come_back

/-! ## Regions on a page (8.2) -/

/-- spec 070 FR6: the four examples of 8.2: a page without regions, three that are drawn at once, two that wait for what refines them while
others are drawn, and a refinement of the page between two that are drawn. -/
def examples_of_drawing : Bool :=
  let page := pageOf 30 12 fun own => { own with isOverridden := false }
  let (a, b, c) := (noise 12 8 41, noise 14 9 42, noise 11 7 43)
  let info (own : Bitmap) (x y : Nat) : Info := { width := own.width, height := own.height, x, y, operator := .or }
  let region (number type : Nat) (own : Bitmap) (x y : Nat) := Encode.segment number type 1 [] (Encode.genericSegment (info own x y) own {})
  let refining (number other : Nat) (before own : Bitmap) (x y : Nat) :=
    Encode.segment number 42 1 [other] (Encode.refinementSegment (info own x y) own { reference := before })
  let drawn (all : List (Bitmap × Nat × Nat)) : Bitmap :=
    all.foldl (init := .filled 30 12 0) fun page (own, x, y) => page.draw own x y .or
  let text := (Bitmap.filled 20 6 0).draw (symbols[1]?.getD default) 3 2 .or
  let lines := Encode.textSegment (info text 9 5) { count := 1, symbolBits := 2 } symbols.toArray [(2, [{ distance := 3, symbol := 1 }])]
  let (a', b') := (noise 12 8 44, noise 14 9 45)
  let before := drawn [(a, 0, 0), (b, 9, 2)]
  let part := noise 10 6 46
  let onPage := Encode.segment 5 42 1 []
    (Encode.refinementSegment { info part 4 3 with operator := .replace } part { reference := before.part 4 3 10 6 })
  let first := only (whole (pageOf 30 12 fun own => { own with pixel := 1 }) [])
  let second (order : List (List UInt8)) := only (whole page (dictionary :: order))
  let three := [Encode.segment 3 7 1 [1] lines, region 4 39 a 0 0, region 6 39 b 9 2]
  let third := only (whole page [dictionary, region 7 36 a 0 0, region 8 36 b 9 2, refining 13 8 b b' 9 2, refining 14 7 a a' 0 0,
    Encode.segment 19 6 1 [1] lines, region 22 38 c 15 4])
  let fourth := only (whole page [region 3 38 a 0 0, region 4 38 b 9 2, onPage, region 6 38 c 15 4])
  first == some (.filled 30 12 1)
    && second three == some (drawn [(text, 9, 5), (a, 0, 0), (b, 9, 2)])
    && third == some (drawn [(b', 9, 2), (a', 0, 0), (text, 9, 5), (c, 15, 4)])
    && fourth == some ((before.draw part 4 3 .replace).draw c 15 4 .or)
#guard examples_of_drawing

/-! ## What a stream keeps to -/

/-- What is noted of the first page of a stream, or why it stops, by the sections of T.88. -/
def problems (own : List UInt8) : List Wrong :=
  match readPages (bytes own) with
  | .ok ((_, .ok page) :: _, faults) => (faults ++ page.faults).map (·.wrong)
  | .ok ((_, .error (.wrong fault)) :: _, _) => [fault.wrong]
  | .error (.wrong fault) => [fault.wrong]
  | _ => []

/-- spec 070 FR6: a page grows with its stripes where it doesn't say how high it is, and ends with the last one (7.4.8.2, 7.4.9, 7.4.10);
what changes a stripe that is done, a stripe that is too high and one that goes up are noted, and so is a region behind the last one. -/
def pages_have_stripes : Bool :=
  let top := noise 16 4 1
  let striped (own : PageInfo) : PageInfo := { own with height := none, stripe := some 4 }
  let region (number y : Nat) := Encode.segment number 38 1 [] (Encode.genericSegment { everywhere top with y } top {})
  let stop (number last : Nat) := Encode.segment number 50 1 [] (Encode.number 4 last)
  let page := pageOf 16 0 striped
  only (whole page [region 1 0, stop 2 3, region 3 4, stop 4 7]) == some ((Bitmap.filled 16 8 0).draw top 0 0 .or |>.draw top 0 4 .or)
    && only (whole page [region 1 0, stop 2 3, stop 3 5]) == some ((Bitmap.filled 16 6 0).draw top 0 0 .or)
    && problems (whole page [region 1 0, stop 2 3, region 3 2, stop 4 5]) == [.jbig2 "7.4.10"]
    && problems (whole page [region 1 0, stop 2 6]) == [.jbig2 "7.4.10"]
    && problems (whole page [region 1 0, stop 2 3, stop 3 2]) == [.jbig2 "7.4.10"]
    && problems (whole page [region 1 0, stop 2 3, region 3 4]) == [.jbig2 "7.4.9"]
    && problems (whole page [region 1 0]) == [.jbig2 "7.4.9"]
#guard pages_have_stripes

/-- spec 070 FR6: what a stream may not have is noted where it is clear what is meant, and refused where it isn't: a region in front of its
page, a segment behind the last one, one that names what isn't there or what it can't name, a second one with a number, a page without an
end or with another number than 1, a region that still waits at the end, one with another operator than the page's, and data behind the end
of the file (7.2.2, 7.2.5, 7.2.6, 7.3.1, 7.4.8, 7.4.8.5, 7.4.9, 7.4.11, 8.2). -/
def conditions_of_a_stream : Bool :=
  let own := noise 9 3 4
  let region (number : Nat) (others : List Nat) (type : Nat := 38) (page : Nat := 1) :=
    Encode.segment number type page others (Encode.genericSegment (everywhere own) own {})
  let page := pageOf 9 3
  let strict := pageOf 9 3 fun own => { own with isOverridden := false, operator := .and }
  let last := Encode.segment 98 49 1 [] []
  let second := [Encode.segment 0 48 2 [] (page.drop 11), region 1 [] 38 2, Encode.segment 2 49 2 [] []].flatten
  problems (whole page [region 1 []]) == []
    && problems (whole [] [region 1 []]) == [.jbig2 "7.4.8"]
    && problems (whole page [last, region 97 []]) == [.jbig2 "D.1", .jbig2 "7.4.9"]
    && problems (whole page [region 2 [1]]) == [.jbig2 "7.2.5"]
    && problems (whole page [region 1 [], region 2 [1]]) == [.jbig2 "7.3.1"]
    && problems (whole page [region 1 [], region 1 []]) == [.jbig2 "7.2.2"]
    && problems (whole page [region 1 [] 36]) == [.jbig2 "8.2"]
    && problems (Encode.file 1 page).toList == [.jbig2 "7.4.9"]
    && problems (Encode.file 2 (page ++ last)).toList == [.jbig2 "D.4.3"]
    && problems (Encode.file 1 second).toList == [.jbig2 "7.2.6"]
    && problems (Encode.file 1 (page ++ last ++ Encode.segment 99 51 0 [] [])).toList == []
    && problems (Encode.file 1 (page ++ last ++ Encode.segment 99 51 0 [] [] ++ [0])).toList == [.jbig2 "7.4.11"]
    && problems (whole strict [region 1 []]) == [.jbig2 "7.4.8.5"]
#guard conditions_of_a_stream

/-- spec 070 FR6: a segment that nothing needs any more isn't named again (7.2.4), and one that only its remarks need stands right in front
of them (7.2.3). Both are noted, for what is meant is clear, and the picture is the same. -/
def segments_are_kept_as_long_as_they_say : Bool :=
  let own := noise 9 3 4
  let region (number : Nat) := Encode.segment number 38 1 [] (Encode.genericSegment (everywhere own) own {})
  let isDeferred (segment : List UInt8) : List UInt8 := segment.set 4 (segment[4]?.getD 0 + 128)
  let isOver (segment : List UInt8) : List UInt8 := segment.set 5 (segment[5]?.getD 0 - 1)
  let about (number : Nat) := Encode.segment number 62 1 [1] (Encode.number 4 0x20000000 ++ [0])
  let page := pageOf 9 3
  -- The long form of the count is for more than four (7.2.4): what the short one says in one byte takes five bytes here.
  let long (segment : List UInt8) : List UInt8 := segment.take 5 ++ [0xE0, 0, 0, 1] ++ [3] ++ segment.drop 6
  problems (whole page [isDeferred (region 1), about 2, about 3]) == []
    && problems (whole page [isDeferred (region 1), about 2, region 3, about 4]) == [.jbig2 "7.2.3"]
    && problems (whole page [isOver (region 1), about 2]) == [.jbig2 "7.2.4"]
    && problems (whole page [region 1, region 2, about 3]) == []
    && problems (whole page [region 1, long (about 2)]) == [.jbig2 "7.2.4"]
#guard segments_are_kept_as_long_as_they_say

/-- spec 070 FR6: remarks are pairs of texts, of one byte or two for a character (7.4.15), as in the example of 7.4.15.1; an extension that
is needed and that nobody knows stops the reader, and any other one doesn't (7.4.14). The profiles of a stream are listed in front
(7.4.12). -/
def remarks_and_profiles_are_read : Bool :=
  let texts (size : Nat) (all : List String) : List UInt8 :=
    all.flatMap (fun text => (text.toList.map (·.toNat) ++ [0]).flatMap (Encode.number size)) ++ Encode.number size 0
  let one := Encode.segment 2 62 1 [] (Encode.number 4 0x20000000 ++ texts 1 ["Title", "Zähne", "Author", ""])
  let two := Encode.segment 3 62 1 [2] (Encode.number 4 0x20000002 ++ texts 2 ["名", "歯"])
  let other (type : Nat) := Encode.segment 3 62 1 [] (Encode.number 4 type ++ [1, 2, 3])
  let first := Encode.segment 0 52 0 [] (Encode.number 4 1 ++ Encode.number 4 3)
  let own := Encode.segment 4 52 1 [] (Encode.number 4 2 ++ Encode.number 4 3 ++ Encode.number 4 2)
  let page := (pageOf 1 1).set 3 1
  let extended (rest : List (List UInt8)) : List UInt8 := whole (first ++ page) rest
  let pageOf (own : List UInt8) := match readPages (bytes own) with
    | .ok ([(1, .ok page)], []) => if page.faults = [] then some (page.remarks, page.profiles) else none
    | _ => none
  let isExample := match read readExtensionSegment Gen.Examples.remarks with
    | some (.remarks all, pos) =>
      pos = 8 * Gen.Examples.remarks.length && all.map (·.1) = ["Title", "Author"] && all.map (·.2.length) = [37, 14]
    | _ => false
  isExample && pageOf (extended [one, two, own]) == some
      ([(.page, .remarks [("Title", "Zähne"), ("Author", "")]), (.segments [2], .remarks [("名", "歯")])], [3, 2])
    && pageOf (extended [other 0x40000005]) == some ([(.page, .other 0x40000005 true)], [3])
    && (match readPages (bytes (extended [other 0xA0000005])) with | .ok ([(1, .error (.unsupported _))], _) => true | _ => false)
#guard remarks_and_profiles_are_read

/-! ## The filter of a PDF -/

/-- spec 070 FR6: JBIG2Decode of ISO 32000-2, 7.4.7. The segments that pictures share come out of `JBIG2Globals`, through the filters that
this stream has itself; black is 0 in the rows that come out; the only page can have any number, and of several it is the first one; and
what says that a page or a file ends changes nothing. Without the shared segments, and with the header of a file in front, there is no
picture. -/
def filter_with_its_shared_segments : Bool :=
  let undo (parameters : Dictionary) (data : List UInt8) : Except Stop ByteArray :=
    decoded { version := ⟨2, 0⟩ } [("Filter", .name "JBIG2Decode"), ("DecodeParms", .dictionary parameters)] (bytes data)
  let shown (parameters : Dictionary) (data : List UInt8) := (undo parameters data).toOption
  let info : Info := { width := 12, height := 6, x := 1, y := 2, operator := .or }
  let line := Encode.textSegment info { count := 1, symbolBits := 2 } symbols.toArray [(2, [{ distance := 3, symbol := 1 }])]
  let text (page : Nat) := Encode.segment 2 6 page [1] line
  let shared := Encode.segment 1 0 0 [] (Encode.symbolSegment symbols {})
  let page (number : Nat) := Encode.segment 0 48 number [] ((pageOf 20 9).drop 11)
  let globals (entries : Dictionary) (data : ByteArray) : Dictionary := [("JBIG2Globals", .stream entries data)]
  let own := globals [] (bytes shared)
  let picture := ((Bitmap.filled 20 9 0).draw (symbols[1]?.getD default) 4 4 .or).negated.rows
  let other := Encode.segment 3 48 2 [] ((pageOf 20 9).drop 11)
  let ends := Encode.segment 8 49 1 [] [] ++ Encode.segment 9 51 0 [] []
  picture.toList.take 3 == [0xFF, 0xFF, 0xF0] && shown own (page 1 ++ text 1) == some picture
    && shown (globals [("Filter", .name "ASCIIHexDecode")] (Filter.Encode.asciiHex (bytes shared))) (page 1 ++ text 1) == some picture
    && shown own (page 3 ++ text 3) == some picture && shown own (page 1 ++ text 1 ++ other) == some picture
    && shown own (page 1 ++ text 1 ++ ends) == some picture && shown [] (page 1 ++ text 1) == none
    && shown own ((Encode.file 1 []).toList ++ page 1 ++ text 1) == none
#guard filter_with_its_shared_segments

/-- spec 070 FR6: a segment that says it has colors stops the filter by the name of what it has, for a PDF has none of them (7.4.7,
0x7ed72153): a region, a page and a palette. -/
def colors_stop_by_name : Bool :=
  let stopsAt (data : List UInt8) (what : String) : Bool :=
    match decoded { version := ⟨2, 0⟩ } [("Filter", .name "JBIG2Decode")] (bytes data) with
    | .error (.unsupported why) => why = what
    | _ => false
  let own := noise 9 3 4
  let region := Encode.segment 1 38 1 [] (Encode.genericSegment (everywhere own) own {})
  let page := pageOf 9 3
  -- The flags are behind the eleven bytes of the header and four numbers.
  let withFlag (segment : List UInt8) (flag : UInt8) : List UInt8 := segment.set 27 (segment[27]?.getD 0 ||| flag)
  stopsAt (page ++ withFlag region 8) "a region in colors (T.88, 7.4.1.5)"
    && stopsAt (withFlag page 128 ++ region) "a page in colors (T.88, 7.4.8.5)"
    && stopsAt (page ++ region ++ Encode.segment 2 54 1 [] [0, 0, 0]) "a palette of colors (T.88, 7.4.16)"
#guard colors_stop_by_name

end Pdf.Jbig2Test

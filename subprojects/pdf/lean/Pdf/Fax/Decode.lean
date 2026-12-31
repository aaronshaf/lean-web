import Pdf.Fault
import Pdf.Itu.Gen.Fax

/-!
# Fax: pictures of black and white elements (ITU-T T.4 and T.6)

A line is coded by itself, as runs of white and black elements in turn (T.4, 4.1), or by the line above it, as how far its changes are from
the changes there (T.4, 4.2; T.6, 2.2). Group 3 has the first way, or both of them, with a word at the end of each line; Group 4 has only
the second one.

Here a line is the places at which its color changes, from the left: the first one is where black begins, the next one where white does, and
so on. So a line that begins black has 0 as its first one, and the end of the line is none.

What the two texts don't allow is refused at its place. What they leave open is in `docs/open-points.md`.
-/

namespace Pdf.Fax

/-- How the data were made: what ISO 32000-2 gives the filter as parameters (table 11), with the values that hold without them. -/
structure Parameters where
  /-- Below 0 each line is coded by the one above it (T.6), with 0 by itself (T.4, 4.1), and above 0 either way (T.4, 4.2). -/
  k : Int := 0
  /-- Whether the word for the end of a line has to be there (0xcd3516b5). -/
  endOfLine : Bool := false
  /-- Whether each line begins with a new byte (0xdb667af8). -/
  isByteAligned : Bool := false
  columns : Nat := 1728
  /-- How many lines there are, or 0 where nobody says it. -/
  rows : Nat := 0
  /-- Whether the word for the end of the picture has to be there. -/
  endOfBlock : Bool := true
  blackIs1 : Bool := false
  /-- How many lines can be damaged. -/
  damaged : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-! ## Words -/

/-- The bit at a place, the highest one of each byte first; 0 behind the end. -/
def bitAt (data : ByteArray) (pos : Nat) : Bool := (data[pos / 8]?.getD 0).toNat.testBit (7 - pos % 8)

/-- The next bits, at most 16, as a number with the first one the highest. Behind the end there are zeros. -/
def peek (data : ByteArray) (pos count : Nat) : Nat :=
  let first := pos / 8
  let all := ((data[first]?.getD 0).toNat <<< 16) ||| ((data[first + 1]?.getD 0).toNat <<< 8) ||| (data[first + 2]?.getD 0).toNat
  (all >>> (24 - pos % 8 - count)) % 2 ^ count

/-- What the next bits can begin with, by all their values: a word of a table, and how long it is. No word is the beginning of another one
(`no_word_begins_another`), so there is at most one. -/
abbrev Words (α : Type) := Array (Option (α × Nat))

/-- Words with their lengths and their bits, for a look at `width` bits at once. -/
def Words.of {α : Type} (width : Nat) (all : List (α × Nat × Nat)) : Words α :=
  (Array.range (2 ^ width)).map fun next =>
    (all.find? fun (_, length, bits) => next >>> (width - length) = bits).map fun (a, length, _) => (a, length)

/-- The word at a place, and the place behind it. All of it has to be there. -/
def Words.at {α : Type} (words : Words α) (width : Nat) (data : ByteArray) (pos : Nat) : Except Fault (α × Nat) :=
  match (words[peek data pos width]?).join with
  | some (a, length) => if pos + length ≤ 8 * data.size then .ok (a, pos + length) else .error ⟨pos / 8, .dataEnd⟩
  | none => .error ⟨pos / 8, if pos + width ≤ 8 * data.size then .data else .dataEnd⟩

/-- What can stand where a run begins: the run, or what leaves this way of coding, which is `none` (T.4, table 4, 1-D). -/
def runWords (own : List (Nat × Nat × Nat)) : List (Option Nat × Nat × Nat) :=
  (none, Gen.extensionOfOne) :: (own ++ Gen.long).map fun (run, word) => (some run, word)

def whiteWords : Words (Option Nat) := .of 13 (runWords Gen.white)
def blackWords : Words (Option Nat) := .of 13 (runWords Gen.black)

/-- What can stand in a line that is coded by the one above it: a mode, or what leaves this way of coding, which is `none` (T.4, table 4,
2-D; T.6, table 1). -/
def modeWords : Words (Option Gen.Mode) := .of 7 ((none, Gen.extensionOfTwo) :: Gen.modes.map fun (mode, word) => (some mode, word))

/-! ## Runs (T.4, 4.1.1; T.6, 2.2.4) -/

/-- A run of a color, with the place behind its words: at most one word for a multiple of 64, and one for what is left, up to 63. From 2624
on the word for 2560 comes first, as often as it takes. `atMost` is how long the run can be. `none` is what leaves this way of coding, in
front of a run. -/
def run (data : ByteArray) (isBlack : Bool) (atMost : Nat) : (fuel pos before : Nat) → (isLast : Bool) → Except Fault (Option Nat × Nat)
  | 0, pos, _, _ => .error ⟨pos / 8, .dataEnd⟩
  | fuel + 1, pos, before, isLast => do
    match ← (if isBlack then blackWords else whiteWords).at 13 data pos with
    | (none, next) => if before = 0 && !isLast then return (none, next) else throw ⟨pos / 8, .data⟩
    | (some own, next) =>
      if atMost < before + own then throw ⟨pos / 8, .data⟩
      else if own < 64 then return (some (before + own), next)
      -- Behind a word for another multiple than 2560 there is only the rest.
      else if isLast then throw ⟨pos / 8, .data⟩
      else run data isBlack atMost fuel next (before + own) (own ≠ 2560)

/-! ## Pictures as they are: the uncompressed mode (T.4, table 5; T.6, 2.3.1) -/

/-- What a word of that mode says: an element of the picture, or that the mode ends, with the color of the run behind it. -/
inductive Raw where
  | element (isBlack : Bool)
  | leave (isBlack : Bool)
deriving Repr, DecidableEq, Inhabited

/-- The elements of a pattern: the lowest `count` bits of a number, the highest first, 1 for black. -/
def elements (count bits : Nat) : List Raw := (List.range count).map fun i => .element (bits.testBit (count - 1 - i))

def rawWords : Words (Bool × List Raw) :=
  .of 11 ((Gen.patterns.map fun ((count, bits), word) => ((false, elements count bits), word))
    ++ Gen.exits.map fun (count, word) => ((true, elements count 0), word))

/-- The next word of that mode, and the place behind it. Behind a word that ends it a bit says the color of the next run. -/
def rawAt (data : ByteArray) (pos : Nat) : Except Fault (List Raw × Nat) := do
  let ((isLast, own), next) ← rawWords.at 11 data pos
  if !isLast then return (own, next)
  if 8 * data.size ≤ next then throw ⟨next / 8, .dataEnd⟩
  return (own ++ [.leave (bitAt data next)], next + 1)

/-! ## A line -/

/-- The first change of the line above that is behind `a0` and to the other color than that of `a0`: `b1`, by its number, from the number
`i` on (T.4, 4.2.1.3.1; T.6, 2.2.2). Changes to black have even numbers. -/
def seek (above : Array Nat) (a0 : Int) (isBlack : Bool) : (fuel i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i =>
    match above[i]? with
    | none => i
    | some change => if a0 < change && (i % 2 = 1) = isBlack then i else seek above a0 isBlack fuel (i + 1)

/-- The changes with another color from a place on. Where a run without elements has ended, the change that was there is none. -/
def flipped (changes : Array Nat) (place : Nat) : Array Nat :=
  if changes.back? = some place then changes.pop else changes.push place

/-- The changes when the elements from a place on have a color. -/
def withColor (changes : Array Nat) (place : Nat) (isBlack : Bool) : Array Nat :=
  if (changes.size % 2 = 1) = isBlack then changes else flipped changes place

/-- A line, from the place `a0` on, with the place behind it.

- `a0` is where the last mode has ended, and -1 at the beginning, for there it is an imaginary white element before the first one (T.4,
  4.2.1.3.1 and 4.2.1.3.4 a; T.6, 2.2.5.1). So a run from there on is one shorter than the way.
- `isTwo` says that the line is coded by the one above it. A change that is not there is right behind the last element (T.4, 4.2.1.3.4 b;
  T.6, 2.2.5.2), and when a change of the line is there, the line is done.
- `i` is the number of the last `b1`. As `a0` only goes on, the next one is at most one before it.
- `raw` is what is still to be done of the uncompressed mode. In T.6 a pattern can go on in the next line (2.3.1, `goesOn`), and so this
  comes back.

A line by itself has white and black runs in turn, and each can be without elements, since table 2 has a word for that (T.4, 4.1.1): it
begins so when its first element is black. In the horizontal mode a run ends at a change that is right of its beginning (T.4, 4.2.1.3.1),
but for a white one at the beginning of a line that begins black, and the second one where the first one goes to the end (T.4, 4.2.5, Figure
11). -/
def line (data : ByteArray) (columns : Nat) (isTwo goesOn : Bool) (above : Array Nat) :
    (fuel pos : Nat) → (a0 : Int) → (i : Nat) → (changes : Array Nat) → (raw : Option (List Raw)) →
      Except Fault (Array Nat × Nat × Option (List Raw))
  | 0, pos, _, _, _, _ => .error ⟨pos / 8, .dataEnd⟩
  | fuel + 1, pos, a0, i, changes, raw => do
    let place := a0.toNat
    let isBlack := changes.size % 2 = 1
    let wrong : Fault := ⟨pos / 8, .data⟩
    let go := line data columns isTwo goesOn above fuel
    match raw with
    | some (.element own :: rest) =>
      if place < columns then go pos (place + 1) i (withColor changes place own) (some rest)
      else if goesOn then return (changes, pos, raw)
      else throw wrong
    | some (.leave own :: _) =>
      -- Without an element before it `a0` is where it was, and at the beginning of a line that is before its first element (T.6, 2.2.5.1).
      if place < columns then go pos (if own then place else a0) i (withColor changes place own) none else return (changes, pos, none)
    | some [] =>
      if columns ≤ place && goesOn then return (changes, pos, raw)
      let (own, next) ← rawAt data pos
      go next a0 i changes (some own)
    | none =>
      -- Three bits say which other way of coding comes. Both texts have only one, and leave the others open.
      let other (next : Nat) := do
        if peek data next Gen.uncompressed.1 ≠ Gen.uncompressed.2 then throw wrong
        go (next + Gen.uncompressed.1) a0 i changes (some [])
      -- The line with its next change, which can be its end.
      let to (next change i : Nat) := if change < columns then go next change i (flipped changes change) none else return (changes, next, none)
      if !isTwo then
        match ← run data isBlack (columns - place) (8 * data.size) pos 0 false with
        | (none, next) => other next
        | (some own, next) => to next (place + own) i
      else
        let b1 := seek above a0 isBlack above.size (i - 1)
        let change (i : Nat) := above[i]?.getD columns
        match ← modeWords.at 7 data pos with
        | (none, next) => other next
        | (some .pass, next) => if change (b1 + 1) < columns then go next (change (b1 + 1)) b1 changes none else throw wrong
        | (some (.vertical right), next) =>
          let a1 := change b1 + right
          if a0 < a1 && a1 ≤ columns then to next a1.toNat b1 else throw wrong
        | (some .horizontal, next) =>
          let (some first, next) ← run data isBlack (columns - place) (8 * data.size) next 0 false | throw wrong
          let a1 := place + first
          let (some second, next) ← run data (!isBlack) (columns - a1) (8 * data.size) next 0 false | throw wrong
          if a1 ≤ a0 || second = 0 && a1 < columns then throw wrong
          if a1 = columns then return (changes, next, none)
          let changes := changes.push a1
          if a1 + second < columns then go next (a1 + second) b1 (changes.push (a1 + second)) none else return (changes, next, none)

/-! ## Between lines -/

/-- How many zeros stand at a place, up to a 1 or to the end. -/
def zeros (data : ByteArray) : (fuel pos count : Nat) → Nat
  | 0, _, count => count
  | fuel + 1, pos, count => if 8 * data.size ≤ pos || bitAt data pos then count else zeros data fuel (pos + 1) (count + 1)

/-- Whether nothing comes any more but zeros. No word is of zeros alone, so there is none. -/
def isOver (data : ByteArray) (pos : Nat) : Bool := 8 * data.size ≤ pos + zeros data (8 * data.size) pos 0

/-- The place behind the word for the end of a line, if that is what stands here: eleven zeros and a 1 (T.4, 4.1.2). Zeros can fill the time
before it (4.1.3, 4.2.3), and `canFill` says whether they can here. -/
def endOfLine? (data : ByteArray) (canFill : Bool) (pos : Nat) : Option Nat :=
  let count := zeros data (8 * data.size) pos 0
  let isWord := count + 1 = Gen.endOfLine.1 || canFill && Gen.endOfLine.1 ≤ count
  if isWord && pos + count < 8 * data.size then some (pos + count + 1) else none

/-- Whether a line can begin at a place, by its first word: where both ways are used, a bit in front of it says which one it is. -/
def canBegin (data : ByteArray) (p : Parameters) (pos : Nat) : Bool :=
  let isRun (pos : Nat) : Bool := match whiteWords.at 13 data pos with | .ok (some _, _) => true | _ => false
  let isMode (pos : Nat) : Bool := match modeWords.at 7 data pos with | .ok (some _, _) => true | _ => false
  if p.k < 0 then isMode pos else if p.k = 0 then isRun pos else if bitAt data pos then isRun (pos + 1) else isMode (pos + 1)

/-- The next place at which a byte begins. -/
def wholeBytes (pos : Nat) : Nat := (pos + 7) / 8 * 8

/-- Whether so many ends of lines stand right behind each other, each with the bit for the way of coding where there is one. -/
def areEnds (data : ByteArray) (p : Parameters) : (count pos : Nat) → Bool
  | 0, _ => true
  | count + 1, pos => match endOfLine? data false pos with
    | some next => areEnds data p count (if 0 < p.k then next + 1 else next)
    | none => false

/-- How many of them in a row end the picture: six for T.4 (4.1.4, 4.2.4), and two for T.6 (2.4.1.1). -/
def Parameters.last (p : Parameters) : Nat := if p.k < 0 then Gen.endOfBlock else Gen.returnToControl

/-- The ends of lines that stand before a line, each as the place behind it and whether the line behind it is coded by the one above it. Where
both ways are used, a bit behind each says which one comes: 1 for a line by itself (T.4, 4.2.2).

Where lines begin with new bytes, zeros fill the last byte of a line, and together with those at the beginning of the next line they can look
like an end. `hasEnds` says that the data have ends of lines. Where they have none, such an end is a word of the next line, unless another end
stands right behind it: no line is over so early (`no_line_is_over_at_its_first_one`). Where both ways are used, the last line of a picture can
be, and then the whole end of the picture stands behind what looks like one more. -/
def ends (data : ByteArray) (p : Parameters) (hasEnds : Bool) : (fuel pos : Nat) → (isFirst : Bool) → List (Nat × Bool)
  | 0, _, _ => []
  | fuel + 1, pos, isFirst => match endOfLine? data (p.isByteAligned || isFirst && 0 ≤ p.k) pos with
    | none => []
    | some next =>
      -- The data can end where that bit would be.
      let (behind, isTwo) := if 0 < p.k && next < 8 * data.size then (next + 1, !bitAt data next) else (next, p.k < 0)
      let canBeWord := isFirst && p.isByteAligned && !hasEnds && canBegin data p (wholeBytes pos)
      let isWord := canBeWord && (!areEnds data p 1 behind || 0 < p.k && (areEnds data p p.last behind || canBegin data p behind))
      if isWord then [] else (behind, isTwo) :: ends data p hasEnds fuel behind false

/-! ## A line as bytes -/

/-- Which elements from 8 `byte` on are in a run up to `stop`, as a byte with the first one highest. -/
def maskOf (start stop byte : Nat) : Nat :=
  let from_ := if start ≤ 8 * byte then 0xFF else 0xFF >>> (start - 8 * byte)
  let to := if 8 * byte + 8 ≤ stop then 0xFF else 0xFF <<< (8 * byte + 8 - stop)
  from_ &&& to &&& 0xFF

/-- The bytes of a line from the one with the number `byte` on, with 1 for its black elements. `runs` are the places at which black begins and
ends, none of which ends before this byte does. -/
def paint : (count byte : Nat) → (runs : List (Nat × Nat)) → List UInt8
  | 0, _, _ => []
  | count + 1, byte, runs =>
    let here := runs.takeWhile fun (start, _) => start < 8 * byte + 8
    let mask := here.foldl (fun own (start, stop) => own ||| maskOf start stop byte) 0
    mask.toUInt8 :: paint count (byte + 1) (runs.dropWhile fun (_, stop) => stop ≤ 8 * byte + 8)

/-- The runs of black of a line: from each change to black to the one behind it, or to the end. -/
def blackRuns (columns : Nat) : List Nat → List (Nat × Nat)
  | start :: stop :: rest => (start, stop) :: blackRuns columns rest
  | [start] => [(start, columns)]
  | [] => []

/-- A line as the filter gives it: whole bytes, and 1 for white unless `BlackIs1` says otherwise (ISO 32000-2, table 11, 0x22e88828). In the
last byte the bits that no element has are 0. -/
def bytesOf (p : Parameters) (changes : Array Nat) : ByteArray :=
  let row := paint ((p.columns + 7) / 8) 0 (blackRuns p.columns changes.toList)
  if p.blackIs1 then ⟨row.toArray⟩
  else ⟨(row.zipIdx.map fun (own, byte) => (maskOf 0 p.columns byte).toUInt8 &&& ~~~own).toArray⟩

/-! ## All lines -/

/-- What is known between two lines. -/
structure State where
  pos : Nat := 0
  output : ByteArray := .empty
  /-- The line above, which is white for the first one (T.6, 2.2.1). -/
  above : Array Nat := #[]
  rows : Nat := 0
  /-- How many lines were damaged, and whether the last one was. -/
  damaged : Nat := 0
  wasDamaged : Bool := false
  /-- An end of a line was there. One stands before the first line (T.4, 4.1.2), where nothing else can look like it. -/
  hasEnds : Bool := false
  /-- What goes on of the uncompressed mode (T.6, 2.3.1). -/
  raw : Option (List Raw) := none
deriving Inhabited

/-- Where the next end of a line begins, with the zeros before it, from a place on. No line has such a word in it (`no_end_in_a_line`), and so
whoever has lost the words finds them again there (T.4, 4.1.2). -/
def nextEnd? (data : ByteArray) : (fuel pos : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, pos =>
    if 8 * data.size ≤ pos then none
    else if (endOfLine? data true pos).isSome then some pos
    else nextEnd? data fuel (pos + zeros data (8 * data.size) pos 0 + 1)

/-- A line that begins at a place, with the state behind it. Where the end of a line has to be there, one that has something else behind it
is damaged too. Of a damaged line the end is looked for, and it becomes the one above it, or a white one where that was damaged as well (ISO
32000-2, table 11: 0xaaa15935, 0x4d644a67, 0x3fedcca3). Nothing else is put right (0xb4dbad7e). -/
def next (data : ByteArray) (p : Parameters) (isTwo : Bool) (state : State) (pos : Nat) (raw : Option (List Raw)) : Except Fault State :=
  let own : Except Fault (Array Nat × Nat × Option (List Raw)) := do
    let found@(_, last, _) ← line data p.columns isTwo (p.k < 0) state.above (16 * data.size + 16) pos (-1) 0 #[] raw
    if p.endOfLine && (endOfLine? data true last).isNone && !isOver data last then throw ⟨last / 8, .data⟩
    return found
  match own with
  | .ok (changes, pos, raw) =>
    .ok { state with pos, above := changes, raw, rows := state.rows + 1, wasDamaged := false, output := state.output ++ bytesOf p changes }
  | .error fault =>
    match if p.endOfLine && 0 ≤ p.k && state.damaged < p.damaged then nextEnd? data (8 * data.size) pos else none with
    | none => .error fault
    | some pos =>
      let changes := if state.wasDamaged then #[] else state.above
      .ok { state with
        pos, above := changes, raw := none, rows := state.rows + 1, damaged := state.damaged + 1, wasDamaged := true
        output := state.output ++ bytesOf p changes }

/-- The lines up to the end (ISO 32000-2, table 11): the word for the end of the picture, whatever number of lines there is to be
(0xc80ab580, 0xd8164e4a), or the end of the data (0xb47495e9), where all lines have to be there if somebody has said how many there are.
Where the word doesn't count, it is that number of lines or the end of the data, whichever comes first (0xd5b92b64).

Ends of lines are read wherever they are (0x4960113e), and where they have to be there, a line without one is wrong (0x4c160410). Behind each
line of T.4 stands one (4.1.2), so it can be the last thing in the data. Fewer of them in a row than end a picture leave no line between them,
and what is there is read as a line that is damaged.

Zeros that fill a byte stand in front of the end of a line, and never between it and the line behind it (T.4, 4.1.3, 4.2.3). So a line begins
right behind such an end, whether that ends a byte or not, and behind another line with a new byte. -/
def lines (data : ByteArray) (p : Parameters) (atMost : Nat) : (fuel : Nat) → State → Except Stop (ByteArray × Nat)
  | 0, state => .error (.wrong ⟨state.pos / 8, .dataEnd⟩)
  | fuel + 1, state => do
    let done (pos : Nat) : Except Stop (ByteArray × Nat) := .ok (state.output, wholeBytes pos / 8)
    let wrong (why : Wrong) : Except Stop (ByteArray × Nat) := .error (.wrong ⟨state.pos / 8, why⟩)
    let line (state : State) (isTwo : Bool) (pos : Nat) (raw : Option (List Raw)) : Except Stop (ByteArray × Nat) := do
      if atMost < state.output.size + (p.columns + 7) / 8 then throw (.limit "decoded data")
      lines data p atMost fuel (← next data p isTwo state pos raw)
    let over (pos : Nat) : Except Stop (ByteArray × Nat) :=
      if p.endOfBlock && p.rows ≠ 0 && state.rows < p.rows then wrong .dataEnd else done pos
    if !p.endOfBlock && p.rows ≠ 0 && p.rows ≤ state.rows then done state.pos
    else match state.raw with
      | some rest =>
        if rest.isEmpty && isOver data state.pos then over state.pos
        else
          let (rest, pos) ← if rest.isEmpty then rawAt data state.pos else pure (rest, state.pos)
          match rest with
          -- When the mode ends where a line does, the next line begins as every other one.
          | .leave _ :: _ => lines data p atMost fuel { state with pos, raw := none }
          | _ => line state true pos (some rest)
      | none =>
        let ends := ends data p (p.endOfLine || state.hasEnds) p.last state.pos true
        let state := { state with hasEnds := state.hasEnds || !ends.isEmpty }
        let last := (ends.getLast?.map (·.1)).getD state.pos
        if p.last ≤ ends.length then done last
        else if isOver data last then over last
        else match ends with
          | (pos, isTwo) :: _ => line state isTwo pos none
          | [] =>
            if p.endOfLine then wrong .data
            else
              let pos := if p.isByteAligned then wholeBytes state.pos else state.pos
              -- Without the end of a line the bit for the way of coding stands by itself.
              let (pos, isTwo) := if 0 < p.k then (pos + 1, !bitAt data pos) else (pos, p.k < 0)
              line state isTwo pos none

/-- The picture, line by line, each with whole bytes (ISO 32000-2, 7.4.6: 0xb80daedf, 0x6e117530; table 11, 0x285006d6), and how many bytes were
read, the last one as a whole (0x56bc737a). The data are one row of bits, but where lines begin with new bytes (0x3e2f6908, 0x78319a8a;
0x9e12ac6e, 0x0e581743). -/
def decode (data : ByteArray) (p : Parameters) (atMost : Nat := 2 ^ 30) : Except Stop (ByteArray × Nat) :=
  if p.columns = 0 then .error (.wrong ⟨0, .data⟩) else lines data p atMost (8 * data.size + 2) {}

/-! ## What the words are -/

/-- Whether no word of some is the beginning of another one. -/
def areApart {α : Type} (words : List (α × Nat × Nat)) : Bool :=
  words.zipIdx.all fun ((_, length, bits), i) => words.zipIdx.all fun ((_, length', bits'), j) =>
    i = j || length' < length || bits' >>> (length' - length) ≠ bits

/-- spec 070 FR5: no word begins another one, among those that can stand at one place, so that the next bits say which one it is. -/
theorem no_word_begins_another :
    areApart ((none, Gen.endOfLine) :: runWords Gen.white) ∧ areApart ((none, Gen.endOfLine) :: runWords Gen.black) ∧
      areApart ((none, Gen.endOfLine) :: (none, Gen.extensionOfTwo) :: Gen.modes.map fun (mode, word) => (some mode, word)) ∧
      areApart ((Gen.patterns.map (·.2)).map ((), ·) ++ (Gen.exits.map (·.2)).map ((), ·)) := by decide +kernel

/-- The bits of a word, the first one first. -/
def bitsOf (word : Nat × Nat) : List Bool := (List.range word.1).map fun i => word.2.testBit (word.1 - 1 - i)

/-- How many zeros stand side by side at most in some bits, with `now` of them in front. -/
def mostZeros : (now : Nat) → List Bool → Nat
  | now, [] => now
  | now, true :: rest => max now (mostZeros 0 rest)
  | now, false :: rest => mostZeros (now + 1) rest

/-- How many zeros stand at the end of them. -/
def lastZeros : (now : Nat) → List Bool → Nat
  | now, [] => now
  | _, true :: rest => lastZeros 0 rest
  | now, false :: rest => lastZeros (now + 1) rest

theorem le_mostZeros (now : Nat) (bits : List Bool) : now ≤ mostZeros now bits := by
  induction bits generalizing now with
  | nil => exact Nat.le_refl now
  | cons bit rest ih =>
    cases bit with
    | true => exact Nat.le_max_left ..
    | false => exact Nat.le_trans (Nat.le_succ now) (ih (now + 1))

theorem mostZeros_append (now : Nat) (a b : List Bool) :
    mostZeros now (a ++ b) = max (mostZeros now a) (mostZeros (lastZeros now a) b) := by
  induction a generalizing now with
  | nil => exact (Nat.max_eq_right (le_mostZeros now b)).symm
  | cons bit rest ih => cases bit <;> simp [mostZeros, lastZeros, ih, Nat.max_assoc]

/-- The words of a line, by itself or by the one above it, in the ways of coding that every decoder knows. -/
def lineWords : List (Nat × Nat) := (Gen.white ++ Gen.black ++ Gen.long).map (·.2) ++ Gen.modes.map (·.2)

theorem words_have_few_zeros : ∀ word ∈ lineWords, ∀ now ∈ List.range 4,
    mostZeros now (bitsOf word) < Gen.endOfLine.1 - 1 ∧ lastZeros now (bitsOf word) ∈ List.range 4 := by decide +kernel

/-- spec 070 FR5: the end of a line is eleven zeros and a 1, and nowhere in a line are there so many zeros, also not across its words: a word
ends in three of them at most, and begins with seven. So whoever has lost the words finds them again at the end of the line (T.4, 4.1.2). `now`
is how many stand in front of the line: one, where that is the bit for its way of coding. -/
theorem no_end_in_a_line (words : List (Nat × Nat)) (are : ∀ word ∈ words, word ∈ lineWords) (now : Nat) (few : now < 4) :
    mostZeros now (words.flatMap bitsOf) < Gen.endOfLine.1 - 1 := by
  induction words generalizing now with
  | nil => exact Nat.lt_of_lt_of_le few (by decide)
  | cons word rest ih =>
    have ⟨here, behind⟩ := words_have_few_zeros word (are word List.mem_cons_self) now (List.mem_range.2 few)
    rw [List.flatMap_cons, mostZeros_append]
    exact Nat.max_lt.2 ⟨here, ih (fun other is => are other (List.mem_cons_of_mem word is)) _ (List.mem_range.1 behind)⟩

/-- spec 070 FR5: behind a word of a run that ends in three zeros, and behind no other one, what leaves a line by itself looks like its end (T.4,
4.2.1.3.3, note 4). -/
theorem extension_behind_zeros : ∀ word ∈ (Gen.white ++ Gen.black ++ Gen.long).map (·.2),
    mostZeros 0 (bitsOf word ++ bitsOf Gen.extensionOfOne) = Gen.endOfLine.1 - 1 ↔ lastZeros 0 (bitsOf word) = 3 := by decide +kernel

/-- spec 070 FR5: a line that is over at its first 1, so that an end of a line can stand right behind that, doesn't look like one itself, but
where a bit says which way of coding it has (`ends`). In a line by itself no word is of zeros and one 1. By the line above it three are, and
the longest of them has not enough zeros, together with the seven that fill a byte. With that bit in front of it, it has. -/
theorem no_line_is_over_at_its_first_one : (∀ word ∈ (Gen.white ++ Gen.long).map (·.2), word.2 ≠ 1)
    ∧ (∀ word ∈ Gen.modes.map (·.2), word.2 = 1 → 7 + word.1 < Gen.endOfLine.1)
    ∧ ∃ word ∈ Gen.modes.map (·.2), word.2 = 1 ∧ 7 + 1 + word.1 = Gen.endOfLine.1 := by decide +kernel

end Pdf.Fax

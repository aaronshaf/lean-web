import Pdf.Jbig2.Coder

/-!
# Tables of words (ITU-T T.88, annex B)

A line of a table stands for a range of numbers: its word, and then as many bits as the range needs. The words follow from their lengths.
-/

namespace Pdf.Jbig2

open Gen (Line)

/-- The first word of each length, from 1 on (B.3, steps 1 to 3 a). No word has no bits, whatever number of lines have the length 0. -/
def firstWords (lengths : List Nat) : List Nat :=
  let longest := lengths.foldl max 0
  ((List.range longest).foldl (init := ([], 0, 0)) fun (words, before, count) length =>
    let first := (before + count) * 2
    (first :: words, first, lengths.count (length + 1))).1.reverse

/-- The word of each line, by the lengths of all of them, or `none` for a line that is never used (B.3). -/
def wordsOf (lengths : List Nat) : List (Option Nat) :=
  let first := (firstWords lengths).toArray
  lengths.zipIdx.map fun (length, i) => if length = 0 then none else some (first[length - 1]?.getD 0 + (lengths.take i).count length)

/-- What has words, by the lengths of these: the first word of each length, and what has the words from there on. -/
structure Words (α : Type) where
  byLength : List (Nat × Array α)
deriving Inhabited

/-- Whether there are no more words of any length than can be told from each other. -/
def areWords (lengths : List Nat) : Bool :=
  (firstWords lengths).zipIdx.all fun (first, i) => first + lengths.count (i + 1) ≤ 2 ^ (i + 1)

def Words.of {α : Type} (all : List (α × Nat)) : Words α :=
  ⟨(firstWords (all.map (·.2))).zipIdx.map fun (first, i) =>
    (first, (all.filterMap fun (a, length) => if length = i + 1 then some a else none).toArray)⟩

/-- Read bits until they are a word (B.4, step 1), of these lengths and with these bits in front. -/
def Words.go {α : Type} : List (Nat × Array α) → (before : Nat) → Reader α
  | [], _ => refuse "B.4"
  | (first, own) :: rest, before => do
    let word := 2 * before + (← bits 1)
    match if first ≤ word then own[word - first]? else none with
    | some a => return a
    | none => go rest word

def Words.read {α : Type} (words : Words α) : Reader α := go words.byLength 0

/-- A table: its lines by their words, and whether it has one for the value that is none. -/
structure Table where
  words : Words Line
  hasNone : Bool
deriving Inhabited

def Table.of (lines : List Line) : Table :=
  { words := .of (lines.map fun line => (line, line.wordLength)), hasNone := lines.any fun line => line.kind = .none }

/-- A number by a table, or `none` (B.4). All numbers of a table are those of four bytes (B.2). -/
def Table.read (table : Table) : Reader (Option Int) := do
  let line ← table.words.read
  let offset ← bits line.rangeLength
  let value := match line.kind with
    | .none => none
    | .lower => some (line.least - offset)
    | .range | .upper => some (line.least + offset)
  if value.any fun value => value < -2 ^ 31 || 2 ^ 31 ≤ value then refuse "B.2"
  return value

/-- The standard tables, B.1 to B.15 (B.5). -/
def standards : Array Table := (Gen.tables.map Table.of).toArray

def Table.standard (number : Nat) : Table := standards[number - 1]?.getD default

/-- The lines of a table that a segment has (B.2, steps 5 to 10). -/
def tableLines (wordBits rangeBits : Nat) (least high : Int) (hasNone : Bool) : (fuel : Nat) → (now : Int) → List Line → Reader (List Line)
  | 0, _, _ => ended
  | fuel + 1, now, lines => do
    let wordLength ← bits wordBits
    let rangeLength ← bits rangeBits
    let lines := { kind := .range, least := now, wordLength, rangeLength } :: lines
    let now := now + 2 ^ rangeLength
    if now < high then tableLines wordBits rangeBits least high hasNone fuel now lines
    else
      let lower := { kind := .lower, least := least - 1, wordLength := ← bits wordBits, rangeLength := 32 }
      let upper := { kind := .upper, least := high, wordLength := ← bits wordBits, rangeLength := 32 }
      let wordless : List Line ←
        if hasNone then pure [{ kind := .none, least := 0, wordLength := ← bits wordBits, rangeLength := 0 }] else pure []
      return lines.reverse ++ [lower, upper] ++ wordless

/-- A table that a segment has (7.4.13, B.2). Words that can't be told from each other are none. -/
def readTable : Reader (List Line) := do
  let flags ← bits 8
  note "B.2.1" (128 ≤ flags)
  let least ← signed 4
  let high ← signed 4
  let lines ← tableLines (flags / 2 % 8 + 1) (flags / 16 % 8 + 1) least high (flags % 2 = 1) (8 * (← get).stop + 1) least []
  if !areWords (lines.map (·.wordLength)) then refuse "B.3"
  return lines

/-! ## The words of symbols (7.4.3.1.7) -/

/-- How many bits stand behind the word of a run, by its number (table 32). -/
def runBits (run : Nat) : Nat := if run = 32 then 2 else if run = 33 then 3 else if run = 34 then 7 else 0

/-- The lengths that a run stands for: one, the one before it several times, or 0 several times (table 32). -/
def runLengths (run extra : Nat) (before : Option Nat) : Option (List Nat) :=
  if run < 32 then some [run]
  else if run = 32 then before.map (List.replicate (extra + 3))
  else some (List.replicate (extra + if run = 33 then 3 else 11) 0)

/-- The lengths of the words of so many symbols, by the words of the runs. The last one stands in front. -/
def symbolLengths (runs : Words Nat) (count : Nat) : (fuel : Nat) → (lengths : List Nat) → (known : Nat) → Reader (List Nat)
  | 0, _, _ => refuse "7.4.3.1.7"
  | fuel + 1, lengths, known => do
    if known = count then return lengths.reverse
    let run ← runs.read
    match runLengths run (← bits (runBits run)) lengths.head? with
    | some own =>
      if count < known + own.length then refuse "7.4.3.1.7"
      symbolLengths runs count fuel (own ++ lengths) (known + own.length)
    | none => refuse "7.4.3.1.7"

/-- The lengths of the words of so many symbols: those of the 35 words of the runs, and the runs. -/
def readSymbolLengths (count : Nat) : Reader (List Nat) := do
  let lengths ← (List.range 35).mapM fun _ => bits 4
  if !areWords lengths then refuse "7.4.3.1.7"
  let own ← symbolLengths (.of ((List.range 35).zip lengths)) count (count + 1) [] 0
  align
  if !areWords own then refuse "7.4.3.1.7"
  return own

end Pdf.Jbig2

import Images.Gen.Jpeg.Categories
import Images.Gen.Jpeg.Charts
import Images.Gen.Jpeg.Sequence
import Images.Gen.Jpeg.Typical
import Images.Jpeg.Model

/-!
# The flow charts of JPEG, by the examples of the text

Annex K of T.81 gives tables of Huffman codes with every code written out, and a sequence of 256 decisions with what the registers of the arithmetic coder are before
each of them. All of it is read from the text, so nothing here is typed.
-/

namespace Images.JpegTest

open Images.Jpeg Images.Gen.Jpeg

/-- What a run gives: a value with the machine behind it, or why it stops. -/
def result {α : Type} (run : EStateM.Result Stop Machine α) : Except Stop (α × Machine) := match run with
  | .ok x m => .ok (x, m)
  | .error why _ => .error why

/-! ## Huffman codes (annex C) -/

/-- The registers with a table as files have it. The lengths count from 1. -/
def withTable (table : Huffman) : Registers :=
  let list (all : Array Nat) : Array (Option Int) := all.map fun (n : Nat) => some (n : Int)
  { BITS := #[none] ++ list table.BITS, HUFFVAL := list table.HUFFVAL }

/-- The codes of a table, as the three procedures of annex C make them: for each value the length and the code. -/
def codesOf (table : Huffman) : Except Stop (List (Option Int × Option Int)) := do
  let (_, m) ← result ((do Generate_size_table; Generate_code_table; Order_codes).run { r := withTable table })
  -- The lists have a place for every value of a byte, and the table has values up to its largest one.
  return (m.r.EHUFSI.toList.zip m.r.EHUFCO.toList).take (table.HUFFVAL.foldl max 0 + 1)

/-- What a table of annex K says the codes are, for each value. -/
def codesIn (codes : Array (Nat × Nat × Nat)) (count : Nat) : List (Option Int × Option Int) :=
  (List.range count).map fun value => match codes.find? (·.1 = value) with
    | some (_, length, code) => (some (length : Int), some (code : Int))
    | none => (none, none)

/-- Whether the procedures give exactly the codes of a table of annex K. -/
def givesItsCodes (table : Huffman) (codes : Array (Nat × Nat × Nat)) : Bool := match codesOf table with
  | .ok own => own == codesIn codes own.length && (own.filter (·.1.isSome)).length = codes.size
  | .error _ => false

/-- spec 066 FR3: the codes of the four tables of annex K, 12, 12, 162 and 162, and none of them is that of another table. -/
def codes_are_those_of_annex_K : Bool :=
  let tables := [(luminanceDc, luminanceDcCodes), (chrominanceDc, chrominanceDcCodes), (luminanceAc, luminanceAcCodes), (chrominanceAc, chrominanceAcCodes)]
  tables.map (·.2.size) = [12, 12, 162, 162] && tables.zipIdx.all fun ((table, _), i) => tables.zipIdx.all fun ((_, codes), j) => givesItsCodes table codes = (i = j)

#guard codes_are_those_of_annex_K

/-! ## Categories (tables F.1, F.2, F.6, F.7, H.2 and J.2) -/

/-- spec 066 FR3: the first and the last number of each row of these tables has the category of the row, and there are 99 of them. -/
def categories_are_those_of_the_tables : Bool :=
  categories.size = 99 && categories.all fun (category, first, last) =>
    [first, last].all fun value => (result ((CSIZE value).run {})).toOption.map (·.1) = some (category : Int)

#guard categories_are_those_of_the_tables

/-! ## The arithmetic coder (annex D) -/

/-- The 256 decisions of §K.4.1. -/
def decisions : List Nat := sequence.toList.flatMap fun b => (List.range 8).map fun i => (b >>> (7 - i).toUInt8 &&& 1).toNat

/-- A machine with one context and the one that stays. In front of the data is the byte at which BP begins. -/
def machine (data : List UInt8 := []) : Machine :=
  let none : Array (Option Int) := .replicate 2 none
  { r := { BPST := 1, Index := none, MPS := none, Qe := none }, data := ⟨(0 :: data).toArray⟩ }

/-- What the registers are before a decision, as the tables have it. The interval begins with X'10000', of which they show 16 bits. -/
def step (r : Registers) (isExchanged : Bool) (d : Nat) : Step :=
  let number (list : Array (Option Int)) := (list[0]!.getD 0).toNat
  { D := d, MPS := number r.MPS, isExchanged, Qe := number r.Qe, A := r.A.toNat % 0x10000, C := r.C.toNat, CT := r.CT.toNat }

/-- Whether the two parts of the interval change places for this decision, by the figures D.3, D.4 and D.17: when that of the more probable symbol is the smaller one.
For the more probable symbol nobody looks at it as long as the interval has X'8000' and more. The decoder has 16 bits for the interval, in which the first one is 0. -/
def isExchanged (r : Registers) (d : Nat) : Bool :=
  let qe := r.Qe[0]!.getD 0
  let rest := (if r.A = 0 then 0x10000 else r.A) - qe
  rest < qe && (rest < 0x8000 || (d : Int) != r.MPS[0]!.getD 0)

/-- What stands behind BPST, up to the byte that BP points to. -/
def written (m : Machine) : List UInt8 := (m.data.extract 1 (m.r.BP.toNat + 1)).toList

/-- The encoder before each decision, with that, before the end, and behind it. -/
def encoded : Except Stop (List (Machine × Nat) × Machine × Machine) := do
  let run : M (List (Machine × Nat) × Machine) := do
    Initenc
    let all ← decisions.mapM fun d => do
      let before ← get
      if d = 1 then Code_1 0 else Code_0 0
      return (before, d)
    let last ← get
    Flush
    return (all, last)
  let ((all, last), m) ← result (run.run machine)
  return (all, last, m)

/-- The bytes that are new, and what the last one before them became when a carry changed it. -/
def news (before after : List UInt8) : List UInt8 × List UInt8 :=
  let i := before.length - 1
  (if before = [] || before[i]? = after[i]? then [] else (after.drop i).take 1, after.drop before.length)

/-- What table K.7 has of the encoder before each decision. -/
def encoderRows (all : List (Machine × Nat)) : List (Step × Nat × List UInt8 × List UInt8) :=
  let bytes := all.map fun (m, _) => written m
  (all.zip ([] :: bytes)).map fun ((m, d), before) => (step m.r (isExchanged m.r d) d, m.r.ST.toNat, news before (written m))

/-- spec 066 FR3: before each of the 256 decisions the registers of the encoder and the bytes that it has written are those of table K.7, and at the end, too. -/
def encoder_does_the_steps_of_table_K_7 : Bool := match encoded with
  | .ok (all, last, m) =>
    let atEnd := ((last.r.A.toNat, last.r.C.toNat, last.r.CT.toNat, last.r.ST.toNat), (news (written last) (written m)).2 ++ [0xFF, 0xD9])
    encoderRows all == encoderSteps.toList && atEnd == flush && written m ++ [0xFF, 0xD9, 0] == codedSequence.toList
  | .error _ => false

#guard encoder_does_the_steps_of_table_K_7

/-- The decoder before each decision, with that. The first byte is read before the first one. -/
def decoded : Except Stop (List (Machine × Nat)) := do
  let run : M (List (Machine × Nat)) := do
    Initdec
    decisions.mapM fun _ => do
      let before ← get
      return (before, (← Decode 0).toNat)
  let (all, _) ← result (run.run (machine codedSequence.toList))
  return all

/-- The bytes that the decoder has read since another machine, and a zero when it has more bits and has gone nowhere, for that is a marker (§D.2.6). -/
def readSince (before after : Machine) : List UInt8 :=
  let bytes := (after.data.extract (before.r.BP.toNat + 1) (after.r.BP.toNat + 1)).toList
  if bytes.isEmpty && before.r.CT < after.r.CT then [0] else bytes

/-- What table K.8 has of the decoder before each decision. -/
def decoderRows (all : List (Machine × Nat)) : List (Step × List UInt8) :=
  let start := { machine codedSequence.toList with r := { BP := 0 } }
  (all.zip (start :: all.map (·.1))).map fun ((m, d), before) => (step m.r (isExchanged m.r d) d, readSince before m)

/-- spec 066 FR3: the decoder gives the 256 decisions, and before each of them its registers and the bytes that it has read are those of table K.8. -/
def decoder_does_the_steps_of_table_K_8 : Bool := match decoded with
  | .ok all => all.map (·.2) == decisions && decoderRows all == decoderSteps.toList
  | .error _ => false

#guard decoder_does_the_steps_of_table_K_8

/-! ## Blocks, coded and decoded (annex F) -/

/-- Blocks in the order of the zig-zag sequence: with runs of more than 16 zeros and the largest numbers, with a last coefficient that is not zero, with few numbers, and
with none. -/
def blocks : List (List Int) :=
  let long := [-2047, 0, 3, 0, 0, -1, 1] ++ List.replicate 17 0 ++ [1023, -1023, 0, 2] ++ List.replicate 35 0 ++ [-2]
  [long, [100, 1, -1] ++ List.replicate 61 0, List.replicate 64 0, long]

/-- The registers for a block of a sequential scan. The end of a block is behind its last coefficient that is not zero. -/
def withBlock (block : List Int) (r : Registers) : Registers :=
  let last := (List.range 64).foldl (fun last k => if block[k]! ≠ 0 then k else last) 0
  { r with ZZ := (block.map some).toArray, Kmin := 1, Se := 63, EOB := last + 1 }

/-- Both kinds of tables for the codes of annex K. -/
def useTable (table : Huffman) : M Unit := do
  let start : Registers := {}
  registers fun r => { r with EHUFCO := start.EHUFCO, EHUFSI := start.EHUFSI, MAXCODE := start.MAXCODE, BITS := (withTable table).BITS, HUFFVAL := (withTable table).HUFFVAL }
  Generate_size_table
  Generate_code_table
  Order_codes
  Decoder_tables

/-- A DC difference is coded as its category and the bits behind that (§F.1.2.1). -/
def encodeDc (diff : Int) : M Unit := do
  let size ← CSIZE diff
  let r ← ask id
  Append (r.EHUFCO[size.toNat]!.getD 0) (r.EHUFSI[size.toNat]!.getD 0)
  Append (if diff < 0 then diff - 1 else diff) size

/-- The coefficients of a block. -/
def coefficients : M (List Int) := do return (← ask (·.ZZ)).toList.map (·.getD 0)

/-- Whether some blocks are there again behind the charts of the Huffman coder and decoder. -/
def huffmanRoundTrip (blocks : List (List Int)) : Except Stop Bool := do
  let (_, m) ← result ((do
    for block in blocks do
      useTable luminanceDc
      registers (withBlock block)
      encodeDc block[0]!
      useTable luminanceAc
      Gen.Jpeg.Huffman.Encode_AC_coefficients
    -- The last byte is filled with ones (§F.1.2.3).
    Append 0xFF (8 - (← get).openCount)).run {})
  let (all, _) ← result ((do
    registers fun r => { r with CNT := 0 }
    blocks.mapM fun _ => do
      useTable luminanceDc
      registers fun r => { r with ZZ := .replicate 64 (some 7) }
      let t ← DECODE
      let diff ← EXTEND (← RECEIVE t) t
      keep "ZZ" (·.ZZ) 0 fun r put => { r with ZZ := put r.ZZ diff }
      useTable luminanceAc
      Gen.Jpeg.Huffman.Decode_AC_coefficients
      coefficients).run { data := m.data })
  return all == blocks

/-- spec 066 FR3: what the figures F.2 and F.3 write, the figures F.12 to F.18 read again, with zeros behind bytes of X'FF'. -/
def huffman_codes_are_read_again : Bool := (huffmanRoundTrip blocks).toOption = some true

#guard huffman_codes_are_read_again

/-- The machine with a table for DC differences, one for AC coefficients, and the context that stays. -/
def areas (data : List UInt8) : Machine :=
  let none : Array (Option Int) := .replicate (dcPlaces + acPlaces + 1) none
  { r := { BPST := 1, Index := none, MPS := none, Qe := none }, data := ⟨(0 :: data).toArray⟩ }

def useModel (area : Nat) (model : Model) : M Unit := modify fun m => { m with model, area }

/-- Whether some blocks are there again behind the charts of the arithmetic coder and decoder. -/
def arithmeticRoundTrip (blocks : List (List Int)) : Except Stop Bool := do
  let befores : List Int := 0 :: blocks.map fun block => block[0]!
  let (_, m) ← result ((do
    Initenc
    for (block, before) in blocks.zip befores do
      registers (withBlock block)
      registers fun r => { r with DIFF := block[0]! }
      useModel 0 (dcModel {} before)
      Encode_DC_DIFF
      useModel dcPlaces (acModel 5)
      Arithmetic.Encode_AC_Coefficients
    Flush).run (areas []))
  let (all, _) ← result ((do
    Initdec
    befores.dropLast.mapM fun before => do
      registers fun r => { r with ZZ := .replicate 64 (some 0), Kmin := 1, Se := 63 }
      useModel 0 (dcModel {} before)
      Decode_DC_DIFF
      keep "ZZ" (·.ZZ) 0 fun r put => { r with ZZ := put r.ZZ r.DIFF }
      useModel dcPlaces (acModel 5)
      Arithmetic.Decode_AC_coefficients
      coefficients).run (areas (written m ++ [0xFF, 0xD9])))
  return all == blocks

/-- spec 066 FR3: what the figures F.4 to F.9 write, the figures F.19 to F.24 read again, each decision with the statistics of its context. -/
def arithmetic_codes_are_read_again : Bool := (arithmeticRoundTrip blocks).toOption = some true

#guard arithmetic_codes_are_read_again

end Images.JpegTest

import Pdf.Jpeg2000.Header

/-!
# Tile-parts (ITU-T T.800, A.3, A.4, A.6, A.7.4, B.11)

A codestream is its main header and then tile-parts, each a header and data. What tiles are coded like follows from both headers, and what they
have, from all of their parts behind each other.
-/

namespace Pdf.Jpeg2000

open Gen (Marker)

/-! ## Reading them (A.4) -/

structure TilePart where
  tile : Nat
  /-- Which one of its tile this is, and how many there are of it, if it says so (table A.6). -/
  index : Nat
  count : Option Nat
  settings : Settings
  /-- How long it is from its first marker on, and its data, with where they begin in the codestream. -/
  length : Nat := 0
  data : ByteArray
  place : Nat
deriving Inhabited

structure Codestream where
  size : Size
  main : Settings
  parts : List TilePart
  /-- Whether the marker of its end was there (A.4.4). -/
  isWhole : Bool
  faults : List Fault
deriving Inhabited

/-- A tile-part from behind its first marker on (A.4.2), whose length counts from that marker. The last one can leave its length open, and then has
all data up to the end. What is cut off is taken as far as it goes (B.11). -/
def readTilePart (components : Nat) : Reader TilePart := do
  let start := (← get).pos - 2
  let length ← parameter .Lsot 2 "A.4.2"
  let _ := length
  let tile ← parameter .Isot 2 "A.4.2"
  let psot ← parameter .Psot 4 "A.4.2"
  let index ← parameter .TPsot 1 "A.4.2"
  let count ← number 1
  note "A.4.2" (0 < count && count ≤ index)
  let s ← get
  let (settings, _) ← readSettings components false [.SOD] s.data.size {}
  let s ← get
  let ends := if psot = 0 then
      -- Up to the marker that ends the codestream, if it is there.
      let isEnd := 2 ≤ s.stop && s.pos ≤ s.stop - 2 && s.data[s.stop - 2]? = some 0xFF && s.data[s.stop - 1]? = some 0xD9
      if isEnd then s.stop - 2 else s.stop
    else start + psot
  if ends < s.pos then refuse "A.4.2"
  note "A.4.2" (s.stop < ends)
  let ends := min ends s.stop
  modify fun own => { own with pos := ends }
  return { tile, index, count := if count = 0 then none else some count, settings, length := ends - start, data := s.data.extract s.pos ends
           place := s.pos }

/-- The tile-parts, each behind the marker that begins it. Where the data are over before their end is said, what is there counts (A.4.4). -/
def readTileParts (components : Nat) : (fuel : Nat) → List TilePart → Reader (List TilePart × Bool)
  | 0, all => return (all.reverse, false)
  | fuel + 1, all => do
    let part ← readTilePart components
    if (← left) < 2 then
      note "A.4.4"
      return ((part :: all).reverse, false)
    match markerOf? (← number 2) with
    | some .SOT => readTileParts components fuel (part :: all)
    | some .EOC => return ((part :: all).reverse, true)
    | _ =>
      note "A.4.3"
      return ((part :: all).reverse, false)

/-- A codestream from its first marker on (A.3, A.4.1). -/
def readCodestream : Reader Codestream := do
  if markerOf? (← number 2) ≠ some .SOC then refuse "A.4.1"
  if markerOf? (← number 2) ≠ some .SIZ then refuse "A.5"
  let length ← parameter .Lsiz 2 "A.5.1"
  let size ← within (length - 2) readSize
  let components := size.components.size
  let (main, _) ← readSettings components true [.SOT] (← get).data.size {}
  if main.style.isNone then refuse "A.6.1"
  if main.quantization.isNone then refuse "A.6.4"
  let (parts, isWhole) ← readTileParts components (← get).data.size []
  return { size, main, parts, isWhole, faults := (← get).faults.reverse }

/-! ## What holds for a tile (A.6) -/

/-- How a component is coded in a tile, and how its coefficients were made smaller. -/
structure Choice where
  coding : Coding
  quantization : Quantization
  /-- By how much a region stands above the rest (A.6.3). -/
  shift : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- What a tile is: its settings, the headers of its packets if they stand apart, and its data in their pieces. -/
structure Tile where
  index : Nat
  style : Style
  choices : Array Choice
  /-- The orders of the packets, one after the other, if they aren't that of the style (A.6.6). -/
  changes : Option (List Change)
  headers : Option ByteArray
  data : ByteArray
  /-- Where the data begin in the codestream, for what is wrong with them. -/
  place : Nat
  /-- The lengths of its packets, if they are said (A.7.2, A.7.3). -/
  lengths : List Nat := []
deriving Inhabited

/-- What goes before what: the segment for the component in the tile's own header, then the one for all components there, and then those of the
main header (A.6.1, A.6.2, A.6.4, A.6.5). -/
def choiceOf (main own : Settings) (component : Nat) : Option Choice := do
  let coding ← own.codings.lookup component <|> own.style.map (·.coding) <|> main.codings.lookup component <|> main.style.map (·.coding)
  let quantization ← own.quantizations.lookup component <|> own.quantization <|> main.quantizations.lookup component <|> main.quantization
  return { coding, quantization, shift := (own.regions.lookup component <|> main.regions.lookup component).getD 0 }

/-- The packets' headers of each tile-part, where the main header has all of them (A.7.4). -/
def packedInMain (main : Settings) : Option (List ByteArray) :=
  if main.packed.isEmpty then none
  else
    let all := joined main.packed
    some (counted all 4 (all.size + 1) 0)

/-- The segments that only the first part of a tile can have (A.6.1 to A.6.5). -/
def onlyFirst : List Marker := [.COD, .COC, .RGN, .QCD, .QCC]

/-- A tile from its parts, which stand in their order, though parts of others can be between them (B.11). -/
def tileOf (stream : Codestream) (index : Nat) : Except Fault Tile := do
  let packed := packedInMain stream.main
  let own := stream.parts.zipIdx.filter (·.1.tile = index)
  let some (first, _) := own.head? | throw ⟨0, .jpeg2000 "A.4"⟩
  let wrong {α : Type} (part : String) : Except Fault α := throw ⟨first.place, .jpeg2000 part⟩
  if own.zipIdx.any fun ((part, _), i) => part.index ≠ i then wrong "A.4.2"
  if own.tail.any fun (part, _) => part.settings.markers.any onlyFirst.contains then wrong "A.6"
  let some style := first.settings.style <|> stream.main.style | wrong "A.6.1"
  let choices ← (List.range stream.size.components.size).mapM fun i =>
    match choiceOf stream.main first.settings i with
    | some choice => pure choice
    | none => wrong "A.6.4"
  let changes := own.filterMap (·.1.settings.changes)
  -- A tile whose packets come in other orders says so in its first part.
  if !changes.isEmpty && first.settings.changes.isNone then wrong "A.6.6"
  let inTile := own.any fun (part, _) => !part.settings.packed.isEmpty
  if packed.isSome && inTile then wrong "A.7.4"
  let headers := match packed with
    | some packed => some (own.foldl (init := .empty) fun all (_, i) => all ++ packed.getD i .empty)
    | none => if inTile then some (own.foldl (init := .empty) fun all (part, _) => all ++ joined part.settings.packed) else none
  let ofMain := joined stream.main.lengths
  let lengths := own.flatMap fun (part, i) =>
    if part.settings.lengths.isEmpty then packetLengths ((counted ofMain 1 (ofMain.size + 1) 0).getD i .empty)
    else packetLengths (joined part.settings.lengths)
  return {
    index, style, choices := choices.toArray, headers, lengths
    changes := if changes.isEmpty then stream.main.changes else some changes.flatten
    data := own.foldl (init := .empty) fun all (part, _) => all ++ part.data
    place := first.place }

/-- Whether `Rsiz` says that more is needed than T.800 has (table A.10), and a segment was there that it doesn't have. What such a one says of the samples
nobody here knows; what it can say in the fields of T.800's own segments is refused there. -/
def needsMore (stream : Codestream) : Bool :=
  stream.size.capabilities.testBit 15 && (stream.main.unknown ≠ [] || stream.parts.any (·.settings.unknown ≠ []))

/-- What else a codestream says of itself has to agree with what it is: the number of a tile's parts, each time that it is said (A.4.2), the
lengths of the tile-parts in front of them all (A.7.1), and a profile, which `Rsiz` says or PRF, but not both (A.5.3). It changes nothing in the image. -/
def disagreements (stream : Codestream) : List Fault :=
  let counts := stream.parts.filter fun part =>
    part.count.any (· ≠ (stream.parts.filter (·.tile = part.tile)).length)
  let said := ((stream.main.tileParts.mergeSort fun a b => a.1 ≤ b.1).flatMap (·.2)).zipIdx
  let others := said.filter fun ((tile, length), i) =>
    match stream.parts[i]? with
    -- Without its number the tile is the next one.
    | some part => tile.getD i ≠ part.tile || length ≠ part.length
    | none => true
  (if counts.isEmpty || !stream.isWhole then [] else [⟨0, .jpeg2000 "A.4.2"⟩]) ++
    (if others.isEmpty || !stream.isWhole then [] else [⟨0, .jpeg2000 "A.7.1"⟩]) ++
    if stream.main.profile.isSome && stream.size.capabilities < 4095 then [⟨0, .jpeg2000 "A.5.3"⟩] else []

end Pdf.Jpeg2000

import Pdf.Jpeg2000.Packet

/-!
# The packets of a tile in their order (ITU-T T.800, B.11 and B.12)

There are five orders, and a tile can go from one to the next (A.6.6). No packet comes twice: each order passes over what was there already.
-/

namespace Pdf.Jpeg2000

/-- A component's part of a tile, and its resolution levels. -/
structure TileComponent where
  component : Component
  choice : Choice
  area : Area
  levels : Array Level
deriving Repr, Inhabited

def componentsOf (size : Size) (tile : Tile) : Array TileComponent :=
  size.components.zipWith (bs := tile.choices) fun component choice =>
    let area := (size.tile tile.index).over component.dx component.dy
    { component, choice, area, levels := (levelsOf area choice.coding).toArray }

/-! ## Where a precinct comes in the orders by position (B.12.1.3 to B.12.1.5) -/

/-- The first point of the reference grid along one side of a tile at which an order finds the `k`th precinct of a level. The loops look at every
point from `first` on, where the tile begins. A precinct is found where it begins itself, at a multiple of `step`, and at `first` if it begins in
front of the level, whose own first sample is `side`. -/
def reached (first side precinct step k : Nat) : Nat :=
  if k = 0 && side % precinct ≠ 0 then first else (side / precinct + k) * step

/-- The precincts of a tile, each with its place on the reference grid, by their components, their levels and their numbers (B-20). -/
def precinctsOf (tile : Area) (components : Array TileComponent) : Array Precinct :=
  components.zipIdx.flatMap fun (own, c) =>
    own.levels.zipIdx.flatMap fun (level, r) =>
      let n := own.choice.coding.levels - r
      let wide := level.precinctsWide
      .ofFn fun k : Fin level.precincts => {
        component := c, level := r, number := k.val
        x := reached tile.x0 level.area.x0 (2 ^ level.px) (own.component.dx * 2 ^ (level.px + n)) (k.val % wide)
        y := reached tile.y0 level.area.y0 (2 ^ level.py) (own.component.dy * 2 ^ (level.py + n)) (k.val / wide) }

/-! ## The five orders (B.12.1) -/

/-- What an order goes by, but for the layers: the numbers that its loops count, the outermost one first. -/
def Progression.key (own : Progression) (p : Precinct) : List Nat :=
  match own with
  | .LRCP | .RLCP => [p.level, p.component, p.number]
  | .RPCL => [p.level, p.y, p.x, p.component, p.number]
  | .PCRL => [p.y, p.x, p.component, p.level, p.number]
  | .CPRL => [p.component, p.y, p.x, p.level, p.number]

/-- Whether one list of numbers comes before another one or is the same. -/
def isBefore : List Nat → List Nat → Bool
  | a :: as, b :: bs => a < b || (a = b && isBefore as bs)
  | _, _ => true

/-- Some packets one after the other: those of all these precincts for each layer, or those of all layers for each precinct. -/
structure Run where
  precincts : Array Nat
  layers : Nat
  isByLayer : Bool
deriving Repr, DecidableEq, Inhabited

namespace Run

def count (run : Run) : Nat := run.precincts.size * run.layers

/-- One of them, as its precinct and its layer. -/
def packet (run : Run) (i : Nat) : Nat × Nat :=
  if run.isByLayer then (run.precincts[i % run.precincts.size]?.getD 0, i / run.precincts.size)
  else (run.precincts[i / run.layers]?.getD 0, i % run.layers)

end Run

/-- The packets of an order (B.12.2, B-21), with those that were there before it. -/
def runsOf (precincts : Array Precinct) (change : Change) : List Run :=
  let isIn (p : Precinct) : Bool :=
    change.firstLevel ≤ p.level && p.level < change.lastLevel && change.firstComponent ≤ p.component && p.component < change.lastComponent
  let own := (precincts.toList.zipIdx.filter fun (p, _) => isIn p).map fun (p, i) => (change.progression.key p, i, p.level)
  let sorted := own.mergeSort fun a b => isBefore a.1 b.1
  let of (own : List (List Nat × Nat × Nat)) (isByLayer : Bool) : Run :=
    { precincts := (own.map (·.2.1)).toArray, layers := change.lastLayer, isByLayer }
  match change.progression with
  | .LRCP => [of sorted true]
  | .RLCP => (sorted.map (·.2.2)).eraseDups.map fun level => of (sorted.filter (·.2.2 = level)) true
  | _ => [of sorted false]

/-- The orders of a tile, one after the other: without a change it is that of the style, over everything (B.12.2). -/
def changesOf (tile : Tile) : List Change :=
  let whole : Change :=
    { firstLevel := 0, firstComponent := 0, lastLayer := tile.style.layers, lastLevel := 33, lastComponent := 16384
      progression := tile.style.progression }
  match tile.changes with
  | some changes => changes.map fun change => { change with lastLayer := min change.lastLayer tile.style.layers }
  | none => [whole]

/-! ## Reading them (A.8, B.9 to B.11) -/

/-- The blocks of a precinct, about which nothing is known. -/
def partsOf (own : TileComponent) (precinct : Precinct) : Array Part :=
  let level := own.levels[precinct.level]?.getD default
  let isLowest := precinct.level = 0
  let exponents := blockExponents own.choice.coding level isLowest
  let area := level.precinctIn isLowest precinct.number
  (level.bands.map fun (kind, n) =>
    let blocks := blocksOf (bandOf own.area kind n) area exponents
    { kind, level := n, wide := blocks.wide, blocks := blocks.areas.map fun area => { area }
      inclusion := .new blocks.wide blocks.high, missing := .new blocks.wide blocks.high }).toArray

/-- Where the reader of a tile is: in its data, and in the headers of its packets if they stand apart. -/
structure Packets where
  pos : Nat := 0
  headerPos : Nat := 0
  precincts : Array Precinct
  /-- How many packets were there, which the markers in front of them count (A.8.1). -/
  count : Nat := 0
  /-- How many more the orders can name. They can name each packet again and again, and no data would end that. -/
  left : Nat := 2 ^ 26
  /-- Whether the data ended within a packet. -/
  isCut : Bool := false
  /-- How long each packet was that came with its length said, the last one in front, and the marker before it. -/
  sizes : List (Nat × Nat) := []
  faults : List Fault := []
deriving Inhabited

def codeAt (data : ByteArray) (pos : Nat) : Nat := 256 * (data[pos]?.getD 0).toNat + (data[pos + 1]?.getD 0).toNat

/-- The marker in front of a packet (A.8.1), whose number counts all packets of the tile, up to 65,535 and then from 0 on. No header and no data of
a block begin with it. Where the headers stand apart, a packet without data can have none, and then the next one with another number is not its own. -/
def passMarker (tile : Tile) (s : Packets) (hasData : Bool) : Packets :=
  if s.pos + 6 ≤ tile.data.size && codeAt tile.data s.pos = codeOf .SOP && codeAt tile.data (s.pos + 2) = 4 then
    let isOwn := codeAt tile.data (s.pos + 4) = s.count % 65536
    if !isOwn && !hasData then s
    else
      let isRight := tile.style.marksPackets && isOwn
      { s with pos := s.pos + 6, faults := if isRight then s.faults else ⟨tile.place + s.pos, .jpeg2000 "A.8.1"⟩ :: s.faults }
  else s

/-- One packet. -/
def readPacket (tile : Tile) (components : Array TileComponent) (s : Packets) (at_ layer : Nat) : Packets :=
  let before := s.pos
  let s := if tile.headers.isNone then passMarker tile s true else s
  let precinct := s.precincts[at_]?.getD default
  let own := components[precinct.component]?.getD default
  let style := own.choice.coding.style
  let known := precinct.parts
  let precinct := { precinct with parts := none, next := layer + 1 }
  let precincts := s.precincts.setIfInBounds at_ precinct
  let (data, pos) := match tile.headers with
    | some headers => (headers, s.headerPos)
    | none => (tile.data, s.pos)
  let (isThere, bits) := bit { data, pos }
  let parts : Array Part := if isThere then known.getD (partsOf own precinct) else known.getD #[]
  let ((parts, shares), bits) : (Array Part × Array Share) × Bits :=
    if isThere then readPacketHeader style layer parts bits else ((parts, #[]), bits)
  let pos := bits.behind
  -- The marker behind it (A.8.2).
  let hasEnd := pos + 2 ≤ data.size && codeAt data pos = codeOf .EPH
  let s := if hasEnd = tile.style.marksHeaders || bits.isOver then s
    else { s with faults := ⟨tile.place + s.pos, .jpeg2000 "A.8.2"⟩ :: s.faults }
  let pos := if hasEnd then pos + 2 else pos
  let s := if tile.headers.isNone then s else passMarker tile s (shares.any fun share => share.pieces.any (0 < ·.2))
  let start := if tile.headers.isSome then s.pos else pos
  -- What each block has, one piece behind the other, in the order of the header (B.9). A packet whose data are cut off has what is there (B.11).
  let shares := if bits.isOver then #[] else shares
  let size := tile.data.size
  let (parts, ends) := shares.foldl (init := (parts, start)) fun (parts, pos) (share : Share) =>
    share.pieces.foldl (init := (parts, pos)) fun (parts, pos) (passes, bytes) =>
      let place := (min pos size, min (pos + bytes) size)
      let add (part : Part) : Part := { part with blocks := part.blocks.modify share.block fun block => block.add style passes place }
      (parts.modify share.part add, pos + bytes)
  { pos := min ends size
    headerPos := if tile.headers.isSome then pos else s.headerPos
    precincts := precincts.setIfInBounds at_ { precinct with parts := if parts.isEmpty then none else some parts }
    count := s.count + 1, left := s.left, isCut := bits.isOver || size < ends, faults := s.faults
    -- Its header counts where it stands in front of it (A.7.2).
    sizes := if tile.lengths.isEmpty then [] else (ends - s.pos, s.pos - before) :: s.sizes }

/-- Whether a tile has nothing more. -/
def Packets.isOver (s : Packets) (tile : Tile) : Bool :=
  s.isCut || (tile.data.size ≤ s.pos && tile.headers.all fun headers => headers.size ≤ s.headerPos)

/-- The packets of a run, but for those that an order before it had already (B.12.2). -/
def readRun (tile : Tile) (components : Array TileComponent) (run : Run) : (fuel i : Nat) → Packets → Packets
  | 0, _, s => s
  | fuel + 1, i, s =>
    if s.isOver tile || s.left = 0 then s
    else
      let (at_, layer) := run.packet i
      let s := { s with left := s.left - 1 }
      let isNext := (s.precincts[at_]?.map (·.next)) = some layer
      readRun tile components run fuel (i + 1) (if isNext then readPacket tile components s at_ layer else s)

/-- Whether the lengths that are said of the packets are those that they have (A.7.2, A.7.3), so far as they were there. Whether a marker in front of a
packet belongs to it nobody says, so that both can be meant. -/
def Packets.agree (s : Packets) (said : List Nat) : Bool :=
  (s.sizes.reverse.zip said).all fun ((size, marker), own) => own = size || own = size + marker

/-- Whether a number is a power of two. -/
def isPower (n : Nat) : Bool := n ≠ 0 && 2 ^ n.log2 = n

/-- All packets of a tile, up to where its data are over. -/
def readPackets (size : Size) (tile : Tile) (components : Array TileComponent) : Except Stop Packets := do
  let start : Packets := { precincts := precinctsOf (size.tile tile.index) components }
  let all := (changesOf tile).foldl (init := start) fun s change =>
    (runsOf s.precincts change).foldl (init := s) fun s run => readRun tile components run run.count 0 s
  if all.left = 0 then throw (.limit "packets")
  -- Whether all layers of all precincts were there, and nothing else (B.11, B.12.3).
  let isWhole := !all.isCut && all.precincts.all (·.next = tile.style.layers) && all.pos = tile.data.size
  let faults := if isWhole then all.faults else ⟨tile.place + all.pos, .jpeg2000 "B.11"⟩ :: all.faults
  -- Two orders are only for samples whose distances are powers of two (B.12.1.3, B.12.1.4).
  let isByPlace := (changesOf tile).any fun change => change.progression = .RPCL || change.progression = .PCRL
  let faults := if isByPlace && !(components.all fun own => isPower own.component.dx && isPower own.component.dy) then
      ⟨tile.place, .jpeg2000 "B.12.1"⟩ :: faults else faults
  return { all with faults := if all.agree tile.lengths then faults else ⟨tile.place, .jpeg2000 "A.7.3"⟩ :: faults }

end Pdf.Jpeg2000

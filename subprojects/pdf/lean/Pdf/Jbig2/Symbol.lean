import Pdf.Jbig2.Region

/-!
# Symbols and the regions made of them (ITU-T T.88, 6.4 and 6.5)

A symbol dictionary has small pictures, mostly characters, and a text region draws them at places that follow from each other. Both have
their values either as words of tables or by the arithmetic coder.
-/

namespace Pdf.Jbig2

/-- A value that is a word of one of some tables, or a number of the arithmetic coder where the segment has no tables. -/
def value? {α : Type} (tables : Option α) (own : α → Table) (label : Label) : Reader (Option Int) :=
  match tables with
  | some tables => (own tables).read
  | none => integer label

/-- One that has to be a number, for no number means something only behind a distance, or a width (6.4.8, 6.5.7). -/
def number (own : Option Int) : Reader Int :=
  match own with
  | some value => return value
  | none => refuse "A.2"

def value {α : Type} (tables : Option α) (own : α → Table) (label : Label) : Reader Int := do number (← value? tables own label)

/-- How many bits it takes to tell so many things apart. -/
def bitsFor (count : Nat) : Nat := if count ≤ 1 then 0 else (count - 1).log2 + 1

/-- Go behind a part whose length in bytes the segment has. -/
def skipTo (last : Nat) : Reader Unit := modify fun s => { s with pos := 8 * last }

/-! ## Text regions (6.4) -/

/-- The tables of a text region (table 9). -/
structure TextTables where
  firstS : Table
  nextS : Table
  stripT : Table
  refinedWidth : Table
  refinedHeight : Table
  refinedX : Table
  refinedY : Table
  size : Table
  /-- The words of the symbols, or none where each has its number as one (6.5.8.2.3). -/
  symbols : Option (Words Nat) := none
deriving Inhabited

/-- Which corner of a symbol its place is about, in the order of the numbers of 7.4.3.1.1. -/
inductive Corner where
  | bottomLeft
  | topLeft
  | bottomRight
  | topRight
deriving Repr, DecidableEq, Inhabited

/-- What a text region is made of (table 9), but for its size and its symbols. The coordinate S goes along a line of text, and T across. -/
structure Text where
  tables : Option TextTables := none
  /-- Whether symbols can be refined before they are drawn. -/
  isRefining : Bool := false
  /-- How many symbols are drawn. -/
  count : Nat
  /-- How many bits the place of a symbol in its strip has. -/
  stripBits : Nat := 0
  /-- How many bits the number of a symbol has. -/
  symbolBits : Nat
  /-- The value that every pixel has at first. -/
  pixel : UInt8 := 0
  operator : Operator := .or
  /-- Whether S goes down, and not to the right. -/
  isTransposed : Bool := false
  corner : Corner := .topLeft
  /-- What is added to each distance between two symbols. -/
  offset : Int := 0
  template : Nat := 0
  adaptive : List (Int × Int) := []
deriving Inhabited

/-- The number of a symbol (6.4.10). -/
def Text.symbol (t : Text) : Reader Nat :=
  match t.tables with
  | some { symbols := some words, .. } => words.read
  | some _ => bits t.symbolBits
  | none => symbolNumber t.symbolBits

/-- A picture that refines a symbol (6.4.11, steps 5 to 7; 6.5.8.2.2, steps 5 to 7). Among words it has a coder of its own, in whole bytes
behind their number. Its contexts are those of the segment, and nothing resets them in between. -/
def Text.refined (t : Text) (width height : Int) (reference : Bitmap) (dx dy : Int) : Reader Bitmap := do
  if width < 0 || height < 0 then refuse "6.4.11"
  let read := readRefinement width.toNat height.toNat { template := t.template, adaptive := t.adaptive, reference, dx, dy }
  match t.tables with
  | none => read
  | some tables => do
    let size ← number (← tables.size.read)
    align
    let s ← get
    let last := s.pos / 8 + size.toNat
    if size < 0 || s.stop < last then ended
    startCoder last
    let own ← read
    skipTo last
    return own

/-- The picture of an instance: a symbol, or what refines it (6.4.11; table 12). -/
def Text.pictureOf (t : Text) (symbols : Array Bitmap) : Reader Bitmap := do
  let some own := symbols[← t.symbol]? | refuse "6.4.10"
  let isRefined ←
    if !t.isRefining then pure 0 else if t.tables.isSome then Int.ofNat <$> bits 1 else number (← integer .isRefined)
  if isRefined = 0 then return own
  if isRefined ≠ 1 then refuse "6.4.11"
  let width ← value t.tables (·.refinedWidth) .refinedWidth
  let height ← value t.tables (·.refinedHeight) .refinedHeight
  let x ← value t.tables (·.refinedX) .refinedX
  let y ← value t.tables (·.refinedY) .refinedY
  -- The halves are rounded down.
  t.refined (own.width + width) (own.height + height) own (width / 2 + x) (height / 2 + y)

/-- Where the first pixel of an instance is whose corner is at a place (6.4.5, step 4 c viii). -/
def Text.first (t : Text) (own : Bitmap) (s₀ t₀ : Int) : Int × Int :=
  let (x, y) := if t.isTransposed then (t₀, s₀) else (s₀, t₀)
  (if t.corner = .topRight || t.corner = .bottomRight then x - own.width + 1 else x,
    if t.corner = .bottomLeft || t.corner = .bottomRight then y - own.height + 1 else y)

/-- The instances of a strip, with the place `now` of the first of them on S (6.4.5, step 4 c). Behind each one S is at its last pixel, and
where its corner is there, S goes there first (steps vi and xi). `left` is how many instances are still to come. -/
def Text.instances (t : Text) (symbols : Array Bitmap) (strip : Int) :
    (fuel : Nat) → (now : Int) → (left : Nat) → Bitmap → Reader (Nat × Bitmap)
  | 0, _, _, _ => refuse "6.4.5"
  | fuel + 1, now, left, region => do
    -- A strip has no more of them than the region.
    if left = 0 then refuse "6.4.5"
    -- The place in the strip (6.4.9).
    let inStrip : Int ← if t.stripBits = 0 then pure 0 else if t.tables.isSome then Int.ofNat <$> bits t.stripBits else
      number (← integer .instanceT)
    let own ← t.pictureOf symbols
    spend (own.width * own.height + 1)
    let last := now + (if t.isTransposed then own.height else own.width) - 1
    let isAtEnd :=
      if t.isTransposed then t.corner = .bottomLeft || t.corner = .bottomRight else t.corner = .topRight || t.corner = .bottomRight
    let (x, y) := t.first own (if isAtEnd then last else now) (strip + inStrip)
    let region := region.draw own x y t.operator
    match ← value? t.tables (·.nextS) .nextS with
    | some next => instances t symbols strip fuel (last + next + t.offset) (left - 1) region
    | none => return (left - 1, region)

/-- The strips behind a place on T, each with the first S from the one before it (6.4.5, step 4). -/
def Text.strips (t : Text) (symbols : Array Bitmap) : (fuel : Nat) → (strip first : Int) → (left : Nat) → Bitmap → Reader Bitmap
  | 0, _, _, _, _ => refuse "6.4.5"
  | fuel + 1, strip, first, left, region => do
    if left = 0 then return region
    let strip := strip + (← value t.tables (·.stripT) .stripT) * 2 ^ t.stripBits
    let first := first + (← value t.tables (·.firstS) .firstS)
    let (left, region) ← t.instances symbols strip (left + 1) first left region
    strips t symbols fuel strip first left region

/-- A text region with these symbols (6.4.5). -/
def readText (width height : Nat) (t : Text) (symbols : Array Bitmap) : Reader Bitmap := do
  spend (width * height + t.count)
  let strip ← value t.tables (·.stripT) .stripT
  t.strips symbols (t.count + 1) (-(strip * 2 ^ t.stripBits)) 0 t.count (.filled width height t.pixel)

/-! ## Symbol dictionaries (6.5) -/

/-- The tables of a symbol dictionary (table 13). -/
structure SymbolTables where
  classHeight : Table
  width : Table
  size : Table
  aggregate : Table
deriving Inhabited

/-- What a symbol dictionary is made of (table 13), but for the symbols that others hand to it. -/
structure Symbols where
  tables : Option SymbolTables := none
  /-- Whether each symbol is made of others, by refining one or by drawing several. -/
  isAggregate : Bool := false
  /-- How many symbols it makes, and how many it hands on. -/
  count : Nat
  exported : Nat
  /-- How a symbol is coded that is made of no others. -/
  generic : Generic := {}
  template : Nat := 0
  adaptive : List (Int × Int) := []
deriving Inhabited

/-- How a symbol is made of so many others (table 17). -/
def Symbols.text (s : Symbols) (count symbolBits : Nat) : Text :=
  let own : TextTables :=
    { firstS := .standard 6, nextS := .standard 8, stripT := .standard 11, refinedWidth := .standard 15, refinedHeight := .standard 15,
      refinedX := .standard 15, refinedY := .standard 15, size := .standard 1 }
  { tables := s.tables.map fun _ => own, isRefining := true, count, symbolBits, template := s.template, adaptive := s.adaptive }

/-- A symbol that is made of others (6.5.8.2): one that it refines, with a size that is known (6.5.8.2.2, table 18), or several. -/
def Symbols.aggregated (s : Symbols) (symbolBits width height : Nat) (symbols : Array Bitmap) : Reader Bitmap := do
  let count ← value s.tables (·.aggregate) .aggregate
  let t := s.text count.toNat symbolBits
  if count = 1 then
    let some reference := symbols[← t.symbol]? | refuse "6.4.10"
    let x ← value t.tables (·.refinedX) .refinedX
    let y ← value t.tables (·.refinedY) .refinedY
    t.refined width height reference x y
  else if 1 < count then readText width height t symbols
  else refuse "6.5.8.2"

/-- The symbols of a height class, each with its width from the one before it (6.5.5, step 4 c): their pictures, or only their widths where
one picture for all of them stands behind these. -/
def Symbols.members (s : Symbols) (symbolBits height : Nat) :
    (fuel : Nat) → (width : Int) → (symbols : Array Bitmap) → (widths : List Nat) → Reader (Array Bitmap × List Nat)
  | 0, _, _, _ => refuse "6.5.5"
  | fuel + 1, width, symbols, widths => do
    match ← value? s.tables (·.width) .width with
    | none => return (symbols, widths.reverse)
    | some more =>
      let width := width + more
      -- The dictionary has no more symbols than it says, and each has a width.
      if fuel = 0 || width < 0 then refuse "6.5.5"
      if s.tables.isSome && !s.isAggregate then members s symbolBits height fuel width symbols (width.toNat :: widths)
      else
        let own ← if s.isAggregate then s.aggregated symbolBits width.toNat height symbols else readGeneric width.toNat height s.generic
        members s symbolBits height fuel width (symbols.push own) widths

/-- The picture of all symbols of a height class (6.5.9): as it is where its number of bytes is 0, and otherwise by the coder of T.6. -/
def collective (tables : SymbolTables) (width height : Nat) : Reader Bitmap := do
  let size ← number (← tables.size.read)
  align
  let s ← get
  let first := s.pos / 8
  let last := first + if size = 0 then height * ((width + 7) / 8) else size.toNat
  if size < 0 || s.stop < last then ended
  let own ←
    if size = 0 then do
      spend (width * height)
      pure (Bitmap.ofRows width height (s.data.extract first last))
    else readMmr width height last false
  skipTo last
  return own

/-- The height classes, up to `total` symbols (6.5.5, step 4). -/
def Symbols.classes (s : Symbols) (symbolBits total : Nat) : (fuel : Nat) → (height : Int) → Array Bitmap → Reader (Array Bitmap)
  | 0, _, _ => refuse "6.5.5"
  | fuel + 1, height, symbols => do
    if total ≤ symbols.size then return symbols
    spend 1
    let height := height + (← value s.tables (·.classHeight) .classHeight)
    if height < 0 then refuse "6.5.5"
    let (symbols, widths) ← s.members symbolBits height.toNat (total - symbols.size + 1) 0 symbols []
    match s.tables, s.isAggregate with
    | some tables, false =>
      let all ← collective tables widths.sum height.toNat
      classes s symbolBits total fuel height (symbols ++ (all.split widths).toArray)
    | _, _ => classes s symbolBits total fuel height symbols

/-- The symbols that are handed on: runs of some that are not and of some that are, in turn (6.5.10). -/
def Symbols.exports (s : Symbols) (all : Array Bitmap) :
    (fuel index : Nat) → (isExported : Bool) → Array Bitmap → Reader (Array Bitmap)
  | 0, _, _, _ => refuse "6.5.10"
  | fuel + 1, index, isExported, out => do
    spend 1
    let run ← number (← if s.tables.isSome then (Table.standard 1).read else integer .export)
    let next := index + run.toNat
    if run < 0 || all.size < next then refuse "6.5.10"
    let out := if isExported then out ++ all.extract index next else out
    if next = all.size then return out else exports s all fuel next (!isExported) out

/-- How many bits the numbers of so many symbols have in a dictionary (6.5.8.2.3). A word has one bit at least. -/
def Symbols.symbolBits (s : Symbols) (total : Nat) : Nat := max (bitsFor total) (if s.tables.isSome then 1 else 0)

/-- The symbols that a dictionary hands on, from those that others have handed to it and its own (6.5.5). -/
def readSymbols (s : Symbols) (symbols : Array Bitmap) : Reader (Array Bitmap) := do
  let total := symbols.size + s.count
  spend (s.count + s.exported)
  let all ← s.classes (s.symbolBits total) total ((← get).left + 1) 0 symbols
  let out ← s.exports all ((← get).left + 1) 0 false #[]
  -- The runs say which ones these are.
  note "6.5.10" (out.size ≠ s.exported)
  return out

end Pdf.Jbig2

import Pdf.Jbig2.Segment

/-!
# What the segments have (ITU-T T.88, 7.4)

Each kind of segment has a header of its own in its data, which says how what is behind it is coded. Here each becomes what it leaves for
others: symbols, patterns, a table, or the picture of a region.

A field that says something about a way of coding that the segment doesn't use has to be 0, and so do those that nobody has a meaning for
yet. Where something else stands there, the reader notes it and goes on, for what is meant is clear.
-/

namespace Pdf.Jbig2

/-! ## What segments have in common -/

/-- Where a region is on its page, and how it is drawn there (7.4.1). -/
structure Info where
  width : Nat
  height : Nat
  x : Nat
  y : Nat
  operator : Operator
deriving Repr, DecidableEq, Inhabited

/-- Some bits of a field, from the one with the number `first` on (5.4.3). -/
def field (flags first count : Nat) : Nat := flags / 2 ^ first % 2 ^ count

def readInfo : Reader Info := do
  let width ← bits 32
  let height ← bits 32
  let x ← bits 32
  let y ← bits 32
  let flags ← bits 8
  if flags.testBit 3 then throw (.unsupported "a region in colors (T.88, 7.4.1.5)")
  let some operator := Operator.of? (field flags 0 3) | refuse "7.4.1.5"
  note "7.4.1.5" (16 ≤ flags)
  return { width, height, x, y, operator }

/-- The places of so many adaptive pixels, each with a byte for each coordinate, which have signs (7.4.2.1.2, 7.4.2.1.3, 7.4.6.3). -/
def readPlaces (count : Nat) : Reader (List (Int × Int)) := (List.range count).mapM fun _ => return (← signed 1, ← signed 1)

/-- How the pictures of a symbol dictionary are coded, with where its adaptive pixels are. -/
structure Coding where
  isHuffman : Bool
  isAggregate : Bool
  template : Nat
  refining : Nat
  adaptive : List (Int × Int)
  refiningAt : List (Int × Int)
deriving Repr, DecidableEq, Inhabited

/-- What a symbol dictionary hands on besides its symbols: the contexts of its pictures, with how these were coded, for another one that
goes on with them has to code its own in the same way (7.4.2.2, steps 3 and 7; E.3.8). -/
structure Kept where
  coding : Coding
  contexts : ByteArray
deriving Inhabited

/-- What a segment leaves for others. -/
inductive Result where
  | symbols (own : Array Bitmap) (kept : Option Kept)
  | patterns (own : Array Bitmap)
  | table (own : Table)
  | region (info : Info) (own : Bitmap)
deriving Inhabited

/-- The symbols of all dictionaries that a segment names, in its order (tables 31 and 34), and the tables that it names. -/
def symbolsOf (others : List Result) : Array Bitmap :=
  others.foldl (init := #[]) fun all other => match other with | .symbols own _ => all ++ own | _ => all

def tablesOf (others : List Result) : List Table := others.filterMap fun | .table own => some own | _ => none

/-- What the last dictionary that a segment names has kept, if it has. -/
def keptOf (others : List Result) : Option Kept :=
  others.foldl (init := none) fun last other => match other with | .symbols _ kept => kept | _ => last

/-- A table by what its field says: one of the standard tables, or with the value `own` the next one of those that the segment names. Such a
table has a word for no number where the place for it can have none, and only there (7.4.2.1.6, 7.4.3.1.6). -/
def choose (part : String) (left : List Table) (value : Nat) (standards : List Nat) (own : Nat) (hasNone : Bool := false) :
    Reader (Table × List Table) :=
  if value = own then
    match left with
    | table :: left => if table.hasNone = hasNone then return (table, left) else refuse part
    | [] => refuse part
  else
    match standards[value]? with
    | some number => return (.standard number, left)
    | none => refuse part

/-- New contexts for a segment, and with room for the numbers of its symbols (E.3.7), with those of pictures from another one if there are
any (E.3.8). -/
def resetContexts (symbolBits : Nat) (kept : Option ByteArray := none) : Reader Unit := do
  let count := Label.symbol.base + 2 ^ symbolBits
  spend count
  modify fun s =>
    let pictures := kept.getD .empty
    { s with contexts := (count - pictures.size).fold (init := pictures) fun _ _ contexts => contexts.push 0 }

/-- What is coded by the arithmetic coder up to the end of the segment. -/
def startSegment : Reader Unit := do startCoder (← get).stop

/-! ## Symbol dictionaries (7.4.2) -/

def readSymbolSegment (others : List Result) : Reader Result := do
  let flags ← bits 16
  let isHuffman := flags.testBit 0
  let isAggregate := flags.testBit 1
  -- Only pictures that the arithmetic coder decodes have contexts.
  let hasContexts := !isHuffman || isAggregate
  let isGoingOn := hasContexts && flags.testBit 8
  let isKept := hasContexts && flags.testBit 9
  let template := if isHuffman then 0 else field flags 10 2
  let refining := if isAggregate then field flags 12 1 else 0
  note "7.4.2.1.1" (2 ^ 13 ≤ flags || !isHuffman && field flags 2 6 ≠ 0 || isHuffman && field flags 10 2 ≠ 0 ||
    !isAggregate && (flags.testBit 7 || flags.testBit 12) || !hasContexts && field flags 8 2 ≠ 0)
  let adaptive ← if isHuffman then pure [] else readPlaces (adaptiveCount template false)
  let refiningAt ← if isAggregate && refining = 0 then readPlaces 2 else pure []
  let exported ← bits 32
  let count ← bits 32
  let (tables, left) ←
    if isHuffman then do
      let (classHeight, left) ← choose "7.4.2.1.6" (tablesOf others) (field flags 2 2) [4, 5] 3
      let (width, left) ← choose "7.4.2.1.6" left (field flags 4 2) [2, 3] 3 true
      let (size, left) ← choose "7.4.2.1.6" left (field flags 6 1) [1] 1
      let (aggregate, left) ← choose "7.4.2.1.6" left (if isAggregate then field flags 7 1 else 0) [1] 1
      pure (some ({ classHeight, width, size, aggregate } : SymbolTables), left)
    else pure (none, tablesOf others)
  note "7.4.2.1.6" !left.isEmpty
  let coding : Coding := { isHuffman, isAggregate, template, refining, adaptive, refiningAt }
  -- The contexts of the last dictionary that it names, which has to have kept them.
  let kept ←
    if isGoingOn then
      match keptOf others with
      | some kept => if kept.coding = coding then pure (some kept.contexts) else refuse "7.4.2.2"
      | none => refuse "7.4.2.2"
    else pure none
  let symbols := symbolsOf others
  let s : Symbols :=
    { tables, isAggregate, count, exported, generic := { template, adaptive }, template := refining, adaptive := refiningAt }
  spend (count + exported)
  resetContexts (s.symbolBits (symbols.size + count)) kept
  if !isHuffman then startSegment
  let own ← readSymbols s symbols
  let contexts := (← get).contexts.extract 0 Label.ofPictures
  return .symbols own (if isKept then some { coding, contexts } else none)

/-! ## Text regions (7.4.3) -/

def readTextSegment (others : List Result) : Reader (Info × Bitmap) := do
  let info ← readInfo
  let flags ← bits 16
  let isHuffman := flags.testBit 0
  let isRefining := flags.testBit 1
  let template := if isRefining then field flags 15 1 else 0
  note "7.4.3.1.1" (!isRefining && flags.testBit 15)
  let corner := [Corner.bottomLeft, .topLeft, .bottomRight, .topRight][field flags 4 2]?.getD .topLeft
  let operator := (Operator.of? (field flags 7 2)).getD .or
  let offset := field flags 10 5
  let choices ← if isHuffman then bits 16 else pure 0
  note "7.4.3.1.2" (2 ^ 15 ≤ choices || !isRefining && 2 ^ 6 ≤ choices)
  let choices := if isRefining then choices else field choices 0 6
  let adaptive ← if isRefining && template = 0 then readPlaces 2 else pure []
  let count ← bits 32
  let symbols := symbolsOf others
  let (tables, left) ←
    if isHuffman then do
      let (firstS, left) ← choose "7.4.3.1.6" (tablesOf others) (field choices 0 2) [6, 7] 3
      let (nextS, left) ← choose "7.4.3.1.6" left (field choices 2 2) [8, 9, 10] 3 true
      let (stripT, left) ← choose "7.4.3.1.6" left (field choices 4 2) [11, 12, 13] 3
      let (refinedWidth, left) ← choose "7.4.3.1.6" left (field choices 6 2) [14, 15] 3
      let (refinedHeight, left) ← choose "7.4.3.1.6" left (field choices 8 2) [14, 15] 3
      let (refinedX, left) ← choose "7.4.3.1.6" left (field choices 10 2) [14, 15] 3
      let (refinedY, left) ← choose "7.4.3.1.6" left (field choices 12 2) [14, 15] 3
      let (size, left) ← choose "7.4.3.1.6" left (field choices 14 1) [1] 1
      let lengths ← readSymbolLengths symbols.size
      let words := Words.of ((List.range symbols.size).zip lengths)
      let own : TextTables := { firstS, nextS, stripT, refinedWidth, refinedHeight, refinedX, refinedY, size, symbols := some words }
      pure (some own, left)
    else pure (none, tablesOf others)
  note "7.4.3.1.6" !left.isEmpty
  let symbolBits := bitsFor symbols.size
  resetContexts symbolBits
  if !isHuffman then startSegment
  let t : Text :=
    { tables, isRefining, count, stripBits := field flags 2 2, symbolBits, pixel := UInt8.ofNat (field flags 9 1), operator,
      isTransposed := flags.testBit 6, corner, offset := if 16 ≤ offset then (offset : Int) - 32 else offset, template, adaptive }
  return (info, ← readText info.width info.height t symbols)

/-! ## Patterns and halftones (7.4.4, 7.4.5) -/

def readPatternSegment : Reader Result := do
  let flags ← bits 8
  let isMmr := flags.testBit 0
  let template := field flags 1 2
  note "7.4.4.1.1" (8 ≤ flags || isMmr && template ≠ 0)
  let width ← bits 8
  let height ← bits 8
  -- One more than the largest number.
  let count := (← bits 32) + 1
  resetContexts 0
  if !isMmr then startSegment
  return .patterns (← readPatterns isMmr template width height count)

def readHalftoneSegment (others : List Result) : Reader (Info × Bitmap) := do
  let info ← readInfo
  let flags ← bits 8
  let isMmr := flags.testBit 0
  let template := field flags 1 2
  let isSkipping := flags.testBit 3
  note "7.4.5.1.1" (isMmr && (template ≠ 0 || isSkipping))
  let some operator := Operator.of? (field flags 4 3) | refuse "7.4.5.1.1"
  let gridWidth ← bits 32
  let gridHeight ← bits 32
  let x ← signed 4
  let y ← signed 4
  let dx ← bits 16
  let dy ← bits 16
  let [patterns] := others.filterMap (fun | .patterns own => some own | _ => none) | refuse "7.3.1"
  resetContexts 0
  if !isMmr then startSegment
  let h : Halftone :=
    { isMmr, template, isSkipping, operator, pixel := UInt8.ofNat (field flags 7 1), gridWidth, gridHeight, x, y, dx, dy }
  return (info, ← readHalftone info.width info.height h patterns)

/-! ## Generic regions and refinements (7.4.6, 7.4.7) -/

/-- A generic region. Where its length wasn't known when it began, four bytes at its end say how many rows it has, which are no more than
its header says, and the coder of T.6 has to end with its word (7.2.7, 7.4.6.4; 6.2.6). -/
def readGenericSegment (hasLength : Bool) : Reader (Info × Bitmap) := do
  let info ← readInfo
  let flags ← bits 8
  let isMmr := flags.testBit 0
  let template := field flags 1 2
  note "7.4.6.2" (32 ≤ flags || isMmr && template ≠ 0)
  -- Only the first template has another form with more adaptive pixels (table 2).
  let isExtended := template = 0 && flags.testBit 4
  let adaptive ← if isMmr then pure [] else readPlaces (adaptiveCount template isExtended)
  let height ←
    if hasLength then pure info.height
    else do
      let s ← get
      let stop := s.stop - 4
      set { s with pos := 8 * stop }
      let rows ← bits 32
      if info.height < rows then refuse "7.4.6.4"
      set { s with stop }
      pure rows
  resetContexts 0
  if isMmr then return (info, ← readMmr info.width height (← get).stop !hasLength)
  startSegment
  return (info, ← readGeneric info.width height { template, isExtended, isTypical := flags.testBit 3, adaptive })

/-- A refinement of the region that it names, or of its part of the page, which `page` gives (7.4.7). One of another region has its size,
its place and its operator, and one of the page replaces it (7.4.7.5, step 1). Where they are others, the place is that of the region that
waited, and the operator this one's (8.2, step 5 d). -/
def readRefinementSegment (others : List Result) (page : Info → Bitmap) : Reader (Info × Bitmap) := do
  let info ← readInfo
  let flags ← bits 8
  note "7.4.7.2" (4 ≤ flags)
  let template := field flags 0 1
  let adaptive ← if template = 0 then readPlaces 2 else pure []
  spend (info.width * info.height)
  let (info, reference) ← match others.filterMap (fun | .region own picture => some (own, picture) | _ => none) with
    | [(own, picture)] => do
      if own.width ≠ info.width || own.height ≠ info.height then refuse "7.4.7.5"
      note "7.4.7.5" (own ≠ info)
      pure ({ info with x := own.x, y := own.y }, picture)
    | [] => do
      note "7.4.7.5" (info.operator ≠ .replace)
      pure ({ info with operator := .replace }, page info)
    | _ => refuse "7.3.1"
  resetContexts 0
  startSegment
  return (info, ← readRefinement info.width info.height { template, isTypical := flags.testBit 1, adaptive, reference })

/-! ## Pages, stripes, profiles and extensions (7.4.8 to 7.4.15) -/

/-- What a page is (7.4.8). -/
structure PageInfo where
  width : Nat
  /-- None where only the last stripe says it. -/
  height : Option Nat
  /-- How many pixels there are in a meter, or 0 where nobody knows it. -/
  resolution : Nat × Nat
  /-- What the page says about itself: that it is as it was before it was coded, in the end; that parts of it can be refined; and that
  regions can wait for that. -/
  isLossless : Bool
  hasRefinements : Bool
  needsBuffers : Bool
  /-- The value that every pixel has at first. -/
  pixel : UInt8
  /-- How its regions are drawn, but for refinements, unless they can have operators of their own. -/
  operator : Operator
  isOverridden : Bool
  /-- How many rows a stripe has at most, where the page has stripes. -/
  stripe : Option Nat
deriving Repr, DecidableEq, Inhabited

def readPageSegment : Reader PageInfo := do
  let width ← bits 32
  let height ← bits 32
  let resolution := (← bits 32, ← bits 32)
  let flags ← bits 8
  if flags.testBit 7 then throw (.unsupported "a page in colors (T.88, 7.4.8.5)")
  let operator := (Operator.of? (field flags 3 2)).getD .or
  let stripes ← bits 16
  let stripe := if stripes.testBit 15 then some (field stripes 0 15) else none
  let height := if height = 2 ^ 32 - 1 then none else some height
  -- Only stripes can say later how high it is.
  note "7.4.8.6" (height.isNone && stripe.isNone)
  return { width, height, resolution, isLossless := flags.testBit 0, hasRefinements := flags.testBit 1, operator, stripe
           pixel := UInt8.ofNat (field flags 2 1), needsBuffers := flags.testBit 5, isOverridden := flags.testBit 6 }

/-- The last row of a stripe (7.4.10). -/
def readStripeSegment : Reader Nat := bits 32

/-- The profiles that a stream keeps to, by their numbers (7.4.12). -/
def readProfileSegment : Reader (List Nat) := do
  let count ← bits 32
  if (← get).stop < 4 * count then ended
  (List.range count).mapM fun _ => bits 32

/-- What an extension segment has (7.4.14, 7.4.15): remarks by their names, or something that only others know. -/
inductive Extension where
  | remarks (all : List (String × String))
  /-- `isDependent`: it says something about how the segments that it names are coded, so whoever changes these has to change it, too. -/
  | other (type : Nat) (isDependent : Bool)
deriving Repr, DecidableEq, Inhabited

/-- The texts of remarks, characters of one or two bytes, each up to a 0; and a 0 more behind the last one (7.4.15.1, 7.4.15.2). Two bytes
that are no character in UCS-2, for they are half of one in UTF-16, become the character for that. -/
def readRemarks (size : Nat) : (fuel : Nat) → (now : List Char) → (texts : List String) → Reader (List (String × String))
  | 0, _, _ => ended
  | fuel + 1, now, texts => do
    let own ← bits (8 * size)
    if own ≠ 0 then readRemarks size fuel ((if own.isValidChar then .ofNat own else '\uFFFD') :: now) texts
    -- Where a name would begin, an empty one ends them.
    else if now.isEmpty && texts.length % 2 = 0 then
      let texts := texts.reverse
      return (List.range (texts.length / 2)).map fun i => (texts[2 * i]?.getD "", texts[2 * i + 1]?.getD "")
    else readRemarks size fuel [] (.ofList now.reverse :: texts)

/-- An extension. One that is needed for the picture and that nobody here knows stops the reader (7.4.14, bit 31). -/
def readExtensionSegment : Reader Extension := do
  let type ← bits 32
  let isKnown := type = 0x20000000 || type = 0x20000002
  -- The bit 29 is 1 with it, and says that the type is one of this text's own.
  note "7.4.14" (type.testBit 31 && !type.testBit 29)
  if type.testBit 31 then throw (.unsupported s!"an extension of the type {type} (T.88, 7.4.14)")
  if isKnown then return .remarks (← readRemarks (if type = 0x20000000 then 1 else 2) (8 * (← get).stop + 1) [] [])
  return .other type (type.testBit 30)

end Pdf.Jbig2

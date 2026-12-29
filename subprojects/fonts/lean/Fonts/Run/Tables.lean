import Fonts.Gen.Index
import Fonts.Cff.Table
import Fonts.Table.Bitmap
import Fonts.Table.Kern
import Fonts.Table.MathTable
import Fonts.Table.Merg
import Fonts.Table.Os2
import Fonts.TrueType.Glyph
import Fonts.Variations.Metrics
import Fonts.Variations.Tuple
import Fonts.Run.Walk

/-!
# Every table of a font

What each table of a font file says, all of it, for the comparison with another reader (spec 064 FR1). The structures are those of
`Fonts.Table`, `Fonts.Variations` and `Fonts.TrueType`; here is only which one a table begins with, by its tag and by what other
tables say, and what is at a place that a structure has only words for.
-/

namespace Fonts.Run

open Protocol

/-- A tree out of the fields of some trees. -/
def together (name : String) (all : List Tree) : Tree :=
  .fields name (all.flatMap fun
    | .fields _ fields => fields
    | _ => [])

/-- A number or a tag of the structures around something. -/
def number? (around : Around) (name : String) : Option Nat := match around.lookup name with
  | some (.number _ _ n) => some n.toNat
  | _ => none

def tag? (around : Around) (name : String) : Option Tag := match around.lookup name with
  | some (.tag t) => some t
  | _ => none

/-- What the feature with this tag says of itself, if it says anything. -/
def featureParams (feature : Tag) : Option (Bytes → Read Tree) :=
  let is (first : String) (from_ to : Nat) : Bool := (toString feature).take 2 == first &&
    ((toString feature).drop 2).toNat?.any fun n => from_ ≤ n ∧ n ≤ to
  let numbers (name : String) (names : List String) : Bytes → Read Tree := fun b => do
    return .fields name (← names.zipIdx.mapM fun (field, k) => return (field, .number "uint16" 2 (← b.u16 (2 * k))))
  if toString feature = "size" then
    some (numbers "SizeParams" ["designSize", "subfamilyIdentifier", "subfamilyNameID", "rangeStart", "rangeEnd"])
  else if is "ss" 1 20 then some (numbers "StylisticSetParams" ["version", "uiLabelNameID"])
  else if is "cv" 1 99 then some fun b => Common.CharacterVariantParams.tree <$> Common.CharacterVariantParams.read b
  else none

/-- Bytes with a format of their own, which is not of the font's: a document, an image, packed numbers. -/
def data (name : String) (b : Bytes) : Tree := .fields name [("data", .list b.size 1 fun k => return .number "uint8" 1 (← b.u8 k))]

/-- What is at a place of a table, by the standard's words and by the structures around it. `features` are the tags of the table's
features, for one that takes the place of another has only the number of that. -/
def known (table : Tag) (features : Array Tag) : Knows := fun around words =>
  let subtable (type : Nat) : Bytes → Read Tree := fun b =>
    if table = .of "GSUB" then Gsub.LookupSubtable.tree <$> Gsub.LookupSubtable.read type b else Gpos.LookupSubtable.tree <$> Gpos.LookupSubtable.read type b
  match words with
  | "lookup subtable" =>
    ((number? around "extensionLookupType").or (number? around "lookupType")).map fun type => (s!"{words} of type {type}", subtable type)
  | "feature parameters table" => do
    let feature ← (tag? around "featureTag").or ((number? around "featureIndex").bind (features[·]?))
    return (s!"parameters of {feature}", ← featureParams feature)
  | "Paint table" => some ("Paint", fun b => Colr.Paint.tree <$> Colr.Paint.read b)
  | "SVG document" => (number? around "svgDocLength").map fun size => (words, fun b => data words <$> b.sub 0 size)
  | "metadata" => (number? around "dataLength").map fun size => (words, fun b => data words <$> b.sub 0 size)
  | "serialized data" => some (words, fun b => return data words b)
  | _ => none

/-- A structure that other numbers of the font lead to, so that no offset of its own does. -/
def apart (name : String) (b : Bytes) (read : Bytes → Read Tree) : Tree := .link "" 0 b.start 0 name fun _ => read b

/-- The glyph data of `sbix`: from each offset of a strike to the next one. -/
def sbixImages (t : Sbix.Header) : Read (List Tree) := do
  let strikes ← (← t.strikeOffsets.toArray).toList.mapM fun l => return (← l.bytes, ← l.get)
  return strikes.map fun (b, strike) => .list (strike.glyphDataOffsets.count - 1) 0 fun k => do
    let (first, next) := (← strike.glyphDataOffsets.get k, ← strike.glyphDataOffsets.get (k + 1))
    if next < first then throw "the offsets of images are not in order"
    if next = first then return .absent
    return apart s!"glyph data" (← b.sub first (next - first)) fun b => Sbix.GlyphData.tree <$> Sbix.GlyphData.read b

/-- An image of `EBDT` or `CBDT`, by its format. -/
def bitmap (format : Nat) (b : Bytes) : Read Tree := match format with
  | 1 => Bitmap.GlyphBitmapFormat1.tree <$> Bitmap.GlyphBitmapFormat1.read b
  | 2 => Bitmap.GlyphBitmapFormat2.tree <$> Bitmap.GlyphBitmapFormat2.read b
  | 5 => Bitmap.GlyphBitmapFormat5.tree <$> Bitmap.GlyphBitmapFormat5.read b
  | 6 => Bitmap.GlyphBitmapFormat6.tree <$> Bitmap.GlyphBitmapFormat6.read b
  | 7 => Bitmap.GlyphBitmapFormat7.tree <$> Bitmap.GlyphBitmapFormat7.read b
  | 8 => Bitmap.GlyphBitmapFormat8.tree <$> Bitmap.GlyphBitmapFormat8.read b
  | 9 => Bitmap.GlyphBitmapFormat9.tree <$> Bitmap.GlyphBitmapFormat9.read b
  | 17 => Bitmap.GlyphBitmapFormat17.tree <$> Bitmap.GlyphBitmapFormat17.read b
  | 18 => Bitmap.GlyphBitmapFormat18.tree <$> Bitmap.GlyphBitmapFormat18.read b
  | 19 => Bitmap.GlyphBitmapFormat19.tree <$> Bitmap.GlyphBitmapFormat19.read b
  | _ => throw "an unknown format of an image"

/-- `EBDT` or `CBDT`, whose start this is, with its images, which `EBLC` or `CBLC` says where to find by its sizes. A few bytes can speak of
billions of images, so those of a size and of a range of glyphs are looked for when it is their turn. -/
def bitmaps (header : Tree) (b : Bytes) (sizes : Elems Bitmap.BitmapSize) : Tree :=
  let all {α : Type} (list : Elems α) (tree : α → Read Tree) : Tree := .list list.count 0 fun k => list.get k >>= tree
  together "Bitmaps" [header, .fields "" [("images", all sizes fun size => do
    return all (← size.indexSubtableListOffset.get).indexSubtableRecords fun r => do
      let subtable ← r.indexSubtableOffset.get
      let count := r.lastGlyphIndex + 1 - r.firstGlyphIndex
      return .list (subtable.imageCount count) 0 fun k => do
        let place ← subtable.image count k
        if place.size = 0 then return .absent
        return apart s!"image of format {place.format}" (← b.sub place.offset place.size) (bitmap place.format))]]

/-- `gvar` with the data of each glyph. -/
def glyphVariations (b : Bytes) : Read Tree := do
  let header ← Gvar.read b
  let all : GlyphVariations := { bytes := b, header, sharedTuples := default }
  return together "Gvar" [header.tree, .fields "" [("glyphs", .list header.glyphCount 0 fun k => do
    let own ← all.data k
    if own.size = 0 then return .absent
    return apart "glyph variation data" own fun own => GlyphVariationData.tree <$> GlyphVariationData.read header.axisCount own)]]

/-- So many parts without a byte, for what takes long and shows in no number of a table. -/
def work (parts : Nat) : String × Tree := ("work", .list parts 0 fun _ => return .absent)

/-- The description of a glyph: its header, and as many bytes as the rest of it takes, for how much each of its numbers takes only
reading them tells. Two bytes can stand for 256 points, so these count first, by the last point of the last contour. -/
def glyph (b : Bytes) : Read Tree := do
  let first := GlyphHeader.shape.size
  let points := (do
    let contours ← b.i16 0
    if contours ≤ 0 then return 0 else return (← b.u16 (first + 2 * (contours.toNat - 1))) + 1 : Read Nat).toOption.getD 0
  return .fields "Glyph" [work points, ("glyph", .list 1 0 fun _ => do
    let some g ← TrueType.readGlyph b | return .absent
    return together "Glyph" [g.header.tree, .fields "" [("description", .list (g.size - first) 1 fun k =>
      return .number "uint8" 1 (← b.u8 (first + k)))]])]

/-- `glyf`: the description of each glyph, which `loca` says where to find. -/
def glyphs (f : Font) : Read Tree := do
  let some all ← f.glyphs? | throw "no table glyf"
  return .fields "Glyf" [("glyphs", .list all.numGlyphs 0 fun k => do
    let own ← all.bytes k
    return if own.size = 0 then .absent else apart "glyph" own glyph)]

/-- Bytes from one offset to another. -/
def bytesOf (b : Bytes) (first after : Nat) : Tree := .list (after - first) 1 fun k => return .number "uint8" 1 (← b.u8 (first + k))

/-- An INDEX at an offset (Adobe #5176 §5; CFF2, "INDEX data"), each of whose objects can be read. -/
def index (cff2 : Bool) (name : String) (b : Bytes) (offset : Nat) : Read Tree := do
  return apart name (← b.drop offset) fun b => do
    let (i, after) ← Cff.Index.read cff2 b 0
    let count := ("count", if cff2 then .number "uint32" 4 i.count else .number "uint16" 2 i.count)
    if i.count = 0 then return .fields name [count]
    return .fields name [count, ("offsetSize", .number "uint8" 1 i.offsetSize), ("offsets", bytesOf b i.offsets (i.base + 1)),
      ("objects", .list i.count 0 fun k => do let _ ← i.get k; return .absent), ("data", bytesOf b (i.base + 1) after)]

/-- The Font DICT that each glyph is in: FDSelect (#5176 §19) and FontDICTSelect of CFF2. -/
def fontSelect (b : Bytes) (offset numGlyphs : Nat) : Read Tree := do
  return apart "FontDICTSelect" (← b.drop offset) fun b => do
    match ← b.u8 0 with
    | 0 => FontDICTSelectFormat0.tree <$> FontDICTSelectFormat0.read numGlyphs b
    | 3 => FontDICTSelectFormat3.tree <$> FontDICTSelectFormat3.read b
    | _ => FontDICTSelectFormat4.tree <$> FontDICTSelectFormat4.read b

/-- What the DICTs of a font lead to that both versions have: the charstrings, the Font DICTs, and the Private DICT and the subroutines
of each. -/
def fontParts (t : Cff.Table) : Read (List Tree) := do
  let b := t.bytes
  let part (operator : Nat) (read : Nat → Read Tree) : Read (List Tree) := do
    match ← t.top.natural? operator with
    | some offset => return [← read offset]
    | none => return []
  let privates := Tree.list ((t.dicts?.map (·.count)).getD 1) 0 fun k => do
    let f ← t.fontDict k
    let some [size, offset] ← f.dict.naturals? Cff.TopDict.Private | return .absent
    let own := apart "Private DICT" (← b.sub offset size) fun b => return data "Private DICT" b
    let subrs ← match ← f.privateDict.natural? Cff.PrivateDict.Subrs with
      | some subrs => index t.cff2 "Subrs INDEX" b (offset + subrs)
      | none => pure .absent
    -- every byte of the two was read for this Font DICT, however many others have the same ones, and perhaps every axis of its regions
    let bytes ← match t.dicts? with
      | some dicts => (·.size) <$> dicts.get k
      | none => pure 0
    let axes := (t.variations?.bind fun v => (v.regionsOf f.vsindex).toOption.map fun all => min all.count 513 * v.regions.axisCount).getD 0
    return .fields "" [("own", own), ("subrs", subrs), work (bytes + size + axes)]
  return (← part Cff.TopDict.CharStrings (index t.cff2 "CharStrings INDEX" b)) ++ (← part Cff.TopDict.FDArray (index t.cff2 "Font DICT INDEX" b)) ++
    (← part Cff.TopDict.FDSelect (fontSelect b · t.charStrings.count)) ++ [privates]

/-- The table `CFF ` (#5176): its header, the four INDEXes after it, and what the DICTs lead to. -/
def compactFont (b : Bytes) : Read Tree := do
  let t ← Cff.Table.read b
  let start ← b.u8 2
  let (_, tops) ← Cff.Index.read false b start
  let (_, strings) ← Cff.Index.read false b tops
  let (_, subrs) ← Cff.Index.read false b strings
  let sids ← t.charset
  let own (operator : Nat) (name : String) (after : Nat → Read Nat) : Read (List Tree) := do
    match ← t.top.natural? operator with
    | none => return []
    | some offset =>
      -- the numbers below stand for what the format has built in
      if offset ≤ 2 then return []
      let size := (← after offset) - offset
      return [apart name (← b.sub offset size) fun b => return data name b]
  let parts ← fontParts t
  return .fields "CFF" [("header", bytesOf b 0 start), ("parts", Tree.ofArray id (parts ++ [
    ← index false "Name INDEX" b start, ← index false "Top DICT INDEX" b tops, ← index false "String INDEX" b strings,
    ← index false "Global Subr INDEX" b subrs] ++
    (← own Cff.TopDict.charset "charset" fun offset => (·.2) <$> Cff.Table.readCharset b t.charStrings.count offset) ++
    (← own Cff.TopDict.Encoding "Encoding" fun offset => (·.2) <$> Cff.Table.readEncoding b sids offset)).toArray)]

/-- The table `CFF2` of a font with so many axes: its header, the TopDICT and the subroutines after it, and what the DICTs lead to. -/
def compactFont2 (axisCount : Nat) (b : Bytes) : Read Tree := do
  let t ← Cff.Table.read2 b #[] axisCount
  let header ← Cff2Header.read b
  let after := header.headerSize + header.topDICTSize
  let store ← match ← t.top.natural? Cff.TopDict2.VariationStoreOffset with
    | none => pure []
    | some offset =>
      pure [apart "VariationStore" (← b.drop offset) fun b => return .fields "VariationStore" [("length", .number "uint16" 2 (← b.u16 0)),
        ("store", apart "ItemVariationStore" (← b.drop 2) fun b => ItemVariationStore.tree <$> ItemVariationStore.read b)]]
  return together "CFF2" [header.tree, .fields "" [("more", bytesOf b Cff2Header.shape.size header.headerSize),
    ("topDICTData", bytesOf b header.headerSize after),
    ("parts", Tree.ofArray id ((← fontParts t) ++ [← index true "GlobalSubrINDEX" b after] ++ store).toArray)]]

/-- `kern` with its subtables, one after the other. -/
def kerning (b : Bytes) : Read Tree := do
  let (header, start) ← Kern.KernHeader.readThen b
  let mut offset := start
  let mut subtables := #[]
  for _ in [0:header.nTables] do
    let window ← b.drop offset
    let (own, after) ← Kern.KernSubtableHeader.readThen window
    let window ← window.sub 0 own.length
    subtables := subtables.push <| apart "subtable" window fun window => do
      let rest ← match (Kern.KernCoverage.of own.coverage).format with
        | 0 => Kern.KernSubtableFormat0.tree <$> Kern.KernSubtableFormat0.read window after
        | 2 => Kern.KernSubtableFormat2.tree <$> Kern.KernSubtableFormat2.read window window after
        | _ => throw "an unknown format of a subtable of kern"
      return together "KernSubtable" [own.tree, rest]
    offset := offset + own.length
  return together "Kern" [header.tree, .fields "" [("subtables", Tree.ofArray id subtables)]]

/-- How all of a table of a font is read, or nothing for a table that has no structure here. -/
def Font.tableTree? (f : Font) (tag : Tag) : Option (Unit → Read Tree) :=
  let of {α : Type} (tree : α → Tree) (read : Bytes → Read α) : Unit → Read Tree := fun _ => do return tree (← read (← f.table tag))
  match toString tag with
  | "head" => some (of Head.tree fun b => Head.read b)
  | "maxp" => some fun _ => do
    let (base, profile?) ← f.maxp
    return together "Maxp" ([base.tree] ++ (profile?.map MaxpTrueType.tree).toList)
  | "hhea" => some (of Hhea.tree fun b => Hhea.read b)
  | "hmtx" => some (of Hmtx.tree fun b => do Hmtx.read (← f.numGlyphs) (← f.hhea).numberOfHMetrics b)
  | "vhea" => some (of Vhea.tree fun b => Vhea.read b)
  | "vmtx" => some fun _ => do
    let b ← f.table tag
    let some header ← f.vhea? | throw "no table vhea"
    let count := header.numOfLongVerMetrics
    let long ← Elems.of LongVerMetric.shape b 0 count
    let rest ← TopSideBearings.read ((← f.numGlyphs) - count) b (count * LongVerMetric.shape.size)
    return together "Vmtx" [.fields "" [("vMetrics", Tree.ofElems LongVerMetric.tree long)], rest.tree]
  | "VORG" => some (of Vorg.tree fun b => Vorg.read b)
  | "OS/2" => some fun _ => do
    let t ← Os2.read (← f.table tag)
    return together "Os2" ([t.base.tree] ++ (t.typo?.map Os2Typo.tree).toList ++ (t.codePages?.map Os2CodePages.tree).toList ++
      (t.heights?.map Os2Heights.tree).toList ++ (t.opticalSizes?.map Os2OpticalSizes.tree).toList)
  | "post" => some fun _ => do
    let b ← f.table tag
    let (header, offset) ← Post.PostHeader.readThen b
    match header.version with
    | 0x00020000 => return together "Post" [header.tree, (← Post.PostNames.read b offset).tree]
    | 0x00025000 => return together "Post" [header.tree, (← Post.PostOffsets.read b offset).tree]
    | _ => return header.tree
  | "name" => some (of Name.NamingTable.tree fun b => Name.NamingTable.read b)
  | "cmap" => some (of Cmap.Header.tree fun b => Cmap.Header.read b)
  | "loca" => some fun _ => do
    let b ← f.table tag
    if (← f.head).indexToLocFormat = 0 then LocaShort.tree <$> LocaShort.read (← f.numGlyphs) b
    else LocaLong.tree <$> LocaLong.read (← f.numGlyphs) b
  | "glyf" => some fun _ => glyphs f
  | "CFF " => some fun _ => do compactFont (← f.table tag)
  | "CFF2" => some fun _ => do compactFont2 (← f.axisCount) (← f.table tag)
  | "cvt " => some (of Hints.ControlValues.tree fun b => Hints.ControlValues.read b)
  | "fpgm" => some (of Hints.FontProgram.tree fun b => Hints.FontProgram.read b)
  | "prep" => some (of Hints.ControlValueProgram.tree fun b => Hints.ControlValueProgram.read b)
  | "gasp" => some (of Hints.GaspHeader.tree fun b => Hints.GaspHeader.read b)
  | "hdmx" => some (of Hints.HdmxHeader.tree fun b => do Hints.HdmxHeader.read (← f.numGlyphs) b)
  | "LTSH" => some (of Hints.Ltsh.tree fun b => Hints.Ltsh.read b)
  | "VDMX" => some (of Hints.VdmxHeader.tree fun b => Hints.VdmxHeader.read b)
  | "fvar" => some (of Fvar.tree fun b => Fvar.read b)
  | "avar" => some (of Avar.tree fun b => Avar.read b)
  | "gvar" => some fun _ => do glyphVariations (← f.table tag)
  | "cvar" => some (of Cvar.tree fun b => do Cvar.read (← f.axisCount) b)
  | "HVAR" => some (of Hvar.tree fun b => Hvar.read b)
  | "VVAR" => some (of Vvar.tree fun b => Vvar.read b)
  | "MVAR" => some (of Mvar.tree fun b => Mvar.read b)
  | "STAT" => some (of Stat.Header.tree fun b => Stat.Header.read b)
  | "GDEF" => some (of Gdef.Header.tree fun b => Gdef.Header.read b)
  | "GSUB" => some (of Gsub.Header.tree fun b => Gsub.Header.read b)
  | "GPOS" => some (of Gpos.Header.tree fun b => Gpos.Header.read b)
  | "BASE" => some (of Base.Header.tree fun b => Base.Header.read b)
  | "JSTF" => some (of Jstf.Header.tree fun b => Jstf.Header.read b)
  | "MATH" => some (of MathTable.Header.tree fun b => MathTable.Header.read b)
  | "COLR" => some (of Colr.Header.tree fun b => Colr.Header.read b)
  | "CPAL" => some (of Cpal.Header.tree fun b => Cpal.Header.read b)
  | "SVG " => some (of Svg.Header.tree fun b => Svg.Header.read b)
  | "sbix" => some fun _ => do
    let t ← Sbix.Header.read (← f.numGlyphs) (← f.table tag)
    return together "Sbix" [t.tree, .fields "" [("images", Tree.ofArray id (← sbixImages t).toArray)]]
  | "CBLC" => some (of Bitmap.CblcHeader.tree fun b => Bitmap.CblcHeader.read b)
  | "EBLC" => some (of Bitmap.EblcHeader.tree fun b => Bitmap.EblcHeader.read b)
  | "CBDT" => some fun _ => do
    let b ← f.table tag
    return bitmaps (← Bitmap.CbdtHeader.read b).tree b (← Bitmap.CblcHeader.read (← f.table (.of "CBLC"))).bitmapSizes
  | "EBDT" => some fun _ => do
    let b ← f.table tag
    return bitmaps (← Bitmap.EbdtHeader.read b).tree b (← Bitmap.EblcHeader.read (← f.table (.of "EBLC"))).bitmapSizes
  | "EBSC" => some (of Bitmap.ScalingTable.tree fun b => Bitmap.ScalingTable.read b)
  | "meta" => some (of Meta.MetaHeader.tree fun b => Meta.MetaHeader.read b)
  | "DSIG" => some (of Dsig.DsigHeader.tree fun b => Dsig.DsigHeader.read b)
  | "MERG" => some (of Merg.MergHeader.tree fun b => Merg.MergHeader.read b)
  | "PCLT" => some (of Pclt.Pclt.tree fun b => Pclt.Pclt.read b)
  | "kern" =>
    -- Apple's version of the table, 1.0, has other structures.
    if (f.table tag >>= (·.u16 0)).toOption = some 0 then some fun _ => do kerning (← f.table tag) else none
  | _ => none

/-- A structure as a line: where it is in its table, what it is called, and its numbers in their order, each with the last of its
names. -/
def Found.line (file : Bytes) (table : Nat) (f : Found) : String :=
  let last (path : String) : String := (((path.splitOn ".").getLastD "").splitOn "[").headD ""
  let value : Json → String
    | .num n => toString n
    | .str s => "'" ++ String.join (s.toList.map fun c => String.ofList (Nat.toDigits 16 (0x100 + c.toNat) |>.drop 1)) ++ "'"
    | _ => ""
  match f.fields with
  | .ok fields => fields.foldl (init := s!"S {f.start - table} {f.name}") fun line field =>
      if field.type = "uint8[]" then (List.range field.size).foldl (init := line) fun line k =>
        s!"{line} {last field.path}={(file.u8 (field.position + k)).toOption.elim "-" toString}"
      else line ++ " " ++ last field.path ++ "=" ++ value field.value
  | .error fault => s!"L {f.start - table} {f.name}: {words fault}"

/-- The tags of the features of a table, in their order, if it is one with features. -/
def featureTags (table : Tag) (b : Bytes) : Read (Array Tag) := do
  let list ←
    if table = .of "GSUB" then (← Gsub.Header.read b).featureListOffset.get?
    else if table = .of "GPOS" then (← Gpos.Header.read b).featureListOffset.get?
    else return #[]
  let some list := list | return #[]
  return (← list.featureRecords.toArray).map (·.featureTag)

/-- All of a table of a font, or the answer that says why not: OpenType has no structure for it, or it has more than so many parts. -/
def allOf (f : Font) (r : TableRecord) (most : Nat) : Except Json (Array Found) := do
  let tag := toString r.tableTag
  let some get := Font.tableTree? f r.tableTag | throw <| Protocol.unsupported <|
    if r.tableTag.isValid then s!"OpenType has no structure for {tag.trimAscii}" else "a tag that is none"
  let features := ((f.table r.tableTag >>= featureTags r.tableTag).toOption).getD #[]
  (found (known r.tableTag features) tag r.offset most get).mapError Protocol.limit

/-- How the bytes of a table are read: by nothing, as the first byte of a number, or as another byte of it. -/
structure Marks where
  /-- Where the table begins in the file. -/
  start : Nat
  bytes : ByteArray
  /-- At how many places something is read that shares bytes with something else. -/
  shared : Nat := 0
  /-- How many numbers are not in the table, or not as a whole. -/
  outside : Nat := 0

/-- A number is read at a place of the file. The same number twice, by two structures that begin at one place, is one. -/
def Marks.read (m : Marks) (position size : Nat) : Marks :=
  let first := position - m.start
  if h : m.start ≤ position ∧ first + size ≤ m.bytes.size then
    if size.all fun k _ => m.bytes[first + k]? = some 0 then
      let bytes := size.fold (init := (⟨m.bytes, rfl⟩ : { b : ByteArray // b.size = m.bytes.size })) fun k _ b =>
        ⟨b.1.set (first + k) (if k = 0 then 1 else 2) (by have := b.2; omega), (Array.size_set _).trans b.2⟩
      { m with bytes := bytes.1 }
    else if m.bytes[first]? = some 1 ∧ (size - 1).all (fun k _ => m.bytes[first + 1 + k]? = some 2) ∧ m.bytes[first + size]? ≠ some 2 then m
    else { m with shared := m.shared + 1 }
  else { m with outside := m.outside + 1 }

/-- The ranges that nothing reads, each with its start, its size, and whether it has only zeros. -/
def Marks.unread (m : Marks) (byte : Nat → Nat) : Array (Nat × Nat × Bool) :=
  (List.range m.bytes.size).foldl (init := #[]) fun ranges k =>
    if m.bytes[k]? ≠ some 0 then ranges
    else
      let isZero := byte k = 0
      match ranges.back? with
      | some (start, size, areZeros) =>
        if start + size = k then ranges.pop.push (start, size + 1, areZeros && isZero) else ranges.push (k, 1, isZero)
      | none => ranges.push (k, 1, isZero)

/-- The table of a font with a tag, for the program. -/
def tableOf (f : Font) (tag : String) : Except String TableRecord :=
  match f.tables.find? (·.tableTag = .of tag) with
  | some r => .ok r
  | none => throw s!"no table {tag}"

/-- Each of some words once, where it comes first. -/
def once (all : List String) : List String :=
  (all.foldl (init := (#[], ({} : Std.HashSet String))) fun (found, known) word =>
    if known.contains word then (found, known) else (found.push word, known.insert word)).1.toList

/-- The answer to `{"whole": "<tag>", "of": "<path>", "index": <n>, "most": <n>}`: how many structures and how many numbers a table has,
each kind of what is wrong with it once, at how many places two numbers share some of their bytes, how many numbers are not in the table,
and which bytes nothing reads. A table with more parts than `most` is a limit. -/
def wholeTable (f : Font) (tag : String) (most : Nat) : Except String Json := do
  let r ← tableOf f tag
  let all ← match allOf f r most with
    | .ok all => pure all
    | .error answer => return answer
  let fields := all.flatMap fun f => match f.fields with
    | .ok fields => fields
    | .error _ => #[]
  let faults := all.toList.filterMap fun f => match f.fields with
    | .ok _ => none
    | .error fault => some s!"{f.name}: {words fault}"
  let numbers := fields.filter (·.size > 0)
  -- a font can say any length of a table that is not there
  let size := (f.table r.tableTag).toOption.elim 0 (·.size)
  let marks := numbers.foldl (init := ({ start := r.offset, bytes := ⟨.replicate size 0⟩ } : Marks)) fun m field =>
    m.read field.position field.size
  let byte (k : Nat) : Nat := (f.file.u8 (r.offset + k)).toOption.getD 0
  return .obj [("structures", .num (all.size - faults.length)), ("numbers", .num numbers.size),
    ("faults", .arr ((once faults).map .str)), ("shared", .num marks.shared), ("outside", .num marks.outside),
    ("unread", .arr ((marks.unread byte).toList.map fun (start, size, isZero) => .arr [.num start, .num size, .bool isZero]))]

/-- The answer to `{"table": "<tag>", "of": "<path>", "index": <n>, "most": <n>}`: every structure of a table, a line for each, for a
comparison with another reader. A line has each byte of a run, so here each of them is a part. -/
def tableLines (f : Font) (tag : String) (most : Nat) : Except String Json := do
  let r ← tableOf f tag
  match allOf f r most with
  | .ok all =>
    let printed := all.foldl (init := 0) fun n structure_ => match structure_.fields with
      | .ok fields => fields.foldl (init := n) fun n field => if field.type = "uint8[]" then n + field.size else n + 1
      | .error _ => n + 1
    if printed > most then return Protocol.limit "parts of a table"
    return .arr (all.toList.map fun structure_ => .str (structure_.line f.file r.offset))
  | .error answer => return answer

end Fonts.Run

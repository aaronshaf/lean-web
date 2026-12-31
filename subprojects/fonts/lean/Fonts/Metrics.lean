import Fonts.Table.Os2
import Fonts.Table.Head
import Fonts.Variations.Metrics
import Fonts.Gen.Numbers
import Fonts.Rules.Tables

/-!
# The metrics and the classes of a font

What `OS/2`, `hhea`, `MVAR` and `PCLT` say of a whole font (`os2`, `hhea`, `mvar`, `pclt`, `ibmfc`): how far lines are apart, where subscripts and
strokes go, how a font can be put into documents, how bold and how wide it is, and which font is like it.
-/

namespace Fonts

namespace Metrics

/-! ## Values of an instance (`mvar#value-tags`, `os2#os2-table-and-opentype-font-variations`) -/

/-- The value of a field with a tag of `MVAR` at an instance. A tag that the table does not have changes nothing. -/
def valueAt (v? : Option ValueVariations) (instance_ : Array Int) (tag : String) (stored : Int) : Read Rat := do
  match v? with
  | some v => return stored + (← v.delta (.of tag) instance_)
  | none => return stored

/-- How far a line reaches: above its baseline, below it (below 0), and the space to the next one. -/
structure LineMetrics where
  ascender : Rat
  descender : Rat
  gap : Rat
deriving Repr, DecidableEq, Inhabited

/-- How far the baselines of two lines are apart (`os2#stypoascender:1`, `os2#stypodescender:1`, `os2#stypolinegap:1`). -/
def LineMetrics.spacing (m : LineMetrics) : Rat := m.ascender - m.descender + m.gap

/-- The bit of `fsSelection` that says which metrics a font wants (`os2#fsselection`). Versions before 4 do not have it, and what they have in
bits 7 to 15 says nothing (`os2#fsselection:14,16`). -/
def usesTypoMetrics (version fsSelection : Nat) : Bool := version ≥ 4 && fsSelection.testBit SelectionBit.USE_TYPO_METRICS

/-- The lines of a font (`os2#stypoascender`, `os2#uswinascent`, `recom#stypoascender-stypodescender-and-stypolinegap`): the typographic
metrics where the font asks for them, and otherwise those of `hhea`, which are the older ones; the typographic ones again for a font that has
nothing in `hhea`, and last those for Windows, which have no gap. Each varies with its tag. -/
def lines (hhea? : Option (Int × Int × Int)) (typo? : Option (Int × Int × Int)) (win? : Option (Nat × Nat)) (isTypo : Bool)
    (v? : Option ValueVariations) (instance_ : Array Int) : Read LineMetrics := do
  let varied (m : Int × Int × Int) : Read LineMetrics := do
    return { ascender := ← valueAt v? instance_ "hasc" m.1, descender := ← valueAt v? instance_ "hdsc" m.2.1, gap := ← valueAt v? instance_ "hlgp" m.2.2 }
  let isThere (m : Int × Int × Int) : Bool := m.1 ≠ 0 || m.2.1 ≠ 0
  match typo?, hhea?, win? with
  | some typo, some h, _ => if isTypo || (!isThere h && isThere typo) then varied typo else varied h
  | some typo, none, _ => varied typo
  | none, some h, _ => varied h
  | none, none, some (above, below) =>
    return { ascender := ← valueAt v? instance_ "hcla" above, descender := -(← valueAt v? instance_ "hcld" below), gap := 0 }
  | none, none, none => return ⟨0, 0, 0⟩

/-- The box to which a line of glyphs is cut where something has to be (`os2#uswinascent:1`, `os2#uswindescent:1`): from this far above the
baseline to this far below it. -/
def clipping (usWinAscent usWinDescent : Nat) (v? : Option ValueVariations) (instance_ : Array Int) : Read (Rat × Rat) := do
  return (← valueAt v? instance_ "hcla" usWinAscent, ← valueAt v? instance_ "hcld" usWinDescent)

/-- A script above or below that a font has no glyphs for (`os2#ysubscriptxsize`, `os2#ysuperscriptysize`, `os2#ysubscriptyoffset`): the glyphs of
the font in the proportion of these sizes to its em, moved by the offsets. Those of a subscript go down. -/
structure ScriptMetrics where
  scaleX : Rat
  scaleY : Rat
  x : Rat
  y : Rat
deriving Repr, DecidableEq, Inhabited

def scripts (unitsPerEm : Nat) (xSize ySize xOffset yOffset : Rat) (isBelow : Bool) : ScriptMetrics :=
  { scaleX := xSize / unitsPerEm, scaleY := ySize / unitsPerEm, x := xOffset, y := if isBelow then -yOffset else yOffset }

/-- The stroke through a text: where its upper edge and its lower edge are (`os2#ystrikeoutsize`, `os2#ystrikeoutposition`). -/
def strikeout (size position : Rat) : Rat × Rat := (position, position - size)

/-- The mean width of the glyphs that have one (`os2#xavgcharwidth`). It says nothing of a line (`os2#xavgcharwidth:1,2`). -/
def averageWidth (widths : List Nat) : Rat :=
  let own := widths.filter (· ≠ 0)
  if own.isEmpty then 0 else ((own.foldl (· + ·) 0 : Nat) : Rat) / own.length

/-- The same as versions 0 to 2 had it: the widths of the letters `a` to `z` and of the space, each with its weight, by 1000. -/
def oldWeights : List Nat := [64, 14, 27, 35, 100, 20, 14, 42, 63, 3, 6, 35, 20, 56, 56, 17, 4, 49, 56, 71, 31, 10, 18, 3, 18, 2]
def oldAverageWidth (letters : List Nat) (space : Nat) : Rat :=
  (((letters.zip oldWeights).foldl (fun sum (w, f) => sum + w * f) (space * 166) : Nat) : Rat) / 1000

/-! ## Classes -/

/-- The class of a weight on the axis `wght`, and that of a width on `wdth`, which has nine of them (`os2#usweightclass`,
`os2#uswidthclass`): each width stands for a percentage, and a value is of the class whose percentage is nearest. -/
def weightOf (wght : Rat) : Nat := (max 1 (min 1000 wght) + 1 / 2).floor.toNat
def widthOf (wdth : Rat) : Nat := Rules.ofFvar.widthClassOf (wdth * 0x10000).floor

/-- The class and the subclass of a family (`os2#sfamilyclass`, `ibmfc#`): the high byte and the low one. A number that is reserved says
nothing of what the family is like. -/
def familyClass (sFamilyClass : Int) : Nat × Nat := let n := (sFamilyClass % 0x10000).toNat; (n / 0x100, n % 0x100)

/-- The subclasses that each class of `ibmfc` has. All others are reserved, and so are the classes 6, 11, 13 and 14. -/
def subclasses : List (Nat × List Nat) := [
  (0, [0]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15]), (2, [0, 1, 2, 15]), (3, [0, 1, 2, 15]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 15]),
  (5, [0, 1, 2, 3, 4, 5, 15]), (7, [0, 1, 15]), (8, [0, 1, 2, 3, 4, 5, 6, 9, 10, 15]), (9, [0, 1, 2, 3, 4, 15]),
  (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15]), (12, [0, 3, 6, 7, 15])]
def isReservedClass (sFamilyClass : Int) : Bool :=
  let (class_, subclass) := familyClass sFamilyClass
  !(subclasses.any fun (c, all) => c = class_ && all.contains subclass)

/-- How alike two families are, for a font that takes the place of a missing one (`ibmfc#:1,2`): 2 for the same subclass, 1 for the same class,
and nothing for others and for reserved numbers. -/
def likeness (a b : Int) : Nat :=
  if isReservedClass a || isReservedClass b || (familyClass a).1 = 0 then 0
  else if familyClass a = familyClass b then 2 else if (familyClass a).1 = (familyClass b).1 then 1 else 0

/-- The Unicode ranges that a font says it is for: the numbers of the bits of the four fields (`os2#ulunicoderange`), and the code pages by
those of the two others (`os2#ulcodepagerange`). -/
def bitsOf (fields : List Nat) : List Nat := fields.zipIdx.flatMap fun (field, k) => ((List.range 32).filter field.testBit).map (32 * k + ·)

/-! ## Documents (`os2#fstype`) -/

/-- What a font lets a document do with it, from the least to the most. -/
inductive Embedding where
  /-- Nothing without the word of its owner. -/
  | restricted
  /-- To be read and printed: the document cannot be changed, and the font is deleted when it is closed. -/
  | preview
  /-- To be changed, too; the font is deleted all the same (`os2#fstype:3`). -/
  | editable
  /-- To be installed for good. -/
  | installable
deriving DecidableEq, Repr, Inhabited

/-- What the first four bits say (`os2#fstype:4,5`). Of a font of versions 0 to 2 that has several of them the one that lets it do the most
counts (`os2#fstype:7,8`), and the same is done for later ones, which are not to have that. -/
def embedding (fsType : Nat) : Embedding :=
  if fsType.testBit 3 then .editable
  else if fsType.testBit 2 then .preview
  else if fsType.testBit 1 then .restricted
  else .installable

/-- Whether all of the font has to go into the document, and whether only its bitmaps can: bits 8 and 9, which versions 0 and 1 do not have
(`os2#fstype:6`). -/
def isWhole (version fsType : Nat) : Bool := version ≥ 2 && fsType.testBit 8
def isBitmapsOnly (version fsType : Nat) : Bool := version ≥ 2 && fsType.testBit 9

/-- Whether a font can be put into a document (`os2#fstype:1`). -/
def canBeEmbedded (version fsType : Nat) (hasBitmaps : Bool) : Bool :=
  embedding fsType ≠ .restricted && (!isBitmapsOnly version fsType || hasBitmaps)

/-! ## Sizes (`os2#usloweropticalpointsize`, `os2#usupperopticalpointsize`) -/

/-- Whether a font is for a size, in twentieths of a point: from the lower one on, and below the upper one, where 0xFFFF has no end. -/
def isForSize (lower upper size : Nat) : Bool := lower ≤ size && (upper = 0xFFFF || size < upper)

/-! ## `PCLT` -/

/-- The parts of `fontNumber` (`pclt#fontnumber`): whether the font was converted, its maker, and the number that the maker gave it. -/
def fontNumber (n : Nat) : Bool × Nat × Nat := (n.testBit 31, n / 2 ^ 24 % 2 ^ 7, n % 2 ^ 24)

/-- The parts of `style`: the structure, the width and the posture, and of `typeFamily`: the maker and the family. -/
def pcltStyle (n : Nat) : Nat × Nat × Nat := (n / 2 ^ 5 % 2 ^ 5, n / 2 ^ 2 % 2 ^ 3, n % 2 ^ 2)
def pcltFamily (n : Nat) : Nat × Nat := (n / 2 ^ 12, n % 2 ^ 12)

/-- A symbol set is a number and a letter (`pclt#symbolset`): the number by 32, and the place of the letter in the alphabet. -/
def symbolSet (n : Nat) : Nat × Option Char := (n / 32, if 1 ≤ n % 32 ∧ n % 32 ≤ 26 then some (Char.ofNat (64 + n % 32)) else none)

/-- A string of the table: up to its first zero, without the spaces at its end (`pclt#typeface`, `pclt#filename`). -/
def pcltString (bytes : List Int) : String :=
  String.ofList (((bytes.takeWhile (· ≠ 0)).map fun b => Char.ofNat (b % 0x100).toNat).reverse.dropWhile (· = ' ')).reverse

/-- Which characters a font has by the bits of `characterComplement` (`pclt#charactercomplement`): one that is 0 says that they are there. -/
def isThereInPclt (complement : List Int) (bit : Nat) : Bool :=
  let value := complement.foldl (fun n b => n * 0x100 + (b % 0x100).toNat) 0
  !value.testBit bit

end Metrics

/-- The lines of a font at an instance. -/
def Font.lineMetrics (f : Font) (instance_ : Array Int := #[]) : Read Metrics.LineMetrics := do
  let os2? ← f.os2?
  let hhea? ← if Rules.has f "hhea" then some <$> f.hhea else pure none
  let typo? := os2?.bind (·.typo?)
  Metrics.lines (hhea?.map fun h => (h.ascender, h.descender, h.lineGap)) (typo?.map fun t => (t.sTypoAscender, t.sTypoDescender, t.sTypoLineGap))
    (typo?.map fun t => (t.usWinAscent, t.usWinDescent)) (os2?.any fun t => Metrics.usesTypoMetrics t.base.version t.base.fsSelection)
    (← f.mvar?) instance_

/-! ## Rules -/

namespace Rules

private def typo? (f : Font) : Read (Option (Os2 × Os2Typo)) := return (← f.os2?).bind fun t => t.typo?.map (t, ·)
private def sizes? (f : Font) : Read (Option Os2OpticalSizes) := return (← f.os2?).bind (·.opticalSizes?)
private def subscripts? (f : Font) : Read (Option Os2Base) := os2? f

/-- What `OS/2` asks of a font. -/
def ofOs2 : List Rule := [
  needs "os2#:1" (has · "head") ["OS/2"],
  .about os2? "os2#os2-table-formats:1" (fun _ t => return t.version ≥ 4) .should,
  .about os2? "os2#fstype:4" (fun _ t => return [0, 2, 4, 8].contains (t.fsType % 16)) .should,
  .about subscripts? "os2#ysubscriptxsize:1" (fun _ t => return t.ySubscriptXSize > 0) .should,
  .about subscripts? "os2#ysubscriptysize:1" (fun _ t => return t.ySubscriptYSize > 0) .should,
  .about subscripts? "os2#ysuperscriptxsize:1" (fun _ t => return t.ySuperscriptXSize > 0) .should,
  .about subscripts? "os2#ysuperscriptysize:1" (fun _ t => return t.ySuperscriptYSize > 0) .should,
  .about subscripts? "os2#ystrikeoutsize:1" (fun _ t => return t.yStrikeoutSize > 0) .should,
  .about os2? "os2#ulunicoderange:2" fun _ t => return t.ulUnicodeRange4 / 2 ^ 27 = 0,
  .about os2? "os2#fsselection:1" fun _ t => return t.fsSelection / 2 ^ (if t.version ≥ 4 then 10 else 7) = 0,
  .about (fun f => do return (← os2? f).bind fun t => (f.head.toOption).map (t, ·)) "os2#fsselection:2" fun _ (t, h) => return t.fsSelection % 2 = h.macStyle / 2 % 2,
  .about (fun f => do return (← os2? f).bind fun t => (f.head.toOption).map (t, ·)) "os2#fsselection:3" fun _ (t, h) => return t.fsSelection / 32 % 2 = h.macStyle % 2,
  .about os2? "os2#fsselection:4" fun _ t => return !t.fsSelection.testBit SelectionBit.REGULAR || (!t.fsSelection.testBit SelectionBit.ITALIC && !t.fsSelection.testBit SelectionBit.BOLD),
  .about os2? "os2#fsselection:5" (fun _ t => return Metrics.usesTypoMetrics t.version t.fsSelection) .should,
  .about os2? "os2#fsselection:8" (fun f t => do
    let some n ← names? f | return true
    return !(t.version ≥ 4 && t.fsSelection.testBit SelectionBit.WWS) || (← list n.nameRecord).all fun r => ![21, 22].contains r.nameID) .should,
  .about os2? "os2#fsselection:13" fun _ t => return t.version ≥ 4 || t.fsSelection / 2 ^ 7 = 0,
  .about os2? "os2#fsselection:15" fun _ t => return t.version < 4 || t.fsSelection / 2 ^ 10 = 0,
  .about (fun f => if hasTrueType f then typo? f else return none) "os2#uswinascent:2" (fun f (_, t) => return (t.usWinAscent : Int) ≥ (← f.head).yMax) .should,
  .about (fun f => if hasTrueType f then typo? f else return none) "os2#uswindescent:2" (fun f (_, t) => return (t.usWinDescent : Int) ≥ -(← f.head).yMin) .should,
  .about (fun f => return (← f.os2?).bind (·.codePages?)) "os2#ulcodepagerange:3" fun _ t => do
    let reserved := List.range' 9 7 ++ List.range' 22 7 ++ List.range' 32 16
    return (Metrics.bitsOf [t.ulCodePageRange1, t.ulCodePageRange2]).all (!reserved.contains ·),
  .about sizes? "os2#usloweropticalpointsize:3" fun _ t => return t.usLowerOpticalPointSize < t.usUpperOpticalPointSize,
  .about sizes? "os2#usupperopticalpointsize:3" fun _ t => return t.usUpperOpticalPointSize > t.usLowerOpticalPointSize,
  .about (fun f => if isVariable f then typo? f else return none) "os2#os2-table-and-opentype-font-variations:1" (fun _ (t, _) =>
    return Metrics.usesTypoMetrics t.base.version t.base.fsSelection) .should,
  .about (fun f => if isVariable f && has f "hhea" then typo? f else return none) "os2#os2-table-and-opentype-font-variations:2" (fun f (_, t) => do
    let h ← f.hhea
    return (h.ascender, h.descender, h.lineGap) = (t.sTypoAscender, t.sTypoDescender, t.sTypoLineGap)) .should,
  .about (fun f => if hasTrueType f then os2? f else return none) "os2#xavgcharwidth:1" (fun f t => do
    let metrics ← f.horizontalMetrics
    let widths ← (List.range (← f.numGlyphs)).mapM fun glyph => return (← metrics.get glyph).advance
    return t.version < 3 || ((t.xAvgCharWidth : Rat) - Metrics.averageWidth widths).floor.natAbs ≤ 1) .should]

/-- The sizes for which the recommendations want records in `hdmx`. -/
def hdmxSizes : List Nat := [11, 12, 13, 15, 16, 17, 19, 21, 24, 27, 29, 32, 33, 37, 42, 46, 50, 54, 58, 67, 75, 83, 92, 100]

/-- Whether a font is one of symbols, by its mapping of characters. -/
def isSymbolFont (f : Font) : Read Bool := do
  let some h ← cmap? f | return false
  return (← list h.encodingRecords).any fun r => (r.platformID, r.encodingID) = (3, 0)

/-- What the recommendations ask of a font (`recom`). -/
def ofRecom : List Rule :=
  [.about (fun f => return some f.tables.toList) "recom#table-alignment:1" fun _ all => return all.all (·.offset % 4 = 0),
   .about trueType? "recom#glyph-0-the-notdef-glyph:2" (fun _ g => return (← g.get 0).isSome) .should,
   .about (fun f => return if has f "glyf" then some (has f "CFF " || has f "CFF2") else none) "recom#mixing-outline-formats:1" (fun _ both => return !both) .should,
   .about (fun f => if has f "hdmx" then head? f else return none) "recom#hdmx-table:1" (fun _ h => return h.flags.testBit 2 || h.flags.testBit 4) .should,
   .about (fun f => if hasTrueType f then head? f else return none) "recom#hdmx-table:2" (fun f h => return has f "hdmx" || !(h.flags.testBit 2 || h.flags.testBit 4)) .should,
   .about (fun f => f.table? (.of "hdmx")) "recom#hdmx-table:5" (fun f b => do
      let own := (← list (← Hints.HdmxHeader.read (← f.numGlyphs) b).records).map (·.pixelSize)
      return hdmxSizes.all own.contains) .should,
   .about (fun f => if has f "CFF " then some <$> f.hhea else return none) "recom#hmtx-table:1" fun f h => return h.numberOfHMetrics = (← f.numGlyphs),
   .about trueType? "recom#loca-table:1" (fun _ g => return !g.long || (← list g.offsets).all (· % 2 = 0)) .should,
   .about (fun f => if has f "LTSH" then head? f else return none) "recom#ltsh-table:1" (fun _ h => return h.flags.testBit 2 || h.flags.testBit 4) .should,
   .about (fun f => if has f "CFF " || has f "CFF2" then some <$> f.maxp else return none) "recom#maxp-table:1" fun _ (_, more) => return more.isNone,
   .about names? "recom#name-table:6" fun _ t => return isChain (fun a b => List.le [a.platformID, a.encodingID, a.languageID, a.nameID] [b.platformID, b.encodingID, b.languageID, b.nameID]) (← list t.nameRecord),
   .about names? "recom#name-table:5" (fun _ t => do
      let own := (← list t.nameRecord).filter (·.platformID = Platform.windows)
      return own.isEmpty || own.any (·.languageID = 0x0409)) .should,
   .about names? "recom#name-table:7" fun f t => do
      let some h ← cmap? f | return true
      let ids := (← list h.encodingRecords).map fun r => (r.platformID, r.encodingID)
      return (← list t.nameRecord).all fun r => r.platformID ≠ Platform.windows || ids.contains (r.platformID, r.encodingID) || r.encodingID = 1,
   .about (fun f => if isVariable f then names? f else return none) "recom#name-strings:5" fun _ t => do
      let own := (← list t.nameRecord).map (·.nameID)
      return own.contains 16 && own.contains 17,
   .about names? "recom#name-strings:7" fun _ t => do
      -- the name for PostScript: printable, without the ten characters that say something there
      let forbidden := "[](){}<>/%".toList.map Char.toNat
      (← list t.nameRecord).allM fun r => do
        if r.nameID ≠ 6 then return true
        let b ← r.stringOffset.bytes
        let bytes ← (List.range r.length).mapM b.u8
        let codes := if r.platformID = Platform.macintosh then bytes else (bytes.zipIdx.filter (·.2 % 2 = 1)).map (·.1)
        return codes.all fun c => 33 ≤ c && c ≤ 126 && !forbidden.contains c,
   .about (fun f => do if ← isSymbolFont f then os2? f else return none) "recom#panose-values:1" fun _ t => return (← list t.panose).head? = some 5,
   .about (fun f => do if ← isSymbolFont f then names? f else return none) "recom#non-standard-symbol-fonts:2" fun _ t => return (← list t.nameRecord).all fun r => r.platformID ≠ Platform.windows || r.encodingID = 0,
   .about (fun f => do if ← isSymbolFont f then os2? f else return none) "recom#non-standard-symbol-fonts:4" fun _ t => return (← list t.panose).head? = some 5,
   .about (fun f => do if ← isSymbolFont f then cmap? f else return none) "recom#non-standard-symbol-fonts:5" fun _ h => do
      (← list h.encodingRecords).allM fun r => return (r.platformID, r.encodingID) ≠ (3, 0) || (← (← r.subtableOffset.bytes).u16 0) = 4,
   needs "recom#opentype-cjk-font-guidelines:1" (fun f => has f "vhea" || has f "vmtx") ["vhea", "vmtx"],
   needs "recom#opentype-cjk-font-guidelines:2" (fun f => has f "vhea" && (has f "CFF " || has f "CFF2")) ["VORG"] .should,
   needs "recom#kern-table:6" (fun f => isVariable f && has f "kern") ["GPOS"] .should,
   needs "recom#embedded-bitmaps:2" (has · "EBDT") ["cmap", "head", "hhea", "hmtx", "maxp", "name", "OS/2", "post"],
   .about (fun f => if isVariable f then (return (← f.fvar?)) else return none) "recom#fvar-table:2" (fun _ t => return t.instanceCount = 0 || t.instanceSize = 4 * t.axisCount + 6) .should]

end Rules

end Fonts

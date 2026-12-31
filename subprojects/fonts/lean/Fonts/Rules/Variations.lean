import Fonts.Rules.Rule

/-!
# Rules for variable fonts

What `fvar`, `avar`, `STAT`, the tables of variations and the pages about axes ask of a font.
-/

namespace Fonts.Rules

private def variableWith (tag : String) (f : Font) : Bool := isVariable f && has f tag

/-- The values that a registered axis can have, in 1/65536: more than one number and less than another, or with these. -/
def ranges : List (String × Int × Int × String) := [
  ("ital", 0, 0x10000, "dvaraxistag_ital#axis-definition:1"), ("opsz", 1, 0x7FFFFFFF, "dvaraxistag_opsz#axis-definition:1"),
  ("slnt", -90 * 0x10000 + 1, 90 * 0x10000 - 1, "dvaraxistag_slnt#axis-definition:1"),
  ("wdth", 1, 0x7FFFFFFF, "dvaraxistag_wdth#axis-definition:1"), ("wght", 0x10000, 1000 * 0x10000, "dvaraxistag_wght#axis-definition:1")]

/-- The default of an axis of `fvar`. -/
def defaultOf (s : VariationSpace) (tag : String) : Option Int := (s.axes.toList.find? (·.axisTag = .of tag)).map (·.defaultValue)

def axisRanges : List Rule := ranges.map fun (tag, low, high, source) => .about fvar? source fun _ s =>
  return s.axes.toList.all fun a => a.axisTag ≠ .of tag || (low ≤ a.minValue && a.maxValue ≤ high)

/-- The instances of a font, each with whether it is the default. -/
def namedInstances (s : VariationSpace) : Read (List (InstanceRecord × List Int × Bool)) := do
  (← list s.instances).mapM fun r => do
    let own ← list r.coordinates.coordinates
    return (r, own, own = s.axes.toList.map (·.defaultValue))

/-- Whether a name of the font has one of some numbers, or the same strings as the name with one of them. -/
def sameName (f : Font) (id : Nat) (others : List Nat) : Read Bool := do
  if others.contains id then return true
  let some t ← names? f | return false
  let all ← list t.nameRecord
  let bytes (r : Name.NameRecord) : Read (List Nat) := do
    let b ← r.stringOffset.bytes
    (List.range r.length).mapM b.u8
  let own := all.filter (·.nameID = id)
  others.anyM fun other => do
    if own.isEmpty then return false
    own.allM fun r => match all.find? fun q => q.nameID = other && [q.platformID, q.encodingID, q.languageID] = [r.platformID, r.encodingID, r.languageID] with
      | some q => return (← bytes r) = (← bytes q)
      | none => return false

def ofFvar : List Rule := [
  .about fvar? "fvar#variationaxisrecord:1" fun _ s => return s.axes.toList.all fun a => isNarrowTag a.axisTag,
  -- a tag that nobody has registered is a foundry's
  .about fvar? "dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags:3" fun _ s => pure <| s.axes.toList.all fun a =>
      (Registry.axes.any fun (tag, _) => Tag.of tag = a.axisTag) || isPrivateTag a.axisTag,
  .about fvar? "fvar#variationaxisrecord:5" fun _ s => return s.axes.toList.all fun a => isOwnName a.axisNameID,
  .about fvar? "fvar#instancerecord:2" fun _ s => return (← namedInstances s).all fun (r, _, _) => [2, 17].contains r.subfamilyNameID || isOwnName r.subfamilyNameID,
  .about fvar? "fvar#instancerecord:3" (fun _ s => return (← namedInstances s).all fun (r, _, isDefault) => ![2, 17].contains r.subfamilyNameID || isDefault) .should,
  .about fvar? "fvar#instancerecord:4" fun _ s => return (← namedInstances s).all fun (r, _, _) => r.postScriptNameID.all fun id => [6, 0xFFFF].contains id || isOwnName id,
  .about fvar? "fvar#instancerecord:5" (fun _ s => return (← namedInstances s).all fun (r, _, isDefault) => r.postScriptNameID ≠ some 6 || isDefault) .should,
  .about fvar? "fvar#instancerecord:6" (fun _ s => do
    let own ← namedInstances s
    return isDistinct (own.map (·.2.1)) && isDistinct (own.map (·.1.subfamilyNameID)) &&
      isDistinct ((own.filterMap (·.1.postScriptNameID)).filter (· ≠ 0xFFFF))) .should,
  .about fvar? "fvar#instancerecord:9" (fun f s => do
    (← namedInstances s).allM fun (r, _, isDefault) => if isDefault then sameName f r.subfamilyNameID [2, 17] else return true) .should,
  .about fvar? "fvar#instancerecord:10" (fun f s => do
    (← namedInstances s).allM fun (r, _, isDefault) => match r.postScriptNameID with
      | some id => if isDefault then sameName f id [6] else return true
      | none => return true) .should,
  .about (α := Fvar) Font.fvar? "fvar#fvar-header:2" fun _ t => return t.axisCount > 0,
  .about (α := Fvar) Font.fvar? "fvar#instancerecord:1" fun _ t => return t.instanceSize = 4 * t.axisCount + 4 || t.instanceSize = 4 * t.axisCount + 6,
  -- the metrics of a font agree with the defaults of its axes
  .about (fun f => do if has f "OS/2" then fvar? f else return none) "dvaraxistag_wght#additional-information:1" fun f s => do
    let own ← f.os2?
    return own.all fun t => (defaultOf s "wght").all (· = (t.base.usWeightClass : Int) * 0x10000),
  .about (fun f => do if has f "OS/2" then fvar? f else return none) "dvaraxistag_wdth#additional-information:1" fun f s => do
    let own ← f.os2?
    return own.all fun t => (defaultOf s "wdth").all fun width => widthClassOf width = t.base.usWidthClass,
  .about (fun f => do if has f "post" then fvar? f else return none) "dvaraxistag_slnt#additional-information:3" fun f s => do
    let own ← f.known? (.of "post") Post.PostHeader.read
    return own.all fun (_, t) => (defaultOf s "slnt").all (· = t.italicAngle)]
where
  /-- The width class with the percentage that is nearest to a value (`os2#uswidthclass`). -/
  widthClassOf (width : Int) : Nat :=
    let classes : List (Nat × Int) := [(1, 500), (2, 625), (3, 750), (4, 875), (5, 1000), (6, 1125), (7, 1250), (8, 1500), (9, 2000)]
    let far (percent : Int) : Nat := (10 * width - percent * 0x10000).natAbs
    match classes with
    | first :: rest => (rest.foldl (fun best now => if far now.2 < far best.2 then now else best) first).1
    | [] => 5

def ofAvar : List Rule :=
  let maps? (f : Font) : Read (Option (List (List AxisValueMap))) := do
    (← f.avar?).mapM fun t => t.axisSegmentMaps.toList.mapM fun m => list m.axisValueMaps
  [.about maps? "avar#table-formats:3" fun _ all => pure <| all.all fun maps =>
      maps.isEmpty || [(-0x4000, -0x4000), (0, 0), (0x4000, 0x4000)].all fun (a, b) => maps.any fun m => m.fromCoordinate = a && m.toCoordinate = b,
   .about maps? "avar#table-formats:5" fun _ all => return all.all fun maps => isChain (fun a b => a.fromCoordinate < b.fromCoordinate) maps,
   .about maps? "avar#table-formats:6" fun _ all => return all.all fun maps => isChain (fun a b => a.toCoordinate ≤ b.toCoordinate) maps]

/-! ## `STAT` -/

/-- An axis value table as the values that it is for: an axis with its value, and the range of format 2. -/
structure AxisLabel where
  format : Nat
  values : List (Nat × Int)
  range? : Option (Int × Int) := none
  flags : Nat
  name : Nat
deriving Repr, DecidableEq, Inhabited

def axes (h : Stat.Header) : Read (List Stat.AxisRecord) := do
  match ← h.designAxesOffset.get? with
  | some t => list t.designAxes
  | none => return []

/-- The labels of a font. A table whose format is not known is passed over (`stat#axis-value-tables`). -/
def labels (h : Stat.Header) : Read (List AxisLabel) := do
  let some t ← h.offsetToAxisValueOffsets.get? | return []
  (← list t.axisValueOffsets).filterMapM fun l => do
    let table ← match l.get with
      | .error (.version _) => return none
      | r => r
    some <$> match table with
    | .format1 v => return { format := 1, values := [(v.axisIndex, v.value)], flags := v.flags, name := v.valueNameID }
    | .format2 v => return { format := 2, values := [(v.axisIndex, v.nominalValue)], range? := some (v.rangeMinValue, v.rangeMaxValue)
                             flags := v.flags, name := v.valueNameID }
    | .format3 v => return { format := 3, values := [(v.axisIndex, v.value)], flags := v.flags, name := v.valueNameID }
    | .format4 v => return { format := 4, values := (← list v.axisValues).map fun a => (a.axisIndex, a.value), flags := v.flags, name := v.valueNameID }

private def pairs {α : Type} (l : List α) : List (α × α) := l.zipIdx.flatMap fun (a, k) => (l.drop (k + 1)).map (a, ·)

def ofStat : List Rule :=
  let labels? (f : Font) : Read (Option (List AxisLabel)) := do (← stat? f).mapM labels
  let axes? (f : Font) : Read (Option (List Stat.AxisRecord)) := do (← stat? f).mapM axes
  let both? (f : Font) : Read (Option (List Stat.AxisRecord × VariationSpace)) := do
    let some own ← axes? f | return none
    return (← fvar? f).map (own, ·)
  let same (a b : Nat) (x y : AxisLabel) : Bool := (x.format = a && y.format = b) || (x.format = b && y.format = a)
  let axis (x : AxisLabel) : Option Nat := x.values.head?.map (·.1)
  let value (x : AxisLabel) : Option Int := x.values.head?.map (·.2)
  let inside (v : Int) (r : Int × Int) : Bool := r.1 < v && v < r.2
  let overlap (a b : Int × Int) : Bool := max a.1 b.1 < min a.2 b.2
  [needs "stat#introduction:1" isVariable ["STAT"],
   .about axes? "stat#axis-records:1" fun _ own => return own.all (isNarrowTag ·.axisTag),
   .about axes? "stat#axis-records:2" (fun _ own => return isDistinct (own.map (·.axisTag))) .should,
   .about axes? "stat#axis-records:3" fun _ own => return own.all fun a => a.axisNameID < 26 || isOwnName a.axisNameID,
   .about both? "stat#axis-records:4" fun _ (own, s) => return s.axes.toList.all fun a => own.any fun r => r.axisTag = a.axisTag && r.axisNameID = a.axisNameID,
   .about both? "fvar#:3" fun f (own, s) => do
    -- the place of each named instance on each axis has a label
    let some h ← stat? f | return true
    let all ← labels h
    let hasLabel (axis : VariationAxisRecord) (value : Int) : Bool := match own.findIdx? (·.axisTag = axis.axisTag) with
      | some k => all.any fun x => match x.range? with
        | some (low, high) => x.values.any (·.1 = k) && low ≤ value && value ≤ high
        | none => x.values.contains (k, value)
      | none => false
    return (← namedInstances s).all fun (_, place, _) => (s.axes.toList.zip place).all fun (axis, value) => hasLabel axis value,
   .about labels? "stat#axis-value-tables:9" fun _ own => return own.all fun x => x.name < 26 || isOwnName x.name,
   .about labels? "stat#axis-value-tables:11" (fun _ own => return (pairs own).all fun (x, y) => x.values ≠ y.values || x.format ≠ y.format) .should,
   .about labels? "stat#axis-value-tables:12" (fun _ own => return (pairs own).all fun (x, y) => !same 1 3 x y || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-tables:13" (fun _ own => pure <| (pairs own).all fun (x, y) => !same 1 2 x y || axis x ≠ axis y ||
      (match x.range?, y.range? with
       | some r, none => (value y).all (!inside · r)
       | none, some r => (value x).all (!inside · r)
       | _, _ => true)) .should,
   .about labels? "stat#axis-value-tables:14" (fun _ own => return (pairs own).all fun (x, y) => !same 1 2 x y || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-tables:15" fun _ own => return (pairs own).all fun (x, y) => !same 2 3 x y || x.values ≠ y.values || (x.flags = y.flags && x.name = y.name),
   .about labels? "stat#axis-value-tables:16" (fun _ own => return own.all fun x => x.format ≠ 4 || x.values.length > 1 || own.all fun y => y.format = 4 || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-table-format-2:1" (fun _ own => pure <| (pairs own).all fun (x, y) => match x.range?, y.range? with
      | some a, some b => axis x ≠ axis y || !overlap a b
      | _, _ => true) .should,
   .about labels? "stat#axis-value-table-format-2:2" (fun _ own => pure <| (pairs own).all fun (x, y) => match x.range?, y.range? with
      | some a, some b => axis x ≠ axis y || !(a.2 = b.1 && value x = some a.2 && value y = some a.2 || b.2 = a.1 && value x = some b.2 && value y = some b.2)
      | _, _ => true) .should,
   .about labels? "stat#axis-value-table-format-4:1" (fun _ own => return own.all fun x => x.format ≠ 4 || x.values.length > 1) .should,
   .about labels? "stat#axis-value-table-format-4:2" fun _ own => return own.all fun x => isDistinct (x.values.map (·.1)),
   .about (fun f => if isVariable f then return none else labels? f) "stat#flags:6" (fun _ (own : List AxisLabel) => pure <| (pairs own).all fun (x, y) =>
      x.format = 4 || y.format = 4 || (axis x ≠ axis y) || (x.flags % 2 = 1) || (y.flags % 2 = 1)) .should]

/-! ## The tables of variations -/

/-- The item variation stores of a font: those of `HVAR`, `VVAR` and `MVAR`. -/
def stores (f : Font) : Read (List ItemVariations) := do
  return (← f.hvar?).toList.map (·.store) ++ (← f.vvar?).toList.map (·.store) ++ (← f.mvar?).toList.map (·.store)

def stores? (f : Font) : Read (Option (List ItemVariations)) := do
  if isVariable f then return some (← stores f) else return none

def regions (f : Font) : Read (List RegionAxisCoordinates) := do
  (← stores f).flatMapM fun v => do (← list v.regions.variationRegions).flatMapM fun r => list r.regionAxes

def regions? (f : Font) : Read (Option (List RegionAxisCoordinates)) := do
  if isVariable f then return some (← regions f) else return none

def ofStores : List Rule := [
  .about regions? "otvarcommonformats#variation-regions:2" fun _ all => pure <| all.all fun r =>
    -0x4000 ≤ r.startCoord && r.startCoord ≤ r.peakCoord && r.peakCoord ≤ r.endCoord && r.endCoord ≤ 0x4000,
  .about regions? "otvarcommonformats#variation-regions:3" fun _ all => pure <| all.all fun r =>
    r.peakCoord = 0 || (r.startCoord ≥ 0 && r.endCoord ≥ 0) || (r.startCoord ≤ 0 && r.endCoord ≤ 0),
  .about regions? "otvarcommonformats#variation-regions:7" (fun _ all => pure <| all.all fun r =>
    r.peakCoord ≠ 0 || (r.startCoord = 0 && r.endCoord = 0) || (r.startCoord = -0x4000 && r.endCoord = 0x4000)) .should,
  .about stores? "otvarcommonformats#variation-regions:1" fun _ all => return all.all (·.regions.regionCount < 0x8000),
  .about stores?
    "otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables:1" (fun _ all =>
      return all.all fun v => v.data.toList.all fun d => d.all (·.wordDeltaCount < 0x8000)) .should,
  .about stores?
    "otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables:2" fun _ all =>
      return all.all fun v => v.data.toList.all fun d => d.all fun d => d.wordDeltaCount % 0x8000 ≤ d.regionIndexCount,
  .about (fun f => if has f "gasp" then f.mvar? else return none) "mvar#value-tags:4" fun f v => do
    let some (_, h) ← f.known? (.of "gasp") Hints.GaspHeader.read | return true
    return (v.records.toList.filter fun r => (codes r.valueTag).take 3 = [0x67, 0x73, 0x70]).length < max 1 h.numRanges,
  .about (α := ValueVariations) Font.mvar? "mvar#table-formats:2" fun _ v => return isChain (fun a b => a.valueTag.code < b.valueTag.code) v.records.toList,
  .about (α := ValueVariations) Font.mvar? "mvar#value-tags:1" (fun _ v => pure <| v.records.toList.all fun r =>
      isPrivateTag r.valueTag || (Registry.metrics.any fun (tag, _, _) => Tag.of tag = r.valueTag)) .should,
  .about (α := ValueVariations) Font.mvar? "mvar#value-tags:2" fun _ v => pure <| v.records.toList.all fun r =>
      (Registry.metrics.any fun (tag, _, _) => Tag.of tag = r.valueTag) || isPrivateTag r.valueTag]

/-- Which tables go together in a variable font. -/
def together : List Rule := [
  needs "fvar#:1" isVariable ["fvar", "STAT"], needs "mvar#:1" (has · "MVAR") ["fvar"],
  needs "cvar#:1" (has · "cvar") ["fvar", "cvt ", "glyf"],
  needs "hvar#related-and-co-requisite-tables:1" (has · "HVAR") ["fvar", "hmtx"],
  needs "hvar#related-and-co-requisite-tables:2" (variableWith "CFF2") ["HVAR"] .should,
  needs "hvar#:2" (variableWith "glyf") ["HVAR"] .should,
  needs "vvar#related-and-co-requisite-tables:1" (has · "VVAR") ["fvar", "vmtx"],
  needs "vvar#related-and-co-requisite-tables:2" (fun f => variableWith "CFF2" f && has f "vmtx") ["VVAR"] .should,
  needs "vvar#:2" (fun f => variableWith "glyf" f && has f "vmtx") ["VVAR"] .should,
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements:4" isVariable ["fvar", "STAT"],
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements:3" (fun f => isVariable f && has f "kern") ["GPOS"] .should,
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements:12" (variableWith "CFF2") ["hmtx", "HVAR"],
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements:13" (fun f => variableWith "CFF2" f && has f "vhea") ["vmtx", "VVAR"]]

/-- All of them. -/
def variations : List Rule := axisRanges ++ ofFvar ++ ofAvar ++ ofStat ++ ofStores ++ together

end Fonts.Rules

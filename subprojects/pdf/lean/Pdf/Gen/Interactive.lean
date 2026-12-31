import Pdf.Table

namespace Pdf.Gen

/-- Table 147. -/
def ViewerPreferences.HideToolbar : Entry where
  key := .name "HideToolbar"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x0d9ab63c]

/-- Table 147. -/
def ViewerPreferences.HideMenubar : Entry where
  key := .name "HideMenubar"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x771d782e]

/-- Table 147. -/
def ViewerPreferences.HideWindowUI : Entry where
  key := .name "HideWindowUI"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x3ddf907a, 0x08fe9007]

/-- Table 147. -/
def ViewerPreferences.FitWindow : Entry where
  key := .name "FitWindow"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xf148d06b]

/-- Table 147. -/
def ViewerPreferences.CenterWindow : Entry where
  key := .name "CenterWindow"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x69a14afe]

/-- Table 147. -/
def ViewerPreferences.DisplayDocTitle : Entry where
  key := .name "DisplayDocTitle"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 4⟩]
  default := some (.value (.boolean false))
  refers := [.clause "14.3.2"]
  prose := [0x33f7e143, 0x7c9d4389]

/-- Table 147. -/
def ViewerPreferences.NonFullScreenPageMode : Entry where
  key := .name "NonFullScreenPageMode"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "UseNone") }, { object := (.name "UseOutlines") }, { object := (.name "UseThumbs") },
    { object := (.name "UseOC") }, { object := (.name "UseAttachments"), since := some ⟨2, 0⟩ }]
  default := some (.value (.name "UseNone"))
  refers := [.clause "7.7.2"]
  prose := [0x72f7c0b4, 0x66b4ca2e, 0x77ba9d3d, 0xc19e469a, 0x93b08341, 0x3c5a796a, 0x041ad955]

/-- Table 147. -/
def ViewerPreferences.Direction : Entry where
  key := .name "Direction"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 3⟩]
  values := [{ object := (.name "L2R") }, { object := (.name "R2L") }]
  default := some (.value (.name "L2R"))
  prose := [0x9c4704fb, 0x7484d4e7, 0xff339fe1, 0x89069264]

/-- Table 147. -/
def ViewerPreferences.ViewArea : Entry where
  key := .name "ViewArea"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩, .deprecated ⟨2, 0⟩]
  default := some (.value (.name "CropBox"))
  refers := [.table "31", .clause "14.11.2"]
  prose := [0x8d0fcda8, 0xc4ee8b52, 0xf917fe58, 0xb7d3e709, 0x48ea7202]

/-- Table 147. -/
def ViewerPreferences.ViewClip : Entry where
  key := .name "ViewClip"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩, .deprecated ⟨2, 0⟩]
  default := some (.value (.name "CropBox"))
  refers := [.table "31", .clause "14.11.2"]
  prose := [0x826b33a6, 0xc4ee8b52, 0xf917fe58, 0xb7d3e709, 0x48ea7202]

/-- Table 147. -/
def ViewerPreferences.PrintArea : Entry where
  key := .name "PrintArea"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩, .deprecated ⟨2, 0⟩]
  default := some (.value (.name "CropBox"))
  refers := [.table "31", .clause "14.11.2"]
  prose := [0x50b8ed3e, 0xc4ee8b52, 0xf917fe58, 0xb7d3e709, 0x48ea7202]

/-- Table 147. -/
def ViewerPreferences.PrintClip : Entry where
  key := .name "PrintClip"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩, .deprecated ⟨2, 0⟩]
  default := some (.value (.name "CropBox"))
  refers := [.table "31", .clause "14.11.2"]
  prose := [0x4fc1e4ce, 0xc4ee8b52, 0xf917fe58, 0xb7d3e709, 0x48ea7202]

/-- Table 147. -/
def ViewerPreferences.PrintScaling : Entry where
  key := .name "PrintScaling"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "None") }, { object := (.name "AppDefault") }]
  isClosed := true
  default := some (.value (.name "AppDefault"))
  prose := [0x17b1defa, 0x4ed1981a, 0xd99c4718, 0x8e7215e3]

/-- Table 147. -/
def ViewerPreferences.Duplex : Entry where
  key := .name "Duplex"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 7⟩]
  values := [{ object := (.name "Simplex") }, { object := (.name "DuplexFlipShortEdge") }, { object := (.name "DuplexFlipLongEdge") }]
  isClosed := true
  default := some (.viewers)
  prose := [0x89c8d973, 0xfb76f176, 0xed582413, 0xca19cbf1]

/-- Table 147. -/
def ViewerPreferences.PickTrayByPDFSize : Entry where
  key := .name "PickTrayByPDFSize"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.viewers)
  prose := [0xa8408051, 0xab167d27, 0x2df02f6e, 0xa1833616]

/-- Table 147. -/
def ViewerPreferences.PrintPageRange : Entry where
  key := .name "PrintPageRange"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.viewers)
  prose := [0xd707801a, 0xf3613eae, 0xc7db5fb5]

/-- Table 147. -/
def ViewerPreferences.NumCopies : Entry where
  key := .name "NumCopies"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.viewers)
  prose := [0xc3b94ee7, 0x7df5281c]

/-- Table 147. -/
def ViewerPreferences.Enforce : Entry where
  key := .name "Enforce"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .name }
  refers := [.table "148"]
  prose := [0xb12e1046, 0x7365428c]

/-- Table 147. -/
def ViewerPreferences : Table where
  number := "147"
  clause := "12.2"
  entries := [ViewerPreferences.HideToolbar, ViewerPreferences.HideMenubar, ViewerPreferences.HideWindowUI, ViewerPreferences.FitWindow,
    ViewerPreferences.CenterWindow, ViewerPreferences.DisplayDocTitle, ViewerPreferences.NonFullScreenPageMode, ViewerPreferences.Direction,
    ViewerPreferences.ViewArea, ViewerPreferences.ViewClip, ViewerPreferences.PrintArea, ViewerPreferences.PrintClip,
    ViewerPreferences.PrintScaling, ViewerPreferences.Duplex, ViewerPreferences.PickTrayByPDFSize, ViewerPreferences.PrintPageRange,
    ViewerPreferences.NumCopies, ViewerPreferences.Enforce]

/-- Table 150. -/
def Outline.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Outlines") }]
  isClosed := true

/-- Table 150. -/
def Outline.First : Entry where
  key := .name "First"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .outlineHasItems), .indirect]
  prose := [0xc437986b]

/-- Table 150. -/
def Outline.Last : Entry where
  key := .name "Last"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .outlineHasItems), .indirect]
  prose := [0x2ac42032]

/-- Table 150. -/
def Outline.Count : Entry where
  key := .name "Count"
  kinds := [.integer]
  needs := [.requiredIf (.fact .outlineHasOpenItems)]
  prose := [0x1a5a4843, 0x43c3f2e6, 0x1cd84d24]

/-- Table 150. -/
def Outline : Table where
  number := "150"
  clause := "12.3.3"
  entries := [Outline.Type, Outline.First, Outline.Last, Outline.Count]

/-- Table 151. -/
def OutlineItem.Title : Entry where
  key := .name "Title"
  kinds := [.textString]
  needs := [.required]
  prose := [0x00739df3]

/-- Table 151. -/
def OutlineItem.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0xb5d78b68, 0xc4e31a54]

/-- Table 151. -/
def OutlineItem.Prev : Entry where
  key := .name "Prev"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.fact .isFirst)), .absentIf (.fact .isFirst), .indirect]
  prose := [0x8dde1bed]

/-- Table 151. -/
def OutlineItem.Next : Entry where
  key := .name "Next"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.fact .isLast)), .absentIf (.fact .isLast), .indirect]
  prose := [0x7477fab3]

/-- Table 151. -/
def OutlineItem.First : Entry where
  key := .name "First"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .hasDescendants), .indirect]
  prose := [0x955964a8]

/-- Table 151. -/
def OutlineItem.Last : Entry where
  key := .name "Last"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .hasDescendants), .indirect]
  prose := [0x4957e37e]

/-- Table 151. -/
def OutlineItem.Count : Entry where
  key := .name "Count"
  kinds := [.integer]
  needs := [.requiredIf (.fact .hasDescendants)]
  prose := [0xc4e87a36, 0xb765f3c9, 0xf9cf4696, 0xae06f042, 0xd9e852af, 0xac2587c1, 0x10593234, 0x0f5846a6, 0xc5bf3ce4, 0x0ced02f2]

/-- Table 151. -/
def OutlineItem.Dest : Entry where
  key := .name "Dest"
  kinds := [.name, .byteString, .array]
  needs := [.optional, .absentIf (.has "A")]
  refers := [.clause "12.3.2"]
  prose := [0x73628b18]

/-- Table 151. -/
def OutlineItem.A : Entry where
  key := .name "A"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩, .absentIf (.has "Dest")]
  refers := [.clause "12.6"]
  prose := [0xcf939cce]

/-- Table 151. -/
def OutlineItem.SE : Entry where
  key := .name "SE"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩, .indirect]
  refers := [.clause "14.7.2"]
  prose := [0xafb464fb]

/-- Table 151. -/
def OutlineItem.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.real 0.0), (.real 0.0), (.real 0.0)]))
  prose := [0x23a21d6a]

/-- Table 151. -/
def OutlineItem.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 4⟩]
  default := some (.value (.integer 0))
  refers := [.table "152"]
  prose := [0x8de55535]

/-- Table 151. -/
def OutlineItem : Table where
  number := "151"
  clause := "12.3.3"
  entries := [OutlineItem.Title, OutlineItem.Parent, OutlineItem.Prev, OutlineItem.Next, OutlineItem.First, OutlineItem.Last,
    OutlineItem.Count, OutlineItem.Dest, OutlineItem.A, OutlineItem.SE, OutlineItem.C, OutlineItem.F]

/-- Table 153. -/
def Collection.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Collection") }]
  isClosed := true

/-- Table 153. -/
def Collection.Schema : Entry where
  key := .name "Schema"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "154"]
  prose := [0xb2ced12d, 0x5fa01efd]

/-- Table 153. -/
def Collection.D : Entry where
  key := .name "D"
  kinds := [.byteString]
  needs := [.optional]
  refers := [.clause "7.6.7"]
  prose := [0xfde49599, 0x2d31f07a, 0x41785145, 0x246a9a46]

/-- Table 153. -/
def Collection.View : Entry where
  key := .name "View"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "D") }, { object := (.name "T") }, { object := (.name "H") }, { object := (.name "C") }]
  isClosed := true
  default := some (.value (.name "D"))
  refers := [.clause "7.6.7"]
  prose := [0x3cfa58fd, 0x866bd330, 0x2f38977e, 0x1524190e, 0xa26afa6e, 0x746384d1, 0xef9d7c55, 0xd6502ad9, 0x81682872, 0x2b50624e]

/-- Table 153. -/
def Collection.Navigator : Entry where
  key := .name "Navigator"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "View" [(.name "C")]), .since ⟨2, 0⟩, .indirect]
  refers := [.table "160"]
  prose := [0x7812400e, 0x15b31397]

/-- Table 153. -/
def Collection.Colors : Entry where
  key := .name "Colors"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "157"]
  prose := [0x81c17e30, 0xa3eb115c]

/-- Table 153. -/
def Collection.Sort : Entry where
  key := .name "Sort"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "156"]
  prose := [0xbf76c7c7]

/-- Table 153. -/
def Collection.Folders : Entry where
  key := .name "Folders"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .collectionHasFolders), .since ⟨2, 0⟩, .indirect]
  refers := [.table "159"]
  prose := [0xf165159f, 0x48369b91]

/-- Table 153. -/
def Collection.Split : Entry where
  key := .name "Split"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "158"]
  prose := [0x7459e415, 0x919aba0c, 0xfe9256fe, 0x0c446c31, 0x55aaf2f3]

/-- Table 153. -/
def Collection : Table where
  number := "153"
  clause := "12.3.5.1"
  entries := [Collection.Type, Collection.Schema, Collection.D, Collection.View, Collection.Navigator, Collection.Colors, Collection.Sort,
    Collection.Folders, Collection.Split]

/-- Table 154. -/
def CollectionSchema.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CollectionSchema") }]
  isClosed := true

/-- Table 154. -/
def CollectionSchema.others : Entry where
  key := .every .others
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "43"]
  prose := [0x7c79d372, 0x716cea16, 0x2c3696a1]

/-- Table 154. -/
def CollectionSchema : Table where
  number := "154"
  clause := "12.3.5.1"
  entries := [CollectionSchema.Type, CollectionSchema.others]

/-- Table 155. -/
def CollectionField.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CollectionField") }]
  isClosed := true

/-- Table 155. -/
def CollectionField.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "S") }, { object := (.name "D") }, { object := (.name "N") }, { object := (.name "F") },
    { object := (.name "Desc") }, { object := (.name "ModDate") }, { object := (.name "CreationDate") }, { object := (.name "Size") },
    { object := (.name "CompressedSize"), since := some ⟨2, 0⟩ }]
  refers := [.clause "7.9.4", .table "43", .table "45", .clause "7.11.4"]
  prose := [0xef91b2c6, 0x155bf41b, 0x30f0d05b, 0x386576d2, 0x1faba0d7, 0xbe8eebc5, 0x35294633, 0xf4f0bdbe, 0xc7576044, 0x7cd67b87,
    0xdff03a1a, 0x9f66b50e, 0xf82d1a34, 0x364c396e, 0x67c549c2, 0xa5e8dfaa]

/-- Table 155. -/
def CollectionField.N : Entry where
  key := .name "N"
  kinds := [.textString]
  needs := [.required]
  prose := [0xb88134b1]

/-- Table 155. -/
def CollectionField.O : Entry where
  key := .name "O"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x94446f39, 0xd22340e9]

/-- Table 155. -/
def CollectionField.V : Entry where
  key := .name "V"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x3907e4c0]

/-- Table 155. -/
def CollectionField.E : Entry where
  key := .name "E"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x73db02ed]

/-- Table 155. -/
def CollectionField : Table where
  number := "155"
  clause := "12.3.5.1"
  entries := [CollectionField.Type, CollectionField.Subtype, CollectionField.N, CollectionField.O, CollectionField.V, CollectionField.E]

/-- Table 156. -/
def CollectionSort.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CollectionSort") }]
  isClosed := true

/-- Table 156. -/
def CollectionSort.S : Entry where
  key := .name "S"
  kinds := [.name, .array]
  needs := [.required]
  prose := [0x4dc8c4a3, 0xcb005a47, 0x7e0fbb43, 0x7c560ae3, 0xed931752]

/-- Table 156. -/
def CollectionSort.A : Entry where
  key := .name "A"
  kinds := [.boolean, .array]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x5e714693, 0x6772389d, 0xd084ad8d, 0xa58798c9]

/-- Table 156. -/
def CollectionSort : Table where
  number := "156"
  clause := "12.3.5.1"
  entries := [CollectionSort.Type, CollectionSort.S, CollectionSort.A]

/-- Table 157. -/
def CollectionColors.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "CollectionColors") }]
  isClosed := true

/-- Table 157. -/
def CollectionColors.Background : Entry where
  key := .name "Background"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0x664e660e]

/-- Table 157. -/
def CollectionColors.CardBackground : Entry where
  key := .name "CardBackground"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0xdfc0c12f]

/-- Table 157. -/
def CollectionColors.CardBorder : Entry where
  key := .name "CardBorder"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0x3cd7ff0e]

/-- Table 157. -/
def CollectionColors.PrimaryText : Entry where
  key := .name "PrimaryText"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0x6ff4dd42]

/-- Table 157. -/
def CollectionColors.SecondaryText : Entry where
  key := .name "SecondaryText"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0x91699ee5]

/-- Table 157. -/
def CollectionColors : Table where
  number := "157"
  clause := "12.3.5.1"
  entries := [CollectionColors.Type, CollectionColors.Background, CollectionColors.CardBackground, CollectionColors.CardBorder,
    CollectionColors.PrimaryText, CollectionColors.SecondaryText]

/-- Table 158. -/
def CollectionSplit.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "CollectionSplit") }]
  isClosed := true

/-- Table 158. -/
def CollectionSplit.Direction : Entry where
  key := .name "Direction"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "H") }, { object := (.name "V") }, { object := (.name "N") }]
  isClosed := true
  prose := [0x90eebf4c, 0xc78fa678, 0xdb10c74c, 0x263111f5, 0xf719cb1e]

/-- Table 158. -/
def CollectionSplit.Position : Entry where
  key := .name "Position"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xd0a91e4d, 0x5a99a467, 0xebbadf19]

/-- Table 158. -/
def CollectionSplit : Table where
  number := "158"
  clause := "12.3.5.1"
  entries := [CollectionSplit.Type, CollectionSplit.Direction, CollectionSplit.Position]

/-- Table 159. -/
def Folder.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Folder") }]
  isClosed := true

/-- Table 159. -/
def Folder.ID : Entry where
  key := .name "ID"
  kinds := [.integer]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0xba7db4d2, 0x0198dc37, 0x7059e7ed, 0xb3bb17b5]

/-- Table 159. -/
def Folder.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x41b5eba2, 0xdd1f8320]

/-- Table 159. -/
def Folder.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.fact .isRoot)), .since ⟨2, 0⟩, .indirect]
  prose := [0xc252ed61, 0x306e3c24]

/-- Table 159. -/
def Folder.Child : Entry where
  key := .name "Child"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .hasDescendants), .since ⟨2, 0⟩, .indirect]
  prose := [0xe697eba1]

/-- Table 159. -/
def Folder.Next : Entry where
  key := .name "Next"
  kinds := [.dictionary]
  needs := [.requiredIf (.not (.fact .isLast)), .since ⟨2, 0⟩, .indirect]
  refers := [.table "153"]
  prose := [0x7046d423, 0x6c3d2256]

/-- Table 159. -/
def Folder.CI : Entry where
  key := .name "CI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.3.5", .table "46"]
  prose := [0x0d3afaaf, 0x124cd15f, 0x766bda9d]

/-- Table 159. -/
def Folder.Desc : Entry where
  key := .name "Desc"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xe717a47a]

/-- Table 159. -/
def Folder.CreationDate : Entry where
  key := .name "CreationDate"
  kinds := [.date]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x64808c99]

/-- Table 159. -/
def Folder.ModDate : Entry where
  key := .name "ModDate"
  kinds := [.date]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x5ed28169]

/-- Table 159. -/
def Folder.Thumb : Entry where
  key := .name "Thumb"
  kinds := [.stream]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.3.4"]
  prose := [0x99d992ba]

/-- Table 159. -/
def Folder.Free : Entry where
  key := .name "Free"
  kinds := [.array]
  needs := [.optional, .onlyIf (.fact .isRoot), .since ⟨2, 0⟩]
  prose := [0xae051680, 0x87547331, 0xef3eedbe, 0x59b32a7a]

/-- Table 159. -/
def Folder : Table where
  number := "159"
  clause := "12.3.5.2"
  entries := [Folder.Type, Folder.ID, Folder.Name, Folder.Parent, Folder.Child, Folder.Next, Folder.CI, Folder.Desc, Folder.CreationDate,
    Folder.ModDate, Folder.Thumb, Folder.Free]

/-- Table 160. -/
def Navigator.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Navigator") }]
  isClosed := true

/-- Table 160. -/
def Navigator.Layout : Entry where
  key := .name "Layout"
  kinds := [.name, (.arrayOf .name)]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "D") }, { object := (.name "T") }, { object := (.name "H") }, { object := (.name "FilmStrip") },
    { object := (.name "FreeForm") }, { object := (.name "Linear") }, { object := (.name "Tree") }]
  refers := [.table "153"]
  prose := [0xd11877dd, 0xfa460c40, 0xb95742f4, 0xbcf402b7, 0xc6f2ead4, 0x88ba2d66, 0x82060011, 0xbd0c5616, 0x96e6509f, 0x5136b5fa,
    0x51b06ad6]

/-- Table 160. -/
def Navigator : Table where
  number := "160"
  clause := "12.3.6"
  entries := [Navigator.Type, Navigator.Layout]

/-- Table 161. -/
def PageLabel.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "PageLabel") }]
  isClosed := true

/-- Table 161. -/
def PageLabel.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "D") }, { object := (.name "R") }, { object := (.name "r") }, { object := (.name "A") },
    { object := (.name "a") }]
  prose := [0xbd8c26ed, 0x8f1d813f, 0x898408a5, 0x4ef3a8e6, 0x510553c2, 0xb437512d, 0x24f72208]

/-- Table 161. -/
def PageLabel.P : Entry where
  key := .name "P"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x1d766984]

/-- Table 161. -/
def PageLabel.St : Entry where
  key := .name "St"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x2f2ad264, 0xd1b82888]

/-- Table 161. -/
def PageLabel : Table where
  number := "161"
  clause := "12.4.2"
  entries := [PageLabel.Type, PageLabel.S, PageLabel.P, PageLabel.St]

/-- Table 162. -/
def Thread.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Thread") }]
  isClosed := true

/-- Table 162. -/
def Thread.F : Entry where
  key := .name "F"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0x9d3467d8]

/-- Table 162. -/
def Thread.I : Entry where
  key := .name "I"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.3.3"]
  prose := [0x3dc1b641, 0xcae604c2]

/-- Table 162. -/
def Thread.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "14.3.2"]
  prose := [0x9162adef]

/-- Table 162. -/
def Thread : Table where
  number := "162"
  clause := "12.4.3"
  entries := [Thread.Type, Thread.F, Thread.I, Thread.Metadata]

/-- Table 163. -/
def Bead.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Bead") }]
  isClosed := true

/-- Table 163. -/
def Bead.T : Entry where
  key := .name "T"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .isFirst), .optionalIf (.not (.fact .isFirst)), .indirect]
  prose := [0xb1cb2b27, 0xf9ffd1ca, 0x49ae5ef0]

/-- Table 163. -/
def Bead.N : Entry where
  key := .name "N"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0x2194ed97, 0x7645603a]

/-- Table 163. -/
def Bead.V : Entry where
  key := .name "V"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0x8d6ed762, 0x6f24580b]

/-- Table 163. -/
def Bead.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0x5493bef3]

/-- Table 163. -/
def Bead.R : Entry where
  key := .name "R"
  kinds := [.rectangle]
  needs := [.required]
  prose := [0xa74b2a72]

/-- Table 163. -/
def Bead : Table where
  number := "163"
  clause := "12.4.3"
  entries := [Bead.Type, Bead.T, Bead.N, Bead.V, Bead.P, Bead.R]

/-- Table 164. -/
def Transition.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Trans") }]
  isClosed := true

/-- Table 164. -/
def Transition.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Split") }, { object := (.name "Blinds") }, { object := (.name "Box") }, { object := (.name "Wipe") },
    { object := (.name "Dissolve") }, { object := (.name "Glitter") }, { object := (.name "R") },
    { object := (.name "Fly"), since := some ⟨1, 5⟩ }, { object := (.name "Push"), since := some ⟨1, 5⟩ },
    { object := (.name "Cover"), since := some ⟨1, 5⟩ }, { object := (.name "Uncover"), since := some ⟨1, 5⟩ },
    { object := (.name "Fade"), since := some ⟨1, 5⟩ }]
  default := some (.value (.name "R"))
  prose := [0x28b27e94, 0xd397f220, 0x35caedb1, 0xe12ea122, 0x78c01aa3, 0xdf263728, 0xc8f7a7d7, 0x7eb502ed, 0xca867b08, 0x29e0c493,
    0x3d60e95b, 0x078bd801, 0x5f78005f, 0x5af5141b, 0x86215511, 0x85005dc6]

/-- Table 164. -/
def Transition.D : Entry where
  key := .name "D"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x2bce24ed]

/-- Table 164. -/
def Transition.Dm : Entry where
  key := .name "Dm"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "S" [.name "Split", .name "Blinds"])]
  values := [{ object := (.name "H") }, { object := (.name "V") }]
  default := some (.value (.name "H"))
  prose := [0x2eb215fc, 0xadbe06fb, 0x35ab1fd2]

/-- Table 164. -/
def Transition.M : Entry where
  key := .name "M"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "S" [.name "Split", .name "Box", .name "Fly"])]
  values := [{ object := (.name "I") }, { object := (.name "O") }]
  default := some (.value (.name "I"))
  prose := [0x10080127, 0x395e67d4, 0xd5335680]

/-- Table 164. -/
def Transition.Di : Entry where
  key := .name "Di"
  kinds := [.integer, .name]
  needs := [.optional, .onlyIf (.is "S" [.name "Wipe", .name "Glitter", .name "Fly", .name "Cover", .name "Uncover", .name "Push"])]
  values := [{ object := (.integer 0) }, { object := (.integer 90) }, { object := (.integer 180) }, { object := (.integer 270) },
    { object := (.integer 315) }]
  default := some (.value (.integer 0))
  prose := [0x7f94fa61, 0x59193bc5, 0x89543eed, 0x7484d4e7, 0xe4a7c5b9, 0x3327766a, 0x03414300, 0x5bac7e21, 0x94173def]

/-- Table 164. -/
def Transition.SS : Entry where
  key := .name "SS"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 5⟩, .onlyIf (.is "S" [.name "Fly"])]
  default := some (.value (.real 1.0))
  prose := [0xa21741c1, 0xed3c43c1, 0xa2066758]

/-- Table 164. -/
def Transition.B : Entry where
  key := .name "B"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 5⟩, .onlyIf (.is "S" [.name "Fly"])]
  default := some (.value (.boolean false))
  prose := [0xe5b7fc07]

/-- Table 164. -/
def Transition : Table where
  number := "164"
  clause := "12.4.4.1"
  entries := [Transition.Type, Transition.S, Transition.D, Transition.Dm, Transition.M, Transition.Di, Transition.SS, Transition.B]

/-- Table 165. -/
def NavigationNode.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "NavNode") }]
  isClosed := true

/-- Table 165. -/
def NavigationNode.NA : Entry where
  key := .name "NA"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x36847e98]

/-- Table 165. -/
def NavigationNode.PA : Entry where
  key := .name "PA"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x34ad7dba]

/-- Table 165. -/
def NavigationNode.Next : Entry where
  key := .name "Next"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x02bc5592]

/-- Table 165. -/
def NavigationNode.Prev : Entry where
  key := .name "Prev"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xbe307bb3]

/-- Table 165. -/
def NavigationNode.Dur : Entry where
  key := .name "Dur"
  kinds := [.number]
  needs := [.optional]
  prose := [0x2a8df5de, 0x38e909d4]

/-- Table 165. -/
def NavigationNode : Table where
  number := "165"
  clause := "12.4.4.2"
  entries := [NavigationNode.Type, NavigationNode.NA, NavigationNode.PA, NavigationNode.Next, NavigationNode.Prev, NavigationNode.Dur]

/-- Table 166. -/
def Annotation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Annot") }]
  isClosed := true

/-- Table 166. -/
def Annotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  refers := [.table "171"]
  prose := [0x56fe9d2f]

/-- Table 166. -/
def Annotation.Rect : Entry where
  key := .name "Rect"
  kinds := [.rectangle]
  needs := [.required]
  prose := [0x5e216b7a]

/-- Table 166. -/
def Annotation.Contents : Entry where
  key := .name "Contents"
  kinds := [.textString]
  needs := [.optional]
  refers := [.clause "14.9.3", .clause "12.5.6"]
  prose := [0x0857fe1c, 0x0c8ac886, 0x09037d33]

/-- Table 166. -/
def Annotation.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.optionalIf (.not (.fact .isExceptedAnnotation)), .since ⟨1, 3⟩, .onlyIf (.not (.fact .isInFdf)), .indirect]
  refers := [.clause "12.5.6.18", .clause "12.6.4.14"]
  prose := [0x474e3672, 0xe0af72da]

/-- Table 166. -/
def Annotation.NM : Entry where
  key := .name "NM"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x6edafad9]

/-- Table 166. -/
def Annotation.M : Entry where
  key := .name "M"
  kinds := [.date, .textString]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "7.9.4"]
  prose := [0x005c22e2, 0x841b8fcd]

/-- Table 166. -/
def Annotation.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 1⟩]
  default := some (.value (.integer 0))
  refers := [.clause "12.5.3"]
  prose := [0xd0b762b1]

/-- Table 166. -/
def Annotation.AP : Entry where
  key := .name "AP"
  kinds := [.dictionary]
  needs := [.requiredIf (.and (.from ⟨2, 0⟩) (.not (.fact .isExceptedAppearance))), .optionalIf (.versions ⟨1, 2⟩ ⟨1, 7⟩)]
  refers := [.clause "12.5.5"]
  prose := [0xe4721294, 0x3f608a70, 0x33202d75, 0x46f9af69]

/-- Table 166. -/
def Annotation.AS : Entry where
  key := .name "AS"
  kinds := [.name]
  needs := [.requiredIf (.fact .appearanceHasStates), .since ⟨1, 2⟩]
  refers := [.clause "12.5.5"]
  prose := [0x89088a30]

/-- Table 166. -/
def Annotation.Border : Entry where
  key := .name "Border"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.integer 0), (.integer 0), (.integer 1)]))
  refers := [.clause "8.4.3.6"]
  prose := [0x3ead043e, 0xaff034b7, 0x29a97590, 0x5aae55f4, 0xb5b71565, 0x53e15149, 0x4042ff74]

/-- Table 166. -/
def Annotation.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 1⟩]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  prose := [0x92d1892f, 0x10986949, 0xb5140958, 0x742ac645, 0x35b0ac05, 0xc67cfd1b, 0x39b1f2b5, 0xfcf9494b, 0xfe65fc07]

/-- Table 166. -/
def Annotation.StructParent : Entry where
  key := .name "StructParent"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isStructuralItem), .since ⟨1, 3⟩]
  refers := [.clause "14.7.5.4"]
  prose := [0x62c9dd21]

/-- Table 166. -/
def Annotation.OC : Entry where
  key := .name "OC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "8.11", .clause "12.5.3", .clause "8.11.3.3"]
  prose := [0x026dfe30, 0xcf467923, 0xb2fb63d1, 0xe8356210]

/-- Table 166. -/
def Annotation.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.9"]
  prose := [0xe4cbd750, 0x0eb24d71]

/-- Table 166. -/
def Annotation.ca : Entry where
  key := .name "ca"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.entry "CA")
  refers := [.clause "11.2", .clause "12.5.5"]
  prose := [0xbe9e9f00, 0x422d3aea, 0xd8c3488a]

/-- Table 166. -/
def Annotation.CA : Entry where
  key := .name "CA"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 4⟩, .sinceIf ⟨2, 0⟩ (.not (.fact .isMarkup))]
  default := some (.value (.real 1.0))
  refers := [.clause "11.2", .clause "12.5.5"]
  prose := [0xdddbc404, 0xef79d4b8, 0x1b319500, 0xd8c3488a]

/-- Table 166. -/
def Annotation.BM : Entry where
  key := .name "BM"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "11.3.5", .clause "11.6.3", .table "134", .table "135"]
  prose := [0x4adcd353, 0x9cc03130, 0xa865de66]

/-- Table 166. -/
def Annotation.Lang : Entry where
  key := .name "Lang"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "14.9.2"]
  prose := [0xdd36a00a]

/-- Table 166. -/
def Annotation : Table where
  number := "166"
  clause := "12.5.2"
  entries := [Annotation.Type, Annotation.Subtype, Annotation.Rect, Annotation.Contents, Annotation.P, Annotation.NM, Annotation.M,
    Annotation.F, Annotation.AP, Annotation.AS, Annotation.Border, Annotation.C, Annotation.StructParent, Annotation.OC, Annotation.AF,
    Annotation.ca, Annotation.CA, Annotation.BM, Annotation.Lang]

/-- Table 168. -/
def BorderStyle.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Border") }]
  isClosed := true

/-- Table 168. -/
def BorderStyle.W : Entry where
  key := .name "W"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x2770f63d, 0x49f9ddeb]

/-- Table 168. -/
def BorderStyle.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "S") }, { object := (.name "D") }, { object := (.name "B") }, { object := (.name "I") },
    { object := (.name "U") }]
  default := some (.value (.name "S"))
  prose := [0x1ab29273, 0x1ca73d0d, 0x8ebb7c0a, 0x66126269, 0xc8eb6b7d, 0xffb7b0d5, 0x814bbe40, 0x4979d34b]

/-- Table 168. -/
def BorderStyle.D : Entry where
  key := .name "D"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.integer 3)]))
  refers := [.clause "8.4.3.6"]
  prose := [0x3dc01925, 0xb5b71565, 0x53e15149]

/-- Table 168. -/
def BorderStyle : Table where
  number := "168"
  clause := "12.5.4"
  entries := [BorderStyle.Type, BorderStyle.W, BorderStyle.S, BorderStyle.D]

/-- Table 169. -/
def BorderEffect.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "C") }, { object := (.name "S") }]
  isClosed := true
  default := some (.value (.name "S"))
  prose := [0xfb1184f7, 0x867985ac, 0x399127ec, 0xe8ed5463]

/-- Table 169. -/
def BorderEffect.I : Entry where
  key := .name "I"
  kinds := [.number]
  needs := [.optional, .onlyIf (.is "S" [(.name "C")])]
  default := some (.value (.integer 0))
  prose := [0x9be50fd0]

/-- Table 169. -/
def BorderEffect : Table where
  number := "169"
  clause := "12.5.4"
  entries := [BorderEffect.S, BorderEffect.I]

/-- Table 170. -/
def Appearance.N : Entry where
  key := .name "N"
  kinds := [.stream, .dictionary]
  needs := [.required]
  prose := [0x9a8f19eb]

/-- Table 170. -/
def Appearance.R : Entry where
  key := .name "R"
  kinds := [.stream, .dictionary]
  needs := [.optional]
  default := some (.entry "N")
  prose := [0x5fa9f736]

/-- Table 170. -/
def Appearance.D : Entry where
  key := .name "D"
  kinds := [.stream, .dictionary]
  needs := [.optional]
  default := some (.entry "N")
  prose := [0x6e32911c]

/-- Table 170. -/
def Appearance : Table where
  number := "170"
  clause := "12.5.5"
  entries := [Appearance.N, Appearance.R, Appearance.D]

/-- Table 172. -/
def MarkupAnnotation.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 1⟩]
  prose := [0x9a32a00b, 0x5af951ab]

/-- Table 172. -/
def MarkupAnnotation.Popup : Entry where
  key := .name "Popup"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩, .indirect]
  prose := [0x0b661253]

/-- Table 172. -/
def MarkupAnnotation.RC : Entry where
  key := .name "RC"
  kinds := [.textString, .textStream]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x76b71fda]

/-- Table 172. -/
def MarkupAnnotation.CreationDate : Entry where
  key := .name "CreationDate"
  kinds := [.date]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "7.9.4"]
  prose := [0x14be6d7f]

/-- Table 172. -/
def MarkupAnnotation.IRT : Entry where
  key := .name "IRT"
  kinds := [.dictionary]
  needs := [.requiredIf (.has "RT"), .optionalIf (.lacks "RT"), .since ⟨1, 5⟩]
  refers := [.clause "12.7.8"]
  prose := [0x86e33802, 0x54505363, 0x4ca54050]

/-- Table 172. -/
def MarkupAnnotation.Subj : Entry where
  key := .name "Subj"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x01d8f928]

/-- Table 172. -/
def MarkupAnnotation.RT : Entry where
  key := .name "RT"
  kinds := [.name]
  needs := [.optional, .onlyIf (.has "IRT"), .since ⟨1, 6⟩]
  values := [{ object := (.name "R") }, { object := (.name "Group") }]
  isClosed := true
  default := some (.value (.name "R"))
  prose := [0x5af6fc4c, 0xccbd0023, 0xeb5b95ec, 0x5564b103]

/-- Table 172. -/
def MarkupAnnotation.IT : Entry where
  key := .name "IT"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.table "177", .table "178", .table "181", .table "184"]
  prose := [0x7708877d, 0xb2523b6f, 0xb8be8b62, 0xa8a766eb]

/-- Table 172. -/
def MarkupAnnotation : Table where
  number := "172"
  clause := "12.5.6.2"
  entries := [MarkupAnnotation.T, MarkupAnnotation.Popup, MarkupAnnotation.RC, MarkupAnnotation.CreationDate, MarkupAnnotation.IRT,
    MarkupAnnotation.Subj, MarkupAnnotation.RT, MarkupAnnotation.IT]

/-- Table 173. -/
def ExternalDataAnnotation.ExData : Entry where
  key := .name "ExData"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.table "309", .table "331", .table "332"]
  prose := [0xd3881da2, 0x7ac589e1, 0x02c4e8c7, 0xdb07a3b0, 0xc5e00f1a, 0xb9e1a8f4, 0xcc101ba0, 0x0f76b050, 0x0f582006, 0xb0812d3d,
    0x4ac41b1b]

/-- Table 173. -/
def ExternalDataAnnotation : Table where
  number := "173"
  clause := "12.5.6.2"
  entries := [ExternalDataAnnotation.ExData]

/-- Table 175. -/
def TextAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Text") }]
  isClosed := true

/-- Table 175. -/
def TextAnnotation.Open : Entry where
  key := .name "Open"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xd6446055, 0x07bbd778]

/-- Table 175. -/
def TextAnnotation.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Comment") }, { object := (.name "Key") }, { object := (.name "Note") }, { object := (.name "Help") },
    { object := (.name "NewParagraph") }, { object := (.name "Paragraph") }, { object := (.name "Insert") }]
  default := some (.value (.name "Note"))
  prose := [0x3b13692d, 0x3749f2f5, 0x69bec2c3]

/-- Table 175. -/
def TextAnnotation.State : Entry where
  key := .name "State"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "12.5.6.3"]
  prose := [0xf2878d3e, 0x06923f78]

/-- Table 175. -/
def TextAnnotation.StateModel : Entry where
  key := .name "StateModel"
  kinds := [.textString]
  needs := [.requiredIf (.has "State"), .optionalIf (.lacks "State"), .since ⟨1, 5⟩]
  refers := [.clause "12.5.6.3"]
  prose := [0x0ff65964]

/-- Table 175. -/
def TextAnnotation : Table where
  number := "175"
  clause := "12.5.6.4"
  entries := [TextAnnotation.Subtype, TextAnnotation.Open, TextAnnotation.Name, TextAnnotation.State, TextAnnotation.StateModel]

/-- Table 176. -/
def LinkAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Link") }]
  isClosed := true

/-- Table 176. -/
def LinkAnnotation.A : Entry where
  key := .name "A"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.6"]
  prose := [0x277bcd70]

/-- Table 176. -/
def LinkAnnotation.Dest : Entry where
  key := .name "Dest"
  kinds := [.array, .name, .byteString]
  needs := [.optional, .absentIf (.has "A")]
  refers := [.clause "12.3.2"]
  prose := [0xb30cd2b9]

/-- Table 176. -/
def LinkAnnotation.H : Entry where
  key := .name "H"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 2⟩]
  values := [{ object := (.name "N") }, { object := (.name "I") }, { object := (.name "O") }, { object := (.name "P") }]
  default := some (.value (.name "I"))
  prose := [0x5c5ea588, 0x87b92ef4, 0xbb9eb6aa, 0x568f7e2a, 0x9ee5991d]

/-- Table 176. -/
def LinkAnnotation.PA : Entry where
  key := .name "PA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.6.4.8", .clause "12.6.4.2"]
  prose := [0xe3dab516, 0xf3be13c9]

/-- Table 176. -/
def LinkAnnotation.QuadPoints : Entry where
  key := .name "QuadPoints"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  items := some { kind := some .number, multipleOf := 8 }
  prose := [0x5639097b, 0x1a968274, 0x5adc9131, 0x7b4cd429, 0x9743b186]

/-- Table 176. -/
def LinkAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.table "168"]
  prose := [0x84bc1047]

/-- Table 176. -/
def LinkAnnotation : Table where
  number := "176"
  clause := "12.5.6.5"
  entries := [LinkAnnotation.Subtype, LinkAnnotation.A, LinkAnnotation.Dest, LinkAnnotation.H, LinkAnnotation.PA, LinkAnnotation.QuadPoints,
    LinkAnnotation.BS]

/-- Table 177. -/
def FreeTextAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "FreeText") }]
  isClosed := true

/-- Table 177. -/
def FreeTextAnnotation.DA : Entry where
  key := .name "DA"
  kinds := [.byteString]
  needs := [.required]
  refers := [.clause "12.7.4.3", .table "170", .clause "12.5.5"]
  prose := [0xe5e1454a, 0x22c73db2]

/-- Table 177. -/
def FreeTextAnnotation.Q : Entry where
  key := .name "Q"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 4⟩]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  default := some (.value (.integer 0))
  prose := [0xb444480c, 0x5b0c95e8, 0x22b9aaaa, 0x3a7939e3, 0x9d56587e, 0x0c17df4d]

/-- Table 177. -/
def FreeTextAnnotation.RC : Entry where
  key := .name "RC"
  kinds := [.textString, .textStream]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x9cde7ac7]

/-- Table 177. -/
def FreeTextAnnotation.DS : Entry where
  key := .name "DS"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x51495324]

/-- Table 177. -/
def FreeTextAnnotation.CL : Entry where
  key := .name "CL"
  kinds := [.array]
  needs := [.optional, .onlyIf (.is "IT" [(.name "FreeTextCallout")]), .since ⟨1, 6⟩]
  prose := [0xc1186d77, 0x456e5544, 0x2eaf875a]

/-- Table 177. -/
def FreeTextAnnotation.IT : Entry where
  key := .name "IT"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "FreeText") }, { object := (.name "FreeTextCallout") }, { object := (.name "FreeTextTypeWriter") }]
  isClosed := true
  default := some (.value (.name "FreeText"))
  refers := [.table "172"]
  prose := [0x7c2585fa, 0x3be0aa34, 0x53a71c01, 0x1039ec0e, 0xd9dd3a42, 0xfe0042d2]

/-- Table 177. -/
def FreeTextAnnotation.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.table "169"]
  prose := [0x5e7bd77d]

/-- Table 177. -/
def FreeTextAnnotation.RD : Entry where
  key := .name "RD"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  items := some { kind := some .number, count := some 4 }
  prose := [0xecc992ed, 0xb4ef2d13, 0x3dcaf0e8, 0x1b885086, 0x547dd66f, 0xe9407071]

/-- Table 177. -/
def FreeTextAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.table "168"]
  prose := [0x84bc1047]

/-- Table 177. -/
def FreeTextAnnotation.LE : Entry where
  key := .name "LE"
  kinds := [.name]
  needs := [.optional, .onlyIf (.has "CL"), .since ⟨1, 6⟩]
  default := some (.value (.name "None"))
  refers := [.table "179"]
  prose := [0x784cb098, 0x584df014, 0x007dafff]

/-- Table 177. -/
def FreeTextAnnotation : Table where
  number := "177"
  clause := "12.5.6.6"
  entries := [FreeTextAnnotation.Subtype, FreeTextAnnotation.DA, FreeTextAnnotation.Q, FreeTextAnnotation.RC, FreeTextAnnotation.DS,
    FreeTextAnnotation.CL, FreeTextAnnotation.IT, FreeTextAnnotation.BE, FreeTextAnnotation.RD, FreeTextAnnotation.BS,
    FreeTextAnnotation.LE]

/-- Table 178. -/
def LineAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Line") }]
  isClosed := true

/-- Table 178. -/
def LineAnnotation.L : Entry where
  key := .name "L"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 4 }
  prose := [0xf95f533e, 0xb1215dcc]

/-- Table 178. -/
def LineAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "168"]
  prose := [0x60969d7f]

/-- Table 178. -/
def LineAnnotation.LE : Entry where
  key := .name "LE"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .name, count := some 2 }
  default := some (.value (.array [(.name "None"), (.name "None")]))
  refers := [.table "179"]
  prose := [0x81540d68, 0x0c5ab6a7, 0x7bbcfae4]

/-- Table 178. -/
def LineAnnotation.IC : Entry where
  key := .name "IC"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  refers := [.table "179"]
  prose := [0x117d7a1e, 0xa8520483, 0xc67cfd1b, 0x39b1f2b5, 0xfcf9494b, 0xfe65fc07]

/-- Table 178. -/
def LineAnnotation.LL : Entry where
  key := .name "LL"
  kinds := [.number]
  needs := [.requiredIf (.has "LLE"), .optionalIf (.lacks "LLE"), .since ⟨1, 6⟩]
  default := some (.value (.integer 0))
  prose := [0xe22a3d5e, 0x5bae90f5, 0xf91d07f9]

/-- Table 178. -/
def LineAnnotation.LLE : Entry where
  key := .name "LLE"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.integer 0))
  prose := [0x7dd506e6, 0x5838aad6]

/-- Table 178. -/
def LineAnnotation.Cap : Entry where
  key := .name "Cap"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.boolean false))
  prose := [0xff54b9d9, 0x5ef4b1d5]

/-- Table 178. -/
def LineAnnotation.IT : Entry where
  key := .name "IT"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "LineArrow") }, { object := (.name "LineDimension") }]
  isClosed := true
  refers := [.table "172"]
  prose := [0xdfa2952a, 0x6a8fc38b]

/-- Table 178. -/
def LineAnnotation.LLO : Entry where
  key := .name "LLO"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 7⟩]
  prose := [0x2344e7e2]

/-- Table 178. -/
def LineAnnotation.CP : Entry where
  key := .name "CP"
  kinds := [.name]
  needs := [.optional, .onlyIf (.is "Cap" [(.boolean true)]), .since ⟨1, 7⟩]
  values := [{ object := (.name "Inline") }, { object := (.name "Top") }]
  isClosed := true
  default := some (.value (.name "Inline"))
  prose := [0xb6cae8a2, 0x77c1957f]

/-- Table 178. -/
def LineAnnotation.Measure : Entry where
  key := .name "Measure"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.table "266"]
  prose := [0xb71e11d5]

/-- Table 178. -/
def LineAnnotation.CO : Entry where
  key := .name "CO"
  kinds := [.array]
  needs := [.optional, .onlyIf (.is "Cap" [(.boolean true)]), .since ⟨1, 7⟩]
  items := some { kind := some .number, count := some 2 }
  default := some (.value (.array [(.integer 0), (.integer 0)]))
  prose := [0x4da20142, 0x2c401518, 0x8fea5694, 0x5bac85fe]

/-- Table 178. -/
def LineAnnotation : Table where
  number := "178"
  clause := "12.5.6.7"
  entries := [LineAnnotation.Subtype, LineAnnotation.L, LineAnnotation.BS, LineAnnotation.LE, LineAnnotation.IC, LineAnnotation.LL,
    LineAnnotation.LLE, LineAnnotation.Cap, LineAnnotation.IT, LineAnnotation.LLO, LineAnnotation.CP, LineAnnotation.Measure,
    LineAnnotation.CO]

/-- Table 180. -/
def SquareCircleAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Square") }, { object := (.name "Circle") }]
  isClosed := true

/-- Table 180. -/
def SquareCircleAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "168"]
  prose := [0x3d955132]

/-- Table 180. -/
def SquareCircleAnnotation.IC : Entry where
  key := .name "IC"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  prose := [0xf987f843, 0x35b0ac05, 0xc67cfd1b, 0x39b1f2b5, 0xfcf9494b, 0xfe65fc07]

/-- Table 180. -/
def SquareCircleAnnotation.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.table "169"]
  prose := [0x15acee03]

/-- Table 180. -/
def SquareCircleAnnotation.RD : Entry where
  key := .name "RD"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 5⟩]
  items := some { kind := some .number, count := some 4 }
  prose := [0xc492b4d9, 0x38935f7d, 0x648f3cf4, 0x547dd66f, 0xe9407071]

/-- Table 180. -/
def SquareCircleAnnotation : Table where
  number := "180"
  clause := "12.5.6.8"
  entries := [SquareCircleAnnotation.Subtype, SquareCircleAnnotation.BS, SquareCircleAnnotation.IC, SquareCircleAnnotation.BE,
    SquareCircleAnnotation.RD]

/-- Table 181. -/
def PolygonPolylineAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Polygon") }, { object := (.name "PolyLine") }]
  isClosed := true

/-- Table 181. -/
def PolygonPolylineAnnotation.Vertices : Entry where
  key := .name "Vertices"
  kinds := [.array]
  needs := [.required]
  prose := [0x874a21b9, 0x7dc8da16]

/-- Table 181. -/
def PolygonPolylineAnnotation.LE : Entry where
  key := .name "LE"
  kinds := [.array]
  needs := [.optional, .onlyIf (.is "Subtype" [.name "PolyLine"])]
  items := some { kind := some .name, count := some 2 }
  default := some (.value (.array [(.name "None"), (.name "None")]))
  refers := [.table "179"]
  prose := [0xac9652c8, 0x4af5afbd, 0x35fd41c1]

/-- Table 181. -/
def PolygonPolylineAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "168"]
  prose := [0x60969d7f]

/-- Table 181. -/
def PolygonPolylineAnnotation.IC : Entry where
  key := .name "IC"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  refers := [.table "179"]
  prose := [0xd44eac90, 0x35b0ac05, 0xc67cfd1b, 0x39b1f2b5, 0xfcf9494b, 0xfe65fc07, 0x7e4bc965, 0x43461c50]

/-- Table 181. -/
def PolygonPolylineAnnotation.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional, .onlyIf (.is "Subtype" [.name "Polygon"])]
  refers := [.table "169"]
  prose := [0x96a6fa1b]

/-- Table 181. -/
def PolygonPolylineAnnotation.IT : Entry where
  key := .name "IT"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "PolygonCloud") }, { object := (.name "PolyLineDimension"), since := some ⟨1, 7⟩ },
    { object := (.name "PolygonDimension"), since := some ⟨1, 7⟩ }]
  isClosed := true
  refers := [.table "172"]
  prose := [0xb56f407a, 0xb76914b2, 0x7f0bbfb6, 0x4662895b]

/-- Table 181. -/
def PolygonPolylineAnnotation.Measure : Entry where
  key := .name "Measure"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.table "266"]
  prose := [0x065a2a19]

/-- Table 181. -/
def PolygonPolylineAnnotation.Path : Entry where
  key := .name "Path"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .array }
  prose := [0x98f0220b, 0x91f500d1, 0xad4db8b9, 0x17f4e9f2, 0x6c9c3c9d, 0x27af6b26, 0x76913e70, 0x1d525188]

/-- Table 181. -/
def PolygonPolylineAnnotation : Table where
  number := "181"
  clause := "12.5.6.9"
  entries := [PolygonPolylineAnnotation.Subtype, PolygonPolylineAnnotation.Vertices, PolygonPolylineAnnotation.LE,
    PolygonPolylineAnnotation.BS, PolygonPolylineAnnotation.IC, PolygonPolylineAnnotation.BE, PolygonPolylineAnnotation.IT,
    PolygonPolylineAnnotation.Measure, PolygonPolylineAnnotation.Path]

/-- Table 182. -/
def TextMarkupAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Highlight") }, { object := (.name "Underline") }, { object := (.name "Squiggly") },
    { object := (.name "StrikeOut") }]
  isClosed := true

/-- Table 182. -/
def TextMarkupAnnotation.QuadPoints : Entry where
  key := .name "QuadPoints"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, multipleOf := 8 }
  prose := [0xbe287f53, 0x32a1b141, 0xfaacdb1f, 0x1e9f1eac, 0xbf825aa2]

/-- Table 182. -/
def TextMarkupAnnotation : Table where
  number := "182"
  clause := "12.5.6.10"
  entries := [TextMarkupAnnotation.Subtype, TextMarkupAnnotation.QuadPoints]

/-- Table 183. -/
def CaretAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Caret") }]
  isClosed := true

/-- Table 183. -/
def CaretAnnotation.RD : Entry where
  key := .name "RD"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 5⟩]
  items := some { kind := some .number, count := some 4 }
  prose := [0x8eb5e8ab, 0x86ab4a22, 0x3b6fdbac, 0x547dd66f, 0xe9407071]

/-- Table 183. -/
def CaretAnnotation.Sy : Entry where
  key := .name "Sy"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "P") }, { object := (.name "None") }]
  default := some (.value (.name "None"))
  prose := [0x1dd599f6, 0x71649e5f, 0xca50b052]

/-- Table 183. -/
def CaretAnnotation : Table where
  number := "183"
  clause := "12.5.6.11"
  entries := [CaretAnnotation.Subtype, CaretAnnotation.RD, CaretAnnotation.Sy]

/-- Table 184. -/
def StampAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Stamp") }]
  isClosed := true

/-- Table 184. -/
def StampAnnotation.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Approved") }, { object := (.name "Experimental") }, { object := (.name "NotApproved") },
    { object := (.name "AsIs") }, { object := (.name "Expired") }, { object := (.name "NotForPublicRelease") },
    { object := (.name "Confidential") }, { object := (.name "Final") }, { object := (.name "Sold") }, { object := (.name "Departmental") },
    { object := (.name "ForComment") }, { object := (.name "TopSecret") }, { object := (.name "Draft") },
    { object := (.name "ForPublicRelease") }]
  default := some (.value (.name "Draft"))
  prose := [0x3b13692d, 0xd1dd0d07, 0x69bec2c3, 0x5dbb30c9]

/-- Table 184. -/
def StampAnnotation.IT : Entry where
  key := .name "IT"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "StampSnapshot") }, { object := (.name "StampImage") }, { object := (.name "Stamp") }]
  isClosed := true
  default := some (.value (.name "Stamp"))
  prose := [0xa0599685, 0xc8d322e7, 0x0b88b35f, 0xee96e0a1]

/-- Table 184. -/
def StampAnnotation : Table where
  number := "184"
  clause := "12.5.6.12"
  entries := [StampAnnotation.Subtype, StampAnnotation.Name, StampAnnotation.IT]

/-- Table 185. -/
def InkAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Ink") }]
  isClosed := true

/-- Table 185. -/
def InkAnnotation.InkList : Entry where
  key := .name "InkList"
  kinds := [.array]
  needs := [.required]
  prose := [0x874a21b9, 0x4fb33db5, 0x84da2329, 0xcea61225]

/-- Table 185. -/
def InkAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "168"]
  prose := [0xb43bc1d7]

/-- Table 185. -/
def InkAnnotation.Path : Entry where
  key := .name "Path"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .array }
  prose := [0x98f0220b, 0xad4db8b9, 0x17f4e9f2, 0x6c9c3c9d, 0x27af6b26, 0x76913e70, 0x1d525188]

/-- Table 185. -/
def InkAnnotation : Table where
  number := "185"
  clause := "12.5.6.13"
  entries := [InkAnnotation.Subtype, InkAnnotation.InkList, InkAnnotation.BS, InkAnnotation.Path]

/-- Table 186. -/
def PopupAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Popup") }]
  isClosed := true

/-- Table 186. -/
def PopupAnnotation.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.optional, .indirect]
  refers := [.table "170"]
  prose := [0xe3296eb9, 0x2c27ce88]

/-- Table 186. -/
def PopupAnnotation.Open : Entry where
  key := .name "Open"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xbdc9522f, 0x07bbd778]

/-- Table 186. -/
def PopupAnnotation : Table where
  number := "186"
  clause := "12.5.6.14"
  entries := [PopupAnnotation.Subtype, PopupAnnotation.Parent, PopupAnnotation.Open]

/-- Table 187. -/
def FileAttachmentAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "FileAttachment") }]
  isClosed := true

/-- Table 187. -/
def FileAttachmentAnnotation.FS : Entry where
  key := .name "FS"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0x50c0ef6c]

/-- Table 187. -/
def FileAttachmentAnnotation.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Graph") }, { object := (.name "PushPin") }, { object := (.name "Paperclip") }, { object := (.name "Tag") }]
  default := some (.value (.name "PushPin"))
  prose := [0x3b13692d, 0xd1dd0d07, 0x69bec2c3]

/-- Table 187. -/
def FileAttachmentAnnotation : Table where
  number := "187"
  clause := "12.5.6.15"
  entries := [FileAttachmentAnnotation.Subtype, FileAttachmentAnnotation.FS, FileAttachmentAnnotation.Name]

/-- Table 188. -/
def SoundAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Sound") }]
  isClosed := true

/-- Table 188. -/
def SoundAnnotation.Sound : Entry where
  key := .name "Sound"
  kinds := [.stream]
  needs := [.required]
  refers := [.clause "13.3"]
  prose := [0xda7cbccd]

/-- Table 188. -/
def SoundAnnotation.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.optional]
  default := some (.value (.name "Speaker"))
  prose := [0x3b13692d, 0xb745ff9e, 0x69bec2c3]

/-- Table 188. -/
def SoundAnnotation : Table where
  number := "188"
  clause := "12.5.6.16"
  entries := [SoundAnnotation.Subtype, SoundAnnotation.Sound, SoundAnnotation.Name]

/-- Table 189. -/
def MovieAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Movie") }]
  isClosed := true

/-- Table 189. -/
def MovieAnnotation.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  refers := [.clause "12.6.4.10"]
  prose := [0xadefa018, 0x480d284f]

/-- Table 189. -/
def MovieAnnotation.Movie : Entry where
  key := .name "Movie"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "13.4"]
  prose := [0xca9719a0]

/-- Table 189. -/
def MovieAnnotation.A : Entry where
  key := .name "A"
  kinds := [.boolean, .dictionary]
  needs := [.optional]
  default := some (.value (.boolean true))
  refers := [.clause "13.4"]
  prose := [0x135d37ce, 0xcb2609de, 0x4ab03cda, 0x72a2a577]

/-- Table 189. -/
def MovieAnnotation : Table where
  number := "189"
  clause := "12.5.6.17"
  entries := [MovieAnnotation.Subtype, MovieAnnotation.T, MovieAnnotation.Movie, MovieAnnotation.A]

/-- Table 190. -/
def ScreenAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Screen") }]
  isClosed := true

/-- Table 190. -/
def ScreenAnnotation.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xa660d57a]

/-- Table 190. -/
def ScreenAnnotation.MK : Entry where
  key := .name "MK"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "192"]
  prose := [0x509e09f7, 0x53cd3615]

/-- Table 190. -/
def ScreenAnnotation.A : Entry where
  key := .name "A"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.6"]
  prose := [0xea2ecfb0]

/-- Table 190. -/
def ScreenAnnotation.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.6.3"]
  prose := [0xceb4f86d]

/-- Table 190. -/
def ScreenAnnotation : Table where
  number := "190"
  clause := "12.5.6.18"
  entries := [ScreenAnnotation.Subtype, ScreenAnnotation.T, ScreenAnnotation.MK, ScreenAnnotation.A, ScreenAnnotation.AA]

/-- Table 191. -/
def WidgetAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Widget") }]
  isClosed := true

/-- Table 191. -/
def WidgetAnnotation.H : Entry where
  key := .name "H"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "N") }, { object := (.name "I") }, { object := (.name "O") }, { object := (.name "P") },
    { object := (.name "T") }]
  default := some (.value (.name "I"))
  refers := [.clause "12.5.5"]
  prose := [0x5c5ea588, 0x87b92ef4, 0x717ecaa8, 0xc3c9d515, 0x167a9588, 0xe7141004, 0x1398325d, 0xaacd957b, 0x8f6777a4]

/-- Table 191. -/
def WidgetAnnotation.MK : Entry where
  key := .name "MK"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "192"]
  prose := [0xc4028bca, 0xe2dd5519]

/-- Table 191. -/
def WidgetAnnotation.A : Entry where
  key := .name "A"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "12.6"]
  prose := [0xea2ecfb0]

/-- Table 191. -/
def WidgetAnnotation.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.6.3"]
  prose := [0x13c96c11]

/-- Table 191. -/
def WidgetAnnotation.BS : Entry where
  key := .name "BS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.table "168"]
  prose := [0xb103d2f5]

/-- Table 191. -/
def WidgetAnnotation.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .fieldHasSeveralWidgets), .optionalIf (.not (.fact .fieldHasSeveralWidgets)), .indirect]
  prose := [0x5de1f916, 0x3facb4ac]

/-- Table 191. -/
def WidgetAnnotation : Table where
  number := "191"
  clause := "12.5.6.19"
  entries := [WidgetAnnotation.Subtype, WidgetAnnotation.H, WidgetAnnotation.MK, WidgetAnnotation.A, WidgetAnnotation.AA,
    WidgetAnnotation.BS, WidgetAnnotation.Parent]

/-- Table 192. -/
def AppearanceCharacteristics.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0xbe59e1ce, 0xcfa0255c]

/-- Table 192. -/
def AppearanceCharacteristics.BC : Entry where
  key := .name "BC"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  prose := [0x9b12a0c3, 0x35b0ac05, 0xc67cfd1b, 0x39b1f2b5, 0xfcf9494b, 0xfe65fc07]

/-- Table 192. -/
def AppearanceCharacteristics.BG : Entry where
  key := .name "BG"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, range := some (0.0, 1.0) }
  prose := [0x30d32e1a, 0x82949b3c]

/-- Table 192. -/
def AppearanceCharacteristics.CA : Entry where
  key := .name "CA"
  kinds := [.textString]
  needs := [.optional, .onlyIf (.fact .isButtonField)]
  refers := [.clause "12.7.5.2.2", .clause "12.7.5.2.3", .clause "12.7.5.2.4"]
  prose := [0x22e80585, 0x51fed146]

/-- Table 192. -/
def AppearanceCharacteristics.RC : Entry where
  key := .name "RC"
  kinds := [.textString]
  needs := [.optional, .onlyIf (.fact .isPushButton)]
  prose := [0x9a716a51]

/-- Table 192. -/
def AppearanceCharacteristics.AC : Entry where
  key := .name "AC"
  kinds := [.textString]
  needs := [.optional, .onlyIf (.fact .isPushButton)]
  prose := [0x8e067d0f]

/-- Table 192. -/
def AppearanceCharacteristics.I : Entry where
  key := .name "I"
  kinds := [.stream]
  needs := [.optional, .onlyIf (.fact .isPushButton), .indirect]
  prose := [0x7ff5801d]

/-- Table 192. -/
def AppearanceCharacteristics.RI : Entry where
  key := .name "RI"
  kinds := [.stream]
  needs := [.optional, .onlyIf (.fact .isPushButton), .indirect]
  prose := [0xda62cc1e]

/-- Table 192. -/
def AppearanceCharacteristics.IX : Entry where
  key := .name "IX"
  kinds := [.stream]
  needs := [.optional, .onlyIf (.fact .isPushButton), .indirect]
  prose := [0x30721944]

/-- Table 192. -/
def AppearanceCharacteristics.IF : Entry where
  key := .name "IF"
  kinds := [.dictionary]
  needs := [.optional, .onlyIf (.fact .isPushButton)]
  refers := [.table "250"]
  prose := [0x0db03af5, 0xac145af2]

/-- Table 192. -/
def AppearanceCharacteristics.TP : Entry where
  key := .name "TP"
  kinds := [.integer]
  needs := [.optional, .onlyIf (.fact .isPushButton)]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) },
    { object := (.integer 4) }, { object := (.integer 5) }, { object := (.integer 6) }]
  default := some (.value (.integer 0))
  prose := [0x91b166d2, 0xb9cc1efb, 0xed86891f, 0xe8faad66, 0xa405d858, 0xeabdf12b, 0xdc785c28, 0x6cf2e104]

/-- Table 192. -/
def AppearanceCharacteristics : Table where
  number := "192"
  clause := "12.5.6.19"
  entries := [AppearanceCharacteristics.R, AppearanceCharacteristics.BC, AppearanceCharacteristics.BG, AppearanceCharacteristics.CA,
    AppearanceCharacteristics.RC, AppearanceCharacteristics.AC, AppearanceCharacteristics.I, AppearanceCharacteristics.RI,
    AppearanceCharacteristics.IX, AppearanceCharacteristics.IF, AppearanceCharacteristics.TP]

/-- Table 193. -/
def WatermarkAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Watermark") }]
  isClosed := true

/-- Table 193. -/
def WatermarkAnnotation.FixedPrint : Entry where
  key := .name "FixedPrint"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "194", .table "31"]
  prose := [0x0b087e63, 0x03b45ab8, 0xda0e6d86]

/-- Table 193. -/
def WatermarkAnnotation : Table where
  number := "193"
  clause := "12.5.6.22"
  entries := [WatermarkAnnotation.Subtype, WatermarkAnnotation.FixedPrint]

/-- Table 194. -/
def FixedPrint.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "FixedPrint") }]
  isClosed := true

/-- Table 194. -/
def FixedPrint.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0)]))
  prose := [0x7b554fb3, 0xc8507e09]

/-- Table 194. -/
def FixedPrint.H : Entry where
  key := .name "H"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x04f4e528, 0x2ec8d7e9, 0x8bce187a]

/-- Table 194. -/
def FixedPrint.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x0f67dec5, 0x2ec8d7e9, 0x8bce187a]

/-- Table 194. -/
def FixedPrint : Table where
  number := "194"
  clause := "12.5.6.22"
  entries := [FixedPrint.Type, FixedPrint.Matrix, FixedPrint.H, FixedPrint.V]

/-- Table 195. -/
def RedactionAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Redact") }]
  isClosed := true

/-- Table 195. -/
def RedactionAnnotation.QuadPoints : Entry where
  key := .name "QuadPoints"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, multipleOf := 8 }
  refers := [.table "182"]
  prose := [0x68d4c514, 0xa5448182, 0x307774a6]

/-- Table 195. -/
def RedactionAnnotation.IC : Entry where
  key := .name "IC"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0xe981301a, 0xf1a16b67, 0xc6a72d63]

/-- Table 195. -/
def RedactionAnnotation.RO : Entry where
  key := .name "RO"
  kinds := [.stream]
  needs := [.optional]
  prose := [0x5af12804, 0xc6c9f3ef, 0x9054bc8d, 0x3801ad1e]

/-- Table 195. -/
def RedactionAnnotation.OverlayText : Entry where
  key := .name "OverlayText"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x9c5fcefd, 0xc6a72d63]

/-- Table 195. -/
def RedactionAnnotation.Repeat : Entry where
  key := .name "Repeat"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xeab956e1, 0xc6a72d63]

/-- Table 195. -/
def RedactionAnnotation.DA : Entry where
  key := .name "DA"
  kinds := [.byteString]
  needs := [.requiredIf (.has "OverlayText"), .onlyIf (.has "OverlayText")]
  refers := [.clause "12.7.4.3"]
  prose := [0x71841855, 0xc6a72d63]

/-- Table 195. -/
def RedactionAnnotation.Q : Entry where
  key := .name "Q"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  default := some (.value (.integer 0))
  prose := [0xc9421f38, 0x22b9aaaa, 0x3a7939e3, 0x9d56587e, 0xc6a72d63, 0x0c17df4d]

/-- Table 195. -/
def RedactionAnnotation : Table where
  number := "195"
  clause := "12.5.6.23"
  entries := [RedactionAnnotation.Subtype, RedactionAnnotation.QuadPoints, RedactionAnnotation.IC, RedactionAnnotation.RO,
    RedactionAnnotation.OverlayText, RedactionAnnotation.Repeat, RedactionAnnotation.DA, RedactionAnnotation.Q]

/-- Table 196. -/
def Action.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Action") }]
  isClosed := true

/-- Table 196. -/
def Action.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  refers := [.table "201"]
  prose := [0x5068523d]

/-- Table 196. -/
def Action.Next : Entry where
  key := .name "Next"
  kinds := [.dictionary, .array]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0x6b8a92d8, 0x525aeaba]

/-- Table 196. -/
def Action : Table where
  number := "196"
  clause := "12.6.2"
  entries := [Action.Type, Action.S, Action.Next]

/-- Table 197. -/
def AnnotationActions.E : Entry where
  key := .name "E"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0x36667468]

/-- Table 197. -/
def AnnotationActions.X : Entry where
  key := .name "X"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0xd536667b]

/-- Table 197. -/
def AnnotationActions.D : Entry where
  key := .name "D"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0x38c54ee0]

/-- Table 197. -/
def AnnotationActions.U : Entry where
  key := .name "U"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.table "170"]
  prose := [0xb6cbec44, 0xb7569e10]

/-- Table 197. -/
def AnnotationActions.Fo : Entry where
  key := .name "Fo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩, .onlyIf (.fact .isWidget)]
  prose := [0xc8e608bd]

/-- Table 197. -/
def AnnotationActions.Bl : Entry where
  key := .name "Bl"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩, .onlyIf (.fact .isWidget)]
  prose := [0x9fe5419e]

/-- Table 197. -/
def AnnotationActions.PO : Entry where
  key := .name "PO"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.table "198", .table "29"]
  prose := [0x84540684, 0xa3dd7a4e]

/-- Table 197. -/
def AnnotationActions.PC : Entry where
  key := .name "PC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.table "198"]
  prose := [0xabf399fa, 0x3a628cb6]

/-- Table 197. -/
def AnnotationActions.PV : Entry where
  key := .name "PV"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x994f09ae]

/-- Table 197. -/
def AnnotationActions.PI : Entry where
  key := .name "PI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x135af709]

/-- Table 197. -/
def AnnotationActions : Table where
  number := "197"
  clause := "12.6.3"
  entries := [AnnotationActions.E, AnnotationActions.X, AnnotationActions.D, AnnotationActions.U, AnnotationActions.Fo,
    AnnotationActions.Bl, AnnotationActions.PO, AnnotationActions.PC, AnnotationActions.PV, AnnotationActions.PI]

/-- Table 198. -/
def PageActions.O : Entry where
  key := .name "O"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "7.7.2"]
  prose := [0x3a94a690, 0xef2b3d9a]

/-- Table 198. -/
def PageActions.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0x9aa93f84, 0x2d400a96]

/-- Table 198. -/
def PageActions : Table where
  number := "198"
  clause := "12.6.3"
  entries := [PageActions.O, PageActions.C]

/-- Table 199. -/
def FieldActions.K : Entry where
  key := .name "K"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0x7de5dfc5, 0x4f091d19]

/-- Table 199. -/
def FieldActions.F : Entry where
  key := .name "F"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0x3657baef, 0xf3d1c5f0]

/-- Table 199. -/
def FieldActions.V : Entry where
  key := .name "V"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0xeea8163b, 0x362b1070, 0xf87909bf]

/-- Table 199. -/
def FieldActions.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "12.7.3"]
  prose := [0x7dd1690c, 0xd6f7be62]

/-- Table 199. -/
def FieldActions : Table where
  number := "199"
  clause := "12.6.3"
  entries := [FieldActions.K, FieldActions.F, FieldActions.V, FieldActions.C]

/-- Table 200. -/
def DocumentActions.WC : Entry where
  key := .name "WC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x15d90067, 0xdba4ce7f]

/-- Table 200. -/
def DocumentActions.WS : Entry where
  key := .name "WS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0xcaa48e14, 0x49d93158]

/-- Table 200. -/
def DocumentActions.DS : Entry where
  key := .name "DS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x377ecb76, 0xe658a96e]

/-- Table 200. -/
def DocumentActions.WP : Entry where
  key := .name "WP"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0xe11ffdc0, 0x897d69f7]

/-- Table 200. -/
def DocumentActions.DP : Entry where
  key := .name "DP"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x646996f3, 0x6fe8d6ab]

/-- Table 200. -/
def DocumentActions : Table where
  number := "200"
  clause := "12.6.3"
  entries := [DocumentActions.WC, DocumentActions.WS, DocumentActions.DS, DocumentActions.WP, DocumentActions.DP]

/-- Table 202. -/
def GoToAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "GoTo") }]
  isClosed := true

/-- Table 202. -/
def GoToAction.D : Entry where
  key := .name "D"
  kinds := [.name, .byteString, .array]
  needs := [.required]
  refers := [.clause "12.3.2"]
  prose := [0x996b5662]

/-- Table 202. -/
def GoToAction.SD : Entry where
  key := .name "SD"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.3.2.3"]
  prose := [0xd7dfbee9, 0x7106ea11]

/-- Table 202. -/
def GoToAction : Table where
  number := "202"
  clause := "12.6.4.2"
  entries := [GoToAction.S, GoToAction.D, GoToAction.SD]

/-- Table 203. -/
def RemoteGoToAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "GoToR") }]
  isClosed := true

/-- Table 203. -/
def RemoteGoToAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0x4ea754ef]

/-- Table 203. -/
def RemoteGoToAction.D : Entry where
  key := .name "D"
  kinds := [.name, .byteString, .array]
  needs := [.required]
  refers := [.clause "12.3.2", .clause "12.3.2.2"]
  prose := [0xb03d0521, 0x591c41f1, 0x9d850bb7]

/-- Table 203. -/
def RemoteGoToAction.SD : Entry where
  key := .name "SD"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.3.2.3"]
  prose := [0xd7dfbee9, 0x81a5acbe, 0x7106ea11]

/-- Table 203. -/
def RemoteGoToAction.NewWindow : Entry where
  key := .name "NewWindow"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0xe39c7966, 0xe5ea31f8, 0xedd378a3]

/-- Table 203. -/
def RemoteGoToAction : Table where
  number := "203"
  clause := "12.6.4.3"
  entries := [RemoteGoToAction.S, RemoteGoToAction.F, RemoteGoToAction.D, RemoteGoToAction.SD, RemoteGoToAction.NewWindow]

/-- Table 204. -/
def EmbeddedGoToAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "GoToE") }]
  isClosed := true

/-- Table 204. -/
def EmbeddedGoToAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.optional]
  prose := [0x8a6b9a27, 0x91ac0c65]

/-- Table 204. -/
def EmbeddedGoToAction.D : Entry where
  key := .name "D"
  kinds := [.name, .byteString, .array]
  needs := [.required]
  refers := [.clause "12.3.2"]
  prose := [0x57e7526d]

/-- Table 204. -/
def EmbeddedGoToAction.NewWindow : Entry where
  key := .name "NewWindow"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0x3a8637ee, 0x2e52fcd9]

/-- Table 204. -/
def EmbeddedGoToAction.T : Entry where
  key := .name "T"
  kinds := [.dictionary]
  needs := [.optionalIf (.has "F"), .requiredIf (.lacks "F")]
  refers := [.table "205"]
  prose := [0xae81b4c8, 0x755d930a]

/-- Table 204. -/
def EmbeddedGoToAction : Table where
  number := "204"
  clause := "12.6.4.4"
  entries := [EmbeddedGoToAction.S, EmbeddedGoToAction.F, EmbeddedGoToAction.D, EmbeddedGoToAction.NewWindow, EmbeddedGoToAction.T]

/-- Table 205. -/
def Target.R : Entry where
  key := .name "R"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "P") }, { object := (.name "C") }]
  isClosed := true
  prose := [0x97d59519, 0x90ff5601]

/-- Table 205. -/
def Target.N : Entry where
  key := .name "N"
  kinds := [.byteString]
  needs := [.requiredIf (.and (.is "R" [(.name "C")]) (.fact .targetIsEmbeddedFile)),
    .absentIf (.not (.and (.is "R" [(.name "C")]) (.fact .targetIsEmbeddedFile)))]
  prose := [0x36cbd3ed]

/-- Table 205. -/
def Target.P : Entry where
  key := .name "P"
  kinds := [.integer, .byteString]
  needs := [.requiredIf (.and (.is "R" [(.name "C")]) (.fact .targetIsAttachment)),
    .absentIf (.not (.and (.is "R" [(.name "C")]) (.fact .targetIsAttachment)))]
  prose := [0xc6d496b9, 0x6f6540c7]

/-- Table 205. -/
def Target.A : Entry where
  key := .name "A"
  kinds := [.integer, .textString]
  needs := [.requiredIf (.and (.is "R" [(.name "C")]) (.fact .targetIsAttachment)),
    .absentIf (.not (.and (.is "R" [(.name "C")]) (.fact .targetIsAttachment)))]
  refers := [.table "31", .table "166"]
  prose := [0xb72eb2de, 0xb4d72c01]

/-- Table 205. -/
def Target.T : Entry where
  key := .name "T"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x78e3df8f, 0x59dfecfc]

/-- Table 205. -/
def Target : Table where
  number := "205"
  clause := "12.6.4.4"
  entries := [Target.R, Target.N, Target.P, Target.A, Target.T]

/-- Table 206. -/
def GoToDpAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "GoToDp") }]
  isClosed := true

/-- Table 206. -/
def GoToDpAction.Dp : Entry where
  key := .name "Dp"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  prose := [0x84e98d1e]

/-- Table 206. -/
def GoToDpAction : Table where
  number := "206"
  clause := "12.6.4.5"
  entries := [GoToDpAction.S, GoToDpAction.Dp]

/-- Table 207. -/
def LaunchAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Launch") }]
  isClosed := true

/-- Table 207. -/
def LaunchAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.requiredIf (.lacksAll ["Win", "Mac", "Unix"])]
  prose := [0xe6cd3bb9, 0xc0d7cf7f]

/-- Table 207. -/
def LaunchAction.Win : Entry where
  key := .name "Win"
  kinds := [.dictionary]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.table "208"]
  prose := [0x0b164ce5]

/-- Table 207. -/
def LaunchAction.Mac : Entry where
  key := .name "Mac"
  kinds := [.undefined]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0x0dd88b50]

/-- Table 207. -/
def LaunchAction.Unix : Entry where
  key := .name "Unix"
  kinds := [.undefined]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0xe8d99bbc]

/-- Table 207. -/
def LaunchAction.NewWindow : Entry where
  key := .name "NewWindow"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 2⟩]
  prose := [0xe39c7966, 0xe5ea31f8, 0x2914a879, 0xd3a26790]

/-- Table 207. -/
def LaunchAction : Table where
  number := "207"
  clause := "12.6.4.6"
  entries := [LaunchAction.S, LaunchAction.F, LaunchAction.Win, LaunchAction.Mac, LaunchAction.Unix, LaunchAction.NewWindow]

/-- Table 208. -/
def WindowsLaunchParameters.F : Entry where
  key := .name "F"
  kinds := [.byteString]
  needs := [.required]
  prose := [0xd931529c, 0xd3b462a9, 0x428aa22f]

/-- Table 208. -/
def WindowsLaunchParameters.D : Entry where
  key := .name "D"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0xbe863a79]

/-- Table 208. -/
def WindowsLaunchParameters.O : Entry where
  key := .name "O"
  kinds := [.asciiString]
  needs := [.optional]
  values := [{ object := (.string "open".toUTF8) }, { object := (.string "print".toUTF8) }]
  default := some (.value (.string "open".toUTF8))
  prose := [0x42aa2bed, 0x26aef08b, 0xd99082e5, 0xca3feed6]

/-- Table 208. -/
def WindowsLaunchParameters.P : Entry where
  key := .name "P"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x89e797b1, 0xc5be2663]

/-- Table 208. -/
def WindowsLaunchParameters : Table where
  number := "208"
  clause := "12.6.4.6"
  entries := [WindowsLaunchParameters.F, WindowsLaunchParameters.D, WindowsLaunchParameters.O, WindowsLaunchParameters.P]

/-- Table 209. -/
def ThreadAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Thread") }]
  isClosed := true

/-- Table 209. -/
def ThreadAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.optional]
  prose := [0x8107527e, 0xab871a43]

/-- Table 209. -/
def ThreadAction.D : Entry where
  key := .name "D"
  kinds := [.dictionary, .integer, .textString]
  needs := [.required]
  refers := [.clause "12.4.3", .clause "7.7.2", .table "162"]
  prose := [0x1bdb96fa, 0xe3e86dfe, 0xd020dd51, 0x45817ccb, 0x31733149, 0x83012034, 0x97b0e6fb]

/-- Table 209. -/
def ThreadAction.B : Entry where
  key := .name "B"
  kinds := [.dictionary, .integer]
  needs := [.optional]
  refers := [.clause "12.4.3"]
  prose := [0xf62f951b, 0x1308d7ec, 0xd020dd51, 0xe8c1d444, 0x00cfb79f]

/-- Table 209. -/
def ThreadAction : Table where
  number := "209"
  clause := "12.6.4.7"
  entries := [ThreadAction.S, ThreadAction.F, ThreadAction.D, ThreadAction.B]

/-- Table 210. -/
def UriAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "URI") }]
  isClosed := true

/-- Table 210. -/
def UriAction.URI : Entry where
  key := .name "URI"
  kinds := [.asciiString]
  needs := [.required]
  prose := [0xe8e067a7]

/-- Table 210. -/
def UriAction.IsMap : Entry where
  key := .name "IsMap"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x01a0012a, 0xf3efd5d1]

/-- Table 210. -/
def UriAction : Table where
  number := "210"
  clause := "12.6.4.8"
  entries := [UriAction.S, UriAction.URI, UriAction.IsMap]

/-- Table 211. -/
def Uri.Base : Entry where
  key := .name "Base"
  kinds := [.asciiString]
  needs := [.optional]
  prose := [0x88edcd04, 0x8a46bd75, 0x876d047a, 0x25db7d67]

/-- Table 211. -/
def Uri : Table where
  number := "211"
  clause := "12.6.4.8"
  entries := [Uri.Base]

/-- Table 212. -/
def SoundAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Sound") }]
  isClosed := true

/-- Table 212. -/
def SoundAction.Sound : Entry where
  key := .name "Sound"
  kinds := [.stream]
  needs := [.required]
  refers := [.clause "13.3"]
  prose := [0x2fae7ee4]

/-- Table 212. -/
def SoundAction.Volume : Entry where
  key := .name "Volume"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0x80f8a076]

/-- Table 212. -/
def SoundAction.Synchronous : Entry where
  key := .name "Synchronous"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x8e0222af, 0x481c3a92]

/-- Table 212. -/
def SoundAction.Repeat : Entry where
  key := .name "Repeat"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x7e399205, 0x22b0c361]

/-- Table 212. -/
def SoundAction.Mix : Entry where
  key := .name "Mix"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x64f0be41, 0x9ed53420]

/-- Table 212. -/
def SoundAction : Table where
  number := "212"
  clause := "12.6.4.9"
  entries := [SoundAction.S, SoundAction.Sound, SoundAction.Volume, SoundAction.Synchronous, SoundAction.Repeat, SoundAction.Mix]

/-- Table 213. -/
def MovieAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Movie") }]
  isClosed := true

/-- Table 213. -/
def MovieAction.Annotation : Entry where
  key := .name "Annotation"
  kinds := [.dictionary]
  needs := [.optional, .indirect]
  prose := [0x9e994c1f, 0x9e47e75e]

/-- Table 213. -/
def MovieAction.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xb61d7b9d, 0x9e47e75e]

/-- Table 213. -/
def MovieAction.Operation : Entry where
  key := .name "Operation"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Play") }, { object := (.name "Stop") }, { object := (.name "Pause") }, { object := (.name "Resume") }]
  default := some (.value (.name "Play"))
  refers := [.table "307"]
  prose := [0xf44b83dd, 0x29f668d0, 0x9168f2cd, 0x6ecebdd3, 0x00fcb3d8, 0x0a2f8f8f]

/-- Table 213. -/
def MovieAction : Table where
  number := "213"
  clause := "12.6.4.10"
  entries := [MovieAction.S, MovieAction.Annotation, MovieAction.T, MovieAction.Operation]

/-- Table 214. -/
def HideAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Hide") }]
  isClosed := true

/-- Table 214. -/
def HideAction.T : Entry where
  key := .name "T"
  kinds := [.dictionary, .textString, .array]
  needs := [.required]
  refers := [.clause "12.7.4.2"]
  prose := [0xc2a5a12e, 0x48eb9e53, 0x0b6b6d77, 0x6b42e627]

/-- Table 214. -/
def HideAction.H : Entry where
  key := .name "H"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x947af4ff]

/-- Table 214. -/
def HideAction : Table where
  number := "214"
  clause := "12.6.4.11"
  entries := [HideAction.S, HideAction.T, HideAction.H]

/-- Table 216. -/
def NamedAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Named") }]
  isClosed := true

/-- Table 216. -/
def NamedAction.N : Entry where
  key := .name "N"
  kinds := [.name]
  needs := [.required]
  refers := [.table "215"]
  prose := [0x3c12f0aa]

/-- Table 216. -/
def NamedAction : Table where
  number := "216"
  clause := "12.6.4.12"
  entries := [NamedAction.S, NamedAction.N]

/-- Table 217. -/
def SetOcgStateAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "SetOCGState") }]
  isClosed := true

/-- Table 217. -/
def SetOcgStateAction.State : Entry where
  key := .name "State"
  kinds := [.array]
  needs := [.required]
  values := [{ object := (.name "ON") }, { object := (.name "OFF") }, { object := (.name "Toggle") }]
  prose := [0xe1c66802, 0x238f14de, 0x664e9f44, 0x6593bdd0, 0x6c12b8a3]

/-- Table 217. -/
def SetOcgStateAction.PreserveRB : Entry where
  key := .name "PreserveRB"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  refers := [.table "99"]
  prose := [0xa5a9dd79, 0x7e02c3f0, 0x393f3e2b, 0x84bb2082]

/-- Table 217. -/
def SetOcgStateAction : Table where
  number := "217"
  clause := "12.6.4.13"
  entries := [SetOcgStateAction.S, SetOcgStateAction.State, SetOcgStateAction.PreserveRB]

/-- Table 218. -/
def RenditionAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Rendition") }]
  isClosed := true

/-- Table 218. -/
def RenditionAction.R : Entry where
  key := .name "R"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "OP" [(.integer 0), (.integer 4)]), .optionalIf (.not (.is "OP" [(.integer 0), (.integer 4)]))]
  refers := [.clause "13.2.3"]
  prose := [0xfa9150be]

/-- Table 218. -/
def RenditionAction.AN : Entry where
  key := .name "AN"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "OP" [(.integer 0), (.integer 1), (.integer 2), (.integer 3), (.integer 4)]),
    .optionalIf (.not (.is "OP" [(.integer 0), (.integer 1), (.integer 2), (.integer 3), (.integer 4)])), .indirect]
  refers := [.clause "12.5.6.18"]
  prose := [0x1ea8f312]

/-- Table 218. -/
def RenditionAction.OP : Entry where
  key := .name "OP"
  kinds := [.integer]
  needs := [.requiredIf (.lacks "JS"), .optionalIf (.has "JS")]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) },
    { object := (.integer 4) }]
  isClosed := true
  prose := [0xaf21438d, 0xfddce59f, 0x6fb28471, 0x76c430cf, 0x5f80a254, 0xf0ffe9e0, 0x5f80a254, 0xdcd5339b, 0x8de3635c, 0x62044e56,
    0x23312e0e]

/-- Table 218. -/
def RenditionAction.JS : Entry where
  key := .name "JS"
  kinds := [.textString, .stream]
  needs := [.requiredIf (.lacks "OP"), .optionalIf (.has "OP")]
  prose := [0x91b84e39]

/-- Table 218. -/
def RenditionAction : Table where
  number := "218"
  clause := "12.6.4.14"
  entries := [RenditionAction.S, RenditionAction.R, RenditionAction.AN, RenditionAction.OP, RenditionAction.JS]

/-- Table 219. -/
def TransitionAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Trans") }]
  isClosed := true

/-- Table 219. -/
def TransitionAction.Trans : Entry where
  key := .name "Trans"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.table "164"]
  prose := [0xf33669b8]

/-- Table 219. -/
def TransitionAction : Table where
  number := "219"
  clause := "12.6.4.15"
  entries := [TransitionAction.S, TransitionAction.Trans]

/-- Table 220. -/
def GoTo3DViewAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "GoTo3DView") }]
  isClosed := true

/-- Table 220. -/
def GoTo3DViewAction.TA : Entry where
  key := .name "TA"
  kinds := [.dictionary]
  needs := [.required]
  prose := [0xe9a806ea]

/-- Table 220. -/
def GoTo3DViewAction.V : Entry where
  key := .name "V"
  kinds := [.any]
  needs := [.required]
  refers := [.clause "13.6.4", .table "311", .table "341", .table "315"]
  prose := [0xa6b51bfc, 0x3d8a7449, 0xc54d60f7, 0x527091f0, 0xc8c452c3, 0x6666cbeb]

/-- Table 220. -/
def GoTo3DViewAction : Table where
  number := "220"
  clause := "12.6.4.16"
  entries := [GoTo3DViewAction.S, GoTo3DViewAction.TA, GoTo3DViewAction.V]

/-- Table 221. -/
def EcmaScriptAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "JavaScript") }]
  isClosed := true

/-- Table 221. -/
def EcmaScriptAction.JS : Entry where
  key := .name "JS"
  kinds := [.textString, .textStream]
  needs := [.required]
  prose := [0x8bd69cd2]

/-- Table 221. -/
def EcmaScriptAction : Table where
  number := "221"
  clause := "12.6.4.17"
  entries := [EcmaScriptAction.S, EcmaScriptAction.JS]

/-- Table 222. -/
def RichMediaExecuteAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaExecute") }]
  isClosed := true

/-- Table 222. -/
def RichMediaExecuteAction.TA : Entry where
  key := .name "TA"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  prose := [0xb5574ec2]

/-- Table 222. -/
def RichMediaExecuteAction.TI : Entry where
  key := .name "TI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  prose := [0x9a56a9d2]

/-- Table 222. -/
def RichMediaExecuteAction.CMD : Entry where
  key := .name "CMD"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩]
  refers := [.table "223"]
  prose := [0x2868cc38, 0xaded3077]

/-- Table 222. -/
def RichMediaExecuteAction : Table where
  number := "222"
  clause := "12.6.4.18"
  entries := [RichMediaExecuteAction.S, RichMediaExecuteAction.TA, RichMediaExecuteAction.TI, RichMediaExecuteAction.CMD]

/-- Table 223. -/
def RichMediaCommand.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaCommand") }]
  isClosed := true

/-- Table 223. -/
def RichMediaCommand.C : Entry where
  key := .name "C"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x16de39a7, 0x964da728]

/-- Table 223. -/
def RichMediaCommand.A : Entry where
  key := .name "A"
  kinds := [.any]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.none)
  prose := [0xabd446d8, 0x9978c306, 0x18488139]

/-- Table 223. -/
def RichMediaCommand : Table where
  number := "223"
  clause := "12.6.4.18"
  entries := [RichMediaCommand.Type, RichMediaCommand.C, RichMediaCommand.A]

/-- Table 224. -/
def InteractiveForm.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.required]
  prose := [0x56f5c52e]

/-- Table 224. -/
def InteractiveForm.NeedAppearances : Entry where
  key := .name "NeedAppearances"
  kinds := [.boolean]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  default := some (.value (.boolean false))
  refers := [.clause "12.7.4.3"]
  prose := [0x57886bfe, 0x46d7f51a]

/-- Table 224. -/
def InteractiveForm.SigFlags : Entry where
  key := .name "SigFlags"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 3⟩]
  default := some (.value (.integer 0))
  refers := [.table "225", .clause "12.7.5.5"]
  prose := [0x736f12d7]

/-- Table 224. -/
def InteractiveForm.CO : Entry where
  key := .name "CO"
  kinds := [.array]
  needs := [.requiredIf (.fact .fieldsHaveCalculations), .since ⟨1, 3⟩]
  items := some { kind := some .dictionary, areIndirect := true }
  refers := [.clause "12.6.3"]
  prose := [0x5ac81e6b]

/-- Table 224. -/
def InteractiveForm.DR : Entry where
  key := .name "DR"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "7.8.3"]
  prose := [0x855a21e0, 0xa26b88ba]

/-- Table 224. -/
def InteractiveForm.DA : Entry where
  key := .name "DA"
  kinds := [.byteString]
  needs := [.optional]
  refers := [.clause "12.7.4.3"]
  prose := [0x87e167d8]

/-- Table 224. -/
def InteractiveForm.Q : Entry where
  key := .name "Q"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.7.4.3"]
  prose := [0xfeb72d57]

/-- Table 224. -/
def InteractiveForm.XFA : Entry where
  key := .name "XFA"
  kinds := [.stream, .array]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0xe18443e1, 0x6ab3d224]

/-- Table 224. -/
def InteractiveForm : Table where
  number := "224"
  clause := "12.7.3"
  entries := [InteractiveForm.Fields, InteractiveForm.NeedAppearances, InteractiveForm.SigFlags, InteractiveForm.CO, InteractiveForm.DR,
    InteractiveForm.DA, InteractiveForm.Q, InteractiveForm.XFA]

/-- Table 226. -/
def Field.FT : Entry where
  key := .name "FT"
  kinds := [.name]
  needs := [.requiredIf (.fact .isTerminalField), .inheritable]
  values := [{ object := (.name "Btn") }, { object := (.name "Tx") }, { object := (.name "Ch") },
    { object := (.name "Sig"), since := some ⟨1, 3⟩ }]
  refers := [.clause "12.7.5.2", .clause "12.7.5.3", .clause "12.7.5.4", .clause "12.7.5.5"]
  prose := [0xf2cc4cb5, 0x6f380651, 0x7e63b0a7, 0xfc11eded, 0x5945cb28, 0x99096c79, 0x888f4b17]

/-- Table 226. -/
def Field.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .fieldHasParent), .absentIf (.not (.fact .fieldHasParent))]
  prose := [0x1b08b4f8, 0xed7a162f]

/-- Table 226. -/
def Field.Kids : Entry where
  key := .name "Kids"
  kinds := [.array]
  needs := [.mayBeRequired (.fact .always)]
  items := some { areIndirect := true }
  prose := [0xa21e2859, 0x9257012d, 0x1448e1d3, 0x9143e9cb]

/-- Table 226. -/
def Field.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  refers := [.clause "12.7.4.2"]
  prose := [0x1ab8461e]

/-- Table 226. -/
def Field.TU : Entry where
  key := .name "TU"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "14.9.3"]
  prose := [0x74eee228, 0x509feba8]

/-- Table 226. -/
def Field.TM : Entry where
  key := .name "TM"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0xa06f1d4e]

/-- Table 226. -/
def Field.Ff : Entry where
  key := .name "Ff"
  kinds := [.integer]
  needs := [.optional, .inheritable]
  default := some (.value (.integer 0))
  refers := [.table "227"]
  prose := [0x548db577]

/-- Table 226. -/
def Field.V : Entry where
  key := .name "V"
  kinds := [.any]
  needs := [.optional, .inheritable]
  prose := [0x20caf82e, 0x7fcf329c]

/-- Table 226. -/
def Field.DV : Entry where
  key := .name "DV"
  kinds := [.any]
  needs := [.optional, .inheritable]
  refers := [.clause "12.7.6.3"]
  prose := [0x1cca2ccb, 0x2effc305]

/-- Table 226. -/
def Field.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "12.6.3", .table "199", .clause "12.5.6.19"]
  prose := [0x8a4e397e, 0x13cdfba4]

/-- Table 226. -/
def Field : Table where
  number := "226"
  clause := "12.7.4.1"
  entries := [Field.FT, Field.Parent, Field.Kids, Field.T, Field.TU, Field.TM, Field.Ff, Field.V, Field.DV, Field.AA]

/-- Table 228. -/
def VariableTextField.DA : Entry where
  key := .name "DA"
  kinds := [.byteString]
  needs := [.required, .inheritable]
  prose := [0x9b218f3e]

/-- Table 228. -/
def VariableTextField.Q : Entry where
  key := .name "Q"
  kinds := [.integer]
  needs := [.optional, .inheritable]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  default := some (.value (.integer 0))
  prose := [0x64502e29, 0x22b9aaaa, 0x3a7939e3, 0x9d56587e, 0x0c17df4d]

/-- Table 228. -/
def VariableTextField.DS : Entry where
  key := .name "DS"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x51495324]

/-- Table 228. -/
def VariableTextField.RV : Entry where
  key := .name "RV"
  kinds := [.textString, .textStream]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x8cc9acf5]

/-- Table 228. -/
def VariableTextField : Table where
  number := "228"
  clause := "12.7.4.3"
  entries := [VariableTextField.DA, VariableTextField.Q, VariableTextField.DS, VariableTextField.RV]

/-- Table 230. -/
def CheckBoxRadioButtonField.Opt : Entry where
  key := .name "Opt"
  kinds := [(.arrayOf .textString)]
  needs := [.optional, .inheritable, .since ⟨1, 4⟩]
  prose := [0x2df05625, 0x07ae2ceb, 0x58573a92, 0xc71d30a2]

/-- Table 230. -/
def CheckBoxRadioButtonField : Table where
  number := "230"
  clause := "12.7.5.2.3"
  entries := [CheckBoxRadioButtonField.Opt]

/-- Table 232. -/
def TextField.MaxLen : Entry where
  key := .name "MaxLen"
  kinds := [.integer]
  needs := [.optional, .inheritable]
  prose := [0x9bc49ec5]

/-- Table 232. -/
def TextField : Table where
  number := "232"
  clause := "12.7.5.3"
  entries := [TextField.MaxLen]

/-- Table 234. -/
def ChoiceField.Opt : Entry where
  key := .name "Opt"
  kinds := [.array]
  needs := [.optional]
  prose := [0xb53a8b3b, 0x4226cac3, 0xa6566405]

/-- Table 234. -/
def ChoiceField.TI : Entry where
  key := .name "TI"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0xc2b87ebd]

/-- Table 234. -/
def ChoiceField.I : Entry where
  key := .name "I"
  kinds := [.array]
  needs := [.mayBeRequired (.fact .always), .optional, .since ⟨1, 4⟩]
  items := some { kind := some .integer }
  prose := [0x54cef9ee, 0x3c852db5, 0x12a085d3]

/-- Table 234. -/
def ChoiceField : Table where
  number := "234"
  clause := "12.7.5.4"
  entries := [ChoiceField.Opt, ChoiceField.TI, ChoiceField.I]

/-- Table 235. -/
def SignatureField.Lock : Entry where
  key := .name "Lock"
  kinds := [.dictionary]
  needs := [.optional, .indirect, .since ⟨1, 5⟩]
  refers := [.table "236"]
  prose := [0xfcbc58bd, 0x9c036cf7]

/-- Table 235. -/
def SignatureField.SV : Entry where
  key := .name "SV"
  kinds := [.dictionary]
  needs := [.optional, .indirect, .since ⟨1, 5⟩]
  refers := [.table "237"]
  prose := [0xbe8fd690]

/-- Table 235. -/
def SignatureField : Table where
  number := "235"
  clause := "12.7.5.5"
  entries := [SignatureField.Lock, SignatureField.SV]

/-- Table 236. -/
def SignatureFieldLock.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SigFieldLock") }]
  isClosed := true

/-- Table 236. -/
def SignatureFieldLock.Action : Entry where
  key := .name "Action"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "All") }, { object := (.name "Include") }, { object := (.name "Exclude") }]
  isClosed := true
  prose := [0x6ad9a71d, 0xefb29edc, 0xfac1911c, 0x2a20f209]

/-- Table 236. -/
def SignatureFieldLock.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.requiredIf (.is "Action" [(.name "Include"), (.name "Exclude")])]
  items := some { kind := some .textString }
  prose := [0x154525b1]

/-- Table 236. -/
def SignatureFieldLock.P : Entry where
  key := .name "P"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  isClosed := true
  refers := [.clause "12.8.4.3", .clause "12.8.5"]
  prose := [0xab6dda07, 0xa7033334, 0xa212ab98, 0xa253ed51, 0xf858dab0, 0x131c3db8, 0x0b4d7401, 0x0b9e8641, 0x3609bd1d, 0x99382b96,
    0x77c41270]

/-- Table 236. -/
def SignatureFieldLock : Table where
  number := "236"
  clause := "12.7.5.5"
  entries := [SignatureFieldLock.Type, SignatureFieldLock.Action, SignatureFieldLock.Fields, SignatureFieldLock.P]

/-- Table 237. -/
def SignatureSeedValue.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SV") }]
  isClosed := true

/-- Table 237. -/
def SignatureSeedValue.Ff : Entry where
  key := .name "Ff"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x2e688ec6, 0x879d45a7, 0x61ef3e84, 0xefe83953, 0xd3929624]

/-- Table 237. -/
def SignatureSeedValue.Filter : Entry where
  key := .name "Filter"
  kinds := [.name]
  needs := [.optional]
  prose := [0x89fcd092, 0xfcaeecb9, 0x778d16e4, 0xc8b6e517]

/-- Table 237. -/
def SignatureSeedValue.SubFilter : Entry where
  key := .name "SubFilter"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .name }
  prose := [0xb5312191, 0x063cad54, 0xe9cfcaee, 0x4ae03ada, 0xc692c4bd]

/-- Table 237. -/
def SignatureSeedValue.DigestMethod : Entry where
  key := .name "DigestMethod"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 7⟩]
  values := [{ object := (.name "SHA1"), deprecated := some ⟨2, 0⟩ }, { object := (.name "SHA256") }, { object := (.name "SHA384") },
    { object := (.name "SHA512") }, { object := (.name "RIPEMD160") }]
  isClosed := true
  items := some { kind := some .name }
  default := some (.viewers)
  prose := [0x225dfd3a, 0x6bcd25f5, 0x3c458675]

/-- Table 237. -/
def SignatureSeedValue.V : Entry where
  key := .name "V"
  kinds := [.integer]
  needs := [.optional]
  prose := [0xe9bb7a0d, 0xaa73fbb6, 0xfda92b40, 0xddac171e, 0x47f0b774]

/-- Table 237. -/
def SignatureSeedValue.Cert : Entry where
  key := .name "Cert"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "238"]
  prose := [0x5165f64c]

/-- Table 237. -/
def SignatureSeedValue.Reasons : Entry where
  key := .name "Reasons"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .textString }
  refers := [.table "255"]
  prose := [0x92849d27, 0xb7cfa329, 0xab64570c, 0x0f7d3aa9, 0xdb4c4e5b]

/-- Table 237. -/
def SignatureSeedValue.MDP : Entry where
  key := .name "MDP"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.clause "12.8", .table "257"]
  prose := [0x16dda297, 0x1f246d1f, 0xfc282ac2, 0x80842969]

/-- Table 237. -/
def SignatureSeedValue.TimeStamp : Entry where
  key := .name "TimeStamp"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 6⟩]
  prose := [0xe426cf35, 0xaef0600a, 0x849aec0f, 0x532e8130]

/-- Table 237. -/
def SignatureSeedValue.LegalAttestation : Entry where
  key := .name "LegalAttestation"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  items := some { kind := some .textString }
  refers := [.clause "12.8.7"]
  prose := [0xd4ee6b2b, 0xc58ec116]

/-- Table 237. -/
def SignatureSeedValue.AddRevInfo : Entry where
  key := .name "AddRevInfo"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.value (.boolean false))
  prose := [0xec564f45, 0x36208f6b, 0xe7fc534f, 0x8f529478, 0x48cee5a8, 0x69f3422a, 0x36a2eebe, 0x1a1fc023, 0x8a80053e, 0x98e5e029]

/-- Table 237. -/
def SignatureSeedValue.LockDocument : Entry where
  key := .name "LockDocument"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "true") }, { object := (.name "false") }, { object := (.name "auto") }]
  isClosed := true
  default := some (.value (.name "auto"))
  prose := [0x42866f68, 0xa2f9e2c6, 0xc2b160ba, 0x57f2078a, 0x331f8583, 0x482cb33e, 0x3fc4d965]

/-- Table 237. -/
def SignatureSeedValue.AppearanceFilter : Entry where
  key := .name "AppearanceFilter"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x41fca57d, 0x94da25cf, 0x0ac527e9]

/-- Table 237. -/
def SignatureSeedValue : Table where
  number := "237"
  clause := "12.7.5.5"
  entries := [SignatureSeedValue.Type, SignatureSeedValue.Ff, SignatureSeedValue.Filter, SignatureSeedValue.SubFilter,
    SignatureSeedValue.DigestMethod, SignatureSeedValue.V, SignatureSeedValue.Cert, SignatureSeedValue.Reasons, SignatureSeedValue.MDP,
    SignatureSeedValue.TimeStamp, SignatureSeedValue.LegalAttestation, SignatureSeedValue.AddRevInfo, SignatureSeedValue.LockDocument,
    SignatureSeedValue.AppearanceFilter]

/-- Table 238. -/
def CertificateSeedValue.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SVCert") }]
  isClosed := true

/-- Table 238. -/
def CertificateSeedValue.Ff : Entry where
  key := .name "Ff"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x2e688ec6, 0x5292bf9c, 0xab5fb6a6, 0x8e519d12]

/-- Table 238. -/
def CertificateSeedValue.Subject : Entry where
  key := .name "Subject"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString }
  prose := [0x86839cf9, 0x274cb5c5, 0xc58ec116]

/-- Table 238. -/
def CertificateSeedValue.SignaturePolicyOID : Entry where
  key := .name "SignaturePolicyOID"
  kinds := [.asciiString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x33757efc]

/-- Table 238. -/
def CertificateSeedValue.SignaturePolicyHashValue : Entry where
  key := .name "SignaturePolicyHashValue"
  kinds := [.string]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x415b20cc]

/-- Table 238. -/
def CertificateSeedValue.SignaturePolicyHashAlgorithm : Entry where
  key := .name "SignaturePolicyHashAlgorithm"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "260"]
  prose := [0x709e09c0, 0x2a447648]

/-- Table 238. -/
def CertificateSeedValue.SignaturePolicyCommitmentType : Entry where
  key := .name "SignaturePolicyCommitmentType"
  kinds := [(.arrayOf .asciiString)]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x92488b8d, 0xfae41193]

/-- Table 238. -/
def CertificateSeedValue.SubjectDN : Entry where
  key := .name "SubjectDN"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨1, 7⟩]
  items := some { kind := some .dictionary }
  prose := [0x870906c3, 0xbf501977, 0x0963ab65, 0x71bcff4c, 0x5917b723, 0xbe3c5e20, 0x04c82c87, 0xd9840669, 0x64e4c252, 0x56f0ca2f,
    0x55a28c3c]

/-- Table 238. -/
def CertificateSeedValue.KeyUsage : Entry where
  key := .name "KeyUsage"
  kinds := [(.arrayOf .asciiString)]
  needs := [.optional, .since ⟨1, 7⟩]
  items := some { kind := some .asciiString }
  prose := [0x6c14c90d, 0x3a469451, 0x0dba50fa, 0x6721136f, 0x9d4584e6, 0x950bcaad, 0xd4ceedb9, 0xe916a000, 0x15747fb5, 0xf80db1c9,
    0xc7cd8d24, 0x6aa5b2dd, 0xa2ec2f61, 0xaed48dfc, 0xc58ec116]

/-- Table 238. -/
def CertificateSeedValue.Issuer : Entry where
  key := .name "Issuer"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString }
  prose := [0xa537eacf, 0x985f277c, 0xc58ec116, 0x7b24a73a]

/-- Table 238. -/
def CertificateSeedValue.OID : Entry where
  key := .name "OID"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString }
  prose := [0xc14248d5, 0x6f9651cb, 0xf57d550a, 0x5c4609c2, 0xc58ec116]

/-- Table 238. -/
def CertificateSeedValue.URL : Entry where
  key := .name "URL"
  kinds := [.asciiString]
  needs := [.optional]
  prose := [0x83b89e4c]

/-- Table 238. -/
def CertificateSeedValue.URLType : Entry where
  key := .name "URLType"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 7⟩]
  values := [{ object := (.name "Browser") }]
  default := some (.value (.name "Browser"))
  prose := [0x100753e4, 0xf57f627b, 0xf14cad3e, 0x83cda900, 0x37393722, 0x18538964]

/-- Table 238. -/
def CertificateSeedValue : Table where
  number := "238"
  clause := "12.7.5.5"
  entries := [CertificateSeedValue.Type, CertificateSeedValue.Ff, CertificateSeedValue.Subject, CertificateSeedValue.SignaturePolicyOID,
    CertificateSeedValue.SignaturePolicyHashValue, CertificateSeedValue.SignaturePolicyHashAlgorithm,
    CertificateSeedValue.SignaturePolicyCommitmentType, CertificateSeedValue.SubjectDN, CertificateSeedValue.KeyUsage,
    CertificateSeedValue.Issuer, CertificateSeedValue.OID, CertificateSeedValue.URL, CertificateSeedValue.URLType]

/-- Table 239. -/
def SubmitFormAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "SubmitForm") }]
  isClosed := true

/-- Table 239. -/
def SubmitFormAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  refers := [.clause "7.11.5"]
  prose := [0x8c368e28]

/-- Table 239. -/
def SubmitFormAction.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.optional]
  refers := [.table "240", .table "227"]
  prose := [0xfd121647, 0x73e509e2, 0xc4b6b1f2, 0x081263cd, 0xedce9e64]

/-- Table 239. -/
def SubmitFormAction.Flags : Entry where
  key := .name "Flags"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "240"]
  prose := [0xb6e036a6]

/-- Table 239. -/
def SubmitFormAction.CharSet : Entry where
  key := .name "CharSet"
  kinds := [.string]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x10350c3d]

/-- Table 239. -/
def SubmitFormAction : Table where
  number := "239"
  clause := "12.7.6.2"
  entries := [SubmitFormAction.S, SubmitFormAction.F, SubmitFormAction.Fields, SubmitFormAction.Flags, SubmitFormAction.CharSet]

/-- Table 241. -/
def ResetFormAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "ResetForm") }]
  isClosed := true

/-- Table 241. -/
def ResetFormAction.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.optional]
  refers := [.table "242"]
  prose := [0x07a4936e, 0x73e509e2, 0xc4b6b1f2, 0x465a063c]

/-- Table 241. -/
def ResetFormAction.Flags : Entry where
  key := .name "Flags"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "242"]
  prose := [0x6e06ec52]

/-- Table 241. -/
def ResetFormAction : Table where
  number := "241"
  clause := "12.7.6.3"
  entries := [ResetFormAction.S, ResetFormAction.Fields, ResetFormAction.Flags]

/-- Table 243. -/
def ImportDataAction.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "ImportData") }]
  isClosed := true

/-- Table 243. -/
def ImportDataAction.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0x463ce4cd]

/-- Table 243. -/
def ImportDataAction : Table where
  number := "243"
  clause := "12.7.6.4"
  entries := [ImportDataAction.S, ImportDataAction.F]

/-- Table 244. -/
def FdfTrailer.Root : Entry where
  key := .name "Root"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  refers := [.clause "12.7.8.3"]
  prose := [0x8ba804e5]

/-- Table 244. -/
def FdfTrailer : Table where
  number := "244"
  clause := "12.7.8.2.4"
  entries := [FdfTrailer.Root]

/-- Table 245. -/
def FdfCatalog.Version : Entry where
  key := .name "Version"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "12.7.8.2.2"]
  prose := [0x350934ce, 0xbf92469e, 0x9ca85a27]

/-- Table 245. -/
def FdfCatalog.FDF : Entry where
  key := .name "FDF"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.table "246"]
  prose := [0x1986c508]

/-- Table 245. -/
def FdfCatalog : Table where
  number := "245"
  clause := "12.7.8.3.1"
  entries := [FdfCatalog.Version, FdfCatalog.FDF]

/-- Table 246. -/
def Fdf.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.optional]
  prose := [0x7b7b3c7e]

/-- Table 246. -/
def Fdf.ID : Entry where
  key := .name "ID"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString, count := some 2 }
  refers := [.clause "14.4", .clause "7.5.5"]
  prose := [0xd1817fed]

/-- Table 246. -/
def Fdf.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.clause "12.7.8.3.2", .clause "12.7.8.3"]
  prose := [0x2e866c17, 0xd026ac22]

/-- Table 246. -/
def Fdf.Status : Entry where
  key := .name "Status"
  kinds := [.pdfDocString]
  needs := [.optional]
  refers := [.clause "12.7.6.2"]
  prose := [0x3a5ed2ab, 0xb1a2d99c, 0xd026ac22]

/-- Table 246. -/
def Fdf.Pages : Entry where
  key := .name "Pages"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 3⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "12.7.8.3.3"]
  prose := [0x4e5d1750, 0xc022e5a3]

/-- Table 246. -/
def Fdf.Encoding : Entry where
  key := .name "Encoding"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 3⟩]
  default := some (.value (.name "PDFDocEncoding"))
  refers := [.table "249"]
  prose := [0x75774de5, 0xe0ce92d4]

/-- Table 246. -/
def Fdf.Annots : Entry where
  key := .name "Annots"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 3⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "12.7.8.3.4", .clause "12.7.8.3", .table "171"]
  prose := [0xffae4d23, 0xb0bd7012]

/-- Table 246. -/
def Fdf.Differences : Entry where
  key := .name "Differences"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "7.5.6", .clause "12.7.6.2", .clause "12.8"]
  prose := [0xa24d2df8, 0x5461f26d, 0xdf0cc51e, 0x63d3ba7d, 0xdb8b1596, 0x123d9f40, 0x1127be47]

/-- Table 246. -/
def Fdf.Target : Entry where
  key := .name "Target"
  kinds := [.string]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0xa5acff9b, 0x4e71f482]

/-- Table 246. -/
def Fdf.EmbeddedFDFs : Entry where
  key := .name "EmbeddedFDFs"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  items := some { kind := some .fileSpecification }
  refers := [.clause "7.11", .clause "7.11.4"]
  prose := [0x74a33846]

/-- Table 246. -/
def Fdf.JavaScript : Entry where
  key := .name "JavaScript"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.table "248"]
  prose := [0xd31f81e2]

/-- Table 246. -/
def Fdf : Table where
  number := "246"
  clause := "12.7.8.3.1"
  entries := [Fdf.F, Fdf.ID, Fdf.Fields, Fdf.Status, Fdf.Pages, Fdf.Encoding, Fdf.Annots, Fdf.Differences, Fdf.Target, Fdf.EmbeddedFDFs,
    Fdf.JavaScript]

/-- Table 247. -/
def EncryptedFdfFile.EncryptionRevision : Entry where
  key := .name "EncryptionRevision"
  kinds := [.integer]
  needs := [.requiredIf (.fact .documentIsEncrypted), .deprecated ⟨2, 0⟩]
  values := [{ object := (.integer 1) }]
  isClosed := true
  prose := [0x0972164e]

/-- Table 247. -/
def EncryptedFdfFile : Table where
  number := "247"
  clause := "12.7.8.3.1"
  entries := [EncryptedFdfFile.EncryptionRevision]

/-- Table 248. -/
def FdfEcmaScript.Before : Entry where
  key := .name "Before"
  kinds := [.textString, .textStream]
  needs := [.optional]
  prose := [0x8b1d6984]

/-- Table 248. -/
def FdfEcmaScript.After : Entry where
  key := .name "After"
  kinds := [.textString, .textStream]
  needs := [.optional]
  prose := [0x9a696ace]

/-- Table 248. -/
def FdfEcmaScript.AfterPermsReady : Entry where
  key := .name "AfterPermsReady"
  kinds := [.textString, .textStream]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.clause "12.8.2.3"]
  prose := [0x2e268d75]

/-- Table 248. -/
def FdfEcmaScript.Doc : Entry where
  key := .name "Doc"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "7.7.4"]
  prose := [0xcf3c87c5, 0x815a455f, 0xc74490ac, 0x82cc23ba]

/-- Table 248. -/
def FdfEcmaScript : Table where
  number := "248"
  clause := "12.7.8.3.1"
  entries := [FdfEcmaScript.Before, FdfEcmaScript.After, FdfEcmaScript.AfterPermsReady, FdfEcmaScript.Doc]

/-- Table 249. -/
def FdfField.Kids : Entry where
  key := .name "Kids"
  kinds := [.array]
  needs := [.optional]
  prose := [0xb61a3555, 0xec4cb572]

/-- Table 249. -/
def FdfField.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.required]
  refers := [.clause "12.7.4.2"]
  prose := [0x1ab8461e]

/-- Table 249. -/
def FdfField.V : Entry where
  key := .name "V"
  kinds := [.any]
  needs := [.optional]
  refers := [.clause "12.7.5"]
  prose := [0x921be7d9]

/-- Table 249. -/
def FdfField.Ff : Entry where
  key := .name "Ff"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "227", .table "229", .table "231", .table "233"]
  prose := [0x0b29aad8, 0x08a5c638, 0x3ba18e5e]

/-- Table 249. -/
def FdfField.SetFf : Entry where
  key := .name "SetFf"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x2f7b52e9, 0x1c0ff502, 0xa15dfa6c]

/-- Table 249. -/
def FdfField.ClrFf : Entry where
  key := .name "ClrFf"
  kinds := [.integer]
  needs := [.optional]
  prose := [0xce210562, 0x2cad723c, 0x678ae294, 0xa15dfa6c]

/-- Table 249. -/
def FdfField.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.5.3"]
  prose := [0x413589b6, 0x019af431, 0x4ad9364f]

/-- Table 249. -/
def FdfField.SetF : Entry where
  key := .name "SetF"
  kinds := [.integer]
  needs := [.optional]
  prose := [0xf84edbc1, 0x6b7a0513, 0xc92f36c2]

/-- Table 249. -/
def FdfField.ClrF : Entry where
  key := .name "ClrF"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x84bd9f42, 0x64310e31, 0xdcec98cf, 0xc92f36c2]

/-- Table 249. -/
def FdfField.AP : Entry where
  key := .name "AP"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "12.7.5.2.2", .table "170"]
  prose := [0x55007e8d, 0xba68b185]

/-- Table 249. -/
def FdfField.APRef : Entry where
  key := .name "APRef"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.table "170", .table "253"]
  prose := [0xd1b4c8b9, 0x99a46f72, 0x3ec7750e]

/-- Table 249. -/
def FdfField.IF : Entry where
  key := .name "IF"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩, .onlyIf (.fact .isButtonField)]
  refers := [.table "250"]
  prose := [0x5c7485e2]

/-- Table 249. -/
def FdfField.Opt : Entry where
  key := .name "Opt"
  kinds := [.array]
  needs := [.requiredIf (.fact .isChoiceField), .onlyIf (.fact .isChoiceField)]
  refers := [.clause "12.7.4.3"]
  prose := [0xb53a8b3b, 0x3b1d9d09, 0x16010d68, 0xfeceb7bb]

/-- Table 249. -/
def FdfField.A : Entry where
  key := .name "A"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "12.6"]
  prose := [0xbdbb7c7a]

/-- Table 249. -/
def FdfField.AA : Entry where
  key := .name "AA"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "12.6.3"]
  prose := [0x6b07448b]

/-- Table 249. -/
def FdfField.RV : Entry where
  key := .name "RV"
  kinds := [.textString, .textStream]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x84e0007f]

/-- Table 249. -/
def FdfField : Table where
  number := "249"
  clause := "12.7.8.3.2"
  entries := [FdfField.Kids, FdfField.T, FdfField.V, FdfField.Ff, FdfField.SetFf, FdfField.ClrFf, FdfField.F, FdfField.SetF, FdfField.ClrF,
    FdfField.AP, FdfField.APRef, FdfField.IF, FdfField.Opt, FdfField.A, FdfField.AA, FdfField.RV]

/-- Table 250. -/
def IconFit.SW : Entry where
  key := .name "SW"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "A") }, { object := (.name "B") }, { object := (.name "S") }, { object := (.name "N") }]
  default := some (.value (.name "A"))
  prose := [0x40ef91c0, 0x87cfbc1e, 0xa3435008, 0x697dbe62, 0xc9fe58c9]

/-- Table 250. -/
def IconFit.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  default := some (.value (.name "P"))
  prose := [0x7f3ac248, 0x70831431, 0xb52f99f7, 0x28c86f58]

/-- Table 250. -/
def IconFit.A : Entry where
  key := .name "A"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2, range := some (0.0, 1.0) }
  default := some (.value (.array [(.real 0.5), (.real 0.5)]))
  prose := [0xd3728b90, 0x2886ff26, 0xe7217eb5, 0xe1097f55]

/-- Table 250. -/
def IconFit.FB : Entry where
  key := .name "FB"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 5⟩]
  default := some (.value (.boolean false))
  prose := [0x3b1c54e4]

/-- Table 250. -/
def IconFit : Table where
  number := "250"
  clause := "12.7.8.3.2"
  entries := [IconFit.SW, IconFit.S, IconFit.A, IconFit.FB]

/-- Table 251. -/
def FdfPage.Templates : Entry where
  key := .name "Templates"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .dictionary }
  refers := [.table "252"]
  prose := [0xcd68d337]

/-- Table 251. -/
def FdfPage.Info : Entry where
  key := .name "Info"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xa263a9f2]

/-- Table 251. -/
def FdfPage : Table where
  number := "251"
  clause := "12.7.8.3.3"
  entries := [FdfPage.Templates, FdfPage.Info]

/-- Table 252. -/
def FdfTemplate.TRef : Entry where
  key := .name "TRef"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.table "253"]
  prose := [0x13857810]

/-- Table 252. -/
def FdfTemplate.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.table "249"]
  prose := [0x5292953e]

/-- Table 252. -/
def FdfTemplate.Rename : Entry where
  key := .name "Rename"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x0b605e0a, 0x045c8f76, 0xa8990049, 0x1bc12544, 0xbad8a0e9]

/-- Table 252. -/
def FdfTemplate : Table where
  number := "252"
  clause := "12.7.8.3.3"
  entries := [FdfTemplate.TRef, FdfTemplate.Fields, FdfTemplate.Rename]

/-- Table 253. -/
def FdfNamedPageReference.Name : Entry where
  key := .name "Name"
  kinds := [.string]
  needs := [.required]
  prose := [0xf727358c]

/-- Table 253. -/
def FdfNamedPageReference.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.optional]
  prose := [0x47538d31, 0x434fbd66]

/-- Table 253. -/
def FdfNamedPageReference : Table where
  number := "253"
  clause := "12.7.8.3.3"
  entries := [FdfNamedPageReference.Name, FdfNamedPageReference.F]

/-- Table 254. -/
def FdfAnnotation.Page : Entry where
  key := .name "Page"
  kinds := [.integer]
  needs := [.required]
  prose := [0x0efbbe7d]

/-- Table 254. -/
def FdfAnnotation : Table where
  number := "254"
  clause := "12.7.8.3.4"
  entries := [FdfAnnotation.Page]

/-- Table 255. -/
def Signature.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optionalIf (.is "Type" [.name "Sig"]), .requiredIf (.is "Type" [.name "DocTimeStamp"])]
  values := [{ object := (.name "Sig") }, { object := (.name "DocTimeStamp") }]
  isClosed := true
  default := some (.value (.name "Sig"))

/-- Table 255. -/
def Signature.Filter : Entry where
  key := .name "Filter"
  kinds := [.name]
  needs := [.required]
  prose := [0x80c5294d, 0x3bf683a7, 0x6c84dff9, 0x362089dd, 0x7dc33e4f, 0x9efecfb6]

/-- Table 255. -/
def Signature.SubFilter : Entry where
  key := .name "SubFilter"
  kinds := [.name]
  needs := [.optional]
  refers := [.clause "12.8.3", .clause "12.8.5"]
  prose := [0x53353d3d, 0xe8799cd5, 0x43ed0f8b, 0x588f3b81, 0x3cb8622d, 0xb23613f0, 0xeadf2088, 0x44c26609, 0x54bb677c]

/-- Table 255. -/
def Signature.Contents : Entry where
  key := .name "Contents"
  kinds := [.byteString]
  needs := [.required]
  refers := [.clause "7.3.4.3", .clause "7.3.4"]
  prose := [0x92a7239a, 0xc6d9e9d4, 0x01ce05d6, 0x8d6e6c64, 0x1fcdcd5d, 0xcc986de4]

/-- Table 255. -/
def Signature.Cert : Entry where
  key := .name "Cert"
  kinds := [.byteString, .array]
  needs := [.requiredIf (.is "SubFilter" [(.name "adbe.x509.rsa_sha1")])]
  items := some { kind := some .byteString }
  prose := [0xeb8e97a2, 0xaa69c209, 0x88e5aa99, 0x6da341e8]

/-- Table 255. -/
def Signature.ByteRange : Entry where
  key := .name "ByteRange"
  kinds := [.array]
  needs := [.requiredIf (.fact .isFieldOrUsageSignature), .direct]
  prose := [0x98bec316, 0x7eafb744, 0x8742f7d7, 0x2d0de409]

/-- Table 255. -/
def Signature.Reference : Entry where
  key := .name "Reference"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 5⟩]
  items := some { kind := some .dictionary }
  refers := [.table "256"]
  prose := [0x58b9c5d5, 0x6cd8908c]

/-- Table 255. -/
def Signature.Changes : Entry where
  key := .name "Changes"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .integer, count := some 3 }
  prose := [0xee9858d8, 0x3e3399a0, 0x9553a66a, 0x6cd8908c]

/-- Table 255. -/
def Signature.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x1e4b10d9, 0x2e19c6a6, 0xeba99577]

/-- Table 255. -/
def Signature.M : Entry where
  key := .name "M"
  kinds := [.date]
  needs := [.optional]
  prose := [0x3c5aa086, 0xb7d5207c, 0xc2e8ac6a, 0xeba99577]

/-- Table 255. -/
def Signature.Location : Entry where
  key := .name "Location"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x06da6b05, 0xeba99577]

/-- Table 255. -/
def Signature.Reason : Entry where
  key := .name "Reason"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x768ea517, 0xeba99577]

/-- Table 255. -/
def Signature.ContactInfo : Entry where
  key := .name "ContactInfo"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x0199b505, 0xeba99577]

/-- Table 255. -/
def Signature.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0xdbbf1a5f, 0x371564c4]

/-- Table 255. -/
def Signature.V : Entry where
  key := .name "V"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 5⟩]
  default := some (.value (.integer 0))
  prose := [0xdc7f84b2, 0x480abd2a, 0x19b8ecd4, 0x7d317624]

/-- Table 255. -/
def Signature.Prop_Build : Entry where
  key := .name "Prop_Build"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0xe4819f39, 0x8ea8d16d]

/-- Table 255. -/
def Signature.Prop_AuthTime : Entry where
  key := .name "Prop_AuthTime"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0xe7132dbb, 0x906d713e, 0x6cd8908c]

/-- Table 255. -/
def Signature.Prop_AuthType : Entry where
  key := .name "Prop_AuthType"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 5⟩]
  values := [{ object := (.name "PIN") }, { object := (.name "Password") }, { object := (.name "Fingerprint") }]
  isClosed := true
  prose := [0x6dbadea2, 0x6cd8908c]

/-- Table 255. -/
def Signature : Table where
  number := "255"
  clause := "12.8.1"
  entries := [Signature.Type, Signature.Filter, Signature.SubFilter, Signature.Contents, Signature.Cert, Signature.ByteRange,
    Signature.Reference, Signature.Changes, Signature.Name, Signature.M, Signature.Location, Signature.Reason, Signature.ContactInfo,
    Signature.R, Signature.V, Signature.Prop_Build, Signature.Prop_AuthTime, Signature.Prop_AuthType]

/-- Table 256. -/
def SignatureReference.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SigRef") }]
  isClosed := true

/-- Table 256. -/
def SignatureReference.TransformMethod : Entry where
  key := .name "TransformMethod"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "DocMDP") }, { object := (.name "UR"), deprecated := some ⟨2, 0⟩ }, { object := (.name "FieldMDP") }]
  isClosed := true
  refers := [.clause "12.8.2", .clause "12.8.2.2", .clause "12.8.2.3", .clause "12.8.2.4"]
  prose := [0x1862ac90, 0xb6c5fdfd, 0x684123cc, 0x5fd1f75f]

/-- Table 256. -/
def SignatureReference.TransformParams : Entry where
  key := .name "TransformParams"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x99d1aaed, 0x0c3345be, 0x158b7592]

/-- Table 256. -/
def SignatureReference.Data : Entry where
  key := .name "Data"
  kinds := [.any]
  needs := [.requiredIf (.is "TransformMethod" [(.name "FieldMDP")]), .indirect]
  prose := [0xaabd93c5, 0x2263ccd8]

/-- Table 256. -/
def SignatureReference.DigestMethod : Entry where
  key := .name "DigestMethod"
  kinds := [.name]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  values := [{ object := (.name "MD5") }, { object := (.name "SHA1") }, { object := (.name "SHA256") }, { object := (.name "SHA384") },
    { object := (.name "SHA512") }, { object := (.name "RIPEMD160") }]
  isClosed := true
  prose := [0xb05e0248, 0x9268e2a5]

/-- Table 256. -/
def SignatureReference : Table where
  number := "256"
  clause := "12.8.1"
  entries := [SignatureReference.Type, SignatureReference.TransformMethod, SignatureReference.TransformParams, SignatureReference.Data,
    SignatureReference.DigestMethod]

/-- Table 257. -/
def DocMdpParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "TransformParams") }]
  isClosed := true

/-- Table 257. -/
def DocMdpParameters.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  isClosed := true
  default := some (.value (.integer 2))
  refers := [.clause "12.8.4.3", .clause "12.8.5"]
  prose := [0xab6dda07, 0xa7033334, 0xbcd07542, 0xa253ed51, 0xfde0291e]

/-- Table 257. -/
def DocMdpParameters.V : Entry where
  key := .name "V"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "1.2") }]
  isClosed := true
  default := some (.value (.name "1.2"))
  prose := [0x494fc0b1]

/-- Table 257. -/
def DocMdpParameters : Table where
  number := "257"
  clause := "12.8.2.2.2"
  entries := [DocMdpParameters.Type, DocMdpParameters.P, DocMdpParameters.V]

/-- Table 258. -/
def UsageRightsParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "TransformParams") }]
  isClosed := true

/-- Table 258. -/
def UsageRightsParameters.Document : Entry where
  key := .name "Document"
  kinds := [.array]
  needs := [.optional]
  values := [{ object := (.name "FullSave") }]
  isClosed := true
  items := some { kind := some .name }
  prose := [0xb42d09d1, 0x92efba81, 0x879385e8, 0xb8fc00dd, 0x7ad3416b, 0x1e61f8e9]

/-- Table 258. -/
def UsageRightsParameters.Msg : Entry where
  key := .name "Msg"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x46620a31]

/-- Table 258. -/
def UsageRightsParameters.V : Entry where
  key := .name "V"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "2.2") }]
  isClosed := true
  default := some (.value (.name "2.2"))
  prose := [0x02e77f2e, 0xe7bb9caf]

/-- Table 258. -/
def UsageRightsParameters.Annots : Entry where
  key := .name "Annots"
  kinds := [.array]
  needs := [.optional]
  values := [{ object := (.name "Create") }, { object := (.name "Delete") }, { object := (.name "Modify") }, { object := (.name "Copy") },
    { object := (.name "Import") }, { object := (.name "Export") }, { object := (.name "Online") }, { object := (.name "SummaryView") }]
  isClosed := true
  items := some { kind := some .name }
  refers := [.table "263"]
  prose := [0x0f483680, 0x2ad53747, 0x4ff65faa, 0xb9cdc319, 0x6b20209d]

/-- Table 258. -/
def UsageRightsParameters.Form : Entry where
  key := .name "Form"
  kinds := [.array]
  needs := [.optional]
  values := [{ object := (.name "Add") }, { object := (.name "Delete") }, { object := (.name "FillIn") }, { object := (.name "Import") },
    { object := (.name "Export") }, { object := (.name "SubmitStandalone") }, { object := (.name "SpawnTemplate") },
    { object := (.name "BarcodePlaintext") }, { object := (.name "Online") }]
  isClosed := true
  items := some { kind := some .name }
  prose := [0xe099a452, 0xd1439607, 0xd6f4be92, 0x3100d5d8, 0x70e1e94f, 0x33ebb494, 0x2faf5b84, 0x306ab80d, 0x20ff13c4, 0xa7891328,
    0xae650254, 0x9acba245]

/-- Table 258. -/
def UsageRightsParameters.Signature : Entry where
  key := .name "Signature"
  kinds := [.array]
  needs := [.optional]
  values := [{ object := (.name "Modify") }]
  isClosed := true
  items := some { kind := some .name }
  prose := [0x9761cdf8, 0x5e3f1a1b]

/-- Table 258. -/
def UsageRightsParameters.EF : Entry where
  key := .name "EF"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "Create") }, { object := (.name "Delete") }, { object := (.name "Modify") }, { object := (.name "Import") }]
  isClosed := true
  items := some { kind := some .name }
  prose := [0x5602ea0b, 0x5d0d187e]

/-- Table 258. -/
def UsageRightsParameters.P : Entry where
  key := .name "P"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.boolean false))
  prose := [0x568a35aa]

/-- Table 258. -/
def UsageRightsParameters : Table where
  number := "258"
  clause := "12.8.2.3"
  entries := [UsageRightsParameters.Type, UsageRightsParameters.Document, UsageRightsParameters.Msg, UsageRightsParameters.V,
    UsageRightsParameters.Annots, UsageRightsParameters.Form, UsageRightsParameters.Signature, UsageRightsParameters.EF,
    UsageRightsParameters.P]

/-- Table 259. -/
def FieldMdpParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "TransformParams") }]
  isClosed := true

/-- Table 259. -/
def FieldMdpParameters.Action : Entry where
  key := .name "Action"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "All") }, { object := (.name "Include") }, { object := (.name "Exclude") }]
  isClosed := true
  prose := [0xd84ebbd9, 0x1faaf354, 0x7b69f66d, 0x17e1c4b4]

/-- Table 259. -/
def FieldMdpParameters.Fields : Entry where
  key := .name "Fields"
  kinds := [.array]
  needs := [.requiredIf (.is "Action" [(.name "Include"), (.name "Exclude")])]
  items := some { kind := some .textString }
  refers := [.clause "12.7.4.2"]
  prose := [0xf23408da]

/-- Table 259. -/
def FieldMdpParameters.V : Entry where
  key := .name "V"
  kinds := [.name]
  needs := [.optional, .requiredIf (.from ⟨1, 5⟩)]
  default := some (.value (.name "1.2"))
  prose := [0xfc21fdb3, 0x55d72327]

/-- Table 259. -/
def FieldMdpParameters : Table where
  number := "259"
  clause := "12.8.2.4"
  entries := [FieldMdpParameters.Type, FieldMdpParameters.Action, FieldMdpParameters.Fields, FieldMdpParameters.V]

/-- Table 261. -/
def DocumentSecurityStore.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "DSS") }]
  isClosed := true

/-- Table 261. -/
def DocumentSecurityStore.VRI : Entry where
  key := .name "VRI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.8.4.4"]
  prose := [0x04517b61, 0xde491c75]

/-- Table 261. -/
def DocumentSecurityStore.Certs : Entry where
  key := .name "Certs"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0xebe410bf, 0xcf30cf69]

/-- Table 261. -/
def DocumentSecurityStore.OCSPs : Entry where
  key := .name "OCSPs"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0xba2de99c, 0x58771915]

/-- Table 261. -/
def DocumentSecurityStore.CRLs : Entry where
  key := .name "CRLs"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0x9098d115, 0xc50abd1d]

/-- Table 261. -/
def DocumentSecurityStore : Table where
  number := "261"
  clause := "12.8.4.3"
  entries := [DocumentSecurityStore.Type, DocumentSecurityStore.VRI, DocumentSecurityStore.Certs, DocumentSecurityStore.OCSPs,
    DocumentSecurityStore.CRLs]
  prose := [0xa42cc504]

/-- Table 262. -/
def ValidationInformation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "VRI") }]
  isClosed := true

/-- Table 262. -/
def ValidationInformation.Cert : Entry where
  key := .name "Cert"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0xea8e5dfd, 0x23682993]

/-- Table 262. -/
def ValidationInformation.CRL : Entry where
  key := .name "CRL"
  kinds := [.array]
  needs := [.requiredIf (.fact .signatureHasCrl), .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0x6674b629, 0xac873f0d]

/-- Table 262. -/
def ValidationInformation.OCSP : Entry where
  key := .name "OCSP"
  kinds := [.array]
  needs := [.requiredIf (.fact .signatureHasOcsp), .since ⟨2, 0⟩]
  items := some { kind := some .stream, areIndirect := true }
  prose := [0xe8e71bc3, 0x76151955]

/-- Table 262. -/
def ValidationInformation.TU : Entry where
  key := .name "TU"
  kinds := [.date]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "7.9.4"]
  prose := [0x902e6a68, 0xa39a5d78]

/-- Table 262. -/
def ValidationInformation.TS : Entry where
  key := .name "TS"
  kinds := [.stream]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x3ba3cdd5]

/-- Table 262. -/
def ValidationInformation : Table where
  number := "262"
  clause := "12.8.4.4"
  entries := [ValidationInformation.Type, ValidationInformation.Cert, ValidationInformation.CRL, ValidationInformation.OCSP,
    ValidationInformation.TU, ValidationInformation.TS]

/-- Table 263. -/
def Permissions.DocMDP : Entry where
  key := .name "DocMDP"
  kinds := [.dictionary]
  needs := [.optional, .indirect]
  refers := [.table "255", .clause "12.8.2.2"]
  prose := [0x570c0963, 0x8ed6a5be, 0xb3ad8b79]

/-- Table 263. -/
def Permissions.UR3 : Entry where
  key := .name "UR3"
  kinds := [.dictionary]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "12.8.2.3"]
  prose := [0xce9a958a, 0x4852a16a, 0xb0366173, 0x9fcaf018]

/-- Table 263. -/
def Permissions : Table where
  number := "263"
  clause := "12.8.6"
  entries := [Permissions.DocMDP, Permissions.UR3]

/-- Table 264. -/
def LegalAttestation.JavaScriptActions : Entry where
  key := .name "JavaScriptActions"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.6.4.17"]
  prose := [0x49cf4794]

/-- Table 264. -/
def LegalAttestation.LaunchActions : Entry where
  key := .name "LaunchActions"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.6.4.6"]
  prose := [0x0dbdb134]

/-- Table 264. -/
def LegalAttestation.URIActions : Entry where
  key := .name "URIActions"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.6.4.8"]
  prose := [0x2d7ef240]

/-- Table 264. -/
def LegalAttestation.MovieActions : Entry where
  key := .name "MovieActions"
  kinds := [.integer]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "12.6.4.10"]
  prose := [0x77d3e28c]

/-- Table 264. -/
def LegalAttestation.SoundActions : Entry where
  key := .name "SoundActions"
  kinds := [.integer]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "12.6.4.9"]
  prose := [0xd148fe40]

/-- Table 264. -/
def LegalAttestation.HideAnnotationActions : Entry where
  key := .name "HideAnnotationActions"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.6.4.11"]
  prose := [0x29fe5c42]

/-- Table 264. -/
def LegalAttestation.GoToRemoteActions : Entry where
  key := .name "GoToRemoteActions"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.6.4.3"]
  prose := [0x36191b0e]

/-- Table 264. -/
def LegalAttestation.AlternateImages : Entry where
  key := .name "AlternateImages"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "8.9.5.4"]
  prose := [0xd9f258cb]

/-- Table 264. -/
def LegalAttestation.ExternalStreams : Entry where
  key := .name "ExternalStreams"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x7e36145b]

/-- Table 264. -/
def LegalAttestation.TrueTypeFonts : Entry where
  key := .name "TrueTypeFonts"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "9.6.3"]
  prose := [0x8bad21ee]

/-- Table 264. -/
def LegalAttestation.ExternalRefXobjects : Entry where
  key := .name "ExternalRefXobjects"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "8.10.4"]
  prose := [0x5301cb0c]

/-- Table 264. -/
def LegalAttestation.ExternalOPIdicts : Entry where
  key := .name "ExternalOPIdicts"
  kinds := [.integer]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.11.7"]
  prose := [0x973ecb7f]

/-- Table 264. -/
def LegalAttestation.NonEmbeddedFonts : Entry where
  key := .name "NonEmbeddedFonts"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "9.9"]
  prose := [0x1a43ac4e]

/-- Table 264. -/
def LegalAttestation.DevDepGS_OP : Entry where
  key := .name "DevDepGS_OP"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0x80a76f06]

/-- Table 264. -/
def LegalAttestation.DevDepGS_HT : Entry where
  key := .name "DevDepGS_HT"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0xefc2994e]

/-- Table 264. -/
def LegalAttestation.DevDepGS_TR : Entry where
  key := .name "DevDepGS_TR"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0xdadf73ff]

/-- Table 264. -/
def LegalAttestation.DevDepGS_UCR : Entry where
  key := .name "DevDepGS_UCR"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0xa3162f7e]

/-- Table 264. -/
def LegalAttestation.DevDepGS_BG : Entry where
  key := .name "DevDepGS_BG"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0x663494aa]

/-- Table 264. -/
def LegalAttestation.DevDepGS_FL : Entry where
  key := .name "DevDepGS_FL"
  kinds := [.integer]
  needs := [.optional]
  refers := [.table "57"]
  prose := [0x6d72103b]

/-- Table 264. -/
def LegalAttestation.Annotations : Entry where
  key := .name "Annotations"
  kinds := [.integer]
  needs := [.optional]
  refers := [.clause "12.5"]
  prose := [0xb2ee0d43]

/-- Table 264. -/
def LegalAttestation.OptionalContent : Entry where
  key := .name "OptionalContent"
  kinds := [.boolean]
  needs := [.optional]
  refers := [.clause "8.11"]
  prose := [0x5e099d83]

/-- Table 264. -/
def LegalAttestation.Attestation : Entry where
  key := .name "Attestation"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xec00d575]

/-- Table 264. -/
def LegalAttestation : Table where
  number := "264"
  clause := "12.8.7"
  entries := [LegalAttestation.JavaScriptActions, LegalAttestation.LaunchActions, LegalAttestation.URIActions,
    LegalAttestation.MovieActions, LegalAttestation.SoundActions, LegalAttestation.HideAnnotationActions,
    LegalAttestation.GoToRemoteActions, LegalAttestation.AlternateImages, LegalAttestation.ExternalStreams, LegalAttestation.TrueTypeFonts,
    LegalAttestation.ExternalRefXobjects, LegalAttestation.ExternalOPIdicts, LegalAttestation.NonEmbeddedFonts,
    LegalAttestation.DevDepGS_OP, LegalAttestation.DevDepGS_HT, LegalAttestation.DevDepGS_TR, LegalAttestation.DevDepGS_UCR,
    LegalAttestation.DevDepGS_BG, LegalAttestation.DevDepGS_FL, LegalAttestation.Annotations, LegalAttestation.OptionalContent,
    LegalAttestation.Attestation]

/-- Table 265. -/
def Viewport.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Viewport") }]
  isClosed := true

/-- Table 265. -/
def Viewport.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.required]
  refers := [.table "267"]
  prose := [0xa639be17, 0x881a3506, 0xc3085363, 0xb718feee]

/-- Table 265. -/
def Viewport.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x4085c4b8]

/-- Table 265. -/
def Viewport.Measure : Entry where
  key := .name "Measure"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "266"]
  prose := [0xb1e216ef]

/-- Table 265. -/
def Viewport.PtData : Entry where
  key := .name "PtData"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "272"]
  prose := [0x08637645]

/-- Table 265. -/
def Viewport : Table where
  number := "265"
  clause := "12.9.1"
  entries := [Viewport.Type, Viewport.BBox, Viewport.Name, Viewport.Measure, Viewport.PtData]

/-- Table 266. -/
def Measure.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Measure") }]
  isClosed := true

/-- Table 266. -/
def Measure.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "RL") }, { object := (.name "GEO"), since := some ⟨2, 0⟩ }]
  default := some (.value (.name "RL"))
  prose := [0xb39e3ac1, 0x8928dea8, 0x831cfec6]

/-- Table 266. -/
def Measure : Table where
  number := "266"
  clause := "12.9.1"
  entries := [Measure.Type, Measure.Subtype]

/-- Table 267. -/
def RectilinearMeasure.R : Entry where
  key := .name "R"
  kinds := [.textString]
  needs := [.required]
  prose := [0x2bc9aae8, 0x76b4770b, 0x1761b028]

/-- Table 267. -/
def RectilinearMeasure.X : Entry where
  key := .name "X"
  kinds := [.array]
  needs := [.required]
  refers := [.table "265"]
  prose := [0x5f91a31d, 0x61044337, 0xecf11262, 0x22ed3476]

/-- Table 267. -/
def RectilinearMeasure.Y : Entry where
  key := .name "Y"
  kinds := [.array]
  needs := [.requiredIf (.fact .scalesDiffer)]
  prose := [0xe9fb6dca, 0xabdbf228]

/-- Table 267. -/
def RectilinearMeasure.D : Entry where
  key := .name "D"
  kinds := [.array]
  needs := [.required]
  prose := [0x772a73a3, 0x1e0ceeb1, 0x6659d8a4]

/-- Table 267. -/
def RectilinearMeasure.A : Entry where
  key := .name "A"
  kinds := [.array]
  needs := [.required]
  prose := [0x6ef8bf68, 0x78a1ec0f, 0x37e9d86a]

/-- Table 267. -/
def RectilinearMeasure.T : Entry where
  key := .name "T"
  kinds := [.array]
  needs := [.optional]
  prose := [0xb0823adf, 0x6793f53c, 0x53c12ddc]

/-- Table 267. -/
def RectilinearMeasure.S : Entry where
  key := .name "S"
  kinds := [.array]
  needs := [.optional]
  prose := [0x9658c333, 0x66314a04, 0x5dde5f1a]

/-- Table 267. -/
def RectilinearMeasure.O : Entry where
  key := .name "O"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2 }
  refers := [.table "265"]
  prose := [0x68df9506, 0x6a228238, 0x11b907be]

/-- Table 267. -/
def RectilinearMeasure.CYX : Entry where
  key := .name "CYX"
  kinds := [.number]
  needs := [.optional, .onlyIf (.has "Y")]
  prose := [0xef88fdb7, 0x62696337, 0x3fee84a3]

/-- Table 267. -/
def RectilinearMeasure : Table where
  number := "267"
  clause := "12.9.1"
  entries := [RectilinearMeasure.R, RectilinearMeasure.X, RectilinearMeasure.Y, RectilinearMeasure.D, RectilinearMeasure.A,
    RectilinearMeasure.T, RectilinearMeasure.S, RectilinearMeasure.O, RectilinearMeasure.CYX]

/-- Table 268. -/
def NumberFormat.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "NumberFormat") }]
  isClosed := true

/-- Table 268. -/
def NumberFormat.U : Entry where
  key := .name "U"
  kinds := [.textString]
  needs := [.required]
  prose := [0x2fcca243]

/-- Table 268. -/
def NumberFormat.C : Entry where
  key := .name "C"
  kinds := [.number]
  needs := [.required]
  refers := [.table "267"]
  prose := [0x27a1b1f7, 0xa54be4fe]

/-- Table 268. -/
def NumberFormat.F : Entry where
  key := .name "F"
  kinds := [.name]
  needs := [.optional, .onlyIf (.fact .isLast)]
  values := [{ object := (.name "D") }, { object := (.name "F") }, { object := (.name "R") }, { object := (.name "T") }]
  isClosed := true
  default := some (.value (.name "D"))
  prose := [0x1693f3f3, 0x77c1e8bc, 0xf36a799c, 0x25ce167e, 0x7ae1461d]

/-- Table 268. -/
def NumberFormat.D : Entry where
  key := .name "D"
  kinds := [.integer]
  needs := [.optional, .onlyIf (.fact .isLast)]
  prose := [0x45e76221, 0x4e678b52, 0x7e3e9ac7, 0x74354f93, 0x2454c3b2, 0x9d9e292e, 0x74354f93, 0x8ca0b480]

/-- Table 268. -/
def NumberFormat.FD : Entry where
  key := .name "FD"
  kinds := [.boolean]
  needs := [.optional, .onlyIf (.fact .isLast)]
  default := some (.value (.boolean false))
  prose := [0x9ab00491]

/-- Table 268. -/
def NumberFormat.RT : Entry where
  key := .name "RT"
  kinds := [.textString]
  needs := [.optional]
  default := some (.value (.string ",".toUTF8))
  prose := [0x24bab7bd, 0x68a21244]

/-- Table 268. -/
def NumberFormat.RD : Entry where
  key := .name "RD"
  kinds := [.textString]
  needs := [.optional]
  default := some (.value (.string ".".toUTF8))
  prose := [0xa81030a6, 0xa5a1cc79]

/-- Table 268. -/
def NumberFormat.PS : Entry where
  key := .name "PS"
  kinds := [.textString]
  needs := [.optional]
  default := some (.value (.string " ".toUTF8))
  prose := [0x84926a00, 0x68a21244]

/-- Table 268. -/
def NumberFormat.SS : Entry where
  key := .name "SS"
  kinds := [.textString]
  needs := [.optional]
  default := some (.value (.string " ".toUTF8))
  prose := [0xc4ce9e82, 0x68a21244]

/-- Table 268. -/
def NumberFormat.O : Entry where
  key := .name "O"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "S") }, { object := (.name "P") }]
  isClosed := true
  default := some (.value (.name "S"))
  prose := [0x03330f39, 0x7bb10608, 0x8d9ff638, 0xf79dba25]

/-- Table 268. -/
def NumberFormat : Table where
  number := "268"
  clause := "12.9.1"
  entries := [NumberFormat.Type, NumberFormat.U, NumberFormat.C, NumberFormat.F, NumberFormat.D, NumberFormat.FD, NumberFormat.RT,
    NumberFormat.RD, NumberFormat.PS, NumberFormat.SS, NumberFormat.O]

/-- Table 269. -/
def GeospatialMeasure.Bounds : Entry where
  key := .name "Bounds"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number }
  prose := [0x2d67ab15, 0x4b50f7d4, 0x1f3b101c, 0xe4e2e2d9]

/-- Table 269. -/
def GeospatialMeasure.GCS : Entry where
  key := .name "GCS"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩]
  refers := [.table "270", .table "271"]
  prose := [0xde32899f, 0xce4f2759]

/-- Table 269. -/
def GeospatialMeasure.DCS : Entry where
  key := .name "DCS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "270", .table "271"]
  prose := [0x94434ebf, 0xce4f2759, 0x88ac3b9c]

/-- Table 269. -/
def GeospatialMeasure.PDU : Entry where
  key := .name "PDU"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "M") }, { object := (.name "KM") }, { object := (.name "FT") }, { object := (.name "USFT") },
    { object := (.name "MI") }, { object := (.name "NM") }, { object := (.name "SQM") }, { object := (.name "HA") },
    { object := (.name "SQKM") }, { object := (.name "SQFT") }, { object := (.name "A") }, { object := (.name "SQMI") },
    { object := (.name "DEG") }, { object := (.name "GRD") }]
  prose := [0x14f65717, 0xb4212499, 0xd0f37b59, 0xad394ccd, 0x8e2e8199, 0x97c802cc, 0x41e2e515, 0xfe288766, 0x887805fb, 0xb0ef6d4a,
    0xf899bc9d, 0x950f71b6, 0xc333f750, 0x06785577, 0x30231e31, 0xd91cfd1f, 0xdd3404b6, 0xb881994a, 0xc14b2e97, 0xc1ca6d8b]

/-- Table 269. -/
def GeospatialMeasure.GPTS : Entry where
  key := .name "GPTS"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number }
  prose := [0x27aaa757, 0x317595d1, 0x7bb00c47, 0xb6f91947]

/-- Table 269. -/
def GeospatialMeasure.LPTS : Entry where
  key := .name "LPTS"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number }
  prose := [0xfc024c63, 0xf0508727, 0xa9903d4e, 0x73da8ee5]

/-- Table 269. -/
def GeospatialMeasure.PCSM : Entry where
  key := .name "PCSM"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x6c169916, 0xc46812cc, 0x0c60ea60, 0x264be3d9, 0xaf594f85, 0x4c95c7bd, 0xfdf13688]

/-- Table 269. -/
def GeospatialMeasure : Table where
  number := "269"
  clause := "12.10.2"
  entries := [GeospatialMeasure.Bounds, GeospatialMeasure.GCS, GeospatialMeasure.DCS, GeospatialMeasure.PDU, GeospatialMeasure.GPTS,
    GeospatialMeasure.LPTS, GeospatialMeasure.PCSM]

/-- Table 270. -/
def GeographicCoordinates.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "GEOGCS") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 270. -/
def GeographicCoordinates.EPSG : Entry where
  key := .name "EPSG"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x6d334edd, 0x42d1d9ee]

/-- Table 270. -/
def GeographicCoordinates.WKT : Entry where
  key := .name "WKT"
  kinds := [.asciiString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x1ef77f6d, 0xc3c8b8a3]

/-- Table 270. -/
def GeographicCoordinates : Table where
  number := "270"
  clause := "12.10.3"
  entries := [GeographicCoordinates.Type, GeographicCoordinates.EPSG, GeographicCoordinates.WKT]

/-- Table 271. -/
def ProjectedCoordinates.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "PROJCS") }]
  isClosed := true

/-- Table 271. -/
def ProjectedCoordinates.EPSG : Entry where
  key := .name "EPSG"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x374a29e6]

/-- Table 271. -/
def ProjectedCoordinates.WKT : Entry where
  key := .name "WKT"
  kinds := [.asciiString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb137bcc5]

/-- Table 271. -/
def ProjectedCoordinates : Table where
  number := "271"
  clause := "12.10.4"
  entries := [ProjectedCoordinates.Type, ProjectedCoordinates.EPSG, ProjectedCoordinates.WKT]

/-- Table 272. -/
def PointData.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "PtData") }]
  isClosed := true

/-- Table 272. -/
def PointData.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "Cloud") }]
  isClosed := true

/-- Table 272. -/
def PointData.Names : Entry where
  key := .name "Names"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "LAT") }, { object := (.name "LON") }, { object := (.name "ALT") }]
  items := some { kind := some .name }
  prose := [0x1946f22e, 0xeb0ef1b4, 0x66a66079, 0x345c8cfb, 0x6bd26588, 0x345c8cfb, 0x9bf26f3e, 0x345c8cfb]

/-- Table 272. -/
def PointData.XPTS : Entry where
  key := .name "XPTS"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .array }
  prose := [0x539c99bc, 0x107ae492, 0x6c7518ee]

/-- Table 272. -/
def PointData : Table where
  number := "272"
  clause := "12.10.5"
  entries := [PointData.Type, PointData.Subtype, PointData.Names, PointData.XPTS]

/-- Table 273. -/
def Requirement.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Requirement") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 273. -/
def Requirement.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  refers := [.table "275"]
  prose := [0x83f3b458, 0x72bfeb5a]

/-- Table 273. -/
def Requirement.V : Entry where
  key := .name "V"
  kinds := [.name, .dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.11.4", .table "276"]
  prose := [0xdbf7c6e2, 0x94937003, 0xa05b17f0, 0x63a955d5]

/-- Table 273. -/
def Requirement.RH : Entry where
  key := .name "RH"
  kinds := [.dictionary, .array]
  needs := [.optional]
  default := some (.value (.array []))
  refers := [.clause "12.11.5"]
  prose := [0x91e17a3b, 0x8c118a5c, 0x66915a35]

/-- Table 273. -/
def Requirement.Penalty : Entry where
  key := .name "Penalty"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 100))
  prose := [0x7757e503]

/-- Table 273. -/
def Requirement : Table where
  number := "273"
  clause := "12.11.1"
  entries := [Requirement.Type, Requirement.S, Requirement.V, Requirement.RH, Requirement.Penalty]

/-- Table 274. -/
def SpecificRequirement.Encrypt : Entry where
  key := .name "Encrypt"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "S" [(.name "Encryption")]), .since ⟨2, 0⟩]
  refers := [.table "20"]
  prose := [0x4a705b93]

/-- Table 274. -/
def SpecificRequirement.DigSig : Entry where
  key := .name "DigSig"
  kinds := [.dictionary]
  needs := [.optional, .onlyIf (.is "S" [(.name "DigSig"), (.name "DigSigValidation"), (.name "DigSigMDP")]), .since ⟨2, 0⟩]
  refers := [.table "255"]
  prose := [0xe6632681]

/-- Table 274. -/
def SpecificRequirement : Table where
  number := "274"
  clause := "12.11.1"
  entries := [SpecificRequirement.Encrypt, SpecificRequirement.DigSig]

/-- Table 276. -/
def RequirementHandler.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "ReqHandler") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 276. -/
def RequirementHandler.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "JS") }, { object := (.name "NoOp") }]
  isClosed := true
  prose := [0x8b0735f0, 0x1cd6f5de, 0xb0126cc6, 0xea2baee0]

/-- Table 276. -/
def RequirementHandler.Script : Entry where
  key := .name "Script"
  kinds := [.textString]
  needs := [.optional, .onlyIf (.is "S" [(.name "JS")])]
  refers := [.clause "7.7.4"]
  prose := [0x924fd2fa, 0x54b572dd]

/-- Table 276. -/
def RequirementHandler : Table where
  number := "276"
  clause := "12.11.5"
  entries := [RequirementHandler.Type, RequirementHandler.S, RequirementHandler.Script]

end Pdf.Gen

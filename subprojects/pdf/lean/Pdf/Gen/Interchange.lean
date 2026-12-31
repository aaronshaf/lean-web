import Pdf.Table

namespace Pdf.Gen

/-- Table 347. -/
def MetadataStream.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Metadata") }]
  isClosed := true

/-- Table 347. -/
def MetadataStream.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "XML") }]
  isClosed := true

/-- Table 347. -/
def MetadataStream : Table where
  number := "347"
  clause := "14.3.2"
  entries := [MetadataStream.Type, MetadataStream.Subtype]

/-- Table 348. -/
def ComponentWithMetadata.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x885947b2]

/-- Table 348. -/
def ComponentWithMetadata : Table where
  number := "348"
  clause := "14.3.2"
  entries := [ComponentWithMetadata.Metadata]

/-- Table 349. -/
def DocumentInformation.Title : Entry where
  key := .name "Title"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 1⟩, .deprecated ⟨2, 0⟩]
  prose := [0xbe7ad875]

/-- Table 349. -/
def DocumentInformation.Author : Entry where
  key := .name "Author"
  kinds := [.textString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0x869ae882]

/-- Table 349. -/
def DocumentInformation.Subject : Entry where
  key := .name "Subject"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 1⟩, .deprecated ⟨2, 0⟩]
  prose := [0xf9108029]

/-- Table 349. -/
def DocumentInformation.Keywords : Entry where
  key := .name "Keywords"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 1⟩, .deprecated ⟨2, 0⟩]
  prose := [0x4e986919]

/-- Table 349. -/
def DocumentInformation.Creator : Entry where
  key := .name "Creator"
  kinds := [.textString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0x5ef9f1af]

/-- Table 349. -/
def DocumentInformation.Producer : Entry where
  key := .name "Producer"
  kinds := [.textString]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0x49dd0294]

/-- Table 349. -/
def DocumentInformation.CreationDate : Entry where
  key := .name "CreationDate"
  kinds := [.date]
  needs := [.optional]
  refers := [.clause "7.9.4"]
  prose := [0xdfe09e7f]

/-- Table 349. -/
def DocumentInformation.ModDate : Entry where
  key := .name "ModDate"
  kinds := [.date]
  needs := [.requiredIf (.fact .catalogHasPieceInfo), .optionalIf (.not (.fact .catalogHasPieceInfo)), .since ⟨1, 1⟩]
  refers := [.clause "7.9.4"]
  prose := [0xf0da7fbd]

/-- Table 349. -/
def DocumentInformation.Trapped : Entry where
  key := .name "Trapped"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  values := [{ object := (.name "True") }, { object := (.name "False") }, { object := (.name "Unknown") }]
  default := some (.value (.name "Unknown"))
  refers := [.clause "14.11.6"]
  prose := [0x370ebe53, 0x7b11bdf5, 0xba5ecb65, 0x2515850d, 0x849be15d, 0x99e08fc6]

/-- Table 349. -/
def DocumentInformation : Table where
  number := "349"
  clause := "14.3.3"
  entries := [DocumentInformation.Title, DocumentInformation.Author, DocumentInformation.Subject, DocumentInformation.Keywords,
    DocumentInformation.Creator, DocumentInformation.Producer, DocumentInformation.CreationDate, DocumentInformation.ModDate,
    DocumentInformation.Trapped]

/-- Table 350. -/
def PagePiece.productNames : Entry where
  key := .every .productNames
  kinds := [.dictionary]
  refers := [.table "351"]
  prose := [0x4aed1d81]

/-- Table 350. -/
def PagePiece : Table where
  number := "350"
  clause := "14.5"
  entries := [PagePiece.productNames]

/-- Table 351. -/
def PagePieceData.LastModified : Entry where
  key := .name "LastModified"
  kinds := [.date]
  needs := [.required]
  prose := [0xb40a3fa1]

/-- Table 351. -/
def PagePieceData.Private : Entry where
  key := .name "Private"
  kinds := [.any]
  needs := [.optional]
  prose := [0x9020971b]

/-- Table 351. -/
def PagePieceData : Table where
  number := "351"
  clause := "14.5"
  entries := [PagePieceData.LastModified, PagePieceData.Private]

/-- Table 353. -/
def MarkInformation.Marked : Entry where
  key := .name "Marked"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "14.8"]
  prose := [0x2f7245f1, 0xba92de43]

/-- Table 353. -/
def MarkInformation.UserProperties : Entry where
  key := .name "UserProperties"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.boolean false))
  refers := [.clause "14.7.6.4"]
  prose := [0xbaab7ac9]

/-- Table 353. -/
def MarkInformation.Suspects : Entry where
  key := .name "Suspects"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 6⟩, .deprecated ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0xf17af619]

/-- Table 353. -/
def MarkInformation : Table where
  number := "353"
  clause := "14.7.1"
  entries := [MarkInformation.Marked, MarkInformation.UserProperties, MarkInformation.Suspects]

/-- Table 354. -/
def StructureTreeRoot.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "StructTreeRoot") }]
  isClosed := true

/-- Table 354. -/
def StructureTreeRoot.K : Entry where
  key := .name "K"
  kinds := [.dictionary, .array]
  needs := [.optional]
  prose := [0x9f0253f7, 0x6ad7e8aa, 0x8b52b5a4]

/-- Table 354. -/
def StructureTreeRoot.IDTree : Entry where
  key := .name "IDTree"
  kinds := [.nameTree]
  needs := [.requiredIf (.fact .elementsHaveIdentifiers)]
  refers := [.clause "7.9.6", .table "355"]
  prose := [0xc47d1b4f]

/-- Table 354. -/
def StructureTreeRoot.ParentTree : Entry where
  key := .name "ParentTree"
  kinds := [.numberTree]
  needs := [.requiredIf (.fact .contentHasStructuralItems)]
  refers := [.clause "7.9.7", .clause "14.7.5.4"]
  prose := [0x0ef360d6, 0x7a4cfd55, 0x0faeb842, 0xc05cfc69, 0x2cb53193, 0x43f657b7, 0x5166cdde]

/-- Table 354. -/
def StructureTreeRoot.ParentTreeNextKey : Entry where
  key := .name "ParentTreeNextKey"
  kinds := [.integer]
  needs := [.optional]
  prose := [0xc68d925c]

/-- Table 354. -/
def StructureTreeRoot.RoleMap : Entry where
  key := .name "RoleMap"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.8.4"]
  prose := [0x275b589a]

/-- Table 354. -/
def StructureTreeRoot.ClassMap : Entry where
  key := .name "ClassMap"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.7.6.2"]
  prose := [0x7ccdfe2c]

/-- Table 354. -/
def StructureTreeRoot.Namespaces : Entry where
  key := .name "Namespaces"
  kinds := [.array]
  needs := [.requiredIf (.fact .elementsHaveNamespaces), .since ⟨2, 0⟩]
  refers := [.clause "14.7.4.2"]
  prose := [0x96a22134]

/-- Table 354. -/
def StructureTreeRoot.PronunciationLexicon : Entry where
  key := .name "PronunciationLexicon"
  kinds := [(.arrayOf .fileSpecification)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, areIndirect := true, isNonEmpty := true }
  refers := [.clause "14.9.6"]
  prose := [0x5544837d, 0x37569329, 0x7a133d0d, 0xab02b2e8]

/-- Table 354. -/
def StructureTreeRoot.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13"]
  prose := [0xbd3f34c8, 0x84b4a51b]

/-- Table 354. -/
def StructureTreeRoot : Table where
  number := "354"
  clause := "14.7.2"
  entries := [StructureTreeRoot.Type, StructureTreeRoot.K, StructureTreeRoot.IDTree, StructureTreeRoot.ParentTree,
    StructureTreeRoot.ParentTreeNextKey, StructureTreeRoot.RoleMap, StructureTreeRoot.ClassMap, StructureTreeRoot.Namespaces,
    StructureTreeRoot.PronunciationLexicon, StructureTreeRoot.AF]

/-- Table 355. -/
def StructureElement.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "StructElem") }]
  isClosed := true

/-- Table 355. -/
def StructureElement.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  refers := [.clause "14.7.3"]
  prose := [0xb077c7dd, 0x1ce03221]

/-- Table 355. -/
def StructureElement.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.required, .indirect]
  prose := [0x007fef2c]

/-- Table 355. -/
def StructureElement.ID : Entry where
  key := .name "ID"
  kinds := [.byteString]
  needs := [.optional]
  refers := [.table "354"]
  prose := [0xdcdfe36c, 0x704428db, 0x67035188]

/-- Table 355. -/
def StructureElement.Ref : Entry where
  key := .name "Ref"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { areIndirect := true }
  prose := [0x9517f9a5, 0xd46bf2f7, 0x520f9eb9]

/-- Table 355. -/
def StructureElement.Pg : Entry where
  key := .name "Pg"
  kinds := [.dictionary]
  needs := [.optional, .requiredIf (.or (.hasKind "K" .integer) (.hasItem "K" .integer)), .indirect]
  prose := [0xbaec12b9]

/-- Table 355. -/
def StructureElement.K : Entry where
  key := .name "K"
  kinds := [.any]
  needs := [.optional]
  refers := [.table "357", .table "358", .clause "14.7.5"]
  prose := [0x0c7942d3, 0x6a862e5c, 0xc0e3912e, 0x8ff54277, 0x36d40b4b, 0x063cda03, 0x637ee9ed, 0x9b407c2a]

/-- Table 355. -/
def StructureElement.A : Entry where
  key := .name "A"
  kinds := [.any]
  needs := [.optional]
  refers := [.clause "14.7.6", .clause "14.7.6.3"]
  prose := [0xa28ac024, 0xd2ae7a4b, 0x55017c3e, 0x31c9db8f]

/-- Table 355. -/
def StructureElement.C : Entry where
  key := .name "C"
  kinds := [.name, .array]
  needs := [.optional]
  refers := [.clause "14.7.6.2", .clause "14.7.6.3"]
  prose := [0x6973fef4, 0x278a42de, 0x7c791290, 0xeee4cbcd]

/-- Table 355. -/
def StructureElement.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  default := some (.value (.integer 0))
  refers := [.clause "14.7.6.3"]
  prose := [0xa7521a20, 0x39613ecb]

/-- Table 355. -/
def StructureElement.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xc1408298, 0x80f78af6]

/-- Table 355. -/
def StructureElement.Lang : Entry where
  key := .name "Lang"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.9.2"]
  prose := [0xdf8d5fae]

/-- Table 355. -/
def StructureElement.Alt : Entry where
  key := .name "Alt"
  kinds := [.textString]
  needs := [.optional]
  refers := [.clause "14.9.3"]
  prose := [0xfcd6ef38]

/-- Table 355. -/
def StructureElement.E : Entry where
  key := .name "E"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x96dbf4e3]

/-- Table 355. -/
def StructureElement.ActualText : Entry where
  key := .name "ActualText"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.9.4"]
  prose := [0xb0699034, 0x3dcd185a]

/-- Table 355. -/
def StructureElement.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13"]
  prose := [0x3dead57a, 0x84b4a51b]

/-- Table 355. -/
def StructureElement.NS : Entry where
  key := .name "NS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "14.7.4", .table "354", .clause "14.8.6"]
  prose := [0xdf803712, 0xbfe3a8d2]

/-- Table 355. -/
def StructureElement.PhoneticAlphabet : Entry where
  key := .name "PhoneticAlphabet"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "ipa") }, { object := (.name "x-sampa") }, { object := (.name "zh-Latn-pinyin") },
    { object := (.name "zh-Latn-wadegile") }]
  default := some (.value (.name "ipa"))
  refers := [.clause "14.9.6"]
  prose := [0x2d9c41d3, 0x821e6fd1, 0x107d26c1, 0xf8edec21, 0x6ea6e7f9, 0x30457dd0, 0x2fa2dccb, 0x49a71b07, 0xab02b2e8]

/-- Table 355. -/
def StructureElement.Phoneme : Entry where
  key := .name "Phoneme"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "14.9.6"]
  prose := [0x36c198ad, 0x5fb9cab9, 0xedbeda0f, 0xab02b2e8]

/-- Table 355. -/
def StructureElement : Table where
  number := "355"
  clause := "14.7.2"
  entries := [StructureElement.Type, StructureElement.S, StructureElement.P, StructureElement.ID, StructureElement.Ref, StructureElement.Pg,
    StructureElement.K, StructureElement.A, StructureElement.C, StructureElement.R, StructureElement.T, StructureElement.Lang,
    StructureElement.Alt, StructureElement.E, StructureElement.ActualText, StructureElement.AF, StructureElement.NS,
    StructureElement.PhoneticAlphabet, StructureElement.Phoneme]

/-- Table 356. -/
def Namespace.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Namespace") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 356. -/
def Namespace.NS : Entry where
  key := .name "NS"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0xae0eedbf]

/-- Table 356. -/
def Namespace.Schema : Entry where
  key := .name "Schema"
  kinds := [.fileSpecification]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xc2ea9e42]

/-- Table 356. -/
def Namespace.RoleMapNS : Entry where
  key := .name "RoleMapNS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xfc67312b, 0xab4933d0, 0x24c4f1f8]

/-- Table 356. -/
def Namespace : Table where
  number := "356"
  clause := "14.7.4.2"
  entries := [Namespace.Type, Namespace.NS, Namespace.Schema, Namespace.RoleMapNS]

/-- Table 357. -/
def MarkedContentReference.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "MCR") }]
  isClosed := true

/-- Table 357. -/
def MarkedContentReference.Pg : Entry where
  key := .name "Pg"
  kinds := [.dictionary]
  needs := [.mayBeRequired (.fact .always), .indirect]
  prose := [0x0a35f978, 0x8179d4b8, 0x1abf2166]

/-- Table 357. -/
def MarkedContentReference.Stm : Entry where
  key := .name "Stm"
  kinds := [.stream]
  needs := [.optional, .indirect]
  refers := [.clause "8.10", .clause "12.5.5"]
  prose := [0x69af0f2e, 0x32a9a331, 0x101b6a2c]

/-- Table 357. -/
def MarkedContentReference.StmOwn : Entry where
  key := .name "StmOwn"
  kinds := [.any]
  needs := [.optional, .indirect]
  prose := [0xc0a7724b]

/-- Table 357. -/
def MarkedContentReference.MCID : Entry where
  key := .name "MCID"
  kinds := [.integer]
  needs := [.required]
  prose := [0x1d9303f5]

/-- Table 357. -/
def MarkedContentReference : Table where
  number := "357"
  clause := "14.7.5.2"
  entries := [MarkedContentReference.Type, MarkedContentReference.Pg, MarkedContentReference.Stm, MarkedContentReference.StmOwn,
    MarkedContentReference.MCID]

/-- Table 358. -/
def ObjectReference.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "OBJR") }]
  isClosed := true

/-- Table 358. -/
def ObjectReference.Pg : Entry where
  key := .name "Pg"
  kinds := [.dictionary]
  needs := [.mayBeRequired (.fact .always), .indirect]
  prose := [0x9ee608a0, 0x42e63883, 0x6d3db87d]

/-- Table 358. -/
def ObjectReference.Obj : Entry where
  key := .name "Obj"
  kinds := [.any]
  needs := [.required, .indirect]
  prose := [0xc729f5cf]

/-- Table 358. -/
def ObjectReference : Table where
  number := "358"
  clause := "14.7.5.3"
  entries := [ObjectReference.Type, ObjectReference.Pg, ObjectReference.Obj]

/-- Table 359. -/
def StructureAccess.StructParent : Entry where
  key := .name "StructParent"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isStructuralItem), .since ⟨1, 3⟩]
  prose := [0xe004877a]

/-- Table 359. -/
def StructureAccess.StructParents : Entry where
  key := .name "StructParents"
  kinds := [.integer]
  needs := [.requiredIf (.fact .contentHasStructuralItems), .since ⟨1, 3⟩]
  prose := [0xe004877a]

/-- Table 359. -/
def StructureAccess : Table where
  number := "359"
  clause := "14.7.5.4"
  entries := [StructureAccess.StructParent, StructureAccess.StructParents]

/-- Table 360. -/
def AttributeObject.O : Entry where
  key := .name "O"
  kinds := [.name]
  needs := [.required]
  refers := [.table "361", .table "376"]
  prose := [0x98ce4c51, 0x83edae25, 0x0416825b]

/-- Table 360. -/
def AttributeObject.NS : Entry where
  key := .name "NS"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "O" [(.name "NSO")]), .absentIf (.not (.is "O" [(.name "NSO")])), .since ⟨2, 0⟩, .indirect]
  refers := [.clause "14.7.4"]
  prose := [0x81401e15, 0xaa5f012a]

/-- Table 360. -/
def AttributeObject : Table where
  number := "360"
  clause := "14.7.6.1"
  entries := [AttributeObject.O, AttributeObject.NS]

/-- Table 361. -/
def UserProperties.O : Entry where
  key := .name "O"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "UserProperties") }]
  isClosed := true
  prose := [0x6be6828a]

/-- Table 361. -/
def UserProperties.P : Entry where
  key := .name "P"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .dictionary }
  refers := [.table "362"]
  prose := [0x1ba37c17]

/-- Table 361. -/
def UserProperties : Table where
  number := "361"
  clause := "14.7.6.4"
  entries := [UserProperties.O, UserProperties.P]

/-- Table 362. -/
def UserProperty.N : Entry where
  key := .name "N"
  kinds := [.textString]
  needs := [.required]
  prose := [0x38a61cad]

/-- Table 362. -/
def UserProperty.V : Entry where
  key := .name "V"
  kinds := [.any]
  needs := [.required]
  prose := [0x716fe608, 0xdf323e2f, 0xfc3a3bb6]

/-- Table 362. -/
def UserProperty.F : Entry where
  key := .name "F"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xcbb9e1f7, 0x1c2d6ef6]

/-- Table 362. -/
def UserProperty.H : Entry where
  key := .name "H"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xd893577a]

/-- Table 362. -/
def UserProperty : Table where
  number := "362"
  clause := "14.7.6.4"
  entries := [UserProperty.N, UserProperty.V, UserProperty.F, UserProperty.H]

/-- Table 363. -/
def ArtifactProperties.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Pagination") }, { object := (.name "Layout") }, { object := (.name "Page") },
    { object := (.name "Background") }]
  isClosed := true
  prose := [0xf226a0f8, 0x7112149e, 0xf7d749dc, 0xed2a4794]

/-- Table 363. -/
def ArtifactProperties.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  prose := [0x9f755bbf]

/-- Table 363. -/
def ArtifactProperties.Attached : Entry where
  key := .name "Attached"
  kinds := [.array]
  needs := [.optional, .onlyIf (.fact .isPageArtifact)]
  items := some { kind := some .name }
  refers := [.clause "14.11.2"]
  prose := [0xf1cf8572, 0xc2eb022b, 0x0e589cd1, 0x5078ebdf, 0xcbe4c1e8, 0xdfa7cd3e]

/-- Table 363. -/
def ArtifactProperties.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 7⟩]
  values := [{ object := (.name "Header") }, { object := (.name "Footer") }, { object := (.name "Watermark") },
    { object := (.name "PageNum"), since := some ⟨2, 0⟩ }, { object := (.name "LineNum"), since := some ⟨2, 0⟩ },
    { object := (.name "Redaction"), since := some ⟨2, 0⟩ }, { object := (.name "Bates"), since := some ⟨2, 0⟩ }]
  prose := [0x7ccd39a0, 0x5ef62412, 0xe5351b65]

/-- Table 363. -/
def ArtifactProperties : Table where
  number := "363"
  clause := "14.8.2.2.2"
  entries := [ArtifactProperties.Type, ArtifactProperties.BBox, ArtifactProperties.Attached, ArtifactProperties.Subtype]

/-- Table 378. -/
def LayoutAttributes.Placement : Entry where
  key := .name "Placement"
  kinds := [.name]
  needs := [.optional, .notInheritable]
  values := [{ object := (.name "Block") }, { object := (.name "Inline") }, { object := (.name "Before") }, { object := (.name "Start") },
    { object := (.name "End") }]
  isClosed := true
  refers := [.clause "14.8.3.3", .clause "14.8.5.4.5"]
  prose := [0x95a1560e, 0x214678ab, 0xfb4489d5, 0xfcb27806, 0xe8d945ac, 0xebad3f7f, 0x378bafca, 0x2e6c5563, 0xe8d945ac, 0xad64cbb7,
    0x3e55f73d, 0xe8d945ac, 0xad64cbb7, 0xf45c7a96, 0xfe3232ca, 0x9536c913, 0x5b1a190e, 0xae366adf, 0x03a61430]

/-- Table 378. -/
def LayoutAttributes.WritingMode : Entry where
  key := .name "WritingMode"
  kinds := [.name]
  needs := [.optional, .inheritable]
  values := [{ object := (.name "LrTb") }, { object := (.name "RlTb") }, { object := (.name "TbRl") }, { object := (.name "TbLr") },
    { object := (.name "LrBt") }, { object := (.name "RlBt") }, { object := (.name "BtRl") }, { object := (.name "BtLr") }]
  isClosed := true
  default := some (.value (.name "LrTb"))
  refers := [.clause "14.8.3.3"]
  prose := [0x94441cc8, 0x81024f5c, 0xd9872cc0, 0xd145595f, 0x0f985ab0, 0xf4fc55ce, 0xddbf96f3, 0xacd596a0, 0x529717ab, 0xe9613d11,
    0x5cf26f91, 0xc1d83a1e, 0x2daf82c5, 0xc1d83a1e, 0x92bb53f3, 0xda7581ed, 0x2ea36f26, 0xcceb6308, 0x08954fc0, 0x47d7c1fe, 0xf5b0daa1,
    0xfe25cc97]

/-- Table 378. -/
def LayoutAttributes.BackgroundColor : Entry where
  key := .name "BackgroundColor"
  kinds := [.array]
  needs := [.optional, .notInheritable, .since ⟨1, 5⟩]
  prose := [0x6ac80c03, 0x710959aa, 0xf07492ed]

/-- Table 378. -/
def LayoutAttributes.BorderColor : Entry where
  key := .name "BorderColor"
  kinds := [.array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  prose := [0x8d34e8ca, 0xab9e9ae3, 0x9ef5ad98, 0xf22d8cba, 0x0a64bf3e, 0xdb3c094f, 0x5827e00a]

/-- Table 378. -/
def LayoutAttributes.BorderStyle : Entry where
  key := .name "BorderStyle"
  kinds := [.name, .array]
  needs := [.optional, .notInheritable, .since ⟨1, 5⟩]
  values := [{ object := (.name "None") }, { object := (.name "Hidden") }, { object := (.name "Dotted") }, { object := (.name "Dashed") },
    { object := (.name "Solid") }, { object := (.name "Double") }, { object := (.name "Groove") }, { object := (.name "Ridge") },
    { object := (.name "Inset") }, { object := (.name "Outset") }]
  isClosed := true
  default := some (.value (.name "None"))
  prose := [0x9b513dda, 0xf64010a9, 0x9ef5ad98, 0xa6dbff96, 0xdb3c094f, 0x08cf3dec, 0xcf6bfc90, 0x43b853e6, 0x0ab4b99b, 0x57baf045,
    0x272da78f, 0xa37dd8b8, 0x4f0619c2, 0x900521b9, 0xdb7dbd47, 0x115e4c42, 0xddc9e275, 0xec726965, 0xcccbd7e8, 0xce3c6aa5]

/-- Table 378. -/
def LayoutAttributes.BorderThickness : Entry where
  key := .name "BorderThickness"
  kinds := [.number, .array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  default := some (.value (.integer 0))
  prose := [0x08f95c05, 0x2228d792, 0x9ef5ad98, 0x4d1f3d3a, 0x28798e76, 0xdb3c094f]

/-- Table 378. -/
def LayoutAttributes.Padding : Entry where
  key := .name "Padding"
  kinds := [.number, .array]
  needs := [.optional, .notInheritable, .since ⟨1, 5⟩]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x9c96ea77, 0xe35285da, 0x9ef5ad98, 0xa89be1eb, 0x9a2230e4]

/-- Table 378. -/
def LayoutAttributes.Color : Entry where
  key := .name "Color"
  kinds := [.array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  prose := [0x9b539073, 0x710959aa, 0x5827e00a]

/-- Table 378. -/
def LayoutAttributes : Table where
  number := "378"
  clause := "14.8.5.4.2"
  entries := [LayoutAttributes.Placement, LayoutAttributes.WritingMode, LayoutAttributes.BackgroundColor, LayoutAttributes.BorderColor,
    LayoutAttributes.BorderStyle, LayoutAttributes.BorderThickness, LayoutAttributes.Padding, LayoutAttributes.Color]

/-- Table 379. -/
def BlockLayoutAttributes.SpaceBefore : Entry where
  key := .name "SpaceBefore"
  kinds := [.number]
  needs := [.optional, .notInheritable]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4.4"]
  prose := [0x8503428a, 0x63ad19a7, 0xd1fa1db2, 0x6287a800]

/-- Table 379. -/
def BlockLayoutAttributes.SpaceAfter : Entry where
  key := .name "SpaceAfter"
  kinds := [.number]
  needs := [.optional, .notInheritable]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4"]
  prose := [0x785ec242, 0xd62541f2, 0x8897cc76, 0xbe4ab3b1]

/-- Table 379. -/
def BlockLayoutAttributes.StartIndent : Entry where
  key := .name "StartIndent"
  kinds := [.number]
  needs := [.optional, .inheritable]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4.2"]
  prose := [0x7a8ad88d, 0x0d2bf3fa, 0x43c74df9, 0x40f36ca5, 0x05fd6e90, 0x1cabef0a, 0x24839dba]

/-- Table 379. -/
def BlockLayoutAttributes.EndIndent : Entry where
  key := .name "EndIndent"
  kinds := [.number]
  needs := [.optional, .inheritable]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4.2"]
  prose := [0x9ceb8ac9, 0x40d21e43, 0x43c74df9, 0x826c72c9, 0x05fd6e90, 0x33332a9f]

/-- Table 379. -/
def BlockLayoutAttributes.TextIndent : Entry where
  key := .name "TextIndent"
  kinds := [.number]
  needs := [.optional, .inheritable, .onlyIf (.fact .isSomeBlock)]
  default := some (.value (.integer 0))
  prose := [0x782a79f6, 0x8021a03e, 0x5479d922]

/-- Table 379. -/
def BlockLayoutAttributes.TextAlign : Entry where
  key := .name "TextAlign"
  kinds := [.name]
  needs := [.optional, .inheritable, .onlyIf (.fact .isBlockWithText)]
  values := [{ object := (.name "Start") }, { object := (.name "Center") }, { object := (.name "End") }, { object := (.name "Justify") }]
  isClosed := true
  default := some (.value (.name "Start"))
  prose := [0x8ebe6742, 0xae0b24dd, 0x911c188f, 0xcc8223a3, 0x89d5c648, 0xdd716b15]

/-- Table 379. -/
def BlockLayoutAttributes.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.optional, .notInheritable]
  items := some { kind := some .number, count := some 4 }
  prose := [0x4060492d, 0x3b055c6e, 0x47775a3d]

/-- Table 379. -/
def BlockLayoutAttributes.Width : Entry where
  key := .name "Width"
  kinds := [.number, .name]
  needs := [.optional, .notInheritable, .onlyIf (.fact .isIllustrationTableOrCell), .recommendedIf (.fact .isTableCell),
    .mayBeRequired (.fact .isPlacedIllustration)]
  default := some (.value (.name "Auto"))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x3a230719, 0x0fccbcd6, 0x0459276b]

/-- Table 379. -/
def BlockLayoutAttributes.Height : Entry where
  key := .name "Height"
  kinds := [.number, .name]
  needs := [.optional, .notInheritable, .onlyIf (.fact .isIllustrationTableHeaderOrCell), .mayBeRequired (.fact .isPlacedIllustration)]
  default := some (.value (.name "Auto"))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x8427f81b, 0x0fccbcd6, 0x4ea6ce16]

/-- Table 379. -/
def BlockLayoutAttributes.BlockAlign : Entry where
  key := .name "BlockAlign"
  kinds := [.name]
  needs := [.optional, .inheritable, .onlyIf (.fact .isTableCell)]
  values := [{ object := (.name "Before") }, { object := (.name "Middle") }, { object := (.name "After") }, { object := (.name "Justify") }]
  isClosed := true
  default := some (.value (.name "Before"))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x67c692cb, 0xc060644f, 0xa9aecfba, 0x4ea4d0b0, 0x8e774e85, 0x37d94b0c, 0x00e89f23, 0x4c7b3493, 0x1bd5500b, 0xfdecec7e]

/-- Table 379. -/
def BlockLayoutAttributes.InlineAlign : Entry where
  key := .name "InlineAlign"
  kinds := [.name]
  needs := [.optional, .inheritable, .onlyIf (.fact .isTableCell)]
  values := [{ object := (.name "Start") }, { object := (.name "Center") }, { object := (.name "End") }]
  isClosed := true
  default := some (.value (.name "Start"))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x6c054944, 0xb10c22a0, 0x85fbefc6, 0xdf1c2a31, 0x786d695f, 0x26039739, 0xfdecec7e]

/-- Table 379. -/
def BlockLayoutAttributes.TBorderStyle : Entry where
  key := .name "TBorderStyle"
  kinds := [.name, .array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  default := some (.value (.name "None"))
  refers := [.table "379"]
  prose := [0x8af0a2d8, 0x054d543e, 0x68aab7e0]

/-- Table 379. -/
def BlockLayoutAttributes.TPadding : Entry where
  key := .name "TPadding"
  kinds := [.integer, .array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4.5"]
  prose := [0x75fab2c3, 0x788bb59e, 0xb15276eb, 0x7d02f5b1]

/-- Table 379. -/
def BlockLayoutAttributes : Table where
  number := "379"
  clause := "14.8.5.4.3"
  entries := [BlockLayoutAttributes.SpaceBefore, BlockLayoutAttributes.SpaceAfter, BlockLayoutAttributes.StartIndent,
    BlockLayoutAttributes.EndIndent, BlockLayoutAttributes.TextIndent, BlockLayoutAttributes.TextAlign, BlockLayoutAttributes.BBox,
    BlockLayoutAttributes.Width, BlockLayoutAttributes.Height, BlockLayoutAttributes.BlockAlign, BlockLayoutAttributes.InlineAlign,
    BlockLayoutAttributes.TBorderStyle, BlockLayoutAttributes.TPadding]

/-- Table 380. -/
def InlineLayoutAttributes.BaselineShift : Entry where
  key := .name "BaselineShift"
  kinds := [.number]
  needs := [.optional, .notInheritable]
  default := some (.value (.integer 0))
  refers := [.clause "14.8.5.4"]
  prose := [0x194e0d13, 0x54401c21, 0x0e73982a, 0x1e031132, 0x82185be6, 0xd314d6ab]

/-- Table 380. -/
def InlineLayoutAttributes.LineHeight : Entry where
  key := .name "LineHeight"
  kinds := [.number, .name]
  needs := [.optional, .inheritable]
  values := [{ object := (.name "Normal") }, { object := (.name "Auto") }]
  default := some (.value (.name "Normal"))
  prose := [0xc2fed7ef, 0x8fcd49d3, 0x72b8f2a4, 0xe977d808, 0xbd06c238, 0x103366ee, 0xe098647f, 0xbbfb6501, 0x6cc3f44d, 0x8dd17599,
    0x601d9fe7]

/-- Table 380. -/
def InlineLayoutAttributes.TextPosition : Entry where
  key := .name "TextPosition"
  kinds := [.name]
  needs := [.optional, .inheritable, .since ⟨2, 0⟩]
  values := [{ object := (.name "Sup") }, { object := (.name "Sub") }, { object := (.name "Normal") }]
  isClosed := true
  default := some (.value (.name "Normal"))
  prose := [0x74e41a10, 0x1ea96dfd, 0x5ed79f82, 0x4c7142b3, 0x55e57b4d]

/-- Table 380. -/
def InlineLayoutAttributes.TextDecorationColor : Entry where
  key := .name "TextDecorationColor"
  kinds := [.array]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  prose := [0xabf04961, 0x710959aa, 0xfdac7792]

/-- Table 380. -/
def InlineLayoutAttributes.TextDecorationThickness : Entry where
  key := .name "TextDecorationThickness"
  kinds := [.number]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  prose := [0x65bc0cfc, 0x5e52a195, 0x48ed4689]

/-- Table 380. -/
def InlineLayoutAttributes.TextDecorationType : Entry where
  key := .name "TextDecorationType"
  kinds := [.name]
  needs := [.optional, .inheritableIf .isDirectlyNestedInline]
  values := [{ object := (.name "None") }, { object := (.name "Underline") }, { object := (.name "Overline") },
    { object := (.name "LineThrough") }]
  isClosed := true
  default := some (.value (.name "None"))
  prose := [0x38a6dc93, 0x3c084e0c, 0x301ab4b2, 0xb664fad9, 0x590a26c8, 0x02156a26, 0xd468300a, 0xcaa97d8a]

/-- Table 380. -/
def InlineLayoutAttributes.RubyAlign : Entry where
  key := .name "RubyAlign"
  kinds := [.name]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  values := [{ object := (.name "Start") }, { object := (.name "Center") }, { object := (.name "End") }, { object := (.name "Justify") },
    { object := (.name "Distribute") }]
  isClosed := true
  default := some (.value (.name "Distribute"))
  prose := [0x0a8f642c, 0x98ca2b86, 0xfeb3944d, 0x1449b986, 0xf6ded83b, 0xf6ded83b, 0x73475967, 0x595ae8ea, 0x54c5045f, 0x013d81cd,
    0x8553a4a6, 0x73917a43]

/-- Table 380. -/
def InlineLayoutAttributes.RubyPosition : Entry where
  key := .name "RubyPosition"
  kinds := [.name]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  values := [{ object := (.name "Before") }, { object := (.name "After") }, { object := (.name "Warichu") }, { object := (.name "Inline") }]
  isClosed := true
  default := some (.value (.name "Before"))
  prose := [0xaed6c7e6, 0xce7e80c3, 0x568f6a65, 0x84a9f9a9, 0x63b9a703]

/-- Table 380. -/
def InlineLayoutAttributes.GlyphOrientationVertical : Entry where
  key := .name "GlyphOrientationVertical"
  kinds := [.integer, .name]
  needs := [.optional, .inheritable, .since ⟨1, 5⟩]
  values := [{ object := (.name "Auto") }]
  default := some (.value (.name "Auto"))
  prose := [0xfa2d8958, 0xced890a0, 0x04a0d514, 0x0bf567ac, 0x5f30f0a4, 0x591b7ff0, 0x46908428, 0x2c53d202, 0xbdff575c, 0x9233c5c5,
    0x8b84c194]

/-- Table 380. -/
def InlineLayoutAttributes : Table where
  number := "380"
  clause := "14.8.5.4.4"
  entries := [InlineLayoutAttributes.BaselineShift, InlineLayoutAttributes.LineHeight, InlineLayoutAttributes.TextPosition,
    InlineLayoutAttributes.TextDecorationColor, InlineLayoutAttributes.TextDecorationThickness, InlineLayoutAttributes.TextDecorationType,
    InlineLayoutAttributes.RubyAlign, InlineLayoutAttributes.RubyPosition, InlineLayoutAttributes.GlyphOrientationVertical]

/-- Table 381. -/
def ColumnAttributes.ColumnCount : Entry where
  key := .name "ColumnCount"
  kinds := [.integer]
  needs := [.optional, .notInheritable, .since ⟨1, 6⟩]
  default := some (.value (.integer 1))
  prose := [0xf6f1c894]

/-- Table 381. -/
def ColumnAttributes.ColumnGap : Entry where
  key := .name "ColumnGap"
  kinds := [.number, .array]
  needs := [.optional, .notInheritable, .since ⟨1, 6⟩]
  prose := [0x1f4cbd11, 0x51a9a494, 0xe3b07859, 0x22e6cf5e]

/-- Table 381. -/
def ColumnAttributes.ColumnWidths : Entry where
  key := .name "ColumnWidths"
  kinds := [.number, .array]
  needs := [.optional, .notInheritable, .since ⟨1, 6⟩]
  prose := [0x2219ffdc, 0xb5bffdfd, 0xfaccc622, 0xbe006fa4]

/-- Table 381. -/
def ColumnAttributes : Table where
  number := "381"
  clause := "14.8.5.4.7"
  entries := [ColumnAttributes.ColumnCount, ColumnAttributes.ColumnGap, ColumnAttributes.ColumnWidths]

/-- Table 382. -/
def ListAttributes.ListNumbering : Entry where
  key := .name "ListNumbering"
  kinds := [.name]
  needs := [.optional, .inheritable]
  values := [{ object := (.name "None") }, { object := (.name "Unordered"), since := some ⟨2, 0⟩ },
    { object := (.name "Description"), since := some ⟨2, 0⟩ }, { object := (.name "Disc") }, { object := (.name "Circle") },
    { object := (.name "Square") }, { object := (.name "Ordered"), since := some ⟨2, 0⟩ }, { object := (.name "Decimal") },
    { object := (.name "UpperRoman") }, { object := (.name "LowerRoman") }, { object := (.name "UpperAlpha") },
    { object := (.name "LowerAlpha") }]
  isClosed := true
  default := some (.value (.name "None"))
  refers := [.table "368", .clause "14.9.2"]
  prose := [0xecb1c8e3, 0x383fbab5, 0x3d95840d, 0xa34645b5, 0xd1a6ccb7, 0xd5abdbf3, 0xe249a922, 0xc8b810cc, 0x1a3ee699, 0x6eb6edf8,
    0xfe63c8ab, 0xe200655e, 0x7c0f986c, 0xc86c69b7, 0x33f87f99]

/-- Table 382. -/
def ListAttributes.ContinuedList : Entry where
  key := .name "ContinuedList"
  kinds := [.boolean]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0xab784e49, 0x87b24b62]

/-- Table 382. -/
def ListAttributes.ContinuedFrom : Entry where
  key := .name "ContinuedFrom"
  kinds := [.byteString]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  refers := [.table "355"]
  prose := [0xfa7a06c3]

/-- Table 382. -/
def ListAttributes : Table where
  number := "382"
  clause := "14.8.5.5"
  entries := [ListAttributes.ListNumbering, ListAttributes.ContinuedList, ListAttributes.ContinuedFrom]

/-- Table 383. -/
def PrintFieldAttributes.Role : Entry where
  key := .name "Role"
  kinds := [.name]
  needs := [.optional, .notInheritable, .since ⟨1, 7⟩]
  values := [{ object := (.name "rb") }, { object := (.name "cb") }, { object := (.name "pb") }, { object := (.name "tv") },
    { object := (.name "lb") }]
  isClosed := true
  default := some (.none)
  refers := [.table "368"]
  prose := [0x4ae3ac25, 0x01102559, 0xc5418341, 0x450918a3, 0x3accd51e, 0x260cbf2d, 0x36d313ab, 0xf5fc380e, 0xcdc45fa8]

/-- Table 383. -/
def PrintFieldAttributes.Checked : Entry where
  key := .either "Checked" "checked"
  kinds := [.name]
  needs := [.optional, .notInheritable, .since ⟨1, 7⟩, .lowerCaseDeprecated ⟨2, 0⟩]
  values := [{ object := (.name "on") }, { object := (.name "off") }, { object := (.name "neutral") }]
  isClosed := true
  default := some (.value (.name "off"))
  prose := [0x75d3d244]

/-- Table 383. -/
def PrintFieldAttributes.Desc : Entry where
  key := .name "Desc"
  kinds := [.textString]
  needs := [.optional, .notInheritable, .since ⟨1, 7⟩]
  prose := [0xacb5e1b2]

/-- Table 383. -/
def PrintFieldAttributes : Table where
  number := "383"
  clause := "14.8.5.6"
  entries := [PrintFieldAttributes.Role, PrintFieldAttributes.Checked, PrintFieldAttributes.Desc]

/-- Table 384. -/
def TableAttributes.RowSpan : Entry where
  key := .name "RowSpan"
  kinds := [.integer]
  needs := [.optional, .notInheritable]
  default := some (.value (.integer 1))
  prose := [0x00034369, 0xc328a6df, 0xc36bf47d]

/-- Table 384. -/
def TableAttributes.ColSpan : Entry where
  key := .name "ColSpan"
  kinds := [.integer]
  needs := [.optional, .notInheritable]
  default := some (.value (.integer 1))
  prose := [0x6eef1813, 0x9d3c0a46, 0xc36bf47d]

/-- Table 384. -/
def TableAttributes.Headers : Entry where
  key := .name "Headers"
  kinds := [.array]
  needs := [.optional, .notInheritable]
  items := some { kind := some .byteString }
  refers := [.table "355", .clause "14.8.4.8.3"]
  prose := [0x21f85be2, 0xc36bf47d, 0x8ec9bb3a, 0x592d9607, 0xb87714ce, 0x5e7960a2, 0x8c10d20d]

/-- Table 384. -/
def TableAttributes.Scope : Entry where
  key := .name "Scope"
  kinds := [.name]
  needs := [.optional, .notInheritable, .since ⟨1, 5⟩]
  values := [{ object := (.name "Row") }, { object := (.name "Column") }, { object := (.name "Both") }]
  isClosed := true
  refers := [.table "371"]
  prose := [0x618ce2c4, 0x64a3acd9, 0x81390412, 0xc45fef25, 0xe0cc92fd, 0xfab6098c, 0x31c84b20]

/-- Table 384. -/
def TableAttributes.Summary : Entry where
  key := .name "Summary"
  kinds := [.textString]
  needs := [.optional, .notInheritable, .since ⟨1, 7⟩]
  refers := [.table "371"]
  prose := [0x1df673cb, 0x4a72a5fb]

/-- Table 384. -/
def TableAttributes.Short : Entry where
  key := .name "Short"
  kinds := [.textString]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  prose := [0xa1120786, 0x618ce2c4]

/-- Table 384. -/
def TableAttributes : Table where
  number := "384"
  clause := "14.8.5.7"
  entries := [TableAttributes.RowSpan, TableAttributes.ColSpan, TableAttributes.Headers, TableAttributes.Scope, TableAttributes.Summary,
    TableAttributes.Short]

/-- Table 385. -/
def ArtifactAttributes.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  values := [{ object := (.name "Pagination") }, { object := (.name "Layout") }, { object := (.name "Page") },
    { object := (.name "Inline"), since := some ⟨2, 0⟩ }]
  isClosed := true
  prose := [0x37a211d6, 0xa16c7157, 0x051bd5c0, 0xc8db6f38]

/-- Table 385. -/
def ArtifactAttributes.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 4 }
  prose := [0x9f755bbf]

/-- Table 385. -/
def ArtifactAttributes.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .notInheritable, .since ⟨2, 0⟩]
  values := [{ object := (.name "Header") }, { object := (.name "Footer") }, { object := (.name "Watermark") },
    { object := (.name "PageNum"), since := some ⟨2, 0⟩ }, { object := (.name "Bates"), since := some ⟨2, 0⟩ },
    { object := (.name "LineNum"), since := some ⟨2, 0⟩ }, { object := (.name "Redaction"), since := some ⟨2, 0⟩ }]
  prose := [0x7ccd39a0, 0x783a4a27, 0xe5351b65]

/-- Table 385. -/
def ArtifactAttributes : Table where
  number := "385"
  clause := "14.8.5.8"
  entries := [ArtifactAttributes.Type, ArtifactAttributes.BBox, ArtifactAttributes.Subtype]

/-- Table 386. -/
def WebCapture.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required]
  values := [{ object := (.real 1.0) }]
  isClosed := true
  prose := [0x57e045f9, 0x1de52dfb]

/-- Table 386. -/
def WebCapture.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary, areIndirect := true }
  refers := [.clause "14.10.5.3"]
  prose := [0xa65415c5, 0xbdf25d89]

/-- Table 386. -/
def WebCapture : Table where
  number := "386"
  clause := "14.10.2"
  entries := [WebCapture.V, WebCapture.C]

/-- Table 388. -/
def ContentSet.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SpiderContentSet") }]
  isClosed := true

/-- Table 388. -/
def ContentSet.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "SPS") }, { object := (.name "SIS") }]
  isClosed := true
  prose := [0x333d7ac0, 0xda07daa0, 0xe029df31]

/-- Table 388. -/
def ContentSet.ID : Entry where
  key := .name "ID"
  kinds := [.byteString]
  needs := [.required]
  prose := [0xe0a21c50]

/-- Table 388. -/
def ContentSet.O : Entry where
  key := .name "O"
  kinds := [.array]
  needs := [.required]
  items := some { areIndirect := true }
  refers := [.clause "14.10.4.2"]
  prose := [0x7428cf24, 0x9d024cf6]

/-- Table 388. -/
def ContentSet.SI : Entry where
  key := .name "SI"
  kinds := [.dictionary, .array]
  needs := [.required]
  refers := [.clause "14.10.5"]
  prose := [0x6b028e3b]

/-- Table 388. -/
def ContentSet.CT : Entry where
  key := .name "CT"
  kinds := [.asciiString]
  needs := [.optional]
  prose := [0xf97a9a45, 0x3af2b959]

/-- Table 388. -/
def ContentSet.TS : Entry where
  key := .name "TS"
  kinds := [.date]
  needs := [.optional]
  prose := [0x41d1b409]

/-- Table 388. -/
def ContentSet : Table where
  number := "388"
  clause := "14.10.4.2"
  entries := [ContentSet.Type, ContentSet.S, ContentSet.ID, ContentSet.O, ContentSet.SI, ContentSet.CT, ContentSet.TS]

/-- Table 389. -/
def PageSet.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "SPS") }]
  isClosed := true

/-- Table 389. -/
def PageSet.T : Entry where
  key := .name "T"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x27686086]

/-- Table 389. -/
def PageSet.TID : Entry where
  key := .name "TID"
  kinds := [.byteString]
  needs := [.optional]
  refers := [.clause "14.10.3.3"]
  prose := [0x14010517]

/-- Table 389. -/
def PageSet : Table where
  number := "389"
  clause := "14.10.4.2"
  entries := [PageSet.S, PageSet.T, PageSet.TID]

/-- Table 390. -/
def ImageSet.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "SIS") }]
  isClosed := true

/-- Table 390. -/
def ImageSet.R : Entry where
  key := .name "R"
  kinds := [.integer, .array]
  needs := [.required]
  refers := [.table "388"]
  prose := [0x38ee4b12, 0x457b0240, 0x0f9da9e6]

/-- Table 390. -/
def ImageSet : Table where
  number := "390"
  clause := "14.10.4.3"
  entries := [ImageSet.S, ImageSet.R]

/-- Table 391. -/
def SourceInformation.AU : Entry where
  key := .name "AU"
  kinds := [.asciiString, .dictionary]
  needs := [.required]
  refers := [.clause "14.10.5.2"]
  prose := [0xa39de0d8]

/-- Table 391. -/
def SourceInformation.TS : Entry where
  key := .name "TS"
  kinds := [.date]
  needs := [.optional]
  prose := [0xa5bb572c]

/-- Table 391. -/
def SourceInformation.E : Entry where
  key := .name "E"
  kinds := [.date]
  needs := [.optional]
  prose := [0x34f9761f]

/-- Table 391. -/
def SourceInformation.S : Entry where
  key := .name "S"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  isClosed := true
  default := some (.value (.integer 0))
  refers := [.clause "12.7.6.2"]
  prose := [0xdb02eb3d, 0xce8b9a79, 0x067fd134, 0x2fd20a11, 0x0c87fa7f]

/-- Table 391. -/
def SourceInformation.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional, .indirect]
  refers := [.clause "14.10.5.3"]
  prose := [0x70b4c2e1, 0x0c87fa7f]

/-- Table 391. -/
def SourceInformation : Table where
  number := "391"
  clause := "14.10.5.1"
  entries := [SourceInformation.AU, SourceInformation.TS, SourceInformation.E, SourceInformation.S, SourceInformation.C]

/-- Table 392. -/
def UrlAlias.U : Entry where
  key := .name "U"
  kinds := [.asciiString]
  needs := [.required]
  prose := [0xdd635c8a]

/-- Table 392. -/
def UrlAlias.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .array, isNonEmpty := true }
  prose := [0x4562b18b]

/-- Table 392. -/
def UrlAlias : Table where
  number := "392"
  clause := "14.10.5.2"
  entries := [UrlAlias.U, UrlAlias.C]

/-- Table 393. -/
def WebCaptureCommand.URL : Entry where
  key := .name "URL"
  kinds := [.asciiString]
  needs := [.required]
  prose := [0xc7d70e7e]

/-- Table 393. -/
def WebCaptureCommand.L : Entry where
  key := .name "L"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x7f6d8cb3]

/-- Table 393. -/
def WebCaptureCommand.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "394"]
  prose := [0x73051e3e]

/-- Table 393. -/
def WebCaptureCommand.P : Entry where
  key := .name "P"
  kinds := [.string, .stream]
  needs := [.optional]
  prose := [0xc7742777]

/-- Table 393. -/
def WebCaptureCommand.CT : Entry where
  key := .name "CT"
  kinds := [.asciiString]
  needs := [.optional]
  default := some (.value (.string "application/x-www-form-urlencoded".toUTF8))
  prose := [0x68456344]

/-- Table 393. -/
def WebCaptureCommand.H : Entry where
  key := .name "H"
  kinds := [.string]
  needs := [.optional]
  prose := [0xeeb0132c]

/-- Table 393. -/
def WebCaptureCommand.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.10.5.4"]
  prose := [0xa5f2b0e8]

/-- Table 393. -/
def WebCaptureCommand : Table where
  number := "393"
  clause := "14.10.5.3"
  entries := [WebCaptureCommand.URL, WebCaptureCommand.L, WebCaptureCommand.F, WebCaptureCommand.P, WebCaptureCommand.CT,
    WebCaptureCommand.H, WebCaptureCommand.S]

/-- Table 395. -/
def WebCaptureSettings.G : Entry where
  key := .name "G"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xcd217673, 0x0a92fb72]

/-- Table 395. -/
def WebCaptureSettings.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x6403defc, 0x3cb53202, 0x31bb4cfc, 0x77e7e115]

/-- Table 395. -/
def WebCaptureSettings : Table where
  number := "395"
  clause := "14.10.5.4"
  entries := [WebCaptureSettings.G, WebCaptureSettings.C]

/-- Table 396. -/
def BoxColorInformation.CropBox : Entry where
  key := .name "CropBox"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "397"]
  prose := [0x4562f384, 0xb7306003]

/-- Table 396. -/
def BoxColorInformation.BleedBox : Entry where
  key := .name "BleedBox"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "397"]
  prose := [0x07cb5ba5, 0x796b04e2]

/-- Table 396. -/
def BoxColorInformation.TrimBox : Entry where
  key := .name "TrimBox"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "397"]
  prose := [0xdd99e0ff, 0xd79ffaba]

/-- Table 396. -/
def BoxColorInformation.ArtBox : Entry where
  key := .name "ArtBox"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "397"]
  prose := [0xbd4f8df9, 0x0850788c]

/-- Table 396. -/
def BoxColorInformation : Table where
  number := "396"
  clause := "14.11.2.2"
  entries := [BoxColorInformation.CropBox, BoxColorInformation.BleedBox, BoxColorInformation.TrimBox, BoxColorInformation.ArtBox]

/-- Table 397. -/
def BoxStyle.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.real 0.0), (.real 0.0), (.real 0.0)]))
  prose := [0x8d63d5c5]

/-- Table 397. -/
def BoxStyle.W : Entry where
  key := .name "W"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0xe1b2bb9d]

/-- Table 397. -/
def BoxStyle.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "S") }, { object := (.name "D") }]
  default := some (.value (.name "S"))
  prose := [0x97137296, 0x1e190b16, 0xb5df7901, 0x5f63c651, 0x1ceff53e]

/-- Table 397. -/
def BoxStyle.D : Entry where
  key := .name "D"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.integer 3)]))
  refers := [.clause "8.4.3.6"]
  prose := [0x22ff0c68, 0x75195e58, 0x53e15149]

/-- Table 397. -/
def BoxStyle : Table where
  number := "397"
  clause := "14.11.2.2"
  entries := [BoxStyle.C, BoxStyle.W, BoxStyle.S, BoxStyle.D]

/-- Table 398. -/
def PrinterMarkAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "PrinterMark") }]
  isClosed := true

/-- Table 398. -/
def PrinterMarkAnnotation.MN : Entry where
  key := .name "MN"
  kinds := [.name]
  needs := [.optional]
  prose := [0xdd4efc45]

/-- Table 398. -/
def PrinterMarkAnnotation : Table where
  number := "398"
  clause := "14.11.3"
  entries := [PrinterMarkAnnotation.Subtype, PrinterMarkAnnotation.MN]

/-- Table 399. -/
def PrinterMarkForm.MarkStyle : Entry where
  key := .name "MarkStyle"
  kinds := [.textString]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0x2d429448]

/-- Table 399. -/
def PrinterMarkForm.Colorants : Entry where
  key := .name "Colorants"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "8.6.6.4"]
  prose := [0xa8bd47af, 0x289397ed, 0x32d6024f]

/-- Table 399. -/
def PrinterMarkForm : Table where
  number := "399"
  clause := "14.11.3"
  entries := [PrinterMarkForm.MarkStyle, PrinterMarkForm.Colorants]

/-- Table 400. -/
def Separation.Pages : Entry where
  key := .name "Pages"
  kinds := [.array]
  needs := [.required]
  items := some { areIndirect := true }
  prose := [0x31e31a6c, 0xc216d9eb]

/-- Table 400. -/
def Separation.DeviceColorant : Entry where
  key := .name "DeviceColorant"
  kinds := [.name, .string]
  needs := [.required]
  prose := [0x3fe8ed82]

/-- Table 400. -/
def Separation.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "8.6.6.4", .clause "8.6.6.5"]
  prose := [0xfd4e1409, 0x712557bd, 0xd734687f, 0x91c4d1c6]

/-- Table 400. -/
def Separation : Table where
  number := "400"
  clause := "14.11.4"
  entries := [Separation.Pages, Separation.DeviceColorant, Separation.ColorSpace]

/-- Table 401. -/
def OutputIntent.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "OutputIntent") }]
  isClosed := true

/-- Table 401. -/
def OutputIntent.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  prose := [0x7c071593, 0xf140c512]

/-- Table 401. -/
def OutputIntent.OutputCondition : Entry where
  key := .name "OutputCondition"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x32b53700, 0xe6caa156]

/-- Table 401. -/
def OutputIntent.OutputConditionIdentifier : Entry where
  key := .name "OutputConditionIdentifier"
  kinds := [.textString]
  needs := [.required]
  prose := [0xde1ca7c4, 0xbdb68e3f, 0x4005afd6, 0xf3921859, 0xe6dcabe0, 0xcc0f083a]

/-- Table 401. -/
def OutputIntent.RegistryName : Entry where
  key := .name "RegistryName"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x19756904]

/-- Table 401. -/
def OutputIntent.Info : Entry where
  key := .name "Info"
  kinds := [.textString]
  needs := [.requiredIf (.fact .conditionIsNotStandard), .optionalIf (.not (.fact .conditionIsNotStandard))]
  prose := [0x3163f659]

/-- Table 401. -/
def OutputIntent.DestOutputProfile : Entry where
  key := .name "DestOutputProfile"
  kinds := [.stream]
  needs := [.requiredIf (.fact .conditionIsNotStandard), .optionalIf (.not (.fact .conditionIsNotStandard))]
  refers := [.clause "8.6.5.5"]
  prose := [0x4fe253c4, 0x5c81e1e1, 0x2a83adb8]

/-- Table 401. -/
def OutputIntent.DestOutputProfileRef : Entry where
  key := .name "DestOutputProfileRef"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "402"]
  prose := [0x3e7d6e70, 0xb79a1496]

/-- Table 401. -/
def OutputIntent.MixingHints : Entry where
  key := .name "MixingHints"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "72"]
  prose := [0xbc7f05b0, 0x547d6905, 0x88befbed]

/-- Table 401. -/
def OutputIntent.SpectralData : Entry where
  key := .name "SpectralData"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "8.6.6.4", .clause "7.3.5"]
  prose := [0xb84099c2, 0x38fa6602, 0x9d83bc76, 0xfe35f9f3, 0x580ce1f0]

/-- Table 401. -/
def OutputIntent : Table where
  number := "401"
  clause := "14.11.5"
  entries := [OutputIntent.Type, OutputIntent.S, OutputIntent.OutputCondition, OutputIntent.OutputConditionIdentifier,
    OutputIntent.RegistryName, OutputIntent.Info, OutputIntent.DestOutputProfile, OutputIntent.DestOutputProfileRef,
    OutputIntent.MixingHints, OutputIntent.SpectralData]

/-- Table 402. -/
def DestOutputProfileReference.CheckSum : Entry where
  key := .name "CheckSum"
  kinds := [.string]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "7.11.4"]
  prose := [0xcbd6832a]

/-- Table 402. -/
def DestOutputProfileReference.ColorantTable : Entry where
  key := .name "ColorantTable"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .name }
  prose := [0x180ed892, 0x3337e51d]

/-- Table 402. -/
def DestOutputProfileReference.ICCVersion : Entry where
  key := .name "ICCVersion"
  kinds := [.string]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xbb19236a]

/-- Table 402. -/
def DestOutputProfileReference.ProfileCS : Entry where
  key := .name "ProfileCS"
  kinds := [.string]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x6e231778]

/-- Table 402. -/
def DestOutputProfileReference.ProfileName : Entry where
  key := .name "ProfileName"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb6b08eef]

/-- Table 402. -/
def DestOutputProfileReference.URLs : Entry where
  key := .name "URLs"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "43", .clause "7.11.5"]
  prose := [0xf4ca5dfc]

/-- Table 402. -/
def DestOutputProfileReference : Table where
  number := "402"
  clause := "14.11.5"
  entries := [DestOutputProfileReference.CheckSum, DestOutputProfileReference.ColorantTable, DestOutputProfileReference.ICCVersion,
    DestOutputProfileReference.ProfileCS, DestOutputProfileReference.ProfileName, DestOutputProfileReference.URLs]

/-- Table 403. -/
def TrapNetworkAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "TrapNet") }]
  isClosed := true

/-- Table 403. -/
def TrapNetworkAnnotation.LastModified : Entry where
  key := .name "LastModified"
  kinds := [.date]
  needs := [.requiredIf (.lacksAll ["Version", "AnnotStates"]), .absentIf (.hasAll ["Version", "AnnotStates"]), .since ⟨1, 4⟩]
  refers := [.clause "7.9.4"]
  prose := [0xcbd63d58]

/-- Table 403. -/
def TrapNetworkAnnotation.Version : Entry where
  key := .name "Version"
  kinds := [.array]
  needs := [.requiredIf (.has "AnnotStates"), .absentIf (.has "LastModified")]
  refers := [.clause "7.7.3.3", .clause "7.8.3", .clause "8.10", .clause "14.11.7"]
  prose := [0x8ca97295, 0xee01425d, 0xf892d79a, 0x77a7b1c6, 0x0b6178c1, 0x5c5b19a7, 0x63f4af4b]

/-- Table 403. -/
def TrapNetworkAnnotation.AnnotStates : Entry where
  key := .name "AnnotStates"
  kinds := [.array]
  needs := [.requiredIf (.has "Version"), .absentIf (.has "LastModified")]
  items := some { kind := some .name }
  refers := [.clause "7.7.3.3"]
  prose := [0x463c573b, 0x2d5eb312, 0xf2343391, 0xe5de98ca]

/-- Table 403. -/
def TrapNetworkAnnotation.FontFauxing : Entry where
  key := .name "FontFauxing"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  prose := [0xc03ff6c5]

/-- Table 403. -/
def TrapNetworkAnnotation : Table where
  number := "403"
  clause := "14.11.6.2"
  entries := [TrapNetworkAnnotation.Subtype, TrapNetworkAnnotation.LastModified, TrapNetworkAnnotation.Version,
    TrapNetworkAnnotation.AnnotStates, TrapNetworkAnnotation.FontFauxing]

/-- Table 404. -/
def TrapNetworkAppearance.PCM : Entry where
  key := .name "PCM"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "DeviceGray") }, { object := (.name "DeviceRGB") }, { object := (.name "DeviceCMYK") },
    { object := (.name "DeviceCMY") }, { object := (.name "DeviceRGBK") }, { object := (.name "DeviceN") }]
  isClosed := true
  prose := [0x8297124d]

/-- Table 404. -/
def TrapNetworkAppearance.SeparationColorNames : Entry where
  key := .name "SeparationColorNames"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .name }
  prose := [0xe5ed9c7d, 0x4ecdf9a9, 0x38cb8255]

/-- Table 404. -/
def TrapNetworkAppearance.TrapRegions : Entry where
  key := .name "TrapRegions"
  kinds := [.array]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  items := some { areIndirect := true }
  prose := [0x84a67fc0, 0x1252b8df, 0xa0ac5215]

/-- Table 404. -/
def TrapNetworkAppearance.TrapStyles : Entry where
  key := .name "TrapStyles"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xca0e74c7]

/-- Table 404. -/
def TrapNetworkAppearance : Table where
  number := "404"
  clause := "14.11.6.3"
  entries := [TrapNetworkAppearance.PCM, TrapNetworkAppearance.SeparationColorNames, TrapNetworkAppearance.TrapRegions,
    TrapNetworkAppearance.TrapStyles]

/-- Table 405. -/
def OpiVersion.versions : Entry where
  key := .every .versions
  kinds := [.dictionary]
  needs := [.required, .since ⟨1, 2⟩]
  refers := [.table "406", .table "407"]
  prose := [0x585fea7d, 0x19076659]

/-- Table 405. -/
def OpiVersion : Table where
  number := "405"
  clause := "14.11.7"
  entries := [OpiVersion.versions]

/-- Table 406. -/
def Opi13.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "OPI") }]
  isClosed := true

/-- Table 406. -/
def Opi13.Version : Entry where
  key := .name "Version"
  kinds := [.number]
  needs := [.required]
  prose := [0x879f2f9b]

/-- Table 406. -/
def Opi13.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0xbbbdcb08, 0xcffa7250]

/-- Table 406. -/
def Opi13.ID : Entry where
  key := .name "ID"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0xac8e87ce, 0x967dcdb5]

/-- Table 406. -/
def Opi13.Comments : Entry where
  key := .name "Comments"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x83a1f15f, 0x9a524761]

/-- Table 406. -/
def Opi13.Size : Entry where
  key := .name "Size"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .integer, count := some 2 }
  prose := [0x06161b5f, 0x64aacb5a, 0xdb6f66a4, 0x8d4d00dc]

/-- Table 406. -/
def Opi13.CropRect : Entry where
  key := .name "CropRect"
  kinds := [.rectangle]
  needs := [.required]
  items := some { kind := some .integer, count := some 4 }
  prose := [0xcb3e3536, 0xf36aa532, 0x9a7fae45, 0xb480d6d8]

/-- Table 406. -/
def Opi13.CropFixed : Entry where
  key := .name "CropFixed"
  kinds := [.array]
  needs := [.optional]
  default := some (.entry "CropRect")
  prose := [0x9cd540f1, 0x45f3eb6b]

/-- Table 406. -/
def Opi13.Position : Entry where
  key := .name "Position"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 8 }
  prose := [0x0ce38623, 0xf153556a, 0x911c856a, 0xba49f844, 0xb17390c4, 0x6e2b3578, 0xd785b8ea]

/-- Table 406. -/
def Opi13.Resolution : Entry where
  key := .name "Resolution"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2 }
  prose := [0x0d90276c, 0xf717b9b7, 0x374c831d, 0x67c0e383]

/-- Table 406. -/
def Opi13.ColorType : Entry where
  key := .name "ColorType"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Process") }, { object := (.name "Spot") }, { object := (.name "Separation") }]
  isClosed := true
  default := some (.value (.name "Spot"))
  prose := [0x72b283f1, 0xa938ff34]

/-- Table 406. -/
def Opi13.Color : Entry where
  key := .name "Color"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  prose := [0xdd238ebb, 0x84104439, 0x6ea6751e, 0x1ebd703c, 0x9509a2fc, 0x1bbabba7]

/-- Table 406. -/
def Opi13.Tint : Entry where
  key := .name "Tint"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0x82b6b387, 0x7cae1bc7]

/-- Table 406. -/
def Opi13.Overprint : Entry where
  key := .name "Overprint"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x88a071dd, 0xd34782f8]

/-- Table 406. -/
def Opi13.ImageType : Entry where
  key := .name "ImageType"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .integer, count := some 2 }
  prose := [0x312b680a, 0x64aacb5a, 0x12cd8a3c, 0x3f027d77]

/-- Table 406. -/
def Opi13.GrayMap : Entry where
  key := .name "GrayMap"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .integer }
  prose := [0x57cbfe41, 0x99d2169c]

/-- Table 406. -/
def Opi13.Transparency : Entry where
  key := .name "Transparency"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x6b8adba6, 0xfb17c2bb]

/-- Table 406. -/
def Opi13.Tags : Entry where
  key := .name "Tags"
  kinds := [.array]
  needs := [.optional]
  prose := [0x9ab37369, 0xff1f0d3c, 0xd18e9005, 0x7bb9db38]

/-- Table 406. -/
def Opi13 : Table where
  number := "406"
  clause := "14.11.7"
  entries := [Opi13.Type, Opi13.Version, Opi13.F, Opi13.ID, Opi13.Comments, Opi13.Size, Opi13.CropRect, Opi13.CropFixed, Opi13.Position,
    Opi13.Resolution, Opi13.ColorType, Opi13.Color, Opi13.Tint, Opi13.Overprint, Opi13.ImageType, Opi13.GrayMap, Opi13.Transparency,
    Opi13.Tags]

/-- Table 407. -/
def Opi20.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "OPI") }]
  isClosed := true

/-- Table 407. -/
def Opi20.Version : Entry where
  key := .name "Version"
  kinds := [.number]
  needs := [.required]
  prose := [0x165a49c4]

/-- Table 407. -/
def Opi20.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0x9e3be0a3, 0x972eb65e]

/-- Table 407. -/
def Opi20.MainImage : Entry where
  key := .name "MainImage"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x78181668, 0x2e3eeb41]

/-- Table 407. -/
def Opi20.Tags : Entry where
  key := .name "Tags"
  kinds := [.array]
  needs := [.optional]
  prose := [0xa0c6207f, 0xff1f0d3c, 0xd18e9005, 0x187ac039]

/-- Table 407. -/
def Opi20.Size : Entry where
  key := .name "Size"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2 }
  prose := [0x7651deb0, 0xf717b9b7, 0x36077bc3, 0x8d4d00dc]

/-- Table 407. -/
def Opi20.CropRect : Entry where
  key := .name "CropRect"
  kinds := [.rectangle]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  prose := [0x121379e5, 0x3afc308b, 0x9a7fae45, 0xb480d6d8, 0x5c548261, 0x658f750c, 0x95f01878, 0x96a86583, 0xa862e665, 0x8bb0e36c]

/-- Table 407. -/
def Opi20.Overprint : Entry where
  key := .name "Overprint"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xbab71463, 0xd34782f8]

/-- Table 407. -/
def Opi20.Inks : Entry where
  key := .name "Inks"
  kinds := [.name, .array]
  needs := [.optional]
  prose := [0x5da11366, 0xf1762cfe, 0xa13163f7, 0x870e7251, 0xcd751ec8]

/-- Table 407. -/
def Opi20.IncludedImageDimensions : Entry where
  key := .name "IncludedImageDimensions"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .integer, count := some 2 }
  prose := [0x18886a77, 0x64aacb5a, 0xdb6f66a4, 0x6c295f01]

/-- Table 407. -/
def Opi20.IncludedImageQuality : Entry where
  key := .name "IncludedImageQuality"
  kinds := [.number]
  needs := [.optional]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  isClosed := true
  prose := [0x91061eaf, 0x3affe339]

/-- Table 407. -/
def Opi20 : Table where
  number := "407"
  clause := "14.11.7"
  entries := [Opi20.Type, Opi20.Version, Opi20.F, Opi20.MainImage, Opi20.Tags, Opi20.Size, Opi20.CropRect, Opi20.Overprint, Opi20.Inks,
    Opi20.IncludedImageDimensions, Opi20.IncludedImageQuality]

/-- Table 408. -/
def DocumentPartRoot.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "DPartRoot") }]
  isClosed := true

/-- Table 408. -/
def DocumentPartRoot.DPartRootNode : Entry where
  key := .name "DPartRootNode"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  prose := [0xd4dbeade]

/-- Table 408. -/
def DocumentPartRoot.RecordLevel : Entry where
  key := .name "RecordLevel"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xed586988, 0x2a58657c]

/-- Table 408. -/
def DocumentPartRoot.NodeNameList : Entry where
  key := .name "NodeNameList"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .name }
  prose := [0xbeb03ff6, 0xc82bd5c9, 0xba382c43]

/-- Table 408. -/
def DocumentPartRoot : Table where
  number := "408"
  clause := "14.12.4.1"
  entries := [DocumentPartRoot.Type, DocumentPartRoot.DPartRootNode, DocumentPartRoot.RecordLevel, DocumentPartRoot.NodeNameList]

/-- Table 409. -/
def DocumentPart.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "DPart") }]
  isClosed := true

/-- Table 409. -/
def DocumentPart.Parent : Entry where
  key := .name "Parent"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0xc1168dc1, 0xf44369fe]

/-- Table 409. -/
def DocumentPart.DParts : Entry where
  key := .name "DParts"
  kinds := [.array]
  needs := [.absentIf (.has "Start"), .since ⟨2, 0⟩]
  items := some { kind := some .array }
  prose := [0xf0c2f271, 0x6bc611e3, 0x2dec6719]

/-- Table 409. -/
def DocumentPart.Start : Entry where
  key := .name "Start"
  kinds := [.dictionary]
  needs := [.absentIf (.has "DParts"), .indirect, .since ⟨2, 0⟩]
  prose := [0x2bd93855]

/-- Table 409. -/
def DocumentPart.End : Entry where
  key := .name "End"
  kinds := [.dictionary]
  needs := [.requiredIf (.and (.has "Start") (.fact .rangeHasSeveralPages)),
    .absentIf (.not (.and (.has "Start") (.fact .rangeHasSeveralPages))), .indirect, .since ⟨2, 0⟩]
  prose := [0x40d17b64]

/-- Table 409. -/
def DocumentPart.DPM : Entry where
  key := .name "DPM"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x5857b33f]

/-- Table 409. -/
def DocumentPart.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.8"]
  prose := [0x42a166de, 0x54c0c8b7]

/-- Table 409. -/
def DocumentPart.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  refers := [.clause "14.3.2"]
  prose := [0x366777e8]

/-- Table 409. -/
def DocumentPart : Table where
  number := "409"
  clause := "14.12.4.1"
  entries := [DocumentPart.Type, DocumentPart.Parent, DocumentPart.DParts, DocumentPart.Start, DocumentPart.End, DocumentPart.DPM,
    DocumentPart.AF, DocumentPart.Metadata]

/-- Table 409a. -/
def AssociatedFiles.MCAF : Entry where
  key := .name "MCAF"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3"]
  prose := [0x181ccb1e, 0x24294d32]

/-- Table 409a. -/
def AssociatedFiles : Table where
  number := "409a"
  clause := "14.13.5"
  entries := [AssociatedFiles.MCAF]

end Pdf.Gen

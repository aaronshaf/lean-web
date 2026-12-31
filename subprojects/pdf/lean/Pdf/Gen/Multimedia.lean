import Pdf.Table

namespace Pdf.Gen

/-- Table 277. -/
def Rendition.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Rendition") }]
  isClosed := true

/-- Table 277. -/
def Rendition.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  prose := [0xd3eae4e4, 0x7a7d07b5, 0x01280c7f]

/-- Table 277. -/
def Rendition.N : Entry where
  key := .name "N"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x8985f791]

/-- Table 277. -/
def Rendition.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "278"]
  prose := [0x415385d9]

/-- Table 277. -/
def Rendition.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "278"]
  prose := [0x6c198cd0]

/-- Table 277. -/
def Rendition : Table where
  number := "277"
  clause := "13.2.3.1"
  entries := [Rendition.Type, Rendition.S, Rendition.N, Rendition.MH, Rendition.BE]

/-- Table 278. -/
def RenditionMhBe.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "279", .clause "13.2.2"]
  prose := [0x558e4d67, 0xb7b44be4, 0xdef32dfe, 0x4ce8ec99]

/-- Table 278. -/
def RenditionMhBe : Table where
  number := "278"
  clause := "13.2.3.1"
  entries := [RenditionMhBe.C]

/-- Table 279. -/
def MediaCriteria.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaCriteria") }]
  isClosed := true

/-- Table 279. -/
def MediaCriteria.A : Entry where
  key := .name "A"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0x6bc0473a]

/-- Table 279. -/
def MediaCriteria.C : Entry where
  key := .name "C"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0x005d0736]

/-- Table 279. -/
def MediaCriteria.O : Entry where
  key := .name "O"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0x59b7ac89]

/-- Table 279. -/
def MediaCriteria.S : Entry where
  key := .name "S"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0x3710214d]

/-- Table 279. -/
def MediaCriteria.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.optional]
  prose := [0xf92df387]

/-- Table 279. -/
def MediaCriteria.D : Entry where
  key := .name "D"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "280"]
  prose := [0x9b2cc4a0]

/-- Table 279. -/
def MediaCriteria.Z : Entry where
  key := .name "Z"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "281"]
  prose := [0xe6de9d76]

/-- Table 279. -/
def MediaCriteria.V : Entry where
  key := .name "V"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "13.2.7.4"]
  prose := [0x542d2dbc, 0x90e7248c]

/-- Table 279. -/
def MediaCriteria.P : Entry where
  key := .name "P"
  kinds := [.array]
  needs := [.optional]
  refers := [.table "29"]
  prose := [0xc9302b87, 0xf9f31b19]

/-- Table 279. -/
def MediaCriteria.L : Entry where
  key := .name "L"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "14.9.2.2"]
  prose := [0x9e001471, 0x50770ae4]

/-- Table 279. -/
def MediaCriteria : Table where
  number := "279"
  clause := "13.2.3.1"
  entries := [MediaCriteria.Type, MediaCriteria.A, MediaCriteria.C, MediaCriteria.O, MediaCriteria.S, MediaCriteria.R, MediaCriteria.D,
    MediaCriteria.Z, MediaCriteria.V, MediaCriteria.P, MediaCriteria.L]

/-- Table 280. -/
def MinimumBitDepth.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MinBitDepth") }]
  isClosed := true

/-- Table 280. -/
def MinimumBitDepth.V : Entry where
  key := .name "V"
  kinds := [.integer]
  needs := [.required]
  prose := [0x7c9dfb35]

/-- Table 280. -/
def MinimumBitDepth.M : Entry where
  key := .name "M"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "304"]
  prose := [0x7bec4c2d, 0xd837c0cd]

/-- Table 280. -/
def MinimumBitDepth : Table where
  number := "280"
  clause := "13.2.3.1"
  entries := [MinimumBitDepth.Type, MinimumBitDepth.V, MinimumBitDepth.M]

/-- Table 281. -/
def MinimumScreenSize.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MinScreenSize") }]
  isClosed := true

/-- Table 281. -/
def MinimumScreenSize.V : Entry where
  key := .name "V"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .integer, count := some 2 }
  prose := [0x216b9117, 0x5f5e666e]

/-- Table 281. -/
def MinimumScreenSize.M : Entry where
  key := .name "M"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "304"]
  prose := [0x7bec4c2d, 0x5f59929d]

/-- Table 281. -/
def MinimumScreenSize : Table where
  number := "281"
  clause := "13.2.3.1"
  entries := [MinimumScreenSize.Type, MinimumScreenSize.V, MinimumScreenSize.M]

/-- Table 282. -/
def MediaRendition.C : Entry where
  key := .name "C"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.4"]
  prose := [0x119f33cb]

/-- Table 282. -/
def MediaRendition.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.requiredIf (.lacks "C"), .optionalIf (.has "C")]
  refers := [.clause "13.2.5", .table "290"]
  prose := [0x1cabe379, 0x72206511]

/-- Table 282. -/
def MediaRendition.SP : Entry where
  key := .name "SP"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.6", .table "293"]
  prose := [0xb2b47c1c, 0xd608ba48]

/-- Table 282. -/
def MediaRendition : Table where
  number := "282"
  clause := "13.2.3.2"
  entries := [MediaRendition.C, MediaRendition.P, MediaRendition.SP]

/-- Table 283. -/
def SelectorRendition.R : Entry where
  key := .name "R"
  kinds := [.array]
  needs := [.required]
  prose := [0x9b2fa715, 0x251a3ab1, 0x98c73cd1]

/-- Table 283. -/
def SelectorRendition : Table where
  number := "283"
  clause := "13.2.3.3"
  entries := [SelectorRendition.R]

/-- Table 284. -/
def MediaClip.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaClip") }]
  isClosed := true

/-- Table 284. -/
def MediaClip.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  refers := [.clause "13.2.4.2", .clause "13.2.4.3"]
  prose := [0xc337e2ee, 0xa3a9f151, 0xc0dfea7d]

/-- Table 284. -/
def MediaClip.N : Entry where
  key := .name "N"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xae1e441d]

/-- Table 284. -/
def MediaClip : Table where
  number := "284"
  clause := "13.2.4.1"
  entries := [MediaClip.Type, MediaClip.S, MediaClip.N]

/-- Table 285. -/
def MediaClipData.D : Entry where
  key := .name "D"
  kinds := [.fileSpecification, .stream]
  needs := [.required]
  prose := [0x29619fbf]

/-- Table 285. -/
def MediaClipData.CT : Entry where
  key := .name "CT"
  kinds := [.asciiString]
  needs := [.optional, .absentIf (.fact .dataIsFormXObject)]
  prose := [0x23214cd9, 0x3af2b959]

/-- Table 285. -/
def MediaClipData.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "286"]
  prose := [0x5aac6a27, 0x8cb5e139]

/-- Table 285. -/
def MediaClipData.Alt : Entry where
  key := .name "Alt"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "14.9.2.4"]
  prose := [0x0958eb51]

/-- Table 285. -/
def MediaClipData.PL : Entry where
  key := .name "PL"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.7.2"]
  prose := [0x0f1e46eb, 0x96ae2773]

/-- Table 285. -/
def MediaClipData.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "289"]
  prose := [0x7604a0a5]

/-- Table 285. -/
def MediaClipData.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "289"]
  prose := [0x698aef82]

/-- Table 285. -/
def MediaClipData : Table where
  number := "285"
  clause := "13.2.4.2"
  entries := [MediaClipData.D, MediaClipData.CT, MediaClipData.P, MediaClipData.Alt, MediaClipData.PL, MediaClipData.MH, MediaClipData.BE]

/-- Table 286. -/
def MediaPermissions.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaPermissions") }]
  isClosed := true

/-- Table 286. -/
def MediaPermissions.TF : Entry where
  key := .name "TF"
  kinds := [.asciiString]
  needs := [.optional]
  values := [{ object := (.string "TEMPNEVER".toUTF8) }, { object := (.string "TEMPEXTRACT".toUTF8) },
    { object := (.string "TEMPACCESS".toUTF8) }, { object := (.string "TEMPALWAYS".toUTF8) }]
  isClosed := true
  default := some (.value (.string "TEMPNEVER".toUTF8))
  refers := [.table "22"]
  prose := [0x4096e76e, 0xdc6ff6f8, 0x8c0ab105, 0x5c10215b, 0x3af582c2, 0xa0fd6661]

/-- Table 286. -/
def MediaPermissions : Table where
  number := "286"
  clause := "13.2.4.2"
  entries := [MediaPermissions.Type, MediaPermissions.TF]

/-- Table 287. -/
def MediaClipDataMhBe.BU : Entry where
  key := .name "BU"
  kinds := [.asciiString]
  needs := [.optional]
  prose := [0x48ddfba2]

/-- Table 287. -/
def MediaClipDataMhBe : Table where
  number := "287"
  clause := "13.2.4.2"
  entries := [MediaClipDataMhBe.BU]

/-- Table 288. -/
def MediaClipSection.D : Entry where
  key := .name "D"
  kinds := [.dictionary]
  needs := [.required]
  prose := [0x04829c31]

/-- Table 288. -/
def MediaClipSection.Alt : Entry where
  key := .name "Alt"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "14.9.2.4"]
  prose := [0x84dcc1e3]

/-- Table 288. -/
def MediaClipSection.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "289"]
  prose := [0x27ce71f8]

/-- Table 288. -/
def MediaClipSection.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "289"]
  prose := [0x69fd94ce]

/-- Table 288. -/
def MediaClipSection : Table where
  number := "288"
  clause := "13.2.4.3"
  entries := [MediaClipSection.D, MediaClipSection.Alt, MediaClipSection.MH, MediaClipSection.BE]

/-- Table 289. -/
def MediaClipSectionMhBe.B : Entry where
  key := .name "B"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.6.2"]
  prose := [0xfd70064d, 0x1421d79b]

/-- Table 289. -/
def MediaClipSectionMhBe.E : Entry where
  key := .name "E"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.6.2"]
  prose := [0xc4394ab5, 0xccfd4dc0]

/-- Table 289. -/
def MediaClipSectionMhBe : Table where
  number := "289"
  clause := "13.2.4.3"
  entries := [MediaClipSectionMhBe.B, MediaClipSectionMhBe.E]

/-- Table 290. -/
def MediaPlayParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaPlayParams") }]
  isClosed := true

/-- Table 290. -/
def MediaPlayParameters.PL : Entry where
  key := .name "PL"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.2.7.2"]
  prose := [0x0f1e46eb, 0xc75decaf]

/-- Table 290. -/
def MediaPlayParameters.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "291"]
  prose := [0x279cfca5]

/-- Table 290. -/
def MediaPlayParameters.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "291"]
  prose := [0x3301149a]

/-- Table 290. -/
def MediaPlayParameters : Table where
  number := "290"
  clause := "13.2.5"
  entries := [MediaPlayParameters.Type, MediaPlayParameters.PL, MediaPlayParameters.MH, MediaPlayParameters.BE]

/-- Table 291. -/
def MediaPlayParametersMhBe.V : Entry where
  key := .name "V"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 100))
  prose := [0xcb160b54, 0xca70cc29]

/-- Table 291. -/
def MediaPlayParametersMhBe.C : Entry where
  key := .name "C"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x18aded2e]

/-- Table 291. -/
def MediaPlayParametersMhBe.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) },
    { object := (.integer 4) }, { object := (.integer 5) }]
  default := some (.value (.integer 5))
  prose := [0x5ac2e5a1, 0xd22a798f, 0x8d75a8d3, 0xbb33cf0a, 0x7be63ef6, 0x84276c60, 0x7be63ef6, 0x89deaa22, 0xb59ba35b, 0x74c1ee8d,
    0x79929299]

/-- Table 291. -/
def MediaPlayParametersMhBe.D : Entry where
  key := .name "D"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "292"]
  prose := [0x45b98dd4, 0xfbb74c91]

/-- Table 291. -/
def MediaPlayParametersMhBe.A : Entry where
  key := .name "A"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x6fb3e115, 0xbbcbd086, 0x9a690728]

/-- Table 291. -/
def MediaPlayParametersMhBe.RC : Entry where
  key := .name "RC"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0x869f4552, 0x4c28f0bf]

/-- Table 291. -/
def MediaPlayParametersMhBe : Table where
  number := "291"
  clause := "13.2.5"
  entries := [MediaPlayParametersMhBe.V, MediaPlayParametersMhBe.C, MediaPlayParametersMhBe.F, MediaPlayParametersMhBe.D,
    MediaPlayParametersMhBe.A, MediaPlayParametersMhBe.RC]

/-- Table 292. -/
def MediaDuration.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaDuration") }]
  isClosed := true

/-- Table 292. -/
def MediaDuration.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "I") }, { object := (.name "F") }, { object := (.name "T") }]
  isClosed := true
  prose := [0x1e5e9ce3, 0x5210d2fa, 0xe39f0a76, 0xcb690066, 0x22d014be]

/-- Table 292. -/
def MediaDuration.T : Entry where
  key := .name "T"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "S" [(.name "T")]), .onlyIf (.is "S" [(.name "T")])]
  refers := [.table "300"]
  prose := [0x2e80cc56, 0xc29018e7]

/-- Table 292. -/
def MediaDuration : Table where
  number := "292"
  clause := "13.2.5"
  entries := [MediaDuration.Type, MediaDuration.S, MediaDuration.T]

/-- Table 293. -/
def MediaScreenParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaScreenParams") }]
  isClosed := true

/-- Table 293. -/
def MediaScreenParameters.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "294"]
  prose := [0xd83a26d8]

/-- Table 293. -/
def MediaScreenParameters.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "294"]
  prose := [0xf64bc133]

/-- Table 293. -/
def MediaScreenParameters : Table where
  number := "293"
  clause := "13.2.6.1"
  entries := [MediaScreenParameters.Type, MediaScreenParameters.MH, MediaScreenParameters.BE]

/-- Table 294. -/
def MediaScreenParametersMhBe.W : Entry where
  key := .name "W"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  isClosed := true
  default := some (.value (.integer 3))
  refers := [.clause "12.5.6.18"]
  prose := [0xc7a86766, 0x235d79a2, 0xb1f1ebcc, 0x8b0f4174, 0x3144e478, 0xba84f2ec]

/-- Table 294. -/
def MediaScreenParametersMhBe.B : Entry where
  key := .name "B"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.viewers)
  prose := [0x57e74df6, 0x96d84b2f, 0x3ae9ef60, 0x90fa5de3, 0x28707e38, 0x5280d4e2]

/-- Table 294. -/
def MediaScreenParametersMhBe.O : Entry where
  key := .name "O"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0xceb2b1bd, 0x729531a8, 0x6fa77218, 0x8842cd1a, 0x539056cd]

/-- Table 294. -/
def MediaScreenParametersMhBe.M : Entry where
  key := .name "M"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.table "304"]
  prose := [0xf48e0dd2, 0x4471dfff, 0xf214d6c4, 0xba84f2ec]

/-- Table 294. -/
def MediaScreenParametersMhBe.F : Entry where
  key := .name "F"
  kinds := [.dictionary]
  needs := [.requiredIf (.is "W" [(.integer 0)]), .onlyIf (.is "W" [(.integer 0)])]
  refers := [.table "295"]
  prose := [0xfe22aba8]

/-- Table 294. -/
def MediaScreenParametersMhBe : Table where
  number := "294"
  clause := "13.2.6.1"
  entries := [MediaScreenParametersMhBe.W, MediaScreenParametersMhBe.B, MediaScreenParametersMhBe.O, MediaScreenParametersMhBe.M,
    MediaScreenParametersMhBe.F]

/-- Table 295. -/
def FloatingWindowParameters.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "FWParams") }]
  isClosed := true

/-- Table 295. -/
def FloatingWindowParameters.D : Entry where
  key := .name "D"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .integer, count := some 2 }
  prose := [0x27af94a2, 0x2bcc61a4]

/-- Table 295. -/
def FloatingWindowParameters.RT : Entry where
  key := .name "RT"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  isClosed := true
  default := some (.value (.integer 0))
  refers := [.table "294"]
  prose := [0x9984b31e, 0xb0f81066, 0x3307fae5, 0x845cfaff, 0x9384af4f]

/-- Table 295. -/
def FloatingWindowParameters.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) },
    { object := (.integer 4) }, { object := (.integer 5) }, { object := (.integer 6) }, { object := (.integer 7) },
    { object := (.integer 8) }]
  isClosed := true
  default := some (.value (.integer 4))
  prose := [0x20ac890d, 0x8c7ac4ad, 0xc5026723, 0xe57f0589, 0xa3d6ffc0, 0xe962736b, 0x4535b14b, 0x76c436f8, 0x11e3bb40, 0x0795805f]

/-- Table 295. -/
def FloatingWindowParameters.O : Entry where
  key := .name "O"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  isClosed := true
  default := some (.value (.integer 1))
  prose := [0x55df4f1e, 0x871cc5d9, 0x84175c31, 0x52475839]

/-- Table 295. -/
def FloatingWindowParameters.T : Entry where
  key := .name "T"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0xbc198ad7]

/-- Table 295. -/
def FloatingWindowParameters.UC : Entry where
  key := .name "UC"
  kinds := [.boolean]
  needs := [.optional, .onlyIf (.is "T" [(.boolean true)])]
  default := some (.value (.boolean true))
  prose := [0x17aac04d]

/-- Table 295. -/
def FloatingWindowParameters.R : Entry where
  key := .name "R"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  isClosed := true
  default := some (.value (.integer 0))
  prose := [0xc9e976de, 0x03312235, 0xb4dc78ad, 0x2cb6f495]

/-- Table 295. -/
def FloatingWindowParameters.TT : Entry where
  key := .name "TT"
  kinds := [.array]
  needs := [.optional, .onlyIf (.is "T" [(.boolean true)])]
  refers := [.clause "14.9.2.4"]
  prose := [0x76b5938f, 0xad83d23e]

/-- Table 295. -/
def FloatingWindowParameters : Table where
  number := "295"
  clause := "13.2.6.1"
  entries := [FloatingWindowParameters.Type, FloatingWindowParameters.D, FloatingWindowParameters.RT, FloatingWindowParameters.P,
    FloatingWindowParameters.O, FloatingWindowParameters.T, FloatingWindowParameters.UC, FloatingWindowParameters.R,
    FloatingWindowParameters.TT]

/-- Table 296. -/
def MediaOffset.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaOffset") }]
  isClosed := true

/-- Table 296. -/
def MediaOffset.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "T") }, { object := (.name "F") }, { object := (.name "M") }]
  isClosed := true
  refers := [.table "297", .table "298", .table "299"]
  prose := [0x835f8ee1, 0xc92a8166, 0x0b2e105b, 0x9cec9e06, 0x01280c7f]

/-- Table 296. -/
def MediaOffset : Table where
  number := "296"
  clause := "13.2.6.2"
  entries := [MediaOffset.Type, MediaOffset.S]

/-- Table 297. -/
def MediaOffsetTime.T : Entry where
  key := .name "T"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.table "300"]
  prose := [0x771b58a5, 0x450410b9, 0xd4ba1ca4]

/-- Table 297. -/
def MediaOffsetTime : Table where
  number := "297"
  clause := "13.2.6.2"
  entries := [MediaOffsetTime.T]

/-- Table 298. -/
def MediaOffsetFrame.F : Entry where
  key := .name "F"
  kinds := [.integer]
  needs := [.required]
  prose := [0x3493a117, 0x6098884a]

/-- Table 298. -/
def MediaOffsetFrame : Table where
  number := "298"
  clause := "13.2.6.2"
  entries := [MediaOffsetFrame.F]

/-- Table 299. -/
def MediaOffsetMarker.M : Entry where
  key := .name "M"
  kinds := [.textString]
  needs := [.required]
  prose := [0x03ce44eb]

/-- Table 299. -/
def MediaOffsetMarker : Table where
  number := "299"
  clause := "13.2.6.2"
  entries := [MediaOffsetMarker.M]

/-- Table 300. -/
def Timespan.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Timespan") }]
  isClosed := true

/-- Table 300. -/
def Timespan.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "S") }]
  isClosed := true
  prose := [0x8056b2ae, 0x85ab38ad, 0x01280c7f]

/-- Table 300. -/
def Timespan.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required]
  prose := [0xa15636e6, 0x16662d8d, 0x9b32e836, 0xce771a65, 0x0fe7725a]

/-- Table 300. -/
def Timespan : Table where
  number := "300"
  clause := "13.2.6.3"
  entries := [Timespan.Type, Timespan.S, Timespan.V]

/-- Table 301. -/
def MediaPlayers.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaPlayers") }]
  isClosed := true

/-- Table 301. -/
def MediaPlayers.MU : Entry where
  key := .name "MU"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.table "302"]
  prose := [0x4dd2dfa5, 0xa927ca2b]

/-- Table 301. -/
def MediaPlayers.A : Entry where
  key := .name "A"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.table "302"]
  prose := [0x4a77c9c8, 0x861747bb]

/-- Table 301. -/
def MediaPlayers.NU : Entry where
  key := .name "NU"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.table "302"]
  prose := [0x6c967e72]

/-- Table 301. -/
def MediaPlayers : Table where
  number := "301"
  clause := "13.2.7.2.1"
  entries := [MediaPlayers.Type, MediaPlayers.MU, MediaPlayers.A, MediaPlayers.NU]

/-- Table 302. -/
def MediaPlayerInfo.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "MediaPlayerInfo") }]
  isClosed := true

/-- Table 302. -/
def MediaPlayerInfo.PID : Entry where
  key := .name "PID"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "13.2.7.4"]
  prose := [0x2858522e]

/-- Table 302. -/
def MediaPlayerInfo.MH : Entry where
  key := .name "MH"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x0d81befb, 0x8f1a6364]

/-- Table 302. -/
def MediaPlayerInfo.BE : Entry where
  key := .name "BE"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x246cfb97, 0x8f1a6364]

/-- Table 302. -/
def MediaPlayerInfo : Table where
  number := "302"
  clause := "13.2.7.3"
  entries := [MediaPlayerInfo.Type, MediaPlayerInfo.PID, MediaPlayerInfo.MH, MediaPlayerInfo.BE]

/-- Table 303. -/
def SoftwareIdentifier.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SoftwareIdentifier") }]
  isClosed := true

/-- Table 303. -/
def SoftwareIdentifier.U : Entry where
  key := .name "U"
  kinds := [.asciiString]
  needs := [.required]
  refers := [.clause "13.2.7.4.3"]
  prose := [0x415af09e]

/-- Table 303. -/
def SoftwareIdentifier.L : Entry where
  key := .name "L"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.integer 0)]))
  refers := [.clause "13.2.7.4.4"]
  prose := [0x1997c0a9]

/-- Table 303. -/
def SoftwareIdentifier.LI : Entry where
  key := .name "LI"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  refers := [.clause "13.2.7.4.4"]
  prose := [0x1752221f, 0xf700d22c]

/-- Table 303. -/
def SoftwareIdentifier.H : Entry where
  key := .name "H"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array []))
  refers := [.clause "13.2.7.4.4"]
  prose := [0x2e5b9913]

/-- Table 303. -/
def SoftwareIdentifier.HI : Entry where
  key := .name "HI"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  refers := [.clause "13.2.7.4.4"]
  prose := [0xbf652006, 0xf700d22c]

/-- Table 303. -/
def SoftwareIdentifier.OS : Entry where
  key := .name "OS"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString }
  default := some (.value (.array []))
  prose := [0xa9949641, 0xef8fc0ae, 0x21b64757, 0x00c571bf]

/-- Table 303. -/
def SoftwareIdentifier : Table where
  number := "303"
  clause := "13.2.7.4.1"
  entries := [SoftwareIdentifier.Type, SoftwareIdentifier.U, SoftwareIdentifier.L, SoftwareIdentifier.LI, SoftwareIdentifier.H,
    SoftwareIdentifier.HI, SoftwareIdentifier.OS]

/-- Table 305. -/
def Sound.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Sound") }]
  isClosed := true

/-- Table 305. -/
def Sound.R : Entry where
  key := .name "R"
  kinds := [.number]
  needs := [.required]
  prose := [0x2d042895]

/-- Table 305. -/
def Sound.C : Entry where
  key := .name "C"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x444fd2df]

/-- Table 305. -/
def Sound.B : Entry where
  key := .name "B"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 8))
  prose := [0x32d8bc79]

/-- Table 305. -/
def Sound.E : Entry where
  key := .name "E"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Raw") }, { object := (.name "Signed") }, { object := (.name "muLaw") }, { object := (.name "ALaw") }]
  default := some (.value (.name "Raw"))
  prose := [0x5b7e8726, 0x98855087, 0xf7dc0f38, 0xab98db47, 0x4402bbb4]

/-- Table 305. -/
def Sound.CO : Entry where
  key := .name "CO"
  kinds := [.name]
  needs := [.optional]
  refers := [.table "5", .clause "7.4"]
  prose := [0x61badaa2, 0x8aafb052]

/-- Table 305. -/
def Sound.CP : Entry where
  key := .name "CP"
  kinds := [.any]
  needs := [.optional]
  prose := [0x599ddb1b]

/-- Table 305. -/
def Sound : Table where
  number := "305"
  clause := "13.3"
  entries := [Sound.Type, Sound.R, Sound.C, Sound.B, Sound.E, Sound.CO, Sound.CP]

/-- Table 306. -/
def Movie.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0x3a2f77b8, 0xb302c793]

/-- Table 306. -/
def Movie.Aspect : Entry where
  key := .name "Aspect"
  kinds := [.array]
  needs := [.optional]
  prose := [0xafa85050, 0x8ebb155f]

/-- Table 306. -/
def Movie.Rotate : Entry where
  key := .name "Rotate"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x5bf08ac7, 0xcfa0255c]

/-- Table 306. -/
def Movie.Poster : Entry where
  key := .name "Poster"
  kinds := [.boolean, .stream]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "8.9"]
  prose := [0xb5fbb0af, 0xc2a726cb, 0xac7139d0]

/-- Table 306. -/
def Movie : Table where
  number := "306"
  clause := "13.4"
  entries := [Movie.F, Movie.Aspect, Movie.Rotate, Movie.Poster]

/-- Table 307. -/
def MovieActivation.Start : Entry where
  key := .name "Start"
  kinds := [.any]
  needs := [.optional]
  prose := [0x7d76b6c7, 0x9ddc3f1a, 0x7c64975d, 0x246f1cf8, 0xb8344e05]

/-- Table 307. -/
def MovieActivation.Duration : Entry where
  key := .name "Duration"
  kinds := [.any]
  needs := [.optional]
  prose := [0x28576588, 0xc6f5084c]

/-- Table 307. -/
def MovieActivation.Rate : Entry where
  key := .name "Rate"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0xda425d54, 0x9e2878e3]

/-- Table 307. -/
def MovieActivation.Volume : Entry where
  key := .name "Volume"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 1.0))
  prose := [0x8ee59300, 0xf1ce9063]

/-- Table 307. -/
def MovieActivation.ShowControls : Entry where
  key := .name "ShowControls"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x72710543]

/-- Table 307. -/
def MovieActivation.Mode : Entry where
  key := .name "Mode"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Once") }, { object := (.name "Open") }, { object := (.name "Repeat") }, { object := (.name "Palindrome") }]
  default := some (.value (.name "Once"))
  prose := [0x4d476e61, 0xe53f004e, 0x2548e198, 0x18ca869c, 0xdaf06792]

/-- Table 307. -/
def MovieActivation.Synchronous : Entry where
  key := .name "Synchronous"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x4d9ebadb, 0xbe1acd71, 0xf90fc87d]

/-- Table 307. -/
def MovieActivation.FWScale : Entry where
  key := .name "FWScale"
  kinds := [.array]
  needs := [.optional]
  refers := [.table "306"]
  prose := [0x14330e62, 0x89846c6a, 0x581812a0, 0x6649bd3b, 0x75889b03]

/-- Table 307. -/
def MovieActivation.FWPosition : Entry where
  key := .name "FWPosition"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.real 0.5), (.real 0.5)]))
  prose := [0x1be21cc3, 0x095bd102]

/-- Table 307. -/
def MovieActivation : Table where
  number := "307"
  clause := "13.4"
  entries := [MovieActivation.Start, MovieActivation.Duration, MovieActivation.Rate, MovieActivation.Volume, MovieActivation.ShowControls,
    MovieActivation.Mode, MovieActivation.Synchronous, MovieActivation.FWScale, MovieActivation.FWPosition]

/-- Table 308. -/
def Slideshow.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required, .since ⟨1, 4⟩]
  values := [{ object := (.name "SlideShow") }]
  isClosed := true

/-- Table 308. -/
def Slideshow.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨1, 4⟩]
  values := [{ object := (.name "Embedded") }]
  isClosed := true

/-- Table 308. -/
def Slideshow.Resources : Entry where
  key := .name "Resources"
  kinds := [.nameTree]
  needs := [.required, .since ⟨1, 4⟩]
  prose := [0x2f95dec1, 0x3d23548e]

/-- Table 308. -/
def Slideshow.StartResource : Entry where
  key := .name "StartResource"
  kinds := [.byteString]
  needs := [.required, .since ⟨1, 4⟩]
  prose := [0xef227ce3, 0xcb350c5c]

/-- Table 308. -/
def Slideshow : Table where
  number := "308"
  clause := "13.5"
  entries := [Slideshow.Type, Slideshow.Subtype, Slideshow.Resources, Slideshow.StartResource]

/-- Table 309. -/
def Annotation3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "3D") }]
  isClosed := true

/-- Table 309. -/
def Annotation3D.«3DD» : Entry where
  key := .name "3DD"
  kinds := [.stream, .dictionary]
  needs := [.required]
  refers := [.clause "13.6.3", .clause "13.6.3.3"]
  prose := [0xd314a297]

/-- Table 309. -/
def Annotation3D.«3DV» : Entry where
  key := .name "3DV"
  kinds := [.any]
  needs := [.optional]
  refers := [.clause "13.6.4", .table "311"]
  prose := [0x1c770f4d, 0xd4178d17, 0x697f8ec9, 0xb324c11a, 0x1d8eb0ec, 0x77fdbbef]

/-- Table 309. -/
def Annotation3D.«3DA» : Entry where
  key := .name "3DA"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "310"]
  prose := [0x4ea4b2c7, 0xfc3065db]

/-- Table 309. -/
def Annotation3D.«3DI» : Entry where
  key := .name "3DI"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0xdb6b3936, 0xe335c021, 0xd9942108]

/-- Table 309. -/
def Annotation3D.«3DB» : Entry where
  key := .name "3DB"
  kinds := [.rectangle]
  needs := [.optional]
  prose := [0xab3da640, 0xe0d087da, 0x87a75b0e, 0xd45d8f47]

/-- Table 309. -/
def Annotation3D.«3DU» : Entry where
  key := .name "3DU"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "325"]
  prose := [0x0a4092e6, 0x3d1e5a17]

/-- Table 309. -/
def Annotation3D.GEO : Entry where
  key := .name "GEO"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.10.2"]
  prose := [0xcda512c7, 0xe0eccc5f, 0x5085a257]

/-- Table 309. -/
def Annotation3D : Table where
  number := "309"
  clause := "13.6.2"
  entries := [Annotation3D.Subtype, Annotation3D.«3DD», Annotation3D.«3DV», Annotation3D.«3DA», Annotation3D.«3DI», Annotation3D.«3DB»,
    Annotation3D.«3DU», Annotation3D.GEO]

/-- Table 310. -/
def Activation3D.A : Entry where
  key := .name "A"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "PO") }, { object := (.name "PV") }, { object := (.name "XA") }]
  isClosed := true
  default := some (.value (.name "XA"))
  prose := [0x5a1bdfe2, 0xbb335083, 0xfd406c12, 0x4c4eb56a, 0xe495b3db, 0x8aa09582, 0xb7506844]

/-- Table 310. -/
def Activation3D.AIS : Entry where
  key := .name "AIS"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "I") }, { object := (.name "L") }]
  isClosed := true
  default := some (.value (.name "L"))
  prose := [0x057f41a2, 0x5a019cd2, 0x90ffea8b, 0x9751efe1]

/-- Table 310. -/
def Activation3D.D : Entry where
  key := .name "D"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "PC") }, { object := (.name "PI") }, { object := (.name "XD") }]
  isClosed := true
  default := some (.value (.name "PI"))
  prose := [0xf876d369, 0x995e5fe0, 0x89b1fb1c, 0xeeb49e3b, 0xe495b3db]

/-- Table 310. -/
def Activation3D.DIS : Entry where
  key := .name "DIS"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "U") }, { object := (.name "I") }, { object := (.name "L") }]
  isClosed := true
  default := some (.value (.name "U"))
  prose := [0x07d3d677, 0x64d37e90, 0x24ed8012, 0xa15604aa]

/-- Table 310. -/
def Activation3D.TB : Entry where
  key := .name "TB"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.value (.boolean true))
  prose := [0x6857d0a6, 0xf62626fe, 0x5c5fe398]

/-- Table 310. -/
def Activation3D.NP : Entry where
  key := .name "NP"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.value (.boolean false))
  prose := [0x2ad82c52, 0xd4940b2e, 0x5e6587d6, 0xd0c45c8e]

/-- Table 310. -/
def Activation3D.Style : Entry where
  key := .name "Style"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Embedded") }, { object := (.name "Windowed") }]
  isClosed := true
  default := some (.value (.name "Embedded"))
  prose := [0xbeeac35d]

/-- Table 310. -/
def Activation3D.Window : Entry where
  key := .name "Window"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "339"]
  prose := [0x3370b42c, 0x62ba3865]

/-- Table 310. -/
def Activation3D.Transparent : Entry where
  key := .name "Transparent"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0x0ed94f80]

/-- Table 310. -/
def Activation3D : Table where
  number := "310"
  clause := "13.6.2"
  entries := [Activation3D.A, Activation3D.AIS, Activation3D.D, Activation3D.DIS, Activation3D.TB, Activation3D.NP, Activation3D.Style,
    Activation3D.Window, Activation3D.Transparent]

/-- Table 311. -/
def Stream3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3D") }]
  isClosed := true

/-- Table 311. -/
def Stream3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "U3D") }, { object := (.name "PRC"), since := some ⟨2, 0⟩ }]
  isClosed := true
  prose := [0x0aac0b94, 0xb16ec711, 0x42329475]

/-- Table 311. -/
def Stream3D.VA : Entry where
  key := .name "VA"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.clause "13.6.4"]
  prose := [0x61507aa6]

/-- Table 311. -/
def Stream3D.DV : Entry where
  key := .name "DV"
  kinds := [.any]
  needs := [.optional]
  refers := [.clause "13.6.4"]
  prose := [0x6d555fcd, 0xa57130ed, 0x697f8ec9, 0xb324c11a, 0xb8daf690, 0x16a9ec6f]

/-- Table 311. -/
def Stream3D.Resources : Entry where
  key := .name "Resources"
  kinds := [.nameTree]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  prose := [0x46d91bc9, 0x767aa9a3]

/-- Table 311. -/
def Stream3D.OnInstantiate : Entry where
  key := .name "OnInstantiate"
  kinds := [.stream]
  needs := [.optional]
  prose := [0xf9f4282f]

/-- Table 311. -/
def Stream3D.AN : Entry where
  key := .name "AN"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "13.6.3.2"]
  prose := [0xfd22c58f, 0x99ab4757]

/-- Table 311. -/
def Stream3D.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.name, .array]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "8.6.5.3", .clause "8.6.5.5"]
  prose := [0x9bfea849, 0xcf13aed9, 0x46d3ca94, 0x275f95fe]

/-- Table 311. -/
def Stream3D : Table where
  number := "311"
  clause := "13.6.3.1"
  entries := [Stream3D.Type, Stream3D.Subtype, Stream3D.VA, Stream3D.DV, Stream3D.Resources, Stream3D.OnInstantiate, Stream3D.AN,
    Stream3D.ColorSpace]

/-- Table 312. -/
def AnimationStyle3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DAnimationStyle") }]
  isClosed := true
  prose := [0x07da0c07]

/-- Table 312. -/
def AnimationStyle3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional]
  default := some (.value (.name "None"))
  refers := [.table "313"]
  prose := [0x3ae0cf2f, 0x69098a47]

/-- Table 312. -/
def AnimationStyle3D.PC : Entry where
  key := .name "PC"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x691199ea, 0x9d31d3a7, 0x02b14a1f, 0xcff090ca]

/-- Table 312. -/
def AnimationStyle3D.TM : Entry where
  key := .name "TM"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0xb8f15dee, 0x9d95c809, 0xcff090ca]

/-- Table 312. -/
def AnimationStyle3D : Table where
  number := "312"
  clause := "13.6.3.2"
  entries := [AnimationStyle3D.Type, AnimationStyle3D.Subtype, AnimationStyle3D.PC, AnimationStyle3D.TM]

/-- Table 314. -/
def Reference3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DRef") }]
  isClosed := true

/-- Table 314. -/
def Reference3D.«3DD» : Entry where
  key := .name "3DD"
  kinds := [.stream]
  needs := [.required]
  refers := [.clause "13.6.3"]
  prose := [0x32fa38de]

/-- Table 314. -/
def Reference3D : Table where
  number := "314"
  clause := "13.6.3.3"
  entries := [Reference3D.Type, Reference3D.«3DD»]

/-- Table 315. -/
def View3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DView") }]
  isClosed := true

/-- Table 315. -/
def View3D.XN : Entry where
  key := .name "XN"
  kinds := [.textString]
  needs := [.required]
  prose := [0x64c3c385]

/-- Table 315. -/
def View3D.IN : Entry where
  key := .name "IN"
  kinds := [.textString]
  needs := [.optional]
  refers := [.clause "12.6.4.16"]
  prose := [0x420c0bbe, 0x55795cc6]

/-- Table 315. -/
def View3D.MS : Entry where
  key := .name "MS"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "M") }, { object := (.name "U3D") }]
  isClosed := true
  prose := [0xdaeb16a1, 0x43001979, 0xf9208165, 0x871603de]

/-- Table 315. -/
def View3D.MA : Entry where
  key := .name "MA"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary }
  refers := [.table "326"]
  prose := [0x734473fe, 0x51538d11]

/-- Table 315. -/
def View3D.C2W : Entry where
  key := .name "C2W"
  kinds := [.array]
  needs := [.requiredIf (.is "MS" [(.name "M")]), .onlyIf (.is "MS" [(.name "M")])]
  prose := [0x2b45d9ff]

/-- Table 315. -/
def View3D.U3DPath : Entry where
  key := .name "U3DPath"
  kinds := [.textString, .array]
  needs := [.requiredIf (.is "MS" [(.name "U3D")]), .onlyIf (.is "MS" [(.name "U3D")])]
  refers := [.clause "13.6.5"]
  prose := [0x00e0b71b, 0xfdc67401, 0x132f2e86, 0x324e5e40]

/-- Table 315. -/
def View3D.CO : Entry where
  key := .name "CO"
  kinds := [.number]
  needs := [.optional, .onlyIf (.has "MS")]
  refers := [.table "315"]
  prose := [0x3e5837f4, 0x515e76f0]

/-- Table 315. -/
def View3D.P : Entry where
  key := .name "P"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.6.4.2"]
  prose := [0x0f357e6b, 0x9b50cacd]

/-- Table 315. -/
def View3D.O : Entry where
  key := .name "O"
  kinds := [.stream]
  needs := [.optional, .onlyIf (.hasAll ["MS", "P"])]
  refers := [.clause "13.6.6"]
  prose := [0xd83ce0f7]

/-- Table 315. -/
def View3D.BG : Entry where
  key := .name "BG"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "13.6.4.3"]
  prose := [0x4ea182c3, 0xf067d3d4]

/-- Table 315. -/
def View3D.RM : Entry where
  key := .name "RM"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "13.6.4.4"]
  prose := [0xbf38e0bf, 0xc1e35b82]

/-- Table 315. -/
def View3D.LS : Entry where
  key := .name "LS"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "13.6.4.5"]
  prose := [0xac83d352, 0x29da8c77]

/-- Table 315. -/
def View3D.SA : Entry where
  key := .name "SA"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "13.6.4.6"]
  prose := [0x795f30b5, 0x8572b4d5, 0x85c8d8e8]

/-- Table 315. -/
def View3D.NA : Entry where
  key := .name "NA"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 7⟩]
  refers := [.clause "13.6.4.7"]
  prose := [0xa711d4d7, 0x40abcb68, 0x4237260a, 0x80f90012]

/-- Table 315. -/
def View3D.NR : Entry where
  key := .name "NR"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 7⟩]
  default := some (.value (.boolean false))
  prose := [0xdf9e56d7, 0x74eacea2, 0x238e3e69, 0x2be42adf]

/-- Table 315. -/
def View3D : Table where
  number := "315"
  clause := "13.6.4.1"
  entries := [View3D.Type, View3D.XN, View3D.IN, View3D.MS, View3D.MA, View3D.C2W, View3D.U3DPath, View3D.CO, View3D.P, View3D.O, View3D.BG,
    View3D.RM, View3D.LS, View3D.SA, View3D.NA, View3D.NR]

/-- Table 316. -/
def Projection3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "O") }, { object := (.name "P") }]
  isClosed := true
  prose := [0x0b041760, 0x76da217a]

/-- Table 316. -/
def Projection3D.CS : Entry where
  key := .name "CS"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "XNF") }, { object := (.name "ANF") }]
  isClosed := true
  default := some (.value (.name "ANF"))
  prose := [0x48cc5a29, 0xafa3dce4]

/-- Table 316. -/
def Projection3D.F : Entry where
  key := .name "F"
  kinds := [.number]
  needs := [.optional, .onlyIf (.is "CS" [(.name "XNF")])]
  prose := [0x3f845037, 0xb2c0d693, 0x9eb20394]

/-- Table 316. -/
def Projection3D.N : Entry where
  key := .name "N"
  kinds := [.number]
  needs := [.requiredIf (.is "Subtype" [(.name "P")]), .onlyIf (.is "CS" [(.name "XNF")])]
  prose := [0xac800a71, 0x3d31f220, 0x54081928]

/-- Table 316. -/
def Projection3D.FOV : Entry where
  key := .name "FOV"
  kinds := [.number]
  needs := [.requiredIf (.is "Subtype" [(.name "P")]), .onlyIf (.is "Subtype" [(.name "P")])]
  prose := [0x5c0f9527, 0x7e315c7a, 0xc50f4893]

/-- Table 316. -/
def Projection3D.PS : Entry where
  key := .name "PS"
  kinds := [.number, .name]
  needs := [.optional, .onlyIf (.is "Subtype" [(.name "P")])]
  default := some (.value (.name "W"))
  prose := [0x9de2cbaa, 0xe37e1a87, 0x5f8e7d5f, 0x48f199ad, 0x22b3e8e9]

/-- Table 316. -/
def Projection3D.OS : Entry where
  key := .name "OS"
  kinds := [.number]
  needs := [.optional, .onlyIf (.is "Subtype" [(.name "O")])]
  default := some (.value (.integer 1))
  prose := [0x1f7ccca9]

/-- Table 316. -/
def Projection3D.OB : Entry where
  key := .name "OB"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 7⟩, .onlyIf (.is "Subtype" [(.name "O")])]
  values := [{ object := (.name "W") }, { object := (.name "H") }, { object := (.name "Min") }, { object := (.name "Max") },
    { object := (.name "Absolute") }]
  isClosed := true
  default := some (.value (.name "Absolute"))
  prose := [0xf758031e, 0xeb3e8fe4, 0xcb61b77d, 0xa1969967, 0x30486754, 0x12a3efab, 0x754f59fe]

/-- Table 316. -/
def Projection3D : Table where
  number := "316"
  clause := "13.6.4.2"
  entries := [Projection3D.Subtype, Projection3D.CS, Projection3D.F, Projection3D.N, Projection3D.FOV, Projection3D.PS, Projection3D.OS,
    Projection3D.OB]

/-- Table 317. -/
def Background3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DBG") }]
  isClosed := true

/-- Table 317. -/
def Background3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "SC") }]
  isClosed := true
  default := some (.value (.name "SC"))
  prose := [0x65398ecf, 0x0eea5458]

/-- Table 317. -/
def Background3D.CS : Entry where
  key := .name "CS"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "DeviceRGB") }]
  isClosed := true
  default := some (.value (.name "DeviceRGB"))
  prose := [0x6350b845]

/-- Table 317. -/
def Background3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  prose := [0xea2334e3, 0x9f237d3c]

/-- Table 317. -/
def Background3D.EA : Entry where
  key := .name "EA"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.table "309"]
  prose := [0x08f8ae51]

/-- Table 317. -/
def Background3D : Table where
  number := "317"
  clause := "13.6.4.3"
  entries := [Background3D.Type, Background3D.Subtype, Background3D.CS, Background3D.C, Background3D.EA]

/-- Table 318. -/
def RenderMode3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DRenderMode") }]
  isClosed := true

/-- Table 318. -/
def RenderMode3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  refers := [.table "319"]
  prose := [0x4f93fbbf, 0x2d3d2df0]

/-- Table 318. -/
def RenderMode3D.AC : Entry where
  key := .name "AC"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.name "DeviceRGB"), (.integer 0), (.integer 0), (.integer 0)]))
  prose := [0x29072d6b, 0x8a83c65c, 0x241bab80, 0x1534b1e0, 0x2dd52877, 0x039db5c3]

/-- Table 318. -/
def RenderMode3D.FC : Entry where
  key := .name "FC"
  kinds := [.name, .array]
  needs := [.optional]
  default := some (.value (.name "BG"))
  refers := [.table "192"]
  prose := [0xa25f85c2, 0xa1841d23, 0x948445d5, 0xaf43f69f, 0xa1b22cbd, 0xcad50f76, 0x3cc69c35, 0x1b5f02bf]

/-- Table 318. -/
def RenderMode3D.O : Entry where
  key := .name "O"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 0.5))
  prose := [0x78c5c634]

/-- Table 318. -/
def RenderMode3D.CV : Entry where
  key := .name "CV"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 45))
  prose := [0xb5a4d352, 0x9e681113]

/-- Table 318. -/
def RenderMode3D : Table where
  number := "318"
  clause := "13.6.4.4"
  entries := [RenderMode3D.Type, RenderMode3D.Subtype, RenderMode3D.AC, RenderMode3D.FC, RenderMode3D.O, RenderMode3D.CV]

/-- Table 320. -/
def LightingScheme3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DLightingScheme") }]
  isClosed := true

/-- Table 320. -/
def LightingScheme3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  refers := [.table "321"]
  prose := [0x358f6670]

/-- Table 320. -/
def LightingScheme3D : Table where
  number := "320"
  clause := "13.6.4.5"
  entries := [LightingScheme3D.Type, LightingScheme3D.Subtype]

/-- Table 322. -/
def CrossSection3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DCrossSection") }]
  isClosed := true

/-- Table 322. -/
def CrossSection3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional]
  items := some { count := some 3 }
  default := some (.value (.array [(.integer 0), (.integer 0), (.integer 0)]))
  refers := [.clause "13.6.5"]
  prose := [0x6dc3201b, 0x9f9a8457]

/-- Table 322. -/
def CrossSection3D.O : Entry where
  key := .name "O"
  kinds := [.array]
  needs := [.required]
  items := some { count := some 3 }
  default := some (.value (.array [.null, (.integer 0), (.integer 0)]))
  refers := [.clause "13.6.5"]
  prose := [0xb7ba30fa, 0x08833dab, 0x722462cd, 0xc0e788ef, 0xf89f912e]

/-- Table 322. -/
def CrossSection3D.PO : Entry where
  key := .name "PO"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.real 0.5))
  prose := [0x79d94354]

/-- Table 322. -/
def CrossSection3D.PC : Entry where
  key := .name "PC"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array [(.name "DeviceRGB"), (.integer 1), (.integer 1), (.integer 1)]))
  prose := [0x18f2fb4e, 0x4707c43d, 0xaf43f69f, 0x2dd52877, 0xe12d7693]

/-- Table 322. -/
def CrossSection3D.IV : Entry where
  key := .name "IV"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0x355f697d, 0x64f4f4a3, 0x6e49a196]

/-- Table 322. -/
def CrossSection3D.IC : Entry where
  key := .name "IC"
  kinds := [.array]
  needs := [.optional, .onlyIf (.is "IV" [(.boolean true)])]
  default := some (.value (.array [(.name "DeviceRGB"), (.integer 0), (.integer 1), (.integer 0)]))
  prose := [0xf14a882e, 0x4707c43d, 0xaf43f69f, 0x2dd52877, 0xa13f9d42]

/-- Table 322. -/
def CrossSection3D.ST : Entry where
  key := .name "ST"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  refers := [.table "319", .clause "13.6.4.4"]
  prose := [0x086ac59f, 0xad531910, 0x39eb66e5, 0xfffe4074, 0xb92056b1]

/-- Table 322. -/
def CrossSection3D.SC : Entry where
  key := .name "SC"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0x35affff2, 0xa5c775ef, 0xdf73ad8d, 0x16521712, 0x9dda2b15]

/-- Table 322. -/
def CrossSection3D.PV : Entry where
  key := .name "PV"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean true))
  prose := [0xb78264f8, 0x899d9696, 0xe311377e]

/-- Table 322. -/
def CrossSection3D : Table where
  number := "322"
  clause := "13.6.4.6"
  entries := [CrossSection3D.Type, CrossSection3D.C, CrossSection3D.O, CrossSection3D.PO, CrossSection3D.PC, CrossSection3D.IV,
    CrossSection3D.IC, CrossSection3D.ST, CrossSection3D.SC, CrossSection3D.PV]

/-- Table 323. -/
def Node3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "3DNode") }]
  isClosed := true

/-- Table 323. -/
def Node3D.N : Entry where
  key := .name "N"
  kinds := [.textString]
  needs := [.required]
  refers := [.table "323a"]
  prose := [0x72c72b79, 0xd69742dc, 0x06765a00]

/-- Table 323. -/
def Node3D.O : Entry where
  key := .name "O"
  kinds := [.number]
  needs := [.optional]
  prose := [0x2ffffc85, 0x035f667f]

/-- Table 323. -/
def Node3D.V : Entry where
  key := .name "V"
  kinds := [.boolean]
  needs := [.optional]
  prose := [0xb6fbc961, 0x9607f06a, 0xce883386, 0xbde3137f]

/-- Table 323. -/
def Node3D.M : Entry where
  key := .name "M"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "13.6.5"]
  prose := [0x79a0c85f]

/-- Table 323. -/
def Node3D.Instance : Entry where
  key := .name "Instance"
  kinds := [.dictionary]
  needs := [.requiredIf (.has "Data"), .since ⟨2, 0⟩, .indirect]
  refers := [.table "343"]
  prose := [0x69fbd14c]

/-- Table 323. -/
def Node3D.Data : Entry where
  key := .name "Data"
  kinds := [.textString, .stream]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "345"]
  prose := [0xa1e22fb8, 0x98901cda]

/-- Table 323. -/
def Node3D.RM : Entry where
  key := .name "RM"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "318"]
  prose := [0xe3a21304, 0x68943c36, 0xba6ae199, 0x0524893c]

/-- Table 323. -/
def Node3D : Table where
  number := "323"
  clause := "13.6.4.7"
  entries := [Node3D.Type, Node3D.N, Node3D.O, Node3D.V, Node3D.M, Node3D.Instance, Node3D.Data, Node3D.RM]

/-- Table 324. -/
def ExternalData3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "ExData") }]
  isClosed := true

/-- Table 324. -/
def ExternalData3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Markup3D") }]
  isClosed := true

/-- Table 324. -/
def ExternalData3D.«3DA» : Entry where
  key := .name "3DA"
  kinds := [.dictionary, .textString]
  needs := [.required]
  prose := [0x7214f23f, 0xfe88666b, 0xb6923b64]

/-- Table 324. -/
def ExternalData3D.«3DV» : Entry where
  key := .name "3DV"
  kinds := [.dictionary]
  needs := [.required]
  prose := [0xbecc1d51, 0x1ad3ff8a]

/-- Table 324. -/
def ExternalData3D.MD5 : Entry where
  key := .name "MD5"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x2c1e9e64, 0x1fc0d19f, 0xa5942db4]

/-- Table 324. -/
def ExternalData3D : Table where
  number := "324"
  clause := "13.6.6"
  entries := [ExternalData3D.Type, ExternalData3D.Subtype, ExternalData3D.«3DA», ExternalData3D.«3DV», ExternalData3D.MD5]

/-- Table 325. -/
def Units3D.TSm : Entry where
  key := .name "TSm"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xf6cc6753, 0x7a809adc]

/-- Table 325. -/
def Units3D.TSn : Entry where
  key := .name "TSn"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x115a9f51, 0x66b0b86f]

/-- Table 325. -/
def Units3D.TU : Entry where
  key := .name "TU"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xc5244c2c, 0x651a8456]

/-- Table 325. -/
def Units3D.USm : Entry where
  key := .name "USm"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x8d1ee4f4, 0xbc6a321a]

/-- Table 325. -/
def Units3D.USn : Entry where
  key := .name "USn"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xc1340c10, 0x7e52f544]

/-- Table 325. -/
def Units3D.UU : Entry where
  key := .name "UU"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xd889c7be, 0x651a8456]

/-- Table 325. -/
def Units3D.DSm : Entry where
  key := .name "DSm"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x17695b6f, 0xc1aec477]

/-- Table 325. -/
def Units3D.DSn : Entry where
  key := .name "DSn"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xfd2a9dd1, 0xd7bcb8e2]

/-- Table 325. -/
def Units3D.DU : Entry where
  key := .name "DU"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x8b3b2be8, 0x651a8456]

/-- Table 325. -/
def Units3D : Table where
  number := "325"
  clause := "13.6.7.2"
  entries := [Units3D.TSm, Units3D.TSn, Units3D.TU, Units3D.USm, Units3D.USn, Units3D.UU, Units3D.DSm, Units3D.DSn, Units3D.DU]

/-- Table 326. -/
def Measurement3D.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "3DMeasure") }]
  isClosed := true

/-- Table 326. -/
def Measurement3D.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "LD3") }, { object := (.name "PD3") }, { object := (.name "AD3") }, { object := (.name "RD3") },
    { object := (.name "3DC") }]
  isClosed := true
  refers := [.clause "13.6.7.3.2", .table "328", .table "329", .table "330", .table "331"]
  prose := [0x7e0d2252, 0x7fdda78b, 0x2f31822a, 0xca51de8c, 0xd35d1319, 0x323e8a52, 0x1e6691cf, 0x76809c96, 0x44d42f27, 0x9574be73]

/-- Table 326. -/
def Measurement3D.TRL : Entry where
  key := .name "TRL"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x1809120c, 0x16e2d975, 0x7952bf4f]

/-- Table 326. -/
def Measurement3D : Table where
  number := "326"
  clause := "13.6.7.3.1"
  entries := [Measurement3D.Type, Measurement3D.Subtype, Measurement3D.TRL]

/-- Table 327. -/
def LinearMeasurement3D.AP : Entry where
  key := .name "AP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x4f356375]

/-- Table 327. -/
def LinearMeasurement3D.A1 : Entry where
  key := .name "A1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xf46d560e]

/-- Table 327. -/
def LinearMeasurement3D.N1 : Entry where
  key := .name "N1"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb19c70a1, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 327. -/
def LinearMeasurement3D.A2 : Entry where
  key := .name "A2"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x9c8183a8]

/-- Table 327. -/
def LinearMeasurement3D.N2 : Entry where
  key := .name "N2"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xacd43a8d, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 327. -/
def LinearMeasurement3D.TP : Entry where
  key := .name "TP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xbb19d782]

/-- Table 327. -/
def LinearMeasurement3D.TY : Entry where
  key := .name "TY"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x3a72b7b0]

/-- Table 327. -/
def LinearMeasurement3D.TS : Entry where
  key := .name "TS"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 12))
  prose := [0x75ae8c85, 0x131be79a]

/-- Table 327. -/
def LinearMeasurement3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.integer 1), (.integer 1), (.integer 1)]))
  prose := [0x0530ad48, 0xb4408ce5]

/-- Table 327. -/
def LinearMeasurement3D.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x1b78b54d, 0x83c0d72d]

/-- Table 327. -/
def LinearMeasurement3D.U : Entry where
  key := .name "U"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x3257b121]

/-- Table 327. -/
def LinearMeasurement3D.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 3))
  prose := [0x73453943]

/-- Table 327. -/
def LinearMeasurement3D.UT : Entry where
  key := .name "UT"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xdba6d970, 0x1d12ca1a]

/-- Table 327. -/
def LinearMeasurement3D.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.6.7.4"]
  prose := [0x8f4f55ab, 0x53b3eaba]

/-- Table 327. -/
def LinearMeasurement3D : Table where
  number := "327"
  clause := "13.6.7.3.2"
  entries := [LinearMeasurement3D.AP, LinearMeasurement3D.A1, LinearMeasurement3D.N1, LinearMeasurement3D.A2, LinearMeasurement3D.N2,
    LinearMeasurement3D.TP, LinearMeasurement3D.TY, LinearMeasurement3D.TS, LinearMeasurement3D.C, LinearMeasurement3D.V,
    LinearMeasurement3D.U, LinearMeasurement3D.P, LinearMeasurement3D.UT, LinearMeasurement3D.S]

/-- Table 328. -/
def PerpendicularMeasurement3D.AP : Entry where
  key := .name "AP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x4f356375]

/-- Table 328. -/
def PerpendicularMeasurement3D.A1 : Entry where
  key := .name "A1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xf46d560e]

/-- Table 328. -/
def PerpendicularMeasurement3D.N1 : Entry where
  key := .name "N1"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb19c70a1, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 328. -/
def PerpendicularMeasurement3D.A2 : Entry where
  key := .name "A2"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x9c8183a8]

/-- Table 328. -/
def PerpendicularMeasurement3D.N2 : Entry where
  key := .name "N2"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xacd43a8d, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 328. -/
def PerpendicularMeasurement3D.D1 : Entry where
  key := .name "D1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xeb9cfeb9]

/-- Table 328. -/
def PerpendicularMeasurement3D.TP : Entry where
  key := .name "TP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xbb19d782]

/-- Table 328. -/
def PerpendicularMeasurement3D.TY : Entry where
  key := .name "TY"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x3a72b7b0]

/-- Table 328. -/
def PerpendicularMeasurement3D.TS : Entry where
  key := .name "TS"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 12))
  prose := [0x75ae8c85, 0x131be79a]

/-- Table 328. -/
def PerpendicularMeasurement3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.integer 1), (.integer 1), (.integer 1)]))
  prose := [0xfc17ece9, 0xb4408ce5]

/-- Table 328. -/
def PerpendicularMeasurement3D.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x1b78b54d, 0x83c0d72d]

/-- Table 328. -/
def PerpendicularMeasurement3D.U : Entry where
  key := .name "U"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0xbaa98d8e]

/-- Table 328. -/
def PerpendicularMeasurement3D.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 3))
  prose := [0x73453943]

/-- Table 328. -/
def PerpendicularMeasurement3D.UT : Entry where
  key := .name "UT"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xdba6d970, 0x1d12ca1a]

/-- Table 328. -/
def PerpendicularMeasurement3D.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.6.7.4"]
  prose := [0x8f4f55ab, 0x53b3eaba]

/-- Table 328. -/
def PerpendicularMeasurement3D : Table where
  number := "328"
  clause := "13.6.7.3.3"
  entries := [PerpendicularMeasurement3D.AP, PerpendicularMeasurement3D.A1, PerpendicularMeasurement3D.N1, PerpendicularMeasurement3D.A2,
    PerpendicularMeasurement3D.N2, PerpendicularMeasurement3D.D1, PerpendicularMeasurement3D.TP, PerpendicularMeasurement3D.TY,
    PerpendicularMeasurement3D.TS, PerpendicularMeasurement3D.C, PerpendicularMeasurement3D.V, PerpendicularMeasurement3D.U,
    PerpendicularMeasurement3D.P, PerpendicularMeasurement3D.UT, PerpendicularMeasurement3D.S]

/-- Table 329. -/
def AngularMeasurement3D.AP : Entry where
  key := .name "AP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xcf741f2b]

/-- Table 329. -/
def AngularMeasurement3D.A1 : Entry where
  key := .name "A1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xf46d560e]

/-- Table 329. -/
def AngularMeasurement3D.D1 : Entry where
  key := .name "D1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xe4763370]

/-- Table 329. -/
def AngularMeasurement3D.N1 : Entry where
  key := .name "N1"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb19c70a1, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 329. -/
def AngularMeasurement3D.A2 : Entry where
  key := .name "A2"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x9c8183a8]

/-- Table 329. -/
def AngularMeasurement3D.D2 : Entry where
  key := .name "D2"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x1500a1e9]

/-- Table 329. -/
def AngularMeasurement3D.N2 : Entry where
  key := .name "N2"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xacd43a8d, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 329. -/
def AngularMeasurement3D.TP : Entry where
  key := .name "TP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xbb19d782]

/-- Table 329. -/
def AngularMeasurement3D.TX : Entry where
  key := .name "TX"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xa1996d2b]

/-- Table 329. -/
def AngularMeasurement3D.TY : Entry where
  key := .name "TY"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x3a72b7b0]

/-- Table 329. -/
def AngularMeasurement3D.TS : Entry where
  key := .name "TS"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 12))
  prose := [0x75ae8c85, 0x131be79a]

/-- Table 329. -/
def AngularMeasurement3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.integer 1), (.integer 1), (.integer 1)]))
  prose := [0xfc17ece9, 0xb4408ce5]

/-- Table 329. -/
def AngularMeasurement3D.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x1b78b54d, 0x83c0d72d]

/-- Table 329. -/
def AngularMeasurement3D.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 3))
  prose := [0x73453943]

/-- Table 329. -/
def AngularMeasurement3D.UT : Entry where
  key := .name "UT"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x719c0bbf, 0x1d12ca1a]

/-- Table 329. -/
def AngularMeasurement3D.DR : Entry where
  key := .name "DR"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean true))
  prose := [0x286e6e70, 0xa32ace01]

/-- Table 329. -/
def AngularMeasurement3D.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.6.7.4"]
  prose := [0x8f4f55ab, 0x53b3eaba]

/-- Table 329. -/
def AngularMeasurement3D : Table where
  number := "329"
  clause := "13.6.7.3.4"
  entries := [AngularMeasurement3D.AP, AngularMeasurement3D.A1, AngularMeasurement3D.D1, AngularMeasurement3D.N1, AngularMeasurement3D.A2,
    AngularMeasurement3D.D2, AngularMeasurement3D.N2, AngularMeasurement3D.TP, AngularMeasurement3D.TX, AngularMeasurement3D.TY,
    AngularMeasurement3D.TS, AngularMeasurement3D.C, AngularMeasurement3D.V, AngularMeasurement3D.P, AngularMeasurement3D.UT,
    AngularMeasurement3D.DR, AngularMeasurement3D.S]

/-- Table 330. -/
def RadialMeasurement3D.AP : Entry where
  key := .name "AP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xcf741f2b]

/-- Table 330. -/
def RadialMeasurement3D.A1 : Entry where
  key := .name "A1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x4d5eadae]

/-- Table 330. -/
def RadialMeasurement3D.A2 : Entry where
  key := .name "A2"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xde1fe6f3]

/-- Table 330. -/
def RadialMeasurement3D.N2 : Entry where
  key := .name "N2"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xacd43a8d, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 330. -/
def RadialMeasurement3D.A3 : Entry where
  key := .name "A3"
  kinds := [.array]
  needs := [.requiredIf (.fact .isArc), .absentIf (.not (.fact .isArc)), .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0x44bd9072, 0x501cf177, 0xf019b000]

/-- Table 330. -/
def RadialMeasurement3D.A4 : Entry where
  key := .name "A4"
  kinds := [.array]
  needs := [.requiredIf (.fact .isArc), .absentIf (.not (.fact .isArc)), .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xe1c2eca7, 0x501cf177, 0x64986407]

/-- Table 330. -/
def RadialMeasurement3D.TP : Entry where
  key := .name "TP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xbb19d782]

/-- Table 330. -/
def RadialMeasurement3D.TX : Entry where
  key := .name "TX"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xa1996d2b]

/-- Table 330. -/
def RadialMeasurement3D.TY : Entry where
  key := .name "TY"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xa495d9d0]

/-- Table 330. -/
def RadialMeasurement3D.EL : Entry where
  key := .name "EL"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 60))
  prose := [0x6d91d275]

/-- Table 330. -/
def RadialMeasurement3D.TS : Entry where
  key := .name "TS"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 12))
  prose := [0x75ae8c85, 0x131be79a]

/-- Table 330. -/
def RadialMeasurement3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.integer 1), (.integer 1), (.integer 1)]))
  prose := [0xfc17ece9, 0xb4408ce5]

/-- Table 330. -/
def RadialMeasurement3D.V : Entry where
  key := .name "V"
  kinds := [.number]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x1b78b54d, 0x83c0d72d]

/-- Table 330. -/
def RadialMeasurement3D.U : Entry where
  key := .name "U"
  kinds := [.textString]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x8458d6b9]

/-- Table 330. -/
def RadialMeasurement3D.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 3))
  prose := [0x73453943]

/-- Table 330. -/
def RadialMeasurement3D.UT : Entry where
  key := .name "UT"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xfd7d9ba2, 0x1d12ca1a]

/-- Table 330. -/
def RadialMeasurement3D.SC : Entry where
  key := .name "SC"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0xba56b42f, 0xb2be865c, 0x9653f260, 0x284c4e36]

/-- Table 330. -/
def RadialMeasurement3D.R : Entry where
  key := .name "R"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean true))
  prose := [0xdca7895a, 0x577afe1e, 0x84faa3cd]

/-- Table 330. -/
def RadialMeasurement3D.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.6.7.4"]
  prose := [0x8f4f55ab, 0x53b3eaba]

/-- Table 330. -/
def RadialMeasurement3D : Table where
  number := "330"
  clause := "13.6.7.3.5"
  entries := [RadialMeasurement3D.AP, RadialMeasurement3D.A1, RadialMeasurement3D.A2, RadialMeasurement3D.N2, RadialMeasurement3D.A3,
    RadialMeasurement3D.A4, RadialMeasurement3D.TP, RadialMeasurement3D.TX, RadialMeasurement3D.TY, RadialMeasurement3D.EL,
    RadialMeasurement3D.TS, RadialMeasurement3D.C, RadialMeasurement3D.V, RadialMeasurement3D.U, RadialMeasurement3D.P,
    RadialMeasurement3D.UT, RadialMeasurement3D.SC, RadialMeasurement3D.R, RadialMeasurement3D.S]

/-- Table 331. -/
def CommentNote3D.A1 : Entry where
  key := .name "A1"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xf46d560e]

/-- Table 331. -/
def CommentNote3D.N1 : Entry where
  key := .name "N1"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xb19c70a1, 0x40e5f5fa, 0x4a8e5838, 0x2902d33e]

/-- Table 331. -/
def CommentNote3D.TP : Entry where
  key := .name "TP"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3 }
  prose := [0xbb19d782]

/-- Table 331. -/
def CommentNote3D.TB : Entry where
  key := .name "TB"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x9a636884, 0x13a52207, 0x99596c12, 0x04747922, 0xb1c9978f]

/-- Table 331. -/
def CommentNote3D.TS : Entry where
  key := .name "TS"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 12))
  prose := [0x698274d6, 0x131be79a]

/-- Table 331. -/
def CommentNote3D.C : Entry where
  key := .name "C"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .number, count := some 3, range := some (0.0, 1.0) }
  default := some (.value (.array [(.integer 1), (.integer 1), (.integer 1)]))
  prose := [0xfc17ece9, 0xb4408ce5]

/-- Table 331. -/
def CommentNote3D.UT : Entry where
  key := .name "UT"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x6b0c1a6c]

/-- Table 331. -/
def CommentNote3D.S : Entry where
  key := .name "S"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.6.7.4"]
  prose := [0x8f4f55ab, 0x53b3eaba]

/-- Table 331. -/
def CommentNote3D : Table where
  number := "331"
  clause := "13.6.7.3.6"
  entries := [CommentNote3D.A1, CommentNote3D.N1, CommentNote3D.TP, CommentNote3D.TB, CommentNote3D.TS, CommentNote3D.C, CommentNote3D.UT,
    CommentNote3D.S]

/-- Table 332. -/
def ProjectionExternalData.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "ExData") }]
  isClosed := true

/-- Table 332. -/
def ProjectionExternalData.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "3DM") }]
  isClosed := true

/-- Table 332. -/
def ProjectionExternalData.M3DREF : Entry where
  key := .name "M3DREF"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "12.5.6.24"]
  prose := [0x0e0a6014, 0x16048649]

/-- Table 332. -/
def ProjectionExternalData : Table where
  number := "332"
  clause := "13.6.7.4"
  entries := [ProjectionExternalData.Type, ProjectionExternalData.Subtype, ProjectionExternalData.M3DREF]

/-- Table 333. -/
def RichMediaAnnotation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMedia") }]
  isClosed := true
  prose := [0x72fb17f5]

/-- Table 333. -/
def RichMediaAnnotation.RichMediaContent : Entry where
  key := .name "RichMediaContent"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩]
  refers := [.table "341"]
  prose := [0xd4c50022, 0x20817260]

/-- Table 333. -/
def RichMediaAnnotation.RichMediaSettings : Entry where
  key := .name "RichMediaSettings"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "334"]
  prose := [0x380f741f, 0x0fe883ca, 0xe50278d4]

/-- Table 333. -/
def RichMediaAnnotation.«3DU» : Entry where
  key := .name "3DU"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "325"]
  prose := [0x0a4092e6, 0x076592de]

/-- Table 333. -/
def RichMediaAnnotation.GEO : Entry where
  key := .name "GEO"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "12.10.2"]
  prose := [0xec4a1c49, 0xe0eccc5f, 0x5085a257]

/-- Table 333. -/
def RichMediaAnnotation : Table where
  number := "333"
  clause := "13.7.2.1"
  entries := [RichMediaAnnotation.Subtype, RichMediaAnnotation.RichMediaContent, RichMediaAnnotation.RichMediaSettings,
    RichMediaAnnotation.«3DU», RichMediaAnnotation.GEO]

/-- Table 334. -/
def RichMediaSettings.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaSettings") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 334. -/
def RichMediaSettings.Activation : Entry where
  key := .name "Activation"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "335"]
  prose := [0x91293266]

/-- Table 334. -/
def RichMediaSettings.Deactivation : Entry where
  key := .name "Deactivation"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "336"]
  prose := [0xb31c3483]

/-- Table 334. -/
def RichMediaSettings : Table where
  number := "334"
  clause := "13.7.2.2.1"
  entries := [RichMediaSettings.Type, RichMediaSettings.Activation, RichMediaSettings.Deactivation]

/-- Table 335. -/
def RichMediaActivation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaActivation") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 335. -/
def RichMediaActivation.Condition : Entry where
  key := .name "Condition"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "XA") }, { object := (.name "PO") }, { object := (.name "PV") }]
  isClosed := true
  default := some (.value (.name "XA"))
  prose := [0x95511966, 0xbdb0946e, 0x6540ada0, 0xafed966f]

/-- Table 335. -/
def RichMediaActivation.Animation : Entry where
  key := .name "Animation"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "337"]
  prose := [0xce70cc52]

/-- Table 335. -/
def RichMediaActivation.View : Entry where
  key := .name "View"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.clause "13.7.2.3.5", .table "341", .table "344"]
  prose := [0xb62fcb62, 0x00d64559, 0x914aa305]

/-- Table 335. -/
def RichMediaActivation.Configuration : Entry where
  key := .name "Configuration"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩, .indirect]
  refers := [.table "342", .table "341"]
  prose := [0x1f58b0e9, 0xe56bfcb7]

/-- Table 335. -/
def RichMediaActivation.Presentation : Entry where
  key := .name "Presentation"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "338"]
  prose := [0xbdb63730]

/-- Table 335. -/
def RichMediaActivation.Scripts : Entry where
  key := .name "Scripts"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, areIndirect := true }
  default := some (.value (.array []))
  prose := [0xf7132d8d, 0x6aa89ada]

/-- Table 335. -/
def RichMediaActivation : Table where
  number := "335"
  clause := "13.7.2.2.2"
  entries := [RichMediaActivation.Type, RichMediaActivation.Condition, RichMediaActivation.Animation, RichMediaActivation.View,
    RichMediaActivation.Configuration, RichMediaActivation.Presentation, RichMediaActivation.Scripts]

/-- Table 336. -/
def RichMediaDeactivation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaDeactivation") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 336. -/
def RichMediaDeactivation.Condition : Entry where
  key := .name "Condition"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "XD") }, { object := (.name "PC") }, { object := (.name "PI") }]
  isClosed := true
  default := some (.value (.name "XD"))
  prose := [0xf876d369, 0x8ddfe5e1, 0x5b51450e, 0xb6bfa2d0]

/-- Table 336. -/
def RichMediaDeactivation : Table where
  number := "336"
  clause := "13.7.2.2.3"
  entries := [RichMediaDeactivation.Type, RichMediaDeactivation.Condition]

/-- Table 337. -/
def RichMediaAnimation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaAnimation") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 337. -/
def RichMediaAnimation.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "None") }, { object := (.name "Linear") }, { object := (.name "Oscillating") }]
  isClosed := true
  default := some (.value (.name "None"))
  refers := [.table "313"]
  prose := [0xfd9abdbf, 0x432569e8, 0xd76342a3]

/-- Table 337. -/
def RichMediaAnimation.PlayCount : Entry where
  key := .name "PlayCount"
  kinds := [.integer]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer (-1)))
  prose := [0x691199ea, 0x717c6761, 0x175d3ffe, 0xa0331d52]

/-- Table 337. -/
def RichMediaAnimation.Speed : Entry where
  key := .name "Speed"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 1))
  prose := [0xfbd7d634, 0xe91d5a2f, 0xa0331d52]

/-- Table 337. -/
def RichMediaAnimation : Table where
  number := "337"
  clause := "13.7.2.2.4"
  entries := [RichMediaAnimation.Type, RichMediaAnimation.Subtype, RichMediaAnimation.PlayCount, RichMediaAnimation.Speed]

/-- Table 338. -/
def RichMediaPresentation.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaPresentation") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 338. -/
def RichMediaPresentation.Style : Entry where
  key := .name "Style"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Embedded") }, { object := (.name "Windowed") }]
  isClosed := true
  default := some (.value (.name "Embedded"))
  prose := [0xc070a8a4, 0x5061b5f4]

/-- Table 338. -/
def RichMediaPresentation.Window : Entry where
  key := .name "Window"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "339"]
  prose := [0x3370b42c, 0x62ba3865]

/-- Table 338. -/
def RichMediaPresentation.Transparent : Entry where
  key := .name "Transparent"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0x928ade82, 0x65816578, 0x7be97bef]

/-- Table 338. -/
def RichMediaPresentation.NavigationPane : Entry where
  key := .name "NavigationPane"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0x05952882, 0x3db0fab2, 0x4a20a80d]

/-- Table 338. -/
def RichMediaPresentation.Toolbar : Entry where
  key := .name "Toolbar"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x896f1f3f, 0x00b5eaa1, 0x32e4fa4b, 0xef7b6e66, 0xb56fae56]

/-- Table 338. -/
def RichMediaPresentation.PassContextClick : Entry where
  key := .name "PassContextClick"
  kinds := [.boolean]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.boolean false))
  prose := [0xf5e10c9e, 0x3cbc85e0, 0x9ae00760]

/-- Table 338. -/
def RichMediaPresentation : Table where
  number := "338"
  clause := "13.7.2.2.5"
  entries := [RichMediaPresentation.Type, RichMediaPresentation.Style, RichMediaPresentation.Window, RichMediaPresentation.Transparent,
    RichMediaPresentation.NavigationPane, RichMediaPresentation.Toolbar, RichMediaPresentation.PassContextClick]

/-- Table 339. -/
def RichMediaWindow.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaWindow") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 339. -/
def RichMediaWindow.Width : Entry where
  key := .name "Width"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xd31bb95c, 0x23d7da53]

/-- Table 339. -/
def RichMediaWindow.Height : Entry where
  key := .name "Height"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0xd31bb95c, 0xbd8a4983]

/-- Table 339. -/
def RichMediaWindow.Position : Entry where
  key := .name "Position"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "340"]
  prose := [0x3ecb3157, 0xc65071be]

/-- Table 339. -/
def RichMediaWindow : Table where
  number := "339"
  clause := "13.7.2.2.6"
  entries := [RichMediaWindow.Type, RichMediaWindow.Width, RichMediaWindow.Height, RichMediaWindow.Position]

/-- Table 340. -/
def RichMediaPosition.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaPosition") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 340. -/
def RichMediaPosition.HAlign : Entry where
  key := .name "HAlign"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Near") }, { object := (.name "Center") }, { object := (.name "Far") }]
  isClosed := true
  default := some (.value (.name "Far"))
  prose := [0x0738c2c0]

/-- Table 340. -/
def RichMediaPosition.VAlign : Entry where
  key := .name "VAlign"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "Near") }, { object := (.name "Center") }, { object := (.name "Far") }]
  isClosed := true
  default := some (.value (.name "Near"))
  prose := [0x1d6a28db]

/-- Table 340. -/
def RichMediaPosition.HOffset : Entry where
  key := .name "HOffset"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 18))
  prose := [0x3e3bd3de, 0x784ef0db, 0x6d91f75c]

/-- Table 340. -/
def RichMediaPosition.VOffset : Entry where
  key := .name "VOffset"
  kinds := [.number]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.integer 18))
  prose := [0x2118d759, 0x23232591, 0xb396f71b]

/-- Table 340. -/
def RichMediaPosition : Table where
  number := "340"
  clause := "13.7.2.2.6"
  entries := [RichMediaPosition.Type, RichMediaPosition.HAlign, RichMediaPosition.VAlign, RichMediaPosition.HOffset,
    RichMediaPosition.VOffset]

/-- Table 341. -/
def RichMediaContent.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaContent") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 341. -/
def RichMediaContent.Assets : Entry where
  key := .name "Assets"
  kinds := [.nameTree]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "7.11.3"]
  prose := [0x21429075]

/-- Table 341. -/
def RichMediaContent.Configurations : Entry where
  key := .name "Configurations"
  kinds := [.array]
  needs := [.required, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, areIndirect := true, isNonEmpty := true }
  prose := [0xbbabaa3d]

/-- Table 341. -/
def RichMediaContent.Views : Entry where
  key := .name "Views"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, areIndirect := true }
  refers := [.clause "13.7.2.3.5"]
  prose := [0x9e618012, 0xb72f8957, 0x4a6a404a]

/-- Table 341. -/
def RichMediaContent : Table where
  number := "341"
  clause := "13.7.2.3.1"
  entries := [RichMediaContent.Type, RichMediaContent.Assets, RichMediaContent.Configurations, RichMediaContent.Views]

/-- Table 342. -/
def RichMediaConfiguration.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaConfiguration") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 342. -/
def RichMediaConfiguration.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "3D") }, { object := (.name "Sound") }, { object := (.name "Video") }]
  isClosed := true
  prose := [0xab62a74c, 0x0f14f4c3]

/-- Table 342. -/
def RichMediaConfiguration.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x863af99a]

/-- Table 342. -/
def RichMediaConfiguration.Instances : Entry where
  key := .name "Instances"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, areIndirect := true }
  refers := [.table "343"]
  prose := [0xc144750b, 0xa92bfb91]

/-- Table 342. -/
def RichMediaConfiguration : Table where
  number := "342"
  clause := "13.7.2.3.3"
  entries := [RichMediaConfiguration.Type, RichMediaConfiguration.Subtype, RichMediaConfiguration.Name, RichMediaConfiguration.Instances]

/-- Table 343. -/
def RichMediaInstance.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "RichMediaInstance") }]
  isClosed := true
  prose := [0xbce0e649]

/-- Table 343. -/
def RichMediaInstance.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required, .since ⟨2, 0⟩]
  values := [{ object := (.name "3D") }, { object := (.name "Sound") }, { object := (.name "Video") }]
  isClosed := true
  prose := [0x9ba9532f, 0xea439674]

/-- Table 343. -/
def RichMediaInstance.Asset : Entry where
  key := .name "Asset"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  prose := [0xe40d0075]

/-- Table 343. -/
def RichMediaInstance : Table where
  number := "343"
  clause := "13.7.2.3.4"
  entries := [RichMediaInstance.Type, RichMediaInstance.Subtype, RichMediaInstance.Asset]

/-- Table 344. -/
def RichMediaView.Snapshot : Entry where
  key := .name "Snapshot"
  kinds := [.stream]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.clause "8.9"]
  prose := [0x12b256ba, 0x40966b09]

/-- Table 344. -/
def RichMediaView.Params : Entry where
  key := .name "Params"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  default := some (.value (.array []))
  refers := [.clause "13.7.2.3.6"]
  prose := [0x1e405372]

/-- Table 344. -/
def RichMediaView : Table where
  number := "344"
  clause := "13.7.2.3.5"
  entries := [RichMediaView.Snapshot, RichMediaView.Params]

/-- Table 345. -/
def ViewParameters.Instance : Entry where
  key := .name "Instance"
  kinds := [.dictionary]
  needs := [.required, .since ⟨2, 0⟩, .indirect]
  prose := [0x9a56a9d2]

/-- Table 345. -/
def ViewParameters.Data : Entry where
  key := .name "Data"
  kinds := [.textString, .stream]
  needs := [.required, .since ⟨2, 0⟩]
  prose := [0x3e30086f]

/-- Table 345. -/
def ViewParameters : Table where
  number := "345"
  clause := "13.7.2.3.6.1"
  entries := [ViewParameters.Instance, ViewParameters.Data]

end Pdf.Gen

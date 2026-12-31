import Pdf.Table

namespace Pdf.Gen

/-- Table 57. -/
def GraphicsState.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "ExtGState") }]
  isClosed := true

/-- Table 57. -/
def GraphicsState.LW : Entry where
  key := .name "LW"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.4.3.2"]
  prose := [0x21ae9e7f]

/-- Table 57. -/
def GraphicsState.LC : Entry where
  key := .name "LC"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.4.3.3"]
  prose := [0x7d514507]

/-- Table 57. -/
def GraphicsState.LJ : Entry where
  key := .name "LJ"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.4.3.4"]
  prose := [0x5ad76c06]

/-- Table 57. -/
def GraphicsState.ML : Entry where
  key := .name "ML"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.4.3.5"]
  prose := [0x4915da95]

/-- Table 57. -/
def GraphicsState.D : Entry where
  key := .name "D"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.4.3.6"]
  prose := [0xaa2a60e7]

/-- Table 57. -/
def GraphicsState.RI : Entry where
  key := .name "RI"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.6.5.8"]
  prose := [0x02270dab]

/-- Table 57. -/
def GraphicsState.OP : Entry where
  key := .name "OP"
  kinds := [.boolean]
  needs := [.optional]
  refers := [.clause "8.6.7"]
  prose := [0xa1271d7a, 0x6ddce084, 0xf09846b1, 0xaebde351]

/-- Table 57. -/
def GraphicsState.op : Entry where
  key := .name "op"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.6.7"]
  prose := [0xd0b88166, 0x1a2ac038]

/-- Table 57. -/
def GraphicsState.OPM : Entry where
  key := .name "OPM"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "8.6.7"]
  prose := [0x245e159d]

/-- Table 57. -/
def GraphicsState.Font : Entry where
  key := .name "Font"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "9.3"]
  prose := [0xcb8ca835, 0x5ace86e1]

/-- Table 57. -/
def GraphicsState.BG : Entry where
  key := .name "BG"
  kinds := [.function]
  needs := [.optional]
  refers := [.clause "10.4.2.4"]
  prose := [0x2dcb816b]

/-- Table 57. -/
def GraphicsState.BG2 : Entry where
  key := .name "BG2"
  kinds := [.function, .name]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0x84da30cd, 0x902fa94a]

/-- Table 57. -/
def GraphicsState.UCR : Entry where
  key := .name "UCR"
  kinds := [.function]
  needs := [.optional]
  refers := [.clause "10.4.2.4"]
  prose := [0x6b9004e4]

/-- Table 57. -/
def GraphicsState.UCR2 : Entry where
  key := .name "UCR2"
  kinds := [.function, .name]
  needs := [.optional, .since ⟨1, 3⟩]
  prose := [0xd32d3811, 0xb560dd35]

/-- Table 57. -/
def GraphicsState.TR : Entry where
  key := .name "TR"
  kinds := [.function, .name, .array]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "10.5"]
  prose := [0xe6397db8, 0x1c28def5, 0xa41b90b8]

/-- Table 57. -/
def GraphicsState.TR2 : Entry where
  key := .name "TR2"
  kinds := [.function, .name, .array]
  needs := [.optional, .since ⟨1, 3⟩, .deprecated ⟨2, 0⟩]
  prose := [0xed8a1651, 0xef6bb16d]

/-- Table 57. -/
def GraphicsState.HT : Entry where
  key := .name "HT"
  kinds := [.dictionary, .stream, .name]
  needs := [.optional]
  refers := [.clause "10.6"]
  prose := [0xc35cd12a]

/-- Table 57. -/
def GraphicsState.FL : Entry where
  key := .name "FL"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "10.7.2"]
  prose := [0xd357dc25]

/-- Table 57. -/
def GraphicsState.SM : Entry where
  key := .name "SM"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "10.7.3"]
  prose := [0xd694dde6]

/-- Table 57. -/
def GraphicsState.SA : Entry where
  key := .name "SA"
  kinds := [.boolean]
  needs := [.optional]
  refers := [.clause "10.7.5"]
  prose := [0x8712088e]

/-- Table 57. -/
def GraphicsState.BM : Entry where
  key := .name "BM"
  kinds := [.name, .array]
  needs := [.optional, .since ⟨1, 4⟩, .kindDeprecated .array ⟨2, 0⟩]
  refers := [.clause "11.3.5"]
  prose := [0x26f10491, 0x3bd7cfd0]

/-- Table 57. -/
def GraphicsState.SMask : Entry where
  key := .name "SMask"
  kinds := [.dictionary, .name]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "11.3.7.2", .clause "11.6.4.3", .clause "8.5.4"]
  prose := [0x53a194b8, 0xa8e57dee]

/-- Table 57. -/
def GraphicsState.CA : Entry where
  key := .name "CA"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "11.3.7.2", .clause "11.6.4.4"]
  prose := [0x115a48bf]

/-- Table 57. -/
def GraphicsState.ca : Entry where
  key := .name "ca"
  kinds := [.number]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0xb63366f9]

/-- Table 57. -/
def GraphicsState.AIS : Entry where
  key := .name "AIS"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "8.9.5"]
  prose := [0x70f1de95, 0x0c686cdf]

/-- Table 57. -/
def GraphicsState.TK : Entry where
  key := .name "TK"
  kinds := [.boolean]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "9.3.8"]
  prose := [0xcfea8df6, 0xcdfc18e4]

/-- Table 57. -/
def GraphicsState.UseBlackPtComp : Entry where
  key := .name "UseBlackPtComp"
  kinds := [.name]
  needs := [.optional, .since ⟨2, 0⟩]
  values := [{ object := (.name "OFF") }, { object := (.name "ON") }, { object := (.name "Default") }]
  isClosed := true
  refers := [.clause "8.6.5.9"]
  prose := [0x9c1a2939, 0xf93eae13, 0xc0b43ccc]

/-- Table 57. -/
def GraphicsState.HTO : Entry where
  key := .name "HTO"
  kinds := [.array]
  needs := [.optional, .since ⟨2, 0⟩]
  prose := [0x6cc7a50a, 0xc0319439]

/-- Table 57. -/
def GraphicsState : Table where
  number := "57"
  clause := "8.4.5"
  entries := [GraphicsState.Type, GraphicsState.LW, GraphicsState.LC, GraphicsState.LJ, GraphicsState.ML, GraphicsState.D, GraphicsState.RI,
    GraphicsState.OP, GraphicsState.op, GraphicsState.OPM, GraphicsState.Font, GraphicsState.BG, GraphicsState.BG2, GraphicsState.UCR,
    GraphicsState.UCR2, GraphicsState.TR, GraphicsState.TR2, GraphicsState.HT, GraphicsState.FL, GraphicsState.SM, GraphicsState.SA,
    GraphicsState.BM, GraphicsState.SMask, GraphicsState.CA, GraphicsState.ca, GraphicsState.AIS, GraphicsState.TK,
    GraphicsState.UseBlackPtComp, GraphicsState.HTO]

/-- Table 62. -/
def CalGray.WhitePoint : Entry where
  key := .name "WhitePoint"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 3 }
  refers := [.clause "8.6.5.3"]
  prose := [0x807af53e, 0xfa183abc]

/-- Table 62. -/
def CalGray.BlackPoint : Entry where
  key := .name "BlackPoint"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3 }
  default := some (.value (.array [(.real 0.0), (.real 0.0), (.real 0.0)]))
  refers := [.clause "8.6.5.3"]
  prose := [0x821f6552, 0x7c997cc9]

/-- Table 62. -/
def CalGray.Gamma : Entry where
  key := .name "Gamma"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1))
  prose := [0x46dc92c8, 0xe37374e7]

/-- Table 62. -/
def CalGray : Table where
  number := "62"
  clause := "8.6.5.2"
  entries := [CalGray.WhitePoint, CalGray.BlackPoint, CalGray.Gamma]

/-- Table 63. -/
def CalRgb.WhitePoint : Entry where
  key := .name "WhitePoint"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 3 }
  prose := [0x3757c7ba, 0xfa183abc]

/-- Table 63. -/
def CalRgb.BlackPoint : Entry where
  key := .name "BlackPoint"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3 }
  default := some (.value (.array [(.real 0.0), (.real 0.0), (.real 0.0)]))
  prose := [0xf651a325, 0x7c997cc9]

/-- Table 63. -/
def CalRgb.Gamma : Entry where
  key := .name "Gamma"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3 }
  default := some (.value (.array [(.real 1.0), (.real 1.0), (.real 1.0)]))
  prose := [0x4709edae]

/-- Table 63. -/
def CalRgb.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 9 }
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0), (.integer 0), (.integer 1)]))
  prose := [0x16b23474]

/-- Table 63. -/
def CalRgb : Table where
  number := "63"
  clause := "8.6.5.3"
  entries := [CalRgb.WhitePoint, CalRgb.BlackPoint, CalRgb.Gamma, CalRgb.Matrix]

/-- Table 64. -/
def Lab.WhitePoint : Entry where
  key := .name "WhitePoint"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 3 }
  refers := [.clause "8.6.5.3"]
  prose := [0x95964543, 0x4b1e1e27]

/-- Table 64. -/
def Lab.BlackPoint : Entry where
  key := .name "BlackPoint"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 3 }
  default := some (.value (.array [(.real 0.0), (.real 0.0), (.real 0.0)]))
  refers := [.clause "8.6.5.3"]
  prose := [0xdaa465b5, 0x7c997cc9]

/-- Table 64. -/
def Lab.Range : Entry where
  key := .name "Range"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  default := some (.value (.array [(.integer (-100)), (.integer 100), (.integer (-100)), (.integer 100)]))
  prose := [0xc6ccd969, 0xfca03a18, 0xb5e65fcf]

/-- Table 64. -/
def Lab : Table where
  number := "64"
  clause := "8.6.5.4"
  entries := [Lab.WhitePoint, Lab.BlackPoint, Lab.Range]

/-- Table 65. -/
def IccProfile.N : Entry where
  key := .name "N"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 3) }, { object := (.integer 4) }]
  isClosed := true
  prose := [0x7cd54b8b, 0x0762bfa5]

/-- Table 65. -/
def IccProfile.Alternate : Entry where
  key := .name "Alternate"
  kinds := [.name, .array]
  needs := [.optional]
  prose := [0x0c467dea, 0x3a00ba52, 0xc81ef4f3, 0x722b9c10, 0x7d5cbe23, 0x8f81c285, 0xc5fe87e5]

/-- Table 65. -/
def IccProfile.Range : Entry where
  key := .name "Range"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, multipleOf := 2 }
  prose := [0x3b885a2c, 0xd612eddd, 0x5e67e12d]

/-- Table 65. -/
def IccProfile.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.3.2"]
  prose := [0x87bad705]

/-- Table 65. -/
def IccProfile : Table where
  number := "65"
  clause := "8.6.5.5"
  entries := [IccProfile.N, IccProfile.Alternate, IccProfile.Range, IccProfile.Metadata]

/-- Table 70. -/
def DeviceNAttributes.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 6⟩]
  values := [{ object := (.name "DeviceN") }, { object := (.name "NChannel") }]
  isClosed := true
  default := some (.value (.name "DeviceN"))
  prose := [0xdf5e3fc8]

/-- Table 70. -/
def DeviceNAttributes.Colorants : Entry where
  key := .name "Colorants"
  kinds := [.dictionary]
  needs := [.requiredIf (.and (.is "Subtype" [(.name "NChannel")]) (.fact .spaceHasSpotColourants)),
    .optionalIf (.not (.and (.is "Subtype" [(.name "NChannel")]) (.fact .spaceHasSpotColourants))), .since ⟨1, 6⟩]
  refers := [.clause "8.6.6.4"]
  prose := [0xf1db0f0b, 0x973141d5, 0x32d6024f, 0x751d6cc4, 0x94e9e940]

/-- Table 70. -/
def DeviceNAttributes.Process : Entry where
  key := .name "Process"
  kinds := [.dictionary]
  needs := [.requiredIf (.and (.is "Subtype" [(.name "NChannel")]) (.fact .spaceHasProcessComponents)),
    .optionalIf (.not (.and (.is "Subtype" [(.name "NChannel")]) (.fact .spaceHasProcessComponents))), .since ⟨1, 6⟩]
  refers := [.table "71"]
  prose := [0x9f689546]

/-- Table 70. -/
def DeviceNAttributes.MixingHints : Entry where
  key := .name "MixingHints"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 6⟩]
  refers := [.table "72"]
  prose := [0xc20627db]

/-- Table 70. -/
def DeviceNAttributes : Table where
  number := "70"
  clause := "8.6.6.5"
  entries := [DeviceNAttributes.Subtype, DeviceNAttributes.Colorants, DeviceNAttributes.Process, DeviceNAttributes.MixingHints]

/-- Table 71. -/
def DeviceNProcess.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.name, .array]
  needs := [.required]
  prose := [0x72e2f94a, 0xd6d06f68]

/-- Table 71. -/
def DeviceNProcess.Components : Entry where
  key := .name "Components"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .name }
  prose := [0x082122b4, 0x09375c0a, 0x72a16e53]

/-- Table 71. -/
def DeviceNProcess : Table where
  number := "71"
  clause := "8.6.6.5"
  entries := [DeviceNProcess.ColorSpace, DeviceNProcess.Components]

/-- Table 72. -/
def DeviceNMixingHints.Solidities : Entry where
  key := .name "Solidities"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xca589812, 0xf01207d6, 0x2223feee, 0xf55d8f76, 0x20564ff5, 0xe130f46a, 0x700bc420]

/-- Table 72. -/
def DeviceNMixingHints.PrintingOrder : Entry where
  key := .name "PrintingOrder"
  kinds := [.array]
  needs := [.requiredIf (.has "Solidities")]
  items := some { kind := some .name }
  prose := [0x3b6a973b, 0x273e2d28, 0x41d3dfa3]

/-- Table 72. -/
def DeviceNMixingHints.DotGain : Entry where
  key := .name "DotGain"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x3fb74ac5, 0x4ce7167f, 0x89f88f23, 0x741fafdb, 0xca102a7c, 0x0491734e]

/-- Table 72. -/
def DeviceNMixingHints : Table where
  number := "72"
  clause := "8.6.6.5"
  entries := [DeviceNMixingHints.Solidities, DeviceNMixingHints.PrintingOrder, DeviceNMixingHints.DotGain]

/-- Table 74. -/
def TilingPattern.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Pattern") }]
  isClosed := true

/-- Table 74. -/
def TilingPattern.PatternType : Entry where
  key := .name "PatternType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }]
  isClosed := true

/-- Table 74. -/
def TilingPattern.PaintType : Entry where
  key := .name "PaintType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }]
  refers := [.clause "8.7.2", .clause "8.6.8", .clause "8.9.6.2"]
  prose := [0xfc6c1460, 0xf0b6874f, 0xa4d6ee20, 0xcd4ec587, 0xe2a9734a, 0x20cd0c9b, 0x277579b4, 0x2827cbd8, 0x04be05b0, 0x7e0d6ff2,
    0xe1eb2422]

/-- Table 74. -/
def TilingPattern.TilingType : Entry where
  key := .name "TilingType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }]
  prose := [0x9272fa81, 0xf609cf72, 0xd6697dde, 0x473fde9b, 0xe832b286, 0x3be64d8e, 0x4a657816, 0xf02a2bc6, 0xe385441a, 0x917128ad]

/-- Table 74. -/
def TilingPattern.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.required]
  items := some { kind := some .number, count := some 4 }
  prose := [0x6f7ab302, 0x7e2889ca]

/-- Table 74. -/
def TilingPattern.XStep : Entry where
  key := .name "XStep"
  kinds := [.number]
  needs := [.required]
  prose := [0x50c3f05b]

/-- Table 74. -/
def TilingPattern.YStep : Entry where
  key := .name "YStep"
  kinds := [.number]
  needs := [.required]
  prose := [0xbd1d2f8d, 0x094b77ad]

/-- Table 74. -/
def TilingPattern.Resources : Entry where
  key := .name "Resources"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "7.8.3"]
  prose := [0x91656aa6]

/-- Table 74. -/
def TilingPattern.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 6 }
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0)]))
  refers := [.clause "8.7.2"]
  prose := [0xff7a0d4a]

/-- Table 74. -/
def TilingPattern : Table where
  number := "74"
  clause := "8.7.3.1"
  entries := [TilingPattern.Type, TilingPattern.PatternType, TilingPattern.PaintType, TilingPattern.TilingType, TilingPattern.BBox,
    TilingPattern.XStep, TilingPattern.YStep, TilingPattern.Resources, TilingPattern.Matrix]

/-- Table 75. -/
def ShadingPattern.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Pattern") }]
  isClosed := true

/-- Table 75. -/
def ShadingPattern.PatternType : Entry where
  key := .name "PatternType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 2) }]
  isClosed := true

/-- Table 75. -/
def ShadingPattern.Shading : Entry where
  key := .name "Shading"
  kinds := [.dictionary, .stream]
  needs := [.required]
  refers := [.table "77", .table "78", .table "83"]
  prose := [0x4fd0a254, 0xdd9a3f35]

/-- Table 75. -/
def ShadingPattern.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 6 }
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0)]))
  refers := [.clause "8.7.2"]
  prose := [0xff7a0d4a]

/-- Table 75. -/
def ShadingPattern.ExtGState : Entry where
  key := .name "ExtGState"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.4.5", .clause "11.6.7"]
  prose := [0xb31d7a54, 0xdd3a19e4]

/-- Table 75. -/
def ShadingPattern : Table where
  number := "75"
  clause := "8.7.4.1"
  entries := [ShadingPattern.Type, ShadingPattern.PatternType, ShadingPattern.Shading, ShadingPattern.Matrix, ShadingPattern.ExtGState]

/-- Table 77. -/
def Shading.ShadingType : Entry where
  key := .name "ShadingType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 3) }, { object := (.integer 4) },
    { object := (.integer 5) }, { object := (.integer 6) }, { object := (.integer 7) }]
  prose := [0xa2b9e711, 0x4767c7b5, 0xbd4f8f32, 0xb720402f, 0x6a424bd2, 0xa0077bd0, 0x040ea54f, 0xf277de9e]

/-- Table 77. -/
def Shading.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.name, .array]
  needs := [.required]
  refers := [.clause "8.7.4.4"]
  prose := [0x2bbff02f, 0xc528e048, 0xca62427a]

/-- Table 77. -/
def Shading.Background : Entry where
  key := .name "Background"
  kinds := [.array]
  needs := [.optional]
  prose := [0x53135f40, 0x7d96bd90, 0xd9a3df85]

/-- Table 77. -/
def Shading.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  prose := [0x1740157b, 0x8cd104e7, 0xe201d1ea]

/-- Table 77. -/
def Shading.AntiAlias : Entry where
  key := .name "AntiAlias"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xddb4f127]

/-- Table 77. -/
def Shading : Table where
  number := "77"
  clause := "8.7.4.3"
  entries := [Shading.ShadingType, Shading.ColorSpace, Shading.Background, Shading.BBox, Shading.AntiAlias]

/-- Table 78. -/
def FunctionShading.Domain : Entry where
  key := .name "Domain"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 4 }
  default := some (.value (.array [(.integer 0), (.integer 1), (.integer 0), (.integer 1)]))
  prose := [0x032dd0d3]

/-- Table 78. -/
def FunctionShading.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 6 }
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0)]))
  prose := [0xdfa4376a]

/-- Table 78. -/
def FunctionShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.required]
  prose := [0x3bf3aed6, 0xbe38011a, 0xde4ea202]

/-- Table 78. -/
def FunctionShading : Table where
  number := "78"
  clause := "8.7.4.5.2"
  entries := [FunctionShading.Domain, FunctionShading.Matrix, FunctionShading.Function]

/-- Table 79. -/
def AxialShading.Coords : Entry where
  key := .name "Coords"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 4 }
  prose := [0xfeabbf53, 0xa32c2bb7]

/-- Table 79. -/
def AxialShading.Domain : Entry where
  key := .name "Domain"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2 }
  default := some (.value (.array [(.real 0.0), (.real 1.0)]))
  prose := [0x5fbb8eeb, 0x141c81a9, 0x3fbe79f8]

/-- Table 79. -/
def AxialShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.required]
  prose := [0xcc61ecf2, 0x0483dae1, 0xbe38011a, 0xde4ea202]

/-- Table 79. -/
def AxialShading.Extend : Entry where
  key := .name "Extend"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .boolean, count := some 2 }
  default := some (.value (.array [(.boolean false), (.boolean false)]))
  prose := [0x9feef0fa]

/-- Table 79. -/
def AxialShading : Table where
  number := "79"
  clause := "8.7.4.5.3"
  entries := [AxialShading.Coords, AxialShading.Domain, AxialShading.Function, AxialShading.Extend]

/-- Table 80. -/
def RadialShading.Coords : Entry where
  key := .name "Coords"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 6 }
  prose := [0xb8e5e03d, 0xd59d7c29, 0x9819807f]

/-- Table 80. -/
def RadialShading.Domain : Entry where
  key := .name "Domain"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 2 }
  default := some (.value (.array [(.integer 0), (.integer 1)]))
  prose := [0x5fbb8eeb, 0x5f7ed7e1, 0x3fbe79f8]

/-- Table 80. -/
def RadialShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.required]
  prose := [0xcc61ecf2, 0x4ecab244, 0xbe38011a, 0xde4ea202]

/-- Table 80. -/
def RadialShading.Extend : Entry where
  key := .name "Extend"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .boolean, count := some 2 }
  default := some (.value (.array [(.boolean false), (.boolean false)]))
  prose := [0x5f3ea056]

/-- Table 80. -/
def RadialShading : Table where
  number := "80"
  clause := "8.7.4.5.4"
  entries := [RadialShading.Coords, RadialShading.Domain, RadialShading.Function, RadialShading.Extend]

/-- Table 81. -/
def FreeFormShading.BitsPerCoordinate : Entry where
  key := .name "BitsPerCoordinate"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }, { object := (.integer 24) }, { object := (.integer 32) }]
  isClosed := true
  prose := [0x5c13fa5e]

/-- Table 81. -/
def FreeFormShading.BitsPerComponent : Entry where
  key := .name "BitsPerComponent"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }]
  isClosed := true
  prose := [0x384b1e38]

/-- Table 81. -/
def FreeFormShading.BitsPerFlag : Entry where
  key := .name "BitsPerFlag"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) }]
  isClosed := true
  prose := [0x44e6c321, 0xec53480c, 0x122f49ae]

/-- Table 81. -/
def FreeFormShading.Decode : Entry where
  key := .name "Decode"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number }
  refers := [.clause "8.9.5.2"]
  prose := [0xf3c4b2dc, 0x4eb13d1a, 0xe4276b02, 0x793b38ff, 0x8dcb4293]

/-- Table 81. -/
def FreeFormShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.optional]
  prose := [0xcc61ecf2, 0x2104ba2e, 0x5ec9d137, 0x8c9be792, 0x6009f176, 0xde4ea202, 0xa1902b51]

/-- Table 81. -/
def FreeFormShading : Table where
  number := "81"
  clause := "8.7.4.5.5"
  entries := [FreeFormShading.BitsPerCoordinate, FreeFormShading.BitsPerComponent, FreeFormShading.BitsPerFlag, FreeFormShading.Decode,
    FreeFormShading.Function]

/-- Table 82. -/
def LatticeFormShading.BitsPerCoordinate : Entry where
  key := .name "BitsPerCoordinate"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }, { object := (.integer 24) }, { object := (.integer 32) }]
  isClosed := true
  prose := [0x5c13fa5e]

/-- Table 82. -/
def LatticeFormShading.BitsPerComponent : Entry where
  key := .name "BitsPerComponent"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }]
  isClosed := true
  prose := [0x384b1e38]

/-- Table 82. -/
def LatticeFormShading.VerticesPerRow : Entry where
  key := .name "VerticesPerRow"
  kinds := [.integer]
  needs := [.required]
  prose := [0xfb023067, 0x4f6e54de]

/-- Table 82. -/
def LatticeFormShading.Decode : Entry where
  key := .name "Decode"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number }
  refers := [.clause "8.9.5.2"]
  prose := [0xf3c4b2dc, 0x4eb13d1a, 0xe4276b02, 0x793b38ff, 0x8dcb4293]

/-- Table 82. -/
def LatticeFormShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.optional]
  prose := [0xcc61ecf2, 0x2104ba2e, 0x5ec9d137, 0x8c9be792, 0x6009f176, 0xde4ea202, 0xa1902b51]

/-- Table 82. -/
def LatticeFormShading : Table where
  number := "82"
  clause := "8.7.4.5.6"
  entries := [LatticeFormShading.BitsPerCoordinate, LatticeFormShading.BitsPerComponent, LatticeFormShading.VerticesPerRow,
    LatticeFormShading.Decode, LatticeFormShading.Function]

/-- Table 83. -/
def PatchMeshShading.BitsPerCoordinate : Entry where
  key := .name "BitsPerCoordinate"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }, { object := (.integer 24) }, { object := (.integer 32) }]
  isClosed := true
  prose := [0xc1ad3bd0]

/-- Table 83. -/
def PatchMeshShading.BitsPerComponent : Entry where
  key := .name "BitsPerComponent"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 12) }, { object := (.integer 16) }]
  isClosed := true
  prose := [0x384b1e38]

/-- Table 83. -/
def PatchMeshShading.BitsPerFlag : Entry where
  key := .name "BitsPerFlag"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) }]
  isClosed := true
  prose := [0xce736e89, 0xec53480c, 0x4bce386a]

/-- Table 83. -/
def PatchMeshShading.Decode : Entry where
  key := .name "Decode"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number }
  refers := [.clause "8.9.5.2"]
  prose := [0xe70ae5e6, 0x4eb13d1a, 0xe4276b02, 0x793b38ff, 0x8dcb4293]

/-- Table 83. -/
def PatchMeshShading.Function : Entry where
  key := .name "Function"
  kinds := [.function, .array]
  needs := [.optional]
  prose := [0xcc61ecf2, 0xaf2c61b8, 0x5ec9d137, 0x8c9be792, 0x6009f176, 0xde4ea202, 0xa1902b51]

/-- Table 83. -/
def PatchMeshShading : Table where
  number := "83"
  clause := "8.7.4.5.7"
  entries := [PatchMeshShading.BitsPerCoordinate, PatchMeshShading.BitsPerComponent, PatchMeshShading.BitsPerFlag, PatchMeshShading.Decode,
    PatchMeshShading.Function]

/-- Table 87. -/
def Image.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "XObject") }]
  isClosed := true

/-- Table 87. -/
def Image.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.optionalIf (.fact .isThumbnail), .requiredIf (.not (.fact .isThumbnail))]
  values := [{ object := (.name "Image") }]
  isClosed := true

/-- Table 87. -/
def Image.Width : Entry where
  key := .name "Width"
  kinds := [.integer]
  needs := [.required]
  prose := [0xaf4a9424]

/-- Table 87. -/
def Image.Height : Entry where
  key := .name "Height"
  kinds := [.integer]
  needs := [.required]
  prose := [0x97faa3fd]

/-- Table 87. -/
def Image.ColorSpace : Entry where
  key := .name "ColorSpace"
  kinds := [.name, .array]
  needs := [.requiredIf (.and (.not (.fact .isImageMask)) (.not (.fact .usesJpx))), .absentIf (.fact .isImageMask)]
  prose := [0x1f4e8c0c, 0x56ad551d, 0x7366cce8, 0x966b9bc2, 0x5ed6f2b9]

/-- Table 87. -/
def Image.BitsPerComponent : Entry where
  key := .name "BitsPerComponent"
  kinds := [.integer]
  needs := [.requiredIf (.not (.or (.fact .isImageMask) (.fact .usesJpx)))]
  values := [{ object := (.integer 1) }, { object := (.integer 2) }, { object := (.integer 4) }, { object := (.integer 8) },
    { object := (.integer 16), since := some ⟨1, 5⟩ }]
  isClosed := true
  prose := [0x384b1e38, 0xc252828f, 0xd2b67e93, 0x21708539, 0x1c2a2cff, 0x100a4c78, 0xfa6ffa7a]

/-- Table 87. -/
def Image.Intent : Entry where
  key := .name "Intent"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "8.6.5.8"]
  prose := [0xb3571de5, 0x1db4749a, 0xe5baaf85]

/-- Table 87. -/
def Image.ImageMask : Entry where
  key := .name "ImageMask"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "8.9.6"]
  prose := [0xac4184b4, 0xd3831bbb]

/-- Table 87. -/
def Image.Mask : Entry where
  key := .name "Mask"
  kinds := [.stream, .array]
  needs := [.optional, .absentIf (.fact .isImageMask), .since ⟨1, 3⟩]
  refers := [.clause "8.9.6.3", .clause "8.9.6.4"]
  prose := [0xb0a032b5, 0x5aa6be66]

/-- Table 87. -/
def Image.Decode : Entry where
  key := .name "Decode"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number }
  refers := [.clause "8.9.5.2", .table "88"]
  prose := [0xcc5779c3, 0x2976f61c, 0x04c3ca5e, 0x5dc8bc58]

/-- Table 87. -/
def Image.Interpolate : Entry where
  key := .name "Interpolate"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "8.9.5.3"]
  prose := [0x309a3de6]

/-- Table 87. -/
def Image.Alternates : Entry where
  key := .name "Alternates"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 3⟩]
  items := some { kind := some .dictionary }
  refers := [.clause "8.9.5.4"]
  prose := [0x4e1218a7, 0x3f28a80c]

/-- Table 87. -/
def Image.SMask : Entry where
  key := .name "SMask"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "11.6.5.2"]
  prose := [0xa03660b6, 0x736535ce, 0x3ec9649d, 0xe135c7e6, 0x434225e5, 0x6aaab237]

/-- Table 87. -/
def Image.SMaskInData : Entry where
  key := .name "SMaskInData"
  kinds := [.integer]
  needs := [.optionalIf (.fact .usesJpx), .onlyIf (.fact .usesJpx), .since ⟨1, 5⟩]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }, { object := (.integer 2) }]
  default := some (.value (.integer 0))
  refers := [.clause "11.6.5.2", .clause "7.4.9"]
  prose := [0x71ab17f9, 0x2605c893, 0x226ddbd0, 0xe135c7e6, 0xfe6d2288, 0x35086289, 0x16429434, 0xb6278921, 0x89d364e4, 0xf89ba782,
    0x54699844]

/-- Table 87. -/
def Image.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.requiredIf (.versions ⟨1, 0⟩ ⟨1, 0⟩), .optionalIf (.not (.versions ⟨1, 0⟩ ⟨1, 0⟩)), .deprecated ⟨2, 0⟩]
  refers := [.clause "7.8.3"]
  prose := [0x000f8688]

/-- Table 87. -/
def Image.StructParent : Entry where
  key := .name "StructParent"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isStructuralItem), .since ⟨1, 3⟩]
  refers := [.clause "14.7.5.4"]
  prose := [0xc9cfa8f5]

/-- Table 87. -/
def Image.ID : Entry where
  key := .name "ID"
  kinds := [.byteString]
  needs := [.optional, .since ⟨1, 3⟩, .prefersIndirect, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.10.6"]
  prose := [0xdd42bf55]

/-- Table 87. -/
def Image.OPI : Entry where
  key := .name "OPI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.11.7"]
  prose := [0xfd6633eb, 0x1dcf4d76]

/-- Table 87. -/
def Image.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.3.2"]
  prose := [0x4c5f304d]

/-- Table 87. -/
def Image.OC : Entry where
  key := .name "OC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "8.11"]
  prose := [0x1015c174, 0xcb44ba95, 0xe1aeb712]

/-- Table 87. -/
def Image.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.7"]
  prose := [0x196f2d42, 0xc8c1ebe7]

/-- Table 87. -/
def Image.Measure : Entry where
  key := .name "Measure"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "266"]
  prose := [0xca4fbb4c]

/-- Table 87. -/
def Image.PtData : Entry where
  key := .name "PtData"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "272"]
  prose := [0x5d05c00c]

/-- Table 87. -/
def Image : Table where
  number := "87"
  clause := "8.9.5.1"
  entries := [Image.Type, Image.Subtype, Image.Width, Image.Height, Image.ColorSpace, Image.BitsPerComponent, Image.Intent, Image.ImageMask,
    Image.Mask, Image.Decode, Image.Interpolate, Image.Alternates, Image.SMask, Image.SMaskInData, Image.Name, Image.StructParent, Image.ID,
    Image.OPI, Image.Metadata, Image.OC, Image.AF, Image.Measure, Image.PtData]

/-- Table 89. -/
def AlternateImage.Image : Entry where
  key := .name "Image"
  kinds := [.stream]
  needs := [.required]
  prose := [0x6df29fe2]

/-- Table 89. -/
def AlternateImage.DefaultForPrinting : Entry where
  key := .name "DefaultForPrinting"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0x52170c5f, 0x2fa80d4b]

/-- Table 89. -/
def AlternateImage.OC : Entry where
  key := .name "OC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "8.11.2", .clause "8.11.2.2"]
  prose := [0x5fdbecf3]

/-- Table 89. -/
def AlternateImage : Table where
  number := "89"
  clause := "8.9.5.4"
  entries := [AlternateImage.Image, AlternateImage.DefaultForPrinting, AlternateImage.OC]

/-- Table 93. -/
def FormXObject.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "XObject") }]
  isClosed := true

/-- Table 93. -/
def FormXObject.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Form") }]
  isClosed := true

/-- Table 93. -/
def FormXObject.FormType : Entry where
  key := .name "FormType"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 1) }]
  isClosed := true
  default := some (.value (.integer 1))
  prose := [0xe7367f0b]

/-- Table 93. -/
def FormXObject.BBox : Entry where
  key := .name "BBox"
  kinds := [.rectangle]
  needs := [.required]
  items := some { kind := some .number, count := some 4 }
  prose := [0x5b6c2204, 0x669794f9]

/-- Table 93. -/
def FormXObject.Matrix : Entry where
  key := .name "Matrix"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .number, count := some 6 }
  default := some (.value (.array [(.integer 1), (.integer 0), (.integer 0), (.integer 1), (.integer 0), (.integer 0)]))
  refers := [.clause "8.3.4"]
  prose := [0x1643602a]

/-- Table 93. -/
def FormXObject.Resources : Entry where
  key := .name "Resources"
  kinds := [.dictionary]
  needs := [.mayBeRequired (.fact .always), .since ⟨1, 2⟩]
  refers := [.clause "7.8"]
  prose := [0x3cc38b08, 0xebd37071, 0x04309d83, 0x1a6e5e30]

/-- Table 93. -/
def FormXObject.Group : Entry where
  key := .name "Group"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "8.10.3"]
  prose := [0xee20c4eb, 0x24eafdff]

/-- Table 93. -/
def FormXObject.Ref : Entry where
  key := .name "Ref"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "8.10.4"]
  prose := [0x723b9a46]

/-- Table 93. -/
def FormXObject.Metadata : Entry where
  key := .name "Metadata"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 4⟩]
  refers := [.clause "14.3.2"]
  prose := [0x0bc37358]

/-- Table 93. -/
def FormXObject.PieceInfo : Entry where
  key := .name "PieceInfo"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 3⟩]
  refers := [.clause "14.5"]
  prose := [0xf0c39460]

/-- Table 93. -/
def FormXObject.LastModified : Entry where
  key := .name "LastModified"
  kinds := [.date]
  needs := [.requiredIf (.has "PieceInfo"), .optionalIf (.lacks "PieceInfo"), .since ⟨1, 3⟩]
  refers := [.clause "7.9.4", .clause "14.5"]
  prose := [0xee7d77fb, 0x1fda8694]

/-- Table 93. -/
def FormXObject.StructParent : Entry where
  key := .name "StructParent"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isStructuralItem), .since ⟨1, 3⟩]
  refers := [.clause "14.7.5.4"]
  prose := [0x847e0683, 0x71634aa8, 0xf3d55f37]

/-- Table 93. -/
def FormXObject.StructParents : Entry where
  key := .name "StructParents"
  kinds := [.integer]
  needs := [.requiredIf (.fact .contentHasStructuralItems), .since ⟨1, 3⟩]
  refers := [.clause "14.7.5.4"]
  prose := [0x847e0683, 0x71634aa8, 0xf3d55f37]

/-- Table 93. -/
def FormXObject.OPI : Entry where
  key := .name "OPI"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "14.11.7"]
  prose := [0xa8b644bb]

/-- Table 93. -/
def FormXObject.OC : Entry where
  key := .name "OC"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 5⟩]
  refers := [.clause "8.11"]
  prose := [0xb6a8328d, 0x803de186, 0xe537eeb0]

/-- Table 93. -/
def FormXObject.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.requiredIf (.versions ⟨1, 0⟩ ⟨1, 0⟩), .optionalIf (.not (.versions ⟨1, 0⟩ ⟨1, 0⟩)), .deprecated ⟨2, 0⟩]
  refers := [.clause "7.8.3"]
  prose := [0x4c1a6f6e]

/-- Table 93. -/
def FormXObject.AF : Entry where
  key := .name "AF"
  kinds := [(.arrayOf .dictionary)]
  needs := [.optional, .since ⟨2, 0⟩]
  items := some { kind := some .dictionary, isNonEmpty := true }
  refers := [.clause "7.11.3", .clause "14.13", .clause "14.13.7"]
  prose := [0x496108a0, 0xc8c1ebe7]

/-- Table 93. -/
def FormXObject.Measure : Entry where
  key := .name "Measure"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "266"]
  prose := [0xc5f48f1a]

/-- Table 93. -/
def FormXObject.PtData : Entry where
  key := .name "PtData"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨2, 0⟩]
  refers := [.table "272"]
  prose := [0xcb16d97b]

/-- Table 93. -/
def FormXObject : Table where
  number := "93"
  clause := "8.10.2"
  entries := [FormXObject.Type, FormXObject.Subtype, FormXObject.FormType, FormXObject.BBox, FormXObject.Matrix, FormXObject.Resources,
    FormXObject.Group, FormXObject.Ref, FormXObject.Metadata, FormXObject.PieceInfo, FormXObject.LastModified, FormXObject.StructParent,
    FormXObject.StructParents, FormXObject.OPI, FormXObject.OC, FormXObject.Name, FormXObject.AF, FormXObject.Measure, FormXObject.PtData]

/-- Table 94. -/
def GroupAttributes.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Group") }]
  isClosed := true

/-- Table 94. -/
def GroupAttributes.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  refers := [.clause "11.6.6"]
  prose := [0x56ab3169, 0x524c7875]

/-- Table 94. -/
def GroupAttributes : Table where
  number := "94"
  clause := "8.10.3"
  entries := [GroupAttributes.Type, GroupAttributes.S]

/-- Table 95. -/
def FormReference.F : Entry where
  key := .name "F"
  kinds := [.fileSpecification]
  needs := [.required]
  prose := [0xd28875aa]

/-- Table 95. -/
def FormReference.Page : Entry where
  key := .name "Page"
  kinds := [.integer, .textString]
  needs := [.required]
  refers := [.clause "12.4.2"]
  prose := [0xaf909b0e, 0x8ee8862b]

/-- Table 95. -/
def FormReference.ID : Entry where
  key := .name "ID"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .byteString, count := some 2 }
  refers := [.clause "14.4"]
  prose := [0xbb6b2ae3, 0xac240263]

/-- Table 95. -/
def FormReference : Table where
  number := "95"
  clause := "8.10.4.1"
  entries := [FormReference.F, FormReference.Page, FormReference.ID]

/-- Table 96. -/
def OptionalContentGroup.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "OCG") }]
  isClosed := true

/-- Table 96. -/
def OptionalContentGroup.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.required]
  prose := [0x5f4e5655]

/-- Table 96. -/
def OptionalContentGroup.Intent : Entry where
  key := .name "Intent"
  kinds := [.name, .array]
  needs := [.optional]
  default := some (.value (.name "View"))
  refers := [.clause "8.11.2.3"]
  prose := [0x632a96ae, 0xda212c06, 0xf9a7cfe9, 0x762ba2eb]

/-- Table 96. -/
def OptionalContentGroup.Usage : Entry where
  key := .name "Usage"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "8.11.4.4"]
  prose := [0xbfbac8cf, 0x43d8f0b5, 0xa26e59ae]

/-- Table 96. -/
def OptionalContentGroup : Table where
  number := "96"
  clause := "8.11.2.1"
  entries := [OptionalContentGroup.Type, OptionalContentGroup.Name, OptionalContentGroup.Intent, OptionalContentGroup.Usage]

/-- Table 97. -/
def OptionalContentMembership.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "OCMD") }]
  isClosed := true

/-- Table 97. -/
def OptionalContentMembership.OCGs : Entry where
  key := .name "OCGs"
  kinds := [.dictionary, .array]
  needs := [.optional]
  prose := [0x976ec07e, 0xa8c70af4, 0x5817ab64]

/-- Table 97. -/
def OptionalContentMembership.P : Entry where
  key := .name "P"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "AllOn") }, { object := (.name "AnyOn") }, { object := (.name "AnyOff") }, { object := (.name "AllOff") }]
  isClosed := true
  default := some (.value (.name "AnyOn"))
  prose := [0x5b2041ec, 0x53e49771, 0x8f549d06, 0xf0cc0d67, 0xf4266989]

/-- Table 97. -/
def OptionalContentMembership.VE : Entry where
  key := .name "VE"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  prose := [0x25e0af42]

/-- Table 97. -/
def OptionalContentMembership : Table where
  number := "97"
  clause := "8.11.2.2"
  entries := [OptionalContentMembership.Type, OptionalContentMembership.OCGs, OptionalContentMembership.P, OptionalContentMembership.VE]

/-- Table 98. -/
def OptionalContentProperties.OCGs : Entry where
  key := .name "OCGs"
  kinds := [.array]
  needs := [.required]
  items := some { areIndirect := true }
  refers := [.clause "8.11.2"]
  prose := [0xe96d274e, 0x4dd2f61d]

/-- Table 98. -/
def OptionalContentProperties.D : Entry where
  key := .name "D"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "8.11.4.3"]
  prose := [0xab44d2cc]

/-- Table 98. -/
def OptionalContentProperties.Configs : Entry where
  key := .name "Configs"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.clause "8.11.4.3"]
  prose := [0x544aebde]

/-- Table 98. -/
def OptionalContentProperties : Table where
  number := "98"
  clause := "8.11.4.2"
  entries := [OptionalContentProperties.OCGs, OptionalContentProperties.D, OptionalContentProperties.Configs]

/-- Table 99. -/
def OptionalContentConfiguration.Name : Entry where
  key := .name "Name"
  kinds := [.textString]
  needs := [.optional]
  prose := [0x089c9ddc]

/-- Table 99. -/
def OptionalContentConfiguration.Creator : Entry where
  key := .name "Creator"
  kinds := [.textString]
  needs := [.optional]
  prose := [0xf1664251]

/-- Table 99. -/
def OptionalContentConfiguration.BaseState : Entry where
  key := .name "BaseState"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "ON") }, { object := (.name "OFF") }, { object := (.name "Unchanged") }]
  isClosed := true
  default := some (.value (.name "ON"))
  prose := [0xa2b3e705, 0xc474c723, 0x624c9a1b, 0x740411fc, 0xd2626e8a, 0xfa00db24]

/-- Table 99. -/
def OptionalContentConfiguration.ON : Entry where
  key := .name "ON"
  kinds := [.array]
  needs := [.optional]
  prose := [0xe2804c9c, 0x1a96ce12]

/-- Table 99. -/
def OptionalContentConfiguration.OFF : Entry where
  key := .name "OFF"
  kinds := [.array]
  needs := [.optional]
  prose := [0xc65535c0, 0xdce0a0de, 0x3ecd01e1]

/-- Table 99. -/
def OptionalContentConfiguration.Intent : Entry where
  key := .name "Intent"
  kinds := [.name, .array]
  needs := [.optional]
  default := some (.value (.name "View"))
  refers := [.clause "8.11.2.3"]
  prose := [0xddbf3d04, 0xc79b7b43, 0x3058737c]

/-- Table 99. -/
def OptionalContentConfiguration.AS : Entry where
  key := .name "AS"
  kinds := [.array]
  needs := [.optional]
  items := some { kind := some .dictionary }
  refers := [.table "101", .table "100"]
  prose := [0x9fc8211f]

/-- Table 99. -/
def OptionalContentConfiguration.Order : Entry where
  key := .name "Order"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "8.11.4.3"]
  prose := [0x3c5f9aaa, 0x34f3080e, 0xc64a101d, 0xb42b6e26, 0xb2f4793a, 0xe76a4903, 0x6e639319, 0xd22ebcae, 0x1b332ea9, 0x84ff6406]

/-- Table 99. -/
def OptionalContentConfiguration.ListMode : Entry where
  key := .name "ListMode"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "AllPages") }, { object := (.name "VisiblePages") }]
  isClosed := true
  default := some (.value (.name "AllPages"))
  prose := [0x06e3e8bd, 0x9f56cfc4, 0x202b2c55]

/-- Table 99. -/
def OptionalContentConfiguration.RBGroups : Entry where
  key := .name "RBGroups"
  kinds := [.array]
  needs := [.optional]
  prose := [0x9f682a26, 0xe321987c, 0xb4c1c0c1, 0x747a1162, 0x5c4ed1b5, 0x409884c6, 0x44d7e30f, 0x61e9f35a]

/-- Table 99. -/
def OptionalContentConfiguration.Locked : Entry where
  key := .name "Locked"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 6⟩]
  default := some (.value (.array []))
  prose := [0xa6ee556f, 0x046c5040, 0x3d7d417a, 0x26ee7f9e]

/-- Table 99. -/
def OptionalContentConfiguration : Table where
  number := "99"
  clause := "8.11.4.3"
  entries := [OptionalContentConfiguration.Name, OptionalContentConfiguration.Creator, OptionalContentConfiguration.BaseState,
    OptionalContentConfiguration.ON, OptionalContentConfiguration.OFF, OptionalContentConfiguration.Intent, OptionalContentConfiguration.AS,
    OptionalContentConfiguration.Order, OptionalContentConfiguration.ListMode, OptionalContentConfiguration.RBGroups,
    OptionalContentConfiguration.Locked]

/-- Table 100. -/
def OptionalContentUsage.CreatorInfo : Entry where
  key := .name "CreatorInfo"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.table "96"]
  prose := [0xa1c1baa8, 0x2b9d97df, 0xe8255f5f, 0x6e4ee6a0, 0x31306c29, 0x2b889ef1, 0x4c7fedf8]

/-- Table 100. -/
def OptionalContentUsage.Language : Entry where
  key := .name "Language"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "14.9.2"]
  prose := [0x6d474714, 0x578f57dc, 0xba1928a1, 0xa7246ab3, 0xa8529d1f, 0xdc7b8762, 0xf2ca81aa, 0x403083ec]

/-- Table 100. -/
def OptionalContentUsage.Export : Entry where
  key := .name "Export"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xa043e514, 0x4311db49]

/-- Table 100. -/
def OptionalContentUsage.Zoom : Entry where
  key := .name "Zoom"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0xcf9a8df7, 0x0e819a87, 0x7fe07383, 0x532e8130, 0x14ac3802, 0x71fb6cfe]

/-- Table 100. -/
def OptionalContentUsage.Print : Entry where
  key := .name "Print"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x40da01d6, 0x76520956, 0x677ea39d, 0xed169016]

/-- Table 100. -/
def OptionalContentUsage.View : Entry where
  key := .name "View"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x20c0b00d]

/-- Table 100. -/
def OptionalContentUsage.User : Entry where
  key := .name "User"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x0b2c72c8, 0x31d5221e, 0xb8204840, 0x1b0a1820]

/-- Table 100. -/
def OptionalContentUsage.PageElement : Entry where
  key := .name "PageElement"
  kinds := [.dictionary]
  needs := [.optional]
  prose := [0x64c638e9, 0x2ef7c4ca]

/-- Table 100. -/
def OptionalContentUsage : Table where
  number := "100"
  clause := "8.11.4.4"
  entries := [OptionalContentUsage.CreatorInfo, OptionalContentUsage.Language, OptionalContentUsage.Export, OptionalContentUsage.Zoom,
    OptionalContentUsage.Print, OptionalContentUsage.View, OptionalContentUsage.User, OptionalContentUsage.PageElement]

/-- Table 101. -/
def UsageApplication.Event : Entry where
  key := .name "Event"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "View") }, { object := (.name "Print") }, { object := (.name "Export") }]
  isClosed := true
  prose := [0x74281e3b]

/-- Table 101. -/
def UsageApplication.OCGs : Entry where
  key := .name "OCGs"
  kinds := [.array]
  needs := [.optional]
  default := some (.value (.array []))
  refers := [.clause "8.11.4.4"]
  prose := [0x1d3e3c7f, 0x6840f11f]

/-- Table 101. -/
def UsageApplication.Category : Entry where
  key := .name "Category"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .name }
  refers := [.table "100"]
  prose := [0x688ab4cb, 0xac019d27]

/-- Table 101. -/
def UsageApplication : Table where
  number := "101"
  clause := "8.11.4.4"
  entries := [UsageApplication.Event, UsageApplication.OCGs, UsageApplication.Category]

end Pdf.Gen

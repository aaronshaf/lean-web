import Pdf.Table

namespace Pdf.Gen

/-- Table 109. -/
def Type1Font.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Font") }]
  isClosed := true

/-- Table 109. -/
def Type1Font.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Type1") }]
  isClosed := true

/-- Table 109. -/
def Type1Font.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.requiredIf (.versions ⟨1, 0⟩ ⟨1, 0⟩), .optionalIf (.versions ⟨1, 1⟩ ⟨1, 7⟩), .deprecated ⟨2, 0⟩]
  prose := [0xb2e2dfbd]

/-- Table 109. -/
def Type1Font.BaseFont : Entry where
  key := .name "BaseFont"
  kinds := [.name]
  needs := [.required]
  prose := [0x1693274c, 0xc43aa8f6, 0xf954d479, 0xcecfe507]

/-- Table 109. -/
def Type1Font.FirstChar : Entry where
  key := .name "FirstChar"
  kinds := [.integer]
  needs := [.required, .optionalIf (.and (.versions ⟨1, 0⟩ ⟨1, 7⟩) (.fact .isStandardFont))]
  prose := [0x1bd461ad]

/-- Table 109. -/
def Type1Font.LastChar : Entry where
  key := .name "LastChar"
  kinds := [.integer]
  needs := [.required, .optionalIf (.and (.versions ⟨1, 0⟩ ⟨1, 7⟩) (.fact .isStandardFont))]
  prose := [0xffd98b44]

/-- Table 109. -/
def Type1Font.Widths : Entry where
  key := .name "Widths"
  kinds := [.array]
  needs := [.required, .optionalIf (.and (.versions ⟨1, 0⟩ ⟨1, 7⟩) (.fact .isStandardFont)), .prefersIndirect]
  refers := [.clause "9.2.4"]
  prose := [0x24932da6, 0xb4f1c341, 0x63edeb94, 0xa8d2ee86, 0x67f0ca47]

/-- Table 109. -/
def Type1Font.FontDescriptor : Entry where
  key := .name "FontDescriptor"
  kinds := [.dictionary]
  needs := [.required, .optionalIf (.and (.versions ⟨1, 0⟩ ⟨1, 7⟩) (.fact .isStandardFont))]
  refers := [.clause "9.8", .clause "9.6.2.2"]
  prose := [0xcefe2695, 0xd44c2f1a]

/-- Table 109. -/
def Type1Font.Encoding : Entry where
  key := .name "Encoding"
  kinds := [.name, .dictionary]
  needs := [.optional]
  refers := [.clause "9.6.5"]
  prose := [0x155aabd3, 0x3c472cdc]

/-- Table 109. -/
def Type1Font.ToUnicode : Entry where
  key := .name "ToUnicode"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "9.10.3"]
  prose := [0x94b39866]

/-- Table 109. -/
def Type1Font : Table where
  number := "109"
  clause := "9.6.2.1"
  entries := [Type1Font.Type, Type1Font.Subtype, Type1Font.Name, Type1Font.BaseFont, Type1Font.FirstChar, Type1Font.LastChar,
    Type1Font.Widths, Type1Font.FontDescriptor, Type1Font.Encoding, Type1Font.ToUnicode]

/-- Table 110. -/
def Type3Font.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Font") }]
  isClosed := true

/-- Table 110. -/
def Type3Font.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Type3") }]
  isClosed := true

/-- Table 110. -/
def Type3Font.Name : Entry where
  key := .name "Name"
  kinds := [.name]
  needs := [.requiredIf (.versions ⟨1, 0⟩ ⟨1, 0⟩), .optionalIf (.not (.versions ⟨1, 0⟩ ⟨1, 0⟩))]
  refers := [.table "109"]
  prose := [0x8f863597]

/-- Table 110. -/
def Type3Font.FontBBox : Entry where
  key := .name "FontBBox"
  kinds := [.rectangle]
  needs := [.required]
  refers := [.clause "7.9.5"]
  prose := [0x3850101b, 0x210b4463, 0x73cb29db, 0x1c5a01ab, 0x6b860af0]

/-- Table 110. -/
def Type3Font.FontMatrix : Entry where
  key := .name "FontMatrix"
  kinds := [.array]
  needs := [.required]
  items := some { kind := some .number, count := some 6 }
  refers := [.clause "9.2.4"]
  prose := [0x96bb9e9e]

/-- Table 110. -/
def Type3Font.CharProcs : Entry where
  key := .name "CharProcs"
  kinds := [.dictionary]
  needs := [.required]
  prose := [0xa118e945, 0x8f2d16ae, 0x3144b857]

/-- Table 110. -/
def Type3Font.Encoding : Entry where
  key := .name "Encoding"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "9.6.5"]
  prose := [0x9163b209]

/-- Table 110. -/
def Type3Font.FirstChar : Entry where
  key := .name "FirstChar"
  kinds := [.integer]
  needs := [.required]
  prose := [0x1bd461ad]

/-- Table 110. -/
def Type3Font.LastChar : Entry where
  key := .name "LastChar"
  kinds := [.integer]
  needs := [.required]
  prose := [0xffd98b44]

/-- Table 110. -/
def Type3Font.Widths : Entry where
  key := .name "Widths"
  kinds := [.array]
  needs := [.required, .prefersIndirect]
  prose := [0x24932da6, 0xe9b43919, 0x65d5b871, 0xff9a89fd, 0x872d5020]

/-- Table 110. -/
def Type3Font.FontDescriptor : Entry where
  key := .name "FontDescriptor"
  kinds := [.dictionary]
  needs := [.requiredIf (.fact .documentIsTagged)]
  refers := [.clause "9.8"]
  prose := [0x84486e42]

/-- Table 110. -/
def Type3Font.Resources : Entry where
  key := .name "Resources"
  kinds := [.dictionary]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "7.8.3"]
  prose := [0x1033599b]

/-- Table 110. -/
def Type3Font.ToUnicode : Entry where
  key := .name "ToUnicode"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.clause "9.10.3"]
  prose := [0x94b39866]

/-- Table 110. -/
def Type3Font : Table where
  number := "110"
  clause := "9.6.4"
  entries := [Type3Font.Type, Type3Font.Subtype, Type3Font.Name, Type3Font.FontBBox, Type3Font.FontMatrix, Type3Font.CharProcs,
    Type3Font.Encoding, Type3Font.FirstChar, Type3Font.LastChar, Type3Font.Widths, Type3Font.FontDescriptor, Type3Font.Resources,
    Type3Font.ToUnicode]

/-- Table 112. -/
def Encoding.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Encoding") }]
  isClosed := true

/-- Table 112. -/
def Encoding.BaseEncoding : Entry where
  key := .name "BaseEncoding"
  kinds := [.name]
  needs := [.optional]
  refers := [.clause "9.6.5"]
  prose := [0x9f489182, 0x2d5067cb, 0x32715230, 0x1e8a5cae]

/-- Table 112. -/
def Encoding.Differences : Entry where
  key := .name "Differences"
  kinds := [.array]
  needs := [.optional, .discouragedIf (.fact .isTrueTypeFont)]
  prose := [0xdfa61200, 0x88de077e]

/-- Table 112. -/
def Encoding : Table where
  number := "112"
  clause := "9.6.5.1"
  entries := [Encoding.Type, Encoding.BaseEncoding, Encoding.Differences]

/-- Table 114. -/
def CidSystemInfo.Registry : Entry where
  key := .name "Registry"
  kinds := [.asciiString]
  needs := [.required]
  prose := [0x635d52a4, 0x4c3b2e7c, 0x48583bb6]

/-- Table 114. -/
def CidSystemInfo.Ordering : Entry where
  key := .name "Ordering"
  kinds := [.asciiString]
  needs := [.required]
  prose := [0x066ad1e7]

/-- Table 114. -/
def CidSystemInfo.Supplement : Entry where
  key := .name "Supplement"
  kinds := [.integer]
  needs := [.required]
  prose := [0x3498701f, 0x1357e4f5, 0x37fe3482, 0x69ce2e0b, 0x05c28fb0]

/-- Table 114. -/
def CidSystemInfo : Table where
  number := "114"
  clause := "9.7.3"
  entries := [CidSystemInfo.Registry, CidSystemInfo.Ordering, CidSystemInfo.Supplement]

/-- Table 115. -/
def CidFont.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Font") }]
  isClosed := true

/-- Table 115. -/
def CidFont.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "CIDFontType0") }, { object := (.name "CIDFontType2") }]
  isClosed := true

/-- Table 115. -/
def CidFont.BaseFont : Entry where
  key := .name "BaseFont"
  kinds := [.name]
  needs := [.required]
  refers := [.clause "9.6.3", .clause "9.9.2"]
  prose := [0x38171d07, 0x7bada34e, 0xf7040224, 0x2318af14]

/-- Table 115. -/
def CidFont.CIDSystemInfo : Entry where
  key := .name "CIDSystemInfo"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.table "114"]
  prose := [0x721e5253, 0xfca76ec6]

/-- Table 115. -/
def CidFont.FontDescriptor : Entry where
  key := .name "FontDescriptor"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "9.8"]
  prose := [0xd6f2d324]

/-- Table 115. -/
def CidFont.DW : Entry where
  key := .name "DW"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 1000))
  refers := [.clause "9.7.4.3"]
  prose := [0x3cc5e73e]

/-- Table 115. -/
def CidFont.W : Entry where
  key := .name "W"
  kinds := [.array]
  needs := [.optional]
  default := some (.none)
  prose := [0x022f4fa2]

/-- Table 115. -/
def CidFont.DW2 : Entry where
  key := .name "DW2"
  kinds := [.array]
  needs := [.optional, .onlyIf (.fact .isForVerticalWriting)]
  items := some { kind := some .number, count := some 2 }
  default := some (.value (.array [(.integer 880), (.integer (-1000))]))
  refers := [.clause "9.7.4.3"]
  prose := [0xd9a41c67]

/-- Table 115. -/
def CidFont.W2 : Entry where
  key := .name "W2"
  kinds := [.array]
  needs := [.optional, .onlyIf (.fact .isForVerticalWriting)]
  default := some (.none)
  refers := [.clause "9.7.4.3"]
  prose := [0x1d63d90d]

/-- Table 115. -/
def CidFont.CIDToGIDMap : Entry where
  key := .name "CIDToGIDMap"
  kinds := [.stream, .name]
  needs := [.requiredIf (.fact .isEmbeddedCidFontType2)]
  prose := [0x987a84d2, 0x84984048, 0x33686a9c]

/-- Table 115. -/
def CidFont : Table where
  number := "115"
  clause := "9.7.4.1"
  entries := [CidFont.Type, CidFont.Subtype, CidFont.BaseFont, CidFont.CIDSystemInfo, CidFont.FontDescriptor, CidFont.DW, CidFont.W,
    CidFont.DW2, CidFont.W2, CidFont.CIDToGIDMap]

/-- Table 118. -/
def CMapStream.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "CMap") }]
  isClosed := true

/-- Table 118. -/
def CMapStream.CMapName : Entry where
  key := .name "CMapName"
  kinds := [.name]
  needs := [.required]
  prose := [0x64a9d2c2, 0x397e35c8]

/-- Table 118. -/
def CMapStream.CIDSystemInfo : Entry where
  key := .name "CIDSystemInfo"
  kinds := [.dictionary]
  needs := [.required]
  refers := [.clause "9.7.3"]
  prose := [0xa5a6f471, 0x57c86010, 0x5790bd39]

/-- Table 118. -/
def CMapStream.WMode : Entry where
  key := .name "WMode"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }]
  isClosed := true
  default := some (.value (.integer 0))
  prose := [0x241103f2, 0x0d0fa212, 0xa1b85beb]

/-- Table 118. -/
def CMapStream.UseCMap : Entry where
  key := .name "UseCMap"
  kinds := [.name, .stream]
  needs := [.optional]
  prose := [0x3e0becc3, 0x81515590]

/-- Table 118. -/
def CMapStream : Table where
  number := "118"
  clause := "9.7.5.3"
  entries := [CMapStream.Type, CMapStream.CMapName, CMapStream.CIDSystemInfo, CMapStream.WMode, CMapStream.UseCMap]

/-- Table 119. -/
def Type0Font.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Font") }]
  isClosed := true

/-- Table 119. -/
def Type0Font.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Type0") }]
  isClosed := true

/-- Table 119. -/
def Type0Font.BaseFont : Entry where
  key := .name "BaseFont"
  kinds := [.name]
  needs := [.required]
  prose := [0xb858ef0b, 0x31fc93fb, 0x830b4a3d]

/-- Table 119. -/
def Type0Font.Encoding : Entry where
  key := .name "Encoding"
  kinds := [.name, .stream]
  needs := [.required]
  refers := [.clause "9.7.4.2"]
  prose := [0x73079af9, 0xa7fd50f8]

/-- Table 119. -/
def Type0Font.DescendantFonts : Entry where
  key := .name "DescendantFonts"
  kinds := [.array]
  needs := [.required]
  items := some { count := some 1 }
  prose := [0x4af5b958]

/-- Table 119. -/
def Type0Font.ToUnicode : Entry where
  key := .name "ToUnicode"
  kinds := [.stream]
  needs := [.optional]
  refers := [.clause "9.10"]
  prose := [0xbdda0a0d]

/-- Table 119. -/
def Type0Font : Table where
  number := "119"
  clause := "9.7.6.1"
  entries := [Type0Font.Type, Type0Font.Subtype, Type0Font.BaseFont, Type0Font.Encoding, Type0Font.DescendantFonts, Type0Font.ToUnicode]

/-- Table 120. -/
def FontDescriptor.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "FontDescriptor") }]
  isClosed := true

/-- Table 120. -/
def FontDescriptor.FontName : Entry where
  key := .name "FontName"
  kinds := [.name]
  needs := [.requiredIf (.not (.fact .isType3Font))]
  prose := [0xf1ebe4af, 0x103e5174, 0xe96aed04]

/-- Table 120. -/
def FontDescriptor.FontFamily : Entry where
  key := .name "FontFamily"
  kinds := [.byteString]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0x3dfd6234]

/-- Table 120. -/
def FontDescriptor.FontStretch : Entry where
  key := .name "FontStretch"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 5⟩]
  values := [{ object := (.name "UltraCondensed") }, { object := (.name "ExtraCondensed") }, { object := (.name "Condensed") },
    { object := (.name "SemiCondensed") }, { object := (.name "Normal") }, { object := (.name "SemiExpanded") },
    { object := (.name "Expanded") }, { object := (.name "ExtraExpanded") }, { object := (.name "UltraExpanded") }]
  isClosed := true
  prose := [0x3107f6ac, 0xc7ec12fb]

/-- Table 120. -/
def FontDescriptor.FontWeight : Entry where
  key := .name "FontWeight"
  kinds := [.integer]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0xbf635bc5, 0xf1c218d0, 0x078fed27, 0xc7ec12fb]

/-- Table 120. -/
def FontDescriptor.Flags : Entry where
  key := .name "Flags"
  kinds := [.integer]
  needs := [.required]
  refers := [.clause "9.8.2"]
  prose := [0x5e13d50d]

/-- Table 120. -/
def FontDescriptor.FontBBox : Entry where
  key := .name "FontBBox"
  kinds := [.rectangle]
  needs := [.requiredIf (.not (.fact .isType3Font))]
  refers := [.clause "7.9.5"]
  prose := [0x18d797a4, 0xd3f9ffec]

/-- Table 120. -/
def FontDescriptor.ItalicAngle : Entry where
  key := .name "ItalicAngle"
  kinds := [.number]
  needs := [.required]
  prose := [0x6c5f490d, 0xa5c4960e]

/-- Table 120. -/
def FontDescriptor.Ascent : Entry where
  key := .name "Ascent"
  kinds := [.number]
  needs := [.requiredIf (.not (.fact .isType3Font))]
  prose := [0xeb82a03b, 0xf99fb0ac]

/-- Table 120. -/
def FontDescriptor.Descent : Entry where
  key := .name "Descent"
  kinds := [.number]
  needs := [.requiredIf (.not (.fact .isType3Font))]
  prose := [0x1eda3977, 0x8c17a1b3]

/-- Table 120. -/
def FontDescriptor.Leading : Entry where
  key := .name "Leading"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x68eb0629]

/-- Table 120. -/
def FontDescriptor.CapHeight : Entry where
  key := .name "CapHeight"
  kinds := [.number]
  needs := [.requiredIf (.and (.fact .hasLatinCharacters) (.not (.fact .isType3Font)))]
  prose := [0xcbd4209c]

/-- Table 120. -/
def FontDescriptor.XHeight : Entry where
  key := .name "XHeight"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x85358ed6]

/-- Table 120. -/
def FontDescriptor.StemV : Entry where
  key := .name "StemV"
  kinds := [.number]
  needs := [.requiredIf (.not (.fact .isType3Font))]
  prose := [0x43ceeb77, 0xe305bdf0, 0x813631b4]

/-- Table 120. -/
def FontDescriptor.StemH : Entry where
  key := .name "StemH"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0xd0a480be, 0xe305bdf0, 0x813631b4]

/-- Table 120. -/
def FontDescriptor.AvgWidth : Entry where
  key := .name "AvgWidth"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0xb34dae31]

/-- Table 120. -/
def FontDescriptor.MaxWidth : Entry where
  key := .name "MaxWidth"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0xab12c12d]

/-- Table 120. -/
def FontDescriptor.MissingWidth : Entry where
  key := .name "MissingWidth"
  kinds := [.number]
  needs := [.optional]
  default := some (.value (.integer 0))
  prose := [0x5d52f582, 0x355f148b]

/-- Table 120. -/
def FontDescriptor.FontFile : Entry where
  key := .name "FontFile"
  kinds := [.stream]
  needs := [.optional]
  refers := [.clause "9.9"]
  prose := [0x385b482b]

/-- Table 120. -/
def FontDescriptor.FontFile2 : Entry where
  key := .name "FontFile2"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 1⟩]
  refers := [.clause "9.9"]
  prose := [0x8dac4410]

/-- Table 120. -/
def FontDescriptor.FontFile3 : Entry where
  key := .name "FontFile3"
  kinds := [.stream]
  needs := [.optional, .since ⟨1, 2⟩]
  refers := [.table "124"]
  prose := [0xab25ef7b]

/-- Table 120. -/
def FontDescriptor.CharSet : Entry where
  key := .name "CharSet"
  kinds := [.asciiString, .byteString]
  needs := [.optional, .onlyIf (.fact .isType1Font), .since ⟨1, 1⟩, .deprecated ⟨2, 0⟩]
  refers := [.clause "9.9.2"]
  prose := [0x503c6aef, 0x29974fe5, 0x10b14b08, 0xd735a13a, 0x09f832dd]

/-- Table 120. -/
def FontDescriptor : Table where
  number := "120"
  clause := "9.8.1"
  entries := [FontDescriptor.Type, FontDescriptor.FontName, FontDescriptor.FontFamily, FontDescriptor.FontStretch,
    FontDescriptor.FontWeight, FontDescriptor.Flags, FontDescriptor.FontBBox, FontDescriptor.ItalicAngle, FontDescriptor.Ascent,
    FontDescriptor.Descent, FontDescriptor.Leading, FontDescriptor.CapHeight, FontDescriptor.XHeight, FontDescriptor.StemV,
    FontDescriptor.StemH, FontDescriptor.AvgWidth, FontDescriptor.MaxWidth, FontDescriptor.MissingWidth, FontDescriptor.FontFile,
    FontDescriptor.FontFile2, FontDescriptor.FontFile3, FontDescriptor.CharSet]

/-- Table 122. -/
def CidFontDescriptor.Style : Entry where
  key := .name "Style"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "9.8.3.2"]
  prose := [0x6366dbfd]

/-- Table 122. -/
def CidFontDescriptor.Lang : Entry where
  key := .name "Lang"
  kinds := [.name]
  needs := [.optional, .since ⟨1, 5⟩]
  prose := [0xb03cc999, 0x77e444f8, 0x9d9d5190]

/-- Table 122. -/
def CidFontDescriptor.FD : Entry where
  key := .name "FD"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "9.8.3.3"]
  prose := [0x1b5478d8, 0xed84ae10]

/-- Table 122. -/
def CidFontDescriptor.CIDSet : Entry where
  key := .name "CIDSet"
  kinds := [.stream]
  needs := [.optional, .deprecated ⟨2, 0⟩]
  refers := [.clause "9.9.2"]
  prose := [0x3c4ce4c4, 0xa8fe4d25, 0xd27af2de, 0xcd0a82dc, 0x18913880, 0x81a37039, 0xe80a50ac]

/-- Table 122. -/
def CidFontDescriptor : Table where
  number := "122"
  clause := "9.8.3.1"
  entries := [CidFontDescriptor.Style, CidFontDescriptor.Lang, CidFontDescriptor.FD, CidFontDescriptor.CIDSet]

/-- Table 125. -/
def FontFile.Length1 : Entry where
  key := .name "Length1"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isType1OrTrueTypeProgram)]
  prose := [0x9ea2b411]

/-- Table 125. -/
def FontFile.Length2 : Entry where
  key := .name "Length2"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isType1Program)]
  prose := [0x392f03dd]

/-- Table 125. -/
def FontFile.Length3 : Entry where
  key := .name "Length3"
  kinds := [.integer]
  needs := [.requiredIf (.fact .isType1Program)]
  prose := [0x0a9db65f, 0x04c53ee5]

/-- Table 125. -/
def FontFile.Subtype : Entry where
  key := .name "Subtype"
  kinds := [.name]
  needs := [.requiredIf (.fact .isFontFile3), .since ⟨1, 2⟩]
  values := [{ object := (.name "Type1C") }, { object := (.name "CIDFontType0C") }, { object := (.name "OpenType") }]
  isClosed := true
  prose := [0x2362fe4f]

/-- Table 125. -/
def FontFile : Table where
  number := "125"
  clause := "9.9.1"
  entries := [FontFile.Length1, FontFile.Length2, FontFile.Length3, FontFile.Subtype]

/-- Table 125a. -/
def ToUnicodeCMap.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "CMap") }]
  isClosed := true

/-- Table 125a. -/
def ToUnicodeCMap.CMapName : Entry where
  key := .name "CMapName"
  kinds := [.name]
  needs := [.optional]
  prose := [0x64a9d2c2, 0xdb7fe296]

/-- Table 125a. -/
def ToUnicodeCMap.CIDSystemInfo : Entry where
  key := .name "CIDSystemInfo"
  kinds := [.dictionary]
  needs := [.optional]
  refers := [.clause "9.7.3"]
  prose := [0xa5a6f471, 0x21b075c3, 0x5790bd39]

/-- Table 125a. -/
def ToUnicodeCMap.WMode : Entry where
  key := .name "WMode"
  kinds := [.integer]
  needs := [.optional]
  values := [{ object := (.integer 0) }, { object := (.integer 1) }]
  isClosed := true
  default := some (.value (.integer 0))
  prose := [0x241103f2, 0x0d0fa212, 0xa1b85beb]

/-- Table 125a. -/
def ToUnicodeCMap.UseCMap : Entry where
  key := .name "UseCMap"
  kinds := [.name, .stream]
  needs := [.optional]
  prose := [0x3e0becc3, 0x81515590]

/-- Table 125a. -/
def ToUnicodeCMap : Table where
  number := "125a"
  clause := "9.10.3"
  entries := [ToUnicodeCMap.Type, ToUnicodeCMap.CMapName, ToUnicodeCMap.CIDSystemInfo, ToUnicodeCMap.WMode, ToUnicodeCMap.UseCMap]

end Pdf.Gen

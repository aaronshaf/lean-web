import Pdf.Data

namespace Pdf.Gen

/-- Table 1. -/
def whiteSpaceCharacters : List Sign := [
  { code := 0, name := some 0xea77f400, alias := some 0x6fb459c5 },
  { code := 9, name := some 0xd7ee110f, alias := some 0x498d1219 },
  { code := 10, name := some 0x82068fb9, alias := some 0x257eea19 },
  { code := 12, name := some 0x675c17d5, alias := some 0xf346e019 },
  { code := 13, name := some 0x78125c1b, alias := some 0x0b3ec119 },
  { code := 32, name := some 0x6f643152, alias := some 0x97fcfd19 }]

/-- Table 2. -/
def delimiterCharacters : List Sign := [
  { glyph := some "(", code := 40, name := some 0xd541f09a },
  { glyph := some ")", code := 41, name := some 0xa4b75041 },
  { glyph := some "<", code := 60, name := some 0x32413af1 },
  { glyph := some ">", code := 62, name := some 0x267ebfcf },
  { glyph := some "[", code := 91, name := some 0x7fffa1ab },
  { glyph := some "]", code := 93, name := some 0x0bd1d37b },
  { glyph := some "{", code := 123, name := some 0x2d49d2a5, prose := [0xb5965fa2] },
  { glyph := some "}", code := 125, name := some 0xd4e56cbb, prose := [0xb5965fa2] },
  { glyph := some "/", code := 47, name := some 0x7200ee39 },
  { glyph := some "%", code := 37, name := some 0xf754ff7f }]

/-- Table 3. -/
def escapeSequences : List EscapeSequence := [
  { sequence := "\\n", name := some 0x82068fb9, code := some 10, alias := some 0x257eea19 },
  { sequence := "\\r", name := some 0x78125c1b, code := some 13, alias := some 0x0b3ec119 },
  { sequence := "\\t", name := some 0xd7ee110f, code := some 9, alias := some 0x498d1219 },
  { sequence := "\\b", name := some 0x6fc8e3c5, code := some 8, alias := some 0x1611ee19 },
  { sequence := "\\f", name := some 0x675c17d5, code := some 12, alias := some 0xf346e019 },
  { sequence := "\\(", name := some 0xd541f09a, code := some 40 },
  { sequence := "\\)", name := some 0xa4b75041, code := some 41 },
  { sequence := "\\\\", name := some 0xcef094f9, code := some 92, alias := some 0x10f1f948 },
  { sequence := "\\ddd", prose := [0x0ee99c18] }]

/-- Table 6. -/
def standardFilters : List Filter := [
  { name := "ASCIIHexDecode", hasParameters := false, prose := [0x9b20da0b] },
  { name := "ASCII85Decode", hasParameters := false, prose := [0x8ef4e6e2] },
  { name := "LZWDecode", hasParameters := true, prose := [0xef6684e5] },
  { name := "FlateDecode", hasParameters := true, needs := [.since ⟨1, 2⟩], prose := [0x543b4772] },
  { name := "RunLengthDecode", hasParameters := false, prose := [0x4a89ed43] },
  { name := "CCITTFaxDecode", hasParameters := true, prose := [0xb923357a] },
  { name := "JBIG2Decode", hasParameters := true, needs := [.since ⟨1, 4⟩], prose := [0xadab2a9f] },
  { name := "DCTDecode", hasParameters := true, prose := [0xae85be98] },
  { name := "JPXDecode", hasParameters := false, needs := [.since ⟨1, 5⟩], prose := [0xe326e2a8] },
  { name := "Crypt", hasParameters := true, needs := [.since ⟨1, 5⟩], prose := [0x57cfec74] }]

/-- Table 9. -/
def pngPredictors : List Named := [
  { name := "None", prose := [0x68558d7b] },
  { name := "Sub", prose := [0x361f5dd8] },
  { name := "Up", prose := [0x75190b27] },
  { name := "Average", prose := [0xf0896b75] },
  { name := "Paeth", prose := [0xa72a16b0] }]

/-- Table 10. -/
def predictorValues : List Numbered := [
  { number := 1, prose := [0xa0c6cd7b] },
  { number := 2, prose := [0x2762f834] },
  { number := 10, prose := [0x2b628992] },
  { number := 11, prose := [0xba438902] },
  { number := 12, prose := [0xe640c616] },
  { number := 13, prose := [0xbd202d29] },
  { number := 14, prose := [0x4f830486] },
  { number := 15, prose := [0x33ba6153] }]

/-- Table 18. -/
def crossReferenceFields : List StreamField := [
  { kind := 0, number := 1, prose := [0xfe95d6e6, 0x1505e253, 0x532e8130] },
  { kind := 0, number := 2, prose := [0x9ef44e91] },
  { kind := 0, number := 3, prose := [0x0d75c8bb, 0x532e8130] },
  { kind := 1, number := 1, prose := [0x8a09cadf, 0x7530c866] },
  { kind := 1, number := 2, prose := [0xee93bc7c] },
  { kind := 1, number := 3, prose := [0x96cb3983, 0x532e8130] },
  { kind := 2, number := 1, prose := [0xe9e656d7, 0xa8f7d3a7] },
  { kind := 2, number := 2, prose := [0xdfa3a1fd, 0x238877f2] },
  { kind := 2, number := 3, prose := [0x8e3ddbfc] }]

/-- Table 22. -/
def standardPermissions : List Flag := [
  { bits := (1, 2), prose := [0xf9cf1990, 0x335dd4fa] },
  { bits := (3, 3), prose := [0xb2b8f5b9, 0x94420e73] },
  { bits := (4, 4), prose := [0x8296fe4a] },
  { bits := (5, 5), prose := [0xe26e3d17, 0xd737adbf] },
  { bits := (6, 6), prose := [0x6e16ed8f] },
  { bits := (7, 8), prose := [0xf9cf1990, 0x39fe8dce] },
  { bits := (9, 9), prose := [0x9e05af80] },
  { bits := (10, 10), prose := [0xee21cd60, 0x6337b51c, 0x01aad503] },
  { bits := (11, 11), prose := [0x23dc1ea2] },
  { bits := (12, 12), prose := [0x4e708e61, 0xd744d308] },
  { bits := (13, 32), prose := [0x16c34232, 0x39fe8dce] }]

/-- Table 24. -/
def publicKeyPermissions : List Flag := [
  { bits := (2, 2), prose := [0x908184fe] },
  { bits := (3, 3), prose := [0xd47bda8e] },
  { bits := (4, 4), prose := [0x8296fe4a] },
  { bits := (5, 5), prose := [0xe26e3d17, 0xa6d40f19] },
  { bits := (6, 6), prose := [0x6e16ed8f] },
  { bits := (9, 9), prose := [0x153948df] },
  { bits := (10, 10), prose := [0xee21cd60, 0x6337b51c, 0x77dd077c] },
  { bits := (11, 11), prose := [0x0dc8c957] },
  { bits := (12, 12), prose := [0xd57b73dd, 0xd744d308] },
  { bits := (13, 32), prose := [0xf9cf1990, 0x39fe8dce] }]

/-- Table 26. -/
def standardCryptFilters : List Named := [
  { name := "Identity", prose := [0x411520a1] }]

/-- Table 35. -/
def dataTypes : List Worded := [
  { words := 0x4ca39baa, refers := [.clause "7.3.4", .clause "7.9.2"], prose := [0x286a5d46] },
  { words := 0x104d379b, refers := [.clause "7.3.6"], prose := [0x41ba9e5d] },
  { words := 0xfe87b95b, refers := [.clause "7.3.2"], prose := [0xe15eb45c] },
  { words := 0xf557bcff, refers := [.clause "7.3.4", .clause "7.9.2", .clause "7.9.2.4"], prose := [0xce5e9149] },
  { words := 0x3d6e6b57, refers := [.clause "7.3.4", .clause "7.9.2", .clause "7.9.4"], prose := [0x27ba0aed] },
  { words := 0x259f6f62, refers := [.clause "7.3.7"], prose := [0x8417afa8] },
  { words := 0x4e227a49, refers := [.clause "7.11"], prose := [0x19b83e1a] },
  { words := 0x644a0b21, refers := [.clause "7.10"], prose := [0xf3833d5f] },
  { words := 0x7e29ff81, refers := [.clause "7.3.3"], prose := [0xc9c2bbe2] },
  { words := 0xafb6d9ff, refers := [.clause "7.3.5"], prose := [0x45ac6838] },
  { words := 0x3515dc4a, refers := [.clause "7.9.6"], prose := [0xa62e639c] },
  { words := 0x2ab80c9a, refers := [.clause "7.3.9"], prose := [0xf5239d3f] },
  { words := 0xcb4c4edc, refers := [.clause "7.3.3"], prose := [0x2ca0a9db] },
  { words := 0xc27cbb67, refers := [.clause "7.9.7"], prose := [0x94da31ff] },
  { words := 0x12dbaa50, refers := [.clause "7.9.2", .clause "7.9.2.3"], prose := [0x311ff078] },
  { words := 0xa0b2ff6f, refers := [.clause "7.9.5"], prose := [0xc849de37] },
  { words := 0x81f4d793, refers := [.clause "7.3.8"], prose := [0x21d6c456] },
  { words := 0x80eb88b1, refers := [.clause "7.3.4", .clause "7.9.2"], prose := [0x5ae70430] },
  { words := 0x0fd41f0f, refers := [.clause "7.9.2", .clause "7.9.2.2"], prose := [0x145cd1e5] },
  { words := 0x45779833, refers := [.clause "7.9.3"], prose := [0x6066342a] }]

/-- Table F.2. -/
def hintTables : List Named := [
  { name := "S", needs := [.required], refers := [.clause "F.4.3"], prose := [0x78a15f77] },
  { name := "T", refers := [.clause "F.4.4"], prose := [0xab857fef] },
  { name := "O", refers := [.clause "F.4.5"], prose := [0x2eed4884] },
  { name := "A", refers := [.clause "F.4.5"], prose := [0x937eaf0d] },
  { name := "E", refers := [.clause "F.4.5"], prose := [0x02b29c8c] },
  { name := "V", refers := [.clause "F.4.6"], prose := [0xb75b73ad] },
  { name := "I", refers := [.clause "F.4.5"], prose := [0x9244863f] },
  { name := "C", needs := [.since ⟨1, 3⟩], refers := [.clause "F.4.6"], prose := [0x37023009, 0x45b11b80] },
  { name := "L", needs := [.since ⟨1, 3⟩], refers := [.clause "F.4.5"], prose := [0xceab1a89] },
  { name := "R", needs := [.since ⟨1, 5⟩], refers := [.clause "F.4.6"], prose := [0x82cd1f17, 0x0b5e3599] },
  { name := "B", needs := [.since ⟨1, 5⟩], refers := [.clause "F.4.7"], prose := [0x74ffe98e, 0x58ab932b] }]

/-- Table F.3. -/
def pageOffsetHeader : List HintItem := [
  { number := 1, size := .bits 32, prose := [0x5b43f16b] },
  { number := 2, size := .bits 32, prose := [0x963e5370] },
  { number := 3, size := .bits 16, prose := [0xff996d92] },
  { number := 4, size := .bits 32, prose := [0xd89debb3, 0x83afbd40] },
  { number := 5, size := .bits 16, prose := [0x80cc25c6] },
  { number := 6, size := .bits 32, prose := [0x2a5d273d] },
  { number := 7, size := .bits 16, prose := [0xb9b99f76] },
  { number := 8, size := .bits 32, prose := [0xf2ee5384] },
  { number := 9, size := .bits 16, prose := [0x411aff8a] },
  { number := 10, size := .bits 16, prose := [0x190b5c54] },
  { number := 11, size := .bits 16, refers := [.table "F.4"], prose := [0x65f06e28] },
  { number := 12, size := .bits 16, refers := [.table "F.4"], prose := [0xe48c18f8, 0x2e45a764, 0xde96a371, 0xedcbf3aa] },
  { number := 13, size := .bits 16, prose := [0xd6fea0e9] }]

/-- Table F.4. -/
def pageOffsetEntry : List HintItem := [
  { number := 1, size := .item "F.3" 3, refers := [.table "F.3"], prose := [0xc197cc71, 0x02a7fbb3, 0xba7664b7, 0xea4e3e3d] },
  { number := 2,
    size := .item "F.3" 5,
    refers := [.table "F.3", .clause "F.3.4"],
    prose := [0x5f10a8e3, 0x20f0bf2f, 0xddc2524a, 0x13386d89] },
  { number := 3, size := .item "F.3" 10, prose := [0x0f368bd1, 0x7a45fc55] },
  { number := 4, size := .item "F.3" 11, refers := [.clause "F.4.3"], prose := [0x650d045a, 0x10e4193d, 0x3dbed93e, 0x601b44bf] },
  { number := 5, size := .item "F.3" 12, refers := [.table "F.3"], prose := [0x658c85b7, 0x313973de, 0x1f6af7fd] },
  { number := 6, size := .item "F.3" 7, refers := [.table "F.3"], prose := [0x1df0bfd6] },
  { number := 7, size := .item "F.3" 9, refers := [.table "F.3"], prose := [0x6096817a, 0xdd46db16] }]

/-- Table F.5. -/
def sharedObjectHeader : List HintItem := [
  { number := 1, size := .bits 32, prose := [0xf1ec1af6] },
  { number := 2, size := .bits 32, prose := [0x75177707] },
  { number := 3, size := .bits 32, prose := [0x394e987e] },
  { number := 4, size := .bits 32, prose := [0xed2405b3] },
  { number := 5, size := .bits 16, prose := [0x3495b6e5] },
  { number := 6, size := .bits 32, prose := [0x54ae8da1] },
  { number := 7, size := .bits 16, prose := [0x1aed0ee5] }]

/-- Table F.6. -/
def sharedObjectEntry : List HintItem := [
  { number := 1,
    size := .item "F.5" 7,
    refers := [.table "F.5", .table "F.3"],
    prose := [0x1779d506, 0x72ad214d, 0xb52d0239, 0xc3df10e9] },
  { number := 2, size := .bits 1, prose := [0xff417361] },
  { number := 3, size := .bits 128, prose := [0x946e8c3c] },
  { number := 4, size := .item "F.5" 5, refers := [.table "F.5"], prose := [0x29f7d56b, 0x6ca1feda, 0x2e15f464, 0xb1f870c4] }]

/-- Table F.7. -/
def thumbnailHeader : List HintItem := [
  { number := 1, size := .bits 32, prose := [0x9b375161] },
  { number := 2, size := .bits 32, prose := [0x312d4512] },
  { number := 3, size := .bits 32, prose := [0xe69c2a04] },
  { number := 4, size := .bits 16, prose := [0xc72be96e] },
  { number := 5, size := .bits 32, prose := [0x26d889e6] },
  { number := 6, size := .bits 16, prose := [0x0b954638] },
  { number := 7, size := .bits 32, prose := [0x46f9ef08] },
  { number := 8, size := .bits 16, prose := [0x1fae44ce] },
  { number := 9, size := .bits 32, prose := [0xcb15acf1, 0x0781fc95, 0x0d386f55] },
  { number := 10, size := .bits 32, prose := [0x8d2da510] },
  { number := 11, size := .bits 32, prose := [0x9c88d553] },
  { number := 12, size := .bits 32, prose := [0x4370e4ac] }]

/-- Table F.8. -/
def thumbnailEntry : List HintItem := [
  { number := 1, size := .item "F.7" 4, needs := [.optional], prose := [0x2347c777, 0xa1ed893a] },
  { number := 2, size := .item "F.7" 8, refers := [.table "F.7"], prose := [0x5fdcf3ae] },
  { number := 3, size := .item "F.7" 6, refers := [.table "F.7"], prose := [0x57ac1b75] }]

/-- Table F.9. -/
def genericHints : List HintItem := [
  { number := 1, size := .bits 32, prose := [0xc7cdce5f] },
  { number := 2, size := .bits 32, prose := [0x1bb1bb61] },
  { number := 3, size := .bits 32, prose := [0x0a465abc] },
  { number := 4, size := .bits 32, prose := [0x9f853618] }]

/-- Table F.10. -/
def extendedGenericHints : List HintItem := [
  { number := 1, size := .bits 32, prose := [0xc7cdce5f] },
  { number := 2, size := .bits 32, prose := [0x1bb1bb61] },
  { number := 3, size := .bits 32, prose := [0x0a465abc] },
  { number := 4, size := .bits 32, prose := [0x9f853618] },
  { number := 5, size := .bits 32, prose := [0xec58029c] },
  { number := 6, size := .bits 16, prose := [0x3f211958] },
  { isRepeated := true, number := 7, size := .item "F.3" 11, refers := [.clause "F.4.3"], prose := [0x94c7afc2] }]

/-- Table F.11. -/
def embeddedFileHeader : List HintItem := [
  { number := 1, size := .bits 32, prose := [0x4a7c5786] },
  { number := 2, size := .bits 32, prose := [0xff37c1ce] },
  { number := 3, size := .bits 32, prose := [0x640856de] },
  { number := 4, size := .bits 16, prose := [0xfe2ce4bb] },
  { number := 5, size := .bits 16, prose := [0xc38909ef] },
  { number := 6, size := .bits 16, prose := [0x0db312fe] },
  { number := 7, size := .bits 16, prose := [0xf46738de] }]

/-- Table F.12. -/
def embeddedFileEntry : List HintItem := [
  { number := 1, size := .item "F.11" 4, prose := [0xda8f8170] },
  { number := 2, size := .item "F.11" 5, prose := [0xd94377c4, 0x06f84769, 0x5ef5cafa] },
  { number := 3, size := .item "F.11" 6, prose := [0x360385b0, 0x3b1465c9, 0xbd7264a1] },
  { number := 4, size := .item "F.11" 7, prose := [0x2b7bae49] },
  { number := 5, size := .item "F.3" 11, refers := [.clause "F.4.3"], prose := [0x6bba9d31, 0xec57da33] }]

/-- Table C.1. -/
def architecturalLimits : List Worded := [
  { words := 0x3f3c9739, prose := [0x344aeea0] },
  { words := 0x12443d13, prose := [0xff8d2193] },
  { words := 0x99d0acf6, refers := [.clause "7.3.6"], prose := [0x9b4df427] },
  { words := 0xc38e8f7f, refers := [.clause "7.3.7"], prose := [0xf98edaf6] },
  { words := 0x90025524, refers := [.clause "8.6.6.5"], prose := [0x59f65273] },
  { words := 0x03d93a9b, prose := [0x92b7dca4] },
  { words := 0x2cdb546b, prose := [0xe3d136f4] },
  { words := 0x2254d88d, prose := [0xeacac7ce, 0xd7cf30f6, 0x7b8b76c0] },
  { words := 0x0e95ef9c, prose := [0x3afd1433] }]

end Pdf.Gen

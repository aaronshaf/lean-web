import Pdf.Data

namespace Pdf.Gen

/-- Table 51. -/
def deviceIndependentParameters : List Parameter := [
  { words := 0x5a806e9c, kinds := [.array], refers := [.clause "8.3"], prose := [0x37821c13, 0x66e14c26, 0xe4070799] },
  { words := 0xc84a4e20, kinds := [.undefined], refers := [.clause "8.5.4"], prose := [0x9ce2200f, 0x9cb37a08] },
  { words := 0xe0a621be, kinds := [.name, .array], refers := [.clause "8.6"], prose := [0xe58f614d, 0xa0a18b02, 0xd878611f] },
  { words := 0x42fdfc87, kinds := [.any], refers := [.clause "8.6"], prose := [0xeb140832, 0x6a072ffa, 0xc6ed6517, 0x6bacffb7] },
  { words := 0x50aa3abe, kinds := [.any], refers := [.clause "9.3"], prose := [0x67e29424, 0x7bedc818, 0x045861d1] },
  { words := 0x530ec911, kinds := [.number], refers := [.clause "8.4.3.2"], prose := [0x958f566d, 0x6830797d] },
  { words := 0x112b1914, kinds := [.integer], refers := [.clause "8.4.3.3"], prose := [0xe046c202, 0xbad32fbb] },
  { words := 0x0676edda, kinds := [.integer], refers := [.clause "8.4.3.4"], prose := [0x92763ad9, 0xc5a2d866] },
  { words := 0x2a53d018, kinds := [.number], refers := [.clause "8.4.3.5"], prose := [0x9ac7d415, 0x690f9f37, 0x01f057c9, 0x83296ada] },
  { words := 0x5e96bc3c, kinds := [.array, .number], refers := [.clause "8.4.3.6"], prose := [0x82484519, 0x58dac185] },
  { words := 0x4c2c0c2d, kinds := [.name], refers := [.clause "8.6.5.8"], prose := [0x70c5bc21, 0x5d78f07a] },
  { words := 0x263a74f5, kinds := [.boolean], needs := [.since ⟨1, 2⟩], refers := [.clause "10.7.5"], prose := [0x8d221c0d, 0x944566e5] },
  { words := 0x5703f326,
    kinds := [.name, .array],
    needs := [.since ⟨1, 4⟩, .kindDeprecated .array ⟨2, 0⟩],
    refers := [.clause "11.3.5", .clause "11.6.6", .table "134", .table "135"],
    prose := [0x26f10491, 0x3bd7cfd0, 0xa2c47377, 0x00e89ab2, 0xd1cad8d1, 0xb3f07489] },
  { words := 0x066ef8ce,
    kinds := [.dictionary, .name],
    needs := [.since ⟨1, 4⟩],
    refers := [.clause "11.6.5.1", .clause "11.3.7.2", .clause "11.6.4.3", .clause "11.6.6"],
    prose := [0x8df63311, 0xa2c47377, 0xadf378e3] },
  { words := 0x63a3d611,
    kinds := [.number],
    needs := [.since ⟨1, 4⟩],
    refers := [.clause "11.3.7.2", .clause "11.6.4.4", .clause "11.6.6"],
    prose := [0x8f3f632b, 0x02968013, 0xa2c47377, 0x6830797d] },
  { words := 0x395a4bae,
    kinds := [.boolean],
    needs := [.since ⟨1, 4⟩],
    refers := [.clause "8.9.5"],
    prose := [0xc79b77d1, 0x0c686cdf, 0x944566e5] },
  { words := 0x20d83a76, kinds := [.name], needs := [.since ⟨2, 0⟩], refers := [.clause "8.6.5.9"], prose := [0xce7487a8, 0x981e1138] }]

/-- Table 52. -/
def deviceDependentParameters : List Parameter := [
  { words := 0x6d7d90d2,
    kinds := [.boolean],
    needs := [.since ⟨1, 2⟩],
    refers := [.clause "8.6.7"],
    prose := [0x375ed481, 0xb1f2e7a0, 0x944566e5] },
  { words := 0x356893b7, kinds := [.number], needs := [.since ⟨1, 3⟩], refers := [.clause "8.6.7"], prose := [0x84b4e2d1, 0x8f4ef6db] },
  { words := 0x8341593e,
    kinds := [.function, .name],
    needs := [.since ⟨1, 2⟩],
    refers := [.clause "10.4.2.4"],
    prose := [0xd457c170, 0xc782ba58] },
  { words := 0x9620ae90,
    kinds := [.function, .name],
    needs := [.since ⟨1, 2⟩],
    refers := [.clause "10.4.2.4"],
    prose := [0x14c91e4e, 0xc782ba58] },
  { words := 0x69ddd84d,
    kinds := [.function, .name, .array],
    needs := [.since ⟨1, 2⟩, .deprecated ⟨2, 0⟩],
    refers := [.clause "10.5"],
    prose := [0xff7d0a71, 0xc782ba58] },
  { words := 0x1fc2594e,
    kinds := [.dictionary, .stream, .name],
    needs := [.since ⟨1, 2⟩],
    refers := [.clause "10.6"],
    prose := [0x0a27d833, 0xc782ba58] },
  { words := 0xac132940, kinds := [.array], needs := [.since ⟨2, 0⟩], prose := [0xb728f166, 0xc782ba58] },
  { words := 0xbf8585f8, kinds := [.number], refers := [.clause "10.7.2"], prose := [0xa061803a, 0x35e58737, 0x6830797d] },
  { words := 0x01c9958e,
    kinds := [.number],
    needs := [.since ⟨1, 3⟩],
    refers := [.clause "10.7.3"],
    prose := [0x427863e9, 0x5b0f4bca, 0xc782ba58] }]

/-- Table 53. -/
def lineCapStyles : List Numbered := [
  { number := 0, prose := [0x6f09741b, 0x583e88cc, 0x2b4d527c] },
  { number := 1, prose := [0xf0253ebe, 0x7b6197be] },
  { number := 2, prose := [0x51ce3983, 0x071e28d7] }]

/-- Table 54. -/
def lineJoinStyles : List Numbered := [
  { number := 0, refers := [.clause "8.4.3.5"], prose := [0xd6ce2365, 0xd1894368, 0x62377ce1] },
  { number := 1, prose := [0x7b4fbdb1, 0x0692861e, 0x74069979] },
  { number := 2, refers := [.clause "8.4.3.3"], prose := [0x67264936, 0xf37826cd] }]

/-- Table 61. -/
def colorSpaces : List ColorSpaceFamily := [
  { name := "DeviceGray", family := 0xcfe3f024, needs := [.since ⟨1, 1⟩] },
  { name := "DeviceRGB", family := 0xcfe3f024, needs := [.since ⟨1, 1⟩] },
  { name := "DeviceCMYK", family := 0xcfe3f024, needs := [.since ⟨1, 1⟩] },
  { name := "CalGray", family := 0xceed3bd5, needs := [.since ⟨1, 1⟩] },
  { name := "CalRGB", family := 0xceed3bd5, needs := [.since ⟨1, 1⟩] },
  { name := "Lab", family := 0xceed3bd5, needs := [.since ⟨1, 1⟩] },
  { name := "ICCBased", family := 0xceed3bd5, needs := [.since ⟨1, 3⟩] },
  { name := "Indexed", family := 0x4073f757, needs := [.since ⟨1, 1⟩] },
  { name := "Pattern", family := 0x4073f757, needs := [.since ⟨1, 2⟩] },
  { name := "Separation", family := 0x4073f757, needs := [.since ⟨1, 2⟩] },
  { name := "DeviceN", family := 0x4073f757, needs := [.since ⟨1, 3⟩] }]

/-- Table 66. -/
def iccVersions : List Numbered := [
  { number := 2, prose := [0x62bc877e] },
  { number := 4, prose := [0xc0ffe4b0] }]

/-- Table 67. -/
def iccFields : List IccField := [
  { name := "deviceClass", values := [(0x6f0567d3, "scnr"), (0x40fa6348, "mntr"), (0x81f9e822, "prtr"), (0x419ab5fa, "spac")] },
  { name := "colorSpace", values := [(0x6e3d73ba, "GRAY"), (0x6972c23b, "RGB "), (0x61bb8fd7, "CMYK"), (0x03dab50b, "Lab ")] }]

/-- Table 68. -/
def iccRanges : List Ranges := [
  { name := "Gray", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "RGB", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "CMYK", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "L*a*b*", prose := [0x89f738cc] }]

/-- Table 69. -/
def renderingIntents : List Named := [
  { name := "AbsoluteColorimetric", prose := [0x4c651dac, 0xc8a3e78b, 0xe19b8fb9] },
  { name := "RelativeColorimetric", prose := [0x4c044caf, 0xab47853e, 0xa5bbd202] },
  { name := "Saturation", prose := [0xcfeca4d9, 0xbab6ccf1] },
  { name := "Perceptual", prose := [0x6bef14e3, 0x603e5f35] }]

/-- Table 85. -/
def tensorPatchData : List PatchData := [
  { flag := 0,
    data := ["x00", "y00", "x01", "y01", "x02", "y02", "x03", "y03", "x13", "y13", "x23", "y23", "x33", "y33", "x32", "y32", "x31", "y31",
      "x30", "y30", "x20", "y20", "x10", "y10", "x11", "y11", "x12", "y12", "x22", "y22", "x21", "y21", "c00", "c03", "c33", "c30"],
    prose := [0xa733f19d] },
  { flag := 1,
    data := ["x13", "y13", "x23", "y23", "x33", "y33", "x32", "y32", "x31", "y31", "x30", "y30", "x20", "y20", "x10", "y10", "x11", "y11",
      "x12", "y12", "x22", "y22", "x21", "y21", "c33", "c30"],
    prose := [0x71a51708, 0xfee9db16, 0x34dc4c85, 0x339eba53] },
  { flag := 2,
    data := ["x13", "y13", "x23", "y23", "x33", "y33", "x32", "y32", "x31", "y31", "x30", "y30", "x20", "y20", "x10", "y10", "x11", "y11",
      "x12", "y12", "x22", "y22", "x21", "y21", "c33", "c30"],
    prose := [0x71a51708, 0x2521602f, 0x2b3ac84e, 0xc52caee4] },
  { flag := 3,
    data := ["x13", "y13", "x23", "y23", "x33", "y33", "x32", "y32", "x31", "y31", "x30", "y30", "x20", "y20", "x10", "y10", "x11", "y11",
      "x12", "y12", "x22", "y22", "x21", "y21", "c33", "c30"],
    prose := [0x71a51708, 0x4c168e7e, 0x3c20895b] }]

/-- Table 88. -/
def defaultDecodeArrays : List Ranges := [
  { name := "DeviceGray", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "DeviceRGB", array := some (.array [(.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0)]) },
  { name := "DeviceCMYK",
    array := some (.array [(.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0)]) },
  { name := "CalGray", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "CalRGB", array := some (.array [(.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0), (.real 0.0), (.real 1.0)]) },
  { name := "Lab", prose := [0x05000d4f] },
  { name := "ICCBased", prose := [0x23e70b26] },
  { name := "Indexed", prose := [0x7e9b465b] },
  { name := "Pattern", prose := [0xc5eabef0] },
  { name := "Separation", array := some (.array [(.real 0.0), (.real 1.0)]) },
  { name := "DeviceN", prose := [0xa2f523ae] }]

/-- Table 91. -/
def inlineImageKeys : List Abbreviation := [
  { name := "BitsPerComponent", short := some "BPC" },
  { name := "ColorSpace", short := some "CS" },
  { name := "Decode", short := some "D" },
  { name := "DecodeParms", short := some "DP" },
  { name := "Filter", short := some "F" },
  { name := "Height", short := some "H" },
  { name := "ImageMask", short := some "IM" },
  { name := "Intent", needs := [.since ⟨1, 1⟩] },
  { name := "Interpolate", short := some "I", prose := [0x15d0b6e5] },
  { name := "Length", short := some "L", needs := [.since ⟨2, 0⟩] },
  { name := "Width", short := some "W" }]

/-- Table 92. -/
def inlineImageValues : List Abbreviation := [
  { name := "DeviceGray", short := "G" },
  { name := "DeviceRGB", short := "RGB" },
  { name := "DeviceCMYK", short := "CMYK" },
  { name := "Indexed", short := "I", prose := [0x15d0b6e5] },
  { name := "ASCIIHexDecode", short := "AHx" },
  { name := "ASCII85Decode", short := "A85" },
  { name := "LZWDecode", short := "LZW" },
  { name := "FlateDecode", short := "Fl", needs := [.since ⟨1, 2⟩], prose := [0x57911f59] },
  { name := "RunLengthDecode", short := "RL" },
  { name := "CCITTFaxDecode", short := "CCF" },
  { name := "DCTDecode", short := "DCT" }]

/-- Table 126. -/
def spotFunctions : List SpotFunction := [
  { name := "SimpleDot",
    formula := .ok (.two "sub" (.number 1) (.two "add" (.two "mul" .y .y) (.two "mul" .x .x))),
    prose := [0x8217badd] },
  { name := "InvertedSimpleDot",
    formula := .ok (.two "sub" (.two "add" (.two "mul" .y .y) (.two "mul" .x .x)) (.number 1)),
    prose := [0xc3cf16b5] },
  { name := "DoubleDot",
    formula := .ok (.two "add" (.two "div" (.one "sin" (.two "mul" .y (.number 360))) (.number 2)) (.two "div" (.one "sin" (.two "mul" .x
      (.number 360))) (.number 2))),
    prose := [0x2ec3adff] },
  { name := "InvertedDoubleDot",
    formula := .ok (.one "neg" (.two "add" (.two "div" (.one "sin" (.two "mul" .y (.number 360))) (.number 2)) (.two "div" (.one "sin"
      (.two "mul" .x (.number 360))) (.number 2)))),
    prose := [0x48d58d91] },
  { name := "CosineDot",
    formula := .ok (.two "div" (.two "add" (.one "cos" (.two "mul" .y (.number 180))) (.one "cos" (.two "mul" .x (.number 180)))) (.number
      2)),
    prose := [0x3e8a0d46] },
  { name := "Double",
    formula := .ok (.two "add" (.two "div" (.one "sin" (.two "mul" .y (.number 360))) (.number 2)) (.two "div" (.one "sin" (.two "mul"
      (.two "div" .x (.number 2)) (.number 360))) (.number 2))),
    prose := [0xbcfc47a6] },
  { name := "InvertedDouble",
    formula := .ok (.one "neg" (.two "add" (.two "div" (.one "sin" (.two "mul" .y (.number 360))) (.number 2)) (.two "div" (.one "sin"
      (.two "mul" (.two "div" .x (.number 2)) (.number 360))) (.number 2)))),
    prose := [0x588a7955] },
  { name := "Line", formula := .ok (.one "neg" (.one "abs" .y)), prose := [0x050f4ba6] },
  { name := "LineX", formula := .ok .x, prose := [0x08f0f807] },
  { name := "LineY", formula := .ok .y, prose := [0x08ed9207] },
  { name := "Round",
    formula := .ok (.choice (.two "le" (.two "add" (.one "abs" .y) (.one "abs" .x)) (.number 1)) (.two "sub" (.number 1) (.two "add" (.two
      "mul" (.one "abs" .x) (.one "abs" .x)) (.two "mul" (.one "abs" .y) (.one "abs" .y)))) (.two "sub" (.two "add" (.two "mul" (.two "sub"
      (.one "abs" .x) (.number 1)) (.two "sub" (.one "abs" .x) (.number 1))) (.two "mul" (.two "sub" (.one "abs" .y) (.number 1)) (.two
      "sub" (.one "abs" .y) (.number 1)))) (.number 1))),
    prose := [0x780da056, 0x7aae71a6] },
  { name := "Ellipse",
    formula := .ok (.choice (.two "lt" (.two "sub" (.two "add" (.two "mul" (.one "abs" .x) (.number 3)) (.two "mul" (.one "abs" .y)
      (.number 4))) (.number 3)) (.number 0)) (.two "sub" (.number 1) (.two "div" (.two "add" (.two "mul" (.one "abs" .x) (.one "abs" .x))
      (.two "mul" (.two "div" (.one "abs" .y) (.number 0.75)) (.two "div" (.one "abs" .y) (.number 0.75)))) (.number 4))) (.choice (.two
      "gt" (.two "sub" (.two "add" (.two "mul" (.one "abs" .x) (.number 3)) (.two "mul" (.one "abs" .y) (.number 4))) (.number 3)) (.number
      1)) (.two "sub" (.two "div" (.two "add" (.two "mul" (.two "sub" (.number 1) (.one "abs" .x)) (.two "sub" (.number 1) (.one "abs"
      .x))) (.two "mul" (.two "div" (.two "sub" (.number 1) (.one "abs" .y)) (.number 0.75)) (.two "div" (.two "sub" (.number 1) (.one
      "abs" .y)) (.number 0.75)))) (.number 4)) (.number 1)) (.two "sub" (.number 0.5) (.two "sub" (.two "add" (.two "mul" (.one "abs" .x)
      (.number 3)) (.two "mul" (.one "abs" .y) (.number 4))) (.number 3))))),
    prose := [0xd8bbc298] },
  { name := "EllipseA",
    formula := .ok (.two "sub" (.number 1) (.two "add" (.two "mul" (.two "mul" .y .y) (.number 0.9)) (.two "mul" .x .x))),
    prose := [0x9dcf7c00] },
  { name := "InvertedEllipseA",
    formula := .ok (.two "sub" (.two "add" (.two "mul" (.two "mul" .y .y) (.number 0.9)) (.two "mul" .x .x)) (.number 1)),
    prose := [0x2a8d9b72] },
  { name := "EllipseB",
    formula := .ok (.two "sub" (.number 1) (.one "sqrt" (.two "add" (.two "mul" .x .x) (.two "mul" .y (.two "div" (.two "mul" .y (.number
      5)) (.number 8)))))),
    prose := [0x9e1e92b2] },
  { name := "EllipseC",
    formula := .ok (.two "sub" (.number 1) (.two "add" (.two "mul" .y .y) (.two "mul" (.two "mul" .x .x) (.number 0.9)))),
    prose := [0x4d80105a] },
  { name := "InvertedEllipseC",
    formula := .ok (.two "sub" (.two "add" (.two "mul" .y .y) (.two "mul" (.two "mul" .x .x) (.number 0.9))) (.number 1)),
    prose := [0x0efc8b60] },
  { name := "Square",
    formula := .ok (.one "neg" (.choice (.two "lt" (.one "abs" .y) (.one "abs" .x)) (.one "abs" .x) (.one "abs" .y))),
    prose := [0xa28aa3d4] },
  { name := "Cross",
    formula := .ok (.one "neg" (.choice (.two "gt" (.one "abs" .y) (.one "abs" .x)) (.one "abs" .x) (.one "abs" .y))),
    prose := [0xa1694f24] },
  { name := "Rhomboid",
    formula := .ok (.two "div" (.two "add" (.one "abs" .y) (.two "mul" (.one "abs" .x) (.number 0.9))) (.number 2)),
    prose := [0x26a63797] },
  { name := "Diamond", formula := .error 150, prose := [0x5056c87c] }]

/-- Table 127. -/
def halftoneTypes : List Numbered := [
  { number := 1, prose := [0xdf12f9cf] },
  { number := 5, prose := [0x4c51b58d, 0x4efe40f7] },
  { number := 6, prose := [0xd2c5df2c] },
  { number := 10, prose := [0x603a4e8a] },
  { number := 16, needs := [.since ⟨1, 3⟩], prose := [0x4872f159] }]

/-- Table 133. -/
def compositingVariables : List Named := [
  { name := "Cb", prose := [0xa0c3c67e] },
  { name := "Cs", prose := [0x7b0267ea] },
  { name := "Cr", prose := [0x0fc22b26] },
  { name := "αb", prose := [0xca0a8b49] },
  { name := "αs", prose := [0x4ab3caa1] },
  { name := "αr", prose := [0xce31d01f] },
  { name := "B(Cb,Cs)", prose := [0x7a1b4db2] }]

/-- Table 134. -/
def separableBlendModes : List Named := [
  { name := "Normal", prose := [0xeb4c88d2] },
  { name := "Compatible", needs := [.deprecated ⟨2, 0⟩], prose := [0x2f876b60, 0xa44c7e42] },
  { name := "Multiply", prose := [0x56d89684] },
  { name := "Screen", prose := [0x78c9cb2d] },
  { name := "Darken", prose := [0xaf784e7d] },
  { name := "Lighten", prose := [0x8c4bc76c] },
  { name := "ColorDodge", prose := [0xde61f0b0] },
  { name := "ColorBurn", prose := [0xb5cb6515] },
  { name := "HardLight", prose := [0xb144d943] },
  { name := "SoftLight", prose := [0x7b20de39] },
  { name := "Overlay", prose := [0x37ce40af] },
  { name := "Difference", prose := [0x54357ac4, 0x91555ce9, 0x910fa2b9] },
  { name := "Exclusion", prose := [0x209a8757, 0x910fa2b9] }]

/-- Table 135. -/
def nonSeparableBlendModes : List Named := [
  { name := "Hue", prose := [0xb7dd0760] },
  { name := "Saturation", prose := [0xcce8ae83] },
  { name := "Color", prose := [0x7b7d0b81] },
  { name := "Luminosity", prose := [0x5c64f056] }]

/-- Table 136. -/
def sourceShapeVariables : List Named := [
  { name := "fs", prose := [0xa8c7d109] },
  { name := "fj", prose := [0x7d1b6115] },
  { name := "fm", prose := [0x357a5b9b] },
  { name := "fk", prose := [0x4c6cb1cd] },
  { name := "qs", prose := [0x8616a360] },
  { name := "qj", prose := [0x123a5982] },
  { name := "qm", prose := [0x744bfef1] },
  { name := "qk", prose := [0xb8a076e9] }]

/-- Table 137. -/
def resultShapeVariables : List Named := [
  { name := "fr", prose := [0x4823db4a] },
  { name := "fb", prose := [0xb60ba172] },
  { name := "fs", prose := [0xa8c7d109] },
  { name := "qr", prose := [0xe501f0fb] },
  { name := "qb", prose := [0x150d199e] },
  { name := "qs", prose := [0x8616a360] }]

/-- Table 138. -/
def revisedVariables : List Named := [
  { name := "fsi", prose := [0x73c22d66] },
  { name := "fji", prose := [0x2ab86468] },
  { name := "fmi", prose := [0x23c1411f] },
  { name := "fki", prose := [0x5fa53fc5] },
  { name := "fi", prose := [0x0a0ef334] },
  { name := "qsi", prose := [0x3bd1f856] },
  { name := "qji", prose := [0x86ab7721] },
  { name := "qmi", prose := [0xee922eab] },
  { name := "qki", prose := [0x01ebb065] },
  { name := "qi", prose := [0xf6dc9419] },
  { name := "αsi", prose := [0x9031e228] },
  { name := "αi", prose := [0xddc9a877] },
  { name := "csi", prose := [0xdc856c07] },
  { name := "Ci", prose := [0x2f2445cc] },
  { name := "Bi(Ci−1,Csi)", prose := [0x15588a8c] }]

/-- Table 139. -/
def groupArguments : List Named := [
  { name := "G", prose := [0x9f4290c1] },
  { name := "C0", prose := [0xf5704996] },
  { name := "C", prose := [0xba1c7de7] },
  { name := "f", prose := [0xb76bdd83] },
  { name := "α0", prose := [0xdda7367c] },
  { name := "α", prose := [0x5f34ca3d] }]

/-- Table 140. -/
def groupVariables : List Named := [
  { name := "Ei", prose := [0x46fc99d6] },
  { name := "fsi", prose := [0x6c1faa2a] },
  { name := "fji", prose := [0xd6a42eb7] },
  { name := "fmi", prose := [0xc417faa4] },
  { name := "fki", prose := [0x280af7e9] },
  { name := "fgi", prose := [0x0407688d] },
  { name := "qmi", prose := [0x0123e4aa] },
  { name := "qki", prose := [0xc1e99d8c] },
  { name := "αsi", prose := [0x05decaf4] },
  { name := "αji", prose := [0x49be53d5] },
  { name := "αgi", prose := [0x52acc0c9] },
  { name := "αi", prose := [0xc5971d40] },
  { name := "csi", prose := [0xf7af76b5] },
  { name := "ci", prose := [0x191154d5] },
  { name := "Bi(ci−1,csi)", prose := [0x5840d77b] }]

/-- Table 141. -/
def pageGroupVariables : List Named := [
  { name := "P", prose := [0xcdfedeb5] },
  { name := "Cg", prose := [0x8f9b423d] },
  { name := "fg", prose := [0x1cd312d8] },
  { name := "αg", prose := [0xa7f683ea] },
  { name := "C", prose := [0x85bd39a1] },
  { name := "W", prose := [0x116d3510] },
  { name := "U", prose := [0x3d980d8e] }]

/-- Table 143. -/
def softMaskRestrictions : List Named := [
  { name := "Type", prose := [0xce030ca6] },
  { name := "Subtype", prose := [0x0f14afc5] },
  { name := "Width", refers := [.table "144"], prose := [0x139ceeed, 0xa8528a8e] },
  { name := "Height", prose := [0x5e801ba0] },
  { name := "ColorSpace", prose := [0xcc38f226] },
  { name := "BitsPerComponent", prose := [0x1655cf4a] },
  { name := "Intent", prose := [0x67a84fd6] },
  { name := "ImageMask", prose := [0xd5d9b9f4] },
  { name := "Mask", prose := [0xb6c1b4bd] },
  { name := "SMask", prose := [0xb6c1b4bd] },
  { name := "Decode", prose := [0x50e17c84] },
  { name := "Interpolate", prose := [0xf9f1438e] },
  { name := "Alternates", prose := [0x67a84fd6] },
  { name := "Name", prose := [0x67a84fd6] },
  { name := "StructParent", prose := [0x67a84fd6] },
  { name := "ID", prose := [0x67a84fd6, 0x4120027f] },
  { name := "OPI", prose := [0x67a84fd6, 0x4120027f] }]

end Pdf.Gen

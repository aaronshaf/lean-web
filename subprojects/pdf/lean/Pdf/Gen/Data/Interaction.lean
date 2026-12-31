import Pdf.Data

namespace Pdf.Gen

/-- Table 148. -/
def enforcedPreferences : List Named := [
  { name := "PrintScaling", needs := [.optional, .since ⟨2, 0⟩], refers := [.table "147"], prose := [0x3fe49b7d] }]

/-- Table 149. -/
def destinations : List Destination := [
  { name := "XYZ", parameters := ["left", "top", "zoom"], prose := [0xd2a2884f, 0x2193bdc9, 0xece23e5a] },
  { name := "Fit", parameters := [], prose := [0xae601fe2, 0x1c1595fc] },
  { name := "FitH", parameters := ["top"], prose := [0x1ed9c34d, 0x909b58b2] },
  { name := "FitV", parameters := ["left"], prose := [0x82e9a6d2, 0x45b9901b] },
  { name := "FitR", parameters := ["left", "bottom", "right", "top"], prose := [0x0624b715, 0x17521c47] },
  { name := "FitB", parameters := [], needs := [.since ⟨1, 1⟩], prose := [0x8dd22d0b, 0x66348cec] },
  { name := "FitBH", parameters := ["top"], needs := [.since ⟨1, 1⟩], prose := [0x9f3c605f, 0x909b58b2] },
  { name := "FitBV", parameters := ["left"], needs := [.since ⟨1, 1⟩], prose := [0x19f24939, 0x45b9901b] }]

/-- Table 152. -/
def outlineFlags : List Flag := [
  { bits := (1, 1), name := some "Italic", prose := [0x67d3384f] },
  { bits := (2, 2), name := some "Bold", prose := [0x0fdd92a4] }]

/-- Table 167. -/
def annotationFlags : List Flag := [
  { bits := (1, 1), name := some "Invisible", refers := [.clause "12.5.5"], prose := [0xcbcf6ffa, 0x99bbbdfe, 0xedd85404] },
  { bits := (2, 2), name := some "Hidden", needs := [.since ⟨1, 2⟩], prose := [0x6d11bfc2] },
  { bits := (3, 3), name := some "Print", needs := [.since ⟨1, 2⟩], prose := [0x2b4ed7a8, 0x35faac00, 0x00211719] },
  { bits := (4, 4), name := some "NoZoom", needs := [.since ⟨1, 3⟩], prose := [0xac31037f, 0x9e452e6f, 0x29857c35] },
  { bits := (5, 5), name := some "NoRotate", needs := [.since ⟨1, 3⟩], prose := [0xa2d0154f, 0xa1df861c, 0x29857c35] },
  { bits := (6, 6), name := some "NoView", needs := [.since ⟨1, 3⟩], prose := [0xc800b9f8, 0xa9c9cc09] },
  { bits := (7, 7),
    name := some "ReadOnly",
    needs := [.since ⟨1, 3⟩],
    refers := [.table "226"],
    prose := [0xbdbaadef, 0xe7406e3f, 0x744f9117] },
  { bits := (8, 8), name := some "Locked", needs := [.since ⟨1, 4⟩], prose := [0x5ff4f6d9, 0xcf3c136a] },
  { bits := (9, 9), name := some "ToggleNoView", needs := [.since ⟨1, 5⟩], prose := [0x8f2a530f] },
  { bits := (10, 10), name := some "LockedContents", needs := [.since ⟨1, 7⟩], prose := [0x730e5873, 0xcfcc2dbc] }]

/-- Table 171. -/
def annotationTypes : List AnnotationType := [
  { name := "Text", isMarkup := true, refers := [.clause "12.5.6.4"], prose := [0x4bc798fb] },
  { name := "Link", isMarkup := false, refers := [.clause "12.5.6.5"], prose := [0x46d33c74] },
  { name := "FreeText", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.6"], prose := [0x7efc7bc0] },
  { name := "Line", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.7"], prose := [0x479a0780] },
  { name := "Square", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.8"], prose := [0x08fd354a] },
  { name := "Circle", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.8"], prose := [0x420ee591] },
  { name := "Polygon", isMarkup := true, needs := [.since ⟨1, 5⟩], refers := [.clause "12.5.6.9"], prose := [0xef490ebd] },
  { name := "PolyLine", isMarkup := true, needs := [.since ⟨1, 5⟩], refers := [.clause "12.5.6.9"], prose := [0xe4b9fab8] },
  { name := "Highlight", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.10"], prose := [0x52745fc6] },
  { name := "Underline", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.10"], prose := [0xb0debdee] },
  { name := "Squiggly", isMarkup := true, needs := [.since ⟨1, 4⟩], refers := [.clause "12.5.6.10"], prose := [0x2342655b] },
  { name := "StrikeOut", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.10"], prose := [0x5487ec26] },
  { name := "Caret", isMarkup := true, needs := [.since ⟨1, 5⟩], refers := [.clause "12.5.6.11"], prose := [0x0c1664bc] },
  { name := "Stamp", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.12"], prose := [0x738d4e04] },
  { name := "Ink", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.13"], prose := [0xdcf4c852] },
  { name := "Popup", isMarkup := false, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.14"], prose := [0x6ac8f77c] },
  { name := "FileAttachment", isMarkup := true, needs := [.since ⟨1, 3⟩], refers := [.clause "12.5.6.15"], prose := [0xe267f2a0] },
  { name := "Sound",
    isMarkup := true,
    needs := [.since ⟨1, 2⟩, .deprecated ⟨2, 0⟩],
    refers := [.clause "12.5.6.16"],
    prose := [0xc8ca4f3e] },
  { name := "Movie",
    isMarkup := false,
    needs := [.since ⟨1, 2⟩, .deprecated ⟨2, 0⟩],
    refers := [.clause "12.5.6.17"],
    prose := [0x7ac2d906] },
  { name := "Screen", isMarkup := false, needs := [.since ⟨1, 5⟩], refers := [.clause "12.5.6.18"], prose := [0x1c810d2b] },
  { name := "Widget", isMarkup := false, needs := [.since ⟨1, 2⟩], refers := [.clause "12.5.6.19"], prose := [0x93039eae] },
  { name := "PrinterMark", isMarkup := false, needs := [.since ⟨1, 4⟩], refers := [.clause "12.5.6.20"], prose := [0x480081b3] },
  { name := "TrapNet",
    isMarkup := false,
    needs := [.since ⟨1, 3⟩, .deprecated ⟨2, 0⟩],
    refers := [.clause "12.5.6.21"],
    prose := [0x952de55a] },
  { name := "Watermark", isMarkup := false, needs := [.since ⟨1, 6⟩], refers := [.clause "12.5.6.22"], prose := [0x593c1ca9] },
  { name := "3D", isMarkup := false, needs := [.since ⟨1, 6⟩], refers := [.clause "13.6.2"], prose := [0xa3c38930] },
  { name := "Redact", isMarkup := true, needs := [.since ⟨1, 7⟩], refers := [.clause "12.5.6.23"], prose := [0x9d996741] },
  { name := "Projection", isMarkup := true, needs := [.since ⟨2, 0⟩], refers := [.clause "12.5.6.24"], prose := [0xa7120947] },
  { name := "RichMedia", isMarkup := false, needs := [.since ⟨2, 0⟩], refers := [.clause "13.7.2"], prose := [0x27d71851] }]

/-- Table 174. -/
def annotationStates : List AnnotationState := [
  { model := "Marked", name := "Marked", prose := [0xa8b9eb3f] },
  { model := "Marked", name := "Unmarked", prose := [0x621efd5e] },
  { model := "Review", name := "Accepted", prose := [0x10c255f9] },
  { model := "Review", name := "Rejected", prose := [0xd0aadca3] },
  { model := "Review", name := "Cancelled", prose := [0xce006187] },
  { model := "Review", name := "Completed", prose := [0x5e82f28c] },
  { model := "Review", name := "None", prose := [0xf51afd9d] }]

/-- Table 179. -/
def lineEndings : List Named := [
  { name := "Square", prose := [0x389ca8b3] },
  { name := "Circle", prose := [0x4cb02033] },
  { name := "Diamond", prose := [0x52520c51] },
  { name := "OpenArrow", prose := [0x6157f886] },
  { name := "ClosedArrow", prose := [0x194bfa2d] },
  { name := "None", prose := [0x135fcb85] },
  { name := "Butt", needs := [.since ⟨1, 5⟩], prose := [0x12ca36cf] },
  { name := "ROpenArrow", needs := [.since ⟨1, 5⟩], prose := [0xc25593f5] },
  { name := "RClosedArrow", needs := [.since ⟨1, 5⟩], prose := [0xb2a11430] },
  { name := "Slash", needs := [.since ⟨1, 6⟩], prose := [0x5fe59e9d] }]

/-- Table 201. -/
def actionTypes : List Named := [
  { name := "GoTo", refers := [.clause "12.6.4.2"], prose := [0x18e8e8c6] },
  { name := "GoToR", refers := [.clause "12.6.4.3"], prose := [0x5db8582b, 0x3e08e9b0] },
  { name := "GoToE", needs := [.since ⟨1, 6⟩], refers := [.clause "12.6.4.4"], prose := [0x40764b7f, 0xf17ed606] },
  { name := "GoToDp", needs := [.since ⟨2, 0⟩], refers := [.clause "12.6.4.5"], prose := [0x250c0a7d, 0xb64319e2] },
  { name := "Launch", refers := [.clause "12.6.4.6"], prose := [0xef60da6b] },
  { name := "Thread", refers := [.clause "12.6.4.7"], prose := [0xe5bda197] },
  { name := "URI", refers := [.clause "12.6.4.8"], prose := [0x066a65ca] },
  { name := "Sound", needs := [.since ⟨1, 2⟩, .deprecated ⟨2, 0⟩], refers := [.clause "12.6.4.9"], prose := [0x8b16433b] },
  { name := "Movie", needs := [.since ⟨1, 2⟩, .deprecated ⟨2, 0⟩], refers := [.clause "12.6.4.10"], prose := [0xc472c9ca] },
  { name := "Hide", needs := [.since ⟨1, 2⟩], refers := [.clause "12.6.4.11"], prose := [0x085ed36c] },
  { name := "Named", needs := [.since ⟨1, 2⟩], refers := [.clause "12.6.4.12"], prose := [0x48c6be79] },
  { name := "SubmitForm", needs := [.since ⟨1, 2⟩], refers := [.clause "12.7.6.2"], prose := [0xddc32313] },
  { name := "ResetForm", needs := [.since ⟨1, 2⟩], refers := [.clause "12.7.6.3"], prose := [0x6241d210] },
  { name := "ImportData", needs := [.since ⟨1, 2⟩], refers := [.clause "12.7.6.4"], prose := [0xb824ba7a] },
  { name := "SetOCGState", needs := [.since ⟨1, 5⟩], refers := [.clause "12.6.4.13"], prose := [0x9bf6c3a2] },
  { name := "Rendition", needs := [.since ⟨1, 5⟩], refers := [.clause "12.6.4.14"], prose := [0x04095555] },
  { name := "Trans", needs := [.since ⟨1, 5⟩], refers := [.clause "12.6.4.15"], prose := [0x8385e721] },
  { name := "GoTo3DView", needs := [.since ⟨1, 6⟩], refers := [.clause "12.6.4.16"], prose := [0x499c9249] },
  { name := "JavaScript", needs := [.since ⟨1, 3⟩], refers := [.clause "12.6.4.17"], prose := [0x61731fc7] },
  { name := "RichMediaExecute", needs := [.since ⟨2, 0⟩], refers := [.clause "12.6.4.18"], prose := [0xee84aa1d, 0x2560b37a] }]

/-- Table 215. -/
def namedActions : List Named := [
  { name := "NextPage", prose := [0xbd17cb2a] },
  { name := "PrevPage", prose := [0xf39dff46] },
  { name := "FirstPage", prose := [0xd3e035d2] },
  { name := "LastPage", prose := [0xe074f723] }]

/-- Table 225. -/
def signatureFlags : List Flag := [
  { bits := (1, 1), name := some "SignaturesExist", prose := [0x704d0c37, 0xa101330a] },
  { bits := (2, 2), name := some "AppendOnly", refers := [.clause "H.7"], prose := [0x88d158cc, 0xe665b072, 0xe3e8017d] }]

/-- Table 227. -/
def fieldFlags : List Flag := [
  { bits := (1, 1), name := some "ReadOnly", prose := [0x80a8e0b7, 0x42404009] },
  { bits := (2, 2), name := some "Required", refers := [.clause "12.7.6.2"], prose := [0x1f2bc26d] },
  { bits := (3, 3), name := some "NoExport", refers := [.clause "12.7.6.2"], prose := [0x9bbf4c74] }]

/-- Table 229. -/
def buttonFieldFlags : List Flag := [
  { bits := (15, 15), name := some "NoToggleToOff", prose := [0x5cd44884, 0x07516d90] },
  { bits := (16, 16), name := some "Radio", prose := [0x7d1f19fc, 0x725d2ced] },
  { bits := (17, 17), name := some "Pushbutton", prose := [0xd94750e7] },
  { bits := (26, 26), name := some "RadiosInUnison", needs := [.since ⟨1, 5⟩], prose := [0x9f4991c0, 0x9396da99] }]

/-- Table 231. -/
def textFieldFlags : List Flag := [
  { bits := (13, 13), name := some "Multiline", prose := [0x20cf32a8] },
  { bits := (14, 14), name := some "Password", prose := [0x8fafede7, 0xc187ce82] },
  { bits := (21, 21), name := some "FileSelect", needs := [.since ⟨1, 4⟩], prose := [0xb0eeaa15] },
  { bits := (23, 23), name := some "DoNotSpellCheck", needs := [.since ⟨1, 4⟩], prose := [0x61f79a8a] },
  { bits := (24, 24), name := some "DoNotScroll", needs := [.since ⟨1, 4⟩], prose := [0x21df691d, 0x018c723a] },
  { bits := (25, 25), name := some "Comb", needs := [.since ⟨1, 5⟩], refers := [.table "232"], prose := [0xcee70f51, 0x8183e0de] },
  { bits := (26, 26), name := some "RichText", needs := [.since ⟨1, 5⟩], refers := [.table "228"], prose := [0x4d6a19bf, 0x03739d5f] }]

/-- Table 233. -/
def choiceFieldFlags : List Flag := [
  { bits := (18, 18), name := some "Combo", prose := [0xe12332d7] },
  { bits := (19, 19), name := some "Edit", prose := [0x0c04c7ae, 0xa8cf83a7] },
  { bits := (20, 20), name := some "Sort", refers := [.table "234"], prose := [0x9cd36d2b, 0xa6a6b4e1, 0x7c533e8d] },
  { bits := (22, 22), name := some "MultiSelect", needs := [.since ⟨1, 4⟩], prose := [0x271126be] },
  { bits := (23, 23), name := some "DoNotSpellCheck", needs := [.since ⟨1, 4⟩], prose := [0x61f79a8a, 0x0c96e971] },
  { bits := (27, 27),
    name := some "CommitOnSelChange",
    needs := [.since ⟨1, 5⟩],
    prose := [0x5c90a19a, 0x5a42d444, 0x11b7850f, 0xdf52c3dc, 0x2d0b760e] }]

/-- Table 240. -/
def submitFormFlags : List Flag := [
  { bits := (1, 1),
    name := some "Include/Exclude",
    refers := [.table "239", .table "227"],
    prose := [0x68693603, 0x4dab390d, 0x57b90c06, 0xe97026f0] },
  { bits := (2, 2), name := some "IncludeNoValueFields", prose := [0x12883815, 0xb2359ecb, 0xd1d11dcb] },
  { bits := (3, 3), name := some "ExportFormat", refers := [.clause "12.7.8"], prose := [0xec41d208, 0xb6227387, 0xade644df] },
  { bits := (4, 4), name := some "GetMethod", prose := [0x87c5f935, 0xb4c92c60, 0x597b8008] },
  { bits := (5, 5),
    name := some "SubmitCoordinates",
    prose := [0x4ea9019a, 0xa87dcde8, 0x785793ed, 0xb790bdef, 0xa2a8617b, 0x3b025995, 0x9bb13ade, 0x7bdd3d25] },
  { bits := (6, 6), name := some "XFDF", needs := [.since ⟨1, 4⟩], prose := [0xd150b21e, 0xc734c533] },
  { bits := (7, 7),
    name := some "IncludeAppendSaves",
    needs := [.since ⟨1, 4⟩],
    refers := [.table "246"],
    prose := [0x23b9d916, 0x44374626, 0x1300239d] },
  { bits := (8, 8),
    name := some "IncludeAnnotations",
    needs := [.since ⟨1, 4⟩],
    refers := [.clause "12.5.6.2"],
    prose := [0x23b9d916, 0xe2f4d1f2, 0xee3a3eab] },
  { bits := (9, 9), name := some "SubmitPDF", needs := [.since ⟨1, 4⟩], prose := [0x3af845f5, 0xc02a159b] },
  { bits := (10, 10), name := some "CanonicalFormat", needs := [.since ⟨1, 4⟩], refers := [.clause "7.9.4"], prose := [0x75087c60] },
  { bits := (11, 11),
    name := some "ExclNonUserAnnots",
    needs := [.since ⟨1, 4⟩],
    refers := [.table "172"],
    prose := [0xf6f80bfe, 0xf5a6b416] },
  { bits := (12, 12), name := some "ExclFKey", needs := [.since ⟨1, 4⟩], prose := [0x23b9d916, 0x630e1c4d] },
  { bits := (14, 14), name := some "EmbedForm", needs := [.since ⟨1, 5⟩], prose := [0x23b9d916, 0x34578b9b] }]

/-- Table 242. -/
def resetFormFlags : List Flag := [
  { bits := (1, 1), name := some "Include/Exclude", refers := [.table "241"], prose := [0x76ee2c1b, 0x0732d6c2, 0xeceac3db, 0x49acd507] }]

/-- Table 275. -/
def requirementTypes : List Named := [
  { name := "OCInteract",
    refers := [.table "99", .clause "12.6.4.13", .clause "8.11.2", .clause "8.11.4.4"],
    prose := [0xdc1c3b92, 0x1a7303a9, 0x1b08be4a] },
  { name := "OCAutoStates", refers := [.table "99", .clause "8.11.4.4"], prose := [0x9a3c4173] },
  { name := "AcroFormInteract", refers := [.clause "12.7", .clause "12.6.3"], prose := [0xe7f527e0, 0xa6638731] },
  { name := "Navigation",
    refers := [.clause "12.5.6.5", .clause "12.3.3", .clause "12.6.4", .clause "12.6.3"],
    prose := [0xae7623f1, 0x10cbf908] },
  { name := "Markup", refers := [.clause "12.5.6.2"], prose := [0x8dc42899, 0xb7f85cfe] },
  { name := "3DMarkup", refers := [.clause "13.6.7.3.6"], prose := [0xcd3ff99a, 0x3607f0d8] },
  { name := "Multimedia",
    refers := [.clause "12.5.6.18", .clause "13.2", .clause "13.2.2"],
    prose := [0x463c91e7, 0x5d1c3f17, 0x0a249412, 0xded738e7] },
  { name := "U3D", refers := [.clause "13.6.3", .clause "13.7.2.2"], prose := [0x856e6563, 0x8c056935, 0xb621fa27, 0x56331b25] },
  { name := "PRC", refers := [.clause "13.6.3", .clause "13.7.2.2"], prose := [0x14c8c162, 0xcfb179c4, 0xb621fa27, 0x820c03f3] },
  { name := "Action", refers := [.clause "12.6"], prose := [0x48fab774] },
  { name := "EnableJavaScripts", prose := [0x5b6e9eea] },
  { name := "Attachment", refers := [.clause "7.11.4", .clause "12.6.4"], prose := [0xcde3cb0c, 0xb3030030] },
  { name := "AttachmentEditing", refers := [.clause "7.7.4"], prose := [0xc3445115] },
  { name := "Collection", refers := [.clause "12.3.5", .clause "7.6.7"], prose := [0x09f3b1c3, 0x63891803, 0xd89d4cf7] },
  { name := "CollectionEditing", refers := [.clause "12.3.5"], prose := [0x922a4e70] },
  { name := "DigSigValidation",
    refers := [.clause "12.8", .clause "12.8.3.4.5", .clause "12.8.2.2.2"],
    prose := [0x34c12bd2, 0xaf66b47e, 0x1efb53cb] },
  { name := "DigSig", refers := [.clause "12.8"], prose := [0xd40e18bd, 0x40034f60] },
  { name := "DigSigMDP", refers := [.clause "12.8.2.2.2"], prose := [0x1d236989, 0x4502e5b7] },
  { name := "RichMedia", refers := [.clause "13.7.2"], prose := [0x101fdd6c] },
  { name := "Geospatial2D", refers := [.clause "12.10"], prose := [0x23eee897, 0x94ee0a7c] },
  { name := "Geospatial3D", refers := [.clause "12.10"], prose := [0x2ba57dc6, 0x94ee0a7c, 0x448bc633] },
  { name := "DPartInteract", refers := [.clause "14.12"], prose := [0xe3982fce, 0xdb0b22d1] },
  { name := "SeparationSimulation", refers := [.clause "10.8", .clause "10.8.3"], prose := [0xfc38616a] },
  { name := "Transitions", refers := [.clause "12.4.4", .clause "12.6.4.14"], prose := [0x16d4bfcd] },
  { name := "Encryption", refers := [.table "273", .table "274", .clause "7.6.7"], prose := [0x9f5dd0dc, 0xa934ada0] }]

/-- Table 304. -/
def monitorSpecifiers : List Numbered := [
  { number := 0, prose := [0x84df0c12] },
  { number := 1, prose := [0x29662f20] },
  { number := 2, prose := [0x21db6267, 0xd9a219ba] },
  { number := 3, prose := [0xc45f6ef3] },
  { number := 4, prose := [0x4e395df0] },
  { number := 5, prose := [0x97b5e242] },
  { number := 6, prose := [0xcbae1f76] }]

/-- Table 313. -/
def animationStyles : List Named := [
  { name := "None", prose := [0x123e031d, 0xed598715, 0x20931966] },
  { name := "Linear", prose := [0x8bfb0fe9, 0xb86ef6b8, 0xb72dd5f2] },
  { name := "Oscillating", prose := [0x867cbf8d, 0x8539f8ed] }]

/-- Table 319. -/
def renderModes : List Named := [
  { name := "Solid", prose := [0xda10be13, 0x158ccad4] },
  { name := "SolidWireframe", prose := [0xa74d3a31, 0x5ba11154] },
  { name := "Transparent", prose := [0x3780ba86, 0x158ccad4] },
  { name := "TransparentWireframe", prose := [0x949f7583, 0x5ba11154] },
  { name := "BoundingBox", prose := [0x03183bb2, 0x091974e3] },
  { name := "TransparentBoundingBox", prose := [0x8679ad4a, 0xf34953bb] },
  { name := "TransparentBoundingBoxOutline", prose := [0xc4bb7585, 0x091974e3, 0x3a20f4b7] },
  { name := "Wireframe", prose := [0xd4984894, 0x5ba11154] },
  { name := "ShadedWireframe", prose := [0x954eeb92, 0x158ccad4] },
  { name := "HiddenWireframe", prose := [0x464cce7a, 0x5ba11154] },
  { name := "Vertices", prose := [0x016fc214, 0xfc3b87ac] },
  { name := "ShadedVertices", prose := [0xa6065b08, 0x158ccad4] },
  { name := "Illustration", prose := [0x6fa6a60f, 0xe0403b88] },
  { name := "SolidOutline", prose := [0xd3f767ef, 0x5ba11154] },
  { name := "ShadedIllustration", prose := [0x01dde934, 0x5ba11154] }]

/-- Table 321. -/
def lightingSchemes : List LightingScheme := [
  { name := "Artwork", lights := [], prose := [0xe54bc120, 0x9674598f] },
  { name := "None", lights := [], prose := [0x20044d9d, 0xd79f1e2f] },
  { name := "White",
    lights := [{ color := [0.38, 0.38, 0.45], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.6, 0.6, 0.67], direction := some [2.0, 1.1, (-2.5)] },
      { color := [0.5, 0.5, 0.57], direction := some [(-0.5), 0.0, 2.0] }],
    prose := [0x74568fba] },
  { name := "Day",
    lights := [{ color := [0.5, 0.5, 0.5], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.8, 0.8, 0.9], direction := some [2.0, 1.1, (-2.5)] }, { color := [0.9, 0.9, 0.9], direction := some [0.02, 0.01, 2.0] }],
    prose := [0xa891b855] },
  { name := "Night",
    lights := [{ color := [1, 0.75, 0.39], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.31, 0.47, 0.55], direction := some [2.0, 1.1, (-2.5)] },
      { color := [0.5, 0.5, 1.0], direction := some [0.0, 0.0, 2.0] }],
    prose := [0x17953f4c] },
  { name := "Hard",
    lights := [{ color := [0.5, 0.5, 0.5], direction := some [(-1.5), (-1.5), (-1.5)] },
      { color := [0.8, 0.8, 0.9], direction := some [1.5, 1.5, (-1.5)] }, { color := [0.9, 0.9, 0.9], direction := some [(-0.5), 0, 2.0] },
      { color := [0.5, 0.5, 0.5] }],
    prose := [0xe84b706a] },
  { name := "Primary",
    lights := [{ color := [1, 0.2, 0.5], direction := some [(-2), (-1.5), (-0.5)] },
      { color := [0.2, 1.0, 0.5], direction := some [2.0, 1.1, (-2.5)] }, { color := [0, 0, 1], direction := some [0.0, 0.0, 2.0] }],
    prose := [0x85a2b1c7] },
  { name := "Blue",
    lights := [{ color := [0.4, 0.4, 0.7], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.75, 0.75, 0.95], direction := some [2.0, 1.1, (-2.5)] },
      { color := [0.7, 0.7, 0.95], direction := some [0.0, 0.0, 2.0] }],
    prose := [0xfbadd39b] },
  { name := "Red",
    lights := [{ color := [0.8, 0.3, 0.4], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.95, 0.5, 0.7], direction := some [2.0, 1.1, (-2.5)] }, { color := [0.95, 0.4, 0.5], direction := some [0.0, 0.0, 2.0] }],
    prose := [0x5e193747] },
  { name := "Cube",
    lights := [{ color := [0.4, 0.4, 0.4], direction := some [1.0, 0.01, 0.01] },
      { color := [0.4, 0.4, 0.4], direction := some [0.01, 1.0, 0.01] }, { color := [0.4, 0.4, 0.4], direction := some [0.01, 0.01, 1.0] },
      { color := [0.4, 0.4, 0.4], direction := some [(-1.0), 0.01, 0.01] },
      { color := [0.4, 0.4, 0.4], direction := some [0.01, (-1.0), 0.01] },
      { color := [0.4, 0.4, 0.4], direction := some [0.01, 0.01, (-1.0)] }],
    prose := [0xa14faa27] },
  { name := "CAD",
    lights := [{ color := [0.72, 0.72, 0.81], direction := some [0.0, 0.0, 0.0] },
      { color := [0.2, 0.2, 0.2], direction := some [(-2.0), (-1.5), (-0.5)] },
      { color := [0.32, 0.32, 0.32], direction := some [2.0, 1.1, (-2.5)] },
      { color := [0.36, 0.36, 0.36], direction := some [0.04, 0.01, 2.0] }],
    prose := [0x1298c2a8] },
  { name := "Headlamp",
    lights := [{ color := [0.8, 0.8, 0.9], direction := some [0.0, 0.0, 0.0] }, { color := [0.1, 0.1, 0.1] }],
    prose := [0xe071bb51] }]

/-- Table 323a. -/
def node3DSubtypes : List Node3DSubtype := [
  { name := "U3D", annotation := [0x2afd4c4c], richMedia := [0x5f904cc2], prose := [0x2afd4c4c, 0x5f904cc2] },
  { name := "PRC", annotation := [0x182ffa18], richMedia := [0x66f14deb], needs := [.since ⟨2, 0⟩], prose := [0x182ffa18, 0x66f14deb] },
  { name := "STEP",
    annotation := [0xbeff6aff],
    richMedia := [0x6c2aa967],
    needs := [.since ⟨2, 0⟩],
    prose := [0xd0542c4d, 0xbeff6aff, 0x6c2aa967] }]

/-- Table 387. -/
def webCaptureEscapes : List WebCaptureEscape := [
  { character := 0x7adcf56f, code := 0, escape := [0x5c, 0x30] },
  { character := 0xcaa925be, code := 46, escape := [0x5c, 0x70] },
  { character := 0x64e38989, code := 92, escape := [0x5c, 0x5c] }]

/-- Table 394. -/
def webCaptureFlags : List Flag := [
  { bits := (1, 1), name := some "SameSite", prose := [0x686c0021] },
  { bits := (2, 2), name := some "SamePath", prose := [0xe4d8e5a1] },
  { bits := (3, 3), name := some "Submit", prose := [0xe68600f8] }]

/-- Table O.1. -/
def fragmentIdentifiers : List FragmentParameter := [
  { name := "page", arguments := ["pageNum"], prose := [0xa364b820, 0x2708f90f, 0x691b7b01, 0x43c736b3] },
  { name := "nameddest", arguments := ["name"], refers := [.clause "12.3.2.4"], prose := [0x779369ee, 0x897fa6ed, 0x67af2de0] },
  { name := "structelem", arguments := ["structID"], prose := [0x37e2168f, 0x2da4099f, 0x5fe4982c] },
  { name := "comment", arguments := ["commentID"], refers := [.clause "12.5.2"], prose := [0x26a7bc94, 0x5168791c, 0xc2c3991a] },
  { name := "ef", arguments := ["name"], prose := [0x85f8a031, 0x158bb331, 0xfe489a2c, 0x40067433, 0xc89ae9c2] }]

/-- Table O.2. -/
def openParameters : List FragmentParameter := [
  { name := "zoom", arguments := ["scale", "scale,left,top"], prose := [0x7dee522c, 0x7b92d624, 0xaac01f00, 0x03a18548] },
  { name := "view",
    arguments := ["keyword,position"],
    refers := [.clause "12.3.2.2", .table "149"],
    prose := [0x894a40a8, 0x02f6ad3b, 0x5b7c498f] },
  { name := "viewrect", arguments := ["left,top,width,height"], prose := [0x45a22e2a, 0x03a18548, 0xf43bc1f3] },
  { name := "highlight", arguments := ["left,right,top,bottom"], prose := [0xafc2308f, 0x34a27df5, 0x5e75398b] },
  { name := "search", arguments := ["wordList"], prose := [0xf0c8bd27, 0x6368d476] },
  { name := "fdf", arguments := ["URI"], prose := [0xabc52500, 0x77838f07, 0x834249ae] }]

end Pdf.Gen

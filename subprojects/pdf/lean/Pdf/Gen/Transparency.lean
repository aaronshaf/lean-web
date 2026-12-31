import Pdf.Table

namespace Pdf.Gen

/-- Table 142. -/
def SoftMask.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Mask") }]
  isClosed := true

/-- Table 142. -/
def SoftMask.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Alpha") }, { object := (.name "Luminosity") }]
  refers := [.clause "11.5.2", .clause "11.5.3"]
  prose := [0x709d5668, 0xa364928e, 0xd12baf69]

/-- Table 142. -/
def SoftMask.G : Entry where
  key := .name "G"
  kinds := [.stream]
  needs := [.required]
  refers := [.clause "11.6.6"]
  prose := [0xd8b9c116, 0xa94d271f]

/-- Table 142. -/
def SoftMask.BC : Entry where
  key := .name "BC"
  kinds := [.array]
  needs := [.optional]
  refers := [.clause "11.6.6"]
  prose := [0xef7ac079, 0x1a73d955, 0x48708c42, 0x1c7316e6]

/-- Table 142. -/
def SoftMask.TR : Entry where
  key := .name "TR"
  kinds := [.function, .name]
  needs := [.optional]
  default := some (.value (.name "Identity"))
  refers := [.clause "7.10"]
  prose := [0x0da0e292, 0x16dda665, 0x2885d1fe, 0xe4008244, 0x4b3770e2]

/-- Table 142. -/
def SoftMask : Table where
  number := "142"
  clause := "11.6.5.1"
  entries := [SoftMask.Type, SoftMask.S, SoftMask.G, SoftMask.BC, SoftMask.TR]

/-- Table 144. -/
def SoftMaskImage.Matte : Entry where
  key := .name "Matte"
  kinds := [.array]
  needs := [.optional, .since ⟨1, 4⟩]
  prose := [0xaaf59e00, 0x43355e03, 0x031b9aea]

/-- Table 144. -/
def SoftMaskImage : Table where
  number := "144"
  clause := "11.6.5.2"
  entries := [SoftMaskImage.Matte]

/-- Table 145. -/
def TransparencyGroup.S : Entry where
  key := .name "S"
  kinds := [.name]
  needs := [.required]
  values := [{ object := (.name "Transparency") }]
  isClosed := true

/-- Table 145. -/
def TransparencyGroup.CS : Entry where
  key := .name "CS"
  kinds := [.name, .array]
  needs := [.mayBeRequired (.fact .isLuminosityGroup), .optional]
  refers := [.clause "11.3.4", .clause "8.6.5.6", .clause "11.6.5.1", .clause "12.5.5"]
  prose := [0x225df6f1, 0x33be61ee, 0xcf0e4c5c, 0x954638ea, 0xd9ddce17, 0x3959fef3, 0x31b83d34, 0x730bf264, 0x0237e84a, 0xe22adb3e,
    0x1c115343, 0x945648b8, 0x3c36748f, 0xf24f2a7b]

/-- Table 145. -/
def TransparencyGroup.I : Entry where
  key := .name "I"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "11.4.5"]
  prose := [0xb9cbf96d, 0x87fd1257, 0x80bda570, 0xf6ef6f6c]

/-- Table 145. -/
def TransparencyGroup.K : Entry where
  key := .name "K"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  refers := [.clause "11.4.6"]
  prose := [0xa37e144b, 0x2a07996d]

/-- Table 145. -/
def TransparencyGroup : Table where
  number := "145"
  clause := "11.6.6"
  entries := [TransparencyGroup.S, TransparencyGroup.CS, TransparencyGroup.I, TransparencyGroup.K]

end Pdf.Gen

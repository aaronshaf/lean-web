import Pdf.Table

namespace Pdf.Gen

/-- Table 128. -/
def Type1Halftone.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Halftone") }]
  isClosed := true

/-- Table 128. -/
def Type1Halftone.HalftoneType : Entry where
  key := .name "HalftoneType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 1) }]
  isClosed := true

/-- Table 128. -/
def Type1Halftone.HalftoneName : Entry where
  key := .name "HalftoneName"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x6f24d531]

/-- Table 128. -/
def Type1Halftone.Frequency : Entry where
  key := .name "Frequency"
  kinds := [.number]
  needs := [.required]
  prose := [0x2dd1da53]

/-- Table 128. -/
def Type1Halftone.Angle : Entry where
  key := .name "Angle"
  kinds := [.number]
  needs := [.required]
  prose := [0x3013cdcd]

/-- Table 128. -/
def Type1Halftone.SpotFunction : Entry where
  key := .name "SpotFunction"
  kinds := [.function, .name, .array]
  needs := [.required]
  refers := [.table "126"]
  prose := [0x0e6f2f4e, 0x8336515f, 0xdb08bcc5, 0xb7a39085]

/-- Table 128. -/
def Type1Halftone.AccurateScreens : Entry where
  key := .name "AccurateScreens"
  kinds := [.boolean]
  needs := [.optional]
  default := some (.value (.boolean false))
  prose := [0xc397a457]

/-- Table 128. -/
def Type1Halftone.TransferFunction : Entry where
  key := .name "TransferFunction"
  kinds := [.function, .name]
  needs := [.optional]
  refers := [.clause "10.6.5.6", .clause "10.5"]
  prose := [0xed3ecd91, 0x785302b1, 0xe9bf389d, 0x1afc7450, 0xabd98dee]

/-- Table 128. -/
def Type1Halftone : Table where
  number := "128"
  clause := "10.6.5.2"
  entries := [Type1Halftone.Type, Type1Halftone.HalftoneType, Type1Halftone.HalftoneName, Type1Halftone.Frequency, Type1Halftone.Angle,
    Type1Halftone.SpotFunction, Type1Halftone.AccurateScreens, Type1Halftone.TransferFunction]

/-- Table 129. -/
def Type6Halftone.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Halftone") }]
  isClosed := true

/-- Table 129. -/
def Type6Halftone.HalftoneType : Entry where
  key := .name "HalftoneType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 6) }]
  isClosed := true

/-- Table 129. -/
def Type6Halftone.HalftoneName : Entry where
  key := .name "HalftoneName"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x6f24d531]

/-- Table 129. -/
def Type6Halftone.Width : Entry where
  key := .name "Width"
  kinds := [.integer]
  needs := [.required]
  prose := [0x54f33a1f]

/-- Table 129. -/
def Type6Halftone.Height : Entry where
  key := .name "Height"
  kinds := [.integer]
  needs := [.required]
  prose := [0xa6a58392]

/-- Table 129. -/
def Type6Halftone.TransferFunction : Entry where
  key := .name "TransferFunction"
  kinds := [.function, .name]
  needs := [.optional]
  refers := [.clause "10.6.5.6", .clause "10.5"]
  prose := [0xed3ecd91, 0x785302b1, 0xe9bf389d]

/-- Table 129. -/
def Type6Halftone : Table where
  number := "129"
  clause := "10.6.5.3"
  entries := [Type6Halftone.Type, Type6Halftone.HalftoneType, Type6Halftone.HalftoneName, Type6Halftone.Width, Type6Halftone.Height,
    Type6Halftone.TransferFunction]

/-- Table 130. -/
def Type10Halftone.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Halftone") }]
  isClosed := true

/-- Table 130. -/
def Type10Halftone.HalftoneType : Entry where
  key := .name "HalftoneType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 10) }]
  isClosed := true

/-- Table 130. -/
def Type10Halftone.HalftoneName : Entry where
  key := .name "HalftoneName"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x6f24d531]

/-- Table 130. -/
def Type10Halftone.Xsquare : Entry where
  key := .name "Xsquare"
  kinds := [.integer]
  needs := [.required]
  prose := [0x16ff1dc9]

/-- Table 130. -/
def Type10Halftone.Ysquare : Entry where
  key := .name "Ysquare"
  kinds := [.integer]
  needs := [.required]
  prose := [0x2f584007]

/-- Table 130. -/
def Type10Halftone.TransferFunction : Entry where
  key := .name "TransferFunction"
  kinds := [.function, .name]
  needs := [.optional]
  refers := [.clause "10.6.5.6", .clause "10.5"]
  prose := [0x7b5884de, 0x785302b1, 0xe9bf389d]

/-- Table 130. -/
def Type10Halftone : Table where
  number := "130"
  clause := "10.6.5.4"
  entries := [Type10Halftone.Type, Type10Halftone.HalftoneType, Type10Halftone.HalftoneName, Type10Halftone.Xsquare, Type10Halftone.Ysquare,
    Type10Halftone.TransferFunction]

/-- Table 131. -/
def Type16Halftone.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Halftone") }]
  isClosed := true

/-- Table 131. -/
def Type16Halftone.HalftoneType : Entry where
  key := .name "HalftoneType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 16) }]
  isClosed := true

/-- Table 131. -/
def Type16Halftone.HalftoneName : Entry where
  key := .name "HalftoneName"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x6f24d531]

/-- Table 131. -/
def Type16Halftone.Width : Entry where
  key := .name "Width"
  kinds := [.integer]
  needs := [.required]
  prose := [0x45794676]

/-- Table 131. -/
def Type16Halftone.Height : Entry where
  key := .name "Height"
  kinds := [.integer]
  needs := [.required]
  prose := [0xd7d6cafd]

/-- Table 131. -/
def Type16Halftone.Width2 : Entry where
  key := .name "Width2"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x546d1ade, 0xad0443c3, 0x4d082b3d]

/-- Table 131. -/
def Type16Halftone.Height2 : Entry where
  key := .name "Height2"
  kinds := [.integer]
  needs := [.optional]
  prose := [0x2827a4ee]

/-- Table 131. -/
def Type16Halftone.TransferFunction : Entry where
  key := .name "TransferFunction"
  kinds := [.function, .name]
  needs := [.optional]
  refers := [.clause "10.6.5.6", .clause "10.5"]
  prose := [0x7b5884de, 0x785302b1, 0xe9bf389d]

/-- Table 131. -/
def Type16Halftone : Table where
  number := "131"
  clause := "10.6.5.5"
  entries := [Type16Halftone.Type, Type16Halftone.HalftoneType, Type16Halftone.HalftoneName, Type16Halftone.Width, Type16Halftone.Height,
    Type16Halftone.Width2, Type16Halftone.Height2, Type16Halftone.TransferFunction]

/-- Table 132. -/
def Type5Halftone.Type : Entry where
  key := .name "Type"
  kinds := [.name]
  needs := [.optional]
  values := [{ object := (.name "Halftone") }]
  isClosed := true

/-- Table 132. -/
def Type5Halftone.HalftoneType : Entry where
  key := .name "HalftoneType"
  kinds := [.integer]
  needs := [.required]
  values := [{ object := (.integer 5) }]
  isClosed := true

/-- Table 132. -/
def Type5Halftone.HalftoneName : Entry where
  key := .name "HalftoneName"
  kinds := [.byteString]
  needs := [.optional]
  prose := [0x6f24d531]

/-- Table 132. -/
def Type5Halftone.colourants : Entry where
  key := .every .colourants
  kinds := [.dictionary, .stream]
  needs := [.requiredIf (.fact .isColourant)]
  prose := [0x43ab409a, 0x77806049]

/-- Table 132. -/
def Type5Halftone.Default : Entry where
  key := .name "Default"
  kinds := [.dictionary, .stream]
  needs := [.required]
  prose := [0xb44bd66d, 0x638c4db8, 0xe0e17b59]

/-- Table 132. -/
def Type5Halftone : Table where
  number := "132"
  clause := "10.6.5.6"
  entries := [Type5Halftone.Type, Type5Halftone.HalftoneType, Type5Halftone.HalftoneName, Type5Halftone.colourants, Type5Halftone.Default]

end Pdf.Gen

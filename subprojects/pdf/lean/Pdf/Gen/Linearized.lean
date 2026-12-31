import Pdf.Table

namespace Pdf.Gen

/-- Table F.1. -/
def Linearization.Linearized : Entry where
  key := .name "Linearized"
  kinds := [.number]
  needs := [.required]
  prose := [0xfcceaee9, 0x17a61137, 0x27eb1d0e, 0x8d25c9f3]

/-- Table F.1. -/
def Linearization.L : Entry where
  key := .name "L"
  kinds := [.integer]
  needs := [.required]
  refers := [.clause "G.7"]
  prose := [0x0169bfc6, 0x7b899a8a, 0xd43870b9, 0x13c880af]

/-- Table F.1. -/
def Linearization.H : Entry where
  key := .name "H"
  kinds := [.array]
  needs := [.required]
  prose := [0xcba1f1e7, 0x818b3721, 0x893fa549, 0x02a322ef, 0x113f767c, 0x8f561953]

/-- Table F.1. -/
def Linearization.O : Entry where
  key := .name "O"
  kinds := [.integer]
  needs := [.required]
  prose := [0xf0519264]

/-- Table F.1. -/
def Linearization.E : Entry where
  key := .name "E"
  kinds := [.integer]
  needs := [.required]
  refers := [.clause "F.3"]
  prose := [0xa2e0d454]

/-- Table F.1. -/
def Linearization.N : Entry where
  key := .name "N"
  kinds := [.integer]
  needs := [.required]
  prose := [0x5c23162c]

/-- Table F.1. -/
def Linearization.T : Entry where
  key := .name "T"
  kinds := [.integer]
  needs := [.required]
  refers := [.clause "7.5.8.4", .clause "7.5.8"]
  prose := [0xa7e1e51c, 0x8acdd4f9, 0x257d0e27]

/-- Table F.1. -/
def Linearization.P : Entry where
  key := .name "P"
  kinds := [.integer]
  needs := [.optional]
  default := some (.value (.integer 0))
  refers := [.clause "F.3.7"]
  prose := [0xcf8c29bb]

/-- Table F.1. -/
def Linearization : Table where
  number := "F.1"
  clause := "F.3.3"
  entries := [Linearization.Linearized, Linearization.L, Linearization.H, Linearization.O, Linearization.E, Linearization.N,
    Linearization.T, Linearization.P]

end Pdf.Gen

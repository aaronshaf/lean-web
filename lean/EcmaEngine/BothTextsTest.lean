import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Table
import Ecma.Utf16
import EcmaEngine.Everywhere

/-!
# The two texts that `ExtensionsTest` looks at

ES2026 and its grammar, with Annex B and without. -/

namespace EcmaEngine.ExtensionsTest

open Ecma Ecma.Notation Everywhere

def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-- The alternatives of a nonterminal. -/
def alternatives (P : Notation.Program) (nt : Name) : List Alternative :=
  match P.productions.find? nt with
  | some p => p.alternatives
  | none => []

end EcmaEngine.ExtensionsTest

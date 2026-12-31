import Ecma.Gen.Es2026.AnnexB.Next.Corrections
import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaEngine.FieldOfTest
import EcmaEngine.Profile
import EcmaEngine.RealmEntriesTest
import EcmaEngine.SchemaOfTest
import EcmaEngine.UsesOfTest

/-!
# The program with the proposals

What `ProposalsTest`, `LegacyRegExpTest` and `LegacyTest` look at, so that none of them waits for another one. -/

namespace EcmaEngine.ProposalsTest

open Ecma

/-- The program with the draft's features and the proposals. -/
def program : Notation.Program := Ecma.Gen.Es2026.AnnexB.Next.program

end EcmaEngine.ProposalsTest

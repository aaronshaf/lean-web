import Ecma.Meta.Decide
import Run.ShortcutsTest

/-!
# ES2026 with Annex B has the steps that comparisons and shortcuts stand for

The program of the text with its annex, with UTC alone and with more time zones (`ShortcutsTest`). -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open Intl.Zones (withZones)

theorem withAnnexB (parser : ParserOps) : (linkedParts Ecma.Gen.Es2026.AnnexB.program parser).map (fun p => (p.1, p.2.1, p.2.2.head?)) = some (partsOf Es2026, Es2026.def? n%"NewDeclarativeEnvironment", some none) := by kernel_computes

theorem withAnnexB_with_zones (parser : ParserOps) :
    (linkedParts (withZones Ecma.Gen.Es2026.AnnexB.program) parser).map (fun p => (p.1, p.2.1, p.2.2.head?)) = some (partsOf Es2026, Es2026.def? n%"NewDeclarativeEnvironment", some none) := by kernel_computes


end Run.ShortcutsTest

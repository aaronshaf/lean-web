import Ecma.Meta.Decide
import Run.ShortcutsTest

/-!
# ES2026 has the steps that comparisons and shortcuts stand for

The program of the text without Annex B, with UTC alone and with more time zones (`ShortcutsTest`). -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open Intl.Zones (withZones)

theorem published (parser : ParserOps) : (linkedParts Ecma.Gen.Es2026.program parser).map (fun p => (p.1, p.2.1, p.2.2.head?)) = some (partsOf Es2026, Es2026.def? n%"NewDeclarativeEnvironment", some none) := by kernel_computes

theorem published_with_zones (parser : ParserOps) :
    (linkedParts (withZones Ecma.Gen.Es2026.program) parser).map (fun p => (p.1, p.2.1, p.2.2.head?)) = some (partsOf Es2026, Es2026.def? n%"NewDeclarativeEnvironment", some none) := by kernel_computes


end Run.ShortcutsTest

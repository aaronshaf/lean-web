import Ecma.Meta.Decide
import Run.ShortcutsTest

/-!
# The texts after ES2026 have the steps that comparisons and shortcuts stand for

The program that a profile with Annex B runs, with UTC alone and with more time zones (`ShortcutsTest`). Its dates have steps of their own. -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open Intl.Zones (withZones)

theorem withLaterTexts (parser : ParserOps) :
    linkedParts Ecma.Gen.Es2026.AnnexB.Next.Later.program parser Host.Test.programOfLaterTexts = some (partsOf Es2026, amendedOf Later) := by kernel_computes

theorem withLaterTexts_with_zones (parser : ParserOps) :
    linkedParts (withZones Ecma.Gen.Es2026.AnnexB.Next.Later.program) parser Host.Test.programOfLaterTexts = some (partsOf Es2026, amendedOf Later) := by kernel_computes


end Run.ShortcutsTest

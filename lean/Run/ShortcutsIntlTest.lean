import Ecma.Meta.Decide
import Run.ShortcutsTest

/-!
# ECMA-402 has the steps that comparisons and shortcuts stand for

The program with the texts after ES2026 and ECMA-402, as an implementation with the locale data leaves it, with UTC alone and with more time zones (`ShortcutsTest`). -/

namespace Run.ShortcutsTest
open Ecma EcmaEngine EcmaEngine.KernelTest
open Intl.Zones (withZones)

theorem withIntl (parser : ParserOps) :
    linkedParts (Intl.withAnswers Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program) parser Host.Test.programOfLaterTexts = some (partsOf Es2026, amendedOf Later) := by kernel_computes

theorem withIntl_with_zones (parser : ParserOps) :
    linkedParts (withZones (Intl.withAnswers Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program)) parser Host.Test.programOfLaterTexts = some (partsOf Es2026, amendedOf Later) := by kernel_computes


end Run.ShortcutsTest

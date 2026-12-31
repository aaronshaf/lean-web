import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import EcmaEngine.KernelProgram

/-!
# The date arithmetic of Temporal as literals

The algorithms that CalendarDateUntil goes through for dates of the ISO 8601 calendar, lowered, and the proof that they are the ones of the whole program with the
texts after ES2026; and NewDeclarativeEnvironment, which one of these texts amends. `EcmaEngine.DateCorrect` and `EcmaEngine.TurnCorrect` run them. They are apart from `EcmaEngine.KernelProgram` because the kernel checks a module with what it holds in memory
(spec 003 FR4).
-/

namespace EcmaEngine.KernelTest

open Ecma Machine

/-- What CalendarDateUntil calls for two dates of the ISO 8601 calendar. -/
def dating : List AlgId := [n%"CalendarDateUntil", n%"CompareISODate", n%"ISODateSurpasses", n%"CreateDateDurationRecord", n%"CalendarISOToDate", n%"CompareSurpasses",
  n%"BalanceISOYearMonth", n%"RegulateISODate", n%"AddDaysToISODate", n%"IsValidDuration", n%"EpochTimeForYear", n%"MathematicalInLeapYear", n%"CreateMonthCode",
  n%"ISODayOfWeek", n%"ISODayOfYear", n%"ISOWeekOfYear", n%"ISODaysInMonth", n%"MathematicalDaysInYear", n%"IsValidISODate", n%"CreateISODateRecord",
  n%"ISODateToEpochDays", n%"EpochDaysToEpochMs", n%"EpochTimeToEpochYear", n%"EpochTimeToMonthInYear", n%"EpochTimeToDate", n%"EpochDayNumberForYear",
  n%"ToZeroPaddedDecimalString", n%"StringPad", n%"EpochTimeToWeekDay", n%"EpochTimeToDayInYear", n%"EpochTimeOfMonth", n%"EpochTimeToDayNumber", n%"LargestYear",
  n%"ZeroDateDuration"]

/-- ES2026 with Annex B and the texts after it, for the machine. -/
def later : Machine.Program := lower Ecma.Gen.Es2026.AnnexB.Next.Later.program parser

literal_program Later := lower Ecma.Gen.Es2026.AnnexB.Next.Later.program parser for (n%"NewDeclarativeEnvironment" :: dating)

/-- They are all there, with steps. -/
theorem dating_is_there : dating.all (fun a => match Later.def? a with | some (.proc q) => Nat.beq q.id a | _ => false) = true := by decide +kernel

end EcmaEngine.KernelTest

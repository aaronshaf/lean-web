import Run.TemporalSettersTest

/-!
# Who makes the Records of Temporal

Sentences of Temporal on its Records: which operations make each. The kernel looks at all steps of the program with the texts that came after ES2026. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- The Records of Temporal that a sentence says something of. -/
def records : List Name :=
    [n%"ISO Date Record", n%"Time Record", n%"ISO Date-Time Record", n%"ISO Date-Time Parse Record", n%"partial Duration Record",
  n%"Calendar Date Record"]

/-- The algorithms of the program that make a Record of a schema. -/
def makersOf (k : Name) : List Name := (later.algs.toList.filter fun (_, a) => (found touches a).contains (.makes k)).map (·.1)

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-date-records`, `sec-temporal-time-records`, `sec-temporal-iso-date-time-records`,
`sec-temporal-iso-date-time-parse-records`, `sec-temporal-partial-duration-records`, `sec-temporal-calendar-date-records`): the operations that make
these Records. CalendarDateRecords of other calendars are made by the implementation (NonISOCalendarISOToDate). -/
theorem who_makes_records :
    let same (xs ys : List Name) : Bool := xs.length == ys.length && xs.all ys.contains
    same (makersOf n%"ISO Date Record") [n%"CreateISODateRecord"] = true ∧
    same (makersOf n%"Time Record") [n%"CreateTimeRecord", n%"MidnightTimeRecord", n%"NoonTimeRecord"] = true ∧
    same (makersOf n%"ISO Date-Time Record") [n%"CombineISODateAndTimeRecord", n%"TimeValueToISODateTimeRecord"] = true ∧
    same (makersOf n%"ISO Date-Time Parse Record") [n%"ParseISODateTime"] = true ∧
    same (makersOf n%"partial Duration Record") [n%"ToTemporalPartialDurationRecord", n%"ToTemporalDuration"] = true ∧
    same (makersOf n%"Calendar Date Record") [n%"CalendarISOToDate"] = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-year-month-records`, `sec-year-week-record-specification-type`): the operations that make these.
The month of the first is one of twelve by the step that makes it: a remainder of 12, and 1 more. CalendarDateRecords of other calendars have a
Year-Week Record that the implementation makes. -/
theorem who_makes_months_and_weeks :
    makersOf n%"ISO Year-Month Record" = [n%"BalanceISOYearMonth"] ∧ makersOf n%"Year-Week Record" = [n%"ISOWeekOfYear"] := by decide +kernel

end Run.TemporalTest

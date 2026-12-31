import Run.CalendarRunsTest

/-!
# What is between two dates in another calendar

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of it. What is added to a date is in `CalendarSumsTest`. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- What NonISODateUntil gives for two dates in the Hebrew calendar, as one number: the years, the months, the weeks and the days, with two digits for
each. -/
def untilIn (one two : Expr) (unit : Name) : End :=
  let part (f : Name) (factor : Int) : Expr := .prim .mul [.field (var n%"d") f, math factor]
  ends [.let_ 1 n%"d" (.call n%"NonISODateUntil" [str u%"hebrew", one, two, enum unit])]
    (.prim .add [.prim .add [part n%"Years" 1000000, part n%"Months" 10000], .prim .add [part n%"Weeks" 100, part n%"Days" 1]])

/-- spec 003 FR17: one run for each theorem, for the kernel keeps what it has worked out until one ends. -/
theorem a_year_between : untilIn (isoDate 2024 2 10) (isoDate 2025 3 1) n%"year" = .returns (.integer 1000000) := by decide +kernel
theorem two_months_between : untilIn (isoDate 2024 2 10) (isoDate 2024 4 9) n%"month" = .returns (.integer 20000) := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisodateuntil`): what is between 1 Adar I 5784 and 1 Adar 5785 is a year, though it is 13 months,
and 1 Nisan 5784 comes two months behind the first. No field is larger than the largest unit. -/
theorem between_in_a_calendar :
    [untilIn (isoDate 2024 2 10) (isoDate 2025 3 1) n%"year", untilIn (isoDate 2024 2 10) (isoDate 2024 4 9) n%"month"] =
      [.returns (.integer 1000000), .returns (.integer 20000)] := by rw [a_year_between, two_months_between]

end Run.OtherCalendarsTest

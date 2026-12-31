import Run.CalendarRunsTest

/-!
# The reference year of a month and a day

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the year that a month and a day are given. What is out of bounds is in
`CalendarReferenceBoundsTest`. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 003 FR17: one run for each theorem, for the kernel keeps what it has worked out until one ends. In one theorem the five took 7.1 GB. -/
theorem reference_without_a_year : monthDay u%"gregory" [code u%"M02", day 30] = isDate 1972 2 29 := by decide +kernel
theorem reference_with_a_year : monthDay u%"gregory" [year 2001, code u%"M02", day 30] = isDate 1972 2 28 := by decide +kernel
theorem reference_with_an_era : monthDay u%"gregory" [day 30, month 2, eraYear 2003, era u%"ce"] = isDate 1972 2 28 := by decide +kernel
theorem reference_of_a_leap_month : monthDay u%"hebrew" [code u%"M05L", day 10] = isDate 1970 2 16 := by decide +kernel
theorem reference_of_a_rare_day : monthDay u%"hebrew" [code u%"M02", day 30] = isDate 1971 11 18 := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisomonthdaytoisoreferencedate`): the reference year of a month and a day is 1972 where the date
was in it, the last one before with it, and else the first one behind: Adar I was in 1970 and 1973. The examples are the section's. -/
theorem reference_dates :
    [monthDay u%"gregory" [code u%"M02", day 30], monthDay u%"gregory" [year 2001, code u%"M02", day 30],
      monthDay u%"gregory" [day 30, month 2, eraYear 2003, era u%"ce"]] =
      [isDate 1972 2 29, isDate 1972 2 28, isDate 1972 2 28] ∧
    [monthDay u%"hebrew" [code u%"M05L", day 10], monthDay u%"hebrew" [code u%"M02", day 30]] =
      [isDate 1970 2 16, isDate 1971 11 18] := by
  rw [reference_without_a_year, reference_with_a_year, reference_with_an_era, reference_of_a_leap_month, reference_of_a_rare_day]; exact ⟨rfl, rfl⟩

end Run.OtherCalendarsTest

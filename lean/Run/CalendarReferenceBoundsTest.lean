import Run.CalendarRunsTest

/-!
# The reference year of a month and a day that are out of bounds

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of a month and a day whose year is beyond what a date can have, or that no year has. The dates
that are there are in `CalendarReferenceTest`: the kernel takes stock Lean seconds for each. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisomonthdaytoisoreferencedate`): with ~reject~ a day that its month doesn't have throws a *RangeError*, and so does a year that
is beyond the range of dates, though the month and the day would do; the last year in the range doesn't. The examples are the section's. -/
theorem reference_dates_out_of_bounds :
    [monthDay u%"gregory" [code u%"M01", day 32] n%"reject", monthDay u%"gregory" [day 29, month 2, year 2003] n%"reject"] =
      [.throws .rangeError, .throws .rangeError] ∧
    [monthDay u%"gregory" [year 275761, code u%"M01", day 1], monthDay u%"gregory" [year (-271822), code u%"M12", day 31],
      monthDay u%"gregory" [year 275760, code u%"M12", day 3]] =
      [.throws .rangeError, .throws .rangeError, isDate 1972 12 3] := by decide +kernel

end Run.OtherCalendarsTest

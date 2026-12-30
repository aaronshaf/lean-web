import Run.CalendarRunsTest

/-!
# Dates of the Hebrew calendar that aren't there

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of a leap month that a year doesn't have. The other calendars are in `CalendarClampedTest`. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisocalendardatetoiso`): a date that isn't there throws a *RangeError* with ~reject~. With ~constrain~ it is, for a leap month that
the year doesn't have, in the month behind in the Hebrew calendar. -/
theorem clamped_hebrew_dates :
    [toISO u%"hebrew" [year 5782, code u%"M05L", day 3], toISO u%"hebrew" [year 5783, code u%"M05L", day 3],
      toISO u%"hebrew" [year 5783, code u%"M05L", day 3] n%"reject"] =
      [isDate 2022 2 4, isDate 2023 2 24, .throws .rangeError] := by decide +kernel

end Run.OtherCalendarsTest

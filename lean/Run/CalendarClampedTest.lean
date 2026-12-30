import Run.CalendarRunsTest

/-!
# Dates of the Gregorian and of China's calendar that aren't there

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of a day or a month that a year doesn't have. The Hebrew calendar is in `CalendarClampedHebrewTest`. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisocalendardatetoiso`): a date that isn't there throws a *RangeError* with ~reject~. With
~constrain~ the day is the last one of its month; for a leap month that the year doesn't have it is in the month before in China's calendar; and a month beyond the last is the last
one, with the same day. -/
theorem clamped_dates :
    [toISO u%"gregory" [year 2001, code u%"M02", day 31], toISO u%"gregory" [year 2001, code u%"M02", day 31] n%"reject"] =
      [isDate 2001 2 28, .throws .rangeError] ∧
    [toISO u%"chinese" [year 2024, code u%"M02L", day 10], toISO u%"chinese" [year 2024, code u%"M02", day 10]] =
      [isDate 2024 3 19, isDate 2024 3 19] ∧
    [toISO u%"gregory" [year 2001, month 15, day 1], toISO u%"gregory" [year 2001, month 15, day 1] n%"reject"] =
      [isDate 2001 12 1, .throws .rangeError] := by decide +kernel

end Run.OtherCalendarsTest

import Run.CalendarRunsTest

/-!
# Dates of other calendars that aren't there, and sums

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of a day or a month that a year doesn't have, of what is added to a
date, and of what is between two. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-! ## Adding and what is between -/

/-- A Date Duration Record. -/
def lasting (y m w d : Int) : Expr := .mustBeNormal (.call n%"CreateDateDurationRecord" [math y, math m, math w, math d])

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisodateadd`): 30 Adar I 5784 with a year is 29 Adar 5785, or a *RangeError* with ~reject~. -/
theorem adding_in_a_calendar :
    [n%"constrain", n%"reject"].map (fun overflow =>
      dateOf (.call n%"NonISODateAdd" [str u%"hebrew", isoDate 2024 3 10, lasting 1 0 0 0, enum overflow])) =
      [isDate 2025 3 29, .throws .rangeError] := by decide +kernel

/-- What NonISODateUntil gives for two dates in the Hebrew calendar, as one number: the years, the months, the weeks and the days, with two digits for
each. -/
def untilIn (one two : Expr) (unit : Name) : End :=
  let part (f : Name) (factor : Int) : Expr := .prim .mul [.field (var n%"d") f, math factor]
  ends [.let_ 1 n%"d" (.call n%"NonISODateUntil" [str u%"hebrew", one, two, enum unit])]
    (.prim .add [.prim .add [part n%"Years" 1000000, part n%"Months" 10000], .prim .add [part n%"Weeks" 100, part n%"Days" 1]])

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisodateuntil`): what is between 1 Adar I 5784 and 1 Adar 5785 is a year, though it is 13 months,
and 1 Nisan 5784 comes two months behind the first. No field is larger than the largest unit. -/
theorem between_in_a_calendar :
    [untilIn (isoDate 2024 2 10) (isoDate 2025 3 1) n%"year", untilIn (isoDate 2024 2 10) (isoDate 2024 4 9) n%"month"] =
      [.returns (.integer 1000000), .returns (.integer 20000)] := by decide +kernel


/-! ## Months and days that aren't there -/

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisocalendardatetoiso`): a date that isn't there throws a *RangeError* with ~reject~. With
~constrain~ the day is the last one of its month; for a leap month that the year doesn't have it is in the month before in China's calendar, and in
the one behind in the Hebrew one; and a month beyond the last is the last one, with the same day. -/
theorem clamped_dates :
    [toISO u%"gregory" [year 2001, code u%"M02", day 31], toISO u%"gregory" [year 2001, code u%"M02", day 31] n%"reject"] =
      [isDate 2001 2 28, .throws .rangeError] ∧
    [toISO u%"hebrew" [year 5782, code u%"M05L", day 3], toISO u%"hebrew" [year 5783, code u%"M05L", day 3],
      toISO u%"hebrew" [year 5783, code u%"M05L", day 3] n%"reject"] =
      [isDate 2022 2 4, isDate 2023 2 24, .throws .rangeError] ∧
    [toISO u%"chinese" [year 2024, code u%"M02L", day 10], toISO u%"chinese" [year 2024, code u%"M02", day 10]] =
      [isDate 2024 3 19, isDate 2024 3 19] ∧
    [toISO u%"gregory" [year 2001, month 15, day 1], toISO u%"gregory" [year 2001, month 15, day 1] n%"reject"] =
      [isDate 2001 12 1, .throws .rangeError] := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisomonthdaytoisoreferencedate`): the reference year of a month and a day is 1972 where the date
was in it, the last one before with it, and else the first one behind: Adar I was in 1970 and 1973. The examples are the section's. -/
theorem reference_dates :
    [monthDay u%"gregory" [code u%"M01", day 32] n%"reject", monthDay u%"gregory" [day 29, month 2, year 2003] n%"reject"] =
      [.throws .rangeError, .throws .rangeError] ∧
    [monthDay u%"gregory" [code u%"M02", day 30], monthDay u%"gregory" [year 2001, code u%"M02", day 30],
      monthDay u%"gregory" [day 30, month 2, eraYear 2003, era u%"ce"]] =
      [isDate 1972 2 29, isDate 1972 2 28, isDate 1972 2 28] ∧
    [monthDay u%"hebrew" [code u%"M05L", day 10], monthDay u%"hebrew" [code u%"M02", day 30]] =
      [isDate 1970 2 16, isDate 1971 11 18] ∧
    [monthDay u%"gregory" [year 275761, code u%"M01", day 1], monthDay u%"gregory" [year (-271822), code u%"M12", day 31],
      monthDay u%"gregory" [year 275760, code u%"M12", day 3]] =
      [.throws .rangeError, .throws .rangeError, isDate 1972 12 3] := by decide +kernel

end Run.OtherCalendarsTest

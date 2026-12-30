import Run.CalendarRunsTest

/-!
# Temporal in other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the calendars that are not that of ISO 8601: their names, years and
eras, and the days of the week. An example that a sentence gives is one here. Which fields a date needs is in `CalendarFieldsTest`, and dates that aren't
there and sums in `CalendarSumsTest`. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-! ## Names -/

/-- spec 010 FR10, FR12 (`sup-availablecalendars`, `sec-ecma402-calendar-types`): the calendars of the program are the fifteen that there is a rule
for, that of ISO 8601, and the two other names, each of which stands for one of the fifteen. -/
theorem other_names : calendars.length = 18 ∧ others.length = 15 ∧ (others.map (·.units)).all calendars.contains = true ∧
    calendars.filter (fun c => !(others.map (·.units)).contains c) = [u%"ethiopic-amete-alem".units, u%"islamicc".units, u%"iso8601".units] ∧
    (calendars ++ [u%"IslamicC".units]).map (fun c => unitsOf (.mustBeNormal (.call n%"CanonicalizeCalendar" [str (.ofUnits c)]))) =
      (calendars.map fun c => if c == u%"islamicc".units then some u%"islamic-civil".units else if c == u%"ethiopic-amete-alem".units then
        some u%"ethioaa".units else some c) ++
        [some u%"islamic-civil".units] := by decide +kernel

/-! ## Years and eras -/

/-- spec 010 FR10, FR12 (`sup-temporal-calendar-date-records`): the era, the year of the era and the arithmetic year of a date in each calendar are
what CalendarDateEra, CalendarDateEraYear and CalendarDateArithmeticYear give, whose steps go by the tables of eras and of epoch years. -/
theorem years_of_dates : cases.all (fun (c, y, m, d) =>
    let same (f operation : Name) : Cond := .is (.field (var n%"date") f) (.call operation [str c, var n%"iso"])
    ends [.let_ 1 n%"iso" (isoDate y m d), .let_ 2 n%"date" (.call n%"CalendarISOToDate" [str c, var n%"iso"]),
      .assert 3 (.and [same n%"Era" n%"CalendarDateEra", same n%"EraYear" n%"CalendarDateEraYear",
        same n%"Year" n%"CalendarDateArithmeticYear"])] (math 1) == fine) = true := by
  decide +kernel

/-- spec 010 FR10, FR12 (`sec-temporal-calendarsupportsera`, `sec-temporal-calendardatearithmeticyearforerayear`): year 1 of an ~epoch~ era is the
arithmetic year 1, that of a ~negative~ era the year 0, and a larger one is an earlier year; that of an ~offset~ era is its offset. For a date of each
calendar the year of its era leads back to its arithmetic year. -/
theorem years_of_eras :
    ([(u%"gregory", u%"ce", 1), (u%"gregory", u%"ad", 2020), (u%"gregory", u%"bce", 1), (u%"gregory", u%"bc", 5), (u%"japanese", u%"reiwa", 1),
      (u%"japanese", u%"heisei", 31), (u%"ethiopic", u%"aa", 5500), (u%"roc", u%"broc", 1)].map fun (c, e, n) =>
      integerOf (.call n%"CalendarDateArithmeticYearForEraYear" [str c, str e, math n])) =
        [some 1, some 2020, some 0, some (-4), some 2019, some 2019, some 0, some 0] ∧
    cases.all (fun (c, y, m, d) =>
      ends [.let_ 1 n%"date" (.call n%"CalendarISOToDate" [str c, isoDate y m d]),
      .assert 2 (.or [.is (.field (var n%"date") n%"Era") (.lit .undefined),
      .is (.call n%"CalendarDateArithmeticYearForEraYear" [str c, .field (var n%"date") n%"Era",
        .field (var n%"date") n%"EraYear"]) (.field (var n%"date") n%"Year")])] (math 1) == fine) = true := by
  decide +kernel

/-- spec 010 FR10, FR12 (`sup-temporal-calendar-date-records`): the day of the week is that of ISO 8601 in each calendar, and a week has seven days.
No calendar has numbers for its weeks. -/
theorem days_of_the_week : others.all (fun c => [(2024, 2, 29)].all fun (y, m, d) =>
    ends [.let_ 1 n%"iso" (isoDate y m d), .let_ 2 n%"date" (.call n%"CalendarISOToDate" [str c, var n%"iso"]), .assert 3 (.and [
      .is (.field (var n%"date") n%"DayOfWeek") (.call n%"ISODayOfWeek" [var n%"iso"]), .is (.field (var n%"date") n%"DaysInWeek") (math 7),
      .is (.field (.field (var n%"date") n%"WeekOfYear") n%"Week") (.lit .undefined),
        .is (.field (.field (var n%"date") n%"WeekOfYear") n%"Year") (.lit .undefined)])] (math 1) == fine) = true := by
  decide +kernel

end Run.OtherCalendarsTest

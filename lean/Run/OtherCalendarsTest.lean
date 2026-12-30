import Run.CalendarRunsTest

/-!
# Temporal in other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the calendars that are not that of ISO 8601: their names and the days of
the week. An example that a sentence gives is one here. Years are in `CalendarYearsTest` and `CalendarErasTest`, which fields a date needs in `CalendarFieldsTest`, dates that aren't
there in `CalendarClampedTest` and `CalendarReferenceTest`, and sums in `CalendarSumsTest` and `CalendarBetweenTest`: these run beside each other, for the kernel takes stock Lean
seconds for each date. -/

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

/-- spec 010 FR10, FR12 (`sup-temporal-calendar-date-records`): the day of the week is that of ISO 8601 in each calendar, and a week has seven days.
No calendar has numbers for its weeks. -/
theorem days_of_the_week : others.all (fun c => [(2024, 2, 29)].all fun (y, m, d) =>
    ends [.let_ 1 n%"iso" (isoDate y m d), .let_ 2 n%"date" (.call n%"CalendarISOToDate" [str c, var n%"iso"]), .assert 3 (.and [
      .is (.field (var n%"date") n%"DayOfWeek") (.call n%"ISODayOfWeek" [var n%"iso"]), .is (.field (var n%"date") n%"DaysInWeek") (math 7),
      .is (.field (.field (var n%"date") n%"WeekOfYear") n%"Week") (.lit .undefined),
        .is (.field (.field (var n%"date") n%"WeekOfYear") n%"Year") (.lit .undefined)])] (math 1) == fine) = true := by
  decide +kernel

end Run.OtherCalendarsTest

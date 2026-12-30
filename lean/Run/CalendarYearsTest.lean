import Run.CalendarRunsTest

/-!
# The years of dates in other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the era, the year of the era and the arithmetic year of a date. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 010 FR10, FR12 (`sup-temporal-calendar-date-records`): the era, the year of the era and the arithmetic year of a date in each calendar are
what CalendarDateEra, CalendarDateEraYear and CalendarDateArithmeticYear give, whose steps go by the tables of eras and of epoch years. -/
theorem years_of_dates : cases.all (fun (c, y, m, d) =>
    let same (f operation : Name) : Cond := .is (.field (var n%"date") f) (.call operation [str c, var n%"iso"])
    ends [.let_ 1 n%"iso" (isoDate y m d), .let_ 2 n%"date" (.call n%"CalendarISOToDate" [str c, var n%"iso"]),
      .assert 3 (.and [same n%"Era" n%"CalendarDateEra", same n%"EraYear" n%"CalendarDateEraYear",
        same n%"Year" n%"CalendarDateArithmeticYear"])] (math 1) == fine) = true := by
  decide +kernel

end Run.OtherCalendarsTest

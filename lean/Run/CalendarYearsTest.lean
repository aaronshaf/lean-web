import Run.CalendarRunsTest

/-!
# The years of dates in other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the era, the year of the era and the arithmetic year of a date. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-- spec 003 FR17: `cases` in three parts, for the kernel keeps what it has worked out until a proof ends. -/
theorem cases_in_parts : cases = cases.take 9 ++ ((cases.drop 9).take 9 ++ cases.drop 18) := by decide +kernel

/-- What holds of all in each part holds of all. -/
theorem all_in_parts {p : Utf16 × Int × Int × Int → Bool} (h₁ : (cases.take 9).all p = true) (h₂ : ((cases.drop 9).take 9).all p = true)
    (h₃ : (cases.drop 18).all p = true) : cases.all p = true := by
  rw [cases_in_parts, List.all_append, List.all_append, h₁, h₂, h₃]; rfl

/-- spec 010 FR10, FR12 (`sup-temporal-calendar-date-records`): the era, the year of the era and the arithmetic year of a date in each calendar are
what CalendarDateEra, CalendarDateEraYear and CalendarDateArithmeticYear give, whose steps go by the tables of eras and of epoch years. -/
theorem years_of_dates : cases.all (fun (c, y, m, d) =>
    let same (f operation : Name) : Cond := .is (.field (var n%"date") f) (.call operation [str c, var n%"iso"])
    ends [.let_ 1 n%"iso" (isoDate y m d), .let_ 2 n%"date" (.call n%"CalendarISOToDate" [str c, var n%"iso"]),
      .assert 3 (.and [same n%"Era" n%"CalendarDateEra", same n%"EraYear" n%"CalendarDateEraYear",
        same n%"Year" n%"CalendarDateArithmeticYear"])] (math 1) == fine) = true := by
  apply all_in_parts
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Run.OtherCalendarsTest

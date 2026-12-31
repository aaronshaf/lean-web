import Run.CalendarYearsTest

/-!
# The eras of other calendars

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the year of an era, and of the year that it leads back to. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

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
  refine ⟨by decide +kernel, ?_⟩
  apply all_in_parts
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Run.OtherCalendarsTest

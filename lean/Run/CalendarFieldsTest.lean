import Run.CalendarRunsTest

/-!
# Which fields a date of another calendar needs

What the sentences of Temporal and of the proposal "Intl era and monthCode" say of the fields that a program gives, for the calendars that are not that
of ISO 8601. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-! ## Which fields a date needs -/

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisoresolvefields`): what is missing throws a *TypeError*, and what does not go together a
*RangeError*: the cases of the section, one after the other. -/
theorem missing_and_contradicting_fields :
    [resolves u%"gregory" n%"date" [year 2000, month 1], resolves u%"gregory" n%"month-day" [code u%"M01"]] =
      [.throws .typeError, .throws .typeError] ∧
    [resolves u%"gregory" n%"date" [year 2000, code u%"M13", day 1], resolves u%"coptic" n%"date" [year 1736, code u%"M13", day 1],
      resolves u%"gregory" n%"date" [year 2000, code u%"M05L", day 1]] =
      [.throws .rangeError, fine, .throws .rangeError] ∧
    [resolves u%"gregory" n%"date" [year 2000, day 1], resolves u%"gregory" n%"date" [year 2000, month 4, code u%"M05", day 1],
      resolves u%"hebrew" n%"date" [year 5784, month 8, code u%"M07", day 1]] =
      [.throws .typeError, .throws .rangeError, fine] ∧
    [resolves u%"gregory" n%"month-day" [month 5, day 1], resolves u%"gregory" n%"month-day" [year 2000, month 5, day 1],
      resolves u%"gregory" n%"month-day" [era u%"ce", eraYear 2000, month 5, day 1]] =
      [.throws .typeError, fine, fine] ∧
    [resolves u%"gregory" n%"date" [month 1, day 1], resolves u%"gregory" n%"year-month" [month 1],
      resolves u%"gregory" n%"date" [eraYear 5, year 2000, month 1, day 1], resolves u%"gregory" n%"date" [era u%"ce", year 2000, month 1, day 1],
      resolves u%"chinese" n%"date" [month 1, day 1]] =
        [.throws .typeError, .throws .typeError, .throws .typeError, .throws .typeError, .throws .typeError] ∧
    [resolves u%"gregory" n%"date" [era u%"ce", eraYear 5, year 2000, month 1, day 1],
      resolves u%"gregory" n%"date" [era u%"ce", eraYear 2000, year 2000, month 1, day 1],
      resolves u%"gregory" n%"date" [era u%"meiji", eraYear 5, month 1, day 1]] =
      [.throws .rangeError, fine, .throws .rangeError] := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-nonisofieldkeystoignore`): the table of the section, for `gregory`: which fields go when one of these
is known. For `japanese` a day or a month takes the era with it, too, since its eras begin within a year. -/
theorem keys_to_ignore :
    let known := [[n%"era"], [n%"era-year"], [n%"year"], [n%"month"], [n%"month-code"], [n%"day"], [n%"year", n%"month", n%"day"]]
    let has (calendar : Utf16) (keys : List Name) (k : Name) : Bool :=
      ends [.let_ 1 n%"keys" (.call n%"NonISOFieldKeysToIgnore" [str calendar, .list (keys.map enum)]),
        .assert 2 (.contains (var n%"keys") (enum k))] (math 1) == fine
    let all := [n%"era", n%"era-year", n%"year", n%"month", n%"month-code", n%"day"]
    known.map (fun keys => all.filter (has u%"gregory" keys)) =
      [[n%"era", n%"era-year", n%"year"], [n%"era", n%"era-year", n%"year"], [n%"era", n%"era-year", n%"year"], [n%"month", n%"month-code"],
      [n%"month", n%"month-code"], [n%"day"], all] ∧
    all.filter (has u%"japanese" [n%"day"]) = [n%"era", n%"era-year", n%"day"] ∧
      all.filter (has u%"chinese" [n%"year"]) = [n%"year"] := by decide +kernel

end Run.OtherCalendarsTest

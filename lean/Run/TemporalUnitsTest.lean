import Run.TemporalRunsTest

/-!
# Temporal's units, months, calendars and rounding modes

Sentences of Temporal on what its operations take: the units, the codes of months, the calendars and the rounding modes, each against the tables and
the steps of the program. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- What is between the first month and the last one of two years, of which the second is a leap year: the first and the last millisecond of each
month. -/
def firstAndLast : List (Int × Nat) :=
  let day : Int := 86400000
  let year (start : Int) (days : List Int) : List (Int × Nat) := (days.zip (days.drop 1)).zipIdx.flatMap fun ((a, b), i) =>
    [(start + a * day, i), (start + b * day - 1, i)]
  year 0 [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365] ++ year (730 * day) [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366]

/-- spec 010 FR10, FR12 (Temporal, `sec-date-equations`): EpochTimeToMonthInYear counts the months from 0: it is that of January at the epoch, and at
the start and the end of each month of 1970 and 1972. -/
theorem months_count_from_zero : integerOf (.call n%"EpochTimeToMonthInYear" [math 0]) = some 0 ∧
    firstAndLast.length = 48 ∧
      firstAndLast.all (fun (time, month) => integerOf (.call n%"EpochTimeToMonthInYear" [math time]) == some (month : Int)) = true := by
  decide +kernel

/-- Whether each String comes before the next one, by its code units, and none is there twice. -/
def isAscending : List (List Nat) → Bool
  | a :: b :: rest => Prim.lexLe a b && a != b && isAscending (b :: rest)
  | _ => true

/-- The month codes that CreateMonthCode makes, in the order of the months: a leap month comes behind the month that it is called after. -/
def monthCodes : List (List Nat) := (List.range 100).flatMap fun (n : Nat) =>
  let code (isLeap : Bool) : List (List Nat) := (unitsOf (.call n%"CreateMonthCode" [math n, .lit (.bool isLeap)])).toList
  if n = 0 then code true else code false ++ code true

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-month-codes`): the order of month codes as Strings is that of the months, a leap month behind the one
that it is called after, and each is an |MonthCode|: there is one for each month from 1 to 99 and each leap month from 0 to 99. -/
theorem month_codes_are_in_order : monthCodes.length = 199 ∧ isAscending monthCodes = true ∧ monthCodes.all (isText n%"MonthCode" 0) = true ∧
    [u%"M1", u%"M011", u%"m01", u%"M01l", u%"M00", u%"01", u%""].all (fun s => isNone n%"MonthCode" 0 s.units) = true := by decide +kernel

/-- Whether a String is a calendar type in its canonical form: small letters and digits, with hyphens between them. -/
def isCanonical (s : List Nat) : Bool :=
  let isLetter (c : Nat) := (0x61 ≤ c && c ≤ 0x7A) || (0x30 ≤ c && c ≤ 0x39)
  s.all (fun c => isLetter c || c == 0x2D) && s.head?.any isLetter && s.getLast?.any isLetter

/-- spec 010 FR10, FR12 (Temporal, `sec-availablecalendars`, `sec-calendar-types`): the List of calendars is in the order of the Strings, has each one
once and in its canonical form, and has that of ISO 8601. Which others there are is open (docs/open-points.md). -/
theorem calendars_are_in_order : isAscending calendars = true ∧ calendars.all isCanonical = true ∧
    calendars.contains u%"iso8601".units = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-ecmascript-language-types-string-type`): the ASCII-lowercase of a String has a small letter for each of A to
Z, and every other code unit as it was: the first 256, some beyond them, and halves of a pair. -/
theorem ascii_lowercase :
    let s := List.range 256 ++ [0x130, 0x212A, 0xFF21, 0xD801, 0xDC00, 0xDC00]
    (s.map fun c => [c]).all (fun s => unitsOf (.call n%"ASCIILowercase" [.lit (.string (.ofUnits s))]) ==
      some (s.map fun c => if 0x41 ≤ c && c ≤ 0x5A then c + 0x20 else c)) = true ∧
    unitsOf (.call n%"ASCIILowercase" [.lit (.string u%"ISO8601-Zz")]) = some u%"iso8601-zz".units := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-units`): what an operation takes as a unit are the ten values in the first column of the table;
IsCalendarUnit is *true* for three of them, and the column "Category" says for which it is ~date~ and for which ~time~, as TemporalUnitCategory does.
-/
theorem units :
    enumsOf (typeOf n%"IsCalendarUnit" n%"unit") = column n%"table-temporal-units:Value" ∧
    enumsOf (typeOf n%"TemporalUnitCategory" n%"unit") = column n%"table-temporal-units:Value" ∧
    (column n%"table-temporal-units:Value").length = 10 ∧
    (column n%"table-temporal-units:Value").filter (fun x => boolOf (.call n%"IsCalendarUnit" [enum x]) == some true) =
      [n%"year", n%"month", n%"week"] ∧
    (column n%"table-temporal-units:Value").map (fun x => enumOf (.call n%"TemporalUnitCategory" [enum x])) =
      List.replicate 4 (some n%"date") ++ List.replicate 6 (some n%"time") := by decide +kernel

end Run.TemporalTest

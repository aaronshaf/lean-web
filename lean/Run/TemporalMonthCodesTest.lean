import Run.TemporalRunsTest

/-!
# Temporal's month codes and calendars

Sentences of Temporal on the codes of months and the names of calendars: what is one, and in which order they are. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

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

end Run.TemporalTest

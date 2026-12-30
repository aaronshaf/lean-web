import EcmaEngine.Everywhere
import Run.TemporalDatesUnchangedTest
import Run.TemporalMakersTest
import Run.TemporalTimesUnchangedTest

/-!
# Who makes the Records of Temporal, and who changes them

Sentences of Temporal on its Records: that no step changes one, and that the values are valid; which operations make each is in `TemporalMakersTest`. The kernel looks at all
steps of the program with the texts that came after ES2026. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-date-records`, `sec-temporal-time-records`, `sec-temporal-iso-date-time-records`,
`sec-temporal-iso-date-time-parse-records`): once such a Record is made, no step changes it. The steps that set a field with one of these names set
that of a Calendar Fields Record, of a TemporalTimeLike Record, of a Record of a duration or of an object, and the two operations that set a field by
a computed name do so for a Calendar Fields Record. -/
theorem no_step_changes_them :
    onlyOthers [n%"Year", n%"Month", n%"Day"] [n%"Calendar Fields Record"] = true ∧
    onlyOthers [n%"Days", n%"Hour", n%"Minute", n%"Second", n%"Millisecond", n%"Microsecond", n%"Nanosecond"]
      [n%"Calendar Fields Record", n%"TemporalTimeLike Record", n%"partial Duration Record", n%"Date Duration Record", n%"Object"] = true ∧
    onlyOthers [n%"ISODate", n%"Time", n%"TimeZone"] [n%"Calendar Fields Record", n%"Object"] = true ∧
    (settersOfAny == [n%"CalendarMergeFields", n%"PrepareCalendarFields"] || settersOfAny == [n%"PrepareCalendarFields", n%"CalendarMergeFields"]) =
      true :=
  ⟨dates_unchanged, times_unchanged, parts_unchanged, setters_by_computed_names⟩

/-- The names of some aliases, when they are only aliases. -/
def names? : List Expr → Option (List Name)
  | [] => some []
  | .var x :: es => (names? es).map (x :: ·)
  | _ => none

/-- Whether the last step of an algorithm makes a Record, and the step before it asserts that an operation returns *true* for the values that it gives
to these fields. -/
def isChecked (valid : Name) (fs : List Name) (a : Alg) : Bool := match (stepsOf a).reverse with
  | .return_ _ (.record _ gs es) :: .assert _ (.is (.call f args) (.lit (.bool true))) :: _ =>
    Nat.beq f valid && match names? args, names? ((gs.zip es).filterMap fun (g, e) => if fs.contains g then some e else none) with
      | some xs, some ys => xs == ys && gs.filter fs.contains == fs
      | _, _ => false
  | _ => false

/-- Whether an algorithm ends with a Record whose two parts, a date and a time, are the variables `isoDate` and `time`. -/
def hasBothParts (a : Alg) : Bool := match (stepsOf a).getLast? with
  | some (.return_ _ (.record _ fs [.var x, .var y])) => fs == [n%"ISODate", n%"Time"] && Nat.beq x n%"isoDate" && Nat.beq y n%"time"
  | _ => false

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-date-records`, `sec-temporal-time-records`): CreateISODateRecord and CreateTimeRecord assert that
the date and the time are valid, by IsValidISODate and IsValidTime, of the very values that they give to the fields, in the step before that; and
midnight and noon are valid. So every ISO Date Record, every Time Record, and the two that an ISO Date-Time Record has are valid (`who_makes_records`,
`no_step_changes_them`): these have the types of their parts, or are made of the two operations. -/
theorem records_are_valid :
    (later.algs.find? n%"CreateISODateRecord").any (isChecked n%"IsValidISODate" [n%"Year", n%"Month", n%"Day"]) = true ∧
    (later.algs.find? n%"CreateTimeRecord").any (isChecked n%"IsValidTime" [n%"Hour", n%"Minute", n%"Second", n%"Millisecond", n%"Microsecond",
      n%"Nanosecond"]) = true ∧
    [n%"MidnightTimeRecord", n%"NoonTimeRecord"].all (fun x =>
      boolOf (.call n%"IsValidTime" ([n%"Hour", n%"Minute", n%"Second", n%"Millisecond", n%"Microsecond",
      n%"Nanosecond"].map (.field (.call x []) ·))) == some true) = true ∧
    [n%"CombineISODateAndTimeRecord", n%"TimeValueToISODateTimeRecord"].all (fun id => isAlways n%"ISO Date Record" id n%"isoDate" &&
      isAlways n%"Time Record" id n%"time" && (later.algs.find? id).any hasBothParts) = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-date-time-parse-records`): ParseISODateTime asserts that IsValidISODate returns *true* for the
year, the month and the day that it read, and a year that isn't there counts as 0. Year 0 is a leap year as 1972 is, so a day is valid in both or in
none. -/
theorem without_a_year_as_in_1972 :
    let days : List Int := [0, 1, 28, 29, 30, 31, 32]
    integerOf (math 1) [.forEach 1 n%"month" (.list ((List.range 14).map fun (m : Nat) =>
      math m)) [.forEach 2 n%"day" (.list (days.map fun d => math d))
      [.assert 3 (.is (.call n%"IsValidISODate" [math 0, var n%"month", var n%"day"]) (.call n%"IsValidISODate" [math 1972, var n%"month",
        var n%"day"]))]]] = some 1 := by
  decide +kernel

end Run.TemporalTest

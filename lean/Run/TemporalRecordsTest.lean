import EcmaEngine.Everywhere
import Run.TemporalRunsTest

/-!
# Who makes the Records of Temporal, and who changes them

Sentences of Temporal on its Records: which operations make each, that no step changes one, and that the values are valid. The kernel looks at all
steps of the program with the texts that came after ES2026. -/

namespace Run.TemporalTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest

/-- The Records of Temporal that a sentence says something of. -/
def records : List Name :=
    [n%"ISO Date Record", n%"Time Record", n%"ISO Date-Time Record", n%"ISO Date-Time Parse Record", n%"partial Duration Record",
  n%"Calendar Date Record"]

/-- What a step of an algorithm does to Records. -/
inductive Touch where
  /-- It makes a Record of this schema, with these values in the order of the table. -/
  | makes (schema : Name)
  /-- It sets this field of what this alias stands for. -/
  | sets (x f : Name)
  /-- It sets a field by a computed name. -/
  | setsAny
  /-- It sets a field of something that is no alias. -/
  | setsOther
deriving DecidableEq

/-- What an algorithm does to Records. -/
def touches : Look Touch := {
  expr := fun | .record k _ _ => [.makes k] | _ => []
  step := fun
    | .set _ (.field (.var x) f) _ => [.sets x f]
    | .set _ (.field _ _) _ => [.setsOther]
    | .act _ .setFieldNamed _ => [.setsAny]
    | _ => [] }

/-- The algorithms of the program that make a Record of a schema. -/
def makersOf (k : Name) : List Name := (later.algs.toList.filter fun (_, a) => (found touches a).contains (.makes k)).map (·.1)

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-date-records`, `sec-temporal-time-records`, `sec-temporal-iso-date-time-records`,
`sec-temporal-iso-date-time-parse-records`, `sec-temporal-partial-duration-records`, `sec-temporal-calendar-date-records`): the operations that make
these Records. CalendarDateRecords of other calendars are made by the implementation (NonISOCalendarISOToDate). -/
theorem who_makes_records :
    let same (xs ys : List Name) : Bool := xs.length == ys.length && xs.all ys.contains
    same (makersOf n%"ISO Date Record") [n%"CreateISODateRecord"] = true ∧
    same (makersOf n%"Time Record") [n%"CreateTimeRecord", n%"MidnightTimeRecord", n%"NoonTimeRecord"] = true ∧
    same (makersOf n%"ISO Date-Time Record") [n%"CombineISODateAndTimeRecord", n%"TimeValueToISODateTimeRecord"] = true ∧
    same (makersOf n%"ISO Date-Time Parse Record") [n%"ParseISODateTime"] = true ∧
    same (makersOf n%"partial Duration Record") [n%"ToTemporalPartialDurationRecord", n%"ToTemporalDuration"] = true ∧
    same (makersOf n%"Calendar Date Record") [n%"CalendarISOToDate"] = true := by decide +kernel

/-- spec 010 FR10, FR12 (Temporal, `sec-temporal-iso-year-month-records`, `sec-year-week-record-specification-type`): the operations that make these.
The month of the first is one of twelve by the step that makes it: a remainder of 12, and 1 more. CalendarDateRecords of other calendars have a
Year-Week Record that the implementation makes. -/
theorem who_makes_months_and_weeks :
    makersOf n%"ISO Year-Month Record" = [n%"BalanceISOYearMonth"] ∧ makersOf n%"Year-Week Record" = [n%"ISOWeekOfYear"] := by decide +kernel

/-- The algorithms that set a field by a computed name. -/
def settersOfAny : List Name := (later.algs.toList.filter fun (_, a) => (found touches a).contains .setsAny).map (·.1)

/-- The steps that set one of some fields: the algorithm and the alias, or `none` for something that is no alias. -/
def settersOf (fs : List Name) : List (Name × Option Name) := later.algs.toList.flatMap fun (id, a) => (found { step := fun
  | .set _ (.field e f) _ => if fs.contains f then [(id, match e with | .var x => some x | _ => none)] else []
  | _ => [] } a : List (Name × Option Name))

/-- What an expression makes: a Record of a schema, or an object, for `n%"Object"`; the header of an operation says what it returns. -/
def madeBy : Expr → Option Name
  | .record k _ _ => some k
  | .returnIfAbrupt e | .mustBeNormal e => madeBy e
  | .call f _ => if Nat.beq f n%"OrdinaryCreateFromConstructor" then some n%"Object" else (later.algs.find? f).bind fun a => match a.returns with
    | .record k | .either [.completion .normal (.record k), .completion .throw_ .any] => some k
    | _ => none
  | _ => none

/-- Whether an alias of an algorithm only ever stands for a Record of this schema: as its parameter, and wherever it gets a value. -/
def isAlways (k : Name) (id x : Name) : Bool := match later.algs.find? id with
  | none => false
  | some a =>
    let given := a.params.filterMap fun p => if Nat.beq p.name x then some (match p.type with | .record k' => some k' | _ => none) else none
    let found := found { step := fun
      | .let_ _ y e | .set _ (.var y) e => if Nat.beq x y then [madeBy e] else []
      | .forEach _ y _ _ => if Nat.beq x y then [none] else []
      | .lets _ ys _ => if ys.contains x then [none] else []
      | _ => [] } a
    match given ++ found with
    | [] => false
    | ks => ks.all (· == some k)

/-- Whether every step that sets one of these fields sets that of another kind of Record, or of an object. -/
def onlyOthers (fs : List Name) (others : List Name) : Bool := (settersOf fs).all fun
  | (id, some x) => others.any fun k => isAlways k id x
  | (_, none) => false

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
      true := by
  decide +kernel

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

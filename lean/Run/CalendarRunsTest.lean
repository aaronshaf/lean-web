import EcmaEngine.CalendarsTest
import Run.TemporalRunsTest

/-!
# Temporal in other calendars, in the kernel

How the tests run the steps of Temporal and of the proposal "Intl era and monthCode" for the calendars that are not that of ISO 8601, with those of
`EcmaEngine.Calendars` as the implementation's answers. -/

namespace Run.OtherCalendarsTest

open Ecma Ecma.Notation Machine EcmaEngine Everywhere EcmaEngine.Test EcmaEngine.StepsTest TemporalTest

/-! ## Runs -/

/-- A String. -/
def str (s : Utf16) : Expr := .lit (.string s)
def unset : Expr := enum n%"unset"

/-- The names of the calendars that are not that of ISO 8601, each once. -/
def others : List Utf16 := Calendars.ruleOf.table.map (·.1)

/-- An ISO Date Record. -/
def isoDate (y m d : Int) : Expr := .call n%"CreateISODateRecord" [math y, math m, math d]

/-- A Record with some of the fields of its table, and all others ~unset~. -/
def record (schema : Name) (known : List (Name × Expr)) : Expr :=
  let all := ((later.members.find? schema).getD []).map (·.name)
  .record schema all (all.map fun f => (known.lookup f).getD unset)
def fieldsOf (known : List (Name × Expr)) : Expr := record n%"Calendar Fields Record" known

/-- The syntax-directed operations that reading the number of a month code calls. Their rules call RoundMVResult. -/
def operations : List Name := [n%"StringNumericValue", n%"MV"]

/-- How some steps end that return the value of _e_, with all that they call. -/
def ends (steps : List Notation.Step) (e : Expr) : End :=
  let main := StepsTest.main steps e
  let algs := .ofEntries (withCalled 600 (n%"RoundMVResult" :: found callsIn main) [(main.id, main)])
  let sdos := .ofEntries (operations.filterMap fun f => (later.sdos.find? f).map (f, ·))
  let P := lower { algs, sdos, tables := later.tables, productions := later.productions } EcmaParse.Es2026.AnnexB.Next.Later.edition.ops
  match start P onlyAnswers n%"Main" [] () with
  | .error _ => .stops
  | .ok c => match run 300000 P onlyAnswers c [] with
    | .done (.completion t v _) c _ => match Nat.beq t n%"throw" with
      | true => .throws (what c.store v)
      | false => .returns (what c.store v)
    | _ => .stops

/-- Three small integers as one: a date, or the year, the ordinal month and the day of a Calendar Date Record. -/
def packed (y m d : Int) : Int := y * 10000 + m * 100 + d

/-- How an operation ends that gives an ISO Date Record: the date as one number. -/
def dateOf (e : Expr) (before : List Notation.Step := []) : End :=
  ends (before ++ [.let_ 90 n%"date" (.returnIfAbrupt e)]) (.prim .add [.prim .add [.prim .mul [.field (var n%"date") n%"Year", math 10000],
    .prim .mul [.field (var n%"date") n%"Month", math 100]], .field (var n%"date") n%"Day"])

def isDate (y m d : Int) : End := .returns (.integer (packed y m d))

/-- What NonISOCalendarDateToISO gives for a calendar, with the fields that a program gave. -/
def toISO (calendar : Utf16) (known : List (Name × Expr)) (overflow : Name := n%"constrain") : End :=
  dateOf (.call n%"NonISOCalendarDateToISO" [str calendar, var n%"fields", enum overflow])
    [.let_ 80 n%"fields" (fieldsOf known),
      .perform 81 (.returnIfAbrupt (.call n%"NonISOResolveFields" [str calendar, var n%"fields", enum n%"date"]))]

/-- The same for a month and a day. -/
def monthDay (calendar : Utf16) (known : List (Name × Expr)) (overflow : Name := n%"constrain") : End :=
  dateOf (.call n%"NonISOMonthDayToISOReferenceDate" [str calendar, var n%"fields", enum overflow])
    [.let_ 80 n%"fields" (fieldsOf known),
      .perform 81 (.returnIfAbrupt (.call n%"NonISOResolveFields" [str calendar, var n%"fields", enum n%"month-day"]))]

/-- What NonISOResolveFields throws. -/
def resolves (calendar : Utf16) (type : Name) (known : List (Name × Expr)) : End :=
  ends [.let_ 80 n%"fields" (fieldsOf known),
    .perform 81 (.returnIfAbrupt (.call n%"NonISOResolveFields" [str calendar, var n%"fields", enum type]))] (math 1)

def year (n : Int) : Name × Expr := (n%"Year", math n)
def month (n : Int) : Name × Expr := (n%"Month", math n)
def day (n : Int) : Name × Expr := (n%"Day", math n)
def code (s : Utf16) : Name × Expr := (n%"MonthCode", str s)
def era (s : Utf16) : Name × Expr := (n%"Era", str s)
def eraYear (n : Int) : Name × Expr := (n%"EraYear", math n)
def fine : End := .returns (.integer 1)

/-- A date of our time in each calendar, one before year 1 for those with an era that goes back from there, and dates on which something begins or
ends. -/
def cases : List (Utf16 × Int × Int × Int) := others.map (·, 2024, 2, 29) ++
  [(u%"gregory", 0, 12, 31), (u%"japanese", 0, 12, 31), (u%"japanese", 1872, 12, 31), (u%"japanese", 1873, 1, 1), (u%"japanese", 2019, 5, 1),
    (u%"roc", 1911, 12, 31), (u%"ethiopic", 8, 8, 26), (u%"ethiopic", 8, 8, 27), (u%"islamic-civil", 622, 7, 18), (u%"islamic-tbla", 622, 7, 18),
    (u%"chinese", 1899, 12, 31), (u%"hebrew", -271821, 4, 19)]

end Run.OtherCalendarsTest

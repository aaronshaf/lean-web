import EcmaEngine.Calendars.Hebrew
import EcmaEngine.Calendars.Published
import EcmaEngine.Store

/-!
# Dates in fifteen calendars

What Temporal and ECMA-402 leave to an implementation about calendars, as the proposal "Intl era and monthCode" describes it: the rule of each
calendar by its name (`ruleOf`), the era of a date, and what the operations ask of a calendar (`answer`). The steps of the proposal are generated;
these are the places where it says that the implementation knows. -/

namespace EcmaEngine.Calendars

open Ecma Ecma.Calendar

/-- The rule of a calendar, by its canonical name. -/
def ruleOf (calendar : List Nat) : Option Rule :=
  (table.find? fun x => x.1.units == calendar).map (·.2)
where
  /-- The fifteen that are not that of ISO 8601. -/
  table : List (Utf16 × Rule) :=
    [(u%"buddhist", buddhist), (u%"chinese", chinese), (u%"coptic", coptic), (u%"dangi", dangi), (u%"ethioaa", ethioaa), (u%"ethiopic", ethiopic),
    (u%"gregory", gregory), (u%"hebrew", hebrew), (u%"indian", indian), (u%"islamic-civil", islamicCivil), (u%"islamic-tbla", islamicTbla),
    (u%"islamic-umalqura", islamicUmalqura), (u%"japanese", japanese), (u%"persian", persian), (u%"roc", roc)]

/-! ## Eras -/

/-- Eras that begin on a day: from there on the year is counted from the one with that number. -/
structure EraStart where
  day : Int
  name : Utf16
  /-- The year of the calendar that is year 1 of the era. -/
  yearOne : Int
deriving DecidableEq, Repr

/-- The eras of Japan since its calendar is that of ISO 8601, the last one first: Reiwa from 1 May 2019, Heisei from 8 January 1989, Showa from 25
December 1926, Taisho from 30 July 1912, and Meiji, which began on 23 October 1868 and is used here from 1 January 1873 on
(`sec-ecma402-calendar-types`). -/
def erasOfJapan : List EraStart :=
    [⟨18017, u%"reiwa", 2019⟩, ⟨6947, u%"heisei", 1989⟩, ⟨-15713, u%"showa", 1926⟩, ⟨-20974, u%"taisho", 1912⟩, ⟨-35428, u%"meiji", 1868⟩]

/-- The era of a day in a year, and its year there; `none` for a calendar without eras. An era that goes back from year 1 has year 1 for the year 0.
-/
def eraOf (calendar : List Nat) (day year : Int) : Option (Utf16 × Int) :=
  let split (before after : Utf16) : Option (Utf16 × Int) := if 1 ≤ year then some (after, year) else some (before, 1 - year)
  let is (names : List Utf16) : Bool := names.any fun name => name.units == calendar
  match erasOfJapan.find? fun era => decide (era.day ≤ day) && is [u%"japanese"] with
  | some era => some (era.name, year - era.yearOne + 1)
  | none =>
    if is [u%"buddhist"] then some (u%"be", year)
    else if is [u%"coptic", u%"hebrew"] then some (u%"am", year)
    else if is [u%"ethioaa"] then some (u%"aa", year)
    else if is [u%"ethiopic"] then if 1 ≤ year then some (u%"am", year) else some (u%"aa", year + 5500)
    else if is [u%"gregory", u%"japanese"] then split u%"bce" u%"ce"
    else if is [u%"indian"] then some (u%"shaka", year)
    else if is [u%"islamic-civil", u%"islamic-tbla", u%"islamic-umalqura"] then split u%"bh" u%"ah"
    else if is [u%"persian"] then some (u%"ap", year)
    else if is [u%"roc"] then split u%"broc" u%"roc"
    else none

/-! ## Dates of ISO 8601 -/

/-- The day of a date of ISO 8601, whose month counts from 1. -/
def dayOfISO (year month day : Int) : Int := monthStart year (month - 1).toNat + day - 1

/-! ## What the operations ask -/

/-- The code of a month: `M` and two digits, with an `L` behind them for a leap month. -/
def codeOf (m : Month) : List Nat := [0x4D, 0x30 + m.number / 10, 0x30 + m.number % 10] ++ if m.isLeap then [0x4C] else []

/-- Whether a year has a month with this code. -/
def hasCode (C : Rule) (year : Int) (code : List Nat) : Bool := (C.months year).any fun m => codeOf m == code

/-- How many days a month with this code can have at most, in the 400 years before 1970 and the 400 behind it: each kind of year that a calendar has
comes in there. -/
def mostDays (C : Rule) (code : List Nat) : Nat := go 800 (C.yearOf 0 - 400) 0
where
  go : (count : Nat) → (year : Int) → (most : Nat) → Nat
    | 0, _, most => most
    | n + 1, year, most => go n (year + 1) (((C.months year).find? fun m => codeOf m == code).elim most fun m => max most m.days)

/-- A mathematical value, a String. -/
def math (n : Int) : Val sorts := .math (.int n)
def str (units : List Nat) : Val sorts := .str (Text.ofUnits units)

/-- The three fields of an ISO Date Record, as integers. -/
def dateIn (σ : Store) (r : Ref) : Option (Int × Int × Int) :=
  match σ.field r n%"Year", σ.field r n%"Month", σ.field r n%"Day" with
  | .math (.int y), .math (.int m), .math (.int d) => some (y, m, d)
  | _, _, _ => none

/-- An ISO Date Record for a day. -/
def isoDate (σ : Store) (day : Int) : Val sorts × Store :=
  match dateOfDay day with
  | (y, m, d) => match σ.alloc n%"ISO Date Record" [(n%"Year", math y), (n%"Month", math (m + 1)), (n%"Day", math d)] with
    | (r, σ) => (.record r, σ)

/-- The Calendar Date Record of a day (`table-temporal-calendar-date-record-fields`). None of the calendars numbers its weeks. -/
def calendarDate (calendar : List Nat) (C : Rule) (day : Int) (σ : Store) : Val sorts × Store :=
  let p := C.partsOf day
  let era := eraOf calendar day p.year
  match σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)] with
  | (week, σ) =>
    match σ.alloc n%"Calendar Date Record" [
      (n%"Era", match era with | some (name, _) => str name.units | none => .undefined),
      (n%"EraYear", match era with | some (_, year) => math year | none => .undefined),
      (n%"Year", math p.year), (n%"Month", math p.month), (n%"MonthCode", str (codeOf p.named)), (n%"Day", math p.day),
        (n%"DayOfWeek", math p.dayOfWeek),
      (n%"DayOfYear", math p.dayOfYear), (n%"WeekOfYear", .record week), (n%"DaysInWeek", math 7), (n%"DaysInMonth", math p.daysInMonth),
      (n%"DaysInYear", math p.daysInYear), (n%"MonthsInYear", math p.monthsInYear), (n%"InLeapYear", .bool p.isInLeapYear)] with
    | (r, σ) => (.record r, σ)

/-- The answer to an operation that a text leaves to the implementation, by its name: `none` when it is not about calendars. The first argument of
each is the calendar. -/
def answer (operation : Name) (args : List (Val sorts)) (σ : Store) : Option (Except Name (Val sorts × Store)) :=
  match args with
  | .str calendar :: rest => match ruleOf calendar.units with
    | none => none
    | some C => match rest with
      | [.record r] => match dateIn σ r with
        | none => none
        | some (y, m, d) =>
          let day := dayOfISO y m d
          let year := C.yearOf day
          if Nat.beq operation n%"NonISOCalendarISOToDate" then some (.ok (calendarDate calendar.units C day σ))
          else if Nat.beq operation n%"EraOfDate" then
            some (.ok (match eraOf calendar.units day year with | some (name, _) => str name.units | none => .undefined, σ))
          else if Nat.beq operation n%"EraYearOfDate" then
            some (.ok (match eraOf calendar.units day year with | some (_, year) => math year | none => .undefined, σ))
          else if Nat.beq operation n%"FirstDayOfYearWith" then some (.ok (isoDate σ (C.first year)))
          else none
      | [.math (.int y), .str code] => if Nat.beq operation n%"HasLeapMonth" then some (.ok (.bool (hasCode C y code.units), σ)) else none
      | [.math (.int y)] =>
        -- The calendar year that begins in an ISO year: the one of its last day began there, or a year has no first day in it.
        if Nat.beq operation n%"FirstDayOfYearIn" then some (.ok (isoDate σ (C.first (C.yearOf (dayOfISO y 12 31))))) else none
      | [.record r, .record r'] => match dateIn σ r, dateIn σ r' with
        | some (y, m, d), some (y', m', d') =>
          if Nat.beq operation n%"WholeYearsBetween" then some (.ok (math (C.yearOf (dayOfISO y' m' d') - C.yearOf (dayOfISO y m d)), σ)) else none
        | _, _ => none
      | [.math (.int y), .math (.int m), .math (.int d)] =>
        if Nat.beq operation n%"ISODateInCalendar" then
          some (.ok (match if 1 ≤ m ∧ 1 ≤ d then C.dayOf? { year := y, month := m.toNat, day := d.toNat } else none with
            | some day => isoDate σ day
            | none => (.enum n%"none", σ)))
        else none
      | [.str code] => if Nat.beq operation n%"MostDaysInMonth" then some (.ok (math (mostDays C code.units), σ)) else none
      | _ => none
  | _ => none

/-- spec 010 FR10: each of the fifteen is lawful, so a day is one date in it and a date is one day (`Rule.Lawful.dayOf_dateOf`,
`Rule.Lawful.dateOf_dayOf`). -/
theorem ruleOf_lawful : ∀ x ∈ ruleOf.table, x.2.Lawful := by
  simp only [ruleOf.table, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨gregorian_lawful _, chinese_lawful, alexandrian_lawful _ _, dangi_lawful, alexandrian_lawful _ _, alexandrian_lawful _ _,
    gregorian_lawful _, hebrew_lawful, indian_lawful,
    tabular_lawful _, tabular_lawful _, islamicUmalqura_lawful, gregorian_lawful _, persian_lawful, gregorian_lawful _⟩

end EcmaEngine.Calendars

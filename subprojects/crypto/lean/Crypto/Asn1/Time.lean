import Crypto.Asn1.Lexical

/-!
# The values of TIME

X.680, 38: dates, times of a day, both together, intervals and recurring intervals, with the properties that a value has (Table 6) and how each
of its components is written (Table 7), and 51.10 to 51.13: the constraints that are only for them. A property is a function of the value here,
and what is written is one of the forms that Table 7 has for these properties.

A comment names a sentence of X.680 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Values -/

/-- Which clock a time is by: the one of the place, UTC, or the one of the place with its distance from UTC in minutes (X.680, 38.2.1, Local-or-UTC). -/
inductive Zone where
  | «local» | utc | difference (minutes : Int)
deriving Repr, DecidableEq, Inhabited

/-- A date in one of seven scales (X.680, 38.2.1, Date). -/
inductive Date where
  | century (century : Int)
  | year (year : Int)
  | month (year : Int) (month : Nat)
  | day (year : Int) (month day : Nat)
  /-- The day of a year by its number. -/
  | ordinal (year : Int) (day : Nat)
  | week (year : Int) (week : Nat)
  | weekDay (year : Int) (week day : Nat)
deriving Repr, DecidableEq, Inhabited

/-- A time of day to an accuracy that it says: hours, minutes or seconds, and digits of a fraction of the last of them. Hour 24 is midnight at the
end of a day, which is another value than midnight at the start of the next one (X.680, 38.2.1, Time and Midnight; 38.2.2). -/
structure Clock where
  hour : Nat
  minute : Option Nat := none
  second : Option Nat := none
  fraction : List Nat := []
  zone : Zone := .local
deriving Repr, DecidableEq, Inhabited

/-- A date, a time of day, or both. -/
inductive Point where
  | date (own : Date)
  | clock (own : Clock)
  | both (date : Date) (clock : Clock)
deriving Repr, DecidableEq, Inhabited

/-- A length of time by its components, and digits of a fraction of the last one (X.680, 38.2.3 and 38.3.6). -/
structure Duration where
  years : Option Nat := none
  months : Option Nat := none
  weeks : Option Nat := none
  days : Option Nat := none
  hours : Option Nat := none
  minutes : Option Nat := none
  seconds : Option Nat := none
  fraction : List Nat := []
deriving Repr, DecidableEq, Inhabited

/-- An interval by its two ends, by its length, or by one end and its length (X.680, 38.2.1, Interval-type). -/
inductive Interval where
  | ends (first last : Point)
  | length (own : Duration)
  | from (first : Point) (own : Duration)
  | to (own : Duration) (last : Point)
deriving Repr, DecidableEq, Inhabited

/-- A value of TIME (X.680, 3.8.80 and 38.2.1, Basic). `times` is how often an interval comes again, none when nothing limits it. -/
inductive Time where
  | point (own : Point)
  | interval (own : Interval)
  | recurring (times : Option Nat) (own : Interval)
deriving Repr, DecidableEq, Inhabited

/-! ## Which dates and times there are -/

/-- The years with a day more, in the Gregorian calendar and before it began. -/
def isLeap (year : Int) : Bool :=
  year % 4 = 0 && (year % 100 != 0 || year % 400 = 0)

def daysOf (year : Int) (month : Nat) : Nat :=
  if month = 2 then if isLeap year then 29 else 28 else if [4, 6, 9, 11].contains month then 30 else 31

/-- The day of the week of the first of January, 0 for Sunday, in the Gregorian calendar and before it began. -/
def firstWeekday (year : Int) : Int :=
  let y := year - 1
  (1 + 5 * (y % 4) + 4 * (y % 100) + 6 * (y % 400)) % 7

/-- How many weeks a year has by ISO 8601: 53 when it begins on a Thursday, or on a Wednesday in a leap year, and else 52 (X.680, 38.2.1, Date, with ISO 8601,
4.1.4). -/
def weeksOf (year : Int) : Nat :=
  if firstWeekday year = 4 || isLeap year && firstWeekday year = 3 then 53 else 52

def Date.isValid : Date → Bool
  | .century _ | .year _ => true
  | .month _ m => 1 ≤ m && m ≤ 12
  | .day y m d => 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysOf y m
  | .ordinal y d => 1 ≤ d && d ≤ if isLeap y then 366 else 365
  | .week y w => 1 ≤ w && w ≤ weeksOf y
  | .weekDay y w d => 1 ≤ w && w ≤ weeksOf y && 1 ≤ d && d ≤ 7

/-- Hours up to 24, with nothing behind that; minutes with an hour, seconds with a minute, 60 of them where a second is put in; and at most 15
hours between local time and UTC (X.680, 38.2.1, Local-or-UTC). -/
def Clock.isValid (own : Clock) : Bool :=
  own.hour ≤ 24 && own.minute.all (· < 60) && own.second.all (· ≤ 60) && (own.minute.isSome || own.second.isNone) &&
    (own.hour < 24 || own.minute.all (· = 0) && own.second.all (· = 0) && own.fraction.all (· = 0)) &&
    match own.zone with
    | .difference minutes => minutes.natAbs ≤ 15 * 60
    | _ => true

def Point.isValid : Point → Bool
  | .date own => own.isValid
  | .clock own => own.isValid
  -- A date with a time of day is a whole one (X.680, 38.2.1, Date-Time, with ISO 8601, 4.3).
  | .both day time => day.isValid && time.isValid && match day with
    | .day .. | .ordinal .. | .weekDay .. => true
    | _ => false

/-- The components that a duration has, the largest first. -/
def Duration.parts (own : Duration) : List (Char × Option Nat) :=
  [('Y', own.years), ('M', own.months), ('W', own.weeks), ('D', own.days), ('H', own.hours), ('m', own.minutes), ('S', own.seconds)]

/-- One component at least, and no other beside weeks (X.680, 38.2.3, sentence 5 and note 2; 38.4.4.3, note 1). -/
def Duration.isValid (own : Duration) : Bool :=
  let there := own.parts.filter (·.2.isSome)
  !there.isEmpty && (own.weeks.isNone || there.length = 1)

/-! ## Properties: Table 6 -/

/-- How many digits a number has, two at least. -/
def digitCount (n : Nat) : Nat :=
  (Nat.toDigits 10 n).length

/-- The setting of Year: `Basic` from 1582 to 9999, `Proleptic` from 0 on, `Negative` from −9999 on, and `L5`, `L6` and so on by the digits of
others. A century counts by its hundreds: from 15 to 99, from 0 on, from −99 on, and `L5` with three digits (X.680, 38.2.1, Year). -/
def yearSetting (isCentury : Bool) (year : Int) : String :=
  let digits := digitCount year.natAbs + if isCentury then 2 else 0
  if 4 < digits then s!"L{digits}"
  else if year < 0 then "Negative"
  else if (if isCentury then 15 else 1582) ≤ year then "Basic" else "Proleptic"

def Date.setting : Date → String
  | .century _ => "C"
  | .year _ => "Y"
  | .month .. => "YM"
  | .day .. => "YMD"
  | .ordinal .. => "YD"
  | .week .. => "YW"
  | .weekDay .. => "YWD"

def Date.yearSetting : Date → String
  | .century own => Asn1.yearSetting true own
  | .year own | .month own _ | .day own .. | .ordinal own _ | .week own _ | .weekDay own .. => Asn1.yearSetting false own

/-- `H`, `HM` or `HMS`, and with a fraction an `F` and how many digits it has (X.680, 38.2.1, Time). -/
def Clock.setting (own : Clock) : String :=
  (if own.second.isSome then "HMS" else if own.minute.isSome then "HM" else "H") ++
    if own.fraction.isEmpty then "" else s!"F{own.fraction.length}"

def Zone.setting : Zone → String
  | .local => "L"
  | .utc => "Z"
  | .difference _ => "LD"

/-- `Start` or `End` for midnight at either end of a day (X.680, 38.2.1, Midnight). -/
def Clock.midnight? (own : Clock) : Option String :=
  if own.hour = 24 then some "End"
  else if own.hour = 0 && own.minute.all (· = 0) && own.second.all (· = 0) && own.fraction.all (· = 0) then some "Start" else none

def Point.setting : Point → String
  | .date _ => "Date"
  | .clock _ => "Time"
  | .both .. => "Date-Time"

def Point.date? : Point → Option Date
  | .date own | .both own _ => some own
  | .clock _ => none

def Point.clock? : Point → Option Clock
  | .clock own | .both _ own => some own
  | .date _ => none

/-- `SE`, `D`, `SD` or `DE` (X.680, 38.2.1, Interval-type). -/
def Interval.setting : Interval → String
  | .ends .. => "SE"
  | .length _ => "D"
  | .from .. => "SD"
  | .to .. => "DE"

/-- The ends that an interval has. -/
def Interval.points : Interval → List Point
  | .ends first last => [first, last]
  | .length _ => []
  | .from first _ => [first]
  | .to _ last => [last]

def Time.interval? : Time → Option Interval
  | .point _ => none
  | .interval own | .recurring _ own => some own

/-- The dates and times in a value. An interval has the same properties at both of its ends (X.680, 38.2.1, SE-point), so that the first one says
which. -/
def Time.points : Time → List Point
  | .point own => [own]
  | .interval own | .recurring _ own => own.points

/-- The setting of a property that a value has, or none when it does not have the property (X.680, 38.2.1 with Table 6). -/
def Time.setting? (own : Time) (property : String) : Option String :=
  match property with
  | "Basic" => some (match own with
    | .point own => own.setting
    | .interval _ => "Interval"
    | .recurring .. => "Rec-Interval")
  | "Date" => own.points.head?.bind fun own => own.date?.map Date.setting
  | "Year" => own.points.head?.bind fun own => own.date?.map Date.yearSetting
  | "Time" => own.points.head?.bind fun own => own.clock?.map Clock.setting
  | "Local-or-UTC" => own.points.head?.bind fun own => own.clock?.map fun own => own.zone.setting
  | "Interval-type" => own.interval?.map Interval.setting
  | "SE-point" => own.interval?.bind fun own => own.points.head?.map Point.setting
  | "Recurrence" => match own with
    | .recurring none _ => some "Unlimited"
    | .recurring (some times) _ => some s!"R{digitCount times}"
    | _ => none
  | "Midnight" => own.points.findSome? fun own => own.clock?.bind Clock.midnight?
  | _ => none

/-- Whether both ends of an interval have the same format: only one setting says it for both (X.680, 38.2.1, SE-point with its note, and the
notes to Year, Time and Local-or-UTC). A difference from UTC can be another one at the end. -/
def Interval.isEven : Interval → Bool
  | .ends first last => ["Basic", "Date", "Year", "Time", "Local-or-UTC"].all fun name =>
      (Time.point first).setting? name == (Time.point last).setting? name
  | _ => true

def Interval.isValid (own : Interval) : Bool :=
  own.isEven && own.points.all Point.isValid && match own with
    | .length own | .from _ own | .to own _ => own.isValid
    | .ends .. => true

def Time.isValid : Time → Bool
  | .point own => own.isValid
  | .interval own | .recurring _ own => own.isValid

/-! ## How a value is written: Table 7 and 38.3.6 -/

/-- Digits of a number, as many as asked for at least. -/
def padded (count n : Nat) : String :=
  let digits := Nat.toDigits 10 n
  String.ofList (List.replicate (count - digits.length) '0' ++ digits)

/-- A year or a century: four or two digits, and a sign with more digits or below zero (X.680, 38.3.3, Table 7, year component). -/
def writeYear (count : Nat) (year : Int) : String :=
  (if year < 0 then "-" else if count < digitCount year.natAbs then "+" else "") ++ padded count year.natAbs

/-- The year with `C` behind a century, `-MM`, `-Www`, and the day as `-DD`, `-DDD` or `-D` (X.680, 38.3.3, Table 7). -/
def Date.write : Date → String
  | .century own => writeYear 2 own ++ "C"
  | .year own => writeYear 4 own
  | .month y m => s!"{writeYear 4 y}-{padded 2 m}"
  | .day y m d => s!"{writeYear 4 y}-{padded 2 m}-{padded 2 d}"
  | .ordinal y d => s!"{writeYear 4 y}-{padded 3 d}"
  | .week y w => s!"{writeYear 4 y}-W{padded 2 w}"
  | .weekDay y w d => s!"{writeYear 4 y}-W{padded 2 w}-{d}"

def writeFraction (digits : List Nat) : String :=
  if digits.isEmpty then "" else "." ++ String.join (digits.map toString)

/-- Nothing, `Z`, or a sign with hours, and minutes where the difference is no number of whole hours (X.680, 38.3.3, Table 7, time difference
component). -/
def Zone.write : Zone → String
  | .local => ""
  | .utc => "Z"
  | .difference minutes =>
    let n := minutes.natAbs
    (if minutes < 0 then "-" else "+") ++ padded 2 (n / 60) ++ if n % 60 = 0 then "" else s!":{padded 2 (n % 60)}"

/-- `hh`, `:mm`, `:ss`, the fraction and the zone (X.680, 38.3.3, Table 7). -/
def Clock.write (own : Clock) (withZone : Bool := true) : String :=
  padded 2 own.hour ++ (own.minute.elim "" fun n => s!":{padded 2 n}") ++ (own.second.elim "" fun n => s!":{padded 2 n}") ++
    writeFraction own.fraction ++ if withZone then own.zone.write else ""

/-- Date and time with a `T` between them (X.680, 38.3.3, Table 7, hours component). -/
def Point.write (withZone : Bool := true) : Point → String
  | .date own => own.write
  | .clock own => own.write withZone
  | .both day time => day.write ++ "T" ++ time.write withZone

/-- `P`, then years, months, weeks and days with their letters, and behind a `T` hours, minutes and seconds; the last one has the fraction (X.680,
38.3.6). -/
def Duration.write (own : Duration) : String :=
  let there := own.parts.filterMap fun (letter, n) => n.map fun n => (letter, n)
  let one (isLast : Bool) : Char × Nat → String := fun (letter, n) =>
    toString n ++ (if isLast then writeFraction own.fraction else "") ++ letter.toUpper.toString
  let write (all : List (Char × Nat)) (isLast : Bool) : String :=
    String.join ((all.zipIdx).map fun (part, i) => one (isLast && i + 1 = all.length) part)
  let dates := there.filter fun (letter, _) => "YMWD".toList.contains letter
  let clocks := there.filter fun (letter, _) => "HmS".toList.contains letter
  "P" ++ write dates clocks.isEmpty ++ if clocks.isEmpty then "" else "T" ++ write clocks true

/-- The two parts with a stroke between them; the end leaves out a difference from UTC that is the same as at the start (X.680, 38.3.3, Table 7,
time interval and end point component; X.690, 11.9.1 c). -/
def Interval.write : Interval → String
  | .ends first last =>
    let isSame := match first.clock?.map (·.zone), last.clock?.map (·.zone) with
      | some (.difference a), some (.difference b) => a == b
      | _, _ => false
    first.write ++ "/" ++ last.write !isSame
  | .length own => own.write
  | .from first own => first.write ++ "/" ++ own.write
  | .to own last => own.write ++ "/" ++ last.write

/-- What a `tstring` or `xmltstring` has for a value: the components in their order, one behind the other (X.680, 38.3.1, 38.3.4 and 38.3.5), and
before a recurring interval `R`, how often, and a stroke (X.680, 38.3.3, Table 7, recurring time intervals). -/
def Time.write : Time → String
  | .point own => own.write
  | .interval own => own.write
  | .recurring times own => "R" ++ (times.elim "" toString) ++ "/" ++ own.write

/-! ## Reading -/

/-- Digits here, exactly so many. -/
def takeDigits (count : Nat) (text : List Char) : Option (Nat × List Char) :=
  let own := text.take count
  if own.length = count && own.all Char.isDigit then some (own.foldl (fun n c => 10 * n + (c.toNat - 48)) 0, text.drop count) else none

/-- All digits here, one at least. -/
def takeNumber (text : List Char) : Option (Nat × List Char) :=
  let own := text.takeWhile Char.isDigit
  if own.isEmpty then none else takeDigits own.length text

/-- A decimal sign, a comma or a full stop, with the digits behind it (X.680, 38.3.3, Table 7, decimal fraction; 38.3.6.12). -/
def takeFraction (text : List Char) : Option (List Nat × List Char) :=
  match text with
  | c :: rest =>
    if c == '.' || c == ',' then
      let own := rest.takeWhile Char.isDigit
      if own.isEmpty then none else some (own.map fun c => c.toNat - 48, rest.drop own.length)
    else some ([], text)
  | [] => some ([], [])

/-- A date from here on. A year has a sign only where it needs one, and no digit more than it needs. -/
def takeDate (text : List Char) : Option (Date × List Char) := do
  let (sign, rest) := match text with
    | '-' :: rest => (some true, rest)
    | '+' :: rest => (some false, rest)
    | _ => (none, text)
  let digits := rest.takeWhile Char.isDigit
  let (n, rest) ← takeNumber rest
  let year : Int := if sign == some true then -(n : Int) else n
  let isWritten (count : Nat) : Bool :=
    digits.length = max count (digitCount n) && (match sign with
      | some true => n != 0
      | some false => count < digits.length
      | none => digits.length = count)
  match rest with
  | 'C' :: rest => if isWritten 2 then return (.century year, rest) else none
  | '-' :: 'W' :: rest => do
    guard (isWritten 4)
    let (week, rest) ← takeDigits 2 rest
    match rest with
    | '-' :: more => match takeDigits 1 more with
      | some (day, rest) => return (.weekDay year week day, rest)
      | none => none
    | _ => return (.week year week, rest)
  | '-' :: more => do
    guard (isWritten 4)
    match takeDigits 3 more with
    | some (day, rest) => return (.ordinal year day, rest)
    | none =>
      let (month, rest) ← takeDigits 2 more
      match rest with
      | '-' :: more => do
        let (day, rest) ← takeDigits 2 more
        return (.day year month day, rest)
      | _ => return (.month year month, rest)
  | _ => if isWritten 4 then return (.year year, rest) else none

/-- A time of day from here on. -/
def takeClock (text : List Char) : Option (Clock × List Char) := do
  let (hour, rest) ← takeDigits 2 text
  let (minute, rest) ← match rest with
    | ':' :: more => (takeDigits 2 more).map fun (n, rest) => (some n, rest)
    | _ => some (none, rest)
  let (second, rest) ← match minute, rest with
    | some _, ':' :: more => (takeDigits 2 more).map fun (n, rest) => (some n, rest)
    | _, _ => some (none, rest)
  let (fraction, rest) ← takeFraction rest
  let zone (sign : Int) (more : List Char) : Option (Zone × List Char) := do
    let (hours, rest) ← takeDigits 2 more
    match rest with
    | ':' :: more =>
      let (minutes, rest) ← takeDigits 2 more
      guard (minutes < 60)
      return (.difference (sign * (60 * hours + minutes)), rest)
    | _ => return (.difference (sign * (60 * hours)), rest)
  let (zone, rest) ← match rest with
    | 'Z' :: rest => some (.utc, rest)
    | '+' :: more => zone 1 more
    -- A difference of nothing is positive (X.680, 38.2.1, Local-or-UTC).
    | '-' :: more => (zone (-1) more).filter fun (own, _) => own != Zone.difference 0
    | _ => some (.local, rest)
  return ({ hour, minute, second, fraction, zone }, rest)

/-- A date, a time of day, or both with a `T` between them. -/
def takePoint (text : List Char) : Option (Point × List Char) :=
  let isClock : Bool := match text with
    | a :: b :: rest => a.isDigit && b.isDigit && !(rest.head?.any fun c => c.isDigit || c == 'C')
    | _ => false
  if isClock then (takeClock text).map fun (own, rest) => (.clock own, rest)
  else do
    let (date, rest) ← takeDate text
    match rest with
    | 'T' :: more => (takeClock more).map fun (clock, rest) => (.both date clock, rest)
    | _ => return (.date date, rest)

/-- The components of a duration from here on, each at most once and in their order. Its number has no zeros in front (X.680, 38.3.6.11), and
nothing follows one with a fraction (X.680, 38.3.6.13). -/
def takeDuration (text : List Char) : Option (Duration × List Char) := do
  let 'P' :: rest := text | none
  let (own, rest) ← go 8 "YMWD".toList rest {}
  if !own.fraction.isEmpty then return (own, rest)
  match rest with
  | 'T' :: rest =>
    guard own.weeks.isNone
    let (whole, more) ← go 8 "HmS".toList rest own
    guard (whole != own)
    return (whole, more)
  | _ => return (own, rest)
where
  /-- `letters` are those that can still come. -/
  go : (fuel : Nat) → (letters : List Char) → List Char → Duration → Option (Duration × List Char)
    | 0, _, _, _ => none
    | fuel + 1, letters, text, own =>
      if !(text.head?.any Char.isDigit) then some (own, text)
      else do
        let digits := text.takeWhile Char.isDigit
        guard (digits.length = 1 || digits.head? != some '0')
        let (n, rest) ← takeNumber text
        let (fraction, rest) ← takeFraction rest
        let c :: rest := rest | none
        let i ← letters.findIdx? (·.toUpper == c)
        let own ← match letters[i]? with
          | some 'Y' => some { own with years := some n }
          | some 'M' => some { own with months := some n }
          | some 'W' => some { own with weeks := some n }
          | some 'D' => some { own with days := some n }
          | some 'H' => some { own with hours := some n }
          | some 'm' => some { own with minutes := some n }
          | some 'S' => some { own with seconds := some n }
          | _ => none
        if fraction.isEmpty then go fuel (letters.drop (i + 1)) rest own else some ({ own with fraction }, rest)

def readInterval (text : List Char) : Option Interval := do
  if text.head? == some 'P' then
    let (length, rest) ← takeDuration text
    match rest with
    | [] => return .length length
    | '/' :: more =>
      let (last, []) ← takePoint more | none
      return .to length last
    | _ => none
  else
    let (first, '/' :: more) ← takePoint text | none
    if more.head? == some 'P' then
      let (length, []) ← takeDuration more | none
      return .from first length
    else
      let (last, []) ← takePoint more | none
      -- What the end does not say of its difference from UTC is what the start says (X.680, 38.3.3, Table 7, end point component).
      let last := match first.clock?.map (·.zone), last with
        | some (.difference minutes), .clock own => if own.zone == .local then .clock { own with zone := .difference minutes } else last
        | some (.difference minutes), .both date own =>
          if own.zone == .local then .both date { own with zone := .difference minutes } else last
        | _, _ => last
      return .ends first last

/-- The value that a `tstring` or `xmltstring` stands for (X.680, 38.1.3, 38.3.2 to 38.3.6). -/
def Time.read (text : String) : Option Time := do
  let own ← match text.toList with
    | 'R' :: rest =>
      let digits := rest.takeWhile Char.isDigit
      let '/' :: more := rest.drop digits.length | none
      let times ← if digits.isEmpty then pure none else do
        guard (digits.length = 1 || digits.head? != some '0')
        pure (some (← takeNumber digits).1)
      some (.recurring times (← readInterval more))
    | rest =>
      if rest.contains '/' || rest.head? == some 'P' then (readInterval rest).map Time.interval
      else match takePoint rest with
        | some (own, []) => some (.point own)
        | _ => none
  if own.isValid then return own else none

/-! ## Which values are the same -/

/-- A duration without the components that are zero, but for the last one, which says how accurate it is: with these left out it is the same
value (X.680, 38.2.3, sentences 2 and 3, and 38.3.6.14; X.690, 11.9.1 d). -/
def Duration.canonical (own : Duration) : Duration :=
  let last := (own.parts.filter (·.2.isSome)).getLast?.map (·.1)
  let keep (letter : Char) (n : Option Nat) : Option Nat := if last == some letter then n else n.filter (· != 0)
  { own with years := keep 'Y' own.years, months := keep 'M' own.months, weeks := keep 'W' own.weeks, days := keep 'D' own.days
             hours := keep 'H' own.hours, minutes := keep 'm' own.minutes, seconds := keep 'S' own.seconds }

def Interval.canonical : Interval → Interval
  | .length own => .length own.canonical
  | .from first own => .from first own.canonical
  | .to own last => .to own.canonical last
  | own => own

/-- The one form of each value. -/
def Time.canonical : Time → Time
  | .interval own => .interval own.canonical
  | .recurring times own => .recurring times own.canonical
  | own => own

/-! ## Constraints -/

/-- White space (X.680, 12.1.6). -/
def isSpacing (c : Char) : Bool := [9, 10, 11, 12, 13, 32, 160].contains c.toNat

/-- The names of properties and settings in the string of a SETTINGS, one pair at least, with white space between the items as anywhere (X.680, 51.10.2).
A sign of equality joins what stands beside it, with white space or without. -/
def readSettings (text : String) : Option (List (String × String)) :=
  let words := ((String.ofList (text.toList.map fun c => if isSpacing c then ' ' else c)).splitOn " ").filter (· != "")
  let joined := words.foldl (fun (all : List String) word => match all with
    | last :: rest => if last.endsWith "=" || word.startsWith "=" then (last ++ word) :: rest else word :: all
    | [] => [word]) []
  if joined.isEmpty then none
  else joined.reverse.mapM fun pair => match pair.splitOn "=" with
    | [property, setting] => if property.isEmpty || setting.isEmpty then none else some (property, setting)
    | _ => none

/-- Letters and then a number from `first` on, without zeros in front. -/
def isNumbered (letters : String) (first : Nat) (text : String) : Bool :=
  text.startsWith letters && match decimal? (text.drop letters.length).toString with
    | some n => first ≤ n && s!"{letters}{n}" == text
    | none => false

/-- Whether a property can have a setting (X.680, 51.10.3 and 51.10.4 with columns 1 and 2 of Table 6). -/
def canHave (property setting : String) : Bool :=
  match property with
  | "Basic" => ["Date", "Time", "Date-Time", "Interval", "Rec-Interval"].contains setting
  | "Date" => ["C", "Y", "YM", "YMD", "YD", "YW", "YWD"].contains setting
  | "Year" => ["Basic", "Proleptic", "Negative"].contains setting || isNumbered "L" 5 setting
  | "Time" => ["H", "HM", "HMS"].contains setting || ["HF", "HMF", "HMSF"].any (isNumbered · 1 setting)
  | "Local-or-UTC" => ["L", "Z", "LD"].contains setting
  | "Interval-type" => ["SE", "D", "SD", "DE"].contains setting
  | "SE-point" => ["Date", "Time", "Date-Time"].contains setting
  | "Recurrence" => setting == "Unlimited" || isNumbered "R" 1 setting
  | "Midnight" => ["Start", "End"].contains setting
  | _ => false

/-- Whether settings can stand together: each property once, with one of its settings, and none that Table 13 does not allow beside the setting of
Basic (X.680, 51.10.3, 51.10.4 and 51.10.6). -/
def areSettings (own : List (String × String)) : Bool :=
  let names := own.map (·.1)
  names.eraseDups.length = names.length && own.all (fun (property, setting) => canHave property setting) &&
    match own.lookup "Basic" with
    | some setting => match Gen.prohibitedProperties.lookup setting with
      | some prohibited => names.all fun name => !prohibited.contains name
      | none => false
    | none => true

/-- Whether a value is in the subtype: it has each property that is said with this setting, or not at all (X.680, 51.10.5). -/
def Time.has (own : Time) (settings : List (String × String)) : Bool :=
  settings.all fun (property, setting) => (own.setting? property).all (· == setting)

/-- The same settings of all properties but Midnight, and the same difference from UTC (X.680, 51.12.3 to 51.12.5). -/
def Time.isAlike (a b : Time) : Bool :=
  -- With a difference from UTC, the same one (X.680, 51.12.4).
  (["Basic", "Date", "Year", "Time", "Local-or-UTC", "Interval-type", "SE-point", "Recurrence"].all fun name =>
    a.setting? name == b.setting? name) &&
  (a.points.map fun own => own.clock?.map (·.zone)) == b.points.map fun own => own.clock?.map (·.zone)

/-- The numbers of a point from the largest to the smallest, so that points with the same settings are compared by them. -/
def Point.numbers : Point → List Int
  | .date own => date own
  | .clock own => clock own
  | .both a b => date a ++ clock b
where
  date : Date → List Int
    | .century a => [a]
    | .year a => [a]
    | .month a b => [a, b]
    | .day a b c => [a, b, c]
    | .ordinal a b => [a, b]
    | .week a b => [a, b]
    | .weekDay a b c => [a, b, c]
  clock (own : Clock) : List Int :=
    [(own.hour : Int), own.minute.getD 0, own.second.getD 0] ++ own.fraction.map Int.ofNat

/-- Whether one list of numbers comes before another one of the same length, or is the same. -/
def isUpTo : List Int → List Int → Bool
  | a :: more, b :: others => a < b || a == b && isUpTo more others
  | _, _ => true

/-- The order of two points that are alike; others have none (X.680, 38.2.1, note 3). The end of a day comes before the start of the next one
(X.680, 38.2.2, sentence 3), for its date is a day before. -/
def Time.isBefore (a b : Time) : Option Bool :=
  if !a.isAlike b then none
  else match a, b with
    | .point a, .point b => some (isUpTo a.numbers b.numbers)
    | _, _ => none

/-- The last component of a duration, and its fraction as digits behind it. -/
def Duration.last (own : Duration) : Option (Char × Nat × List Nat) :=
  match (own.parts.filter (·.2.isSome)).getLast? with
  | some (letter, some n) => some (letter, n, own.fraction)
  | _ => none

/-- A duration without its last component. -/
def Duration.before (own : Duration) : List (Char × Option Nat) :=
  let last := own.last.map (·.1)
  own.parts.filter fun (letter, n) => n.isSome && last != some letter

/-- Whether two durations are ends of a range: the same components, all but the last with the same values, and that one with as many digits
behind the decimal sign (X.680, 51.11.3). There is no other order among durations (X.680, 38.2.4). -/
def Duration.isAlike (a b : Duration) : Bool :=
  a.before == b.before && (a.last.map fun (letter, _, digits) => (letter, digits.length)) == b.last.map fun (letter, _, digits) =>
    (letter, digits.length)

/-- Whether a duration comes before another one that is alike, or is the same (X.680, 51.11.4). -/
def Duration.isBefore (a b : Duration) : Option Bool :=
  if !a.isAlike b then none
  else match a.last, b.last with
    | some (_, m, some_), some (_, n, others) => some (isUpTo (m :: some_.map Int.ofNat) (n :: others.map Int.ofNat))
    | _, _ => none

/-- How often a recurring interval comes again, for a range of these: without a limit it is more than any number (X.680, 51.13.3 and 51.13.4). -/
def Time.recurrence? : Time → Option (Option Nat)
  | .recurring times _ => some times
  | _ => none

/-! ## GeneralizedTime and UTCTime -/

/-- A value of GeneralizedTime or UTCTime (X.680, 46.2 and 47.2): a calendar date and a time of day, to the accuracy that the string says. The year
of UTCTime has only its last two digits (X.680, 47.3). -/
structure GeneralTime where
  year : Nat
  month : Nat
  day : Nat
  clock : Clock
deriving Repr, DecidableEq, Inhabited

/-- What a string says: `YYYYMMDD` or `YYMMDD`; `hh`, `mm` and `ss` without anything between them; digits of a fraction of the last of these behind a
comma or a full stop; and nothing for local time, `Z` for UTC, or how much local time is ahead of it (X.680, 46.3 and 47.3). UTCTime has
minutes and no fraction, and is never local time alone. Midnight is the start of a day (X.680, 46.2). -/
def GeneralTime.read (isUtc : Bool) (text : List Char) : Option GeneralTime := do
  let (year, rest) ← takeDigits (if isUtc then 2 else 4) text
  let (month, rest) ← takeDigits 2 rest
  let (day, rest) ← takeDigits 2 rest
  let (hour, rest) ← takeDigits 2 rest
  let (minute, rest) := match takeDigits 2 rest with
    | some (n, rest) => (some n, rest)
    | none => (none, rest)
  let (second, rest) := match minute, takeDigits 2 rest with
    | some _, some (n, rest) => (some n, rest)
    | _, _ => (none, rest)
  let (fraction, rest) ← if isUtc then some ([], rest) else takeFraction rest
  let zone (sign : Int) (more : List Char) : Option Zone := do
    let (hours, rest) ← takeDigits 2 more
    -- UTCTime has the minutes always (X.680, 47.3 c); GeneralizedTime can be without them for whole hours (X.680, 46.3 c).
    if rest.isEmpty then if isUtc then none else some (.difference (sign * (60 * hours)))
    else do
      let (minutes, []) ← takeDigits 2 rest | none
      guard (minutes < 60)
      return .difference (sign * (60 * hours + minutes))
  let zone ← match rest with
    | [] => if isUtc then none else some Zone.local
    | ['Z'] => some .utc
    | '+' :: more => zone 1 more
    | '-' :: more => zone (-1) more
    | _ => none
  let clock : Clock := { hour, minute, second, fraction, zone }
  let own : GeneralTime := { year, month, day, clock }
  -- The day is one of the month; of a year with two digits nobody knows whether it has a day more.
  let isDay := if isUtc then 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysOf 2000 month else (Date.day year month day).isValid
  guard (isDay && clock.isValid && hour < 24 && second.all (· < 60 || !isUtc) && (!isUtc || minute.isSome))
  return own

/-- The string that DER and CER have for a value (X.690, 11.7 and 11.8): UTC with a `Z`, all seconds, and a fraction behind a full stop without zeros
at its end. None when the value is local time, whose UTC nobody knows. -/
def GeneralTime.write (isUtc : Bool) (own : GeneralTime) : Option String := do
  let offset ← match own.clock.zone with
    | .utc => some (0 : Int)
    | .difference minutes => some minutes
    | .local => none
  -- A fraction of an hour or a minute in seconds and their fraction, exactly.
  let scale : Nat := 10 ^ own.clock.fraction.length
  let fraction := own.clock.fraction.foldl (fun n d => 10 * n + d) 0
  let unit : Nat := if own.clock.second.isSome then 1 else if own.clock.minute.isSome then 60 else 3600
  let seconds := own.clock.hour * 3600 + own.clock.minute.getD 0 * 60 + own.clock.second.getD 0 + fraction * unit / scale
  let left := fraction * unit % scale
  let isLeapSecond := own.clock.second == some 60
  let seconds : Int := (if isLeapSecond then seconds - 1 else seconds : Nat) - offset * 60
  let (days, seconds) := (seconds / 86400, (seconds % 86400).toNat)
  -- The text has two digits of the year and no century (X.680, 47.3, sentence 4). That matters for one day only, 29 February of the year 00. Here the years
  -- are 1950 to 2049, as RFC 5280, 4.1.2.5.1 has them (docs/open-points.md).
  let year : Int := if isUtc then (if own.year < 50 then 2000 + own.year else 1900 + own.year) else own.year
  let (year, month, day) := shift days (year, own.month, own.day)
  if !isUtc && (year < 0 || 9999 < year) then none
  let year := year.toNat
  let digits := ((padded own.clock.fraction.length left).toList.reverse.dropWhile (· == '0')).reverse
  let date := if isUtc then padded 2 (year % 100) else padded 4 year
  return s!"{date}{padded 2 month}{padded 2 day}{padded 2 (seconds / 3600)}{padded 2 (seconds / 60 % 60)}{padded 2 (seconds % 60 + isLeapSecond.toNat)}" ++
    (if digits.isEmpty then "" else "." ++ String.ofList digits) ++ "Z"
where
  /-- A day before or after, which is all that a difference from UTC can move a date by. -/
  shift (days : Int) : Int × Nat × Nat → Int × Nat × Nat
    | (y, m, d) =>
      if days < 0 then
        if 1 < d then (y, m, d - 1) else if 1 < m then (y, m - 1, daysOf y (m - 1)) else (y - 1, 12, 31)
      else if days = 0 then (y, m, d)
      else if d < daysOf y m then (y, m, d + 1) else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)

end Crypto.Asn1

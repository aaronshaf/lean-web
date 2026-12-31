import Intl.Dates.Fields

/-!
# Dates with times, dates by a day's name, and names of fields

How a date and a time are joined (UTS #35 Part 4, `#dateTimeFormat`, `#Missing_Skeleton_Fields`), how a locale says "tomorrow" and "in three days" (`#Calendar_Fields`), and which numbering system a pattern has for one of
its fields (`#Date_Format_Patterns`).
-/

namespace Intl.Dates

open Data (Path Step Element)

/-! ## A date with a time -/

/-- What a date and a time are joined for: a certain time of a day, a time of a day that is named relative to today, or anything else, such as an interval. -/
inductive Joined where
  | atTime
  | relative
  | standard
deriving DecidableEq, Repr, Inhabited

/-- The pattern that joins a date of a length with a time. Without one of its own for a certain time or a relative day, the standard one is taken. -/
def View.joining (v : View) (length : String) (joined : Joined) : String :=
  let get (type : String) : Option String := v.text? ["dateTimeFormats", .of "dateTimeFormatLength" [("type", length)], .of "dateTimeFormat" [("type", type)], pattern]
  let own := match joined with
    | .atTime => get "atTime"
    | .relative => get "relative"
    | .standard => none
  (own <|> get "standard").getD "{1} {0}"

/-- How the patterns for a date and for a time are joined in the answer to a request (`#Missing_Skeleton_Fields`, step 3): a time zone alone and a day of the week alone have patterns of their own in `appendItems`, where a
version has them, and all else is joined by the length of the date. -/
def View.join (v : View) (date time : Skeleton) (datePattern timePattern : List Item) (joined : Joined) : List Item :=
  let append (request : String) : Option String := v.text? ["dateTimeFormats", "appendItems", .of "appendItem" [("request", request)]]
  let isOnly (s : Skeleton) (k : Kind) : Bool := !s.isEmpty && s.all (·.isKind k)
  let ofZone := if isOnly time .zone then append "Date-Timezone" else none
  let ofDay := if isOnly date .weekday then append "Time-Day-Of-Week" else none
  match ofZone, ofDay with
  | some pattern, _ => fillPlaces pattern [('0', datePattern), ('1', timePattern)]
  | none, some pattern => fillPlaces pattern [('0', timePattern), ('1', datePattern)]
  | none, none => fillPlaces (v.joining (glueLength date) joined) [('0', timePattern), ('1', datePattern)]

/-! ## The numbering systems of a pattern -/

/-- The systems that the attribute `numbers` of a pattern has: one for all of its numbers, `hebr`, or one for certain fields, `d=hanidays;y=hanidec`. -/
def readNumbers (s : String) : List (Option Char × String) :=
  ((s.splitOn ";").filter (· != "")).map fun one => match one.splitOn "=" with
    | [letter, system] => (letter.toList.head?, system)
    | _ => (none, one)

/-- The numbering system for a field: that for its letter, that for all fields of the pattern, or the one of the locale. -/
def systemOf (numbers : List (Option Char × String)) (letter : Char) (default_ : String) : String :=
  ((numbers.lookup (some letter)) <|> numbers.lookup none).getD default_

/-! ## Names of fields and of days near today -/

/-- The element of a field, `day` or `sun`, or one of its shorter forms, `day-short`. -/
def fieldPath (field : String) : Path := ["dates", "fields", .of "field" [("type", field)]]

/-- What a field is called: "month". -/
def fieldName? (I : Locales) (name field : String) : Option String := I.text? name (fieldPath field ++ (["displayName"] : Path))

/-- The word for an instance of a field that is so many away: "yesterday" for the day -1. -/
def relativeName? (I : Locales) (name field : String) (offset : Int) : Option String :=
  I.text? name (fieldPath field ++ ([.of "relative" [("type", toString offset)]] : Path))

/-- The pattern for so many units ago, or from now on: "in {0} days". -/
def relativePattern? (I : Locales) (name field : String) (isPast : Bool) (category : String) : Option String :=
  I.text? name (fieldPath field ++ ([.of "relativeTime" [("type", if isPast then "past" else "future")], .of "relativeTimePattern" [("count", category)]] : Path))

/-- A time relative to now: by a word where there is one and it is asked for, and else by a number. -/
def relative (I : Locales) (name field : String) (offset : Int) (byWord : Bool) (number category : String) : Option String :=
  (if byWord then relativeName? I name field offset else none) <|>
    (relativePattern? I name field (offset < 0) category <|> relativePattern? I name field (offset < 0) "other").map fun p => p.replace "{0}" number

end Intl.Dates

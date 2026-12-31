import Intl.Dates.Generator
import Intl.Regions.Preferences

/-!
# Dates and times of a locale

What the locale data has for a calendar in a locale (UTS #35 Part 4): its patterns, the patterns for intervals, and the names of its months, days, eras and
periods of a day.
-/

namespace Intl.Dates

open Data (Path Step Element)

/-- A locale by its name in the data, a calendar by its name for `-u-ca-`, and by its name in the data. -/
structure View where
  I : Locales
  name : String
  calendar : String
  type : String

/-- The other names of a calendar, which the data can have it by. -/
def _root_.Intl.Locales.oldNames (I : Locales) (calendar : String) : List String :=
  ((I.aliases.keys.find? fun k => k.key == "ca" && k.extension == "u").map fun k => (k.names.filter fun (_, to) => to == calendar).map (·.1)).getD []

def _root_.Intl.Locales.dates (I : Locales) (name calendar : String) : View :=
  -- The data has a calendar by its name for `-u-ca-` or by an older one.
  let has (type : String) : Bool := ((I.data.root "main/root").path ["dates", "calendars", "calendar"]).any fun e => e.attribute? "type" == some type
  { I, name, calendar, type := ((calendar :: I.oldNames calendar).find? has).getD calendar }

def View.path (v : View) (rest : Path) : Path := (["dates", "calendars", .of "calendar" [("type", v.type)]] : Path) ++ rest

def View.text? (v : View) (path : Path) : Option String := v.I.text? v.name (v.path path)

def View.children (v : View) (path : Path) : List Element := v.I.source.children v.name 16 (v.path path)

/-- `standard` is the type of a pattern that has no other. -/
def pattern : Step := .of "pattern" [("type", "standard")]

/-- The pattern of a `date` or a `time` of a length, `full` to `short`. -/
def View.style? (v : View) (sort length : String) : Option String :=
  v.text? [.of (sort ++ "Formats") [], .of (sort ++ "FormatLength") [("type", length)], .of (sort ++ "Format") [("type", "standard")], pattern]

/-- The pattern that joins a date and a time, for a date of a length: the one for a certain time of a day (`#Element_dateTimeFormat`), or for an interval the
standard one. The first one is that of the calendar or of the Gregorian one, by the locale and its parents but not by `root`, as ICU has it. -/
def View.glue (v : View) (length : String) (isInterval : Bool := false) : String :=
  let path (type : String) : Path := ["dateTimeFormats", .of "dateTimeFormatLength" [("type", length)], .of "dateTimeFormat" [("type", type)], pattern]
  let locales := (Data.chain v.I.source.parents v.I.source.likely 16 v.name).filter (· != "root")
  let ofTime := [v, { v with type := "gregorian" }].findSome? fun v => (Data.firstIn v.I.source (v.path (path "atTime")) locales).map (·.text)
  ((if isInterval then none else ofTime) <|> v.text? (path "standard")).getD "{1} {0}"

/-- An element without the attributes that make it another form of one. -/
def isPlain (e : Element) (element : String) : Bool := e.name == element && e.key.length == 1

/-- The patterns by which a request is answered: `availableFormats`, and the times and dates of each length. -/
def View.available (v : View) : List Available :=
  let named := (v.children ["dateTimeFormats", "availableFormats"]).filterMap fun e =>
    if isPlain e "dateFormatItem" && e.text != Data.noValue then
      (e.attribute? "id").map fun id => { skeleton := readSkeleton id, items := readPattern e.text, isNamed := true : Available }
    else none
  let styles := ["time", "date"].flatMap fun sort => ["full", "long", "medium", "short"].filterMap fun length =>
    (v.style? sort length).map fun p => let items := readPattern p; { skeleton := fieldsOf items, items : Available }
  inOrder styles named

/-- What the data calls the fields of a date. -/
def fieldType : Kind → String
  | .era => "era"
  | .year => "year"
  | .quarter => "quarter"
  | .month => "month"
  | .week => "week"
  | .day => "day"
  | .weekday => "weekday"
  | .period => "dayperiod"
  | .hour => "hour"
  | .minute => "minute"
  | .second | .fraction => "second"
  | .zone => "zone"

def View.generator (v : View) : Generator := {
  available := v.available
  append := fun request => v.text? ["dateTimeFormats", "appendItems", .of "appendItem" [("request", request)]]
  nameOf := fun k => (v.I.text? v.name ["dates", "fields", .of "field" [("type", fieldType k)], "displayName"]).getD ""
  glue := v.glue
  decimal := (v.I.text? v.name ["numbers", .of "symbols" [("numberSystem", (v.I.text? v.name ["numbers", "defaultNumberingSystem"]).getD "latn")],
    "decimal"]).getD "." }

/-! ## Names -/

/-- What the data calls a width of §11.5.5, for months, days and periods of a day. -/
def widthName (width : String) : String :=
  match width with
  | "narrow" => "narrow"
  | "short" => "abbreviated"
  | _ => "wide"

/-- The names of months, days and periods have two forms: for a date with a day (`format`), and for one word alone. -/
def contextName (isAlone : Bool) : String := if isAlone then "stand-alone" else "format"

/-- A name of a month, a day of the week or a period of a day; `element` is `month`, `day` or `dayPeriod`. -/
def View.name? (v : View) (element type width : String) (isAlone : Bool) (more : List (String × String) := []) : Option String :=
  v.text? [.of (element ++ "s") [], .of (element ++ "Context") [("type", contextName isAlone)], .of (element ++ "Width") [("type", widthName width)],
    Step.of element ((("type", type) :: more).mergeSort fun a b => a.1 ≤ b.1)]

/-- The pattern for a leap month around the name of a month; `width` is `none` around a number. -/
def View.leapPattern? (v : View) (width : Option String) (isAlone : Bool := false) : Option String :=
  let context := if width.isNone then "numeric" else contextName isAlone
  v.text? ["monthPatterns", .of "monthPatternContext" [("type", context)], .of "monthPatternWidth" [("type", (width.map widthName).getD "all")],
    .of "monthPattern" [("type", "leap")]]

/-- The name of a year in a cycle of names, by its number (`#monthPatterns_cyclicNameSets`). -/
def View.yearName? (v : View) (number : String) : Option String :=
  v.text? ["cyclicNameSets", .of "cyclicNameSet" [("type", "years")], .of "cyclicNameContext" [("type", "format")],
    .of "cyclicNameWidth" [("type", "abbreviated")], .of "cyclicName" [("type", number)]]

/-- The name of an era by its number in the data. -/
def View.era? (v : View) (number : Nat) (width : String) : Option String :=
  let element := match width with
    | "narrow" => "eraNarrow"
    | "short" => "eraAbbr"
    | _ => "eraNames"
  v.text? ["eras", (element : String), .of "era" [("type", toString number)]]

/-! ## Periods of a day (`#Day_Period_Rule_Sets`) -/

/-- The minutes from midnight that a time such as `06:00` is. -/
def minutesOf (time : String) : Option Nat :=
  match time.splitOn ":" with
  | [h, m] => do some ((← h.toNat?) * 60 + (← m.toNat?))
  | _ => none

/-- The period of a day that a time is in, by the rules of a locale for times; `am` and `pm` where it has none. Noon and midnight are one minute long.
`saysMidnight` is whether 0:00 is midnight: UTS #35 lets a program say it, as midnight can be the end of a day too (`#Fixed_periods`). -/
def periodOf (I : Locales) (locale : String) (minutes : Nat) (saysMidnight : Bool := false) : String :=
  let sets := ((I.data.root "supplemental/dayPeriods").all "dayPeriodRuleSet").filter fun e => (e.attribute? "type").isNone
  let all := sets.flatMap (·.all "dayPeriodRules")
  let own (name : String) : Option Element := all.find? fun (e : Element) => (Locale.words ((e.attribute? "locales").getD "")).contains name
  -- The rules are those of a language, whatever its script is.
  let rules := match firstOfChain { given := fun _ => none, byScript := false } I.aliases.likely own locale with
    | some e => e.all "dayPeriodRule"
    | none => []
  let at_ := rules.find? fun e => (e.attribute? "at").bind minutesOf == some minutes && (saysMidnight || minutes != 0)
  let within := rules.find? fun e => match (e.attribute? "from").bind minutesOf, (e.attribute? "before").bind minutesOf with
    | some first, some last => if first < last then first ≤ minutes && minutes < last else first ≤ minutes || minutes < last
    | _, _ => false
  match (at_ <|> within).bind (·.attribute? "type") with
  | some type => type
  | none => if minutes < 720 then "am" else "pm"

end Intl.Dates

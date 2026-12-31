import Intl.Locales

/-!
# What is common in a region

Calendars, hour cycles, weeks and the direction of writing (UTS #35 Part 4, `#Supplemental_Calendar_Data`, and Part 1, `#Script_Metadata`).
-/

namespace Intl.Regions

open Data (Release)
open Locale (words)

def supplemental (r : Release) (names : List String) : List Data.Element := (r.root "supplemental/supplementalData").path names

/-- The first of some elements that has a region in an attribute, which is a list. -/
def withRegion (elements : List Data.Element) (attribute_ region : String) : Option Data.Element :=
  elements.find? fun e => (words ((e.attribute? attribute_).getD "")).contains region

/-- The calendars of a region by their names for `-u-ca-` (`#Calendar_Preference_Data`); `none` where nothing is said. -/
def calendars? (I : Locales) (region : String) : Option (List String) := do
  let e ← withRegion (supplemental I.data ["calendarPreferenceData", "calendarPreference"]) "territories" region
  let names := ((I.aliases.keys.find? fun k => k.key == "ca" && k.extension == "u").map (·.names)).getD []
  some ((words (← e.attribute? "ordering")).map fun s => (names.lookup s).getD s)

/-- The hour cycle that a letter of a pattern stands for (`#dfst-hour`). -/
def hourCycle (letter : Char) : Option String :=
  match letter with
  | 'h' => some "h12"
  | 'H' => some "h23"
  | 'K' => some "h11"
  | 'k' => some "h24"
  | _ => none

/-- The hour cycles of a region, a territory or a locale, in the order in which they are preferred (`#Time_Data`); `none` where nothing is said. -/
def hourCycles? (r : Release) (region : String) : Option (List String) := do
  let e ← withRegion (supplemental r ["timeData", "hours"]) "regions" region
  some (((words (← e.attribute? "allowed")).filterMap fun s => s.toList.head?.bind hourCycle).eraseDups)

/-- The hour cycle that is preferred in a region. -/
def preferredCycle? (r : Release) (region : String) : Option String := do
  let e ← withRegion (supplemental r ["timeData", "hours"]) "regions" region
  (← e.attribute? "preferred").toList.head?.bind hourCycle

/-- The region that a subdivision is in: its first two letters, or its first three digits. -/
def regionOfSubdivision (s : String) : String :=
  (String.ofList (s.toList.take (if (s.toList.head?.any (·.isDigit)) then 3 else 2))).map Char.toUpper

/-- The value of a key of `-u-`. -/
def keyOf (id : Locale.Id) (key : String) : Option String :=
  id.extensions.findSome? fun
    | .unicode _ fields => fields.lookup key
    | _ => none

/-- The region that a key of an identifier says, `rg` or `sd`, where its value is a subdivision that there is and that the key can have; `gbsct` is in GB. -/
def regionOfKey (I : Locales) (id : Locale.Id) (key : String) : Option String := do
  let value ← keyOf id key
  if (← I.subdivision value).fits key then some (regionOfSubdivision value) else none

/-- The region of an identifier for what belongs to a region: `-u-rg-` first, then its own, that of `-u-sd-`, and the likely one (`#First_Day_Overrides`); the world, 001, for one that has none. -/
def regionOf (I : Locales) (id : Locale.Id) : String :=
  let own := regionOfKey I id "rg" <|> id.language.region <|> regionOfKey I id "sd" <|> (Locale.addLikely I.aliases.likely id.language).bind (·.region)
  (own.getD "001").map Char.toUpper

/-- The hour cycles that are common for a locale, by preference (`#Time_Data`): those of its language in its region, `fr_CA`, or else those of the region, or of the world. The preferred one comes first, for the
list of all that are in use can begin with one that has periods of the day, as in CD, `hB H`. -/
def cyclesOf (I : Locales) (id : Locale.Id) : List String :=
  let own (region : String) : Option (List String) := (hourCycles? I.data region).map fun all => ((preferredCycle? I.data region).toList ++ all).eraseDups
  ((Data.regionChain I.aliases.likely id.language (some (regionOf I id))).findSome? own).getD []

/-- The days of a week in the order of ISO 8601. -/
def days : List String := ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]

/-- The number of a day, from 1 for Monday to 7 for Sunday. -/
def dayNumber? (day : String) : Option Nat := (days.idxOf? day).map (· + 1)

/-- A value of `#Week_Data` for a region, or that for the world. -/
def weekValue? (r : Release) (element attribute_ region : String) : Option String :=
  let own := supplemental r ["weekData", element]
  ((withRegion own "territories" region) <|> withRegion own "territories" "001").bind (·.attribute? attribute_)

/-- The first day of a week in a region. -/
def firstDay? (r : Release) (region : String) : Option Nat := (weekValue? r "firstDay" "day" region).bind dayNumber?

/-- The days of a weekend in a region: from the one where it begins to the one where it ends. -/
def weekend? (r : Release) (region : String) : Option (List Nat) := do
  let first ← (weekValue? r "weekendStart" "day" region).bind dayNumber?
  let last ← (weekValue? r "weekendEnd" "day" region).bind dayNumber?
  -- 7 - first + last days later, at most a week
  some (((List.range ((last + 7 - first) % 7 + 1)).map fun i => (first - 1 + i) % 7 + 1).mergeSort (· ≤ ·))

/-- How many days of a new year or a new month its first week has at least. -/
def minDays (r : Release) (region : String) : Nat := (((weekValue? r "minDays" "count" region).bind (·.toNat?))).getD 1

/-- The number of the week in which a day is, in a year or in a month (`#Week_Data`, `#Date_Patterns_Week_Of_Year`): `dayOf` is the number of the day there from 1, `weekday` its day of the week, 1 for Monday, and
`first` and `least` are the values of the region. 0 is a week that belongs to the time before. -/
def weekNumber (first least dayOf weekday : Nat) : Nat :=
  -- How many days of this first week are before the year or the month.
  let start := (weekday + 7 * 60 - (dayOf - 1)) % 7
  let before := (start + 7 - first % 7) % 7
  (dayOf - 1 + before) / 7 + if least ≤ 7 - before then 1 else 0

/-- The size of paper in a region (`#Measurement_System_Data`): the first entry that has it, or that of the world. -/
def paperSize? (r : Release) (region : String) : Option String :=
  let own := supplemental r ["measurementData", "paperSize"]
  ((withRegion own "territories" region) <|> withRegion own "territories" "001").bind (·.attribute? "type")

/-- The first day of a week for a locale (`#First_Day_Overrides`): what the key `fw` says, then that of the region of `rg`, then Monday for the calendar of ISO 8601, and then that of the region
that the identifier has, or its subdivision, or that is likely. -/
def firstDayOf (I : Locales) (id : Locale.Id) : Option Nat :=
  (keyOf id "fw").bind dayNumber? <|>
    if (regionOfKey I id "rg").isNone && keyOf id "ca" == some "iso8601" then some 1 else firstDay? I.data (regionOf I id)

/-- Whether a script is written from right to left (`scriptMetadata.txt`, field 6); `none` for a script that is not there. -/
def isRightToLeft? (r : Release) (script : String) : Option Bool :=
  (((r.root "properties/scriptMetadata").all "entry").find? fun e => e.attribute? "0" == some script).map fun e => e.attribute? "6" == some "YES"

/-- How the characters of a line follow each other, or the lines of a page (`#Layout_Elements`). -/
inductive Direction where
  | topToBottom
  | bottomToTop
  | leftToRight
  | rightToLeft
deriving DecidableEq, Repr, Inhabited

def Direction.read : String → Option Direction
  | "top-to-bottom" => some .topToBottom
  | "bottom-to-top" => some .bottomToTop
  | "left-to-right" => some .leftToRight
  | "right-to-left" => some .rightToLeft
  | _ => none

/-- How the characters and the lines of a locale go. -/
def orientation? (I : Locales) (name : String) : Option (Direction × Direction) := do
  let order (which : String) : Option Direction := (I.text? name ["layout", "orientation", (which : String)]).bind Direction.read
  some (← order "characterOrder", ← order "lineOrder")

end Intl.Regions

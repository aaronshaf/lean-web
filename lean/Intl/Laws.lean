import Ecma.Utf16
import EcmaEngine.Binary64.Digits
import Intl.Gen.Ecma402.IntlDisplaynamesAbstracts
import Intl.Gen.Ecma402.MeasurementUnitIdentifiers
import Intl.Gen.Ecma402.NumberformatAbstracts

/-!
# What ECMA-402 asks of an implementation

ECMA-402 leaves to implementations what depends on a language (its Annex A), and says of each such answer what it has to be like. `Answers` is what an
implementation answers, and `Lawful` what the text asks of it, with the place of each. Which answers of this kind an implementation gives is its own
choice (`docs/open-points.md`). The rest of the text is steps, and these are in `spec-data/ecma402/`.

What is asked of data is a function that can run (`isFormat`, `isNumberData`): an implementation that reads its data from a file can look at them before it
uses them. `Intl.LawsTest` has a small implementation that fulfils everything.
-/

namespace Intl

/-! ## Data -/

/-- What an implementation has in a field. -/
inductive Datum where
  | null
  | bool (b : Bool)
  | number (n : Nat)
  | text (s : String)
  | list (items : List Datum)
  | record (fields : List (String × Datum))
deriving Repr, Inhabited

/-- Whether some characters stand somewhere in others. -/
def isWithin (part : List Char) : List Char → Bool
  | [] => part.isEmpty
  | c :: rest => part.isPrefixOf (c :: rest) || isWithin part rest

theorem isWithin_iff {part : List Char} : ∀ {s : List Char}, isWithin part s = true ↔ ∃ before after, s = before ++ part ++ after
  | [] => by simp [isWithin, eq_comm (a := ([] : List Char))]
  | c :: rest => by
    rw [isWithin, Bool.or_eq_true, List.isPrefixOf_iff_prefix, isWithin_iff]
    constructor
    · rintro (⟨after, h⟩ | ⟨before, after, h⟩)
      · exact ⟨[], after, by simpa using h.symm⟩
      · exact ⟨c :: before, after, by simp [h]⟩
    · rintro ⟨before, after, h⟩
      cases before with
      | nil => exact .inl ⟨after, by simpa using h.symm⟩
      | cons d before =>
        rw [List.cons_append, List.cons_append, List.cons.injEq] at h
        exact .inr ⟨before, after, h.2⟩

/-- Whether a text has another one in it. -/
def contains (s part : String) : Bool := isWithin part.toList s.toList

/-- The characters before the first place of some others, and those behind it. -/
def cut (part : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest => if part.isPrefixOf (c :: rest) then some ([], (c :: rest).drop part.length)
    else (cut part rest).map fun (before, after) => (c :: before, after)

namespace Datum

/-- A field of a Record. -/
def get? : Datum → String → Option Datum
  | .record fields, f => fields.lookup f
  | _, _ => none

def text? : Datum → Option String
  | .text s => some s
  | _ => none

def isText (d : Datum) : Bool := d.text?.isSome
def isBool : Datum → Bool | .bool _ => true | _ => false
def isOneOf (d : Datum) (texts : List String) : Bool := d.text?.any texts.contains

/-- It has a field, and that is as `good` says. -/
def has (d : Datum) (f : String) (good : Datum → Bool) : Bool := (d.get? f).any good
/-- It has a field that is as `good` says, or no such field. -/
def may (d : Datum) (f : String) (good : Datum → Bool) : Bool := (d.get? f).all good
/-- It has each of these fields, and they are as `good` says. -/
def hasAll (d : Datum) (fields : List String) (good : Datum → Bool) : Bool := fields.all (d.has · good)

/-- It is a Record, no two of its fields have the same name, and all are as `good` says. -/
def every (d : Datum) (good : (name : String) → Datum → Bool) : Bool := match d with
  | .record fields => decide (fields.map (·.1)).Nodup && fields.all fun (f, v) => good f v
  | _ => false

/-- It is a String that has each of `has` in it, and none of `lacks`. -/
def isPattern (d : Datum) (has : List String) (lacks : List String := []) : Bool :=
  d.text?.any fun s => has.all (Intl.contains s) && !lacks.any (Intl.contains s)

/-- The Strings of a List that has nothing else. -/
def texts? : Datum → Option (List String)
  | .list items => items.mapM text?
  | _ => none

end Datum

/-! ## Names -/

/-- The subtags of a tag: what stands between its hyphens. -/
def subtags (tag : String) : List (List Char) := go tag.toList
where
  go : List Char → List (List Char)
    | [] => [[]]
    | '-' :: rest => [] :: go rest
    | c :: rest => match go rest with
      | part :: parts => (c :: part) :: parts
      | [] => [[c]]

/-- Lowercase letters of ASCII, with hyphens between them (§6.6, §6.8, §6.9). -/
def isName (s : String) : Bool := (subtags s).all fun part => !part.isEmpty && part.all (·.isLower)
/-- Lowercase letters of ASCII alone (§6.7). -/
def isPlainName (s : String) : Bool := isName s && !s.toList.contains '-'
/-- A currency code of ISO 4217 in its canonical form (§6.3). -/
def isCurrency (s : String) : Bool := s.toList.length == 3 && s.toList.all (·.isUpper)

def isDigits (s : List Char) : Bool := !s.isEmpty && s.all (·.isDigit)
/-- An integer in decimal digits. -/
def isInteger (s : String) : Bool := match s.toList with | '-' :: rest => isDigits rest | all => isDigits all
/-- The number that some digits stand for. -/
def digitsValue (s : List Char) : Nat := s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

open EcmaEngine in
/-- The Number for decimal digits without a sign, with a fraction and a power of ten where they have them. -/
def number? (s : List Char) : Option Binary64 :=
  let (digits, power) := (cut ['e'] s).getD (s, ['+', '0'])
  let (whole, part) := (cut ['.'] digits).getD (digits, [])
  let power? : Option Int := match power with
    | '-' :: p => if isDigits p then some (-(digitsValue p : Int)) else none
    | '+' :: p => if isDigits p then some (digitsValue p : Int) else none
    | _ => none
  power?.bind fun e => if isDigits (whole ++ part) then some (.ofMath (Ecma.decimalValue false (digitsValue (whole ++ part)) (e - part.length))) else none

open EcmaEngine in
/-- What `Number::toString` gives for a Number that is not negative, in radix 10 (ECMA-262 §6.1.6.1.20). -/
def numeral : Binary64 → List Char
  | .nan => ['N', 'a', 'N']
  | .inf _ => ['I', 'n', 'f', 'i', 'n', 'i', 't', 'y']
  | .finite _ 0 _ _ => ['0']
  | x => match x.digits 10 with
    | (n, k, s) =>
      let digits := Nat.toDigits 10 s
      let zeros (count : Int) := List.replicate count.toNat '0'
      if n < -5 || 21 < n then
        digits.take 1 ++ (if k = 1 then [] else '.' :: digits.drop 1) ++ ['e', if n - 1 < 0 then '-' else '+'] ++ Nat.toDigits 10 (n - 1).natAbs
      else if k ≤ n then digits ++ zeros (n - k)
      else if 0 < n then digits.take n.toNat ++ '.' :: digits.drop n.toNat
      else '0' :: '.' :: zeros (-n) ++ digits

/-- Whether ToString of a Number gives this: whether it is what the Number that it stands for gives. No negative one gives a 0. -/
def isNumeral (s : String) : Bool :=
  let isOne (s : List Char) := s == numeral .nan || s == numeral (.inf false) || (number? s).any (numeral · == s)
  match s.toList with
  | '-' :: rest => isOne rest && rest != numeral .nan && rest != ['0']
  | all => isOne all

/-- The Strings in the first column of a table of the text. -/
def column (table : List (Ecma.Notation.Lit × Ecma.Notation.Lit)) : List String := table.filterMap fun
  | (.string s, _) => some (String.ofList (s.units.map Char.ofNat))
  | _ => none

/-- The numbering systems of Table 30, which every implementation has. -/
def withDigits : List String := column Ecma.Gen.Es2026.AnnexB.Intl.«table-numbering-system-digits»

/-- A core unit identifier that a program can ask for (§6.6.1, §6.6.2): one of the sanctioned ones, or one per another. -/
def isUnit (s : String) : Bool :=
  let single := column Ecma.Gen.Es2026.AnnexB.Intl.«table-sanctioned-single-unit-identifiers»
  single.contains s || match cut "-per-".toList s.toList with
    | some (a, b) => single.contains (String.ofList a) && single.contains (String.ofList b)
    | none => false

/-- A sorted List without duplicates: each before the next one in the order of their code units, which for ASCII is that of the characters. -/
def isIncreasing : List String → Bool
  | a :: b :: rest => decide (a < b) && isIncreasing (b :: rest)
  | _ => true

/-! ## Comparing strings -/

/-- The sorts of differences that Table 4 has. -/
inductive Sensitivity where
  | base | accent | case | variant
deriving Repr, DecidableEq

/-- What a comparison looks at in a string: its base letters, their accents and other marks, their case, and whatever else there is. -/
structure Levels where
  base : List Nat
  accents : List Nat
  case : List Nat
  others : List Nat

/-- Whether two strings are the same for a sensitivity (§10.3.3.2, Table 4). -/
def Levels.Same : Sensitivity → Levels → Levels → Prop
  | .base, a, b => a.base = b.base
  | .accent, a, b => a.base = b.base ∧ a.accents = b.accents
  | .case, a, b => a.base = b.base ∧ a.case = b.case
  | .variant, a, b => a = b

/-- §10.3.3.2, Table 4, as its two columns have it: for letters that differ in their accents alone, as "a" and "á" do in English, and for some that differ in
their case alone, as "a" and "A". -/
theorem Levels.same_by_sensitivity {a accented capital : Levels} (h₁ : a.base = accented.base) (h₂ : a.accents ≠ accented.accents) (h₃ : a.case = accented.case)
    (h₄ : a.base = capital.base) (h₅ : a.accents = capital.accents) (h₆ : a.case ≠ capital.case) :
    (Same .base a accented ∧ Same .base a capital) ∧ (¬ Same .accent a accented ∧ Same .accent a capital) ∧
      (Same .case a accented ∧ ¬ Same .case a capital) ∧ ¬ Same .variant a accented ∧ ¬ Same .variant a capital :=
  ⟨⟨h₁, h₄⟩, ⟨fun h => h₂ h.2, h₄, h₅⟩, ⟨⟨h₁, h₃⟩, fun h => h₆ h.2⟩, fun h => h₂ (congrArg accents h), fun h => h₆ (congrArg case h)⟩

/-- What an Intl.Collator asks for. -/
structure CollatorOptions where
  locale : String
  sensitivity : Sensitivity
  ignorePunctuation : Bool

/-! ## Answers -/

/-- A part of a formatted range (§16.5.19). -/
structure Part where
  type : String
  value : String
  source : String
deriving Repr, DecidableEq

/-- The text of some parts. -/
def textOf (parts : List Part) : String := String.join (parts.map (·.value))

/-- An Intl.NumberFormat, by its locale and the values of its options. -/
structure NumberFormatter where
  locale : String
  options : List (String × String)

/-- What an implementation answers, as far as the text says what that has to be like. Strings are Lean's where no lone surrogate can be in them. -/
structure Answers where
  /-- §6.2.3, DefaultLocale -/
  defaultLocale : String
  /-- Whether a nonterminal of UTS #35 Part 1, Section 3, matches a text (§6.2). -/
  isMatchedBy : (nonterminal text : String) → Bool
  /-- The canonical form of a locale identifier (§6.2.2). -/
  canonical : String → String
  /-- The names of the Zones and Links of the IANA Time Zone Database (§6.5). -/
  zoneNames : List String
  /-- Those that `ZonesAndLinks` answers with. -/
  zones : List String
  /-- §6.4, §6.7.1, §6.8.1, §6.9.1 -/
  currencies : List String
  numberingSystems : List String
  collations : List String
  calendars : List String
  /-- The other names of calendars, each with the canonical one (§9.2.2, for the key `ca`). -/
  calendarAliases : List (String × String)
  /-- [[AvailableLocales]] of a service constructor (§9.1). -/
  available : (service : String) → List String
  /-- What [[LocaleData]] of one has for a locale, or one of the two slots that Intl.Collator has. -/
  data : (service slot locale : String) → Datum
  /-- The Unicode locale extension sequence of a tag. -/
  extension : String → Option String
  /-- §9.2.4, LookupMatchingLocaleByBestFit -/
  bestFit : (available requested : List String) → Option (String × Option String)
  /-- §10.3.3.2, CompareStrings, of Strings as their code units -/
  compare : CollatorOptions → List Nat → List Nat → Int
  /-- Whether the end of a string and the beginning of another one belong together in a locale: a letter and its mark, or two characters that are one letter,
  alone or with punctuation between them. -/
  joins : (locale : String) → List Nat → List Nat → Bool
  /-- §17.3.2: the plural categories of a locale, for `cardinal` and `ordinal` numbers -/
  categories : (locale type : String) → List String
  /-- §17.5.1 and §17.5.3: the plural category of a formatted number, and of a range -/
  plural : (locale type written compactDisplay number : String) → String
  pluralOfRange : (locale type written compactDisplay first last : String) → String
  /-- §16.5.21, CollapseNumberRange -/
  collapse : NumberFormatter → List Part → List Part
  /-- §15.5.17: the first day of the week and the days of the weekend, from 1 for Monday -/
  week : (locale : String) → Nat × List Nat
  /-- §20.1.2.1: the locales with mappings of their own, and the code points that a text has in another case -/
  caseLocales : List String
  changeCase : (upper : Bool) → (locale : String) → List Nat → List Nat

/-! ## What is asked of the data of a locale -/

/-- The service constructors (§9.1), and the slots with the data of the locales. -/
def services : List String :=
  ["Collator", "DateTimeFormat", "DisplayNames", "DurationFormat", "ListFormat", "NumberFormat", "PluralRules", "RelativeTimeFormat", "Segmenter"]
def slotsOf : (service : String) → List String
  | "Collator" => ["SortLocaleData", "SearchLocaleData"]
  | _ => ["LocaleData"]

/-- [[RelevantExtensionKeys]] of a service constructor. `Intl.TextTest.relevant_keys` compares them with the program. -/
def relevantKeys : (service : String) → List String
  | "Collator" => ["co", "kf", "kn"]
  | "DateTimeFormat" => ["ca", "hc", "nu"]
  | "DurationFormat" | "NumberFormat" | "RelativeTimeFormat" => ["nu"]
  | _ => []

/-- §9.1, and §10.2.3, §11.2.3, §13.2.3, §16.2.3 and §18.2.3 for single keys: the values of a key are Strings, the first of which holds when nobody asks for
one. For the collation and the hour cycle that is *null*. -/
def isListOfTypes (A : Answers) (key : String) (d : Datum) : Bool := match key, d with
  | "co", .list (.null :: rest) => (Datum.list rest).texts?.any (·.all fun c => c != "standard" && c != "search" && A.collations.contains c)
  | "hc", .list (.null :: rest) => (Datum.list rest).texts? == some ["h11", "h12", "h23", "h24"]
  | "ca", d => isSome d A.calendars.contains
  | "nu", d => isSome d fun n => !["native", "traditio", "finance"].contains n && A.numberingSystems.contains n
  | "kf", d => isSome d ["upper", "lower", "false"].contains
  | "kn", d => isSome d ["true", "false"].contains
  | _, _ => false
where
  isSome (d : Datum) (good : String → Bool) : Bool := d.texts?.any fun all => !all.isEmpty && all.all good

/-- The styles of a date or a time. -/
def styles : List String := ["full", "long", "medium", "short"]
/-- The widths of a word. -/
def widths : List String := ["narrow", "short", "long"]

/-- The fields of a date and a time that a DateTime Format Record can have (§11.2.3.1), each with its values (Table 16) and with what a pattern can have for it. -/
def components : List (String × List String × List String) :=
  let digits := ["2-digit", "numeric"]
  [("weekday", widths, ["{weekday}"]), ("era", widths, ["{era}"]), ("year", digits, ["{year}", "{yearName}", "{relatedYear}"]),
    ("month", digits ++ widths, ["{month}"]), ("day", digits, ["{day}"]), ("dayPeriod", widths, ["{dayPeriod}"]), ("hour", digits, ["{hour}"]),
    ("minute", digits, ["{minute}"]), ("second", digits, ["{second}"]), ("fractionalSecondDigits", ["1", "2", "3"], ["{fractionalSecondDigits}"]),
    ("timeZoneName", ["short", "long", "shortOffset", "longOffset", "shortGeneric", "longGeneric"], ["{timeZoneName}"])]

/-- The value of a component, a Number for [[fractionalSecondDigits]]. -/
def valueOf (d : Datum) (component : String) : Option String := match d.get? component with
  | some (.text s) => some s
  | some (.number n) => if component == "fractionalSecondDigits" then some (Nat.repr n) else none
  | _ => none

/-- §11.2.3.1, §11.2.3.3: a Record has a field for a component exactly when one of its patterns has a place for it, with one of its values. -/
def hasFieldsOf (d : Datum) (patterns : List String) : Bool := components.all fun (name, values, places) =>
  if patterns.any fun p => places.any (contains p) then (valueOf d name).any values.contains else (d.get? name).isNone

/-- §11.2.3.3, §11.2.3.4: a DateTime Range Pattern Format Record. -/
def isRangeFormat (d : Datum) : Bool := d.has "PatternParts" fun
  | .list parts => parts.all (fun p => p.has "Source" (·.isOneOf ["shared", "startRange", "endRange"]) && p.has "Pattern" (·.isText)) &&
      hasFieldsOf d (parts.filterMap fun p => (p.get? "Pattern").bind (·.text?))
  | _ => false

/-- §11.2.3.2: a DateTime Range Pattern Record. -/
def isRangePattern (d : Datum) : Bool := (d.get? "Default").isSome && d.every fun name d => isRangeFormat d &&
  ["Default", "Era", "Year", "Month", "Day", "AmPm", "DayPeriod", "Hour", "Minute", "Second", "FractionalSecondDigits"].contains name

/-- §11.2.3.1: a DateTime Format Record. What is for twelve hours is there exactly when it has an hour, and has all places of the other pattern. -/
def isFormat (d : Datum) : Bool :=
  let isForTwelve (name : String) (good : Datum → Bool) := if (d.get? "hour").isSome then d.has name good else (d.get? name).isNone
  d.has "pattern" (fun p => p.text?.any fun pattern => hasFieldsOf d [pattern] && isForTwelve "pattern12" fun p =>
    p.isPattern ((components.flatMap (·.2.2)).filter (contains pattern)) && (p.isPattern ["{ampm}"] || p.isPattern ["{dayPeriod}"])) &&
  d.has "rangePatterns" isRangePattern && isForTwelve "rangePatterns12" isRangePattern

/-- The sets of fields that every locale has a format for (§11.2.3), the small ones first. -/
def subsets : List (List String) :=
  let date := ["day", "month", "year"]
  let time := ["second", "minute", "hour"]
  let whole := "weekday" :: date
  let part := "dayPeriod"
  let fraction := "fractionalSecondDigits"
  [["month"], ["day", "month"], ["month", "year"], date, whole, ["minute", "hour"], time, fraction :: time, whole ++ time, fraction :: whole ++ time,
    ["hour", part], ["minute", "hour", part], part :: time, fraction :: part :: time]

/-- §11.2.3: the formats of a calendar. Two with the same fields have another value in one of them, and there is one for each of `subsets`. -/
def isListOfFormats : Datum → Bool
  | .list all => all.all isFormat && decide (all.map fun f => components.map (valueOf f ·.1)).Nodup &&
      subsets.all fun fields => all.any fun f => components.all fun (name, _) => (f.get? name).isSome == fields.contains name
  | _ => false

/-- §11.2.3.5 to §11.2.3.10: a DateTime Styles Record. -/
def isStyles (d : Datum) : Bool :=
  d.hasAll ["Date", "Time"] (·.hasAll styles isFormat) && d.has "Connector" (·.hasAll styles (·.isPattern ["{0}", "{1}"])) &&
  d.has "DateTimeRangeFormat" (·.hasAll styles (·.hasAll styles fun d => d.has "rangePatterns" isRangePattern && d.may "rangePatterns12" isRangePattern))

/-- §12.2.3: the names of one sort, by the widths, and each with a code of that sort. -/
def areNames (isCode : String → Bool) (d : Datum) : Bool := d.hasAll widths (·.every fun code name => isCode code && name.isText)

/-- §12.2.3 -/
def isDisplayNamesData (A : Answers) (d : Datum) : Bool := d.has "types" fun types =>
  types.has "language" (·.hasAll ["dialect", "standard"] (areNames (A.isMatchedBy "unicode_language_id"))) &&
  types.has "region" (areNames (A.isMatchedBy "unicode_region_subtag")) && types.has "script" (areNames (A.isMatchedBy "unicode_script_subtag")) &&
  types.has "currency" (areNames isCurrency) && types.has "calendar" (areNames (A.isMatchedBy "type")) &&
  types.has "dateTimeField" (areNames (column Ecma.Gen.Es2026.AnnexB.Intl.«table-validcodefordatetimefield»).contains)

/-- §13.2.3: the separators for each numbering system of the locale. -/
def isDurationData (d : Datum) : Bool := ((d.get? "nu").bind (·.texts?)).any fun systems => d.has "DigitalFormat" (·.hasAll systems fun f =>
  f.hasAll ["HourMinuteSeparator", "MinuteSecondSeparator"] (·.isText) && f.has "TwoDigitHours" (·.isBool))

/-- §14.2.3: a template has {0} once and behind it {1} once. -/
def isTemplate (d : Datum) : Bool := d.text?.any fun s => match cut "{0}".toList s.toList with
  | some (before, after) => !isWithin "{1}".toList before && !isWithin "{0}".toList after && match cut "{1}".toList after with
    | some (_, after) => !isWithin "{1}".toList after
    | none => false
  | none => false

/-- §14.2.3: ListFormat template sets. -/
def isListData (d : Datum) : Bool := d.hasAll ["conjunction", "disjunction", "unit"] (·.hasAll widths fun
  | .list sets => sets.all (·.hasAll ["Pair", "Start", "Middle", "End"] isTemplate)
  | _ => false)

/-- §16.2.3: the sign-dependent patterns of a style. Each has `more` in it, and one of `oneOf` where these are some. No decimal digit is in one. -/
def areSignPatterns (isDigit : Char → Bool) (more oneOf : List String) (d : Datum) : Bool :=
  let isOne (has lacks : List String) (p : Datum) := p.isPattern ("{number}" :: more ++ has) lacks && (oneOf.isEmpty || oneOf.any fun one => p.isPattern [one]) &&
    p.text?.any fun s => !s.toList.any isDigit
  d.has "positivePattern" (isOne ["{plusSign}"] ["{minusSign}"]) && d.has "zeroPattern" (isOne [] ["{plusSign}", "{minusSign}"]) &&
    d.has "negativePattern" (isOne ["{minusSign}"] ["{plusSign}"])

/-- §16.2.3: the patterns of the four styles. Those of a currency or a unit without its own are under `fallback`. -/
def isNumberData (isDigit : Char → Bool) (d : Datum) : Bool := d.has "patterns" fun patterns =>
  patterns.has "decimal" (areSignPatterns isDigit [] []) && patterns.has "percent" (areSignPatterns isDigit ["{percentSign}"] []) &&
  patterns.has "currency" (fun all => (all.get? "fallback").isSome && all.every fun code p => (code == "fallback" || isCurrency code) &&
    p.hasAll ["code", "symbol", "narrowSymbol", "name"] (·.hasAll ["standard", "accounting"]
      (areSignPatterns isDigit [] ["{currencyCode}", "{currencyPrefix}", "{currencySuffix}"]))) &&
  patterns.has "unit" (fun all => (all.get? "fallback").isSome && all.every fun unit p => (unit == "fallback" || isUnit unit) &&
    p.hasAll widths (areSignPatterns isDigit [] ["{unitPrefix}", "{unitSuffix}"]))

/-- §16.2.3: the patterns of notations. The compact ones are by the power of ten. -/
def isNotationData (d : Datum) : Bool := d.has "notationSubPatterns" fun n =>
  n.has "scientific" (·.isPattern ["{number}", "{scientificSeparator}", "{scientificExponent}"]) && n.has "compact" fun c =>
    c.has "short" (·.every fun power p => isInteger power && p.isPattern ["{compactSymbol}"]) &&
    c.has "long" (·.every fun power p => isInteger power && p.isPattern ["{compactName}"])

/-- §18.2.3: the words of each unit, for a locale with these plural categories. What is not for the past or the future is for one number, and no pattern. -/
def isRelativeTimeData (categories : List String) (d : Datum) : Bool :=
  let units := ["second", "minute", "hour", "day", "week", "month", "quarter", "year"]
  units.all (fun unit => (d.get? unit).isSome) && units.all fun unit => ["", "-narrow", "-short"].all fun width => d.may (unit ++ width) fun words =>
    words.hasAll ["future", "past"] (·.hasAll categories (·.isText)) &&
    words.every fun name v => ["future", "past"].contains name || isNumeral name && v.isText

/-! ## The requirements -/

/-- What the text asks of the answers of an implementation. `equivalent` is canonical equivalence (Unicode, D70), `isPunctuation` says which code units are
punctuation for the comparison of strings, and `isDigit` which characters have the General Category "Number, decimal digit". `IsRange` says which parts a
formatter makes for a pair of numbers before they are collapsed (§16.5.19). -/
structure Lawful (A : Answers) (equivalent : List Nat → List Nat → Prop) (isPunctuation : Nat → Bool) (isDigit : Char → Bool)
    (IsRange : NumberFormatter → List Part → Prop) : Prop where
  /-- §6.2.1, §6.2.2: a canonical form is well-formed, and its own canonical form. -/
  canonical_forms : ∀ t, A.isMatchedBy "unicode_bcp47_locale_id" t →
    A.isMatchedBy "unicode_bcp47_locale_id" (A.canonical t) ∧ A.canonical (A.canonical t) = A.canonical t
  /-- §6.2.3 -/
  default_locale : A.isMatchedBy "unicode_bcp47_locale_id" A.defaultLocale ∧ A.canonical A.defaultLocale = A.defaultLocale ∧ A.extension A.defaultLocale = none
  /-- §6.5: a named time zone is a Zone or a Link of the database, in its spelling. -/
  time_zones : ∀ z ∈ A.zones, z ∈ A.zoneNames
  /-- §6.3, §6.4 -/
  currencies : isIncreasing A.currencies ∧ ∀ c ∈ A.currencies, isCurrency c
  /-- §6.7, §6.7.1 -/
  numbering_systems : isIncreasing A.numberingSystems ∧ (∀ n ∈ A.numberingSystems, isPlainName n) ∧ ∀ n ∈ withDigits, n ∈ A.numberingSystems
  /-- §6.8, §6.8.1 -/
  collations : isIncreasing A.collations ∧ ∀ c ∈ A.collations, isName c
  /-- §6.9, §6.9.1: with a calendar all of its other names are there, and with one of these the calendar. -/
  calendars : isIncreasing A.calendars ∧ (∀ c ∈ A.calendars, isName c ∨ c = "iso8601") ∧ "iso8601" ∈ A.calendars ∧
    ∀ p ∈ A.calendarAliases, p.1 ∈ A.calendars ↔ p.2 ∈ A.calendars
  /-- §9, §9.1: an Available Locales List. -/
  available_locales : ∀ s ∈ services, (A.available s).Nodup ∧ A.defaultLocale ∈ A.available s ∧
    ∀ t ∈ A.available s, A.isMatchedBy "unicode_bcp47_locale_id" t ∧ A.canonical t = t ∧ A.extension t = none
  /-- §9.1: "a less narrow language tag" goes with one of several subtags. -/
  fallbacks : ∀ s ∈ services, ∀ t ∈ A.available s, ∀ language more, subtags t = language :: more → more ≠ [] →
    (∃ u ∈ A.available s, ∃ fewer, subtags u = language :: fewer ∧ fewer.Sublist more ∧ fewer ≠ more) ∧
    ∀ script region rest, more = script :: region :: rest → A.isMatchedBy "unicode_script_subtag" (.ofList script) →
      A.isMatchedBy "unicode_region_subtag" (.ofList region) → ∃ u ∈ A.available s, subtags u = [language, region]
  /-- §9.1: the data has a field for each locale, and there one for each relevant key, with a List of values. -/
  locale_data : ∀ s ∈ services, ∀ slot ∈ slotsOf s, ∀ t ∈ A.available s, ∀ key ∈ relevantKeys s, (A.data s slot t).has key (isListOfTypes A key)
  /-- §9.2.4: what is found is available, with the extension sequence of a locale that was asked for. -/
  best_fit : ∀ available requested found extension, A.bestFit available requested = some (found, extension) →
    found ∈ available ∧ ∃ t ∈ requested, extension = A.extension t
  /-- §10.2.3; `locale_data` has what is asked of `co` and `kf`. -/
  collator_data : ∀ t ∈ A.available "Collator", (∀ slot ∈ slotsOf "Collator", (A.data "Collator" slot t).has "ignorePunctuation" (·.isBool)) ∧
    (A.data "Collator" "SearchLocaleData" t).has "sensitivity" (·.isOneOf ["base", "accent", "case", "variant"])
  /-- §10.3.3.2: a consistent comparator (ECMA-262 §23.1.3.30.1), for which canonically equivalent Strings are the same. -/
  compares_consistently : ∀ o x y z, A.compare o x x = 0 ∧ (A.compare o x y < 0 ↔ 0 < A.compare o y x) ∧
    (A.compare o x y ≤ 0 → A.compare o y z ≤ 0 → A.compare o x z ≤ 0) ∧ (equivalent x y → A.compare o x y = 0)
  /-- §10.3.3.2, Table 4: what counts as a difference, by the sensitivity. -/
  compares_by_sensitivity : ∀ locale, ∃ levels : List Nat → Levels, ∀ sensitivity x y,
    A.compare { locale, sensitivity, ignorePunctuation := false } x y = 0 ↔ Levels.Same sensitivity (levels x) (levels y)
  /-- §10.3.3.2. Punctuation that parts what belongs together is still in its way (`docs/disagreements.md`). -/
  ignores_punctuation : ∀ o, o.ignorePunctuation = true → ∀ x y, (∀ u ∈ y, isPunctuation u) → ∀ z, A.joins o.locale x z = false →
    A.compare o (x ++ y ++ z) (x ++ z) = 0
  /-- §11.2.3; `locale_data` has what is asked of `hc` and `nu`. -/
  date_time_data : ∀ t ∈ A.available "DateTimeFormat", let d := A.data "DateTimeFormat" "LocaleData" t
    d.has "hourCycle" (·.isOneOf ["h11", "h12", "h23", "h24"]) ∧ d.has "hourCycle12" (·.isOneOf ["h11", "h12"]) ∧ d.has "hourCycle24" (·.isOneOf ["h23", "h24"])
  /-- §11.2.3, §11.2.3.1 to §11.2.3.4: the formats of each calendar. -/
  formats : ∀ t ∈ A.available "DateTimeFormat", (A.data "DateTimeFormat" "LocaleData" t).has "formats" (·.hasAll A.calendars isListOfFormats)
  /-- §11.2.3, §11.2.3.5 to §11.2.3.10: the styles of each calendar. -/
  date_time_styles : ∀ t ∈ A.available "DateTimeFormat", (A.data "DateTimeFormat" "LocaleData" t).has "styles" (·.hasAll A.calendars isStyles)
  /-- §12.2.3 -/
  display_names : ∀ t ∈ A.available "DisplayNames", isDisplayNamesData A (A.data "DisplayNames" "LocaleData" t)
  /-- §13.2.3 -/
  duration_data : ∀ t ∈ A.available "DurationFormat", isDurationData (A.data "DurationFormat" "LocaleData" t)
  /-- §14.2.3 -/
  list_data : ∀ t ∈ A.available "ListFormat", isListData (A.data "ListFormat" "LocaleData" t)
  /-- §15.5.17: a weekend has a day or more, in their order. -/
  week_info : ∀ locale, (A.week locale).1 ∈ List.range' 1 7 ∧ (A.week locale).2 ≠ [] ∧ (A.week locale).2.Sublist (List.range' 1 7)
  /-- §16.2.3: the patterns of numbers. -/
  number_data : ∀ t ∈ A.available "NumberFormat", isNumberData isDigit (A.data "NumberFormat" "LocaleData" t)
  /-- §16.2.3: the patterns of notations. -/
  notation_data : ∀ t ∈ A.available "NumberFormat", isNotationData (A.data "NumberFormat" "LocaleData" t)
  /-- §16.5.21: two ranges of one formatter with other texts stay ranges with other texts. -/
  collapses_without_ambiguity : ∀ f a b, IsRange f a → IsRange f b → textOf a ≠ textOf b → textOf (A.collapse f a) ≠ textOf (A.collapse f b)
  /-- §17.3.2, §17.5.1, §17.5.3: the categories of a locale are in their order, and no number and no range has another one. -/
  plural_categories : ∀ l t, (A.categories l t).Sublist ["zero", "one", "two", "few", "many", "other"] ∧ "other" ∈ A.categories l t ∧
    ∀ n c x, A.plural l t n c x ∈ A.categories l t ∧ ∀ y, A.pluralOfRange l t n c x y ∈ A.categories l t
  /-- §18.2.3 -/
  relative_time_data : ∀ t ∈ A.available "RelativeTimeFormat", isRelativeTimeData (A.categories t "cardinal") (A.data "RelativeTimeFormat" "LocaleData" t)
  /-- §20.1.2.1: the languages for which Unicode has mappings of their own are there (`SpecialCasing.txt`), and all others have those of `und`. -/
  case_mapping : (∀ l ∈ ["az", "lt", "tr"], l ∈ A.caseLocales) ∧ ∀ upper l x, l ∉ A.caseLocales → A.changeCase upper l x = A.changeCase upper "und" x

/-- §16.5.21: an implementation that returns the parts of a range as they are introduces no ambiguity. -/
theorem unmodified_has_no_ambiguity {A : Answers} (h : ∀ f parts, A.collapse f parts = parts) (IsRange : NumberFormatter → List Part → Prop) :
    ∀ f a b, IsRange f a → IsRange f b → textOf a ≠ textOf b → textOf (A.collapse f a) ≠ textOf (A.collapse f b) :=
  fun f a b _ _ hab => by rw [h, h]; exact hab

end Intl

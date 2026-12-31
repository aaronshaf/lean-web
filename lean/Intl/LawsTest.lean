import Intl.Laws

/-!
# A small implementation

It has English and nothing else, and as little of it as ECMA-402 asks for. It shows that everything that `Intl.Lawful` asks can be had at once.
-/

namespace Intl.LawsTest

open Intl

/-! ## Its data -/

def record (names : List String) (value : String → Datum) : Datum := .record (names.map fun n => (n, value n))
def texts (all : List String) : Datum := .list (all.map .text)

/-- The parts of a pattern, by the names of components. -/
def places (fields : List String) : String := " ".intercalate (fields.map fun f => "{" ++ f ++ "}")

/-- The first value of a component. -/
def valueFor (component : String) : Datum :=
  if component == "fractionalSecondDigits" then .number 1 else .text (((components.lookup component).map (·.1.headD "")).getD "")

/-- Both dates of a range with these components, with a dash between them. -/
def range (fields : List String) : Datum :=
  let part (source pattern : String) : Datum := .record [("Source", .text source), ("Pattern", .text pattern)]
  .record [("Default", .record (fields.map (fun f => (f, valueFor f)) ++
    [("PatternParts", .list [part "startRange" (places fields), part "shared" " – ", part "endRange" (places fields)])]))]

def format (fields : List String) : Datum :=
  .record (fields.map (fun f => (f, valueFor f)) ++ [("pattern", .text (places fields)), ("rangePatterns", range fields)] ++
    if fields.contains "hour" then [("pattern12", .text (places (fields ++ ["ampm"]))), ("rangePatterns12", range fields)] else [])

def dates : Datum := .record [
  ("ca", texts ["iso8601"]), ("hc", .list [.null, .text "h11", .text "h12", .text "h23", .text "h24"]), ("nu", texts ["latn"]),
  ("hourCycle", .text "h12"), ("hourCycle12", .text "h12"), ("hourCycle24", .text "h23"),
  ("formats", .record [("iso8601", .list (subsets.map format))]),
  ("styles", .record [("iso8601", .record [
    ("Date", record styles fun _ => format ["year", "month", "day"]), ("Time", record styles fun _ => format ["hour", "minute"]),
    ("Connector", record styles fun _ => .text "{1}, {0}"),
    ("DateTimeRangeFormat", record styles fun _ => record styles fun _ => .record [("rangePatterns", range ["day", "hour"])])])])]

def names (code name : String) : Datum := record widths fun _ => .record [(code, .text name)]

def displayNames : Datum := .record [("types", .record [
  ("language", record ["dialect", "standard"] fun _ => names "en" "English"), ("region", names "GB" "United Kingdom"), ("script", names "Latn" "Latin"),
  ("currency", names "EUR" "Euro"), ("calendar", names "iso8601" "ISO 8601"), ("dateTimeField", names "day" "day")])]

def durations : Datum := .record [("nu", texts ["latn"]),
  ("DigitalFormat", .record [("latn", .record [("HourMinuteSeparator", .text ":"), ("MinuteSecondSeparator", .text ":"), ("TwoDigitHours", .bool false)])])]

def lists : Datum := record ["conjunction", "disjunction", "unit"] fun _ => record widths fun _ =>
  .list [record ["Pair", "Start", "Middle", "End"] fun _ => .text "{0}, {1}"]

/-- The three patterns by the sign, with something in front. -/
def signs (before : String) : Datum := .record [("positivePattern", .text (before ++ "{plusSign}{number}")), ("zeroPattern", .text (before ++ "{number}")),
  ("negativePattern", .text (before ++ "{minusSign}{number}"))]

def numbers : Datum := .record [("nu", texts ["latn"]),
  ("patterns", .record [("decimal", signs ""), ("percent", signs "{percentSign}"),
    ("currency", .record [("fallback", record ["code", "symbol", "narrowSymbol", "name"] fun _ => record ["standard", "accounting"] fun _ => signs "{currencyCode}"),
      ("EUR", record ["code", "symbol", "narrowSymbol", "name"] fun _ => record ["standard", "accounting"] fun _ => signs "{currencyPrefix}")]),
    ("unit", .record [("fallback", record widths fun _ => signs "{unitPrefix}"), ("mile-per-hour", record widths fun _ => signs "{unitPrefix}")])]),
  ("notationSubPatterns", .record [("scientific", .text "{number}{scientificSeparator}{scientificExponent}"),
    ("compact", .record [("short", .record [("3", .text "{number}{compactSymbol}")]), ("long", .record [("3", .text "{number} {compactName}")])])])]

def relativeTimes : Datum := .record (("nu", texts ["latn"]) ::
  ["second", "minute", "hour", "day", "week", "month", "quarter", "year"].map fun unit => (unit, .record [
    ("future", .record [("one", .text ("in {0} " ++ unit)), ("other", .text ("in {0} " ++ unit ++ "s"))]),
    ("past", .record [("one", .text ("{0} " ++ unit ++ " ago")), ("other", .text ("{0} " ++ unit ++ "s ago"))]), ("0", .text ("this " ++ unit))]))

def collator : Datum := .record [("co", .list [.null]), ("kf", texts ["false", "upper", "lower"]), ("kn", texts ["false", "true"]),
  ("sensitivity", .text "variant"), ("ignorePunctuation", .bool false)]

/-! ## Its answers -/

/-- The letters of a text without punctuation, where that is asked for. -/
def letters (o : CollatorOptions) (s : List Nat) : List Nat := if o.ignorePunctuation then s.filter (!Nat.beq · 0x2D) else s

/-- How three outcomes are numbers. -/
def sign : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

def english : Behaviour where
  defaultLocale := "en"
  isMatchedBy nonterminal text := [("unicode_bcp47_locale_id", "en"), ("unicode_language_id", "en"), ("unicode_region_subtag", "GB"),
    ("unicode_script_subtag", "Latn"), ("type", "iso8601")].contains (nonterminal, text)
  canonical t := t
  zoneNames := ["Europe/London", "UTC"]
  zones := ["UTC"]
  currencies := ["EUR", "GBP"]
  numberingSystems := withDigits
  collations := []
  calendars := ["iso8601"]
  calendarAliases := [("ethiopic-amete-alem", "ethioaa"), ("islamicc", "islamic-civil")]
  available _ := ["en"]
  data service _ _ := match service with
    | "Collator" => collator
    | "DateTimeFormat" => dates
    | "DisplayNames" => displayNames
    | "DurationFormat" => durations
    | "ListFormat" => lists
    | "NumberFormat" => numbers
    | "RelativeTimeFormat" => relativeTimes
    | _ => .record []
  extension _ := none
  categories _ _ := ["one", "other"]
  plural _ _ _ _ number := some (if number == "1" then "one" else "other")
  pluralOfRange _ _ _ _ _ _ := "other"
  week _ := some (1, [6, 7])
  caseLocales := ["az", "lt", "tr"]
  changeCase _ _ x := x

/-- How it compares strings: by their code units. -/
def byUnits : Comparison where
  compare o x y := sign (Ord.compare (letters o x) (letters o y))
  joins _ _ _ := false

theorem sign_eq_zero {o : Ordering} : sign o = 0 ↔ o = .eq := by cases o <;> decide
theorem sign_lt {o : Ordering} : sign o < 0 ↔ o = .lt := by cases o <;> decide
theorem lt_sign {o : Ordering} : 0 < sign o ↔ o = .gt := by cases o <;> decide
theorem sign_le {o : Ordering} : sign o ≤ 0 ↔ o.isLE := by cases o <;> decide

theorem english_has_types : ∀ s ∈ "Collator" :: services, ∀ slot ∈ slotsOf s, ∀ t ∈ english.available s, ∀ key ∈ relevantKeys s,
    (english.data s slot t).has key (isListOfTypes english key) := by decide +kernel

theorem english_has_services : ∀ s ∈ "Collator" :: services, LawfulService english s := fun s hs => {
  available_locales := (by decide +kernel : ["en"].Nodup ∧ "en" ∈ ["en"] ∧ ∀ t ∈ ["en"], english.isMatchedBy "unicode_bcp47_locale_id" t ∧ english.canonical t = t ∧ english.extension t = none)
  fallbacks := fun t ht language more h hm => by
    rw [List.mem_singleton.1 ht] at h
    exact absurd (List.cons.inj ((by decide +kernel : subtags "en" = [['e', 'n']]) ▸ h)).2.symm hm
  locale_data := english_has_types s hs }

/-- spec 017 FR4, spec 005 FR13: what `Lawful` asks of an implementation can be fulfilled, all of it together. -/
theorem english_is_lawful : Lawful english (·.isDigit) where
  default_locale := by decide +kernel
  time_zones := by decide +kernel
  currencies := by decide +kernel
  numbering_systems := by decide +kernel
  collations := by decide +kernel
  calendars := by decide +kernel
  each_service s hs := english_has_services s (List.mem_cons_of_mem _ hs)
  date_time_data := by decide +kernel
  formats := by decide +kernel
  date_time_styles := by decide +kernel
  display_names := by decide +kernel
  duration_data := by decide +kernel
  list_data := by decide +kernel
  week_info := ⟨fun _ first weekend h => by
    simp only [english, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    decide +kernel, fun _ _ _ _ => rfl⟩
  number_data := by decide +kernel
  notation_data := by decide +kernel
  plural_categories _ _ _ _ := by
    simp only [english]
    refine ⟨by decide +kernel, by decide +kernel, fun _ _ => ⟨fun x category h => ?_, fun _ _ _ _ => by decide +kernel⟩⟩
    obtain rfl := Option.some.inj h
    split <;> decide +kernel
  relative_time_data := by decide +kernel
  case_mapping := ⟨by decide +kernel, fun _ _ _ _ => rfl⟩

/-- spec 017 FR4, spec 005 FR13 (§10.2.3, §10.3.3.2): and so can what it asks of the comparison of strings. -/
theorem english_compares_lawfully : LawfulCollator english byUnits (· = ·) (Nat.beq · 0x2D) where
  service := english_has_services _ List.mem_cons_self
  collator_data := by decide +kernel
  compares_consistently o x y z := by
    simp only [byUnits, sign_eq_zero, sign_lt, lt_sign, sign_le]
    refine ⟨Std.ReflCmp.compare_self, ?_, fun h h' => Std.TransCmp.isLE_trans h h', fun h => by rw [h]; exact Std.ReflCmp.compare_self⟩
    rw [Std.OrientedCmp.eq_swap (cmp := Ord.compare) (a := letters o x)]
    cases Ord.compare (letters o y) (letters o x) <;> decide
  compares_by_sensitivity locale := by
    refine ⟨fun x => ⟨x, [], [], []⟩, fun sensitivity x y => ?_⟩
    simp only [byUnits, letters, sign_eq_zero, Std.LawfulEqCmp.compare_eq_iff_eq]
    cases sensitivity <;> simp [Levels.Same]
  ignores_punctuation o ho x y hy z _ := by
    have : y.filter (!Nat.beq · 0x2D) = [] := List.filter_eq_nil_iff.2 fun u hu => by rw [hy u hu]; decide
    simp only [byUnits, letters, ho, ite_true, List.filter_append, this, List.append_nil, sign_eq_zero]
    exact Std.ReflCmp.compare_self

/-! ## What the checks refuse -/

/-- A field of a Record with another value, or without the field. -/
def with' (d : Datum) (f : String) (v : Option Datum) : Datum := match d with
  | .record fields => .record (fields.filter (·.1 != f) ++ (v.map fun v => (f, v)).toList)
  | d => d

/-- spec 017 FR4, spec 005 FR13 (§11.2.3.1): a format without a field that its pattern has a place for, one with a field too many or a value that is none, without the patterns
of ranges, and one for twelve hours without the rest of its pattern or without a word for the half of the day. In a list each set of fields is there by a format of its own: one that has "hour, minute" only as its form for
twelve hours doesn't count for that set, and one with a period of the day there does. -/
theorem other_formats_are_refused :
    let f := format ["day", "hour", "minute"]
    let twelve (whole fields : List String) := with' (format whole) "FormatOfTwelveHours" (some (format fields))
    let without (fields : List String) := (subsets.filter (· != fields)).map format
    isFormat f = true ∧ [with' f "day" none, with' f "month" (some (.text "long")), with' f "minute" (some (.text "long")), with' f "rangePatterns" none,
      with' f "pattern12" none, with' f "rangePatterns12" none, with' f "pattern12" (some (.text "{hour}:{minute} {ampm}")),
      with' f "pattern12" (some (.text "{day} {hour}:{minute}")), with' f "pattern" (some (.text "{day}, {hour}"))].any isFormat = false ∧
    isListOfFormats (.list (subsets.map format)) = true ∧ isListOfFormats (.list ((subsets.drop 1).map format)) = false ∧
    isListOfFormats (.list (twelve ["day", "hour"] ["minute", "hour"] :: without ["minute", "hour"])) = false ∧
    isListOfFormats (.list (twelve ["day", "hour"] ["hour", "dayPeriod"] :: without ["hour", "dayPeriod"])) = true ∧
    isListOfFormats (.list (format ["day"] :: format ["day"] :: subsets.map format)) = false ∧
    isListOfFormats (.list (format ["day"] :: with' (format ["day"]) "day" (some (.text "numeric")) :: subsets.map format)) = true := by decide +kernel

/-- spec 017 FR4, spec 005 FR13 (§11.2.3.2 to §11.2.3.8): patterns of ranges without a default, under a name that is none, and with a part of nobody; and styles without a
connector, or without the ranges. -/
theorem other_ranges_are_refused :
    let r := range ["day"]
    let s := ((dates.get? "styles").bind (·.get? "iso8601")).getD .null
    isRangePattern r = true ∧ isRangePattern (.record []) = false ∧ isRangePattern (with' r "Week" (r.get? "Default")) = false ∧
    isRangePattern (.record [("Default", .record [("PatternParts", .list [.record [("Source", .text "both"), ("Pattern", .text "–")]])])]) = false ∧
    isStyles s = true ∧ ["Date", "Time", "Connector", "DateTimeRangeFormat"].all (fun f => !isStyles (with' s f none)) = true ∧
    isStyles (with' s "Connector" (some (record styles fun _ => .text "{1}"))) = false := by decide +kernel

/-- spec 017 FR4, spec 005 FR13 (§16.2.3): the pattern of what is negative without a sign, one with a digit, a currency by a name that is none, and a unit that is not sanctioned. -/
theorem other_number_patterns_are_refused :
    let isOne := areSignPatterns (·.isDigit) [] []
    let patterns := (numbers.get? "patterns").getD .null
    let withPatterns (f : String) (v : Datum) := with' numbers "patterns" (some (with' patterns f (some v)))
    isOne (signs "") = true ∧ isOne (with' (signs "") "negativePattern" (some (.text "{number}"))) = false ∧ isOne (signs "1") = false ∧
    isNumberData (·.isDigit) numbers = true ∧ isNumberData (·.isDigit) (withPatterns "percent" (signs "")) = false ∧
    ["currency", "unit"].all (fun f => !isNumberData (·.isDigit) (withPatterns f (with' ((patterns.get? f).getD .null) "euro" (((patterns.get? f).getD .null).get? "fallback")))) = true ∧
    ["currency", "unit"].all (fun f => !isNumberData (·.isDigit) (withPatterns f (with' ((patterns.get? f).getD .null) "fallback" none))) = true ∧
    isNotationData (with' numbers "notationSubPatterns" none) = false := by decide +kernel

/-- spec 017 FR4, spec 005 FR13 (§10.2.3, §14.2.3, §18.2.3, §12.2.3): values that no key has, templates with a part twice or in the other order, a locale with a third plural
category, and a name that is no code. -/
theorem other_data_are_refused :
    isListOfTypes english "co" (.list [.null, .text "standard"]) = false ∧ isListOfTypes english "co" (.list []) = false ∧
    isListOfTypes english "kf" (texts ["true"]) = false ∧ isListOfTypes english "nu" (texts []) = false ∧ isListOfTypes english "nu" (texts ["native"]) = false ∧
    ["{0}", "{1} {0}", "{0} {1} {0}", "{0} {1}{1}"].all (fun s => !isTemplate (.text s)) = true ∧
    isRelativeTimeData ["one", "other"] relativeTimes = true ∧ isRelativeTimeData ["one", "two", "other"] relativeTimes = false ∧
    isRelativeTimeData ["one", "other"] (with' relativeTimes "week" none) = false ∧
    isDisplayNamesData english displayNames = true ∧ areNames isCurrency (names "euro" "Euro") = false := by decide +kernel

/-- spec 017 FR4, spec 005 FR13 (§6.3 to §6.9): what a name is, and what it isn't. -/
theorem names_are_names :
    (["latn", "phonebk", "islamic-civil"].map isName, ["", "Latn", "iso8601", "-a", "a--b"].map isName) = ([true, true, true], [false, false, false, false, false]) ∧
    (["EUR", "eur", "EURO", "E1R"].map isCurrency) = [true, false, false, false] ∧
    (["day", "mile-per-hour", "mile-scandinavian", "per-day", "day-per-", "light-year"].map isUnit) = [true, true, true, false, false, false] ∧
    ["0", "-1", "0.5", "1e+21", "1e-7", "NaN", "-Infinity", "5e-324"].map isNumeral = List.replicate 8 true ∧
    ["", "-", ".5", "1.", "01", "-0", "1.50", "1e21", "-NaN"].map isNumeral = List.replicate 9 false ∧
    isIncreasing ["ab", "b", "ba"] = true ∧ isIncreasing ["b", "ab"] = false ∧ isIncreasing ["a", "a"] = false := by decide +kernel

end Intl.LawsTest

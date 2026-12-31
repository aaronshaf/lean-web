import Intl.Behaviour
import Intl.Gen.Next.Later.Program
import Intl.IdentifiersTest
import Intl.Model
import Intl.Syntax.Editions

/-!
# The checks of an implementation notice what is wrong

`Implementation.is_lawful` is worth as much as the checks before it. Here is the small release of `IdentifiersTest`, which has a few locales and nearly nothing else, and what the checks say of it.
-/

namespace Intl.BehaviourTest

open IdentifiersTest (small)

/-- An implementation with the small release and without time zones. -/
def I : Implementation := Implementation.ofRelease Syntax.latest small (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "he" id

/-- The laws that the data of Hebrew break there, by the services. -/
def ofHebrew : List (String × List String) := services.map fun s => (s, I.behaviour.wrongIn isDecimal s "he")

/-- spec 017 FR4, spec 005 FR13: a release without numbering systems, and a locale without formats, patterns and lists, break the laws about them. -/
def noticed : Bool :=
  I.behaviour.wrongInAll == ["numbering_systems"] && ofHebrew == [
    ("DateTimeFormat", ["locale_data", "formats", "date_time_styles"]), ("DisplayNames", []), ("DurationFormat", ["locale_data", "duration_data"]), ("ListFormat", ["list_data"]),
    ("NumberFormat", ["locale_data", "number_data", "notation_data"]), ("PluralRules", []), ("RelativeTimeFormat", ["locale_data", "relative_time_data"]), ("Segmenter", [])]

/-- spec 017 FR4, spec 005 FR13: where a run gets no answer, the laws don't hold either. A tag that no locale has gets no plural category, and what is no identifier has no canonical form. -/
def withoutAnswers : Bool :=
  (I.behaviour.plural "xx" "cardinal" "standard" "" "1").isNone && I.behaviour.categories "xx" "cardinal" == [] && I.behaviour.pluralOfRange "xx" "cardinal" "" "" "other" "other" == "" && I.behaviour.wrongIn isDecimal "PluralRules" "xx" == ["plural_categories, cardinal", "plural_categories, ordinal"] &&
    I.behaviour.canonical "xx" == "xx" && I.behaviour.canonical "not a tag" == ""

/-- spec 017 FR4: the calendars that the laws speak of are those that the steps give in the program that runs with ECMA-402. -/
def calendarsOfTheProgram : Bool :=
  ((withAnswers Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program).algs.find? n%"AvailableCalendars").map textsReturnedBy == some I.behaviour.calendars && I.behaviour.calendars.length == 18

/-- spec 017 FR4 (§20.1.2.1): the languages with letters of their own are those that `SpecialCasing.txt` has a mapping for. -/
def languagesOfTheDatabase : Bool := ((Unicode.reference.specialCases.filterMap (·.language)).eraseDups.mergeSort fun a b => a ≤ b) == Answers.caseLocales

/-- spec 017 FR20 (§19.7.1): which pieces are words. A cedilla by itself and the voicing mark of Japanese are among the letters that words are found by, though neither is one by its category, and a mark is none, though U+0345 is
alphabetic. The answers are those of V8, SpiderMonkey and JavaScriptCore. -/
def piecesThatAreWords : Bool :=
  [[0x61], [0x31], [0xB8], [0x309B], [0x4E00], [0x3042], [0x30A2], [0xE01], [0x5D0, 0x22, 0x5D0], [0x61, 0x301], [0x5F, 0x5F]].all (Answers.isWord Unicode.reference) &&
    [[0x20], [0x20, 0x345], [0x345], [0x301], [0xBD], [0x2E], [0x1F600], [0x1F1E6, 0x1F1E7]].all (!Answers.isWord Unicode.reference ·)

/-- Chinese in two scripts, Serbian of Montenegro in both of its own, and Kurdish in one that is not the likely one. -/
def scripts : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf (["main/zh", "main/zh_Hans_HK", "main/zh_Hant_HK", "main/sr", "main/sr_Cyrl_ME", "main/sr_Latn_ME", "main/ku", "main/ku_Latn_IQ"].map
    (fun path => (path, ["0|ldml"])) ++ [
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=zh|%to=zh_Hans_CN", "2|likelySubtag|@from=zh_HK|%to=zh_Hant_HK", "2|likelySubtag|@from=sr|%to=sr_Cyrl_RS",
    "2|likelySubtag|@from=sr_ME|%to=sr_Latn_ME", "2|likelySubtag|@from=ku|%to=ku_Latn_TR", "2|likelySubtag|@from=ku_IQ|%to=ku_Arab_IQ"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])])) (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "zh" id

/-- spec 017 FR4 (§9.1): a tag without its script has the document of the likely script, whichever comes first, or none: `ku-IQ` has that of `ku` by inheritance. -/
def withoutTheirScript : Bool :=
  scripts.locales == [("ku", "ku"), ("ku-IQ", "ku_IQ"), ("ku-Latn-IQ", "ku_Latn_IQ"), ("sr", "sr"), ("sr-Cyrl-ME", "sr_Cyrl_ME"), ("sr-Latn-ME", "sr_Latn_ME"), ("sr-ME", "sr_Latn_ME"),
    ("zh", "zh"), ("zh-HK", "zh_Hant_HK"), ("zh-Hans-HK", "zh_Hans_HK"), ("zh-Hant-HK", "zh_Hant_HK")]

/-- spec 017 FR3, spec 003 FR13: the grammars that a version of the locale data is read by; with another version nothing runs. -/
def versions : Bool :=
  ["48", "48-2", "49-1"].all (fun version => (Syntax.textsOf? version).isSome) && ["47", "48-1", "480", "50", ""].all fun version => (Syntax.textsOf? version).isNone

/-- The languages of Norway with the names of two currencies, and a Japanese calendar that has the eras of the Gregorian one before its own. -/
def norway : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/nn", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=RUB", "4|displayName|\"russiske rublar", "3|currency|@type=XYZ", "4|displayName|@count=other|\"own others"]),
  ("main/no", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=RUB", "4|displayName|\"russiske rubler", "4|displayName|@count=one|\"russisk rubel", "4|displayName|@count=other|\"russiske rubler (other)",
    "3|currency|@type=XYZ", "4|displayName|@count=0|\"none"]),
  ("main/root", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|eras", "5|eraAbbr", "6|era|@type=0|\"BC", "6|era|@type=1|\"AD", "3|calendar|@type=japanese", "4|eras", "5|eraAbbr",
    "6|era|@type=0|\"Taika", "6|era|@type=1|\"Hakuchi", "6|era|@type=2|\"Meiji"]),
  ("supplemental/supplementalData", ["0|supplementalData", "1|parentLocales", "2|parentLocale|%locales=nn|%parent=no", "1|calendarData", "2|calendar|@type=gregorian", "3|eras", "4|era|@type=0|%code=bce|%end=0-12-31",
    "4|era|@type=1|%code=ce|%start=1-01-01", "2|calendar|@type=japanese", "3|inheritEras|%calendar=gregorian", "3|eras", "4|era|@type=2|%code=meiji|%start=1868-10-23"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]) (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "nn" id

/-- spec 017 FR17 (UTS #35 Part 3, `#heading-330`): the name of a currency beside a number is that of its category in any parent, before a name for `other`, and that one before the name that no count is said of; the
name for exactly 0 or 1 is before them all. `1 russisk rubel` is what V8, SpiderMonkey and JavaScriptCore write in Nynorsk. -/
def namesOfCurrencies : Bool :=
  let name (code : String) (explicit : Option String) (category : String) : String := (norway.numbers "nn").currencyName code explicit category
  name "RUB" none "one" == "russisk rubel" && name "RUB" none "other" == "russiske rubler (other)" && name "RUB" none "few" == "russiske rubler (other)" && name "RUB" (some "1") "one" == "russisk rubel" &&
    name "XYZ" none "one" == "own others" && name "XYZ" (some "0") "other" == "none" && name "ABC" none "one" == "ABC"

/-- spec 017 FR12 (UTS #35 Part 4, `#Calendar_Data`): an era that a calendar has from another one has its name there, by its number there, and its years are counted as there. SpiderMonkey writes `100 AD` and `2 BC` for
these days of the Japanese calendar. -/
def erasOfAnotherCalendar : Bool :=
  let v := norway.dates "nn" "japanese"
  let w : Dates.Writer := { view := v, manner := { digits := _root_.id, firstDay := 1, minDays := 1, period := fun _ => "" }, daysIn := fun _ => 365, zone := fun _ _ => "" }
  let at_ (y : Int) (m d : Nat) : Option (String × Int) := (ruleOf? "japanese").map fun C =>
    let day := Zones.daysFromCivil y m d
    let (era, year) := Answers.eraOf (norway.eras "japanese") C day (C.partsOf day).year
    let (eraOf, number) := Answers.readEra ((era.map Answers.eraText).getD "")
    (w.field { era := number, eraOf, year, extendedYear := year, relatedYear := year, month := 1, day := 1, dayOfYear := 1, weekday := 1, modifiedJulianDay := 0 } 'G' 1, year)
  [at_ 100 6 1, at_ (-1) 6 1, at_ 1868 10 22, at_ 1868 10 23, at_ 1870 1 1] == [some ("AD", 100), some ("BC", -1), some ("AD", 1868), some ("Meiji", 1), some ("Meiji", 3)] &&
    Answers.readEra "BC" == (none, 0) && Answers.readEra "AD" == (none, 1) && Answers.readEra "236" == (none, 236)

end Intl.BehaviourTest

open Intl.BehaviourTest

#guard noticed
#guard withoutAnswers
#guard calendarsOfTheProgram
#guard languagesOfTheDatabase
#guard piecesThatAreWords
#guard versions
#guard namesOfCurrencies
#guard erasOfAnotherCalendar
#guard withoutTheirScript

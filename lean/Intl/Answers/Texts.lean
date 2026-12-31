import Intl.Answers.Numbers
import Intl.Dates.Joined
import Intl.Lists
import Intl.Names.Display

/-!
# Answers about names, lists and relative times

The locale data of DisplayNames, ListFormat, RelativeTimeFormat and DurationFormat (§12.2.3, §13.2.3, §14.2.3, §18.2.3), and which pattern joins two parts of a list (§14.5.2).
-/

namespace Intl.Answers

open Ecma Names
open Data (Path Step)

variable {O : Ops}

/-! ## DisplayNames -/

/-- The name of a code, of a type and in a style of §12.2.3; `none` where the data has none. -/
def displayName? (I : Implementation) (name type display style code : String) : Option String :=
  let v : Names.View := { I, name, alt := if style == "long" then none else some "short" }
  let asItStands (usage : String) : Option String → Option String := Option.map (Numbers.inContext I name usage I.names)
  match type with
  | "language" => asItStands "languages" ((Locale.Id.read I.grammars.core code).bind fun id => v.language? (display == "dialect") id.language)
  | "region" => asItStands "territory" (v.region? code)
  | "script" => asItStands "script" (v.scriptAlone? code)
  | "currency" =>
    let own (last : Step) : Option String := I.text? name (Numbers.currencyPath code ++ [last])
    match style with
    | "long" => asItStands "currencyName" (own "displayName")
    | "narrow" => own (.of "symbol" [("alt", "narrow")])
    | _ => own "symbol"
  | "calendar" => asItStands "keyValue" (v.value? "u" "ca" code)
  | "dateTimeField" => v.field? code (if style == "long" then "" else "-" ++ style)
  | _ => none

/-- The [[LocaleData]] of DisplayNames below the field of a locale. -/
def displayNamesField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  let asked (path : List String) : Answer O := .asked "%Intl.DisplayNames%" ("LocaleData" :: locale :: path)
  let styles (path : List String) : Answer O := .record n%"Record" [(n%"narrow", asked (path ++ ["narrow"])), (n%"short", asked (path ++ ["short"])),
    (n%"long", asked (path ++ ["long"]))]
  match path with
  | [] => .record n%"Record" [(n%"types", .record n%"Record" [
      (n%"language", .record n%"Record" [(n%"dialect", styles ["language", "dialect"]), (n%"standard", styles ["language", "standard"])]),
      (n%"region", styles ["region", ""]), (n%"script", styles ["script", ""]), (n%"currency", styles ["currency", ""]),
      (n%"calendar", styles ["calendar", ""]), (n%"dateTimeField", styles ["dateTimeField", ""])])]
  | [type, display, style, code] => match displayName? I name type display style code with
    | some text => .text text
    | none => .absent
  | _ => .absent

/-! ## ListFormat -/

def patternsRecord (p : Lists.Patterns) : Answer O :=
  .record n%"Record" [(n%"Pair", .text p.two), (n%"Start", .text p.start), (n%"Middle", .text p.middle), (n%"End", .text p.last)]

/-- What the data calls the lists of a [[Type]] and a [[Style]]. -/
def listType (type style : String) : String :=
  let base := match type with
    | "conjunction" => "standard"
    | "disjunction" => "or"
    | _ => "unit"
  if style == "long" then base else base ++ "-" ++ style

/-- The [[LocaleData]] of ListFormat for a locale: the patterns, and the same with a word that changes before some texts. -/
def listFormatField (I : Implementation) (name : String) (path : List String) : Answer O :=
  let set (type style : String) : Answer O :=
    let type := listType type style
    orMissing n%"listPatterns" ((Lists.patternsOf? I name type).map fun p => .listOf ((p :: ((Lists.changeOf? I.asIcu name type).map (·.apply p)).toList).map patternsRecord))
  let styles (type : String) : Answer O :=
    .record n%"Record" ([(n%"long", "long"), (n%"short", "short"), (n%"narrow", "narrow")].map fun (field, style) => (field, set type style))
  match path with
  | [] => .record n%"Record" [(n%"conjunction", styles "conjunction"), (n%"disjunction", styles "disjunction"), (n%"unit", styles "unit")]
  | _ => .absent

/-- `TemplateIndex ( _listFormat_, _first_, _second_ )`: the second one is a String, or the List of parts that the rest of the list has become. It can have half of a surrogate pair in it, which is a letter of no language. -/
def templateIndex (I : Implementation) : Operation O
  | [format, _, second] => fun σ => orMissing n%"TemplateIndex" (do
    let name ← nameOfTag I (← textField σ format n%"Locale")
    let text ← match elementsOf σ second with
      | some parts => (parts.head?).bind fun part => (fieldOf σ part n%"Value").bind readableText
      | none => readableText second
    let change := Lists.changeOf? I.asIcu name (listType (← textField σ format n%"Type") (← textField σ format n%"Style"))
    some (.pure (.math (.int (if change.any (·.holds text) then 1 else 0))))) σ
  | _ => .missing n%"TemplateIndex"

/-! ## RelativeTimeFormat -/

def units : List String := ["second", "minute", "hour", "day", "week", "month", "quarter", "year"]

/-- The [[LocaleData]] of RelativeTimeFormat below the field of a locale (`#Calendar_Fields`). -/
def relativeTimeField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  match path with
  | [] =>
    let widths := units ++ units.map (· ++ "-short") ++ units.map (· ++ "-narrow")
    .record n%"Record" ((n%"nu", .texts (systemsOf I name)) ::
      widths.map fun unit => (nameOf unit, .asked "%Intl.RelativeTimeFormat%" ["LocaleData", locale, unit]))
  | [unit, field] =>
    if field == "past" || field == "future" then
      .record n%"Record" ((I.pluralRules false name).categories.map fun category =>
        (nameOf category, orMissing n%"relativeTimePattern" ((Dates.relativePattern? I name unit (field == "past") category).map .text)))
    else match (readInteger field).bind (Dates.relativeName? I name unit) with
      | some text => .text text
      | none => .absent
  | _ => .absent

/-! ## DurationFormat -/

/-- The [[LocaleData]] of DurationFormat below the field of a locale: how a time of hours, minutes and seconds is written. What stands between them belongs to a numbering system (`#Number_Symbols`, `timeSeparator`), as in the
engines, and whether hours have two digits to the pattern of a duration (`#durationUnit`). -/
def durationFormatField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  match path with
  | [] => .record n%"Record" [(n%"nu", .texts (systemsOf I name)), (n%"DigitalFormat", .asked "%Intl.DurationFormat%" ["LocaleData", locale, "DigitalFormat"])]
  | ["DigitalFormat", system] =>
    let separator : Answer O := orMissing n%"timeSeparator" (((I.numbers name system).symbol? "timeSeparator").map .text)
    .record n%"Record" [(n%"HourMinuteSeparator", separator), (n%"MinuteSecondSeparator", separator),
      (n%"TwoDigitHours", .bool ((((Numbers.durationPattern? I name "hms").getD "").toLower.splitOn "hh").length > 1))]
  | _ => .absent

def ofTexts (I : Implementation) : List (Name × Operation O) := [(n%"TemplateIndex", templateIndex I)]

end Intl.Answers

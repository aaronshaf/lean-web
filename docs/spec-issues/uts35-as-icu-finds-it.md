# Unicode's locale data as ICU finds them

**Clause**: UTS #35, revision 79 (CLDR 49), Parts 1 to 4; the places are in the table, by the anchor of their section. All are in revision 76 (CLDR 48), too.

**The problem.** The text says how a value is found in the locale data, and which form of it is taken. ICU finds some by other rules, and V8, SpiderMonkey and JavaScriptCore have their answers from ICU. So here a sentence of UTS #35 can be right, written and tested, and no profile does what it says.

| Place | What the text says | What all three engines do |
|---|---|---|
| Part 1, `#RG_KEY_VALUE`, `#SUBDIVISION_CODE`, `#Region_Override`, `#Unicode_Subdivision_Identifier`, `#Unicode_Subdivision_Codes`, `#Validity` | A value of `rg` or `sd` counts when it is a subdivision that the data have for that key, so `ussct` says nothing | Any value of three to six characters says the region of its first two letters, if there is one: `ussct` is the United States |
| Part 2, `#ListPatterns`, Spanish | "o" is "u" before each number that begins with eleven: `11.000` | Before 11 alone, or with a space behind it |
| Part 2, `#ListPatterns`, Hebrew | A hyphen stands before each text that begins with something other than a Hebrew letter | None stands before any character of the Hebrew script, a mark or a sign of punctuation among them |
| Part 2, `#Unit_Elements` | A unit has the plural category of its number as it is written | Beside a compact form it has that of the number before it was rounded, and per cent is a unit there |
| Part 3, `#Currencies`, and the variant `alphaNextToNumber` | Another pattern for a currency that has a letter next to the number | The ordinary pattern, with the spaces of `currencySpacing` |
| Part 3, `#Currencies`, the narrow symbol | A locale that has the ordinary symbol alone has that one for the narrow one (Part 1, `#Lateral_Inheritance`) | The parents of the locale are asked for a narrow one first |
| Part 3, `#Currencies`, the pattern for the name of a currency | That of the numbering system in use | That of the locale's own one, and that of `root` where it has none |
| Part 3, `#Compact_Number_Formats` | The patterns of the numbering system in use | Those for Latin digits where it has none |
| Part 3, `#Standard_and_Accounting_Currency_Format_Types` | The pattern for accounts, where that is asked for | The standard one for an amount that shows no sign |
| Part 3, `#Language_Plural_Rules`, `#Operands` | The rules are asked from `zero` to `many`, and look at all digits of a number | In the order of the alphabet, and at the last 18 digits of a whole number and the first ones of a fraction, as the nearest Number |
| Part 3, `#Plural_Ranges` | A pair of categories that the data do not have has that of the end | `other` |
| Part 4, `#Time_Zone_Goals`, `#Time_Zone_Format_Terminology` | A form of a name that is not there has another one in its place (type fallback); the generic name of a metazone has a place behind it, unless the zone is the preferred one of the locale's country; countries have their short names | No other form is taken but the standard one, where a zone has no daylight saving time, and then for the generic one also when that is there; a place stands behind it only where the clocks of the zone show something else than those of the preferred one; countries have their full names |
| Part 4, `#Date_Format_Patterns` | Literal text of a pattern is written as it is | An ordinary space stands for the narrow one, U+202F, that times have in the data since CLDR 42 |

**A program.**

```js
const day = (tag) => new Intl.Locale(tag).getWeekInfo().firstDay;
print(day("de-DE"), day("de-DE-u-rg-ussct"));
print(new Intl.ListFormat("es", { type: "disjunction" }).format(["10", "11.000"]), "|", new Intl.ListFormat("he").format(["a", "\u05F3"]));
const zone = (timeZone) => new Intl.DateTimeFormat("en", { timeZone, timeZoneName: "longGeneric" }).formatToParts(0).find((part) => part.type === "timeZoneName").value;
print(zone("America/Phoenix"), "|", zone("America/Vancouver"));
print(new Intl.DateTimeFormat("en", { timeStyle: "short", timeZone: "UTC" }).format(0).charCodeAt(5));
```

**What the transcription does.** `Intl.Locales`, `Intl.Lists` and `Intl.Zones` have both: the rules of the text, which are what they do by themselves, and those of ICU behind the switch `asIcu`, which every profile sets (`Run.implementation`). The space is a function of its own there. [DIFFERENCES.md](../../DIFFERENCES.md) lists all of it, with the numbers of each run.

**What engines do.** All three print `1 7`, `10 o 11.000 | a ו׳`, `Mountain Standard Time | Pacific Time` and `32`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** No report was looked for.

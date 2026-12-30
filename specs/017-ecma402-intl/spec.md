**ID**: `017-ecma402-intl` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: intl · **Builds on**: spec 010, spec 011, spec 012, spec 013, spec 014, spec 061

# ECMA-402 (Intl)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The ECMAScript Internationalization API, whole: ECMA-402 transcribed and run like ECMA-262, every constructor, method and abstract operation of it, and every locale-sensitive function of ECMA-262 that it redefines. What ECMA-402 computes, it computes from data and from algorithms it leaves to the implementation: locale data from CLDR, time zones from the IANA Time Zone Database, collation and segmentation from Unicode's algorithms with their tailorings, calendars other than the Gregorian one. Engines differ almost only there, in the versions of ICU, CLDR and the time zone database they ship, so each of those is a parameter of an engine's profile, read from the same published files the engines' data comes from, and every item of ECMA-402's Annex A, "Implementation Dependent Behaviour", is a named profile parameter. Where a profile does not pin an item, the semantics gives the set of results the text allows (spec 001 FR13).

## Scope

The standards and data, each at the version a version set pins (spec 003 FR7, FR12); `latest` takes the latest published of each:

- **ECMA-402**, the latest published edition (today the 2026 edition), clauses 1 to 20 and Annex A, from its ecmarkup source at that edition's tag of `tc39/ecma402` (today `es2026-candidate-2026-04-01`, the only tag of the 2026 edition).
- **What ECMA-402 cites as normative** (its clause 3): ECMA-262 (spec 010); ISO/IEC 10646 through the Unicode Standard (spec 061); ISO 4217 (currency codes, through CLDR's data); RFC 4647, Matching of Language Tags (its Lookup); the IANA Time Zone Database; UAX #29, Unicode Text Segmentation (spec 061); UTS #10, Unicode Collation Algorithm (spec 061); UTS #35, Unicode Locale Data Markup Language, Part 1 Core §3 (Unicode language and locale identifiers), Part 2 General §6.2 (unit identifiers) and Part 3 Numbers §5.1.1 (plural operands).
- **What implementations use for the implementation-dependent parts:** CLDR's data (`common/main/`, `common/supplemental/`, `common/bcp47/`, `common/collation/`, `common/segments/`, `common/rbnf/`, `common/testData/`), UTS #35's other parts where that data needs them (Part 2's display names, lists and units, Part 3's number patterns, compact decimals and plural rule syntax, Part 4's date and time patterns, skeletons, interval formats and time zone names, Part 5's collation tailorings, Part 6's supplemental data, Annex C's locale canonicalization, §4.3's likely subtags and §4.4's language matching), and each engine's ICU for what CLDR leaves to code (the best-fit matchers, the date-time pattern generator, the calendrical calculations, the dictionaries and models of word segmentation). UTS #35 is pinned with Parts 1 to 6, and each paragraph of these is counted. Parts 7 to 9, keyboards, names of persons and MessageFormat, are for no function of ECMA-402 and are left out.
- **test262's `test/intl402/`**, every directory: `Array`, `BigInt`, `Collator`, `Date`, `DateTimeFormat`, `DisplayNames`, `DurationFormat`, `FallbackSymbol`, `Intl`, `ListFormat`, `Locale`, `Number`, `NumberFormat`, `PluralRules`, `RelativeTimeFormat`, `Segmenter`, `String`, `Temporal` (FR23) and `TypedArray`.

Nothing of ECMA-402 is out of scope. Its parts come in the order of FR24.

## Terms

- **Locale data**: the record of everything the semantics reads about locales, for one version of CLDR, the time zone database and ISO 4217, as FR3 generates it.
- **Implementation-dependent parameter**: an item of ECMA-402's Annex A, named after it, which a profile pins (FR4).
- **Service constructor**: `Intl.Collator`, `Intl.DateTimeFormat`, `Intl.DisplayNames`, `Intl.DurationFormat`, `Intl.ListFormat`, `Intl.Locale`, `Intl.NumberFormat`, `Intl.PluralRules`, `Intl.RelativeTimeFormat`, `Intl.Segmenter` (§9.1).
- **Intl mathematical value**: ECMA-402's exact decimal values with their negative zero, infinities and NaN (§16.5.15, §16.5.16), modeled exactly (spec 012).

## Requirements

### Transcription, data and profiles

- **FR1 — ECMA-402 as data.** Every clause of the pinned edition MUST be transcribed into the notation (spec 010 FR1), every algorithm step by step and every table as data, checked by the round trip against the edition's published source byte for byte after the layout sidecar (spec 010 FR3), generated into `lean/Intl/Gen/` and run by the machine with ECMA-262's (spec 010 FR4, spec 011). ECMA-402's words are not to be in the repository (spec 003 FR14), so what `spec-data/ecma402/<edition>/` has names each place of the text by its clause, item and step and says what it means, and the sidecar and the transcription with its words are made from the pinned source when the project is built. Where ECMA-402 gives a sentence instead of steps, a reading stands beside it (spec 020 FR1's rule, applied here), and an item that Annex A lists is a call to the profile (FR4), never a constant.
- **FR2 — Its tables.** Every table of the edition MUST be data generated from the transcription, today Tables 1 to 35: the well-known intrinsic objects (1), the sanctioned single units (2), the resolved options of each service (3, 15, 18, 21, 25, 28, 32, 33, 34), the effects of collator sensitivity (4), DateTimeFormat's records (5 to 14: the format, range pattern, range pattern format, range pattern part, styles, style, connector, date range, time range and style range records), the components of date and time formats (16), `ToLocalTime`'s record (17), the date-time field codes of DisplayNames (19), DurationFormat's internal slots and property names (20), its Duration Record fields (22), its unit options record (23) and the slots that `PartitionDurationFormatPattern` walks (24), the weekday strings and values (26), the WeekInfo record (27), the rounding modes (29), the numbering systems with simple digit mappings (30), the conversion to unsigned rounding modes (31) and the slots of Segment Iterators (35). `resolvedOptions` MUST return its properties in the order of its table, and every loop over a table (Tables 6, 16, 20 and 24 drive loops) MUST read the table.
- **FR3 — Locale data from the published files.** A Rust reader in `crates/cldr` MUST read CLDR's XML at a pinned version and the time zone database's source files (`africa`, `antarctica`, `asia`, `australasia`, `europe`, `northamerica`, `southamerica`, `etcetera`, `factory`, `backward`, `backzone` and `zone.tab`) at a pinned version, resolve CLDR's inheritance exactly as UTS #35 Part 1 §4.1 defines it (parent locales, `root`, aliases, `↑↑↑` and lateral inheritance), compile time zone rules as the `zic` reference does (RFC 9636's semantics of transitions), and produce the locale data: for every locale, its numbers (symbols per numbering system, decimal, percent, scientific, currency and accounting patterns, compact decimal patterns with their plural forms, minimum grouping digits, currency names and symbols, unit patterns with plural forms, the approximately sign, range patterns), dates (per calendar: month, weekday, era, quarter and day-period names in every width and context, date, time and date-time patterns, `availableFormats` skeletons, interval formats with their greatest differences, `hourCycle` preferences from `timeData`), time zone names (metazones and their history from `metaZones.xml`, generic, standard and daylight names, exemplar cities, GMT and region formats), display names (languages, scripts, regions, variants, currencies, calendars, date-time fields, with their `standard` and `dialect` forms), list patterns (every type and width), relative time patterns (every unit, width, and `-1`, `0`, `1` phrases), plural rules (`plurals.xml`, `ordinals.xml`, `pluralRanges.xml`), likely subtags, aliases and language matching data (`likelySubtags.xml`, `supplementalMetadata.xml`, `languageInfo.xml`), week data, currency data (digits, rounding, cash digits, validity periods), numbering systems (`numberingSystems.xml`, with RBNF rules for the algorithmic ones a profile supports), BCP 47 key and type data (`common/bcp47/*.xml`), collation tailorings and segmentation suppressions. The reader's output MUST round-trip: printing it back gives values equal to what the XML says, checked on every locale. The semantics MUST read locale data through one parameter (FR5), so that a different CLDR is a different value and nothing else changes.
- **FR4 — Every implementation-dependent item is a profile parameter.** Each item of Annex A, and every other place where the text leaves a result to the implementation (where it says implementation-defined or implementation-dependent, or names an ILD or ILND value), MUST be a named parameter of the profile (spec 012 FR8), with no default in code; `gen --check` MUST count those places and fail when one reaches no parameter. Annex A's items are:
  - in all functionality: additional option values (2), the default locale (6.2.3), the available locales of each constructor (9.1), and `LookupMatchingLocaleByBestFit` (9.2.4);
  - in Collator: support for `kf`, `kn` and the `caseFirst` and `numeric` options (10.1.1); the `co`, `kf` and `kn` values supported per locale, the default sensitivity and the default `ignorePunctuation` per locale (10.2.3); the sort order for each locale and options (10.3.3.1);
  - in DateTimeFormat: `BestFitFormatMatcher` (11.1.2); the `ca` and `nu` values per locale, the default hour cycle per locale, the date-time formats per locale beyond the core set with their patterns (11.2.3); the localized names of weekdays, eras, months, day periods, am and pm, and time zones (11.5.5); the calendrical calculations of calendars other than `gregory` (11.5.12); the zones, links, offsets and rules of the time zone database (21.4.1.19 of ECMA-262);
  - in DisplayNames: the localized names (12.2.3);
  - in DurationFormat: the `nu` values per locale and the digital formatting configuration per locale (13.2.3);
  - in ListFormat: the patterns (14.2.3);
  - in Locale: support for `kf`, `kn`, `caseFirst` and `numeric` (15.1.1); what a locale prefers, by 15.5.9 to 15.5.13; the direction of its lines, by 15.5.14; its week, by 15.5.17;
  - in NumberFormat: the `nu` values per locale (16.2.3); the patterns for decimal, percent, currency and unit values in every notation, sign display and currency sign (16.5.6); the fraction digits of currencies; the localized NaN and Infinity, decimal and grouping separators, plus and minus signs, grouping schemata, compact thresholds and symbols, scientific symbols, currency and unit symbols and names (16.5.6); numbering systems not in Table 30 (16.5.6);
  - in PluralRules: the plural categories per locale and their order (17.1.1);
  - in RelativeTimeFormat: the `nu` values per locale and the patterns (18.2.3);
  - in Segmenter: the boundary determination algorithms (19.8.1) and which segments are word-like (19.7.1);
  - and beyond Annex A, at least: how `CollapseNumberRange` collapses (16.5.21), the range separator (16.5.19), the approximately sign and its place (16.5.20), the percent sign, which list template `CreatePartsFromList` uses (14.5.2), the separator of `Array.prototype.toLocaleString` (20.5.1), and `TransformCase`'s locale-sensitive mappings (20.1.2.1).
  A profile MAY leave a parameter open, and then a run takes a choice from the set the text allows (spec 001 FR13, spec 014).
- **FR5 — The profiles.** Each engine profile MUST pin its engine's ICU version and, through it, the CLDR version, the time zone database version and the Unicode version its Intl uses, and set every parameter of FR4 to what that engine does, checked by running it (spec 002 FR1): the locales its build has, ICU's `LocaleMatcher` as its best-fit locale matcher (UTS #35 §4.4 with `languageInfo.xml`), ICU's `DateTimePatternGenerator` as its best-fit format matcher, ICU's collator with its UCA version and tailorings, ICU's break iterators with their rules and dictionaries, ICU's calendars, and the numbering systems it accepts. The harness MUST pin the default locale and the default time zone of every run (spec 014), so that no run reads the machine's. The test262 profile MUST take the latest published CLDR and time zone database, `LookupMatchingLocaleByPrefix` as its best-fit locale matcher and `BasicFormatMatcher` as its best-fit format matcher (both allowed by 9.2.4 and 11.1.2), UTS #10 with CLDR's root collation and tailorings, UAX #29's default rules with CLDR's suppressions, and, for calendars other than `gregory` and `iso8601`, the calculations test262 asserts (DEC-3).
- **FR6 — Code from implementations.** *(review)* Algorithms taken from ICU or ICU4X (Unicode License) MUST follow spec 003 FR14, with their notices in `spec-data/icu/<version>/LICENSE.md`; CLDR's data and the time zone database (public domain) keep their notices in `spec-data/cldr/<version>/` and `spec-data/tzdata/<version>/`.

### Identification (ECMA-402 clause 6)

- **FR7 — Language tags.** `IsWellFormedLanguageTag` (6.2.1) MUST accept exactly what 6.2.1 says: the Unicode BCP 47 locale identifiers of UTS #35 Part 1 §3.2 without extlang and without the irregular grandfathered tags, refusing duplicate variants and duplicate singletons, and accepting duplicate keywords, which its note names as a difference from UTS #35; `CanonicalizeUnicodeLocaleId` (6.2.2) MUST be UTS #35 Annex C's canonicalization with the pinned CLDR's alias data (language, script, region, variant and subdivision aliases, the `-u-` and `-t-` key and type aliases of `common/bcp47/`), case normalization and the ordering of variants, extensions and their keys; `DefaultLocale` (6.2.3) MUST be the profile's (FR4). Case-insensitive matching MUST follow 6.1 (ASCII only).
- **FR8 — Currencies, time zones, units, numbering systems, collations, calendars, patterns.** Currency codes MUST be well-formed by 6.3 and `AvailableCanonicalCurrencies` (6.4) the profile's set from CLDR's ISO 4217 data; time zone identifiers MUST follow 6.5 with `AvailableNamedTimeZoneIdentifiers`, `GetAvailableNamedTimeZoneIdentifier` and `AvailablePrimaryTimeZoneIdentifiers` (6.5.1 to 6.5.3) computed, under the test262 profile, by 6.5.1's own steps from `zone.tab`'s country code and TZ columns and the Zones and Links of the source files (`backzone`'s Links included), and under an engine profile from CLDR's `timezone.xml` as its ICU reads it, with the time a renamed zone waits before it becomes primary as a profile parameter; identifiers matched case-insensitively, and offset time zones (`+05:30`) parsed exactly; unit identifiers MUST be Table 2's units and their `-per-` compounds (6.6); numbering system, collation and calendar identifiers MUST follow 6.7 to 6.9 with the profile's supported sets; pattern strings MUST follow 6.10.

### The Intl object, negotiation and options (clauses 7 to 9)

- **FR9 — The Intl object.** `Intl` MUST have exactly the properties of clause 8: the constructors, `getCanonicalLocales` (8.3.1), `supportedValuesOf` (8.3.2) for `calendar`, `collation`, `currency`, `numberingSystem`, `timeZone` and `unit`, each sorted as the text says, and `%Symbol.toStringTag%`. Clause 7's requirements on built-ins (the `length`, `name` and property attributes of every function) MUST hold for every function of this spec.
- **FR10 — Negotiation.** `CanonicalizeLocaleList`, `CanonicalizeUValue`, `LookupMatchingLocaleByPrefix` (RFC 4647 §3.4's Lookup on the profile's available locales), `LookupMatchingLocaleByBestFit` (the profile's), `UnicodeExtensionComponents`, `InsertUnicodeExtensionAndCanonicalize`, `ResolveLocale` with each constructor's relevant extension keys and locale data, `ResolveOptions`, `FilterLocales` (`supportedLocalesOf`), `CoerceOptionsToObject`, `GetOption` with its coercions, `GetBooleanOrStringNumberFormatOption`, `DefaultNumberOption`, `GetNumberOption` and `PartitionPattern` (9.2.1 to 9.2.15) MUST be exact, every option read in the text's order with its getter called once, as test262's `*-read-order` and `throwing-getters` tests observe.

### The service constructors (clauses 10 to 19)

- **FR11 — Collator (clause 10).** The constructor with its options `usage`, `localeMatcher`, `collation`, `numeric`, `caseFirst`, `sensitivity` and `ignorePunctuation` and its relevant keys `co`, `kf`, `kn`; `compare` as a bound getter; `CompareStrings` (10.3.3.2) as the profile's sort order: under the test262 profile UTS #10 with CLDR's root collation and the locale's tailoring at the strength and options Table 4 maps, and `search` usage with CLDR's search tailorings; `resolvedOptions` by Table 3. Equal strings by the canonical equivalence of Unicode MUST compare equal (10.3.3.1's requirement).
- **FR12 — DateTimeFormat (clause 11).** These MUST be exact: the constructor with every option of Table 16 and `calendar`, `numberingSystem`, `hour12`, `hourCycle`, `timeZone`, `formatMatcher`, `dateStyle`, `timeStyle` and `fractionalSecondDigits`, read in the text's order; `CreateDateTimeFormat`, `DateTimeStyleFormat`, `BasicFormatMatcher` (exact) and `BestFitFormatMatcher` (the profile's), `FormatDateTimePattern`, `PartitionDateTimePattern`, `format` (a bound getter), `formatToParts`, `formatRange` and `formatRangeToParts` with `PartitionDateTimeRangePattern` and CLDR's interval formats, `ToLocalTime` with the time zone database's offsets and the calendar's fields (11.5.11, 11.5.12), `UnwrapDateTimeFormat` with the legacy fallback symbol (FR21); every time zone name style (`short`, `long`, `shortOffset`, `longOffset`, `shortGeneric`, `longGeneric`) from CLDR's time zone names; every calendar of 6.9 a profile supports, `gregory` and `iso8601` computed exactly by the text and the others by the profile (FR4).
- **FR13 — DisplayNames (clause 12).** These MUST be exact: the constructor with `style`, `type` (`language`, `region`, `script`, `currency`, `calendar`, `dateTimeField`), `fallback` and `languageDisplay`; `of` with `CanonicalCodeForDisplayNames` and Table 19; names from CLDR, `dialect` and `standard` forms as UTS #35 Part 2 builds them.
- **FR14 — DurationFormat (clause 13).** These MUST be exact: the constructor with `style` (`long`, `short`, `narrow`, `digital`), each unit's style and display option, `fractionalDigits` and `numberingSystem`; Duration Records, `ToIntegerIfIntegral`, `ToDurationRecord`, `DurationSign`, `IsValidDuration` with its limits, `GetDurationUnitOptions`, `ComputeFractionalDigits`, `NextUnitFractional`, `FormatNumericHours`, `FormatNumericMinutes`, `FormatNumericSeconds`, `FormatNumericUnits`, `IsFractionalSecondUnitName`, `ListFormatParts` and `PartitionDurationFormatPattern` (13.5.1 to 13.5.15), exact, with the digital configuration per locale from the profile.
- **FR15 — ListFormat (clause 14).** These MUST be exact: the constructor with `type` (`conjunction`, `disjunction`, `unit`) and `style`; `format`, `formatToParts`, `CreatePartsFromList`, `FormatList`, `FormatListToParts` and `StringListFromIterable`, with CLDR's list patterns, the locale's special cases included (Spanish `y`/`e` and `o`/`u`, Hebrew's `ו` before non-Hebrew letters) where the pinned CLDR or engine has them.
- **FR16 — Locale (clause 15).** These MUST be exact: the constructor with `language`, `script`, `region`, `variants`, `calendar`, `collation`, `firstDayOfWeek`, `hourCycle`, `caseFirst`, `numeric` and `numberingSystem`; `maximize` and `minimize` by UTS #35 §4.3's Add Likely Subtags and Remove Likely Subtags with the pinned data; every accessor; `getCalendars`, `getCollations`, `getHourCycles`, `getNumberingSystems`, `getTimeZones`, `getTextInfo` and `getWeekInfo` (15.5.9 to 15.5.17) from CLDR's supplemental data, with the profile's preferences (FR4).
- **FR17 — NumberFormat (clause 16).** These MUST be exact: the constructor with `style` (`decimal`, `percent`, `currency`, `unit`), `currency`, `currencyDisplay`, `currencySign`, `unit`, `unitDisplay`, `notation`, `compactDisplay`, `useGrouping` (`min2`, `auto`, `always`, `false`), `signDisplay` (`auto`, `never`, `always`, `exceptZero`, `negative`), `roundingMode` (Table 29's nine modes), `roundingPriority`, `roundingIncrement` (1, 2, 5, 10, 20, 25, 50, 100, 200, 250, 500, 1000, 2000, 2500, 5000), `trailingZeroDisplay`, and the digit options with their ranges; `format` (a bound getter), `formatToParts`, `formatRange`, `formatRangeToParts`; every abstract operation of 16.5 (`CurrencyDigits` to `FormatNumericRangeToParts`), exact except where the text leaves a result to the implementation (FR4), with Intl mathematical values computed exactly from Numbers, BigInts and strings (`StringIntlMV`, 16.5.15; `ToIntlMathematicalValue`, 16.5.16) and rounding exact in every mode (`GetUnsignedRoundingMode`, `ApplyUnsignedRoundingMode`); compact notation with CLDR's thresholds and plural forms; Table 30's numbering systems by their digits and the others by the profile (FR4).
- **FR18 — PluralRules (clause 17).** These MUST be exact: the constructor with `type` (`cardinal`, `ordinal`), `notation`, `compactDisplay` and the digit options; `select`, `selectRange` and `resolvedOptions` with `pluralCategories` in the profile's order; `PluralRuleSelect` and `PluralRuleSelectRange` as UTS #35 Part 3 §5 defines them: CLDR's rule syntax parsed and evaluated exactly on the operands `n`, `i`, `v`, `w`, `f`, `t`, `c` and `e` of the formatted value, and ranges by `pluralRanges.xml`.
- **FR19 — RelativeTimeFormat (clause 18).** These MUST be exact: the constructor with `style` and `numeric` (`always`, `auto`); `format` and `formatToParts` with `SingularRelativeTimeUnit`, `PartitionRelativeTimePattern` and `MakePartsList`, every unit, and CLDR's relative phrases for `auto`.
- **FR20 — Segmenter (clause 19).** These MUST be exact: the constructor with `granularity` (`grapheme`, `word`, `sentence`); `segment` with Segments objects, `containing`, Segment Iterator objects and Segment Data objects (`segment`, `index`, `input`, `isWordLike`); `FindBoundary` with the profile's boundary determination (FR4): under the test262 profile UAX #29's default rules (spec 061) with CLDR's suppressions, under an engine profile ICU's rules with its dictionaries for Chinese, Japanese, Thai, Lao, Khmer and Burmese, as data in that profile.

### The rest

- **FR21 — The legacy constructor behavior.** The normative optional behavior of `Intl.NumberFormat` and `Intl.DateTimeFormat` called on an object that inherits from their prototype (`ChainNumberFormat`, `ChainDateTimeFormat`, `%Intl%.[[FallbackSymbol]]`, the unwrapping in `UnwrapNumberFormat` and `UnwrapDateTimeFormat`) MUST be a profile parameter, on in every engine profile whose engine has it, and test262's `FallbackSymbol` and `intl-legacy-*` tests MUST run.
- **FR22 — Locale-sensitive functions of ECMA-262 (clause 20).** `String.prototype.localeCompare` (through Collator), `toLocaleLowerCase` and `toLocaleUpperCase` (with the locale-sensitive mappings of Unicode's `SpecialCasing.txt`: Lithuanian, Turkish and Azeri), `Number.prototype.toLocaleString`, `BigInt.prototype.toLocaleString`, `Date.prototype.toLocaleString`, `toLocaleDateString` and `toLocaleTimeString`, `Array.prototype.toLocaleString` and `%TypedArray%.prototype.toLocaleString` MUST replace the versions of spec 013 FR7 when Intl is on (spec 012 FR8).
- **FR23 — Proposals beyond the edition.** What amends the pinned edition MUST come as a text of its own, at a pinned commit (spec 003 FR12), transcribed like the edition and in a layer that comes after it (spec 010 FR10), so that there is a program with it and one without. Temporal's chapter about ECMA-402 is such a text, `temporal-intl`, which test262 has under `intl402/Temporal/`, and so is any other proposal that an engine ships. A profile runs the layer when its engine ships what is in it, checked by running it.
- **FR24 — Order of work.** *(review)* Phase 1: clauses 6 to 9, NumberFormat, PluralRules, Collator, Locale, DateTimeFormat with `gregory` and `iso8601`, clause 20 and the legacy behavior. Phase 2: DisplayNames, ListFormat, RelativeTimeFormat, DurationFormat, Segmenter, the other calendars, and FR23's texts. Until phase 1 is on `main`, `intl402` MUST stay on the skip list with spec 013 FR7 as its reason (spec 004 FR5); after it, each directory leaves the skip list in the commit that makes it pass. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).

### Checks and proofs

- **FR25 — Conformance.** Every directory of test262's `test/intl402/`, and the tests that lie directly in it, MUST run under spec 004 FR1 with expectations, under the test262 profile and under each engine profile. CLDR's own test data that covers this spec MUST run as unit suites: `common/testData/localeIdentifiers/` (canonicalization and likely subtags), `common/testData/units/` (unit identifiers), and the collation and segmentation conformance files through spec 061. `cargo xtask differential <engine> --intl` MUST compare, for generated calls (every constructor, every option value, values from boundary sets and random ones, every locale the profile has), the exact strings, parts and resolved options with the engine's under its profile (spec 004 FR6).
- **FR26 — Theorems.** The following MUST be proved for every value of the locale data and the profile parameters, not for one CLDR:
  - `canonicalize_idempotent`: for settled alias data (a named law, `AliasData.Settled`, that the generator checks on every pinned CLDR: the rules that UTS #35 Annex C runs in its loop, for languages, scripts, regions and variants, terminate, since rules a → b and b → a never end; and what each alias that Annex C applies once, for `-u-` and `-t-` keys and types and for subdivisions, is replaced by is no alias itself), `CanonicalizeUnicodeLocaleId` applied twice is applied once;
  - `canonical_is_well_formed`: what it returns is well-formed (6.2.1);
  - `resolveLocale_available`: `ResolveLocale` returns a locale of the available set, or the default locale;
  - `parts_concat`: for every `formatToParts` and `formatRangeToParts`, the concatenation of the parts' values is what `format` and `formatRange` return;
  - `plural_select_in_categories`: `select` returns one of `pluralCategories`;
  - `rounding_exact`: every rounding mode of Table 29 returns the representable value the table names, for every Intl mathematical value;
  - `segments_partition`: a string's segments, in order, concatenate to the string, with strictly increasing indices;
  - `compare_is_a_total_preorder`: for every profile whose sort order is UTS #10's, `compare` is reflexive, transitive and total, and canonically equivalent strings compare equal.
- **FR27 — Limits and errors.** Every `RangeError` and `TypeError` the text throws MUST be thrown by the transcription at the same step (the digit ranges, rounding increments, `IsValidDuration`, Date values beyond 8.64 × 10^15 ms, invalid identifiers); where an engine stops for lack of resources, spec 011 FR8's named limits apply.

## The shape in Lean

What the environments, the checker and proofs code against (spec 006 FR5):

```lean
namespace Intl

/-- A Unicode BCP 47 locale identifier, parsed (UTS #35 Part 1 §3.2). -/
structure LanguageTag where
  language : String
  script : Option String
  region : Option String
  variants : List String
  extensions : List Extension    -- `-u-` keywords and attributes, `-t-` fields, others, private use

/-- Everything the semantics reads about locales, for one CLDR, time zone database and ISO 4217. -/
structure LocaleData where
  locales : List LanguageTag
  numbers : LanguageTag → NumbersData
  dates : LanguageTag → CalendarId → DatesData
  zones : TimeZoneDb
  names : LanguageTag → DisplayNamesData
  lists : LanguageTag → ListPatterns
  relative : LanguageTag → RelativeTimeData
  plurals : LanguageTag → PluralType → List (PluralCategory × PluralRule)
  pluralRanges : LanguageTag → PluralCategory → PluralCategory → PluralCategory
  likely : LikelySubtags
  aliases : AliasData
  week : LanguageTag → WeekInfo
  currencies : CurrencyData
  numberingSystems : List NumberingSystem
  collation : LanguageTag → CollationTailoring
  segmentation : LanguageTag → SegmentationData

/-- The implementation-dependent items of ECMA-402's Annex A (FR4). -/
structure Profile where
  data : LocaleData
  available : ServiceConstructor → List LanguageTag
  defaultLocale : LanguageTag
  /-- Which requested locale matched, and the available locale it matched: `[[extension]]` comes from the first (9.2.4). -/
  bestFitLocale : List LanguageTag → List LanguageTag → Option (LanguageTag × LanguageTag)
  bestFitFormat : List DateTimePattern → DateTimeOptions → DateTimePattern
  calendar : CalendarId → Option CalendarArithmetic
  /-- Strings are ECMAScript's, UTF-16 code units with lone surrogates allowed (spec 012 FR5), not Lean's `String`. -/
  sortOrder : LanguageTag → CollatorOptions → EcmaString → EcmaString → Ordering
  boundaries : LanguageTag → Granularity → EcmaString → List Nat
  -- … one field for each item of FR4

theorem canonicalize_idempotent (d : AliasData) (h : d.Settled) (t : LanguageTag) :
    canonicalize d (canonicalize d t) = canonicalize d t
theorem parts_concat (p : Profile) (nf : NumberFormatRecord) (x : IntlMV) :
    String.join ((formatToParts p nf x).map (·.value)) = format p nf x
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask gen --check` (round trip of ECMA-402); `theorem Intl.TextTest.nothing_is_lost`, `Intl.TextTest.defined_anew`; `TODO no_annex_a_constant` (every Annex A item reaches the profile) | integration, proof |
| FR2 | `theorem Intl.TextTest.records_have_fields`, `Intl.TextTest.components_are_the_fields`, `Intl.RoundingTest.modes_round_as_the_table_says`; `TODO suite test262/intl402` (`resolvedOptions` order) | proof, conformance |
| FR3 | `TODO cldr_round_trip` (every locale's data printed back equals the XML); `TODO tzdata_transitions_match_zic` | unit |
| FR4 | `theorem Intl.LawsTest.english_is_lawful` (what the text asks of the answers can be had), `Intl.LawsTest.other_formats_are_refused`, `Intl.LawsTest.other_ranges_are_refused`, `Intl.LawsTest.other_number_patterns_are_refused`, `Intl.LawsTest.other_data_are_refused`, `Intl.LawsTest.names_are_names`, `Intl.TextTest.relevant_keys`; `TODO every_annex_a_item_is_a_parameter` | proof, unit |
| FR5 | `TODO profiles_pin_icu_cldr_tz`; `TODO xtask differential node --intl` | unit, differential |
| FR6 | `review: notices of ICU, CLDR and tzdata in spec-data` | review |
| FR7 | `TODO suite cldr/localeIdentifiers`; `TODO suite test262/intl402/Intl` | conformance |
| FR8 | `TODO suite test262/intl402/Intl` (`supportedValuesOf`), `TODO time_zone_identifiers_match_tzdata` | conformance, unit |
| FR9 | `TODO suite test262/intl402/Intl` | conformance |
| FR10 | `TODO suite test262/intl402` (read order, getters once) | conformance |
| FR11 | `TODO suite test262/intl402/Collator`; `TODO suite unicode/collation` (spec 061) | conformance |
| FR12 | `TODO suite test262/intl402/DateTimeFormat`, `TODO suite test262/intl402/Date` | conformance |
| FR13 | `TODO suite test262/intl402/DisplayNames` | conformance |
| FR14 | `TODO suite test262/intl402/DurationFormat` | conformance |
| FR15 | `TODO suite test262/intl402/ListFormat` | conformance |
| FR16 | `TODO suite test262/intl402/Locale` | conformance |
| FR17 | `TODO suite test262/intl402/NumberFormat`, `TODO suite test262/intl402/Number`, `TODO suite test262/intl402/BigInt` | conformance |
| FR18 | `TODO suite test262/intl402/PluralRules` | conformance |
| FR19 | `TODO suite test262/intl402/RelativeTimeFormat` | conformance |
| FR20 | `TODO suite test262/intl402/Segmenter`; `TODO suite unicode/segmentation` (spec 061) | conformance |
| FR21 | `TODO suite test262/intl402/FallbackSymbol` | conformance |
| FR22 | `TODO suite test262/intl402/String`, `TODO suite test262/intl402/Array`, `TODO suite test262/intl402/TypedArray` | conformance |
| FR23 | `xtask gen --check` (round trip of `temporal-intl`); `theorem Intl.AmendedTest.nothing_is_lost`, `Intl.AmendedTest.defined_anew`; `TODO suite test262/intl402/Temporal` | integration, proof, conformance |
| FR24 | `review: intl402 on the skip list with its reason until phase 1 is on main` | review |
| FR25 | `TODO xtask conformance test262` (every `intl402` directory, every profile); `TODO xtask differential node --intl` | conformance, differential |
| FR26 | `TODO theorem Intl.canonicalize_idempotent`, `TODO theorem Intl.canonical_is_well_formed`, `TODO theorem Intl.resolveLocale_available`, `TODO theorem Intl.parts_concat`, `TODO theorem Intl.plural_select_in_categories`, `TODO theorem Intl.rounding_exact`, `TODO theorem Intl.segments_partition`, `TODO theorem Intl.compare_is_a_total_preorder` | proof |
| FR27 | `TODO suite test262/intl402` (the `throws-*` and range tests) | conformance |

## Decision log

### DEC-1 — Intl comes into scope

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 001 FR10 had left ECMA-402 out; the whole stack includes it. It comes after ECMA-262 itself (spec 006 M15). Coordinator's decision on the order, Dec 28 2026.

### DEC-2 — Data as one parameter, from the published files

Engines take their locale data from CLDR and the time zone database through ICU. Reading the same published files at the version each engine's ICU embeds, behind one parameter, makes a profile a choice of versions plus the items of Annex A, and lets a theorem hold for every CLDR at once. The data is read by a Rust tool and round-tripped, not generated as Lean for every locale, so that the build stays small; a proof that needs one locale's data generates that locale. Coordinator's decision, Dec 28 2026.

### DEC-3 — The test262 profile's choices

Where Annex A leaves an algorithm to the implementation, the test262 profile takes the one the text itself offers as allowed (`LookupMatchingLocaleByPrefix` for best-fit locale matching, `BasicFormatMatcher` for best-fit format matching), the latest published data, and Unicode's own algorithms for collation and segmentation; for calendars other than `gregory` and `iso8601`, whose calculations the text leaves open, it takes what test262 asserts, as vjeux's rule for that profile says (spec 002 FR1). Coordinator's decision, Dec 28 2026.

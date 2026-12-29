# Plan: Unicode and text algorithms

Lane: unicode. The texts are taken whole (spec 002 FR18, spec 060 FR11), in the order of how many units a step adds and how many others wait for it. A unit here is a rule, a definition or a conformance clause that a text names (`LB12a`, `BD13`, `D117`, `UAX31-R1a`), counted in the pinned text of version 18.0.0, and a property or another file of the Character Database. What the annexes say in sections without such names is not in these numbers yet: `cargo xtask coverage` will count it (spec 004 FR25), and no step is done before those sections are read too. Both versions that the profiles and the reference name, 17.0.0 and 18.0.0, come with every step.

1. **The Character Database** (FR1, FR7, FR16, FR18): all 106 properties that FR18 does not leave out, of every code point of both versions, and what the other files say: the conditions of case mappings, the mapping of domains, the collation elements of DUCET, the recommended emoji, the variation sequences and the corrections. A crate reads the pinned files and writes them as trees in Lean, a function for each property; UAX #44's defaults and its loose matching of names; Hangul by its arithmetic, because Decomposition_Mapping is about the syllables too. Shown by `xtask gen --check`, which makes every derived property from the others again, by `suite unicode/database`, which compares each of them with the edition in XML that Unicode publishes, and by theorems about the trees. **Done.**
2. **Normalization** (FR2, FR17, FR20): chapter 3, §3.6, §3.7, §3.11 and §3.12, and UAX #15, 79 units. It is first of the algorithms because collation, domains, foldings and paired brackets are defined by it. The four forms, the quick checks, concatenation, stable code points, the stream-safe format and the process for stabilized strings. Shown by `suite unicode/normalization` (20,034 and 20,171 cases, and every code point that part 1 does not list) and `theorem Unicode.normalize_idempotent`.
3. **Clusters, words, sentences and lines** (FR4, FR17, FR20): UAX #29 and UAX #14, 122 units. The rules are a list for each version, because UAX #14 and UAX #29 changed some between the two (FR7), and each break has the name of the rule that decides. Shown by `suite unicode/breaks` (22,560 and 22,655 cases).
4. **Encoding forms, characters and case** (FR8, FR12, FR15, FR16): chapter 3, §3.2 to §3.5, §3.8 to §3.10 and §3.13, 124 units. UTF-8, UTF-16 and UTF-32 with the replacement of maximal subparts; the case mappings with their contexts and languages, for which title case needs the words of step 3, and the caseless matchings, which need step 2. Shown by `utf8_table_3_7`, `maximal_subparts`, `positions_go_back_to_utf16`, `suite unicode/casing` and `special_casing_conditions`.
5. **Collation** (FR5, FR17, FR20): UTS #10, 75 units, on DUCET. Shown by `suite unicode/collation` (437,930 and 424,132 lines) and `theorem Unicode.Collator.compare_total`. Then CLDR's root collation, the tailorings and the settings of UTS #35 part 5, with CLDR's own test files.
6. **Bidirectional text** (FR3, FR17, FR20): UAX #9, 57 units, with the higher-level protocols as parameters. Shown by `suite unicode/bidi` (861,948 cases in 582,553 lines, in each version), `higher_level_protocols_cases` and `theorem Unicode.Bidi.reorder_perm`.
7. **Emoji, identifiers, scripts, widths and orientation** (FR9, FR10, FR12, FR17): UTS #51, UAX #31, UAX #11, UAX #24, UAX #50 and UAX #53, 75 units, of which the last three name none. Shown by `suite unicode/emoji`, `script_runs_cases`, `arabic_marks_are_ordered` and `property_names_are_those_of_ecma262`.
8. **Domain names** (FR11, FR17): UTS #46 with its three conformance clauses, Punycode (RFC 3492) and the rules of RFC 5891, RFC 5892 and RFC 5893 that it uses. Shown by `suite unicode/idna` (6,391 and 6,396 cases) and `punycode_samples`.
9. **Tailored breaks and languages without spaces** (FR13, FR14): CLDR's segments, what CSS Text asks for, ICU's dictionaries and the trained models. Shown by `suite unicode/tailored-breaks` and `words_of_thai_and_japanese_by_profile`.
10. **Profiles** (FR19, FR21): what each engine and browser has of all of this, compared with `Intl`, `normalize`, property escapes, hosts and layout. Shown by `profiles_say_what_engines_do` and `xtask differential chromium --unicode`.

`EcmaEngine`'s own tables move to this library with step 1 (FR6, DEC-1), in a commit of the lane that owns them: they need inverse case mappings, primary composites and sets of code points by the name of a property, which are made from what is here.

## Decisions

- **A class for each code point.** Code points with the same value of every property that is no mapping are one class: 5,191 of them in both versions together. A version has one tree from code points to classes, and each property one small tree from classes to values, which all versions share. So a version costs what is new in it (FR7), a lookup in compiled code takes 0.06 µs (measured on Dec 29 2026 for General_Category, over all code points), and what is checked of all 8,192 numbers that a class can have holds for every code point of every version. The theorem about the derived properties is proved that way, on sets of classes that are one number each: its module takes 1.5 s and 0.7 GB.
- **Mappings have trees of their own**, with the sequences in one pool; strings (contractions, emoji, variations) are search trees that are proved to find what they have and nothing else.
- **The files decide.** "The values in that file are the normative property values", and UAX #29's tables only illustrate them. Where a table or a header says something else, a page in `docs/spec-issues/` says what.
- **Two readers of the files.** The generator and the suite read them each in their own way, so that a mistake of one of them shows.
- **Versions by number and by role.** `v18_0_0` is a version; `reference` and `ofProfiles` are those that the version set names, so that nothing else has to know which one is the newest.

## What this needs from others

- **tooling**: `cargo xtask coverage`, whose reader for these texts is written as soon as the command is there; what `test-knowledge` makes of generated tables.
- **machine**: a word on when `EcmaEngine`'s tables move.

## Not yet

- East Asian spacing (FR9): UTR #59 is a draft of December 2024, and its data has no version at an address of its own. It is pinned when it is published.
- CLDR, UTS #35, ICU and ICU4X are not pinned yet. They come with steps 5 and 9, for the versions that the engines have and the newest one.

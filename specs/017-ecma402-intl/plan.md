# Plan: ECMA-402 (spec 017)

The text first, every unit of it, then what its answers are made from, then the suites (spec 002 FR18).

## Order of work

1. **ECMA-402 as data** (FR1, FR2): the steps, tables and facts in `spec-data/ecma402/13/`, as a layer of texts that come after ES2026 (spec 010 FR10); the marks of its other sentences.
2. **UTS #10's sentences** (spec 061 FR5), whose Lean is there already.
3. **UTS #35 and CLDR** (FR3, FR7): the grammars of UTS #35 from its own pages, then the data of the locales as a file that a run reads, with the lookup and the inheritance in Lean.
4. **What an implementation answers** (FR4, FR5), by the parts of the text: numbers and plural rules; dates, calendars and time zones; names, lists, durations, relative times, regions; collation with its tailorings; segmentation.
5. **The runner and the suites** (FR25), once: test262's `intl402`, CLDR's own test data, comparison with the engines.
6. **Temporal's chapter about ECMA-402** (FR23), a text after both: `spec-data/ecma262/temporal-intl/`, in the layer `Next.Later.Intl`. The rest of Temporal is spec 010's.
7. The theorems (FR26).

## Files

| File | Holds |
|---|---|
| `spec-data/ecma402/13/` | what every wording of the text means, by its place; corrections; the marks of its sentences. None of its words (spec 003 FR14) |
| `spec-data/ecma262/temporal-intl/` | the same for Temporal's changes to ECMA-402 |
| `lean/Intl/Gen/` | the program of ES2026 with Annex B and ECMA-402, and in `Later/` the one with Temporal as well, generated |
| `lean/Intl/Laws.lean` | what an implementation answers, and what the text asks of the answers |
| `lean/Intl/Text.lean` | reading and changing short texts by total functions, with what each does for every text, since those of Lean's library may not stand under a theorem (spec 005 FR6) |
| `lean/Intl/Implementation.lean`, `lean/Intl/Answers/` | the implementation, and what it answers to each operation and slot of the text, from UTS #35's algorithms in `lean/Intl/{Locale,Numbers,Dates,Names,Regions,Zones}/`, `Lists.lean` and `Segments.lean` |
| `lean/Intl/Behaviour.lean` | those answers as the text speaks of them, the checks of the data, and the theorem that what passes keeps to the laws of `Lawful` |
| `lean/Run/Profiles.lean`, `lean/Run/Locales.lean` | the implementation of a profile, and the program `lean-web-locales`, which checks every locale |
| `crates/cldr/` | the locale data as a file, and the grammars of UTS #35 as Lean |
| `crates/locales-tests/` | the suite `locales`, which has `lean-web-locales` look at every locale |
| `lean/Intl/LawsTest.lean` | a small implementation with the proof that it fulfils all of that, and what the requirements refuse |
| `lean/Intl/TextTest.lean`, `AmendedTest.lean`, `RoundingTest.lean` | what the kernel checks of these programs' data and steps |

## Decisions

- **The text is a layer.** `spec-data/ecma262/es2026/layers.txt` has it as `Intl`, so there is a program with it and one without. A profile chooses.
- **An implementation answers by name.** What the text leaves to an implementation is an operation with everything that it can depend on, and the internal slots with the data of the locales are asked for by their paths, `%Intl.Collator%.[[AvailableLocales]]`: `Ecma.Ops.implementation`. When nobody answers, the run stops and says what was asked.
- **The data of the locales is asked for field by field.** The text has it in Records below [[LocaleData]]; all of them would be far too much for the store of a run. Such a Record has one hidden field that says what to ask, and steps that compute the name of a field get to the others. Any other question about its fields stops.
- **Corrections hold for every profile that has the text.** Each has a page in `docs/spec-issues/` and a line in `DIFFERENCES.md`; three engines were asked.

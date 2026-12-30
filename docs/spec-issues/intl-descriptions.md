# Descriptions in ECMA-402 that its steps don't keep

**Clause**: ECMA-402, 13th edition; the places are in the table.

These sentences stand beside steps, and leave a case out. A run does what the steps say. The words of the text are not here (spec 003 FR14).

| Place | What it says | What the steps do |
|---|---|---|
| §5, the names of fields | A variable that names a field has a String | In §16.5.13 and §16.5.12 it is an integer, for the patterns of the compact notation; the text of §16.2.3 has integers there, too |
| §6.9 | The names of calendars have lowercase letters and hyphens | `iso8601`, which §6.9.1 asks for, has digits |
| §9.2.7 | A keyword of the locale stays in the result unless its key is not looked at or an option has another value | Also when the locale has no such value: `en-u-nu-foo` gives `en` |
| §9.2.9 | The operation returns a List of locale identifiers | Its last step makes an Array of the List, and the `supportedLocalesOf` methods return that |
| §9.2.11 | The default takes the place of *undefined* | Where a default is ~required~, *undefined* is an error |
| §10.4, §11.4, §12.4, §13.4, §14.4, §15.4, §16.4, §17.4, §18.4, §19.4 | Instances inherit from the prototype object of their constructor | What `Reflect.construct` makes for another constructor inherits from that one's (ECMA-262 §10.1.14) |
| §15.4, [[FirstDayOfWeek]] | It is a valid first day of a week | Any value that is well-formed stays: `abc` |
| §15.4, [[HourCycle]] and [[CaseFirst]] | They are valid, or one of three Strings | A tag can have others, and they stay: `en-u-hc-h99`, `en-u-kf-foo` |
| §16.4, [[CurrencySign]] | It is not used when no sign is shown | §16.5.11 has a pattern for each currency sign, which is looked up all the same. No engine shows a difference |
| §16.4 and §17.4, the numbers of significant digits | They say how many fraction digits there are, and in §17.4 they take the place of the integer and fraction digits | They count significant digits, `123.456` with two is `120`. The integer digits stay, and with `roundingPriority` the fraction digits, too |
| §19.6.3 | The prototype of Segment Iterators has the name %SegmentIteratorPrototype% | §6 and §19.6.2 call it %IntlSegmentIteratorPrototype% |

**Programs.**

```js
print(Object.getPrototypeOf(Reflect.construct(Intl.Collator, ["en"], Map)) === Map.prototype);
print(new Intl.Locale("en-u-hc-h99").hourCycle, new Intl.Locale("en-u-kf-foo").caseFirst, new Intl.Locale("en", { firstDayOfWeek: "abc" }).firstDayOfWeek);
print(new Intl.NumberFormat("en-u-nu-foo").resolvedOptions().locale, new Intl.NumberFormat("en-u-nu-thai").resolvedOptions().locale);
print(new Intl.NumberFormat("en", { maximumSignificantDigits: 2 }).format(123.456));
print(new Intl.PluralRules("en", { minimumIntegerDigits: 2, maximumSignificantDigits: 1 }).resolvedOptions().minimumIntegerDigits);
print(Intl.supportedValuesOf("calendar").includes("iso8601"));
print(Array.isArray(Intl.Collator.supportedLocalesOf("en")));
try { new Intl.DisplayNames("en", { type: undefined }); } catch (error) { print(error.name); }
```

**What the transcription does.** It has the steps. The marks of these sentences name this page.

**What engines do.** All three print `true`, `h99 foo abc`, `en en-u-nu-thai`, `120`, `2`, `true`, `true` and `TypeError`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

**Known elsewhere.** A search of the web by keyword found nothing about these sentences on Dec 30 2026.

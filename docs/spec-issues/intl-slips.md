# Slips in the steps of ECMA-402

**Clause**: ECMA-402, 13th edition; the places are in the table.

Each of these steps cannot be followed as it is written, or gives something that another place of the same text excludes. That other place says what is meant, and nothing else can be. The words of the text are not here (spec 003 FR14), so a place is a section with the number of the step.

| Place | What the step does | Why that is a slip | What is generated |
|---|---|---|---|
| §15.3.9 and §15.3.10, step 4 | calls Construct with a String behind the constructor | Construct takes a List of arguments there (ECMA-262 §7.3.14), and the other thirteen calls of it in ECMA-402 give it one | a List with that String |
| §13.1.1, step 2 | asks for the prototype by a name that ends in `DurationFormatPrototype` | §13.2.1 calls that object %Intl.DurationFormat.prototype%, no table of intrinsic objects has the other name, and OrdinaryCreateFromConstructor asserts that there is an object with the name (ECMA-262 §10.1.13) | %Intl.DurationFormat.prototype%, as in the other nine constructors |
| §13.1.1, step 8 | takes the separators of hours, minutes and seconds from the Record in [[DigitalFormat]] | §13.2.3 has one such Record for each numbering system there, and the separators in these | the one of the numbering system that step 6 has found |
| §13.3.4, step 7.5 | converts the mathematical value _n_ with ToString | ToString is for values of the language (ECMA-262 §7.1.17). The same step of the other six `formatToParts` methods converts it to a Number first | the Number |
| §13.5.11, steps 13.1 and 13.2; §13.5.15, steps 4.8.2.4.1 and 4.8.2.4.2 | make a mathematical value the value of a property | A property has a value of the language (ECMA-262 §6.1.7.1). The steps beside them, for an option that is not given, have Numbers | the Number |
| §18.5.2, step 12 | gives ResolvePlural a Number | §17.5.2 has an Intl mathematical value there, since the 13th edition. Step 11 converts the same Number | its mathematical value |
| §11.1.2, steps 2 to 5 | a closure sets a variable of the operation that made it, and step 12 reads that variable | An Abstract Closure captures the values that its aliases have when it is made (ECMA-262 §6.2.8), so step 12 would always find *undefined* | a Record that both have, with the value in a field |
| §11.1.2, steps 12 and 13 | compare what the option `hour12` gave with *true* and *false* | ResolveOptions has made a String of it: §9.2.8, step 6.4.1 | the Strings *"true"* and *"false"* |
| §11.5.2, steps 10.2.6.1.5, 10.2.6.3.5, 10.2.6.5 and 10.2.7 | compare Strings with ≠ | That is for mathematical values (ECMA-262 §5.2.6), and the steps before them ask whether a String is another | “is not” |
| §6.2.1, step 11.7 | looks for a subtag that is there twice in the variants of a language, which are *undefined* when it has none | §15.5.5, which gives them, says so in its step 3, and *undefined* has no subtags | only where there are variants |
| §12.5.1, step 4.2 | asks whether the code of a calendar is in the older syntax of locale identifiers | That is said of whole identifiers. Of its three parts, an underscore, `root` and a tag that begins with a script, only the first can be in what step 4.1 has let through: it is a value of a key, where `root` and `latn` are words like others | whether it has an underscore |
| §20.1.1, §20.1.2 and §20.1.3, step 1 | takes what RequireObjectCoercible gives as the value to convert | Since ES2026 it gives ~unused~ (ECMA-262 §7.2.1), and the methods there use the *this* value itself | the *this* value |

**Programs.** Each line shows one row, in their order. As written, the step of the seventh row loses the option, and that of the last refuses `root`. The others have no value at all, or fail an assertion.

```js
print(new Intl.Locale("en").maximize(), new Intl.Locale("en-Latn-US").minimize());
print(Object.getPrototypeOf(new Intl.DurationFormat("en")) === Intl.DurationFormat.prototype);
print(new Intl.DurationFormat("da", { style: "digital" }).format({ hours: 1, minutes: 2, seconds: 3 }));
print(Object.keys(new Intl.DurationFormat("en", { style: "digital" }).formatToParts({ hours: 1, minutes: 2 })).join());
print(new Intl.DurationFormat("en", { style: "digital", fractionalDigits: 2 }).format({ seconds: 3, milliseconds: 456 }));
print(new Intl.RelativeTimeFormat("en").format(2, "day"));
print(new Intl.DateTimeFormat("de", { hour: "numeric", hour12: true }).resolvedOptions().hourCycle);
print(new Intl.DateTimeFormat("en", { hour: "numeric", hour12: false }).resolvedOptions().hourCycle);
print(new Intl.DateTimeFormat("en", { formatMatcher: "basic", month: "long", timeZone: "UTC" }).format(0));
print(Intl.getCanonicalLocales("en-t-de").join());
print(new Intl.DisplayNames("en", { type: "calendar" }).of("root"));
print("I".toLocaleLowerCase("tr"), "a".localeCompare("b"));
```

**What the transcription does.** The transcription has every step as it is. What is generated has the last column (`spec-data/ecma402/13/corrections.txt`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `en-Latn-US en`, `true`, `1.02.03`, `0,1,2,3,4`, `0:00:03.45`, `in 2 days`, `h12`, `h23`, `January`, `en-t-de`, `root` and `ı -1`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026, and for the last line on Dec 31.

**Known elsewhere.** The mathematical value in ResolvePlural came with [tc39/ecma402#1026](https://github.com/tc39/ecma402/pull/1026), and §18.5.2 was not changed with it. For the others, a search of the web by keyword found nothing on Dec 30 2026; for the last row there was none.

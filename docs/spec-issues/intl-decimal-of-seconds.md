# The separator before a fraction of a second

**Clause**: ECMA-402, 13th edition, §11.5.5, steps 15.2 and 15.3; §11.2.3.1.

**What the text says.** Where a pattern has a fraction of a second, what stands before it is a literal of the pattern, and goes into the result as it is. A pattern is one for a locale and a calendar.

**The problem.** That separator is the one between a number and its decimals. It depends on the numbering system, which the option `numberingSystem` or a tag can change, and so no pattern can have it. Unicode's locale data has no such patterns either: UTS #35 says how to make one with the decimal separator of the locale (Part 4, `#Missing_Skeleton_Fields`).

**A program.**

```js
const seconds = (locale) => new Intl.DateTimeFormat(locale, { second: "numeric", fractionalSecondDigits: 2, timeZone: "UTC" }).format(5250);
print(seconds("en"), seconds("de"), seconds("fa"), seconds("fa-u-nu-latn"));
print(new Intl.DateTimeFormat("en", { weekday: "short", fractionalSecondDigits: 2, timeZone: "UTC" }).format(250));
```

In the second line there is no second before the fraction, and the literal is one like others.

**What the transcription does.** The transcription has the steps as they are. In what is generated, step 15.3.5 puts the decimal separator of the numbering system in the place of a literal that stands between a second and its fraction (`spec-data/ecma402/13/corrections.txt`, `intl-decimal-of-seconds`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `5.25 5,25 ۵٫۲۵ 5.25` and `Thu, 25`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026.

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 30 2026.

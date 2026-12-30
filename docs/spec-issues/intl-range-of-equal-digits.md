# A range between two times that are written the same

**Clause**: ECMA-402, 13th edition, §11.5.9, step 15.4.4.

**What the text says.** To find out in which field two times differ, the step for fractions of a second compares as many digits as the format shows. The words are not here (spec 003 FR14).

**The problem.** With one digit, 110 and 140 milliseconds are the same then, and the time is written once. No engine does so.

**A program.**

```js
const seconds = (options, start, end) => new Intl.DateTimeFormat("en", { second: "numeric", timeZone: "UTC", ...options }).formatRange(start, end);
print(seconds({ fractionalSecondDigits: 1 }, 110, 140), seconds({ fractionalSecondDigits: 2 }, 110, 114));
print(seconds({ fractionalSecondDigits: 1 }, 110, 110), seconds({}, 110, 140));
```

**What the transcription does.** The transcription has the step as it is. In what is generated, all three digits are compared whatever the format shows (`spec-data/ecma402/13/corrections.txt`, `intl-range-of-equal-digits`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. Where a format has no range pattern for that field, the step is not reached, and nothing changes.

**What engines do.** All three print `0.1 – 0.1 0.11 – 0.11` and `0.1 0`, with spaces of other kinds in V8: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026. For 3,793 other pairs of times with the same digits all three wrote a range, too. test262 has no such pair: its two times (`intl402/DateTimeFormat/prototype/formatRange/fractionalSecondDigits.js`) differ in the first digit.

**Known elsewhere.** A search of the web by keyword found nothing about it on Dec 30 2026.

# A time that is past, with a minus sign

**Clause**: ECMA-402, 13th edition, §18.5.2, step 11.

**What the text says.** The number of a relative time is formatted as it is, with its sign, and put into a pattern of the locale. Step 10 has taken that pattern by the sign: one for what is past, one for what is to come.

**The problem.** The patterns of Unicode's locale data say with words that something is past, `{0} hours ago`, so three hours ago would be `-3 hours ago`. Nothing in the text takes the sign away, and §18.2.3 does not ask for patterns that would go with one.

**A program.**

```js
print(new Intl.RelativeTimeFormat("en").format(-3, "hour"));
```

**What the transcription does.** The transcription has the step as it is. What is generated formats the absolute value (`spec-data/ecma402/13/corrections.txt`, `intl-relative-time-sign`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `3 hours ago`, and `قبل ٣ ساعات` for `ar-EG`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 30 2026. test262 asks for it in `intl402/RelativeTimeFormat/prototype/format` and `formatToParts`.

**Known elsewhere.** A search of the web by keyword found nothing about the step on Dec 30 2026.

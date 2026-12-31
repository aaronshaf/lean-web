# When both ends of a range are one number

**Clause**: ECMA-402, 13th edition, §16.5.19, step 4, and §17.5.4, step 4.

**What the text says.** A range of numbers whose two ends have the same text is written as one number that is only near, `~3`. The plural category of such a range is the one of its number.

**The problem.** Without signs, three below zero and three above it have the same text, and are two numbers. And the locale data have a category for each pair of categories, also for two that are the same: in Slovenian that of `one` and `one` is `few`.

**A program.**

```js
const range = (options, from, to) => new Intl.NumberFormat("en", options).formatRange(from, to);
print(range({ signDisplay: "never" }, -3, 3), range({ signDisplay: "never" }, 3, 3), range({ maximumFractionDigits: 0 }, 2.9, 3.1));
print(["fr", "sl", "ar"].map((locale) => new Intl.PluralRules(locale).selectRange(1, 1)).join());
```

**What the transcription does.** The transcription has the steps as they are. In what is generated, two ends are one number when their patterns, their digits, their power of ten and their signs are the same, or when both are zero; and the category is that of the pair, whether the texts are the same or not (`spec-data/ecma402/13/corrections.txt`, `intl-range-of-one-number`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `3–3 ~3 ~3` and `one,few,other`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** No report was looked for.

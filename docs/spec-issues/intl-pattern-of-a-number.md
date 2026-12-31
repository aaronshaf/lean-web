# One pattern for all numbers of a formatter

**Clause**: ECMA-402, 13th edition, §16.2.3 and §16.5.4, §16.5.5, §16.5.11 and §16.5.12, with §16.5.14, and §16.5.19 to §16.5.21 for ranges.

**What the text says.** The data of a locale have one pattern for each style, by the sign alone. §16.5.4 looks for it once, and asks for each word in it by itself: the symbol or the name of a currency in front of the number or behind it, and the same for a unit. For compact numbers a second pattern, by the power of ten alone, stands inside of the first.

**The problem.** The locales have a pattern for each number. In Hebrew one day and three days are written with the digit in front of the word, and two days with one word and no digit. In English a space parts `CHF` from a digit and not from a sign. A name such as "millions" depends on the number in front of it, and so does the name of a currency, which is in the plural for `1.00 US dollars` and not for `1 US dollar`. In English and German the compact form of an amount of money has a pattern of its own. With one pattern for all of them, and with words that know nothing of each other, these texts can't be had. In a range such as `0.5–1 miles` the word belongs to both numbers, and neither of them has it. Where a word says all without a digit, there is no minus sign either: minus two days are the same word as two, though §16.2.3 wants a minus sign in each pattern for negative numbers.

**A program.**

```js
const days = new Intl.NumberFormat("he", { style: "unit", unit: "day", unitDisplay: "long" });
print([1, 2, 3, -2].map((n) => days.format(n)).join(" | "));
const words = new Intl.NumberFormat("fr", { notation: "compact", compactDisplay: "long" });
print([1.2e6, 2e6, 3e9].map((n) => words.format(n)).join(" | "));
const miles = new Intl.NumberFormat("en", { style: "unit", unit: "mile", unitDisplay: "long" });
print(miles.formatRange(0.5, 1), "|", miles.formatRange(1, 1));
```

**What the transcription does.** The transcription has the steps as they are. In what is generated, the pattern that the steps have found is given to the implementation with the number, its digits and its power of ten, and it gives back the parts with the words in them; and so for a number that is only near and for a range (`spec-data/ecma402/13/corrections.txt`, `intl-pattern-of-a-number`). The digits and all other parts of the number itself are those of the steps. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `1 יום | יומיים | 3 ימים | יומיים`, `1,2 million | 2 millions | 3 milliards` and `0.5–1 miles | ~1 mile`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** No report was looked for.

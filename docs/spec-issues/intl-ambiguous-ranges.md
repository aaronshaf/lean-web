# Two ranges with one text

**Clause**: ECMA-402, 13th edition, §16.5.21 (CollapseNumberRange), which §16.5.19 calls.

**What the text says.** An implementation can leave out of a range what both of its numbers have, and it can put a space where one is needed. It must not make a range ambiguous by that: two ranges that would have different texts with nothing left out have different texts.

**The problem.** All engines leave out the word or the letters for a power of ten where both numbers have the same one. A range between a small number and a large one is written in the same way, since the small one has no such word. So one to two thousand and one thousand to two thousand are the same text in English.

UTS #35 knows this case: it recommends that a compact form is never left out (Part 3, `#Collapsing_Number_Ranges`). ICU leaves it out when it is longer than one character.

**A program.**

```js
const words = new Intl.NumberFormat("en", { notation: "compact", compactDisplay: "long" });
print(words.formatRange(1, 2000), "|", words.formatRange(1000, 2000));
const short = new Intl.NumberFormat("de", { notation: "compact" });
print(short.formatRange(1, 2000000), "|", short.formatRange(1000000, 2000000));
const letter = new Intl.NumberFormat("en", { notation: "compact" });
print(letter.formatRange(1, 2000), "|", letter.formatRange(1000, 2000));
```

**What the transcription does.** What is left out here is what every engine leaves out (`Intl.Numbers.View.range?`), so the demand of the text does not hold. It is no law of `Intl.Lawful`, and no theorem says it. CollapseNumberRange itself gives back what it gets, which the text allows; what stands in a range is decided behind it, by an operation that a correction adds ([intl-pattern-of-a-number](intl-pattern-of-a-number.md)). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `1–2 thousand | 1–2 thousand`, `1–2 Mio. | 1–2 Mio.` and `1–2K | 1K – 2K`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026. All ranges between eleven numbers from -2 to 2,000,000, in English, German, French and Japanese and with twelve kinds of formatters, are 5,808. Each engine gives 18 of them the text of another one, all in compact forms, and the texts of all 5,808 are the same in the three engines and here.

**Known elsewhere.** No report was looked for.

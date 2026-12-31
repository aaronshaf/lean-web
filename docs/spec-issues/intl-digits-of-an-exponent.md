# The digits of an exponent

**Clause**: ECMA-402, 13th edition, §16.5.5, the last steps, for the place `scientificExponent`.

**What the text says.** The digits of a number are turned into those of the numbering system before they are a part. The exponent of the scientific and the engineering notation is made into decimal digits, and becomes a part as it is.

**The problem.** With another numbering system the number has its digits and the exponent has those of ASCII. The Decimal Digits of Table 30 are for all digits of a number, and UTS #35 (Part 3, Special Pattern Characters) has the exponent among the localized ones.

**A program.**

```js
print(new Intl.NumberFormat("ar-EG", { notation: "scientific" }).format(12345));
print(new Intl.NumberFormat("fa", { notation: "scientific" }).formatToParts(0.00123).map((part) => part.type).join());
```

**What the transcription does.** The transcription has the steps as they are. In what is generated, the digits of the exponent go through the numbering system, and the marks of direction around a minus sign are literals, as they are around the sign of a number (`spec-data/ecma402/13/corrections.txt`, `intl-digits-of-an-exponent`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `١٫٢٣٥أس٤` and `integer,decimal,fraction,exponentSeparator,literal,exponentMinusSign,exponentInteger`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** No report was looked for.

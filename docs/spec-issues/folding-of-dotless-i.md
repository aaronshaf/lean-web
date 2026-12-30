# The folding of an i without a dot

**Clause**: The Unicode Standard 17.0.0 and 18.0.0, chapter 3, §3.13.3, the sentence before R4.

**What the text says.** Two strings of which one is the upper, the lower or the title case of the other one, by the full conversions R1 to R3, are folded to the same string by `toCasefold`.

**The problem.** It is not so of U+0131 LATIN SMALL LETTER DOTLESS I. `UnicodeData.txt` gives it the upper case U+0049, the I that has none either, and U+0049 is folded to U+0069, the i with a dot. U+0131 itself has no folding in `CaseFolding.txt`, so it is folded to itself. The two strings match in no way of §3.13.5.

It is the only character of both versions of which it is not so: in 18.0.0, 1,601 characters have another upper case, 1,508 another lower and 1,528 another title case, U+0131 among the first and the last of these, and all others are folded like what they are mapped to. With the foldings of status `T`, which are for Turkic languages, U+0131 and U+0049 do match, and then U+0069 and its upper case don't.

**A program.**

```js
"\u0131".toUpperCase() === "I" && !/^\u0131$/iu.test("I")
```

This is `true`: the flag `i` compares by case folding when `u` is there.

**What the transcription does.** `toUppercase` and `toCasefold` are what R1 and R4 say, with the files' data. That folding keeps every text without U+0131 apart from its case is proved for both versions (`Unicode.Database.toCasefold_toUppercase`, `toCasefold_titlecaseWords`), and for lower case without that exception (`toCasefold_toLowercase`). `Unicode.CasingTest.upper_case_that_does_not_match` has the letter itself.

**What engines do.** All three give `true`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/folding-of-dotless-i.js` holds them and the semantics to it.

**Known elsewhere.** Richard Wordingham wrote about it on Unicode's mailing list in June 2006, before Unicode 5.0 ([“More Permanent Faults? - Unicode 5.0 Casefolding”](https://www.unicode.org/mail-arch/unicode-ml/y2006-m06/0111.html), problem 1): U+0131 and its upper case match in no way. The [answer](https://www.unicode.org/mail-arch/unicode-ml/y2006-m06/0137.html) was that the description of how foldings are made names the letter as an exception since 5.0. Foldings may not change since then, so what is left to correct is this sentence.

# The last step of NFKC_Casefold

**Clause**: `DerivedNormalizationProps.txt` of the Unicode Character Database, versions 17.0.0 and 18.0.0, the words above NFKC_Casefold; UAX #44 §5.3 and the Unicode Standard §3.13 refer to the file.

**What the text says.**

> It is constructed by applying NFKC, CaseFolding, and removal of Default_Ignorable_Code_Points. The process of applying these transformations is repeated until a stable result is produced.

**The problem.** In that order, each round ends with the folding and the removal, and what a folding has taken apart stays apart. Case_Folding makes two or three characters of 26 characters that are each composed in NFKC, such as U+01F0 (`ǰ`), which becomes U+006A U+030C. The next round composes them and takes them apart again, so the result does not change and is U+006A U+030C. The file has no line for U+01F0, so its NFKC_Casefold is U+01F0 itself. The other 25 are U+0390, U+03B0, U+1E96 to U+1E99, and in the Greek Extended block U+1F50, U+1F52, U+1F54, U+1F56, U+1FB6, U+1FB7, U+1FC6, U+1FC7, U+1FD2, U+1FD3, U+1FD6, U+1FD7, U+1FE2 to U+1FE4, U+1FE6, U+1FE7, U+1FF6 and U+1FF7.

With one more normalization at the end, or with NFKC as the last of the three steps instead of the first, the process gives what the file has for every code point of both versions.

The text says which of the two counts: “The mapping NFKC_Casefold (short alias NFKC_CF) is specified in the data file DerivedNormalizationProps.txt in the Unicode Character Database” (the Unicode Standard, §3.13.3).

**A program.**

```js
/^\p{Changes_When_NFKC_Casefolded}$/u.test("\u01F0")
```

By the values of the file this is `false`, and by the words above them `true`.

**What the transcription does.** The mapping is generated from the lines of the file. The generator makes it again by those words, with one more NFKC at the end, and refuses a version that has something else (`foldings` in `subprojects/unicode/crates/unicode-tables/src/derive.rs`).

**What engines do.** All three give `false`, and so does the semantics: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/nfkc-casefold-of-composites.js` holds them to it.

**Known elsewhere.** We found nothing about it, with a search by keyword on Dec 29 2026.

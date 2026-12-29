# The quick checks of marks

**Clause**: UAX #15, Unicode 17.0.0 and 18.0.0, §9, table 9, beside `DerivedNormalizationProps.txt` of the Unicode Character Database.

**What the text says.** Table 9 describes the values of the four properties that tell whether a character can be in a normalization form. That of Yes begins:

> The code point is a starter and can occur in the Normalization Form.

A starter is a code point “with combining class of zero” (the Unicode Standard, §3.11.4, D107).

**The problem.** Almost all characters that are no starters have Yes too: 998 of the 1,002 in 18.0.0 for NFD and NFKD, and 959 for NFC and NFKC; in 17.0.0 it is 964 and 925 of 968. U+0323 COMBINING DOT BELOW is one of them for NFD. It can be in a text in that form, but not everywhere: after U+0307, which has a higher combining class, it can't.

Whoever takes the table at its word looks only at these properties, and says that `<0071, 0307, 0323>` is in NFD. The same section does not: its sample `quickCheck` compares the combining classes as well, and returns NO where one is smaller than the one before. The rest of the row is right for every character of both versions: none with Yes “composes with a previous character”, and the first character of its decomposition has Yes too.

UAX #44 describes the values without that word (§5.7.5, table 16): Yes are “All other characters.”, those that neither “cannot ever occur in the respective normalization form” nor “may occur in the respective normalization, depending on the context”.

**A program.**

```js
const text = "q\u0307\u0323";
[..."\u0307\u0323"].every((c) => c.normalize("NFD") === c) && text.normalize("NFD") !== text
```

This is `true`: each of the two marks is its own NFD, and the text is not.

**What the transcription does.** The properties are those of the file, and `quickCheck` is the sample's. That its Yes and its No are right is proved for every text and both versions (`Unicode.Database.isNormalized_of_quickCheck_yes` and `isNormalized_of_quickCheck_no`), and a check without the order is refused (`Unicode.NormalizationTest.wrong_quick_checks_are_refused`).

**What engines do.** All three give `true`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/quick-check-of-marks.js` holds them and the semantics to it.

**Known elsewhere.** We found nothing about it, with a search by keyword on Dec 29 2026.

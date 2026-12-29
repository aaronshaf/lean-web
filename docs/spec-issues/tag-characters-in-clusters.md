# Tag characters in grapheme clusters

**Clause**: UAX #29, Unicode 17.0.0 and 18.0.0, §3.1, table 2, beside `auxiliary/GraphemeBreakProperty.txt`, for U+E0020 to U+E007F.

**What the text says.** Table 2 gives the values of Grapheme_Cluster_Break, and a character that two rows have belongs to the higher one (§1.1). The row of Control has the characters whose General_Category is Format, and among what it leaves out of those are no tag characters. The row of Extend is below it, and has the characters with Grapheme_Extend, which they have too.

**The problem.** By the table the 96 tag characters are Control, since their General_Category is Format, and there is a break before each of them (GB5). In the file they are Extend, and there is none (GB9). The text says which of the two counts: the values are those of the file, and the table is only an illustration (§3.1).

**A program.**

```js
[...new Intl.Segmenter("en").segment("a\u{E0020}")].length
```

By the file this is 1, and by the table 2.

**What the transcription does.** The tables are generated from the file. The generator makes every value again from the table of the annex and refuses a version in which one is another, and these characters are the one exception that it names there (`breaks` in `subprojects/unicode/crates/unicode-tables/src/derive.rs`), for both versions.

**What engines do.** All three give 1: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/tag-characters-in-clusters.js` holds them to it. The semantics has no `Intl` yet.

**Known elsewhere.** The values are meant. [L2/16-011R2](https://www.unicode.org/L2/L2016/16011r2-break-prop-emoji.pdf), of January 2016, asks to “Change the GCB, WB, and LB property values of undeprecated Tag characters to be the same as those of Variation Selectors”, for sequences with emoji. It also asks to “change the General_Category to be Mn”, and with that the table would be right; but General_Category is still Format in 18.0.0. `GraphemeBreakTest.txt` has none of these characters. We found nothing about the table, with a search by keyword on Dec 29 2026.

# Tag characters in grapheme clusters

**Clause**: UAX #29, Unicode 17.0.0 and 18.0.0, §3.1, table 2, beside `auxiliary/GraphemeBreakProperty.txt` of the Unicode Character Database, for U+E0020 to U+E007F.

**What the text says.** Table 2 gives the values of Grapheme_Cluster_Break, and “In case of conflict, rows higher in the table have precedence in terms of assigning property values to characters” (§1.1). The row of Control is above that of Extend:

> General_Category = Format

and among what it leaves out of that are no tag characters. The row of Extend has “Grapheme_Extend = Yes”, which they have too.

**The problem.** By the table the 96 tag characters are Control, since their General_Category is Format, and there is a break before each of them (GB5). In the file they are Extend, and there is none (GB9). The text says which of the two counts: “The values in that file are the normative property values. For illustration, property values are summarized in Table 2, but the lists of characters are illustrative.”

**A program.**

```js
[...new Intl.Segmenter("en").segment("a\u{E0020}")].length
```

By the file this is 1, and by the table 2.

**What the transcription does.** The tables are generated from the file. The generator makes every value again from the table of the annex and refuses a version in which one is another, and these characters are the one exception that it names there (`breaks` in `subprojects/unicode/crates/unicode-tables/src/derive.rs`), for both versions.

**What engines do.** All three give 1: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/tag-characters-in-clusters.js` holds them to it. The semantics has no `Intl` yet.

**Known elsewhere.** The values are meant. [L2/16-011R2](https://www.unicode.org/L2/L2016/16011r2-break-prop-emoji.pdf), of January 2016, asks to “Change the GCB, WB, and LB property values of undeprecated Tag characters to be the same as those of Variation Selectors”, for sequences with emoji. It also asks to “change the General_Category to be Mn”, and with that the table would be right; but General_Category is still Format in 18.0.0. `GraphemeBreakTest.txt` has none of these characters. We found nothing about the table, with a search by keyword on Dec 29 2026.

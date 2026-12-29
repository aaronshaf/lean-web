# The digits of Sentence_Break

**Clause**: UAX #29, Unicode 17.0.0 and 18.0.0, §5.1, table 4, the rows Format and Numeric, beside `auxiliary/SentenceBreakProperty.txt` of the Unicode Character Database.

**What the text says.** Numeric is

> Line_Break = Numeric

and Format is “General_Category = Format and not U+200C ZERO WIDTH NON-JOINER (ZWNJ) and not U+200D ZERO WIDTH JOINER (ZWJ)”. The row of Format is above that of Numeric, and “rows higher in the table have precedence in terms of assigning property values to characters” (§1.1).

**The problem.** The file has more digits than the table, in two ways:

- **80 decimal digits have another Line_Break,** and are Numeric in the file: the fullwidth ones, U+FF10 to U+FF19 (Ideographic), and those of seven scripts whose lines break between syllables (Aksara): U+1B50 to U+1B59, U+A9D0 to U+A9D9, U+AA50 to U+AA59, U+11066 to U+1106F, U+11950 to U+11959, U+11F50 to U+11F59 and U+16130 to U+16139.
- **12 number signs of Arabic and Kaithi have both properties,** and are Numeric in the file: U+0600 to U+0605, U+06DD, U+0890, U+0891, U+08E2, U+110BD and U+110CD. By the table they are Format, which is above.

It matters where a full stop stands before one of them. No sentence ends there when it is Numeric (SB6), and one does after `a.` when it is another character that begins none (SB11). A Format character is passed over (SB5), so that the character after it decides.

The table of words in the same annex, table 3, has “Line_Break = Numeric or General_Category = Decimal_Number”, and leaves out of Format what is “Grapheme_Cluster_Break = Prepend”, as the 12 signs are. The first of these in table 4, and its row of Numeric above that of Format, would say what the file has. To leave out what is Prepend would not: U+070F SYRIAC ABBREVIATION MARK is Prepend too, and the file has it as Format.

The text says which of the two counts: “The values in that file are the normative property values. For illustration, property values are summarized in Table 4, but the lists of characters are illustrative.”

**A program.**

```js
const sentences = (text) => [...new Intl.Segmenter("en", { granularity: "sentence" }).segment(text)].length;
[sentences("a.\uFF10"), sentences("a.\u0600\u4E00")]
```

By the file this is `[1, 1]`, and by the table `[2, 2]`.

**What the transcription does.** The tables are generated from the file. The generator makes every value again, with Numeric above Format and with every decimal digit in it, and says so there (`sentences` in `subprojects/unicode/crates/unicode-tables/src/derive.rs`). A version whose file has something else is refused.

**What engines do.** All three give `[1, 1]`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. `tests/profiles/digits-in-sentences.js` holds them to it. The semantics has no `Intl` yet.

**Known elsewhere.** The fullwidth digits are meant: [L2/19-055](https://www.unicode.org/L2/L2019/19055-segment-fullwd-digits.txt), of January 2019, proposes Sentence_Break = Numeric for them, “for consistency with the classification of all other decimal digits”, and to leave their Line_Break as it is. About the other seven sets, the signs and the table we found nothing, with a search by keyword on Dec 29 2026.

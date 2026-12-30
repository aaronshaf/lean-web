# Slips in UTS #10

**Clause**: UTS #10, version 18.0.0; the places are in the table. All but the first and the third are in version 17.0.0, too.

These places say something that the algorithm, the data or a figure of the same standard excludes. A run takes only one of them as a step, that of UTS10-DS4a, and does what the figure shows. The words of the text are not here (spec 003 FR14).

| Place | What it has | What the steps or the data give |
|---|---|---|
| §1.1, table 2, rows L4 and Ln | A word before the same word in quotation marks, and the word with a format character between the two | With the shifted option the word in quotation marks comes first, as in table 12. The rows are those of an option that 18.0.0 has taken out of §4, and right with it |
| §3.4, UTS10-D26 | The minimum weight at a level is the least that any element has there | Most elements have 0 at some level, which counts for nothing there and would then be the minimum. What the text says with it, in §6.6, is about the least weight that is not 0 |
| §4 | It counts four options | Three are left |
| §6.3, table 13 | The points of Hebrew are among what is ignored completely | U+05B0 to U+05BC, U+05BF, U+05C1, U+05C2 and U+05C7 have second weights. The accents, U+0591 to U+05AF, are ignored |
| §6.4, the third item | U+2180 is among the general symbols, as an example of numbers that are not decimal | It stands behind the digits and before the letters, and so do the other numbers without a decimal value. Those that begin with a parenthesis are with that one, as the first item says |
| §7.5, the second table | The third weights of the two strings | Those of the capital letter are with the string that has none, and the other way round. In its first table, too, the accent of the second string stands before the letter that it follows |
| §8.2, table 15 | 0040 for a capital A, 0042 for a small b and 0062 for a capital one | 0041, 0062 and 0042 |
| §9.4, the first formula | A mapping of 16-bit weights to others without a byte that is 0 | From FE01 on it gives more than 16 bits, and 10001 for FE01, which has such a byte. The default table has two weights there, FFFD and FFFF |
| §10.2, table 17 | U+0058 in the row of 0002 and U+FF09 in that of 0009 | They have 0008 and 0003 |
| §11, UTS10-DS4a, the fourth step | It looks for the end of a medial match in the text from an offset to the same offset, and in the pattern, too | Both are empty, so they are always the same, and each medial match would go to the end of the text. In figure 5 of the same section it ends where the text and the pattern differ behind the letters, as the third step has it for the beginning |
| §11, the fourth of the special cases | U+1D4C and U+2D6F differ from what they are folded to at the second level | They differ at the first one: 2525 beside 2520 for U+025C, and 2D67 beside 2D62 for U+2D61 |
| §A.2, the table; §A.3.1, the third table | The records 1 and 2 of §A.1 | They have changed places: the one of the two names, and the one with U+200D |
| References | §6 and §6.2 to §7, §1.9.2 to a passage of §1.8, §10.1.6 to §10.2, §11.1 to §3.3.3, the notes on migration to §9.1, the list of changes to table 10 | §10 and §10.2; the passage about versions; §9.2; §3.5; §12.1; table 16 |

**A program.**

```js
const base = new Intl.Collator("en", { sensitivity: "base" });
print(base.compare("9", "\u2180"), base.compare("\u2180", "a"));
print(base.compare("\u1D4C", "\u025C"), base.compare("\u2D6F", "\u2D61"));
```

**What the transcription does.** The steps, with the data of `allkeys.txt`. `Unicode.CollationTest` has the first row as `words_in_quotation_marks`, the second as `least_second_weight`, the fourth as `groups_in_order`, the fifth as `exceptional_groups`, the sixth as `lost_places_of_accents`, the eighth as `no_zero_bytes`, the ninth as `tertiary_weights_of_table_17`, the tenth as `minimal_medial_and_maximal`, and the eleventh as `exceptions_from_folding`. What the tenth leaves open is in [open-points.md](../open-points.md).

**What engines do.** All three print `-1 -1` and `1 1`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. The others are places that no program shows.

**Known elsewhere.** We found nothing about them, with a search by keyword on Dec 30 2026.

# Sort keys without a separator before the text

**Clause**: UTS #10, versions 17.0.0 and 18.0.0, §7.3, S3.10, beside S3.2, §12.2 and A.3.2.

**What the text says.** S3.2 puts a level separator, 0, in front of the weights of each level but the first, for the levels up to the highest one. S3.10 then appends the text itself in NFD where it is a level too, and does not say that a separator stands before it.

**The problem.** Without one, the code points of a text are compared with weights of another one. With variable elements shifted and four levels, U+4E00 has the key

`FB40 CE00 | 0020 | 0002 | FFFF`

and the same ideograph with a hyphen-minus behind it has

`FB40 CE00 | 0020 | 0002 | FFFF 020D`.

The first is the shorter one, so it comes first by the fourth level, and no level after that can change it (§7.4). With the texts appended, the numbers behind `FFFF` are 4E00 in the first key and 020D in the second, and the second text comes first.

Two other places have a separator there. Appendix A.3.2 has a function that makes such a key, and it puts one between the old key and the text. And the files for the conformance tests have it: each comment with weights ends with a bar behind the last level, and §12.2 says that a bar is a 0.

**An example.** Compare “一” and “一-” with the default table, the shifted option, four levels, and the text as the last one: the first comes first only with a separator before the text.

**What the transcription does.** A key has a 0 before the text (`Unicode.Collation.sortKey`). Both ways to append it are in `Unicode.CollationTest.text_without_a_separator`, and that a difference at one level only counts where the levels before have none is proved for every text, table and setting (`Unicode.Collation.Collator.compare_eq_levels`).

**What implementations do.** `Intl.Collator` has no such level, so no JavaScript shows it. ICU has it, as the strength “identical”: with it and the shifted option its root collator puts “一” first, and in its sort keys a byte 01, which stands between two levels, stands before the text too. The libraries inside of Node 26.15.1 (ICU 78.3) and of JavaScriptCore's build 331672 (ICU 78.2) were run, with `ucol_strcoll` and `ucol_getSortKey`:

| Text | Key in ICU |
|---|---|
| U+4E00 | `FA 02 02 01 05 01 05 01 1C 01 FC 51 9D` |
| U+4E00 U+002D | `FA 02 02 01 05 01 05 01 1C 05 0E 01 FC 51 9D 06 88 74` |

**Known elsewhere.** We found nothing about it, with a search by keyword on Dec 30 2026.

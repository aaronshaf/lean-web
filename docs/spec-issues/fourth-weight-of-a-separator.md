# The fourth weight of U+FFFE

**Clause**: UTS #10, version 18.0.0, §4, table 11, beside §10.1.5 and `CollationTest_SHIFTED.txt`.

**What the text says.** With the shifted option, an element that is not variable and has a first weight has the fourth weight FFFF, or any other that is above the first weights of all variable elements. Since 18.0.0 the element of U+FFFE is no longer variable (§10.1.5), so its fourth weight is FFFF.

**The problem.** In the comments of the test file it is 0001: `006C FFFE 0066` has the fourth weights `FFFF 0001 FFFF`. The comments are for information only (§12.2), but this weight can change an order. U+FFFE stands between the parts of a text, such as the names of a person, so that they are sorted as if the keys of the parts were merged. Take `a-` and `b` with it between them, and `a` and `-b`. The first three levels are the same. The fourth ones are `FFFF 020D x FFFF` and `FFFF x 020D FFFF`: with FFFF for x the first text comes first, and with 0001 the second one, as it does when the parts are compared.

§10.1.5 has a note that low weights at every level make it possible to merge keys in this way, and that code can do without. It leaves open whether they belong to the algorithm. No line of the tests tells the two apart.

**What the transcription does.** The fourth weight is that of table 11. `cargo xtask conformance unicode/collation` compares every weight with the comments and reads 0001 as FFFF (61 of 212,066 lines).

**What implementations do.** `Intl.Collator` has no fourth level, so no JavaScript shows it. ICU does what the table says: its root collator with the shifted option and four levels puts `a-` and `b` first, and U+FFFE has the same fourth weight as a letter in its keys. The libraries inside of Node 26.15.1 (ICU 78.3) and of JavaScriptCore's build 331672 (ICU 78.2) were run, with `ucol_strcoll` and `ucol_getSortKey`.

**Known elsewhere.** We found nothing about it, with a search by keyword on Dec 30 2026.

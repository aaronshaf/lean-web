# What is here of UTS #35's text

The files in this directory were written for this project. None of them has words of the text that they are about, [UTS #35](https://www.unicode.org/reports/tr35/), Unicode Common Locale Data & Rules, version 49, Parts 1 to 6:

- `marks.txt` says of each sentence what makes it true here, or that it asks for nothing. A sentence is named by the anchor of the heading that it is under and its number there, and under each mark is a number that is made of its words.
- `phrasebook.txt` names the lists that are no steps of an algorithm.
- `dictionary.txt` and `missing.txt` are written by a tool, and have nothing here.

That is by [spec 003](../../../specs/003-repository-and-tooling/spec.md) (FR14, DEC-9). `cargo xtask fetch uts35` gets the text itself from its publisher; Unicode's terms of use apply to it (https://www.unicode.org/copyright.html).

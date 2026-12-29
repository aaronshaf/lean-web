# Marks that do not match in AV1's pseudo-code

**Clause**: the AV1 Bitstream & Decoding Process Specification, last modified on 2023-06-12: §5.11.15, §5.11.45, §8.3.2, §9.3, §E.4.1, §E.6.5.

**What the text says.** Of its 514 syntax tables and blocks of code, six cannot be read as they are written, by the text's own rules (§4.8):

| Section, and which piece of it | What is there | What is read |
|---|---|---|
| §5.11.15, the only one | one closing brace more than there are open ones: the loop over `tx_depth` has a body of one line and no brace of its own, and a brace stands behind that line all the same | without the last one |
| §5.11.45, the only one | the function's own closing brace is missing | with it at the end |
| §8.3.2, the fourth | in the second assignment to `psum`, a closing parenthesis that nothing opened | without it |
| §9.3, the table `Split_Tx_Size` | no comma behind the 13th of its 19 values, where the line ends | with it |
| §E.4.1, the first | a comma behind the formula, which belongs to the sentence around it | without it |
| §E.6.5, the only one | the same | without it |

**What can be meant.** Nothing else, though a mark in another place can give a piece that is read as well: 16 different ones for §5.11.15, 10 for §5.11.45, three for §8.3.2 and one for each of the others, each time counting every place where one mark more or one less would do. The others leave steps behind the end of the function, or have a step at another depth than its line is indented to, or only put a block or parentheses around the same thing. In §5.11.15 the brace could also close the condition around the loop, and then the last one would be too many: that is the same function. `gen --check` counts that `Split_Tx_Size` has the 19 values that its size asks for.

**What the transcription does.** `corrections.txt` of `subprojects/codecs/crates/codecs-notation` has the six marks by their numbers. The pieces print back with the mistakes in them, as the text has them.

**Known elsewhere.** Not looked for upstream yet.

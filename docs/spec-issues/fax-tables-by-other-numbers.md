# Two references to tables of fax that lead to others

**Clause**: ITU-T T.4 (07/2003), 4.2.1.3.2 and 4.2.1.3.3.

**What the text says.** Two sentences name tables by numbers under which something else stands now. Its words are not here, since they are the ITU's.

- 4.2.1.3.3 says in its introduction that the word for a coding mode is taken from table 5. That table has the words of the uncompressed mode. The words of the three coding modes are in table 4, which
  both steps behind that sentence name.
- 4.2.1.3.2 c) says that the words for the two runs of the horizontal mode are in tables 3a and 3b, which have only the runs from 64 on. Those up to 63 are in table 2. Note 1 of table 4 names tables 2
  and 3.

T.6 has the same two places with the right numbers, 2.2.4 and 2.2.3.3.

**What the transcription does.** `Pdf.Fax.modeWords` has the words of table 4, and a run has those of tables 2, 3a and 3b (`Pdf.Fax.runWords`).

**What decoders do.** They can only do the same: the third example of Figure 12 has a pass mode as `0001` and a run of four black elements as `011`.

**A report would say.** 4.2.1.3.3 should name table 4, and 4.2.1.3.2 c) tables 2, 3a and 3b.

**Known elsewhere.** The ITU's list of what it has corrected in T.4 was not looked at.

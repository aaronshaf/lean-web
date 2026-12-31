# A spot function that is no program

**Clause**: ISO 32000-2:2020 with its corrections, 10.6.3, table 126, the row `Diamond`; 7.10.5.

**What the text says.** Table 126 has 21 spot functions that a file can ask for by their names, each with a formula and with a program of type 4.

**The problem.** The program of `Diamond` has a word at its place 150 that is none of the operators of table 42: it lacks its last letter. So it is no program by 7.10.5. The programs of the 20 others agree
with the formulas beside them at the 441 points where we compared both, and so does this one once the letter is there.

```
<< /Type /Halftone /HalftoneType 1 /Frequency 60 /Angle 45 /SpotFunction /Diamond >>
```

**What the transcription does.** The programs are read from the table as they stand, and nothing is corrected. In `Pdf.Gen` each is a formula of what it computes, and for `Diamond` the place of that word. A halftone that asks for `Diamond` stops at that place with `Wrong.program`, and a name that
the table does not have gives the halftone of the device, as table 128 asks. `Pdf.HalftoneTest.named_spots_are_those_of_the_table` has both.

**What viewers do.** Nobody has looked yet. A screen needs no halftone, so what a viewer shows of such a file is not expected to depend on it.

**A report would say.** 10.6.3, table 126, `Diamond`: a letter is missing in the operator at that place.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.

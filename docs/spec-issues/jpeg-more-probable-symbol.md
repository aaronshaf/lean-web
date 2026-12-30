# A figure of JPEG's arithmetic encoder with a name that nothing has

**Clause**: ITU-T T.81, September 1992, §D.1.4, figure D.2, its first box.

**What the text says.** The figure codes a decision 0. Its first box asks whether something is 0 that it calls `MSP(S)`. Nothing else in the text has that name. Figure D.1 beside it, which codes a decision 1, asks the same of `MPS(S)`, the more probable symbol of a context, as all of §D.1 and §D.2 call it.

**The problem.** Two letters are in another order. By its place it can only be `MPS(S)`: the encoder has to know whether the decision 0 is the more probable one.

**A sequence that shows it.** That of table K.7, which has both decisions. The text prints the registers for each of its 256 steps, and with `MPS(S)` all of them come out.

**What the transcription does.** `words.txt` of the reader says what the box asks, `MPS(S) = 0`, by the number of the figure and of the box; nothing of the text is changed. `Images.JpegTest.encoder_does_the_steps_of_table_K_7` runs the table.

**What the encoders do.** libjpeg-turbo 3.2.2 keeps the more probable symbol in the highest bit of a context's byte, and compares each decision with it, 0 as well as 1 (`arith_encode` in `jcarith.c`).

**A report would say.** Figure D.2: `MSP(S)` should be `MPS(S)`.

**Known elsewhere.** One search of the web by keyword, on Dec 30 2026, found no report of it. We report nothing ourselves (spec 002 FR8).

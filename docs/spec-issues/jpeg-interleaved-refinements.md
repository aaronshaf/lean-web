# Which scans of a progressive JPEG file may have several components

**Clause**: ITU-T T.81, September 1992, §4.10, third paragraph, and §B.2.1, eighth paragraph, against §G.1.1.1.1, first paragraph.

**What the text says.** All three say that only DC coefficients can come in a scan of several components. By §4.10 and §B.2.1 that is so only in the first such scan of a component. By §G.1.1.1.1 it is so in every scan of DC coefficients.

**The problem.** With successive approximation the DC coefficients have more scans than one: the first has their upper bits, and each later one a bit more. Whether these later scans can have several components has two answers.

**A file that shows it.** Three components, a scan of all three with `Ss = 0`, `Se = 0`, `Ah = 0`, `Al = 1`, the scans of the AC coefficients, and at the end one of all three with `Ss = 0`, `Se = 0`, `Ah = 1`, `Al = 0`.

**What the transcription does.** Annex G defines the process, so §G.1.1.1.1 is followed: such a file breaks no rule (`Decoder.Interpret_scan_header`, where only a scan of several components with `Ss` above 0 has a problem). `Images.JpegFilesTest.progressive_pictures_come_back` has this file.

**What the encoders do.** libjpeg-turbo 3.2.2 writes it: the progression that it takes when nobody asks for another one (`jpeg_simple_progression` in `jcparam.c`) ends the DC coefficients with one scan of all components. So most progressive files that there are have it.

**A report would say.** §4.10 and §B.2.1: every scan of DC coefficients can have several components, not only the first one.

**Known elsewhere.** Not looked for yet. We report nothing ourselves (spec 002 FR8).

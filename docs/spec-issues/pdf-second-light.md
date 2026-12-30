# A light with the wrong sign

**Clause**: ISO 32000-2:2020 with its corrections, 8.6.5.3.

**What the text says.** The numbers of a `CalRGB` space can be calculated from the chromaticities of its three lights and of its white. The clause has a formula for the second number of each light, and the
other two follow from that.

**The problem.** The formula for the second light gives this number with the wrong sign. The example of the same clause has the lights of a Trinitron screen and the white D65, and 0.6720 for it. With the
chromaticities of these phosphors, (0.625, 0.340), (0.280, 0.595) and (0.155, 0.070), and with (0.3127, 0.3290) for the white:

| | First light | Second light | Third light | All three together |
|---|---|---|---|---|
| The example | 0.4497 0.2446 0.0252 | 0.3163 0.6720 0.1412 | 0.1845 0.0833 0.9227 | the white: 0.9505 1.0000 1.0890 |
| As the formulas are printed | 0.4497 0.2446 0.0252 | -0.3164 -0.6721 -0.1413 | 0.1845 0.0833 0.9227 | 0.3179 -0.3442 0.8067 |
| With the other sign | 0.4497 0.2446 0.0252 | 0.3164 0.6721 0.1413 | 0.1845 0.0833 0.9227 | 0.9505 1.0000 1.0891 |

Each formula is one determinant over another. Below is that of the three lights, and above the same with the white in the place of one of them. For the second light the rows of the upper one stand in another
order, which turns its sign.

**What the transcription does.** `Pdf.ColorSpace.ofChromaticities` has the formula with the other sign. `Pdf.PageTest.lights_together_are_white` has the example, and that the three lights together are the
white.

**What viewers do.** A file has the numbers that come out of this, and not the chromaticities, so no viewer calculates them.

**A report would say.** 8.6.5.3, the formula for the second light: a minus is missing in front of it, as the example of the clause shows.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched. Aaron Shafovaloff found it in our code
([#8](https://github.com/vjeux/lean-web/pull/8)).

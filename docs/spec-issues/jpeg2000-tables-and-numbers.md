# Slips in JPEG 2000: numbers, names and tables that others are meant by

**Clause**: ITU-T T.800 (06/2019), the sections below. ISO/IEC 15444-1:2019 is the same text under another name.

**What the text says.** Its words are not here, since they are the ITU's. In each of these places it says something else than it means, and what it means follows from another place of the same text.

| Where | What stands there | What is meant, and by what |
|---|---|---|
| A.6.4, table A.29 | The exponent of a reversible sub-band is that of equation E-5 | E-10, which makes it, and E-2, which uses it. E-5 derives steps from the one of the lowest sub-band |
| A.7.3 | The lengths behind `Zplt` are called `Iplm` | `Iplt`, as in table A.37 and in the sentence before |
| B.12.2, equation B-21 | `CSpod`, `CEpod`, `RSpod`, `REpod` and `LEpod` | `CSpoc`, `CEpoc`, `RSpoc`, `REpoc` and `LYEpoc`, the names in table A.32 |
| C.2.4, table C.2 | A row has a letter `l` among the bits of its value | A 1: beside them stands the same value in hexadecimal digits |
| D.4, table D.7 | The first states are those of table C.3 | Table C.2, which has them. C.3 has the registers of the decoder |
| E.2 | The exponent and the mantissa of a step follow from equation E-5 | E-3, which has both. E-5 is for derived steps alone |
| F.3.1, table F.1 | The three sub-bands of the level below the highest one are all called `HL` | `HL`, `LH` and `HH`, as the list above the table has them |
| F.3.2, F.4.2 | The four sub-bands of a level have as many coefficients together as the `LL` sub-band of that level | As the one of the level before it, which they make or are made from |
| F.4.8.2 | The values of `X` are what the forward filter gives | `Y`, as in equation F-11 and in F.4.8.1 |
| G.3 | A.5.1 says how the irreversible transform is signalled | A.6.1, as G.2 has it for the other one |
| I.3.5 | A parameter `CSsiz` of `SIZ` says whether components were transformed together | Table A.17: a value of `SGcod` in `COD`. `SIZ` has no such parameter |
| I.4, table I.2 | `ulst` is `0x7563 7374` | `0x756C 7374`, as I.7.3.1 has it and the letters are |
| I.5.3.1, I.5.3.3, I.5.3.6, I.5.3.7.1 | The numbers I-1, I-2 and I-5 are each those of two equations | Which one is meant is clear from the section |
| J.3, table J.1 | The coefficient of the low-pass filter at ±2 has a minus in front of its middle term | A plus, as in table F.5: only so is it the number beside it |
| J.3, table J.2 | The same for the high-pass filter at −1 and 3 | A plus |
| J.4.2 | The 5-3 filter is called irreversible | Reversible, as in the headings of its tables |
| J.4.2, table J.11 | The first row calls the sub-band `2HL` | `2LL`, as the heading above it |
| J.7 | B.10 describes the order of packets | B.12 |
| J.10.3, tables J.20 and J.21 | How many bits a number of bits takes is in table B.2 | Table B.4 for the passes, and B.10.7.1 for the bytes |

Table A.32 is no slip, but surprises: the end of the components is one byte or two, and a 0 stands for 256 in both, where an image can have 16,384 components.

**What the transcription does.** `Pdf.Jpeg2000` does what is meant. The tables are read from the text by `itu-tables`, which knows the value of `ulst` (`SLIPS` in `jpeg2000.rs`), holds table C.2 to the same table of T.88 and the parameters of the 9-7 filter to what tables F.5 to F.7 make of them. `Pdf.Jpeg2000Test` runs the examples; the numbers of tables J.1 and J.2 are those that the filters give.

**What decoders do.** Not looked at for each. OpenJPEG, as Firefox 162.0.2 has it, does what is meant wherever the comparison of spec 070 reaches (`cargo xtask differential pdf/jpx`): A.6.4, B-21, C.2 and D.7.

**A report would say.** Each row above.

**Known elsewhere.** Not looked for. We report nothing ourselves (spec 002 FR8).

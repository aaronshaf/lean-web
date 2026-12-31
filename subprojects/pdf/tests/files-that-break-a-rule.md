# Files of others that break a rule of the standard

`pdf/files` reads the PDF files among this repository's inputs that show something of their own, 17 of them. All but two are read without a fault, and all of their objects and streams are what `pdf-text` finds, a reader that has no code in common with the library. This page says what the other two have. The bytes were looked at on Dec 30 2026. What viewers do with such a file is a matter of their own (spec 070 FR4) and not here yet.

| File | What it has | What ISO 32000-2 says |
|---|---|---|
| `wtls/wtls.pdf` | a space between the version in its first line and the end of that line: `%PDF-1.2 ` | 7.5.2: the end of the line stands right behind the version |
| `sm4/sm4.pdf` | three entries of its cross-reference table, for the objects 9, 11 and 19, are in use and say that the object is at the place 0, where the header is. Nothing refers to them | 7.5.4: an entry in use has the place of its object |

The second one was written by "Mac OS X 10.13.3 Quartz PDFContext", which leaves out an object that it had a number for. All other objects of it are read.

## The ITU's streams of JBIG2

`pdf/jbig2` decodes the ten streams that the ITU gives out with T.88 as "JBIG2_ConformanceData-A20180829", twelve pages with their pictures. Four pages are the same pixel by pixel, one has colors, which a PDF can't have (spec 070 DEC-9), and seven don't keep to T.88. A program of the ITU's own comes with them ("JBIG2_SampleSoftware-A20180829"), whose source was read on Dec 31 2026: it does what six of these seven need.

| Page | What it has | What T.88 says |
|---|---|---|
| `codeStreamTest1_TT1/1` | It is the first page of the example in annex H but for the bytes 155 and 156, which are `11 00`. By these the first two symbols have words of one bit each, and the third one has no word | H.1 has `01 10` there, by which the words have 2, 2 and 1 bits |
| `codeStreamTest1_TT2/1` | Its symbols are coded by T.6 each for itself, and the size in front of them, 1, is not that of these data | 6.5.9: one picture of all symbols of a height, side by side, whose size in bytes stands in front |
| the same, `_TT3/1`, `_TT4/1`, `_TT5/1`, `_TT7/1` and `codeStreamTest2_TT6/1` | Behind the symbols of a dictionary the runs that say which ones are handed on are 0 and 0, though it has two or three symbols | 6.5.10, step 5: the runs go on until all symbols are in one |
| the same six | The region of text names no dictionary | 7.4.3.2, table 34: its symbols are those of the dictionaries that it names |
| `codeStreamTest1_TT5/1` | A symbol is refined with the pixels of the row above it twice in each context, and with none of the row below | 6.3.5.3, Figure 12: three of the thirteen pixels are in the row below |
| the same | A dictionary whose symbols are made of others has no value that ends its height class, and names no dictionary that has these others | 6.5.5, step 4 c, Figure 25: the class ends with the value that is no number; 7.4.2.2, table 31 |
| `codeStreamTest2_TT6/1` | Its strips have four rows, and no symbol says in which of them it is, since the symbols can be refined | 6.4.9: every symbol says that when a strip has more than one row |

**How sure this is.** On the same day the library was changed for a moment to do each of these things as the ITU's program does, and the pages of the last six rows came out pixel by pixel then. For the first row the two bytes were changed to those of annex H, and all three pages of that file came out.

PDFium's decoder, which Chromium and Firefox have, gives no picture for the pages of `_TT2` to `_TT7` either, and not the right one for the first page of `_TT1`.

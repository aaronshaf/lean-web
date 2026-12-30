# Files of others that break a rule of the standard

`pdf/files` reads the PDF files among this repository's inputs that show something of their own, 17 of them. All but two are read without a fault, and all of their objects and streams are what `pdf-text` finds, a reader that has no code in common with the library. This page says what the other two have. The bytes were looked at on Dec 30 2026. What viewers do with such a file is a matter of their own (spec 070 FR4) and not here yet.

| File | What it has | What ISO 32000-2 says |
|---|---|---|
| `wtls/wtls.pdf` | a space between the version in its first line and the end of that line: `%PDF-1.2 ` | 7.5.2: the end of the line stands right behind the version |
| `sm4/sm4.pdf` | three entries of its cross-reference table, for the objects 9, 11 and 19, are in use and say that the object is at the place 0, where the header is. Nothing refers to them | 7.5.4: an entry in use has the place of its object |

The second one was written by "Mac OS X 10.13.3 Quartz PDFContext", which leaves out an object that it had a number for. All other objects of it are read.

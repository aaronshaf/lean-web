# Plan: codecs and containers

Lane: media, which also has spec 027 when this is complete. The texts first: each form that a text is written in gets a reader for the whole of it, the Lean is generated, and only what a text says in plain words is read sentence by sentence.

## Order of work

The numbers are those of `cargo xtask coverage Codecs` on Dec 30 2026. AV1 and VP9 are the texts with a reader of their own so far; those that count by their sections, or as one unit when they are PDFs, will have many more.

| | Piece | Requirements | What is there to read |
|---|---|---|---|
| 1 | **AV1's notation**: syntax tables, pseudo-code, tables of numbers, constants, into trees that print back | FR21 | 123 tables of syntax with 187 functions, those in pseudo-code among them, 215 tables of numbers, 438 constants: read |
| 2 | **The evaluator** of the trees, and what a run of it is | FR21, FR16 | done: `Codecs.Notation.Link` resolves the names of a program and `Code` runs it |
| 3 | **AV1's processes**: the sentences of its chapters 5 to 8 and of Annex B into the same trees | FR6 | 1,684 paragraphs are read, 149 are said by hand, 122 say nothing that is done, and 7 ask something of streams |
| 4 | **AV1 measured**: dav1d's test data with libaom's vectors, and Argon's streams | FR6, FR19 | done: `codecs/av1` |
| 5 | **VP8** by the program of its RFC | FR8, FR19 | done: the 118 functions of RFC 6386 §20 as Lean, by `codecs-c`; `codecs/vp8` |
| 6 | **AV1 to its end**, before anything new: what its elements mean (`marks.txt`) and what streams keep to (`checks.txt`), tiles at a large scale (§7.3), its levels (Annex A), the model of a decoder (Annex E), and the theorems about its symbols and transforms | FR6, FR20 | written; what waits for its second reader is in `cargo xtask coverage Codecs`. The theorems are to come |
| 7 | **VP8 to its end**: the narrative of RFC 6386 beside its program | FR8, FR20 | written: its C as Lean, held against the program, and a mark for each of 999 sentences, tables and formulas. The theorem is to come |
| 8 | **A faster way to run the trees** (spec 068 DEC-5): Lean functions made of them, by the back end that VP8's program has. Earlier, when the evaluator gets in the way of 6 | FR19, FR21 | nothing |
| 9 | **VP9**, and to its end, before the next one | FR7 | written, through AV1's reader: 83 tables of syntax, 126 pieces of code and 82 tables of numbers; 587 of its paragraphs are read and 108 are said by hand. What waits for its second reader is in `cargo xtask coverage Codecs`. libvpx's 314 test vectors are to come |
| 10 | **H.264 and H.265**, one after the other: a reader of the tables of each PDF, and no new evaluator | FR9 | two PDFs |
| 11 | **Boxes** from the description language of ISO/IEC 14496-1, for MP4 here and for HEIF and AVIF in `Images` | FR1 | ISO/IEC 14496-12, 14496-14, 14496-15, 23001-7, AV1 in ISOBMFF |
| 12 | **Matroska, Ogg, WAV, transport streams**, and the byte streams of Media Source Extensions | FR2 to FR5 | RFC 9559, RFC 8794: 465 units |
| 13 | **Audio**: FLAC, Opus, Vorbis, AAC, MP3, PCM | FR10 to FR13 | RFC 9639, 6716, 8251, 7845; Vorbis; ISO/IEC 14496-3 |
| 14 | **Color, encoders, profiles** | FR14, FR15, FR17 | H.273, and the browsers |

A codec is handed over as soon as its official vectors are right. More streams, rare cases, speed and long runs come in later commits, and `Not-run:` names them (vjeux, Dec 30 2026).

Then spec 027.

## Decisions

- **Trees, and one evaluator** (spec 068 DEC-4). A generated module holds data. `Codecs.Notation.Link` looks up the names of a program once and gives code whose variables are places, which `Codecs.Notation.Code` runs, since a decoder goes through the same tree millions of times.
- **Names mean what the texts say they mean.** In AV1, VP9, H.264 and H.265 a variable that begins with a capital letter and every syntax element stay for what comes later, and the others are of their process alone. The generator writes that down for each function, and the evaluator refuses a function that uses a name that is neither.
- **Nothing decides that was not written.** Every variable and every place of an array starts as "nothing written", and a run ends with the place where such a thing is asked, or already where it is stored when the run is strict. It finds slips in our reading of the words, and in the texts.
- **Words are read by their wording, or said by hand by their place.** The grammar of the wordings (`words/`) has no sentence of AV1, only the turns that its sentences are made of; what it cannot read is said in the notation in `readings.txt`, by section and paragraph. A phrase that is more than common English is named there by its place, and the reader takes its words from the pinned text.
- **No words of AV1, VP9, Vorbis, the ITU's and ISO's texts are here.** They are cited by section and piece, and what is generated has their numbers and variables alone.
- **A program in C is read as one** (spec 068 DEC-7). `codecs-c` has a preprocessor, a parser of the C that the RFCs use, their types, and a writer of Lean. What it does not read stops it, and so does what C leaves open and Lean would decide. `given/own.c` has every construct whose meaning is easily read otherwise, and `Codecs.C.MachineTest` compares what is made of it with what gcc makes of it.

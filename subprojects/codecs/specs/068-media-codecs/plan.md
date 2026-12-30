# Plan: codecs and containers

Lane: media, which also has spec 027 when this is complete. The texts first: each form that a text is written in gets a reader for the whole of it, the Lean is generated, and only what a text says in plain words is read sentence by sentence.

## Order of work

The numbers are those of `cargo xtask coverage Codecs` on Dec 30 2026. AV1 is the only text with a reader of its own; those that count by their sections, or as one unit when they are PDFs, will have many more.

| | Piece | Requirements | What is there to read |
|---|---|---|---|
| 1 | **AV1's notation**: syntax tables, pseudo-code, tables of numbers, constants, into trees that print back | FR21 | 123 tables of syntax with 187 functions, those in pseudo-code among them, 215 tables of numbers, 438 constants: read |
| 2 | **The evaluator** of the trees, and what a run of it is | FR21, FR16 | done: `Codecs.Notation.Link` resolves the names of a program and `Code` runs it |
| 3 | **AV1's processes**: the sentences of its chapters 5 to 8 and of Annex B into the same trees | FR6 | 1,684 paragraphs are read, 149 are said by hand, 122 say nothing that is done, and 7 ask something of streams; what is left of these chapters says what the syntax elements mean and what streams keep to |
| 4 | **AV1 measured**: dav1d's test data with libaom's vectors, and Argon's streams | FR6, FR19 | done: `codecs/av1` |
| 4a | **The rest of AV1's words**: the meaning of its elements, what streams keep to, its levels (Annex A), its model of a decoder (Annex E) and tiles at a large scale (§7.3); the theorems about its symbols and transforms | FR6, FR20 | 1,426 units wait, by `cargo xtask coverage` |
| 5 | **VP8**: key frames, then the rest | FR8 | RFC 6386: 98 units, 50 with code in C, and the program of §20, which counts where the text says something else (§1): a reader for the whole of it, which makes Lean functions |
| 5a | **A faster way to run the trees** (spec 068 DEC-5): Lean functions made of them, by the back end that VP8's program has | FR19, FR21 | nothing |
| 6 | **VP9, H.264, H.265**: a reader of the tables of each PDF, and no new evaluator | FR7, FR9 | three PDFs |
| 7 | **Boxes** from the description language of ISO/IEC 14496-1, for MP4 here and for HEIF and AVIF in `Images` | FR1 | ISO/IEC 14496-12, 14496-14, 14496-15, 23001-7, AV1 in ISOBMFF |
| 8 | **Matroska, Ogg, WAV, transport streams**, and the byte streams of Media Source Extensions | FR2 to FR5 | RFC 9559, RFC 8794: 465 units |
| 9 | **Audio**: FLAC, Opus, Vorbis, AAC, MP3, PCM | FR10 to FR13 | RFC 9639, 6716, 8251, 7845; Vorbis; ISO/IEC 14496-3 |
| 10 | **Color, encoders, profiles** | FR14, FR15, FR17 | H.273, and the browsers |

Then spec 027.

## Decisions

- **Trees, and one evaluator** (spec 068 DEC-4). A generated module holds data. `Codecs.Notation.Link` looks up the names of a program once and gives code whose variables are places, which `Codecs.Notation.Code` runs, since a decoder goes through the same tree millions of times.
- **Names mean what the texts say they mean.** In AV1, VP9, H.264 and H.265 a variable that begins with a capital letter and every syntax element stay for what comes later, and the others are of their process alone. The generator writes that down for each function, and the evaluator refuses a function that uses a name that is neither.
- **Nothing decides that was not written.** Every variable and every place of an array starts as "nothing written", and a run ends with the place where such a thing is asked, or already where it is stored when the run is strict. It finds slips in our reading of the words, and in the texts.
- **Words are read by their wording, or said by hand by their place.** The grammar of the wordings (`words/`) has no sentence of AV1, only the turns that its sentences are made of; what it cannot read is said in the notation in `readings.txt`, by section and paragraph. A phrase that is more than common English is named there by its place, and the reader takes its words from the pinned text.
- **No words of AV1, VP9, Vorbis, the ITU's and ISO's texts are here.** They are cited by section and piece, and what is generated is made at build time.

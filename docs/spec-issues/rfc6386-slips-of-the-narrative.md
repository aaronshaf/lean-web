# Slips in what RFC 6386 says before its program

**Clause**: RFC 6386, November 2011, §6, §9.1, §9.3, §9.9, §10, §12.2, §12.3, §13.3, §13.4, §15.1, §15.2, §16.1, §16.3, §16.4, §17.1, §17.2, §18.1, §19.1, §19.2, §19.3.

**What the text says.** Its §20 is a program: “The bitstream is defined by the reference source code and not this narrative.” (§1) The sections before it show most of the same algorithms in C and in words, and “the calculation effected by any of the algorithms described here is identical to that effected by the corresponding portion of the reference decoder” (§6).

**The problem.** In these places it is not, or the C is none that a compiler takes.

In the C:

| Section | As it is printed | Read as |
|---|---|---|
| §6 | `typedef unsigned int16 uint16;`, `typedef unsigned int32 uint32;` | `unsigned short`, `unsigned int` |
| §10, §16.3, §16.4 | an array or a type without its `;`, or with one too many | one `;` |
| §12.3 | `svg2p(E + 1)` | `avg2p(E + 1)` (erratum 7950, reported) |
| §15.2 | a `)` too many in `simple_segment` | without it |
| §16.3 | a comment behind `//` that goes on in the next line; `return p;` | one comment; `return mv_ref_p;` |
| §16.4 | `mvnum_partition`; `LEFT4X4`, `ABOVE4X4`, `ZERO4X4`, `NEW4X4` | `mv_num_partitions`; the names of the enumeration above it, `LEFT4x4` and so on |
| §17.1 | `read_bool(r, p [MVPsign])` | `read_bool(d, …)` |
| §17.2 | `mv_update_probs` | `vp8_mv_update_probs` |

In the pseudo-code of §13.3, which stays text because it has words in it: `plane` is 0 for Y2 and 1 for the luma beside it, where the list above it has 1 and 0; and `prevCoeffWasZero` becomes true behind every coefficient, where §13.2 skips a branch only behind a 0. Its `currentBlockHasCoeffs` asks for a coefficient that is not 0, as the words of §13.3 do; the program asks whether anything but the end of the block was read, `t = (c != !type)`, so that a block of nothing but `DCT_0` counts as one that has some.

In the words, tables and formulas:

| Section | What it says | What the program does |
|---|---|---|
| §9.1, the table of versions | version 3 has no reconstruction filter | luma is filtered with two taps, and vectors of chroma lose their fraction (§20.14; §18.1 says the second) |
| §9.1 | `ew = 16 - (width & 15)` columns are too many | none are where the width can be divided by 16 |
| §9.3, item 4a | 0 is the absolute mode, and 1 the delta mode | the other way round, as §19.2 has it (erratum 7519, reported) |
| §9.9, §19.2 | whether a probability of a coefficient changes is an `L(1)` | it is a bool with a probability of its own, from the table of §13.4 (erratum 7904, reported) |
| §19.2 | whether a probability of a vector changes is an `L(1)` | the same, with the table of §17.2 |
| §12.2 | `i, j=0, 1, 2, 3` for a block of chroma | they go up to 7, as in the code below |
| §13.4, §16.1, §17.2 | new probabilities hold until the next key frame or the next update | only for this frame where `refresh_entropy_probs` is 0, as §19.2 says |
| §15.1 | step 4 goes over the vertical edges inside of a macroblock | that is step 2, as the list above it has it |
| §18.1 | the vector of a `NEWMV` macroblock is brought into the frame once more after it was read | it stays as it is |
| §19.1 | `key_frame = tmp & 0x1` | the bit is 0 for a key frame, as §9.1 has it (erratum 5534, reported) |
| §19.3 | the extra bits of a coefficient are an `L(n)` | each is a bool with a probability of its own, from the tables of §13.2 |
| §19.1 | the start code has the value 0x9d012a | the bytes come in this order, and a number of three bytes as `f(24)` reads it is 0x2a019d (erratum 7370, reported) |

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the C as the first table says, and it becomes Lean functions like the program (`Codecs.C.Narrative`). `Codecs.C.NarrativeTest.what_is_shown_twice_is_the_same` gives both sides the same bytes, 60 times for each of 31 comparisons, and they give the same numbers. The words are not changed: their marks name the function of the program that does it, and this page.

**What others do.** libvpx 1.17.0 has the program's side in the places that were looked up in its source: the vector of a `NEWMV` macroblock is kept as it was read, and only where nothing of the frame is seen any more a nearer one with the same samples is taken (`clamp_mv_to_umv_border` in `vp8/common/reconinter.c`); and a block that was read to its last coefficient counts as one that has some, whatever they are (`GetCoeffs` in `vp8/decoder/detokenize.c`). It decodes its 61 test vectors like the program.

**Known elsewhere.** The RFC Editor has five of these as reported errata, none of them verified yet: 5534, 7370, 7519, 7904 and 7950. The others are in none of its errata of RFC 6386 as they are pinned here. They are kept for the batch that goes out when the port is complete (spec 002 DEC-5).

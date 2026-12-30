# Marks that do not match in AV1's pseudo-code

**Clause**: the AV1 Bitstream & Decoding Process Specification, last modified on 2023-06-12: §5.11.15, §5.11.45, §8.3.2, §9.3, §E.4.1, §E.6.5.

**What the text says.** Of its 514 syntax tables and blocks of code, six cannot be read as they are written, by the text's own rules (§4.8):

| Section, and which piece of it | What is there | What is read |
|---|---|---|
| §5.11.15, the only one | one closing brace more than there are open ones: the loop over `tx_depth` has a body of one line and no brace of its own, and a brace stands behind that line all the same | without the last one |
| §5.11.45, the only one | the function's own closing brace is missing | with it at the end |
| §8.3.2, the fourth | in the second assignment to `psum`, a closing parenthesis that nothing opened | without it |
| §9.3, the table `Split_Tx_Size` | no comma behind the 13th of its 19 values, where the line ends | with it |
| §E.4.1, the first | a comma behind the formula, which belongs to the sentence around it | nothing is made of it |
| §E.6.5, the only one | the same | nothing is made of it |

**What can be meant.** Nothing else, though a mark in another place can give a piece that is read as well. Every place was tried where one mark more or one less would do: 14 others give another tree for §5.11.15, eight for §5.11.45, two for §8.3.2 and none for §9.3.

- Twelve of them are the same function: they put a block or parentheses around some of its steps, or have an empty block.
- The other twelve leave steps behind the end of the function, or behind a `return`, or take a block for a value. Streams tell these apart.

**What shows it.** libdav1d 1.5.4 and libaom 3.15.3, as ffmpeg 7.1.5 has them, were run on Dec 30 2026 on dav1d's test data. The sums are MD5 of all samples.

| Stream | Both decoders, and the pieces as they are read here | With another reading |
|---|---|---|
| `8-bit/size/av1-1-b8-01-size-18x18.ivf` | cf2231c8bdbf11519b1f93772ad663eb | As they are printed, none of the four pieces can be run, and this stream needs each of them. With six of the other readings of §5.11.45 no frame is decoded. The seventh one gives c42515afda391109a083ab20510a548b |
| `8-bit/issues/321_tennis.ivf` | 11d9271858495c083dcad40f31808766 | With each of the five other readings of §5.11.15 no frame is decoded |

**What the transcription does.** `corrections.txt` of `subprojects/codecs/crates/codecs-notation` has the marks of the first four by their numbers. These pieces print back with the mistakes in them, as the text has them. The two of Annex E are not corrected: they are about when a frame has to be there, by which streams are checked, and no decoder computes them, so nothing that is live says how they are read (spec 002 FR1). They are left out as they are printed, and counted so.

**Known elsewhere.** The one in §5.11.15 is reported, in the issues [#354](https://github.com/AOMediaCodec/av1-spec/issues/354) and [#331](https://github.com/AOMediaCodec/av1-spec/issues/331) of AOMediaCodec/av1-spec, both open. The others are not, as far as we found: we searched all issues and pull requests there on Dec 30 2026.

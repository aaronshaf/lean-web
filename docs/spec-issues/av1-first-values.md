# What AV1 asks before anything has set it

**Clause**: the AV1 Bitstream & Decoding Process Specification, last modified on 2023-06-12: §5.3.1, §5.9.2, §7.9.1.

**What the text says.** A decoder that has just begun has nothing in its variables, and the text gives them no first values. Four are asked before anything sets them, in streams that conform:

| Variable | Where it is asked | In which stream | What comes of it |
|---|---|---|---|
| `OperatingPointIdc` | §5.3.1, for each OBU | one that has metadata of a layer before its first sequence header, which §7.5 allows | whether the OBU is of a layer that is left out |
| `RefFrameId` | §5.9.2, for the first frame | one that numbers its frames | which references are marked as not valid: at the first frame, all are |
| `RefOrderHint` | §5.9.2 | one that begins with a key frame that is not shown, before a frame that says the order of its references | the same |
| `OrderHints` | §7.9.1 | an inter frame that takes motion vectors from its references, when only intra frames are before it | whether the vectors of such a reference are projected: §7.9.2 does nothing for an intra frame |

**What the transcription does.** `readings.txt` of `subprojects/codecs/crates/codecs-notation` gives the four the value 0 at the start. A variable that nothing has set is no number here, and a run ends by name where one decides what is done (spec 068 FR21): that is how the last three were found.

**What decides it.** All of this ran on Dec 30 2026.

- **`OperatingPointIdc`** has no other value with a meaning: nothing has been chosen yet. libdav1d 1.5.4 has the same: in a stream with two layers in time, of which one is decoded, it gives the light level that stands before the sequence header for the other layer, and drops the same metadata behind the header. The stream is a temporal delimiter, `12 00`; the metadata, `2e 20 06 01 03 e8 01 90 80`; the header, `0a 09 00 01 01 01 17 ee 0d 80 40`; and a picture of 8 by 8 samples, `32 12 10 f2 00 10 00 00 16 7f c0 10 a6 1d 01 61 d4 89 06 80`. No frame depends on it: libaom 3.15.3 and our decoder give the same picture for both.
- **The other three** decide nothing that is seen: whether a reference is valid, which only a check of streams asks, or whether something is done that does nothing. Of 884 streams of dav1d's test data and of Argon's, 350 ask for the first one, 140 for the second one and 84 for the third one. With 1 and with 5 in the place of 0, each of these decodes to the same samples. The suite `codecs/av1` repeats it for two streams (`first/…`).

**Beside it.** `SeenFrameHeader` (§5.9.1) is set to 0 by each temporal delimiter. MP4 and WebM take the delimiters out, so `Codecs.Av1.decode` does what one does wherever it gets a temporal unit.

**Known elsewhere.** The first one is reported and open: issue [#332](https://github.com/AOMediaCodec/av1-spec/issues/332) of AOMediaCodec/av1-spec. The others are not, as far as we found: we searched all issues and pull requests there on Dec 30 2026.

# The version of a frame that is not the first of its size

**Clause**: RFC 6386, November 2011, §20.14, beside §9.1.

**What the text says.** Each frame has a version in its tag: “The version number setting enables or disables certain features in the bitstream” (§9.1), and one of them is the filter that makes samples between samples: a bicubic one in version 0, and a bilinear one in 1 and 2. The RFC's program defines the format (§1). It chooses the filter in `vp8_dixie_predict_init`, inside of

```
if (ctx->frame_hdr.frame_size_updated)
```

**The problem.** A frame of the same size as the one before keeps the filter of the first frame of that size, whatever its own version says. The rule of version 3, whole samples for chroma, is applied to each frame by its own version, in the same file.

**A stream.** A key frame of 16×16 samples with version 0, and one of version 2 that is made from it; their bools are random ones, coded with §7.3's encoder:

```js
[ "5002009d012a10001000156c7329202ffb03c00000000000000000000b570000",
  "f502001840c2e4caddc16010788c88f62400000000000000000000" ]
```

The MD5 of the samples of the second frame is `9dad8d3c11b473f66ab97b966b1448dd`; as the program is printed it is `c8c128ad23379e86815df212c5859aea`.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give the same samples as the program with the correction. They do for 1,372 more streams of random bools, too: all of the 3,499 made for this in which the correction changes something. 501 others are not counted, in which one of the two libraries has a rule of its own (docs/disagreements.md). libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: the filter is chosen for each frame. `tests/profiles/rfc6386/version-of-a-frame.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

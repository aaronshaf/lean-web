# Quantizers of segments in a frame without segments

**Clause**: RFC 6386, November 2011, §20.16, beside §9.3 and §9.6.

**What the text says.** “A segmentation_enabled flag that enables the feature for this frame if set to 1, and disables it if set to 0.” (§9.3) Where it is off, “the frame-level dequantization factors” are used (§14.1). The RFC's program defines the format (§1). It makes the factors of the frame in the place of the first segment when there are no segments, and it takes those of the segment that a macroblock had last:

```
dqf = ctx->dequant_factors  + mbi->base.segment_id;
```

**The problem.** The number of a macroblock's segment stays when segments are turned off. One with another number than 0 takes the factors of a segment that this frame does not have, which are left from a frame before.

**A stream.** Two frames of 16×16 samples; their bools are random ones, coded with §7.3's encoder:

```js
[ "9003009d012a100010003a7942cbc9690ba55176c439a410153ca2cbcc0000000000000000002200460000",
  "11030017a634e10d9aa404a9642d63cc6a760000000000000000000c000000000440000000000000000000" ]
```

The first frame has segments, and the second has none. The MD5 of the samples of the second one is `d0f14e5b0faedb8d4f75c10eeaada478`; as the program is printed it is `7a68105f8cf94e2ff25a5cf0cbbb9992`.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give the same samples as the program with the correction. They do for 566 more streams of random bools, too: all of the 3,499 made for this in which the correction changes something. 501 others are not counted, in which one of the two libraries has a rule of its own (docs/disagreements.md). libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: the factors are those of the first place when segments are off. `tests/profiles/rfc6386/segments-that-are-off.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

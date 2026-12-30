# Macroblocks that are skipped because the frame before skipped them

**Clause**: RFC 6386, November 2011, §20.11, beside §9.11 and §11.1.

**What the text says.** A flag in the header of a frame says whether its macroblocks have a flag of their own, by which one without coefficients is skipped. Of a frame without it, §11.1 says:

> If mb_no_skip_coeff is set to 0, then this value defaults to 0.

The RFC's program defines the format: “The bitstream is defined by the reference source code and not this narrative.” (§1) It reads the flag, and has nothing for the other case:

```
if (ctx->entropy_hdr.coeff_skip_enabled)
    this->base.skip_coeff = bool_get(bool,
    ctx->entropy_hdr.coeff_skip_prob);
```

**The problem.** The records of the macroblocks stay from frame to frame, so `skip_coeff` is what it was in the last frame that had the flag. A macroblock that was skipped there is skipped again, and its coefficients are not read. All that follow it in the same partition are read from the wrong place then.

**A stream.** Two frames of 16×16 samples; their bools are random ones, coded with §7.3's encoder:

```js
[ "9002009d012a100010001110eb9f06aa44e01b75ab00000000000000000000",
  "f10200906fbef9bb3cc5ace18b44bf5580000000000000000000059244" ]
```

The macroblock of the first frame is skipped. The second frame has no flag, and coefficients. The MD5 of its samples is `67b4cd52a26cc7cd78f7b219d45c05d2`; as the program is printed it is `b2429058859f4110df306d1f799304d3`, which is that of the first frame.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give the same samples as the program with the correction. They do for 1,579 more streams of random bools, too: all of the 3,499 made for this in which the correction changes something. 501 others are not counted, in which one of the two libraries has a rule of its own (docs/disagreements.md). libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: a macroblock has 0 there when the frame has no flag. `tests/profiles/rfc6386/skip-of-the-frame-before.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

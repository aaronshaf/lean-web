# A key frame that says that nothing needs clamping

**Clause**: RFC 6386, November 2011, §20.4, beside §9.2.

**What the text says.** A key frame begins with two bits: the color space, where 1 is “Reserved for future use”, and the clamping type, where 1 means: “Reconstructed pixel values are guaranteed to be between 0 and 255; no clamping is necessary.” (§9.2) The RFC's program defines the format (§1). It takes neither:

```
/* Skip the colorspace and clamping bits */
if (ctx->frame_hdr.is_keyframe)
    if (bool_get_uint(&bool, 2))
        vpx_internal_error(
            &ctx->error, VPX_CODEC_UNSUP_BITSTREAM,
            "Reserved bits not supported.");
```

**The problem.** Its comment says that the two bits are skipped, and it ends with an error when one of them is 1. A stream whose encoder knows that no sample needs clamping is one by §9.2, and no such stream can be decoded. Clamping changes nothing for it, so the bit asks nothing of a decoder.

**A stream.** One frame of 16×16 samples; its bools are random ones, coded with §7.3's encoder:

```js
[ "1602009d012a10001000e29d3f9baa00219c000000000000000000" ]
```

The MD5 of its samples is `57ab86b1b5b0a83702c6d093001e052e`. As it is printed, the program ends without a frame.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give this frame. They do for 1,377 more streams of random bools in which one of the two bits is 1. libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: the two bits are read, and nothing depends on them. What the first one says of the color space is for whoever shows the frame. `tests/profiles/rfc6386/clamping-type.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

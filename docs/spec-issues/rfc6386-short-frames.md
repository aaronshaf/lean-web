# Frames of less than ten bytes

**Clause**: RFC 6386, November 2011, §20.4, beside §9.1.

**What the text says.** A frame begins with a “3-byte frame tag”, and only “For key frames, the frame tag is followed by a further 7 bytes of uncompressed data” (§9.1). The RFC's program defines the format (§1). `vp8_parse_frame_header` begins with:

```
if (sz < 10)
    return VPX_CODEC_CORRUPT_FRAME;
```

**The problem.** A frame that is made from others can be shorter: where nothing changes, a few bytes say so. The program refuses each one below ten bytes. It asks a line later for what each kind of frame needs: `sz <= hdr->part0_sz + (hdr->is_keyframe ? 10 : 3)`.

**A stream.** The key frame of [rfc6386-version-of-a-frame](rfc6386-version-of-a-frame.md), and a frame of 8 bytes that is made from it:

```js
[ "5002009d012a10001000156c7329202ffb03c00000000000000000000b570000",
  "950000513b14a0d8" ]
```

The MD5 of the samples of the second frame is `02b5d5d5ba2a5de00017b31c40c527bc`. As it is printed, the program refuses the frame.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give it. libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: ten bytes are asked of key frames alone, and three of the others. `tests/profiles/rfc6386/short-frames.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

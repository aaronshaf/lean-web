# Deltas of the loop filter that a frame does not name

**Clause**: RFC 6386, November 2011, §20.4, beside §9.4.

**What the text says.** The deltas of the loop filter stay from frame to frame, and a frame can change some of them: “For every value within the two groups, there is a one-bit L(1) to indicate if the particular value is updated.” (§9.4) The RFC's program defines the format (§1), and has:

```
for (i = 0; i < BLOCK_CONTEXTS; i++)
    hdr->ref_delta[i] = bool_maybe_get_int(bool, 6);
```

`bool_maybe_get_int` gives 0 when the bit is 0.

**The problem.** A delta that a frame does not update is 0 from then on, as soon as the frame updates any other.

**A stream.** Two frames of 16×16 samples; their bools are random ones, coded with §7.3's encoder:

```js
[ "9003009d012a100010002c6fd0a54dd5613f787dec06714d30005b42780000000000000000009ff46bb727f00200",
  "b103007e99625b035da68b32c0001f24547b21de8726ab40000000000000000000" ]
```

The first frame sets deltas, and the second updates some. The MD5 of the samples of the second one is `5a091d0c87c1fcf8783d9ab244241e4d`; as the program is printed it is `9c627b5707a7d757712abe51b8ae4284`.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give the same samples as the program with the correction. They do for 229 more streams of random bools, too: all of the 3,499 made for this in which the correction changes something. 501 others are not counted, in which one of the two libraries has a rule of its own (docs/disagreements.md). libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: a delta without its bit stays as it is. `tests/profiles/rfc6386/loop-filter-deltas.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

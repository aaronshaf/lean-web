# A frame with more partitions than the first one

**Clause**: RFC 6386, November 2011, §20.16, beside §9.5.

**What the text says.** Each frame says in how many partitions its coefficients are, 1, 2, 4 or 8 (§9.5). The RFC's program defines the format (§1). Its `vp8_dixie_tokens_init` makes room for the coefficients of a row, for each partition, when the size of the frames changes:

```
for (i = 0; i < partitions; i++)
```

**The problem.** `partitions` is what the frame has that changed the size. When a later one has more, the program writes at the address 0, and an operating system ends it.

**A stream.** Two frames of 16×32 samples; their bools are random ones, coded with §7.3's encoder:

```js
[ "3202009d012a1000200009445857880002a25000000000000000000000",
  "1303006a26433206805494002829a249bfc00000000000000000000c000000000000000000000000000000" ]
```

The first frame has one partition, and the second two. The MD5 of the samples is `85d3707ee53ab6840250422be7b90a77` for both frames, since the second one changes nothing. As it is printed, the program ends without a frame.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both give the same samples as the program with the correction. They do for 1,079 more streams of random bools, too: all of the 3,499 made for this in which the correction changes something. 501 others are not counted, in which one of the two libraries has a rule of its own (docs/disagreements.md). libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: there is room for eight partitions, which is the most. `tests/profiles/rfc6386/more-partitions.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

# Quantizers that go back to the plain ones in VP8

**Clause**: RFC 6386, November 2011, §20.4, beside §9.6.

**What the text says.** The RFC's program defines the format: “The bitstream is defined by the reference source code and not this narrative.” (§1) Its function `dequant_init` makes the factors of a segment new under a condition:

```
if (dqf->quant_idx != q || quant_hdr->delta_update)
```

`delta_update` is set where the index of the frame is another one than before, or one of its five deltas is not 0. §9.6 says of each delta that it is 0 without its flag:

```
ydc_delta  = F? delta(): 0;  /* Y dc delta specified if
                                flag is true */
```

**The problem.** A frame has an index and a delta. The next one has the same index and no delta. Then nothing says that the factors change, and the program keeps those with the delta of the frame before.

**A stream.** Two frames of 16×16 samples, of one macroblock each. libvpx made them, and the first one was given a delta of 8 for the DC of chroma by coding its header again with §7.3's encoder:

```js
[ "f002009d012a100010000247088585888584880c8c1013ad501fc01fc0106a68c0feed903ffec663f68cff24affd957c2647fec900",
  "b10100091064001800303ff40c00c200fed4997d1bcefe03bfcb67ff20aa50552831bb00" ]
```

Every sample of U is 150 in the second frame, and every one of V is 90, which is what libvpx was given to encode. As the program is printed they are 157 and 78, for the difference to the first frame is multiplied by the factor that this one had.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, give 150 and 90. The same holds for more streams that were made in the same way from the first four frames of each of libvpx's test vectors, with each of the five deltas: for 169 of them the RFC's program, compiled with gcc 14, gives other samples as it is printed than with the correction, and both libraries give those with the correction each time. The test vectors themselves come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` takes the condition out, as erratum 8717 has it: the factors are made new for each frame. `Codecs.Vp8.DecodeTest.deltas_go_back` has the stream.

**Known elsewhere.** Erratum 8717 of the RFC Editor is about this place, and is reported.

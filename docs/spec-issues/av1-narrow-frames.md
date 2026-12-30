# Superresolution of narrow frames in AV1

**Clause**: the AV1 Bitstream & Decoding Process Specification, last modified on 2023-06-12: §5.9.8, §7.16, §A.3.

**What the text says.** A frame with superresolution is coded with a smaller width, which §5.9.8 calculates from the width that is shown, and is scaled up again in the end. The calculation has no lower limit: a frame that is shown with 16 samples and a denominator of 11 is coded with 12. No level allows it, for §A.3 wants at least 16; but a decoder that does not check the level decodes on.

**What decoders do.** libaom and dav1d leave such a frame at least 16 samples wide, or as wide as it is shown when that is less (`calculate_scaled_size_helper` in libaom's `resize.c`, which names the annex as its reason, and `read_frame_size` in dav1d's `obu.c`). Where nothing is left to scale up, they do not scale: the filter of §7.16 would move every sample by one, and the text asks of streams that the width grows there.

**A stream.** `8-bit/issues/322_tennis.ivf` of dav1d's test data: one frame of 16×16, in 39 bytes. By the text it decodes too, to another picture. libdav1d and libaom, as ffmpeg has them, both give the one with the sum that is in the test data.

**What the transcription does.** `Codecs.Av1.Rules` has the width: `leastWidth := 0` is the text, and `Rules.libraries` has 16. The suite `codecs/av1` takes the libraries' rules, for the sums that it compares with are theirs.

**Known elsewhere.** Not reported, as far as we found: we searched all issues and pull requests of AOMediaCodec/av1-spec on Dec 30 2026. Issue [#314](https://github.com/AOMediaCodec/av1-spec/issues/314) there is about the same sentences of §A.3, and says that libaom writes frames that are narrower.

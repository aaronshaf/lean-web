# The levels of a VP9 frame whose loop filter has no deltas

**Clause**: the VP9 Bitstream & Decoding Process Specification, version 0.7 of 22 February 2017: §8.8.1, paragraphs 10 and 11, beside §6.2.8 and §7.2.8.

**What the text says.** A frame can change the strength of its loop filter by deltas, for the reference that a block is made from and for its mode. `loop_filter_delta_enabled` says whether it has them, and only if it has, `loop_filter_delta_update` says whether some of them are new. §8.8.1 makes a table of levels at the beginning of each frame: when no delta is new, every level is the same, and then, when there are deltas, each level gets its own.

**The problem.** The first of the two conditions asks for `loop_filter_delta_update`. A frame without deltas doesn't read that element, and nothing says what it is then, so it still has the value of a frame before. When that one updated its deltas, neither condition holds, and the frame keeps the table of levels of a frame before it, whatever its own strength is.

**What can be meant.** The first condition is the opposite of the second: when there are no deltas, every level is the same. §7.2.8 says that without deltas the level does not depend on the reference and the mode. libvpx has it so (`vp9_loop_filter_frame_init` in `vp9/common/vp9_loopfilter.c`). When there are deltas, both readings give every edge the same level.

**What shows it.** A stream of two frames of 32×32 samples, `tests/profiles/vp9-bitstream/levels-without-deltas.case`. libvpx's encoder wrote it, and one bit of the second frame's header was changed by hand, so that it says that it has no deltas; the bit behind it, which such a header doesn't have, was taken out. **No encoder wrote the stream as it is now,** and libvpx's own always has deltas, as a comment in that function says. We ran libvpx 1.17.0 and FFmpeg 7.1.5's own decoder on it on Dec 30 2026. For the second frame both give samples with the MD5 232568a22bf6d7a25f0105c76f24854d, and so does our decoder. As the text is written it is 612b8483711d9b5c5c8b482e79e85e7b: 26 of 1,024 luma samples and 12 of 512 chroma samples are others.

**What the transcription does.** `subprojects/codecs/crates/codecs-notation/src/vp9/readings.txt` asks for `loop_filter_delta_enabled` in paragraph 10. The suite `codecs/vp9` has the stream.

**Known elsewhere.** Not searched yet. We didn't report it.

# VP9 asks how a block was divided after its parts have been read

**Clause**: the VP9 Bitstream & Decoding Process Specification, version 0.7 of 22 February 2017: §6.4.3.

**What the text says.** The function that reads a block reads first how it is divided, into the syntax element `partition`. When it has four parts, the function calls itself for each of them. Behind that it asks for `partition` again: only a block that was not divided further, or one of 8×8 samples, writes the size of its parts into the context for the blocks to its right and below it.

**The problem.** What is decoded goes by the values of syntax elements that were read before (§4.7), and each of the parts reads its own. So behind them `partition` is what the last part had. When that one was not divided, the block around it writes its context too, over those of its parts, and with the size of parts that are smaller than itself.

**What can be meant.** The value that the function itself has read. Its other variable, `subsize`, has a small letter and is the function's own, and says the same: the size of the parts is that of a division into four exactly when `partition` was that.

**What shows it.** One key frame of 128×128 samples that libvpx's encoder wrote, 226 bytes. libvpx 1.17.0 and FFmpeg 7.1.5's own decoder were run on it on Dec 30 2026. Both give samples with the MD5 9d332817bd105290927255707942a168, and so does our decoder. As the text is written, 12,748 of 16,384 luma samples are others. In another stream, of four frames of 96×80 samples, the first 3,221 of its 41,229 bools have the probability that libvpx gives them, and the next one has not. In libvpx the division is a variable of the function (`decode_partition` in `vp9/decoder/vp9_decodeframe.c`).

**What the transcription does.** `subprojects/codecs/crates/codecs-notation/src/vp9/corrections.txt` asks for `subsize` instead, and leaves the rest as it is. `tests/profiles/vp9-bitstream/key-frame.case` is the stream, and the suite `codecs/vp9` decodes it.

**Known elsewhere.** Not searched yet. We didn't report it.

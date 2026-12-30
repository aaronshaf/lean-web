# Wrong names and signs in VP9's specification

**Clause**: the VP9 Bitstream & Decoding Process Specification, version 0.7 of 22 February 2017: §6.3.2, §6.4.7, §6.4.8, §7.4.16, §8.5.2.3, §8.8.4, and §9.3.2 in three places.

**What the text says.** Nine places have a name or a sign that cannot be meant. The paragraphs are counted in their section, from 1.

| Section, and where in it | What is there | What is read |
|---|---|---|
| §6.3.2, its syntax | three arrays of probabilities, one for each size of transform, which nothing else sets or reads | the array that §9.3.2 reads, by the size |
| §6.4.7, its syntax | the word before the second case has a capital letter, so it is a name | the keyword |
| §6.4.8, its syntax | the element has a capital letter, and the other branch sets the variable without it | without it |
| §7.4.16, its table | six tokens have a shorter name than in the tree of §9.3.1 | both names, for the same numbers |
| §8.5.2.3, paragraph 6 | the two outputs for the size of a step have the names that the process that uses them calls them by; the process itself gives its results two other names | the names that it uses itself |
| §8.8.4, paragraph 10 | the level of an edge is looked up by a variable that is about no edge: it has the segment of the block that was read last, or what the loop over all segments in §8.8.1 left in it | by the segment of the block at the edge, which paragraph 4 has just set, and which nothing else reads |
| §9.3.2, its second pseudo-code | a closing brace that nothing opened | without it |
| §9.3.2, paragraph 11 | which of two tables a partition is read with is the wrong way round: the fixed one, that of key frames, is for all other frames | for key frames and intra-only frames, by its name and as for the modes in the same section |
| §9.3.2, paragraph 34 | the probability of a class of motion vectors is a whole array | the one of the node that is being decoded, as for every other tree |

**What shows it.** One key frame of 128×128 samples that libvpx's encoder wrote, 226 bytes. libvpx 1.17.0 and FFmpeg 7.1.5's own decoder were run on it on Dec 30 2026. Both give samples with the MD5 9d332817bd105290927255707942a168, and so does our decoder. The table has our decoder with everything as it is, but for this one place, which it takes as the text has it.

| Section | As it is written |
|---|---|
| §6.3.2 | no frame: a probability is asked for that nothing has set |
| §6.4.7 | no program: the word is an expression that does nothing, and the function cannot be read |
| §6.4.8 | no program: the element with the capital letter has no tree, and nothing sets the variable that other functions ask for |
| §7.4.16 | no program: six tokens of the tree have no number |
| §8.5.2.3 | no program: two outputs of the process are never set |
| §8.8.4 | no frame: the loop over the segments has left the number behind the last one, and there is no level for it |
| §9.3.2, the brace | no program: the piece cannot be read, and the modes of key frames have no context |
| §9.3.2, paragraph 11 | 16,354 of 16,384 luma samples are others |
| §9.3.2, paragraph 34 | no program: an array stands where a number has to be |

**What the transcription does.** `corrections.txt` and `readings.txt` in `subprojects/codecs/crates/codecs-notation/src/vp9/` have each sign with its place and what is read instead. `tests/profiles/vp9-bitstream/key-frame.case` is the stream, and the suite `codecs/vp9` decodes it.

**Said by hand, for the text says it by halves.** These have no line of their own among the corrections. Each is one of our readings, in `readings.txt`.

- §7.2.6 clears a map of segments whose name nothing else has. It is read as the map of the frame before, `PrevSegmentIds`, which §6.4 looks into. No stream here shows the difference.
- §8.4 asks for a function that it never defines. The process of §8.4.1 has its name, and is read as that function.
- §8.7.1.3 has `2n` for twice n in the bounds of a range.
- §8.9 has the rows and the columns of the second chroma plane exchanged, for the frame that is shown and for one that is shown again. They are read as in the first one.
- §9.2.1 doesn't say with which probability the marker of a frame is read. It is read with 128, as libvpx does.
- §B.2.1 gives a size as `f(SzBytes)`, which would be as many bits. It has as many bytes, the lowest first: two frames in one chunk, with sizes of one byte and of two, come out of both libraries like that, and here too (`chunks_have_several_frames`).

**Seen, and without effect.** §7.2.8 calls an array without its last letter. §8.5.1 has a range too many behind the third step of a direction. §8.6.1 calls its two tables by shorter names than they have. §8.10 names the coordinates of its input the other way round. §9.3.4 announces a special case at its end, and the section ends without one: three streams whose probabilities adapt, with 28 frames in all, have libvpx's samples without it.

**Known elsewhere.** Not searched yet. We reported none of it.

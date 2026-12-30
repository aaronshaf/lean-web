# Wrong names and signs in AV1's processes

**Clause**: the AV1 Bitstream & Decoding Process Specification, last modified on 2023-06-12: §7.3.2, §7.11.2.4, §7.11.3.3, §7.11.3.6, §7.16, §7.18.2, §7.18.3.1.

**What the text says.** Six places say something that cannot be meant. The paragraphs are counted in their section, from 1.

| Section, and where in it | What is there | What is read |
|---|---|---|
| §7.11.2.4, paragraph 21 | a condition with a closing parenthesis that nothing opened | without it |
| §7.11.3.3, paragraph 6 | the two outputs for the size of a step have the names that the process that uses them calls them by; the process itself gives its results two other names | the names that it uses itself |
| §7.11.3.6, paragraph 13 | the second of three cases begins like a first one | as the one between the first and the last |
| §7.16, its pseudo-code | samples are taken from an array that nothing has set | from the input of the process |
| §7.18.2, paragraph 9 | the second chroma plane of a frame that is shown again is copied with its rows and its columns exchanged | like the first chroma plane, and like luma |
| §7.18.3.1, paragraph 7 | an equals sign before the value that the sentence sets | without it |

**What can be meant.** Four of them have no meaning as they are: a sentence that does not parse, or a name that stands for nothing. The parenthesis of §7.11.2.4 can be opened in other places, or another one can go, and each time the condition is the same. For the other two:

- **§7.11.3.6.** The process says whether a warp can be done, by two sums that may not be too large. Read as it is written, the first sum counts for nothing: whatever it is, the second and the third case set the result again.
- **§7.18.2.** With rows and columns exchanged, the plane of every frame that is not square would be read where nothing is.

**What shows it.** libdav1d 1.5.4 and libaom 3.15.3, as ffmpeg 7.1.5 has them, were run on Dec 30 2026 on dav1d's test data, with film grain where a stream has it. The sums are MD5 of all samples. The last column is our decoder with everything as it is, but for this one place, which it takes as the text has it.

| Section | Stream | Both decoders, and here | As it is written |
|---|---|---|---|
| §7.11.2.4 | `8-bit/size/av1-1-b8-01-size-64x64.ivf` | c2796fb02c50ba3914bf3177a987dfae | the sentence cannot be read, and without it: 05616b9db12debc133a81d446622183a |
| §7.11.3.3 | `8-bit/issues/321_tennis.ivf` | 11d9271858495c083dcad40f31808766 | no frame: whoever asks for the size of a step gets none |
| §7.11.3.6 | `12-bit/argon/test15240.obu` | 33ff8f8dc7f9da78efb78e7ff08ee29c | six of the seven frames, and other samples |
| §7.16 | `8-bit/data/00000861.ivf` | 9e717d1e6d8e4189fa028bf0bbb138af | no frame |
| §7.18.2 | `8-bit/issues/309_odd_width.ivf` | 30d31f7c74575e58366898534a87841d | two of the five frames |
| §7.18.3.1 | `8-bit/film_grain/420_oddheight.ivf` | 248d864983641a2af5962b7c209a5e55 | the sentence cannot be read, and without it there is no frame |

**What the transcription does.** `readings.txt` and `corrections.txt` of `subprojects/codecs/crates/codecs-notation` have each sign with its place and what is read instead. The suite `codecs/av1` has the six streams.

**One more, which no stream here shows.** The pseudo-code of §7.3.2 calls a function of §5.11.2 with one argument, and there it has three. It is read as §5.11.2 calls it itself. Then the tiles of a list have the samples that they have in an ordinary frame (`lists_give_the_tiles_of_frames`). No other decoder of such lists was run for it yet.

**Seen, and without effect.** §7.11.2.1, paragraph 45, gives the process of §7.11.2.2 an input that this one does not have. §E.4.6 uses a name for a type of frame that no table has. An example in a note of §A.3 calls 960×540 samples 60 times a second a stream of level 3.0. Its own table has 19,975,680 samples a second for that level, and these are 31,104,000, which is level 3.1.

**Known elsewhere.** The one in §7.18.2 is reported: pull request [#360](https://github.com/AOMediaCodec/av1-spec/pull/360) of AOMediaCodec/av1-spec corrects it, and is open. The others are not, as far as we found: we searched all issues and pull requests there on Dec 30 2026.

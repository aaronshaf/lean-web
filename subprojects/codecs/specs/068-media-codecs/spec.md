**ID**: `068-media-codecs` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: codecs · **Builds on**: spec 011, spec 012, spec 060, spec 062, spec 063, spec 065

# Media codecs and containers

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

From the bytes of a media file to decoded frames and samples, and back for the encoders a page can use: containers demultiplexed exactly, the video codecs decoded bit for bit as their decoding processes define, the audio codecs exactly where their texts or normative reference decoders are bit-exact and within their conformance criteria elsewhere, and decoded video converted to color as ITU-T H.273 signals it. What each browser's decoders do where the texts leave room (error concealment, which damaged inputs play, arithmetic outside the ranges a conforming stream stays in, the arithmetic of a float audio decoder) is a parameter of its profile, checked by running it (spec 002 FR1). The media elements, Media Source Extensions, WebCodecs and Web Audio that use these are spec 027's. A standalone sub-project (spec 060).

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), under its own license (spec 003 FR14, spec 067 DEC-3's rule):

- **Containers:** ISOBMFF (ISO/IEC 14496-12) and the MP4 file format (ISO/IEC 14496-14), with fragmented files, the codec bindings (AV1 in ISOBMFF from AOM's specification; VP8 and VP9 in ISOBMFF from the WebM project's; Opus and FLAC in ISOBMFF from their mappings), edit lists, sample groups, `sidx` and the boxes of Common Encryption that spec 027 needs (with the schemes `cenc`, `cbcs` and `cbcs-1-9` defined in spec 063); Matroska (RFC 9559) on EBML (RFC 8794), and WebM as its subset with its encryption; Ogg (RFC 3533) with the Ogg mappings of Opus (RFC 7845), Vorbis and FLAC; WAV with its RIFF chunks, `WAVE_FORMAT_EXTENSIBLE` and RF64; MP3 streams with their ID3 tags skipped; MPEG-2 transport streams (ITU-T H.222.0) and HLS playlists (RFC 8216) for the profiles whose browser plays HLS itself; and the byte stream formats of Media Source Extensions' registry (WebM, ISOBMFF, MPEG audio, MPEG-2 TS) with their initialization and media segments.
- **Video:** AV1 (the AV1 Bitstream and Decoding Process Specification, the edition last modified on 2023-05-25, with its errata); VP9 (the VP9 Bitstream and Decoding Process Specification with its Annex B superframes); VP8 (RFC 6386 whole). H.264/AVC and H.265/HEVC (ITU-T H.264 and H.265, free to read) wait for vjeux's decision (DEC-2).
- **Audio:** PCM (integer and float, A-law and µ-law by ITU-T G.711); FLAC (RFC 9639 whole); Opus (RFC 6716 with RFC 8251, whose reference decoder is normative and takes precedence over the description where they contradict, and the Ogg and multistream mappings of RFC 7845); Vorbis (the Vorbis I specification: headers, codebooks, floors 0 and 1, residues 0 to 2, mappings, modes, the inverse MDCT and windows); MP3 (MPEG-1, MPEG-2 and MPEG-2.5 Layer III), whose text is sold, from permissively licensed decoders (minimp3, CC0) until vjeux decides otherwise; AAC waits for vjeux (DEC-2).
- **Color:** ITU-T H.273 (matrix coefficients, full and limited ranges, transfer characteristics with PQ and HLG, color primaries, chroma sample location), into spec 065's color spaces.

## Terms

- **Exact codec**: a codec whose text defines one output for each conforming input (AV1, VP9, VP8, FLAC, PCM, and Opus's fixed-point reference).
- **Tolerant codec**: a codec whose text lets decoders differ within a conformance criterion (Opus in floating point by RFC 6716 §6's measure, Vorbis, MP3), whose output is the allowed set the criterion gives, narrowed by a profile that pins its decoder.
- **Concealment**: what a decoder does with an input its text does not accept, or outside the ranges its text guarantees for conforming streams; a profile parameter.
- **Decoded**: spec 062's result of a decoder (the output so far, the input used, and how it ended), so that the output before an error is kept for concealment.

## Requirements

### Containers

- **FR1 — ISOBMFF and MP4.** Every box the browsers read MUST be parsed with its versions and flags (`ftyp`, `moov` and its tracks, sample tables with `stsd`, `stts`, `ctts`, `stsc`, `stsz` and `stz2`, `stco` and `co64`, `stss`, `sdtp`, `sbgp` and `sgpd`; `edts` with `elst`; `mvex`, `moof`, `traf`, `tfhd`, `tfdt`, `trun`; `sidx`; `emsg`; the codec configuration boxes `av1C`, `vpcC`, `dOps`, `dfLa`; `colr`, `pasp`, `clap`, `mdcv`, `clli`; `pssh`, `sinf`, `tenc`, `senc`, `saiz` and `saio`), and the timeline MUST be computed as the text says, edit lists and composition offsets included, with each profile's handling of what the text leaves to players (empty edits, negative composition offsets, unknown boxes).
- **FR2 — Matroska and WebM.** EBML's variable-length integers, element sizes with unknown sizes, `Void` and `CRC-32` elements, and every Matroska element the browsers read (segment information, tracks with codec private data, `CodecDelay`, `SeekPreRoll`, clusters with simple and block groups and the flags of `SimpleBlock`, `DiscardPadding`, lacing of every kind, cues, block additions with the alpha plane, the color and projection elements, `ContentCompression` with zlib through spec 062, `ContentEncoding` for encryption, with the signal byte, initialization vector and partitions of each encrypted WebM frame that spec 027 FR6 decrypts) MUST be parsed as RFC 8794 and RFC 9559 define them, with WebM's restrictions where a profile applies them. Opus in WebM MUST be trimmed by `CodecDelay` and `DiscardPadding`.
- **FR3 — Ogg, WAV, MP3 streams, transport streams.** Ogg pages with their CRC, packets across pages, granule positions, chained and multiplexed streams, gaps in page sequence numbers as each profile handles them, and the mappings of Opus (with pre-skip, output gain and the channel mapping families of RFC 7845 §5.1.1), Vorbis and FLAC; WAV's chunks, formats and RF64; MP3 frames with free format and Xing, Info and VBRI headers and their gapless information; and, where a profile plays them itself, MPEG-2 TS packets, PES with the wrap of 33-bit timestamps, PAT and PMT, and HLS playlists with their segments, MUST be parsed exactly.
- **FR4 — Byte streams of Media Source Extensions.** Initialization and media segments of each byte stream format in the registry (WebM, ISOBMFF, MPEG-2 TS, and MPEG audio with ADTS, whose AAC DEC-2 refuses) MUST be parsed as their formats say, giving spec 027 the coded frames with their timestamps, durations, random access flags and track identifiers.
- **FR5 — Malformed containers.** What a container's text refuses MUST be an error by name, and what each profile's demultiplexer does with it instead (skip, stop, play what it can) MUST be that profile's rule, checked by running it.

### Video

- **FR6 — AV1.** The decoder MUST implement every decoding process of the specification exactly: OBU parsing (sequence header with operating points and their temporal and spatial layers, temporal delimiter, frame header and frame, tile group, metadata, tile list where a profile supports it, padding) in both the low-overhead format and Annex B's length-delimited streams; `set_frame_refs`; every syntax element with its CDF adaptation; segmentation and the per-block changes of quantizer and loop filter; quantizer matrices; intra prediction (directional, smooth, Paeth, recursive filter, chroma from luma, palette, intra block copy); motion vector prediction, motion field estimation and motion vector storage; inter prediction (compound modes, wedge and difference-weighted masks, inter-intra, OBMC, warped and global motion, scaling of references); the inverse transforms (DCT, ADST, flipped ADST, identity, sizes up to 64×64, and the Walsh-Hadamard transform of lossless mode); reconstruction with its clamps; the loop filter, CDEF, loop restoration (Wiener and self-guided), superresolution, film grain synthesis with its pseudo-random generator; the reference frame updates and reference frame loading (a key frame shown again); for profiles Main, High and Professional and every level.
- **FR7 — VP9.** The decoder MUST implement every process of the VP9 specification exactly: the uncompressed and compressed headers, intra-only frames, showing an existing frame, superframes with their index (Annex B), probability adaptation, partitions, motion vector prediction, intra and inter prediction with its sub-pixel filters and reference scaling, every transform with the Walsh-Hadamard transform of lossless frames, the loop filter, segmentation, frame contexts, and high bit depths with 4:4:4, 4:2:2 and 4:4:0 in profiles 1 to 3.
- **FR8 — VP8.** The decoder MUST implement RFC 6386 exactly: the boolean entropy decoder, frame headers with segmentation, loop filter deltas, `clamping_type` and the versions 0 to 3 with their filters, token partitions, the coefficient tokens and their probabilities with saving and restoring them, the DCT and WHT inversions on 16-bit integers as §14.3 defines them, intra prediction, inter prediction with split modes, the sign bias of the references, motion vectors that point outside the frame, the six-tap and bilinear filters, sizes that are no multiple of 16, the normal and simple loop filters, and golden and alternate reference updates; what is read past the end of a partition MUST be the profile's (libvpx reads zeros, so a cut frame decodes). Its key frames are also WebP's lossy frames (spec 066 DEC-4).
- **FR9 — H.264 and H.265.** *(review)* They MUST NOT be implemented before vjeux decides for each (DEC-2; asked Dec 28 2026, unanswered); until then a stream in them MUST be refused as unsupported, never decoded by guessing.

### Audio

- **FR10 — PCM and FLAC.** PCM in every width, signedness and byte order the containers carry, float PCM, A-law and µ-law, and FLAC (stream info and every metadata block, frame headers with their CRC-8 and coded numbers of up to 36 bits, the constant, verbatim, fixed and LPC subframes, both residual coding methods with 4-bit and 5-bit Rice parameters and escapes, the limit of §9.2.7.3 on residuals, wasted bits, stereo decorrelation with side channels one bit wider than the depth, bit depths from 4 to 32, the streamable subset, CRC-16, and the MD5 of the unencoded audio checked where a profile checks it) MUST be decoded exactly.
- **FR11 — Opus.** SILK, CELT and hybrid modes, packet framing with its codes and padding, self-delimited packets (RFC 6716 Appendix B), multistream packets with the channel mapping families of RFC 7845, in-band forward error correction, output at every rate from 8 to 48 kHz, packet loss concealment as a profile's decoder does it, RFC 8251's changes, and the neural extensions of Opus 1.5 and later as a profile has them on or off, MUST be decoded as the normative reference decoder does: bit for bit where the profile's build is the fixed-point one or where its floating-point arithmetic is pinned, and otherwise within RFC 6716 §6's conformance criterion. In every profile, the final state of the range decoder after each packet MUST be the reference decoder's, as RFC 6716 §6 requires.
- **FR12 — Vorbis and MP3.** Vorbis I (the three headers, codebooks with their lookup tables, floor 0 and floor 1, residues 0 to 2, channel coupling, the inverse MDCT and windowing) and MP3 Layer III (frame headers, side information, Huffman decoding, requantization, stereo processing, antialiasing, the hybrid synthesis filterbank) MUST be decoded with each profile's decoder pinned where its arithmetic is known, and otherwise as the allowed set their conformance criteria give. MP3's requirements come from permissively licensed decoders until its sold text is decided on (DEC-3).
- **FR13 — AAC.** *(review)* It MUST NOT be implemented before vjeux decides (DEC-2; asked Dec 28 2026, unanswered), and a stream in it MUST be refused as unsupported.

### Color, encoders, limits

- **FR14 — Video to color.** Decoded frames MUST be converted into spec 065's color spaces by ITU-T H.273's matrix coefficients, ranges, transfer characteristics (PQ and HLG included) and primaries, with chroma upsampling, scaling, and HDR tone mapping as each profile's browser does them, and with the H.273 signals read from the bitstream or the container as each profile prefers when both are present. Integer samples MUST be converted to floating point by a function of their own, which spec 027 also uses.
- **FR15 — Encoders as allowed sets.** What WebCodecs' and MediaRecorder's encoders produce (VP8, VP9, AV1, Opus, FLAC where offered) MUST be a choice among the valid streams for their configuration, checked by decoding them with FR6 to FR12; for FLAC the set is every choice of block sizes, subframe kinds, predictors, shifts, partitions and Rice parameters whose residuals fit. A profile MAY pin its browser's encoder (its library, version and settings) where its output is deterministic.
- **FR16 — Total decoders with limits.** Every decoder and demultiplexer MUST be total and structural and return spec 062's `Decoded`, with frame sizes, tile counts, buffer sizes, reference counts and level limits as named parameters (spec 011 FR8) and a bound on steps that no input reaches (spec 062 FR2); a stateful decoder MUST give its next state, for Opus inside the allowed set, since later packets depend on it. For AV1 and VP9, whose texts require conforming streams to keep the values of each transform stage within stated ranges, what is computed outside them MUST be the profile's (its decoder's arithmetic), and without a profile any value, marked as outside the text; for VP8 the 16-bit wrap is part of the definition.
- **FR17 — Profiles.** Each browser profile MUST pin its decoders and demultiplexers, as found by running it and reading its program: Chromium 159 demultiplexes files with FFmpeg's demultiplexer, Media Source Extensions with its own parsers and HLS with its own demultiplexer, decodes AV1 with dav1d, VP8 and VP9 with libvpx, and audio with FFmpeg or Symphonia by its switches (MP3, Vorbis, PCM); Firefox 162.0.2 decodes VP8, VP9, Vorbis, Opus, FLAC and MP3 with its copy of FFmpeg (with libvpx present as another decoder) and AV1 with dav1d; WebKit on Linux uses GStreamer with the system's plugins, pinned with the system's packages (spec 060); and Node where WebCodecs or its own APIs reach them. Each profile MUST name the FFmpeg version it carries. Which decoder plays what MUST be found by running them. Code from these is transcribed only where its license allows (dav1d and libvpx are BSD); FFmpeg (LGPL) and Symphonia (MPL-2.0) are compared with, never transcribed.

### Order, checks and proofs

- **FR18 — Order of work.** *(review)* Phase 1 (spec 006 M20): FR1 to FR4, FR7, FR8, FR10, FR11, FR14 and FR16. Phase 2: FR6 (AV1, also for AVIF, spec 066), FR12, FR15. Phase 3: FR5's concealment by profile and FR17's comparisons on every codec. Until a codec is on `main`, a stream in it MUST stop with `unsupported` and its name.
- **FR19 — Conformance.** These MUST decode to their expected output, frame by frame and sample by sample (within the tolerance where one is defined): libaom's AV1 test vectors and dav1d's test data, and AOMedia's Argon AV1 conformance streams where their license allows; libvpx's VP8 and VP9 test vectors with their MD5 sums; for Opus, the test vectors of RFC 8251 (passing either of its two sets suffices, as its §11 says, and its changes make the older vectors fail) with `opus_compare`, and the final range of every packet; the FLAC test files of the IETF's `flac-test-files` repository; the Matroska test files of the IETF's `matroska-test-files` repository; the ISOBMFF files of MPEG's `FileFormatConformance` repository; xiph.org's Vorbis test vectors; and minimp3's vectors for MP3. `cargo xtask differential codecs/<browser>` MUST compare decoded frames and samples, through WebCodecs and through media elements, with each browser's under its profile.
- **FR20 — Theorems.** These MUST be proved:
  - `decoders_bounded`: every decoder and demultiplexer ends on every input before its bound on steps, within its limits;
  - `bool_decoder_inverse`: VP8's boolean decoder inverts the encoder RFC 6386 §7.3 defines, with its end, for every probability from 0 to 255, each probability allowed to depend on the symbols before; VP9's the same with its marker bit and padding; and AV1's symbol decoder inverts the corresponding encoder for every CDF of 2 to 16 symbols that never decreases, starts above 0 and ends at 32768;
  - `cdfs_valid`: AV1's default CDFs are such, and adaptation keeps them so;
  - `transforms_exact`: each inverse transform of AV1 and VP9 computes the integer arithmetic its text gives for inputs within the ranges the text requires of conforming streams, and VP8's computes RFC 6386 §14.3's arithmetic on 16-bit integers for every input;
  - `flac_round_trip`: for every encoding in FR15's allowed set, decoding gives back the samples;
  - `film_grain_display_only`: the decoder's state after a frame is the same with and without film grain synthesis;
  - `ogg_pages_round_trip`: packets put into Ogg pages, however they are cut, come back, and a changed run of up to 32 bits in a page is always detected by its CRC.

## The shape in Lean

```lean
namespace Codecs

structure Frame where (width height : Nat) (bitDepth : Nat) (subsampling : Subsampling) (planes : Array (Array UInt16)) (color : H273)
/-- Integer samples with their depth for the exact codecs (FLAC goes up to 32 bits); `toFloat` converts them (FR14). -/
structure Samples where (rate channels depth : Nat) (data : Array (Array Int))
def Samples.toFloat : Samples → Array (Array Float32)

/-- Each decoder returns spec 062's `Decoded`: the output so far, the input used, and how it ended. -/
def Av1.decode : Profile → Av1.State → Bytes → Limits → Decoded (Av1.State × List Frame)
def Vp9.decode : Profile → Vp9.State → Bytes → Limits → Decoded (Vp9.State × List Frame)
def Vp8.decode : Profile → Vp8.State → Bytes → Limits → Decoded (Vp8.State × Option Frame)
def Flac.decode : Flac.State → Bytes → Limits → Decoded (Flac.State × Samples)
/-- `none` is a lost packet; the next state is part of the allowed set. -/
def Opus.decode : Profile → Opus.State → Option Bytes → AllowedSet (Opus.State × Samples)

namespace Containers
  def Isobmff.parse : Bytes → Limits → Decoded Isobmff.File
  def Matroska.parse : Bytes → Limits → Decoded Matroska.Segment
  def Ogg.pages : Bytes → Decoded (List Ogg.Page)
end Containers

theorem flac_round_trip (s : Samples) (e : Flac.Encoding) (h : e.Fits s) :
    (Flac.decodeAll (Flac.encode e s)).output = s
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite codecs/isobmff` (MPEG's `FileFormatConformance`) | conformance |
| FR2 | `TODO suite codecs/matroska` (`matroska-test-files`) | conformance |
| FR3 | `TODO ogg_wav_mp3_ts_cases`; `TODO theorem Codecs.ogg_pages_round_trip` | unit, proof |
| FR4 | `TODO mse_byte_stream_cases` | unit |
| FR5 | `TODO xtask differential codecs/chromium` (damaged containers) | differential |
| FR6 | `TODO suite codecs/av1` (libaom and dav1d vectors, Argon where licensed); `TODO theorem Codecs.cdfs_valid` | conformance, proof |
| FR7 | `TODO suite codecs/vp9` (libvpx vectors) | conformance |
| FR8 | `TODO suite codecs/vp8` (libvpx vectors) | conformance |
| FR9 | `review: no H.264 or H.265 code before vjeux's decision; streams refused as unsupported` | review |
| FR10 | `TODO suite codecs/flac` (`flac-test-files`) | conformance |
| FR11 | `TODO suite codecs/opus` (RFC 8251's vectors, final ranges) | conformance |
| FR12 | `TODO suite codecs/vorbis` (xiph.org's vectors), `TODO suite codecs/mp3` (minimp3's vectors) | conformance |
| FR13 | `review: no AAC code before vjeux's decision; streams refused as unsupported` | review |
| FR14 | `TODO h273_conversion_cases` | unit |
| FR15 | `TODO encoded_streams_decode`; `TODO theorem Codecs.flac_round_trip` | unit, proof |
| FR16 | `TODO theorem Codecs.decoders_bounded` | proof |
| FR17 | `TODO xtask differential codecs/chromium`, `TODO xtask differential codecs/firefox`, `TODO xtask differential codecs/webkit` | differential |
| FR18 | `review: phase order; unsupported codecs stop with their name` | review |
| FR19 | `TODO xtask conformance codecs` (FR19's suites) | conformance |
| FR20 | `TODO theorem Codecs.decoders_bounded`, `TODO theorem Codecs.bool_decoder_inverse`, `TODO theorem Codecs.cdfs_valid`, `TODO theorem Codecs.transforms_exact`, `TODO theorem Codecs.flac_round_trip`, `TODO theorem Codecs.film_grain_display_only`, `TODO theorem Codecs.ogg_pages_round_trip` | proof |

## Decision log

### DEC-1 — Media decoding formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Decoding was a choice in spec 023; video decoding is exact by its standards, and audio within theirs. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Formats under patent licensing wait for vjeux

Formats offered under patent licensing programs (H.264/AVC, H.265/HEVC, AAC) are transcribed only after vjeux decides for each. AV1, VP9, VP8, Opus, Vorbis, FLAC and MP3 come first. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, each text by its license

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every container, box and element the browsers read, every decoding process of AV1, VP9 and VP8, every audio format with its exactness or tolerance, the conversion to color, the encoders, the profiles with their decoders and licenses as found in the pinned programs, and the conformance suites, each repository checked to exist; the compression-unicode lane's reading corrected four theorems, the shape of samples and the decoders of each profile. Texts that forbid reproduction (MP3's, sold by ISO) are read and cited only, or replaced by permissively licensed decoders until vjeux decides; the AV1 and VP9 specifications, RFCs, and ITU-T recommendations are read under their own terms. Coordinator's decision, Dec 28 2026.

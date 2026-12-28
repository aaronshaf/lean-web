**ID**: `068-media-codecs` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: codecs · **Builds on**: spec 011, spec 060, spec 065

# Media codecs and containers

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Video and audio as browsers decode them: containers, the video codecs, the audio codecs, and the conversion of decoded video to RGB. The decoding processes of AV1, VP9, VP8, H.264, HEVC and FLAC are bit-exact by their specifications, so decoded frames are checked exactly; the lossy audio codecs define conformance by a tolerance, which becomes the allowed set (spec 001 FR13). A standalone sub-project (spec 060).

## Terms

- **Conformance streams**: the test bitstreams each codec's specification body publishes, with their expected decoded output, pinned (spec 003 FR7).

## Requirements

- **FR1 — Containers.** ISOBMFF and MP4 with fragments (ISO/IEC 14496-12 and -14), WebM and Matroska, Ogg (RFC 3533), WAV, and MPEG-2 transport streams where a profile plays HLS itself, MUST be demultiplexed exactly; malformed inputs MUST be handled as each profile handles them.
- **FR2 — Video.** AV1 (with film grain synthesis), VP9 and VP8 (RFC 6386) MUST be decoded exactly as their decoding processes define; H.264/AVC and H.265/HEVC the same, once vjeux has decided for each (DEC-2).
- **FR3 — Audio.** PCM and FLAC (RFC 9639) MUST be decoded exactly; Opus (RFC 6716, whose reference decoder is normative, with RFC 8251) exactly where the reference is bit-exact and within its conformance criterion elsewhere; Vorbis, MP3, and AAC once vjeux has decided (DEC-2), within their specifications' conformance tolerances as allowed sets, with each profile's decoder pinned where it differs.
- **FR4 — Video to RGB.** Matrix coefficients, ranges, transfer functions (PQ and HLG included) and color primaries as ITU-T H.273 signals them, and chroma upsampling and scaling as each profile does them, MUST convert decoded frames into spec 065's color spaces.
- **FR5 — Encoders as allowed sets.** What WebCodecs' and MediaRecorder's encoders produce MUST be a choice among valid streams for their configuration, checked by decoding them with FR2 and FR3; a profile MAY pin its engine's encoder.
- **FR6 — Total decoders.** Decoders MUST be total and structural, with sizes and buffers as named limits (spec 011 FR8).
- **FR7 — Conformance.** The conformance streams of every codec of FR2 and FR3 that is in MUST decode to their expected output, frame by frame and sample by sample (within the tolerance where one is defined), and `cargo xtask differential <browser> --media` MUST compare decoded frames and samples with each browser's (through WebCodecs).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO container_cases` | unit |
| FR2 | `TODO suite codecs/av1`, `TODO suite codecs/vp9`, `TODO suite codecs/vp8` | conformance |
| FR3 | `TODO suite codecs/flac`, `TODO suite codecs/opus` | conformance |
| FR4 | `TODO yuv_conversion_cases` | unit |
| FR5 | `TODO encoded_streams_decode` | unit |
| FR6 | `TODO decoders_stop_at_limits` | unit |
| FR7 | `TODO xtask differential chromium --media` | differential |

## Decision log

### DEC-1 — Media decoding formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Decoding was a choice in spec 023; video decoding is exact by its standards, and audio within theirs. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Formats under patent licensing wait for vjeux

Formats offered under patent licensing programs (H.264/AVC, H.265/HEVC, AAC) are transcribed only after vjeux decides for each. AV1, VP9, VP8, Opus, Vorbis, FLAC and MP3 come first. Coordinator's decision, Dec 28 2026.

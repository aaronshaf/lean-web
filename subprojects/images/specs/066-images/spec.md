**ID**: `066-images` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: images · **Builds on**: spec 060, spec 062, spec 065, spec 068

# Image formats

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Image loading, decoded exactly: PNG, APNG, GIF, JPEG, WebP, AVIF, JPEG XL, BMP and ICO, with the metadata browsers read (orientation, color profiles, gamma). Each format's specification defines its decoding; where it leaves room (JPEG's inverse DCT and chroma upsampling), each engine profile pins its engine's decoder, so a browser's decoded pixels can be checked exactly. A standalone sub-project (spec 060).

## Terms

- **Decoded image**: the pixels, their color space and the frame timing of an image, before it is drawn (spec 065 FR6).
- **Conformance images**: PngSuite, the JPEG conformance streams, libwebp's and libavif's test files, the JPEG XL conformance suite, each pinned (spec 003 FR7).

## Requirements

- **FR1 — PNG and APNG.** The W3C PNG specification's chunks, filters, interlacing, bit depths, palettes, transparency, `gAMA`, `cHRM`, `iCCP`, `sRGB` and `cICP`, and APNG's frame control, disposal and blending, MUST decode exactly, with zlib from spec 062; how CRC errors and damaged data are handled MUST be the profile's decoder's.
- **FR2 — GIF.** GIF89a with its LZW (spec 062), frames, disposal methods, transparency and loop counts MUST decode exactly; the timing rules each profile applies (for example to very short delays) MUST be profile parameters.
- **FR3 — JPEG.** ITU-T T.81 with JFIF and Adobe markers (baseline, progressive, and arithmetic coding where a profile decodes it, restart markers) MUST decode its entropy-coded data exactly; the inverse DCT, color conversion and chroma upsampling, which T.81 leaves within an accuracy, MUST be each profile's decoder's, and an allowed set within T.81's accuracy for a profile whose decoder is not known (spec 001 FR13).
- **FR4 — WebP.** WebP (RFC 9649) MUST decode exactly: lossless images, lossy images through VP8's decoding process (RFC 6386), alpha and animation.
- **FR5 — AVIF.** The AV1 Image File Format on HEIF and MIAF (ISO/IEC 23008-12) MUST decode exactly: its boxes, AV1 intra frames through spec 068, alpha, grids, transformations (rotation, mirroring, clean aperture), image sequences, HDR metadata and gain maps where a profile uses them.
- **FR6 — Other formats.** JPEG XL (ISO/IEC 18181) for the profiles that ship it, BMP and ICO in every variant browsers accept, and SVG documents used as images (spec 023 FR4) MUST decode as their specifications define.
- **FR7 — Metadata.** Exif orientation (CSS `image-orientation`), embedded ICC profiles and gamma (spec 065 FR5), and the density-corrected intrinsic size (HTML) MUST be applied as the standards say.
- **FR8 — Partial data.** What an image shows while its bytes arrive MUST be what the profile's decoder shows for the bytes received so far, with the arrival of bytes as choices of the network (spec 020 FR9).
- **FR9 — Limits and errors.** Decoders MUST be total, with sizes and memory as named limits (spec 011 FR8), and every malformed input MUST be decoded or refused exactly as the profile's decoder does.
- **FR10 — Conformance.** The conformance images MUST decode to what the reference decoders give, and `cargo xtask differential <browser> --images` MUST compare decoded pixels with each browser's (read through a canvas with color management as the profile sets it).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite images/pngsuite` | conformance |
| FR2 | `TODO gif_frames_cases` | unit |
| FR3 | `TODO suite images/jpeg`; `TODO idct_per_profile_matches` | conformance, differential |
| FR4 | `TODO suite images/webp` | conformance |
| FR5 | `TODO suite images/avif` | conformance |
| FR6 | `TODO suite images/jxl`; `TODO bmp_ico_variants` | conformance, unit |
| FR7 | `TODO orientation_and_icc_cases` | unit |
| FR8 | `TODO partial_images_match_profile` | differential |
| FR9 | `TODO malformed_images_match_profile` | differential |
| FR10 | `TODO xtask differential chromium --images` | differential |

## Decision log

### DEC-1 — Image loading formalized

vjeux, Dec 28 2026, 11:47 Paris: "Same for image loading...", after "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Decoding was a choice in spec 023; it is now exact. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact where the format says, the profile's decoder where it does not

The formats specify their bitstreams exactly, so decoding is exact; where a specification allows a range of results (JPEG's arithmetic), the engine's decoder pins it, and a tolerance applies only where the engine is not known. Coordinator's decision, Dec 28 2026.

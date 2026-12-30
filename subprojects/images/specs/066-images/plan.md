# Plan: image formats

Lane: images. The order of work is that of the texts, each taken whole (spec 002 FR18): first everything that it says formally, by a reader for all of it at once, then its sentences in the order of its sections, then what browsers do beside it. Suites and browsers measure at the end of a format, and choose nothing. `cargo xtask coverage Images` has the counts at any time.

**Where it is.** `Raster.Layout`, the type for how values stand in bytes, is there with its laws (FR18). No text of an image format is read in this state of the project; PNG 3 comes with the next change.

1. **PNG** (FR1, FR17, FR18), PNG 3 by its sections: its tables, code and formulas, then its sentences, from the datastream to viewers.
2. **JPEG** (FR3): T.81 with T.871 and T.872, which may only be cited by their numbers. Its marker segments and Huffman tables are tables; its procedures are flow charts, and each becomes a definition from its figure. All processes, sequential, progressive, lossless and hierarchical, with both entropy coders. The inverse transform is exact by the text; libjpeg-turbo's is the profile's.
3. **WebP** (FR4): RFC 9649, an RFC like those of `Compression`. VP8's key frames are media's (DEC-7).
4. **GIF** (FR2): GIF89a, cited by its numbers. Its blocks are lists of fields with bits in bytes, and `Compression` has its LZW.
5. **BMP, ICO and CUR** (FR6), from the structures in Microsoft's documentation.
6. **AVIF and HEIF** (FR5): their boxes and properties through media's reader of the syntax description language, the items and how they are put together from the sentences; AV1's frames are media's.
7. **Metadata and color** (FR7, FR13): Exif, XMP, where each format has them, gain maps.
8. **JPEG XL** (FR16), from ISO/IEC 18181, in a library of its own (DEC-6).
9. **Browsers** (FR8 to FR12, FR14, FR15), format by format as they are complete: what each does beside its text, from its source and from runs, in the project's one list of departures; the decoders that Blink has of its own; partial data, limits, animation in time, and the files that a canvas writes. Shown by the suites of FR10 and `xtask differential chromium --images`.

## What this needs from others

- raster-images: the types for pixels, a space with a white point, three primaries and a gamma (spec 065 FR5, FR11).
- media: the reader of the syntax description language, AV1, VP8's key frames.
- tooling: a way for texts that each buyer has a copy of their own of (DEC-6).

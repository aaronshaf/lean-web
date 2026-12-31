# Bit 2 of the container flags in the framing format of Brotli

**Clause**: RFC 9841, September 2025, §8.4.12, beside §8.1 and §8.4.11.

**What the text says.** §8.1 has:

> bit 2: If 0, the file contains no final footer, may not contain any metadata chunks, may not contain a central directory, and may encode only a single resource (using one or more data chunks). If 1, the file may contain one or more resources, metadata, and a central directory, and it must contain a final footer.

§8.4.11 has:

> The final footer chunk closes the file and is only present if bit 2 of the initial container flags was set.

And §8.4.12:

> If bit 2 of the container flags is set, there may be only a single resource, no metadata chunks of any type, no central directory, and no final footer.

> If bit 2 of the container flags is not set, there must be exactly 1 final footer chunk, and it must be the last chunk in the file.

**The problem.** The last section has the two values the other way round. No file obeys all three, whatever the bit is.

**What the transcription does.** Whichever value is taken, one of the sentences is not obeyed. §8.1 and §8.4.11 are followed, two of the three places, and [open-points.md](../open-points.md#compressed-formats) lists it. `Compression.Brotli.ContainerTest.files_and_what_is_none` has files with both values.

**What the decoders do.** No browser reads the format. mbrotli 0.5.23, the only program that is known to, does as §8.1 and §8.4.11 say, on Dec 31 2026.

**Known elsewhere.** The RFC Editor's errata, as of Feb 12 2026, have none of RFC 9841. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

# Whether an implicit distance of Brotli goes to a new block

**Clause**: RFC 7932, July 2016, §9.3, beside §10.

**What the text says.** A command can have an implicit distance, which is the last one again and is not written. §9.3 lists what is before the distance of a command:

> Block type code for next distance block type, appears only if NBLTYPESD >= 2 and the previous distance block count is zero
>
> Block count code + extra bits for next distance block count, appears only if NBLTYPESD >= 2 and the previous distance block count is zero
>
> Distance code, encoded as in Section 4, […] appears only if the distance code is not an implicit 0, as indicated by the insert-and-copy length code

In §10 all three are in the `else` of one condition, and the count of the block goes down there too:

```
if distance code is implicit zero from insert-and-copy code
   set backward distance to the last distance
else
   if BLEN_D is zero
      read block type using HTREE_BTYPE_D and set BTYPE_D
         save previous block type
      read block count using HTREE_BLEN_D and set BLEN_D
   decrement BLEN_D
```

**The problem.** When a block of distances is used up and the next command has an implicit distance, §9.3 has a new block before it, and §10 does not. All bits after that place then mean something else.

**A stream.** `6201 8088 0200 4087 898d 9149 5100 0024 00d8 0d`: two types of blocks of distances, of which the first block has one distance. The first command uses it, the second one has an implicit distance, and the third one a distance of the second block.

**What the transcription does.** The generator reads §9.3 with erratum 6977 (`corrections.txt` of RFC 7932), which gives the first two the condition of the third, as §10 has it. `Compression.Brotli.Test.erratum_of_brotli` has the stream.

**What the decoders do.** Node 26.15.1 (the reference decoder 1.2.1) and a response with the content coding `br` in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 all give `abcdabcdabcd`, on Dec 29 2026, which is right by §10. The suite `compression/vectors` holds Node to that (`errata/6977`).

**Known elsewhere.** Erratum 6977 of the RFC Editor is about this place, and is reported, of May 21 2022. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

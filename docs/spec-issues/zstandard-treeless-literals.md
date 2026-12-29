# Which Huffman tree literals without one have

**Clause**: RFC 8878, February 2021, §3.1.1.3.1.4, beside §3.1.1.3.1.1.

**What the text says.** Compressed literals can leave out their tree and use one that was there before. §3.1.1.3.1.4 has:

> For Treeless_Literals_Block, the Huffman table comes from the previously compressed literals block, or from a dictionary; see Section 5.

§3.1.1.3.1.1 has:

> This is a Huffman-compressed block, using the Huffman tree from the previous Compressed_Literals_Block or a dictionary if there is no previous Huffman-compressed literals block.

**The problem.** The words “the previously compressed literals block” can mean the block before, which may have raw literals and no tree, or the last one whose literals are compressed, which may itself be one without a tree. The other section means one type of block, Compressed_Literals_Block, the only one that has a tree.

**A frame.** `28b5 2ffd 0000 5400 0042 8001 8443 2010 010d 0024 0000 1068 6900 3500 0043 8000 010d 00` has three blocks: four literals with a tree, two raw ones, and four without a tree.

**What the transcription does.** The tree is that of the last Compressed_Literals_Block, or of the dictionary if there was none: the generator reads §3.1.1.3.1.4 with erratum 8668 (`corrections.txt` of RFC 8878).

**What the decoders do.** Node 26.15.1 (the reference decoder 1.6.0) and a response with the content coding `zstd` in Chromium 159.0.8154.112 and Firefox 162.0.2 decode the frame, with the tree of the first block for the third one, on Dec 29 2026. WebKit 2413 decodes no `zstd` and gives such a body as it came. The suite `compression/vectors` holds Node and the library to that (`errata/8668`).

**Known elsewhere.** Erratum 8668 of the RFC Editor is about this place, and is reported, of Dec 3 2025. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

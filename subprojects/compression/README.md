# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Compression`.

**Decode something.** A decoder takes bytes, and gives the output, how many bytes it used, and how it ended:

```lean
import Compression.Zlib
import Compression.Crc32

open Compression

/-- The letter `a`, as zlib compresses it. -/
def stream : ByteArray := .mk #[0x78, 0x9c, 0x4b, 0x04, 0x00, 0x00, 0x62, 0x00, 0x62]

#eval String.fromUTF8! (Zlib.decode stream).output
-- "a"
#eval (Zlib.decode stream).ended
-- Compression.End.done

-- cut short, with a wrong checksum, and with a limit on the output
#eval (Zlib.decode (stream.extract 0 5)).ended
-- Compression.End.needsInput
#eval (Zlib.decode (stream.set! 8 0)).ended
-- Compression.End.error (Compression.Zlib.Error.dataCheck)
#eval (Zlib.decode stream { output := some 0 }).ended
-- Compression.End.limit (Compression.Limit.output)

#eval Crc32.of "123456789".toUTF8
-- 3421780262
```

**Every format works the same way:**

```lean
import Compression.Brotli.Stream
import Compression.Deflate.Inflate
import Compression.Gzip

open Compression

#eval String.fromUTF8! (Deflate.decode (.mk #[0x4b, 0x04, 0x00])).output
-- "a"
#eval String.fromUTF8! (Brotli.decode (.mk #[0x0b, 0x00, 0x80, 0x61, 0x03])).output
-- "a"
#eval String.fromUTF8! (Gzip.decode (.mk #[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3, 0x4b, 4, 0, 0x43, 0xbe, 0xb7, 0xe8, 1, 0, 0, 0])).output
-- "a"
```

**Prove something about it.** What is proved here holds for every input, and you can use it in your own proofs:

```lean
import Compression.Zlib

open Compression

/-- Whatever follows a complete stream changes nothing. -/
example (data more : ByteArray) (h : (Zlib.decode data).ended = .done) : Zlib.decode (data ++ more) = Zlib.decode data := by
  have settled : (Zlib.decode data).ended.isSettled := by rw [h]; rfl
  exact Format.decode_append (Zlib.lawful .standard []) settled more
```

**Not there yet:** there are only decoders, nothing that compresses. The table under "The library" has every format with its module.

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The library

Every decoder takes a byte string and limits, and gives what it decoded, how much of the input that was, and how it ended, also when a stream is malformed, cut short, or too large:

```text
import Compression.Zlib

Compression.Zlib.decode data { output := some 1_000_000 }
-- ⟨output, used, .done⟩, or .needsInput, .limit .output, .error .dataCheck, …
```

| Format | Module | What decodes it |
|---|---|---|
| DEFLATE (RFC 1951) | `Compression.Deflate.Inflate` | `Deflate.decode`, with a text that both sides know before it |
| zlib (RFC 1950) | `Compression.Zlib` | `Zlib.decode`, with preset dictionaries |
| gzip (RFC 1952) | `Compression.Gzip` | `Gzip.decode` for one member, `Gzip.decodeFile` for all of a file |
| Brotli (RFC 7932) | `Compression.Brotli.Stream` | `Brotli.decode`, with the LZ77 dictionary and, by a rule, the large windows of RFC 9841 |
| LZW as GIF has it (GIF89a, appendix F) | `Compression.Lzw.Expand` | `Lzw.decode`, with the minimum code size of an image, the codes of its data sub-blocks, put together, and how many values it has; `Lzw.expand` gives the table too, which the next image of a file begins with in Firefox |
| Zstandard (RFC 8878) | `Compression.Zstd.Frame` | `Zstd.decode` for one frame, `Zstd.decodeFrames` for all of a file, with a `Dictionary` |
| CRC-32, Adler-32, XXH64 | `Compression.Crc32`, `Compression.Adler32`, `Compression.Xxh64` | `of`, and for the first two `update` for the next piece |

`{ window := some n }` refuses a stream that asks for a window of more than `n` bytes. What the texts have as tables is written by `cargo xtask gen` from them into `Compression/Gen/`: Brotli's static dictionary, its transformations and its context tables from RFC 7932, which are checked against the check values that it gives, and Zstandard's codes of lengths and default distributions from RFC 8878. The decoding tables that these give are those of its appendix A.

A dictionary for Zstandard is `Zstd.Dictionary.of bytes`, which is one with tables if the bytes begin like one, and raw content otherwise, or `Zstd.Dictionary.raw bytes`, which is always raw content.

A format is the reading of one element (`Format.next`), and one loop runs them all. What holds for every format is proved about that loop, in `Compression/Decode.lean`: a stream is exactly the bytes that are used, whatever follows them; fewer bytes ask for more; an error stays (`Faithful`); a decoder goes on from where it stopped (`Format.runFrom`, `Stop.goOn`); and a limit stops a stream exactly when it says more than that, or asks for a larger window (`Format.Obeys`). A file of several streams comes to what they do, each decoded by itself (`FaithfulToFiles`, in `Compression/Files.lean`). `Compression/WrongTest.lean` and its siblings for LZW and Zstandard have decoders that these statements refuse.

## What the texts leave open

A decoder has to do something with every input, and the standards do not always say what. This is what the decoders here do, and why. Which error a stream has that has several, and how many bytes it takes to see it, is as in the reference decoder.

| Where | What the text says | What is done here |
|---|---|---|
| RFC 1951 §3.2.5, extra bits | “stored with the most-significant bit first, e.g., bits 1110 represent the value 14”, against §3.1.1 | The least-significant bit first, as every number. Erratum 7764, reported and not verified, says the same; zlib and all browsers do it |
| RFC 1951 §3.2.7, HDIST | Up to 32 distance codes, and a decompressor must accept them (§3.3) | `Rules.standard` accepts 32, `Rules.zlib` 30 ([DIFFERENCES.md](../../DIFFERENCES.md)) |
| RFC 1951 §3.2.7, a single distance code whose length is zero | “One distance code of zero bits means that there are no distance codes used at all”, though the code that §3.2.2 makes from lengths has none of zero bits | A block without distances. Erratum 8429, reported and not verified, says the same, “One distance code length of zero”; zlib does it |
| RFC 1951 §3.2.7, one code of one bit | Allowed for distances | Allowed for literals and lengths too, as in zlib |
| RFC 1951 §3.2.1, codes that leave bits without a symbol | Every node of the tree has two edges | An error, but for one code of one bit, and for no distance codes at all |
| RFC 1951 §3.2.7, a code length code without lengths | Nothing | Every bit is a length of 0, as in zlib, so the block has no code for its end |
| RFC 1951 §3.2.5, code 284 with five bits of 1 | The table ends that row at 257 | 258, as in zlib |
| RFC 1951, bits after the last block | Nothing | Ignored |
| RFC 1950 §2.2, a distance beyond the window that CINFO gives | Nothing | Taken, as in all browsers. Node's own streams make it depend on where the output is cut |
| RFC 1952 §2.3.1, CRC16, CRC32 and ISIZE | A decompressor “need not examine” them (§2.3.1.2) | Checked, as in zlib |
| RFC 1952 §2.2, after the last member | Nothing | `Gzip.decode` leaves it to whoever asked; `Gzip.decodeFile` takes it for a member |
| RFC 7932 §9.3, the block switch before an implicit distance | It appears when the count of the block is zero; §10 has none where the distance code is an implicit zero | §10 is followed: an implicit distance reads no block switch, and does not count as a symbol of its block. Erratum 6977, reported and not verified, corrects §9.3 to say so too; the reference decoder does it |
| RFC 7932 §6, a block that ends in a category with one block type | “set block count, BLEN_i to 16777216”, and then a code that is not there | An error, `blockSwitch`, as in the reference decoder. Only commands that give nothing can be so many |
| RFC 7932 §6, §7.3, block types and prefix codes that no symbol uses | NBLTYPES “must equal to the largest block type plus one”, NTREES “the number of different values in the context map” | Not checked, as in the reference decoder |
| RFC 7932 §8, a word that its transformation leaves empty | Nothing | It adds nothing. Such words are so far away that their distances have extra bits, so there are never more of them than bits |
| RFC 7932 §9.3, more literals than MLEN has | The stream is invalid | Found when the command is read, before its literals. The reference decoder does so when it has to give out what it has, and otherwise after the literals, or at another error in them |
| RFC 9841 §3.2, a copy that goes over the end of the LZ77 dictionary | It “continues to copy […] from the regular LZ77 window starting at the beginning” | `Rules.standard` does so. `Rules.reference` refuses it, as the reference decoder does |
| RFC 9841 §6, a distance symbol that stands for too much | It may not be in the alphabet | `Rules.shared` leaves it out. `Rules.referenceLarge` leaves out all that differ from it only in their postfix, as the reference decoder does: of the 64 pairs of NPOSTFIX and NDIRECT that is another alphabet for 3 and 32 |
| RFC 8878 §3, Content_Checksum | A decompressor “may also ignore informative fields, such as the checksum” | Checked, as in the reference decoder. Erratum 9228, held for an update of the text, asks for that |
| RFC 8878 §3.1.1.1.2, how large a window may be | Up to 3.75 TB, and “a decoder is allowed to reject a compressed frame that requests a memory size beyond the decoder's authorized range” | All of them are taken unless `window` limits them. The reference decoder has a limit of 2²⁷ + 1 bytes unless it is told otherwise, and the comparison gives it here too |
| RFC 8878 §3.1.1.1.3, a dictionary that is not there | An “unregistered reserved dictionary ID results in an error” | Any Dictionary_ID but 0 that is not the given dictionary's is an error, `dictionary`. Erratum 9223, held, says so. A frame that names none is decoded with the one that is given |
| RFC 8878 §3.1.1.1.4, a content of another size than Frame_Content_Size | Nothing | An error, `contentSize`, when the reference decoder sees it: at once when it has made room for the content alone, which is when the size is at most that of the window, two blocks and 64 bytes; otherwise after the last block |
| RFC 8878 §3.1.1.3.1.1, four streams for fewer than six literals | The sizes are 0 to 1,023 and more | An error, `fewLiterals`: erratum 7297, verified, has 6 for 0 |
| RFC 8878 §3.1.1.3.1.4, the tree of a Treeless_Literals_Block | From “the previously compressed literals block” | From the last Compressed_Literals_Block, as §3.1.1.3.1.1 says and erratum 8668, reported |
| RFC 8878 §3.1.1.3.2.1, no sequences | The test is about the first byte, and a number of 0 fits in two bytes too | None either way, and the tables stay. Erratum 9267, held, says so; the reference decoder does it since its version 1.5.6 |
| RFC 8878 §3.1.1.3.2.1, the reserved bits of the modes | “must be all zeroes”, and not what a decoder does with others; an erratum that says it, 9227, was rejected | An error, `reservedModes`, as in the reference decoder since its version 1.5.6 |
| RFC 8878 §3.1.1.3.2.1, a distribution with one symbol | FSE_Compressed_Mode “must not be used when only one symbol is present”, “although any other mode will work”; and “there must be two or more symbols with nonzero probability” (§4.1.1) | `Rules.standard` refuses it, `distribution`. `Rules.reference` takes it, as the reference decoder does |
| RFC 8878 §3.1.1.3.2.1.1, the largest offset code | “A decoder is free to limit its maximum supported value for N” | 31, as in the reference decoder |
| RFC 8878 §3.1.1.4, an offset of Window_Size, and beyond it | Offsets “must be smaller than Window_Size”, though a block needs what is decoded “up to a distance of Window_Size” (§3.1.1.3) | One of Window_Size is taken; the reference encoder writes it. A larger one is an error, `windowOffset`. The reference decoder does not check it, and goes as far as its memory has data, which depends on the pieces in which the input comes |
| RFC 8878 §4.1.1, how many symbols a distribution has | “If the number of symbols decoded is not equal to the expected, the header should be considered corrupt” | More are an error. Fewer are taken: a distribution has “all symbols from 0 to the last present one (included)” (§4.1.1), and every encoder ends there. For the weights of a Huffman code, which are from 0 to 11, `Rules.reference` takes 92 symbols when the accuracy log is 5, as the reference decoder does |
| RFC 8878 §4.1.1, a description that goes on after its block | Nothing | An error, `tableEnd`. The reference decoder goes on with the last four bytes of the block again |
| RFC 8878 §4.2.1, codes of 12 bits | “This specification limits the maximum code length to 11 bits” | `Rules.standard` refuses them, and `Rules.reference` takes them, as the reference decoder does. One of the dictionaries in its tests has such codes |
| RFC 8878 §4.2.2, a stream of literals that is not used up | “the decoding process is considered faulty” | An error, `literalsStream`. The reference decoder lets some through: four streams of eight bytes and more each, on 64-bit processors, but on x86 only on those with BMI2; and on all, bits that are left where it decodes two symbols at once |
| RFC 8878 §5, a dictionary with the identifier 0 | It “can be any value, except 0” | `Rules.standard` refuses it, `dictionaryFormat`. `Rules.reference` takes it, as the reference decoder does: it is one without an identifier, for frames that name none |
| RFC 8878 §5, the offsets of a dictionary | “less than the dictionary size” | From 1 to the size of its content, as erratum 9266, held, says |
| RFC 8878 §5, a dictionary of raw content with fewer than eight bytes | They “must be at least 8 bytes” | `Rules.standard` refuses them, `dictionaryFormat`. `Rules.reference` takes them, as the reference decoder does |
| RFC 8878 §5, how long a dictionary is in reach | “As long as the amount of data decoded from this frame is less than or equal to Window_Size” | `Rules.standard` says so of each sequence. `Rules.reference` says it of each block, as the reference decoder since its version 1.6: all of a block that begins before Window_Size bytes are decoded reaches it, and none that begins when they are |
| GIF89a, appendix F, the minimum code size | “the minimum number of bits required to represent the set of actual pixel values”, at least 2 | `Rules.standard` takes 2 to 8. Chromium's decoder takes 0 to 8, Firefox's 0 to 12, WebKit's 0 to 11, and below 2 their codes get longer at other places than those of a size of 2 and more. Another size is an error, `codeSize`, before any code is read, and so also for an image without values |
| GIF89a, appendix F, a code above the next one that the table will have | Nothing | An error, `unknownCode`, as in Chromium. Firefox and WebKit take it for that next one |
| GIF89a, appendix F, a first code that is no value | Nothing | An error, `firstCode`, as in Chromium. In Firefox and WebKit it stands for the last value of the entry that it had before the Clear code. In WebKit those are zeros when an image begins. In Firefox they are what the images before in the same file left, and zeros in the first |
| GIF89a, appendix F, the code before an entry that was not made since the Clear code | Nothing | Such an entry is not reached. In Firefox and WebKit it is, by a first code that is no value: the codes before it are what the images before left in Firefox, and in WebKit whatever its memory had |
| GIF89a, appendix F, no Clear code at the beginning | Encoders “should output” one | Not needed, as in all three |
| GIF89a, appendix F, the end of the data before End of Information | It “must be the last code output by the encoder” | More input is asked for, and what an image makes of it is the image's. All three show what was decoded |

**The reference decoder of Zstandard has two ways to decode**, and `Rules.reference` is what it does with input in pieces. When all of a frame is there at the first call, the frame says its content's size, and the output has room for it, `ZSTD_decompressStream` takes a shortcut and decodes it at once. Then it does not look at the limit of the window: `28b5 2ffd 8090 0100 0000 0900 0061`, which asks for 2²⁸ bytes, is `limit.window` in pieces and one byte at once. And a dictionary stays in reach: `28b5 2ffd 4000 0403 0220 0061 4d00 0008 7801 5401 0a00 0c04` with the dictionary `dictiona` goes 1,033 bytes back when 1,025 are decoded, one more than the window has, which is `error.offset` in pieces and 1,028 bytes at once. Both are so in the pinned Node, by `createZstdDecompress` byte by byte and by `zstdDecompressSync`; the comparison gives it the first byte alone and then the rest, which is the first way. A browser that gets a whole body at once may take either way, so the rules of its profile say which (spec 062 FR13).

RFC 8878 has some examples that are wrong, and the tests have them as its errata correct them: each decoding table of appendix A has a row too many (6441, verified), and in table 18 an offset value (6442, verified) and an offset (8085, reported) are others, and in table 26 two codes (8195, reported).

For each erratum here, `compression/vectors` has a stream in which it matters, and which the reference decoder decodes as the erratum says (`errata`).

One of the examples that Zstandard's own tests give for valid frames is none: `28b5 2ffd 2000 1500 0000 00` has no content, and so its window and Block_Maximum_Size (§3.1.1.2.4) are no bytes, but its block has two. The reference decoder refuses it too, and `vectors` expects that. With a larger window it is a frame.


## Checking

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Compression
cargo xtask full-check --cycle --sub-project compression
```

What it is checked against:

```
cargo xtask conformance compression/vectors
cargo xtask conformance compression/encoders
cargo xtask conformance compression/corpora
cargo xtask conformance compression/words
cargo xtask differential compression/node
```

`vectors` are streams that others publish with what is right: the examples of RFC 7692 and those of zlib's, Brotli's, Wuffs' and Zstandard's own tests. It also has frames of Zstandard at the edges of what is allowed (`edges`), whose results the reference decoder gives. `encoders` are streams that the encoders of the pinned Node write, at every level, with every other setting at one or two levels, and with each kind of flush; for each window up to 256 KiB there are texts as large as it, one byte larger, and one whose bytes come again after as many as each encoder copies from at most, and after one more. `corpora` are the same for the texts of Brotli's and Zstandard's tests, with the dictionaries that the latter have, and for the windows up to 16 MiB; the one with more than a megabyte, `bb.binast`, only has every level and every large window. `words` is every word of Brotli's static dictionary with each of its 121 transformations. The comparison writes streams of its own, damages them, and asks Node's decoders and these how they end, after which byte, and with what output; it keeps what differs in `target/differential/compression/node/`, for `--case`. A stream that was not damaged also has to decode to what it was written from. What Zstandard's reference decoder lets through and the text refuses is counted by itself. `crates/compression-tests/` has all of them, and `crates/compression-tables/` writes the generated tables.

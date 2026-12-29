# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Compression`. Each block below is a whole file, and `-- …` has what a command prints.

**Each format** has a function that takes bytes and gives what they decode to:

```lean
import Compression.Gzip
import Compression.Zlib
import Compression.Brotli.Stream
import Compression.Zstd.Frame
import Compression.Lzw.Expand
open Compression

#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0082 89d1 f705 0000 00")
-- { output := "Hello".toUTF8, used := 25, ended := Compression.End.done }
#eval Zlib.decode (hex "789c f348 cdc9 c907 0005 8c01 f5")
-- { output := "Hello".toUTF8, used := 13, ended := Compression.End.done }
#eval Deflate.decode (hex "f348 cdc9 c907 00")
-- { output := "Hello".toUTF8, used := 7, ended := Compression.End.done }
#eval Brotli.decode (hex "0b02 8048 656c 6c6f 03")
-- { output := "Hello".toUTF8, used := 9, ended := Compression.End.done }
#eval Zstd.decode (hex "28b5 2ffd 2005 2900 0048 656c 6c6f")
-- { output := "Hello".toUTF8, used := 14, ended := Compression.End.done }

-- the pixels of a GIF's image, by its minimum code size and its codes
#eval Lzw.decode 2 (hex "8c2d 9905")
-- { output := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2], used := 4, ended := Compression.End.done }
```

The input is a `ByteArray`, as `IO.FS.readBinFile` reads one; `hex` is there to write a short one down.

**What comes back** has always three parts: the output as far as it goes, how many bytes of the input that took, and how it ended. Nothing throws, and nothing runs forever:

```lean
import Compression.Gzip
open Compression

-- cut short: more input is needed, and what is there so far is given
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9")
-- { output := "Hel".toUTF8, used := 14, ended := Compression.End.needsInput }

-- broken: the check value is another one. Each way to be malformed has a name
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0000 0000 0005 0000 00")
-- { output := "Hello".toUTF8, used := 17, ended := Compression.End.error (Compression.Gzip.Error.dataCheck) }

-- too large: these 29 bytes are a thousand zeros, and no more than five are wanted
#eval Gzip.decode (hex "1f8b 0800 0000 0000 0003 6360 1805 a360 140c 7700 0080 170b 06e8 0300 00") { output := some 5 }
-- { output := [0, 0, 0, 0, 0], used := 14, ended := Compression.End.limit (Compression.Limit.output) }

-- in a program
def text (data : ByteArray) : Except String String :=
  match Gzip.decode data { output := some 1000000 } with
  | { output, ended := .done, .. } => .ok ((String.fromUTF8? output).getD "no text")
  | { ended := .needsInput, .. } => .error "it is cut short"
  | { ended := .limit _, .. } => .error "it is too large"
  | { ended := .error e, .. } => .error s!"it is malformed: {repr e}"

#eval text (hex "1f8b 0800 0000 0000 0003 f348 cdc9 c907 0082 89d1 f705 0000 00")
-- Except.ok "Hello"
```

The limits are `output`, `ratio` (bytes of output for each byte of input) and `window` (how large a window a stream may ask for).

**As the standard says, or as browsers do:** where the two are not the same, `rules` says which is meant. Without it, it is the standard, but for three checks of Brotli that are still to come: a block of the same type as the one before it, and block types and prefix codes that nothing uses, are taken (RFC 7932 §2, §6, §7.3).

```lean
import Compression.Deflate.Inflate
open Compression

-- a block whose header has 31 codes for distances: the standard allows it, and zlib, which all browsers have, does not
def block := hex "0dde 8100 0000 0080 20d6 fc25 3e13 0b"
#eval Deflate.decode block
-- { output := "aaaa".toUTF8, used := 15, ended := Compression.End.done }
#eval Deflate.decode block (rules := .zlib)
-- { output := "".toUTF8, used := 0, ended := Compression.End.error (Compression.Deflate.Error.tooManySymbols) }
```

Brotli and Zstandard have `.reference` for the same: what the programs of their authors do. LZW has a rule for each browser: `.wuffs`, which is Chromium's decoder, `.firefox` and `.webkit`.

**A file with several members, a dictionary, and the checksums:**

```lean
import Compression.Gzip
import Compression.Zlib
import Compression.Zstd.Frame
import Compression.Xxh64
open Compression

-- "Hel" and "lo", each compressed by itself: all of the file, and only its first member
def file := hex "1f8b 0800 0000 0000 0003 f348 cd01 00fb b746 dd03 0000 001f 8b08 0000 0000 0000 03cb c907 009d 4a9c 5502 0000 00"
#eval Gzip.decodeFile file
-- { output := "Hello".toUTF8, used := 45, ended := Compression.End.done }
#eval Gzip.decode file
-- { output := "Hel".toUTF8, used := 23, ended := Compression.End.done }
#eval Zstd.decodeFrames (hex "28b5 2ffd 2003 1900 0048 656c 28b5 2ffd 2002 1100 006c 6f")
-- { output := "Hello".toUTF8, used := 23, ended := Compression.End.done }

-- a text that both sides know before the stream
def known := "Hello, world. ".toUTF8
#eval Zlib.decode (hex "78bb 2522 04b7 f3c0 c6f3 494d ccd3 0300 781a 08a5") (dictionaries := [known])
-- { output := "Hello, world. Hello, Lean.".toUTF8, used := 20, ended := Compression.End.done }
def frame := hex "28b5 2ffd 201a 5d00 0028 4c65 616e 2e01 00f1 4d20"
#eval (Zstd.Dictionary.of known).map fun dictionary => Zstd.decode frame (dictionary := dictionary)
-- Except.ok { output := "Hello, world. Hello, Lean.".toUTF8, used := 20, ended := Compression.End.done }

#eval (Crc32.of "Hello".toUTF8, Adler32.of "Hello".toUTF8, Xxh64.of "Hello".toUTF8)
-- (4157704578, 93061621, 753694413698530628)

-- a check value goes on with the next piece
#eval Crc32.update (Crc32.of "Hel".toUTF8) "lo".toUTF8
-- 4157704578
```

**In a proof of your own:** for each format there is a theorem that says what holds of every input: `Gzip.gzip_is_faithful` and `Zlib.zlib_is_faithful` are in the modules of their decoders, and `Deflate.inflate_is_faithful`, `Brotli.brotli_is_faithful`, `Zstd.zstd_is_faithful` and `Lzw.lzw_is_faithful` in `Compression.Deflate.Laws`, `Compression.Brotli.Laws`, `Compression.Zstd.Laws` and `Compression.Lzw.Laws`. These follow in one line each:

```lean
import Compression.Gzip
open Compression

-- What follows a complete stream changes nothing, so nobody has to cut it off first.
example {data : ByteArray} (h : (Gzip.decode data).ended = .done) (more : ByteArray) :
    Gzip.decode (data ++ more) = Gzip.decode data :=
  (Gzip.gzip_is_faithful {} .standard).append h more

-- A stream that is cut short always says so.
example {data : ByteArray} {n : Nat} (h : n < (Gzip.decode data).used) :
    (Gzip.decode (data.extract 0 n)).ended = .needsInput :=
  (Gzip.gzip_is_faithful {} .standard).fewer h

-- No input gives more than the limit.
example (data : ByteArray) : (Gzip.decode data { output := some 1000 }).output.size ≤ 1000 :=
  ((Gzip.gzip_is_faithful { output := some 1000 } .standard).allows data).1 1000 rfl
```

**What isn't here yet:** compressing. All of this decodes. Encoders come next, with the theorem that decoding what they write gives back what went in, and then the compressed messages of WebSocket and HTTP's content codings; [the plan](specs/062-compression/plan.md) has the order.

## What is in this folder

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The library

| Format | Module | What decodes it |
|---|---|---|
| DEFLATE (RFC 1951) | `Compression.Deflate.Inflate` | `Deflate.decode`, with a text that both sides know before it |
| zlib (RFC 1950) | `Compression.Zlib` | `Zlib.decode`, with preset dictionaries |
| gzip (RFC 1952) | `Compression.Gzip` | `Gzip.decode` for one member, `Gzip.decodeFile` for all of a file; `Gzip.headerOf` for what a member's header says |
| Brotli (RFC 7932) | `Compression.Brotli.Stream` | `Brotli.decode`, with the LZ77 dictionary and, by a rule, the large windows of RFC 9841 |
| LZW as GIF has it (GIF89a, appendix F) | `Compression.Lzw.Expand` | `Lzw.decode`, with the minimum code size of an image, the codes of its data sub-blocks, put together, and how many values it has; `Lzw.expand` gives the table too, which the next image of a file begins with in Firefox |
| Zstandard (RFC 8878) | `Compression.Zstd.Frame` | `Zstd.decode` for one frame, `Zstd.decodeFrames` for all of a file, with a `Dictionary`; `Zstd.skippables` finds the skippable frames of a file; `Zstd.codingLimits` are those of the content coding (RFC 9659) |
| CRC-32, Adler-32, XXH64 | `Compression.Crc32`, `Compression.Adler32`, `Compression.Xxh64` | `of`, and for the first two `update` for the next piece |

`{ window := some n }` refuses a stream that asks for a window of more than `n` bytes.

**What the texts print is what runs.** `cargo xtask gen` reads all that RFC 1950, RFC 1951, RFC 1952, RFC 7932, RFC 8878 and RFC 9659 say formally, and writes it into `Compression/Gen/`: the fields of every header with their bits and bytes, the numbers in sentences, the tables of codes and lengths, the C code (Adler-32, CRC-32, the codes for given lengths, Brotli's transforms and its trivial compressor), the formulas and the pseudocode, Brotli's static dictionary with its transformations and context tables, and the examples, which `Compression/TextsTest.lean` runs. It refuses a text of which it has not read a formal paragraph, or left it out with a reason. The decoders are written from the prose, section by section, with the sentences quoted that each definition does. `cargo xtask coverage Compression` counts the sections.

A dictionary for Zstandard is `Zstd.Dictionary.of bytes`, which is one with tables if the bytes begin like one, and raw content otherwise, or `Zstd.Dictionary.raw bytes`, which is always raw content.

A format is the reading of one element (`Format.next`), and one loop runs them all. What holds for every format is proved about that loop, in `Compression/Decode.lean`: a stream is exactly the bytes that are used, whatever follows them; fewer bytes ask for more; an error stays (`Faithful`); a decoder goes on from where it stopped (`Format.runFrom`, `Stop.goOn`); and a limit stops a stream exactly when it says more than that, or asks for a larger window (`Format.Obeys`). A file of several streams comes to what they do, each decoded by itself (`FaithfulToFiles`, in `Compression/Files.lean`). `Compression/WrongTest.lean` and its siblings for LZW and Zstandard have decoders that these statements refuse.

## What the texts leave open

A decoder has to do something with every input, and the standards do not always say what. This is what the decoders here do, and why. Which error a stream has that has several, and how many bytes it takes to see it, is as in the reference decoder.

| Where | What the text says | What is done here |
|---|---|---|
| RFC 1951 §3.2.5, extra bits | “stored with the most-significant bit first, e.g., bits 1110 represent the value 14”, against §3.1.1 | The least-significant bit first, as every number. Erratum 7764, reported and not verified, says the same; zlib and all browsers do it |
| RFC 1951 §3.2.7, HDIST | Up to 32 distance codes, and a decompressor must accept them (§3.3) | `Rules.standard` accepts 32, `Rules.zlib` 30 ([DIFFERENCES.md](../../DIFFERENCES.md)) |
| RFC 1951 §3.2.7, a single distance code whose length is zero | “One distance code of zero bits means that there are no distance codes used at all”, though the code that §3.2.2 makes from lengths has none of zero bits | A block without distances. Erratum 8429, reported and not verified, says the same; zlib does it |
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
| RFC 7932 §2, §6, §7.3, block types and prefix codes that no symbol uses, and a block of the type of the one before it | NBLTYPES “must equal to the largest block type plus one”, NTREES “must equal the number of different values in the context map”, and blocks that follow one another “must have different block types” | `Rules.standard` refuses them, `unusedBlockType`, `unusedTree` and `sameBlockType`. `Rules.reference` takes them, as the reference decoder does |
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
| RFC 8878 §3.1.1.3.2.1.1, the largest offset code | “A decoder is free to limit its maximum supported value for N” | `Rules.standard` takes all that a byte can say. `Rules.reference` takes those up to 31, as the reference decoder does, and a larger one is an error, `symbol` |
| RFC 8878 §3.1.1.4, an offset of Window_Size, and beyond it | Offsets “must be smaller than Window_Size”, though a block needs what is decoded “up to a distance of Window_Size” (§3.1.1.3) | One of Window_Size is taken; the reference encoder writes it. A larger one is an error, `windowOffset`. The reference decoder does not check it, and goes as far as its memory has data, which depends on the pieces in which the input comes |
| RFC 8878 §4.1.1, how many symbols a distribution has | “If the number of symbols decoded is not equal to the expected, the header should be considered corrupt” | More are an error. Fewer are taken: a distribution has “all symbols from 0 to the last present one (included)” (§4.1.1), and every encoder ends there. For the weights of a Huffman code, which are from 0 to 11, `Rules.reference` takes 92 symbols when the accuracy log is 5, as the reference decoder does |
| RFC 8878 §4.1.1, a description that goes on after its block | Nothing | An error, `tableEnd`. The reference decoder goes on with the last four bytes of the block again |
| RFC 8878 §4.2.1, codes of 12 bits | “This specification limits the maximum code length to 11 bits” | `Rules.standard` refuses them, and `Rules.reference` takes them, as the reference decoder does. One of the dictionaries in its tests has such codes |
| RFC 8878 §4.2.2, a stream of literals that is not used up | “the decoding process is considered faulty” | An error, `literalsStream`. The reference decoder lets some through: four streams of eight bytes and more each, on 64-bit processors, but on x86 only on those with BMI2; and on all, bits that are left where it decodes two symbols at once |
| RFC 8878 §5, a dictionary with the identifier 0 | It “can be any value, except 0” | `Rules.standard` refuses it, `dictionaryFormat`. `Rules.reference` takes it, as the reference decoder does: it is one without an identifier, for frames that name none |
| RFC 8878 §5, the offsets of a dictionary | “less than the dictionary size” | From 1 to the size of its content, as erratum 9266, held, says |
| RFC 8878 §5, a dictionary of raw content with fewer than eight bytes | They “must be at least 8 bytes” | `Rules.standard` refuses them, `dictionaryFormat`. `Rules.reference` takes them, as the reference decoder does |
| RFC 8878 §5, how long a dictionary is in reach | “As long as the amount of data decoded from this frame is less than or equal to Window_Size” | `Rules.standard` says so of each sequence. `Rules.reference` says it of each block, as the reference decoder since its version 1.6: all of a block that begins before Window_Size bytes are decoded reaches it, and none that begins when they are |
| GIF89a, appendix F, the minimum code size | As many bits as the values of the image need, and at least 2 | `Rules.standard` takes 2 to 8. Chromium's decoder takes 0 to 8, Firefox's 0 to 12, WebKit's 0 to 11, and below 2 their codes get longer at other places than those of a size of 2 and more. Another size is an error, `codeSize`, before any code is read, and so also for an image without values |
| GIF89a, appendix F, a code above the next one that the table will have | Nothing | An error, `unknownCode`, as in Chromium. Firefox and WebKit take it for that next one |
| GIF89a, appendix F, a first code that is no value | Nothing | An error, `firstCode`, as in Chromium. In Firefox and WebKit it stands for the last value of the entry that it had before the Clear code. In WebKit those are zeros when an image begins. In Firefox they are what the images before in the same file left, and zeros in the first |
| GIF89a, appendix F, the code before an entry that was not made since the Clear code | Nothing | Such an entry is not reached. In Firefox and WebKit it is, by a first code that is no value: the codes before it are what the images before left in Firefox, and in WebKit whatever its memory had |
| GIF89a, appendix F, no Clear code at the beginning | One is asked for, and not required | Not needed, as in all three |
| GIF89a, appendix F, the end of the data before End of Information | It has to be the last code | More input is asked for, and what an image makes of it is the image's. All three show what was decoded |

**The reference decoder of Zstandard has two ways to decode**, and `Rules.reference` is what it does with input in pieces. When all of a frame is there at the first call, the frame says its content's size, and the output has room for it, `ZSTD_decompressStream` takes a shortcut and decodes it at once. Then it does not look at the limit of the window: `28b5 2ffd 8090 0100 0000 0900 0061`, which asks for 2²⁸ bytes, is `limit.window` in pieces and one byte at once. And a dictionary stays in reach: `28b5 2ffd 4000 0403 0220 0061 4d00 0008 7801 5401 0a00 0c04` with the dictionary `dictiona` goes 1,033 bytes back when 1,025 are decoded, one more than the window has, which is `error.offset` in pieces and 1,028 bytes at once. Both are so in the pinned Node, by `createZstdDecompress` byte by byte and by `zstdDecompressSync`; the comparison gives it the first byte alone and then the rest, which is the first way. A browser that gets a whole body at once may take either way, so the rules of its profile say which (spec 062 FR13).

RFC 8878 has some examples that are wrong, and the tests have them as its errata correct them: each decoding table of appendix A has a row too many (6441, verified), and in table 18 an offset value (6442, verified) and an offset (8085, reported) are others, and in table 26 two codes (8195, reported).

For each erratum here, `compression/vectors` has a stream in which it matters, and which the reference decoder decodes as the erratum says (`errata`).

One of the examples that Zstandard's own tests give for valid frames is none: `28b5 2ffd 2000 1500 0000 00` has no content, and so its window and Block_Maximum_Size (§3.1.1.2.4) are no bytes, but its block has two. The reference decoder refuses it too, and `vectors` expects that. With a larger window it is a frame.


## Checking

To check it alone, from the root of the repository:

```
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

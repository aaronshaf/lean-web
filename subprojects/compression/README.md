# Compression formats

The compressed formats that a browser reads: DEFLATE with its zlib and gzip wrappers, Brotli, Zstandard, and the LZW of GIF. PNG, WOFF2, HTTP and Compression Streams decode through them.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 062](specs/062-compression/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Compression/` is its library, `Compression`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The library

Every decoder takes a byte string and limits, and gives what it decoded, how much of the input that was, and how it ended, also when a stream is malformed, cut short, or too large:

```lean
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
| CRC-32, Adler-32 | `Compression.Crc32`, `Compression.Adler32` | `of`, and `update` for the next piece |

`{ window := some n }` refuses a stream that asks for a window of more than `n` bytes. Brotli's static dictionary, its transformations and its context tables are written by `cargo xtask gen` from the text of RFC 7932 into `Compression/Gen/`, and checked against the check values that the text gives.

A format is the reading of one element (`Format.next`), and one loop runs them all. What holds for every format is proved about that loop, in `Compression/Decode.lean`: a stream is exactly the bytes that are used, whatever follows them; fewer bytes ask for more; an error stays (`Faithful`); a decoder goes on from where it stopped (`Format.runFrom`, `Stop.goOn`); and a limit stops a stream exactly when it says more than that, or asks for a larger window (`Format.Obeys`). A file of several streams comes to what they do, each decoded by itself (`FaithfulToFiles`, in `Compression/Files.lean`). `Compression/WrongTest.lean` has decoders that these statements refuse.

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
| GIF89a, appendix F, the minimum code size | “the minimum number of bits required to represent the set of actual pixel values”, at least 2 | `Rules.standard` takes 2 to 8. Chromium's decoder takes 0 to 8, Firefox's 0 to 12, WebKit's 0 to 11, and below 2 their codes get longer at other places than those of a size of 2 and more. Another size is an error, `codeSize`, before any code is read, and so also for an image without values |
| GIF89a, appendix F, a code above the next one that the table will have | Nothing | An error, `unknownCode`, as in Chromium. Firefox and WebKit take it for that next one |
| GIF89a, appendix F, a first code that is no value | Nothing | An error, `firstCode`, as in Chromium. In Firefox and WebKit it stands for the last value of the entry that it had before the Clear code. In WebKit those are zeros when an image begins. In Firefox they are what the images before in the same file left, and zeros in the first |
| GIF89a, appendix F, the code before an entry that was not made since the Clear code | Nothing | Such an entry is not reached. In Firefox and WebKit it is, by a first code that is no value: the codes before it are what the images before left in Firefox, and in WebKit whatever its memory had |
| GIF89a, appendix F, no Clear code at the beginning | Encoders “should output” one | Not needed, as in all three |
| GIF89a, appendix F, the end of the data before End of Information | It “must be the last code output by the encoder” | More input is asked for, and what an image makes of it is the image's. All three show what was decoded |

For each erratum here, `compression/vectors` has a stream in which it matters, and which the reference decoder decodes as the erratum says (`errata`).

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

`vectors` are streams that others publish with what is right: the examples of RFC 7692 and those of zlib's, Brotli's and Wuffs' own tests. `encoders` are streams that the encoders of the pinned Node write, at every level, with every other setting at one or two levels, and with each kind of flush; for each window up to 256 KiB there are texts as large as it, one byte larger, and one whose bytes come again after as many as each encoder copies from at most, and after one more. `corpora` are the same for the texts of Brotli's tests, and for the windows up to 16 MiB; the one with more than a megabyte, `bb.binast`, only has every level and every large window. `words` is every word of Brotli's static dictionary with each of its 121 transformations. The comparison writes streams of its own, damages them, and asks Node's decoders and these how they end, after which byte, and with what output; it keeps what differs in `target/differential/compression/node/`, for `--case`. `crates/compression-tests/` has all of them, and `crates/compression-tables/` writes the generated tables.

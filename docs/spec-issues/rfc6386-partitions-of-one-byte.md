# A partition of one byte

**Clause**: RFC 6386, November 2011, §20.2, beside §7.3.

**What the text says.** A decoder of bools begins with the “first 2 input bytes” (§7.3), and behind the end of its input it goes on with zeros. The RFC's program defines the format (§1). Its `init_bool_decoder` has two cases:

```
if (sz >= 2)
{
    d->value = (start_partition[0] << 8) /* first 2 input
                                          * bytes */
               | start_partition[1];
```

and

```
else
{
    d->value = 0;
```

**The problem.** With one byte the second case holds, and the byte is never read. A partition can have one byte: it stands for the same bools as with zeros behind it.

**A stream.** Two frames of 16×16 samples; their bools are random ones, coded with §7.3's encoder, and the second frame is cut behind the first byte of its coefficients:

```js
[ "3002009d012a10001000166c75c3c5080000000000000000000000124398000000000000000000",
  "b102003fa3f409dff00000ae77fa8100000000000000000009" ]
```

The MD5 of the samples of the second frame is `87da47482c48f1169b996abbc81f3630`, and the same with a byte of 0 behind it. As the program is printed it is `9f1f5a38d1d5829b2570abf231e27bc0`, which is that of the first frame.

**What decoders do.** libvpx 1.14.1 and FFmpeg 7.1.5, run on Dec 30 2026, both read the byte. They do for 667 more streams that were made in the same way, all of the 1,482 for which it changes something. libvpx's 61 test vectors come out the same with and without it.

**What the transcription does.** `subprojects/codecs/spec-data/rfc6386/2011-11/corrections.txt` changes the program: the byte is the first of the two, and the second one is 0. `tests/profiles/rfc6386/partitions-of-one-byte.case` has the stream.

**Known elsewhere.** The RFC Editor's errata of RFC 6386, as of Feb 12 2026, have none about it. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

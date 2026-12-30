# The length of a frame in an example of compressed messages

**Clause**: RFC 7692, December 2015, §7.2.3.3.

**What the text says.** The example is a frame whose payload is a block without compression:

> 0xc1 0x0b 0x00 0x05 0x00 0xfa 0xff 0x48 0x65 0x6c 0x6c 0x6f 0x00

and below it:

> The first 2 octets (0xc1 0x0b) are the WebSocket frame header (FIN=1, RSV1=1, RSV2=0, RSV3=0, opcode=text, MASK=0, Payload length=7).

**The problem.** The second octet, `0x0b`, says 11, and 11 octets follow. The 7 is that of the example in §7.2.3.1.

**What the transcription does.** The generator reads the sentence with erratum 8099 (`corrections.txt` of RFC 7692), and holds what it says of each bit of the header to the two octets.

**What the browsers do.** No browser reads the sentence. The frame is read by all four, Node 26.15.1 (undici), Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, as `Hello`, on Dec 29 2026.

**Known elsewhere.** Erratum 8099 of the RFC Editor is about this place, and is reported. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).

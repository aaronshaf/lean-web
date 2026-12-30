# Two names for the message of DTLS 1.3

**Clause**: RFC 9147, April 2022, §A.2, beside §5.2.

**What the text says.** §5.2 defines the message of DTLS, with a number, an offset and a length that TLS does not have, and calls it `DTLSHandshake`. It tells it from the one of TLS:

> DTLS uses the same Handshake messages as TLS 1.3. However, prior to transmission they are converted to DTLSHandshake messages, which contain extra data needed to support message loss, reordering, and message fragmentation.

Appendix A has the structures of all sections once more. §A.2 has this one with the same fields and the same cases, and ends it with `} Handshake;`.

**The problem.** `Handshake` is the message of TLS 1.3 everywhere else in the text, and the two must not be taken for each other: “In DTLS 1.3, the message transcript is computed over the original TLS 1.3-style Handshake messages without the message_seq, fragment_offset, and fragment_length values.” (§5.2). The name in §A.2 should be `DTLSHandshake`.

**What the transcription does.** It has the name of §5.2, `Net.Dtls13.DTLSHandshake`, and `Net.Tls13.Handshake` is TLS's. The structure in §A.2 is a copy of it for the generator, in which this one name is another one (`COPIES` in `net-gen`). Everything else in the two has to be the same, or the text is refused, and the Lean says how the copy calls it. Nothing is corrected.

**What the implementations do.** No byte of a message depends on the name, so none is read or written in another way.

**Known elsewhere.** The RFC Editor has ten errata for RFC 9147, as of Feb 12 2026, and none is about this place. We report nothing ourselves (spec 002 FR8).

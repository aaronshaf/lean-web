# A cause code of SCTP that is drawn with 17 bits

**Clause**: RFC 9260, June 2022, §3.3.10.13, beside §3.3.10.

**What the text says.** §3.3.10 says how every error cause begins, and draws it so, with a bar between bit 15 and bit 16: “Cause Code: 16 bits (unsigned integer)” and “Cause Length: 16 bits (unsigned integer)”. §3.3.10.1 to §3.3.10.12 draw their causes in the same way. §3.3.10.13 draws the last one, Protocol Violation, with its bar one bit further to the right:

```
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
|         Cause Code = 13         |        Cause Length         |
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
/                    Additional Information                     /
\                                                               \
+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
```

**The problem.** By the drawing the code has 17 bits and the length 15. The first two bytes of a cause with 8 bytes would be `0006` with the lowest bit of the code in the third one, `80`. Who reads the first two bytes as the code, as §3.3.10 says, finds 6, “Unrecognized Chunk Type”. The bar should stand where it does in the other twelve.

**What the transcription does.** It has the 16 bits of §3.3.10 for both, by that sentence and not by the drawing: `Net.Sctp.ProtocolViolationCause`. That a sentence counts for more than a drawing is so for every text here (spec 069 DEC-10). The words of the text are not changed, so there is no correction.

**What the implementations do.** Not looked at. None of the packets that three browsers sent (`Net.Test.Sctp.packets_of_browsers`) has this cause.

**Known elsewhere.** The RFC Editor's list of Feb 12 2026 has no erratum about this place. We report nothing ourselves (spec 002 FR8).

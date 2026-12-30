# Plan: network protocols

Lane: network. Every text is taken whole, and what it says formally first (spec 002 FR18, spec 060 FR11, FR12): one reader for each notation, for all the RFCs at once, then the prose, unit by unit. A unit is a numbered section that says something of a format or a protocol, and `cargo xtask coverage "Network protocols"` counts them. Each task names the requirements it serves and what shows it.

**Where it is.** Of the 109 texts' 3,829 units, 73 are transcribed, 55 of them with every sentence that says what has to be done, and 139 are left out. The definitions of TLS's presentation language are read whole: 556 definitions in 32 texts, which are 190 types and 52 enumerations with 445 names. Three texts that have some are left out: RFC 8446 (DEC-6 of the spec), RFC 4346, since nobody here speaks TLS 1.1, and RFC 5054, whose SRP is written on TLS 1.1's structures and which neither a browser nor an API of Node reaches. HPKE's `KeyScheduleContext` (RFC 9180) is spec 063's. What waits for what, in units (one can wait for several things): sentences with MUST 1,686, SHOULD 1,118, MAY 778; definitions in words 792; tables 303; steps 240; formulas 229; examples 206; figures 179; productions of a grammar 118; structures of TLS's language 108; errata 79; QUIC's structures 67; layouts in bits 65.

What is generated only names the section that it is from, `see RFC 9846, 4.2.3`, so that it stays open until somebody writes all that it says: what a client checks, computes and answers. A list in `net-gen`, `whole.rs`, has the sections that somebody has read and that say nothing but how something is written. Only these are cited, and count.

## First the notations, each for all texts

1. **TLS's presentation language** (FR1, FR2, FR10): done. `crates/rfc-text` reads it (`presentation`), `net-gen` puts together what several RFCs say of one name, and writes for each definition a type and its codec. Shown by `theorem Net.codecs_round_trip`, by the messages and extensions that RFC 9001, RFC 5746, RFC 7627 and RFC 5077 print, and by the 135 messages that OpenSSL's client and server sent each other in twelve connections. `gen --check` changes each word, number, sign and line of what is read, 19,725 changes in all, and nobody misses one.
2. **QUIC's notation** (FR1, FR2, FR8, FR9): packets and frames of RFC 8999, 9000, 9001, 9113, 9114, 9204, 9221, 9297 and 9368, 67 structures, with the numbers of variable length. Fields that are parts of a byte are read in groups of whole bytes. What the notation leaves to prose (which field says how long another one is, and when an optional one is there) comes from the sentences, quoted.
3. **ABNF** (FR5 to FR7, FR13, FR14, FR16, FR18): 108 productions, with the lists of RFC 9110 5.6.1, and those that a text takes from another one. One parser that runs a grammar, and the theorem that it accepts what the grammar gives.
4. **Fields below a ruler of bits** (FR1, FR2, FR12, FR14, FR16): RFC 1035, 3711, 5764, 6455, 6891, 8489, 8656, 8832, 9260 and others, 63 layouts.
5. **Tables** (FR8, FR9 and each protocol): HPACK's Huffman code and static table, QPACK's static table, the registries of codes with their names, and the tables that say which frame or extension may stand where.
6. **Formulas and steps** (FR5, FR9, FR10): RFC 9002's pseudo-code, the key schedules of RFC 9846 7.1 and RFC 9001, HMAC and PRF of RFC 5246 5, ICE's priorities.

## Then the prose, one text after the other

In the order in which others build on them. Each unit is written with its sentences quoted beside it, its errata, and what a client has to do.

7. **HTTP** (FR5 to FR8): RFC 9110 (245), 9112 (57), 9111 (56) with 5861, 8246, 9213; 9651 (57), 7541 (56), 9113 (82), 9218 (26), 8441; authentication with 7617, 7616 (28), 6750, 4559 and NTLM; 7838, 8297, 8470, 9842 (24), No-Vary-Search.
8. **TLS and QUIC** (FR9, FR10, FR11): first how much a record may have, which stands in sentences and is no part of a codec: 2^14 bytes of content (RFC 9846 5.1, RFC 5246 6.2.1), 2^14 + 256 encrypted (RFC 9846 5.2), and in TLS 1.2 2^14 + 1024 compressed and 2^14 + 2048 encrypted (RFC 5246 6.2.2, 6.2.3). RFC 9846 (125) with 9849 (42), 9848, 8701, 8879, 9345, 8449, 7685, 7301, 6066, trust anchor identifiers (40), 10024 and ML-DSA; RFC 5246 (96) with 5746, 7627, 5077, 8422 (30), 5288, 5289, 7905, 7918; 9000 (190), 9001 (67), 9002 (66), 8999, 9221, 9287, 9368, 9369; 9114 (70), 9204 (61), 9297, 9220; certificates in use with 9525, 6962 and 9162 (70).
9. **Names, cookies, sockets, proxies** (FR12 to FR15, FR17): RFC 1035 (69), 1034 (51), 2308, 3596, 6891, 6761, 6724, 8305, 9460 (66), 8484; the two drafts of cookies (131); 6455 (71) with 7692's headers, 8441 and 9220; WebTransport's drafts; 1928, 1929 and proxy scripts.
10. **WebRTC's transports** (FR16): RFC 8489 (69), 8445 (107) with 8838, 6544, 7675; 8656 (73); 9147 (55) and 6347 (36) with 5764, 5761, 7983; 3711 (54) and 7714 (44); 9260 (148) with 8261, 8831, 8832; 8866 (58), 8839 (57), 8841, 8842, 8122, 9143 (64) and 9429 (83).

## Then what is measured

11. **Suites** (FR21): each when its protocol is there, HPACK's and QPACK's files first, then WPT's cookies, HTTP's cache tests, WebSocket's, and the traces of RFC 8448.
12. **Browsers' traffic** (FR19, FR22): what each profile sends, captured with its keys and compared.

## Decisions

The design is in the spec: how bytes are written (DEC-4), where what several RFCs define stands (DEC-5), and RFC 8446 (DEC-6).

## What this needs from others

- crypto: HKDF, HMAC, AEADs and signatures as functions of bytes, which are there; path validation (spec 063 FR4).
- compression: permessage-deflate and the bodies of `dcb` and `dcz`.
- RFC 8448 and the suites of FR21 as inputs, when their protocols are there.

**ID**: `069-network-protocols` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: net · **Builds on**: spec 014, spec 060, spec 062, spec 063

# Network protocols

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The network below Fetch: the bytes a browser sends and how it reads what comes back. Spec 020 treats a request as an effect and a response as a choice; this spec makes the browser's side of the protocols exact: HTTP's semantics and caching, HTTP/1.1, HTTP/2, HTTP/3 and QUIC, TLS 1.3 and certificate validation, DNS, WebSocket's protocol, WebRTC's transports and cookies. Servers stay choices, now at the level of bytes when a harness scripts one (DEC-2), and a browser's traffic can be checked against the semantics. A standalone sub-project (spec 060).

## Terms

- **Server model**: what servers send, as choices (spec 020 FR9); here it can be scripted as messages or as bytes.
- **Connection observation**: the bytes a connection sends, in order, with the step of each write (spec 001 FR3).

## Requirements

- **FR1 — HTTP semantics and caching.** HTTP's semantics (RFC 9110: methods, status codes, header fields, conditional and range requests, content negotiation and content codings through spec 062) and caching (RFC 9111: freshness, validation, `Vary`, invalidation), with each profile's cache keys and partitioning (spec 029 FR4), MUST decide what a fetch sends and whether a stored response answers it.
- **FR2 — HTTP versions.** HTTP/1.1 (RFC 9112), HTTP/2 (RFC 9113, with HPACK, RFC 7541) and HTTP/3 (RFC 9114, with QPACK, RFC 9204) over QUIC (RFC 9000, 9001 and 9002) MUST be modeled as the client's state machines and wire formats those define; connection reuse, prioritization (RFC 9218) and congestion control MUST be profile parameters, with timing as choices.
- **FR3 — TLS.** TLS 1.3 (RFC 8446) with its handshake, key schedule and record layer, the cipher suites, groups and extensions each profile offers, certificate path validation against each profile's trust store as data, and what each profile does with revocation and Certificate Transparency, MUST be exact, with the cryptography of spec 063 and randomness as choices.
- **FR4 — Names.** DNS (RFC 1035 and its successors), DNS over HTTPS (RFC 8484), SVCB and HTTPS records (RFC 9460) and Happy Eyeballs (RFC 8305) MUST decide which addresses a connection tries, with the resolver's answers as choices.
- **FR5 — WebSocket and WebTransport.** The WebSocket protocol (RFC 6455, with permessage-deflate, RFC 7692, and over HTTP/2, RFC 8441) and WebTransport over HTTP/3 MUST be exact on the wire, below spec 024 FR4's API.
- **FR6 — WebRTC transports.** ICE (RFC 8445), STUN, TURN, DTLS 1.2 and 1.3, SRTP, SCTP over DTLS for data channels, and JSEP's use of SDP (RFC 9429) MUST be modeled, with candidates and network paths as choices.
- **FR7 — Cookies.** Cookies as RFC 6265bis defines them (parsing, storage, `SameSite`, `Partitioned`, which cookies a request carries) MUST be exact, with each profile's partitioning (spec 029 FR4).
- **FR8 — Bytes as observations.** The bytes each connection sends MUST be an observation (spec 001 FR3), and a harness MAY script a server at the level of bytes, which the semantics then reads exactly.
- **FR9 — Conformance.** h2spec and the other public suites of the protocols, and WPT's `fetch`, `xhr`, `websockets`, `cookies` and `webtransport` through the browser environment, MUST run; `cargo xtask differential <browser> --net` MUST capture a browser's traffic against a scripted server and check it against the semantics under the browser's profile.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO caching_cases` (RFC 9111's rules, one case each) | unit |
| FR2 | `TODO suite net/h2spec`; `TODO hpack_qpack_vectors` | conformance, unit |
| FR3 | `TODO tls13_traces` (RFC 8448's example handshakes) | unit |
| FR4 | `TODO happy_eyeballs_cases` | unit |
| FR5 | `TODO suite wpt/websockets`; `TODO websocket_frames_cases` | conformance, unit |
| FR6 | `TODO ice_and_dtls_cases` | unit |
| FR7 | `TODO suite wpt/cookies` | conformance |
| FR8 | `TODO scripted_server_bytes_cases` | unit |
| FR9 | `TODO xtask differential chromium --net` | differential |

## Decision log

### DEC-1 — The protocols formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The protocols under Fetch are specified as state machines and wire formats, so the browser's side of them is exact. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Servers stay choices

What a server sends is outside the browser, so it stays a choice, now possibly given as bytes. Proofs about a page still hold for every server the harness allows. Coordinator's decision, Dec 28 2026.

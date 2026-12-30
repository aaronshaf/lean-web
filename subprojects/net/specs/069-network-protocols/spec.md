**ID**: `069-network-protocols` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: net · **Builds on**: spec 014, spec 020, spec 029, spec 060, spec 062, spec 063

# Network protocols

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The network below Fetch, from the client's side: what a browser or Node sends and how it reads what comes back. HTTP's semantics and caching; HTTP/1.1, HTTP/2 with HPACK, HTTP/3 with QPACK over QUIC; TLS 1.3 and 1.2 and how a client uses certificates; DNS with service bindings and Happy Eyeballs; cookies; WebSocket and WebTransport on the wire; WebRTC's transports (ICE, STUN, TURN, DTLS, SRTP, SCTP); proxies; compression dictionaries, early hints and alternative services. Each protocol is modeled as its RFC's state machines and wire formats, total and with named limits, so the bytes a page's requests put on each connection are exact, and a browser's traffic can be checked against what its profile allows. What servers, resolvers and the network do stays a choice (spec 020 FR9, spec 014), given as messages or as bytes (DEC-2); randomness (keys, nonces, masks, connection IDs) is a choice too. A standalone sub-project (spec 060); Fetch (spec 020) and the environments bind it.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12): RFCs are fixed (`latest = { fixed = … }`), drafts at the revision the pinned browsers cite.

- **HTTP semantics, RFC 9110:** §3 to §8 (resources, representations, messages, intermediaries, caches, identifiers, fields with their limits and common rules, message abstraction with framing, control data, header and trailer fields, routing and `Upgrade`, representation metadata and validators), §9 methods, §10 context fields, §11 authentication (with Basic, RFC 7617; Digest, RFC 7616; Bearer, RFC 6750; and NTLM, by Microsoft's MS-NLMP, and Negotiate, by RFC 4559, as the profiles that offer them have them), §12 content negotiation, §13 conditional requests and the order of their evaluation, §14 range requests and `multipart/byteranges`, §15 status codes (with `103 Early Hints`, RFC 8297), early data in HTTP (RFC 8470: `Early-Data` and status 425, where a profile sends early data), §16's registries; Structured Field Values, RFC 9651. The notation of its fields is ABNF (RFC 5234, with RFC 7405's strings), and their rules take others from the texts of addresses (RFC 3986), language tags and ranges (RFC 5646, RFC 4647) and mail (RFC 5322).
- **Caching, RFC 9111** (§3 storing, §4 constructing responses: keys with `Vary`, freshness with heuristics, validation, invalidation; §5 `Age`, `Cache-Control`, `Expires`, `Pragma`), RFC 5861 (`stale-while-revalidate`, `stale-if-error`), RFC 8246 (`immutable`), RFC 9213 (targeted cache control, which browsers ignore), and Fetch's use of the HTTP cache.
- **HTTP/1.1, RFC 9112** (message format and parsing, request and status lines, field parsing with obsolete folding, message body length, transfer codings with chunked, incomplete messages, connection management with persistence, concurrency, failures, tear-down, TLS initiation and closure), with Fetch's own HTTP/1 parsing rules.
- **HTTP/2, RFC 9113** (starting with ALPN, the preface, frames, streams and their states, flow control, error handling, every frame of §6, error codes, HTTP's mapping with pseudo-header fields, `CONNECT` and push, connection management and TLS features), **HPACK, RFC 7541**, **Extensible Prioritization, RFC 9218**, **Extended CONNECT, RFC 8441**.
- **QUIC:** RFC 8999 (invariants), RFC 9000 (streams, flow control, connections and connection IDs, version negotiation, handshake and transport parameters, address validation and tokens, migration and paths, termination with idle timeout, immediate close and stateless reset, error handling, packets and frames, packetization and acknowledgments, ECN, datagram size and path MTU discovery, variable-length integers, packet formats, transport parameter encoding, every frame type), RFC 9001 (TLS's use: carrying the handshake, packet and header protection, key updates, retry integrity), RFC 9002 (loss detection and congestion control), RFC 9221 (datagrams), RFC 9287 (greasing the QUIC bit), RFC 9368 and RFC 9369 (compatible version negotiation, QUIC version 2).
- **HTTP/3, RFC 9114** (discovery, connection setup and reuse, HTTP's mapping, closure, stream mapping, framing, errors), **QPACK, RFC 9204**, **HTTP datagrams and the capsule protocol, RFC 9297**, **WebSocket over HTTP/3, RFC 9220**.
- **TLS:** TLS 1.3, RFC 9846 (which replaces RFC 8446): presentation language, handshake (key exchange, every extension, server parameters, authentication with client certificates, early data, post-handshake messages), record protocol with padding and key-usage limits, alerts, key schedule, traffic keys and exporters, tickets and 0-RTT, backward compatibility and middlebox compatibility mode. TLS 1.2 as the texts that RFC 9846 obsoletes still define it: RFC 5246, RFC 8422 (ECDHE), RFC 7627 (extended master secret), RFC 5077 (session tickets), RFC 5746 (renegotiation indication), the suites of RFC 5288, RFC 5289 and RFC 7905 that each profile offers, and False Start (RFC 7918) where a profile uses it. Hybrid post-quantum key exchange, X25519MLKEM768 (RFC 10024), and ML-DSA signatures (draft-ietf-tls-mldsa at its pinned revision), with each profile's order from spec 063 FR7 and FR16. The extensions browsers send or accept: server name and status request (RFC 6066), ALPN (RFC 7301), signed certificate timestamps (RFC 6962), certificate compression (RFC 8879, through spec 062, with each profile's algorithms), GREASE (RFC 8701), padding (RFC 7685), record size limit (RFC 8449), delegated credentials (RFC 9345), application settings, trust anchor identifiers (draft-ietf-tls-trust-anchor-ids at its pinned revision), and Encrypted Client Hello (RFC 9849, with RFC 9848's `ech` parameter of HTTPS records). The cryptography, the key derivations of TLS, QUIC and SRTP included, is spec 063's (FR13 there).
- **How a client uses certificates:** service identity (RFC 9525), path validation and its policies (spec 063 FR4), fetching missing issuers from a certificate's `caIssuers` address where a profile does (a request on the wire that decides whether a path is found), each profile's static key pins, each profile's Certificate Transparency policy (RFC 6962 and RFC 9162), revocation as each profile does it, client certificates, and what a certificate error does (a blocked effect, and a user's choice to proceed where the browser allows one).
- **Names:** DNS as a stub resolver uses it (RFC 1034, RFC 1035, RFC 3596, RFC 6891, negative caching per RFC 2308), `localhost` and the special-use names (RFC 6761, and the URL Standard's), service bindings, RFC 9460 (client behavior, the HTTPS record with `alpn`, `no-default-alpn`, `port`, `ipv4hint`, `ipv6hint`, `ech`, `mandatory`), DNS over HTTPS (RFC 8484) where a profile uses it, default address selection (RFC 6724), and Happy Eyeballs (RFC 8305, and its successor draft where a profile has it).
- **Cookies:** RFC 6265bis at its pinned draft revision (syntax, the storage model, `Expires`, `Max-Age`, `Domain`, `Path`, `Secure`, `HttpOnly`, `SameSite`, the `__Secure-` and `__Host-` prefixes and those the draft adds, the retrieval algorithm with site for cookies, limits), and `Partitioned` (with spec 029 FR15).
- **WebSocket:** RFC 6455 (URIs, the client's opening handshake, framing with masking, fragmentation, control frames, close codes, the closing handshake, error handling), RFC 7692 (permessage-deflate, through spec 062 FR12), RFC 8441 and RFC 9220 (over HTTP/2 and HTTP/3).
- **WebTransport:** the IETF drafts of WebTransport over HTTP/3 (`webtrans-http3`, revision 17) and over HTTP/2 (`webtrans-http2`, revision 16), with capsules (RFC 9297).
- **WebRTC's transports:** ICE (RFC 8445, with trickle ICE, RFC 8838; ICE-TCP, RFC 6544; and mDNS host candidates at the draft revision browsers ship), STUN (RFC 8489), TURN (RFC 8656, over UDP, TCP and TLS), DTLS 1.2 (RFC 6347) and 1.3 (RFC 9147), DTLS-SRTP (RFC 5764) with SRTP (RFC 3711, RFC 7714), SCTP (RFC 9260) over DTLS (RFC 8261) with data channels and their establishment protocol (RFC 8831, RFC 8832) and the extensions of SCTP that these need, which all three browsers send: messages that are given up (RFC 3758, with the policies of RFC 7496), streams that begin anew when a channel is closed (RFC 6525), the parameter that says which chunks one knows (RFC 5061), the authentication of chunks that RFC 5061 asks for with every change of an address (RFC 4895), padding, with which RFC 8261 §6.2 finds out how large a packet may be (RFC 4820), and messages in turns (RFC 8260, in Firefox), JSEP (RFC 9429), SDP (RFC 8866) with the SDP of ICE, SCTP and DTLS (RFC 8839, RFC 8841, RFC 8842) and fingerprints (RFC 8122), and the other attributes that JSEP writes: `rtcp` (RFC 3605), `setup` (RFC 4145), `group` and `mid` (RFC 5888), `imageattr` (RFC 6236), encrypted extensions of a header (RFC 6904), `msid` (RFC 8830), `ssrc` and `ssrc-group` (RFC 5576), `rtcp-xr` (RFC 3611) and `rtcp-rsize` (RFC 5506), with the grammars of those whose media are spec 027's (RFC 4585, RFC 5104, RFC 8285, RFC 8851, RFC 8853) and the names of encodings (RFC 2978); BUNDLE (RFC 9143), RTP/RTCP multiplexing (RFC 5761), telling STUN, DTLS and SRTP apart on one port (RFC 7983), and consent freshness (RFC 7675). RTP's media and payload formats are spec 027's.
- **Compression dictionaries** (RFC 9842: `Use-As-Dictionary`, `Available-Dictionary`, `Dictionary-ID`, `dcb` and `dcz` through spec 062), **alternative services** (RFC 7838) and connection coalescing (RFC 9113 §9.1.1, RFC 9114 §3.3), with the origins that a server names itself (RFC 8336 in HTTP/2, which Firefox reads; RFC 9412 in HTTP/3, for which Chromium has a flag).
- **Proxies:** direct connection by default; HTTP proxies with `CONNECT`, SOCKS5 (RFC 1928, RFC 1929) and proxy auto-configuration scripts, whose `FindProxyForURL` runs on the JavaScript semantics with the PAC helper functions as each profile has them, all as profile parameters.
- **From the inventory of what browsers ship (spec 020 DEC-10):** the header fields that a browser reads beside those above: `Content-Disposition` (RFC 6266) and `Link` (RFC 8288), both with their values in other character sets (RFC 8187), `multipart/form-data` as a body (RFC 7578, on RFC 2183 and on RFC 2046, whose second-last section has the number that erratum 509 gives it), `Unencoded-Digest` (`httpbis-unencoded-digest`) with the Digest Fields that it is one of (RFC 9530) and HTTP Message Signatures (RFC 9421) where a profile checks integrity by them; and MHTML (RFC 2557, `multipart/related` by RFC 2387, `cid:` and `mid:` by RFC 2392), the form in which Chromium keeps a page as one file and opens it again.

## Terms

- **Server model**: what servers, resolvers and the network do, as choices (spec 020 FR9): responses as messages, or scripted bytes and datagrams; connection success, failure and timing; loss, reordering and duplication of datagrams within bounds the harness gives.
- **Connection observation**: the bytes a connection sends and receives, in order, with the step of each write: for TLS, the plaintext of each record with the record's framing, and the keys that the choices made (as a key log), so that a browser's encrypted traffic can be compared; for QUIC, each datagram with its decrypted packets (spec 001 FR3).
- **Stack**: the network implementation a profile's browser or runtime has: Chromium's own (with BoringSSL and its QUIC), Firefox's (with NSS and its QUIC), WebKit's on Linux (the system's HTTP library and TLS through the system's libraries), Node's (its HTTP parser, OpenSSL, its HTTP/2 and resolver libraries, and the `fetch` of its bundled client).

## Requirements

### Modeling

- **FR1 — Total state machines and wire formats.** Every protocol of the scope MUST be modeled as the state machines and wire formats its text defines, from the client's side: every message, frame and packet parsed and printed exactly with its error by name (the text's error code where it has one), every state transition the text allows and no other, total and structural, with every limit named and a parameter (spec 011 FR8): field sizes, header list sizes, frame and record sizes, stream and connection counts, table sizes, window sizes, redirects, retries, timeouts as steps.
- **FR2 — Codecs round-trip.** For every wire format, printing then parsing MUST give back the value, and parsing MUST accept exactly the encodings the text allows (with the leniencies a profile's stack has as rules, FR22); varints, Huffman coding, HPACK and QPACK representations, frames, packets, records and DNS messages included.
- **FR3 — Choices, not guesses.** What the server model, the resolver, the network or randomness decide MUST be choices (spec 014), and nothing about them MAY be assumed beyond what the harness's model allows; time MUST be steps with timers as events (spec 020 FR5).
- **FR4 — Bytes as observations.** The connection observation of every connection MUST be an observation (spec 001 FR3), and a harness MAY script a server at the level of bytes, which the semantics then reads exactly.

### HTTP

- **FR5 — Semantics.** Methods, status codes (redirects with the method rewriting of §15.4 and Fetch's), fields and their combination, content negotiation (each profile's `Accept`, `Accept-Encoding` and `Accept-Language`), conditional requests with §13.2's evaluation, ranges and `multipart/byteranges`, `Expect: 100-continue` as each profile does it, `103 Early Hints` with the `Link` preloads HTML takes from it, authentication (Basic, Digest with its algorithms, Bearer, NTLM and Negotiate where a profile offers them, the credentials as user choices) and content codings (spec 062 FR16) MUST be exact.
- **FR6 — Caching.** Storing (with incomplete responses and partial content combined), cache keys with `Vary` and each profile's partition key (spec 029 FR15), freshness with each profile's heuristic, validation with `ETag` and `Last-Modified`, invalidation by unsafe methods, every `Cache-Control` directive of RFC 9111, RFC 5861 and RFC 8246, `Age`, `Expires`, `Pragma`, and Fetch's cache modes MUST be exact; what a cache evicts and when MUST be a choice.
- **FR7 — HTTP/1.1.** Request serialization (each profile's header order and casing), response parsing with every rule of §2 to §8 and Fetch's HTTP/1 parsing (status lines, field lines, `Content-Length` and `Transfer-Encoding` with their conflicts, chunked with extensions and trailers, early closes), persistence and reuse, and each profile's limit of connections per host and in total MUST be exact.
- **FR8 — HTTP/2.** The preface and `SETTINGS` (each profile's values), every frame and its flags, stream states, flow control on streams and connection (each profile's window updates), priorities (RFC 9218's signals and each profile's use of RFC 9113's), pseudo-header fields in each profile's order, `CONNECT` and Extended `CONNECT`, push as each profile refuses or accepts it, `GOAWAY` and retries, and HPACK (the static and dynamic tables, Huffman, each profile's indexing choices) MUST be exact.
- **FR9 — QUIC and HTTP/3.** Version negotiation (version 1, version 2, compatible negotiation), the handshake through TLS 1.3 with transport parameters (each profile's), packet and header protection, connection IDs, tokens and address validation, path validation and migration, idle timeout, close and stateless reset, streams and flow control, acknowledgment generation, loss detection and congestion control (each profile's controller as its parameter, RFC 9002's as the reference), datagrams, path MTU discovery, the spin bit and greasing; HTTP/3's discovery by `Alt-Svc` and HTTPS records, control and QPACK streams, every frame, settings, priorities, closure and errors; QPACK's encoder and decoder streams with each profile's table choices; and HTTP datagrams with capsules, MUST be exact.

### Security of connections and names

- **FR10 — TLS.** The ClientHello each profile sends (versions, cipher suites, groups with key shares, X25519MLKEM768 among them where the profile offers it, signature algorithms with ML-DSA where accepted, every extension in that profile's order, or in a random order where the browser shuffles them, GREASE values, trust anchor identifiers, certificate compression algorithms, ECH or its GREASE), the handshake state machines of TLS 1.3 and TLS 1.2 with every alert, client certificates (the server's request, the certificate as the user's choice, none included, and the signature with its key, spec 063), the key schedule and record protection, padding, key updates, tickets and resumption (TLS 1.2's session tickets too), 0-RTT and early data where a profile uses them, False Start where a profile uses it, certificate compression and the exporters QUIC and WebRTC use, MUST be exact, with randomness and the server's choices as choices.
- **FR11 — Certificates in use.** Service identity matching (RFC 9525) with each profile's rules, path validation (spec 063 FR4) against the profile's anchors at the run's chosen time, fetching missing issuers from `caIssuers` addresses where a profile does (as request effects whose answers are choices), the profile's static key pins with its enforcement, the profile's Certificate Transparency policy with SCTs from the handshake, stapled OCSP or the certificate, its revocation mechanism (sets of revoked certificates sent to the browser, CRLite, OCSP) as data or choices, and what a failure does (a blocked effect of spec 029 FR3; where the browser offers to proceed, the user's choice) MUST be exact.
- **FR12 — Names and addresses.** The stub resolver's queries and their answers as choices, caching with TTLs and negative caching, `localhost` and special-use names, HTTPS and SVCB records with their parameters (which decide ALPN, ports, address hints and ECH), DNS over HTTPS where a profile has it, address sorting (RFC 6724) and Happy Eyeballs with each profile's delays MUST decide which addresses a connection tries and in what order.

### Cookies, sockets and transports

- **FR13 — Cookies.** Parsing `Set-Cookie` with every attribute and its limits, the storage model with eviction as the draft and each profile say, `SameSite` with each profile's default when it is absent, the prefixes, `Partitioned`, the retrieval algorithm (which cookies a request carries, in which order), the site for cookies of each request (spec 020), and `document.cookie`'s and the Cookie Store API's views (spec 024) MUST be exact.
- **FR14 — WebSocket.** The opening handshake (the key a choice, the accept value checked, extensions and subprotocols negotiated), framing with a masking key chosen for each frame, fragmentation, control frames, close codes and the closing handshake, permessage-deflate with its parameters, and WebSocket over HTTP/2 and HTTP/3 MUST be exact, below spec 024 FR4's API.
- **FR15 — WebTransport.** Session establishment by Extended `CONNECT`, bidirectional and unidirectional streams, datagrams, capsules, flow control, draining and closing, over HTTP/3 and over HTTP/2, MUST follow the pinned drafts, below spec 024 FR4's API.
- **FR16 — WebRTC's transports.** ICE gathering (host candidates, with mDNS names where the profile hides addresses; server-reflexive and relayed candidates through STUN and TURN), pairing and connectivity checks, nomination, trickle and restart; DTLS's handshake with fingerprints from SDP; SRTP keys from DTLS-SRTP; SCTP over DTLS with the data channel establishment protocol, ordered and unordered, reliable and partially reliable channels; JSEP's offer and answer with SDP and BUNDLE, demultiplexing by RFC 7983, and consent freshness, MUST be exact below spec 024 FR4's API, with network paths and timing as choices.

### The rest

- **FR17 — Proxies.** A profile's proxy configuration (direct by default; an HTTP proxy with `CONNECT`; SOCKS5; a PAC script run on the JavaScript semantics with the PAC functions of that profile) MUST decide each connection's route, with proxy authentication as user choices.
- **FR18 — Dictionaries, alternatives, coalescing.** Compression dictionary transport (storing a response as a dictionary by `Use-As-Dictionary`, matching, `Available-Dictionary`, decoding by spec 062), `Alt-Svc` with its cache, and connection coalescing by each profile's rules (certificate and address conditions) MUST be exact.
- **FR19 — Profiles.** Each browser and Node profile MUST pin its stack and set every parameter this spec names to what that stack does, checked by running it with its traffic captured (FR21): default headers and their order, HTTP/2 settings and windows, pseudo-header order, QUIC transport parameters and congestion controller, the ClientHello, connection limits, the resolver and Happy Eyeballs delays, DoH, cookie defaults and limits, cache heuristics, proxy defaults. Where a stack is taken from the system it runs on (WebKit on Linux takes its HTTP library, its TLS and its resolver from there), the profile MUST pin that system's packages too, or its results are not a profile.
- **FR20 — Order of work.** *(review)* Phase 1 (spec 006 M21): FR1 to FR7, FR10 to FR14. Phase 2: FR8, FR9, FR17, FR18. Phase 3: FR15, FR16. Until a protocol is on `main`, Fetch and the environments MUST answer at the level above it, as spec 020 FR9 does (a response as a choice), never with invented bytes. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR21 — Conformance and comparison.** These MUST run under spec 004 with expectations: WPT's `fetch/http-cache`, `fetch/connection-pool`, `fetch/h1-parsing`, `fetch/content-length`, `fetch/content-encoding`, `fetch/compression-dictionary`, `fetch/range`, `fetch/stale-while-revalidate`, `cookies`, `websockets` and `webtransport`, and the transport tests of `webrtc` (spec 027 runs its media tests), through the browser environment; the HTTP cache tests of `http-tests/cache-tests`; the Autobahn test suite's client cases for WebSocket; the client role of the QUIC interop runner's test cases; `http2jp/hpack-test-case`; the QPACK interop files of `qpackers/qifs`; the example traces of RFC 8448, RFC 9001's appendix A, RFC 7541's appendix C and RFC 9204's examples; the `limbo` and `pkits` slices of spec 063 FR6's suite `crypto/x509` (path validation and names); and BoringSSL's TLS test suite through a shim, for the client cases. `cargo xtask differential <browser> --net` MUST capture a browser's traffic (with its TLS key log) against scripted servers on generated pages and compare it with the semantics under the browser's profile, protocol by protocol.
- **FR22 — Where stacks leave the text.** Each stack's leniencies and departures (fields it accepts that RFC 9112 forbids, frames it tolerates, limits it imposes) MUST be rules of its profile, each with a line in the sub-project's README (clause, what it says, what each stack does, the test), and each departure from a text's MUST in DIFFERENCES.md under vjeux's rule (spec 002 FR1); the reference profile follows the texts.
- **FR23 — Theorems.** These MUST be proved:
  - `codecs_round_trip`: FR2's round trip, for varints, Huffman coding, HPACK, QPACK, HTTP/2 frames, QUIC frames and packets, TLS records and handshake messages, DNS messages and WebSocket frames;
  - `h2_states_respected` and `quic_states_respected`: no frame is sent or accepted in a stream state where its text forbids it;
  - `flow_control_respected`: no endpoint sends past the window the peer gave, on a stream or a connection;
  - `secure_cookies_never_cleartext`: a cookie with `Secure` is never sent on an unencrypted connection;
  - `strict_cookies_same_site`: a cookie with `SameSite=Strict` is never sent on a cross-site request;
  - `no_store_never_reused`: a response with `no-store` is never served from the cache;
  - `client_frames_masked`: every WebSocket frame a client sends is masked;
  - `tls13_traces`: the key schedule and messages compute RFC 8448's traces exactly.

## The shape in Lean

```lean
namespace Net

abbrev Bytes := ByteArray

/-- How the values of a type are written, with the proofs that what is written is read back and that nothing else is read (DEC-4). -/
structure Codec (α : Type) where
  write : α → Except Fault Bytes
  read : Bytes → (pos : Nat) → Except Fault (α × Nat)
  read_write : …
  write_read : …

/-- A protocol's endpoint as a state machine: what it does on an event, with the bytes and effects it emits. -/
structure Machine (σ ε : Type) where
  step : σ → Event → Except ε (σ × List Output)

namespace Http
  structure Field where (name : String) (value : Bytes)
  structure Request where (method : String) (target : Url) (fields : List Field) (body : Body)
  structure Response where (status : Nat) (fields : List Field) (body : Body) (trailers : List Field)
end Http

namespace Http2
  inductive Frame where
    | data (stream : Nat) (endStream : Bool) (payload : Bytes) (padding : Nat)
    | headers (stream : Nat) (block : Bytes) (endStream endHeaders : Bool) (priority : Option Priority) (padding : Nat)
    | priority (stream : Nat) (p : Priority) | rstStream (stream : Nat) (code : ErrorCode)
    | settings (ack : Bool) (params : List (Nat × Nat)) | pushPromise (stream promised : Nat) (block : Bytes) (endHeaders : Bool) (padding : Nat)
    | ping (ack : Bool) (opaque : UInt64) | goaway (last : Nat) (code : ErrorCode) (debug : Bytes)
    | windowUpdate (stream : Nat) (increment : Nat) | continuation (stream : Nat) (block : Bytes) (endHeaders : Bool)
    | unknown (type flags : UInt8) (stream : Nat) (payload : Bytes)
  def Frame.parse : Bytes → Limits → Except Error (Frame × Nat)
  def Frame.print : Frame → Bytes
  theorem round_trip (f : Frame) (l : Limits) : f.WithinLimits l → Frame.parse f.print l = .ok (f, f.print.size)
end Http2

namespace Hpack  def encode : Table → Choices → List Http.Field → Table × Bytes  def decode : Table → Bytes → Except Error (Table × List Http.Field)  end Hpack
namespace Quic   inductive Frame | …  structure Connection | …  end Quic
namespace Tls13  structure ClientHello where …  def ClientHello.codec : Codec ClientHello  end Tls13
namespace Tls    structure ExtensionType where …  def client : Profile → Machine ClientState Alert  end Tls
namespace Dns    structure Message where …  end Dns
namespace Cookies
  structure Cookie where (name value domain path : String) (expiry : Option Time) (secure httpOnly hostOnly persistent partitioned : Bool) (sameSite : SameSite) (partitionKey : Option Site)
  def store : Profile → Store → Url → SetCookie → Store
  def retrieve : Profile → Store → Request → List Cookie
end Cookies
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | the reader of TLS's language: `everything_of_the_language_is_read_and_printed`, `what_is_not_the_language_is_refused`, `definitions_are_found_where_they_stand`, `some_lines_have_no_order`, `definitions_that_are_dropped_are_told`, and what is made of it: `what_several_texts_define_is_put_together`, `texts_that_contradict_each_other_are_refused`, `copies_can_have_another_name`, `versions_share_what_is_the_same`, `a_structure_is_a_type_and_its_codec`, `what_has_no_form_is_refused`, `lines_can_be_rows`, `sentences_add_to_structures`; the reader of QUIC's notation: `fields_of_packets_are_read_and_printed`, `structures_go_over_empty_lines`, `other_lines_are_no_fields_of_packets`, `sentences_say_what_a_field_is`, and what is made of it: `a_packet_is_what_it_says`, `lengths_say_where_a_field_ends`, `frames_are_one_type`, `every_frame_says_its_type`, `a_field_can_be_that_of_another_structure`, `what_several_texts_draw_stands_once`, `names_have_their_numbers_from_sentences`, `capsules_are_one_type`, `what_nobody_can_read_is_refused`, `names_of_packets_are_types`; the reader of fields below a ruler of bits: `fields_have_the_bits_between_their_bars`, `boxes_have_several_forms`, `fields_can_share_a_line`, `numbered_fields_are_groups`, `what_stands_at_no_bit_is_refused`, `changes_of_drawings_are_noticed`; and what is made of them: `drawings_are_structures`, `lengths_can_count_everything`, `structures_can_have_padding`, `sentences_correct_a_drawing`; `examples_can_stand_behind_what_nobody_reads`; for all of them `xtask gen --check`; the corrections: `sections_can_have_the_same_words`, `what_a_correction_needs_is_there`, `quotations_of_documents_are_found`, `corrections_of_network_protocols_have_a_page_and_an_entry`; `Net.Test.faults_say_where_they_are`, `Net.Test.messages_that_nobody_knows`, `Net.Test.long_lists_are_read_and_written`, `Net.Test.values_without_bytes_are_refused`, `Net.Test.Quic.faults_in_frames`, `Net.Test.Http.faults_in_frames_of_http2`, `Net.Test.Http.faults_in_capsules_of_webtransport`, `Net.Test.Http.longest_message_of_webtransport`, `Net.Test.Sctp.faults_in_chunks`; `TODO every_error_has_a_name` (each protocol); `TODO limits_are_parameters` | unit, integration |
| FR2 | `theorem Net.codecs_round_trip`, `theorem Net.wholes_round_trip`, `theorem Net.Codec.write_injective`; the messages that the texts of TLS print: `Net.Test.client_hello_of_rfc9001`, `Net.Test.server_hello_of_rfc9001`, `Net.Test.messages_of_rfc9001_are_written_again`, `Net.Test.labels_of_rfc9001`, `Net.Test.extensions_that_texts_print`; byte by byte: `Net.Test.server_key_exchange_of_an_elliptic_curve`, `Net.Test.extensions_of_tls12_can_be_absent`, `Net.Test.parts_of_a_message_of_dtls`, `Net.Test.other_versions_of_an_ech_config`; what stands in sentences: `Net.Test.key_exchanges_that_a_note_adds`, `Net.Test.messages_of_dtls_are_those_of_tls`; what a real stack sends: `Net.Test.OpenSsl.messages_of_openssl`; the numbers, packets and frames that the texts of QUIC print: `printed_values_are_read`, `Net.Test.Quic.numbers_of_rfc9000`, `Net.Test.Quic.largest_numbers`, `Net.Test.Quic.client_packet_of_rfc9001`, `Net.Test.Quic.transport_parameters_of_rfc9001`, `Net.Test.Quic.server_payload_of_rfc9001`, `Net.Test.Quic.retry_packet_of_rfc9001`, `Net.Test.Quic.samples_of_rfc9001`, `Net.Test.Quic.short_packet_of_rfc9001`; byte by byte: `Net.Test.Quic.last_frames_can_be_open`, `Net.Test.Quic.addresses_have_connection_ids`, `Net.Test.Http.settings_of_http2`, `Net.Test.Http.headers_with_padding_and_priority`, `Net.Test.Http.frames_that_nobody_knows`, `Net.Test.Http.frames_of_http3`, `Net.Test.Http.capsules_and_datagrams`, `Net.Test.Http.origins_of_http3`, `Net.Test.Http.capsules_of_webtransport`, `Net.Test.Http.context_of_an_exporter`, `Net.Test.Sctp.acknowledgement_of_rfc9260`, `Net.Test.Sctp.padding_of_the_last_parameter`, `Net.Test.Sctp.parameters_in_parameters`, `Net.Test.Sctp.heartbeats_have_several_parameters`; what is written as text: the reader of ABNF: `rules_are_read_and_printed`, `rules_stand_among_others`, `what_is_no_rule_of_abnf_is_refused`, `rules_are_found_where_they_stand`, `rules_that_are_dropped_are_told`, `rules_say_which_errata_they_have`, and what is made of it: `names_stand_for_rules_of_other_texts`, `rules_can_stand_in_themselves`, `rules_give_something`, `rules_that_differ_are_refused`, `lists_are_for_who_writes_or_reads`, `white_space_is_where_the_words_are`, with `xtask gen --check`; `theorem Net.Abnf.find_isSome`, `theorem Net.Abnf.find_gives`, `theorem Net.Abnf.accepts_iff`, and what the texts show, by their own grammars: `shown_texts_are_read`, `examples_can_be_lines_of_a_paragraph`, `Net.Test.Grammar.rules_of_abnf`, `Net.Test.Grammar.no_rules_of_abnf`, `Net.Test.Grammar.uris_of_rfc3986`, `Net.Test.Grammar.lists_of_rfc9110`, `Net.Test.Grammar.fields_of_rfc9110`, `Net.Test.Grammar.comments_in_comments`, `Net.Test.Grammar.rules_in_themselves`, `Net.Test.Grammar.names_of_rfc1035`, `Net.Test.Grammar.requests_of_rfc9112`, `Net.Test.Grammar.directives_of_caches`, `Net.Test.Grammar.fields_of_other_texts`, `Net.Test.Grammar.dispositions_of_rfc6266`, `Net.Test.Grammar.links_of_rfc8288`, `Net.Test.Grammar.description_of_rfc8866`, `Net.Test.Grammar.attributes_of_descriptions`; what three browsers send: `Net.Test.Browsers.handshakes_of_dtls12`, `Net.Test.Browsers.hellos_of_dtls13`, `Net.Test.Browsers.hellos_have_extensions`, `Net.Test.Browsers.hellos_of_tls`, `Net.Test.Browsers.descriptions_of_browsers`, `Net.Test.Browsers.wrong_descriptions`, `Net.Test.Browsers.candidates_of_browsers`, `Net.Test.Sctp.packets_of_browsers`, `Net.Test.Sctp.channels_of_browsers`, `Net.Test.Sctp.extensions_of_browsers`, `Net.Test.Sctp.ends_of_browsers` | proof, unit |
| FR3 | `TODO no_hidden_randomness` (every random value is a choice) | unit |
| FR4 | `TODO scripted_server_bytes_cases` | unit |
| FR5 | `TODO suite wpt/fetch/range`, `TODO suite wpt/fetch/content-encoding`; `TODO conditional_request_order_cases` | conformance, unit |
| FR6 | `TODO suite http-tests/cache-tests`, `TODO suite wpt/fetch/http-cache`, `TODO suite wpt/fetch/stale-while-revalidate` | conformance |
| FR7 | `TODO suite wpt/fetch/h1-parsing`, `TODO suite wpt/fetch/content-length`, `TODO suite wpt/fetch/connection-pool` | conformance |
| FR8 | `TODO suite net/hpack-test-case`; `TODO h2_frames_cases` | conformance, unit |
| FR9 | `TODO suite net/qifs`; `TODO quic_interop_client_cases`; `TODO rfc9001_appendix_a` | conformance, unit |
| FR10 | `pairs_of_bytes_are_numbers` (the codes of cipher suites); `TODO theorem Net.tls13_traces`; `TODO bogo_client_cases` | proof, conformance |
| FR11 | `TODO suite crypto/x509` (its `limbo` and `pkits` slices); `TODO certificate_errors_are_blocked_effects` | conformance, unit |
| FR12 | `TODO happy_eyeballs_cases`; `TODO svcb_rfc9460_appendix_d` | unit |
| FR13 | `TODO suite wpt/cookies`; `TODO theorem Net.secure_cookies_never_cleartext`, `TODO theorem Net.strict_cookies_same_site` | conformance, proof |
| FR14 | `TODO suite wpt/websockets`; `TODO autobahn_client_cases`; `TODO theorem Net.client_frames_masked` | conformance, proof |
| FR15 | `TODO suite wpt/webtransport` | conformance |
| FR16 | `TODO suite wpt/webrtc` (transport tests); `TODO ice_dtls_sctp_cases` | conformance, unit |
| FR17 | `TODO pac_script_cases` | unit |
| FR18 | `TODO suite wpt/fetch/compression-dictionary`; `TODO coalescing_cases` | conformance, unit |
| FR19 | `TODO xtask differential chromium --net`, `TODO xtask differential firefox --net`, `TODO xtask differential webkit --net` | differential |
| FR20 | `review: phase 1 on main before phase 2; no invented bytes above a missing protocol` | review |
| FR21 | `TODO xtask conformance wpt` (FR21's directories); `TODO xtask differential chromium --net` | conformance, differential |
| FR22 | `TODO stack_rules_match_their_stacks` (each README line, against each stack) | differential |
| FR23 | `theorem Net.codecs_round_trip`, `theorem Net.wholes_round_trip`, `TODO theorem Net.h2_states_respected`, `TODO theorem Net.quic_states_respected`, `TODO theorem Net.flow_control_respected`, `TODO theorem Net.secure_cookies_never_cleartext`, `TODO theorem Net.strict_cookies_same_site`, `TODO theorem Net.no_store_never_reused`, `TODO theorem Net.client_frames_masked`, `TODO theorem Net.tls13_traces` | proof |

## Decision log

### DEC-1 — The protocols formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The protocols under Fetch are specified as state machines and wire formats, so the browser's side of them is exact. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Servers stay choices

What a server sends is outside the browser, so it stays a choice, now possibly given as bytes. Proofs about a page still hold for every server the harness allows. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, every protocol a browser speaks

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every RFC and draft that a browser's network stack speaks, from each text's own table of contents: HTTP's semantics, caching and three versions with their header compression, QUIC with its extensions, TLS 1.3 (RFC 9846, which the crypto lane found replaced RFC 8446 in July 2026) and TLS 1.2 with the extensions browsers send, certificates in use, DNS with service bindings and Happy Eyeballs, cookies, WebSocket, WebTransport, WebRTC's transports, proxies with PAC scripts, compression dictionaries, early hints and alternative services; the conformance suites a client can run (h2spec, which tests servers, is replaced by suites with client cases); and what each stack pins, with WebKit's system libraries on Linux. Coordinator's decision, Dec 28 2026.

### DEC-4 — One way to write bytes, which brings its proofs

TLS's presentation language, QUIC's notation and the fields below a ruler of bits all say which values stand one after the other, how long each is, and which one decides what follows. So each of them becomes the same small library, `lean/Net/Wire/`: a `Codec` writes the values of a type and reads them, a `Whole` does it where something else says where the bytes end, and each piece they are put together from has the proofs that what is written is read back and that only what would be written is read. A message has its proofs as soon as its text is read, and nobody proves anything for one message (FR2, FR23's `codecs_round_trip`).

It follows that a value has one string of bytes. Where a text leaves a choice, as QUIC does with how many bytes a number has and HPACK with Huffman's code, the value says which one was made. Bytes that a stack reads though its text forbids them (FR22) are for a codec beside that of the text. The first of these is generated: where TLS gives a field one value for ever, `codec` has that value and no other, and `received` reads what others may have put there, since TLS lets a server be asked by clients that did. Proposed by the network lane, Dec 30 2026.

### DEC-5 — What several RFCs define together stands once

An RFC that adds to TLS states an enumeration or a variant of another one again, with its own elements in it: `HandshakeType`, `ExtensionType`, `Handshake`. The generator puts all of them together, names every RFC and section where one stands, and refuses two that contradict each other. The codes of all versions are in `Net.Tls`, because they are the same registries, and so is a structure that TLS 1.2 and TLS 1.3 define in the same words; what differs is in `Net.Tls12`, `Net.Tls13`, `Net.Dtls12` and `Net.Dtls13`. The names are those of the RFCs. What an RFC says of a structure in a sentence is put in with that sentence: that DTLS has the messages of TLS but for three changes, or that a signature can be one that TLS defines. What a text gets wrong is corrected as spec 010 FR7 asks, with a page and an entry in DIFFERENCES.md, but only where Lean would do something else otherwise. Where an appendix has a structure once more with another name in it, the section that defines it has the name, everything else of the copy has to be the same, and a line in Lean says which name differs. Where a type is misspelled and a sentence says what the field is, the sentence gives it. Such a place has a page all the same. Proposed by the network lane, Dec 30 2026; that these are no corrections is the coordinator's decision of that day.

### DEC-6 — RFC 8446, which RFC 9846 replaced, is left out

RFC 9846 is TLS 1.3 since July 2026, says of itself that it obsoletes RFC 8446, and has in its §1.2 what changed. So TLS 1.3 is read there, and nothing is taken from the older text. The RFCs that extend TLS 1.3 cite that one by its number and sections; what is meant is what RFC 9846 has in its place. Proposed by the network lane, Dec 30 2026.

### DEC-7 — What a packet of QUIC says of its own

QUIC's notation draws packets and frames, and says of itself that it is there "to summarize, not define" them (RFC 9000 1.3): which field has the length of another one, when an optional field is there, and what a bit means stands in sentences. So `net-gen` has a list of these sentences, `packets/sentences.txt`, each with what it says of a field in a few words that a program can read. Each is found in its text word for word, and quoted where Lean has the field. A field of which nobody says what is needed is refused.

In Lean a packet has what it says of its own. Two kinds of fields are not there: one that always has the same value, and one that follows from the others, as a flag that says whether a field is there, or a length with a fixed number of bits. A number of variable length is there even when the others give its value, because how many bytes it takes is the sender's choice; it has the shortest form when nobody says otherwise. Up to 32 bits a field is a number, one bit is a `Bool`, and more are bytes. All frames of a protocol are one type, `Frame`, and one of a type that nobody knows is read as its bytes in HTTP/2 and HTTP/3, and refused in QUIC, where nobody can say where it ends.

Some frames of QUIC go to the end of their packet, so only the last one can be such a frame: `lean/Net/Wire/Part.lean` has the values that are open at their end, with the same two proofs as every other codec. Proposed by the network lane, Dec 30 2026.

### DEC-8 — A grammar is a value, and one function reads by it

Fields of HTTP, addresses and the description of a session are defined by rules in ABNF. Each rule is a value of one small type in Lean, `Abnf`, with the name that its text gives it, and what it means is one relation, `Abnf.Gives`: which bytes are a text of the rule, and which other rules are found in them. One function, `Abnf.find`, finds them. It is proved that it finds something for exactly those bytes that the grammar gives (`find_isSome`), and nothing that it does not give (`find_gives`). So nobody writes a parser for a field, and nobody proves anything for one. Its sets of positions are the bits of a number, so that bytes of one kind take a few steps, however many they are.

What the notation leaves open is decided once:

- Where a grammar can read the same bytes in several ways, the first of several elements that has all the bytes is meant, and of elements one after the other each has as many as it can. RFC 3986 says so for itself (§3.2.2, §B).
- How deep a rule may stand in itself, as a comment in a comment, is a limit that whoever reads gives. One that does is found there with its name, like any other.
- A rule that is one byte of several, as `tchar` is, is a set of bytes and has no name: nothing is found by it, and whoever asks for its texts gets no answer instead of an empty list.
- A rule has to give something. The generator refuses one that needs itself in every alternative, and takes what is meant by words from another text than the one that says them.
- A list is another one for who writes it and for who reads it (RFC 9110 5.6.1), so a rule that has one takes a `Side`.
- A name that a text takes from another one is that rule itself. Where the text says so in words, `<host, see [URI], Section 3.2.2>`, its list of references says which text is meant, and that section has to have the rule. Where the other text was replaced, the rule of the new one is taken: RFC 9110, 9111 and 9112 for RFC 2616, 7230 and 7234, RFC 8187 for RFC 5987, RFC 8866 for RFC 4566.
- RFC 6455, RFC 4559 and RFC 6266 are written by the rules of RFC 2616, in which white space can stand between any two words and no rule says it. The generator writes it down, with RFC 9110's `OWS` beside a separator and `RWS` between two words, and refuses a rule in which it can't say where a word ends.
- A rule that a text has twice, in its section and in an appendix with all rules, has to give the same in both.
- A rule that a verified erratum corrects is read with it, and its comment names the erratum instead of showing the lines: they are the RFC Editor's then.

A frame of WebSocket is drawn by such rules too, whose values are bits (RFC 6455 5.2): it comes with the fields below a ruler of bits. Proposed by the network lane, Dec 30 2026.

### DEC-9 — What the texts of mail, tags and encodings have beside these rules is left out

Three texts are here for the rules that others take from them, and most of what they say is about something else:

- How a message of mail looks, with its dates and its fields (RFC 5322, 2, 3.3, 3.5, 3.6, 4.3, 4.5, A and B).
- The registry of language subtags, how it is kept, and how one gets into it (RFC 5646, 3, 5 and B).
- How an encoding is registered (RFC 2978, 2.1, 2.2, 2.4, 2.5, 2.6, 2.7, 3, 4 and 5).

Proposed by the network lane, Dec 30 2026.

### DEC-10 — What is drawn below a ruler of bits is read as a packet

SCTP, STUN, DNS and others draw their fields as boxes below the numbers of the bits. A bar stands at a bit, or the drawing is refused, so how many bits a field has is counted. Fields with numbers, `Gap Ack Block #1 Start` to `#N End`, are a group that is there several times, and a number that the drawing names itself, `= N` or `= 16 + 2 * N`, is held to it. What comes out is what QUIC's notation gives, and everything behind it is the same (DEC-7): the sentences, the types, the proofs.

The texts give their drawings no names, so `packets/drawings.txt` gives each one: a chunk of SCTP is called as its section is. A sentence is stronger than a drawing: where RFC 9260 §3.3.10.13 draws 17 bits and 15, and its §3.3.10 says 16 for both, it is 16. Where a drawing shows 32 bits for a field that its text calls a parameter, it is a parameter.

A length of SCTP counts itself and what is before it, so its field has the whole chunk in it and is not in Lean. Bytes that only fill up to a multiple of four are there, `Padded`, for who reads has to ignore what they are, and those behind the last parameter of a chunk can be missing (RFC 9260 §3.2). A chunk, a parameter or a cause of a type that nobody knows is its bytes. Proposed by the network lane, Dec 30 2026.

# The ClientHello of DTLS 1.2 without extensions

**Clause**: RFC 6347, January 2012, §4.2.1 and §4.3.2, beside §4.2.

**What the text says.** §4.2.1 begins with “DTLS therefore modifies the ClientHello message to add the cookie value.” and defines all of the message again:

```
struct {
  ProtocolVersion client_version;
  Random random;
  SessionID session_id;
  opaque cookie<0..2^8-1>;                             // New field
  CipherSuite cipher_suites<2..2^16-1>;
  CompressionMethod compression_methods<1..2^8-1>;
} ClientHello;
```

§4.3.2 has the same structure. §4.2 names three changes, the cookie, the header of a message and the timers, and goes on: “With these exceptions, the DTLS message formats, flows, and logic are the same as those of TLS 1.2.”

**The problem.** The ClientHello of TLS 1.2 ends with its extensions (RFC 5246 §7.4.1.2), and this one ends before them. No other sentence takes them out, and it is none of the three changes. By the structure, a ClientHello with extensions has bytes behind its end and cannot be read. It should end as that of TLS 1.2 does: with a list of extensions, or with nothing.

**A message.** `dtls12` in `subprojects/net/lean/Net/Test/OpenSslMessages.lean` is a connection of OpenSSL's client and server. Its first ClientHello has 178 bytes. The structure describes 86 of them, which end with `0100`, the list of compression methods. Behind that are `005a` and 90 bytes of extensions, `000e 0007 0004 0001 0007 00` among them, which is `use_srtp`: the keys of WebRTC's media come from it (RFC 5764).

**What the transcription does.** The generator reads both sections with erratum 3917 (`corrections.txt` of RFC 6347): `Net.Dtls12.ClientHello` has `extensions`, which may be absent. `Net.Test.messages_of_dtls_are_those_of_tls` has a message with one, `Net.Test.OpenSsl.messages_of_openssl` reads and writes all 14 messages of that connection, and `Net.Test.Browsers.handshakes_of_dtls12` those of three browsers.

**What the implementations do.** All of them send extensions, on Dec 30 2026. OpenSSL 3.5.9 has them in both its ClientHellos, and its server answers `use_srtp`. So do Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 for WebRTC (`subprojects/net/lean/Net/Test/BrowserMessages.lean`): their ClientHellos of 1,413, 225 and 191 bytes have 1,343, 165 and 121 bytes of them, `use_srtp` in each, and as servers they answer it to one that only speaks DTLS 1.2. Between themselves they speak DTLS 1.3, whose ClientHello has extensions in its own text (RFC 9147 §5.3).

**Known elsewhere.** Erratum 3917 of the RFC Editor is about this place, and is reported, of Mar 14 2014. We report nothing ourselves (spec 002 FR8).

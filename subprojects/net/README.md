# Network protocols

The network below Fetch: the bytes that a browser sends, and how it reads what comes back. HTTP/1.1, 2 and 3, QUIC, TLS, DNS, WebSocket, the transports of WebRTC, and cookies.

**What is here so far:** the messages of TLS and DTLS, 1.2 and 1.3, with those of the RFCs that add to them, Encrypted Client Hello and Certificate Transparency among them; and the packets and frames of QUIC, HTTP/2 and HTTP/3. They are made from the RFCs' own definitions when you build. Nothing connects to anything yet.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Net`. Each block below is a whole file, and `-- …` has what a command prints.

**Each message is a type, and has a `codec`** that writes its values as bytes and reads them. The names are those of the RFCs:

```lean
import Compression.Bytes
import Net.Gen.Tls.Tls13
open Net Net.Tls

open Compression (hex)

-- the key that a client offers for a key exchange (RFC 9846, 4.3.8)
def share : Tls13.KeyShareEntry := { group := .x25519, key_exchange := hex "9370 b2c9" }

#eval Tls13.KeyShareEntry.codec.write share
-- Except.ok hex "001d 0004 9370 b2c9"

#eval Tls13.KeyShareEntry.codec.parse (hex "001d 0004 9370 b2c9")
-- Except.ok { group := .x25519, key_exchange := hex "9370 b2c9" }

-- a message with everything around it: 32 bytes of hash, and certificates that are X.509's
def message := hex "0800 000e 000c 0010 0008 0006 0568 7474 7031"
#eval (Tls13.Handshake.codec 32 .X509).parse message
-- Except.ok { msg_type := .encrypted_extensions,
--   variant := Net.Tls13.Handshake.Variant.encrypted_extensions
--                { extensions := [{ extension_type := .application_layer_protocol_negotiation,
--                                   extension_data := hex "0006 0568 7474 7031" }] } }
```

`Net.Tls` has what the versions of TLS share, first of all their codes; `Net.Tls12`, `Net.Tls13`, `Net.Dtls12` and `Net.Dtls13` have the messages of a version, `Net.Ech` those of Encrypted Client Hello, and `Net.Ct` and `Net.Ct2` those of Certificate Transparency. What a message needs to know from elsewhere, such as the length of a hash, is an argument.

**Packets and frames are the same:** `Net.Quic`, `Net.Http2` and `Net.Http3` have them, each with one type `Frame` for all of its frames, and `Net.Http` has capsules. What always has the same value, or follows from the rest, is not in the type:

```lean
import Compression.Bytes
import Net.Gen.Packets.Http2
import Net.Gen.Packets.Quic
open Net

open Compression (hex)

-- two settings that a client sends in HTTP/2 (RFC 9113, 6.5)
#eval Http2.Frame.codec.parse (hex "00000c 04 00 00000000 0002 00000000 0004 00600000")
-- Except.ok (Net.Http2.Frame.settings
--   { unused_flags := 0,
--     ack_flag := false,
--     reserved := false,
--     setting := [{ identifier := 2, value := 0 }, { identifier := 4, value := 6291456 }] })

-- how much more a stream may send, in as few bytes as QUIC needs for the numbers (RFC 9000, 19.10)
def more : Quic.Frame := .max_stream_data { stream_id := 4, maximum_stream_data := 1048576 }
#eval Quic.PacketPayload.codec.write { frame := [.ping {}, more] }
-- Except.ok hex "0111 0480 1000 00"

-- the last frame of a packet can go to its end without saying how long it is (RFC 9000, 19.8)
#eval Quic.PacketPayload.codec.parse (hex "01 0804 6869")
-- Except.ok { frame := [Net.Quic.Frame.ping {  },
--             Net.Quic.Frame.stream
--               { fin := false, stream_id := 4, offset := none, stream_data := hex "6869", length := none }] }
```

**What is wrong has a name and a place,** when bytes are read and when they are written: the fields that it is in, and for bytes the one with which it begins.

```lean
import Compression.Bytes
import Net.Gen.Tls.Tls13
open Net Net.Tls

open Compression (hex)

-- the bytes end in the middle of the key
#eval Tls13.KeyShareEntry.codec.parse (hex "001d 0004 9370 b2")
-- Except.error { wrong := Net.Wrong.short, path := ["key_exchange"], pos := some 4 }

-- a byte more than the message has
#eval Tls13.KeyUpdate.codec.parse (hex "0000")
-- Except.error { wrong := Net.Wrong.excess, path := [], pos := some 1 }

-- a key without bytes is none: `opaque key_exchange<1..2^16-1>`
#eval Tls13.KeyShareEntry.codec.write { group := .x25519, key_exchange := .empty }
-- Except.error { wrong := Net.Wrong.length, path := ["key_exchange"], pos := none }

-- what others send can have another version where the RFC has a fixed one, so `received` reads that too
def record := hex "17 0301 0002 0102"
#eval Tls13.TLSCiphertext.codec.parse record
-- Except.error { wrong := Net.Wrong.value, path := ["legacy_record_version"], pos := some 1 }
#eval Tls13.TLSCiphertext.received.parse record
-- Except.ok { opaque_type := .application_data, legacy_record_version := 769, encrypted_record := hex "0102" }
```

**In a proof of your own:** a codec brings the proof that what it writes is read back, and that it reads nothing else. That holds for every message, so a proof about one needs a line:

```lean
import Net.Gen.Tls.Tls13
open Net

-- Two messages that are written as the same bytes are the same message.
example (n : Nat) (type : Tls.CertificateType) {a b : Tls13.Handshake} {bytes : Bytes}
    (ha : (Tls13.Handshake.codec n type).write a = .ok bytes) (hb : (Tls13.Handshake.codec n type).write b = .ok bytes) : a = b :=
  Codec.write_injective _ ha hb
```

**Not there yet:** everything else: what is done with a message, keys and records, the other protocols. The [plan](specs/069-network-protocols/plan.md) says in which order they come.

## What is where

- [Spec 069](specs/069-network-protocols/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Net/` is its library, `Net`. It may import `Compression` and `Crypto`, and Lean's own library. `lean/Net/Wire/` has how values become bytes, and `lean/Net/Gen/` what is generated from the RFCs.
- `crates/net-gen` reads the RFCs and generates it, `spec-data/` has the licenses and the corrections of what is read, and `tests/` will have its own cases and what its suites are expected to do.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Net
cargo xtask full-check --cycle --sub-project net
```

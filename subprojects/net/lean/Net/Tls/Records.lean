import Net.Tls.Keys

/-!
# The records of TLS 1.3

RFC 9846, 5: what goes out is cut into records, protected and padded, and what comes is taken apart again. A direction has its
keys and the number of its next record; nothing here knows of a handshake.
-/

namespace Net.Tls13

open Crypto

/-- An error that ends the connection, by the alert that says so (RFC 9846, 6.2). -/
abbrev Failure := Tls.AlertDescription

/-- The most bytes of content that a record has: "carrying data in chunks of 2^14 bytes or less" (RFC 9846, 5.1). -/
def largestContent : Nat := 2 ^ 14

/-- The most bytes of an encrypted record: "The length MUST NOT exceed 2^14 + 256 bytes" (RFC 9846, 5.2). -/
def largestEncrypted : Nat := 2 ^ 14 + 256



/-! ## The bytes of a record -/

/-- A record as it stands in the stream: its type, the version that nobody goes by, and what it has. -/
structure RawRecord where
  type : Tls.ContentType
  version : ProtocolVersion
  body : Bytes
deriving DecidableEq, Repr

/-- The five bytes in front of a record: they are the additional data of its protection, "additional_data =
TLSCiphertext.opaque_type || TLSCiphertext.legacy_record_version || TLSCiphertext.length" (RFC 9846, 5.2). -/
def recordHeader (type : Tls.ContentType) (version : ProtocolVersion) (length : Nat) : Bytes :=
  ⟨#[type.value.toUInt8, (version / 256).toUInt8, version.toUInt8, (length / 256).toUInt8, length.toUInt8]⟩

/-- The bytes of a record. -/
def RawRecord.write (own : RawRecord) : Bytes :=
  recordHeader own.type own.version own.body.size ++ own.body

/-- The record that some bytes begin with, and how many bytes it has; `none` when it is not whole yet. "An endpoint that
receives a record that exceeds this length MUST terminate the connection with a "record_overflow" alert", which is said before
the rest of it is there: 2^14 bytes without protection, and 2^14 + 256 with it (RFC 9846, 5.1 and 5.2). The version "is
deprecated and MUST be ignored for all purposes" (RFC 9846, 5.1). But that of a protected record "MAY be validated to match the
fixed constant value" (RFC 9846, E), and "[i]mplementations SHOULD NOT accept any records with a version less than 0x0300 (but
may inadvertently do so if the record version number is ignored completely)" (RFC 9846, E.5): `takesVersion` is a stack's
choice. -/
def readRecord (isProtected : Bool) (takesVersion : (isProtected : Bool) → ProtocolVersion → Bool) (bytes : Bytes) :
    Option (Except Failure RawRecord × Nat) := do
  guard (5 ≤ bytes.size)
  let at_ (i : Nat) := (bytes[i]?.getD 0).toNat
  let type : Tls.ContentType := ⟨at_ 0⟩
  let version := at_ 1 * 256 + at_ 2
  let length := at_ 3 * 256 + at_ 4
  if (if isProtected && type == .application_data then largestEncrypted else largestContent) < length then
    return (.error .record_overflow, 5 + length)
  if !takesVersion (isProtected && type != .change_cipher_spec) version then return (.error .protocol_version, 5 + length)
  guard (5 + length ≤ bytes.size)
  return (.ok { type, version, body := bytes.extract 5 (5 + length) }, 5 + length)

/-! ## Protection -/

/-- One direction under a key: "A 64-bit sequence number is maintained separately for reading and writing records", which "is
set to zero at the beginning of a connection and whenever the key is changed" (RFC 9846, 5.3). -/
structure Direction where
  suite : Suite
  keys : TrafficKeys
  /-- The secret that the keys come from, for the next ones (RFC 9846, 7.2). -/
  secret : Bytes
  /-- The number of the next record. -/
  sequence : Nat := 0
  /-- How many times the keys were changed by `KeyUpdate`: "sending implementations MUST NOT allow the epoch -- and hence the
  number of key updates -- to exceed 2^48-1" (RFC 9846, 4.7.3). -/
  updates : Nat := 0

/-- A direction from its secret (RFC 9846, 7.3). -/
def Direction.of (suite : Suite) (secret : Bytes) (updates : Nat := 0) : Option Direction := do
  return { suite, keys := ← TrafficKeys.of suite secret, secret, updates }

/-- With the next generation of its keys (RFC 9846, 7.2): the old ones are not there any more. -/
def Direction.next (own : Direction) : Option Direction := do
  Direction.of own.suite (← nextTrafficSecret own.suite.hash own.secret) (own.updates + 1)

/-- The nonce of a record: "The 64-bit record sequence number is encoded in network byte order and padded to the left with zeros
to iv_length", and "[t]he padded sequence number is XORed with either the static client_write_iv or server_write_iv" (RFC 9846,
5.3). -/
def nonceOf (iv : Bytes) (sequence : Nat) : Bytes :=
  let padded := ofNatBE iv.size sequence
  ⟨(iv.data.zip padded.data).map fun (a, b) => a ^^^ b⟩

/-- The next record with this content, protected: its type goes inside, with `padding` zeros behind it, and outside every record
is `application_data` with version 0x0303 (RFC 9846, 5.2). `none` when the content with its type and padding is larger than 2^14
+ 1 bytes: "The presence of padding does not change the overall record size limitations" (RFC 9846, 5.4); `limit` is what
`record_size_limit` leaves, which counts the same bytes (RFC 9846, 5.4). `none` too when the number of the record would wrap
(RFC 9846, 5.3), or when a handshake message or an alert would be empty: "Implementations MUST NOT send Handshake and Alert
records that have a zero-length TLSInnerPlaintext.content" (RFC 9846, 5.4). -/
def Direction.seal (own : Direction) (type : Tls.ContentType) (content : Bytes) (padding : Nat := 0) (limit : Nat :=
  largestContent + 1) :
    Option (Direction × Bytes) := do
  guard (content.size + 1 + padding ≤ min limit (largestContent + 1) && own.sequence < 2 ^ 64)
  guard (content.size != 0 || type == .application_data)
  let algorithm ← own.suite.aead own.keys.key
  let inner := (content.push type.value.toUInt8) ++ ⟨Array.replicate padding 0⟩
  let header := recordHeader .application_data 0x0303 (inner.size + algorithm.tagSize)
  let encrypted ← algorithm.encrypt (nonceOf own.keys.iv own.sequence) inner header
  return ({ own with sequence := own.sequence + 1 }, header ++ encrypted)

/-- What a protected record has: "the receiving implementation scans the field from the end toward the beginning until it finds
a non-zero octet. This non-zero octet is the content type of the message", and "MUST limit their scanning to the cleartext
returned from the AEAD decryption"; "[i]f a receiving implementation does not find a non-zero octet in the cleartext, it MUST
terminate the connection with an "unexpected_message" alert" (RFC 9846, 5.4). -/
def innerOf (cleartext : Bytes) : Option (Tls.ContentType × Bytes) :=
  go cleartext.size
where
  go : Nat → Option (Tls.ContentType × Bytes)
    | 0 => none
    | n + 1 => match cleartext[n]?.getD 0 with
      | 0 => go n
      | type => some (⟨type.toNat⟩, cleartext.extract 0 n)

/-- A record that came, without its protection. "If the decryption fails, the receiver MUST terminate the connection with a
"bad_record_mac" alert" (RFC 9846, 5.2), whatever the reason is: "TLS uses a uniform "bad_record_mac" alert for all decryption
errors" (RFC 9846, F.4). More than 2^14 bytes of content are an overflow (RFC 9846, 6.2), and more than our `record_size_limit`,
`limit`, too. Its number is the next one, so a record that came before, or out of order, does not open (RFC 9846, F.2). -/
def Direction.unseal (own : Direction) (record : RawRecord) (limit : Nat := largestContent + 1) :
    Except Failure (Direction × Tls.ContentType × Bytes) := do
  let opened := do
    guard (own.sequence < 2 ^ 64)
    let algorithm ← own.suite.aead own.keys.key
    algorithm.decrypt (nonceOf own.keys.iv own.sequence) record.body (recordHeader record.type record.version record.body.size)
  let some cleartext := opened | throw .bad_record_mac
  if min limit (largestContent + 1) < cleartext.size then throw .record_overflow
  let some (type, content) := innerOf cleartext | throw .unexpected_message
  return ({ own with sequence := own.sequence + 1 }, type, content)

/-- Whether the keys of a direction have to change before its next record: "Implementations MUST either close the connection or
do a key update as described in Section 4.7.3 prior to reaching these limits" (RFC 9846, 5.5), and "[i]f a TLS implementation
would need to wrap a sequence number, it MUST either rekey (Section 4.7.3) or terminate the connection" (RFC 9846, 5.3). One
record is left for the `KeyUpdate` itself. What the peer sends is not held to it: "Receiving implementations SHOULD NOT enforce
these limits". -/
def Direction.isSpent (own : Direction) : Bool :=
  own.suite.mostRecords ≤ own.sequence + 1

/-! ## Without protection -/

/-- Pieces of at most so many bytes, none of them empty. -/
def fragments (most : Nat) (bytes : Bytes) : List Bytes :=
  go bytes.size bytes
where
  go : Nat → Bytes → List Bytes
    | 0, _ => []
    | fuel + 1, own => if own.size = 0 then [] else if most = 0 || own.size ≤ most then [own]
      else own.extract 0 most :: go fuel (own.extract most own.size)

/-- Handshake messages, alerts or the byte of `change_cipher_spec` in records without protection: "TLSPlaintext structures are
written directly onto the wire" (RFC 9846, 5.1), cut where they are longer than one. `version` is 0x0303 but for the first
ClientHello, "where it MAY also be 0x0301 for compatibility purposes", which "a record containing an initial ClientHello SHOULD
have" (RFC 9846, 5.1). Application data never go out so: "Application Data records MUST NOT be written to the wire unprotected"
(RFC 9846, 5.1). -/
def plainRecords (type : Tls.ContentType) (bytes : Bytes) (version : ProtocolVersion := 0x0303) (most : Nat := largestContent) :
    Option Bytes := do
  guard (type != .application_data)
  return (fragments (min most largestContent) bytes).foldl (fun out body => out ++
    RawRecord.write { type, version, body }) .empty

end Net.Tls13

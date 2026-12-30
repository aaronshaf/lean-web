import Compression.Bytes
import Net.Gen.Tls.Dtls12
import Net.Gen.Tls.Tls13
import Net.Test.OpenSslMessages

/-!
# Messages that OpenSSL sends

Every message of `Net.Test.OpenSslMessages` is read and written again, byte for byte, and so is every record of DTLS that is not
encrypted. Lean's evaluator does it. That what is read is written as it was needs no run, for it is a theorem
(`Net.codecs_round_trip`); what a real stack adds is that these bytes are read.
-/

namespace Net.Test.OpenSsl

open Net.Tls

/-- Whether bytes are a value, and are written again as they were. -/
def comesBack {α : Type} (c : Codec α) (bytes : Bytes) : Bool :=
  match c.parse bytes with
  | .error _ => false
  | .ok a => match c.write a with
    | .error _ => false
    | .ok again => again == bytes

/-- Whether a message of DTLS 1.2 comes back, and what it carries is read as one of the messages that have a structure. -/
def isMessageOfDtls12 (c : Connection) (bytes : Bytes) : Bool :=
  comesBack Dtls12.Handshake.codec bytes && match Dtls12.Handshake.codec.parse bytes with
    | .error _ => false
    | .ok message =>
      match (Dtls12.Handshake.Body.codec c.exchange message.msg_type .explicit c.signature 12).parse message.fragment with
      | .ok (.other _) | .error _ => false
      | .ok _ => true

/-- Whether a message comes back. Finished has 12 bytes in TLS 1.2, and 48 where the hash is SHA-384, as in the connections of TLS 1.3
here. -/
def isRead (c : Connection) (type : ContentType) (bytes : Bytes) : Bool :=
  match type, c.version with
  | .change_cipher_spec, _ => comesBack Tls12.ChangeCipherSpec.codec bytes
  | .alert, _ => comesBack Alert.codec bytes
  | _, .tls12 => comesBack (Tls12.Handshake.codec c.exchange .explicit c.signature 12) bytes
  | _, .tls13 => comesBack (Tls13.Handshake.codec 48 .X509) bytes
  | _, .dtls12 => isMessageOfDtls12 c bytes

/-- Whether a record can be read here: the length in its header is that of the message, and not that of what it is encrypted as. -/
def isPlain (header bytes : Bytes) : Bool :=
  !header.isEmpty && Crypto.toNatBE (header.extract 11 13) == bytes.size

/-- The messages that do not come back, or whose record does not. -/
def wrong : List String :=
  connections.flatMap fun c => (c.messages.filter fun message =>
    match Compression.hex? message.header, Compression.hex? message.bytes with
    | some header, some bytes =>
      !isRead c message.type bytes || isPlain header bytes && !comesBack Dtls12.DTLSPlaintext.codec (header ++ bytes)
    | _, _ => true).map (·.name)

/-- spec 069 FR2: the 135 messages of twelve connections come back, and the 11 records of DTLS that are not encrypted. -/
def messages_of_openssl : Bool :=
  let messages := connections.flatMap (·.messages)
  let records := messages.filter fun message =>
    isPlain ((Compression.hex? message.header).getD .empty) ((Compression.hex? message.bytes).getD .empty)
  connections.length == 12 && messages.length == 135 && records.length == 11 && wrong.isEmpty

#guard messages_of_openssl

end Net.Test.OpenSsl

import Net.Gen.Tls.Dtls12
import Net.Gen.Tls.Dtls13
import Net.Gen.Tls.Ech
import Net.Gen.Tls.Tls12
import Net.Test.Tls

/-!
# Tests of single messages of TLS and DTLS

Messages that are written here byte by byte, what sentences of the texts say of them, and what is said of bytes that are none.
-/

namespace Net.Test

open Net.Tls

open Compression (hex)

/-- spec 069 FR2: a ServerKeyExchange of TLS 1.2 with an elliptic curve (RFC 8422, 5.4), byte by byte. -/
theorem server_key_exchange_of_an_elliptic_curve :
    let params : Tls12.ServerECDHParams := {
      curve_params := { curve_type := .named_curve, variant := .named_curve .x25519 }
      «public» := { point := hex "a1a2 a3" } }
    let message : Tls12.Handshake := {
      msg_type := .server_key_exchange
      body := .server_key_exchange (.ec_diffie_hellman params
        (.ecdsa { algorithm := { hash := .sha256, signature := .ecdsa }, signature := hex "b1b2" })) }
    let codec := Tls12.Handshake.codec .ec_diffie_hellman .explicit .ecdsa 12
    (codec.write message).toOption = some (hex "0c 00000d 03 001d 03 a1a2a3 0403 0002 b1b2") ∧
    read? codec (hex "0c 00000d 03 001d 03 a1a2a3 0403 0002 b1b2") = some message := by
  decide +kernel

/-- spec 069 FR2: the signature of the key exchange with an RSA certificate, which RFC 8422, 5.4 only names, and none for one without
a certificate. -/
theorem key_exchanges_that_a_note_adds :
    let params : Tls12.ServerECDHParams := {
      curve_params := { curve_type := .named_curve, variant := .named_curve .x25519 }
      «public» := { point := hex "a1a2 a3" } }
    let read (signature : SignatureAlgorithm) := read? (Tls12.ServerKeyExchange.codec .ec_diffie_hellman signature)
    read .rsa (hex "03 001d 03 a1a2a3 0804 0002 b1b2") =
      some (.ec_diffie_hellman params (.rsa { algorithm := { hash := .Intrinsic, signature := ⟨4⟩ }, signature := hex "b1b2" })) ∧
    read .anonymous (hex "03 001d 03 a1a2a3") = some (.ec_diffie_hellman params .anonymous) := by
  decide +kernel

/-- spec 069 FR2: a ClientHello of TLS 1.2 can end before its extensions: "The presence of extensions can be detected by
determining whether there are bytes following the compression_methods" (RFC 5246, 7.4.1.2). -/
theorem extensions_of_tls12_can_be_absent :
    let hello (extensions : String) (h := by decide +kernel) : Bytes :=
      hex "0303 00000000 00000000000000000000000000000000000000000000000000000000 00 0002 002f 01 00" ++ hex extensions h
    let read (bytes : Bytes) := (Tls12.ClientHello.codec.parse bytes).toOption.map (·.extensions)
    read (hello "") = some none ∧ read (hello "0000") = some (some []) ∧ read (hello "0004 0017 0000") =
      some (some [{ extension_type := .extended_master_secret, extension_data := .empty }]) := by
  decide +kernel

/-- spec 069 FR1: what is wrong has a name, and says where: the fields that it is in, the outermost first, and the byte with which
what is wrong begins. -/
theorem faults_say_where_they_are :
    let codec := Tls13.Handshake.codec 32 .X509
    let fault (bytes : Bytes) := fault? (codec.parse bytes)
    -- The message says that it has 6 bytes, and the random value of the ClientHello has 32.
    fault (hex "0100 0006 0303 0102 0304") = some ⟨.short, ["value", "random"], some 6⟩ ∧
    -- `legacy_version` always has the same value, and who sends another one is still read by `received`.
    fault (hex "0100 0002 0301") = some ⟨.value, ["value", "legacy_version"], some 4⟩ ∧
    fault? ((Tls13.Handshake.received 32 .X509).parse (hex "0100 0002 0301")) = some ⟨.short, ["value", "random"], some 6⟩ ∧
    -- A KeyUpdate has one byte.
    fault (hex "1800 0002 0000") = some ⟨.excess, [], some 5⟩ ∧
    fault (hex "1800 0000") = some ⟨.short, ["value", "request_update"], some 4⟩ ∧
    fault (hex "1800 0001 0000") = some ⟨.excess, [], some 5⟩ ∧
    -- Nobody writes a number that has no room.
    fault? (codec.write { msg_type := ⟨256⟩, variant := .other .empty }) = some ⟨.value, ["msg_type"], none⟩ := by
  decide +kernel

/-- spec 069 FR1: a message of a type that has no structure is read as its bytes, and so is one of an elder version. -/
theorem messages_that_nobody_knows :
    let codec := Tls13.Handshake.codec 32 .X509
    read? codec (hex "6300 0002 0102") = some { msg_type := ⟨0x63⟩, variant := .other (hex "0102") } ∧
    read? codec (hex "0e00 0000") = some { msg_type := .server_hello_done_RESERVED, variant := .other .empty } ∧
    -- But not by the wrong name.
    fault? (codec.write { msg_type := .finished, variant := .other (hex "0102") }) = some ⟨.value, [], none⟩ := by
  decide +kernel

/-- spec 069 FR2: what DTLS has of TLS without writing it down: the extensions of a ClientHello, which RFC 6347 leaves out, messages that
other RFCs add, and the ServerHello of DTLS 1.3, with a version of its own (RFC 9147, 5.4). -/
theorem messages_of_dtls_are_those_of_tls :
    let hello := hex "fefd 00000000 00000000000000000000000000000000000000000000000000000000 00 01 c1 0002 002f 01 00 0004 0017 0000"
    let body := Dtls12.Handshake.Body.codec .ec_diffie_hellman
    (match (body .client_hello .explicit .rsa 12).parse hello with
      | .ok (.client_hello hello) => some (hello.cookie, hello.extensions.map (·.map (·.extension_type)))
      | _ => none) = some (hex "c1", some [.extended_master_secret]) ∧
    ((body .session_ticket .explicit .rsa 12).parse (hex "0000 0e10 0002 a1a2")).toOption =
      some (.session_ticket { ticket_lifetime_hint := 3600, ticket := hex "a1a2" }) ∧
    ((Dtls13.DTLSHandshake.Body.codec 32 .X509 .compressed_certificate).parse (hex "0002 000003 000002 a1a2")).toOption =
      some (.compressed_certificate {
        algorithm := .brotli, uncompressed_length := 3, compressed_certificate_message := hex "a1a2" }) ∧
    ({ random := .empty, legacy_session_id_echo := .empty, cipher_suite := .TLS_AES_128_GCM_SHA256
       extensions := [] } : Dtls13.ServerHello).legacy_version = 0xfefd := by
  decide +kernel

/-- spec 069 FR2: a message of DTLS can come in parts, each with the length of all of it and its place in that (RFC 9147, 5.5).
-/
theorem parts_of_a_message_of_dtls :
    read? Dtls13.DTLSHandshake.codec (hex "18 000001 0002 000000 000001 00") =
      some { msg_type := .key_update, length := 1, message_seq := 2, fragment_offset := 0, fragment := hex "00" } ∧
    ((Dtls13.DTLSHandshake.Body.codec 32 .X509 .key_update).parse (hex "00")).toOption =
      some (.key_update { request_update := .update_not_requested }) := by
  decide +kernel

/-- spec 069 FR2: an ECHConfig of another version than the one that is known is read as its bytes (RFC 9849, 4). -/
theorem other_versions_of_an_ech_config :
    read? Ech.ECHConfigList.codec (hex "0006 1234 0002 0102") =
      some [{ version := 0x1234, variant := .other (hex "0102") }] := by
  decide +kernel

end Net.Test

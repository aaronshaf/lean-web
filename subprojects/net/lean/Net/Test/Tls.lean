import Net.Gen.Examples.Rfc9001
import Net.Gen.Tls.Dtls13
import Net.Gen.Tls.Ech
import Net.Gen.Tls.Tls12

/-!
# Tests of the structures of TLS

Messages that the texts print, read and written again, and what is said of bytes that are none.
-/

namespace Net.Test

open Net.Tls Net.Examples.Rfc9001

open Compression (hex)

deriving instance DecidableEq for Except

/-- What is read, when all bytes are a value. -/
def read? {α : Type} (c : Codec α) (bytes : Bytes) : Option α := (c.parse bytes).toOption

/-- What is wrong with the bytes. -/
def fault? {α β : Type} : Except β α → Option β
  | .ok _ => none
  | .error fault => some fault

/-- The bytes from this one on. -/
def from' (bytes : Bytes) (start : Nat) : Bytes := bytes.extract start bytes.size

/-- What the extensions of the ClientHello in RFC 9001, A.2 have in them, but for the last one, which is QUIC's. -/
def contents : List (ExtensionType × Except Fault Bytes) := [
  (.server_name,
    ServerNameList.codec.write { server_name_list := [{ name_type := .host_name, name := .host_name "example.com".toUTF8 }] }),
  (.renegotiation_info, RenegotiationInfo.codec.write { renegotiated_connection := .empty }),
  (.supported_groups, Tls13.NamedGroupList.codec.write { named_group_list := [.x25519, .secp256r1, .secp384r1] }),
  (.application_layer_protocol_negotiation, ProtocolNameList.codec.write { protocol_name_list := ["alpn".toUTF8] }),
  (.status_request, CertificateStatusRequest.codec.write
    { status_type := .ocsp, request := .ocsp { responder_id_list := [], request_extensions := .empty } }),
  (.key_share, Tls13.KeyShareClientHello.codec.write { client_shares := [{ group := .x25519
                                                                           key_exchange := hex "
    9370 b2c9 caa4 7fba baf4 559f edba 753d e171 fa71 f50f 1ce1 5d43 e994 ec74 d748" }] }),
  (.supported_versions, (Tls13.SupportedVersions.codec .client_hello).write (.client_hello [0x0304])),
  (.signature_algorithms, Tls13.SignatureSchemeList.codec.write { supported_signature_algorithms := [
    .ecdsa_secp256r1_sha256, .ecdsa_secp384r1_sha384, .ecdsa_secp521r1_sha512, .ecdsa_sha1, .rsa_pss_rsae_sha256,
    .rsa_pss_rsae_sha384, .rsa_pss_rsae_sha512] }),
  (.psk_key_exchange_modes, Tls13.PskKeyExchangeModes.codec.write { ke_modes := [.psk_dhe_ke] }),
  (.record_size_limit, RecordSizeLimit.codec.write 0x4001)]

/-- The message in the CRYPTO frame of RFC 9001, A.2. -/
def clientHello : Tls13.Handshake :=
  { msg_type := .client_hello
    variant := .client_hello {
      random := hex "ebf8 fa56 f129 39b9 584a 3896 472e c40b b863 cfd3 e868 04fe 3a47 f06a 2b69 484c"
      legacy_session_id := .empty
      cipher_suites := [.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384]
      legacy_compression_methods := hex "00"
      extensions := [
        ⟨.server_name, hex "000e 0000 0b65 7861 6d70 6c65 2e63 6f6d"⟩,
        ⟨.renegotiation_info, hex "00"⟩,
        ⟨.supported_groups, hex "0006 001d 0017 0018"⟩,
        ⟨.application_layer_protocol_negotiation, hex "0005 0461 6c70 6e"⟩,
        ⟨.status_request, hex "0100 0000 00"⟩,
        ⟨.key_share, hex "0024 001d 0020 9370 b2c9 caa4 7fba baf4 559f edba 753d e171 fa71 f50f 1ce1 5d43 e994 ec74 d748"⟩,
        ⟨.supported_versions, hex "0203 04"⟩,
        ⟨.signature_algorithms, hex "000e 0403 0503 0603 0203 0804 0805 0806"⟩,
        ⟨.psk_key_exchange_modes, hex "0101"⟩,
        ⟨.record_size_limit, hex "4001"⟩,
        ⟨.quic_transport_parameters, hex "0408 ffff ffff ffff ffff 0504 8000 ffff 0704 8000 ffff 0801 1001 0480 0075 3009 0110
          0f08 8394 c8f0 3e51 5708 0604 8000 ffff"⟩] } }

/-- spec 069 FR2: the ClientHello in the CRYPTO frame of RFC 9001, A.2, behind the four bytes of the frame. -/
theorem client_hello_of_rfc9001 :
    (Tls13.Handshake.codec 32 .X509).parse (from' client_initial_payload 4) = .ok clientHello := by
  decide +kernel

/-- spec 069 FR2: and what is in its extensions. -/
theorem extensions_of_rfc9001 :
    (match clientHello.variant with
      | .client_hello hello => hello.extensions.dropLast.map fun e => (e.extension_type, Except.ok e.extension_data)
      | _ => []) = contents := by
  decide +kernel

/-- spec 069 FR2: the ServerHello in the CRYPTO frame of RFC 9001, A.3, behind an ACK frame and the four bytes of its own. -/
theorem server_hello_of_rfc9001 :
    (Tls13.Handshake.codec 32 .X509).parse (from' server_initial_payload 9) = .ok {
      msg_type := .server_hello
      variant := .server_hello {
        random := hex "eefc e7f7 b37b a1d1 632e 9667 7825 ddf7 3988 cfc7 9825 df56 6dc5 430b 9a04 5a12"
        legacy_session_id_echo := .empty
        cipher_suite := .TLS_AES_128_GCM_SHA256
        extensions := [
          ⟨.key_share, hex "001d 0020 9d3c 940d 8969 0b84 d08a 6099 3c14 4eca 684d 1081 287c 834d 5311 bcf3 2bb9 da1a"⟩,
          ⟨.supported_versions, hex "0304"⟩] } } := by
  decide +kernel

/-- spec 069 FR2: the ClientHello is written as it was read, which needs no other run: that is so for every codec. -/
theorem messages_of_rfc9001_are_written_again :
    (Tls13.Handshake.codec 32 .X509).write clientHello = .ok (from' client_initial_payload 4) :=
  (codecs_round_trip _ _ _).mpr client_hello_of_rfc9001

/-- spec 069 FR2: the labels of RFC 9001, A.1, which are what `HKDF-Expand-Label` gives to `HKDF-Expand`. -/
theorem labels_of_rfc9001 :
    let label (length : Nat) (label : String) : Option Bytes :=
      (Tls13.HkdfLabel.codec.write { length, label := ("tls13 " ++ label).toUTF8, context := .empty }).toOption
    label 32 "client in" = some client_in ∧ label 32 "server in" = some server_in ∧ label 16 "quic key" = some quic_key ∧
    label 12 "quic iv" = some quic_iv ∧ label 16 "quic hp" = some quic_hp := by
  decide +kernel

/-- spec 069 FR2: extensions whose bytes their texts print: "the entire encoding of the extension is ff 01 00 01 00" (RFC 5746,
3.2), "the entire encoding of the extension is 00 17 00 00" (RFC 7627, 5.1), and the empty SessionTicket extension, "Extension
type 35" and "Length of extension contents" (RFC 5077, A). -/
theorem extensions_that_texts_print :
    let written (type : ExtensionType) (data : Option Bytes) :=
      data.bind fun extension_data => (Extension.codec.write { extension_type := type, extension_data }).toOption
    written .renegotiation_info (RenegotiationInfo.codec.write { renegotiated_connection := .empty }).toOption =
      some (hex "ff01 0001 00") ∧
    written .extended_master_secret (some .empty) = some (hex "0017 0000") ∧
    written .SessionTicket (some .empty) = some (hex "0023 0000") := by
  decide +kernel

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

/-- spec 069 FR2: a ClientHello of TLS 1.2 can end before its extensions: "The presence of extensions can be detected by
determining whether there are bytes following the compression_methods" (RFC 5246, 7.4.1.2). -/
theorem extensions_of_tls12_can_be_absent :
    let hello (extensions : String) (h := by decide +kernel) : Bytes :=
      hex "0303 00000000 00000000000000000000000000000000000000000000000000000000 00 0002 002f 01 00" ++ hex extensions h
    let read (bytes : Bytes) := (Tls12.ClientHello.codec.parse bytes).toOption.map (·.extensions)
    read (hello "") = some none ∧ read (hello "0000") = some (some []) ∧ read (hello "0004 0017 0000") =
      some (some [{ extension_type := .extended_master_secret, extension_data := .empty }]) := by
  decide +kernel

/-- spec 069 FR1: what is wrong has a name, and says where: the fields that it is in, the outermost first. -/
theorem faults_say_where_they_are :
    let codec := Tls13.Handshake.codec 32 .X509
    let fault (bytes : Bytes) := fault? (codec.parse bytes)
    -- The message says that it has 6 bytes, and the random value of the ClientHello has 32.
    fault (hex "0100 0006 0303 0102 0304") = some ⟨.short, ["value", "random"]⟩ ∧
    -- `legacy_version` always has the same value, and who sends another one is still read by `received`.
    fault (hex "0100 0002 0301") = some ⟨.value, ["value", "legacy_version"]⟩ ∧
    fault? ((Tls13.Handshake.received 32 .X509).parse (hex "0100 0002 0301")) = some ⟨.short, ["value", "random"]⟩ ∧
    -- A KeyUpdate has one byte.
    fault (hex "1800 0002 0000") = some ⟨.excess, []⟩ ∧ fault (hex "1800 0000") = some ⟨.short, ["value", "request_update"]⟩ ∧
    fault (hex "1800 0001 0000") = some ⟨.excess, []⟩ ∧
    -- Nobody writes a number that has no room.
    fault? (codec.write { msg_type := ⟨256⟩, variant := .other .empty }) = some ⟨.value, ["msg_type"]⟩ := by
  decide +kernel

/-- spec 069 FR1: a message of a type that has no structure is read as its bytes, and so is one of an elder version. -/
theorem messages_that_nobody_knows :
    let codec := Tls13.Handshake.codec 32 .X509
    read? codec (hex "6300 0002 0102") = some { msg_type := ⟨0x63⟩, variant := .other (hex "0102") } ∧
    read? codec (hex "0e00 0000") = some { msg_type := .server_hello_done_RESERVED, variant := .other .empty } ∧
    -- But not by the wrong name.
    fault? (codec.write { msg_type := .finished, variant := .other (hex "0102") }) = some ⟨.value, []⟩ := by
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

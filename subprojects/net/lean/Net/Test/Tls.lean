import Compression.Bytes
import Net.Gen.Examples.Rfc8422
import Net.Gen.Examples.Rfc9001
import Net.Gen.Tls.Tls13
import Net.Test.TlsRules

/-!
# Tests of messages of TLS that the texts print

They are read, and written again.
-/

namespace Net.Test

open Net.Tls Net.Tls13 Net.Examples.Rfc9001 Net.Test.TlsRules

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

/-- spec 069 FR2: the ClientHello in the CRYPTO frame of RFC 9001, A.2, behind the four bytes of the frame. The kernel would need 3 GB
for it. -/
def client_hello_of_rfc9001 : Bool :=
  (Tls13.Handshake.codec 32 .X509).parse (from' client_initial_payload 4) = .ok clientHello

#guard client_hello_of_rfc9001

/-- spec 069 FR10: `Connection.answer` stays silent after `transportEnded`, like `certified` and `identified`. -/
def answer_after_transport_ended : Bool :=
  (do
    let (_, _, own) ← answer [(.handshake, lateRequest ⟨#[1]⟩)] fun own =>
      { own with client := { own.client with offer := { own.client.offer with takesLaterRequests := true } } }
    let (own, _) := own.transportEnded
    let request : CertificateRequest := { certificate_request_context := ⟨#[1]⟩, extensions :=
      [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] }
    let (_, out, events) := own.answer request {}
    return out.isEmpty && events.isEmpty) == some true

#guard answer_after_transport_ended

/-- spec 069 FR10: a request for a certificate that comes behind the handshake has an answer until our own `close_notify`, and
behind that none: nothing goes out any more (RFC 9846, 6.1), and it is no error, also when the keys are good for no more
records. -/
def answer_behind_our_close : Bool :=
  (do
    let (_, _, own) ← answer [(.handshake, lateRequest ⟨#[1]⟩)] fun own =>
      { own with client := { own.client with offer := { own.client.offer with takesLaterRequests := true } } }
    let spent := { own with writes := own.writes.map fun (level, direction) =>
      (level, { direction with sequence := direction.suite.mostRecords - 2 }) }
    let request : CertificateRequest := { certificate_request_context := ⟨#[1]⟩, extensions :=
      [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] }
    let answers (own : Connection) : Bool := let (_, out, events) := own.answer request {}; !out.isEmpty && events.isEmpty
    let isQuiet (own : Connection) : Bool :=
      let (after, out, events) := own.close.1.answer request {}
      out.isEmpty && events.isEmpty && !after.isOver
    return answers own && answers spent && isQuiet own && isQuiet spent) == some true

#guard answer_behind_our_close

/-- spec 069 FR2: and what is in its extensions. -/
theorem extensions_of_rfc9001 :
    (match clientHello.variant with
      | .client_hello hello => hello.extensions.dropLast.map fun e => (e.extension_type, Except.ok e.extension_data)
      | _ => []) = contents := by
  decide +kernel

/-- The message in the CRYPTO frame of RFC 9001, A.3. -/
def serverHello : Tls13.Handshake :=
  { msg_type := .server_hello
    variant := .server_hello {
      random := hex "eefc e7f7 b37b a1d1 632e 9667 7825 ddf7 3988 cfc7 9825 df56 6dc5 430b 9a04 5a12"
      legacy_session_id_echo := .empty
      cipher_suite := .TLS_AES_128_GCM_SHA256
      extensions := [
        ⟨.key_share, hex "001d 0020 9d3c 940d 8969 0b84 d08a 6099 3c14 4eca 684d 1081 287c 834d 5311 bcf3 2bb9 da1a"⟩,
        ⟨.supported_versions, hex "0304"⟩] } }

/-- spec 069 FR2: the ServerHello in the CRYPTO frame of RFC 9001, A.3, behind an ACK frame and the four bytes of its own. -/
theorem server_hello_of_rfc9001 :
    (Tls13.Handshake.codec 32 .X509).parse (from' server_initial_payload 9) = .ok serverHello := by
  decide +kernel

/-- spec 069 FR2: the ServerHello is written as it was read, which needs no other run: that is so for every codec. -/
theorem messages_of_rfc9001_are_written_again :
    (Tls13.Handshake.codec 32 .X509).write serverHello = .ok (from' server_initial_payload 9) :=
  (codecs_round_trip _ _ _).mpr server_hello_of_rfc9001

/-- spec 069 FR2: the labels of RFC 9001, A.1, which are what `HKDF-Expand-Label` gives to `HKDF-Expand`. -/
theorem labels_of_rfc9001 :
    let label (length : Nat) (label : String) : Option Bytes :=
      (Tls13.HkdfLabel.codec.write { length, label := ("tls13 " ++ label).toUTF8, context := .empty }).toOption
    label 32 "client in" = some client_in ∧ label 32 "server in" = some server_in ∧ label 16 "quic key" = some quic_key ∧
    label 12 "quic iv" = some quic_iv ∧ label 16 "quic hp" = some quic_hp := by
  decide +kernel

/-- spec 069 FR2: extensions whose bytes their texts print: "the entire encoding of the extension is ff 01 00 01 00" (RFC 5746,
3.2), "the entire encoding of the extension is 00 17 00 00" (RFC 7627, 5.1), the empty SessionTicket extension, "Extension
type 35" and "Length of extension contents" (RFC 5077, A), and that of "a client that only supports secp256r1 (aka NIST P-256;
value 23 = 0x0017) and secp384r1 (aka NIST P-384; value 24 = 0x0018) and prefers to use secp256r1" (RFC 8422, 5.1.1). -/
theorem extensions_that_texts_print :
    let written (type : ExtensionType) (data : Option Bytes) :=
      data.bind fun extension_data => (Extension.codec.write { extension_type := type, extension_data }).toOption
    written .renegotiation_info (RenegotiationInfo.codec.write { renegotiated_connection := .empty }).toOption =
      some (hex "ff01 0001 00") ∧
    written .extended_master_secret (some .empty) = some (hex "0017 0000") ∧
    written .SessionTicket (some .empty) = some (hex "0023 0000") ∧
    written .supported_groups (Tls13.NamedGroupList.codec.write { named_group_list := [.secp256r1, .secp384r1] }).toOption =
      some Net.Examples.Rfc8422.supported_groups := by
  decide +kernel

end Net.Test

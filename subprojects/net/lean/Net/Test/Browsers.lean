import Net.Gen.Grammar.Sdp
import Net.Gen.Grammar.SdpExtendedReports
import Net.Gen.Grammar.SdpExtensions
import Net.Gen.Grammar.SdpFeedback
import Net.Gen.Grammar.SdpFingerprint
import Net.Gen.Grammar.SdpGroup
import Net.Gen.Grammar.SdpIce
import Net.Gen.Grammar.SdpMsid
import Net.Gen.Grammar.SdpRtcp
import Net.Gen.Grammar.SdpSctp
import Net.Gen.Grammar.SdpSetup
import Net.Gen.Grammar.SdpSource
import Net.Gen.Tls.Dtls13
import Net.Grammar.Find
import Net.Test.BrowserMessages
import Net.Test.OpenSsl

/-!
# What browsers send

What Chromium, Firefox and WebKit sent (`Net.Test.BrowserMessages`) is read by the types and the grammars of the RFCs. Every
message is written again, byte for byte. Lean's evaluator does it, as for OpenSSL's.
-/

namespace Net.Test.Browsers

open Net.Grammar Net.Tls
open Net.Test.OpenSsl (comesBack)

def bytesOf (digits : String) : Bytes := (Compression.hex? digits).getD .empty

/-! ## DTLS -/

/-- A part of a message, by what its header says. -/
structure Part where
  type : HandshakeType
  length : Nat
  offset : Nat
  bytes : Bytes

/-- The parts of messages in some records, each of which comes back. A record can have several messages, and a message several
records. -/
def parts {ρ μ : Type} (record : Codec ρ) (message : Codec μ) (content : ρ → ContentType × Bytes) (part : μ → Part)
    (records : List String) : Option (List Part) := do
  let mut found := []
  for own in records.map bytesOf do
    guard (comesBack record own)
    let (type, bytes) := content (← (record.parse own).toOption)
    if type = .change_cipher_spec then guard (comesBack Tls12.ChangeCipherSpec.codec bytes) else
      guard (type = .handshake)
      let all ← ((Whole.many message).parse bytes).toOption
      found := found ++ all.map part
  return found

/-- Parts that stand one after the other as whole messages. -/
def whole (parts : List Part) : Option (List (HandshakeType × Bytes)) := do
  let mut found : List (Part × Bytes) := []
  for part in parts do
    match found with
    | (own, bytes) :: before =>
      if part.offset = 0 then found := (part, part.bytes) :: found else
        guard (part.type = own.type ∧ part.offset = bytes.size)
        found := (own, bytes ++ part.bytes) :: before
    | [] =>
      guard (part.offset = 0)
      found := [(part, part.bytes)]
  guard (found.all fun (own, bytes) => bytes.size = own.length)
  return found.reverse.map fun (own, bytes) => (own.type, bytes)

/-- The messages of DTLS 1.2 in some records. -/
def of12 (records : List String) : Option (List (HandshakeType × Bytes)) :=
  parts Dtls12.DTLSPlaintext.codec Dtls12.Handshake.codec (fun own => (own.type, own.fragment))
    (fun own => ⟨own.msg_type, own.length, own.fragment_offset, own.fragment⟩) records >>= whole

/-- The messages of DTLS 1.3 in some records. -/
def of13 (records : List String) : Option (List (HandshakeType × Bytes)) :=
  parts Dtls13.DTLSPlaintext.codec Dtls13.DTLSHandshake.codec (fun own => (own.type, own.fragment))
    (fun own => ⟨own.msg_type, own.length, own.fragment_offset, own.fragment⟩) records >>= whole

/-- Whether bytes are a value, which is written again as they were, and is one of those that are meant. -/
def isRead {α : Type} (w : Whole α) (isMeant : α → Bool) (bytes : Bytes) : Bool :=
  match w.parse bytes with
  | .error _ => false
  | .ok a => isMeant a && match w.write a with
    | .error _ => false
    | .ok again => again == bytes

/-- What a message of DTLS 1.2 has in it, when the key exchange is ECDHE and the certificate has an elliptic curve. -/
def body12 (type : HandshakeType) : Whole Dtls12.Handshake.Body :=
  Dtls12.Handshake.Body.codec .ec_diffie_hellman type .explicit .ecdsa 12

/-- Whether each message is one of those that have a structure, and comes back. -/
def isAllRead12 (all : List (HandshakeType × Bytes)) : Bool :=
  all.all fun (type, bytes) => isRead (body12 type) (fun | .other _ => false | _ => true) bytes

def isAllRead13 (all : List (HandshakeType × Bytes)) : Bool :=
  all.all fun (type, bytes) =>
    isRead (Dtls13.DTLSHandshake.Body.codec 32 .X509 type) (fun | .other _ => false | _ => true) bytes

/-- spec 069 FR2: the messages of DTLS 1.2 that each browser sends when it begins a connection, and when it answers one: the
handshake with a certificate on both sides. -/
def handshakes_of_dtls12 : Bool :=
  browsers.length == 3 && browsers.all fun own =>
    match of12 own.client12, of12 own.server12 with
    | some client, some server =>
      isAllRead12 client && isAllRead12 server &&
        client.map (·.1) == [.client_hello, .certificate, .client_key_exchange_RESERVED, .certificate_verify] &&
        server.map (·.1) == [.server_hello, .certificate, .server_key_exchange_RESERVED, .certificate_request,
          .server_hello_done_RESERVED]
    | _, _ => false

#guard handshakes_of_dtls12

/-- spec 069 FR2: the first messages of DTLS 1.3, after which everything is encrypted. -/
def hellos_of_dtls13 : Bool :=
  browsers.all fun own =>
    match of13 own.client13, of13 own.server13 with
    | some client, some server =>
      isAllRead13 client && isAllRead13 server && client.map (·.1) == [.client_hello] && server.map (·.1) == [.server_hello]
    | _, _ => false

#guard hellos_of_dtls13

/-- The extensions of the first message as DTLS 1.2 has it. -/
def extensionsOf (messages : Option (List (HandshakeType × Bytes))) : Option (List ExtensionType) := do
  let (type, bytes) ← (← messages).head?
  let extensions ← match ← ((body12 type).parse bytes).toOption with
    | .client_hello hello => hello.extensions
    | .server_hello hello => hello.extensions
    | _ => none
  return extensions.map (·.extension_type)

/-- spec 069 FR2, spec 010 FR7: the ClientHello of DTLS 1.2 ends with extensions in all three browsers, `use_srtp` among them,
though its structure in RFC 6347, 4.2.1 has none, and their servers answer it. -/
def hellos_have_extensions : Bool :=
  browsers.all fun own =>
    [of12 own.client12, of12 own.server12].all fun messages => (extensionsOf messages).any (·.contains .use_srtp)

#guard hellos_have_extensions

/-! ## TLS over TCP -/

/-- spec 069 FR2: the record with which a page over `https:` begins, and the ClientHello in it. -/
def hellos_of_tls : Bool :=
  let all := browsers.filterMap (·.tls)
  all.length == 2 && all.all fun digits =>
    comesBack Tls13.TLSPlaintext.codec (bytesOf digits) &&
      match Tls13.TLSPlaintext.codec.parse (bytesOf digits) with
      | .ok record => record.type = .handshake && comesBack (Tls13.Handshake.codec 32 .X509) record.fragment
      | .error _ => false

#guard hellos_of_tls

/-! ## Descriptions of a session -/

/-- The rule for an attribute, with what stands around its value there: some texts define only that, others all of the line. -/
def ruleOf : String → Option (Abnf × String × String)
  | "candidate" => some (SdpIce.candidate_attribute, "candidate:", "")
  | "extmap" => some (SdpExtensions.extmap_value, "extmap:", "")
  | "fingerprint" => some (SdpFingerprint.fingerprint_attribute, "fingerprint:", "")
  | "fmtp" => some (Sdp.fmtp_value, "", "")
  | "group" => some (SdpGroup.group_attribute, "a=group:", "")
  | "ice-options" => some (SdpIce.ice_options, "ice-options:", "")
  | "ice-pwd" => some (SdpIce.ice_pwd_att, "ice-pwd:", "")
  | "ice-ufrag" => some (SdpIce.ice_ufrag_att, "ice-ufrag:", "")
  | "max-message-size" => some (SdpSctp.max_message_size_value, "", "")
  | "mid" => some (SdpGroup.mid_attribute, "a=mid:", "")
  | "msid" => some (SdpMsid.msid_value, "", "")
  | "rtcp" => some (SdpRtcp.rtcp_attribute, "a=rtcp:", "\r\n")
  | "rtcp-fb" => some (SdpFeedback.rtcp_fb_syntax, "a=rtcp-fb:", "\r\n")
  | "rtcp-xr" => some (SdpExtendedReports.rtcp_xr_attrib, "a=rtcp-xr:", "\r\n")
  | "rtpmap" => some (Sdp.rtpmap_value, "", "")
  | "sctp-port" => some (SdpSctp.sctp_port_value, "", "")
  | "setup" => some (SdpSetup.setup_attr, "a=setup:", "")
  | "ssrc" => some (SdpSource.ssrc_attr, "ssrc:", "")
  | "ssrc-group" => some (SdpSource.ssrc_group_attr, "ssrc-group:", "")
  | _ => none

/-- Attributes that are only a name. -/
def names : List String :=
  ["bundle-only", "extmap-allow-mixed", "inactive", "recvonly", "rtcp-mux", "rtcp-rsize", "sendrecv"]

/-- The attributes of a description that no rule gives, and nothing where the whole is no description. -/
def others (lines : List String) : Option (List String) := do
  let text := (String.join (lines.map (· ++ "\r\n"))).toUTF8
  let found ← Sdp.session_description.find text
  let attributes := (← Found.texts text Sdp.«attribute» found).map String.fromUTF8!
  guard (attributes.length = (lines.filter (·.startsWith "a=")).length)
  return attributes.filter fun own =>
    let name := (own.takeWhile (· ≠ ':')).toString
    match ruleOf name with
    | some (rule, before, after) =>
      !rule.accepts (before ++ (own.drop (name.length + 1)).toString ++ after).toUTF8
    | none => !names.contains own

/-- spec 069 FR2: the offers and the answers of the three browsers are descriptions of a session, and the grammar of its RFC
gives each of their attributes. No RFC defines `msid-semantic`. -/
def descriptions_of_browsers : Bool :=
  browsers.all fun own => [own.offer, own.answer].all fun lines =>
    (others lines).any (·.all (·.startsWith "msid-semantic:"))

#guard descriptions_of_browsers

/-- spec 069 FR2: what a description may not have is noticed: a line of a type that nobody knows, a role that RFC 4145 has not,
and a fingerprint in lowercase digits. -/
def wrong_descriptions : Bool :=
  let changed (own new : String) := others (firefox.offer.map (·.replace own new))
  changed "s=-" "x=-" == none &&
    (changed "a=setup:actpass" "a=setup:actipass").map (·.length) == some 4 &&
    (changed "sha-256 0A" "sha-256 0a").map (·.length) == some 2

#guard wrong_descriptions

/-- spec 069 FR2: the addresses that they give each other (RFC 8839, 5.1). -/
def candidates_of_browsers : Bool :=
  browsers.all fun own => !own.candidates.isEmpty && own.candidates.all fun text =>
    SdpIce.candidate_attribute.accepts text.toUTF8

#guard candidates_of_browsers

end Net.Test.Browsers

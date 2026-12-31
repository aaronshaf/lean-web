import Net.Test.Browsers
import Net.Tls.Client

/-!
# Values of nobody in a ClientHello

What a client puts into its offer by RFC 8701, beside the ClientHello that Chromium 159 begins a page over `https:` with.
-/

namespace Net.Test.Grease

open Net.Tls13

/-- The ClientHello in the record that Chromium sends over TCP. -/
def ofChromium : Option ClientHello := do
  let record ← (Tls13.TLSPlaintext.codec.parse (Browsers.bytesOf (← Browsers.chromium.tls))).toOption
  match (Handshake.codec 32 .X509).parse record.fragment with
  | .ok { variant := .client_hello own, .. } => some own
  | _ => none

/-- What an extension of a ClientHello says. -/
def valueOf {α β : Type} (own : ClientHello) (type : Tls.ExtensionType) (codec : Codec α) (get : α → β) : Option β :=
  (extension? type own.extensions).bind fun data => ((codec.parse data).toOption).map get

/-- The offer of a ClientHello without its values of nobody. -/
def offerOf (own : ClientHello) : Option Offer := do
  let made : List Tls.ExtensionType := [.supported_versions, .supported_groups, .key_share, .signature_algorithms, .server_name,
    .application_layer_protocol_negotiation, .psk_key_exchange_modes]
  let types := (own.extensions.map (·.extension_type)).filter (!Tls.isGrease ·.value)
  let names ← valueOf own .server_name Tls.ServerNameList.codec (·.server_name_list)
  let versions ← valueOf own .supported_versions (SupportedVersions.codec .client_hello) fun
    | .client_hello versions => versions
    | _ => []
  return {
    versions := versions.filter (!Tls.isGrease ·)
    suites := own.cipher_suites.filter (!Tls.isGrease ·.value)
    groups := (← valueOf own .supported_groups NamedGroupList.codec (·.named_group_list)).filter (!Tls.isGrease ·.value)
    shares := ((← valueOf own .key_share KeyShareClientHello.codec (·.client_shares)).map (·.group)).filter
      (!Tls.isGrease ·.value)
    schemes := (← valueOf own .signature_algorithms SignatureSchemeList.codec (·.supported_signature_algorithms)).filter
      (!Tls.isGrease ·.value)
    protocols := ← valueOf own .application_layer_protocol_negotiation Tls.ProtocolNameList.codec (·.protocol_name_list)
    serverName := names.head?.map fun own => match own.name with | .host_name host => host
    others := own.extensions.filter fun one => !made.contains one.extension_type && !Tls.isGrease one.extension_type.value
    order := types }

/-- Random bytes that are none, but for those that a ClientHello says. -/
def chanceOf (own : ClientHello) : Chance :=
  { random := own.random, session := own.legacy_session_id
    share := fun group => ⟨Array.replicate (randomSize true group) 7⟩ }

/-- spec 069 FR10: the values of nobody that Chromium sends are those that `Offer.greased` puts at the same places (RFC 8701, 3.1
and 5): with them its offer gives the ClientHello of Chromium, extension by extension, but for the two shares, which come from
other random bytes. The one for the group of nobody is there with its one byte. -/
def greased_as_chromium : Bool :=
  let places : List (Place × UInt8) :=
    [(.suite, 0x1f), (.group, 0x80), (.version, 0xd5), (.scheme, 0xda), (.first, 0xb0), (.last, 0x33)]
  ofChromium.any fun own => (offerOf own).any fun offer =>
    let greased := offer.greased places
    let shares (own : ClientHello) := (valueOf own .key_share KeyShareClientHello.codec (·.client_shares)).getD []
    offer.isValid && greased.isValid && (Client.start greased (chanceOf own)).any fun (client, _) =>
      match (Handshake.received 32 .X509).parse (client.messages.headD .empty) with
      | .ok { variant := .client_hello said, .. } =>
        let without (own : ClientHello) : List Tls.Extension := own.extensions.map fun (one : Tls.Extension) =>
          if one.extension_type == .key_share then { one with extension_data := .empty } else one
        without said == without own && { said with extensions := [] } == { own with extensions := [] } &&
          (shares said).map (·.group) == (shares own).map (·.group) &&
          (shares said).head? == (shares own).head? && (shares said).length = 3
      | _ => false

#guard greased_as_chromium

/-- spec 069 FR10: every place of an offer, with every random byte: the offer still keeps the rules, each value is one of nobody,
and the two extensions never have the same one (RFC 8701, 3.1 and 5). The modes for pre-shared keys have eight values of their
own (RFC 8701, 2). Without a place nothing changes, and neither does a list whose extension is not sent: no protocol goes in where
there is none, no version and no share where TLS 1.3 is not offered (RFC 8701, 3.1). -/
def greased_offers : Bool :=
  let own : Offer := { versions := [0x0304, 0x0303], suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256]
                       protocols := ["h2".toUTF8] }
  let all : List Place := [.suite, .group, .version, .scheme, .mode, .protocol, .first, .last]
  own.greased [] == own && { own with protocols := [] }.greased [(.protocol, 0x40)] == { own with protocols := [] } &&
    { own with pskModes := [] }.greased [(.mode, 0x40)] == { own with pskModes := [] } &&
    (let old : Offer := { own with versions := [0x0303], suites := [.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256], shares := [] }
     let greased := old.greased [(.version, 0x40), (.group, 0x50)]
     greased.versions == [0x0303] && greased.shares == [] && greased.groups == ⟨0x5a5a⟩ :: old.groups) &&
  (List.range 256).all fun n =>
    let greased := own.greased (all.map (·, n.toUInt8))
    let isOne (value : Nat) : Bool := value % 257 = 0 && value / 257 = n / 16 * 16 + 10
    greased.isValid && greased.suites.length = 3 && greased.suites.head?.any (isOne ·.value) &&
      greased.groups.head?.any (isOne ·.value) && greased.shares == greased.groups.head?.toList ++ [.x25519] &&
      greased.versions.head?.any isOne &&
      greased.schemes.head?.any (isOne ·.value) && greased.protocols.head?.any (isOne <| Crypto.toNatBE ·) &&
      greased.pskModes.head?.any (fun mode => [0x0b, 0x2a, 0x49, 0x68, 0x87, 0xa6, 0xc5, 0xe4][n / 32]? == some mode.value) &&
      (greased.others.map (·.extension_type.value)).all Tls.isGrease && isEachOnce greased.others &&
      greased.others.map (·.extension_data.size) == [0, 1]

#guard greased_offers

/-- spec 069 FR10: a server that takes one of them is refused (RFC 8701, 3.1), and a client that begins again behind early data
that an older server did not know has the same values as before (RFC 8701, 7). -/
def greased_again : Bool :=
  let own : Offer := ({} : Offer).greased [(.group, 0x10), (.suite, 0x20), (.first, 0x30)]
  let chance : Chance := { random := ⟨Array.replicate 32 5⟩, session := ⟨Array.replicate 32 6⟩
                           share := fun group => ⟨Array.replicate (randomSize true group) 7⟩ }
  let psk : PreShared := { kind := .resumption, identity := "ticket".toUTF8, key := ⟨Array.replicate 32 9⟩, lifetime := 3600
                           mostEarly := 100 }
  (Client.start own chance [(psk, 5)] true).any fun (client, _) =>
    client.hasEarly && (client.withoutEarly { chance with random := ⟨Array.replicate 32 8⟩ } 0).any fun (again, _) =>
      !again.hasEarly && again.offer == own && again.asked.contains ⟨0x3a3a⟩ && again.offer.suites.contains ⟨0x2a2a⟩ &&
        again.shares.map (·.1.value) == [0x1a1a, 0x001d]

#guard greased_again

end Net.Test.Grease

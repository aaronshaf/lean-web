import Compression.Bytes
import Net.Gen.Packets.Dcep
import Net.Gen.Packets.Sctp
import Net.Test.BrowserPackets
import Net.Test.Tls

/-!
# Tests of the packets of SCTP

What three browsers sent is read and written again, and what is wrong in a packet has a name and a place.
-/

namespace Net.Test.Sctp

open Compression (hex)
open Net.Sctp

def bytesOf (digits : String) : Bytes := (Compression.hex? digits).getD .empty

/-- The chunks of a packet that comes back byte for byte. -/
def chunks (digits : String) : Option (List Chunk) := do
  let packet ← (Packet.codec.parse (bytesOf digits)).toOption
  guard ((Packet.codec.write packet).toOption = some (bytesOf digits))
  return packet.chunk.map (·.value)

/-- The chunks of all packets of a browser. -/
def all (packets : List String) : Option (List Chunk) :=
  (packets.mapM chunks).map List.flatten

/-- The parameters and the error causes in a chunk, by their types where nobody knows them. -/
def unknown : Chunk → List Nat
  | .unknown chunk => [chunk.chunk_type]
  | .init chunk => parameters chunk.optional_variable_length_parameters
  | .init_ack chunk => parameters chunk.optional_variable_length_parameters
  | .heartbeat chunk => parameters chunk.heartbeat_information_tlv
  | .heartbeat_ack chunk => parameters chunk.heartbeat_information_tlv
  | .asconf chunk => parameters chunk.asconf_parameter
  | .asconf_ack chunk => parameters chunk.asconf_parameter_response
  | .re_config chunk => parameters chunk.re_configuration_parameter
  | .abort chunk => causes chunk.error_causes
  | .error chunk => causes chunk.error_causes
  | .data _ | .i_data _ | .sack _ | .shutdown _ | .shutdown_ack _ | .cookie_echo _ | .cookie_ack _ | .shutdown_complete _
  | .forward_tsn _ | .i_forward_tsn _ => []
where
  causes (all : List (Padded Cause)) : List Nat := all.filterMap fun own => match own.value with
    | .unknown cause => some cause.cause_code
    | _ => none
  parameters (all : List (Padded Parameter)) : List Nat := all.filterMap fun own => match own.value with
    | .unknown parameter => some parameter.parameter_type
    | _ => none

/-- spec 069 FR2, FR16: every packet that Chromium, Firefox and WebKit send through a data channel is read and written again,
byte for byte, and nothing in one is of a type that no RFC here has. -/
def packets_of_browsers : Bool :=
  Browsers.packets.map (fun (_, packets) => packets.length) == [38, 37, 38] &&
    Browsers.packets.all fun (_, packets) => (all packets).any fun chunks => chunks.all fun own => unknown own == []

#guard packets_of_browsers

/-- What a chunk with user data has: the payload protocol identifier where it begins a message, and the data. -/
def data : Chunk → Option (Nat × Bytes)
  | .data chunk => some (chunk.payload_protocol_identifier, chunk.user_data)
  | .i_data chunk => some (chunk.payload_protocol_identifier_fragment_sequence_number, chunk.user_data)
  | _ => none

/-- spec 069 FR2, FR16: with what each browser opens two channels (RFC 8832, 5.1), and that the other side says so (5.2): their
names, the protocol of the second one, and that its messages go in any order and are sent again twice at most. Only the
priority is another one in Firefox. Messages of this protocol have the identifier 50 (RFC 8832, 8.1). -/
def channels_of_browsers : Bool :=
  let opens (priority : Nat) : List Dcep.Message := [
    .data_channel_open {
      channel_type := 0x00, priority, reliability_parameter := 0, label := "first".toUTF8, protocol := .empty },
    .data_channel_open {
      channel_type := 0x81, priority, reliability_parameter := 2, label := "second".toUTF8, protocol := "own".toUTF8 },
    .data_channel_ack {}, .data_channel_ack {}]
  let messages (packets : List String) : Option (List Dcep.Message) := do
    let sent := (← all packets).filterMap data
    sent.filterMap (fun (identifier, bytes) => if identifier = 50 then some bytes else none) |>.mapM fun bytes =>
      (Dcep.Message.codec.parse bytes).toOption
  Browsers.packets.map (fun (_, packets) => messages packets) == [some (opens 256), some (opens 0), some (opens 256)]

#guard channels_of_browsers

/-- spec 069 FR2, FR16: Firefox sends its data in the chunks of RFC 8260, 2.1 and the others in those of RFC 9260, 3.3.1; each
says so when it begins the association (RFC 5061, 4.2.7). -/
def extensions_of_browsers : Bool :=
  let extensions : Chunk → List Nat
    | .init chunk => chunk.optional_variable_length_parameters.flatMap fun own => match own.value with
        | .supported_extensions parameter => parameter.chunk_type
        | _ => []
    | _ => []
  let hasOnly (isIt : Chunk → Bool) (packets : List String) :=
    (all packets).any fun chunks => (chunks.filter fun own => (data own).isSome).all isIt
  Browsers.packets.map (fun (_, packets) => (all packets).map (·.flatMap extensions |>.eraseDups)) ==
      [some [130, 192], some [130, 192, 64, 194], some [130, 192]] &&
    hasOnly (· matches .data _) Browsers.packetsOfChromium && hasOnly (· matches .i_data _) Browsers.packetsOfFirefox &&
    hasOnly (· matches .data _) Browsers.packetsOfWebkit

#guard extensions_of_browsers

/-- spec 069 FR2, FR16: a channel is closed by resetting its stream, which each side asks for and the other one answers
that it did (RFC 6525, 4.1 and 4.4), and the connection by an ABORT with a reason (RFC 9260, 3.3.10.12). -/
def ends_of_browsers : Bool :=
  let resets (stream : Nat) : Chunk → List Bool
    | .re_config chunk => chunk.re_configuration_parameter.map fun own => match own.value with
        | .outgoing_ssn_reset_request parameter => parameter.stream_number == [stream]
        | .re_configuration_response parameter => parameter.result == 1
        | _ => false
    | _ => []
  let reasons : Chunk → List Bytes
    | .abort chunk => chunk.error_causes.filterMap fun own => match own.value with
        | .user_initiated_abort cause => some cause.upper_layer_abort_reason
        | _ => none
    | _ => []
  (Browsers.packets.zip [1, 3, 1]).all fun ((_, packets), stream) => (all packets).any fun chunks =>
    chunks.flatMap (resets stream) == [true, true, true, true] && chunks.flatMap reasons == ["Close called".toUTF8]

#guard ends_of_browsers

/-- spec 069 FR2: the acknowledgement that RFC 9260, 3.3.4 shows: two blocks of numbers that came, and no duplicates. -/
theorem acknowledgement_of_rfc9260 :
    read? Chunk.codec (hex "03 00 0018 0000000c 00001234 0002 0000 0002 0003 0005 0005") = some (.sack {
      cumulative_tsn_ack := 12, advertised_receiver_window_credit := 4660
      gap_ack_block := [{ start := 2, «end» := 3 }, { start := 5, «end» := 5 }], duplicate_tsn := [] }) := by
  decide +kernel

/-- spec 069 FR2: the padding of the last parameter of a chunk is in the length of the chunk or not, and both come back; that of
every other one has to be there. That of a chunk has to be there always (RFC 9260, 3.2 and 3.2.1). -/
theorem padding_of_the_last_parameter :
    let init (length parameters : Bytes) := hex "0100" ++ length ++ hex "00000001 00100000 0001 0001 00000001" ++ parameters
    let extensions (padding : Bytes) : Padded Parameter :=
      { value := .supported_extensions { chunk_type := [0x82, 0xc0] }, padding }
    let chunk (all : List (Padded Parameter)) : Chunk := .init {
      initiate_tag := 1, advertised_receiver_window_credit := 0x100000, number_of_outbound_streams := 1
      number_of_inbound_streams := 1, initial_tsn := 1, optional_variable_length_parameters := all }
    read? Chunk.codec (init (hex "001a") (hex "8008 0006 82c0")) = some (chunk [extensions .empty]) ∧
    read? Chunk.codec (init (hex "001c") (hex "8008 0006 82c0 0000")) = some (chunk [extensions (hex "0000")]) ∧
    read? Chunk.codec (init (hex "0020") (hex "8008 0006 82c0 0000 c000 0004")) =
      some (chunk [extensions (hex "0000"), { value := .forward_tsn_supported {} }]) ∧
    (Chunk.codec.write (chunk [extensions .empty, { value := .forward_tsn_supported {} }])).toOption = none ∧
    (Packet.codec.parse (hex "1388 1388 00000001 00000000" ++ init (hex "001a") (hex "8008 0006 82c0"))).toOption = none := by
  decide +kernel

/-- spec 069 FR1: what is wrong in a chunk has a name, and says where: a length that has not even its own bytes, one that goes
past the end, one that a chunk or a parameter of this type cannot have. -/
theorem faults_in_chunks :
    let fault (bytes : Bytes) := fault? (Chunk.codec.parse bytes)
    fault (hex "00 03 0003 00000001") = some ⟨.length, ["DATA Chunk", "Chunk Length"], some 2⟩ ∧
    fault (hex "0a 00 0008") = some ⟨.short, ["COOKIE ECHO Chunk"], some 4⟩ ∧
    fault (hex "07 00 0009 00000001 00") = some ⟨.value, ["SHUTDOWN Chunk", "Chunk Length"], some 2⟩ ∧
    fault (hex "82 00 0008 000f 0009") =
      some ⟨.value, ["RE-CONFIG Chunk", "Re-configuration Parameter", "SSN/TSN Reset Request Parameter", "Parameter Length"],
        some 6⟩ := by
  decide +kernel

/-- spec 069 FR2: a HEARTBEAT has its own parameter and what else its sender put there, which the answer has to have too
(RFC 9260, 3.3.5 and 8.3). -/
theorem heartbeats_have_several_parameters :
    let info : Parameter := .heartbeat_info { sender_specific_heartbeat_info := hex "11223344" }
    read? Chunk.codec (hex "0400 000c 0001 0008 11223344") =
      some (.heartbeat { heartbeat_information_tlv := [{ value := info }] }) ∧
    read? Chunk.codec (hex "0500 0011 0001 0008 11223344 fffe 0005 07") = some (.heartbeat_ack {
      heartbeat_information_tlv := [
        { value := info }, { value := .unknown { parameter_type := 0xfffe, parameter_value := hex "07" } }] }) := by
  decide +kernel

/-- spec 069 FR2: an address, inside of the parameter that adds it: one of the two kinds that have a number for it, and no other
parameter (RFC 5061, 4.2.1). -/
theorem parameters_in_parameters :
    read? Parameter.codec (hex "c001 0010 01023474 0005 0008 c0000201") = some (.add_ip_address {
      asconf_request_correlation_id := 0x01023474
      address_parameter := .ipv4 { ipv4_address := 0xc0000201 } }) ∧
    (fault? (Parameter.codec.parse (hex "c001 0010 01023474 000b 0008 61620000"))).map (·.wrong) = some .variant := by
  decide +kernel

end Net.Test.Sctp

import Net.Gen.Packets.Capsules
import Net.Gen.Packets.Http2
import Net.Gen.Packets.Http3
import Net.Gen.Packets.WebTransport
import Net.Test.Tls

/-!
# Tests of the frames of HTTP/2 and HTTP/3, and of capsules

The texts print none as bytes, so these are written here field by field.
-/

namespace Net.Test.Http

open Compression (hex)

/-- spec 069 FR2: frames of HTTP/2 with a length of 24 bits, eight flags, and a stream of 31 bits (RFC 9113, 4.1): settings, which are
as many as the length has room for (RFC 9113, 6.5.1), and their acknowledgment. -/
theorem settings_of_http2 :
    read? Http2.Frame.codec (hex "00000c 04 00 00000000 0003 00000064 0004 0000ffff") = some (.settings {
      setting := [{ identifier := 3, value := 100 }, { identifier := 4, value := 65535 }] }) ∧
    (Http2.Frame.codec.write (.settings { ack_flag := true, setting := [] })).toOption =
      some (hex "000000 04 01 00000000") := by
  decide +kernel

/-- spec 069 FR2: a HEADERS frame with all that can be in it: padding, whose length stands before the fields and whose bytes stand
behind them, and a priority (RFC 9113, 6.2). -/
theorem headers_with_padding_and_priority :
    let frame : Http2.Frame := .headers {
      end_headers_flag := true, end_stream_flag := true, stream_identifier := 5, exclusive := some true
      stream_dependency := some 3, weight := some 16, field_block_fragment := hex "8286", padding := hex "0000" }
    let bytes := hex "00000a 01 2d 00000005 02 80000003 10 8286 0000"
    read? Http2.Frame.codec bytes = some frame ∧ (Http2.Frame.codec.write frame).toOption = some bytes := by
  decide +kernel

/-- spec 069 FR2: a frame of another type is one all the same: "Implementations MUST ignore and discard frames of unknown types"
(RFC 9113, 4.1), so they have to know where it ends. And one of a known type is never written by the wrong name. -/
theorem frames_that_nobody_knows :
    let frame : Http2.HttpFrame := { type := 0x0c, flags := 0, stream_identifier := 0, frame_payload := hex "0a0b" }
    read? Http2.Frame.codec (hex "000002 0c 00 00000000 0a0b") = some (.unknown frame) ∧
    fault? (Http2.Frame.codec.write (.unknown { frame with type := 0 })) = some ⟨.variant, [], none⟩ ∧
    -- "Each code of the format 0x1f * N + 0x21" is reserved in HTTP/3.
    read? Http3.Frame.codec (hex "21 02 0a0b") = some (.unknown { type := 0x21, frame_payload := hex "0a0b" }) := by
  decide +kernel

/-- spec 069 FR1: what is wrong in frames of HTTP/2 has a name, and says where: a PRIORITY frame that has not 5 bytes, padding that is
longer than its frame, a SETTINGS frame on a stream, and a frame that the bytes do not have to its end. -/
theorem faults_in_frames_of_http2 :
    let fault (bytes : Bytes) := fault? (Http2.Frame.codec.parse bytes)
    fault (hex "000004 02 00 00000003 00000000") = some ⟨.value, ["PRIORITY Frame", "Length"], some 0⟩ ∧
    fault (hex "000003 00 08 00000001 05 0000") = some ⟨.short, ["DATA Frame"], some 10⟩ ∧
    fault (hex "000000 04 00 00000001") = some ⟨.value, ["SETTINGS Frame", "Stream Identifier"], some 5⟩ ∧
    fault (hex "000003 00 00 00000001 0000") = some ⟨.short, ["DATA Frame"], some 9⟩ := by
  decide +kernel

/-- spec 069 FR2: frames of HTTP/3, whose types, lengths and settings take as many bytes as they say (RFC 9114, 7.1), and the frames of a
type with two values (RFC 9218, 7.2). -/
theorem frames_of_http3 :
    read? Http3.Frame.codec (hex "04 05 06 4400 33 01") = some (.settings {
      setting := [{ identifier := 6, value := 1024 }, { identifier := 0x33, value := 1 }] }) ∧
    -- A length can take more bytes than it needs.
    read? Http3.Frame.codec (hex "00 4002 6162") = some (.data { length := ⟨2, 2⟩, data := hex "6162" }) ∧
    (Http3.Frame.codec.write (.priority_update {
      type := 0xf0700, prioritized_element_id := 4, priority_field_value := "u=0".toUTF8 })).toOption =
        some (hex "800f0700 04 04 753d30") ∧
    -- The length is that of what follows, and no other one.
    fault? (Http3.Frame.codec.write (.settings { setting := [{ identifier := 6, value := 0 }], length := 3 })) =
      some ⟨.length, ["SETTINGS Frame"], none⟩ := by
  decide +kernel

/-- spec 069 FR2: capsules one after the other (RFC 9297, 3.2), and what stands in the QUIC datagrams of HTTP/3 (RFC 9297, 2.1).
-/
theorem capsules_and_datagrams :
    let types (all : Net.Http.CapsuleProtocol) := all.capsule.map (·.capsule_type.value)
    (Net.Http.CapsuleProtocol.codec.parse (hex "00 02 6162 41ff 00")).toOption.map types = some [0, 0x1ff] ∧
    ((Http3.Datagram.codec.parse (hex "01 6162")).toOption.map fun one => (one.quarter_stream_id, one.http_datagram_payload)) =
      some (1, hex "6162") := by
  decide +kernel

/-- spec 069 FR2: the origins that a server speaks for, as many as the frame has room for (RFC 9412, 2.1). -/
theorem origins_of_http3 :
    let frame : Http3.Frame := .origin { origin_entry := [{ ascii_origin := hex "6162" }, { ascii_origin := .empty }] }
    read? Http3.Frame.codec (hex "0c 06 0002 6162 0000") = some frame ∧
    fault? (Http3.Frame.codec.parse (hex "0c 03 0002 61")) =
      some ⟨.short, ["HTTP/3 ORIGIN Frame", "Origin-Entry", "ASCII-Origin"], some 4⟩ := by
  decide +kernel

/-- spec 069 FR2, FR15: capsules of WebTransport (draft-ietf-webtrans-http3, 4.7 and 6; draft-ietf-webtrans-http2, 6): one whose
type a sentence gives to its name, one with nothing in it, the end of a stream by the first of two types, one of RFC 9297. -/
theorem capsules_of_webtransport :
    let read (bytes : Bytes) := read? WebTransport.Capsule.codec bytes
    read (hex "6843 06 00000007 6f6b") = some (.wt_close_session {
      application_error_code := 7, application_error_message := hex "6f6b" }) ∧
    read (hex "800078ae 00") = some (.wt_drain_session {}) ∧
    read (hex "990b4d3b 03 04 6162") = some (.wt_stream {
      type := 0x190b4d3b, stream_id := 4, stream_data := hex "6162" }) ∧
    read (hex "00 01 61") = some (.datagram { http_datagram_payload := hex "61" }) ∧
    read (hex "3f 01 61") = some (.unknown { capsule_type := 0x3f, capsule_value := hex "61" }) ∧
    (WebTransport.Capsule.codec.write (.wt_close_session {
      application_error_code := 7
      application_error_message := hex "6f6b" })).toOption = some (hex "6843 06 00000007 6f6b") := by
  decide +kernel

/-- spec 069 FR1: a capsule of WebTransport is refused when it is longer than what its type has. -/
theorem faults_in_capsules_of_webtransport :
    let fault (bytes : Bytes) := (fault? (WebTransport.Capsule.codec.parse bytes)).map fun own => (own.wrong, own.path)
    fault (hex "800078ae 01 00") = some (.value, ["WT_DRAIN_SESSION Capsule", "Length"]) ∧
    fault (hex "6843 02 0000") = some (.short, ["WT_CLOSE_SESSION Capsule", "Application Error Code"]) := by
  decide +kernel

/-- spec 069 FR1: a message with which a session is closed has at most 1024 bytes (draft-ietf-webtrans-http3, 6). -/
def longest_message_of_webtransport : Bool :=
  let close (bytes : Nat) := WebTransport.Capsule.codec.write (.wt_close_session {
    application_error_code := 0, application_error_message := ⟨Array.replicate bytes 0x61⟩ })
  (close 1024).toOption.isSome &&
    (fault? (close 1025)).map (·.path) == some ["WT_CLOSE_SESSION Capsule", "Application Error Message"]

#guard longest_message_of_webtransport

/-- spec 069 FR2, FR15: what tells the exporters of two sessions apart (draft-ietf-webtrans-http3, 4.8). -/
theorem context_of_an_exporter :
    (WebTransport.WebTransportExporterContext.codec.write {
      webtransport_session_id := hex "0000000000000004"
      webtransport_application_supplied_exporter_label := hex "6162"
      webtransport_application_supplied_exporter_context := .empty }).toOption =
      some (hex "0000000000000004 02 6162 00") := by
  decide +kernel

end Net.Test.Http

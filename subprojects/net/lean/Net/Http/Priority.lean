import Net.Gen.Packets.Http3
import Net.Http.Structured
import Net.Http.Http2

/-!
# Priorities

What a client says of how soon it needs a response (RFC 9218): in the field `Priority`, and in frames that change it later. How
a server or a client orders its work by it is a choice.
-/

namespace Net.Http

/-- A priority: how urgent a response is, from 0, the most urgent, to 7, and whether it is of use while it comes. "The urgency
(u) parameter value is Integer […], between 0 and 7 inclusive, in descending order of priority. The default is 3" (RFC 9218,
4.1), and "[t]he default value of the incremental parameter is false (0)" (RFC 9218, 4.2). -/
structure Priority where
  urgency : Nat := 3
  isIncremental : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The priority in a dictionary: "Where the Dictionary is successfully parsed, this document places the additional requirement
that unknown priority parameters, priority parameters with out-of-range values, or values of unexpected types MUST be ignored"
(RFC 9218, 4). One that is not there has its default value. -/
def Priority.of (members : Structured.Map Structured.Member) : Priority :=
  let urgency := match members.get? "u" with
    | some (.item { bare := .integer n, .. }) => if 0 ≤ n && n ≤ 7 then n.toNat else 3
    | _ => 3
  let isIncremental := match members.get? "i" with
    | some (.item { bare := .boolean value, .. }) => value
    | _ => false
  { urgency, isIncremental }

/-- The priority of a field or of a frame: "the set of priority parameters is encoded as a Dictionary" (RFC 9218, 4). `none`
when it is none. -/
def Priority.parse (lines : List Bytes) : Option Priority :=
  match Structured.readLines .dictionary lines with
  | some (.dictionary members) => some (Priority.of members)
  | _ => none

/-- How one is written: "Omitting a priority parameter is a signal to use its default value" (RFC 9218, 7). -/
def Priority.write (own : Priority) : Bytes :=
  let members : Structured.Map Structured.Member :=
    (if own.urgency = 3 then [] else [("u", .item { bare := .integer own.urgency })]) ++
      if own.isIncremental then [("i", .item { bare := .boolean true })] else []
  ((Structured.write (.dictionary members)).bind id).getD .empty

/-- What a client asks for, by what it is for: "A client that fetches a document that likely consists of multiple HTTP resources
(e.g., HTML) SHOULD assign the default urgency level to the main resource", and the lowest level "is reserved for background
tasks such as delivery of software updates. This urgency level SHOULD NOT be used for fetching responses that have any impact on
user interaction" (RFC 9218, 4.1). The levels of the other requests are for each browser. -/
inductive Purpose where
  | document
  | background
  | other (priority : Priority)
deriving DecidableEq, Repr

/-- The priority of a purpose. -/
def Purpose.priority : Purpose → Priority
  | .document => {}
  | .background => { urgency := 7 }
  | .other priority => if priority.urgency < 7 then priority else { priority with urgency := 6 }

/-- Which of two requests a client works on first, when it orders its own work by them: "A client MAY use priority values to
make local processing or scheduling choices about the requests it initiates" (RFC 9218, 9). -/
def Priority.isBefore (a b : Priority) : Bool :=
  a.urgency < b.urgency

end Net.Http

namespace Net.Http2

open Net.Http

/-- The frame that changes the priority of a response (RFC 9218, 7.1): it goes "on the control stream", stream 0, and
"communicates a complete set of all priority parameters" (RFC 9218, 7). A client can send one before the stream is open, but not
for a pushed stream that is idle: "Clients MUST NOT provide a prioritized stream ID that refers to a push stream in the "idle"
state", and there is no use in one for a stream that is closed or for which the response is over. -/
def priorityUpdate? (id : Nat) (state : State) (own : Priority) : Option Frame :=
  let isRequest := id % 2 = 1
  let isUseful := if isRequest then (state matches .open | .halfClosedLocal | .idle)
    else (state matches .reservedRemote | .halfClosedLocal)
  if id != 0 && isUseful then some (.priority_update { stream_identifier := 0, prioritized_stream_id := id,
                                                       priority_field_value := own.write }) else none

/-- Which signals a client sends (RFC 9218, 2.1.1): "until the client receives the SETTINGS frame from the server, the client
SHOULD send both the HTTP/2 priority signals and the signals of this prioritization scheme"; when the server says that it does
not look at the former, "it SHOULD stop sending the HTTP/2 priority signals"; and "if the client receives
SETTINGS_NO_RFC7540_PRIORITIES with a value of 0 or if the settings parameter was absent, it SHOULD stop sending PRIORITY_UPDATE
frames", but "MAY continue sending the Priority header field". -/
structure Signals where
  /-- Those of RFC 7540, in `HEADERS` and `PRIORITY`. -/
  hasOld : Bool
  /-- `PRIORITY_UPDATE`. -/
  hasUpdates : Bool
  hasField : Bool := true
deriving DecidableEq, Repr

/-- The signals for what the server has said, or `none` before it has. `ours` is what the client has said: with
`NO_RFC7540_PRIORITIES` it does not use the old ones (RFC 9218, 2.1). -/
def Signals.of (ours : Settings) (theirs : Option Settings) : Signals :=
  match theirs with
  | none => { hasOld := !ours.noPriorities, hasUpdates := true }
  | some theirs => { hasOld := !theirs.noPriorities && !ours.noPriorities, hasUpdates := theirs.noPriorities }

end Net.Http2

namespace Net.Http3

open Net.Http

/-- What a priority in HTTP/3 is for (RFC 9218, 7.2). -/
inductive Prioritized where
  /-- "The request-stream variant of PRIORITY_UPDATE (type=0xF0700) MUST reference a request stream." -/
  | request (stream : Nat)
  /-- "The push-stream variant of PRIORITY_UPDATE (type=0xF0701) MUST reference a promised push stream." -/
  | push (id : Nat)
deriving DecidableEq, Repr

/-- The frame that changes the priority of a response of HTTP/3: it "MUST be sent on the client control stream", for a stream
that the client opens in both directions, "within the client-initiated bidirectional stream limit", `limit`, or for a push that
the server has promised, `promised` (RFC 9218, 7.2). -/
def priorityUpdate? (limit : Nat) (promised : Nat → Bool) (own : Priority) : Prioritized → Option Frame
  | .request stream =>
    if stream % 4 = 0 && stream / 4 < limit then
      some (.priority_update { type := 0xF0700, prioritized_element_id := stream, priority_field_value := own.write }) else none
  | .push id => if promised id then
      some (.priority_update { type := 0xF0701, prioritized_element_id := id, priority_field_value := own.write }) else none

/-- What is wrong with a frame that changes a priority, as an error of the connection (RFC 9218, 7; RFC 9218, 7.2), whose codes
are those of RFC 9114, 8.1: "Servers MUST NOT send PRIORITY_UPDATE frames of either type. If a client receives a PRIORITY_UPDATE
frame, this MUST be treated as a connection error of type H3_FRAME_UNEXPECTED", and so one "on a stream other than the client
control stream". A server can take a value that does not parse as "type H3_GENERAL_PROTOCOL_ERROR". -/
def priorityFailure? (isClient isOnControl : Bool) (value : Bytes) : Option Nat :=
  if isClient || !isOnControl then some 0x0105
  else if (Priority.parse [value]).isNone then some 0x0101 else none

end Net.Http3

namespace Net.Http2

open Net.Http

/-- What a server may say of a priority that does not parse: "Failure to parse the Priority Field Value MAY be treated as a
connection error. In HTTP/2, the error is of type PROTOCOL_ERROR" (RFC 9218, 7). A client gets no such frame
(`Connection.act`). -/
def priorityFailure? (value : Bytes) : Option Failure :=
  if (Priority.parse [value]).isNone then some (.connection ErrorCode.PROTOCOL_ERROR) else none

end Net.Http2

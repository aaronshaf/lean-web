import Net.Tls.Client

/-!
# A client's connection of TLS 1.3

The handshake (`Net.Tls.Client`) in records: bytes of the transport come in, bytes for it go out, and data and events are for
whoever asked. This is where records are taken apart and put together (RFC 9846, 5), alerts are sent and read (RFC 9846, 6), and
keys change (RFC 9846, 4.7.3).
-/

namespace Net.Tls13

open Crypto

/-- What a stack chooses about its records. -/
structure RecordChoices where
  /-- Which versions of a record are taken (`readRecord`). -/
  takesVersion : (isProtected : Bool) → ProtocolVersion → Bool := fun _ _ => true
  /-- "a record containing an initial ClientHello SHOULD have version 0x0301" (RFC 9846, 5.1), and it may have 0x0303. -/
  firstVersion : ProtocolVersion := 0x0301
  /-- How many zeros go behind the content of a protected record, by its type and its bytes: "implementations MAY choose to pad"
  (RFC 9846, 5.4). For handshake messages they "must use the provided record-padding mechanism during the handshake to avoid
  leaking information about the identities due to length" (RFC 9846, F.1), so here these fill 4,096 bytes with their type, or a
  multiple of that. What a browser does is for its profile. Under the keys for early data there are none: "clients SHOULD NOT
  depend on being able to send large quantities of padding in early data records" (RFC 9846, 4.7.1). -/
  padding : Tls.ContentType → Nat → Nat := fun type size => if type == .handshake then 4095 - size % 4096 else 0
  /-- Handshake messages that go out one behind the other under the same keys share their records: they "MAY be coalesced into a
  single TLSPlaintext record" (RFC 9846, 5.1). -/
  coalesces : Bool := true
  /-- Whether a `record_size_limit` of the server is taken that is longer than any record of the version: "A client MAY abort
  the handshake with an "illegal_parameter" alert if the record_size_limit extension includes a value greater than the maximum
  record size permitted by the negotiated protocol version and extensions" (RFC 8449, 4). -/
  takesLongLimit : Bool := true

/-- Whether the server's limit for records is one that a stack does not take, where a record of the version has at most `most`
bytes. -/
def RecordChoices.refusesLimit (own : RecordChoices) (most : Nat) (answered : List Tls.Extension) : Bool :=
  !own.takesLongLimit && ((extension? .record_size_limit answered).bind fun data =>
    (Tls.RecordSizeLimit.codec.parse data).toOption).any (most < ·)

/-- What whoever asked gets to know, and what it has to do. -/
inductive Event where
  /-- Bytes for the application. -/
  | data (bytes : Bytes)
  /-- What the handshake says (`Output`), but for the messages and the keys. -/
  | handshake (what : Output)
  /-- "Upon receiving such an alert, the TLS implementation SHOULD indicate end-of-data to the application" (RFC 9846, 6): the
  peer sends no more. -/
  | ended
  /-- The peer cancels the handshake: it "SHOULD continue to read data from the peer until a "close_notify" is received, though
  they MAY log or otherwise record them" (RFC 9846, 6.1). -/
  | canceled
  /-- The connection is over by an alert of the peer or, `isOurs`, by one of ours: "Upon receiving an error alert, the TLS
  implementation SHOULD indicate an error to the application" (RFC 9846, 6). -/
  | failed (isOurs : Bool) (alert : Tls.AlertDescription)
  /-- The server speaks an older version; these bytes begin with its ServerHello. -/
  | older (bytes : Bytes)
deriving DecidableEq

/-- A connection. -/
structure Connection where
  client : Client
  choices : RecordChoices := {}
  /-- How we write and read now, and none before there are keys. -/
  writes : Option (Level × Direction) := none
  reads : Option (Level × Direction) := none
  /-- Bytes of the transport that are no whole record. -/
  buffer : Bytes := .empty
  /-- Handshake messages that are not whole: "Handshake messages MAY be coalesced into a single TLSPlaintext record or
  fragmented across several records" (RFC 9846, 5.1). -/
  pending : Bytes := .empty
  /-- How many bytes of early data still may go out: `max_early_data_size`, where "[o]nly Application Data payload (i.e.,
  plaintext but not padding or the inner content type byte) is counted" (RFC 9846, 4.7.1). -/
  earlyLeft : Nat := 0
  /-- We have asked for new keys of the peer and have not got them. -/
  isWaitingForKeys : Bool := false
  /-- A `KeyUpdate` is owed "prior to sending its next Application Data record" (RFC 9846, 4.7.3). -/
  owesUpdate : Bool := false
  /-- How many bytes of cleartext, with their type and padding, a record has at most, for what we send and for what we get
  (`recordLimits`). -/
  theirLimit : Nat := largestContent + 1
  ourLimit : Nat := largestContent + 1
  /-- We have said `close_notify`, and the peer has. -/
  isWriteClosed : Bool := false
  isReadClosed : Bool := false
  isOver : Bool := false

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome := Connection × Bytes × List Event

/-- One step behind another. -/
def andThen (first : Outcome) (next : Connection → Outcome) : Outcome :=
  let (own, bytes, events) := first
  if own.isOver then first else let (own, more, others) := next own; (own, bytes ++ more, events ++ others)

/-! ## What goes out -/

/-- A record of this type, or as many as its bytes need, under the keys of now, with the padding that the stack chooses. `none`
when the keys are spent, which is after `mostRecords` records (RFC 9846, 5.5), and for a type that TLS 1.3 has not:
"Implementations MUST NOT send record types not defined in this document unless negotiated by some extension" (RFC 9846, 5). A
`change_cipher_spec` has no protection and does not come this way. Nothing goes out behind our `close_notify`: it says "that the
sender will not send any more messages on this connection" (RFC 9846, 6.1). -/
def Connection.write (own : Connection) (type : Tls.ContentType) (bytes : Bytes) (version : ProtocolVersion := 0x0303) :
    Option (Connection × Bytes) := do
  guard ([.handshake, .alert, .application_data].contains type)
  if own.isWriteClosed then return (own, .empty)
  match own.writes with
  | none => return (own, ← plainRecords type bytes version)
  | some (level, direction) =>
    let most := min largestContent (own.theirLimit - 1)
    let pieces := if bytes.size = 0 then [bytes] else fragments most bytes
    let (direction, out) ← pieces.foldlM (fun (direction, out) piece => do
      guard (direction.sequence < direction.suite.mostRecords)
      let room := own.theirLimit - 1 - piece.size
      let padding := if level == .early then 0 else own.choices.padding type piece.size
      let (direction, record) ← direction.seal type piece (min padding room) own.theirLimit
      return (direction, out ++ record)) (direction, .empty)
    return ({ own with writes := some (level, direction) }, out)

/-- An alert: `close_notify` and `user_canceled` are warnings, and "[a]ll the alerts listed in Section 6.2 MUST be sent with
AlertLevel=fatal" (RFC 9846, 6 and 6.1). It is a record of its own (RFC 9846, 5.1), "encrypted as specified by the current
connection state" (RFC 9846, 6). -/
def Connection.alert (own : Connection) (description : Tls.AlertDescription) : Connection × Bytes :=
  let level : Tls.AlertLevel := if [.close_notify, .user_canceled].contains description then .warning else .fatal
  let own := match own.writes, own.client.handshake.client with
    -- "clients may send alerts that derive from post-ServerHello messages in the clear or with the early data keys. If clients
    -- need to send such alerts, they SHOULD first rekey to the handshake keys if possible" (RFC 9846, A.1).
    | some (.early, _), secret => if secret.isEmpty then own else
      { own with writes := ((Suite.of own.client.suite).bind (Direction.of · secret)).map fun direction =>
                 (.handshake, direction) }
    | _, _ => own
  ((Tls.Alert.codec.write { level, description }).toOption.bind (own.write .alert)).getD (own, .empty)

/-- The end with an error of ours: "it SHOULD send an appropriate fatal alert and MUST close the connection without sending or
receiving any additional data" (RFC 9846, 6.2). Its secrets go too: "Servers and clients MUST forget the secret values and keys
established in failed connections" (RFC 9846, 6). -/
def Connection.fail (own : Connection) (why : Failure) : Outcome :=
  let (_, bytes) := own.alert why
  ({ client := { offer := own.client.offer, chance := { random := .empty }, stage := .failed }, isOver := true }, bytes,
    [.failed true why])

/-- Messages that go out one behind the other under the same keys as one. -/
def coalesced : List Output → List Output
  | [] => []
  | output :: more => match output, coalesced more with
    | .send level message, .send other next :: rest =>
      if level == other then .send level (message ++ next) :: rest else output :: .send other next :: rest
    | _, rest => output :: rest

/-- What the handshake asks for, one after the other. -/
def Connection.perform (own : Connection) (outputs : List Output) : Outcome :=
  (if own.choices.coalesces then coalesced outputs else outputs).foldl (fun now output => andThen now fun own =>
    let direction (suite : Tls.CipherSuite) (secret : Bytes) := (Suite.of suite).bind (Direction.of · secret)
    match output with
    | .send level message =>
      -- A second ClientHello goes out as it is, also where early data went before it; there are none behind it (RFC 9846,
      -- 4.2.2).
      let own := if level == .plain then
        { own with writes := none, earlyLeft := if own.client.hasEarly then own.earlyLeft else 0 } else own
      let version := if own.client.messages.length = 1 then own.choices.firstVersion else 0x0303
      match own.write .handshake message version with
      | some (own, bytes) => (own, bytes, [])
      | none => own.fail .internal_error
    | .writeWith level suite secret => match direction suite secret with
      | some direction => ({ own with writes := some (level, direction) }, .empty, [])
      | none => own.fail .internal_error
    | .readWith level suite secret =>
      -- "Implementations MUST verify that all messages immediately preceding a key change align with a record boundary; if not,
      -- then they MUST terminate the connection with an "unexpected_message" alert" (RFC 9846, 5.1).
      if !own.pending.isEmpty then own.fail .unexpected_message
      else match direction suite secret with
        | some direction => ({ own with reads := some (level, direction) }, .empty, [])
        | none => own.fail .internal_error
    | .changeCipherSpec =>
      (own, if own.isWriteClosed then .empty
        else RawRecord.write { type := .change_cipher_spec, version := 0x0303, body := ⟨#[1]⟩ }, [])
    | .accepted protocol extensions =>
      match recordLimits own.client.offer.others extensions with
      | .ok (theirLimit, ourLimit) =>
        ({ own with theirLimit, ourLimit }, .empty, [.handshake (.accepted protocol extensions)])
      | .error why => own.fail why
    | output => (own, .empty, [.handshake output])) (own, .empty, [])

/-- A step of the handshake. A limit that the stack does not take ends it (`RecordChoices.takesLongLimit`). -/
def Connection.follow (own : Connection) : Step → Outcome
  | .ok (client, outputs) =>
    let isRefused := outputs.any fun
      | .accepted _ extensions => own.choices.refusesLimit (largestContent + 1) extensions
      | _ => false
    if isRefused then own.fail .illegal_parameter else { own with client }.perform outputs
  | .error why => own.fail why

/-! ## Beginning -/

/-- A connection from its beginning, with the bytes of the first flight. -/
def Connection.of (choices : RecordChoices) (psks : List (PreShared × Nat)) (begun : Client × List Output) : Outcome :=
  let early := if begun.1.hasEarly then (psks.head?.map (·.1.mostEarly)).getD 0 else 0
  { client := begun.1, choices, earlyLeft := early : Connection }.perform begun.2

/-- A connection for an offer that keeps the rules (`Client.start`). Every byte of it is in records whose version is 0x0301 or
0x0303: "Implementations MUST NOT send any records with a version less than 0x0300", nor "an SSL version 2.0 compatible
CLIENT-HELLO" (RFC 9846, E.5). -/
def Connection.start (choices : RecordChoices) (offer : Offer) (chance : Chance) (psks : List (PreShared × Nat) :=
  []) (hasEarly : Bool := false)
    (now : Nat := 0) : Option Outcome :=
  if offer.carrier == .records && [0x0301, 0x0303].contains choices.firstVersion then
    (Client.start offer chance psks hasEarly now).map (Connection.of choices psks) else none

/-! ## New keys -/

/-- New keys for what we write: "After sending a KeyUpdate message, the sender SHALL send all its traffic using the next
generation of keys", and it is under the old ones itself (RFC 9846, 4.7.3). One that we owe has "request_update set to
"update_not_requested"", so one that asks does not pay it. With `asks` the peer has to change its keys too, for which one asks
only once until they come. `none` before the handshake is complete, and when there were 2^48 - 1 of them already. -/
def Connection.updateKeys (own : Connection) (asks : Bool) : Option (Connection × Bytes) := do
  let some (.application, direction) := own.writes | none
  guard (!own.isOver && !own.isWriteClosed && direction.updates < 2 ^ 48 - 1 && !(asks && own.isWaitingForKeys))
  let message ← writeMessage .key_update (.key_update { request_update := if asks then .update_requested
                                                        else .update_not_requested })
  let (own, bytes) ← own.write .handshake message
  let (_, direction) ← own.writes
  let next ← direction.next
  return ({ own with writes := some (.application, next), owesUpdate := own.owesUpdate &&
                     asks, isWaitingForKeys := own.isWaitingForKeys || asks }, bytes)

/-- A `KeyUpdate` of the peer: "Upon receiving a KeyUpdate, the receiver MUST update its receiving keys", and "all messages
immediately preceding a key change" end with their record (RFC 9846, 5.1). One that asks for ours is owed, but not when we have
changed them as often as one may (RFC 9846, 4.7.3). -/
def Connection.takeUpdate (own : Connection) (request : Tls.KeyUpdateRequest) : Outcome :=
  if !own.pending.isEmpty then own.fail .unexpected_message
  else if request != .update_not_requested && request != .update_requested then own.fail .illegal_parameter
  else match own.reads with
    | some (.application, direction) => match direction.next with
      | some next =>
        ({ own with reads := some (.application, next), isWaitingForKeys := false, owesUpdate := own.owesUpdate ||
                    request == .update_requested },
          .empty, [])
      | none => own.fail .internal_error
    -- "Implementations that receive a KeyUpdate message prior to receiving a Finished message MUST terminate the connection
    -- with an "unexpected_message" alert" (RFC 9846, 4.7.3).
    | _ => own.fail .unexpected_message

/-! ## What comes in -/

/-- The handshake messages that are whole in these bytes, and what is left: 1 byte for the type, 3 for the length (RFC 9846, 4).
-/
def messagesOf (bytes : Bytes) : List Bytes × Bytes :=
  go bytes.size [] bytes
where
  go : Nat → List Bytes → Bytes → List Bytes × Bytes
    | 0, done, rest => (done.reverse, rest)
    | fuel + 1, done, rest =>
      let at_ (i : Nat) := (rest[i]?.getD 0).toNat
      let size := 4 + at_ 1 * 65536 + at_ 2 * 256 + at_ 3
      if rest.size < 4 || rest.size < size then (done.reverse, rest)
        else go fuel (rest.extract 0 size :: done) (rest.extract size rest.size)

/-- Whether a message is a HelloRequest of TLS 1.2 that a client passes over. Before the ServerHello nobody knows which version
the server speaks, and where TLS 1.2 is offered "[t]his message will be ignored by the client if the client is currently
negotiating a session" (RFC 5246, 7.4.1.1): behind a ClientHello "[a]ny handshake message returned by the server, except for a
HelloRequest, is treated as a fatal error" (RFC 5246, 7.4.1.2) but for the one that is due. It is in no transcript (RFC 5246,
7.4.1.1). TLS 1.3 has no such message. -/
def Client.ignores (own : Client) (message : Bytes) : Bool :=
  own.stage == .hello false && own.offer.versions.contains own.offer.carrier.version12 &&
    message == ⟨#[Tls.HandshakeType.hello_request.value.toUInt8, 0, 0, 0]⟩

/-- Handshake messages of a record. "Implementations MUST NOT send zero-length fragments of Handshake types" (RFC 9846, 5.1),
and one that comes "MUST terminate the connection with an "unexpected_message" alert" (RFC 9846, 5.4). -/
def Connection.takeHandshake (own : Connection) (content : Bytes) (ages : List Nat) : Outcome :=
  if content.size = 0 then own.fail .unexpected_message
  else
    let (messages, _) := messagesOf (own.pending ++ content)
    let sizes := (messages.map (·.size)).sum
    let whole := own.pending ++ content
    let length := (whole.extract (sizes + 1) (sizes + 4)).foldl (fun all b => 256 * all + b.toNat) 0
    if sizes + 4 ≤ whole.size && own.client.offer.mostMessage < length then own.fail .decode_error
    else (messages.foldl (fun (now, at_) message =>
      (andThen now fun own =>
        -- What is behind this message, for a key change has to end with it.
        let own := { own with pending := whole.extract (at_ + message.size) whole.size }
        if own.client.ignores message then (own, .empty, [])
        else if message[0]? == some Tls.HandshakeType.key_update.value.toUInt8 && own.client.stage == .connected then
          match (Handshake.codec own.client.hash.outputSize .X509).parse message with
          | .ok { variant := .key_update update, .. } => own.takeUpdate update.request_update
          | _ => own.fail .decode_error
        else
          let outcome := own.follow (own.client.receive message ages)
          let (after, bytes, events) := outcome
          if after.client.stage == .older then ({ after with isOver := true }, bytes, events ++ [.older message]) else outcome,
        at_ + message.size)) (({ own with pending := whole.extract sizes whole.size }, .empty, []), 0)).1

/-- An alert of the peer: "a record with an Alert type MUST contain exactly one message" (RFC 9846, 5.1). `close_notify` ends
its direction only; `user_canceled` says nothing yet; and "[a]ll the alerts listed in Section 6.2 […] MUST be treated as error
alerts when received regardless of the AlertLevel in the message. Unknown Alert types MUST be treated as error alerts" (RFC
9846, 6). -/
def Connection.takeAlert (own : Connection) (content : Bytes) : Outcome :=
  if content.size = 0 then own.fail .unexpected_message
  else match Tls.Alert.codec.parse content with
    | .error _ => own.fail .decode_error
    | .ok alert =>
      if alert.description == .close_notify then ({ own with isReadClosed := true }, .empty, [.ended])
      else if alert.description == .user_canceled then (own, .empty, [.canceled])
      -- "Upon transmission or receipt of a fatal alert message, both parties MUST immediately close the connection" (RFC 9846,
      -- 6.2).
      else ({ client := { offer := own.client.offer, chance := { random := .empty }, stage := .failed }, isOver := true },
        .empty,
        [.failed false alert.description])

/-- What a record has, by its type. Between the pieces of a handshake message no other record may come (RFC 9846, 5.1), and
application data only under their own keys: "Application Data messages are always protected" (RFC 9846, 5.1). -/
def Connection.takeContent (own : Connection) (type : Tls.ContentType) (content : Bytes) (ages : List Nat) : Outcome :=
  if type != .handshake && !own.pending.isEmpty then own.fail .unexpected_message
  else if type == .handshake then own.takeHandshake content ages
  else if type == .alert then own.takeAlert content
  else if type == .application_data then
    if own.reads.any (·.1 == .application) then (own, .empty, if content.size = 0 then [] else [.data content])
      else own.fail .unexpected_message
  -- "If a TLS implementation receives an unexpected record type, it MUST terminate the connection with an "unexpected_message"
  -- alert" (RFC 9846, 5), and so for a protected `change_cipher_spec`.
  else own.fail .unexpected_message

/-- One record. A `change_cipher_spec` of the single byte 1 without protection says nothing: "at any time after the first
ClientHello message has been sent or received and before the peer's Finished message has been received" one "MUST simply drop it
without further processing", and any other one is an unexpected message (RFC 9846, 5). Once there are keys, all others are
protected. Where a lower limit was agreed, one that is longer than it with the 16 bytes of a tag is an overflow "without
decrypting the message" (RFC 6066, 4). -/
def Connection.takeRecord (own : Connection) (record : RawRecord) (ages : List Nat) : Outcome :=
  if record.type == .change_cipher_spec then
    let isBefore := own.client.stage matches .hello _ | .extensions | .certificate _ | .verify | .finished
    if record.body == ⟨#[1]⟩ && isBefore then (own, .empty, []) else own.fail .unexpected_message
  else match own.reads with
    | none => if record.type == .application_data then own.fail .unexpected_message
        else own.takeContent record.type record.body ages
    | some (level, direction) =>
      if record.type != .application_data then own.fail .unexpected_message
      else if own.ourLimit ≤ largestContent && own.ourLimit + 16 < record.body.size then own.fail .record_overflow
      else match direction.unseal record own.ourLimit with
        | .error why => own.fail why
        | .ok (direction, type, content) => { own with reads := some (level, direction) }.takeContent type content ages

/-- With more bytes of the transport. "Any data received after a closure alert has been received MUST be ignored" (RFC 9846,
6.1). While the client waits for what is said of the certificates, or for its own, what comes is kept: "[o]nce a side has sent
its Finished message and has received and validated the Finished message from its peer, it may begin to send and receive
Application Data over the connection" (RFC 9846, 4.5.3). What comes behind the ServerHello of an older version is kept too, for
whoever goes on with that. -/
def Connection.received (own : Connection) (bytes : Bytes) (ages : List Nat := []) : Outcome :=
  let all := own.buffer ++ bytes
  go (all.size + 1) ({ own with buffer := .empty }, .empty, []) all
where
  go : Nat → Outcome → Bytes → Outcome
    | 0, now, _ => now
    | fuel + 1, now, rest =>
      if now.1.client.stage == .answer || now.1.client.stage == .older then ({ now.1 with buffer := rest }, now.2.1, now.2.2)
      else if now.1.isOver || now.1.isReadClosed then now
      else match readRecord now.1.reads.isSome now.1.choices.takesVersion rest with
        | none => ({ now.1 with buffer := rest }, now.2.1, now.2.2)
        | some (.error why, _) => andThen now (·.fail why)
        | some (.ok record, size) => go fuel (andThen now (·.takeRecord record ages)) (rest.extract size rest.size)

/-- The transport ended. Without a `close_notify` the data may be cut off: "the TLS implementation MUST receive a "close_notify"
alert before indicating end-of-data to the application layer" (RFC 9846, 6.1), so whoever asked gets no `ended`. -/
def Connection.transportEnded (own : Connection) : Connection × Bool :=
  ({ own with isOver := true }, own.isReadClosed)

/-! ## Data -/

/-- Bytes of the application. They go under the keys for application data once the client has sent its `Finished`: "Application
Data MUST NOT be sent prior to sending the Finished message, except as specified in Section 2.3" (RFC 9846, 2), which are early
data, as many as the ticket is good for. A `KeyUpdate` that is owed goes first, and one of our own before the keys are spent
(RFC 9846, 5.5). `none` when nothing can be sent now; for early data keys do not change, so then they end: "implementations MUST
NOT exceed the limits when sending early data" (RFC 9846, 5.5). No bytes are a record too: "Zero-length fragments of Application
Data […] MAY be sent, as they are potentially useful as a traffic analysis countermeasure" (RFC 9846, 5.1). -/
def Connection.send (own : Connection) (bytes : Bytes) : Option (Connection × Bytes) := do
  guard (!own.isOver && !own.isWriteClosed)
  match own.writes with
  | some (.early, direction) =>
    guard (own.client.hasEarly && own.client.stage matches .hello _ | .extensions | .certificate _ | .verify | .finished)
    guard (bytes.size ≤ own.earlyLeft && direction.sequence + bytes.size / largestContent + 2 < direction.suite.mostRecords)
    let (own, out) ← own.write .application_data bytes
    return ({ own with earlyLeft := own.earlyLeft - bytes.size }, out)
  | some (.application, _) =>
    let (own, first) ← if own.owesUpdate then
      (own.updateKeys false).orElse fun _ => some ({ own with owesUpdate := false }, .empty) else some (own, .empty)
    let pieces := if bytes.size = 0 then [bytes] else fragments (min largestContent (own.theirLimit - 1)) bytes
    pieces.foldlM (fun (own, out) piece => do
      let (own, more) ← if own.writes.any (·.2.isSpent) then own.updateKeys false else some (own, .empty)
      let (own, record) ← own.write .application_data piece
      return (own, out ++ more ++ record)) (own, first)
  | _ => none

/-- What somebody says of the server's certificates, and then what has come meanwhile. -/
def Connection.certified (own : Connection) (said : Except Problem Subject) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.certified said)) (·.received .empty)

/-- The certificate for the request of the server, during the handshake. -/
def Connection.identified (own : Connection) (identity : Identity) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.identified identity)) (·.received .empty)

/-- The answer to a request that came behind the handshake (`Client.answer`): "All of the client's messages for a given response
MUST appear consecutively on the wire with no intervening messages of other type or from other responses" (RFC 9846, 4.7.2). So
when it has more records than the keys are good for, new keys come before all of it (RFC 9846, 5.5), and its `Finished` is under
their secret; one that the longest limit has no room for ends the connection. Behind our own `close_notify` there is no answer, for
nothing goes out any more (RFC 9846, 6.1). -/
def Connection.answer (own : Connection) (request : CertificateRequest) (identity : Identity) : Outcome :=
  if own.isOver || own.isWriteClosed then (own, .empty, []) else
  let raw := writeMessage .certificate_request (.certificate_request request) own.client.hash.outputSize
  let under (own : Connection) : Option (Direction × Step) := match own.writes, raw with
    | some (.application, direction), some raw =>
      some (direction, own.client.answer request raw direction.secret identity)
    | _, _ => none
  match under own with
  | none => (own, .empty, [])
  | some (direction, step) =>
    let most := min largestContent (own.theirLimit - 1)
    let records := match step with
      | .ok (_, outputs) => ((if own.choices.coalesces then coalesced outputs else outputs).map fun
        | .send _ message => (message.size + most - 1) / most
        | _ => 0).sum
      | .error _ => 0
    -- One is left for a `KeyUpdate` behind it, as in `Direction.isSpent`.
    if direction.sequence + records < direction.suite.mostRecords then own.follow step
    else match own.updateKeys false with
      | none => own.fail .internal_error
      | some (own, out) => match under own with
        | none => (own, out, [])
        | some (_, step) => andThen (own, out, []) (·.follow step)

/-- The end of what we send: "Each party MUST send a "close_notify" alert before closing its write side of the connection,
unless it has already sent some error alert. This does not have any effect on its read side of the connection" (RFC 9846, 6.1).
In the middle of a handshake `user_canceled` goes before it. -/
def Connection.close (own : Connection) : Connection × Bytes :=
  if own.isOver || own.isWriteClosed then (own, .empty)
  else
    let (own, first) := if own.client.stage == .connected then (own, .empty) else own.alert .user_canceled
    let (own, last) := own.alert .close_notify
    ({ own with isWriteClosed := true }, first ++ last)

end Net.Tls13

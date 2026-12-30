import Compression.Deflate.Messages

/-!
# How both sides agree on compressed messages (RFC 7692 §7, §7.1)

"The registered extension name for this extension is "permessage-deflate". Four extension parameters are defined for
"permessage-deflate" to help endpoints manage per-connection resource usage" (§7). A client offers the extension with some of
them, a server answers with some, and that is the agreement. Here are the parameters by their names and values, and what each side
says to them. How they are written in a header, as a list of extensions with their parameters, is spec 069's, and who offers what
is up to the client: `Said.parameters` writes any offer.
-/

namespace Compression.Deflate

open Gen.Deflate

/-- The parameters of an extension as a header has them: a name, and a value if there is one, without the quotation marks that
it may have. -/
abbrev Parameters := List (String × Option String)

/-- What the parameters of an extension say when both sides know them. "All four parameters are defined for both a client's
extension negotiation offer and a server's extension negotiation response." (§7) "The extension parameters with the "client_" prefix are
used by the client to configure its compressor and by the server to configure its decompressor. The extension parameters with the
"server_" prefix are used by the server to configure its compressor and by the client to configure its decompressor" (§7). -/
structure Said where
  /-- "By including this extension parameter in an extension negotiation offer, a client prevents the peer server from using
  context takeover. If the peer server doesn't use context takeover, the client doesn't need to reserve memory to retain the LZ77
  sliding window between messages. Absence of this extension parameter in an extension negotiation offer indicates that the client
  can decompress a message that the server built using context takeover" (§7.1.1.1). -/
  serverNoTakeover : Bool := false
  /-- "By including this extension parameter in an extension negotiation offer, a client informs the peer server of a hint that
  even if the server doesn't include the "client_no_context_takeover" extension parameter in the corresponding extension
  negotiation response to the offer, the client is not going to use context takeover." "By including the
  "client_no_context_takeover" extension parameter in an extension negotiation response, a server prevents the peer client from
  using context takeover. This reduces the amount of memory that the server has to reserve for the connection. Absence of this
  extension parameter in an extension negotiation response indicates that the server can decompress messages built by the client
  using context takeover" (§7.1.1.2). -/
  clientNoTakeover : Bool := false
  /-- "By including this parameter in an extension negotiation offer, a client limits the LZ77 sliding window size that the server
  will use to compress messages. If the peer server uses a small LZ77 sliding window to compress messages, the client can reduce
  the memory needed for the LZ77 sliding window" (§7.1.2.1). -/
  serverWindowBits : Option Nat := none
  /-- "By including this parameter in an offer, a client informs the peer server that the client supports the
  "client_max_window_bits" extension parameter in an extension negotiation response and, optionally, a hint by attaching a value
  to the parameter. If the "client_max_window_bits" extension parameter in an extension negotiation offer has a value, the
  parameter also informs the peer server of a hint that even if the server doesn't include the "client_max_window_bits" extension
  parameter in the corresponding extension negotiation response with a value greater than the one in the extension negotiation
  offer or if the server doesn't include the extension parameter at all, the client is not going to use an LZ77 sliding window size
  greater than the size specified by the value in the extension negotiation offer to compress messages." "By including this
  extension parameter in an extension negotiation response, a server limits the LZ77 sliding window size that the client uses to
  compress messages. This reduces the amount of memory for the decompression context that the server has to reserve for the
  connection" (§7.1.2.2). `some none` is the parameter without a value. -/
  clientWindowBits : Option (Option Nat) := none
deriving Repr, DecidableEq

/-! ## Values -/

/-- "This parameter has a decimal integer value without leading zeroes between 8 to 15, inclusive, indicating the base-2 logarithm
of the LZ77 sliding window size, and MUST conform to the ABNF below. server-max-window-bits = 1*DIGIT" (§7.1.2.1). -/
def windowBits? (value : String) : Option Nat :=
  (List.range' Messages.leastWindowBits (Messages.mostWindowBits + 1 - Messages.leastWindowBits)).find? (toString · == value)

/-- What is wrong with the parameters of an offer or a response. "A server MUST decline an extension negotiation offer for this
extension if any of the following conditions are met", and "A client MUST _Fail the WebSocket Connection_ if the peer server
accepted an extension negotiation offer for this extension with an extension negotiation response meeting any of the following
conditions" (§7): they are the same for both, but for what each of them supports. -/
inductive ParameterError where
  /-- "The negotiation offer contains an extension parameter not defined for use in an offer", and "The negotiation response
  contains an extension parameter not defined for use in a response" (§7). -/
  | notDefined
  /-- "The negotiation offer contains an extension parameter with an invalid value", and "The negotiation response contains an
  extension parameter with an invalid value" (§7). -/
  | invalidValue
  /-- "The negotiation offer contains multiple extension parameters with the same name", and "The negotiation response contains
  multiple extension parameters with the same name" (§7). -/
  | twice
  /-- "The server doesn't support the offered configuration", and "The client does not support the configuration that the response
  represents" (§7). -/
  | notSupported
deriving Repr, DecidableEq

/-- Whether the parameters are those of an offer or of a response, in which one of them has other values. -/
inductive Side where
  | offer
  | response
deriving Repr, DecidableEq

/-- What one more parameter says. The first two have no value: "This extension parameter has no value" (§7.1.1.1, §7.1.1.2). In an
offer, "client_max_window_bits" "has no value or a decimal integer value without leading zeroes between 8 to 15 inclusive
indicating the base-2 logarithm of the LZ77 sliding window size", and "If a value is specified for this parameter, the value MUST
conform to the ABNF below. client-max-window-bits = 1*DIGIT" (§7.1.2.2). In a response it "has a decimal integer value without
leading zeroes between 8 to 15 inclusive indicating the base-2 logarithm of the LZ77 sliding window size and MUST conform to the
ABNF below. client-max-window-bits = 1*DIGIT" (§7.1.2.2). Names are those of the text, letter by letter: RFC 7692 says of none that
its case does not matter. -/
def Said.with (side : Side) (s : Said) : String × Option String → Except ParameterError Said
  | (name, value) =>
    if name = Messages.serverNoContextTakeover then
      match value with
      | some _ => .error .invalidValue
      | none => .ok { s with serverNoTakeover := true }
    else if name = Messages.clientNoContextTakeover then
      match value with
      | some _ => .error .invalidValue
      | none => .ok { s with clientNoTakeover := true }
    else if name = Messages.serverMaxWindowBits then
      match value.bind windowBits? with
      | some bits => .ok { s with serverWindowBits := some bits }
      | none => .error .invalidValue
    else if name = Messages.clientMaxWindowBits then
      match value, side with
      | none, .offer => .ok { s with clientWindowBits := some none }
      | none, .response => .error .invalidValue
      | some value, _ => match windowBits? value with
        | some bits => .ok { s with clientWindowBits := some (some bits) }
        | none => .error .invalidValue
    else .error .notDefined

/-- What the parameters of an extension say, or what is wrong with them. -/
def Said.of (side : Side) (parameters : Parameters) : Except ParameterError Said := do
  let said ← parameters.foldlM (·.with side) {}
  if (parameters.map (·.1)).Nodup then pure said else .error .twice

/-! ## The server -/

/-- What a server supports. "It is RECOMMENDED that a server supports the "server_no_context_takeover" extension parameter in an
extension negotiation offer" (§7.1.1.1). -/
structure Server where
  noTakeover : Bool := true
  /-- "A server declines an extension negotiation offer with this parameter if the server doesn't support it" (§7.1.2.1). -/
  windowBits : Bool := true
deriving Repr, DecidableEq

/-- Whether a server may answer an offer with this, "in the corresponding extension negotiation response to the offer". -/
structure Answers (server : Server) (offer response : Said) : Prop where
  /-- "A server accepts an extension negotiation offer that includes the "server_no_context_takeover" extension parameter by
  including the "server_no_context_takeover" extension parameter in the corresponding extension negotiation response to send back
  to the client. The "server_no_context_takeover" extension parameter in an extension negotiation response has no value." "A server
  MAY include the "server_no_context_takeover" extension parameter in an extension negotiation response even if the extension
  negotiation offer being accepted by the extension negotiation response didn't include the "server_no_context_takeover" extension
  parameter" (§7.1.1.1). -/
  serverNoTakeover : offer.serverNoTakeover = true → response.serverNoTakeover = true ∧ server.noTakeover = true
  /-- "A server accepts an extension negotiation offer with this parameter by including the "server_max_window_bits" extension
  parameter in the extension negotiation response to send back to the client with the same or smaller value as the offer." "A
  server MAY include the "server_max_window_bits" extension parameter in an extension negotiation response even if the extension
  negotiation offer being accepted by the response didn't include the "server_max_window_bits" extension parameter"
  (§7.1.2.1). -/
  serverWindowBits : ∀ bits, offer.serverWindowBits = some bits →
    server.windowBits = true ∧ ∃ own, response.serverWindowBits = some own ∧ own ≤ bits
  /-- "If a received extension negotiation offer doesn't have the "client_max_window_bits" extension parameter, the corresponding
  extension negotiation response to the offer MUST NOT include the "client_max_window_bits" extension parameter" (§7.1.2.2). To the
  simplest offer that is: "Since the "client_max_window_bits" extension parameter is not included in this extension negotiation
  offer, the server must not accept the offer with an extension negotiation response that includes the "client_max_window_bits"
  extension parameter" (§7.1.3). -/
  clientWindowBits : response.clientWindowBits.isSome → offer.clientWindowBits.isSome
  /-- The values are those that there are. "A server MAY include the "client_no_context_takeover" extension parameter in an
  extension negotiation response. If the received extension negotiation offer includes the "client_no_context_takeover" extension
  parameter, the server may either ignore the parameter or use the parameter to avoid taking over the LZ77 sliding window
  unnecessarily by including the "client_no_context_takeover" extension parameter in the corresponding extension negotiation
  response to the offer. The "client_no_context_takeover" extension parameter in an extension negotiation response has no value"
  (§7.1.1.2), so this one says nothing of it. -/
  values : (∀ bits, response.serverWindowBits = some bits → Messages.leastWindowBits ≤ bits ∧ bits ≤ Messages.mostWindowBits) ∧
    ∀ own, response.clientWindowBits = some own → ∃ bits, own = some bits ∧ Messages.leastWindowBits ≤ bits ∧
      bits ≤ Messages.mostWindowBits

/-- The response that takes every hint of the offer: "If a received extension negotiation offer has the "client_max_window_bits"
extension parameter, the server MAY include the "client_max_window_bits" extension parameter in the corresponding extension
negotiation response to the offer. If the "client_max_window_bits" extension parameter in a received extension negotiation offer
has a value, the server may either ignore this value or use this value to avoid allocating an unnecessarily big LZ77 sliding
window by including the "client_max_window_bits" extension parameter in the corresponding extension negotiation response to the
offer with a value equal to or smaller than the received value" (§7.1.2.2). `none` when the server declines. -/
def Server.answer (server : Server) (offer : Said) : Option Said :=
  if offer.serverNoTakeover && !server.noTakeover then none
  else if offer.serverWindowBits.isSome && !server.windowBits then none
  else some { offer with clientWindowBits := match offer.clientWindowBits with
    | some (some bits) => some (some bits)
    | _ => none }

/-! ## The client -/

/-- What a client supports. "A client MUST support the "client_no_context_takeover" extension parameter in an extension negotiation
response" (§7.1.1.2), so there is no choice about it, and by an offer with "client_max_window_bits" a client says that it supports
that one. By erratum 4982 (`docs/spec-issues/websocket-no-context-takeover.md`) it takes "server_no_context_takeover" whether it
offered it or not, so the only thing that it can refuse is a window that is larger than the one that it asked for. -/
def supports (offer response : Said) : Bool :=
  -- "By including this parameter in an extension negotiation offer, a client limits the LZ77 sliding window size that the server
  -- will use to compress messages", and a server that takes the offer says so.
  (!offer.serverNoTakeover || response.serverNoTakeover) &&
  (match offer.serverWindowBits, response.serverWindowBits with
    | some most, some bits => bits ≤ most
    | some _, none => false
    | none, _ => true) &&
  (response.clientWindowBits.isNone || offer.clientWindowBits.isSome)

/-- What a client makes of a response to its offer: how it reads the messages of the server, and how it may write its own. -/
def agreed (offer response : Said) : Except ParameterError (Agreement × Agreement) :=
  if supports offer response then
    .ok ({ windowBits := response.serverWindowBits.getD Messages.mostWindowBits, noTakeover := response.serverNoTakeover },
      { windowBits := (response.clientWindowBits.bind id).getD Messages.mostWindowBits, noTakeover := response.clientNoTakeover })
  else .error .notSupported

/-- The parameters of an offer or a response. A client offers what it likes: "A client MAY include the "server_no_context_takeover"
extension parameter in an extension negotiation offer" (§7.1.1.1), "A client MAY include the "client_no_context_takeover" extension
parameter in an extension negotiation offer" (§7.1.1.2), "A client MAY include the "server_max_window_bits" extension parameter in an
extension negotiation offer" (§7.1.2.1), and "A client MAY include the "client_max_window_bits" extension parameter in an extension
negotiation offer" (§7.1.2.2). -/
def Said.parameters (s : Said) : Parameters :=
  (if s.serverNoTakeover then [(Messages.serverNoContextTakeover, none)] else []) ++
  (if s.clientNoTakeover then [(Messages.clientNoContextTakeover, none)] else []) ++
  (match s.serverWindowBits with
    | some bits => [(Messages.serverMaxWindowBits, some (toString bits))]
    | none => []) ++
  match s.clientWindowBits with
    | some value => [(Messages.clientMaxWindowBits, value.map toString)]
    | none => []

/-! ## The laws -/

/-- The values that a parameter may have are found again by their names. -/
theorem windowBits_toString {bits : Nat} (h : Messages.leastWindowBits ≤ bits) (h' : bits ≤ Messages.mostWindowBits) :
    windowBits? (toString bits) = some bits := by
  have : ∀ bits, bits < 16 → 8 ≤ bits → windowBits? (toString bits) = some bits := by decide +kernel
  exact this bits (Nat.lt_succ_of_le h') h

theorem windowBits_range {value : String} {bits : Nat} (h : windowBits? value = some bits) :
    Messages.leastWindowBits ≤ bits ∧ bits ≤ Messages.mostWindowBits := by
  have := List.mem_of_find?_eq_some h
  rw [List.mem_range'_1] at this
  exact ⟨this.1, by
    have h1 : Messages.leastWindowBits = 8 := rfl
    have h2 : Messages.mostWindowBits = 15 := rfl
    omega⟩

/-- What an offer or a response says has values that there are. -/
def Said.Valid (side : Side) (s : Said) : Prop :=
  (∀ bits, s.serverWindowBits = some bits → Messages.leastWindowBits ≤ bits ∧ bits ≤ Messages.mostWindowBits) ∧
  ∀ value, s.clientWindowBits = some value → match value with
    | some bits => Messages.leastWindowBits ≤ bits ∧ bits ≤ Messages.mostWindowBits
    | none => side = .offer

/-- spec 062 FR12: what is written is read as what was said. -/
theorem said_of_parameters {side : Side} {s : Said} (h : s.Valid side) : Said.of side s.parameters = .ok s := by
  obtain ⟨sn, cn, sw, cw⟩ := s
  obtain ⟨h1, h2⟩ := h
  have hs : ∀ bits, sw = some bits → windowBits? bits.repr = some bits := fun bits hb =>
    windowBits_toString (h1 bits hb).1 (h1 bits hb).2
  have hc : ∀ bits, cw = some (some bits) → windowBits? bits.repr = some bits := fun bits hb =>
    windowBits_toString (h2 _ hb).1 (h2 _ hb).2
  have ho : cw = some none → side = .offer := fun hb => h2 _ hb
  rcases sw with _ | sw <;> rcases cw with _ | _ | cw <;>
    first
    | (have hs := hs _ rfl; have hc := hc _ rfl; cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure, hs, hc,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover, Messages.serverMaxWindowBits,
          Messages.clientMaxWindowBits])
    | (have hs := hs _ rfl; have ho := ho rfl; subst ho; cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure, hs,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover, Messages.serverMaxWindowBits,
          Messages.clientMaxWindowBits])
    | (have hs := hs _ rfl; cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure, hs,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover, Messages.serverMaxWindowBits])
    | (have hc := hc _ rfl; cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure, hc,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover, Messages.serverMaxWindowBits,
          Messages.clientMaxWindowBits])
    | (have ho := ho rfl; subst ho; cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover, Messages.serverMaxWindowBits,
          Messages.clientMaxWindowBits])
    | (cases sn <;> cases cn <;>
        simp [Said.of, Said.parameters, Said.with, List.foldlM, bind, pure, Except.bind, Except.pure,
          Messages.serverNoContextTakeover, Messages.clientNoContextTakeover])

/-- spec 062 FR12: a client takes every response that a server may give, and the messages of each side are then read with a window
that is at least as large as the one that they are written with. -/
theorem supports_answers {server : Server} {offer response : Said} (h : Answers server offer response) :
    supports offer response = true := by
  unfold supports
  have h1 : (!offer.serverNoTakeover || response.serverNoTakeover) = true := by
    cases ho : offer.serverNoTakeover with
    | false => rfl
    | true => rw [(h.serverNoTakeover ho).1]; rfl
  have h3 : (response.clientWindowBits.isNone || offer.clientWindowBits.isSome) = true := by
    cases hr : response.clientWindowBits with
    | none => rfl
    | some => rw [h.clientWindowBits (by rw [hr]; rfl)]; exact Bool.or_true _
  rw [h1, h3]
  cases ho : offer.serverWindowBits with
  | none => rfl
  | some most =>
    obtain ⟨_, own, hr, hle⟩ := h.serverWindowBits most ho
    rw [hr]
    simp [hle]

/-- spec 062 FR12: what a server answers is one of the answers that the text allows. -/
theorem answer_answers {server : Server} {offer response : Said} (hv : offer.Valid .offer)
    (h : server.answer offer = some response) : Answers server offer response := by
  unfold Server.answer at h
  split at h
  · cases h
  next h1 =>
  split at h
  · cases h
  next h2 =>
  cases h
  refine ⟨fun ho => ⟨ho, ?_⟩, fun bits hb => ⟨?_, bits, hb, Nat.le_refl _⟩, fun hc => ?_, hv.1, fun own hc => ?_⟩
  · cases hs : server.noTakeover with
    | true => rfl
    | false => rw [ho, hs] at h1; exact absurd rfl h1
  · cases hs : server.windowBits with
    | true => rfl
    | false => rw [hb, hs] at h2; exact absurd rfl h2
  · cases ho : offer.clientWindowBits with
    | none => rw [ho] at hc; cases hc
    | some => rfl
  · dsimp only at hc
    split at hc
    · next bits ho => cases hc; exact ⟨bits, rfl, hv.2 _ ho⟩
    · cases hc

end Compression.Deflate

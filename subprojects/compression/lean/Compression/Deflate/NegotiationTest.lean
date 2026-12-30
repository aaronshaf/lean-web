import Compression.Deflate.Negotiation
import Compression.Deflate.Send
import Compression.Gen.Deflate.MessageExamples

/-!
# Tests of how both sides agree on compressed messages (RFC 7692 §7.1)
-/

namespace Compression.Deflate.NegotiationTest

open Gen.Deflate

/-- What some parameters say, or `none`. -/
def said? (side : Side) (p : Parameters) : Option Said := (Said.of side p).toOption

/-- The offer or the response with a number in the examples of §7.1.3, and a number among its extensions. -/
def example? (side : Side) (header extension : Nat) : Option Said := do
  said? side (← (← MessageExamples.headers[header]?)[extension]?)

/-- spec 062 FR12: the values of "Sec-WebSocket-Extensions" of §7.1.3: a response to the simplest offer, one that takes the first extension of
an offer with two, and one that takes the second. -/
theorem examples_of_agreements :
    let supported (offer response : Option Said) : Option Bool := do return supports (← offer) (← response)
    supported (example? .offer 0 0) (example? .response 1 0) = some true ∧
    supported (example? .offer 3 0) (example? .response 4 0) = some true ∧
    supported (example? .offer 3 1) (example? .response 5 0) = some true ∧
    -- The response to the first extension does not fit the second one's place, whose client asked for no window of 2^10.
    supported (example? .offer 2 0) (example? .response 5 0) = some false := by
  decide +kernel

/-- spec 062 FR12: which values a parameter may have. -/
theorem parameters_and_what_is_none :
    let window (side : Side) (value : Option String) := (said? side [("client_max_window_bits", value)]).isSome
    window .offer none = true ∧ window .response none = false ∧
    (["8", "15"].all fun v => window .offer (some v) && window .response (some v)) = true ∧
    (["7", "16", "08", "+8", "8 ", "", "x"].all fun v => !window .offer (some v) && !window .response (some v)) = true ∧
    said? .offer [("server_no_context_takeover", some "1")] = none ∧ said? .offer [("server_max_window_bits", none)] = none ∧
    said? .offer [("client_no_context_takeover", none), ("client_no_context_takeover", none)] = none ∧
    said? .offer [("Client_no_context_takeover", none)] = none ∧ said? .offer [("other", none)] = none := by
  decide +kernel

/-- spec 062 FR12: a client takes "server_no_context_takeover" though it did not offer it (erratum 4982), and a smaller window than it asked
for; it refuses a larger one, one that is not said, and a window for itself that it did not offer. -/
theorem clients_take_what_they_can_read :
    let offer : Said := { serverWindowBits := some 10 }
    supports offer { serverNoTakeover := true, serverWindowBits := some 9 } = true ∧
    supports offer { serverWindowBits := some 11 } = false ∧ supports offer {} = false ∧
    supports offer { serverWindowBits := some 10, clientWindowBits := some (some 9) } = false ∧
    supports { serverNoTakeover := true } {} = false := by
  decide +kernel

/-! ## Negotiations that are wrong (spec 005 FR13) -/

/-- What `supports_answers` says of a server's answer. -/
def IsTaken (answer : Server → Said → Option Said) : Prop :=
  ∀ server offer response, answer server offer = some response → supports offer response

/-- spec 005 FR13, spec 062 FR12: a server that always says a window for its client, and one that says nothing of its own. -/
theorem wrong_answers_are_refused :
    ¬ IsTaken (fun _ _ => some { clientWindowBits := some (some 9) }) ∧ ¬ IsTaken (fun _ _ => some {}) := by
  constructor
  · intro h; exact absurd (h {} {} _ rfl) (by decide +kernel)
  · intro h; exact absurd (h {} { serverNoTakeover := true } _ rfl) (by decide +kernel)

end Compression.Deflate.NegotiationTest

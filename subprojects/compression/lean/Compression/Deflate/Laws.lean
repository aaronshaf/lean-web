import Compression.Decode
import Compression.Deflate.Inflate

/-!
# What holds of the DEFLATE decoder
-/

namespace Compression.Deflate

open Reader

theorem steady_readCodeLengthLengths (count : Nat) (order : List Nat) (lengths : Array Nat) :
    (readCodeLengthLengths count order lengths).Steady := by
  induction count generalizing order lengths with
  | zero => exact steady_pure _
  | succ count ih =>
    cases order with
    | nil => exact steady_pure _
    | cons s order => exact steady_bind (steady_number _) fun _ => ih _ _

theorem steady_codeLengthCode (lengths : List Nat) : (codeLengthCode lengths).Steady := by
  unfold codeLengthCode
  steady

theorem steady_readLengths (code : Code) (fuel left : Nat) (read : List Nat) : (readLengths code fuel left read).Steady := by
  induction fuel generalizing left read with
  | zero => cases left <;> exact steady_pure _
  | succ fuel ih =>
    cases left with
    | zero => exact steady_pure _
    | succ left =>
      unfold readLengths
      have := code.steady_read (ε := Error)
      steady
      all_goals exact ih _ _

theorem steady_dynamicCodes (rules : Rules) : (dynamicCodes rules).Steady := by
  unfold dynamicCodes
  steady
  · exact steady_readCodeLengthLengths _ _ _
  · exact steady_codeLengthCode _
  · exact steady_readLengths _ _ _ _

theorem steady_header (rules : Rules) : (header rules).Steady := by
  unfold header
  have := steady_dynamicCodes rules
  steady

theorem steady_element (codes : Codes) (last : Bool) (history out : ByteArray) :
    (element codes last history out).Steady := by
  unfold element
  have := codes.literals.steady_read (ε := Error)
  have := codes.distances.steady_read (ε := Error)
  steady

theorem steady_next (rules : Rules) (history : ByteArray) (s : State) (out : ByteArray) :
    (next rules history s out).Steady := by
  cases s <;> unfold next
  · exact steady_header rules
  · steady
  · exact steady_element _ _ _ _

theorem eager_header (rules : Rules) : (header rules).Eager := by
  refine eager_bind (eager_number (by decide)) fun _ => ?_
  have := steady_dynamicCodes rules
  steady

theorem eager_element (codes : Codes) (last : Bool) (history out : ByteArray) : (element codes last history out).Eager := by
  refine eager_bind codes.literals.eager_read fun _ => ?_
  have := codes.distances.steady_read (ε := Error)
  steady

/-- Every element takes a bit at least. -/
theorem eager_next (rules : Rules) (history : ByteArray) (s : State) (out : ByteArray) :
    (next rules history s out).Eager := by
  cases s <;> unfold next
  · exact eager_header rules
  · exact eager_bind (eager_number (by decide)) fun _ => by steady
  · exact eager_element _ _ _ _

theorem lawful (rules : Rules) (history : ByteArray) : (format rules history).Lawful where
  steady := steady_next rules history
  budget {s out data pos p s' pos'} hp h := by
    have := eager_next rules history s out h
    have := (steady_next rules history s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-- spec 062 FR4: the decoder uses exactly the bytes of the stream it decodes. Whatever follows them, the result is the same, and
with fewer it asks for more. -/
theorem inflate_consumes_its_stream {data history : ByteArray} {limits : Limits} {rules : Rules}
    (hd : (decode data limits rules history).ended = .done) :
    (∀ data', data'.extract 0 (decode data limits rules history).used =
        data.extract 0 (decode data limits rules history).used →
      decode data' limits rules history = decode data limits rules history) ∧
    ∀ n < (decode data limits rules history).used,
      (decode (data.extract 0 n) limits rules history).ended = .needsInput :=
  ⟨fun _ h => Format.decode_same (lawful rules history) hd h,
    fun _ hn => Format.decode_needsInput (lawful rules history) hd hn⟩

end Compression.Deflate

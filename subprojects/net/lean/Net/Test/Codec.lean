import Net.Wire.Codec

/-!
# Tests of what all codecs are made of

What Lean's evaluator does with the longest list that a length of three bytes allows. That the values are right is proved for all of them
(`Net.codecs_round_trip`), and not that they fit into the memory of a machine.
-/

namespace Net.Test

/-- Three bytes `ff` as a length, and as many bytes behind them. -/
def longest : Bytes := ⟨Array.replicate 3 255 ++ Array.replicate (2 ^ 24 - 1) 7⟩

/-- spec 069 FR1: a list can have as many values as its length allows, 16,777,215 of them, and is read and written without a call for
each that waits for the next one. -/
def long_lists_are_read_and_written : Bool :=
  let codec := (Whole.many (Codec.number 1)).counted 3 0 (2 ^ 24 - 1)
  match codec.parse longest with
  | .error _ => false
  | .ok all => all.length == 2 ^ 24 - 1 && all.all (· == 7) &&
    match codec.write all with
    | .error _ => false
    | .ok bytes => bytes == longest

#guard long_lists_are_read_and_written

/-- spec 069 FR1: values without bytes have no end in a list, and are refused at the first one. -/
def values_without_bytes_are_refused : Bool :=
  match ((Whole.many Codec.nothing).counted 3 0 (2 ^ 24 - 1)).parse longest with
  | .error fault => fault.wrong == .empty
  | .ok _ => false

#guard values_without_bytes_are_refused

end Net.Test

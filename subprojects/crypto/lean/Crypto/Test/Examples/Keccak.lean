import Crypto.Hash.Sha3

/-!
# Where the bits of a string are in Keccak

A string of bits is bytes here, the first bit of each the least significant one, and a state is 25 numbers of 64 bits. These tests hold that to the text bit by bit.
-/

namespace Crypto.Test.Examples.Keccak

open Crypto

/-- The first `n` bits that hexadecimal digits stand for, by the four steps of Algorithm 10. -/
def h2b (H : ByteArray) (n : Nat) : List Nat :=
  ((List.range H.size).flatMap fun i => (List.range 8).map fun j => H[i]!.toNat / 2 ^ j % 2).take n

/-- The digits that stand for bits, by the five steps of Algorithm 11. -/
def b2h (S : List Nat) : ByteArray :=
  tabulate ((S.length + 7) / 8) fun i => ((List.range 8).map fun j => S.getD (8 * i + j) 0 * 2 ^ j).sum.toUInt8

/-- spec 063 FR1: `A3 2E` with 14 bits is 1100 0101 0111 01, and as a message of SHAKE128 it is padded behind these bits: 1111, a bit 1, zeros and a last bit 1. Algorithm 11 leads back, with
zeros where a byte isn't whole, and an output of SHAKE128 with 14 bits has them (see FIPS 202, B.1). -/
def digits_and_bits : Bool :=
  let H := ofNatBE 2 0xa32e
  let S := h2b H 14
  let output := Sha3.shake128 H 16 14
  S == [1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1] && h2b H 16 == S ++ [0, 0] &&
    h2b (Sha3.pad 168 H 14 .xof) 1344 == S ++ [1, 1, 1, 1] ++ [1] ++ List.replicate 1324 0 ++ [1] &&
    b2h S == ofNatBE 2 0xa32e && b2h (S.take 13) == ofNatBE 2 0xa30e && Sha3.shake128 H 14 14 == b2h ((h2b output 16).take 14)
#guard digits_and_bits

/-- The lane at (x, y) of a state. -/
def lane (a : Sha3.State) (x y : Nat) : UInt64 :=
  let plane := match y with | 0 => a.y0 | 1 => a.y1 | 2 => a.y2 | 3 => a.y3 | _ => a.y4
  match x with | 0 => plane.x0 | 1 => plane.x1 | 2 => plane.x2 | 3 => plane.x3 | _ => plane.x4

/-- spec 063 FR1: the bit z of the lane at (x, y) is the bit 64 (5 y + x) + z of the string, for each of the 1,600: a string with this bit alone gives a state with that bit alone, and the state
gives the string back (see FIPS 202, 3.1.2 and 3.1.3). -/
def bits_of_a_state : Bool :=
  (List.range 5).all fun y => (List.range 5).all fun x => (List.range 64).all fun z =>
    let at_ := 64 * (5 * y + x) + z
    let S := tabulate 200 fun i => if i = at_ / 8 then (2 ^ (at_ % 8)).toUInt8 else 0
    let a := Sha3.absorb .zero S 0 200
    a.bytes == S && (List.range 5).all fun y' => (List.range 5).all fun x' => lane a x' y' == if x' = x ∧ y' = y then (2 ^ z).toUInt64 else 0
#guard bits_of_a_state

end Crypto.Test.Examples.Keccak

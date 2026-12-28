import EcmaEngine.Binary64.Ops

/-!
# The IEEE 754 encoding

A Number as the 64 bits of its binary64 encoding (IEEE 754-2019, 3.4): a sign bit, 11 bits of biased
exponent, 52 bits of the significand. ECMAScript sees them through typed arrays (§25.1.3.17,
RawBytesToNumeric).
-/

namespace EcmaEngine.Binary64

theorem canonical_normal {f e : Nat} (hf : f < 4503599627370496) (he : Nat.ble e 2045 = true) :
    canonical (f + 4503599627370496) e = true := by
  rw [canonical_iff]
  rw [Nat.ble_eq] at he
  omega

theorem canonical_subnormal {f : Nat} (hf : f < 4503599627370496) : canonical f 0 = true := by
  rw [canonical_iff]; omega

/-- The Number whose encoding is the natural number `bits`, below 2^64. Every encoding of a NaN is
*NaN*: they "are represented in ECMAScript as a single special *NaN* value" (§6.1.6.1). -/
def ofBits (bits : Nat) : Binary64 :=
  have hf : Nat.mod bits 4503599627370496 < 4503599627370496 := Nat.mod_lt _ (by decide)
  let neg := !Nat.beq (Nat.div bits 9223372036854775808) 0
  match Nat.mod (Nat.div bits 4503599627370496) 2048 with
  | 0 => .finite neg (Nat.mod bits 4503599627370496) 0 (canonical_subnormal hf)
  | e + 1 => match he : Nat.ble e 2045 with
    | true => .finite neg (Nat.mod bits 4503599627370496 + 4503599627370496) e (canonical_normal hf he)
    | false => match Nat.beq (Nat.mod bits 4503599627370496) 0 with
      | true => .inf neg
      | false => .nan

/-- The sign bit. -/
def signBit (neg : Bool) : Nat :=
  match neg with
  | true => 9223372036854775808
  | false => 0

/-- The encoding of a Number. *NaN* has many, and which one a store writes is up to the implementation
(§25.1.3.17, NumericToRawBytes); this is the one engines make: quiet, with no payload. -/
def toBits : Binary64 → Nat
  | .nan => 9221120237041090560
  | .inf neg => signBit neg + 9218868437227405312
  | .finite neg m e _ => signBit neg + match Nat.ble 4503599627370496 m with
    | true => (e + 1) * 4503599627370496 + (m - 4503599627370496)
    | false => m

example : ofBits 0x3FF8000000000000 = ofRat (mkRat 3 2) := by decide +kernel
example : toBits (ofRat (mkRat 1 10)) = 0x3FB999999999999A := by decide +kernel
example : toBits (zero true) = 0x8000000000000000 ∧ ofBits 0x8000000000000000 = zero true := by decide
example : ofBits 0x7FF0000000000001 = .nan ∧ ofBits 0xFFF0000000000000 = .inf true := by decide

end EcmaEngine.Binary64

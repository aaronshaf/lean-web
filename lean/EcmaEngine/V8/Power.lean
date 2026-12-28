import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Power
import EcmaEngine.Binary64.Sqrt

/-!
# V8's powers

V8 computes `x ** 2` as a product, `x ** 0.5` as a square root, and leaves every other power to the `pow` of the platform's C
library (`src/numbers/ieee754.cc`, `use_std_math_pow`). glibc has had one algorithm for it since version 2.28, and states its
largest error: 0.54 units in the last place. So where the exact power lies less than 0.46 units from the nearest Number, that
Number is the answer, and nearer to the middle between two Numbers it is not known (spec 012 FR8).
-/

namespace EcmaEngine.V8

open Ecma Binary64

set_option exponentiation.threshold 2200

/-- Whether the magnitude `N / D` lies less than 0.46 units in the last place from `m * 2 ^ e`. Below a power of two the units are
half as large, so for a power of two the distance is half of that. -/
def isClear (N D m e : Nat) : Bool :=
  let share := match Nat.beq m 4503599627370496 with
    | true => 23
    | false => 46
  Nat.blt (100 * dist N (m * 2 ^ e * D)) (share * (2 ^ e * D))

/-- The Number nearest to `q`, if it is well within the range and `q` is not close to the middle between two Numbers. -/
def nearClear (q : Rat) : Option Binary64 :=
  match ofRat q with
  | .finite s m e h => match Nat.ble 4503599627370496 m && Nat.ble e 2000 && isClear (q.num.natAbs * 2 ^ 1074) q.den m e with
    | true => some (.finite s m e h)
    | false => none
  | _ => none

/-- _x_ to the power _y_, for finite Numbers that are not 0; `none` where the answer is not known. -/
def power (x y : Binary64) : Option Binary64 :=
  match Nat.beq (toBits y) 0x4000000000000000, Nat.beq (toBits y) 0x3FE0000000000000 with
  | true, _ => some (mul x x)
  | _, true => some (sqrt x)
  | _, _ => match Binary64.power x y with
    | some z => some z
    | none => match toMath x, toMath y with
      | some a, some (.int n) => match Nat.ble n.natAbs 1100 with
        | true => match a.pow n with
          | some (.int q) => nearClear q
          | some (.frac q _) => nearClear q
          | _ => none
        | false => none
      | _, _ => none

/-- spec 012 FR8: 1.1 ** 2, 2 ** 0.5, 3 ** 40, 7 ** -1 and 10 ** -3 as V8 computes them, and no answer for 10 ** 23, which lies
in the middle between two Numbers. -/
theorem powers_as_v8_computes_them :
    power (ofBits 0x3FF199999999999A) (ofBits 0x4000000000000000) = some (ofBits 0x3FF35C28F5C28F5D) ∧
    power (ofBits 0x4000000000000000) (ofBits 0x3FE0000000000000) = some (ofBits 0x3FF6A09E667F3BCD) ∧
    power (ofRat 3) (ofRat 40) = some (ofRat (3 ^ 40)) ∧
    power (ofRat 7) (ofRat (-1)) = some (ofBits 0x3FC2492492492492) ∧
    power (ofRat 10) (ofRat (-3)) = some (ofBits 0x3F50624DD2F1A9FC) ∧
    power (ofRat 10) (ofRat 23) = none := by
  decide +kernel

end EcmaEngine.V8

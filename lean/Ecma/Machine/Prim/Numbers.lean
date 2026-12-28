import Ecma.Digits
import Ecma.NearPower
import Ecma.Machine.Prim.Reals

/-!
# Numeric values

The primitives on mathematical values, Numbers and BigInts (§5.2.6, §6.1.6), and on their digits.
-/

namespace Ecma.Machine.Prim

open Notation

variable {M : Model}

/-- A BigInt that arithmetic gives, unless it has more bits than an implementation holds (spec 011 FR8). -/
def bigOf (n : Int) (σ : M.Store) : Res M (Value M) :=
  match Nat.blt (log2 n.natAbs) M.limits.bigIntBits with
  | true => .ok (.big (M.bigOf n)) σ
  | false => .fail (.limit n%"BigInt size") σ

/-- Whether this is the step that is the operator `+`, `-`, `*` or `**`. `++`, `--` and `~` use the same operations of the text (§6.1.6.2), and
`%` subtracts and multiplies, but engines have ways of their own for them. -/
def isOperator (E : Env M) : Bool :=
  match E.callers with
  | .alg a pc L dst :: _ => match Nat.beq a n%"ApplyStringOrNumericBinaryOperator" with
    | true => match aliasOf E.prog n%"opText" (.alg a pc L dst) with
      | .text op => !M.strIs op (M.strLit u%"%")
      | _ => false
    | false => false
  | _ => false

/-- What an operator on two BigInts gives, unless the implementation knows before it computes that it has no room for that. -/
def withRoom (E : Env M) (op : BigIntOperator) (x y : Int) (result : M.Store → Res M (Value M)) (σ : M.Store) : Res M (Value M) :=
  match isOperator E, M.hasRoom op x y with
  | true, false => .fail (.limit n%"BigInt size") σ
  | _, _ => result σ

/-- The bits that a power can have in its numerator or its denominator, at most: a bound that keeps a run from computing a number
no implementation could hold. -/
def powerBits (a : Math) (e : Int) : Nat :=
  match a with
  | .int b => (log2 b.natAbs + 1) * e.natAbs
  | .frac q _ => (log2 (Nat.max q.num.natAbs q.den) + 1) * e.natAbs
  | _ => 0

/-- `p` + `q` × 10 ^ `e`, written out. The text adds the digits behind a point to those in front of it, or the first digit to the
others (§7.1.4.1.2, §12.9.3.2, §22.2.1.5), so `e` counts digits that the program wrote, and no String has more than its limit. -/
def addDecimal (p q : Rat) (e : Int) (σ : M.Store) : Res M (Value M) :=
  match Nat.ble e.natAbs M.limits.stringLength, e with
  | true, .ofNat _ => pure (.math (.ofRat (p + q * 10 ^ e))) σ
  | true, .negSucc n => pure (scaledTen (p * 10 ^ (n + 1) + q) e) σ
  | false, _ => .fail (.limit n%"String length") σ

def add (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.add b) σ
  | [.math a, .real (.decimal q e)] | [.real (.decimal q e), .math a] => match a.rat? with
    | some p => addDecimal p q e σ
    | none => badArgs σ
  | [.num a, .num b] => pure (.num (M.numAdd a b)) σ
  | [.big a, .big b] => withRoom E .sum (M.bigInt a) (M.bigInt b) (fun σ => bigOf (M.bigInt a + M.bigInt b) σ) σ
  | args => realArith .add args σ

def sub (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.sub b) σ
  | [.num a, .num b] => pure (.num (M.numAdd a (M.numNeg b))) σ
  | [.big a, .big b] => withRoom E .sum (M.bigInt a) (-(M.bigInt b)) (fun σ => bigOf (M.bigInt a - M.bigInt b) σ) σ
  | [.real (.nearPower n a), .real (.nearPower m b)] => match Nat.beq n m with
    | true => pure (int (a - b)) σ
    | false => badArgs σ
  | args => realArith .sub args σ

def mul (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.mul b) σ
  | [.num a, .num b] => pure (.num (M.numMul a b)) σ
  | [.big a, .big b] => withRoom E .product (M.bigInt a) (M.bigInt b) (fun σ => bigOf (M.bigInt a * M.bigInt b) σ) σ
  | [.math a, .real (.decimal q e)] | [.real (.decimal q e), .math a] => match a.rat? with
    | some p => pure (scaledTen (p * q) e) σ
    | none => badArgs σ
  | [.real (.decimal p d), .real (.decimal q e)] => pure (scaledTen (p * q) (d + e)) σ
  | args => realArith .mul args σ

/-- `a` × 2 ^ `b`, of two BigInts. -/
def shiftLeftBigInt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.big a, .big b] => match M.bigInt a, M.bigInt b with
    | .ofNat 0, .ofNat _ => bigOf 0 σ
    | a, .ofNat n => match Nat.blt (log2 a.natAbs + n) M.limits.bigIntBits with
      | true => bigOf (a * 2 ^ n) σ
      | false => .fail (.limit n%"BigInt size") σ
    -- not an integer
    | _, .negSucc _ => badArgs σ
  | _ => badArgs σ

def div (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.div b) σ
  | [.num a, .num b] => pure (.num (M.numDiv a b)) σ
  | args => realArith .div args σ

/-- _a_ raised to the power _n_, for BigInts. The powers of 0, 1 and -1 are small for every _n_. -/
def bigPow (a : Int) (n : Nat) (σ : M.Store) : Res M (Value M) :=
  match Nat.ble a.natAbs 1, n with
  | true, 0 => bigOf 1 σ
  | true, n + 1 => bigOf (a ^ (Nat.mod n 2 + 1)) σ
  | false, n => match Nat.ble (powerBits (.int a) (.ofNat n)) (2 * M.limits.bigIntBits) with
    | true => bigOf (a ^ n) σ
    | false => .fail (.limit n%"BigInt size") σ

/-- A power that is too large to be written out. A power of 2 stays as it is said, for the steps that take an integer modulo it
(§21.2.2.1) or divide by it (§6.1.6.2.9). -/
def largePower (a : Math) (e : Int) (σ : M.Store) : Res M (Value M) :=
  match a, e with
  | .int (.ofNat 2), .ofNat n => pure (.real (.nearPower n 0)) σ
  | _, _ => .fail (.limit n%"representation of a number") σ

def pow (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.big a, .big b] => match M.bigInt b with
    | .ofNat n => withRoom E .power (M.bigInt a) (.ofNat n) (fun σ => bigPow (M.bigInt a) n σ) σ
    -- not an integer
    | .negSucc _ => badArgs σ
  | [.math a, .math (.int e)] => match Math.same a (.int 10) && Nat.blt writtenTens e.natAbs with
    | true => pure (scaledTen 1 e) σ
    | false => match Nat.ble (powerBits a e) (2 * M.limits.bigIntBits) with
      | true => defined (a.pow e) σ
      | false => largePower a e σ
  | _ => badArgs σ

def neg (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => pure (.math a.neg) σ
  | [.num a] => pure (.num (M.numNeg a)) σ
  | [.big a] => pure (.big (M.bigOf (-(M.bigInt a)))) σ
  | [.real x] => pure (.real (.neg x)) σ
  | _ => badArgs σ

def modulo (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.modulo b) σ
  -- `NearPower.emod_two_pow`
  | [.math (.int a), .real (.nearPower n (.ofNat 0))] => match NearPower.isSmall a n, a with
    | true, .ofNat _ => pure (int a) σ
    | true, .negSucc _ => pure (.real (.nearPower n a)) σ
    | false, _ => .fail (.limit n%"representation of a number") σ
  | _ => badArgs σ

def abs (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => pure (.math a.abs) σ
  | _ => badArgs σ

/-- `min` and `max` of one or more mathematical values. -/
def fold (f : Math → Math → Math) : Math → List (Value M) → Option Math
  | a, [] => some a
  | a, .math b :: vs => fold f (f a b) vs
  | _, _ => none

def min (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .math a :: vs => defined (fold Math.min a vs) σ
  | _ => badArgs σ

def max (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | .math a :: vs => defined (fold Math.max a vs) σ
  | _ => badArgs σ

def floor (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.floor.map .int) σ
  -- `NearPower.floor_div_two_pow`
  | [.real (.div (.rational q) (.nearPower n (.ofNat 0)))] => pure (int (q.floor >>> n)) σ
  | _ => badArgs σ

def truncate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.truncate.map .int) σ
  | _ => badArgs σ

def clamp (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math x, .math lo, .math hi] => pure (.math ((x.max lo).min hi)) σ
  | _ => badArgs σ

def toNumber (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => pure (.num (M.numOf a)) σ
  | [.real x] => nearestToReal x σ
  | _ => badArgs σ

def toBigInt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int n)] => bigOf n σ
  | [.real (.nearPower ..)] => .fail (.limit n%"BigInt size") σ
  | _ => badArgs σ

def toMath (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x] => defined (M.numMath x) σ
  | [.big x] => pure (int (M.bigInt x)) σ
  | _ => badArgs σ

def toExtendedMath (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x] => match M.numView x with
    | .posInf => pure (.math .posInf) σ
    | .negInf => pure (.math .negInf) σ
    | _ => defined (M.numMath x) σ
  | [.big x] => pure (int (M.bigInt x)) σ
  | _ => badArgs σ

/-! ## 32-bit integers (§6.1.6.1.2, §6.1.6.1.9 to §6.1.6.1.16)

The operands are integral Numbers; a bit string of 32 bits is the natural number it spells. -/

/-- The integer an integral Number is. -/
def intOfNum (x : M.Number) : Option Int :=
  match M.numMath x with
  | some (.int n) => some n
  | _ => none

/-- The integer whose 32-bit two's complement bit string is that of `n`. -/
def signed32 (n : Int) : Int :=
  match Nat.blt (Int.emod n 4294967296).toNat 2147483648 with
  | true => Int.emod n 4294967296
  | false => Int.emod n 4294967296 - 4294967296

def complement32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x] => match intOfNum x with
    | some n => pure (.num (M.numOf (.int (-n - 1)))) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A shift of an integral Number by a count of bits. -/
def shift (f : Int → Nat → Int) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x, .math (.int (.ofNat s))] => match intOfNum x with
    | some n => pure (.num (M.numOf (.int (f n s)))) σ
    | none => badArgs σ
  | _ => badArgs σ

def shiftLeft32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  shift (fun n s => signed32 (n * (2 ^ s : Nat))) args σ

def shiftRightSigned32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  shift (fun n s => Int.fdiv n (2 ^ s : Nat)) args σ

def shiftRightZero32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  shift (fun n s => Int.fdiv (Int.emod n 4294967296) (2 ^ s : Nat)) args σ

def bitString32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int n)] => pure (int (Int.emod n 4294967296)) σ
  | _ => badArgs σ

/-- An operation on the bits of two bit strings. -/
def bits (f : Nat → Nat → Nat) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat a)), .math (.int (.ofNat b))] => pure (nat (f a b)) σ
  | _ => badArgs σ

def bitAnd (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := bits Nat.land args σ
def bitXor (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := bits Nat.xor args σ
def bitOr (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := bits Nat.lor args σ

def ofBitString32 (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int n)] => pure (int (signed32 n)) σ
  | _ => badArgs σ

def approximatePower (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => match M.approximatePower (M.numOf a) (M.numOf b) with
    | some x => pure (.num x) σ
    | none => .fail (.unsupported n%"Number::exponentiate") σ
  | _ => badArgs σ

/-! ## Digits (§6.1.6.1.20) -/

/-- The digits of `n` in a radix, the most significant first, in front of `acc`; 0 has none. `fuel` is
at least the number of digits. -/
def digitsOf (radix : Nat) : (fuel n : Nat) → (acc : List Nat) → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => match n with
    | 0 => acc
    | n + 1 => digitsOf radix fuel (Nat.div (n + 1) radix) (Nat.mod (n + 1) radix :: acc)

/-- The code unit of a digit: "taken from the first _r_ code units of
*"0123456789abcdefghijklmnopqrstuvwxyz"* in order" (§6.1.6.1.20). -/
def digitUnit (d : Nat) : Nat :=
  match Nat.blt d 10 with
  | true => 0x30 + d
  | false => 0x57 + d

/-- The code units of the representation of a natural number in a radix; 0 is one digit. -/
def digitUnits (radix n : Nat) : List Nat :=
  match n with
  | 0 => [0x30]
  | n + 1 => (digitsOf radix (log2 (n + 1) + 1) (n + 1) []).map digitUnit

def shortestDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.num x, .math (.int (.ofNat radix))] => match M.numDigits x radix with
    | (n, k, s) => newList [int n, nat k, nat s] σ
  | _ => badArgs σ

/-- The numerator and denominator of a positive mathematical value. -/
def positive? (x : Math) : Option (Nat × Nat) :=
  match x.fraction? with
  | some (false, N + 1, D) => some (N + 1, D)
  | _ => none

def closestDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math x, .math (.int (.ofNat p))] => match positive? x, p with
    | some (N, D), p + 1 => match closest (p + 1) N D with
      | (e, n) => newList [int e, nat n] σ
    | _, _ => badArgs σ
  | _ => badArgs σ

/-- With the digits of §6.1.6.1.20: _s_ × 10^(_n_ - _k_) with _k_ digits is _s_ × 10^(e - ff) for e = _n_ - 1 and
ff = _k_ - 1. -/
def shortestDecimal (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math x] => match positive? x, M.numDigits (M.numOf x) 10 with
    | some _, (n, k + 1, s) => newList [int (n - 1), nat s, nat k] σ
    | _, _ => badArgs σ
  | _ => badArgs σ

def closestInteger (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math x] => match x.add (.ofRat (mkRat 1 2)) with
    | some y => match y.floor with
      | some n => pure (int n) σ
      | none => badArgs σ
    | none => badArgs σ
  | _ => badArgs σ

def digits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat a)), .math (.int (.ofNat radix))] =>
    newList ((digitUnits radix a).map nat) σ
  | _ => badArgs σ

def radixString (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.big a, .math (.int (.ofNat radix))] =>
    newString (digitUnits radix (M.bigInt a).toNat) σ
  | [.math (.int (.ofNat a)), .math (.int (.ofNat radix))] =>
    newString (digitUnits radix a) σ
  | _ => badArgs σ

/-- `Math.round20` for `q` × 10 ^ `e`: the power moves the digits and changes none of them. -/
def roundDecimal (up : Nat) (q : Rat) (e : Int) (σ : M.Store) : Res M (Value M) :=
  match ((Math.ofRat q).round20 up).bind Math.rat? with
  | some r => pure (scaledTen r e) σ
  | none => badArgs σ

def roundDownDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.round20 0) σ
  | [.real (.decimal q e)] => roundDecimal 0 q e σ
  | _ => badArgs σ

def roundUpDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.round20 1) σ
  | [.real (.decimal q e)] => roundDecimal 1 q e σ
  | _ => badArgs σ

end Ecma.Machine.Prim

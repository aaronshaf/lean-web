import Ecma.Digits
import Ecma.Machine.Code
import Ecma.Machine.Syntax

/-!
# Primitives that give a value

The meaning of each `Ecma.Notation.Prim` (spec 011 FR2). A primitive's constructor quotes the sentence
of the specification it stands for, with its clause; the function here is named after it. Arguments of
other types than the sentence speaks of make the machine stop: `fail`.

Everything is a plain function on data, so the kernel can run it (spec 011 FR14).
-/

namespace Ecma.Machine

open Notation

/-- Why an evaluation has no result. The instruction that evaluates turns it into a `Stop`. -/
inductive Fault where
  /-- The specification gives this no meaning. -/
  | stuck (why : Name)
  /-- Not implemented yet (spec 004 FR17). -/
  | unsupported (what : Name)
  /-- An implementation limit (spec 011 FR8). -/
  | limit (which : Name)
deriving DecidableEq, Repr

/-- What an evaluation gives: a result and the store after it, or a fault and the store it happened in. -/
inductive Res (M : Model) (α : Type) where
  | ok (a : α) (σ : M.Store)
  | fail (why : Fault) (σ : M.Store)

/-- What an evaluation reads besides the locals and the store. -/
structure Env (M : Model) where
  prog : Program
  /-- The activations of the algorithms that called the current one, the innermost first. -/
  callers : List (Frame M.toSorts)
  /-- The execution context stack, the running execution context first. -/
  context : List Ref
  agent : Ref

variable {M : Model}

/-- `isSame` for the values that have no other values in them. -/
def isSameFlat : Value M → Value M → Bool
  | .undefined, .undefined => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => M.strIs a b
  | .sym a, .sym b => Nat.beq a b
  | .num a, .num b => M.numIs a b
  | .big a, .big b => M.bigIs a b
  | .obj a, .obj b => Nat.beq a b
  | .math a, .math b => Math.same a b
  | .enum a, .enum b => Nat.beq a b
  | .list a, .list b => Nat.beq a b
  | .record a, .record b => Nat.beq a b
  | .alg a, .alg b => Nat.beq a b
  | .node t n, .node t' n' => Nat.beq t t' && Nat.beq n.id n'.id
  | .text a, .text b => M.strIs a b
  | .prop o (.str a), .prop o' (.str b) => Nat.beq o o' && M.strIs a b
  | .prop o (.sym a), .prop o' (.sym b) => Nat.beq o o' && Nat.beq a b
  | _, _ => false

mutual
/-- `isSame` for every value. -/
def isSameDeep : Value M → Value M → Bool
  | .completion t v w, .completion t' v' w' => Nat.beq t t' && isSameDeep v v' && isSameDeep w w'
  | .closure a vs, .closure b ws => Nat.beq a b && areSameDeep vs ws
  | v, w => isSameFlat v w
/-- `isSame` for the elements of two lists. -/
def areSameDeep : List (Value M) → List (Value M) → Bool
  | [], [] => true
  | v :: vs, w :: ws => isSameDeep v w && areSameDeep vs ws
  | _, _ => false
end

/-- "The word “is” is used to compare two values for equality" (§5.2.7): the same value, by identity for
values with identity and by content for the others.

Completion Records and Abstract Closures have identity in the text, and here they are values without an address. So two of
them with the same content are the same, also when they were made one after the other. ES2026 compares Completion Records
in one place, an assertion (§16.2.1.6.1.3), and closures nowhere; a standard that keeps closures in sets has to give each
an address. -/
def isSame (v w : Value M) : Bool :=
  match v with
  | .completion .. | .closure .. => isSameDeep v w
  | _ => isSameFlat v w

namespace Prim

/-- The arguments are not what the sentence speaks of. -/
def badArgs {α : Type} (σ : M.Store) : Res M α := .fail (.stuck n%"argument types") σ

/-- A value and the same store. -/
def pure (v : Value M) (σ : M.Store) : Res M (Value M) := .ok v σ

/-- An integer, as a value. -/
def int (n : Int) : Value M := .math (.int n)

/-- A natural number, as a value. -/
def nat (n : Nat) : Value M := .math (.int (Int.ofNat n))

/-- ~empty~ -/
def empty : Value M := .enum n%"empty"

/-- The value, where the operation is defined (§5.2.5). -/
def defined (x : Option Math) (σ : M.Store) : Res M (Value M) :=
  match x with
  | some x => .ok (.math x) σ
  | none => .fail (.stuck n%"undefined arithmetic") σ

/-- A new List with the given elements (§6.2.2). -/
def newList (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match M.alloc σ n%"List" [] with
  | (r, σ) => .ok (.list r) (M.setElems σ r vs)

/-! ## Numeric values (§5.2.5) -/

/-- A BigInt that arithmetic gives, unless it has more bits than an implementation holds (spec 011 FR8). -/
def bigOf (n : Int) (σ : M.Store) : Res M (Value M) :=
  match Nat.blt (log2 n.natAbs) M.limits.bigIntBits with
  | true => .ok (.big (M.bigOf n)) σ
  | false => .fail (.limit n%"BigInt size") σ

def add (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.add b) σ
  | [.num a, .num b] => pure (.num (M.numAdd a b)) σ
  | [.big a, .big b] => bigOf (M.bigInt a + M.bigInt b) σ
  | _ => badArgs σ

def sub (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.sub b) σ
  | [.num a, .num b] => pure (.num (M.numAdd a (M.numNeg b))) σ
  | [.big a, .big b] => bigOf (M.bigInt a - M.bigInt b) σ
  | _ => badArgs σ

def mul (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.mul b) σ
  | [.num a, .num b] => pure (.num (M.numMul a b)) σ
  | [.big a, .big b] => bigOf (M.bigInt a * M.bigInt b) σ
  | _ => badArgs σ

def div (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.div b) σ
  | [.num a, .num b] => pure (.num (M.numDiv a b)) σ
  | _ => badArgs σ

/-- The bits a power of an integer can have, at most: a bound that keeps a run from computing a number
no implementation could hold. -/
def powerBits (a : Math) (e : Int) : Nat :=
  match a, e with
  | .int b, .ofNat n => (log2 b.natAbs + 1) * n
  | _, _ => 0

/-- _a_ raised to the power _n_, for BigInts. The powers of 0, 1 and -1 are small for every _n_. -/
def bigPow (a : Int) (n : Nat) (σ : M.Store) : Res M (Value M) :=
  match Nat.ble a.natAbs 1, n with
  | true, 0 => bigOf 1 σ
  | true, n + 1 => bigOf (a ^ (Nat.mod n 2 + 1)) σ
  | false, n => match Nat.ble (powerBits (.int a) (.ofNat n)) (2 * M.limits.bigIntBits) with
    | true => bigOf (a ^ n) σ
    | false => .fail (.limit n%"BigInt size") σ

def pow (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.big a, .big b] => match M.bigInt b with
    | .ofNat n => bigPow (M.bigInt a) n σ
    -- not an integer
    | .negSucc _ => badArgs σ
  | [.math a, .math (.int e)] =>
    match Nat.ble (powerBits a e) (2 * M.limits.bigIntBits) with
    | true => defined (a.pow e) σ
    | false => .fail (.limit n%"BigInt size") σ
  | _ => badArgs σ

def neg (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => pure (.math a.neg) σ
  | [.num a] => pure (.num (M.numNeg a)) σ
  | [.big a] => pure (.big (M.bigOf (-(M.bigInt a)))) σ
  | _ => badArgs σ

def modulo (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b] => defined (a.modulo b) σ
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
  | _ => badArgs σ

def toBigInt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int n)] => pure (.big (M.bigOf n)) σ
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

/-! ### 32-bit integers (§6.1.6.1.2, §6.1.6.1.9 to §6.1.6.1.16)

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

/-! ### Digits (§6.1.6.1.20) -/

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

def digits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat a)), .math (.int (.ofNat radix))] =>
    newList ((digitUnits radix a).map nat) σ
  | _ => badArgs σ

def radixString (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.big a, .math (.int (.ofNat radix))] =>
    pure (.str (M.strOfUnits (digitUnits radix (M.bigInt a).toNat))) σ
  | [.math (.int (.ofNat a)), .math (.int (.ofNat radix))] =>
    pure (.str (M.strOfUnits (digitUnits radix a))) σ
  | _ => badArgs σ

def roundDownDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.round20 0) σ
  | _ => badArgs σ

def roundUpDigits (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a] => defined (a.round20 1) σ
  | _ => badArgs σ

/-! ## Lists (§6.2.2) -/

def listLength (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => pure (nat (M.length σ r)) σ
  | _ => badArgs σ

/-- The elements of the Lists `args`, one after the other. -/
def allElems (σ : M.Store) : List (Value M) → Option (List (Value M))
  | [] => some []
  | .list r :: args => match allElems σ args with
    | some vs => some (M.elems σ r ++ vs)
    | none => none
  | _ => none

def listConcat (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match allElems σ args with
  | some vs => newList vs σ
  | none => badArgs σ

def copy (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => newList (M.elems σ r) σ
  | [.record r] => match M.kind σ r with
    | some k => match M.alloc σ k (M.fields σ r) with
      | (r', σ) => .ok (.record r') σ
    | none => badArgs σ
  | _ => badArgs σ

def first (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match M.elems σ r with
    | v :: _ => pure v σ
    | [] => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

def last (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match (M.elems σ r).getLast? with
    | some v => pure v σ
    | none => .fail (.stuck n%"empty List") σ
  | _ => badArgs σ

def take (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .math (.int (.ofNat n))] => newList ((M.elems σ r).take n) σ
  | _ => badArgs σ

def drop (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .math (.int (.ofNat n))] => newList ((M.elems σ r).drop n) σ
  | _ => badArgs σ

def reverse (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => newList (M.elems σ r).reverse σ
  | _ => badArgs σ

def replicate (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v, .math (.int (.ofNat n))] => newList (List.replicate n v) σ
  | _ => badArgs σ

/-- `n` integers from `a` on, in front of `rest`. -/
def integersOnto (a : Int) : (n : Nat) → (rest : List (Value M)) → List (Value M)
  | 0, rest => rest
  | n + 1, rest => integersOnto a n (int (a + n) :: rest)

/-- `n` integers from `a` on. -/
def integers (a : Int) (n : Nat) : List (Value M) := integersOnto a n []

/-- How many integers a step can list. The text lists "the integers in the interval from 0 (inclusive) to _len_ (exclusive)"
(§23.1.3.12.1) for a _len_ of up to 2^53 - 1, and a List has all of its elements here. A longer one stops the run (spec 011
FR8). -/
def intervalLimit : Nat := 4194304

def integersFromTo (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int a), .math (.int b)] => match Nat.ble (b - a + 1).toNat intervalLimit with
    | true => newList (integers a (b - a + 1).toNat) σ
    | false => .fail (.limit n%"List length") σ
  | _ => badArgs σ

/-- The position of the first element that is `v`, counted from `i`. -/
def position (v : Value M) : (i : Nat) → List (Value M) → Option Nat
  | _, [] => none
  | i, w :: ws => match isSame v w with
    | true => some i
    | false => position v (i + 1) ws

def indexOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, v] => match position v 0 (M.elems σ r) with
    | some i => pure (nat i) σ
    | none => .fail (.stuck n%"not in the List") σ
  | _ => badArgs σ

/-- How many of the values are `v`. -/
def count (v : Value M) : List (Value M) → Nat
  | [] => 0
  | w :: ws => match isSame v w with
    | true => count v ws + 1
    | false => count v ws

def occurrences (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, v] => pure (nat (count v (M.elems σ r))) σ
  | _ => badArgs σ

/-- A new List of the name and the value of each field. -/
def pairs : List (Name × Value M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (f, v) :: fs, σ => match M.alloc σ n%"List" [] with
    | (r, σ) => match pairs fs (M.setElems σ r [.enum f, v]) with
      | (vs, σ) => (.list r :: vs, σ)

def entries (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r] => match pairs (M.fields σ r) σ with
    | (vs, σ) => newList vs σ
  | _ => badArgs σ

/-! ## Strings and source text (§6.1.4, §11.1) -/

/-- A Data Block is a Record whose elements are its bytes. -/
def byteCount (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record r] => pure (nat (M.length σ r)) σ
  | _ => badArgs σ

/-- The code units a List holds. -/
def unitsOfVals : List (Value M) → Option (List Nat)
  | [] => some []
  | .math (.int (.ofNat u)) :: vs => match unitsOfVals vs with
    | some us => some (u :: us)
    | none => none
  | _ => none

/-- The String a part of a string-concatenation is: a String, a code unit, or a List of code units. -/
def strOfPart (σ : M.Store) : Value M → Option M.Str
  | .str s => some s
  | .math (.int (.ofNat u)) => some (M.strOfUnits [u])
  | .list r => match unitsOfVals (M.elems σ r) with
    | some us => some (M.strOfUnits us)
    | none => none
  | _ => none

def stringLength (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => pure (nat (M.strLength s)) σ
  | _ => badArgs σ

/-- The concatenation of `s` and the parts `args`. -/
def concatParts (σ : M.Store) : M.Str → List (Value M) → Option M.Str
  | s, [] => some s
  | s, v :: args => match strOfPart σ v with
    | some t => concatParts σ (M.strConcat s t) args
    | none => none

def stringConcat (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match concatParts σ (M.strOfUnits []) args with
  | some s => match Nat.ble (M.strLength s) M.limits.stringLength with
    | true => pure (.str s) σ
    | false => .fail (.limit n%"String length") σ
  | none => badArgs σ

/-- Whether `xs` comes before `ys` in lexicographic order, or is the same. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with
    | true => lexLe xs ys
    | false => Nat.blt x y

/-- The values with `v`, whose key is `k`, in its place among them, behind those with the same key. -/
def insertByKey (k : List Nat) (v : Value M) :
    List (List Nat × Value M) → List (List Nat × Value M)
  | [] => [(k, v)]
  | (j, w) :: ws => match lexLe j k with
    | true => (j, w) :: insertByKey k v ws
    | false => (k, v) :: (j, w) :: ws

/-- The Strings in lexicographic order of their code units (§7.2.12), and no other values. -/
def sortStrings : List (Value M) → (sorted : List (List Nat × Value M)) → Option (List (Value M))
  | [], sorted => some (sorted.map (·.2))
  | v :: vs, sorted => match v with
    | .str s => sortStrings vs (insertByKey (M.strUnits s) v sorted)
    | _ => none

def sortedStrings (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match sortStrings (M.elems σ r) [] with
    | some vs => newList vs σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The Strings one after the other, with `separator` between them, after `s`. -/
def joined (separator : M.Str) : (s : M.Str) → List (Value M) → Option M.Str
  | s, [] => some s
  | s, .str t :: vs => joined separator (M.strConcat (M.strConcat s separator) t) vs
  | _, _ => none

def join (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, separator] =>
    let all := match M.elems σ r, strOfPart σ separator with
      | [], some _ => some (M.strOfUnits [])
      | .str s :: vs, some separator => joined separator s vs
      | _, _ => none
    match all with
    | some s => match Nat.ble (M.strLength s) M.limits.stringLength with
      | true => pure (.str s) σ
      | false => .fail (.limit n%"String length") σ
    | none => badArgs σ
  | _ => badArgs σ

def substring (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat a)), .math (.int (.ofNat b))] =>
    match Nat.ble a b && Nat.ble b (M.strLength s) with
    | true => pure (.str (M.strSub s a b)) σ
    | false => .fail (.stuck n%"substring bounds") σ
  | _ => badArgs σ

def substringFrom (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat a))] =>
    match Nat.ble a (M.strLength s) with
    | true => pure (.str (M.strSub s a (M.strLength s))) σ
    | false => .fail (.stuck n%"substring bounds") σ
  | _ => badArgs σ

def codeUnitAt (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat i))] => match M.strUnit s i with
    | some u => pure (nat u) σ
    | none => .fail (.stuck n%"code unit index") σ
  | _ => badArgs σ

/-- A code unit or code point is its numeric value. -/
def numericValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat u))] => pure (nat u) σ
  | _ => badArgs σ

def toString (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  -- "the string in the “ControlEscape” column" of a table (§22.2.5.1.1)
  | [.text s] => pure (.str s) σ
  | [v] => match strOfPart σ v with
    | some s => pure (.str s) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The code points a sequence of code units encodes: a leading surrogate followed by a trailing one is
one code point, any other code unit is itself (§11.1.3, §11.1.4). -/
def codePointsOf : List Nat → List Nat
  | [] => []
  | u :: us => match us with
    | [] => [u]
    | v :: vs =>
      match Nat.beq (Nat.div u 1024) 54 && Nat.beq (Nat.div v 1024) 55 with
      | true => ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :: codePointsOf vs
      | false => u :: codePointsOf (v :: vs)

/-- The UTF-16 encoding of code points (§11.1.1). -/
def encode : List Nat → List Nat
  | [] => []
  | cp :: cps => match Nat.ble cp 0xFFFF with
    | true => cp :: encode cps
    | false => (Nat.div (cp - 0x10000) 0x400 + 0xD800) ::
        (Nat.mod (cp - 0x10000) 0x400 + 0xDC00) :: encode cps

/-- The source text a Parse Node matches, in UTF-16. `tree` is the record of the text it was parsed
from. -/
def textOf (σ : M.Store) (tree : Ref) (n : ParseNode) : Option M.Str :=
  match M.field σ tree n%"Text" with
  | .text s => some (M.strSub s n.start n.stop)
  | _ => none

def sourceText (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match textOf σ t n with
    | some s => pure (.text s) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The code points of a sequence of code points or of the text of a Parse Node. -/
def codePointsVal (σ : M.Store) : Value M → Option (List Nat)
  | .text s => some (codePointsOf (M.strUnits s))
  | .list r => unitsOfVals (M.elems σ r)
  | .node t n => match textOf σ t n with
    | some s => some (codePointsOf (M.strUnits s))
    | none => none
  | _ => none

/-- What a sequence of characters consists of: the code units of a String, or the code points of a source text. -/
def characterNumbers (σ : M.Store) : Value M → Option (List Nat)
  | .str s => some (M.strUnits s)
  | v => codePointsVal σ v

/-- The code points as a List: as a text, a leading surrogate followed by a trailing one would be read as one
code point again. -/
def codeUnitsAsCodePoints (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => newList ((M.strUnits s).map nat) σ
  | _ => badArgs σ

def codePointCount (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v] => match codePointsVal σ v with
    | some cps => pure (nat cps.length) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- How many code units the instances of `nt` in a list of trees match. -/
def excluded : List ParseNode → Nat
  | [] => 0
  | n :: ns => (n.stop - n.start) + excluded ns

def codePointCountExcluding (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n, .enum nt] => match codePointsVal σ (.node t n) with
    | some cps => pure (nat (cps.length - excluded (n.items nt []))) σ
    | none => badArgs σ
  | _ => badArgs σ

def codePoint (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match codePointsVal σ (.node t n) with
    | some [cp] => pure (nat cp) σ
    | _ => .fail (.stuck n%"not one code point") σ
  | _ => badArgs σ

def codePoints (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v] => match codePointsVal σ v with
    | some cps => newList (cps.map nat) σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ### Digits and octets (§19.2) -/

/-- The value of a digit, a letter included; 36 for any other code unit. -/
def digitOf (u : Nat) : Nat :=
  match Nat.ble 0x30 u && Nat.ble u 0x39 with
  | true => u - 0x30
  | false => match Nat.ble 0x41 u && Nat.ble u 0x5A with
    | true => u - 0x41 + 10
    | false => match Nat.ble 0x61 u && Nat.ble u 0x7A with
      | true => u - 0x61 + 10
      | false => 36

/-- How many of the first code units are digits of the radix. -/
def digitsAtStart (radix : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => match Nat.blt (digitOf u) radix with
    | true => digitsAtStart radix us + 1
    | false => 0

def radixDigitsEnd (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat radix))] => pure (nat (digitsAtStart radix (M.strUnits s))) σ
  | _ => badArgs σ

/-- The number that digits stand for, after a number `n` in front of them. -/
def ofDigits (radix : Nat) : (n : Nat) → List Nat → Nat
  | n, [] => n
  | n, u :: us => ofDigits radix (n * radix + digitOf u) us

/-- The exact integer. Where the text allows an approximation, for a large number in a radix that is not 2, 4,
8, 10, 16 or 32, engines differ: there is no answer then. "Every digit after the 20th may be replaced by a 0
digit" in radix 10, which no engine does. -/
def integerInRadix (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s, .math (.int (.ofNat radix))] =>
    let n := ofDigits radix 0 (M.strUnits s)
    match Nat.ble n (2 ^ 53) || [2, 4, 8, 10, 16, 32].any (Nat.beq radix) with
    | true => pure (nat n) σ
    | false => .fail (.unsupported n%"approximate integer") σ
  | _ => badArgs σ

/-- The UTF-8 encoding of a code point (RFC 3629, §3). -/
def octetsOf (cp : Nat) : List Nat :=
  let low := fun shift => 0x80 + Nat.mod (Nat.div cp shift) 64
  match Nat.blt cp 0x80 with
  | true => [cp]
  | false => match Nat.blt cp 0x800 with
    | true => [0xC0 + Nat.div cp 64, low 1]
    | false => match Nat.blt cp 0x10000 with
      | true => [0xE0 + Nat.div cp 4096, low 64, low 1]
      | false => [0xF0 + Nat.div cp 262144, low 4096, low 64, low 1]

def utf8Encode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat cp))] => newList ((octetsOf cp).map nat) σ
  | _ => badArgs σ

/-- How many of the highest bits of an octet are 1, among its `n` lowest bits. -/
def onesFrom : (n : Nat) → (octet : Nat) → Nat
  | 0, _ => 0
  | n + 1, b => match Nat.beq (Nat.mod (Nat.div b (2 ^ n)) 2) 1 with
    | true => onesFrom n b + 1
    | false => 0

def leadingOnes (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat b))] => pure (nat (onesFrom 8 b)) σ
  | _ => badArgs σ

/-- The code point that octets encode: the only one whose UTF-8 encoding they are, if there is one. "The code
points U+D800 through U+DFFF" have none (RFC 3629, §3). -/
def decodeOctets (octets : List Nat) : Option Nat :=
  let cp := match octets with
    | [] => 0
    | b :: bs => bs.foldl (fun n b => n * 64 + Nat.mod b 64) (Nat.mod b (match bs.length with
      | 0 => 128
      | n => 2 ^ (6 - n)))
  match octetsOf cp == octets && Nat.ble cp 0x10FFFF && !(Nat.ble 0xD800 cp && Nat.ble cp 0xDFFF) with
  | true => some cp
  | false => none

def utf8Decode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match unitsOfVals (M.elems σ r) with
    | some octets => match decodeOctets octets with
      | some cp => pure (nat cp) σ
      | none => .fail (.stuck n%"not a code point") σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The hexadecimal digits of a number, in front of `rest`; `a` is the letter with the value 10. `fuel` bounds how many
there are. -/
def hexDigits (a : Nat) : (fuel n : Nat) → (rest : List Nat) → List Nat
  | 0, _, rest => rest
  | fuel + 1, n, rest =>
    let d := Nat.mod n 16
    let u := match Nat.blt d 10 with
      | true => 0x30 + d
      | false => a + (d - 10)
    match Nat.div n 16 with
    | 0 => u :: rest
    | n => hexDigits a fuel n (u :: rest)

/-- A number in hexadecimal, as a String. -/
def hexOf (a : Nat) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat n))] => pure (.str (M.strOfUnits (hexDigits a (log2 n + 1) n []))) σ
  | _ => badArgs σ

def uppercaseHex (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := hexOf 0x41 args σ

def lowercaseHex (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) := hexOf 0x61 args σ

/-- The longest prefix of `cps` with at most `n` code points that the parser accepts for the nonterminal. -/
def prefixOf (P : ParserOps) (nt : Name) (cps : List Nat) : (n : Nat) → Except Fault (Option (List Nat))
  | 0 => match P.parse nt 0 false [] with
    | .ok _ => .ok (some [])
    | .error (.syntaxError _) => .ok none
    | .error (.unsupported what) => .error (.unsupported what)
    | .error .limit => .error (.limit n%"parser")
  | n + 1 => match P.parse nt 0 false (encode (cps.take (n + 1))) with
    | .ok _ => .ok (some (cps.take (n + 1)))
    | .error (.syntaxError _) => prefixOf P nt cps n
    | .error (.unsupported what) => .error (.unsupported what)
    | .error .limit => .error (.limit n%"parser")

def longestPrefix (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [v, .enum nt] => match codePointsVal σ v with
    | some cps => match prefixOf E.prog.parser nt cps cps.length with
      | .ok (some cps) => pure (.text (M.strOfUnits (encode cps))) σ
      | .ok none => pure empty σ
      | .error why => .fail why σ
    | none => badArgs σ
  | _ => badArgs σ

/-! ## Parse Nodes (§5.1.4) -/

def covered (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => match n.covered? nt with
    | some n => pure (.node t n) σ
    | none => .fail (.stuck n%"nothing covered") σ
  | _ => badArgs σ

def childOf (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => match n.child? nt with
    | some k => pure (.node t k) σ
    | none => .fail (.stuck n%"no such child") σ
  | _ => badArgs σ

def itemsIn (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => newList ((n.items nt []).map (.node t)) σ
  | [.enum _, .enum _] => newList [] σ
  | [.enum _, .absent] => newList [] σ
  | _ => badArgs σ

/-- The children that are there. -/
def presentKids (t : Ref) : List ParseNode → List (Value M)
  | [] => []
  | k :: ks => match k.present with
    | true => .node t k :: presentKids t ks
    | false => presentKids t ks

def children (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => newList (presentKids t n.kids) σ
  | _ => badArgs σ

/-- The nodes around a Parse Node, the closest first. -/
def around (σ : M.Store) (tree : Ref) (n : ParseNode) : Option (List ParseNode) :=
  match M.field σ tree n%"Root" with
  | .node _ root => root.enclosing? n
  | _ => none

/-- The closest instance of one of the nonterminals around a Parse Node. -/
def closestOf (nts : List Name) (t : Ref) (n : ParseNode) (σ : M.Store) : Res M (Value M) :=
  match around σ t n with
  | some ns => match ns.find? (·.isInstanceOfAny nts) with
    | some k => pure (.node t k) σ
    | none => .fail (.stuck n%"nothing around") σ
  | none => badArgs σ

def enclosing (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum nt, .node t n] => closestOf [nt] t n σ
  | _ => badArgs σ

def parent (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => match around σ t n with
    | some (p :: _) => pure (.node t p) σ
    | some [] => pure empty σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The names that the elements of a List are. -/
def names : List (Value M) → Option (List Name)
  | [] => some []
  | .enum x :: vs => match names vs with
    | some xs => some (x :: xs)
    | none => none
  | _ => none

def closest (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r, .node t n] => match names (M.elems σ r) with
    | some nts => closestOf nts t n σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The goal symbol of the text that a Parse Node is part of. Lowering gives it the node. -/
def goalSymbol (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t _] => match M.field σ t n%"Root" with
    | .node _ root => pure (.enum root.nonterminal) σ
    | _ => badArgs σ
  | _ => badArgs σ

/-- A new Parse Node of an empty text. Lowering gives it the alternative whose right-hand side is empty. -/
def emptyNode (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum alt] => match M.alloc σ n%"Source Text" [(n%"Text", .text (M.strOfUnits []))] with
    | (tree, σ) => .ok (.node tree (.node 0 alt 0 false 0 0 [] []))
        (M.setField σ tree n%"Root" (.node tree (.node 0 alt 0 false 0 0 [] [])))
  | _ => badArgs σ

/-- The Parse Node of the innermost activation of a syntax-directed operation. -/
def nodeOfFrames (P : Program) : List (Frame M.toSorts) → Option (Value M)
  | [] => none
  | .resumed .. :: fs => nodeOfFrames P fs
  | .alg id _ locals _ :: fs => match P.def? id with
    | some (.proc p) => match p.node with
      | some slot => some (locals.toList.getD slot .absent)
      | none => nodeOfFrames P fs
    | _ => nodeOfFrames P fs

def evaluatedNode (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match nodeOfFrames E.prog E.callers with
    | some v => pure v σ
    | none => .fail (.stuck n%"nothing evaluated") σ
  | _ => badArgs σ

/-! ## Objects (§6.1.7, §10.1) -/

/-- The internal slots named by the elements of a List, each with "the value *undefined*", "the initial
value of an internal slot" (§6.1.7.2). -/
def slots : List (Value M) → Option (List (Name × Value M))
  | [] => some []
  | .enum f :: vs => match slots vs with
    | some fs => some ((f, .undefined) :: fs)
    | none => none
  | _ => none

/-- A new object with internal slots and internal methods. "All objects have an internal slot named
[[PrivateElements]] … Initially, it is an empty List" (§6.1.7.2). -/
def createObject (fields : List (Name × Value M)) (σ : M.Store) : Ref × M.Store :=
  match M.alloc σ n%"List" [] with
  | (elements, σ) => M.alloc σ n%"Object" (fields ++ [(n%"PrivateElements", .list elements)])

/-- MakeBasicObject (§10.1.12) names all of the slots itself, and gives [[PrivateElements]] its value. -/
def newObject (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.list r] => match slots (M.elems σ r) with
    | some fs => match M.alloc σ n%"Object" fs with
      | (o, σ) => .ok (.obj o) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- The current Realm Record (§9.4). -/
def realmOf (E : Env M) (σ : M.Store) : Value M :=
  match E.context with
  | c :: _ => M.field σ c n%"Realm"
  | [] => .absent

/-- The intrinsic object of the current realm with a name (§6.1.7.4). -/
def intrinsic (E : Env M) (name : Name) (σ : M.Store) : Option (Value M) :=
  match realmOf E σ with
  | .record realm => match M.field σ realm n%"Intrinsics" with
    | .record is => match M.field σ is name with
      | .absent => none
      | v => some v
    | _ => none
  | _ => none

/-- A new Symbol. Each is "unique", so it is an address. -/
def newSymbol (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [description] => match M.alloc σ n%"Symbol" [(n%"Description", description)] with
    | (r, σ) => .ok (.sym r) σ
  | _ => badArgs σ

/-- "It is shared by all realms": a field of the Agent Record. -/
def symbolRegistry (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, M.field σ E.agent n%"GlobalSymbolRegistry" with
  | [], .list r => pure (.list r) σ
  | _, _ => badArgs σ

/-- `function map() { [native code] }`: the name is that of the function, and what is after the parentheses is
the engine's. A function without a name has none here. -/
def nativeFunctionSource (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj f] =>
    let name := match M.field σ f n%"InitialName" with
      | .str s => s
      | _ => M.strOfUnits []
    pure (.str (M.strConcat (M.strConcat (M.strLit u%"function ") name)
      (M.strConcat (M.strLit u%"()") (M.strLit M.nativeCode)))) σ
  | _ => badArgs σ

/-- Every engine's is a comma, without a space, whatever the locale. -/
def listSeparator (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (.str (M.strLit u%",")) σ
  | _ => badArgs σ

/-! ### Literals -/

/-- The rational number `num / den`. -/
def ratio (num : Int) (den : Nat) : Math :=
  match den with
  | 1 => .int num
  | _ => .ofRat (mkRat num den)

/-- A nonterminal with grammatical parameters, as one name: |FormalParameters[+Yield, ~Await]| is
`FormalParameters@1`. -/
def goalName (nt : Name) (args : Nat) : Name := (nt * 256 + 0x40) * 256 + (0x30 + args)

/-- The nonterminal and the parameters of a goal symbol. -/
def goalOf (goal : Name) : Name × Nat :=
  match Nat.beq (Nat.mod (Nat.div goal 256) 256) 0x40 with
  | true => (Nat.div goal 65536, Nat.mod goal 256 - 0x30)
  | false => (goal, 0)

/-- The value a literal denotes. -/
def literal (E : Env M) (σ : M.Store) : Lit → Except Fault (Value M)
  | .undefined => .ok .undefined
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .string s => .ok (.str (M.strLit s))
  | .number .nan => .ok (.num M.numNaN)
  | .number (.infinity false) => .ok (.num (M.numOf .posInf))
  | .number (.infinity true) => .ok (.num (M.numOf .negInf))
  | .number .negativeZero => .ok (.num M.numNegZero)
  | .number (.rational n d) => .ok (.num (M.numOf (ratio n d)))
  | .bigint n => .ok (.big (M.bigOf n))
  | .math n d => .ok (.math (ratio n d))
  | .infinity false => .ok (.math .posInf)
  | .infinity true => .ok (.math .negInf)
  | .enum x => .ok (.enum x)
  | .intrinsic x => match intrinsic E x σ with
    | some v => .ok v
    | none => .error (.unsupported x)
  | .symbol x => match M.field σ E.agent x with
    | .absent => .error (.unsupported x)
    | v => .ok v
  | .codeUnit u => .ok (nat u)
  | .codePoint u => .ok (nat u)
  | .text cps => .ok (.text (M.strOfUnits (encode cps)))
  | .nonterminal x => .ok (.enum x)
  | .goal x args => .ok (.enum (goalName x args))
  | .terminal cps => .ok (.text (M.strOfUnits (encode cps)))
  | .algorithm id => .ok (.alg id)
  | .field x => .ok (.enum x)

/-- The value beside `key` in a table. -/
def lookUp (E : Env M) (key : Value M) (σ : M.Store) : List (Lit × Lit) → Res M (Value M)
  | [] => .fail (.stuck n%"not in the table") σ
  | (k, v) :: rows => match literal E σ k with
    | .ok k => match isSame k key with
      | true => match literal E σ v with
        | .ok v => pure v σ
        | .error why => .fail why σ
      | false => lookUp E key σ rows
    | .error why => .fail why σ

/-- Whether `key` is in the first column of a table. -/
def isInRows (E : Env M) (key : Value M) (σ : M.Store) : List (Lit × Lit) → Except Fault Bool
  | [] => .ok false
  | (k, _) :: rows => match literal E σ k with
    | .ok k => match isSame k key with
      | true => .ok true
      | false => isInRows E key σ rows
    | .error why => .error why

def tableValue (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum table, key] => match E.prog.tables.find? table with
    | some rows => lookUp E key σ rows
    | none => .fail (.unsupported table) σ
  | _ => badArgs σ

/-- "a newly created *TypeError* object" (§5.2.4.2): an ordinary object with an [[ErrorData]] internal
slot, whose prototype is the current realm's. -/
def newError (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum ctor] => match intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | some proto => match createObject
        [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"ErrorData", .undefined)] σ with
      | (o, σ) => .ok (.obj o) σ
    | none => .fail (.unsupported ctor) σ
  | _ => badArgs σ

/-- The algorithm that defines an internal method of a kind of object. -/
def methodOf (E : Env M) (kind m : Name) : Value M :=
  match E.prog.objects.find? kind with
  | some ms => match Ecma.find? m ms with
    | some a => .alg a
    | none => .absent
  | none => .absent

/-- Whether an algorithm is the behaviour of a constructor (§10.3). -/
def isConstructorSteps (E : Env M) : Value M → Bool
  | .alg a | .closure a _ => match E.prog.def? a with
    | some (.proc p) => p.isConstructor
    | _ => false
  | _ => false

/-- A built-in function object has the internal methods of §10.3, its behaviour, and the slots named by
the List. -/
def newBuiltinFunction (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [behaviour, .list r] => match slots (M.elems σ r) with
    | some fs =>
      let call := (n%"Call", methodOf E n%"built-in function object" n%"Call")
      let ms := match isConstructorSteps E behaviour with
        | true => [call, (n%"Construct", methodOf E n%"built-in function object" n%"Construct")]
        | false => [call]
      match createObject (fs ++ (n%"Behaviour", behaviour) :: ms) σ with
      | (o, σ) => .ok (.obj o) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A Boolean, Number, Symbol or BigInt object with its value. Lowering makes a String object with the
standard's own StringCreate. -/
def newWrapper (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum ctor, .enum slot, v] => match intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | some proto =>
      match createObject [(n%"Prototype", proto), (n%"Extensible", .bool true), (slot, v)] σ with
      | (o, σ) => .ok (.obj o) σ
    | none => .fail (.unsupported ctor) σ
  | _ => badArgs σ

def slotsOf (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum kind] => match E.prog.slots.find? kind with
    | some fs => newList (fs.map .enum) σ
    | none => .fail (.unsupported kind) σ
  | _ => badArgs σ

/-- A property of the global object is its number in the table (§19). -/
def globalProperties (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => newList (integers 0 E.prog.globals.length) σ
  | _ => badArgs σ

/-- The key of a table entry. -/
def keyOf (E : Env M) (σ : M.Store) : PropKey → Value M
  | .string s => .str (M.strLit s)
  | .symbol x => M.field σ E.agent x

/-- The key of a property a table defines. -/
def tableKey : PropertyDef → PropKey
  | .data k .. => k
  | .accessor k .. => k

def propertyName (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat i))] => match E.prog.globals[i]? with
    | some p => pure (keyOf E σ (tableKey p)) σ
    | none => badArgs σ
  | _ => badArgs σ

/-- A new Property Descriptor with all the fields of a data property (§6.2.6). -/
def dataDescriptor (v : Value M) (w e c : Bool) (σ : M.Store) : Res M (Value M) :=
  match M.alloc σ n%"Property Descriptor" [(n%"Value", v), (n%"Writable", .bool w),
      (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] with
  | (r, σ) => .ok (.record r) σ

/-- The value of a global property: an intrinsic of the realm, the global *this* value, or a literal. -/
def globalValue (realm : Ref) (σ : M.Store) : PropValue → Option (Value M)
  | .lit (.intrinsic x) => match M.field σ realm n%"Intrinsics" with
    | .record is => match M.field σ is x with
      | .absent => none
      | v => some v
    | _ => none
  | .lit .undefined => some .undefined
  | .lit (.number .nan) => some (.num M.numNaN)
  | .lit (.number (.infinity false)) => some (.num (M.numOf .posInf))
  | .globalThis => match M.field σ realm n%"GlobalEnv" with
    | .record env => match M.field σ env n%"GlobalThisValue" with
      | .absent => none
      | v => some v
    | _ => none
  | _ => none

def propertyDescriptor (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math (.int (.ofNat i)), .record realm] => match E.prog.globals[i]? with
    | some (.data _ v w e c) => match globalValue realm σ v with
      | some v => dataDescriptor v w e c σ
      | none => .fail (.unsupported n%"global property") σ
    | _ => .fail (.unsupported n%"global property") σ
  | _ => badArgs σ

def legacyFunctionsAndLabelled (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.node t n] => newList ((Machine.legacyFunctions false n []).map (.node t)) σ
  | _ => badArgs σ

def ownProperty (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o, k] => pure (.prop o k) σ
  | _ => badArgs σ

/-- The value of an attribute of a property (§6.1.7.1). -/
def attributeOf : Property M.toSorts → Name → Option (Value M)
  | .data v w e c, a =>
    match Nat.beq a n%"Value" with
    | true => some v
    | false => match Nat.beq a n%"Writable" with
      | true => some (.bool w)
      | false => match Nat.beq a n%"Enumerable" with
        | true => some (.bool e)
        | false => match Nat.beq a n%"Configurable" with
          | true => some (.bool c)
          | false => none
  | .accessor g s e c, a =>
    match Nat.beq a n%"Get" with
    | true => some g
    | false => match Nat.beq a n%"Set" with
      | true => some s
      | false => match Nat.beq a n%"Enumerable" with
        | true => some (.bool e)
        | false => match Nat.beq a n%"Configurable" with
          | true => some (.bool c)
          | false => none

/-- The property a `Val.prop` stands for. -/
def propertyOf (σ : M.Store) (o : Ref) (k : Value M) : Option (Property M.toSorts) :=
  match k.key? with
  | some k => M.prop σ o k
  | none => none

def attributeValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.prop o k, .enum a] => match propertyOf σ o k with
    | some p => match attributeOf p a with
      | some v => pure v σ
      | none => .fail (.stuck a) σ
    | none => .fail (.stuck n%"no such property") σ
  | _ => badArgs σ

/-- The number a sequence of decimal digits spells after `n`; `none` if there is another unit. -/
def decimal : (n : Nat) → List Nat → Option Nat
  | n, [] => some n
  | n, u :: us => match Nat.ble 0x30 u && Nat.ble u 0x39 with
    | true => decimal (10 * n + (u - 0x30)) us
    | false => none

/-- The number below `bound` that a String is, written in canonical form: as Number::toString writes it. `digits`
are enough for the numbers below `bound`. -/
def indexBelow? (digits bound : Nat) (s : M.Str) : Option Nat :=
  match Nat.ble (M.strLength s) digits with
  | false => none
  | true => match M.strUnits s with
    | [] => none
    | u :: us => match Nat.beq u 0x30, us with
      | true, [] => some 0
      | true, _ :: _ => none
      | false, us => match decimal 0 (u :: us) with
        | some n => match Nat.blt n bound with
          | true => some n
          | false => none
        | none => none

/-- "An integer index is a property name _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number
in the inclusive interval from *+0*𝔽 to 𝔽(2^53 - 1)" (§6.1.7). -/
def integerIndex? (s : M.Str) : Option Nat := indexBelow? 16 9007199254740992 s

/-- "An array index is an integer index _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number in
the inclusive interval from *+0*𝔽 to 𝔽(2^32 - 2)" (§6.1.7). -/
def arrayIndex? (s : M.Str) : Option Nat := indexBelow? 10 4294967295 s

/-- Puts an index in a list that is in decreasing order. -/
def insertIndex (n : Nat) (k : Value M) : List (Nat × Value M) → List (Nat × Value M)
  | [] => [(n, k)]
  | (m, j) :: rest => match Nat.ble m n with
    | true => (n, k) :: (m, j) :: rest
    | false => (m, j) :: insertIndex n k rest

/-- The array indices among the keys, the largest first, in front of `acc`. -/
def indexKeys : List (Key M.toSorts) → (acc : List (Nat × Value M)) → List (Nat × Value M)
  | [], acc => acc
  | .sym _ :: ks, acc => indexKeys ks acc
  | .str s :: ks, acc => match arrayIndex? s with
    | some n => indexKeys ks (insertIndex n (.str s) acc)
    | none => indexKeys ks acc

/-- The second components, last to first. -/
def reverseKeys : List (Nat × Value M) → (acc : List (Value M)) → List (Value M)
  | [], acc => acc
  | (_, k) :: ks, acc => reverseKeys ks (k :: acc)

def ownArrayIndexKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (reverseKeys (indexKeys (M.propKeys σ o) []) []) σ
  | _ => badArgs σ

/-- The keys that are Strings and not array indices. -/
def stringKeys : List (Key M.toSorts) → List (Value M)
  | [] => []
  | .sym _ :: ks => stringKeys ks
  | .str s :: ks => match arrayIndex? s with
    | some _ => stringKeys ks
    | none => .str s :: stringKeys ks

def ownStringKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (stringKeys (M.propKeys σ o)) σ
  | _ => badArgs σ

/-- The keys that are Symbols. -/
def symbolKeys : List (Key M.toSorts) → List (Value M)
  | [] => []
  | .sym r :: ks => .sym r :: symbolKeys ks
  | .str _ :: ks => symbolKeys ks

def ownSymbolKeys (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.obj o] => newList (symbolKeys (M.propKeys σ o)) σ
  | _ => badArgs σ

/-- The name a String such as *"%Array.prototype%"* spells, without its percent signs. -/
def nameOfUnits : (n : Name) → List Nat → Name
  | n, [] => n
  | n, u :: us => match Nat.beq u 0x25 with
    | true => nameOfUnits n us
    | false => nameOfUnits (n * 256 + u) us

def intrinsicNamed (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record realm, .str s] => match M.field σ realm n%"Intrinsics" with
    | .record is =>
      let name := nameOfUnits 0 (M.strUnits s)
      match M.field σ is name with
      | .absent => .fail (.unsupported name) σ
      | v => pure v σ
    | _ => badArgs σ
  | _ => badArgs σ

/-! ## Records and environments (§6.2.2, §9.1) -/

def newRecord (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.enum schema] => match M.alloc σ schema [] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

def boundValue (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.direct .absent _ _ _) => .fail (.stuck n%"uninitialized binding") σ
    | some (.direct v _ _ _) => pure v σ
    | _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def indirection (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record env, .str n] => match M.binding σ env n with
    | some (.indirect m n2) => newList [m, .str n2] σ
    | _ => .fail (.stuck n%"no such binding") σ
  | _ => badArgs σ

def newPrivateName (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.str s] => match M.alloc σ n%"Private Name" [(n%"Description", .str s)] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-! ## Execution contexts and agents (§9.4, §9.6) -/

def runningContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => pure (.record c) σ
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def secondContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], _ :: c :: _ => pure (.record c) σ
  | _, _ => .fail (.stuck n%"execution context stack") σ

def newContext (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match M.alloc σ n%"execution context" [] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-- The PrivateEnvironment of a context for ECMAScript code is “*null* if there is no containing class”
(§9.4), whether a step says so or not. -/
def newCodeContext (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => match M.alloc σ n%"execution context" [(n%"PrivateEnvironment", .null)] with
    | (r, σ) => .ok (.record r) σ
  | _ => badArgs σ

/-- A field that must be there. -/
def fieldOf (σ : M.Store) (r : Ref) (f : Name) : Res M (Value M) :=
  match M.field σ r f with
  | .absent => .fail (.stuck f) σ
  | v => .ok v σ

def component (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.record c, .enum f] => fieldOf σ c f
  | _ => badArgs σ

/-- The first context of a stack whose ScriptOrModule is not *null*. -/
def scriptContext (σ : M.Store) : List Ref → Value M
  | [] => empty
  | c :: cs => match M.field σ c n%"ScriptOrModule" with
    | .null => scriptContext σ cs
    | .absent => scriptContext σ cs
    | _ => .record c

def topScriptContext (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (scriptContext σ E.context) σ
  | _ => badArgs σ

def currentRealm (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => fieldOf σ c n%"Realm"
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def activeFunction (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args, E.context with
  | [], c :: _ => fieldOf σ c n%"Function"
  | [], [] => .fail (.stuck n%"no running context") σ
  | _, _ => badArgs σ

def agentRecord (E : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [] => pure (.record E.agent) σ
  | _ => badArgs σ

/-- A choice the standard leaves open can depend on all that its algorithm was given, so lowering adds the
algorithm's parameters to the two answers. In RoundMVResult (§7.1.4.1.3) they are the two neighbours of
_n_ with 20 digits, and every profile takes the one that rounds as _n_ itself: "the Number value for
_n_". -/
def implementationChoice (_ : Env M) (args : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match args with
  | [.math a, .math b, .math n] => match M.numIs (M.numOf a) (M.numOf n) with
    | true => pure (.math a) σ
    | false => pure (.math b) σ
  | _ => .fail (.unsupported n%"implementation-defined choice") σ

/-- Not implemented yet: Data Blocks (§6.2.9). -/
def dataBlocks (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  .fail (.unsupported n%"Data Block") σ

/-- A primitive that a transcribed clause uses and the machine does not implement yet. -/
def notYet (name : Name) (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  .fail (.unsupported name) σ

/-- Lowering turns these into calls. -/
def lowered (_ : Env M) (_ : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  .fail (.stuck n%"not an expression") σ

/-- The meaning of a primitive. -/
def run : Notation.Prim → Env M → List (Value M) → M.Store → Res M (Value M)
  | .add => add
  | .sub => sub
  | .mul => mul
  | .div => div
  | .pow => pow
  | .neg => neg
  | .modulo => modulo
  | .abs => abs
  | .min => min
  | .max => max
  | .floor => floor
  | .truncate => truncate
  | .clamp => clamp
  | .toNumber => toNumber
  | .toBigInt => toBigInt
  | .toMath => toMath
  | .toExtendedMath => toExtendedMath
  | .complement32 => complement32
  | .shiftLeft32 => shiftLeft32
  | .shiftRightSigned32 => shiftRightSigned32
  | .shiftRightZero32 => shiftRightZero32
  | .bitString32 => bitString32
  | .bitAnd => bitAnd
  | .bitXor => bitXor
  | .bitOr => bitOr
  | .ofBitString32 => ofBitString32
  | .approximatePower => approximatePower
  | .shortestDigits => shortestDigits
  | .digits => digits
  | .radixString => radixString
  | .roundDownDigits => roundDownDigits
  | .roundUpDigits => roundUpDigits
  | .listLength => listLength
  | .listConcat => listConcat
  | .copy => copy
  | .first => first
  | .last => last
  | .take => take
  | .drop => drop
  | .reverse => reverse
  | .replicate => replicate
  | .integersFromTo => integersFromTo
  | .indexOf => indexOf
  | .entries => entries
  | .byteCount => byteCount
  | .stringLength => stringLength
  | .stringConcat => stringConcat
  | .substring => substring
  | .substringFrom => substringFrom
  | .codeUnitAt => codeUnitAt
  | .numericValue => numericValue
  | .toCodeUnit => numericValue
  | .toCodePoint => numericValue
  | .toString => toString
  | .sourceText => sourceText
  | .codePointCount => codePointCount
  | .codePointCountExcluding => codePointCountExcluding
  | .codePoint => codePoint
  | .codePoints => codePoints
  | .covered => covered
  | .childOf => childOf
  | .itemsIn => itemsIn
  | .children => children
  | .enclosing => enclosing
  | .evaluatedNode => evaluatedNode
  | .newObject => newObject
  | .newError => newError
  | .newBuiltinFunction => newBuiltinFunction
  | .newWrapper => newWrapper
  | .slotsOf => slotsOf
  | .evaluateBuiltin => lowered
  | .globalProperties => globalProperties
  | .propertyName => propertyName
  | .propertyDescriptor => propertyDescriptor
  | .legacyFunctionsAndLabelled => legacyFunctionsAndLabelled
  | .ownProperty => ownProperty
  | .attribute => attributeValue
  | .ownArrayIndexKeys => ownArrayIndexKeys
  | .ownStringKeys => ownStringKeys
  | .ownSymbolKeys => ownSymbolKeys
  | .intrinsicNamed => intrinsicNamed
  | .newRecord => newRecord
  | .boundValue => boundValue
  | .indirection => indirection
  | .newPrivateName => newPrivateName
  | .newDataBlock => dataBlocks
  | .newSharedDataBlock => dataBlocks
  | .runningContext => runningContext
  | .newContext => newContext
  | .newCodeContext => newCodeContext
  | .component => component
  | .topScriptContext => topScriptContext
  | .currentRealm => currentRealm
  | .activeFunction => activeFunction
  | .agentRecord => agentRecord
  | .implementationChoice => implementationChoice
  | .anyByte => dataBlocks
  | .anyBytes => dataBlocks
  | .bytesAt => notYet n%"bytesAt"
  | .floatFromBytes => notYet n%"floatFromBytes"
  | .floatToBytes => notYet n%"floatToBytes"
  | .unsignedFromBytes => notYet n%"unsignedFromBytes"
  | .signedFromBytes => notYet n%"signedFromBytes"
  | .integerToBytes => notYet n%"integerToBytes"
  | .parse => lowered
  | .sortedStrings => sortedStrings
  | .join => join
  | .lowercaseHex => lowercaseHex
  | .parent => parent
  | .longestPrefix => longestPrefix
  | .radixDigitsEnd => radixDigitsEnd
  | .integerInRadix => integerInRadix
  | .utf8Encode => utf8Encode
  | .utf8Decode => utf8Decode
  | .uppercaseHex => uppercaseHex
  | .leadingOnes => leadingOnes
  | .newSymbol => newSymbol
  | .symbolRegistry => symbolRegistry
  | .nativeFunctionSource => nativeFunctionSource
  | .listSeparator => listSeparator
  | .secondContext => secondContext
  | .occurrences => occurrences
  | .tableValue => tableValue
  | .codeUnitsAsCodePoints => codeUnitsAsCodePoints
  | .closest => closest
  | .emptyNode => emptyNode
  | .goalSymbol => goalSymbol
  | .passedArguments => lowered
  | .anyEmptyCell => notYet n%"anyEmptyCell"
  | .closestDigits => notYet n%"closestDigits"
  | .shortestDecimal => notYet n%"shortestDecimal"
  | .closestInteger => notYet n%"closestInteger"
  | .pi => notYet n%"pi"
  | .realFunction => notYet n%"realFunction"
  | .sumOfSquares => notYet n%"sumOfSquares"
  | .approximate => notYet n%"approximate"
  | .integral => notYet n%"integral"
  | .leadingZeros => notYet n%"leadingZeros"
  | .convert => notYet n%"convert"
  | .numberOf => notYet n%"numberOf"
  | .currentTime => notYet n%"currentTime"
  | .yearOfTime => notYet n%"yearOfTime"
  | .monthStart => notYet n%"monthStart"
  | .timeZoneIdentifiers => notYet n%"timeZoneIdentifiers"
  | .primaryTimeZone => notYet n%"primaryTimeZone"
  | .systemTimeZone => notYet n%"systemTimeZone"
  | .instantsBefore => notYet n%"instantsBefore"
  | .parseDate => notYet n%"parseDate"
  | .dateTimeString => notYet n%"dateTimeString"
  | .timeZoneName => notYet n%"timeZoneName"
  | .sortedBy => notYet n%"sortedBy"
  | .random => notYet n%"random"
  | .toUppercase => notYet n%"toUppercase"
  | .cycle => notYet n%"cycle"
  | .replaceAll => notYet n%"replaceAll"
  | .codeUnits => notYet n%"codeUnits"
  | .normalize => notYet n%"normalize"
  | .toLowercase => notYet n%"toLowercase"
  | .trim => notYet n%"trim"
  | .charSet => notYet n%"charSet"
  | .charSetUnion => notYet n%"charSetUnion"
  | .charSetIntersection => notYet n%"charSetIntersection"
  | .charSetDifference => notYet n%"charSetDifference"
  | .characterRange => notYet n%"characterRange"
  | .charactersOf => notYet n%"charactersOf"
  | .onlyCharacter => notYet n%"onlyCharacter"
  | .onlyElement => notYet n%"onlyElement"
  | .singleCharacters => notYet n%"singleCharacters"
  | .stringsByLength => notYet n%"stringsByLength"
  | .charSetElements => notYet n%"charSetElements"
  | .allCodePoints => notYet n%"allCodePoints"
  | .allCodeUnits => notYet n%"allCodeUnits"
  | .unfoldedCodePoints => notYet n%"unfoldedCodePoints"
  | .extraWordCharacters => notYet n%"extraWordCharacters"
  | .charactersWithProperty => notYet n%"charactersWithProperty"
  | .elementsWithProperty => notYet n%"elementsWithProperty"
  | .canonicalPropertyValue => notYet n%"canonicalPropertyValue"
  | .simpleCaseFolding => notYet n%"simpleCaseFolding"
  | .listOf => notYet n%"listOf"
  | .allButLast => notYet n%"allButLast"
  | .characterIndex => notYet n%"characterIndex"
  | .syntaxErrors => notYet n%"syntaxErrors"
  | .nodesIn => notYet n%"nodesIn"
  | .localeCompare => notYet n%"localeCompare"
  | .waiterList => notYet n%"waiterList"
  | .additionalTimeout => notYet n%"additionalTimeout"
  | .base64 => notYet n%"base64"
  | .bytesOfBase64 => notYet n%"bytesOfBase64"
  | .listPrefix => notYet n%"listPrefix"
  | .listFrom => notYet n%"listFrom"
  | .resume => lowered
  | .resumeCaller => lowered

end Prim

end Ecma.Machine

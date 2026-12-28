import Ecma.Gen.Es2026.Clauses.TypeConversion
import EcmaEngine.Binary64.Decimal
import EcmaEngine.PrimResult
import EcmaEngine.Test

/-!
# Tests of decimal numbers with any exponent

The kernel runs RoundMVResult (§7.1.4.1.3) as ES2026 writes it, for numbers like the MV of `1e1000000000`.
-/

namespace EcmaEngine.DecimalTest

open Ecma Ecma.Machine EcmaEngine.PrimResult

abbrev M : Model := model .v8

def math (n : Int) : Arg M := .val (.math (.int n))
def number (x : Binary64) : Given M := .value (.num x)
/-- `q` × 10 ^ `e`, as the primitives keep it. -/
def ten (q : Rat) (e : Int) : Value M := .real (.decimal q e)

/-- spec 011 FR2, FR8 (§5.2.6): a power of 10 is written out up to an exponent of 1,024, and kept with its factor beyond. The product
with 0 is 0, and a sum has the digits of both. -/
theorem large_powers_are_kept :
    given .pow [math 10, math 1024] = .value (.math (.int (10 ^ 1024))) ∧
    given .pow [math 10, math 1025] = .value (ten 1 1025) ∧
    given .pow [math 10, math (-1000000000)] = .value (ten 1 (-1000000000)) ∧
    given .mul [math 25, .val (ten 1 1000000000)] = .value (ten 25 1000000000) ∧
    given .mul [math 0, .val (ten 1 1000000000)] = .value (.math (.int 0)) ∧
    given .mul [.val (ten 3 (-1025)), .val (ten (1 / 2) 1026)] = .value (ten (3 / 2) 1) ∧
    given .add [math 7, .val (ten 3 (-1025))] = .value (ten (7 * 10 ^ 1025 + 3) (-1025)) ∧
    given .add [.val (ten 2 1025), math 5] = .value (.math (.int (2 * 10 ^ 1025 + 5))) := by
  decide +kernel

/-- spec 011 FR8, spec 012 FR4 (§7.1.4.1.2): a number can have as many digits as a String has code units. The limit of BigInts, which is
2^20 bits in SpiderMonkey, has nothing to do with it. -/
theorem numbers_with_many_digits :
    given (M := model .spidermonkey) .add [.val (.math (.int 0)), .val (.real (.decimal 3 (-530000)))] =
      .value (.real (.decimal 3 (-530000))) ∧
    given (M := model .spidermonkey) .add [.val (.real (.decimal 0 530000)), .val (.math (.int 3))] = .value (.math (.int 3)) := by
  decide +kernel

def program : Machine.Program :=
  lower { algs := .ofEntries [(n%"RoundMVResult", Ecma.Gen.Es2026.«RoundMVResult»)] } { parse := fun _ _ _ _ => .error .limit }

/-- What the steps of RoundMVResult give for a mathematical value. -/
def rounded (v : Value M) : Option Binary64 :=
  match start program (Test.host .v8) n%"RoundMVResult" [v] (0 : Nat) with
  | .error _ => none
  | .ok c => match Machine.run 100 program (Test.host .v8) c [] with
    | .done (.num x) _ _ => some x
    | _ => none

/-- spec 012 FR1, FR4, spec 011 FR8 (§7.1.4.1.3): beyond all Numbers, with either sign; nearer to 0 than to any other Number, with
either sign; the largest and the smallest Number written with other exponents; and 25 digits, of which the 21st decides. -/
theorem numbers_with_any_exponent :
    [ten 1 1000000000, ten (-3) 100000000000000000000, ten 1 (-1000000000), ten (-7 / 2) (-100000000000000000000),
      ten (17976931348623157 * 10 ^ 2000) (-1708), ten (1 / 10 ^ 2000) 2309, ten (5 * 10 ^ 2000) (-2324), ten (2 / 10 ^ 2000) 1676,
      ten 1234567890123456789012345 (-1100), ten (1234567890123456789012345 * 10 ^ 1080) (-1100)].map rounded =
    [.inf false, .inf true, .zero false, .zero true, .finite false 9007199254740991 2045 rfl, .inf false, .finite false 1 0 rfl,
      .zero false, .zero false, .ofRat (1234567890123456789012345 / 10 ^ 20)].map some := by
  decide +kernel

end EcmaEngine.DecimalTest

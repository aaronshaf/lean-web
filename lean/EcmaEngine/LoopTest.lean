import EcmaEngine.PrimTest

/-!
# Tests of loops that ask one question

The same loop two ways. When its body is one question, and notes, lowering has `nextSuch` for it (`Lower.eachSuch`), which goes on to the next element
for which the answer is yes in one step. With a second step in the body it takes the elements one by one (`Lower.eachLeft`). The kernel runs both, and
they give the same.
-/

namespace EcmaEngine.LoopTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

/-- Goes over 1 … `count`, and does `yes` when an element divides _n_. The body has another step when `slow`, which does nothing. -/
def eachDivisor (id : Name) (slow : Bool) (count : Int) (yes : List Notation.Step) : Alg := alg id [n%"n"] [
  .let_ 1 n%"xs" (.prim .integersFromTo [num 1, num count]), .let_ 2 n%"s" (num 0), .let_ 3 n%"x" (num 0),
  .forEach 4 n%"x" (var n%"xs") ([.note 0x0401,
    .if_ 0x0402 (.is (.prim .modulo [var n%"n", var n%"x"]) (num 0)) yes [], .note 0x0403] ++
      match slow with | true => [.set 0x0404 (var n%"s") (var n%"s")] | false => []),
  .return_ 5 (.prim .add [.prim .mul [var n%"s", num 10000], var n%"x"])]

def adds : List Notation.Step := [.set 1 (var n%"s") (.prim .add [var n%"s", var n%"x"])]
def returns : List Notation.Step := [.if_ 1 (.compare .gt (var n%"x") (num 1)) [.return_ 2 (var n%"x")] []]
def leaves : List Notation.Step := [.set 1 (var n%"s") (.prim .add [var n%"s", num 1]),
  .if_ 2 (.compare .gt (var n%"x") (num 2)) [.break_ 3] [.continue_ 4], .set 5 (var n%"s") (num 77)]

/-- The loops: over ten elements and over more than one step looks at, and with a body that goes on, one that returns, and one that jumps. -/
def loops (slow : Bool) (ids : List Name) : List Alg :=
  ids.zipWith (fun id (count, yes) => eachDivisor id slow count yes)
    [(10, adds), (10, returns), (10, leaves), (0, adds), (1100, adds)]

def ones : List Name := [n%"a1", n%"a2", n%"a3", n%"a4", n%"a5"]
def others : List Name := [n%"b1", n%"b2", n%"b3", n%"b4", n%"b5"]

def loopsProgram : Machine.Program :=
  lower { algs := .ofEntries ((loops false ones ++ loops true others).map fun a => (a.id, a)) } PrimTest.parser

/-- How many instructions of these kinds the algorithms have: `nextSuch`, and `next`. -/
def kinds (ids : List Name) : Nat × Nat := ids.foldl (init := (0, 0)) fun (a, b) id => match loopsProgram.def? id with
  | some (.proc q) => (a + q.code.toList.countP (·.instr matches .nextSuch ..), b + q.code.toList.countP (·.instr matches .next ..))
  | _ => (a, b)

/-- What a loop returns, without its number of steps. -/
def endOf (id : Name) (n : Int) : Option Int := match outcomeOf loopsProgram 100000 id [n] with
  | .returns r _ _ => some r
  | _ => none

/-- spec 011 FR4: loops that ask one question and the ones that go element by element give the same: with a body that goes on, one that returns, one
with "Break" and "Continue" in it, and with no elements. The alias has the last element afterwards. -/
theorem loops_with_one_question :
    kinds ones = (5, 0) ∧ kinds others = (0, 5) ∧
    (((ones.take 4).zip others).all fun (a, b) => ([6, 7, 12, 720] : List Int).all fun n => decide (endOf a n = endOf b n)) = true ∧
    (ones.take 4).map (endOf · 12) = [some 160010, some 2, some 30003, some 0] := by
  decide +kernel

/-- spec 011 FR4: how many steps they take: over ten elements, of which five divide 12, the question takes a step for each of these and one more. -/
example : (outcomeOf loopsProgram 100000 n%"a1" [12], outcomeOf loopsProgram 100000 n%"b1" [12]) =
    (.returns 160010 21 0, .returns 160010 51 0) := by decide +kernel

/-- spec 011 FR4: over 1,100 elements, more than one step looks at (`mostInAStep`), the question takes two steps for the others, and one for each of the
six that divide 12. It adds these, 28 in all, and the alias has the last element. -/
theorem more_elements_than_a_step_looks_at : outcomeOf loopsProgram 100000 n%"a5" [12] = .returns 281100 25 0 := by decide +kernel

/-- spec 011 FR4: the loop that takes the 1,100 elements one by one gives the same. Compiled code runs it: that both do the same for any number of
elements is `Lower.such_is_each`, and a kernel takes long for 4,412 steps. -/
def the_long_loop_gives_the_same : Bool := outcomeOf loopsProgram 100000 n%"b5" [12] = .returns 281100 4412 0
#guard the_long_loop_gives_the_same

end EcmaEngine.LoopTest

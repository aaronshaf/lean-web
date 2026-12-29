import Ecma.Lower.LoopCorrect
import EcmaEngine.PrimTest

/-!
# Tests of questions about the elements of a List

The text has four searches: "contains an element _x_ such that", "every element", "exactly one element", and "the element such that". One
whose condition calls nothing is a single instruction, and one with a call in it is a loop. And it has loops whose body only asks a question,
which go on to the next element for which it holds in one step. The kernel runs both ways, with the same condition, and they give the same.
-/

namespace EcmaEngine.SearchTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

/-- Runs steps with « 3, 5, 8, 5 » as _xs_ and a condition on _x_ for a number _n_: `x > n`, or `x = n`. -/
def over (id : Name) (direct : Bool) (op : Compare) (body : Cond → List Notation.Step) : Alg := alg id [n%"n"] (
  .let_ 1 n%"xs" (.list ([3, 5, 8, 5].map num)) ::
  body (match direct with
    | true => .compare op (var n%"x") (var n%"n")
    | false => .is (.call (match op with | .gt => n%"Greater" | _ => n%"Same") [var n%"x", var n%"n"]) (num 1)))

/-- An operation that says whether two numbers compare so. -/
def asOperation (id : Name) (op : Compare) : Alg := alg id [n%"x", n%"n"] [
  .if_ 1 (.compare op (var n%"x") (var n%"n")) [.return_ 2 (num 1)] [], .return_ 3 (num 0)]

/-- The four searches. The first gives the element that it found, or 0; the second whether each one is greater; the third the only
element that is _n_, or 0; the fourth the first element that is greater. -/
def searches (direct : Bool) (any all one the : Name) : List Alg := [
  over any direct .gt fun c => [.if_ 2 (.exists_ n%"x" (var n%"xs") c) [.return_ 3 (var n%"x")] [], .return_ 4 (num 0)],
  over all direct .gt fun c => [.if_ 2 (.forall_ n%"x" (var n%"xs") c) [.return_ 3 (num 1)] [], .return_ 4 (num 0)],
  over one direct .eq fun c => [.if_ 2 (.existsOne n%"x" (var n%"xs") c) [.return_ 3 (var n%"x")] [], .return_ 4 (num 0)],
  over the direct .gt fun c => [.return_ 2 (.find n%"x" (var n%"xs") c)]]

def program : Machine.Program :=
  lower { algs := .ofEntries ((searches true n%"Any" n%"All" n%"One" n%"The" ++
      searches false n%"AnyByCalls" n%"AllByCalls" n%"OneByCalls" n%"TheByCalls" ++
      [asOperation n%"Greater" .gt, asOperation n%"Same" .eq]).map fun a => (a.id, a)) } PrimTest.parser

/-- What an algorithm returns for each of these numbers; *none* where an assertion fails. -/
def results (main : Name) : List (Option Int) :=
  ([0, 3, 4, 5, 7, 8, 9] : List Int).map fun n => match outcomeOf program 1000 main [n] with
    | .returns r _ _ => some r
    | _ => none

/-- spec 011 FR2, FR4: a search finds the first element for which the condition holds, "exactly one" is neither none nor two, and the
alias has the element afterwards. A search in one step and a loop with calls agree. -/
theorem searches_in_one_step_and_in_loops :
    results n%"Any" = [some 3, some 5, some 5, some 8, some 8, some 0, some 0] ∧
    results n%"All" = [some 1, some 0, some 0, some 0, some 0, some 0, some 0] ∧
    results n%"One" = [some 0, some 3, some 0, some 0, some 0, some 8, some 0] ∧
    results n%"The" = [some 3, some 5, some 5, some 8, some 8, none, none] ∧
    results n%"AnyByCalls" = results n%"Any" ∧ results n%"AllByCalls" = results n%"All" ∧
    results n%"OneByCalls" = results n%"One" ∧ results n%"TheByCalls" = results n%"The" := by
  decide +kernel

/-- spec 011 FR4: how many steps a search over four elements takes, in one step and in a loop. -/
example : (outcomeOf program 1000 n%"All" [0], outcomeOf program 1000 n%"AllByCalls" [0]) =
    (.returns 1 4 0, .returns 1 34 0) := by decide +kernel

/-! ## Loops that ask one question

The same loop two ways. When its body is one question, and notes, lowering has `nextSuch` for it (`Lower.eachSuch`). With a second step in the body it
takes the elements one by one (`Lower.eachLeft`). -/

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
with "Break" and "Continue" in it, with no elements, and with more of them than one step looks at. The alias has the last element afterwards. -/
theorem loops_with_one_question :
    kinds ones = (5, 0) ∧ kinds others = (0, 5) ∧
    (((ones.take 4).zip others).all fun (a, b) => ([6, 7, 12, 720] : List Int).all fun n => decide (endOf a n = endOf b n)) = true ∧
    ones.map (endOf · 12) = [some 160010, some 2, some 30003, some 0, some 281100] ∧ endOf n%"b5" 12 = some 281100 := by
  decide +kernel

/-- spec 011 FR4: how many steps they take. Over 1,100 elements, of which six divide 12, the question takes a step for each of the six and two for
the others, since one step looks at `mostInAStep` of them. -/
example : ([n%"a1", n%"b1", n%"a5", n%"b5"].map fun id => match outcomeOf loopsProgram 100000 id [12] with | .returns _ k _ => k | _ => 0) =
    [21, 51, 25, 4412] := by decide +kernel

/-! ## Wrong ways to look for the next element -/

/-- A way to look for the next element for which a condition holds: a stand-in for `seekNext`. -/
abbrev Way := (E : Env (model .v8)) → Test → (x r most : Nat) → Locals (model .v8) → (model .v8).Store → Res (model .v8) (Sought × Locals (model .v8))

/-- `Lower.each_does`, for some way to look and a loop at a position of a program. -/
def Does (f : Way) : Prop :=
  ∀ (P : Machine.Program) (a : AlgId) (pc : Nat) (p d : Notation.StepPath) (x r : Nat) (t : Test) (yes : List Lower.Op),
    Lower.Has P a pc (Lower.eachLeft p x r (Lower.asked d t yes)) → ∀ cx ag dst below (most : Nat) L σ, match f ⟨P, below, cx, ag⟩ t x r most L σ with
      | .ok (.found, L') σ' => ∃ k, GoesTo P (host .v8) cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + 2) L' dst :: below) σ'
      | .ok (.nothing, L') σ' => ∃ k, GoesTo P (host .v8) cx ag k (.alg a pc L dst :: below) σ (.alg a (pc + 3 + yes.length) L' dst :: below) σ'
      | .ok (.more, L') σ' => ∃ k, GoesTo P (host .v8) cx ag k (.alg a pc L dst :: below) σ (.alg a pc L' dst :: below) σ'
      | .fail _ _ => True

theorem seekNext_does : Does seekNext := fun P a pc p d x r t yes hc cx ag dst below most L σ => by
  have h := Lower.each_does (host .v8) hc cx ag dst below most L σ
  revert h
  cases seekNext ⟨P, below, cx, ag⟩ t x r most L σ with
  | ok o σ' => obtain ⟨o, L'⟩ := o; cases o <;> exact id
  | fail => exact fun _ => trivial

/-- "For each _x_, if _x_ > 5, set _s_ to _s_ + _x_", and then "Return 10 × _s_ + _x_": the elements that are left are in the local 0, _x_ in 1 and
_s_ in 2. -/
def greater : Test := .compare .gt (.var 1) (.lit (.math 5 1))
def add : List Lower.Op := [.line ⟨3, .eval 2 (.prim .add [.var 2, .var 1])⟩]
def lines : List Line := Lower.linesOf (Lower.eachLeft 1 1 0 (Lower.asked 2 greater add)) ++
  [⟨4, .ret (.prim .add [.prim .mul [.lit (.math 10 1), .var 2], .var 1])⟩]

def tiny : Machine.Program where
  defs := .node n%"Tiny" [(n%"Tiny", .proc { id := n%"Tiny", size := 3, code := lines.toArray })] .leaf .leaf
  parser := PrimTest.parser

theorem tiny_has_the_loop : Lower.Has tiny n%"Tiny" 0 (Lower.eachLeft 1 1 0 (Lower.asked 2 greater add)) := fun i l hl => by
  rw [Nat.zero_add]
  match i, hl with
  | 0, hl | 1, hl | 2, hl | 3, hl => cases hl; rfl
  | n + 4, hl => exact nomatch hl

/-- The locals with these elements left, and with _x_ and _s_. -/
def locals (left : List Int) (x s : Int) : Locals (model .v8) := ⟨[.rest (left.map fun n => .math (.int n)), .math (.int x), .math (.int s)]⟩

/-- A run from the instruction `pc` on, with these locals, `m` steps after the start. -/
def runFrom (n pc : Nat) (L : Locals (model .v8)) (m : Nat) : RunResult (model .v8) (host .v8) :=
  run n tiny (host .v8) ⟨[.alg n%"Tiny" pc L 0], [], 0, (model .v8).empty, (0 : Nat), m⟩ []

/-- What a run ends with. -/
def valueOf : RunResult (model .v8) (host .v8) → Option (Value (model .v8))
  | .done v .. => some v
  | _ => none

/-- A run comes to one end, so from every place on its way it comes to that one. -/
theorem same_end {k pc : Nat} {L L' : Locals (model .v8)} {v w : Value (model .v8)}
    (h : GoesTo tiny (host .v8) [] 0 k [.alg n%"Tiny" 0 L 0] (model .v8).empty [.alg n%"Tiny" pc L' 0] (model .v8).empty)
    (h₁ : valueOf (runFrom 100 0 L 0) = some v) (h₂ : ∀ m, valueOf (runFrom 100 pc L' m) = some w) : v = w := by
  have ended : ∀ {r : RunResult (model .v8) (host .v8)} {u}, valueOf r = some u → r.ended = true := fun {r u} h => by
    cases r <;> first | rfl | exact nomatch h
  have later : runFrom (k + 100) 0 L 0 = runFrom 100 pc L' (0 + k) := h (0 : Nat) 0 100 []
  have same : runFrom (k + 100) 0 L 0 = runFrom 100 0 L 0 :=
    run_budget (by rw [show run _ _ _ _ _ = runFrom (k + 100) 0 L 0 from rfl, later]; exact ended (h₂ _)) (ended h₁)
  exact Option.some.inj (h₁.symm.trans ((congrArg valueOf (same.symm.trans later)).trans (h₂ _)))

/-- Goes past the first element for which the condition holds, to the second one. -/
def skipsOne : Way := fun E t x r most L σ => match seekNext E t x r most L σ with
  | .ok (.found, L) σ => seekNext E t x r most L σ
  | o => o

/-- Says that there is none when only those that one step looks at have none. -/
def stopsEarly : Way := fun E t x r most L σ => match seekNext E t x r most L σ with
  | .ok (.more, L) σ => .ok (.nothing, L) σ
  | o => o

/-- Leaves the element that it found among those that are left. -/
def keepsIt : Way := fun E t x r most L σ => match seekNext E t x r most L σ with
  | .ok (.found, L) σ => match local? L r with
    | .rest vs => .ok (.found, setLocal L r (.rest (local? L x :: vs))) σ
    | _ => .ok (.found, L) σ
  | o => o

/-- spec 011 FR4, spec 005 FR13: what `such_is_each` rests on refuses ways to look for the next element that miss one, that stop before the end, or
that find the same one again. For 3, 8, 1, 9 the algorithm returns 179. -/
theorem not_does : ¬ Does skipsOne ∧ ¬ Does stopsEarly ∧ ¬ Does keepsIt := by
  let L := locals [3, 8, 1, 9] 0 0
  let σ := (model .v8).empty
  have start : valueOf (runFrom 100 0 L 0) = some (.math (.int 179)) := by rfl
  have way : ∀ {f : Way}, Does f → ∀ most, _ := fun {f} h most => h tiny n%"Tiny" 0 1 2 1 0 greater add tiny_has_the_loop [] 0 0 [] most L σ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, h⟩ : ∃ k, GoesTo tiny (host .v8) [] 0 k [.alg n%"Tiny" 0 L 0] σ [.alg n%"Tiny" 2 (locals [] 9 0) 0] σ := way h 9
    exact absurd (same_end h start (w := .math (.int 99)) fun _ => rfl) (by decide)
  · obtain ⟨k, h⟩ : ∃ k, GoesTo tiny (host .v8) [] 0 k [.alg n%"Tiny" 0 L 0] σ [.alg n%"Tiny" 4 (locals [8, 1, 9] 3 0) 0] σ := way h 1
    exact absurd (same_end h start (w := .math (.int 3)) fun _ => rfl) (by decide)
  · obtain ⟨k, h⟩ : ∃ k, GoesTo tiny (host .v8) [] 0 k [.alg n%"Tiny" 0 L 0] σ [.alg n%"Tiny" 2 (locals [8, 1, 9] 8 0) 0] σ := way h 9
    exact absurd (same_end h start (w := .math (.int 259)) fun _ => rfl) (by decide)

end EcmaEngine.SearchTest

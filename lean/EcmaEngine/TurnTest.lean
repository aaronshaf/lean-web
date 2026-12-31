import EcmaEngine.VariableTest

/-!
# The turns of a loop, both ways

The kernel makes the variables of a loop's next turn, compares two Numbers and adds them, and goes over the code points of a String: with the functions that know the answer, and with the steps
of ES2026 alone. Then come functions that would be simpler and that the steps refute (spec 005 FR13): one turn that goes on with the variables of the one before, one that forgets the list
of resources that the texts after ES2026 have, a comparison that says *false* for *NaN*, a sum of the mathematical values, and a code point for each code unit.
-/

namespace EcmaEngine.TurnTest

open Ecma Ecma.Machine KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.VariableTest (M scopes called)

/-! ## Variables -/

/-- The inner Environment Record of `scopes` is that of a turn, with `y`, which is 5. Here is the List of its names, with the store. -/
def names (ns : List Utf16) : Ref × M.Store := match Prim.newList (M := M) (ns.map fun n => .str (M.strLit n)) scopes.1 with
  | .ok (.list r) σ => (r, σ)
  | _ => (0, scopes.1)

/-- The integer that the variable `name` has in an Environment Record. -/
def valueIn (σ : M.Store) (r : Ref) (name : Utf16) : Option Int := match M.binding σ r (M.strLit name) with
  | some (.direct ⟨.num x, _⟩ true false false) => Prim.intOfNum x
  | _ => none

/-- What the execution context goes on with: the Environment Record, the variable `y` in it and in the one before after `y` has got the value 7, what is around it, and whether it has a list
of resources without elements. -/
structure Turn where
  record : Option Ref
  value : Option Int
  before : Option Int
  outer : Option Ref
  hasResources : Bool
deriving DecidableEq

def turnOf (σ : M.Store) : Turn := match M.field σ scopes.2.2.2.2 n%"LexicalEnvironment" with
  | .record r =>
    let σ' := M.setBinding σ r (M.strLit u%"y") (.direct (.num (M.numOf (.int 7))) true false false)
    ⟨some r, valueIn σ r u%"y", valueIn σ' scopes.2.1 u%"y", match M.field σ r n%"OuterEnv" with | .record o => some o | _ => none,
      match M.field σ r n%"DisposableResourceStack" with | .list l => (M.elems σ l).isEmpty | _ => false⟩
  | _ => ⟨none, none, none, none, false⟩

/-- The next turn of a loop with the variable `y`. -/
def turned (P : Machine.Program) : Option (Turn × Nat) :=
  called P n%"CreatePerIterationEnvironment" [.list (names [u%"y"]).1] (names [u%"y"]).2 fun _ σ => turnOf σ

set_option maxRecDepth 100000

/-- spec 011 FR4, FR14 (§14.7.4.4): the variables of the next turn are made in two steps and in many, at the same address: `y` is 5 there, and a write to it leaves the one before alone. -/
theorem turned_both_ways : (turned Es2026).map (·.2) = some 2 ∧ (turned Es2026).map (·.1) = (turned Es2026.plain).map (·.1) ∧
    ((turned Es2026).all fun p => p.1.record != some scopes.2.1 && p.1 == { p.1 with value := some 5, before := some 5, outer := some scopes.2.2.1, hasResources := false }) = true ∧
    ((turned Es2026.plain).all fun p => Nat.blt 20 p.2) = true := by decide +kernel

/-- spec 011 FR4, FR14: the same for the texts after ES2026, where the new Environment Record has a list of resources besides. -/
theorem turned_both_ways_in_later_texts : (turned Later).map (·.2) = some 2 ∧ (turned Later).map (·.1) = (turned Later.plain).map (·.1) ∧
    ((turned Later).all fun p => p.1 == { p.1 with value := some 5, before := some 5, outer := some scopes.2.2.1, hasResources := true }) = true := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: going on with the Environment Record that is there would give a closure of this turn the variable of the next one: the steps make another one. -/
theorem not_the_same_variables : (turned Es2026.plain).map (·.1.record) ≠ some (turnOf scopes.1).record ∧ (turnOf scopes.1).before = some 7 := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: with the texts after ES2026 a new Environment Record that has none of their list is not what the steps leave. -/
theorem not_without_resources : (turned Later.plain).map (·.1.hasResources) = some true ∧
    (turnOf (startTurn Es2026 (names [u%"y"]).2 scopes.2.2.2.2 scopes.2.2.1 [(M.strLit u%"y", .num (M.numOf (.int 5)))])).hasResources = false := by decide +kernel

/-! ## Numbers -/

/-- *NaN*, the infinities, the zeros, and some others. -/
def numbers : List M.Number := [M.numNaN, M.numOf .posInf, M.numOf .negInf, M.numOf (.int 0), M.numNegZero, M.numOf (.int 1), M.numOf (.int (-3)), M.numOf (Prim.ratio 1 3), M.numOf (.int (2 ^ 1023))]

def pairs : List (M.Number × M.Number) := numbers.flatMap fun x => numbers.map fun y => (x, y)

/-- What an operation says of each pair. -/
def saysOf (P : Machine.Program) (a : AlgId) (more : List (Value M)) (ps : List (M.Number × M.Number)) : List (Option (Value M)) :=
  ps.map fun (x, y) => (called P a ([.num x, .num y] ++ more) scopes.1 (steps := 200) fun v _ => v).map (·.1)

def same : List (Option (Value M)) → List (Option (Value M)) → Bool
  | [], [] => true
  | some v :: vs, some w :: ws => isSame v w && same vs ws
  | _, _ => false

/-- spec 011 FR4, FR14 (§7.2.12, §6.1.6.1.12, §6.1.6.1.7): `x < y` and `x + y` are the same both ways, for 81 pairs of Numbers. -/
theorem calculated_both_ways : same (saysOf Es2026 n%"IsLessThan" [.bool true] pairs) (saysOf Es2026.plain n%"IsLessThan" [.bool true] pairs) = true ∧
    same (saysOf Es2026 n%"Number::add" [] pairs) (saysOf Es2026.plain n%"Number::add" [] pairs) = true := by decide +kernel

/-- spec 005 FR13, spec 011 FR3 (§6.1.6.1): the laws of a model refuse two Numbers with one value, as where *-0*𝔽 is only another *+0*𝔽: which of them a sum is could not be told then. -/
theorem laws_refuse_two_numbers_with_one_value : ¬ Laws { ops .v8 with numView := fun x => match x.view with | .negZero => .real 0 | v => v } := fun h =>
  absurd (h.numView_inj (.zero true) (.zero false) (by decide +kernel)) (by decide +kernel)

/-- spec 011 FR4, spec 005 FR13: a comparison with *NaN* is *undefined* and not *false*: `x <= y` is *true* when `y < x` is *false* (§13.10.1), and has to tell the two apart. -/
theorem not_false_for_nan : (saysOf Es2026.plain n%"IsLessThan" [.bool true] [(M.numNaN, M.numOf (.int 1))]).map (·.map fun v => match v with | .completion _ .undefined _ => true | _ => false) = [some true] ∧
    M.numLt M.numNaN (M.numOf (.int 1)) = false := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: *-0*𝔽 + *-0*𝔽 is *-0*𝔽, and the Number for ℝ(*-0*𝔽) + ℝ(*-0*𝔽) is *+0*𝔽. -/
theorem not_the_number_of_the_sum : same (saysOf Es2026.plain n%"Number::add" [] [(M.numNegZero, M.numNegZero)]) [some (.num M.numNegZero)] = true ∧
    M.numIs (M.numOf (.int 0)) M.numNegZero = false := by decide +kernel

/-! ## Code points -/

/-- 😀, which is two code units, between two letters, and a half of one at the end. -/
def text : M.Str := M.strOfUnits [0x61, 0xD83D, 0xDE00, 0x62, 0xD83D]

/-- The code points that StringToCodePoints makes a List of. -/
def pointsOf (P : Machine.Program) (s : M.Str) : Option (Option (List Nat) × Nat) :=
  called P n%"StringToCodePoints" [.str s] scopes.1 fun v σ => match v with | .list r => Prim.unitsOfVals (M.elems σ r) | _ => none

/-- Where the code point number `n` begins, by GetStringIndex. -/
def indexOf (P : Machine.Program) (s : M.Str) (n : Nat) : Option (Option Int × Nat) :=
  called P n%"GetStringIndex" [.str s, Prim.nat n] scopes.1 fun v _ => match v with | .math (.int n) => some n | _ => none

/-- spec 011 FR4, FR14 (§11.1.5, §22.2.7.5): a String's code points, and where each one begins, both ways. -/
theorem points_both_ways : pointsOf Es2026 text = some (some [0x61, 0x1F600, 0x62, 0xD83D], 2) ∧ (pointsOf Es2026.plain text).map (·.1) = some (some [0x61, 0x1F600, 0x62, 0xD83D]) ∧
    (List.range 6).map (indexOf Es2026 text) = [0, 1, 3, 4, 5, 5].map (fun n => some (some n, 2)) ∧
    (List.range 6).map (fun n => (indexOf Es2026.plain text n).map (·.1)) = [0, 1, 3, 4, 5, 5].map (fun n => some (some n)) := by decide +kernel

/-- spec 011 FR4, spec 005 FR13: there isn't a code point for each code unit, and the third one isn't at the code unit 2. -/
theorem not_a_point_for_each_unit : (pointsOf Es2026.plain text).map (·.1) ≠ some (some (M.strUnits text)) ∧ (indexOf Es2026.plain text 2).map (·.1) ≠ some (some 2) := by decide +kernel

end EcmaEngine.TurnTest

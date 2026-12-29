import Ecma.Lower.LoopCorrect
import EcmaEngine.PrimTest

/-!
# Wrong ways to look for the next element

`Lower.each_does` says that one step of `nextSuch` does what the loop does, and `seekNext` is how it looks for the next element for which a condition
holds. Three other ways to look are refused here.
-/

namespace EcmaEngine.SeekTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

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

end EcmaEngine.SeekTest

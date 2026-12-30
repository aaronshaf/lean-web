import Shaders.Wgsl.Gen.Analyses
import Shaders.Wgsl.Term

/-!
# How control flow leaves a statement

WGSL §9.7: “Behavior analysis maps each statement to the set of possible ways execution proceeds after evaluation of the statement completes.” The rules
are those of the text's table.
-/

namespace Shaders.Wgsl

/-- What a rule is asked about: the behaviors of the parts of a statement by their names, those of a list of parts, and those that premises gave a name. -/
structure BehaviorQuery where
  parts : List (String × List Behavior)
  each : List (List Behavior) := []
  /-- Those of the statement itself. -/
  whole : List Behavior := []
  names : List (String × List Behavior) := []

namespace BehaviorQuery

def join (a b : List Behavior) : List Behavior := a ++ b.filter (!a.contains ·)

/-- The behaviors that a rule writes. -/
def value (q : BehaviorQuery) : BehaviorSet → List Behavior
  | .of behaviors => behaviors
  | .named name => (q.names.lookup name).getD []
  | .all _ => q.each.foldl join []
  | .part name => (q.parts.lookup name).getD []
  | .whole => q.whole
  | .union a b => join (q.value a) (q.value b)
  | .without a b => (q.value a).filter (!b.contains ·)

private def isSame (a b : List Behavior) : Bool := a.all b.contains && b.all a.contains

/-- Whether a premise holds, with the names that it gives. -/
def ask (q : BehaviorQuery) : BehaviorPremise → Option BehaviorQuery
  | .names part name => (q.parts.lookup part).map fun b => { q with names := (name, b) :: q.names }
  | .namesAll _ _ => some q
  | .has behavior set is => if (q.value set).contains behavior = is then some q else none
  | .is set behaviors is => if isSame (q.value set) behaviors = is then some q else none
  | .either set a b => if isSame (q.value set) a ∨ isSame (q.value set) b then some q else none
  | .meets set behaviors is => if (q.value set).any behaviors.contains = is then some q else none

/-- Whether all premises of a rule hold. -/
def holds (q : BehaviorQuery) (premises : List BehaviorPremise) : Bool := (premises.foldlM ask q).isSome

end BehaviorQuery

/-- The behaviors of a statement of this form with these parts, if a rule applies. “Behavior analysis must be able to determine a non-empty behavior for each statement, and function.”, so there is none
for `loop { }`, also where no control flow gets to it. -/
def behaviorOf (form : Statement) (parts : List (String × List Behavior)) (each : List (List Behavior) := []) : Option (List Behavior) :=
  (Gen.behaviors.findSome? fun rule =>
    if rule.statement ≠ form then none
    else (rule.premises.foldlM BehaviorQuery.ask { parts, each }).map (·.value rule.result)).filter (!·.isEmpty)

/-- The behaviors of a `continuing` with the `break if` at its end, if it has one. -/
def behaviorOfContinuing (body : Option (List Behavior)) (breakIf : Option Term) : Option (List Behavior) := match breakIf with
  | none => body
  | some _ => do behaviorOf .sequence [("s1", ← body), ("s2", ← behaviorOf .breakIf [])]

mutual
/-- The behaviors of a statement; none if it is not valid. -/
def Command.behavior : Command → Option (List Behavior)
  | .declare _ _ none => behaviorOf .declare []
  | .declare _ _ (some _) => behaviorOf .declareWith []
  | .bind _ _ => behaviorOf .declareLet []
  | .assign _ _ | .update _ _ _ _ => behaviorOf .assign []
  | .phony _ => behaviorOf .phony []
  -- “Each built-in function has a behavior of {Next}.” That of a user-defined function is the same: “a function behavior is always one of {}, or {Next}”,
  -- and “Behavior analysis must be able to determine a non-empty behavior for each statement, and function.”
  | .call _ => behaviorOf .call [("f", [.next])]
  -- “if statements without an else branch are treated as if they had an empty else branch”.
  | .«if» _ yes no => do behaviorOf .«if» [("s1", ← behaviorOfAll yes), ("s2", ← behaviorOfAll no)]
  | .switch _ cases => do behaviorOf .switch [] (← behaviorsOfCases cases)
  -- “loop {s} is treated as loop {s continuing {}}”.
  | .loop body continuing breakIf => do
    behaviorOf .loop [("s1", ← behaviorOfAll body), ("s2", ← behaviorOfContinuing (behaviorOfAll continuing) breakIf)]
  | .block body => do behaviorOf .compound [("s", ← behaviorOfAll body)]
  | .«break» => behaviorOf .«break» []
  | .«continue» => behaviorOf .«continue» []
  | .«return» none => behaviorOf .«return» []
  | .«return» (some _) => behaviorOf .returnValue []
  | .discard => behaviorOf .discard []

def behaviorOfAll : List Command → Option (List Behavior)
  | [] => behaviorOf .empty []
  | c :: rest => do behaviorOf .sequence [("s1", ← c.behavior), ("s2", ← behaviorOfAll rest)]

def behaviorsOfCases : List Case → Option (List (List Behavior))
  | [] => some []
  | .mk _ body :: rest => do return (← behaviorOfAll body) :: (← behaviorsOfCases rest)
end

/-- “Its body must be a valid statement by these rules. If the function has a return type, the behavior of its body must be {Return}. Otherwise, the behavior
of its body must be a subset of {Next, Return}.” -/
def Routine.hasValidBehavior (f : Routine) : Bool := match behaviorOfAll f.body with
  | none => false
  | some all => if f.returns.isSome then all.all (· = .«return») else all.all fun b => b = .next || b = .«return»

end Shaders.Wgsl

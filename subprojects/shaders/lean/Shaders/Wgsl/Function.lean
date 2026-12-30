import Shaders.Wgsl.Rule

/-!
# Built-in functions

The forms of the declarations of WGSL §17, and of what §15.7.4.1 says of their accuracy.
-/

namespace Shaders.Wgsl

/-- The attributes of a declaration. -/
structure FunctionAttributes where
  /-- `@const`: it can be used in const-expressions (§12.5). -/
  isConst : Bool
  /-- `@must_use`: its value has to be used (§12.12). -/
  mustUse : Bool
deriving DecidableEq, Repr

/-- What stands between `<` and `>` behind the name of a function. -/
inductive TemplateParameter where
  | type (is : Ty)
  /-- A name that stands for a number. -/
  | count (name : String)
deriving DecidableEq, Repr

/-- A formal parameter, or the points that stand for those between two. -/
inductive FormalParameter where
  | one (name : String) (type : Ty)
  | more
deriving DecidableEq, Repr

/-- `@const @must_use fn max(e1: T, e2: T) -> T` -/
structure Signature where
  attributes : FunctionAttributes
  name : String
  template : List TemplateParameter
  parameters : List FormalParameter
  returns : Option Ty
deriving DecidableEq, Repr

/-- An end of an interval of extended real numbers. -/
inductive End where
  /-- `[−1, …` -/
  | at (n : Int)
  /-- An infinity that is in the interval: `… , +∞]`. -/
  | infinity
  /-- An infinity that is not in it: `(−∞, …`. -/
  | beforeInfinity
deriving DecidableEq, Repr

/-- The arguments that a function is defined for. -/
inductive Domain where
  /-- The numbers between two ends. -/
  | interval (low high : End)
  /-- The text describes them, and nobody has read that yet. -/
  | described
deriving DecidableEq, Repr

/-- A built-in function: the ways to call it that one table has, and what the names in them stand for. -/
structure Function where
  signatures : List Signature
  premises : List Premise
  domain : Option Domain
  /-- The members of the structure that it returns, where one stands beside its declaration. -/
  members : List (String × Ty) := []
deriving Repr

/-! ## Accuracy (§15.7.4.1) -/

/-- The arguments that a bound is for. -/
inductive ArgumentRange where
  /-- `|x|` is between two numbers. -/
  | magnitude (name : String) (low high : Rat)
  /-- The same, and another argument is finite and normal. -/
  | magnitudeOfNormal (name : String) (low high : Rat) (normal : String)
  | inside (name : String) (low high : Rat)
  | outside (name : String) (low high : Rat)
  /-- `x` is between -π and π. -/
  | withinPi
deriving Repr

/-- The invocations of a subgroup that a value is made of. -/
inductive Reduced where
  | all
  /-- Those with a smaller number than this one. -/
  | before
  /-- Those and this one. -/
  | upTo
deriving DecidableEq, Repr

inductive Reduction where
  | sum
  | product
  | max
  | min
deriving DecidableEq, Repr

/-- The arguments for which a result is rounded correctly. -/
inductive RoundedWhen where
  | zeroOrNormal
deriving DecidableEq, Repr

/-- How close a result is to the exact one. Expressions are WGSL's, in the names of the arguments. -/
inductive Accuracy where
  /-- “Correct result”. -/
  | exact
  /-- “Correctly rounded”: up or down. -/
  | rounded
  | roundedWhen (is : RoundedWhen)
  /-- Within this many units in the last place. -/
  | ulp (n : Rat)
  /-- Within `a + b * |x|` units in the last place. -/
  | ulpOf (a b : Nat)
  /-- Within this much. -/
  | absolute (error : Rat)
  | when (range : ArgumentRange) (accuracy : Accuracy)
  /-- “Infinite ULP”: any result. -/
  | any
  | worse (all : List Accuracy)
  /-- As accurate as an expression. -/
  | inherited (expression : String)
  /-- The same, with names for some of its parts. -/
  | inheritedWhere (expression : String) (definitions : List String)
  /-- The same, but 0 when a condition holds. -/
  | inheritedUnless (expression definition condition : String)
  /-- One expression for vectors, and one for scalars. -/
  | inheritedByShape (vector scalar : String)
  /-- For each pair of different indices. -/
  | inheritedByIndex (expression first second : String)
  /-- A sum of such terms, in any order. -/
  | inheritedSum (term : String)
  | reduced (by_ : Reduction) (of : Reduced)
  /-- The exact result is rounded, and what is made of that is exact. -/
  | roundedIntermediate
  /-- Of two subnormal arguments the result can be either. -/
  | eitherOfSubnormal
  /-- The exact result can also be the one in the middle of the three. -/
  | median (expression : String)
  /-- With subnormal arguments the result can be any of them. -/
  | anySubnormal
  | notApplicable
deriving Repr

end Shaders.Wgsl

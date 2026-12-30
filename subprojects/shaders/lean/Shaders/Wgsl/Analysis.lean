import Shaders.Wgsl.Gen.Names

/-!
# Behaviors and uniformity

The forms of the rules of WGSL §9.7.1 and §15.2, which say how the control flow of a function goes and where it is the same for all
invocations. The rules name the parts of a statement or an expression: `s1`, `e`; and the nodes of the graph that they make: `CF1`, `V`.
-/

namespace Shaders.Wgsl

/-- What can happen after a statement (§9.7). -/
inductive Behavior where
  | next
  | «break»
  | «continue»
  | «return»
deriving DecidableEq, Repr

/-- The forms of statements that the rules tell apart. -/
inductive Statement where
  | empty
  /-- `{s}` -/
  | compound
  /-- `s1 s2` -/
  | sequence
  /-- `var x: T;` -/
  | declare
  /-- `let x = e;` -/
  | declareLet
  /-- `var x = e;` -/
  | declareWith
  /-- `x = e;` -/
  | assign
  /-- `_ = e;` -/
  | phony
  /-- `f();` -/
  | callWithout
  /-- `f(e1, ..., en);` -/
  | call
  | «return»
  /-- `return e;` -/
  | returnValue
  | discard
  | «break»
  /-- `break if e;` -/
  | breakIf
  | «continue»
  /-- `const_assert e;` -/
  | constAssert
  /-- `if e s1 else s2` -/
  | «if»
  /-- `loop {s1 continuing {s2}}` -/
  | loop
  /-- `loop {s1}` -/
  | loopWithout
  /-- `switch e {case c1: s1 ... case cn: sn}` -/
  | switch
deriving DecidableEq, Repr

/-- A set of behaviors. -/
inductive BehaviorSet where
  /-- These. -/
  | of (behaviors : List Behavior)
  /-- What a premise gives a name. -/
  | named (name : String)
  /-- All that begin like this: `B1 ∪ ... ∪ Bn`. -/
  | all (name : String)
  /-- The behaviors of a part of the statement. -/
  | part (statement : String)
  /-- Those of the statement itself. -/
  | whole
  | union (first second : BehaviorSet)
  | without (set : BehaviorSet) (behaviors : List Behavior)
deriving DecidableEq, Repr

inductive BehaviorPremise where
  /-- The behaviors of a part have a name. -/
  | names (part name : String)
  | namesAll (parts names : String)
  /-- Whether a behavior is in a set. -/
  | has (behavior : Behavior) (set : BehaviorSet) (is : Bool)
  /-- Whether a set is this one. -/
  | is (set : BehaviorSet) (behaviors : List Behavior) (is : Bool)
  /-- A set is one of two. -/
  | either (set : BehaviorSet) (first second : List Behavior)
  /-- Whether one of these is in a set. -/
  | meets (set : BehaviorSet) (behaviors : List Behavior) (is : Bool)
deriving DecidableEq, Repr

structure BehaviorRule where
  statement : Statement
  premises : List BehaviorPremise
  result : BehaviorSet
deriving DecidableEq, Repr

/-! ## Uniformity (§15.2) -/

/-- What a function asks of the control flow at its calls (§15.2.3). -/
inductive CallSiteTag where
  /-- `name` stands for one of the severities. -/
  | requiredToBeUniform (name : String) (severities : List Severity)
  | noRestriction
deriving DecidableEq, Repr

inductive FunctionTag where
  | returnValueMayBeNonUniform
  | noRestriction
deriving DecidableEq, Repr

inductive ParameterTag where
  | requiredToBeUniform (name : String) (severities : List Severity)
  | contentsRequiredToBeUniform (name : String) (severities : List Severity)
  | noRestriction
deriving DecidableEq, Repr

inductive ParameterReturnTag where
  | contentsRequiredToBeUniform
  | noRestriction
deriving DecidableEq, Repr

inductive PointerParameterTag where
  | mayBeNonUniform
  | noRestriction
deriving DecidableEq, Repr

/-- What an assignment writes to (§15.2.4). -/
inductive Target where
  | fullReference
  | partialReference
  | fullSwizzle
  | partialSwizzle
deriving DecidableEq, Repr

/-- The value of a variable at a place (§15.2.5). -/
inductive ValueNode where
  /-- `Vin(s)`: before a statement. -/
  | into (statement : String)
  /-- `Vout(s)`: after it. -/
  | out (statement : String)
  /-- `V(e)`: the value of an expression, and `V(0)` the zero value. -/
  | of (expression : String)
deriving DecidableEq, Repr

/-- When there is an edge to a value. -/
inductive EdgePremise where
  | always
  | when (premise : BehaviorPremise)
  /-- For every statement in a part that does nothing but go to another one. -/
  | leaving (behavior : Behavior) (part to : String)
  /-- For every part whose behaviors include one of these. -/
  | ending (behaviors : List Behavior)
deriving DecidableEq, Repr

/-- The values that the value of a variable comes from. -/
structure AssignedValue where
  statement : Statement × Option Target × List BehaviorPremise
  result : ValueNode
  sources : List (ValueNode × EdgePremise)
deriving DecidableEq, Repr

/-- The parts of a statement or an expression that a rule looks at first, and the nodes that this gives. -/
inductive Analysis where
  /-- `(CF, s) => CF1`: `part` with the control flow `flow` gives `result`. -/
  | of (flow part result : String)
  /-- The same for the left side of an assignment. -/
  | ofLeft (flow part result : String)
  /-- For every part whose name begins like this. -/
  | ofEach (flow parts results : String)
  /-- The analysis of a call (§15.2.7), of the left side of an assignment if it says so. -/
  | ofCall (isLeft : Bool)
  /-- The node of the variable's value before the statement. -/
  | valueBefore (result : String)
  /-- The node of the variable's value after the statement. -/
  | valueAfter (result : String)
  /-- The node of what the identifier stands for. -/
  | nodeOf (result : String)
deriving DecidableEq, Repr

/-- Edges from one node to several. -/
structure Edge where
  source : String
  targets : List String
  when : List BehaviorPremise := []
  /-- For every part, or for every pointer parameter, whose number is `i`. -/
  each : Bool := false
deriving DecidableEq, Repr

/-- Where an identifier is used as the root of a view of memory, and whether the value is loaded there. -/
inductive Root where
  | memoryView (isLoaded : Bool)
  | swizzleView (isLoaded : Bool)
deriving DecidableEq, Repr

inductive VariableScope where
  | function
  | module
deriving DecidableEq, Repr

/-- The forms of expressions that the rules of §15.2.8 tell apart. -/
inductive Used where
  /-- `e1 || e2`, `e1 && e2` -/
  | shortCircuit (operator : String)
  | literal
  /-- A variable; one of the module can be written to. -/
  | variable (scope : VariableScope) (root : Option Root)
  /-- A pointer to `function`, as the variable that §15.2.3 makes of it. -/
  | pointerParameter (root : Root)
  /-- What a declaration with a value gives a name, or a formal parameter that is no pointer and no built-in value. -/
  | value
  /-- What a declaration with a value gives a name, or any formal parameter. -/
  | valueOrParameter
  /-- A pointer to an address space that can be written to, but for `function`. -/
  | sharedPointer (root : Root)
  | readOnlyPointer
  | builtinValue (isUniform : Bool)
  | readOnlyVariable
  | paren
  | unary
  | binary
  | member
  | swizzle
  | indirection
  | addressOf
  /-- `e2[e1]` -/
  | index
  | callWithout
  | call
deriving DecidableEq, Repr

/-- What a statement or an expression adds to the graph. `α` is what the rule is about. -/
structure UniformityRule (α : Type) where
  form : α
  /-- The nodes that it makes. -/
  nodes : List String
  analyses : List Analysis
  /-- The node that stands for the control flow after it, or for its value, and when. -/
  result : String × List BehaviorPremise
  edges : List Edge
deriving Repr

end Shaders.Wgsl

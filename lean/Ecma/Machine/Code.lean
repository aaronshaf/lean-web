import Ecma.HostOps
import Ecma.Notation.Program

/-!
# The machine's code

What `Ecma.lower` makes of the notation (spec 011 FR4). An algorithm is a list of instructions over
numbered locals. Expressions and conditions are the notation's without their calls: evaluating one is
part of a single step. Calls, changes of Records and objects, and control flow are instructions.

Every instruction carries the step of the specification it comes from, for assertions and traces
(spec 011 FR9, FR10).
-/

namespace Ecma.Machine

open Notation

/-- An expression without calls. -/
inductive Exp where
  /-- The value of a local. -/
  | var (slot : Nat)
  | lit (v : Lit)
  /-- « `items` », a new List (§6.2.2). -/
  | list (items : List Exp)
  /-- A new Record of a schema, with fields and their values in the same order (§6.2.2). -/
  | record (schema : Name) (fields : List Name) (values : List Exp)
  /-- `e.[[f]]` (§6.2.2, §6.1.7.2) -/
  | field (e : Exp) (f : Name)
  /-- `e[i]` (§6.2.2) -/
  | index (e i : Exp)
  | prim (p : Prim) (args : List Exp)
  /-- An Abstract Closure (§6.2.8): its algorithm, and the locals it captures. -/
  | closure (proc : AlgId) (captures : List Nat)
  /-- The elements of a List, for a "For each" step to go over. -/
  | elements (e : Exp)
deriving Inhabited

/-- A condition without calls. -/
inductive Test where
  | is (a b : Exp)
  | isOneOf (a : Exp) (bs : List Exp)
  | isA (a : Exp) (t : Ty)
  | compare (op : Compare) (a b : Exp)
  | not (c : Test)
  | and (cs : List Test)
  | or (cs : List Test)
  | implies (c d : Test)
  | isPresent (e : Exp)
  | hasField (e : Exp) (f : Name)
  | hasSlot (e : Exp) (f : Name)
  | hasInternalMethod (e : Exp) (m : Name)
  | contains (xs x : Exp)
  /-- Some element of `xs`, put in the local `slot`, satisfies `c`. -/
  | exists_ (slot : Nat) (xs : Exp) (c : Test)
  /-- Every element of `xs`, put in the local `slot`, satisfies `c`. -/
  | forall_ (slot : Nat) (xs : Exp) (c : Test)
  | isInstanceOf (node : Exp) (alts : List AltPattern)
  | pred (p : Pred) (args : List Exp)
deriving Inhabited

/-- What a call instruction calls. A receiver, a Parse Node or a function value is the first argument. -/
inductive Callee where
  /-- An algorithm, by name. -/
  | alg (id : AlgId)
  /-- A method of the receiver's schema (§5.2.2). -/
  | method (m : Name)
  /-- An internal method of an object (§6.1.7.2). -/
  | internalMethod (m : Name)
  /-- An Abstract Closure or an algorithm held by an alias (§6.2.8). -/
  | value
  /-- A syntax-directed operation (§5.2.3). -/
  | sdo (op : Name)
  /-- The behaviour of a built-in function object: "the result of evaluating _F_ in a manner that
  conforms to the specification of _F_" (§10.3.3). The arguments are _F_, _thisArgument_,
  _argumentsList_ and _newTarget_. -/
  | builtin
deriving DecidableEq, Repr, Inhabited

/-- One instruction. `pc`s are positions in the algorithm's code. -/
inductive Instr where
  /-- Evaluate `e` and put its value in the local `dst`. -/
  | eval (dst : Nat) (e : Exp)
  /-- "Set _r_.[[f]] to _e_" -/
  | setField (r : Exp) (f : Name) (e : Exp)
  /-- "Set _l_[_i_] to _e_" -/
  | setElem (l i e : Exp)
  | act (a : Action) (args : List Exp)
  /-- Call, and put the result in the local `dst`. -/
  | call (dst : Nat) (f : Callee) (args : List Exp)
  /-- Return the value of `e`. -/
  | ret (e : Exp)
  /-- `?` (§5.2.4.3): "Assert: _record_ is a Completion Record. If _record_ is an abrupt completion,
  return _record_. Let _result_ be _record_.[[Value]]." -/
  | returnIfAbrupt (dst : Nat) (e : Exp)
  /-- `!` (§5.2.4.3): "Assert: _record_ is a normal completion. Let _result_ be _record_.[[Value]]." -/
  | mustBeNormal (dst : Nat) (e : Exp)
  | jump (pc : Nat)
  /-- Go on when `c` holds, and otherwise go to `no`. -/
  | branch (c : Test) (no : Nat)
  /-- Take the next element out of the local `rest` and put it in `x`; go to `exit` when there is
  none. -/
  | next (x rest : Nat) (exit : Nat)
  /-- "Assert: _c_." -/
  | assert (c : Test)
deriving Inhabited

/-- An instruction and the step it comes from. -/
structure Line where
  /-- The step's place in the algorithm. -/
  «at» : StepPath
  instr : Instr
deriving Inhabited

/-- Where the values of an algorithm's first locals come from when it is called. -/
inductive ProcKind where
  /-- An operation: the arguments, in order. A receiver, a Parse Node and its children, and captured
  values are arguments. -/
  | operation
  /-- The behaviour of a built-in function (§10.3): the *this* value, NewTarget, then its parameters. -/
  | builtin
deriving DecidableEq, Repr, Inhabited

/-- An algorithm as the machine runs it. -/
structure Proc where
  id : AlgId
  kind : ProcKind := .operation
  /-- Whether it is the behaviour of a constructor (§10.3). -/
  isConstructor : Bool := false
  /-- How each parameter takes its argument (§5.2). -/
  params : List ParamMode := []
  /-- How many locals it has, parameters included. -/
  size : Nat
  /-- The local that holds the Parse Node a syntax-directed operation is applied to. -/
  node : Option Nat := none
  code : Array Line
  /-- The names of the locals, for traces; a temporary has none. -/
  names : List Name := []
deriving Inhabited

/-- A definition of a syntax-directed operation for one alternative. -/
structure Rule where
  /-- The optional symbols that must be there (true) or not (false), by position. -/
  optionals : List (Nat × Bool)
  proc : AlgId
  /-- The children the steps refer to, by position in the right-hand side: arguments after the Parse
  Node (§5.2.3: nonterminals are referenced "as if they were parameters of the algorithm"). -/
  kids : List Nat
deriving DecidableEq, Repr, Inhabited

/-- A syntax-directed operation. -/
structure SdoTable where
  rules : NameMap (List Rule)
  /-- The definition for alternatives without a rule, if the operation has one. -/
  otherwise : Option Rule := none
deriving Inhabited

/-- What an id stands for. -/
inductive Def where
  | proc (p : Proc)
  /-- Declared without steps: the host does it (spec 011 FR12). -/
  | host
deriving Inhabited

/-- A program as the machine runs it. `Ecma.lower` makes it from the notation. -/
structure Program where
  /-- Every algorithm, by id. -/
  defs : NameMap Def := .leaf
  /-- The syntax-directed operations, by name. -/
  sdos : NameMap SdoTable := .leaf
  /-- The schemas of Records, by name. -/
  schemas : NameMap Schema := .leaf
  /-- The internal methods of each kind of object, each with its algorithm (§6.1.7.2, §10). -/
  objects : NameMap (List (Name × AlgId)) := .leaf
  /-- The well-known symbols (§6.1.5.1). -/
  symbols : List Name := []
  /-- The parser (spec 015). -/
  parser : ParserOps

end Ecma.Machine

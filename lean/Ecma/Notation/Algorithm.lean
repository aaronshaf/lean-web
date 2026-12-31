import Ecma.Notation.Prim
import Ecma.Notation.Utf16

/-!
# Algorithms as data (ECMA-262 §5.2)

The steps of an algorithm, as the standard writes them: `?` and `!` stay shorthands, nested calls
stay nested, and lowering expands them (spec 011 FR4). Nothing here has a meaning by itself; the
machine gives it one.

Everything is first-order data over names and numbers, and every recursive occurrence is direct or
in a `List`, so functions on it are defined by structural recursion and reduce in the kernel
(spec 011 FR14).
-/

namespace Ecma.Notation

/-- A Number value written in an algorithm, such as `*+0*<sub>𝔽</sub>` or *NaN* (§6.1.6.1). -/
inductive NumberLit where
  | nan
  /-- +∞𝔽, or -∞𝔽 when `negative`. -/
  | infinity (negative : Bool)
  /-- *-0*𝔽 -/
  | negativeZero
  /-- The Number value for `num / den`; *+0*𝔽 is `rational 0 1`. -/
  | rational (num : Int) (den : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A value written out in an algorithm. -/
inductive Lit where
  | undefined
  | null
  | bool (b : Bool)
  /-- *"value"*, a String value. -/
  | string (s : Utf16)
  | number (n : NumberLit)
  /-- A BigInt value, *1*ℤ. -/
  | bigint (n : Int)
  /-- A mathematical value, `num / den` (§5.2.6). -/
  | math (num : Int) (den : Nat)
  /-- +∞ or -∞, an extended mathematical value (§5.2.6). -/
  | infinity (negative : Bool)
  /-- ~normal~, an enum (§6.2.1). -/
  | enum (name : Name)
  /-- %Array.prototype%, a well-known intrinsic object of the current realm (§6.1.7.4). -/
  | intrinsic (name : Name)
  /-- %Symbol.iterator%, a well-known symbol (§6.1.5.1). -/
  | symbol (name : Name)
  /-- “the code unit 0x0020 (SPACE)” (§6.1.4) -/
  | codeUnit (unit : Nat)
  /-- “the code point U+0020 (SPACE)” (§11.1) -/
  | codePoint (cp : Nat)
  /-- `typeof`: source text, as code points (§11.1). -/
  | text (codePoints : List Nat)
  /-- “the grammar symbol |Script|” (§5.1). -/
  | nonterminal (nt : Name)
  /-- “the grammar symbol |FormalParameters[+Yield, ~Await]|” (§20.2.1.1.1): bit `k` of `args` says
  whether it has the `k`-th grammatical parameter of its production (§5.1.5). -/
  | goal (nt : Name) (args : Nat)
  /-- `super`, a terminal symbol of the grammar, as code points (§5.1). -/
  | terminal (text : List Nat)
  /-- An algorithm, by its id: “the definition specified in §10.2.1” (§10.2.3). -/
  | algorithm (id : Name)
  /-- [[Prototype]], the name of a field or internal slot (§6.2.2). -/
  | field (name : Name)
deriving DecidableEq, Repr, Inhabited

/-- The kinds of values that algorithms name and that are not told by a language type, a Record's
schema or a grammar symbol. -/
inductive Kind where
  /- ## Specification values -/
  /-- “an ECMAScript language value” (§6.1) -/
  | languageValue
  /-- “a property key”: a String or a Symbol (§6.1.7) -/
  | propertyKey
  /-- “an array index” (§6.1.7) -/
  | arrayIndex
  /-- “a Private Name” (§6.2.12) -/
  | privateName
  /-- “a mathematical value” (§5.2.6) -/
  | mathematicalValue
  /-- “an integer” (§5.2.6) -/
  | integer
  /-- “a non-negative integer” (§5.2.6) -/
  | nonNegativeInteger
  /-- “a positive integer” (§5.2.6) -/
  | positiveInteger
  /-- “an integral Number” (§5.2.6) -/
  | integralNumber
  /-- “a non-negative integral Number” (§7.1.20) -/
  | nonNegativeIntegralNumber
  /-- “a non-negative finite Number” (§9.5.6) -/
  | nonNegativeFiniteNumber
  /-- “an Abstract Closure” (§6.2.8) -/
  | closure
  /-- “a Job Abstract Closure” (§9.5) -/
  | jobClosure
  /-- “an execution context” (§9.4) -/
  | executionContext
  /-- “a Data Block” (§6.2.9) -/
  | dataBlock
  /-- “a Shared Data Block” (§6.2.9) -/
  | sharedDataBlock
  /-- “a CharSet”: a mathematical set of characters and, with the `v` flag, of sequences of characters
  (§22.2.2.1). It has no identity: two with the same elements are the same. -/
  | charSet
  /-- “a byte value” (§6.2.9) -/
  | byte
  /-- “a List” (§6.2.2) -/
  | list
  /-- “a Record” (§6.2.2) -/
  | record
  /-- “a Parse Node” (§5.1.4) -/
  | parseNode
  /-- “an instance of a nonterminal”, a Parse Node (§5.1.4) -/
  | nonterminalInstance
  /-- “a grammar symbol” (§5.1) -/
  | grammarSymbol
  /-- “a nonterminal in one of the ECMAScript grammars” (§11.1.6) -/
  | nonterminal
  /-- “an internal slot name” (§6.1.7.2) -/
  | fieldName
  /-- “a code unit” (§6.1.4) -/
  | codeUnit
  /-- “a leading surrogate” (§6.1.4) -/
  | leadingSurrogate
  /-- “a trailing surrogate” (§6.1.4) -/
  | trailingSurrogate
  /-- “a code point” (§11.1) -/
  | codePoint
  /-- “ECMAScript source text”, “a sequence of Unicode code points” (§11.1) -/
  | sourceText
  /-- “a set of algorithm steps, or some other definition of a function's behaviour provided in this
  specification” (§10.3.4) -/
  | algorithmSteps
  /-- “an agent signifier” (§9.6) -/
  | agentSignifier
  /- ## Objects -/
  /-- “a function object”: it has a [[Call]] internal method (§6.1.7.2) -/
  | functionObject
  /-- “a constructor”: it has a [[Construct]] internal method (§6.1.7.2) -/
  | constructor
  /-- “an ECMAScript function object” (§10.2) -/
  | ecmaScriptFunction
  /-- “a built-in function object” (§10.3) -/
  | builtinFunction
  /-- “a bound function exotic object” (§10.4.1) -/
  | boundFunction
  /-- “an ordinary object” (§10.1) -/
  | ordinaryObject
  /-- “an extensible object” (§6.1.7.2) -/
  | extensibleObject
  /-- “an ordinary, extensible object” (§6.1.7.2) -/
  | ordinaryExtensibleObject
  /-- “an immutable prototype exotic object” (§10.4.7) -/
  | immutablePrototype
  /-- “an Array”, “an Array exotic object” (§10.4.2) -/
  | array
  /-- “a String exotic object” (§10.4.3) -/
  | stringExotic
  /-- “an arguments exotic object” (§10.4.4) -/
  | argumentsExotic
  /-- “a TypedArray” (§10.4.5) -/
  | typedArray
  /-- “a module namespace exotic object” (§10.4.6) -/
  | moduleNamespace
  /-- “a Proxy exotic object” (§10.5) -/
  | proxy
  /-- “a Promise” (§27.2) -/
  | promise
  /-- “a Generator” (§27.5) -/
  | generator
  /-- “an AsyncGenerator” (§27.6) -/
  | asyncGenerator
  /-- “an Object that conforms to the IteratorResult interface” (§27.1.1.5) -/
  | iteratorResult
  /-- “a FinalizationRegistry” (§26.2) -/
  | finalizationRegistry
deriving DecidableEq, Repr, Inhabited

/-- The kinds of Completion Record (§6.2.4). -/
inductive CompletionKind where
  | normal
  | break_
  | continue_
  | return_
  | throw_
  /-- Any kind but `normal`. -/
  | abrupt
deriving DecidableEq, Repr, Inhabited

/-- What a parameter, a result or a tested value is. -/
inductive Ty where
  /-- “anything”, or a parameter of a built-in function, which is any language value. -/
  | any
  | undefined
  | null
  | boolean
  | string
  | symbol
  | number
  | bigint
  | object
  | kind (k : Kind)
  /-- Exactly this value: ~unused~, *null*, 0. -/
  | lit (v : Lit)
  /-- A Record of a named schema: “a Property Descriptor”, “a Realm Record”. An abstract schema
  (“an Environment Record”) includes its subclasses (`Program.schemas`). -/
  | record (schema : Name)
  /-- “a Record with fields [[A]] (a T) and [[B]] (a U)” -/
  | recordWith (fields : List Name) (types : List Ty)
  /-- “a List of T” -/
  | listOf (t : Ty)
  /-- “a non-empty List of T” -/
  | nonEmptyListOf (t : Ty)
  /-- “a normal completion containing a T”; `any` when the content is not said. -/
  | completion (k : CompletionKind) (t : Ty)
  /-- “either a T or a U” -/
  | either (ts : List Ty)
  /-- “a T, but not a U” -/
  | butNot (t u : Ty)
  /-- “a |BindingIdentifier| Parse Node” -/
  | node (nt : Name)
  /-- “in the inclusive interval from `lo` to `hi`” -/
  | interval (t : Ty) (lo hi : Lit)
  /-- An error object made by this constructor: “a *SyntaxError* object”. -/
  | errorObject (constructor : Name)
  /-- An object with this internal slot: “an Object that has a [[StringData]] internal slot”. -/
  | withSlot (slot : Name)
deriving Repr, Inhabited

/-- How a parameter is declared (§5.2). -/
inductive ParamMode where
  | required
  /-- `optional _x_`, or `[ , _x_ ]` in the header of a built-in function. -/
  | optional
  /-- `..._x_`: “captures all of the arguments provided following the required and optional
  parameters into a List”. -/
  | rest
deriving DecidableEq, Repr, Inhabited

/-- One parameter of an algorithm. -/
structure Param where
  name : Name
  mode : ParamMode := .required
  type : Ty := .any
deriving Repr, Inhabited

/-- How two numeric values are compared (§5.2.6). -/
inductive Compare where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
deriving DecidableEq, Repr, Inhabited

/-- Alternatives a Parse Node is tested against, and the optional symbols the text writes out or
leaves out: `(i, true)` when child `i` (from 0) of the Parse Node must be present, `(i, false)` when
it must be absent. -/
structure AltPattern where
  /-- The alternative's id. -/
  alt : Name
  optionals : List (Nat × Bool) := []
deriving DecidableEq, Repr, Inhabited

/-- Where a step is: its number in the standard, packed in base 256, so step 3.a.ii is `0x030102`.
The part of a step on the same line (“If c, return x.”) has the digit 0: `0x0300`. -/
abbrev StepPath := Nat

mutual

/-- An expression of an algorithm step. -/
inductive Expr where
  /-- `_x_`, an alias or a parameter. -/
  | var (x : Name)
  | lit (v : Lit)
  /-- “the *this* value”, in the algorithm of a built-in function (§10.3). -/
  | thisValue
  /-- “NewTarget”, in the algorithm of a built-in function (§10.3). -/
  | newTarget
  /-- “this |X|”: the Parse Node a syntax-directed operation is applied to (§5.2.3). -/
  | thisNode
  /-- “the second |X|”: the child of `thisNode` that is occurrence `n` (from 0) of the nonterminal
  `nt` in its production; “|X|” when there is one (§5.2.3). -/
  | child (nt : Name) (n : Nat)
  /-- « `items` », a new List (§6.2.2). -/
  | list (items : List Expr)
  /-- `PropertyDescriptor { [[Value]]: _v_ }`, a new Record: its schema, fields and their values, in
  the same order (§6.2.2). `n%"Record"` is a Record without a schema. -/
  | record (schema : Name) (fields : List Name) (values : List Expr)
  /-- `_x_.[[F]]`, a field of a Record or an internal slot of an object (§6.2.2, §6.1.7.2). -/
  | field (e : Expr) (f : Name)
  /-- `_x_[_i_]`, an element of a List, from 0 (§6.2.2). -/
  | index (e : Expr) (i : Expr)

  /-- `Op(_a_, _b_)`, an abstract operation (§5.2.2). -/
  | call (alg : Name) (args : List Expr)
  /-- `_env_.HasBinding(_N_)`: the method `m` of the receiver's schema (§5.2.2). -/
  | method (receiver : Expr) (m : Name) (args : List Expr)
  /-- `_O_.[[Get]](_P_, _Receiver_)`, an internal method of an object (§6.1.7.2). -/
  | internalMethod (object : Expr) (m : Name) (args : List Expr)
  /-- `_closure_(_a_, _b_)`, an Abstract Closure or an algorithm held by an alias (§6.2.8). -/
  | apply (f : Expr) (args : List Expr)
  /-- `BoundNames of |X| with argument _a_`, a syntax-directed operation (§5.2.3). -/
  | sdo (op : Name) (node : Expr) (args : List Expr)
  | prim (p : Prim) (args : List Expr)
  /-- “the element `x` of `xs` such that `c`”: “the Private Name in _privateNames_ whose
  [[Description]] is _x_” (§6.2.12) -/
  | find (x : Name) (xs : Expr) (c : Cond)
  /-- `? e` (§5.2.4.3) -/
  | returnIfAbrupt (e : Expr)
  /-- `! e` (§5.2.4.3) -/
  | mustBeNormal (e : Expr)
  /-- “a new Abstract Closure with parameters … that captures … and performs the following steps when
  called” (§6.2.8); `job` when it is a Job Abstract Closure (§9.5). -/
  | closure (job : Bool) (params : List Param) (captures : List Name) (steps : List Step)

/-- A condition. -/
inductive Cond where
  /-- “`a` is `b`”: they are the same value (§5.2.8). -/
  | is (a b : Expr)
  /-- “`a` is either `b` or `c`”, “`a` is one of …” -/
  | isOneOf (a : Expr) (bs : List Expr)
  /-- “`a` is a T” -/
  | isA (a : Expr) (t : Ty)
  /-- “`a` < `b`” and the like, on numeric values (§5.2.6). -/
  | compare (op : Compare) (a b : Expr)
  | not (c : Cond)
  | and (cs : List Cond)
  | or (cs : List Cond)
  /-- “If `c`, then `d`”, in an assertion. -/
  | implies (c d : Cond)
  /-- “_x_ is present”: an optional parameter was passed, or an optional symbol matched (§5.2). -/
  | isPresent (e : Expr)
  /-- “`e` has a [[F]] field” (§6.2.2) -/
  | hasField (e : Expr) (f : Name)
  /-- “`e` has a [[F]] internal slot” (§6.1.7.2) -/
  | hasSlot (e : Expr) (f : Name)
  /-- “`e` has a [[M]] internal method” (§6.1.7.2) -/
  | hasInternalMethod (e : Expr) (m : Name)
  /-- “`xs` contains `x`”, by equality (§5.2.8). -/
  | contains (xs : Expr) (x : Expr)
  /-- “`xs` contains an element `x` such that `c`” -/
  | exists_ (x : Name) (xs : Expr) (c : Cond)
  /-- “every element `x` of `xs` is such that `c`” -/
  | forall_ (x : Name) (xs : Expr) (c : Cond)
  /-- “Exactly one element `x` of `xs` is such that `c`” (§7.3.35) -/
  | existsOne (x : Name) (xs : Expr) (c : Cond)
  /-- “|X| is `IfStatement : …`”: the Parse Node is an instance of one of these alternatives. -/
  | isInstanceOf (node : Expr) (alts : List AltPattern)
  | pred (p : Pred) (args : List Expr)

/-- One step. `p` is its place in the algorithm. -/
inductive Step where
  /-- “Let _x_ be `e`.” (§5.2) -/
  | let_ (p : StepPath) (x : Name) (e : Expr)
  /-- “Let _x_, _y_, and _z_ be … such that …”: `e` gives them as a List. -/
  | lets (p : StepPath) (xs : List Name) (e : Expr)
  /-- “Set `target` to `e`.”: an alias, a field or slot, or an element of a List (§5.2). -/
  | set (p : StepPath) (target : Expr) (e : Expr)
  /-- “If `c`, then …  Else, …” (§5.2). “Else if” is an `if_` in the `no` branch. -/
  | if_ (p : StepPath) (c : Cond) (yes no : List Step)
  /-- “Repeat, while `c`, …” -/
  | while_ (p : StepPath) (c : Cond) (body : List Step)
  /-- “Repeat, until `c`, …”: `c` is tested before each round. -/
  | until_ (p : StepPath) (c : Cond) (body : List Step)
  /-- “Repeat, …” -/
  | repeat_ (p : StepPath) (body : List Step)
  /-- “For each element _x_ of `xs`, do …”, in List order (§6.2.2). -/
  | forEach (p : StepPath) (x : Name) (xs : Expr) (body : List Step)
  /-- “Return `e`.” The implicit NormalCompletion of §5.2.4.4 is not written out. -/
  | return_ (p : StepPath) (e : Expr)
  /-- “Throw a *TypeError* exception.”: the error's constructor (§5.2.4.2). -/
  | throw_ (p : StepPath) (error : Name)
  /-- “Assert: `c`.” (§5.2) -/
  | assert (p : StepPath) (c : Cond)
  /-- An assertion that a run can not check, such as one about what the caller will do. The
  phrasebook lists them. -/
  | claim (p : StepPath)
  /-- “Perform `e`.” -/
  | perform (p : StepPath) (e : Expr)
  /-- “Break.”: leave the closest loop around the step. ECMA-262 does not use it; other standards do
  (Infra, §3.8). -/
  | break_ (p : StepPath)
  /-- “Continue.”: go on with the next round of the closest loop (Infra, §3.8). -/
  | continue_ (p : StepPath)
  | act (p : StepPath) (a : Action) (args : List Expr)
  /-- “NOTE: …”, which does nothing. It is kept so that step numbers are the standard's. -/
  | note (p : StepPath)

end

/-- Where a rule or an algorithm is defined: the clause's id, such as `n%"sec-islooselyequal"`. -/
abbrev ClauseId := Name

/-- What kind of algorithm a header declares (§5.2.2). -/
inductive AlgKind where
  /-- An abstract operation or numeric method: `Call(…)`, `Number::add(…)`. -/
  | operation
  /-- A method of the Records of a schema: `HasBinding` of Declarative Environment Records. -/
  | method (schema : Name) (m : Name)
  /-- An internal method of a kind of object: [[Get]] of ordinary objects. -/
  | internalMethod (object : Name) (m : Name)
  /-- The behaviour of a built-in function (§10.3). -/
  | builtinFunction
  /-- The behaviour of a built-in function that is a constructor (§10.3). -/
  | builtinConstructor
deriving DecidableEq, Repr, Inhabited

/-- What an algorithm does when it is called. -/
inductive Body where
  | steps (steps : List Step)
  /-- Declared without steps: the host does it (spec 010 FR1, spec 011 FR12). -/
  | hostDefined
  /-- “The default implementation of HostMakeJobCallback performs the following steps when called”: a
  host may do something else (§9.5.2). -/
  | hostDefault (steps : List Step)
  /-- The standard gives steps that are not transcribed yet, so running it is unsupported
  (spec 004 FR17). -/
  | untranscribed
deriving Inhabited

/-- An algorithm with its header. -/
structure Alg where
  /-- Its name, packed: `n%"IsLooselyEqual"`, `n%"Number::add"`; a method's name is
  `n%"Declarative Environment Record.HasBinding"`, an internal method's is
  `n%"ordinary object.[[Get]]"`, a built-in function's is between percent signs, as an intrinsic's:
  `n%"%Promise.prototype.then%"`, `n%"%Set%"` beside the abstract operation `n%"Set"`. -/
  id : Name
  clause : ClauseId
  kind : AlgKind := .operation
  /-- The alias of the receiver of a method or internal method: `_envRec_`, `_O_`. -/
  receiver : Option Name := none
  params : List Param := []
  returns : Ty := .any
  /-- Whether it is declared to return a Completion Record, so that `return_` wraps other values
  with NormalCompletion (§5.2.4.4). Built-in functions are. -/
  completion : Bool := false
  /-- “skip return checks” in the header (§5.2.4.1): nobody holds the steps against the type that the header gives. It changes no value (`Ecma.Lower.wraps`). -/
  skipReturnChecks : Bool := false
  /-- Whether a Number beside a mathematical value counts by its value. ECMA-262 never has the two together: "Numeric operators applied to mixed-type
  operands (such as a Number and a mathematical value) are not defined" (§5.2.6). The standards of the web do: a `double` of Web IDL is a Number,
  and their steps compare it with 0 and add 1 to it. -/
  quantities : Bool := false
  body : Body
deriving Inhabited

end Ecma.Notation

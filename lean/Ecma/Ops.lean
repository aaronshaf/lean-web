import Ecma.Characters
import Ecma.Keys
import Ecma.Real
import Ecma.Calendar
import Ecma.Unicode
import Ecma.Value
import Ecma.Utf16

/-!
# What a model provides

The carriers and operations the machine is generic in (spec 011 FR1, FR2): how a Number, a BigInt, a
String and the store are represented, and what can be done with them. Each operation names the clause
that defines it; what it must satisfy is in `Ecma.Laws`.

What is the same in every model is not here: exact mathematical values (`Ecma.Math`), enums, Lists of
values as data. The operations of the notation that combine these are functions of the machine.
-/

namespace Ecma

/-- What a Number is, whatever a model represents it with: "18,437,736,874,454,810,627 … values,
representing the double-precision floating point IEEE 754-2019 binary64 values" with a single *NaN*
(§6.1.6.1). -/
inductive NumberView where
  /-- *NaN* -/
  | nan
  /-- *+∞*𝔽 -/
  | posInf
  /-- *-∞*𝔽 -/
  | negInf
  /-- *-0*𝔽 -/
  | negZero
  /-- The finite Number whose mathematical value is `q`; *+0*𝔽 for 0. -/
  | real (q : Rat)
deriving DecidableEq

/-- What the *"caller"* of a function is, seen from a function that it was called by (DIFFERENCES.md, `caller-of-a-function`). -/
inductive SeenAs where
  /-- That function. -/
  | itself
  /-- Whoever called that one. -/
  | past
  /-- *null* -/
  | nobody
deriving DecidableEq, Repr

/-- The value for a name in a list of pairs. -/
def find? {α : Type} (f : Name) : List (Name × α) → Option α
  | [] => none
  | (g, v) :: fs => match Nat.beq f g with
    | true => some v
    | false => find? f fs

/-- Whether there is no value: a field, binding or parameter that is not there. -/
def Val.isAbsent {S : Sorts} : Val S → Bool
  | .absent => true
  | _ => false

/-- The fields that have a value: "Any fields that are not explicitly listed are considered to be absent"
(§6.2.2), and a field listed without a value is absent too. -/
def present {S : Sorts} : List (Name × Val S) → List (Name × Val S)
  | [] => []
  | (f, v) :: fs => match v.isAbsent with
    | true => present fs
    | false => (f, v) :: present fs

/-- The fields without `f`. -/
def without {S : Sorts} (f : Name) : List (Name × Val S) → List (Name × Val S)
  | [] => []
  | (g, w) :: fs => match Nat.beq f g with
    | true => without f fs
    | false => (g, w) :: without f fs

/-- The fields with the value `v` for `f`: in its place, or at the end if it is new. -/
def withField {S : Sorts} (f : Name) (v : Val S) : List (Name × Val S) → List (Name × Val S)
  | [] => [(f, v)]
  | (g, w) :: fs => match Nat.beq f g with
    | true => (g, v) :: fs
    | false => (g, w) :: withField f v fs

/-- The fields of a Record after `f` is set to `v`: one that is there keeps its place, a new one comes last,
and one set to no value is not there any more. -/
def setIn {S : Sorts} (f : Name) (v : Val S) (fs : List (Name × Val S)) : List (Name × Val S) :=
  match v.isAbsent with
  | true => without f fs
  | false => withField f v fs

/-- An operator on two BigInts for which an implementation can know before it computes that it has no room for the result. -/
inductive BigIntOperator where
  /-- `+`, and `-` with the second one negated -/
  | sum
  /-- `*` -/
  | product
  /-- `**` -/
  | power
deriving DecidableEq, Repr

/-- The error that an implementation throws at one of its limits. -/
structure LimitError where
  /-- The limit, by its name. -/
  limit : Name
  /-- The algorithms in which it is this error; empty when it is this one everywhere. -/
  inside : List Name := []
  /-- The constructor of the error, such as `n%"RangeError"`. -/
  error : Name
deriving DecidableEq, Repr

/-- Where an implementation stops for lack of resources (spec 011 FR8). A profile sets them (spec 012
FR8); 0 would forbid everything, so a limit that does not apply is a large number. -/
structure Limits where
  /-- How many execution contexts the stack may hold. A call beyond it throws an error. -/
  callDepth : Nat
  /-- Whether a call in tail position releases the execution context of the function it ends, as §15.10.3
  asks, so that this context does not count for `callDepth` any more. -/
  tailCalls : Bool
  /-- The longest String, in code units. -/
  stringLength : Nat
  /-- The largest BigInt, in bits. -/
  bigIntBits : Nat
  /-- How many arguments a call can have. -/
  arguments : Nat
  /-- The largest Data Block, in bytes. Creating a larger one is "impossible", and throws a *RangeError* (§6.2.9.1). -/
  dataBlockBytes : Nat
  /-- The errors that programs see at the limits; the first that fits counts. At a limit that is not here the run stops. -/
  errors : List LimitError := []
deriving DecidableEq, Repr

/-- The error at a limit that is reached in a step of `alg`. -/
def Limits.error? (l : Limits) (limit alg : Name) : Option Name :=
  match l.errors.find? fun e => Nat.beq e.limit limit && (e.inside.isEmpty || e.inside.any (Nat.beq alg)) with
  | some e => some e.error
  | none => none

/-- The carriers and operations of a model. -/
structure Ops extends Sorts where
  -- ## Numbers (§6.1.6.1)

  /-- What a Number is. -/
  numView : Number → NumberView
  /-- Whether two Numbers are the same value ("_x_ is _y_", §5.2.8): *NaN* is *NaN*, and *+0*𝔽 is not
  *-0*𝔽. -/
  numIs : Number → Number → Bool
  /-- *NaN* -/
  numNaN : Number
  /-- *-0*𝔽 -/
  numNegZero : Number
  /-- 𝔽(_x_), "the Number value for _x_" (§6.1.6.1), also for +∞ and -∞. -/
  numOf : Math → Number
  /-- ℝ(_x_), "the mathematical value of _x_" (§5.2.6): "The mathematical value of *+0*𝔽 and *-0*𝔽 is
  the mathematical value 0. The mathematical value of non-finite values is not defined." -/
  numMath : Number → Option Math
  /-- -_x_ on Numbers (§5.2.6: "When applied to Numbers, the operators refer to the relevant operations
  within IEEE 754-2019"). -/
  numNeg : Number → Number
  /-- _x_ + _y_ on Numbers (§5.2.6). -/
  numAdd : Number → Number → Number
  /-- _x_ × _y_ on Numbers (§5.2.6). -/
  numMul : Number → Number → Number
  /-- _x_ / _y_ on Numbers (§5.2.6). -/
  numDiv : Number → Number → Number
  /-- 𝔽(the square root of ℝ(_x_)): the nearest Number, for a finite _x_ that is not negative (§21.3.2.33). -/
  numSqrt : Number → Number
  /-- _x_ < _y_ on Numbers (§5.2.6); false when either is *NaN*. -/
  numLt : Number → Number → Bool
  /-- The integers _n_, _k_ and _s_ of Number::toString (§6.1.6.1.20, step 5) for a finite _x_ > *+0*𝔽
  and a radix. -/
  numDigits : (x : Number) → (radix : Nat) → Int × Nat × Nat

  -- ## BigInts (§6.1.6.2)

  /-- Whether two BigInts are the same value (§5.2.8). -/
  bigIs : BigInt → BigInt → Bool
  /-- ℤ(_x_), "the BigInt value for _x_" (§5.2.6). -/
  bigOf : Int → BigInt
  /-- ℝ(_x_), "the mathematical value of _x_" (§5.2.6). -/
  bigInt : BigInt → Int

  -- ## Strings (§6.1.4)

  /-- The code units of a String, in order. -/
  strUnits : Str → List Nat
  /-- The String with the given code units. -/
  strOfUnits : List Nat → Str
  /-- The String value a literal of an algorithm denotes. -/
  strLit : Utf16 → Str
  /-- Whether two Strings are the same value (§5.2.8). -/
  strIs : Str → Str → Bool
  /-- "The length of a String is the number of elements (i.e., 16-bit values) within it." (§6.1.4) -/
  strLength : Str → Nat
  /-- The code unit at an index; `none` at or beyond the length. -/
  strUnit : Str → Nat → Option Nat
  /-- "the string-concatenation of" two Strings (§6.1.4). -/
  strConcat : Str → Str → Str
  /-- "the substring of _S_ from _inclusiveStart_ to _exclusiveEnd_" (§6.1.4). -/
  strSub : Str → (inclusiveStart exclusiveEnd : Nat) → Str

  -- ## The store: every value with identity (§5.2.8)

  /-- The state of every value with identity. -/
  Store : Type
  /-- The store before anything is created. -/
  empty : Store
  /-- Creates a value with identity of the given kind (`n%"Object"`, `n%"List"`, the name of a Record's
  schema) and fields. -/
  alloc : Store → (kind : Name) → (fields : List (Name × Val toSorts)) → Ref × Store
  /-- The kind a value was created with; `none` where nothing was created. -/
  kind : Store → Ref → Option Name

  /-- The value of a field of a Record (§6.2.2), or of an internal slot or internal method of an object
  (§6.1.7.2); `absent` if there is none. -/
  field : Store → Ref → Name → Val toSorts
  /-- The fields of a Record that are present, in the order they were first set. -/
  fields : Store → Ref → List (Name × Val toSorts)
  /-- Sets a field of a Record, or an internal slot or internal method of an object. -/
  setField : Store → Ref → Name → Val toSorts → Store
  /-- Sets several fields, one after the other. A model can do it in one write. -/
  setFields : Store → Ref → List (Name × Val toSorts) → Store :=
    fun σ r fs => fs.foldl (fun σ p => setField σ r p.1 p.2) σ

  /-- The elements of a List (§6.2.2), in order. -/
  elems : Store → Ref → List (Val toSorts)
  /-- The number of elements of a List. -/
  length : Store → Ref → Nat
  /-- The element at a 0-origin index: "_arguments_[2] is shorthand for saying the 3rd element" (§6.2.2);
  `none` beyond the last. -/
  elem : Store → Ref → Nat → Option (Val toSorts)
  /-- Replaces the elements of a List. -/
  setElems : Store → Ref → List (Val toSorts) → Store
  /-- Gives a List the elements of another one and then some more: "the list-concatenation of" them (§6.2.2). What the two have in common can be
  there once. -/
  extend : Store → Ref → (other : Ref) → List (Val toSorts) → Store
  /-- Replaces the element at an index of a List. -/
  setElem : Store → Ref → Nat → Val toSorts → Store
  /-- "Append _x_ to _list_." -/
  push : Store → Ref → Val toSorts → Store
  /-- Takes the first element out of a List, as a queue loses its items (Infra §5.1.2, “dequeue”). A model need not move the others for it. -/
  removeFirst : Store → Ref → Store := fun σ r => setElems σ r (elems σ r).tail
  /-- Where a List has the first element from `start` on whose key is `k`, and the same store: the key is what a field of the element has, or the
  element itself (`Ecma.firstAt`). There is no answer when an element before that one has no key. A model need not go through the List for it, and
  can remember in the store how it found the element. -/
  locate : Store → Ref → (field : Option Name) → (k : Val toSorts) → (start : Nat) → Option (Option Nat) × Store :=
    fun σ r f k start => (firstAt (keyIn (field σ) f) (sameKey strIs numIs bigIs · k) start ((elems σ r).drop start), σ)
  /-- What a List of characters is asked for (`Ecma.charactersOf`): the largest one, and the index of the one that was obtained from element `unit` of a String; and the
  same store. A model need not go through the List for each place of a text, and can remember in the store how far it came. -/
  characters : Store → Ref → (unit : Nat) → Option (Nat × Nat) × Store := fun σ r unit => (charactersOf unit (elems σ r), σ)

  /-- The own property of an object with a key (§6.1.7). -/
  prop : Store → Ref → Key toSorts → Option (Property toSorts)
  /-- The keys of the own properties of an object, "in ascending chronological order of property
  creation" (§10.1.11.1). -/
  propKeys : Store → Ref → List (Key toSorts)
  /-- All own properties of an object, with their keys, for a search for what is still in use (`Ecma.Machine.Garbage`). -/
  props : Store → Ref → List (Key toSorts × Property toSorts)
  /-- Creates the own property with a key, or replaces it if there is one. -/
  setProp : Store → Ref → Key toSorts → Property toSorts → Store
  /-- Sets several properties, one after the other. A model can do it in one write. -/
  setProps : Store → Ref → List (Key toSorts × Property toSorts) → Store :=
    fun σ r ps => ps.foldl (fun σ p => setProp σ r p.1 p.2) σ
  /-- "Remove the own property with name _P_ from _O_." (§10.1.10.1) -/
  removeProp : Store → Ref → Key toSorts → Store

  /-- The binding for a name in an Environment Record (§9.1.1). -/
  binding : Store → Ref → Str → Option (Binding toSorts)
  /-- Creates the binding for a name, or replaces it if there is one. -/
  setBinding : Store → Ref → Str → Binding toSorts → Store
  /-- "Remove the binding for _N_ from _envRec_." (§9.1.1.1.7) -/
  removeBinding : Store → Ref → Str → Store
  /-- All bindings of an Environment Record, with their names. No step of the standard asks for them; a search for what is still in
  use does (`Ecma.Machine.Garbage`). -/
  bindings : Store → Ref → List (Str × Binding toSorts)

  /-- The code evaluation state of a suspended execution context (§9.4): "Any state needed to perform,
  suspend, and resume evaluation of the code associated with this execution context." -/
  suspended : Store → Ref → List (Frame toSorts)
  /-- Sets the code evaluation state of an execution context. -/
  setSuspended : Store → Ref → List (Frame toSorts) → Store

  /-- Lets go of what cannot be reached from some addresses: a model need not have it in memory any more. `again` computes the whole store again, in
  case it is asked for after all: a run is a function of its start and its choices, so there always is one. `look` puts the addresses in a value in
  front of others, and `been` is what it remembers (`Val.addRefsBy`). The number says how much there was to look at in what stays, so that a
  run can tell how often that is worth it. No step of the standard does this, and none can tell. -/
  forget : {β : Type} → (look : β → Val toSorts → List Ref → β × List Ref) → (been : β) → Store → (again : Thunk Store) → (roots : List Ref) →
    (β × Nat) × Store := fun _ been σ _ _ => ((been, 0), σ)

  -- ## What the specification leaves to an implementation (spec 012 FR8)

  /-- "the latest version of the Unicode Standard" that the implementation knows (§12.7; spec 012 FR6). -/
  unicode : Unicode
  /-- The limits of the implementation (spec 011 FR8). -/
  limits : Limits
  /-- Whether the implementation has room for the result of an operator on two BigInts. One that sets the digits aside first can have none
  for a result that is within its limit (spec 011 FR8). -/
  hasRoom : BigIntOperator → Int → Int → Bool
  /-- Whether Annex B is on: "normative … when the ECMAScript host is a web browser" (Annex B; spec 012
  FR9). -/
  annexB : Bool
  /-- Whether the implementation does what a correction says: a place where DIFFERENCES.md follows the engines instead of the
  text, by its name. -/
  has : Name → Bool
  /-- How the *"caller"* of a function shows a built-in function, by its algorithm, or another kind of code: `eval`, `generator` (and async functions), `iterator` for a generator of the text,
  `field` for the initializer of a class field, and `defaultConstructor` for the constructor of a class that has none. -/
  seenAsCaller : Name → SeenAs
  /-- Whether the [[InitialName]] of a getter or setter, by its algorithm, keeps its prefix: "Optionally, set _F_.[[InitialName]] to _name_" (§10.2.9). -/
  keepsPrefix : Name → Bool
  /-- "an implementation-defined String source code representation" of a function that is not written in the program (§20.2.3.5), in code units: of one that is built in
  by its algorithm, of another by that of its [[Call]], and with the code units of its name, or none. -/
  nativeText : Name → (name : List Nat) → List Nat
  /-- Whether each such text has "the syntax of a |NativeFunction|", and so no name where the [[InitialName]] is no |PropertyName|. -/
  hasNativeSyntax : Bool
  /-- "an implementation-approximated Number value representing the result of raising ℝ(_base_) to the ℝ(_exponent_) power", for a finite
  _base_ that is not 0 and a finite _exponent_ that is not 0 (§6.1.6.1.3); `none` where the
  model does not know what the implementation answers. -/
  approximatePower : Number → Number → Option Number
  /-- "an implementation-approximated Number value representing" a real number (§21.3.2): for a built-in function, by its
  algorithm, and the Numbers it was given; `none` where the model does not know what the implementation answers. -/
  approximate : Name → List Number → RealTerm → Option Number
  /-- What Date.parse makes of a String that is not in the Date Time String Format: "the function may fall back to any
  implementation-specific heuristics or implementation-specific date formats" (§21.4.3.2). `some none` for one that is
  unrecognizable, and `none` where the model does not know what the implementation answers. -/
  otherDate : Str → Option (Option Calendar.DateTime)
  /-- The largest year and the largest month, on either side of 0, that MakeDay finds a day for: "if this is not possible
  (because some argument is out of range)" (§21.4.1.28). `none` when it has no limit. -/
  dayLimits : Option (Nat × Nat)
  /-- "an implementation-defined locale-sensitive String comparison" of two Strings that are not canonically equivalent, for the
  default locale (§22.1.3.12): negative when the first is ordered before the second. `none` where the model does not know what
  the implementation answers. -/
  localeCompare : Str → Str → Option Int
  /-- "an implementation-defined string that is either the empty String or the string-concatenation of" a space and "an
  implementation-defined timezone name" in parentheses, for UTC (§21.4.4.41.3). -/
  utcName : Utf16
  /-- What the implementation answers to an operation that a text beside ECMA-262 leaves to it, such as those of ECMA-402: the operation by its
  name, its arguments, and the store, where it can make a value. An algorithm as the answer means that the operation does what that one does. `none`
  when the model has no operation of that name, and the name of what is missing when it has no answer to these arguments. -/
  implementation : Name → List (Val toSorts) → Store → Option (Except Name (Val toSorts × Store)) := fun _ _ _ => none

end Ecma

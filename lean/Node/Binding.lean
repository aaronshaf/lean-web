import Ecma.Notation.Program

/-!
# What Node's own JavaScript gets from C++, as data

`lib/` gets everything that is not JavaScript from `internalBinding('…')`: functions, classes, constants, and memory that both sides use. A program
reads Node's C++ and writes all of it here as a program of the notation (`Node.Gen.program`, spec 021 FR1, FR24): the bindings are intrinsic objects
of Node's realms, and what each function does is declared, for its definition to fill. One without a definition stops a run as unsupported, with its
name: `fs.open`.
-/

namespace Node
open Ecma Ecma.Notation

/-- A function that C++ does, declared. It gets all arguments: `args[0]` is the first one, and `args.Length()` says how many there are. `place` is
where its body is in Node's source. -/
def callback (id : Name) (place : ClauseId) : Alg :=
  { id, clause := place, kind := .builtinFunction, params := [{ name := n%"args", mode := .rest }], completion := true, body := .hostDefined }

/-- What a class of C++ does with a new object, declared. -/
def constructor (id : Name) (place : ClauseId) : Alg :=
  { callback id place with kind := .builtinConstructor }

/-- A value that C++ makes when a binding is asked for, declared. -/
def madeByHost (id : Name) (place : ClauseId) : Alg :=
  { id, clause := place, completion := true, body := .hostDefined }

/-- A member of a binding that is a function: a program could change it, as V8 lets it. -/
def method (key : Utf16) (alg : Name) : PropertyDef :=
  .data (.string key) (.function { alg, length := 0, name := key }) true true true

/-- One that has no name: V8 gives a function that is set on an object only the name that it is told. -/
def unnamed (key : Utf16) (alg : Name) : PropertyDef :=
  .data (.string key) (.function { alg, length := 0, name := u%"" }) true true true

/-- An item of an array, by its index. -/
def item (index : Utf16) (value : PropValue) : PropertyDef :=
  .data (.string index) value true true true

/-- The *"length"* of an array. -/
def lengthOf (length : Nat) : PropertyDef :=
  .data (.string u%"length") (.lit (.number (.rational length 1))) true false false

/-- A class of C++, `v8::FunctionTemplate`. -/
structure Class where
  /-- `n%"fs.FileHandle"` -/
  id : Name
  /-- Where it is made in Node's source. -/
  clause : ClauseId
  /-- The class that it is made from. -/
  parent : Option Name := none
  /-- What each of its objects has of its own from the beginning. -/
  own : List PropertyDef := []
  /-- What V8 asks instead of an object's own properties (`SetHandler`): `n%"named getter"` for a String or a symbol, `n%"indexed query"` for an
  index, each with its algorithm. -/
  handlers : List (Name × Name) := []

/-- A member of a binding whose value C++ makes when the binding is asked for: a typed array that both sides use, an object. -/
structure Made where
  /-- The object that has the member. -/
  holder : Name
  key : PropKey
  /-- The algorithm that gives the value. -/
  alg : Name
  writable : Bool
  enumerable : Bool
  configurable : Bool

/-- A data property whose value C++ is asked for each time that somebody reads it (`SetNativeDataProperty`): `process.title`. The object has the
property, with its attributes and *undefined* as its value. -/
structure Native where
  /-- The object that has the member. -/
  holder : Name
  key : PropKey
  /-- The algorithm that gives the value. -/
  get : Option Name
  /-- The algorithm that is given a new value. Without one, a new value stays as it is. -/
  set : Option Name

end Node

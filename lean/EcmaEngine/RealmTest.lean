import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# The objects of a new realm

CreateIntrinsics (§9.3.2) gives a realm its intrinsic objects "as defined by the specification of each object in clauses" §19 to §28. The
machine makes them in one step from the data of the text (`Ecma.Machine.Realm`). The kernel takes that step and compares every object with its entry:
what kind of object it is, whether it can be called or used with `new`, its internal slots, what it inherits from, and its properties. So
what the text says of an object besides that holds of the object when it holds of its entry.
-/

namespace EcmaEngine.RealmTest

open Ecma Ecma.Notation Ecma.Machine

/-! ## The step -/

/-- Creating a realm parses nothing. -/
def parser : ParserOps where
  parse goal _ _ _ := .error (.unsupported goal)

/-- A new realm of a program: the program and the agent, the Record in [[Intrinsics]], and the store. -/
structure Made (M : Model) where
  env : Env M
  realm : Ref
  intrinsics : Ref
  store : M.Store

/-- The step that creates the intrinsic objects, of an agent that has the well-known symbols. -/
def make (M : Model) (P : Notation.Program) : Option (Made M) :=
  let P : Machine.Program := lower { intrinsics := P.intrinsics, objects := P.objects, symbols := P.symbols } parser
  match createAgent P M 0 none M.empty with
  | (agent, σ) => match M.alloc σ n%"Realm Record" [] with
    | (realm, σ) => match M.alloc σ n%"Record" [] with
      | (is, σ) =>
        let E : Env M := { prog := P, callers := [], context := [], agent }
        match Realm.createIntrinsics E realm is σ with
        | .ok _ σ => some ⟨E, realm, is, σ⟩
        | .fail _ _ => none

/-! ## An object and its entry -/

variable {M : Model}

/-- Whether an entry is a function, and whether it is a constructor. -/
def isFunction (i : Intrinsic) : Bool := match i.kind with | .function _ => true | _ => false
def isConstructor (i : Intrinsic) : Bool := match i.kind with | .function f => f.constructor | _ => false

/-- Whether an object is of the kind of its entry. A function object is an ordinary object with a [[Call]] of its own (§10.3). -/
def isOfItsKind (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  let has (m : Name) := hasInternalMethod R.env R.store m (.obj o)
  (match i.kind with
    | .exotic kind => isExotic R.env R.store kind (.obj o) && !isOrdinary R.env R.store o
    | .ordinary | .function _ => isOrdinary R.env R.store o) &&
  has n%"Call" == isFunction i && has n%"Construct" == isConstructor i

/-- The internal slots that the entry of an object gives it: those that every object has, those of a built-in function object (§10.3), and its own. -/
def slotsOf (i : Intrinsic) : List Name :=
  [n%"Prototype", n%"Extensible"] ++ (if isFunction i then [n%"InitialName", n%"Realm", n%"Async", n%"Behaviour"] else []) ++
    [n%"PrivateElements"] ++ i.slots.map (·.1)

/-- Whether an object has these internal slots and no others, where its internal methods are no slots, and the value that the entry says in
[[Prototype]], [[Extensible]] and [[Realm]]. -/
def hasItsSlots (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  let methods := [n%"Call", n%"Construct"] ++ (((R.env.prog.objects.find? n%"ordinary object").getD []).map (·.1))
  let slots := ((M.fields R.store o).map (·.1)).filter fun f => !methods.contains f
  slots == slotsOf i &&
  isSame (M.field R.store o n%"Prototype") (match i.prototype with
    | some x => M.field R.store R.intrinsics x
    | none => .null) &&
  isSame (M.field R.store o n%"Extensible") (.bool i.extensible) &&
  (!isFunction i || isSame (M.field R.store o n%"Realm") (.record R.realm))

/-- Whether a value is a function object, as the accessors of a property are, or *undefined*. -/
def isGetter (R : Made M) (v : Value M) (isThere : Bool) : Bool :=
  if isThere then hasInternalMethod R.env R.store n%"Call" v else isSame v .undefined

/-- Whether a property has the attributes of its entry. -/
def isProperty (R : Made M) (o : Ref) (p : PropertyDef) (key : Key M.toSorts) : Bool :=
  match p, M.prop R.store o key with
  | .data _ _ w e c, some (.data _ w' e' c') => w == w' && e == e' && c == c'
  | .accessor _ g s e c, some (.accessor g' s' e' c') =>
    isGetter R g' g.isSome && isGetter R s' s.isSome && e == e' && c == c'
  | _, _ => false

/-- The keys of the two properties that every built-in function has. -/
def lengthAndName : List PropKey := [.string u%"length", .string u%"name"]

def keyOf : PropertyDef → PropKey
  | .data k .. | .accessor k .. => k
  | .only _ _ p => keyOf p

/-- The properties that an object has by its entry and the profile: a function has a *"length"* and a *"name"* first, with the attributes that §18 gives
them unless the entry has them, too. -/
def propertiesOf (has : Name → Bool) (i : Intrinsic) : List PropertyDef :=
  let own := i.properties.filterMap (·.under has)
  if isFunction i then
    (lengthAndName.map fun k => (own.find? fun p => keyOf p == k).getD (.data k .globalThis false false true)) ++
      own.filter fun p => !lengthAndName.contains (keyOf p)
  else own

/-- Whether the own properties of an object are those, in this order. -/
def hasItsProperties (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  agree (propertiesOf M.has i) (M.propKeys R.store o)
where
  agree : List PropertyDef → List (Key M.toSorts) → Bool
    | [], [] => true
    | p :: ps, k :: ks => (match p with
      | .data x .. | .accessor x .. => match (Prim.keyOf R.env R.store x).key? with
        | some x => M.keyIs x k
        | none => false
      | .only .. => false) && isProperty R o p k && agree ps ks
    | _, _ => false

/-- Whether the intrinsic objects of a realm are what these entries say. -/
def isAs (R : Made M) (is : List Intrinsic) : Bool := is.all fun i => match M.field R.store R.intrinsics i.id with
  | .obj o => isOfItsKind R i o && hasItsSlots R i o && hasItsProperties R i o
  | _ => false

/-- Whether every intrinsic object of a program is what its entry says. -/
def isAsItsData (M : Model) (P : Notation.Program) : Bool :=
  P.intrinsics.toList.all (fun (x, i) => Nat.beq x i.id) && match make M P with
  | some R => isAs R (P.intrinsics.toList.map (·.2))
  | none => false

/-- With Annex B, in the profile of V8. -/
theorem annexB : isAsItsData (model .v8) Ecma.Gen.Es2026.AnnexB.program = true := by decide +kernel

/-- Without it, in that of the text. -/
theorem es2026 : isAsItsData (model .strictSpec) Ecma.Gen.Es2026.program = true := by decide +kernel

/-- spec 010 FR5, FR12 (§9.3.2, §10.3, §18): the intrinsic objects of a new realm are what their entries say, with Annex B and without: their kind, their
internal slots, what they inherit from, and their properties. -/
theorem objects_are_their_entries : isAsItsData (model .v8) Ecma.Gen.Es2026.AnnexB.program = true ∧
    isAsItsData (model .strictSpec) Ecma.Gen.Es2026.program = true := ⟨annexB, es2026⟩

/-! ## What the entries say -/

/-- ES2026 without Annex B, and with it. -/
def programs : List Notation.Program := [Ecma.Gen.Es2026.program, Ecma.Gen.Es2026.AnnexB.program]

/-- Their entries. -/
def entries : List (List Intrinsic) :=
  programs.map fun P => P.intrinsics.toList.map (·.2)

/-- Whether something holds of the entries with these names, all of which are there. -/
def holdsOf (names : List Name) (p : Intrinsic → Bool) : Bool :=
  entries.all fun is => names.all fun x => match is.find? fun i => Nat.beq i.id x with
    | some i => p i
    | none => false

/-- Whether something holds of every entry. -/
def holds (p : Intrinsic → Bool) : Bool := entries.all fun is => is.all p

/-- spec 010 FR12 (§19 to §28): "does not have a [[Call]] internal method; it cannot be invoked as a function", "does not have a [[Construct]] internal
method; it cannot be used as a constructor with the `new` operator", "is not a function object": Math, JSON, Reflect, Atomics and the prototypes of the
functions that make generators and asynchronous functions. %Function.prototype% can be called, and does not construct. -/
theorem not_functions : holdsOf [n%"Math", n%"JSON", n%"Reflect", n%"Atomics", n%"GeneratorFunction.prototype", n%"AsyncGeneratorFunction.prototype",
      n%"AsyncFunction.prototype"] (fun i => !isFunction i) = true ∧
    holdsOf [n%"Function.prototype"] (fun i => isFunction i && !isConstructor i) = true := by decide +kernel

/-- spec 010 FR12 (§18): "Unless specified otherwise, the [[Extensible]] internal slot of a built-in object initially has the value *true*": it is specified
otherwise for %ThrowTypeError% (§10.2.4.1). -/
theorem extensible : holds (fun i => i.extensible == !Nat.beq i.id n%"ThrowTypeError") = true ∧
    holdsOf [n%"ThrowTypeError"] (fun i => !i.extensible) = true := by decide +kernel

/-- spec 010 FR12 (§18): "Built-in function objects that are not identified as constructors do not implement the [[Construct]] internal method",
and "Built-in function objects that are not constructors do not have a *"prototype"* property"; nor does the Proxy constructor (§28.2.2). The other
constructors have one that can not be changed. -/
theorem prototype_properties : holds (fun i =>
    let own := i.properties.filter fun p => keyOf p == .string u%"prototype"
    !isFunction i || match own with
      | [] => !isConstructor i || Nat.beq i.id n%"Proxy"
      | [.data _ (.lit (.intrinsic _)) false false false] => isConstructor i
      | _ => false) = true ∧ holdsOf [n%"Proxy"] isConstructor = true := by decide +kernel

/-- What an object inherits from, from the closest one on; `fuel` bounds how many. -/
def above (is : List Intrinsic) : (fuel : Nat) → Name → List Name
  | 0, _ => []
  | fuel + 1, x => match (is.find? fun i => Nat.beq i.id x).bind (·.prototype) with
    | some p => p :: above is fuel p
    | none => []

/-- The TypedArray constructors (§23.2). -/
def typedArrays : List Name := [n%"Int8Array", n%"Uint8Array", n%"Uint8ClampedArray", n%"Int16Array", n%"Uint16Array", n%"Int32Array", n%"Uint32Array",
  n%"BigInt64Array", n%"BigUint64Array", n%"Float16Array", n%"Float32Array", n%"Float64Array"]

/-- The native errors (§20.5.5), and AggregateError (§20.5.7). -/
def nativeErrors : List Name := [n%"EvalError", n%"RangeError", n%"ReferenceError", n%"SyntaxError", n%"TypeError", n%"URIError", n%"AggregateError"]

/-- spec 010 FR12 (§27.3.1, §27.4.1, §27.7.1): "is a subclass of `Function`", "is a standard built-in function object that inherits from the Function constructor";
(§23.2.1) "is a constructor function object that all of the _TypedArray_ constructor objects inherit from"; (§20.5.6.2) the native errors inherit
from %Error%. -/
theorem subclasses : entries.all (fun is =>
    [n%"GeneratorFunction", n%"AsyncGeneratorFunction", n%"AsyncFunction"].all (fun x => above is 9 x ==
      [n%"Function", n%"Function.prototype", n%"Object.prototype"]) &&
    typedArrays.all (fun x => above is 9 x == [n%"TypedArray", n%"Function.prototype", n%"Object.prototype"]) &&
    nativeErrors.all fun x => above is 9 x == [n%"Error", n%"Function.prototype", n%"Object.prototype"]) = true := by decide +kernel

/-- spec 010 FR12 (§22.1.5.1, §22.2.9.2, §23.1.5.2, §24.1.5.2, §24.2.6.2, §27.1.2.1, §27.1.5.2, §27.5, §27.6, §14.7.5.10.2): "has properties that are inherited by all Array
Iterator objects", and so for the other prototypes of iterators. Each is an ordinary object with the method `next` as its own, and inherits from %Iterator.prototype%, or
from %AsyncIteratorPrototype% if it is one of an async iterator. -/
theorem iterator_prototypes : entries.all (fun is =>
    let next (x : Name) := (is.find? (Nat.beq ·.id x)).any fun i => !isFunction i && i.properties.any fun p => keyOf p == .string u%"next"
    [n%"ArrayIteratorPrototype", n%"MapIteratorPrototype", n%"SetIteratorPrototype", n%"StringIteratorPrototype", n%"RegExpStringIteratorPrototype",
        n%"IteratorHelperPrototype", n%"WrapForValidIteratorPrototype", n%"GeneratorPrototype", n%"ForInIteratorPrototype"].all (fun x =>
      next x && above is 9 x == [n%"Iterator.prototype", n%"Object.prototype"]) &&
    [n%"AsyncFromSyncIteratorPrototype", n%"AsyncGeneratorPrototype"].all (fun x =>
      next x && above is 9 x == [n%"AsyncIteratorPrototype", n%"Object.prototype"])) = true := by decide +kernel

/-- spec 010 FR12 (§14.7.5.10.2, §27.1.5.2): "is never directly accessible to ECMAScript code": the prototype of For-In Iterators, that of Async-from-Sync
Iterators and their methods are not the value of any property, and no object inherits from them but the iterators that steps create. -/
theorem never_reached : programs.all (fun P => [n%"ForInIteratorPrototype", n%"AsyncFromSyncIteratorPrototype"].all fun x =>
    let isThat : PropertyDef → Bool := fun | .data _ (.lit (.intrinsic y)) .. | .only _ _ (.data _ (.lit (.intrinsic y)) ..) => Nat.beq x y | _ => false
    (P.intrinsics.find? x).isSome && !P.globals.any isThat &&
      P.intrinsics.toList.all fun (_, i) => i.prototype != some x && !i.properties.any isThat) = true := by decide +kernel

/-- Whether an intrinsic object is the value of a property of the global object. -/
def isGlobal (P : Notation.Program) (x : Name) : Bool := P.globals.any fun
  | .data _ (.lit (.intrinsic y)) .. => Nat.beq x y
  | _ => false

/-- spec 010 FR12 (§23.2, §23.2.1, §23.2.5): "There is a distinct _TypedArray_ constructor, listed in" Table 67, "for each of the supported element types. Each constructor in"
it "has a corresponding distinct prototype object": there are twelve, each "an intrinsic object that has the structure described below", with a prototype of its own that
inherits from %TypedArray.prototype%, and each is a property of the global object. %TypedArray% "does not have a global name or appear as a property of the global object". -/
theorem typed_array_constructors : entries.all (fun is =>
    typedArrays.all (fun x => (is.find? (Nat.beq ·.id x)).any fun i => isConstructor i && i.properties.any fun
      | .data k (.lit (.intrinsic y)) false false false => k == .string u%"prototype" && Nat.beq y (x * 256 ^ 10 + n%".prototype") &&
        above is 9 y == [n%"TypedArray.prototype", n%"Object.prototype"]
      | _ => false)) = true ∧
    programs.all (fun P => typedArrays.all (isGlobal P) && !isGlobal P n%"TypedArray") = true := by
  decide +kernel

/-- The internal slots that make an object a Boolean, a Date, a Map, …: those that a constructor gives its instances. -/
def slotsOfInstances : List Name := [n%"BooleanData", n%"SymbolData", n%"ErrorData", n%"NumberData", n%"BigIntData", n%"DateValue", n%"StringData",
  n%"RegExpMatcher", n%"OriginalSource", n%"OriginalFlags", n%"RegExpRecord", n%"ViewedArrayBuffer", n%"TypedArrayName", n%"ContentType", n%"ByteLength",
  n%"ByteOffset", n%"ArrayLength", n%"MapData", n%"SetData", n%"WeakMapData", n%"WeakSetData", n%"ArrayBufferData", n%"ArrayBufferByteLength",
  n%"ArrayBufferDetachKey", n%"ArrayBufferMaxByteLength", n%"ArrayBufferByteLengthData", n%"DataView", n%"WeakRefTarget", n%"Cells", n%"CleanupCallback",
  n%"PromiseState", n%"PromiseResult", n%"PromiseFulfillReactions", n%"PromiseRejectReactions", n%"PromiseIsHandled", n%"ECMAScriptCode",
  n%"GeneratorState", n%"GeneratorContext", n%"GeneratorBrand", n%"AsyncGeneratorState", n%"AsyncGeneratorContext", n%"AsyncGeneratorQueue"]

/-- spec 010 FR12 (§20 to §27): "is not a Date instance and does not have a [[DateValue]] internal slot", and so for the other prototypes: no intrinsic object
has a slot that makes an object an instance of something, but %Boolean.prototype%, %Number.prototype% and %String.prototype% (§20.3.3, §21.1.3, §22.1.3). -/
theorem prototypes_are_no_instances : holds (fun i => (slotsOf i).all fun f => !slotsOfInstances.contains f ||
      [(n%"Boolean.prototype", n%"BooleanData"), (n%"Number.prototype", n%"NumberData"), (n%"String.prototype", n%"StringData")].contains (i.id, f)) = true ∧
    holdsOf [n%"Symbol.prototype", n%"Error.prototype", n%"BigInt.prototype", n%"Date.prototype", n%"RegExp.prototype", n%"TypedArray.prototype",
      n%"Map.prototype", n%"Set.prototype", n%"WeakMap.prototype", n%"WeakSet.prototype", n%"ArrayBuffer.prototype", n%"SharedArrayBuffer.prototype",
      n%"DataView.prototype", n%"WeakRef.prototype", n%"FinalizationRegistry.prototype", n%"Promise.prototype", n%"GeneratorFunction.prototype",
      n%"AsyncGeneratorFunction.prototype", n%"AsyncFunction.prototype", n%"GeneratorPrototype", n%"AsyncGeneratorPrototype"]
      (fun i => i.slots.isEmpty) = true := by decide +kernel

/-- spec 010 FR12 (§20 to §27): "is an accessor property whose set accessor function is *undefined*": so are all accessor properties of the intrinsic objects, but
three. Two of these have a setter that §27.1.3.3 asks for, and `__proto__` that of §20.1.3.8. -/
theorem accessors_without_a_setter : holds (fun i => i.properties.all fun p => match p with
      | .accessor k (some _) s false true => s.isSome ==
        [(n%"Object.prototype", PropKey.string u%"__proto__"), (n%"Iterator.prototype", .string u%"constructor"),
          (n%"Iterator.prototype", .symbol n%"Symbol.toStringTag")].contains (i.id, k)
      | .accessor .. => false
      | _ => true) = true := by decide +kernel

/-! ## Wrong data -/

/-- Three objects of a realm: one that others inherit from, a constructor, and the object that is its *"prototype"*. -/
def few : List Intrinsic :=
  let function (id : Name) (constructor : Bool) (properties : List PropertyDef) : Intrinsic := {
    id, clause := n%"test", kind := .function { alg := id, length := 1, name := u%"Hat", constructor }, prototype := some n%"Top", properties }
  [{ id := n%"Hat", clause := n%"test", kind := .ordinary, prototype := some n%"Top", slots := [(n%"Size", .null)],
      properties := [.data (.string u%"brim") (.lit (.bool true)) true false true, .data (.string u%"maker") (.lit (.intrinsic n%"Make")) true false true] },
    function n%"Make" true [.data (.string u%"prototype") (.lit (.intrinsic n%"Hat")) false false false],
    { id := n%"Top", clause := n%"test", kind := .ordinary, prototype := none }]

/-- The realm that is made of them. -/
def madeOfFew : Option (Made (model .strictSpec)) := make _ { intrinsics := .ofEntries (few.map fun i => (i.id, i)), objects := Ecma.Gen.Es2026.program.objects }

/-- Whether the realm is as the entries say, when one of them is another one. -/
def isAsWith (x : Name) (change : Intrinsic → Intrinsic) : Option Bool :=
  madeOfFew.map fun R => isAs R (few.map fun i => if Nat.beq i.id x then change i else i)

/-- spec 010 FR12, spec 005 FR13 (§9.3.2): the comparison of `objects_are_their_entries` refuses an object with another [[Prototype]] or [[Extensible]], one slot too many
or too few, one more property, one less, two in the other order and another attribute; one that is a function where the entry says that it is none,
and one that constructs where the entry doesn't. -/
theorem other_objects_are_refused : isAsWith n%"Hat" id = some true ∧
    isAsWith n%"Hat" (fun i => { i with prototype := none }) = some false ∧ isAsWith n%"Hat" (fun i => { i with extensible := false }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with slots := [] }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with slots := (n%"Colour", .undefined) :: i.slots }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties.drop 1 }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties.reverse }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties ++ [.data (.string u%"size") (.lit .undefined) true true true] }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := (i.properties.take 1) ++ [.data (.string u%"maker") (.lit .undefined) true true true] }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with kind := .function { alg := n%"Hat", length := 0, name := u%"", constructor := false } }) = some false ∧
    isAsWith n%"Make" (fun i => { i with kind := .function { alg := n%"Make", length := 1, name := u%"Hat", constructor := false } }) = some false ∧
    isAsWith n%"Make" (fun i => { i with kind := .ordinary }) = some false := by decide +kernel

end EcmaEngine.RealmTest
